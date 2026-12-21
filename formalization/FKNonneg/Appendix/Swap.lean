import FKNonneg.Appendix.Closure
import FKNonneg.Pieri.Complete

/-!
# Lemma A.2

Fix `1 ≤ k < n`. For a set `U` of high indices and `r, s ≥ 0`, `f_U(r, s)` (`fU`) is the sum of
`m₁ m₂` over the pairs `(m₁, m₂) ∈ 𝓗_{k,n}(r) × 𝓗_{k,n}(s)` such that `U` is the set of high
indices occurring in `m₁ m₂` and `U` is the closure of the set of high indices occurring once.
Lemma A.2 says `f_U(r, s) = f_U(s, r)` (`lem_swap`). The proof follows the paper: the sum
`g_U(r, s)` over all pairs whose set of occurring high indices is `U` is the image of
`h_r h_s = h_s h_r` under a projection of the grading by set partitions (`gU_symm`), the
decomposition (A.1) by `V`, the closure of the indices occurring once, writes `g_U(r, s)` in terms
of the `f_V` with `V ⊆ U` (`gU_decomp`), and induction on `|U|` concludes.
-/

namespace FKNonneg

open FKAlg
open scoped List Classical

variable {n : ℕ}

/-! ### The occurring high indices as a function of `ρ` -/

/-- An index lies in a letter of `w` if and only if it is related to another index by `Π(w)`. -/
theorem exists_ne_compRel_iff (w : List (Gen n)) (c : Fin n) :
    (∃ y, y ≠ c ∧ compRel w c y) ↔ ∃ a ∈ w, a.1.1 = c ∨ a.1.2 = c := by
  constructor
  · rintro ⟨y, hy, h⟩
    by_contra hc
    push Not at hc
    have key : ∀ x y, compRel w x y → (x = c ↔ y = c) := by
      intro x y h
      induction h with
      | rel x y hxy =>
        obtain ⟨a, ha, rfl, rfl⟩ := hxy
        exact ⟨fun e => absurd e (hc a ha).1, fun e => absurd e (hc a ha).2⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact hy ((key c y h).mp rfl)
  · rintro ⟨a, ha, h | h⟩
    · subst h; exact ⟨a.1.2, a.2.ne', compRel_of_mem ha⟩
    · subst h; exact ⟨a.1.1, a.2.ne, Relation.EqvGen.symm _ _ (compRel_of_mem ha)⟩

/-- The high indices that are not isolated for `ρ`. -/
noncomputable def highOcc (k : ℕ) (ρ : Fin n → Fin n → Prop) : Finset (Fin n) :=
  Finset.univ.filter fun c => k ≤ (c : ℕ) ∧ ∃ y, y ≠ c ∧ ρ c y

theorem highOcc_compRel {k : ℕ} {p : WPair n} (h1 : IsHWord k p.1) (h2 : IsHWord k p.2) :
    highOcc k (compRel (p.1 ++ p.2)) = highSet p := by
  ext c
  simp only [highOcc, Finset.mem_filter, Finset.mem_univ, true_and, exists_ne_compRel_iff,
    mem_highSet, mem_highs, List.mem_append]
  constructor
  · rintro ⟨hc, a, ha, h | h⟩
    · have := (ha.elim (h1.1 a) (h2.1 a)).1
      rw [h] at this; omega
    · rcases ha with ha | ha
      · exact Or.inl ⟨a, ha, h⟩
      · exact Or.inr ⟨a, ha, h⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨(h1.1 a ha).2, a, Or.inl ha, Or.inr rfl⟩
    · exact ⟨(h2.1 a ha).2, a, Or.inr ha, Or.inr rfl⟩

/-- The projection onto the span of the words whose set of occurring high indices is `U`. -/
noncomputable def prHigh (R : Type*) [CommRing R] (k : ℕ) (U : Finset (Fin n)) :
    FKAlg R n →ₗ[R] FKAlg R n :=
  rhoMap R fun ρ => if highOcc k ρ = U then 1 else 0

theorem prHigh_pair (R : Type*) [CommRing R] {k : ℕ} (U : Finset (Fin n)) {p : WPair n}
    (h1 : IsHWord k p.1) (h2 : IsHWord k p.2) :
    prHigh R k U (mono R p.1 * mono R p.2) =
      if highSet p = U then mono R p.1 * mono R p.2 else 0 := by
  rw [← mono_append, prHigh, rhoMap_mono, highOcc_compRel h1 h2]
  split_ifs <;> simp

/-! ### Products `h_r h_s` -/

section Products
variable (R : Type*) [CommRing R]

theorem hTheta_mul_eq_sum {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (r s : ℕ) :
    hTheta R n k r * hTheta R n k s =
      ∑ p ∈ HSet n k r ×ˢ HSet n k s, mono R p.1 * mono R p.2 := by
  rw [pieri_complete R n k r hk hkn, pieri_complete R n k s hk hkn, Finset.sum_mul_sum,
    Finset.sum_product]

theorem hTheta_mul_comm (k r s : ℕ) :
    hTheta R n k r * hTheta R n k s = hTheta R n k s * hTheta R n k r := by
  unfold hTheta
  rw [← map_mul, ← map_mul, mul_comm]

end Products

/-! ### The sums `g_U(r, s)` and `f_U(r, s)` -/

/-- `g_U(r, s)`: the sum of `m₁ m₂` over the pairs in `𝓗_{k,n}(r) × 𝓗_{k,n}(s)` whose set of
occurring high indices is `U`. -/
noncomputable def gU (R : Type*) [CommRing R] (n k : ℕ) (U : Finset (Fin n)) (r s : ℕ) :
    FKAlg R n :=
  ∑ p ∈ (HSet n k r ×ˢ HSet n k s).filter (fun p => highSet p = U), mono R p.1 * mono R p.2

/-- The pairs counted in `f_U(r, s)`. -/
noncomputable def fPairs (n k : ℕ) (U : Finset (Fin n)) (r s : ℕ) : Finset (WPair n) :=
  (HSet n k r ×ˢ HSet n k s).filter fun p => highSet p = U ∧ arrowClosure p (onceSet p) = U

/-- `f_U(r, s)`. -/
noncomputable def fU (R : Type*) [CommRing R] (n k : ℕ) (U : Finset (Fin n)) (r s : ℕ) :
    FKAlg R n :=
  ∑ p ∈ fPairs n k U r s, mono R p.1 * mono R p.2

theorem gU_symm (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (U : Finset (Fin n)) (r s : ℕ) : gU R n k U r s = gU R n k U s r := by
  have key : ∀ r s, gU R n k U r s = prHigh R k U (hTheta R n k r * hTheta R n k s) := by
    intro r s
    rw [hTheta_mul_eq_sum R hk hkn, map_sum, gU, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_product, mem_HSet, mem_HSet] at hp
    rw [prHigh_pair R U hp.1.2 hp.2.2]
  rw [key, key, hTheta_mul_comm]

/-! ### Words with a given set of high indices -/

/-- The words of `𝓗_{k,n}` whose set of high indices is `W`. -/
noncomputable def HSetOn (n k : ℕ) (W : Finset (Fin n)) : Finset (List (Gen n)) :=
  (HWords n k).filter fun x => (highs x).toFinset = W

theorem IsHWord.length_eq_card {k : ℕ} {x : List (Gen n)} (hx : IsHWord k x) :
    x.length = (highs x).toFinset.card := by
  show x.length = (x.map fun a => a.1.2).toFinset.card
  rw [List.toFinset_card_of_nodup hx.2.2, List.length_map]

theorem length_of_mem_HSetOn {k : ℕ} {W : Finset (Fin n)} {x : List (Gen n)}
    (hx : x ∈ HSetOn n k W) : x.length = W.card := by
  rw [HSetOn, Finset.mem_filter, mem_HWords] at hx
  rw [hx.1.length_eq_card, hx.2]

theorem HSetOn_empty (k : ℕ) : HSetOn n k ∅ = {[]} := by
  ext x
  simp only [HSetOn, Finset.mem_filter, mem_HWords, List.toFinset_eq_empty_iff, highs,
    List.map_eq_nil_iff, Finset.mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨⟨by simp, by simp, by simp⟩, rfl⟩

/-! ### The decomposition of `g_U(r, s)` -/

theorem length_split (V : Finset (Fin n)) (w : List (Gen n)) :
    w.length = (w.filter (outV V)).length + (w.filter (inV V)).length := by
  rw [List.length_eq_length_filter_add (inV V), not_inV, Nat.add_comm]

/-- The condition on the outer part `(m₁'', m₂'')`: both words have set of high indices `W`. -/
def OuterCond (W : Finset (Fin n)) (x : WPair n) : Prop :=
  (highs x.1).toFinset = W ∧ (highs x.2).toFinset = W

/-- The condition on the inner part `(m₁', m₂')`: it is counted in `f_V(r - d, s - d)`. -/
def InnerCond (V : Finset (Fin n)) (r s d : ℕ) (y : WPair n) : Prop :=
  y.1.length + d = r ∧ y.2.length + d = s ∧ highSet y = V ∧ arrowClosure y (onceSet y) = V

/-- The conditions on a pair counted in `g_U(r, s)` whose closure of indices occurring once is
`V`, rewritten as conditions on its outer and inner parts. -/
theorem decomp_iff {k : ℕ} {U V : Finset (Fin n)} (hVU : V ⊆ U) {p : WPair n}
    (h1 : IsHWord k p.1) (h2 : IsHWord k p.2) (r s : ℕ) :
    (p.1.length = r ∧ p.2.length = s ∧ highSet p = U ∧ arrowClosure p (onceSet p) = V) ↔
      IsClosedFor p V ∧ OuterCond (U \ V) (outer V p) ∧
        InnerCond V r s (U \ V).card (inner V p) := by
  unfold OuterCond InnerCond
  have ho1 : IsHWord k (outer V p).1 := h1.filter _
  have ho2 : IsHWord k (outer V p).2 := h2.filter _
  have hl1 := length_split V p.1
  have hl2 := length_split V p.2
  constructor
  · rintro ⟨hr, hs, hU, hV⟩
    have hclosed : IsClosedFor p V := hV ▸ arrowClosure_isClosedFor p _
    have honce : onceSet p ⊆ V := hV ▸ subset_arrowClosure p _
    have hout : ∀ c, c ∈ highs p.1 ∧ c ∉ V ↔ c ∈ U \ V := by
      intro c
      rw [Finset.mem_sdiff, ← hU, mem_highSet]
      constructor
      · rintro ⟨h, hc⟩; exact ⟨Or.inl h, hc⟩
      · rintro ⟨h, hc⟩
        refine ⟨?_, hc⟩
        by_contra h1c
        exact hc (honce (mem_onceSet.mpr (Or.inr ⟨h1c, h.resolve_left h1c⟩)))
    have hout2 : ∀ c, c ∈ highs p.2 ∧ c ∉ V ↔ c ∈ U \ V := by
      intro c
      rw [Finset.mem_sdiff, ← hU, mem_highSet]
      constructor
      · rintro ⟨h, hc⟩; exact ⟨Or.inr h, hc⟩
      · rintro ⟨h, hc⟩
        refine ⟨?_, hc⟩
        by_contra h2c
        exact hc (honce (mem_onceSet.mpr (Or.inl ⟨h.resolve_right h2c, h2c⟩)))
    have e1 : (highs (outer V p).1).toFinset = U \ V := by
      ext c; rw [List.mem_toFinset]; exact mem_highs_filter_outV.trans (hout c)
    have e2 : (highs (outer V p).2).toFinset = U \ V := by
      ext c; rw [List.mem_toFinset]; exact mem_highs_filter_outV.trans (hout2 c)
    have hc1 := ho1.length_eq_card
    have hc2 := ho2.length_eq_card
    rw [e1] at hc1
    rw [e2] at hc2
    have hinner_once : onceSet (inner V p) = onceSet p := by
      ext c; rw [mem_onceSet_inner]; exact ⟨fun h => h.1, fun h => ⟨h, honce h⟩⟩
    refine ⟨hclosed, ⟨e1, e2⟩, ?_, ?_, ?_, ?_⟩
    · simp only [outer, inner] at hl1 hc1 ⊢; omega
    · simp only [outer, inner] at hl2 hc2 ⊢; omega
    · ext c; rw [mem_highSet_inner, hU]; exact ⟨fun h => h.2, fun h => ⟨hVU h, h⟩⟩
    · rw [hinner_once, arrowClosure_inner hclosed honce, hV]
  · rintro ⟨hclosed, ⟨e1, e2⟩, hr, hs, hhigh, hcl⟩
    have hc1 := ho1.length_eq_card
    have hc2 := ho2.length_eq_card
    rw [e1] at hc1
    rw [e2] at hc2
    have hmem1 : ∀ c, c ∈ highs (outer V p).1 ↔ c ∈ U \ V := fun c => by
      rw [← List.mem_toFinset, e1]
    have hmem2 : ∀ c, c ∈ highs (outer V p).2 ↔ c ∈ U \ V := fun c => by
      rw [← List.mem_toFinset, e2]
    have honce : onceSet p = onceSet (inner V p) := by
      ext c
      by_cases hc : c ∈ V
      · rw [mem_onceSet_inner]; exact ⟨fun h => ⟨h, hc⟩, fun h => h.1⟩
      · constructor
        · intro h
          have := mem_onceSet_outer.mpr ⟨h, hc⟩
          rw [mem_onceSet, hmem1, hmem2] at this
          tauto
        · intro h
          have := onceSet_subset_highSet (inner V p)
          rw [hhigh] at this
          exact absurd (this h) hc
    have honceV : onceSet (inner V p) ⊆ V := by
      have := onceSet_subset_highSet (inner V p)
      rwa [hhigh] at this
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [outer, inner] at hl1 hc1 hr ⊢; omega
    · simp only [outer, inner] at hl2 hc2 hs ⊢; omega
    · ext c
      by_cases hc : c ∈ V
      · have := (mem_highSet_inner (V := V) (p := p) (c := c))
        rw [hhigh] at this
        exact ⟨fun _ => hVU hc, fun _ => (this.mp hc).1⟩
      · have := (mem_highSet_outer (V := V) (p := p) (c := c))
        rw [mem_highSet, hmem1, hmem2, or_self, Finset.mem_sdiff] at this
        constructor
        · intro h; exact (this.mpr ⟨h, hc⟩).1
        · intro h; exact (this.mp ⟨h, hc⟩).1
    · rw [honce, ← arrowClosure_inner hclosed honceV, hcl]

/-- The decomposition of `g_U(r, s)` in the proof of Lemma A.2. -/
theorem gU_decomp (R : Type*) [CommRing R] (k : ℕ) (U : Finset (Fin n)) (r s : ℕ) :
    gU R n k U r s = ∑ V ∈ U.powerset,
      if (U \ V).card ≤ r ∧ (U \ V).card ≤ s then
        ∑ x₁ ∈ HSetOn n k (U \ V), ∑ x₂ ∈ HSetOn n k (U \ V),
          mono R x₁ * fU R n k V (r - (U \ V).card) (s - (U \ V).card) * mono R x₂
      else 0 := by
  unfold gU
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => arrowClosure p (onceSet p))
    (t := U.powerset)]
  swap
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_powerset, ← hp.2]
    exact arrowClosure_subset_highSet (onceSet_subset_highSet p)
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Finset.mem_powerset] at hV
  set d := (U \ V).card
  -- the pairs of the fiber of `V`, as in `sum_closed_decomp`
  have hset : ((HSet n k r ×ˢ HSet n k s).filter (fun p => highSet p = U)).filter
      (fun p => arrowClosure p (onceSet p) = V) =
      (HPairs n k).filter (fun p => IsClosedFor p V ∧ OuterCond (U \ V) (outer V p) ∧
        InnerCond V r s d (inner V p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, mem_HSet, mem_HPairs]
    constructor
    · rintro ⟨⟨⟨⟨hr, h1⟩, hs, h2⟩, hU⟩, hcl⟩
      exact ⟨⟨h1, h2⟩, (decomp_iff hV h1 h2 r s).mp ⟨hr, hs, hU, hcl⟩⟩
    · rintro ⟨⟨h1, h2⟩, hrest⟩
      obtain ⟨hr, hs, hU, hcl⟩ := (decomp_iff hV h1 h2 r s).mpr hrest
      exact ⟨⟨⟨⟨hr, h1⟩, hs, h2⟩, hU⟩, hcl⟩
  rw [hset]
  rw [Finset.sum_congr rfl (g := fun p => mono R (outer V p).1 *
      (mono R (inner V p).1 * mono R (inner V p).2) * mono R (outer V p).2) (fun p hp => by
    rw [Finset.mem_filter, mem_HPairs] at hp
    exact mono_closed R hp.1.1 hp.1.2 hp.2.1)]
  rw [sum_closed_decomp k V _ _
    (fun x y => mono R x.1 * (mono R y.1 * mono R y.2) * mono R x.2)]
  -- the outer pairs and the inner pairs
  have hX : (HPairs n k).filter (fun x => (∀ c ∈ highs x.1, c ∉ V) ∧ (∀ c ∈ highs x.2, c ∉ V) ∧
      OuterCond (U \ V) x) = HSetOn n k (U \ V) ×ˢ HSetOn n k (U \ V) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_product, HSetOn, Finset.mem_filter, Finset.mem_filter,
      mem_HPairs, mem_HWords, mem_HWords, OuterCond]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, -, e1, e2⟩; exact ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
    · rintro ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
      refine ⟨⟨h1, h2⟩, fun c hc => ?_, fun c hc => ?_, e1, e2⟩
      · rw [← List.mem_toFinset, e1] at hc; exact (Finset.mem_sdiff.mp hc).2
      · rw [← List.mem_toFinset, e2] at hc; exact (Finset.mem_sdiff.mp hc).2
  rw [hX, Finset.sum_product]
  split_ifs with hd
  · have hY : (HPairs n k).filter (fun y => (∀ c ∈ highs y.1, c ∈ V) ∧ (∀ c ∈ highs y.2, c ∈ V) ∧
        InnerCond V r s d y) = fPairs n k V (r - d) (s - d) := by
      ext y
      rw [Finset.mem_filter, fPairs, Finset.mem_filter, Finset.mem_product, mem_HSet, mem_HSet,
        mem_HPairs, InnerCond]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, -, hr, hs, hU, hcl⟩
        exact ⟨⟨⟨by omega, h1⟩, by omega, h2⟩, hU, hcl⟩
      · rintro ⟨⟨⟨hr, h1⟩, hs, h2⟩, hU, hcl⟩
        refine ⟨⟨h1, h2⟩, fun c hc => ?_, fun c hc => ?_, by omega, by omega, hU, hcl⟩
        · rw [← hU, mem_highSet]; exact Or.inl hc
        · rw [← hU, mem_highSet]; exact Or.inr hc
    rw [hY]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    rw [fU, Finset.mul_sum, Finset.sum_mul]
  · refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero ?_
    intro y hy
    rw [Finset.mem_filter, InnerCond] at hy
    exact absurd ⟨by omega, by omega⟩ hd

/-! ### Lemma A.2 -/

/-- **Lemma A.2.** For every set `U` of high indices and all `r, s ≥ 0`, `f_U(r, s) = f_U(s, r)`
in `E_n`. -/
theorem lem_swap (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (U : Finset (Fin n)) (r s : ℕ) : fU R n k U r s = fU R n k U s r := by
  induction U using Finset.strongInduction generalizing r s with
  | H U ih =>
  set T : Finset (Fin n) → ℕ → ℕ → FKAlg R n := fun V r s =>
    if (U \ V).card ≤ r ∧ (U \ V).card ≤ s then
      ∑ x₁ ∈ HSetOn n k (U \ V), ∑ x₂ ∈ HSetOn n k (U \ V),
        mono R x₁ * fU R n k V (r - (U \ V).card) (s - (U \ V).card) * mono R x₂
    else 0 with hT
  have hTU : ∀ r s, T U r s = fU R n k U r s := by
    intro r s
    simp only [hT, Finset.sdiff_self, Finset.card_empty, zero_le, and_self, ite_true,
      HSetOn_empty, Finset.sum_singleton, mono_nil, one_mul, mul_one, Nat.sub_zero]
  have hTV : ∀ V ∈ U.powerset.erase U, ∀ r s, T V r s = T V s r := by
    intro V hV r s
    rw [Finset.mem_erase, Finset.mem_powerset] at hV
    have hlt : V ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hV.2, hV.1⟩
    simp only [hT]
    split_ifs with h1 h2 h2
    · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      rw [ih V hlt]
    · exact absurd ⟨h1.2, h1.1⟩ h2
    · exact absurd ⟨h2.2, h2.1⟩ h1
    · rfl
  have hg : ∀ r s, gU R n k U r s = T U r s + ∑ V ∈ U.powerset.erase U, T V r s := by
    intro r s
    rw [gU_decomp, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self U)]
  have h1 := hg r s
  have h2 := hg s r
  rw [gU_symm R hk hkn U r s, hTU, h2, hTU, Finset.sum_congr rfl fun V hV => hTV V hV s r] at h1
  exact (add_right_cancel h1).symm

end FKNonneg
