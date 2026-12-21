import FKNonneg.Appendix.Swap

/-!
# The identity (A.2)

Fix `1 ≤ k < n` with `n ≥ 2k + 1` and put `a = n - k - 1`. A pair of the first kind is a pair
`(m₁, m₂) ∈ 𝓗_{k,n}(k) × 𝓗_{k,n}(a)` in which all `n - k` high indices occur (`kindOne`), and a
pair of the second kind is such a pair in `𝓗_{k,n}(k-1) × 𝓗_{k,n}(a+1)` (`kindTwo`). A high
index is free for a pair if it occurs once and the closure of `{c}` contains no other high index
occurring once (`freeSet`); `e(m₁, m₂)` is the number of free high indices (`eFree`), and
`ε(m₁, m₂)` is the number of free high indices of `m₁` (`epsFree`), which for a pair of the first
kind is `1` if the high index of `m₁` that occurs once is free and `0` otherwise.

The proof of Lemma A.3 shows (A.2) by proving that the sum of `e(m₁, m₂) m₁ m₂` over the pairs of
the second kind equals the sum of `ε(m₁, m₂) m₁ m₂` over the pairs of the first kind
(`sum_eFree_eq_sum_epsFree`). The two sums are
`Σ_U Σ_{m₁'', m₂''} m₁'' f_U(|U| - 1, |U|) m₂''` and
`Σ_U Σ_{m₁'', m₂''} m₁'' f_U(|U|, |U| - 1) m₂''`, which agree by Lemma A.2. Here `U` runs over
the nonempty sets of high indices, `m₁''` over the words of `𝓗_{k,n}(k - |U|)` with all high
indices outside `U` and `m₂''` over the words whose set of high indices is the complement of `U`.
The paper's form of (A.2) is `eq_free_prHigh`.
-/

namespace FKNonneg

open FKAlg
open scoped List Classical

variable {n : ℕ}

/-! ### High indices -/

/-- The set `{k+1, …, n}` of high indices (0-based: `k ≤ c`). -/
noncomputable def highAll (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun c => k ≤ (c : ℕ)

theorem mem_highAll {k : ℕ} {c : Fin n} : c ∈ highAll n k ↔ k ≤ (c : ℕ) := by
  simp [highAll]

theorem card_highAll (n k : ℕ) : (highAll n k).card = n - k := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun c : Fin n => (c : ℕ) < k)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h2 : (Finset.univ.filter fun c : Fin n => (c : ℕ) < k).card = min n k :=
    Fin.card_filter_val_lt
  have h3 : (Finset.univ.filter fun c : Fin n => ¬ (c : ℕ) < k) = highAll n k := by
    ext c; simp [highAll]
  rw [h3, h2] at h
  omega

theorem IsHWord.highs_subset {k : ℕ} {w : List (Gen n)} (hw : IsHWord k w) :
    (highs w).toFinset ⊆ highAll n k := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := mem_highs.mp (List.mem_toFinset.mp hc)
  exact mem_highAll.mpr (hw.1 a ha).2

theorem highSet_eq_union (p : WPair n) :
    highSet p = (highs p.1).toFinset ∪ (highs p.2).toFinset := by
  rw [highSet, List.toFinset_append]

theorem mem_onceSet' {p : WPair n} {c : Fin n} :
    c ∈ onceSet p ↔ (c ∈ (highs p.1).toFinset ∧ c ∉ (highs p.2).toFinset) ∨
      (c ∉ (highs p.1).toFinset ∧ c ∈ (highs p.2).toFinset) := by
  simp only [List.mem_toFinset, mem_onceSet]

theorem length_filter_inV {k : ℕ} {w : List (Gen n)} (hw : IsHWord k w) (U : Finset (Fin n)) :
    (w.filter (inV U)).length = ((highs w).toFinset ∩ U).card := by
  rw [(hw.filter _).length_eq_card]
  congr 1
  ext c
  simp only [List.mem_toFinset, Finset.mem_inter, mem_highs_filter_inV]

theorem length_filter_outV {k : ℕ} {w : List (Gen n)} (hw : IsHWord k w) (U : Finset (Fin n)) :
    (w.filter (outV U)).length = ((highs w).toFinset \ U).card := by
  rw [(hw.filter _).length_eq_card]
  congr 1
  ext c
  simp only [List.mem_toFinset, Finset.mem_sdiff, mem_highs_filter_outV]

theorem highs_toFinset_outV (U : Finset (Fin n)) (w : List (Gen n)) :
    (highs (w.filter (outV U))).toFinset = (highs w).toFinset \ U := by
  ext c
  simp only [List.mem_toFinset, Finset.mem_sdiff, mem_highs_filter_outV]

theorem inner_fst (U : Finset (Fin n)) (p : WPair n) : (inner U p).1 = p.1.filter (inV U) := rfl

theorem inner_snd (U : Finset (Fin n)) (p : WPair n) : (inner U p).2 = p.2.filter (inV U) := rfl

theorem outer_fst (U : Finset (Fin n)) (p : WPair n) : (outer U p).1 = p.1.filter (outV U) := rfl

theorem outer_snd (U : Finset (Fin n)) (p : WPair n) : (outer U p).2 = p.2.filter (outV U) := rfl

theorem highSet_inner (U : Finset (Fin n)) (p : WPair n) :
    highSet (inner U p) = ((highs p.1).toFinset ∪ (highs p.2).toFinset) ∩ U := by
  ext c
  rw [mem_highSet_inner, highSet_eq_union, Finset.mem_inter]

theorem onceSet_inner (U : Finset (Fin n)) (p : WPair n) :
    onceSet (inner U p) = onceSet p ∩ U := by
  ext c
  rw [mem_onceSet_inner, Finset.mem_inter]

/-! ### Pairs of the two kinds and free indices -/

/-- The pairs of the first kind: `(m₁, m₂) ∈ 𝓗_{k,n}(k) × 𝓗_{k,n}(n-k-1)` in which all high indices
occur. -/
noncomputable def kindOne (n k : ℕ) : Finset (WPair n) :=
  (HSet n k k ×ˢ HSet n k (n - k - 1)).filter fun p => highSet p = highAll n k

/-- The pairs of the second kind: `(m₁, m₂) ∈ 𝓗_{k,n}(k-1) × 𝓗_{k,n}(n-k)` in which all high
indices occur. -/
noncomputable def kindTwo (n k : ℕ) : Finset (WPair n) :=
  (HSet n k (k - 1) ×ˢ HSet n k (n - k)).filter fun p => highSet p = highAll n k

/-- `e(m₁, m₂)`: the number of free high indices. -/
noncomputable def eFree (p : WPair n) : ℕ := (freeSet p).card

/-- `ε(m₁, m₂)`: the number of free high indices occurring in `m₁`. -/
noncomputable def epsFree (p : WPair n) : ℕ := ((freeSet p).filter (· ∈ highs p.1)).card

theorem freeSet_subset_onceSet (p : WPair n) : freeSet p ⊆ onceSet p :=
  Finset.filter_subset _ _

/-- Distinct free indices have distinct closures. -/
theorem arrowClosure_injOn_freeSet (p : WPair n) :
    Set.InjOn (fun c => arrowClosure p {c}) (freeSet p : Set (Fin n)) := by
  intro c hc c' hc' h
  have hc' := mem_freeSet.mp hc'
  have hc := mem_freeSet.mp hc
  have : c' ∈ arrowClosure p {c} := by
    simp only at h
    rw [h]; exact subset_arrowClosure p _ (Finset.mem_singleton_self c')
  exact (hc.2 c' hc'.1 this).symm

/-! ### The conditions on `U` -/

/-- The condition on the outer part `(m₁'', m₂'')`: `m₁'' ∈ 𝓗_{k,n}(k - |U|)` and the set of
high indices of `m₂''` is the complement of `U`. -/
def OuterFree (n k : ℕ) (U : Finset (Fin n)) (x : WPair n) : Prop :=
  x.1.length + U.card = k ∧ (highs x.2).toFinset = highAll n k \ U

/-- The pairs `(m₁, m₂)` that arise from `U`, `(m₁'', m₂'')` and a pair `(m₁', m₂')` counted in
`f_U(r, s)`. -/
def FromU (n k : ℕ) (U : Finset (Fin n)) (r s : ℕ) (p : WPair n) : Prop :=
  IsClosedFor p U ∧ OuterFree n k U (outer U p) ∧ inner U p ∈ fPairs n k U r s

theorem mem_fPairs {k : ℕ} {U : Finset (Fin n)} {r s : ℕ} {y : WPair n} :
    y ∈ fPairs n k U r s ↔ (y.1.length = r ∧ IsHWord k y.1) ∧ (y.2.length = s ∧ IsHWord k y.2) ∧
      highSet y = U ∧ arrowClosure y (onceSet y) = U := by
  rw [fPairs, Finset.mem_filter, Finset.mem_product, mem_HSet, mem_HSet, and_assoc]

/-- The pairs arising from `U` and a pair counted in `f_U(|U| - 1, |U|)` are the pairs of the
second kind with `U` the closure of a free high index. -/
theorem fromU_two_iff {k : ℕ} (hk : 1 ≤ k) {p : WPair n} (h1 : IsHWord k p.1)
    (h2 : IsHWord k p.2) {U : Finset (Fin n)} (hU : U.Nonempty) :
    FromU n k U (U.card - 1) U.card p ↔
      (p.1.length = k - 1 ∧ p.2.length = n - k ∧ highSet p = highAll n k) ∧
        ∃ c ∈ freeSet p, arrowClosure p {c} = U := by
  unfold FromU OuterFree
  rw [mem_fPairs, highSet_inner, onceSet_inner]
  simp only [outer_fst, outer_snd, inner_fst, inner_snd, length_filter_inV h1,
    length_filter_inV h2, length_filter_outV h1, highs_toFinset_outV]
  set A1 := (highs p.1).toFinset
  set A2 := (highs p.2).toFinset
  set H := highAll n k
  have hA1 : A1 ⊆ H := h1.highs_subset
  have hA2 : A2 ⊆ H := h2.highs_subset
  have hl1 : p.1.length = A1.card := h1.length_eq_card
  have hl2 : p.2.length = A2.card := h2.length_eq_card
  have hmo : ∀ d, d ∈ onceSet p ↔ (d ∈ A1 ∧ d ∉ A2) ∨ (d ∉ A1 ∧ d ∈ A2) :=
    fun d => mem_onceSet'
  have hUc : 1 ≤ U.card := Finset.card_pos.mpr hU
  have hs1 := Finset.card_sdiff_add_card_inter A1 U
  have hsU := Finset.card_sdiff_add_card_inter U A1
  have hcomm : U ∩ A1 = A1 ∩ U := Finset.inter_comm _ _
  constructor
  · rintro ⟨hcl, ⟨ho1, ho2⟩, ⟨hi1, -⟩, ⟨hi2, -⟩, -, hcli⟩
    have hUA2 : U ⊆ A2 := by
      have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := A2) (s₂ := U))
        hi2.ge
      rw [← this]; exact Finset.inter_subset_left
    have hA2H : A2 = H := by
      refine Finset.Subset.antisymm hA2 fun c hc => ?_
      by_cases hcU : c ∈ U
      · exact hUA2 hcU
      · have : c ∈ H \ U := Finset.mem_sdiff.mpr ⟨hc, hcU⟩
        rw [← ho2] at this
        exact (Finset.mem_sdiff.mp this).1
    have hUH : U ⊆ H := hA2H ▸ hUA2
    have hcard : (U \ A1).card = 1 := by rw [hcomm] at hsU; omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    have honce : onceSet p ∩ U = U \ A1 := by
      ext d
      rw [Finset.mem_inter, mem_onceSet', Finset.mem_sdiff]
      constructor
      · rintro ⟨h | h, hd⟩
        · exact absurd (hUA2 hd) h.2
        · exact ⟨hd, h.1⟩
      · rintro ⟨hd, hd1⟩; exact ⟨Or.inr ⟨hd1, hUA2 hd⟩, hd⟩
    rw [honce, hc] at hcli
    have hcU : c ∈ U := by
      have : c ∈ U \ A1 := hc ▸ Finset.mem_singleton_self c
      exact (Finset.mem_sdiff.mp this).1
    have hcl' : arrowClosure p {c} = U := by
      rw [← arrowClosure_inner hcl (Finset.singleton_subset_iff.mpr hcU)]; exact hcli
    refine ⟨⟨?_, ?_, ?_⟩, c, ?_, hcl'⟩
    · omega
    · rw [hl2, hA2H, card_highAll]
    · rw [highSet_eq_union]
      exact Finset.Subset.antisymm (Finset.union_subset hA1 hA2) (hA2H ▸ Finset.subset_union_right)
    · rw [mem_freeSet]
      have hco : c ∈ onceSet p ∩ U := by rw [honce, hc]; exact Finset.mem_singleton_self c
      refine ⟨(Finset.mem_inter.mp hco).1, fun d hd hdU => ?_⟩
      rw [hcl'] at hdU
      have : d ∈ onceSet p ∩ U := Finset.mem_inter.mpr ⟨hd, hdU⟩
      rw [honce, hc] at this
      exact Finset.mem_singleton.mp this
  · rintro ⟨⟨hp1, hp2, hhs⟩, c, hc, hcl⟩
    have hA2H : A2 = H := Finset.eq_of_subset_of_card_le hA2 (by rw [card_highAll]; omega)
    rw [mem_freeSet] at hc
    have hcH : c ∈ highSet p := onceSet_subset_highSet p hc.1
    have hUH : U ⊆ H := by
      rw [← hcl, ← hhs]
      exact arrowClosure_subset_highSet (Finset.singleton_subset_iff.mpr hcH)
    have hcU : c ∈ U := hcl ▸ subset_arrowClosure p _ (Finset.mem_singleton_self c)
    have honce : U \ A1 = {c} := by
      ext d
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hd1⟩
        have hdo : d ∈ onceSet p := by
          rw [hmo]; exact Or.inr ⟨hd1, hA2H ▸ hUH hd⟩
        exact hc.2 d hdo (hcl ▸ hd)
      · rintro rfl
        refine ⟨hcU, fun h => ?_⟩
        have := hc.1
        rw [hmo] at this
        rcases this with h' | h'
        · exact h'.2 (hA2H ▸ hUH hcU)
        · exact h'.1 h
    have honce' : onceSet p ∩ U = {c} := by
      ext d
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hdU⟩; exact hc.2 d hd (hcl ▸ hdU)
      · rintro rfl; exact ⟨hc.1, hcU⟩
    have hcard : (U \ A1).card = 1 := by rw [honce]; rfl
    rw [hcomm] at hsU
    refine ⟨hcl ▸ arrowClosure_isClosedFor p _, ⟨?_, ?_⟩, ⟨?_, h1.filter _⟩, ⟨?_, h2.filter _⟩,
      ?_, ?_⟩
    · omega
    · rw [hA2H]
    · omega
    · rw [hA2H, Finset.inter_eq_right.mpr hUH]
    · rw [highSet_eq_union] at hhs
      rw [hhs, Finset.inter_eq_right.mpr hUH]
    · rw [honce', arrowClosure_inner (hcl ▸ arrowClosure_isClosedFor p _)
        (Finset.singleton_subset_iff.mpr hcU), hcl]

/-- The pairs arising from `U` and a pair counted in `f_U(|U|, |U| - 1)` are the pairs of the
first kind with `U` the closure of a free high index occurring in `m₁`. -/
theorem fromU_one_iff {k : ℕ} {p : WPair n} (h1 : IsHWord k p.1)
    (h2 : IsHWord k p.2) {U : Finset (Fin n)} (hU : U.Nonempty) :
    FromU n k U U.card (U.card - 1) p ↔
      (p.1.length = k ∧ p.2.length = n - k - 1 ∧ highSet p = highAll n k) ∧
        ∃ c ∈ freeSet p, c ∈ highs p.1 ∧ arrowClosure p {c} = U := by
  unfold FromU OuterFree
  rw [mem_fPairs, highSet_inner, onceSet_inner]
  simp only [outer_fst, outer_snd, inner_fst, inner_snd, length_filter_inV h1,
    length_filter_inV h2, length_filter_outV h1, highs_toFinset_outV]
  set A1 := (highs p.1).toFinset
  set A2 := (highs p.2).toFinset
  set H := highAll n k
  have hA1 : A1 ⊆ H := h1.highs_subset
  have hA2 : A2 ⊆ H := h2.highs_subset
  have hl1 : p.1.length = A1.card := h1.length_eq_card
  have hl2 : p.2.length = A2.card := h2.length_eq_card
  have hmo : ∀ d, d ∈ onceSet p ↔ (d ∈ A1 ∧ d ∉ A2) ∨ (d ∉ A1 ∧ d ∈ A2) :=
    fun d => mem_onceSet'
  have hUc : 1 ≤ U.card := Finset.card_pos.mpr hU
  have hs1 := Finset.card_sdiff_add_card_inter A1 U
  have hsU := Finset.card_sdiff_add_card_inter U A2
  have hcomm : U ∩ A2 = A2 ∩ U := Finset.inter_comm _ _
  constructor
  · rintro ⟨hcl, ⟨ho1, ho2⟩, ⟨hi1, -⟩, ⟨hi2, -⟩, hhi, hcli⟩
    have hUA1 : U ⊆ A1 := by
      have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := A1) (s₂ := U))
        hi1.ge
      rw [← this]; exact Finset.inter_subset_left
    have hUH : U ⊆ H := hUA1.trans hA1
    have hcard : (U \ A2).card = 1 := by rw [hcomm] at hsU; omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    have hcU : c ∈ U ∧ c ∉ A2 := by
      have : c ∈ U \ A2 := hc ▸ Finset.mem_singleton_self c
      exact Finset.mem_sdiff.mp this
    have hA2H : A2 = H.erase c := by
      ext d
      rw [Finset.mem_erase]
      constructor
      · intro hd
        exact ⟨fun h => hcU.2 (h ▸ hd), hA2 hd⟩
      · rintro ⟨hdc, hd⟩
        by_cases hdU : d ∈ U
        · by_contra hd2
          have : d ∈ U \ A2 := Finset.mem_sdiff.mpr ⟨hdU, hd2⟩
          rw [hc] at this
          exact hdc (Finset.mem_singleton.mp this)
        · have : d ∈ H \ U := Finset.mem_sdiff.mpr ⟨hd, hdU⟩
          rw [← ho2] at this
          exact (Finset.mem_sdiff.mp this).1
    have honce : onceSet p ∩ U = U \ A2 := by
      ext d
      rw [Finset.mem_inter, mem_onceSet', Finset.mem_sdiff]
      constructor
      · rintro ⟨h | h, hd⟩
        · exact ⟨hd, h.2⟩
        · exact absurd (hUA1 hd) h.1
      · rintro ⟨hd, hd2⟩; exact ⟨Or.inl ⟨hUA1 hd, hd2⟩, hd⟩
    rw [honce, hc] at hcli
    have hcl' : arrowClosure p {c} = U := by
      rw [← arrowClosure_inner hcl (Finset.singleton_subset_iff.mpr hcU.1)]; exact hcli
    refine ⟨⟨?_, ?_, ?_⟩, c, ?_, List.mem_toFinset.mp (hUA1 hcU.1), hcl'⟩
    · omega
    · rw [hl2, hA2H, Finset.card_erase_of_mem (hUH hcU.1), card_highAll]
    · rw [highSet_eq_union]
      refine Finset.Subset.antisymm (Finset.union_subset hA1 hA2) fun d hd => ?_
      by_cases hdc : d = c
      · exact Finset.mem_union_left _ (hUA1 (hdc ▸ hcU.1))
      · exact Finset.mem_union_right _
          (show d ∈ A2 by rw [hA2H]; exact Finset.mem_erase.mpr ⟨hdc, hd⟩)
    · rw [mem_freeSet]
      have hco : c ∈ onceSet p ∩ U := by rw [honce, hc]; exact Finset.mem_singleton_self c
      refine ⟨(Finset.mem_inter.mp hco).1, fun d hd hdU => ?_⟩
      rw [hcl'] at hdU
      have : d ∈ onceSet p ∩ U := Finset.mem_inter.mpr ⟨hd, hdU⟩
      rw [honce, hc] at this
      exact Finset.mem_singleton.mp this
  · rintro ⟨⟨hp1, hp2, hhs⟩, c, hc, hc1, hcl⟩
    rw [mem_freeSet] at hc
    have hcA1 : c ∈ A1 := List.mem_toFinset.mpr hc1
    have hcA2 : c ∉ A2 := by
      have := hc.1
      rw [hmo] at this
      rcases this with h | h
      · exact h.2
      · exact absurd hcA1 h.1
    have hcH : c ∈ H := hA1 hcA1
    have hA2H : A2 = H.erase c := by
      refine Finset.eq_of_subset_of_card_le (fun d hd => Finset.mem_erase.mpr
        ⟨fun h => hcA2 (h ▸ hd), hA2 hd⟩) ?_
      rw [Finset.card_erase_of_mem hcH, card_highAll]; omega
    have hUH : U ⊆ H := by
      rw [← hcl, ← hhs]
      exact arrowClosure_subset_highSet
        (Finset.singleton_subset_iff.mpr (onceSet_subset_highSet p hc.1))
    have hcU : c ∈ U := hcl ▸ subset_arrowClosure p _ (Finset.mem_singleton_self c)
    have hU1 : U ⊆ A1 := by
      intro d hd
      by_cases hdc : d = c
      · exact hdc ▸ hcA1
      · have hnot : d ∉ onceSet p := fun h => hdc (hc.2 d h (hcl ▸ hd))
        have hdH : d ∈ A1 ∪ A2 := by rw [← highSet_eq_union, hhs]; exact hUH hd
        rw [hmo] at hnot
        rcases Finset.mem_union.mp hdH with h | h
        · exact h
        · by_contra h'
          exact hnot (Or.inr ⟨h', h⟩)
    have honce' : onceSet p ∩ U = {c} := by
      ext d
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hdU⟩; exact hc.2 d hd (hcl ▸ hdU)
      · rintro rfl; exact ⟨hc.1, hcU⟩
    have hA2U : A2 ∩ U = U.erase c := by
      ext d
      rw [Finset.mem_inter, Finset.mem_erase, hA2H, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hdc, -⟩, hd⟩; exact ⟨hdc, hd⟩
      · rintro ⟨hdc, hd⟩; exact ⟨⟨hdc, hUH hd⟩, hd⟩
    refine ⟨hcl ▸ arrowClosure_isClosedFor p _, ⟨?_, ?_⟩, ⟨?_, h1.filter _⟩, ⟨?_, h2.filter _⟩,
      ?_, ?_⟩
    · rw [Finset.inter_eq_right.mpr hU1] at hs1; omega
    · ext d
      rw [Finset.mem_sdiff, Finset.mem_sdiff, hA2H, Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, hd⟩, hdU⟩; exact ⟨hd, hdU⟩
      · rintro ⟨hd, hdU⟩; exact ⟨⟨fun h => hdU (h ▸ hcU), hd⟩, hdU⟩
    · rw [Finset.inter_eq_right.mpr hU1]
    · rw [hA2U, Finset.card_erase_of_mem hcU]
    · rw [highSet_eq_union] at hhs
      rw [hhs, Finset.inter_eq_right.mpr hUH]
    · rw [honce', arrowClosure_inner (hcl ▸ arrowClosure_isClosedFor p _)
        (Finset.singleton_subset_iff.mpr hcU), hcl]

/-! ### Summing over `U` -/

/-- The nonempty sets of high indices. -/
noncomputable def highSubsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (highAll n k).powerset.filter Finset.Nonempty

/-- The outer pairs `(m₁'', m₂'')` for `U`. -/
noncomputable def outerPairs (n k : ℕ) (U : Finset (Fin n)) : Finset (WPair n) :=
  (HPairs n k).filter fun x => (∀ c ∈ highs x.1, c ∉ U) ∧ (∀ c ∈ highs x.2, c ∉ U) ∧
    OuterFree n k U x

theorem filter_eq_of_iff {α : Type*} {s t : Finset α} {p : α → Prop} {inst : DecidablePred p}
    (h : ∀ a, a ∈ t ↔ a ∈ s ∧ p a) : @Finset.filter α p inst s = t := by
  ext a; rw [Finset.mem_filter, h]

theorem sum_filter_comm {α β M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (c : α → β → Prop) (f : β → M) :
    ∑ a ∈ s, ∑ b ∈ t.filter (c a), f b = ∑ b ∈ t, (s.filter fun a => c a b).card • f b := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const]

/-- `Σ_U Σ_{m₁'', m₂''} m₁'' f_U(r_U, s_U) m₂''` is the sum of `m₁ m₂` over all pairs, each
counted once for each `U` from which it arises. -/
theorem sum_outer_fU (R : Type*) [CommRing R] (k : ℕ) (r s : Finset (Fin n) → ℕ) :
    ∑ U ∈ highSubsets n k, ∑ x ∈ outerPairs n k U,
        mono R x.1 * fU R n k U (r U) (s U) * mono R x.2 =
      ∑ p ∈ HPairs n k, ((highSubsets n k).filter fun U => FromU n k U (r U) (s U) p).card •
        (mono R p.1 * mono R p.2) := by
  rw [← sum_filter_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  have key := sum_closed_decomp k U (OuterFree n k U) (· ∈ fPairs n k U (r U) (s U))
    (fun x y => mono R x.1 * (mono R y.1 * mono R y.2) * mono R x.2)
  refine Eq.trans ?_ (key.symm.trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [fU, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (filter_eq_of_iff fun y => ?_).symm fun _ _ => rfl
    rw [mem_HPairs]
    constructor
    · intro hy
      have hy' := mem_fPairs.mp hy
      refine ⟨⟨hy'.1.2, hy'.2.1.2⟩, fun c hc => ?_, fun c hc => ?_, hy⟩
      · rw [← hy'.2.2.1, mem_highSet]; exact Or.inl hc
      · rw [← hy'.2.2.1, mem_highSet]; exact Or.inr hc
    · exact fun h => h.2.2.2
  · refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter, FromU]
    · rw [Finset.mem_filter, mem_HPairs] at hp
      exact (mono_closed R hp.1.1 hp.1.2 hp.2.1).symm

/-! ### (A.2) -/

theorem card_fromU_two {k : ℕ} (hk : 1 ≤ k) {p : WPair n} (h1 : IsHWord k p.1)
    (h2 : IsHWord k p.2) :
    ((highSubsets n k).filter fun U => FromU n k U (U.card - 1) U.card p).card =
      if p ∈ kindTwo n k then eFree p else 0 := by
  have hkind : p ∈ kindTwo n k ↔
      p.1.length = k - 1 ∧ p.2.length = n - k ∧ highSet p = highAll n k := by
    rw [kindTwo, Finset.mem_filter, Finset.mem_product, mem_HSet, mem_HSet]
    tauto
  split_ifs with hp
  · rw [eFree, ← Finset.card_image_of_injOn (arrowClosure_injOn_freeSet p)]
    congr 1
    ext U
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hU, h⟩
      have hU' := (Finset.mem_filter.mp hU).2
      obtain ⟨-, c, hc, rfl⟩ := (fromU_two_iff hk h1 h2 hU').mp h
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      have hcH : c ∈ highSet p := onceSet_subset_highSet p (freeSet_subset_onceSet p hc)
      have hne : (arrowClosure p {c}).Nonempty :=
        ⟨c, subset_arrowClosure p _ (Finset.mem_singleton_self c)⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hne⟩,
        (fromU_two_iff hk h1 h2 hne).mpr ⟨hkind.mp hp, c, hc, rfl⟩⟩
      rw [← (hkind.mp hp).2.2]
      exact arrowClosure_subset_highSet (Finset.singleton_subset_iff.mpr hcH)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro U hU h
    exact hp (hkind.mpr ((fromU_two_iff hk h1 h2 (Finset.mem_filter.mp hU).2).mp h).1)

theorem card_fromU_one {k : ℕ} {p : WPair n} (h1 : IsHWord k p.1) (h2 : IsHWord k p.2) :
    ((highSubsets n k).filter fun U => FromU n k U U.card (U.card - 1) p).card =
      if p ∈ kindOne n k then epsFree p else 0 := by
  have hkind : p ∈ kindOne n k ↔
      p.1.length = k ∧ p.2.length = n - k - 1 ∧ highSet p = highAll n k := by
    rw [kindOne, Finset.mem_filter, Finset.mem_product, mem_HSet, mem_HSet]
    tauto
  split_ifs with hp
  · rw [epsFree, ← Finset.card_image_of_injOn ((arrowClosure_injOn_freeSet p).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    congr 1
    ext U
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hU, h⟩
      have hU' := (Finset.mem_filter.mp hU).2
      obtain ⟨-, c, hc, hc1, rfl⟩ := (fromU_one_iff h1 h2 hU').mp h
      exact ⟨c, Finset.mem_filter.mpr ⟨hc, hc1⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      rw [Finset.mem_filter] at hc
      have hcH : c ∈ highSet p := onceSet_subset_highSet p (freeSet_subset_onceSet p hc.1)
      have hne : (arrowClosure p {c}).Nonempty :=
        ⟨c, subset_arrowClosure p _ (Finset.mem_singleton_self c)⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hne⟩,
        (fromU_one_iff h1 h2 hne).mpr ⟨hkind.mp hp, c, hc.1, hc.2, rfl⟩⟩
      rw [← (hkind.mp hp).2.2]
      exact arrowClosure_subset_highSet (Finset.singleton_subset_iff.mpr hcH)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro U hU h
    exact hp (hkind.mpr ((fromU_one_iff h1 h2 (Finset.mem_filter.mp hU).2).mp h).1)

theorem kindOne_subset (n k : ℕ) : kindOne n k ⊆ HPairs n k := by
  intro p hp
  rw [kindOne, Finset.mem_filter, Finset.mem_product, mem_HSet, mem_HSet] at hp
  exact mem_HPairs.mpr ⟨hp.1.1.2, hp.1.2.2⟩

theorem kindTwo_subset (n k : ℕ) : kindTwo n k ⊆ HPairs n k := by
  intro p hp
  rw [kindTwo, Finset.mem_filter, Finset.mem_product, mem_HSet, mem_HSet] at hp
  exact mem_HPairs.mpr ⟨hp.1.1.2, hp.1.2.2⟩

/-- The sum of `e(m₁, m₂) m₁ m₂` over the pairs of the second kind equals the sum of
`ε(m₁, m₂) m₁ m₂` over the pairs of the first kind. -/
theorem sum_eFree_eq_sum_epsFree (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ∑ p ∈ kindTwo n k, eFree p • (mono R p.1 * mono R p.2) =
      ∑ p ∈ kindOne n k, epsFree p • (mono R p.1 * mono R p.2) := by
  have h2 := sum_outer_fU (n := n) R k (fun U => U.card - 1) (fun U => U.card)
  have h1 := sum_outer_fU (n := n) R k (fun U => U.card) (fun U => U.card - 1)
  have hswap : ∀ U : Finset (Fin n),
      fU R n k U (U.card - 1) U.card = fU R n k U U.card (U.card - 1) :=
    fun U => lem_swap R hk hkn U _ _
  simp_rw [hswap] at h2
  rw [h2] at h1
  have e2 : ∑ p ∈ HPairs n k, ((highSubsets n k).filter fun U =>
      FromU n k U (U.card - 1) U.card p).card • (mono R p.1 * mono R p.2) =
      ∑ p ∈ kindTwo n k, eFree p • (mono R p.1 * mono R p.2) := by
    rw [← Finset.sum_subset (kindTwo_subset n k)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := mem_HPairs.mp (kindTwo_subset n k hp)
      rw [card_fromU_two hk hp'.1 hp'.2]
      simp only [hp, ite_true]
    · intro p hp hp2
      have hp' := mem_HPairs.mp hp
      rw [card_fromU_two hk hp'.1 hp'.2]
      simp only [hp2, ite_false, zero_smul]
  have e1 : ∑ p ∈ HPairs n k, ((highSubsets n k).filter fun U =>
      FromU n k U U.card (U.card - 1) p).card • (mono R p.1 * mono R p.2) =
      ∑ p ∈ kindOne n k, epsFree p • (mono R p.1 * mono R p.2) := by
    rw [← Finset.sum_subset (kindOne_subset n k)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := mem_HPairs.mp (kindOne_subset n k hp)
      rw [card_fromU_one hp'.1 hp'.2]
      simp only [hp, ite_true]
    · intro p hp hp1
      have hp' := mem_HPairs.mp hp
      rw [card_fromU_one hp'.1 hp'.2]
      simp only [hp1, ite_false, zero_smul]
  rw [← e1, ← e2]
  exact h1

/-- The projection of `h_r h_s` onto the span of the words in which every high index occurs is the
sum of `m₁ m₂` over the pairs `(m₁, m₂) ∈ 𝓗_{k,n}(r) × 𝓗_{k,n}(s)` in which every high index
occurs. -/
theorem prHigh_hTheta_mul (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (r s : ℕ) :
    prHigh R k (highAll n k) (hTheta R n k r * hTheta R n k s) =
      ∑ p ∈ (HSet n k r ×ˢ HSet n k s).filter (fun p => highSet p = highAll n k),
        mono R p.1 * mono R p.2 := by
  rw [hTheta_mul_eq_sum R hk hkn, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_product, mem_HSet, mem_HSet] at hp
  exact prHigh_pair R _ hp.1.2 hp.2.2

/-- (A.2): `z = Σ (1 - ε(m₁, m₂)) m₁ m₂ + Σ (e(m₁, m₂) - 1) m₁ m₂`, the first sum over the pairs
of the first kind and the second over the pairs of the second kind, where `z` is the projection of
`h_k h_a - h_{k-1} h_{a+1}` (`a = n - k - 1`) onto the span of the words in which every high index
occurs. -/
theorem eq_free_prHigh (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    prHigh R k (highAll n k)
        (hTheta R n k k * hTheta R n k (n - k - 1) - hTheta R n k (k - 1) * hTheta R n k (n - k)) =
      ∑ p ∈ kindOne n k, ((1 : ℤ) - epsFree p) • (mono R p.1 * mono R p.2) +
        ∑ p ∈ kindTwo n k, ((eFree p : ℤ) - 1) • (mono R p.1 * mono R p.2) := by
  have key := sum_eFree_eq_sum_epsFree R hk hkn
  rw [map_sub, prHigh_hTheta_mul R hk hkn, prHigh_hTheta_mul R hk hkn]
  simp only [sub_smul, one_smul, natCast_zsmul, Finset.sum_sub_distrib, key]
  rw [kindOne, kindTwo]
  abel

end FKNonneg
