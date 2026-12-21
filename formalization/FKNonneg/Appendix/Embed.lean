import FKNonneg.Appendix.Grading
import FKNonneg.Pieri.Complete
import FKNonneg.Algebra.Relabel

/-!
# The components `pr_{ρ_S}(h_r h_s)` in the proof of Theorem A.1

Fix `1 ≤ k < n` and write `h_r = h_r(θ_1, …, θ_k) ∈ E_n`. For `S ⊆ [n]`, let `ρ_S` be the set
partition whose parts are `S` and the sets `{i}` with `i ∉ S` (`rhoIn S`). This file computes
`pr_{ρ_S}(h_r h_s)`, as at the end of the proof of Theorem A.1. The paper states the computation
for `pr_{ρ_S}(s_λ(θ_1, …, θ_k))` with `λ` a partition with at most two parts. By (2.2), `s_λ` is an
integer linear combination of products `h_a h_b`, so that statement follows from the one here by
linearity.

Put `n' = |S|` and `k' = |S ∩ [k]|`, let `ι : S → [n']` be the increasing bijection, and let
`ι^* : E_{n'} → E_n` be the algebra homomorphism with `ι^*([ι(i) ι(i')]) = [i i']` for `i < i'`
in `S` (`embSub`). It is well defined since `ι⁻¹` (`S.orderEmbOfFin rfl`) is increasing. It maps the
monomial of a word `w` to the monomial of the word `ι⁻¹(w)` obtained by applying `ι⁻¹` to all
indices (`embSub_mono`), so it maps nonnegative integer linear combinations of monomials to such
combinations (`embSub_mem_EplusNat`).

* If `|S| ≤ 1`, then `pr_{ρ_S}(h_r h_s)` is `1` for `r = s = 0` and `0` otherwise
  (`prRho_rhoIn_hTheta_mul_of_card_le_one`), since the only word `m` with `Π(m) = ρ_S` is the
  empty word.
* If `|S| ≥ 2` and `k' = 0` or `k' = n'`, then `pr_{ρ_S}(h_r h_s) = 0`
  (`prRho_rhoIn_hTheta_mul_eq_zero`). Every letter of a word `m` with `Π(m) = ρ_S` has both
  indices in `S` (`mem_of_compRel_eq_rhoIn`), every letter of a word in `𝓗_{k,n}(r)` has one index
  in `[k]` and one outside, and `m` is not empty since `S` has two elements.
* If `1 ≤ k' < n'`, then `pr_{ρ_S}(h_r h_s)` is the image under `ι^*` of the connected part of
  `h_r(θ_1, …, θ_{k'}) h_s(θ_1, …, θ_{k'}) ∈ E_{n'}` (`prRho_rhoIn_hTheta_mul`). The map
  `w ↦ ι⁻¹(w)` sends `𝓗_{k',n'}(r)` bijectively onto the set of words in `𝓗_{k,n}(r)` with all
  indices in `S` (`isHWord_map_embSubGen_iff`, `exists_map_embSubGen`), and a word `w` of
  `E_{n'}` is connected if and only if `Π(ι⁻¹(w)) = ρ_S` (`compRel_map_embSubGen_eq_rhoIn_iff`).
  Corollary 2.2, applied in `E_{n'}` and in `E_n`, writes both sides as sums over pairs of such
  words.

Indices are 0-based, so `[k]` is `{i | i < k}` and `k' = |{i ∈ S | i < k}|`. The hypotheses
`1 ≤ k' < n'` imply `1 ≤ k < n`.
-/

namespace FKNonneg

open FKAlg
open scoped Classical

variable {n : ℕ}

/-! ### The map `ι^* : E_{|S|} → E_n` -/

/-- The letter `[ι⁻¹(i) ι⁻¹(i')]` of `E_n` for a letter `[i i']` of `E_{|S|}`. -/
def embSubGen (S : Finset (Fin n)) (a : Gen S.card) : Gen n :=
  ⟨(S.orderEmbOfFin rfl a.1.1, S.orderEmbOfFin rfl a.1.2), (S.orderEmbOfFin rfl).strictMono a.2⟩

/-- Distinct letters of `E_{|S|}` give distinct letters of `E_n`. -/
theorem embSubGen_injective (S : Finset (Fin n)) : Function.Injective (embSubGen S) := by
  intro a b h
  have h1 : S.orderEmbOfFin rfl a.1.1 = S.orderEmbOfFin rfl b.1.1 :=
    congrArg (fun c : Gen n => c.1.1) h
  have h2 : S.orderEmbOfFin rfl a.1.2 = S.orderEmbOfFin rfl b.1.2 :=
    congrArg (fun c : Gen n => c.1.2) h
  exact Subtype.ext (Prod.ext ((S.orderEmbOfFin rfl).injective h1)
    ((S.orderEmbOfFin rfl).injective h2))

/-- `ι^* : E_{|S|} → E_n`, `[ι(i) ι(i')] ↦ [i i']`, with `ι⁻¹ = S.orderEmbOfFin rfl`. -/
noncomputable def embSub (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n)) :
    FKAlg R S.card →ₐ[R] FKAlg R n :=
  liftBr (isBrFamily_comp (isBrFamily_br R (n := n)) (S.orderEmbOfFin rfl).injective)

/-- `ι^*([i i']) = [ι⁻¹(i) ι⁻¹(i')]` for all `i, i'`. -/
theorem embSub_br (R : Type*) [CommRing R] (S : Finset (Fin n)) (i j : Fin S.card) :
    embSub R S (br R i j) = br R (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j) :=
  liftBr_br R _ i j

/-- `ι^*` maps each generator of `E_{|S|}` to a generator of `E_n`. -/
theorem embSub_gen (R : Type*) [CommRing R] (S : Finset (Fin n)) (a : Gen S.card) :
    embSub R S (gen R a) = gen R (embSubGen S a) := by
  rw [gen_eq_br, embSub_br, gen_eq_br]
  rfl

/-- `ι^*` maps the monomial of a word `w` to the monomial of `ι⁻¹(w)`. -/
theorem embSub_mono (R : Type*) [CommRing R] (S : Finset (Fin n)) (w : List (Gen S.card)) :
    embSub R S (mono R w) = mono R (w.map (embSubGen S)) := by
  induction w with
  | nil => rw [List.map_nil, mono_nil, mono_nil, map_one]
  | cons a w ih => rw [List.map_cons, mono_cons, mono_cons, map_mul, embSub_gen, ih]

/-- `ι^*` maps nonnegative integer combinations of monomials to such combinations. -/
theorem embSub_mem_EplusNat (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n))
    {x : FKAlg R S.card} (hx : x ∈ EplusNat R S.card) : embSub R S x ∈ EplusNat R n :=
  EplusNat_map_of_gen R (embSub R S) (fun a => Or.inr ⟨_, embSub_gen R S a⟩) hx

/-! ### Words with all indices in `S` -/

/-- A word of `E_n` all of whose letters have both indices in `S` is `ι⁻¹(w)` for a word `w` of
`E_{|S|}`. -/
theorem exists_map_embSubGen (S : Finset (Fin n)) {w : List (Gen n)}
    (h : ∀ a ∈ w, a.1.1 ∈ S ∧ a.1.2 ∈ S) : ∃ w' : List (Gen S.card), w'.map (embSubGen S) = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨w', hw'⟩ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    obtain ⟨h1, h2⟩ := h a (by simp)
    have r1 : a.1.1 ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact h1
    have r2 : a.1.2 ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact h2
    obtain ⟨i, hi⟩ := r1
    obtain ⟨j, hj⟩ := r2
    have hij : i < j := (S.orderEmbOfFin rfl).lt_iff_lt.mp (by rw [hi, hj]; exact a.2)
    refine ⟨⟨(i, j), hij⟩ :: w', ?_⟩
    rw [List.map_cons, hw']
    exact congrArg (· :: w) (Subtype.ext (Prod.ext hi hj))

/-- `ι⁻¹(i) < k` if and only if `i < k'`, where `k' = |{i ∈ S | i < k}|`: `ι⁻¹` is increasing and
exactly `k'` of its values are less than `k`. -/
theorem orderEmbOfFin_lt_iff_lt_card (S : Finset (Fin n)) (k : ℕ) (i : Fin S.card) :
    ((S.orderEmbOfFin rfl i : Fin n) : ℕ) < k ↔
      (i : ℕ) < (S.filter fun x : Fin n => (x : ℕ) < k).card := by
  set e := S.orderEmbOfFin rfl
  set T := Finset.univ.filter fun j : Fin S.card => ((e j : Fin n) : ℕ) < k with hT
  have hcard : T.card = (S.filter fun x : Fin n => (x : ℕ) < k).card := by
    calc T.card = (T.image e).card := (Finset.card_image_of_injective _ e.injective).symm
      _ = ((Finset.univ.image e).filter fun x : Fin n => (x : ℕ) < k).card := by
        rw [hT, Finset.filter_image]
      _ = _ := congrArg (fun X : Finset (Fin n) => (X.filter fun x : Fin n => (x : ℕ) < k).card)
        (Finset.image_orderEmbOfFin_univ S rfl)
  rw [← hcard]
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ T := fun j hj => by
      have := Fin.le_def.mp (e.monotone (Finset.mem_Iic.mp hj))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hi
    by_contra hk
    have hsub : T ⊆ Finset.Iio i := fun j hj => by
      have := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Iio.mpr (e.lt_iff_lt.mp (Fin.lt_def.mpr (by omega)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- `ι⁻¹` maps `𝓗_{k',|S|}` onto the words of `𝓗_{k,n}` with all indices in `S`. -/
theorem isHWord_map_embSubGen_iff (S : Finset (Fin n)) (k : ℕ) (w : List (Gen S.card)) :
    IsHWord k (w.map (embSubGen S)) ↔ IsHWord (S.filter fun x : Fin n => (x : ℕ) < k).card w := by
  unfold IsHWord
  simp only [List.forall_mem_map, List.map_map]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun a _ => and_congr (orderEmbOfFin_lt_iff_lt_card S k a.1.1) ?_
    rw [← not_lt, ← not_lt]
    exact not_congr (orderEmbOfFin_lt_iff_lt_card S k a.1.2)
  · rw [List.pairwise_map, List.pairwise_map]
    exact List.Pairwise.iff fun a b => (S.orderEmbOfFin rfl).le_iff_le
  · rw [show (fun a : Gen n => a.1.2) ∘ embSubGen S =
        (S.orderEmbOfFin rfl) ∘ (fun a : Gen S.card => a.1.2) from rfl, ← List.map_map,
      List.nodup_map_iff (S.orderEmbOfFin rfl).injective]

/-! ### `ρ` of a word with all indices in `S` -/

/-- Two indices are related by `Π(ι⁻¹(w))` if and only if they are equal or they are
`ι⁻¹(i)` and `ι⁻¹(i')` for indices `i, i'` related by `Π(w)`. -/
theorem compRel_map_embSubGen (S : Finset (Fin n)) (w : List (Gen S.card)) (x y : Fin n) :
    compRel (w.map (embSubGen S)) x y ↔
      x = y ∨ ∃ i j, S.orderEmbOfFin rfl i = x ∧ S.orderEmbOfFin rfl j = y ∧ compRel w i j := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      obtain ⟨a, ha, rfl, rfl⟩ := hxy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact Or.inr ⟨b.1.1, b.1.2, rfl, rfl, compRel_of_mem hb⟩
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | ⟨i, j, hi, hj, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, i, hj, hi, Relation.EqvGen.symm _ _ h⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨i, j, hi, hj, h1⟩
      · exact ih2
      rcases ih2 with rfl | ⟨j', l, hj', hl, h2⟩
      · exact Or.inr ⟨i, j, hi, hj, h1⟩
      obtain rfl : j = j' := (S.orderEmbOfFin rfl).injective (hj.trans hj'.symm)
      exact Or.inr ⟨i, l, hi, hl, Relation.EqvGen.trans _ _ _ h1 h2⟩
  · rintro (rfl | ⟨i, j, rfl, rfl, h⟩)
    · exact Relation.EqvGen.refl _
    · induction h with
      | rel i j hij =>
        obtain ⟨a, ha, rfl, rfl⟩ := hij
        exact compRel_of_mem (List.mem_map_of_mem ha)
      | refl i => exact Relation.EqvGen.refl _
      | symm i j _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans i j l _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- A word `w` of `E_{|S|}` is connected if and only if `Π(ι⁻¹(w)) = ρ_S`. -/
theorem compRel_map_embSubGen_eq_rhoIn_iff (S : Finset (Fin n)) (w : List (Gen S.card)) :
    compRel (w.map (embSubGen S)) = rhoIn S ↔ IsConn w := by
  constructor
  · intro h i j
    have hij : compRel (w.map (embSubGen S)) (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j) := by
      rw [h]
      exact Or.inr ⟨Finset.orderEmbOfFin_mem S rfl i, Finset.orderEmbOfFin_mem S rfl j⟩
    rcases (compRel_map_embSubGen S w _ _).mp hij with hij | ⟨i', j', hi, hj, h'⟩
    · rw [(S.orderEmbOfFin rfl).injective hij]
      exact Relation.EqvGen.refl _
    · rw [← (S.orderEmbOfFin rfl).injective hi, ← (S.orderEmbOfFin rfl).injective hj]
      exact h'
  · intro h
    funext x y
    apply propext
    rw [compRel_map_embSubGen]
    constructor
    · rintro (rfl | ⟨i, j, rfl, rfl, -⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Finset.orderEmbOfFin_mem S rfl i, Finset.orderEmbOfFin_mem S rfl j⟩
    · rintro (rfl | ⟨hx, hy⟩)
      · exact Or.inl rfl
      · have rx : x ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        have ry : y ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hy
        obtain ⟨i, rfl⟩ := rx
        obtain ⟨j, rfl⟩ := ry
        exact Or.inr ⟨i, j, rfl, rfl, h i j⟩

/-- Every letter of a word `m` with `Π(m) = ρ_S` has both indices in `S`. -/
theorem mem_of_compRel_eq_rhoIn {S : Finset (Fin n)} {w : List (Gen n)} (h : compRel w = rhoIn S)
    {a : Gen n} (ha : a ∈ w) : a.1.1 ∈ S ∧ a.1.2 ∈ S := by
  have h1 := compRel_of_mem ha
  rw [h] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 a.2.ne
  · exact h1

/-- The only word `m` for which `Π(m)` is the partition into singletons is the empty word. -/
theorem compRel_eq_eq_iff (w : List (Gen n)) : compRel w = (· = ·) ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons a w =>
      have h1 := compRel_of_mem (List.mem_cons_self (a := a) (l := w))
      rw [h] at h1
      exact absurd h1 a.2.ne
  · rintro rfl
    funext x y
    apply propext
    constructor
    · intro h
      induction h with
      | rel x y hxy =>
        obtain ⟨a, ha, -, -⟩ := hxy
        exact absurd ha List.not_mem_nil
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl
      exact Relation.EqvGen.refl _

/-- For `|S| ≤ 1`, `ρ_S` is the partition into singletons. -/
theorem rhoIn_of_card_le_one {S : Finset (Fin n)} (hS : S.card ≤ 1) : rhoIn S = (· = ·) := by
  funext x y
  apply propext
  constructor
  · rintro (h | ⟨hx, hy⟩)
    · exact h
    · exact Finset.card_le_one.mp hS x hx y hy
  · exact Or.inl

/-- For `|S| ≥ 2`, `ρ_S` is not the partition into singletons. -/
theorem rhoIn_ne_eq {S : Finset (Fin n)} (hS : 2 ≤ S.card) : rhoIn S ≠ (· = ·) := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hS
  have : rhoIn S x y := Or.inr ⟨hx, hy⟩
  rw [h] at this
  exact hxy this

/-! ### The components `pr_{ρ_S}(h_r h_s)` -/

/-- Corollary 2.2 for products: `h_r h_s` is the sum of `m₁ m₂` over the pairs
`(m₁, m₂) ∈ 𝓗_{k,n}(r) × 𝓗_{k,n}(s)`. -/
private theorem hTheta_mul_hTheta_eq_sum (R : Type*) [CommRing R] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) (r s : ℕ) :
    hTheta R n k r * hTheta R n k s = ∑ p ∈ HSet n k r ×ˢ HSet n k s, mono R (p.1 ++ p.2) := by
  rw [pieri_complete R n k r hk hkn, pieri_complete R n k s hk hkn, Finset.sum_mul_sum,
    Finset.sum_product]
  simp only [mono_append]

/-- For `1 ≤ k' < |S|`, `pr_{ρ_S}(h_r h_s)` is the image under `ι^*` of the connected part of
`h_r(θ_1, …, θ_{k'}) h_s(θ_1, …, θ_{k'}) ∈ E_{|S|}`, where `k' = |S ∩ [k]|`. -/
theorem prRho_rhoIn_hTheta_mul (R : Type*) [CommRing R] {n k : ℕ} (S : Finset (Fin n))
    (hk1 : 1 ≤ (S.filter fun i : Fin n => (i : ℕ) < k).card)
    (hk2 : (S.filter fun i : Fin n => (i : ℕ) < k).card < S.card) (r s : ℕ) :
    prRho R (rhoIn S) (hTheta R n k r * hTheta R n k s) =
      embSub R S (connPart R
        (hTheta R S.card (S.filter fun i : Fin n => (i : ℕ) < k).card r *
          hTheta R S.card (S.filter fun i : Fin n => (i : ℕ) < k).card s)) := by
  have hk : 1 ≤ k := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hk1
    rw [Finset.mem_filter] at hx
    omega
  have hkn : k < n := by
    by_contra hkn
    have : S.filter (fun i : Fin n => (i : ℕ) < k) = S :=
      Finset.filter_true_of_mem fun x _ => by have := x.isLt; omega
    rw [this] at hk2
    exact lt_irrefl _ hk2
  rw [hTheta_mul_hTheta_eq_sum R hk hkn, hTheta_mul_hTheta_eq_sum R hk1 hk2]
  simp only [map_sum, prRho_mono, connPart_mono, apply_ite (embSub R S), map_zero, embSub_mono]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun q _ => (q.1.map (embSubGen S), q.2.map (embSubGen S))) ?_ ?_ ?_ ?_
  · rintro ⟨w1, w2⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, mem_HSet] at hq ⊢
    obtain ⟨⟨⟨hl1, hw1⟩, ⟨hl2, hw2⟩⟩, hc⟩ := hq
    refine ⟨⟨⟨by rw [List.length_map, hl1], (isHWord_map_embSubGen_iff S k w1).mpr hw1⟩,
      ⟨by rw [List.length_map, hl2], (isHWord_map_embSubGen_iff S k w2).mpr hw2⟩⟩, ?_⟩
    rw [← List.map_append, compRel_map_embSubGen_eq_rhoIn_iff]
    exact hc
  · rintro ⟨w1, w2⟩ _ ⟨w1', w2'⟩ _ h
    simp only [Prod.mk.injEq] at h
    rw [(List.map_injective_iff.mpr (embSubGen_injective S)) h.1,
      (List.map_injective_iff.mpr (embSubGen_injective S)) h.2]
  · rintro ⟨u1, u2⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_HSet] at hp
    obtain ⟨⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩⟩, hc⟩ := hp
    obtain ⟨w1, rfl⟩ := exists_map_embSubGen S fun a ha =>
      mem_of_compRel_eq_rhoIn hc (List.mem_append_left _ ha)
    obtain ⟨w2, rfl⟩ := exists_map_embSubGen S fun a ha =>
      mem_of_compRel_eq_rhoIn hc (List.mem_append_right _ ha)
    refine ⟨(w1, w2), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_HSet]
    rw [List.length_map] at hl1 hl2
    rw [← List.map_append, compRel_map_embSubGen_eq_rhoIn_iff] at hc
    exact ⟨⟨⟨hl1, (isHWord_map_embSubGen_iff S k w1).mp hu1⟩,
      ⟨hl2, (isHWord_map_embSubGen_iff S k w2).mp hu2⟩⟩, hc⟩
  · rintro ⟨w1, w2⟩ _
    rw [List.map_append]

/-- For `|S| ≥ 2` with `S ⊆ [k]` or `S ∩ [k] = ∅`, `pr_{ρ_S}(h_r h_s) = 0`. -/
theorem prRho_rhoIn_hTheta_mul_eq_zero (R : Type*) [CommRing R] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (hk' : (S.filter fun i : Fin n => (i : ℕ) < k).card = 0 ∨
      (S.filter fun i : Fin n => (i : ℕ) < k).card = S.card) (r s : ℕ) :
    prRho R (rhoIn S) (hTheta R n k r * hTheta R n k s) = 0 := by
  rw [hTheta_mul_hTheta_eq_sum R hk hkn, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [prRho_mono, ite_eq_right]
  intro hc
  rw [Finset.mem_product, mem_HSet, mem_HSet] at hp
  have hnil : p.1 ++ p.2 = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    obtain ⟨h1, h2⟩ := mem_of_compRel_eq_rhoIn hc ha
    have hH : (a.1.1 : ℕ) < k ∧ k ≤ (a.1.2 : ℕ) := by
      rcases List.mem_append.mp ha with ha | ha
      · exact hp.1.2.1 a ha
      · exact hp.2.2.1 a ha
    rcases hk' with h0 | hfull
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 h1 hH.1
    · have hSf := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) hfull.ge
      rw [← hSf, Finset.mem_filter] at h2
      omega
  rw [hnil, (compRel_eq_eq_iff []).mpr rfl] at hc
  exact rhoIn_ne_eq hS hc.symm

/-- For `|S| ≤ 1`, `pr_{ρ_S}(h_r h_s)` is `1` for `r = s = 0` and `0` otherwise. -/
theorem prRho_rhoIn_hTheta_mul_of_card_le_one (R : Type*) [CommRing R] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) (S : Finset (Fin n)) (hS : S.card ≤ 1) (r s : ℕ) :
    prRho R (rhoIn S) (hTheta R n k r * hTheta R n k s) = if r = 0 ∧ s = 0 then 1 else 0 := by
  rw [hTheta_mul_hTheta_eq_sum R hk hkn, map_sum, rhoIn_of_card_le_one hS]
  have key : ∀ p ∈ HSet n k r ×ˢ HSet n k s,
      prRho R (· = ·) (mono R (p.1 ++ p.2)) = if p = ([], []) then (1 : FKAlg R n) else 0 := by
    rintro ⟨w1, w2⟩ _
    dsimp only
    rw [prRho_mono]
    by_cases h : w1 = [] ∧ w2 = []
    · obtain ⟨rfl, rfl⟩ := h
      rw [List.nil_append, ite_eq_left ((compRel_eq_eq_iff _).mpr rfl), ite_eq_left rfl, mono_nil]
    · rw [ite_eq_right fun hc => h (List.append_eq_nil_iff.mp ((compRel_eq_eq_iff _).mp hc)),
        ite_eq_right]
      rintro ⟨⟩
      exact h ⟨rfl, rfl⟩
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  simp [Finset.mem_product, mem_HSet, IsHWord, eq_comm]

end FKNonneg
