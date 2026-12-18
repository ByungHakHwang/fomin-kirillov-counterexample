import FKNonneg.Family.Count
import FKNonneg.Family.Pairs
import FKNonneg.Pieri.Complete
import FKNonneg.Family.Deletion

/-!
# The value of `ψ ∘ δ` on products of complete homogeneous symmetric polynomials

Lemma 5.7 (`lem_evaluation`): for `r + r' = N`, `ψ(δ(h_r(θ_{[3]}) h_{r'}(θ_{[3]})))` is the
coefficient of `x^μ` in `h_{r-3}(x_U) h_{r'-5}(x_{[8]}) + h_{r-5}(x_{[8]}) h_{r'-3}(x_U)`, where
`U = [8] ∖ {6, 8}`. Only the two pairs of Table 4 with `ψ(m₁m₂) = 1` contribute.

In Lean, `N = 8 + d`, `χ t = q_{9+t} - 1`, and `hOnZ J d` is `h_d(x_J)` for an integer `d`, which
is zero for `d < 0`.
-/

open MvPolynomial

namespace FKNonneg

namespace EvalAux

/-- `m₁` of the pair of Table 4 with `r_1 = 3` and `ψ = 1`. -/
def P1m1 : List (Gen 8) := word1 [(1,5),(1,4),(1,6)]
/-- `m₂` of the pair of Table 4 with `r_1 = 3` and `ψ = 1`. -/
def P1m2 : List (Gen 8) := word1 [(2,4),(3,5),(3,7),(3,8),(3,6)]
/-- `m₁` of the pair of Table 4 with `r_1 = 5` and `ψ = 1`. -/
def P2m1 : List (Gen 8) := word1 [(2,5),(3,7),(3,8),(3,6),(3,4)]
/-- `m₂` of the pair of Table 4 with `r_1 = 5` and `ψ = 1`. -/
def P2m2 : List (Gen 8) := word1 [(1,7),(1,5),(1,4)]

theorem P1m1_mem : P1m1 ∈ HSet 8 3 3 := by
  rw [mem_HSet]; exact ⟨by decide, by decide +kernel⟩
theorem P1m2_mem : P1m2 ∈ HSet 8 3 (8 - 3) := by
  rw [mem_HSet]; exact ⟨by decide, by decide +kernel⟩
theorem P2m1_mem : P2m1 ∈ HSet 8 3 5 := by
  rw [mem_HSet]; exact ⟨by decide, by decide +kernel⟩
theorem P2m2_mem : P2m2 ∈ HSet 8 3 (8 - 5) := by
  rw [mem_HSet]; exact ⟨by decide, by decide +kernel⟩

theorem U₁_P1 : U₁ P1m1 P1m2 = Uset := by decide
theorem U₂_P1 : U₂ P1m2 = Finset.univ := by decide
theorem U₁_P2 : U₁ P2m1 P2m2 = Finset.univ := by decide
theorem U₂_P2 : U₂ P2m2 = Uset := by decide

theorem P1m1_length : P1m1.length = 3 := by decide
theorem P1m2_length : P1m2.length = 5 := by decide
theorem P2m1_length : P2m1.length = 5 := by decide
theorem P2m2_length : P2m2.length = 3 := by decide
theorem P1m1_ne_P2m1 : P1m1 ≠ P2m1 := by decide
theorem P1_mem_table : (3, P1m1, P1m2, ([2] : List (Fin 5))) ∈ Deg8.table4 := by decide
theorem P2_mem_table : (5, P2m1, P2m2, ([1] : List (Fin 5))) ∈ Deg8.table4 := by decide

/-- `ψ(m₁m₂)` for `(m₁, m₂) ∈ 𝓗_{3,8}(s) × 𝓗_{3,8}(8 - s)` (Lemma 5.6 and the last column of
Table 4). -/
theorem psi_mono_pair (R : Type*) [CommRing R] (s : ℕ) (m₁ m₂ : List (Gen 8))
    (h₁ : m₁ ∈ HSet 8 3 s) (h₂ : m₂ ∈ HSet 8 3 (8 - s)) :
    Deg8.psi R (FKAlg.mono R (m₁ ++ m₂)) =
      if (m₁ = P1m1 ∧ m₂ = P1m2) ∨ (m₁ = P2m1 ∧ m₂ = P2m2) then 1 else 0 := by
  simp only [Deg8.psi, LinearMap.sub_apply, LinearMap.add_apply, lem_pairs R s m₁ m₂ h₁ h₂]
  have hs : m₁.length = s := ((mem_HSet _).1 h₁).1
  by_cases hex : ∃ e ∈ Deg8.table4, e.1 = s ∧ e.2.1 = m₁ ∧ e.2.2.1 = m₂
  · obtain ⟨e, he, rfl, rfl, rfl⟩ := hex
    simp only [Deg8.table4, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true })
  · have hc : ∀ i : Fin 5,
        ¬ ∃ e ∈ Deg8.table4, e.1 = s ∧ e.2.1 = m₁ ∧ e.2.2.1 = m₂ ∧ i ∈ e.2.2.2 := by
      rintro i ⟨e, he, h1, h2, h3, -⟩
      exact hex ⟨e, he, h1, h2, h3⟩
    simp only [hc, ite_false]
    rw [ite_eq_right_iff.mpr]
    · simp
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact absurd ⟨_, P1_mem_table, by rw [← hs]; decide, rfl, rfl⟩ hex
    · exact absurd ⟨_, P2_mem_table, by rw [← hs]; decide, rfl, rfl⟩ hex

/-- If a word satisfies the conditions that define `𝓗_{3,N}(·)`, then the word obtained by
deleting its letters that involve `9, …, N` satisfies the conditions that define `𝓗_{3,8}(·)`. -/
theorem restrictWord_isHWord {d : ℕ} (w : List (Gen (8 + d))) (hw : IsHWord 3 w) :
    IsHWord 3 (restrictWord w) := by
  obtain ⟨hmem, hrow, hcol⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, hab⟩ := List.mem_filterMap.mp hb
    split_ifs at hab with h
    cases hab
    exact hmem a ha
  · rw [List.pairwise_map] at hrow ⊢
    refine List.Pairwise.filterMap _ (fun a a' hle b hb b' hb' => ?_) hrow
    split_ifs at hb hb'
    cases hb; cases hb'
    exact hle
  · rw [List.Nodup, List.pairwise_map] at hcol ⊢
    refine List.Pairwise.filterMap _ (fun a a' hne b hb b' hb' => ?_) hcol
    split_ifs at hb hb'
    cases hb; cases hb'
    intro heq
    exact hne (Fin.ext (by simpa [Fin.ext_iff] using heq))

/-- `p` is a lift of `(m₁, m₂)` that survives `δ` (the condition counted in `lem_count`). -/
abbrev survives {d : ℕ} (χ : Fin d → Fin 8) (m₁ m₂ : List (Gen 8))
    (p : List (Gen (8 + d)) × List (Gen (8 + d))) : Prop :=
  restrictWord p.1 = m₁ ∧ restrictWord p.2 = m₂ ∧ deltaChainWord d χ (p.1 ++ p.2) = some (m₁ ++ m₂)

/-- `ψ(δ(m̂₁m̂₂))` for `(m̂₁, m̂₂) ∈ 𝓗_{3,N}(r) × 𝓗_{3,N}(r')` with `r + r' = N`: it is `1` if the
pair is a surviving lift of one of the two pairs of Table 4 with `ψ = 1`, and `0` otherwise. -/
theorem psi_deltaChain_pair (R : Type*) [CommRing R] (d r r' : ℕ) (hr : r + r' = 8 + d)
    (χ : Fin d → Fin 8) (p : List (Gen (8 + d)) × List (Gen (8 + d)))
    (hp₁ : p.1 ∈ HSet (8 + d) 3 r) (hp₂ : p.2 ∈ HSet (8 + d) 3 r') :
    Deg8.psi R ((deltaChainWord d χ (p.1 ++ p.2)).elim 0 (FKAlg.mono R)) =
      (if survives χ P1m1 P1m2 p then 1 else 0) + (if survives χ P2m1 P2m2 p then 1 else 0) := by
  obtain hL | ⟨w₀, hL⟩ : deltaChainWord d χ (p.1 ++ p.2) = none ∨
      ∃ w₀, deltaChainWord d χ (p.1 ++ p.2) = some w₀ := by
    cases deltaChainWord d χ (p.1 ++ p.2) <;> simp
  · simp [survives, hL]
  have hw₀ := deltaChainWord_eq_some_restrictWord d χ _ w₀ hL
  have hlen := deltaChainWord_length d χ _ w₀ hL
  rw [restrictWord_append] at hw₀
  subst hw₀
  rw [mem_HSet] at hp₁ hp₂
  have h₁ : restrictWord p.1 ∈ HSet 8 3 (restrictWord p.1).length := by
    rw [mem_HSet]; exact ⟨rfl, restrictWord_isHWord _ hp₁.2⟩
  have h₂ : restrictWord p.2 ∈ HSet 8 3 (8 - (restrictWord p.1).length) := by
    rw [mem_HSet]
    refine ⟨?_, restrictWord_isHWord _ hp₂.2⟩
    simp only [List.length_append] at hlen
    omega
  simp only [hL, Option.elim, survives, Option.some.injEq]
  rw [psi_mono_pair R _ _ _ h₁ h₂]
  generalize restrictWord p.1 = m₁ at h₁ h₂ ⊢
  generalize restrictWord p.2 = m₂ at h₁ h₂ ⊢
  by_cases hA : m₁ = P1m1 ∧ m₂ = P1m2
  · obtain ⟨rfl, rfl⟩ := hA
    rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩), ite_eq_left ⟨rfl, rfl, rfl⟩,
      ite_eq_right fun h => P1m1_ne_P2m1 h.1]
    simp
  · by_cases hB : m₁ = P2m1 ∧ m₂ = P2m2
    · obtain ⟨rfl, rfl⟩ := hB
      rw [ite_eq_left (Or.inr ⟨rfl, rfl⟩), ite_eq_right fun h => P1m1_ne_P2m1 h.1.symm,
        ite_eq_left ⟨rfl, rfl, rfl⟩]
      simp
    · rw [ite_eq_right (by tauto), ite_eq_right fun h => hA ⟨h.1, h.2.1⟩,
        ite_eq_right fun h => hB ⟨h.1, h.2.1⟩]
      simp

/-- By Lemma 5.5, the number of lifts of `(m₁, m₂)` in `𝓗_{3,N}(r) × 𝓗_{3,N}(r')` that survive
`δ` is `[x^μ] h_{r-s}(x_{U₁}) h_{r'-(8-s)}(x_{U₂})`, which is `0` if `r < s` or `r' < 8 - s`. -/
theorem card_survives (d r r' : ℕ) (hr : r + r' = 8 + d) (χ : Fin d → Fin 8) (s : ℕ) (hs : s ≤ 8)
    (m₁ m₂ : List (Gen 8)) (hm₁ : m₁ ∈ HSet 8 3 s) (hm₂ : m₂ ∈ HSet 8 3 (8 - s)) :
    (((HSet (8 + d) 3 r ×ˢ HSet (8 + d) 3 r').filter (survives χ m₁ m₂)).card : ℕ) =
      (hOnZ (U₁ m₁ m₂) ((r : ℤ) - s) * hOnZ (U₂ m₂) ((r' : ℤ) - (8 - s : ℕ))).coeff (muVec χ) := by
  by_cases hrs : s ≤ r ∧ 8 - s ≤ r'
  · obtain ⟨d₁, rfl⟩ : ∃ d₁, r = s + d₁ := ⟨r - s, by omega⟩
    obtain ⟨d₂, rfl⟩ : ∃ d₂, r' = 8 - s + d₂ := ⟨r' - (8 - s), by omega⟩
    have h1 : ((s + d₁ : ℕ) : ℤ) - s = (d₁ : ℕ) := by push_cast; ring
    have h2 : ((8 - s + d₂ : ℕ) : ℤ) - (8 - s : ℕ) = (d₂ : ℕ) := by push_cast; ring
    rw [h1, h2, hOnZ_natCast, hOnZ_natCast]
    exact lem_count d d₁ d₂ s (by omega) hs χ m₁ m₂ hm₁ hm₂
  · have hempty : (HSet (8 + d) 3 r ×ˢ HSet (8 + d) 3 r').filter (survives χ m₁ m₂) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨p₁, p₂⟩ hp ⟨h₁, h₂, -⟩
      rw [Finset.mem_product, mem_HSet, mem_HSet] at hp
      have l₁ : m₁.length ≤ p₁.length := h₁ ▸ List.length_filterMap_le _ _
      have l₂ : m₂.length ≤ p₂.length := h₂ ▸ List.length_filterMap_le _ _
      rw [((mem_HSet _).1 hm₁).1, hp.1.1] at l₁
      rw [((mem_HSet _).1 hm₂).1, hp.2.1] at l₂
      exact hrs ⟨l₁, l₂⟩
    rw [hempty, Finset.card_empty]
    rcases not_and_or.mp hrs with h | h
    · rw [hOnZ_of_neg _ (by omega), zero_mul]; simp
    · rw [hOnZ_of_neg (U₂ m₂) (by omega), mul_zero]; simp

end EvalAux

/-! ### Lemma 5.7 -/

open FKAlg in
/-- Lemma 5.7, over a field of characteristic zero, with `N = 8 + d`. -/
theorem lem_evaluation (K : Type*) [Field K] [CharZero K] (d : ℕ) (χ : Fin d → Fin 8)
    (r r' : ℕ) (hr : r + r' = 8 + d) :
    Deg8.psi K (deltaChain K d χ (hTheta K (8 + d) 3 r * hTheta K (8 + d) 3 r')) =
      (((hOnZ Uset ((r : ℤ) - 3) * hOnZ Finset.univ ((r' : ℤ) - 5) +
          hOnZ Finset.univ ((r : ℤ) - 5) * hOnZ Uset ((r' : ℤ) - 3)).coeff (muVec χ) : ℕ) : K) := by
  have h3 : 3 < 8 + d := by omega
  rw [pieri_complete K (8 + d) 3 r (by norm_num) h3, pieri_complete K (8 + d) 3 r' (by norm_num) h3,
    Finset.sum_mul_sum, ← Finset.sum_product']
  simp only [← mono_append, map_sum, deltaChain_mono]
  rw [Finset.sum_congr rfl fun p hp =>
    EvalAux.psi_deltaChain_pair K d r r' hr χ p (Finset.mem_product.1 hp).1 (Finset.mem_product.1 hp).2]
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Nat.cast_add]
  have e1 := EvalAux.card_survives d r r' hr χ 3 (by norm_num) _ _ EvalAux.P1m1_mem EvalAux.P1m2_mem
  have e2 := EvalAux.card_survives d r r' hr χ 5 (by norm_num) _ _ EvalAux.P2m1_mem EvalAux.P2m2_mem
  rw [EvalAux.U₁_P1, EvalAux.U₂_P1] at e1
  rw [EvalAux.U₁_P2, EvalAux.U₂_P2] at e2
  norm_num at e1 e2
  rw [e1, e2]

end FKNonneg
