import FKNonneg.Pieri.Complete
import FKNonneg.Degree8.Forms
import FKNonneg.Rep.MoveWord
import FKNonneg.Main.Admissible

/-!
# Proposition 4.2

`prop_coefficients_h4h4` and `prop_coefficients_h3h5` are the two displays of Proposition 4.2,
`(φ_0, …, φ_4)(h_4(θ_{[3]})²) = (2,1,1,0,0)` and `(φ_0, …, φ_4)(h_3(θ_{[3]}) h_5(θ_{[3]})) =
(1,1,1,0,0)`. `prop_coefficients_s44` and `psi_s44` are its last sentence for
`h_4(θ_{[3]})² - h_3(θ_{[3]}) h_5(θ_{[3]})`, which equals `s_{(4,4)}(θ_{[3]})` by
`MainAux.schurTheta_44` in `FKNonneg.Main.Theorem`.
-/

open MvPolynomial

namespace FKNonneg

/-! ### `φ_i(h_r(θ_{[3]}) h_{r'}(θ_{[3]}))` as a number of pairs of words -/

open FKAlg in
/-- `φ_i(h_r(θ_{[3]}) h_{r'}(θ_{[3]}))` is the number of pairs
`(m₁, m₂) ∈ 𝓗_{3,8}(r) × 𝓗_{3,8}(r')` with `u_i · m₁m₂ = u_i g` (Corollary 2.2 and Lemma 2.3). -/
theorem Deg8.phi_hTheta_mul (K : Type*) [Field K] [CharZero K] (i : Fin 5) (r r' : ℕ) :
    Deg8.phi K i (hTheta K 8 3 r * hTheta K 8 3 r') =
      (((HSet 8 3 r ×ˢ HSet 8 3 r').filter fun p =>
        actWord (Deg8.u i) (p.1 ++ p.2) = some (Deg8.u i * Deg8.g)).card : K) := by
  rw [pieri_complete K 8 3 r (by norm_num) (by norm_num),
    pieri_complete K 8 3 r' (by norm_num) (by norm_num), Finset.sum_mul_sum,
    ← Finset.sum_product', map_sum]
  simp_rw [← mono_append, Deg8.phi_mono]
  rw [Finset.sum_boole]

/-! ### Proof of Proposition 4.2

As in the paper, a pair `(m₁, m₂) ∈ 𝓗_{3,8}(r) × 𝓗_{3,8}(8 - r)` with `u_i · m₁m₂ = u_i g` passes
through `v = u_i · m₁`, which is admissible for `(i, r)` by `hword_bounds` (Lemma 2.4), hence one of
the permutations of Table 3 by `lem_admissible` (Lemma 4.1). By `hword_move`, both steps satisfy
the chain conditions of Lemma 2.4 and the words are the chain words `chainWord`. Conversely,
`chainWord_spec` turns every such `v` into a pair. So the pairs form the list `coefPairs i r`,
whose number of distinct entries a kernel `decide` computes. -/

namespace Deg8

/-- The pairs of chain words for `(i, r)`: one for each permutation `v` of Table 3 that is
admissible for `(i, r)` and for which both steps (from `u_i` to `v` by `h_r(θ_{[3]})`, and from `v`
to `u_i g` by `h_{8-r}(θ_{[3]})`) satisfy the chain conditions of Lemma 2.4. -/
def coefPairs (i : Fin 5) (r : ℕ) : List (List (Gen 8) × List (Gen 8)) :=
  (table3Perm.filter fun v =>
      decide (Admissible i r v ∧ MoveCondChain 3 r (u i) v ∧ MoveCondChain 3 (8 - r) v (u i * g))).map
    fun v => (chainWord 3 (u i) v, chainWord 3 v (u i * g))

theorem coef_oneLine_injective :
    Function.Injective (oneLine : Equiv.Perm (Fin 8) → List ℕ) := by
  intro v w h
  have h' := List.ofFn_injective h
  ext k
  have := congrFun h' k
  omega

/-- An admissible permutation is one of the permutations of Table 3 (Lemma 4.1). -/
theorem coef_mem_table3Perm {i : Fin 5} {r : ℕ} {v : Equiv.Perm (Fin 8)}
    (h : Admissible i r v) : v ∈ table3Perm := by
  have hmem := (lem_admissible i r v).mp h
  have h1 : oneLine v ∈ table3.map fun e => e.2.2 := List.mem_map.2 ⟨_, hmem, rfl⟩
  rw [← table3Perm_oneLine] at h1
  obtain ⟨v', hv', hvv⟩ := List.mem_map.1 h1
  rwa [← coef_oneLine_injective hvv]

/-- The intermediate permutation `v = u_i · m₁` is admissible for `(i, s)` (Lemma 2.4). -/
theorem coef_admissible {i : Fin 5} {s : ℕ} {m₁ m₂ : List (Gen 8)}
    (h₁ : m₁ ∈ HSet 8 3 s) (h₂ : m₂ ∈ HSet 8 3 (8 - s)) {v : Equiv.Perm (Fin 8)}
    (hv₁ : actWord (u i) m₁ = some v) (hv₂ : actWord v m₂ = some (u i * g)) :
    Admissible i s v := by
  obtain ⟨a1, a2, a3⟩ := hword_bounds 3 s (by decide) (by decide) (u i) v m₁ h₁ hv₁
  obtain ⟨b1, b2, b3⟩ := hword_bounds 3 (8 - s) (by decide) (by decide) v (u i * g) m₂ h₂ hv₂
  refine ⟨fun j hj => ⟨a1 j hj, b1 j hj⟩, fun c hc => ⟨b2 c hc, a2 c hc⟩, ?_, ?_⟩
  · rw [← a3]; rfl
  · rw [← b3]
    unfold moveD
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => ne_comm

/-- The pairs counted by `φ_i(h_r(θ_{[3]}) h_{8-r}(θ_{[3]}))` are exactly the pairs of
`coefPairs i r`. -/
theorem coef_filter_eq (i : Fin 5) (r : ℕ) :
    ((HSet 8 3 r ×ˢ HSet 8 3 (8 - r)).filter fun p =>
        actWord (u i) (p.1 ++ p.2) = some (u i * g)) = (coefPairs i r).toFinset := by
  ext ⟨m₁, m₂⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, coefPairs,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    rw [actWord_append] at h
    obtain ⟨v, hv₁, hv₂⟩ := Option.bind_eq_some_iff.mp h
    have hadm := coef_admissible h₁ h₂ hv₁ hv₂
    obtain ⟨hc₁, rfl⟩ := hword_move 3 r (by decide) (by decide) (u i) v m₁ h₁ hv₁
    obtain ⟨hc₂, rfl⟩ := hword_move 3 (8 - r) (by decide) (by decide) v (u i * g) m₂ h₂ hv₂
    exact ⟨v, ⟨coef_mem_table3Perm hadm, hadm, hc₁, hc₂⟩, rfl⟩
  · rintro ⟨v, ⟨-, -, hc₁, hc₂⟩, he⟩
    obtain ⟨s₁, a₁⟩ := chainWord_spec 3 r (by decide) (by decide) (u i) v hc₁
    obtain ⟨s₂, a₂⟩ := chainWord_spec 3 (8 - r) (by decide) (by decide) v (u i * g) hc₂
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨⟨s₁, s₂⟩, ?_⟩
    rw [actWord_append, a₁]
    exact a₂

/-- For each `i`, the number of rows of Table 3 with `r = 4` for which both steps satisfy the
chain conditions (kernel `decide`). -/
theorem coefPairs_card_4 :
    ∀ i : Fin 5, (coefPairs i 4).toFinset.card = (![2, 1, 1, 0, 0] : Fin 5 → ℕ) i := by
  decide +kernel

/-- For each `i`, the number of rows of Table 3 with `r = 3` for which both steps satisfy the
chain conditions (kernel `decide`). -/
theorem coefPairs_card_3 :
    ∀ i : Fin 5, (coefPairs i 3).toFinset.card = (![1, 1, 1, 0, 0] : Fin 5 → ℕ) i := by
  decide +kernel

end Deg8

/-! ### Proposition 4.2 -/

open FKAlg in
/-- Proposition 4.2: `(φ_0, …, φ_4)(h_4(θ_{[3]})²) = (2,1,1,0,0)`. -/
theorem prop_coefficients_h4h4 (K : Type*) [Field K] [CharZero K] :
    (fun i => Deg8.phi K i (hTheta K 8 3 4 * hTheta K 8 3 4)) = ![2, 1, 1, 0, 0] := by
  funext i
  rw [Deg8.phi_hTheta_mul]
  have h := Deg8.coef_filter_eq i 4
  have hc := Deg8.coefPairs_card_4 i
  rw [show (8 - 4 : ℕ) = 4 from rfl] at h
  rw [h, hc]
  fin_cases i <;> simp

open FKAlg in
/-- Proposition 4.2: `(φ_0, …, φ_4)(h_3(θ_{[3]}) h_5(θ_{[3]})) = (1,1,1,0,0)`. -/
theorem prop_coefficients_h3h5 (K : Type*) [Field K] [CharZero K] :
    (fun i => Deg8.phi K i (hTheta K 8 3 3 * hTheta K 8 3 5)) = ![1, 1, 1, 0, 0] := by
  funext i
  rw [Deg8.phi_hTheta_mul]
  have h := Deg8.coef_filter_eq i 3
  have hc := Deg8.coefPairs_card_3 i
  rw [show (8 - 3 : ℕ) = 5 from rfl] at h
  rw [h, hc]
  fin_cases i <;> simp

open FKAlg in
/-- Proposition 4.2: `(φ_0, …, φ_4)(h_4(θ_{[3]})² - h_3(θ_{[3]}) h_5(θ_{[3]})) = (1,0,0,0,0)`. -/
theorem prop_coefficients_s44 (K : Type*) [Field K] [CharZero K] :
    (fun i => Deg8.phi K i (hTheta K 8 3 4 * hTheta K 8 3 4 - hTheta K 8 3 3 * hTheta K 8 3 5)) =
      ![1, 0, 0, 0, 0] := by
  funext i
  have h1 := congrFun (prop_coefficients_h4h4 K) i
  have h2 := congrFun (prop_coefficients_h3h5 K) i
  rw [map_sub, h1, h2]
  fin_cases i <;> norm_num

open FKAlg in
/-- Proposition 4.2: `ψ(h_4(θ_{[3]})² - h_3(θ_{[3]}) h_5(θ_{[3]})) = -1`. -/
theorem psi_s44 (K : Type*) [Field K] [CharZero K] :
    Deg8.psi K (hTheta K 8 3 4 * hTheta K 8 3 4 - hTheta K 8 3 3 * hTheta K 8 3 5) = -1 := by
  have h := prop_coefficients_s44 K
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  simp only [Deg8.psi, LinearMap.sub_apply, LinearMap.add_apply, h0, h1, h2, h3, h4]
  norm_num

end FKNonneg
