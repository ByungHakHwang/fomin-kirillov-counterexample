import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete

/-!
# Complete homogeneous symmetric polynomials

The polynomials `h_d(x_J)` of §5.3 in the variables `x_j` with `j ∈ J ⊆ [8]`, with natural-number
coefficients (`hOn` for `d ≥ 0`, and `hOnZ` for an integer `d`, with `h_d(x_J) = 0` for `d < 0`),
and general facts about complete homogeneous symmetric polynomials: their coefficients, the
recursion in the last variable, and setting the trailing variables to `0`.
-/

open MvPolynomial

namespace FKNonneg

/-! ### `h_d(x_J)`, with `h_d(x_J) = 0` for `d < 0` (§5.3) -/

/-- `h_d(x_J)` with natural-number coefficients. -/
noncomputable def hOn (J : Finset (Fin 8)) (d : ℕ) : MvPolynomial (Fin 8) ℕ :=
  rename (Subtype.val : J → Fin 8) (hsymm J ℕ d)

/-- `h_m(x_J)` for `m ∈ ℤ`, with `h_m = 0` for `m < 0`. -/
noncomputable def hOnZ (J : Finset (Fin 8)) (m : ℤ) : MvPolynomial (Fin 8) ℕ :=
  if 0 ≤ m then hOn J m.toNat else 0

/-- `h_m(x_J)` at a natural-number index is `h_m(x_J)`. -/
theorem hOnZ_natCast (J : Finset (Fin 8)) (d : ℕ) : hOnZ J d = hOn J d := by
  simp [hOnZ]

/-- `h_m(x_J) = 0` for `m < 0`. -/
theorem hOnZ_of_neg (J : Finset (Fin 8)) {m : ℤ} (hm : m < 0) : hOnZ J m = 0 := by
  simp [hOnZ, not_le.mpr hm]

/-- `h_m(x_J)` at a nonnegative integer index `m` is `h_{m.toNat}(x_J)`. -/
theorem hOnZ_of_nonneg (J : Finset (Fin 8)) {m : ℤ} (hm : 0 ≤ m) : hOnZ J m = hOn J m.toNat := by
  simp [hOnZ, hm]

/-! ### Coefficients -/

/-- `[x^μ] h_d = 1` if `|μ| = d`, and `0` otherwise. -/
theorem coeff_hsymm {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]
    (d : ℕ) (μ : σ →₀ ℕ) :
    (hsymm σ R d).coeff μ = if μ.degree = d then 1 else 0 := by
  have hmon : ∀ γ : σ → ℕ, (∏ i, (X i : MvPolynomial σ R) ^ γ i) =
      monomial (Finsupp.equivFunOnFinite.symm γ) 1 := by
    intro γ
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  rw [TauCeti.hsymm_eq_sum_piAntidiag, coeff_sum]
  simp_rw [hmon, coeff_monomial]
  have he : ∀ γ : σ → ℕ, (Finsupp.equivFunOnFinite.symm γ = μ) ↔ (⇑μ = γ) := by
    intro γ
    constructor
    · rintro rfl; simp
    · rintro rfl; ext; simp
  simp_rw [he, Finset.sum_ite_eq, Finset.mem_piAntidiag, Finsupp.degree_eq_sum]
  simp

theorem mapDomain_comapDomain_of_range {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (μ : τ →₀ ℕ) (h : ∀ j, μ j ≠ 0 → j ∈ Set.range f) :
    (μ.comapDomain f hf.injOn).mapDomain f = μ :=
  Finsupp.mapDomain_comapDomain f hf μ fun j hj => h j (Finsupp.mem_support_iff.mp hj)

/-- Coefficients of a polynomial renamed along an injective map, at an exponent supported on
the range. -/
theorem coeff_rename_of_range {σ τ : Type*} {R : Type*} [CommSemiring R] (f : σ → τ)
    (hf : Function.Injective f) (p : MvPolynomial σ R) (μ : τ →₀ ℕ)
    (h : ∀ j, μ j ≠ 0 → j ∈ Set.range f) :
    (rename f p).coeff μ = p.coeff (μ.comapDomain f hf.injOn) := by
  conv_lhs => rw [← mapDomain_comapDomain_of_range f hf μ h]
  exact coeff_rename_mapDomain f hf p _

/-- Coefficients of a renamed polynomial at an exponent not supported on the range vanish. -/
theorem coeff_rename_of_not_range {σ τ : Type*} {R : Type*} [CommSemiring R] (f : σ → τ)
    (p : MvPolynomial σ R) (μ : τ →₀ ℕ) (h : ¬ ∀ j, μ j ≠ 0 → j ∈ Set.range f) :
    (rename f p).coeff μ = 0 := by
  apply coeff_rename_eq_zero
  intro u hu
  exfalso
  apply h
  intro j hj
  by_contra hj'
  apply hj
  rw [← hu]
  exact Finsupp.mapDomain_of_notMem_range u j hj'

theorem degree_comapDomain {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (μ : τ →₀ ℕ) (h : ∀ j, μ j ≠ 0 → j ∈ Set.range f) :
    (μ.comapDomain f hf.injOn).degree = μ.degree := by
  conv_rhs => rw [← mapDomain_comapDomain_of_range f hf μ h]
  rw [Finsupp.degree_mapDomain]

/-! ### Recursion in the last variable; trailing zeros; coefficients of `h_d(x_J)` -/

theorem hsymm_succ_last (R : Type*) [CommRing R] (k r : ℕ) :
    hsymm (Fin (k + 1)) R (r + 1) =
      rename Fin.castSucc (hsymm (Fin k) R (r + 1)) + X (Fin.last k) * hsymm (Fin (k + 1)) R r := by
  ext μ
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul', coeff_hsymm, coeff_hsymm]
  by_cases hl : μ (Fin.last k) = 0
  · have hr : ∀ j, μ j ≠ 0 → j ∈ Set.range (Fin.castSucc : Fin k → Fin (k + 1)) := by
      intro j hj
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · exact ⟨i, rfl⟩
      · exact absurd hl hj
    rw [coeff_rename_of_range _ (Fin.castSucc_injective k) _ _ hr, coeff_hsymm,
      degree_comapDomain _ (Fin.castSucc_injective k) _ hr]
    simp [hl]
  · have hr : ¬ ∀ j, μ j ≠ 0 → j ∈ Set.range (Fin.castSucc : Fin k → Fin (k + 1)) := by
      intro h
      obtain ⟨i, hi⟩ := h _ hl
      exact Fin.castSucc_ne_last i hi
    have hle : Finsupp.single (Fin.last k) 1 ≤ μ := by
      rw [Finsupp.single_le_iff]; omega
    have hdeg : (μ - Finsupp.single (Fin.last k) 1).degree + 1 = μ.degree := by
      conv_rhs => rw [← tsub_add_cancel_of_le hle]
      rw [map_add, Finsupp.degree_single]
    rw [coeff_rename_of_not_range _ _ _ hr]
    simp only [Finsupp.mem_support_iff, ne_eq, hl, not_false_eq_true, ite_true, zero_add]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- `h_r(x_1, …, x_k, 0, …, 0) = h_r(x_1, …, x_k)`. -/
theorem aeval_hsymm_zero_tail (R : Type*) [CommRing R] {k m : ℕ} (hkm : k ≤ m) (r : ℕ) :
    aeval (fun i : Fin m => if h : (i : ℕ) < k then (X (⟨i, h⟩ : Fin k) : MvPolynomial (Fin k) R)
      else 0) (hsymm (Fin m) R r) = hsymm (Fin k) R r := by
  induction m, hkm using Nat.le_induction generalizing r with
  | base =>
    have hX : (fun i : Fin k => if h : (i : ℕ) < k then
        (X (⟨i, h⟩ : Fin k) : MvPolynomial (Fin k) R) else 0) = X := by
      funext i; simp [i.2]
    rw [hX, aeval_X_left_apply]
  | succ m hkm ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [hsymm_succ_last, map_add, map_mul, aeval_X, aeval_rename]
      have hlast : (if h : ((Fin.last m : Fin (m + 1)) : ℕ) < k then
          (X (⟨Fin.last m, h⟩ : Fin k) : MvPolynomial (Fin k) R) else 0) = 0 := by
        have : ¬ m < k := by omega
        simp [this]
      rw [hlast, zero_mul, add_zero]
      exact ih (r + 1)

/-- `[x^μ] h_d(x_J) = 1` if `supp μ ⊆ J` and `|μ| = d`, and `0` otherwise. -/
theorem coeff_hOn (J : Finset (Fin 8)) (d : ℕ) (μ : Fin 8 →₀ ℕ) :
    (hOn J d).coeff μ = if (∀ j, μ j ≠ 0 → j ∈ J) ∧ μ.degree = d then 1 else 0 := by
  unfold hOn
  have hiff : (∀ j, μ j ≠ 0 → j ∈ Set.range (Subtype.val : J → Fin 8)) ↔
      (∀ j, μ j ≠ 0 → j ∈ J) := by
    simp
  by_cases h : ∀ j, μ j ≠ 0 → j ∈ J
  · rw [coeff_rename_of_range _ Subtype.val_injective _ _ (hiff.mpr h), coeff_hsymm,
      degree_comapDomain _ Subtype.val_injective _ (hiff.mpr h)]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)
  · rw [coeff_rename_of_not_range _ _ _ (fun h' => h (hiff.mp h'))]
    split_ifs with h1 <;> first | rfl | (exfalso; tauto)

end FKNonneg
