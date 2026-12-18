import FKNonneg.Port.TauCeti.CompleteElementary

/-!
# `e_r` and `h_r` on complementary sets of commuting elements

For commuting elements `y_1, …, y_n` with `h_r(y_1, …, y_n) = 0` for all `r ≥ 1` and a set
`I ⊆ [n]`, `e_r(y_i : i ∉ I) = (-1)^r h_r(y_i : i ∈ I)` (`HE.esymm_compl`), proved with generating
functions. For the Dunkl elements this gives the identity
`h_r(θ_1, …, θ_k) = (-1)^r e_r(θ_{k+1}, …, θ_n)` of the proof of Corollary 2.2, which is also used
in the proof of Lemma 5.9.
-/

open MvPolynomial

namespace FKNonneg

/-! ### Generating functions of `h` and `e` evaluated at commuting elements -/

namespace HE

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- `∑ₖ hₖ(z) tᵏ = ∏ᵢ (∑ₖ zᵢᵏ tᵏ)` for `z : σ → A` with `A` commutative. -/
theorem mk_aeval_hsymm {σ : Type*} [Fintype σ] [DecidableEq σ] (z : σ → A) :
    PowerSeries.mk (fun k => aeval z (hsymm σ R k)) =
      ∏ i, PowerSeries.mk fun k => z i ^ k := by
  have h := congrArg (PowerSeries.map (aeval z : MvPolynomial σ R →ₐ[R] A).toRingHom)
    (TauCeti.mk_hsymm_eq_prod_mk_pow (σ := σ) R)
  rw [map_prod] at h
  convert h using 1
  · ext k; simp [PowerSeries.coeff_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    ext k; simp [PowerSeries.coeff_map]

/-- `∑ₖ (-1)ᵏ eₖ(z) tᵏ = ∏ᵢ (1 - zᵢ t)` for `z : σ → A` with `A` commutative. -/
theorem mk_neg_one_pow_mul_aeval_esymm {σ : Type*} [Fintype σ] (z : σ → A) :
    PowerSeries.mk (fun k => (-1 : A) ^ k * aeval z (esymm σ R k)) =
      ∏ i, (1 - PowerSeries.C (z i) * PowerSeries.X) := by
  have h := congrArg (PowerSeries.map (aeval z : MvPolynomial σ R →ₐ[R] A).toRingHom)
    (Port.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X (σ := σ) R)
  rw [map_prod] at h
  convert h using 1
  · ext k; simp [PowerSeries.coeff_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp

end HE

/-! ### `e_r(y_{Iᶜ}) = (-1)^r h_r(y_I)` (proofs of Corollary 2.2 and Lemma 5.9) -/

/-- For commuting `y_1, …, y_n` with `h_r(y_1, …, y_n) = 0` for all `r ≥ 1`, and complementary
`I`, `Iᶜ`: `e_r(y_{Iᶜ}) = (-1)^r h_r(y_I)`. -/
theorem HE.esymm_compl {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}
    (y : Fin n → A) (hy : ∀ r, 1 ≤ r → aeval y (hsymm (Fin n) R r) = 0) (I : Finset (Fin n))
    (r : ℕ) :
    aeval (fun i : ↥Iᶜ => y i) (esymm (↥Iᶜ) R r) =
      (-1) ^ r * aeval (fun i : ↥I => y i) (hsymm (↥I) R r) := by
  classical
  -- `G i = ∑ yᵢᵏ tᵏ` and `L i = 1 - yᵢ t` are inverse; `∏ᵢ G i = ∑ hₖ(y) tᵏ = 1`.
  set G : Fin n → PowerSeries A := fun i => PowerSeries.mk fun k => y i ^ k with hG
  set L : Fin n → PowerSeries A := fun i => 1 - PowerSeries.C (y i) * PowerSeries.X with hL
  have hGL : ∀ i, G i * L i = 1 := fun i =>
    Port.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (y i)
  have hall : ∏ i, G i = 1 := by
    rw [hG, ← HE.mk_aeval_hsymm (R := R) y]
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp [hsymm_zero]
    · exact hy k (Nat.one_le_iff_ne_zero.mpr hk)
  have hI : PowerSeries.mk (fun k => aeval (fun i : ↥I => y i) (hsymm (↥I) R k)) =
      ∏ i ∈ I, G i := by
    rw [HE.mk_aeval_hsymm, ← Finset.prod_coe_sort I G]
  have hJ : PowerSeries.mk (fun k => (-1 : A) ^ k *
      aeval (fun i : ↥Iᶜ => y i) (esymm (↥Iᶜ) R k)) = ∏ i ∈ Iᶜ, L i := by
    rw [HE.mk_neg_one_pow_mul_aeval_esymm, ← Finset.prod_coe_sort Iᶜ L]
  -- `∏_{Iᶜ} L = (∏_I G) (∏_{Iᶜ} G) (∏_{Iᶜ} L) = ∏_I G`.
  have key : ∏ i ∈ Iᶜ, L i = ∏ i ∈ I, G i := by
    calc ∏ i ∈ Iᶜ, L i = (∏ i, G i) * ∏ i ∈ Iᶜ, L i := by rw [hall, one_mul]
      _ = (∏ i ∈ I, G i) * ((∏ i ∈ Iᶜ, G i) * ∏ i ∈ Iᶜ, L i) := by
        rw [← Finset.prod_mul_prod_compl I G]; ring
      _ = ∏ i ∈ I, G i := by
        rw [← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => hGL i), mul_one]
  have hc := congrArg (PowerSeries.coeff r) (hJ.trans (key.trans hI.symm))
  simp only [PowerSeries.coeff_mk] at hc
  rw [← hc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

end FKNonneg
