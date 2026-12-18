/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Ported from TauCeti TauCeti/RingTheory/MvPolynomial/Symmetric/Complete/Elementary.lean @ b38e00ea for FKNonneg (namespace FKNonneg.Port)
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete
import FKNonneg.Port.TauCeti.EsymmInt

/-!
# `FKNonneg.Port.TauCeti.CompleteElementary`

The `h`-`e` convolution `Σ_{a+b=m} h_a (-1)^b e_b = δ_{m0}`, ported from Tau Ceti main @ b38e00ea
`RingTheory/MvPolynomial/Symmetric/Complete/Elementary.lean` (Apache-2.0).

## Ported content (namespace `FKNonneg.Port`)

From Tau Ceti main @ b38e00ea, with the source file of each declaration:

* `powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one` (`RingTheory/PowerSeries/Geometric/Basic.lean`):
  `(∑ aⁿ Xⁿ) * (1 - a X) = 1`.
* `coeff_prod_one_add_C_mul_X`, `mk_esymm_eq_prod_one_add_X`,
  `mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X` (`RingTheory/MvPolynomial/Symmetric/Elementary.lean`):
  the (signed) generating function of the `e_n`.
* From `Complete/Elementary.lean`: `mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one`, the convolution
  `sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm` and its forms
  `sum_range_hsymm_mul_neg_one_pow_mul_esymm`, `sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt`,
  `hsymmInt_sub_mul_neg_one_pow_mul_esymmInt_sub_eq_zero`; the Toeplitz matrices
  `hsymmToeplitz` `(h_{j-i})` and `esymmToeplitz` `((-1)^{j-i} e_{j-i})` with
  `hsymmToeplitz_mul_esymmToeplitz` (they are inverse), `det_hsymmToeplitz`, `det_esymmToeplitz`
  (both are `1`), `esymmToeplitz_apply_eq_neg_one_pow_mul` and `det_submatrix_esymmToeplitz`.

Adaptations: `hsymm`'s generating function `TauCeti.mk_hsymm_eq_prod_mk_pow` and the integer-indexed
`TauCeti.hsymmInt` come from Tau Ceti `v4.35.0+patch1` (`Symmetric/Complete.lean`); `esymmInt` is the
ported `FKNonneg.Port.esymmInt`; `PowerSeries.rescale_C` is not in our Mathlib pin, so it is proved
inline; `det_submatrix_esymmToeplitz` is proved from `Matrix.det_mul_row`/`det_mul_column` directly,
not through the port of `OffsetSign`.
-/

open MvPolynomial

namespace FKNonneg

/-! ### Generating functions (ported helpers) -/

namespace Port

open Finset

/-- **The geometric series in `a X`**: `∑ aⁿ Xⁿ` is a multiplicative inverse of `1 - a X`, for
every element `a` of the coefficient ring. -/
theorem powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one {R : Type*} [Ring R] (a : R) :
    PowerSeries.mk (fun n => a ^ n) *
        (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc, PowerSeries.ext_iff]
  intro n
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]

section GeneratingFunction

variable {σ : Type*} [Fintype σ] (R : Type*) [CommSemiring R]

/-- **The coefficient of `tⁿ` in `∏ᵢ (1 + xᵢ t)`**: the sum, over the `n`-element subsets `s` of
the variables, of the product of the variables in `s`. -/
theorem coeff_prod_one_add_C_mul_X (n : ℕ) :
    (∏ i, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) *
      PowerSeries.X)).coeff n =
      ∑ s ∈ Finset.powersetCard n (Finset.univ : Finset σ), ∏ i ∈ s, MvPolynomial.X i := by
  classical
  rw [Finset.prod_one_add, map_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∏ i ∈ s, (PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) * PowerSeries.X) =
      PowerSeries.C (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ R)) *
        PowerSeries.X ^ s.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  rw [h, PowerSeries.coeff_C_mul_X_pow]
  by_cases hs : s.card = n
  · subst hs
    simp
  · have hnt : n ≠ s.card := fun h => hs h.symm
    simp [hs, hnt]

/-- **The generating function of the elementary symmetric polynomials**:
`∑ₙ eₙ tⁿ = ∏ᵢ (1 + xᵢ t)`. -/
theorem mk_esymm_eq_prod_one_add_X :
    PowerSeries.mk (fun n => MvPolynomial.esymm σ R n) =
      ∏ i, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) * PowerSeries.X) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mk, coeff_prod_one_add_C_mul_X, MvPolynomial.esymm]

end GeneratingFunction

section SignedGeneratingFunction

variable {σ : Type*} [Fintype σ] (R : Type*) [CommRing R]

/-- **The signed generating function of the elementary symmetric polynomials**:
`∑ₙ (-1)ⁿ eₙ tⁿ = ∏ᵢ (1 - xᵢ t)`. -/
theorem mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X :
    PowerSeries.mk (fun n => (-1 : MvPolynomial σ R) ^ n * MvPolynomial.esymm σ R n) =
      ∏ i, (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) * PowerSeries.X) := by
  rw [← PowerSeries.rescale_mk, mk_esymm_eq_prod_one_add_X (σ := σ) R, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hC : PowerSeries.rescale (-1 : MvPolynomial σ R)
      (PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R)) =
        PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with hn <;> simp [hn]
  simp only [map_add, map_mul, map_neg, map_one, PowerSeries.rescale_X, hC]
  ring

end SignedGeneratingFunction

/-- **The `h`--`e` generating functions are inverse**:
`(∑ₙ hₙ tⁿ) · (∑ₙ (-1)ⁿ eₙ tⁿ) = 1`. -/
theorem mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n => MvPolynomial.hsymm σ R n) *
        PowerSeries.mk (fun n => (-1 : MvPolynomial σ R) ^ n * MvPolynomial.esymm σ R n) = 1 := by
  rw [TauCeti.mk_hsymm_eq_prod_mk_pow, mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ =>
    powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (MvPolynomial.X i)

end Port

/-! ### ported: the h-e convolution -/

namespace Port
/-- `Σ_{a+b=m} h_a (-1)^b e_b = δ_{m0}` (Tau Ceti main `Complete/Elementary.lean:78`). -/
theorem sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        hsymm σ R p.1 * ((-1 : MvPolynomial σ R) ^ p.2 * esymm σ R p.2) =
      if m = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff m)
    (mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one (σ := σ) R)
  simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one] using h

end Port

/-! ### The integer-indexed convolution and the Toeplitz matrices (ported) -/

namespace Port

open Finset

/-- The `h`--`e` convolution summed over `range (m + 1)` rather than over an antidiagonal. -/
theorem sum_range_hsymm_mul_neg_one_pow_mul_esymm {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1),
        MvPolynomial.hsymm σ R r *
          ((-1 : MvPolynomial σ R) ^ (m - r) * MvPolynomial.esymm σ R (m - r)) =
      if m = 0 then 1 else 0 := by
  rw [← sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm σ R m,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- **The integer-indexed `h`--`e` convolution**:
`∑_{k = i}^{j} h_{k - i} · (-1)^{j - k} e_{j - k} = δ_{ij}`, the sum being empty for `j < i`. -/
theorem sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] {i j : ℕ} :
    ∑ k ∈ Finset.Icc i j,
        TauCeti.hsymmInt σ R ((k : ℤ) - i) *
          ((-1 : MvPolynomial σ R) ^ ((j : ℤ) - k).toNat *
            esymmInt σ R ((j : ℤ) - k)) = if i = j then 1 else 0 := by
  by_cases hij : i ≤ j
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hIcc : Finset.Icc i (i + d) = Finset.Ico i (i + d + 1) := by
      ext k
      simp
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hlen : i + d + 1 - i = d + 1 := by omega
    rw [hlen]
    have hif : (if i = i + d then (1 : MvPolynomial σ R) else 0) = if d = 0 then 1 else 0 := by
      by_cases hd : d = 0 <;> simp [hd]
    rw [hif, ← sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R d]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ d := by
      have := Finset.mem_range.mp hr
      omega
    have h1 : (((i + r : ℕ) : ℤ) - (i : ℕ)) = (r : ℤ) := by omega
    have h2 : (((i + d : ℕ) : ℤ) - ((i + r : ℕ) : ℤ)) = (d : ℤ) - r := by omega
    have h3 : ((d : ℤ) - (r : ℤ)).toNat = d - r := by omega
    rw [h1, h2, h3, ← Nat.cast_sub hr', TauCeti.hsymmInt_natCast, esymmInt_natCast]
  · have hne : i ≠ j := by omega
    rw [Finset.Icc_eq_empty hij, Finset.sum_empty, ite_eq_right hne]

/-- The `h`--`e` summand vanishes when `k` lies outside the interval `[i, j]`: either
`k < i`, so `h_{k - i} = 0`, or `j < k`, so `e_{j - k} = 0`. -/
theorem hsymmInt_sub_mul_neg_one_pow_mul_esymmInt_sub_eq_zero {σ : Type*} [Fintype σ]
    [DecidableEq σ] (R : Type*) [CommRing R] {i j k : ℕ} (hk : k < i ∨ j < k) :
    TauCeti.hsymmInt σ R ((k : ℤ) - i) *
      ((-1 : MvPolynomial σ R) ^ ((j : ℤ) - k).toNat * esymmInt σ R ((j : ℤ) - k)) = 0 := by
  rcases hk with hki | hkj
  · have hneg : ((k : ℤ) - (i : ℤ)) < 0 := by omega
    rw [TauCeti.hsymmInt_of_neg hneg, zero_mul]
  · have hneg : (((j : ℕ) : ℤ) - (k : ℤ)) < 0 := by omega
    rw [esymmInt_of_neg hneg, mul_zero, mul_zero]

section ToeplitzSemiring

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]

/-- The **Toeplitz matrix of complete homogeneous symmetric polynomials**
`(h_{j - i})_{0 ≤ i, j < n}`, with negative indices read as `0`. -/
noncomputable def hsymmToeplitz (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial σ R) :=
  Matrix.of fun i j => TauCeti.hsymmInt σ R ((j : ℤ) - i)

@[simp]
theorem hsymmToeplitz_apply (n : ℕ) (i j : Fin n) :
    hsymmToeplitz σ R n i j = TauCeti.hsymmInt σ R ((j : ℤ) - i) := by
  simp [hsymmToeplitz]

end ToeplitzSemiring

section Toeplitz

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]

omit [DecidableEq σ] in
/-- The **signed Toeplitz matrix of elementary symmetric polynomials**
`((-1)^{j - i} e_{j - i})_{0 ≤ i, j < n}`, with negative indices read as `0`. -/
noncomputable def esymmToeplitz (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial σ R) :=
  Matrix.of fun i j =>
    (-1 : MvPolynomial σ R) ^ ((j : ℤ) - i).toNat * esymmInt σ R ((j : ℤ) - i)

omit [DecidableEq σ] in
@[simp]
theorem esymmToeplitz_apply (n : ℕ) (i j : Fin n) :
    esymmToeplitz σ R n i j =
      (-1 : MvPolynomial σ R) ^ ((j : ℤ) - i).toNat * esymmInt σ R ((j : ℤ) - i) := by
  simp [esymmToeplitz]

/-- The entry of `hsymmToeplitz * esymmToeplitz` at `(i, j)` is the convolution of `h` and the
signed `e` over `r + s = j - i`, which is `δ_{ij}`. -/
theorem hsymmToeplitz_mul_esymmToeplitz_apply (n : ℕ) (i j : Fin n) :
    (hsymmToeplitz σ R n * esymmToeplitz σ R n) i j = if i = j then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [hsymmToeplitz_apply, esymmToeplitz_apply]
  rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ =>
    TauCeti.hsymmInt σ R ((k : ℤ) - (i : ℕ)) *
      ((-1 : MvPolynomial σ R) ^ (((j : ℕ) : ℤ) - (k : ℤ)).toNat *
        esymmInt σ R (((j : ℕ) : ℤ) - (k : ℤ))))]
  have hsub : Finset.Icc (i : ℕ) (j : ℕ) ⊆ Finset.range n := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (lt_of_le_of_lt hk.2 j.isLt)
  rw [← Finset.sum_subset hsub ?_]
  · simpa only [Fin.ext_iff] using sum_Icc_hsymmInt_mul_neg_one_pow_mul_esymmInt (σ := σ) R
  · intro k _ hki
    rw [Finset.mem_Icc] at hki
    simp only [not_and_or, not_le] at hki
    exact hsymmInt_sub_mul_neg_one_pow_mul_esymmInt_sub_eq_zero (σ := σ) R hki

/-- **The Toeplitz matrices of `h` and signed `e` are inverse**:
`(h_{j - i}) · ((-1)^{j - i} e_{j - i}) = 1`. -/
theorem hsymmToeplitz_mul_esymmToeplitz (n : ℕ) :
    hsymmToeplitz σ R n * esymmToeplitz σ R n = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [hsymmToeplitz_mul_esymmToeplitz_apply, Matrix.one_apply]

/-- The Toeplitz matrix `(h_{j - i})` is upper unitriangular, so its determinant is `1`. -/
@[simp]
theorem det_hsymmToeplitz (n : ℕ) : (hsymmToeplitz σ R n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := hsymmToeplitz σ R n) ?_]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [hsymmToeplitz_apply]
  · intro i j hij
    have h : ((j : ℤ) - i) < 0 := by
      have : (j : ℤ) < (i : ℤ) := by exact_mod_cast hij
      linarith
    rw [hsymmToeplitz_apply, TauCeti.hsymmInt_of_neg h]

omit [DecidableEq σ] in
/-- The signed Toeplitz matrix `((-1)^{j - i} e_{j - i})` is upper unitriangular, so its
determinant is `1`. -/
@[simp]
theorem det_esymmToeplitz (n : ℕ) : (esymmToeplitz σ R n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := esymmToeplitz σ R n) ?_]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [esymmToeplitz_apply]
  · intro i j hij
    have h : ((j : ℤ) - i) < 0 := by
      have : (j : ℤ) < (i : ℤ) := by exact_mod_cast hij
      linarith
    rw [esymmToeplitz_apply, esymmInt_of_neg h, mul_zero]

omit [DecidableEq σ] in
/-- The sign carried by an entry of the signed elementary Toeplitz matrix splits as a factor
depending only on the row and a factor depending only on the column. Below the diagonal the
entry vanishes, so the two sides agree there as well. -/
theorem esymmToeplitz_apply_eq_neg_one_pow_mul (N : ℕ) (i j : Fin N) :
    esymmToeplitz σ R N i j =
      (-1 : MvPolynomial σ R) ^ (i : ℕ) *
        ((-1 : MvPolynomial σ R) ^ (j : ℕ) * esymmInt σ R ((j : ℤ) - i)) := by
  rw [esymmToeplitz_apply]
  rcases le_or_gt (i : ℕ) (j : ℕ) with hij | hij
  · have htoNat : ((j : ℤ) - i).toNat = (j : ℕ) - (i : ℕ) := by omega
    have hsum : (i : ℕ) + (j : ℕ) = ((j : ℕ) - (i : ℕ)) + 2 * (i : ℕ) := by omega
    have hpow : (-1 : MvPolynomial σ R) ^ ((j : ℕ) - (i : ℕ)) =
        (-1 : MvPolynomial σ R) ^ (i : ℕ) * (-1 : MvPolynomial σ R) ^ (j : ℕ) := by
      rw [← pow_add, hsum, pow_add, pow_mul]
      simp
    rw [htoNat, hpow, mul_assoc]
  · have hneg : ((j : ℤ) - i) < 0 := by omega
    rw [esymmInt_of_neg hneg, mul_zero, mul_zero, mul_zero]

omit [DecidableEq σ] in
/-- A minor of the signed elementary Toeplitz matrix is a product of signs, one per row and one
per column, times the corresponding minor of the integer-indexed elementary symmetric
polynomials.  (Tau Ceti derives this from `TauCeti.det_neg_one_pow_toNat_mul` of
`LinearAlgebra/Matrix/Determinant/OffsetSign.lean`; here it is proved directly from
`esymmToeplitz_apply_eq_neg_one_pow_mul`, so that this module does not depend on the port of
`OffsetSign`.) -/
theorem det_submatrix_esymmToeplitz {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (f g : ι → Fin N) :
    ((esymmToeplitz σ R N).submatrix f g).det =
      (∏ i, (-1 : MvPolynomial σ R) ^ ((f i : ℕ))) *
        (Matrix.of fun i j : ι => esymmInt σ R ((g j : ℤ) - f i)).det *
          ∏ j, (-1 : MvPolynomial σ R) ^ ((g j : ℕ)) := by
  have hM : (esymmToeplitz σ R N).submatrix f g =
      Matrix.of fun i j => (-1 : MvPolynomial σ R) ^ (f i : ℕ) *
        ((-1 : MvPolynomial σ R) ^ (g j : ℕ) * esymmInt σ R ((g j : ℤ) - f i)) :=
    Matrix.ext fun i j => esymmToeplitz_apply_eq_neg_one_pow_mul σ R N (f i) (g j)
  have h1 := Matrix.det_mul_column (fun i => (-1 : MvPolynomial σ R) ^ (f i : ℕ))
    (Matrix.of fun i j => (-1 : MvPolynomial σ R) ^ (g j : ℕ) * esymmInt σ R ((g j : ℤ) - f i))
  have h2 := Matrix.det_mul_row (fun j => (-1 : MvPolynomial σ R) ^ (g j : ℕ))
    (Matrix.of fun i j : ι => esymmInt σ R ((g j : ℤ) - f i))
  simp only [Matrix.of_apply] at h1 h2
  rw [hM, h1, h2]
  ring

end Toeplitz

end Port

end FKNonneg
