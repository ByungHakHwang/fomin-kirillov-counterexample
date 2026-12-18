/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Ported from TauCeti TauCeti/RingTheory/MvPolynomial/Symmetric/Complete/ToeplitzMinor.lean @ b38e00ea for FKNonneg (namespace FKNonneg.Port)
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import FKNonneg.Port.TauCeti.CompleteElementary

/-!
# `FKNonneg.Port.TauCeti.ToeplitzMinor`

Complementary minors of the `h` and `e` Toeplitz matrices, ported from Tau Ceti main @ b38e00ea
`RingTheory/MvPolynomial/Symmetric/Complete/ToeplitzMinor.lean` (Apache-2.0).

The Toeplitz matrix `(h_{j - i})` and the signed Toeplitz matrix `((-1)^{j - i} e_{j - i})` are
inverse to each other (`hsymmToeplitz_mul_esymmToeplitz`) and the first has determinant `1`
(`det_hsymmToeplitz`), both from `Port/TauCeti/CompleteElementary`. Jacobi's complementary-minor
identity therefore reads every minor of the first off the complementary minor of the second, up to
the signs of the two permutations that cut the indices in two. This is the determinantal step of
the dual Jacobi–Trudi identity (`Port/TauCeti/DualJacobiTrudi`).

* Adaptation: in Tau Ceti this file imports `LinearAlgebra/Matrix/Determinant/ComplementaryMinor`
  for Jacobi's identity. This file does not import the port of that file
  (`Port/TauCeti/ComplementaryMinor`), so the three declarations of it that are needed (`det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl`,
  `det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl`,
  `det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one`, from namespace
  `Matrix`) are copied below as `private` theorems (statements and proofs unchanged, the comments
  inside the first proof dropped), so they do not clash with the port of that file. `Port/TauCeti/DualJacobiTrudi` needs only `det_submatrix_hsymmToeplitz`.
* Imports: `Mathlib.LinearAlgebra.Matrix.SchurComplement` (block determinants) and
  `FKNonneg.Port.TauCeti.CompleteElementary` (the Toeplitz matrices).
-/

open Equiv

namespace FKNonneg

namespace Port

/-! ### Jacobi's complementary-minor identity (private copy)

Ported from Tau Ceti main @ b38e00ea `LinearAlgebra/Matrix/Determinant/ComplementaryMinor.lean`
(Apache-2.0): only the three declarations that `det_submatrix_hsymmToeplitz` uses. They are
`private`, so they do not clash with the port of that file. -/

section ComplementaryMinor

open Matrix

variable {m p n R : Type*} [CommRing R] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]

/-- **Jacobi's complementary-minor identity.** For mutually inverse matrices `A` and `B` indexed
by `m ⊕ p`, and permutations `σ`, `τ` of that index type, the minor of `A` on the rows `τ (p)` and
the columns `σ (p)` is `det A` times the complementary minor of `B`, the one on the rows `σ (m)`
and the columns `τ (m)`, signed by `σ` and `τ`. -/
private theorem det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl
    (A B : Matrix (m ⊕ p) (m ⊕ p) R) (hAB : A * B = 1) (σ τ : Perm (m ⊕ p)) :
    (A.submatrix (⇑τ ∘ Sum.inr) (⇑σ ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) * A.det *
        (B.submatrix (⇑σ ∘ Sum.inl) (⇑τ ∘ Sum.inl)).det := by
  classical
  set Q : Matrix (m ⊕ p) (m ⊕ p) R := of fun x y =>
    Sum.elim (fun _ : m => B x y) (fun i : p => if x = σ (Sum.inr i) then 1 else 0) (τ.symm y)
    with hQ
  have hQblocks : Q.submatrix σ τ =
      fromBlocks (B.submatrix (⇑σ ∘ Sum.inl) (⇑τ ∘ Sum.inl)) 0
        (B.submatrix (⇑σ ∘ Sum.inr) (⇑τ ∘ Sum.inl)) 1 := by
    ext u v
    rcases u with u | u <;> rcases v with v | v <;> simp [hQ, Matrix.one_apply]
  have hdetQ : Q.det = ((Perm.sign τ : ℤ) : R) *
      (((Perm.sign σ : ℤ) : R) * (B.submatrix (⇑σ ∘ Sum.inl) (⇑τ ∘ Sum.inl)).det) := by
    have hback : Q = ((Q.submatrix σ τ).submatrix ⇑σ.symm id).submatrix id ⇑τ.symm := by
      simp [submatrix_submatrix]
    rw [hback, det_permute', det_permute, hQblocks,
      det_fromBlocks_zero₁₂, det_one, mul_one, Perm.sign_symm, Perm.sign_symm]
  have hcol₁ : ∀ (x : m ⊕ p) (j : m),
      (A * Q) x (τ (Sum.inl j)) = if x = τ (Sum.inl j) then 1 else 0 := by
    intro x j
    have hcolQ : ∀ z : m ⊕ p, Q z (τ (Sum.inl j)) = B z (τ (Sum.inl j)) := by
      intro z; simp [hQ]
    simp only [Matrix.mul_apply, hcolQ]
    rw [← Matrix.mul_apply, hAB, Matrix.one_apply]
  have hcol₂ : ∀ (x : m ⊕ p) (i : p), (A * Q) x (τ (Sum.inr i)) = A x (σ (Sum.inr i)) := by
    intro x i
    have hcolQ : ∀ z : m ⊕ p, Q z (τ (Sum.inr i)) = if z = σ (Sum.inr i) then 1 else 0 := by
      intro z; simp [hQ]
    simp [Matrix.mul_apply, hcolQ]
  have hAQblocks : (A * Q).submatrix τ τ =
      fromBlocks 1 (A.submatrix (⇑τ ∘ Sum.inl) (⇑σ ∘ Sum.inr)) 0
        (A.submatrix (⇑τ ∘ Sum.inr) (⇑σ ∘ Sum.inr)) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v <;> simp [hcol₁, hcol₂, Matrix.one_apply]
  have hdetA : (A.submatrix (⇑τ ∘ Sum.inr) (⇑σ ∘ Sum.inr)).det = A.det * Q.det := by
    have hdet := congrArg det hAQblocks
    rw [det_submatrix_equiv_self, det_mul, det_fromBlocks_zero₂₁,
      det_one, one_mul] at hdet
    exact hdet.symm
  rw [hdetA, hdetQ]
  ring

/-- **Jacobi's complementary-minor identity** for an arbitrary index type `n`, split into two
groups of indices by an equivalence `e : m ⊕ p ≃ n`. -/
private theorem det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) (hAB : A * B = 1) (e : m ⊕ p ≃ n)
    (σ τ : Perm n) :
    (A.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) * A.det *
        (B.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det := by
  have hAB' : A.submatrix e e * B.submatrix e e = 1 := by
    rw [submatrix_mul_equiv A B _ e _, hAB, submatrix_one_equiv]
  have key := det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl (A.submatrix e e)
    (B.submatrix e e) hAB' (e.symm.permCongr σ) (e.symm.permCongr τ)
  simpa [submatrix_submatrix, Function.comp_def, Equiv.permCongr_apply] using key

/-- Jacobi's complementary-minor identity for a pair of inverse matrices of determinant one: a
minor of `A` and the complementary minor of `B` agree up to the signs of the two permutations. -/
private theorem det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) (hAB : A * B = 1) (hA : A.det = 1)
    (e : m ⊕ p ≃ n) (σ τ : Perm n) :
    (A.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) *
        (B.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det := by
  rw [det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl A B hAB e σ τ, hA, mul_one]

end ComplementaryMinor

/-! ### Complementary minors of the `h` and `e` Toeplitz matrices -/

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]

/-- **Jacobi's complementary-minor identity for the two Toeplitz matrices of symmetric
polynomials.** A minor of `(h_{j - i})` on the rows `ρ (p)` and the columns `π (p)` is the
complementary minor of `((-1)^{j - i} e_{j - i})`, on the rows `π (m)` and the columns `ρ (m)`,
signed by `π` and `ρ`. -/
theorem det_submatrix_hsymmToeplitz {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
    [DecidableEq p] (N : ℕ) (e : m ⊕ p ≃ Fin N) (π ρ : Equiv.Perm (Fin N)) :
    ((hsymmToeplitz σ R N).submatrix (⇑ρ ∘ ⇑e ∘ Sum.inr) (⇑π ∘ ⇑e ∘ Sum.inr)).det =
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ R) *
          ((Equiv.Perm.sign ρ : ℤ) : MvPolynomial σ R) *
        ((esymmToeplitz σ R N).submatrix (⇑π ∘ ⇑e ∘ Sum.inl) (⇑ρ ∘ ⇑e ∘ Sum.inl)).det :=
  det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one _ _
    (hsymmToeplitz_mul_esymmToeplitz σ R N) (det_hsymmToeplitz σ R N) e π ρ

end Port

end FKNonneg
