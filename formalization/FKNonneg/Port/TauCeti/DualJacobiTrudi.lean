/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Ported from TauCeti TauCeti/RingTheory/MvPolynomial/Symmetric/Schur/DualJacobiTrudi.lean @ b38e00ea for FKNonneg (namespace FKNonneg.Port)
import FKNonneg.Port.TauCeti.EsymmInt
import FKNonneg.Port.TauCeti.Parity
import FKNonneg.Port.TauCeti.OffsetSign
import FKNonneg.Port.TauCeti.ComplementaryMinor
import FKNonneg.Port.TauCeti.BoxShuffle
import FKNonneg.Port.TauCeti.ToeplitzMinor
import FKNonneg.Port.TauCeti.CompleteElementary
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# `FKNonneg.Port.TauCeti.DualJacobiTrudi`

Dual Jacobi-Trudi, ported from Tau Ceti main @ b38e00ea
`RingTheory/MvPolynomial/Symmetric/Schur/DualJacobiTrudi.lean` (Apache-2.0).

The Schur polynomial `s_μ` is a determinant of elementary symmetric polynomials indexed by the
column lengths `μ'ⱼ` of `μ`: `s_μ = det (e_{μ'ᵢ - i + j})_{0 ≤ i, j < r}` for every `r` at least
the number of columns of `μ`, in any finite alphabet and over any commutative ring (`e_m = 0` for
`m < 0`, `FKNonneg.Port.esymmInt`).

## The proof (Macdonald (I.2.9))

Let `μ` fit in the box with `m` rows and `n` columns. The Toeplitz matrices `H = (h_{j - i})` and
`E = ((-1)^{j - i} e_{j - i})` of size `m + n` are inverse to each other and `det H = 1`
(`Port/TauCeti/CompleteElementary`). Jacobi's complementary-minor identity for them
(`det_submatrix_hsymmToeplitz`, `Port/TauCeti/ToeplitzMinor`), applied with the box shuffle of `μ`
(`Port/TauCeti/BoxShuffle`, sign `(-1)^{|μ|}`), equates the Jacobi–Trudi minor of `H` (reversed and
transposed) with the dual minor of `E`, whose row and column signs cancel the shuffle signs. The
statement for a pair of diagrams `inner`, `outer` (skew form) is proved, and the straight case is
`inner = ⊥`. Patch1's Jacobi–Trudi identity `TauCeti.schurPoly_eq_det_hsymmInt` then gives the
partition form.

## Ported declarations (namespace `FKNonneg.Port`)

* `YoungDiagram.sum_colLen_eq_card` (from Tau Ceti main `Combinatorics/Young/Diagram.lean:196`;
  not in patch1; proof as there, with the function argument of `Fin.sum_univ_eq_sum_range`
  given explicitly).
* `YoungDiagram.det_skew_hsymmInt_eq_det_skew_esymmInt`,
  `YoungDiagram.det_hsymmInt_eq_det_esymmInt` (and four private helpers), proofs as in Tau Ceti
  up to the name adaptations below.
* `schurPoly_eq_det_esymmInt` (Tau Ceti main's `Nat.Partition.schurPoly_eq_det_esymmInt`).

Adaptations: Tau Ceti's root namespace `YoungDiagram` is kept below `FKNonneg.Port` (as in
`Port/TauCeti/BoxShuffle`), so the diagram is written `_root_.YoungDiagram` and dot notation on
ported names is replaced by explicit names. `TauCeti.diagramSchurPoly_eq_det_esymmInt` is not
ported (unused). Patch1's Jacobi–Trudi takes `μ.parts.card ≤ r`, supplied by
`YoungDiagram.colLen_zero_ofPartition`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, (1.7), (2.9).
-/

open MvPolynomial

namespace FKNonneg

/-! ### The dual Jacobi–Trudi identity in determinant form (port) -/

namespace Port

namespace YoungDiagram

open TauCeti Finset _root_.YoungDiagram

/-- The column lengths of a Young diagram, summed over any range of columns containing all of
them, count its cells (Tau Ceti main `Combinatorics/Young/Diagram.lean:196`, not in patch1). -/
theorem sum_colLen_eq_card (μ : _root_.YoungDiagram) {k : ℕ} (hk : μ.rowLen 0 ≤ k) :
    ∑ j : Fin k, μ.colLen j = μ.card := by
  rw [Fin.sum_univ_eq_sum_range (fun j => μ.colLen j), ← μ.card_transpose,
    card_eq_sum_range_rowLen μ.transpose (by simpa using hk)]
  simp only [rowLen_transpose]

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The box shuffle of `μ` sends the index `q < m`, the image of `q` under the splitting `e` of
`Fin (m + n)` as `Fin n ⊕ Fin m`, to `μ_{m-1-q} + q`. -/
private theorem boxShufflePerm_comp_inr (μ : _root_.YoungDiagram) {m n : ℕ}
    (hm : μ.colLen 0 ≤ m) (hn : μ.rowLen 0 ≤ n) (e : Fin n ⊕ Fin m ≃ Fin (m + n))
    (he : e = (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv) (q : Fin m) :
    (((boxShufflePerm hm hn ∘ e ∘ Sum.inr) q : Fin (m + n)) : ℕ) =
      μ.rowLen (m - (q + 1)) + q := by
  simp [he, boxShufflePerm_apply_val, boxShuffle_def]

/-- The box shuffle of `μ` sends the index `m + j`, the image of `j < n` under the splitting `e`
of `Fin (m + n)` as `Fin n ⊕ Fin m`, to `m + j - μ'ⱼ`. -/
private theorem boxShufflePerm_comp_inl (μ : _root_.YoungDiagram) {m n : ℕ}
    (hm : μ.colLen 0 ≤ m) (hn : μ.rowLen 0 ≤ n) (e : Fin n ⊕ Fin m ≃ Fin (m + n))
    (he : e = (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv) (j : Fin n) :
    (((boxShufflePerm hm hn ∘ e ∘ Sum.inl) j : Fin (m + n)) : ℕ) = m + j - μ.colLen j := by
  simp [he, boxShufflePerm_apply_val, boxShuffle_def]

/-- The minor of the complete-symmetric Toeplitz matrix `H` on the first `m` rows shuffled by
`inner` and the first `m` columns shuffled by `outer` is the skew Jacobi–Trudi matrix, reversed
and transposed. -/
private theorem submatrix_hsymmToeplitz_boxShufflePerm (inner outer : _root_.YoungDiagram)
    {m n : ℕ} (him : inner.colLen 0 ≤ m) (hin : inner.rowLen 0 ≤ n) (hom : outer.colLen 0 ≤ m)
    (hon : outer.rowLen 0 ≤ n) (e : Fin n ⊕ Fin m ≃ Fin (m + n))
    (he : e = (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv) :
    (hsymmToeplitz σ R (m + n)).submatrix (⇑(boxShufflePerm him hin) ∘ ⇑e ∘ Sum.inr)
      (⇑(boxShufflePerm hom hon) ∘ ⇑e ∘ Sum.inr) = ((Matrix.of fun i j : Fin m =>
        hsymmInt σ R ((outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ))).submatrix
          Fin.revPerm Fin.revPerm).transpose := by
  refine Matrix.ext fun p q ↦ ?_
  rw [Matrix.submatrix_apply, hsymmToeplitz_apply, boxShufflePerm_comp_inr inner him hin e he,
    boxShufflePerm_comp_inr outer hom hon e he]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply,
    Fin.val_rev]
  congr 1
  omega

omit [DecidableEq σ] in
/-- The complementary minor of the elementary-symmetric Toeplitz matrix `E`, stripped of its
signs, is the dual skew Jacobi–Trudi matrix, and the row signs `(-1)^{m + j - outer'ⱼ}` and the
column signs `(-1)^{m + k - inner'ₖ}` leave `(-1)^{|outer| + |inner|}`. -/
private theorem complementary_minor_boxShufflePerm (inner outer : _root_.YoungDiagram) {m n : ℕ}
    (him : inner.colLen 0 ≤ m) (hin : inner.rowLen 0 ≤ n) (hom : outer.colLen 0 ≤ m)
    (hon : outer.rowLen 0 ≤ n) (e : Fin n ⊕ Fin m ≃ Fin (m + n))
    (he : e = (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv) :
    (Matrix.of fun j k : Fin n => esymmInt σ R
      ((((boxShufflePerm him hin ∘ e ∘ Sum.inl) k : Fin (m + n)) : ℤ) -
        ((boxShufflePerm hom hon ∘ e ∘ Sum.inl) j : ℕ))) =
      Matrix.of (fun i j : Fin n =>
        esymmInt σ R ((outer.colLen i : ℤ) - inner.colLen j - (i : ℕ) + (j : ℕ))) ∧
    (∏ j : Fin n, (-1 : MvPolynomial σ R) ^ (((boxShufflePerm hom hon ∘ e ∘ Sum.inl) j :
      Fin (m + n)) : ℕ)) * ∏ k : Fin n, (-1 : MvPolynomial σ R) ^
        (((boxShufflePerm him hin ∘ e ∘ Sum.inl) k : Fin (m + n)) : ℕ) =
      (-1) ^ (outer.card + inner.card) := by
  have hcol {μ : _root_.YoungDiagram} (hm : μ.colLen 0 ≤ m) (j : ℕ) : μ.colLen j ≤ m :=
    (μ.colLen_anti 0 j j.zero_le).trans hm
  refine ⟨Matrix.ext fun j k ↦ ?_, ?_⟩
  · rw [Matrix.of_apply, Matrix.of_apply, boxShufflePerm_comp_inl inner him hin e he,
      boxShufflePerm_comp_inl outer hom hon e he]
    congr 1
    have := hcol him k
    have := hcol hom j
    omega
  rw [← sum_colLen_eq_card outer hon, ← sum_colLen_eq_card inner hin,
    ← sum_add_distrib, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [boxShufflePerm_comp_inl inner him hin e he, boxShufflePerm_comp_inl outer hom hon e he,
    ← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := _ + _)]
  have := hcol him j
  have := hcol hom j
  congr 1
  omega

/-- **The skew `h`-determinant of the rows equals the skew `e`-determinant of the columns.** For
Young diagrams `inner` and `outer` with at most `m` rows and at most `n` columns,
`det (h_{λᵢ - μⱼ - i + j})_{i, j < m} = det (e_{λ'ᵢ - μ'ⱼ - i + j})_{i, j < n}` (`λ = outer`,
`μ = inner`; `h_k = e_k = 0` for `k < 0`; no containment assumed). -/
theorem det_skew_hsymmInt_eq_det_skew_esymmInt (inner outer : _root_.YoungDiagram) {m n : ℕ}
    (him : inner.colLen 0 ≤ m) (hin : inner.rowLen 0 ≤ n) (hom : outer.colLen 0 ≤ m)
    (hon : outer.rowLen 0 ≤ n) :
    (Matrix.of fun i j : Fin m =>
      hsymmInt σ R ((outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ))).det =
      (Matrix.of fun i j : Fin n =>
        esymmInt σ R ((outer.colLen i : ℤ) - inner.colLen j - (i : ℕ) + (j : ℕ))).det := by
  -- Split `Fin (m + n)` as `Fin n ⊕ Fin m`, so that the `Fin m` part is the first `m` indices.
  set e := (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv with he
  obtain ⟨hE, hsigns⟩ :=
    complementary_minor_boxShufflePerm (σ := σ) (R := R) inner outer him hin hom hon e he
  -- Jacobi's complementary-minor identity for the two Toeplitz matrices relates the two minors.
  have key := det_submatrix_hsymmToeplitz σ R (m + n) e (boxShufflePerm hom hon)
    (boxShufflePerm him hin)
  rw [submatrix_hsymmToeplitz_boxShufflePerm inner outer him hin hom hon e he,
    det_submatrix_esymmToeplitz, hE, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
    sign_boxShufflePerm, sign_boxShufflePerm] at key
  rw [key, mul_right_comm _ (Matrix.det _), hsigns]
  -- Both signs are `(-1)^{|outer| + |inner|}`, and they cancel.
  have hsq : ((-1 : MvPolynomial σ R) ^ (outer.card + inner.card)) ^ 2 = 1 := by
    rw [← pow_mul, (even_two.mul_left _).neg_one_pow]
  push_cast
  linear_combination (Matrix.of fun i j : Fin n =>
    esymmInt σ R ((outer.colLen i : ℤ) - inner.colLen j - (i : ℕ) + (j : ℕ))).det * hsq

/-- **The `h`-determinant of the rows equals the `e`-determinant of the columns.** For a Young
diagram `μ` with at most `m` rows and at most `n` columns,
`det (h_{μᵢ - i + j})_{i, j < m} = det (e_{μ'ᵢ - i + j})_{i, j < n}`. The case `inner = ⊥` of
`det_skew_hsymmInt_eq_det_skew_esymmInt`. -/
theorem det_hsymmInt_eq_det_esymmInt (μ : _root_.YoungDiagram) {m n : ℕ} (hm : μ.colLen 0 ≤ m)
    (hn : μ.rowLen 0 ≤ n) :
    (Matrix.of fun i j : Fin m => hsymmInt σ R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det =
      (Matrix.of fun i j : Fin n => esymmInt σ R ((μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  simpa using det_skew_hsymmInt_eq_det_skew_esymmInt (σ := σ) (R := R) ⊥ μ (by simp) (by simp)
    hm hn

end YoungDiagram

end Port

/-! ### ported: dual Jacobi–Trudi (proof of Lemma 5.9) -/

namespace Port
/-- Dual Jacobi–Trudi: `s_μ = det (e_{μ'_i - i + j})_{0 ≤ i, j < r}` for `r ≥ μ_1`
(Tau Ceti main `Schur/DualJacobiTrudi.lean:238`). -/
theorem schurPoly_eq_det_esymmInt {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    {n : ℕ} (μ : n.Partition) {r : ℕ} (hr : (YoungDiagram.ofPartition μ).rowLen 0 ≤ r) :
    TauCeti.schurPoly σ R μ =
      (Matrix.of fun i j : Fin r =>
        esymmInt σ R (((YoungDiagram.ofPartition μ).colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  -- Jacobi–Trudi (patch1) with `colLen 0 = #parts` rows, then the determinant identity above.
  rw [TauCeti.schurPoly_eq_det_hsymmInt μ (YoungDiagram.colLen_zero_ofPartition μ).ge,
    YoungDiagram.det_hsymmInt_eq_det_esymmInt _ le_rfl hr]
end Port

end FKNonneg
