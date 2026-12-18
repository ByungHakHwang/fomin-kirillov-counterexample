import FKNonneg.Algebra.Relabel
import FKNonneg.Algebra.Grading
import FKNonneg.Symm.HE
import FKNonneg.Port.TauCeti.DualJacobiTrudi
import FKNonneg.Pieri.Complete
import FKNonneg.Symm.Schur

/-!
# The involution `ω` on Schur polynomials in Dunkl elements

Lemma 5.9, last assertion (`lem_symmetry`): `ω(s_λ(θ_1, …, θ_k)) = s_{λ'}(θ_1, …, θ_{n-k})`, where
`ω` (Lean `omegaAut`) is the automorphism of §5.6 with `ω([ij]) = [n+1-j, n+1-i]`. The Lean
statement has no hypothesis that `λ` fits in the `k × (n-k)` rectangle. The file also proves the
two-column dual Jacobi–Trudi identity `s_{(2^b,1^{a-b})} = e_a e_b - e_{a+1} e_{b-1}`
(`schurPoly_twoCol`).

The paper obtains Lemma 5.9 from results of Fomin and Kirillov [FK99, (11.2) and (11.3)]. The Lean
proof is direct: it writes `s_λ(x_1, …, x_k)` as a determinant in the `e_m(x_1, …, x_k)` by the
dual Jacobi–Trudi identity, applies `ω(e_m(θ_1, …, θ_k)) = h_m(θ_1, …, θ_{n-k})` entry by entry
(from `ω(θ_i) = -θ_{n+1-i}` and the identity `h_m(θ_1, …, θ_{n-k}) = (-1)^m e_m(θ_{n-k+1}, …, θ_n)`
of the proof of Corollary 2.2), and recognizes the Jacobi–Trudi determinant of `s_{λ'}` in `n - k`
variables.
-/

open MvPolynomial

namespace FKNonneg

/-! ### Auxiliary lemmas -/

namespace SymmetryAux

theorem colLen_eq_of_mem_iff (μ : YoungDiagram) (j c : ℕ) (h : ∀ i, (i, j) ∈ μ ↔ i < c) :
    μ.colLen j = c :=
  eq_of_forall_lt_iff fun i => YoungDiagram.mem_iff_lt_colLen.symm.trans (h i)

theorem rowLen_twoCol_zero {a b : ℕ} (hba : b ≤ a) (hb : 1 ≤ b) :
    (YoungDiagram.ofPartition (twoCol a b hba)).rowLen 0 = 2 :=
  SchurAux.rowLen_eq_of_mem_iff _ _ _ fun j => by rw [SchurAux.mem_twoCol hba]; omega

theorem colLen_twoCol_zero {a b : ℕ} (hba : b ≤ a) :
    (YoungDiagram.ofPartition (twoCol a b hba)).colLen 0 = a :=
  colLen_eq_of_mem_iff _ _ _ fun i => by rw [SchurAux.mem_twoCol hba]; omega

theorem colLen_twoCol_one {a b : ℕ} (hba : b ≤ a) :
    (YoungDiagram.ofPartition (twoCol a b hba)).colLen 1 = b :=
  colLen_eq_of_mem_iff _ _ _ fun i => by rw [SchurAux.mem_twoCol hba]; omega

open FKAlg

/-- `e_d(-y) = (-1)^d e_d(y)`. -/
theorem aeval_neg_X_esymm (σ : Type*) [Fintype σ] (R : Type*) [CommRing R] (d : ℕ) :
    aeval (fun s : σ => (-1 : R) • X s) (esymm σ R d) = (-1 : R) ^ d • esymm σ R d := by
  rw [esymm, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_powersetCard] at ht
  simp only [map_prod, aeval_X, smul_eq_C_mul, Finset.prod_mul_distrib, Finset.prod_const, ht.2,
    map_pow]

/-- The first `n - k` indices `I = [n - k]` (0-based). -/
def lowSet (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) < n - k

/-- `Fin (n - k) ≃ I`. -/
def lowEquiv (n k : ℕ) : Fin (n - k) ≃ ↥(lowSet n k) where
  toFun i := ⟨⟨i, lt_of_lt_of_le i.2 (Nat.sub_le n k)⟩, by simp [lowSet]⟩
  invFun j := ⟨j.1, by have := j.2; simp only [lowSet, Finset.mem_filter] at this; exact this.2⟩
  left_inv i := rfl
  right_inv j := rfl

/-- `Fin k ≃ Iᶜ = {n - k, …, n - 1}`, `s ↦ n - 1 - s`. -/
def highEquiv (n k : ℕ) (hkn : k ≤ n) : Fin k ≃ ↥(lowSet n k)ᶜ where
  toFun s := ⟨⟨n - (s + 1), by omega⟩, by simp [lowSet]; omega⟩
  invFun j := ⟨n - ((j.1 : ℕ) + 1), by
    have h1 := j.2; have h2 := j.1.2
    simp only [lowSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    omega⟩
  left_inv s := by ext; simp only; have := s.2; omega
  right_inv j := by
    have h1 := j.2; have h2 := j.1.2
    simp only [lowSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    ext; simp only; omega

/-- `ω(f(θ_1, …, θ_k)) = f(-θ_n, …, -θ_{n-k+1})`. -/
theorem omegaAut_evalTheta (R : Type*) [CommRing R] {n k : ℕ} (hkn : k ≤ n)
    (p : MvPolynomial (Fin k) R) :
    omegaAut R n (evalTheta R n (fun i : Fin k => (i : ℕ)) p) =
      evalTheta R n (fun s : Fin k => n - ((s : ℕ) + 1)) (aeval (fun s => (-1 : R) • X s) p) := by
  have := algHom_evalTheta R (omegaAut R n).toAlgHom (fun i : Fin k => (i : ℕ))
    (fun s : Fin k => n - ((s : ℕ) + 1)) (fun _ => -1) (fun s => by
      have hs : (s : ℕ) < n := lt_of_lt_of_le s.2 hkn
      rw [AlgEquiv.toAlgHom_apply, thetaN_of_lt R hs, omegaAut_theta, thetaN_of_lt R (by omega),
        neg_one_smul]
      congr 2) p
  simpa using this

/-- `ω(e_d(θ_1, …, θ_k)) = h_d(θ_1, …, θ_{n-k})`. -/
theorem omegaAut_evalTheta_esymm (K : Type*) [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) (d : ℕ) :
    omegaAut K n (evalTheta K n (fun i : Fin k => (i : ℕ)) (esymm (Fin k) K d)) =
      evalTheta K n (fun i : Fin (n - k) => (i : ℕ)) (hsymm (Fin (n - k)) K d) := by
  rw [omegaAut_evalTheta K hkn, aeval_neg_X_esymm, map_smul]
  have h2 : evalTheta K n (fun s : Fin k => n - ((s : ℕ) + 1)) (esymm (Fin k) K d) =
      eThetaSet K n (lowSet n k)ᶜ d := by
    rw [eThetaSet, ← rename_esymm (R := K) (n := d) (e := highEquiv n k hkn), evalTheta_rename]
    rfl
  have h3 : evalTheta K n (fun i : ↥(lowSet n k) => ((i : Fin n) : ℕ)) (hsymm _ K d) =
      evalTheta K n (fun i : Fin (n - k) => (i : ℕ)) (hsymm (Fin (n - k)) K d) := by
    rw [← rename_hsymm (R := K) (n := d) (e := lowEquiv n k), evalTheta_rename]
    rfl
  rw [h2, eThetaSet_compl, h3, Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- `ω(e_m(θ_1, …, θ_k)) = h_m(θ_1, …, θ_{n-k})` for `m ∈ ℤ`. -/
theorem omegaAut_evalTheta_esymmInt (K : Type*) [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n)
    (m : ℤ) :
    omegaAut K n (evalTheta K n (fun i : Fin k => (i : ℕ)) (Port.esymmInt (Fin k) K m)) =
      evalTheta K n (fun i : Fin (n - k) => (i : ℕ)) (TauCeti.hsymmInt (Fin (n - k)) K m) := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Port.esymmInt_natCast, TauCeti.hsymmInt_natCast]
    exact omegaAut_evalTheta_esymm K hkn d
  · rw [Port.esymmInt_of_neg hm, TauCeti.hsymmInt_of_neg hm, map_zero, map_zero, map_zero]

open scoped IsMulCommutative

/-- Evaluation at Dunkl elements as an algebra map into the commutative `thetaSub`. -/
noncomputable def evSub (R : Type*) [CommRing R] (n : ℕ) {σ : Type*} (v : σ → ℕ) :
    MvPolynomial σ R →ₐ[R] thetaSub R n :=
  aeval fun s => (⟨thetaN R n (v s), thetaN_mem R (v s)⟩ : thetaSub R n)

theorem coe_evSub (R : Type*) [CommRing R] (n : ℕ) {σ : Type*} (v : σ → ℕ)
    (p : MvPolynomial σ R) : (evSub R n v p : FKAlg R n) = evalTheta R n v p := rfl

/-- If `ω(f_{ij}(θ_1, …, θ_k)) = g_{ij}(θ_1, …, θ_{n-k})` entry by entry, then the same holds for
the determinants (computed in the commutative subalgebra `thetaSub`). -/
theorem omegaAut_evalTheta_det (R : Type*) [CommRing R] {n k : ℕ} (hkn : k ≤ n) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin k) R))
    (N : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (n - k)) R))
    (h : ∀ i j, omegaAut R n (evalTheta R n (fun s : Fin k => (s : ℕ)) (M i j)) =
      evalTheta R n (fun s : Fin (n - k) => (s : ℕ)) (N i j)) :
    omegaAut R n (evalTheta R n (fun s : Fin k => (s : ℕ)) M.det) =
      evalTheta R n (fun s : Fin (n - k) => (s : ℕ)) N.det := by
  let Φ : MvPolynomial (Fin k) R →ₐ[R] thetaSub R n :=
    (evSub R n (fun s : Fin k => n - ((s : ℕ) + 1))).comp (aeval fun s => (-1 : R) • X s)
  have hΦ : ∀ p, (Φ p : FKAlg R n) = omegaAut R n (evalTheta R n (fun s : Fin k => (s : ℕ)) p) :=
    fun p => by rw [omegaAut_evalTheta R hkn]; rfl
  rw [← hΦ, ← coe_evSub, AlgHom.map_det, AlgHom.map_det]
  congr 2
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, hΦ, coe_evSub]
  exact h i j

end SymmetryAux

/-! ### Lemma 5.9, last assertion -/

open FKAlg in
/-- Lemma 5.9, last assertion: `ω(s_μ(θ_1, …, θ_k)) = s_{μ'}(θ_1, …, θ_{n-k})` for every
partition `μ` (the paper's `λ`), without the hypothesis that `μ` fits in the `k × (n-k)`
rectangle. -/
theorem lem_symmetry (K : Type*) [Field K] [CharZero K] {m : ℕ} (μ : m.Partition) (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k < n) :
    omegaAut K n (schurTheta K n k μ) = schurTheta K n (n - k) μ.conjugate := by
  have _ := hk  -- `1 ≤ k` is not needed (the identity also holds for `k = 0`)
  have hr : μ.conjugate.parts.card ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by
    rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.colLen_transpose]
  unfold schurTheta
  rw [Port.schurPoly_eq_det_esymmInt K μ le_rfl,
    TauCeti.schurPoly_eq_det_hsymmInt (R := K) μ.conjugate hr]
  refine SymmetryAux.omegaAut_evalTheta_det K hkn.le _ _ fun i j => ?_
  simp only [Matrix.of_apply, YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
  exact SymmetryAux.omegaAut_evalTheta_esymmInt K hkn.le _

/-! ### The two-column dual Jacobi–Trudi identity -/

/-- `s_{(2^b, 1^{a-b})} = e_a e_b - e_{a+1} e_{b-1}` for `a ≥ b ≥ 1` (dual Jacobi–Trudi, `λ' = (a,b)`). -/
theorem schurPoly_twoCol (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    (a b : ℕ) (hba : b ≤ a) (hb : 1 ≤ b) :
    TauCeti.schurPoly σ R (twoCol a b hba) =
      esymm σ R a * esymm σ R b - esymm σ R (a + 1) * esymm σ R (b - 1) := by
  rw [Port.schurPoly_eq_det_esymmInt R (twoCol a b hba)
    (le_of_eq (SymmetryAux.rowLen_twoCol_zero hba hb)), Matrix.det_fin_two]
  simp only [Matrix.of_apply, SymmetryAux.colLen_twoCol_zero, SymmetryAux.colLen_twoCol_one,
    Fin.val_zero, Fin.val_one]
  rw [show (a : ℤ) - ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((a : ℕ) : ℤ) by push_cast; ring,
    show (a : ℤ) - ((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
    show (b : ℤ) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = ((b - 1 : ℕ) : ℤ) by omega,
    show (b : ℤ) - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((b : ℕ) : ℤ) by push_cast; ring]
  simp only [Port.esymmInt_natCast]

end FKNonneg
