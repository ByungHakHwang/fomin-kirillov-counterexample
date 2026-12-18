import FKNonneg.Vendor.SchubertLift.Action
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.GroupAction.Ring

-- Adapted from SchubertLift, `formal/SchubertLift/Poly/DividedDiff.lean` at commit d22d702 (see `CREDITS.md`).

/-!
# From SchubertLift: `Poly/DividedDiff.lean`

* Changes from the source, which was written for Lean v4.33.1: `import Mathlib` replaced
  by narrow imports; the deprecated `if_pos`/`if_neg`/`if_true`/`if_false` replaced by
  `ite_eq_left`/`ite_eq_right`/`ite_true`/`ite_false` (same statements); and the API fixes for Mathlib's
  `MvPolynomial.coeff` (`coeff m f` → `f.coeff m`; `coeff_zero` →
  `AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply`; 2 lines).
  Every declaration, statement and proof is otherwise verbatim.
* References to "the paper" in this file are to SchubertLift's own notes, not to the paper
  formalized in `FKNonneg/Paper.lean`.
-/

/-!
# Divided differences

`∂ᵢ f = (f - sᵢ f)/(xᵢ - xᵢ₊₁)`, as an `A`-linear endomorphism `dd i` of `Poly A` (over an
arbitrary commutative ring `A`), together with its basic properties: `∂ᵢ² = 0`, the Leibniz
rule, conjugation by permutations, commutation of far-apart divided differences, the braid
relation, naturality in the coefficient ring, and the effect on degree, homogeneity and
variable support.

Operator products act on the rightmost factor first: `dd i (dd j f)` is `∂ᵢ ∂ⱼ f`.
-/

namespace SchubertLift

open MvPolynomial
open Perm (s Sn)

variable {A : Type*} [CommRing A]

/-! ### Definition -/

/-- The underlying function of `dd i`: the unique `g` with `(xᵢ - xᵢ₊₁) g = f - sᵢ f`. -/
noncomputable def ddFun (i : ℕ) (f : Poly A) : Poly A :=
  Classical.choose (exists_X_sub_X_mul_eq_sub_smul i f)

theorem ddFun_spec (i : ℕ) (f : Poly A) : (X i - X (i + 1)) * ddFun i f = f - s i • f :=
  Classical.choose_spec (exists_X_sub_X_mul_eq_sub_smul i f)

theorem ddFun_eq_of_mul_eq {i : ℕ} {f g : Poly A} (h : (X i - X (i + 1)) * g = f - s i • f) :
    ddFun i f = g :=
  X_sub_X_mul_cancel (i := i) (j := i + 1) (by omega) (by rw [ddFun_spec, h])

/-- The divided difference `∂ᵢ f = (f - sᵢ f)/(xᵢ - xᵢ₊₁)`, as an `A`-linear endomorphism. -/
noncomputable def dd (i : ℕ) : Module.End A (Poly A) where
  toFun := ddFun i
  map_add' f g := ddFun_eq_of_mul_eq (by
    rw [mul_add, ddFun_spec, ddFun_spec, smul_add]; ring)
  map_smul' a f := ddFun_eq_of_mul_eq (by
    rw [RingHom.id_apply, mul_smul_comm, ddFun_spec, smul_smul_A, smul_sub])

theorem dd_apply (i : ℕ) (f : Poly A) : dd i f = ddFun i f := rfl

theorem dd_spec (i : ℕ) (f : Poly A) : (X i - X (i + 1)) * dd i f = f - s i • f :=
  ddFun_spec i f

theorem dd_eq_of_mul_eq {i : ℕ} {f g : Poly A} (h : (X i - X (i + 1)) * g = f - s i • f) :
    dd i f = g :=
  ddFun_eq_of_mul_eq h

/-! ### Basic properties -/

/-- `∂ᵢ f` is `sᵢ`-invariant. -/
theorem dd_smul_s_self (i : ℕ) (f : Poly A) : s i • dd i f = dd i f := by
  symm
  apply dd_eq_of_mul_eq
  have h := congrArg (fun g => s i • g) (dd_spec i f)
  simp only [smul_mul', smul_sub', smul_X, Perm.s_apply_self, Perm.s_apply_succ, smul_smul,
    Perm.s_mul_s, one_smul] at h
  linear_combination -h

theorem dd_eq_zero_iff {i : ℕ} {f : Poly A} : dd i f = 0 ↔ s i • f = f := by
  constructor
  · intro h
    have := dd_spec i f
    rw [h, mul_zero] at this
    exact (sub_eq_zero.mp this.symm).symm
  · intro h
    exact dd_eq_of_mul_eq (by rw [h, sub_self, mul_zero])

theorem dd_eq_zero_of_smul_eq {i : ℕ} {f : Poly A} (h : s i • f = f) : dd i f = 0 :=
  dd_eq_zero_iff.mpr h

/-- `∂ᵢ² = 0`. -/
theorem dd_dd (i : ℕ) (f : Poly A) : dd i (dd i f) = 0 :=
  dd_eq_zero_of_smul_eq (dd_smul_s_self i f)

@[simp] theorem dd_zero (i : ℕ) : dd i (0 : Poly A) = 0 := map_zero _

@[simp] theorem dd_C (i : ℕ) (a : A) : dd i (C a) = 0 :=
  dd_eq_zero_of_smul_eq (smul_C _ _)

@[simp] theorem dd_one (i : ℕ) : dd i (1 : Poly A) = 0 :=
  dd_eq_zero_of_smul_eq (smul_one _)

@[simp] theorem dd_X_self (i : ℕ) : dd i (X i : Poly A) = 1 :=
  dd_eq_of_mul_eq (by rw [mul_one, smul_X, Perm.s_apply_self])

@[simp] theorem dd_X_succ (i : ℕ) : dd i (X (i + 1) : Poly A) = -1 :=
  dd_eq_of_mul_eq (by rw [smul_X, Perm.s_apply_succ]; ring)

theorem dd_X_of_ne {i j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) : dd i (X j : Poly A) = 0 :=
  dd_eq_zero_of_smul_eq (by rw [smul_X, Perm.s_apply_of_ne i h1 h2])

/-- Leibniz rule (paper eq. `intro-Leibniz`, base case). -/
theorem dd_mul (i : ℕ) (f g : Poly A) : dd i (f * g) = dd i f * g + (s i • f) * dd i g := by
  apply dd_eq_of_mul_eq
  have h1 := dd_spec i f
  have h2 := dd_spec i g
  rw [smul_mul']
  linear_combination g * h1 + (s i • f) * h2

theorem dd_mul_of_smul_eq {i : ℕ} {f : Poly A} (h : s i • f = f) (g : Poly A) :
    dd i (f * g) = f * dd i g := by
  rw [dd_mul, dd_eq_zero_of_smul_eq h, h, zero_mul, zero_add]

theorem dd_mul_of_smul_eq' {i : ℕ} (f : Poly A) {g : Poly A} (h : s i • g = g) :
    dd i (f * g) = dd i f * g := by
  rw [dd_mul, dd_eq_zero_of_smul_eq h, mul_zero, add_zero]

theorem dd_C_mul (i : ℕ) (a : A) (f : Poly A) : dd i (C a * f) = C a * dd i f :=
  dd_mul_of_smul_eq (smul_C _ _) f

theorem dd_add (i : ℕ) (f g : Poly A) : dd i (f + g) = dd i f + dd i g := map_add _ _ _

theorem dd_sum {ι : Type*} (i : ℕ) (t : Finset ι) (f : ι → Poly A) :
    dd i (∑ j ∈ t, f j) = ∑ j ∈ t, dd i (f j) := map_sum _ _ _

theorem dd_sub (i : ℕ) (f g : Poly A) : dd i (f - g) = dd i f - dd i g := map_sub _ _ _

theorem dd_neg (i : ℕ) (f : Poly A) : dd i (-f) = -dd i f := map_neg _ _

theorem dd_smul_A (i : ℕ) (a : A) (f : Poly A) : dd i (a • f) = a • dd i f := map_smul _ _ _

/-! ### Conjugation by permutations -/

/-- If `w i = j` and `w (i+1) = j+1` then `w sᵢ = sⱼ w`. -/
theorem Perm.mul_s_eq_s_mul_of_apply {w : Perm} {i j : ℕ} (h1 : w i = j) (h2 : w (i + 1) = j + 1) :
    w * s i = s j * w := by
  ext k
  simp only [Perm.mul_apply]
  by_cases hk1 : k = i
  · rw [hk1, Perm.s_apply_self, h2, h1, Perm.s_apply_self]
  by_cases hk2 : k = i + 1
  · rw [hk2, Perm.s_apply_succ, h1, h2, Perm.s_apply_succ]
  · rw [Perm.s_apply_of_ne i hk1 hk2, Perm.s_apply_of_ne j]
    · intro h; rw [← h1] at h; exact hk1 (w.injective h)
    · intro h; rw [← h2] at h; exact hk2 (w.injective h)

/-- Conjugation: if `w i = j` and `w (i+1) = j+1` then `w ∂ᵢ = ∂ⱼ w`. -/
theorem smul_dd_of_apply {w : Perm} {i j : ℕ} (h1 : w i = j) (h2 : w (i + 1) = j + 1)
    (f : Poly A) : w • dd i f = dd j (w • f) := by
  symm
  apply dd_eq_of_mul_eq
  have h := congrArg (fun g => w • g) (dd_spec i f)
  simp only [smul_mul', smul_sub', smul_X, h1, h2, smul_smul,
    Perm.mul_s_eq_s_mul_of_apply h1 h2] at h
  rw [← smul_smul] at h
  exact h

theorem s_smul_dd_of_far {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) (f : Poly A) :
    s j • dd i f = dd i (s j • f) :=
  smul_dd_of_apply (Perm.s_apply_of_ne j (by omega) (by omega))
    (Perm.s_apply_of_ne j (by omega) (by omega)) f

theorem s_smul_X_sub_X_of_far {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    s j • (X i - X (i + 1) : Poly A) = X i - X (i + 1) := by
  rw [smul_sub', smul_X, smul_X, Perm.s_apply_of_ne j (j := i) (by omega) (by omega),
    Perm.s_apply_of_ne j (j := i + 1) (by omega) (by omega)]

/-- Commutation of far-apart divided differences. -/
theorem dd_dd_comm {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) (f : Poly A) :
    dd i (dd j f) = dd j (dd i f) := by
  apply dd_eq_of_mul_eq
  have h' : j + 2 ≤ i ∨ i + 2 ≤ j := h.symm
  rw [s_smul_dd_of_far h', ← dd_sub, ← dd_spec i f, dd_mul_of_smul_eq (s_smul_X_sub_X_of_far h)]

/-! ### The braid relation -/

/-- Key identity for the braid relation: `Δ · ∂ᵢ ∂ᵢ₊₁ ∂ᵢ f` with
`Δ = (xᵢ - xᵢ₊₁)(xᵢ - xᵢ₊₂)(xᵢ₊₁ - xᵢ₊₂)` is the alternating sum of `f` over `⟨sᵢ, sᵢ₊₁⟩`. -/
theorem braid_aux (i : ℕ) (f : Poly A) :
    (X i - X (i + 1)) * ((X i - X (i + 1 + 1)) *
        ((X (i + 1) - X (i + 1 + 1)) * dd i (dd (i + 1) (dd i f))))
      = f - s i • f - s (i + 1) • f + (s (i + 1) * s i) • f + (s i * s (i + 1)) • f
        - (s i * s (i + 1) * s i) • f := by
  have E1 : (X i - X (i + 1)) * dd i f = f - s i • f := dd_spec i f
  have E2 : (X (i + 1) - X (i + 1 + 1)) * dd (i + 1) (dd i f)
      = dd i f - s (i + 1) • dd i f := dd_spec (i + 1) (dd i f)
  have E3 : (X i - X (i + 1)) * dd i (dd (i + 1) (dd i f))
      = dd (i + 1) (dd i f) - s i • dd (i + 1) (dd i f) := dd_spec i _
  have I1 : s i • dd i f = dd i f := dd_smul_s_self i f
  have E1' : (X i - X (i + 1 + 1)) * (s (i + 1) • dd i f)
      = s (i + 1) • f - (s (i + 1) * s i) • f := by
    have h := congrArg (fun g => s (i + 1) • g) E1
    simp only [smul_mul', smul_sub', smul_X, smul_smul] at h
    rwa [Perm.s_apply_of_ne (i + 1) (j := i) (by omega) (by omega), Perm.s_apply_self] at h
  have E1'' : (X (i + 1) - X (i + 1 + 1)) * ((s i * s (i + 1)) • dd i f)
      = (s i * s (i + 1)) • f - (s i * s (i + 1) * s i) • f := by
    have h := congrArg (fun g => (s i * s (i + 1)) • g) E1
    simp only [smul_mul', smul_sub', smul_X, smul_smul, Perm.mul_apply] at h
    rwa [Perm.s_apply_of_ne (i + 1) (j := i) (by omega) (by omega), Perm.s_apply_self,
      Perm.s_apply_self, Perm.s_apply_of_ne i (j := i + 1 + 1) (by omega) (by omega)] at h
  have E2' : (X i - X (i + 1 + 1)) * (s i • dd (i + 1) (dd i f))
      = dd i f - (s i * s (i + 1)) • dd i f := by
    have h := congrArg (fun g => s i • g) E2
    simp only [smul_mul', smul_sub', smul_X, smul_smul, I1] at h
    rwa [Perm.s_apply_succ, Perm.s_apply_of_ne i (j := i + 1 + 1) (by omega) (by omega)] at h
  linear_combination (X i - X (i + 1 + 1)) * (X (i + 1) - X (i + 1 + 1)) * E3
    + (X i - X (i + 1 + 1)) * E2 - (X (i + 1) - X (i + 1 + 1)) * E2' + E1 - E1' + E1''

/-- The mirror image of `braid_aux`, for `∂ᵢ₊₁ ∂ᵢ ∂ᵢ₊₁ f`. -/
theorem braid_aux' (i : ℕ) (f : Poly A) :
    (X i - X (i + 1)) * ((X i - X (i + 1 + 1)) *
        ((X (i + 1) - X (i + 1 + 1)) * dd (i + 1) (dd i (dd (i + 1) f))))
      = f - s (i + 1) • f - s i • f + (s i * s (i + 1)) • f + (s (i + 1) * s i) • f
        - (s (i + 1) * s i * s (i + 1)) • f := by
  have E1 : (X (i + 1) - X (i + 1 + 1)) * dd (i + 1) f = f - s (i + 1) • f := dd_spec (i + 1) f
  have E2 : (X i - X (i + 1)) * dd i (dd (i + 1) f)
      = dd (i + 1) f - s i • dd (i + 1) f := dd_spec i _
  have E3 : (X (i + 1) - X (i + 1 + 1)) * dd (i + 1) (dd i (dd (i + 1) f))
      = dd i (dd (i + 1) f) - s (i + 1) • dd i (dd (i + 1) f) := dd_spec (i + 1) _
  have I1 : s (i + 1) • dd (i + 1) f = dd (i + 1) f := dd_smul_s_self (i + 1) f
  have E1' : (X i - X (i + 1 + 1)) * (s i • dd (i + 1) f)
      = s i • f - (s i * s (i + 1)) • f := by
    have h := congrArg (fun g => s i • g) E1
    simp only [smul_mul', smul_sub', smul_X, smul_smul] at h
    rwa [Perm.s_apply_succ, Perm.s_apply_of_ne i (j := i + 1 + 1) (by omega) (by omega)] at h
  have E1'' : (X i - X (i + 1)) * ((s (i + 1) * s i) • dd (i + 1) f)
      = (s (i + 1) * s i) • f - (s (i + 1) * s i * s (i + 1)) • f := by
    have h := congrArg (fun g => (s (i + 1) * s i) • g) E1
    simp only [smul_mul', smul_sub', smul_X, smul_smul, Perm.mul_apply] at h
    rwa [Perm.s_apply_succ, Perm.s_apply_of_ne i (j := i + 1 + 1) (by omega) (by omega),
      Perm.s_apply_of_ne (i + 1) (j := i) (by omega) (by omega), Perm.s_apply_succ] at h
  have E2' : (X i - X (i + 1 + 1)) * (s (i + 1) • dd i (dd (i + 1) f))
      = dd (i + 1) f - (s (i + 1) * s i) • dd (i + 1) f := by
    have h := congrArg (fun g => s (i + 1) • g) E2
    simp only [smul_mul', smul_sub', smul_X, smul_smul, I1] at h
    rwa [Perm.s_apply_of_ne (i + 1) (j := i) (by omega) (by omega), Perm.s_apply_self] at h
  linear_combination (X i - X (i + 1)) * (X i - X (i + 1 + 1)) * E3
    + (X i - X (i + 1 + 1)) * E2 - (X i - X (i + 1)) * E2' + E1 - E1' + E1''

/-- The braid relation `∂ᵢ ∂ᵢ₊₁ ∂ᵢ = ∂ᵢ₊₁ ∂ᵢ ∂ᵢ₊₁`. -/
theorem dd_braid (i : ℕ) (f : Poly A) :
    dd i (dd (i + 1) (dd i f)) = dd (i + 1) (dd i (dd (i + 1) f)) := by
  have h3 : (X i - X (i + 1)) * ((X i - X (i + 1 + 1)) *
        ((X (i + 1) - X (i + 1 + 1)) * dd i (dd (i + 1) (dd i f))))
      = (X i - X (i + 1)) * ((X i - X (i + 1 + 1)) *
        ((X (i + 1) - X (i + 1 + 1)) * dd (i + 1) (dd i (dd (i + 1) f)))) := by
    rw [braid_aux, braid_aux', Perm.s_braid]
    ring
  exact X_sub_X_mul_cancel (by omega)
    (X_sub_X_mul_cancel (by omega) (X_sub_X_mul_cancel (by omega) h3))

/-! ### Naturality and explicit formulas -/

/-- Naturality in the coefficient ring. -/
theorem map_dd {B : Type*} [CommRing B] (φ : A →+* B) (i : ℕ) (f : Poly A) :
    map φ (dd i f) = dd i (map φ f) := by
  symm
  apply dd_eq_of_mul_eq
  have h := congrArg (map φ) (dd_spec i f)
  rw [map_mul, map_sub, map_sub, map_X, map_X, map_smul'] at h
  exact h

/-- Geometric sum: `∂ᵢ (xᵢ^(k+1)) = ∑_{a ≤ k} xᵢ^a xᵢ₊₁^(k-a) = h_k(xᵢ, xᵢ₊₁)`. -/
theorem dd_X_pow_succ (i k : ℕ) :
    dd i ((X i : Poly A) ^ (k + 1))
      = ∑ a ∈ Finset.range (k + 1), X i ^ a * X (i + 1) ^ (k - a) := by
  apply dd_eq_of_mul_eq
  rw [smul_pow, smul_X, Perm.s_apply_self, mul_comm (X i - X (i + 1)), ← geom_sum₂_mul]
  congr 1

theorem dd_X_pow_of_ne {i j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) (k : ℕ) :
    dd i ((X j : Poly A) ^ k) = 0 :=
  dd_eq_zero_of_smul_eq (by rw [smul_pow, smul_X, Perm.s_apply_of_ne i h1 h2])

/-! ### Degree, homogeneity and variable support of `∂ᵢ f` -/

theorem X_sub_X_isHomogeneous (i j : ℕ) : IsHomogeneous (X i - X j : Poly A) 1 :=
  (isHomogeneous_X A i).sub (isHomogeneous_X A j)

/-- The homogeneous component of degree `a + n` of `p * g`, for `p` homogeneous of degree `a`. -/
theorem homogeneousComponent_mul_of_isHomogeneous {p : Poly A} {a : ℕ} (hp : IsHomogeneous p a)
    (g : Poly A) (n : ℕ) :
    homogeneousComponent (a + n) (p * g) = p * homogeneousComponent n g := by
  conv_lhs => rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
  have key : ∀ k, homogeneousComponent (a + n) (p * homogeneousComponent k g)
      = if a + n = a + k then p * homogeneousComponent k g else 0 := fun k =>
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (hp.mul (homogeneousComponent_isHomogeneous k g)))
  simp only [key, add_right_inj, Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [Finset.mem_range, not_lt] at hn
    rw [homogeneousComponent_eq_zero _ _ (Nat.lt_of_succ_le hn), mul_zero]

/-- `∂ᵢ` lowers homogeneous components by one degree. -/
theorem homogeneousComponent_dd (i n : ℕ) (f : Poly A) :
    homogeneousComponent n (dd i f) = dd i (homogeneousComponent (n + 1) f) := by
  symm
  apply dd_eq_of_mul_eq
  rw [add_comm n 1, ← homogeneousComponent_mul_of_isHomogeneous (X_sub_X_isHomogeneous i (i + 1)),
    dd_spec, map_sub, smul_def (s i) f, ← rename_homogeneousComponent, ← smul_def]

theorem isHomogeneous_dd {f : Poly A} {d : ℕ} (hf : IsHomogeneous f (d + 1)) (i : ℕ) :
    IsHomogeneous (dd i f) d := by
  have key : dd i f = homogeneousComponent d (dd i f) := by
    ext m
    rw [coeff_homogeneousComponent]
    split_ifs with hm
    · rfl
    · have h1 : (dd i f).coeff m = (homogeneousComponent m.degree (dd i f)).coeff m := by
        rw [coeff_homogeneousComponent, ite_eq_left rfl]
      rw [h1, homogeneousComponent_dd, homogeneousComponent_of_mem
        ((mem_homogeneousSubmodule _ _).mpr hf), ite_eq_right (by omega), map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [key]
  exact homogeneousComponent_isHomogeneous d (dd i f)

/-- If `f` is homogeneous of degree `d + 1` then `∂ᵢ f` is homogeneous of degree `d`
(dot-notation version: `hf.dd i`). -/
protected theorem _root_.MvPolynomial.IsHomogeneous.dd {f : Poly A} {d : ℕ}
    (hf : IsHomogeneous f (d + 1)) (i : ℕ) : IsHomogeneous (dd i f) d :=
  isHomogeneous_dd hf i

/-- If `f` is homogeneous of degree `d + 1` then `∂ᵢ f` is homogeneous of degree `d`. -/
theorem IsHomogeneous.dd {f : Poly A} {d : ℕ} (hf : IsHomogeneous f (d + 1)) (i : ℕ) :
    IsHomogeneous (SchubertLift.dd i f) d :=
  isHomogeneous_dd hf i

theorem dd_eq_zero_of_isHomogeneous_zero {f : Poly A} (hf : IsHomogeneous f 0) (i : ℕ) :
    dd i f = 0 := by
  have h0 : f.totalDegree = 0 := Nat.le_zero.mp hf.totalDegree_le
  rw [totalDegree_eq_zero_iff_eq_C.mp h0, dd_C]

theorem totalDegree_dd_add_one_le {i : ℕ} {f : Poly A} (h : dd i f ≠ 0) :
    (dd i f).totalDegree + 1 ≤ f.totalDegree := by
  have hD : f.totalDegree ≠ 0 := by
    intro h0
    apply h
    rw [totalDegree_eq_zero_iff_eq_C.mp h0, dd_C]
  have hle : (dd i f).totalDegree ≤ f.totalDegree - 1 := by
    conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
    apply totalDegree_finsetSum_le
    intro k hk
    rw [Finset.mem_range] at hk
    cases k with
    | zero => rw [homogeneousComponent_zero, dd_C, totalDegree_zero]; exact Nat.zero_le _
    | succ k =>
      exact (isHomogeneous_dd (homogeneousComponent_isHomogeneous (k + 1) f) i).totalDegree_le.trans
        (by omega)
  omega

theorem varsLt_dd {f : Poly A} {N : ℕ} (hf : VarsLt f N) {i : ℕ} (hi : i + 2 ≤ N) :
    VarsLt (dd i f) N := by
  rw [varsLt_iff_forall_s_smul_eq] at hf ⊢
  intro j hj
  rw [s_smul_dd_of_far (Or.inl (by omega)), hf j hj]

/-- If `f` involves only `x₀, …, x_{N-1}` and `i + 2 ≤ N`, so does `∂ᵢ f`. -/
theorem VarsLt.dd {f : Poly A} {N : ℕ} (hf : VarsLt f N) {i : ℕ} (hi : i + 2 ≤ N) :
    VarsLt (SchubertLift.dd i f) N :=
  varsLt_dd hf hi

theorem dd_eq_zero_of_varsLt {f : Poly A} {N : ℕ} (hf : VarsLt f N) {i : ℕ} (hi : N ≤ i) :
    dd i f = 0 :=
  dd_eq_zero_of_smul_eq (hf.s_smul_eq_self hi)

end SchubertLift
