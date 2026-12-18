import FKNonneg.Vendor.SchubertLift.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.MvPolynomial.CommRing

-- Adapted from SchubertLift, `formal/SchubertLift/Poly/Action.lean` at commit d22d702 (see `CREDITS.md`).

/-!
# From SchubertLift: `Poly/Action.lean`

* Changes from the source, which was written for Lean v4.33.1: `import Mathlib` replaced
  by narrow imports; the deprecated `if_pos`/`if_neg`/`if_true`/`if_false` replaced by
  `ite_eq_left`/`ite_eq_right`/`ite_true`/`ite_false` (same statements); and the API fixes for Mathlib's
  `MvPolynomial.coeff` (`coeff m f` → `f.coeff m`, 4 lines) and
  `Finsupp.mapDomain_apply` → `Finsupp.mapDomain_apply_of_injective` (1 line).
  Every declaration, statement and proof is otherwise verbatim.
* References to "the paper" in this file are to SchubertLift's own notes, not to the paper
  formalized in `FKNonneg/Paper.lean`.
-/

/-!
# Polynomials, the action of `S∞`, variable support and regularity

* `Poly A = MvPolynomial ℕ A` (variables `x₀, x₁, …`, coefficients in an arbitrary
  commutative ring `A`).
* `w • f = MvPolynomial.rename w f` (paper eq. `polynomial-action`:
  `(w f)(x₀, x₁, …) = f(x_{w 0}, x_{w 1}, …)`).
* `VarsLt f N`: `f` involves only the variables `x₀, …, x_{N-1}`.
* `X i - X j` (`i ≠ j`) is a regular element of `Poly A` (no domain hypothesis), and
  `xᵢ - xᵢ₊₁` divides `f - sᵢ f`.
-/

namespace SchubertLift

open MvPolynomial
open Perm (s Sn)

/-- Polynomials in the variables `x₀, x₁, …` with coefficients in `A`. -/
abbrev Poly (A : Type*) [CommRing A] := MvPolynomial ℕ A

variable {A : Type*} [CommRing A]

/-! ### Action of `Perm` on `Poly A` by variable substitution -/

/-- `S∞` acts on `Poly A` by `w • f = rename w f`, i.e. `xᵢ ↦ x_{w i}`. -/
noncomputable instance instMulSemiringAction : MulSemiringAction Perm (Poly A) where
  smul w f := rename (⇑w) f
  one_smul f := rename_id_apply f
  mul_smul w v f := (rename_rename (⇑v) (⇑w) f).symm
  smul_zero w := map_zero (rename (R := A) (⇑w))
  smul_add w f g := map_add (rename (R := A) (⇑w)) f g
  smul_one w := map_one (rename (R := A) (⇑w))
  smul_mul w f g := map_mul (rename (R := A) (⇑w)) f g

theorem smul_def (w : Perm) (f : Poly A) : w • f = rename (⇑w) f := rfl

@[simp] theorem smul_X (w : Perm) (i : ℕ) : w • (X i : Poly A) = X (w i) := rename_X _ _

@[simp] theorem smul_C (w : Perm) (a : A) : w • (C a : Poly A) = C a := rename_C _ _

theorem smul_monomial (w : Perm) (m : ℕ →₀ ℕ) (a : A) :
    w • monomial m a = monomial (m.mapDomain w) a := rename_monomial _ _ _

theorem coeff_smul_mapDomain (w : Perm) (m : ℕ →₀ ℕ) (f : Poly A) :
    (w • f).coeff (m.mapDomain w) = f.coeff m :=
  coeff_rename_mapDomain _ w.injective f m

theorem smul_C_mul (w : Perm) (a : A) (f : Poly A) : w • (C a * f) = C a * (w • f) := by
  rw [smul_mul', smul_C]

theorem smul_smul_A (w : Perm) (a : A) (f : Poly A) : w • (a • f) = a • (w • f) := by
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_C_mul]

/-- Naturality of the action in the coefficient ring. -/
theorem map_smul' {B : Type*} [CommRing B] (φ : A →+* B) (w : Perm) (f : Poly A) :
    map φ (w • f) = w • map φ f := map_rename _ _ _

theorem aeval_smul {B : Type*} [CommRing B] [Algebra A B] (g : ℕ → B) (w : Perm) (f : Poly A) :
    aeval g (w • f) = aeval (g ∘ w) f := aeval_rename _ _ _

theorem smul_sum {ι : Type*} (w : Perm) (s : Finset ι) (f : ι → Poly A) :
    w • (∑ i ∈ s, f i) = ∑ i ∈ s, w • f i := Finset.smul_sum

theorem smul_prod {ι : Type*} (w : Perm) (s : Finset ι) (f : ι → Poly A) :
    w • (∏ i ∈ s, f i) = ∏ i ∈ s, w • f i := Finset.smul_prod'

theorem smul_pow (w : Perm) (f : Poly A) (k : ℕ) : w • (f ^ k) = (w • f) ^ k := smul_pow' _ _ _

@[simp] theorem smul_sub' (w : Perm) (f g : Poly A) : w • (f - g) = w • f - w • g := smul_sub _ _ _

@[simp] theorem smul_neg' (w : Perm) (f : Poly A) : w • (-f) = -(w • f) := smul_neg _ _

/-- `w •` as an `A`-linear endomorphism of `Poly A`. -/
noncomputable def smulLinear (w : Perm) : Module.End A (Poly A) :=
  (rename (R := A) (⇑w)).toLinearMap

/-- `w •` as an `A`-linear map `Poly A →ₗ[A] Poly A` (alias of `smulLinear`). -/
noncomputable abbrev smul_linearMap (w : Perm) : Poly A →ₗ[A] Poly A := smulLinear w

@[simp] theorem smulLinear_apply (w : Perm) (f : Poly A) : smulLinear w f = w • f := rfl

theorem smulLinear_mul (w v : Perm) :
    smulLinear (A := A) (w * v) = smulLinear w ∘ₗ smulLinear v :=
  LinearMap.ext fun f => mul_smul w v f

theorem smulLinear_one : smulLinear (A := A) 1 = LinearMap.id :=
  LinearMap.ext fun f => one_smul Perm f

/-! ### Convention check (paper `ex:convention-check`, 0-based)

`231` in the paper is `w = [1,2,0]` in 0-based one-line notation, i.e. `w = s 0 * s 1`, and
`(231) · x₁² x₂ = x₂² x₃` becomes `(s 0 * s 1) • (X 0 ^ 2 * X 1) = X 1 ^ 2 * X 2`. -/

example : (s 0 * s 1 : Perm) 0 = 1 ∧ (s 0 * s 1 : Perm) 1 = 2 ∧ (s 0 * s 1 : Perm) 2 = 0 := by
  simp [Equiv.swap_apply_def]

example : (s 0 * s 1 : Perm) • (X 0 ^ 2 * X 1 : Poly ℤ) = X 1 ^ 2 * X 2 := by
  rw [smul_mul', smul_pow, smul_X, smul_X]
  simp [Equiv.swap_apply_def]

/-! ### Variable support -/

/-- `f` involves only the variables `x₀, …, x_{N-1}`. -/
def VarsLt (f : Poly A) (N : ℕ) : Prop := ∀ m ∈ f.support, ∀ i ∈ m.support, i < N

theorem varsLt_iff_vars {f : Poly A} {N : ℕ} : VarsLt f N ↔ ∀ i ∈ f.vars, i < N := by
  constructor
  · intro h i hi
    obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).mp hi
    exact h m hm i him
  · intro h m hm i him
    exact h i ((mem_vars_iff_mem_support i).mpr ⟨m, hm, him⟩)

theorem VarsLt.mono {f : Poly A} {N M : ℕ} (h : VarsLt f N) (hNM : N ≤ M) : VarsLt f M :=
  fun m hm i hi => lt_of_lt_of_le (h m hm i hi) hNM

theorem varsLt_monomial {m : ℕ →₀ ℕ} {N : ℕ} (hm : ∀ i ∈ m.support, i < N) (a : A) :
    VarsLt (monomial m a) N := by
  classical
  intro m' hm' i hi
  rw [support_monomial] at hm'
  split_ifs at hm' with ha
  · exact absurd hm' (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at hm'
    subst hm'
    exact hm i hi

theorem varsLt_C (a : A) (N : ℕ) : VarsLt (C a) N :=
  varsLt_monomial (fun i hi => absurd hi (by simp)) a

theorem varsLt_zero (N : ℕ) : VarsLt (0 : Poly A) N := by
  intro m hm
  simp at hm

theorem varsLt_one (N : ℕ) : VarsLt (1 : Poly A) N := varsLt_C 1 N

theorem varsLt_X {i N : ℕ} (h : i < N) : VarsLt (X i : Poly A) N :=
  varsLt_monomial (fun j hj => by
    have := Finsupp.support_single_subset hj
    rw [Finset.mem_singleton] at this
    omega) 1

theorem VarsLt.add {f g : Poly A} {N : ℕ} (hf : VarsLt f N) (hg : VarsLt g N) :
    VarsLt (f + g) N := by
  classical
  rw [varsLt_iff_vars] at *
  intro i hi
  rcases Finset.mem_union.mp (vars_add_subset f g hi) with h | h
  · exact hf i h
  · exact hg i h

theorem VarsLt.mul {f g : Poly A} {N : ℕ} (hf : VarsLt f N) (hg : VarsLt g N) :
    VarsLt (f * g) N := by
  classical
  rw [varsLt_iff_vars] at *
  intro i hi
  rcases Finset.mem_union.mp (vars_mul f g hi) with h | h
  · exact hf i h
  · exact hg i h

theorem VarsLt.C_mul {f : Poly A} {N : ℕ} (hf : VarsLt f N) (a : A) : VarsLt (C a * f) N :=
  (varsLt_C a N).mul hf

theorem VarsLt.smul_A {f : Poly A} {N : ℕ} (hf : VarsLt f N) (a : A) : VarsLt (a • f) N := by
  rw [smul_eq_C_mul]; exact hf.C_mul a

theorem VarsLt.neg {f : Poly A} {N : ℕ} (hf : VarsLt f N) : VarsLt (-f) N := by
  have e : (-f : Poly A) = C (-1) * f := by rw [C_neg, C_1, neg_one_mul]
  rw [e]; exact hf.C_mul _

theorem VarsLt.sub {f g : Poly A} {N : ℕ} (hf : VarsLt f N) (hg : VarsLt g N) :
    VarsLt (f - g) N := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem VarsLt.pow {f : Poly A} {N : ℕ} (hf : VarsLt f N) (k : ℕ) : VarsLt (f ^ k) N := by
  rw [varsLt_iff_vars] at *
  intro i hi
  exact hf i (vars_pow f k hi)

theorem VarsLt.sum {ι : Type*} {s : Finset ι} {f : ι → Poly A} {N : ℕ}
    (h : ∀ i ∈ s, VarsLt (f i) N) : VarsLt (∑ i ∈ s, f i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using varsLt_zero N
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem VarsLt.prod {ι : Type*} {s : Finset ι} {f : ι → Poly A} {N : ℕ}
    (h : ∀ i ∈ s, VarsLt (f i) N) : VarsLt (∏ i ∈ s, f i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using varsLt_one N
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem VarsLt.smul {f : Poly A} {N : ℕ} (hf : VarsLt f N) {w : Perm} (hw : w ∈ Sn N) :
    VarsLt (w • f) N := by
  classical
  rw [varsLt_iff_vars] at *
  intro i hi
  rw [smul_def] at hi
  obtain ⟨j, hj, rfl⟩ := mem_vars_rename _ _ hi
  exact Perm.apply_lt_of_mem_Sn hw (hf j hj)

theorem VarsLt.smul_eq_self {f : Poly A} {N : ℕ} (hf : VarsLt f N) {w : Perm}
    (hw : ∀ i, i < N → w i = i) : w • f = f := by
  rw [smul_def, f.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [rename_monomial,
    Finsupp.mapDomain_congr (g := id) (fun i hi => hw i (hf m hm i hi)), Finsupp.mapDomain_id]

theorem VarsLt.s_smul_eq_self {f : Poly A} {N : ℕ} (hf : VarsLt f N) {i : ℕ} (hi : N ≤ i) :
    s i • f = f :=
  hf.smul_eq_self fun j hj => Perm.s_apply_of_ne i (by omega) (by omega)

theorem exists_varsLt (f : Poly A) : ∃ N, VarsLt f N := by
  refine ⟨f.vars.sup (fun j => j + 1), ?_⟩
  rw [varsLt_iff_vars]
  intro i hi
  exact Nat.lt_of_succ_le (Finset.le_sup (f := fun j => j + 1) hi)

theorem VarsLt.map {B : Type*} [CommRing B] (φ : A →+* B) {f : Poly A} {N : ℕ}
    (hf : VarsLt f N) : VarsLt (map φ f) N :=
  fun m hm i hi => hf m (support_map_subset _ _ hm) i hi

theorem VarsLt.coeff_eq_zero {f : Poly A} {N : ℕ} (hf : VarsLt f N) {m : ℕ →₀ ℕ} {i : ℕ}
    (hi : N ≤ i) (hm : i ∈ m.support) : f.coeff m = 0 := by
  by_contra h
  have := hf m (mem_support_iff.mpr h) i hm
  omega

theorem varsLt_zero_iff {f : Poly A} : VarsLt f 0 ↔ ∃ a, f = C a := by
  constructor
  · intro h
    refine ⟨f.coeff 0, ?_⟩
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · by_contra hne
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hm)
      exact absurd (h m (mem_support_iff.mpr hne) i hi) (Nat.not_lt_zero i)
  · rintro ⟨a, rfl⟩
    exact varsLt_C a 0

/-- Downward induction step: if `f` involves only `x₀, …, x_M` and is `s_M`-invariant, then
it does not involve `x_M`. -/
theorem VarsLt.of_succ_of_s_smul_eq {f : Poly A} {M : ℕ} (hf : VarsLt f (M + 1))
    (hs : s M • f = f) : VarsLt f M := by
  intro m hm i hi
  have hiM : i < M + 1 := hf m hm i hi
  by_contra hcon
  have hiM' : i = M := by omega
  subst hiM'
  have hcoeff : f.coeff (m.mapDomain (s i)) = f.coeff m := by
    conv_lhs => rw [← hs]
    exact coeff_smul_mapDomain (s i) m f
  have hmem : m.mapDomain (s i) ∈ f.support := by
    rw [mem_support_iff, hcoeff]; exact mem_support_iff.mp hm
  have hi' : i + 1 ∈ (m.mapDomain (s i)).support := by
    rw [Finsupp.mem_support_iff]
    have h1 : (m.mapDomain (s i)) (s i i) = m i := Finsupp.mapDomain_apply_of_injective (s i).injective m i
    rw [Perm.s_apply_self] at h1
    rw [h1]; exact Finsupp.mem_support_iff.mp hi
  have := hf _ hmem _ hi'
  omega

/-- `f` involves only `x₀, …, x_{N-1}` iff it is invariant under every `s j` with `j ≥ N`. -/
theorem varsLt_iff_forall_s_smul_eq {f : Poly A} {N : ℕ} :
    VarsLt f N ↔ ∀ j, N ≤ j → s j • f = f := by
  constructor
  · intro hf j hj; exact hf.s_smul_eq_self hj
  · intro h
    obtain ⟨M, hM⟩ := exists_varsLt f
    have key : ∀ k, VarsLt f (N + k) → VarsLt f N := by
      intro k
      induction k with
      | zero => intro h0; simpa using h0
      | succ k ih =>
        intro hk
        exact ih (hk.of_succ_of_s_smul_eq (h (N + k) (by omega)))
    exact key M (hM.mono (by omega))

/-- A polynomial fixed by every `s i` is constant. -/
theorem eq_C_of_forall_s_smul_eq {f : Poly A} (h : ∀ i, s i • f = f) : ∃ a, f = C a :=
  varsLt_zero_iff.mp (varsLt_iff_forall_s_smul_eq.mpr fun j _ => h j)

theorem VarsLt.aeval_congr {B : Type*} [CommRing B] [Algebra A B] {f : Poly A} {N : ℕ}
    (hf : VarsLt f N) {g g' : ℕ → B} (h : ∀ i, i < N → g i = g' i) :
    aeval g f = aeval g' f := by
  rw [varsLt_iff_vars] at hf
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ => h i (hf i hi)) rfl

/-! ### Regularity and exact divisibility (no domain hypothesis) -/

theorem X_regular (i : ℕ) : IsRegular (X i : Poly A) := isRegular_X

/-- The `A`-algebra endomorphism `xᵢ ↦ xᵢ + xⱼ`, `xₖ ↦ xₖ` for `k ≠ i`. -/
private noncomputable def shiftHom (i j : ℕ) : Poly A →ₐ[A] Poly A :=
  aeval fun k => if k = i then X i + X j else X k

/-- The inverse of `shiftHom`: `xᵢ ↦ xᵢ - xⱼ`, `xₖ ↦ xₖ` for `k ≠ i`. -/
private noncomputable def shiftHomInv (i j : ℕ) : Poly A →ₐ[A] Poly A :=
  aeval fun k => if k = i then X i - X j else X k

private theorem shiftHomInv_comp_shiftHom {i j : ℕ} (h : i ≠ j) :
    (shiftHomInv (A := A) i j).comp (shiftHom i j) = AlgHom.id A (Poly A) := by
  apply algHom_ext
  intro k
  simp only [AlgHom.comp_apply, AlgHom.id_apply, shiftHom, shiftHomInv, aeval_X]
  by_cases hk : k = i
  · rw [hk, ite_eq_left rfl, map_add, aeval_X, aeval_X, ite_eq_left rfl, ite_eq_right (Ne.symm h), sub_add_cancel]
  · rw [ite_eq_right hk, aeval_X, ite_eq_right hk]

theorem X_sub_X_regular {i j : ℕ} (h : i ≠ j) : IsRegular (X i - X j : Poly A) := by
  rw [← isLeftRegular_iff_isRegular]
  intro p q hpq
  have hleft : ∀ x, shiftHomInv (A := A) i j (shiftHom i j x) = x := fun x =>
    AlgHom.congr_fun (shiftHomInv_comp_shiftHom h) x
  have hinj : Function.Injective (shiftHom (A := A) i j) := Function.LeftInverse.injective hleft
  have hX : shiftHom (A := A) i j (X i - X j) = X i := by
    simp only [shiftHom, map_sub, aeval_X, ite_true, ite_eq_right (Ne.symm h), add_sub_cancel_right]
  have := congrArg (shiftHom (A := A) i j) hpq
  simp only [map_mul, hX] at this
  exact hinj (isRegular_X.left this)

theorem X_sub_X_mul_cancel {i j : ℕ} (h : i ≠ j) {g₁ g₂ : Poly A}
    (e : (X i - X j) * g₁ = (X i - X j) * g₂) : g₁ = g₂ :=
  (X_sub_X_regular h).left e

theorem X_sub_X_mul_eq_zero_iff {i j : ℕ} (h : i ≠ j) {g : Poly A} :
    (X i - X j) * g = 0 ↔ g = 0 :=
  ⟨fun e => X_sub_X_mul_cancel h (by rw [e, mul_zero]), fun e => by rw [e, mul_zero]⟩

/-- `f - sᵢ f` lies in the ideal generated by `xᵢ - xᵢ₊₁`. -/
theorem sub_s_smul_mem_span (i : ℕ) (f : Poly A) :
    f - s i • f ∈ Ideal.span {(X i - X (i + 1) : Poly A)} := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [smul_C, sub_self]; exact Ideal.zero_mem _
  | add p q hp hq =>
    have e : p + q - s i • (p + q) = (p - s i • p) + (q - s i • q) := by rw [smul_add]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    have e : p * X k - s i • (p * X k)
        = (p - s i • p) * X k + (s i • p) * (X k - X (s i k)) := by
      rw [smul_mul', smul_X]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    by_cases hk1 : k = i
    · rw [hk1, Perm.s_apply_self]; exact Ideal.mem_span_singleton_self _
    by_cases hk2 : k = i + 1
    · rw [hk2, Perm.s_apply_succ]
      have e2 : (X (i + 1) - X i : Poly A) = -(X i - X (i + 1)) := by ring
      rw [e2]; exact Submodule.neg_mem _ (Ideal.mem_span_singleton_self _)
    · rw [Perm.s_apply_of_ne i hk1 hk2, sub_self]; exact Ideal.zero_mem _

/-- `xᵢ - xᵢ₊₁` divides `f - sᵢ f`. -/
theorem exists_X_sub_X_mul_eq_sub_smul (i : ℕ) (f : Poly A) :
    ∃ g : Poly A, (X i - X (i + 1)) * g = f - s i • f := by
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (sub_s_smul_mem_span i f)
  exact ⟨g, by rw [mul_comm]; exact hg⟩

end SchubertLift
