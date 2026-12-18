import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.NeZero

-- Adapted from SchubertLift, `formal/SchubertLift/Basic.lean` at commit d22d702 (see `CREDITS.md`).

/-!
# From SchubertLift: `Basic.lean`

* Changes from the source, which was written for Lean v4.33.1: `import Mathlib` replaced
  by narrow imports; the deprecated `if_pos`/`if_neg`/`if_true`/`if_false` replaced by
  `ite_eq_left`/`ite_eq_right`/`ite_true`/`ite_false` (same statements).
  Every declaration, statement and proof is otherwise verbatim.
* References to "the paper" in this file are to SchubertLift's own notes, not to the paper
  formalized in `FKNonneg/Paper.lean`.
-/

/-!
# Basic conventions

* `SchubertLift.Perm` is `S∞`: the subgroup of `Equiv.Perm ℕ` consisting of finitely
  supported permutations (those fixing every sufficiently large integer).
* Indices are **0-based**: the simple reflection `s i` swaps `i` and `i+1`, and `S_n`
  (`Sn n`) is the subgroup of permutations fixing every `i ≥ n`.
* Multiplication is composition: `(w * v) i = w (v i)` (paper, eq. `composition`).
  Left multiplication by `s i` swaps the *values* `i, i+1`; right multiplication swaps
  the *positions* `i, i+1`.
* `w0 n` is the longest element of `S_n`: `i ↦ n - 1 - i` for `i < n`.
-/

namespace SchubertLift

/-- The subgroup of finitely supported permutations of `ℕ`. -/
def FinPerm : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | ∃ n, ∀ i, n ≤ i → σ i = i}
  mul_mem' := by
    rintro σ τ ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun i hi => ?_⟩
    rw [Equiv.Perm.mul_apply, hm i (le_trans (le_max_right _ _) hi),
      hn i (le_trans (le_max_left _ _) hi)]
  one_mem' := ⟨0, fun _ _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨n, hn⟩
    refine ⟨n, fun i hi => ?_⟩
    exact Equiv.Perm.inv_eq_iff_eq.mpr (hn i hi).symm

/-- `S∞`, the group of finitely supported permutations of `ℕ`. -/
abbrev Perm : Type := ↥FinPerm

namespace Perm

instance instCoeFun : CoeFun Perm (fun _ => ℕ → ℕ) := ⟨fun w => ⇑(w : Equiv.Perm ℕ)⟩

@[simp] theorem coe_apply (w : Perm) (i : ℕ) : (w : Equiv.Perm ℕ) i = w i := rfl

@[simp] theorem mul_apply (w v : Perm) (i : ℕ) : (w * v) i = w (v i) := rfl

@[simp] theorem one_apply (i : ℕ) : (1 : Perm) i = i := rfl

@[simp] theorem inv_apply_self (w : Perm) (i : ℕ) : w⁻¹ (w i) = i :=
  Equiv.symm_apply_apply (w : Equiv.Perm ℕ) i

@[simp] theorem apply_inv_self (w : Perm) (i : ℕ) : w (w⁻¹ i) = i :=
  Equiv.apply_symm_apply (w : Equiv.Perm ℕ) i

theorem inv_eq_iff_eq {w : Perm} {i j : ℕ} : w⁻¹ i = j ↔ i = w j :=
  Equiv.Perm.inv_eq_iff_eq

theorem eq_inv_iff_eq {w : Perm} {i j : ℕ} : i = w⁻¹ j ↔ w i = j :=
  Equiv.Perm.eq_inv_iff_eq

@[ext] theorem ext {w v : Perm} (h : ∀ i, w i = v i) : w = v :=
  Subtype.ext (Equiv.ext h)

theorem ext_iff' {w v : Perm} : w = v ↔ ∀ i, w i = v i :=
  ⟨fun h i => by rw [h], ext⟩

theorem injective (w : Perm) : Function.Injective w :=
  (w : Equiv.Perm ℕ).injective

theorem surjective (w : Perm) : Function.Surjective w :=
  (w : Equiv.Perm ℕ).surjective

theorem apply_eq_iff_eq (w : Perm) {i j : ℕ} : w i = w j ↔ i = j :=
  (w : Equiv.Perm ℕ).apply_eq_iff_eq

theorem exists_bound (w : Perm) : ∃ n, ∀ i, n ≤ i → w i = i := w.2

/-! ### Simple reflections -/

/-- The simple reflection `s i = (i, i+1)`. -/
def s (i : ℕ) : Perm :=
  ⟨Equiv.swap i (i + 1), i + 2, fun j hj =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

@[simp] theorem coe_s (i : ℕ) : ((s i : Perm) : Equiv.Perm ℕ) = Equiv.swap i (i + 1) := rfl

theorem s_apply (i j : ℕ) : s i j = if j = i then i + 1 else if j = i + 1 then i else j :=
  Equiv.swap_apply_def _ _ _

@[simp] theorem s_apply_self (i : ℕ) : s i i = i + 1 := Equiv.swap_apply_left _ _

@[simp] theorem s_apply_succ (i : ℕ) : s i (i + 1) = i := Equiv.swap_apply_right _ _

theorem s_apply_of_ne (i : ℕ) {j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) : s i j = j :=
  Equiv.swap_apply_of_ne_of_ne h1 h2

@[simp] theorem s_mul_s (i : ℕ) : s i * s i = 1 :=
  Subtype.ext (Equiv.swap_mul_self _ _)

@[simp] theorem s_inv (i : ℕ) : (s i)⁻¹ = s i :=
  Subtype.ext (Equiv.swap_inv _ _)

@[simp] theorem s_mul_s_mul (i : ℕ) (w : Perm) : s i * (s i * w) = w := by
  rw [← mul_assoc, s_mul_s, one_mul]

@[simp] theorem mul_s_mul_s (i : ℕ) (w : Perm) : w * s i * s i = w := by
  rw [mul_assoc, s_mul_s, mul_one]

theorem s_ne_one (i : ℕ) : s i ≠ 1 := by
  intro h
  have := congrArg (fun w : Perm => w i) h
  simp at this

/-- Commutation of far-apart simple reflections. -/
theorem s_comm {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) : s i * s j = s j * s i := by
  ext k
  simp only [mul_apply, s_apply]
  split_ifs <;> omega

/-- The braid relation. -/
theorem s_braid (i : ℕ) : s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1) := by
  ext k
  simp only [mul_apply, s_apply]
  split_ifs <;> omega

/-! ### The finite symmetric groups `S_n ⊆ S∞` -/

/-- `Sn n` is the subgroup of permutations fixing every `i ≥ n`; this is `S_n`. -/
def Sn (n : ℕ) : Subgroup Perm where
  carrier := {w | ∀ i, n ≤ i → w i = i}
  mul_mem' := by
    intro w v hw hv i hi
    rw [mul_apply, hv i hi, hw i hi]
  one_mem' := fun _ _ => rfl
  inv_mem' := by
    intro w hw i hi
    exact inv_eq_iff_eq.mpr (hw i hi).symm

theorem mem_Sn {w : Perm} {n : ℕ} : w ∈ Sn n ↔ ∀ i, n ≤ i → w i = i := Iff.rfl

theorem apply_of_mem_Sn {w : Perm} {n : ℕ} (hw : w ∈ Sn n) {i : ℕ} (hi : n ≤ i) : w i = i :=
  hw i hi

theorem Sn_mono {n m : ℕ} (h : n ≤ m) : Sn n ≤ Sn m :=
  fun _ hw i hi => hw i (le_trans h hi)

theorem exists_mem_Sn (w : Perm) : ∃ n, w ∈ Sn n := w.2

theorem s_mem_Sn {i n : ℕ} (h : i + 2 ≤ n) : s i ∈ Sn n :=
  fun j hj => s_apply_of_ne i (by omega) (by omega)

theorem apply_lt_of_mem_Sn {w : Perm} {n : ℕ} (hw : w ∈ Sn n) {i : ℕ} (hi : i < n) :
    w i < n := by
  by_contra h
  have h' : n ≤ w i := not_lt.mp h
  have h1 : w (w i) = w i := hw _ h'
  have h2 : w i = i := w.injective h1
  omega

theorem inv_mem_Sn {w : Perm} {n : ℕ} (hw : w ∈ Sn n) : w⁻¹ ∈ Sn n :=
  (Sn n).inv_mem hw

theorem mul_mem_Sn {w v : Perm} {n : ℕ} (hw : w ∈ Sn n) (hv : v ∈ Sn n) : w * v ∈ Sn n :=
  (Sn n).mul_mem hw hv

/-- The 0-based longest element of `S_n`, as a function: `i ↦ n - 1 - i` on `[0, n)`. -/
def w0Fun (n : ℕ) (i : ℕ) : ℕ := if i < n then n - 1 - i else i

theorem w0Fun_involutive (n : ℕ) : Function.Involutive (w0Fun n) := by
  intro i
  unfold w0Fun
  split_ifs <;> omega

/-- The longest element `w₀` of `S_n`. -/
def w0 (n : ℕ) : Perm :=
  ⟨Function.Involutive.toPerm (w0Fun n) (w0Fun_involutive n), n, fun i hi => by
    show w0Fun n i = i
    unfold w0Fun
    rw [ite_eq_right (by omega)]⟩

theorem w0_apply (n i : ℕ) : w0 n i = if i < n then n - 1 - i else i := rfl

theorem w0_apply_of_lt {n i : ℕ} (h : i < n) : w0 n i = n - 1 - i := by
  rw [w0_apply, ite_eq_left h]

theorem w0_apply_of_le {n i : ℕ} (h : n ≤ i) : w0 n i = i := by
  rw [w0_apply, ite_eq_right (by omega)]

@[simp] theorem w0_mul_w0 (n : ℕ) : w0 n * w0 n = 1 := by
  ext i
  simp only [mul_apply, one_apply]
  exact w0Fun_involutive n i

@[simp] theorem w0_inv (n : ℕ) : (w0 n)⁻¹ = w0 n :=
  inv_eq_of_mul_eq_one_right (w0_mul_w0 n)

theorem w0_mem_Sn (n : ℕ) : w0 n ∈ Sn n :=
  fun _ hi => w0_apply_of_le hi

end Perm

end SchubertLift
