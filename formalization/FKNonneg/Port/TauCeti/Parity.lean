/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Ported from TauCeti TauCeti/Algebra/Ring/Parity.lean @ b38e00ea for FKNonneg (namespace FKNonneg.Port)
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Basic

/-!
# `FKNonneg.Port.TauCeti.Parity`

Sign bookkeeping for powers of `-1`, ported from Tau Ceti main @ b38e00ea
`Algebra/Ring/Parity.lean` (Apache-2.0).

* Ported content (namespace `FKNonneg.Port`): the whole source file, i.e. `sub_neg_pow_odd`,
  `neg_one_pow_add_two_mul` (simp), `neg_one_pow_mul_neg_one_pow_mul` (simp),
  `neg_one_pow_mul_neg_one_pow`, `neg_one_zpow_mul_neg_one_zpow`,
  `neg_one_pow_add_mul_neg_one_pow`, `neg_one_pow_add_eq_sub`, `neg_one_pow_add_one_choose_two`,
  `mul_neg_one_pow_mul`, `neg_one_pow_mul_eq_or_iff`, `neg_pow_mul_neg_one_pow_sub_one`,
  `ne_zero_of_not_isSquare`, `neg_one_ne_one_of_two_ne_zero`, and
  `Even.two_ne_zero_of_ne_zero` (root namespace in Tau Ceti; here
  `FKNonneg.Port.Even.two_ne_zero_of_ne_zero`, so it is not available by dot notation).
* Tau Ceti's `DualJacobiTrudi.lean` imports this file but uses none of its declarations by
  name; the port is complete so that nothing is lost if a later proof needs one of them.
* Imports narrowed to `Mathlib.Algebra.Ring.Parity` and `Mathlib.Data.Nat.Choose.Basic` (the
  source's own imports).
-/

namespace FKNonneg

namespace Port

/-- `a - (-x)^{2n+1} = a + x^{2n+1}`. -/
theorem sub_neg_pow_odd {R : Type*} [Ring R] (a x : R) (n : ℕ) :
    a - (-x) ^ (2 * n + 1) = a + x ^ (2 * n + 1) := by
  rw [Odd.neg_pow (by simp), sub_neg_eq_add]

section NegOnePow

variable {α : Type*} [Monoid α] [HasDistribNeg α]

/-- An even summand of the exponent of `-1` can be dropped: `(-1)^{a + 2b} = (-1)^a`. -/
@[simp]
theorem neg_one_pow_add_two_mul (a b : ℕ) : (-1 : α) ^ (a + 2 * b) = (-1) ^ a := by
  rw [pow_add, (even_two_mul b).neg_one_pow, mul_one]

/-- Two equal powers of `-1` cancel: `(-1)^a * ((-1)^a * x) = x`. -/
@[simp]
theorem neg_one_pow_mul_neg_one_pow_mul (a : ℕ) (x : α) :
    (-1 : α) ^ a * ((-1) ^ a * x) = x := by
  rw [← mul_assoc, ← pow_add, ← two_mul, (even_two_mul a).neg_one_pow, one_mul]

/-- Two equal powers of `-1` multiply to one: `(-1)^a * (-1)^a = 1`. -/
theorem neg_one_pow_mul_neg_one_pow (a : ℕ) : (-1 : α) ^ a * (-1) ^ a = 1 := by
  simpa only [mul_one] using neg_one_pow_mul_neg_one_pow_mul a (1 : α)

/-- Two equal integer powers of `-1` multiply to one: `(-1)^k * (-1)^k = 1`. -/
theorem neg_one_zpow_mul_neg_one_zpow {β : Type*} [DivisionMonoid β] [HasDistribNeg β] (k : ℤ) :
    (-1 : β) ^ k * (-1) ^ k = 1 := by
  rw [← (Commute.refl (-1 : β)).mul_zpow, neg_one_mul, neg_neg, one_zpow]

/-- Multiplying `(-1)^{m + i}` by `(-1)^m` leaves `(-1)^i`. -/
theorem neg_one_pow_add_mul_neg_one_pow (m i : ℕ) : (-1 : α) ^ (m + i) * (-1) ^ m = (-1) ^ i := by
  rw [add_comm, pow_add, mul_assoc, ← pow_add, ← two_mul, (even_two_mul m).neg_one_pow, mul_one]

/-- When `m ≤ h`, the signs `(-1)^{m + h}` and `(-1)^{h - m}` agree, since the exponents differ
by `2 * m`. -/
theorem neg_one_pow_add_eq_sub {m h : ℕ} (hm : m ≤ h) : (-1 : α) ^ (m + h) = (-1) ^ (h - m) := by
  have hexp : m + h = (h - m) + 2 * m := by omega
  rw [hexp, neg_one_pow_add_two_mul]

/-- The sign `(-1)^{C(n, 2)}` changes by `(-1)^n` from `n` to `n + 1`, since
`C(n + 1, 2) = n + C(n, 2)`. -/
theorem neg_one_pow_add_one_choose_two (n : ℕ) :
    (-1 : α) ^ (n + 1).choose 2 = (-1) ^ n * (-1) ^ n.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, pow_add]

/-- A power of `-1` moves to the front past any element:
`z * ((-1)^n * w) = (-1)^n * (z * w)`. -/
theorem mul_neg_one_pow_mul (z : α) (n : ℕ) (w : α) : z * ((-1) ^ n * w) = (-1) ^ n * (z * w) :=
  ((Commute.neg_one_right z).pow_right n).left_comm w

/-- Multiplying by a power of `-1` preserves signs: `(-1)^n * μ = ±1` if and only if `μ = ±1`. -/
theorem neg_one_pow_mul_eq_or_iff {μ : α} (n : ℕ) :
    (-1 : α) ^ n * μ = 1 ∨ (-1 : α) ^ n * μ = -1 ↔ μ = 1 ∨ μ = -1 := by
  rcases neg_one_pow_eq_or α n with h | h <;> simp [h, neg_eq_iff_eq_neg, or_comm]

/-- The signs `(-1) ^ n` of `(-a) ^ n` and `(-1) ^ (n - 1)` combine to `-1` for `n ≠ 0`, since
`n + (n - 1)` is odd: `(-a) ^ n * (-1) ^ (n - 1) = -a ^ n`. -/
theorem neg_pow_mul_neg_one_pow_sub_one (a : α) {n : ℕ} (hn : n ≠ 0) :
    (-a) ^ n * (-1) ^ (n - 1) = -a ^ n := by
  rw [neg_pow', mul_assoc, ← pow_add, Odd.neg_one_pow ⟨n - 1, by omega⟩, mul_neg_one]

end NegOnePow

/-- A non-square is nonzero, since `0 = 0 * 0` is a square. -/
theorem ne_zero_of_not_isSquare {M : Type*} [MulZeroClass M] {a : M} (h : ¬IsSquare a) : a ≠ 0 :=
  fun ha ↦ h (ha ▸ IsSquare.zero)

/-- If `2 ≠ 0`, then `-1 ≠ 1`: otherwise `2 = 1 + 1 = -1 + 1 = 0`. -/
theorem neg_one_ne_one_of_two_ne_zero {R : Type*} [AddGroupWithOne R] (h : (2 : R) ≠ 0) :
    (-1 : R) ≠ 1 :=
  fun h₁ ↦ h (by rw [← one_add_one_eq_two]; nth_rw 1 [← h₁]; exact neg_add_cancel 1)

/-- **A nonzero even element forces `2` to be nonzero**: it is `2` times something, so a vanishing
`2` would make it vanish too.  (Tau Ceti: `Even.two_ne_zero_of_ne_zero`, root namespace.) -/
theorem Even.two_ne_zero_of_ne_zero {R : Type*} [NonAssocSemiring R] {x : R} (hx : Even x)
    (h : x ≠ 0) : (2 : R) ≠ 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact fun h₂ ↦ h (by rw [← two_mul, h₂, zero_mul])

end Port

end FKNonneg
