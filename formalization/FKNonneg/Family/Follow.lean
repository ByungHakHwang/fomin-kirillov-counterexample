import FKNonneg.Basic.Gen

/-!
# Following a number through a word

To follow a number `j` through a word `m` is to apply the letters of `m` to `j` from left to right,
where each letter exchanges its two indices and fixes the other numbers (§5.3). The result is
`π(m)⁻¹(j)` (`follow_eq`), so following through a fixed word is injective.
-/

namespace FKNonneg

/-! ### Following a number through a word -/

/-- Follow `y` through `m`: apply the letters of `m` to `y` from left to right, where each letter
exchanges its two indices and fixes the other numbers. -/
def follow {n : ℕ} (m : List (Gen n)) (y : Fin n) : Fin n := m.foldl (fun z a => a.perm z) y

@[simp] theorem follow_nil {n : ℕ} (y : Fin n) : follow ([] : List (Gen n)) y = y := rfl

theorem follow_cons {n : ℕ} (a : Gen n) (m : List (Gen n)) (y : Fin n) :
    follow (a :: m) y = follow m (a.perm y) := rfl

/-- Following `y` through `m` gives `π(m)⁻¹(y)`. -/
theorem follow_eq {n : ℕ} (m : List (Gen n)) (y : Fin n) : follow m y = (wordPerm m)⁻¹ y := by
  induction m generalizing y with
  | nil => rfl
  | cons a m ih =>
    rw [follow_cons, ih]
    have h : wordPerm (a :: m) = a.perm * wordPerm m := by
      simp [wordPerm, List.map_cons, List.prod_cons]
    rw [h, mul_inv_rev, Equiv.Perm.mul_apply, Gen.perm, Equiv.swap_inv]

/-! ### Concatenation and injectivity -/

theorem follow_append {n : ℕ} (m m' : List (Gen n)) (y : Fin n) :
    follow (m ++ m') y = follow m' (follow m y) := by
  simp only [follow, List.foldl_append]

theorem follow_injective {n : ℕ} (m : List (Gen n)) : Function.Injective (follow m) := by
  intro y z h
  rw [follow_eq, follow_eq] at h
  exact (wordPerm m)⁻¹.injective h

end FKNonneg
