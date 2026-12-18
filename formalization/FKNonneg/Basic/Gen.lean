import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Generators, words and the action on permutations

The generators `[ij]` with `i < j` (`Gen n`), words in them, the permutation
`π(m) = t_{i₁j₁} ⋯ t_{i_dj_d}` of a word (`wordPerm`) of §2.1, one-line notation, and the action
(2.3) of a word on a permutation (`actWord`, with `none` standing for `0`) of §2.3. The file also
shows that all terms of each defining relation of §2.1 have the same permutation `π`.

* Indices are 0-based: the paper's index `p ∈ [n]` is `p - 1 : Fin n`. `word1` and `oneLine` read
  and print the paper's 1-based notation.
-/

namespace FKNonneg

/-! ### Generators, words, `π(m)` and the action (2.3) -/

/-- A generator `[i j]` of `E_n` with `i < j`. Indices are 0-based: paper index `p` is `p - 1`. -/
abbrev Gen (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The transposition `t_{ij}` of the generator `[ij]`. -/
def Gen.perm {n : ℕ} (a : Gen n) : Equiv.Perm (Fin n) := Equiv.swap a.1.1 a.1.2

/-- `[ij]` from the paper's 1-based numbers; `none` unless `1 ≤ i < j ≤ n`. -/
def Gen.ofNat1? {n : ℕ} (i j : ℕ) : Option (Gen n) :=
  if h : 1 ≤ i ∧ i < j ∧ j ≤ n then
    some ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩
  else none

/-- A word in the paper's 1-based notation: `word1 [(3,7),(3,5),(3,4)]` is `[37][35][34]`. -/
def word1 {n : ℕ} (l : List (ℕ × ℕ)) : List (Gen n) := l.filterMap fun p => Gen.ofNat1? p.1 p.2

/-- `π(m) = t_{i₁j₁} t_{i₂j₂} ⋯ t_{i_dj_d}` (paper §2.1). -/
def wordPerm {n : ℕ} (w : List (Gen n)) : Equiv.Perm (Fin n) := (w.map Gen.perm).prod

/-- One-line notation, 1-based: `oneLine w = [w(1), …, w(n)]`. -/
def oneLine {n : ℕ} (w : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (w i : ℕ) + 1

/-- The computable action of a word on a permutation (paper (2.3)); `none` stands for `0`. -/
def actWord {n : ℕ} (u : Equiv.Perm (Fin n)) : List (Gen n) → Option (Equiv.Perm (Fin n))
  | [] => some u
  | a :: w => if u a.1.1 < u a.1.2 then actWord (u * a.perm) w else none

/-- `Gen M → Gen (M+1)` along `Fin.castSucc`. -/
def Gen.castSucc {M : ℕ} (a : Gen M) : Gen (M + 1) :=
  ⟨(a.1.1.castSucc, a.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr a.2⟩

/-- The letter `[i n]` of `E_n`, `n = M + 1`, whose larger index is the largest index `n`; here
`i` is `ℓ` (0-based). -/
def Gen.toLast {M : ℕ} (ℓ : Fin M) : Gen (M + 1) :=
  ⟨(ℓ.castSucc, Fin.last M), Fin.castSucc_lt_last ℓ⟩

/-! ### Auxiliary lemmas -/

/-- `π` of a two-letter word, as a product of two transpositions. -/
theorem wordPerm_pair {n : ℕ} (a b : Gen n) :
    wordPerm [a, b] = Equiv.swap a.1.1 a.1.2 * Equiv.swap b.1.1 b.1.2 := by
  simp [wordPerm, Gen.perm]

/-! Products of two transpositions of three distinct points `x, y, z` (all equal a 3-cycle). -/

private theorem swap_tri_a {α : Type*} [DecidableEq α] {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) : Equiv.swap x y * Equiv.swap y z = Equiv.swap y z * Equiv.swap x z := by
  ext w
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private theorem swap_tri_b {α : Type*} [DecidableEq α] {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) : Equiv.swap x y * Equiv.swap y z = Equiv.swap x z * Equiv.swap x y := by
  ext w
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private theorem swap_tri_c {α : Type*} [DecidableEq α] {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) : Equiv.swap y z * Equiv.swap x y = Equiv.swap x z * Equiv.swap y z := by
  ext w
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private theorem swap_tri_d {α : Type*} [DecidableEq α] {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) : Equiv.swap y z * Equiv.swap x y = Equiv.swap x y * Equiv.swap x z := by
  ext w
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-! ### `π(m)` and the word action -/

theorem wordPerm_nil {n : ℕ} : wordPerm ([] : List (Gen n)) = 1 := rfl

theorem wordPerm_cons {n : ℕ} (a : Gen n) (w : List (Gen n)) :
    wordPerm (a :: w) = a.perm * wordPerm w := by
  simp [wordPerm]

theorem wordPerm_append {n : ℕ} (w w' : List (Gen n)) :
    wordPerm (w ++ w') = wordPerm w * wordPerm w' := by
  simp [wordPerm, List.prod_append]

theorem actWord_append {n : ℕ} (u : Equiv.Perm (Fin n)) (w w' : List (Gen n)) :
    actWord u (w ++ w') = (actWord u w).bind fun v => actWord v w' := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    simp only [List.cons_append, actWord]
    split_ifs
    · exact ih _
    · rfl

theorem actWord_eq_some {n : ℕ} {u v : Equiv.Perm (Fin n)} {w : List (Gen n)}
    (h : actWord u w = some v) : v = u * wordPerm w := by
  induction w generalizing u with
  | nil =>
    simp only [actWord, Option.some.injEq] at h
    rw [← h, wordPerm_nil, mul_one]
  | cons a w ih =>
    simp only [actWord] at h
    split_ifs at h
    rw [ih h, wordPerm_cons, mul_assoc]

/-- All terms of a commutation relation have the same `π`. -/
theorem wordPerm_comm {n : ℕ} (a b : Gen n)
    (h : a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2) :
    wordPerm [a, b] = wordPerm [b, a] := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [wordPerm_pair, wordPerm_pair]
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- All terms of `[ij][jk] = [jk][ik] + [ik][ij]` have the same `π`. -/
theorem wordPerm_tri₁ {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    wordPerm ([⟨(i, j), hij⟩, ⟨(j, k), hjk⟩] : List (Gen n)) =
        wordPerm ([⟨(j, k), hjk⟩, ⟨(i, k), hij.trans hjk⟩] : List (Gen n)) ∧
      wordPerm ([⟨(i, j), hij⟩, ⟨(j, k), hjk⟩] : List (Gen n)) =
        wordPerm ([⟨(i, k), hij.trans hjk⟩, ⟨(i, j), hij⟩] : List (Gen n)) := by
  simp only [wordPerm_pair]
  exact ⟨swap_tri_a hij.ne hjk.ne (hij.trans hjk).ne, swap_tri_b hij.ne hjk.ne (hij.trans hjk).ne⟩

/-- All terms of `[jk][ij] = [ik][jk] + [ij][ik]` have the same `π`. -/
theorem wordPerm_tri₂ {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    wordPerm ([⟨(j, k), hjk⟩, ⟨(i, j), hij⟩] : List (Gen n)) =
        wordPerm ([⟨(i, k), hij.trans hjk⟩, ⟨(j, k), hjk⟩] : List (Gen n)) ∧
      wordPerm ([⟨(j, k), hjk⟩, ⟨(i, j), hij⟩] : List (Gen n)) =
        wordPerm ([⟨(i, j), hij⟩, ⟨(i, k), hij.trans hjk⟩] : List (Gen n)) := by
  simp only [wordPerm_pair]
  exact ⟨swap_tri_c hij.ne hjk.ne (hij.trans hjk).ne, swap_tri_d hij.ne hjk.ne (hij.trans hjk).ne⟩

end FKNonneg
