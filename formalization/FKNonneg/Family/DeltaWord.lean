import FKNonneg.Basic.Gen

/-!
# The deletion map `δ_{n,q}` on words

For `n ≥ 2` and `q ∈ [n-1]`, the map `δ_{n,q}` of §5.2 sends a word `m` in which `n` occurs in
exactly one letter, `m = m'[in]m''`, to `m'm''` if `π(m'')(q) = i`, and every other word to `0`.
This file defines it on words (`deltaWord`, with `none` for `0`) and characterizes it
(`deltaWord_eq_some_iff`).

In Lean, `n = M + 1` (the largest index is `M`, 0-based), `χ : Fin M` is `q - 1`, and the variable
`ℓ` in `splitLast` and `deltaWord` is the paper's `i`, not a label.
-/

namespace FKNonneg

/-! ### The map `δ_{n,q}` on words -/

/-- A letter of `E_{M+1}` that does not involve the largest index `n = M + 1` (0-based `M`), as a
letter of `E_M`; `none` for a letter that involves `n`. -/
def Gen.castPred? {M : ℕ} (a : Gen (M + 1)) : Option (Gen M) :=
  if h : (a.1.2 : ℕ) < M then
    some ⟨(⟨a.1.1, lt_trans (Fin.lt_def.mp a.2) h⟩, ⟨a.1.2, h⟩), Fin.lt_def.mpr (Fin.lt_def.mp a.2)⟩
  else none

/-- `Gen.castPred?` on every letter; `none` if some letter involves `n`. -/
def Gen.castPredList? {M : ℕ} : List (Gen (M + 1)) → Option (List (Gen M))
  | [] => some []
  | a :: w =>
    match Gen.castPred? a, Gen.castPredList? w with
    | some b, some w' => some (b :: w')
    | _, _ => none

/-- Splits a word at its only letter that contains the largest index `n = M + 1`: the word
`m = m'[ℓn]m''`, with `m'` and `m''` not involving `n`, gives `(m', ℓ, m'')`. Returns `none` unless
`n` occurs in exactly one letter. -/
def splitLast {M : ℕ} : List (Gen (M + 1)) → Option (List (Gen M) × Fin M × List (Gen M))
  | [] => none
  | a :: w =>
    match Gen.castPred? a with
    | some b => (splitLast w).map fun t => (b :: t.1, t.2.1, t.2.2)
    | none =>
      (Gen.castPredList? w).map fun w'' =>
        ([], ⟨a.1.1, by have h1 := Fin.lt_def.mp a.2; have h2 := a.1.2.isLt; omega⟩, w'')

/-- `δ_{n,q}` on words (§5.2), with `n = M + 1` and `χ = q - 1`; `none` stands for `0`. The
definition is computable and structurally recursive, so that `decide` can evaluate it. -/
def deltaWord {M : ℕ} (χ : Fin M) (w : List (Gen (M + 1))) : Option (List (Gen M)) :=
  match splitLast w with
  | some (w', ℓ, w'') => if wordPerm w'' χ = ℓ then some (w' ++ w'') else none
  | none => none

/-! #### Auxiliary lemmas -/

theorem Gen.castPred?_castSucc {M : ℕ} (b : Gen M) : Gen.castPred? b.castSucc = some b := by
  unfold Gen.castPred? Gen.castSucc
  simp only [Fin.val_castSucc, b.1.2.isLt, dite_true]

theorem Gen.castPred?_toLast {M : ℕ} (ℓ : Fin M) : Gen.castPred? (Gen.toLast ℓ) = none := by
  unfold Gen.castPred? Gen.toLast
  simp

theorem Gen.eq_castSucc_of_castPred? {M : ℕ} {a : Gen (M + 1)} {b : Gen M}
    (h : Gen.castPred? a = some b) : a = b.castSucc := by
  unfold Gen.castPred? at h
  split_ifs at h with hlt
  cases h
  rfl

theorem Gen.castPred?_eq_some_iff {M : ℕ} (a : Gen (M + 1)) (b : Gen M) :
    Gen.castPred? a = some b ↔ a = b.castSucc :=
  ⟨Gen.eq_castSucc_of_castPred?, fun h => h ▸ Gen.castPred?_castSucc b⟩

/-- A letter that involves the largest index `n` is `[ℓn]` with `ℓ = a.1.1`. -/
theorem Gen.eq_toLast_of_castPred? {M : ℕ} {a : Gen (M + 1)} (h : Gen.castPred? a = none) :
    a = Gen.toLast ⟨a.1.1, lt_of_lt_of_le (Fin.lt_def.mp a.2) (Nat.lt_succ_iff.mp a.1.2.isLt)⟩ := by
  unfold Gen.castPred? at h
  split_ifs at h with hlt
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp only [Gen.toLast, Fin.val_last]
    have := a.1.2.isLt
    omega

theorem Gen.castPred?_eq_none_iff {M : ℕ} (a : Gen (M + 1)) :
    Gen.castPred? a = none ↔ ∃ ℓ : Fin M, a = Gen.toLast ℓ :=
  ⟨fun h => ⟨_, Gen.eq_toLast_of_castPred? h⟩, fun ⟨ℓ, h⟩ => h ▸ Gen.castPred?_toLast ℓ⟩

theorem Gen.castSucc_injective {M : ℕ} :
    Function.Injective (Gen.castSucc : Gen M → Gen (M + 1)) := fun a b h => by
  have h' := congrArg Gen.castPred? h
  rwa [Gen.castPred?_castSucc, Gen.castPred?_castSucc, Option.some.injEq] at h'

theorem Gen.toLast_injective {M : ℕ} : Function.Injective (Gen.toLast : Fin M → Gen (M + 1)) :=
  fun a b h => by
    have h' := congrArg (fun x : Gen (M + 1) => (x.1.1 : ℕ)) h
    simp only [Gen.toLast, Fin.val_castSucc] at h'
    exact Fin.ext h'

theorem Gen.castSucc_ne_toLast {M : ℕ} (b : Gen M) (ℓ : Fin M) : b.castSucc ≠ Gen.toLast ℓ :=
  fun h => by
    have h' := congrArg Gen.castPred? h
    rw [Gen.castPred?_castSucc, Gen.castPred?_toLast] at h'
    exact Option.some_ne_none b h'

theorem Gen.castPredList?_map_castSucc {M : ℕ} (w : List (Gen M)) :
    Gen.castPredList? (w.map Gen.castSucc) = some w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.map_cons, Gen.castPredList?, Gen.castPred?_castSucc, ih]

theorem Gen.eq_map_castSucc_of_castPredList? {M : ℕ} {v : List (Gen (M + 1))}
    {w : List (Gen M)} (h : Gen.castPredList? v = some w) : v = w.map Gen.castSucc := by
  induction v generalizing w with
  | nil =>
    simp only [Gen.castPredList?, Option.some.injEq] at h
    subst h; rfl
  | cons a v ih =>
    simp only [Gen.castPredList?] at h
    split at h
    · rename_i b w' ha hv
      simp only [Option.some.injEq] at h
      subst h
      rw [Gen.eq_castSucc_of_castPred? ha, ih hv, List.map_cons]
    · exact absurd h (by simp)

theorem Gen.castPredList?_eq_some_iff {M : ℕ} (v : List (Gen (M + 1))) (w : List (Gen M)) :
    Gen.castPredList? v = some w ↔ v = w.map Gen.castSucc :=
  ⟨Gen.eq_map_castSucc_of_castPredList?, fun h => h ▸ Gen.castPredList?_map_castSucc w⟩

/-- `splitLast` computes the decomposition `m = m'[ℓn]m''`. -/
theorem splitLast_eq {M : ℕ} (w' w'' : List (Gen M)) (ℓ : Fin M) :
    splitLast (w'.map Gen.castSucc ++ Gen.toLast ℓ :: w''.map Gen.castSucc) =
      some (w', ℓ, w'') := by
  induction w' with
  | nil =>
    simp only [List.map_nil, List.nil_append, splitLast, Gen.castPred?_toLast,
      Gen.castPredList?_map_castSucc, Option.map_some]
    rfl
  | cons b w' ih =>
    simp only [List.map_cons, List.cons_append, splitLast, Gen.castPred?_castSucc, ih,
      Option.map_some]

theorem eq_of_splitLast_eq_some {M : ℕ} {v : List (Gen (M + 1))} {w' w'' : List (Gen M)}
    {ℓ : Fin M} (h : splitLast v = some (w', ℓ, w'')) :
    v = w'.map Gen.castSucc ++ Gen.toLast ℓ :: w''.map Gen.castSucc := by
  induction v generalizing w' with
  | nil => simp [splitLast] at h
  | cons a v ih =>
    simp only [splitLast] at h
    split at h
    · rename_i b ha
      obtain ⟨⟨t1, t2, t3⟩, ht, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [Gen.eq_castSucc_of_castPred? ha, ih ht]
      rfl
    · rename_i ha
      obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [Gen.eq_map_castSucc_of_castPredList? hu, List.map_nil, List.nil_append]
      exact congrArg (· :: _) (Gen.eq_toLast_of_castPred? ha)

theorem splitLast_eq_some_iff {M : ℕ} (v : List (Gen (M + 1))) (w' w'' : List (Gen M))
    (ℓ : Fin M) : splitLast v = some (w', ℓ, w'') ↔
      v = w'.map Gen.castSucc ++ Gen.toLast ℓ :: w''.map Gen.castSucc :=
  ⟨eq_of_splitLast_eq_some, fun h => h ▸ splitLast_eq w' w'' ℓ⟩

/-- `splitLast` returns `none` on a word that does not involve `n`. -/
theorem splitLast_map_castSucc {M : ℕ} (w : List (Gen M)) :
    splitLast (w.map Gen.castSucc) = none := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.map_cons, splitLast, Gen.castPred?_castSucc, ih, Option.map_none]

/-- `δ_{n,q}(m'[in]m'')` is `m'm''` if `π(m'')(q) = i`, and `0` otherwise. -/
theorem deltaWord_eq {M : ℕ} (χ : Fin M) (w' w'' : List (Gen M)) (ℓ : Fin M) :
    deltaWord χ (w'.map Gen.castSucc ++ Gen.toLast ℓ :: w''.map Gen.castSucc) =
      if wordPerm w'' χ = ℓ then some (w' ++ w'') else none := by
  unfold deltaWord
  rw [splitLast_eq]

/-- `δ_{n,q}` kills every word that does not involve `n`. -/
theorem deltaWord_map_castSucc {M : ℕ} (χ : Fin M) (w : List (Gen M)) :
    deltaWord χ (w.map Gen.castSucc) = none := by
  unfold deltaWord
  rw [splitLast_map_castSucc]

/-- `δ_{n,q}(m) = m₀` iff `m = m'[in]m''` with `m'` and `m''` not involving `n`, `π(m'')(q) = i`
and `m₀ = m'm''`. -/
theorem deltaWord_eq_some_iff {M : ℕ} (χ : Fin M) (w : List (Gen (M + 1)))
    (w₀ : List (Gen M)) :
    deltaWord χ w = some w₀ ↔
      ∃ (w' w'' : List (Gen M)) (ℓ : Fin M),
        w = w'.map Gen.castSucc ++ Gen.toLast ℓ :: w''.map Gen.castSucc ∧
        wordPerm w'' χ = ℓ ∧ w₀ = w' ++ w'' := by
  constructor
  · intro h
    unfold deltaWord at h
    split at h
    · rename_i w' ℓ w'' hs
      split_ifs at h with hχ
      simp only [Option.some.injEq] at h
      exact ⟨w', w'', ℓ, eq_of_splitLast_eq_some hs, hχ, h.symm⟩
    · exact absurd h (by simp)
  · rintro ⟨w', w'', ℓ, rfl, hχ, rfl⟩
    rw [deltaWord_eq]
    simp only [hχ, ite_true]

/-! ### A surviving word loses one letter -/

theorem deltaWord_length {M : ℕ} (χ : Fin M) (w : List (Gen (M + 1))) (w₀ : List (Gen M))
    (h : deltaWord χ w = some w₀) : w₀.length + 1 = w.length := by
  obtain ⟨w', w'', ℓ, rfl, -, rfl⟩ := (deltaWord_eq_some_iff χ w w₀).mp h
  simp only [List.length_append, List.length_map, List.length_cons]
  omega

/-! ### Examples checked by `decide` (`n = 4`, words in 1-based notation) -/

/-- `[14][23]`: `π([23])(1) = 1`, so `δ_{4,1}` deletes `[14]`. -/
example : deltaWord (M := 3) 0 (word1 [(1, 4), (2, 3)]) = some (word1 [(2, 3)]) := by decide

/-- `[14][23]`: `π([23])(2) = 3 ≠ 1`, so `δ_{4,2}` kills it. -/
example : deltaWord (M := 3) 1 (word1 [(1, 4), (2, 3)]) = none := by decide

/-- `[23][34][12]`: `π([12])(3) = 3`, so `δ_{4,3}` deletes `[34]`. -/
example : deltaWord (M := 3) 2 (word1 [(2, 3), (3, 4), (1, 2)]) =
    some (word1 [(2, 3), (1, 2)]) := by decide

/-- `4` occurs in two letters, so `δ_{4,1}` kills the word. -/
example : deltaWord (M := 3) 0 (word1 [(2, 3), (1, 4), (3, 4)]) = none := by decide

/-- `4` does not occur, so `δ_{4,1}` kills the word. -/
example : deltaWord (M := 3) 0 (word1 [(1, 2), (2, 3)]) = none := by decide

end FKNonneg
