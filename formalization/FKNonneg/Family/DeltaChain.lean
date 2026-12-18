import FKNonneg.Family.DeltaWord
import Mathlib.Data.Finsupp.Basic

/-!
# The composite deletion map on words, and the sets `R(m)`, `U_1`, `U_2`

For `N = 8 + d` and `q_9, …, q_N ∈ [8]`, this file defines the composite
`δ = δ_{9,q_9} ∘ ⋯ ∘ δ_{N,q_N}` of (5.1) on words (`deltaChainWord`), the deletion of the letters
that involve `9, …, N` (`restrictWord`), the vector `μ` and the sets `R(m)`, `U_1`, `U_2` of §5.3,
and the set `U = [8] ∖ {6, 8}` of Lemma 5.7. A word that survives `δ` is mapped to the word obtained
by deleting its letters that involve `9, …, N` (`deltaChainWord_eq_some_restrictWord`).

In Lean, `χ : Fin d → Fin 8` encodes the paper's `q_9, …, q_N` by `χ t = q_{9+t} - 1`, and a label
`t : Fin d` (often named `q` in Lean) is the paper's label `ℓ = 9 + t`.
-/

namespace FKNonneg

/-! ### The composite deletion map on words -/

/-- The map `δ = δ_{9,q_9} ∘ ⋯ ∘ δ_{N,q_N}` of (5.1) on words, with `N = 8 + d` and
`χ t = q_{9+t} - 1`; `none` stands for `0`. For `d = 0` it is the identity. -/
def deltaChainWord : (d : ℕ) → (Fin d → Fin 8) → List (Gen (8 + d)) → Option (List (Gen 8))
  | 0, _, w => some w
  | d + 1, χ, w =>
    (deltaWord (M := 8 + d) (Fin.castLE (by omega) (χ (Fin.last d))) w).bind
      (deltaChainWord d (χ ∘ Fin.castSucc))

/-! ### Restriction, `μ`, `R(m)`, `U_1`, `U_2` and `U` -/

/-- Deletes the letters that involve one of `9, …, N` (0-based indices `≥ 8`). A pair
`(p₁, p₂) ∈ 𝓗_{3,N}(r_1 + d_1) × 𝓗_{3,N}(r_2 + d_2)` is a lift of `(m₁, m₂)` (§5.3) when this map
sends `p₁` to `m₁` and `p₂` to `m₂`. -/
def restrictWord {d : ℕ} (w : List (Gen (8 + d))) : List (Gen 8) :=
  w.filterMap fun a => if h : (a.1.2 : ℕ) < 8 then
    some ⟨(⟨a.1.1, lt_trans (Fin.lt_def.mp a.2) h⟩, ⟨a.1.2, h⟩), Fin.lt_def.mpr (Fin.lt_def.mp a.2)⟩
    else none

/-- The vector `μ` of §5.3, `μ_j = #{ℓ | q_ℓ = j}` (0-based `j`). -/
noncomputable def muVec {d : ℕ} (χ : Fin d → Fin 8) : Fin 8 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (Finset.univ.filter fun q => χ q = j).card

/-- `R(m)`: the set consisting of `1, 2, 3` and the high indices that occur in `m` (§5.3). -/
def Rset (m : List (Gen 8)) : Finset (Fin 8) := {0, 1, 2} ∪ (m.map fun a => a.1.2).toFinset

/-- `π(m₂)⁻¹(R(m₁))`. By Lemma 5.3 (`lem_colors`), this is the set `U_1` of colors of the slots
of `m₁`. -/
def U₁ (m₁ m₂ : List (Gen 8)) : Finset (Fin 8) := (Rset m₁).image fun x => (wordPerm m₂)⁻¹ x

/-- `R(m₂)`. By Lemma 5.3 (`lem_colors`), this is the set `U_2` of colors of the slots of `m₂`. -/
def U₂ (m₂ : List (Gen 8)) : Finset (Fin 8) := Rset m₂

/-- The set `U = [8] ∖ {6, 8}` of Lemma 5.7 (0-based `Fin 8` without `5` and `7`). -/
def Uset : Finset (Fin 8) := Finset.univ \ {5, 7}

/-! ### Auxiliary lemmas

Facts about `splitLast` and `deltaWord`, proved directly from their definitions. -/

namespace DeltaChainAux

theorem castPred?_eq_some {M : ℕ} {a : Gen (M + 1)} {b : Gen M} (h : Gen.castPred? a = some b) :
    a = b.castSucc := by
  unfold Gen.castPred? at h
  split_ifs at h with h1
  cases h
  rfl

theorem castPred?_eq_none {M : ℕ} {a : Gen (M + 1)} (h : Gen.castPred? a = none) :
    (a.1.2 : ℕ) = M := by
  unfold Gen.castPred? at h
  split_ifs at h with h1
  have := a.1.2.isLt
  omega

theorem castPredList?_eq_some {M : ℕ} :
    ∀ {w : List (Gen (M + 1))} {w' : List (Gen M)}, Gen.castPredList? w = some w' →
      w = w'.map Gen.castSucc
  | [], w', h => by
    simp only [Gen.castPredList?, Option.some.injEq] at h
    subst h; rfl
  | a :: w, w', h => by
    unfold Gen.castPredList? at h
    split at h
    · rename_i b w'' hb hw
      cases h
      simp [castPred?_eq_some hb, castPredList?_eq_some hw]
    · cases h

theorem splitLast_eq_some {M : ℕ} :
    ∀ {w : List (Gen (M + 1))} {w' w'' : List (Gen M)} {ℓ : Fin M},
      splitLast w = some (w', ℓ, w'') →
        w = w'.map Gen.castSucc ++ Gen.toLast ℓ :: w''.map Gen.castSucc
  | [], _, _, _, h => by simp [splitLast] at h
  | a :: w, w', w'', ℓ, h => by
    unfold splitLast at h
    split at h
    · rename_i b hb
      obtain ⟨⟨v', ℓ', v''⟩, ht, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [splitLast_eq_some ht, castPred?_eq_some hb]
      simp
    · rename_i hb
      obtain ⟨v'', hv, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [castPredList?_eq_some hv]
      have h2 := castPred?_eq_none hb
      have : a = Gen.toLast
          ⟨a.1.1, by have h1 := Fin.lt_def.mp a.2; have h2 := a.1.2.isLt; omega⟩ := by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Fin.ext; simp [Gen.toLast, h2]
      rw [← this]
      simp

/-- The forward direction of `deltaWord_eq_some_iff` (without the condition on `π(m'')`). -/
theorem deltaWord_eq_some {M : ℕ} {χ : Fin M} {w : List (Gen (M + 1))} {w₀ : List (Gen M)}
    (h : deltaWord χ w = some w₀) :
    ∃ (w' w'' : List (Gen M)) (ℓ : Fin M),
      w = w'.map Gen.castSucc ++ Gen.toLast ℓ :: w''.map Gen.castSucc ∧ w₀ = w' ++ w'' := by
  unfold deltaWord at h
  split at h
  · rename_i w' ℓ w'' hs
    split_ifs at h
    cases h
    exact ⟨w', w'', ℓ, splitLast_eq_some hs, rfl⟩
  · cases h

end DeltaChainAux

theorem deltaChainWord_zero (χ : Fin 0 → Fin 8) (w : List (Gen (8 + 0))) :
    deltaChainWord 0 χ w = some w := rfl

theorem deltaChainWord_succ (d : ℕ) (χ : Fin (d + 1) → Fin 8) (w : List (Gen (8 + (d + 1)))) :
    deltaChainWord (d + 1) χ w =
      (deltaWord (M := 8 + d) (Fin.castLE (by omega) (χ (Fin.last d))) w).bind
        (deltaChainWord d (χ ∘ Fin.castSucc)) := rfl

@[simp] theorem restrictWord_nil {d : ℕ} : restrictWord ([] : List (Gen (8 + d))) = [] := rfl

/-- Letters of `E_{8+d}` mapped into `E_{8+d+1}` restrict as before. -/
theorem restrictWord_map_castSucc {d : ℕ} (w : List (Gen (8 + d))) :
    restrictWord (d := d + 1) (w.map Gen.castSucc) = restrictWord (d := d) w := by
  unfold restrictWord
  rw [List.filterMap_map]
  congr 1

/-- The letter `Gen.toLast ℓ`, which contains the largest index `N`, is deleted by the
restriction. -/
theorem restrictWord_toLast {d : ℕ} (ℓ : Fin (8 + d)) :
    restrictWord (d := d + 1) [Gen.toLast ℓ] = [] := by
  simp [restrictWord, Gen.toLast]

/-- For `d = 0` the restriction is the identity. -/
theorem restrictWord_zero (w : List (Gen (8 + 0))) : restrictWord (d := 0) w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : (a.1.2 : ℕ) < 8 := a.1.2.isLt
    simp only [restrictWord, List.filterMap_cons, ha, ↓reduceDIte] at ih ⊢
    rw [ih]

/-! ### `δ` deletes exactly the letters that involve `9, …, N` -/

theorem restrictWord_append {d : ℕ} (w w' : List (Gen (8 + d))) :
    restrictWord (w ++ w') = restrictWord w ++ restrictWord w' := by
  simp [restrictWord, List.filterMap_append]

theorem deltaChainWord_length (d : ℕ) (χ : Fin d → Fin 8) (w : List (Gen (8 + d)))
    (w₀ : List (Gen 8)) (h : deltaChainWord d χ w = some w₀) : w₀.length + d = w.length := by
  induction d with
  | zero =>
    simp only [deltaChainWord, Option.some.injEq] at h
    subst h; rfl
  | succ d ih =>
    simp only [deltaChainWord] at h
    obtain ⟨w₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    have := ih _ w₁ h₂
    obtain ⟨v', v'', ℓ, rfl, rfl⟩ := DeltaChainAux.deltaWord_eq_some h₁
    simp only [List.length_append, List.length_map, List.length_cons] at this ⊢
    omega

theorem deltaChainWord_eq_some_restrictWord (d : ℕ) (χ : Fin d → Fin 8) (w : List (Gen (8 + d)))
    (w₀ : List (Gen 8)) (h : deltaChainWord d χ w = some w₀) : w₀ = restrictWord w := by
  induction d with
  | zero =>
    simp only [deltaChainWord, Option.some.injEq] at h
    subst h
    exact (restrictWord_zero _).symm
  | succ d ih =>
    simp only [deltaChainWord] at h
    obtain ⟨w₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    rw [ih _ w₁ h₂]
    obtain ⟨v', v'', ℓ, rfl, rfl⟩ := DeltaChainAux.deltaWord_eq_some h₁
    rw [List.append_cons, restrictWord_append, restrictWord_append, restrictWord_append,
      restrictWord_map_castSucc, restrictWord_map_castSucc, restrictWord_toLast, List.append_nil]

end FKNonneg
