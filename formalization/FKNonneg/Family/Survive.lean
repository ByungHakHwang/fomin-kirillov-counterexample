import FKNonneg.Family.Slots
import FKNonneg.Family.Lifts
import FKNonneg.Family.DeltaChain

/-!
# Lifts that survive the deletion maps

Lemma 5.4 (`lem_survive`): if a lift `(m̂₁, m̂₂)` of `(m₁, m₂)` survives `δ`, then
`δ(m̂₁m̂₂) = m₁m₂`, and it survives `δ` if and only if (a) each of `9, …, N` is the label of exactly
one inserted letter, (b) the letter with label `ℓ` lies in a slot of color `q_ℓ`, and (c) for every
color, the labels of the letters in slots of that color increase from left to right.

In Lean, `s` is `r_1`, `χ t = q_{9+t} - 1`, and a label `t : Fin d` (often named `q`) is the paper's
`ℓ = 9 + t`. The color of the slot of an inserted letter is computed from the position of the letter
in `m̂₁m̂₂` (`colorAt`), and conditions (a)–(c) are stated in terms of positions.
-/

namespace FKNonneg

/-! ### Labels and colors of letters -/

/-- The label `9 + q` of an inserted letter `[i, 9+q]`, returned as `q`; `none` for a letter of
`E_8`. -/
def labelOf {d : ℕ} (a : Gen (8 + d)) : Option (Fin d) :=
  if h : 8 ≤ (a.1.2 : ℕ) then some ⟨a.1.2 - 8, by have := a.1.2.isLt; omega⟩ else none

/-- The color of the slot of the letter at position `t` of `w`: follow its smaller index through
the letters of `E_8` after position `t`, that is, through the letters of `m₁m₂` after the slot. -/
def colorAt {d : ℕ} (w : List (Gen (8 + d))) (t : ℕ) : Fin 8 :=
  match w[t]? with
  | some a => if h : (a.1.1 : ℕ) < 8 then follow (restrictWord (w.drop (t + 1))) ⟨a.1.1, h⟩ else 0
  | none => 0

/-! #### Auxiliary lemmas -/

namespace SurviveAux

/-! ### The list of labels and colors of a word -/

theorem restrictWord_cons_toLast {d : ℕ} (ℓ : Fin (8 + d)) (w : List (Gen (8 + (d + 1)))) :
    restrictWord (d := d + 1) (Gen.toLast ℓ :: w) = restrictWord w := by
  have : Gen.toLast ℓ :: w = [Gen.toLast ℓ] ++ w := rfl
  rw [this, restrictWord_append, restrictWord_toLast, List.nil_append]

/-- The number obtained by following the smaller index of `a` through `r` (`0` if that index is
not in `[8]`). -/
def colorC {d : ℕ} (a : Gen (8 + d)) (r : List (Gen 8)) : Fin 8 :=
  if h : (a.1.1 : ℕ) < 8 then follow r ⟨a.1.1, h⟩ else 0

/-- The label and the color of every letter of a word that is followed by the word `ctx` of
`E_8`. -/
def infoC {d : ℕ} (ctx : List (Gen 8)) : List (Gen (8 + d)) → List (Option (Fin d) × Fin 8)
  | [] => []
  | a :: w => (labelOf a, colorC a (restrictWord w ++ ctx)) :: infoC ctx w

/-- The label and the color of every letter of a word. -/
def info {d : ℕ} (w : List (Gen (8 + d))) : List (Option (Fin d) × Fin 8) := infoC [] w

@[simp] theorem infoC_nil {d : ℕ} (ctx : List (Gen 8)) : infoC (d := d) ctx [] = [] := rfl

theorem infoC_cons {d : ℕ} (ctx : List (Gen 8)) (a : Gen (8 + d)) (w : List (Gen (8 + d))) :
    infoC ctx (a :: w) = (labelOf a, colorC a (restrictWord w ++ ctx)) :: infoC ctx w := rfl

theorem infoC_append {d : ℕ} (ctx : List (Gen 8)) (u v : List (Gen (8 + d))) :
    infoC ctx (u ++ v) = infoC (restrictWord v ++ ctx) u ++ infoC ctx v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append, infoC_cons, infoC_cons, ih, restrictWord_append, List.append_assoc]
    rfl

theorem length_infoC {d : ℕ} (ctx : List (Gen 8)) (w : List (Gen (8 + d))) :
    (infoC ctx w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [infoC_cons, List.length_cons, List.length_cons, ih]

theorem map_fst_infoC {d : ℕ} (ctx : List (Gen 8)) (w : List (Gen (8 + d))) :
    (infoC ctx w).map Prod.fst = w.map labelOf := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [infoC_cons, List.map_cons, List.map_cons, ih]

theorem colorAt_cons_succ {d : ℕ} (a : Gen (8 + d)) (w : List (Gen (8 + d))) (t : ℕ) :
    colorAt (a :: w) (t + 1) = colorAt w t := by
  unfold colorAt
  simp only [List.getElem?_cons_succ, List.drop_succ_cons]

theorem colorAt_cons_zero {d : ℕ} (a : Gen (8 + d)) (w : List (Gen (8 + d))) :
    colorAt (a :: w) 0 = colorC a (restrictWord w) := by
  unfold colorAt colorC
  simp only [List.getElem?_cons_zero, List.drop_succ_cons, List.drop_zero]

theorem info_getElem? {d : ℕ} (w : List (Gen (8 + d))) (t : ℕ) :
    (info w)[t]? = w[t]?.map fun a => (labelOf a, colorAt w t) := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    cases t with
    | zero =>
      simp only [info, infoC_cons, List.getElem?_cons_zero, Option.map_some, List.append_nil,
        colorAt_cons_zero]
    | succ t =>
      have := ih t
      simp only [info] at this
      simp only [info, infoC_cons, List.getElem?_cons_succ, this, colorAt_cons_succ]

theorem info_getElem {d : ℕ} (w : List (Gen (8 + d))) (t : ℕ) (ht : t < (info w).length) :
    (info w)[t] = (labelOf (w[t]'(by rw [info, length_infoC] at ht; exact ht)), colorAt w t) := by
  have h := info_getElem? w t
  rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem (by rw [info, length_infoC] at ht; exact ht),
    Option.map_some, Option.some.injEq] at h
  exact h

/-! ### Moving a word up to `E_{N+1}` -/

/-- Moves an entry `(label, color)` from `E_N` to `E_{N+1}` along `Fin.castSucc`. -/
def lift {d : ℕ} (e : Option (Fin d) × Fin 8) : Option (Fin (d + 1)) × Fin 8 :=
  (e.1.map Fin.castSucc, e.2)

theorem labelOf_castSucc {d : ℕ} (a : Gen (8 + d)) :
    labelOf (d := d + 1) (Gen.castSucc a) = (labelOf a).map Fin.castSucc := by
  unfold labelOf
  by_cases h : 8 ≤ (a.1.2 : ℕ)
  · have h' : 8 ≤ ((Gen.castSucc a).1.2 : ℕ) := h
    simp only [h, h', ↓reduceDIte, Option.map_some]
    rfl
  · have h' : ¬ 8 ≤ ((Gen.castSucc a).1.2 : ℕ) := h
    simp only [h, h', ↓reduceDIte, Option.map_none]

theorem labelOf_toLast {d : ℕ} (ℓ : Fin (8 + d)) :
    labelOf (d := d + 1) (Gen.toLast ℓ) = some (Fin.last d) := by
  unfold labelOf
  have h' : 8 ≤ ((Gen.toLast ℓ).1.2 : ℕ) := by simp [Gen.toLast]
  simp only [h', ↓reduceDIte, Option.some.injEq]
  apply Fin.ext
  simp [Gen.toLast]

theorem colorC_castSucc {d : ℕ} (a : Gen (8 + d)) (r : List (Gen 8)) :
    colorC (d := d + 1) (Gen.castSucc a) r = colorC a r := rfl

theorem colorC_toLast {d : ℕ} (ℓ : Fin (8 + d)) (hℓ : (ℓ : ℕ) < 8) (r : List (Gen 8)) :
    colorC (d := d + 1) (Gen.toLast ℓ) r = follow r ⟨ℓ, hℓ⟩ := by
  unfold colorC
  have h : ((Gen.toLast ℓ).1.1 : ℕ) < 8 := hℓ
  simp only [h, ↓reduceDIte]
  rfl

theorem infoC_map_castSucc {d : ℕ} (ctx : List (Gen 8)) (u : List (Gen (8 + d))) :
    infoC (d := d + 1) ctx (u.map Gen.castSucc) = (infoC ctx u).map lift := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons, infoC_cons, infoC_cons, List.map_cons, ih, labelOf_castSucc,
      colorC_castSucc, restrictWord_map_castSucc]
    rfl

/-- The list of labels and colors of the word `u ++ Gen.toLast ℓ :: v`, whose letter
`Gen.toLast ℓ` carries the largest label `N`. -/
theorem info_split {d : ℕ} (u v : List (Gen (8 + d))) (ℓ : Fin (8 + d)) (hℓ : (ℓ : ℕ) < 8) :
    info (d := d + 1) (u.map Gen.castSucc ++ Gen.toLast ℓ :: v.map Gen.castSucc) =
      (infoC (restrictWord v) u).map lift ++
        (some (Fin.last d), follow (restrictWord v) ⟨ℓ, hℓ⟩) :: (info v).map lift := by
  unfold info
  rw [infoC_append, infoC_cons, infoC_map_castSucc, infoC_map_castSucc, labelOf_toLast,
    colorC_toLast ℓ hℓ, List.append_nil, restrictWord_cons_toLast,
    restrictWord_map_castSucc, List.append_nil]

theorem info_append {d : ℕ} (u v : List (Gen (8 + d))) :
    info (u ++ v) = infoC (restrictWord v) u ++ info v := by
  unfold info
  rw [infoC_append, List.append_nil]

/-! ### The conditions of Lemma 5.4 on lists of labels and colors -/

/-- Within a color, labels increase from left to right. -/
def Rel {d : ℕ} (e e' : Option (Fin d) × Fin 8) : Prop :=
  ∀ q q', e.1 = some q → e'.1 = some q' → e.2 = e'.2 → q < q'

/-- Conditions (a), (b) and (c) of Lemma 5.4 on a list of labels and colors. -/
def critL {d : ℕ} (χ : Fin d → Fin 8) (L : List (Option (Fin d) × Fin 8)) : Prop :=
  (∀ q, (L.map Prod.fst).count (some q) = 1) ∧ (∀ e ∈ L, ∀ q, e.1 = some q → e.2 = χ q) ∧
    L.Pairwise Rel

/-- No inserted letter of `B` has color `c`. -/
def noObs {d : ℕ} (B : List (Option (Fin d) × Fin 8)) (c : Fin 8) : Prop :=
  ∀ b ∈ B, ∀ q, b.1 = some q → b.2 ≠ c

theorem lift_fst_eq_some {d : ℕ} (e : Option (Fin d) × Fin 8) (q : Fin (d + 1)) :
    (lift e).1 = some q ↔ ∃ q₀, e.1 = some q₀ ∧ Fin.castSucc q₀ = q := by
  unfold lift
  exact Option.map_eq_some_iff

theorem map_fst_map_lift {d : ℕ} (L : List (Option (Fin d) × Fin 8)) :
    (L.map lift).map Prod.fst = (L.map Prod.fst).map (Option.map Fin.castSucc) := by
  simp [List.map_map, Function.comp_def, lift]

theorem count_lift {d : ℕ} (L : List (Option (Fin d) × Fin 8)) (q : Fin d) :
    ((L.map lift).map Prod.fst).count (some (Fin.castSucc q)) = (L.map Prod.fst).count (some q) := by
  rw [map_fst_map_lift]
  exact List.count_map_of_injective _ _ (Option.map_injective (Fin.castSucc_injective d)) (some q)

theorem count_lift_last {d : ℕ} (L : List (Option (Fin d) × Fin 8)) :
    ((L.map lift).map Prod.fst).count (some (Fin.last d)) = 0 := by
  rw [map_fst_map_lift, List.count_eq_zero]
  intro h
  obtain ⟨o, -, ho⟩ := List.mem_map.mp h
  obtain ⟨q, -, hq⟩ := Option.map_eq_some_iff.mp ho
  exact (Fin.castSucc_lt_last q).ne hq

theorem rel_lift {d : ℕ} (e e' : Option (Fin d) × Fin 8) : Rel (lift e) (lift e') ↔ Rel e e' := by
  constructor
  · intro h q q' hq hq' hc
    have := h (Fin.castSucc q) (Fin.castSucc q') ((lift_fst_eq_some _ _).mpr ⟨q, hq, rfl⟩)
      ((lift_fst_eq_some _ _).mpr ⟨q', hq', rfl⟩) hc
    exact Fin.castSucc_lt_castSucc_iff.mp this
  · intro h Q Q' hQ hQ' hc
    obtain ⟨q, hq, rfl⟩ := (lift_fst_eq_some _ _).mp hQ
    obtain ⟨q', hq', rfl⟩ := (lift_fst_eq_some _ _).mp hQ'
    exact Fin.castSucc_lt_castSucc_iff.mpr (h q q' hq hq' hc)

theorem critL_split {d : ℕ} (χ : Fin (d + 1) → Fin 8) (A B : List (Option (Fin d) × Fin 8))
    (c : Fin 8) :
    critL χ (A.map lift ++ (some (Fin.last d), c) :: B.map lift) ↔
      critL (χ ∘ Fin.castSucc) (A ++ B) ∧ c = χ (Fin.last d) ∧ noObs B c := by
  unfold critL
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro q
      have := ha (Fin.castSucc q)
      have hne : Fin.last d ≠ Fin.castSucc q := (Fin.castSucc_lt_last q).ne'
      rw [List.map_append, List.map_cons, List.count_append, List.count_cons, count_lift,
        count_lift] at this
      rw [List.map_append, List.count_append]
      simpa [hne] using this
    · intro e he q hq
      rcases List.mem_append.mp he with he | he
      · exact hb (lift e) (List.mem_append_left _ (List.mem_map_of_mem he)) (Fin.castSucc q)
          ((lift_fst_eq_some _ _).mpr ⟨q, hq, rfl⟩)
      · exact hb (lift e) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he)))
          (Fin.castSucc q) ((lift_fst_eq_some _ _).mpr ⟨q, hq, rfl⟩)
    · rw [List.pairwise_append, List.pairwise_cons, List.pairwise_map, List.pairwise_map] at hc
      obtain ⟨hA, ⟨-, hB⟩, hAB⟩ := hc
      rw [List.pairwise_append]
      refine ⟨hA.imp fun h => (rel_lift _ _).mp h, hB.imp fun h => (rel_lift _ _).mp h, ?_⟩
      intro a ha' b hb'
      exact (rel_lift _ _).mp (hAB (lift a) (List.mem_map_of_mem ha') (lift b)
        (List.mem_cons_of_mem _ (List.mem_map_of_mem hb')))
    · exact hb _ (List.mem_append_right _ List.mem_cons_self) (Fin.last d) rfl
    · intro b hb' q hq hbc
      rw [List.pairwise_append, List.pairwise_cons] at hc
      have := hc.2.1.1 (lift b) (List.mem_map_of_mem hb') (Fin.last d) (Fin.castSucc q) rfl
        ((lift_fst_eq_some _ _).mpr ⟨q, hq, rfl⟩) hbc.symm
      exact absurd this (not_lt.mpr (Fin.castSucc_lt_last q).le)
  · rintro ⟨⟨ha, hb, hc⟩, hlast, hobs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro q
      induction q using Fin.lastCases with
      | last =>
        rw [List.map_append, List.map_cons, List.count_append, List.count_cons, count_lift_last,
          count_lift_last]
        simp
      | cast q =>
        have := ha q
        have hne : Fin.last d ≠ Fin.castSucc q := (Fin.castSucc_lt_last q).ne'
        rw [List.map_append, List.count_append] at this
        rw [List.map_append, List.map_cons, List.count_append, List.count_cons, count_lift,
          count_lift]
        simpa [hne] using this
    · intro e he Q hQ
      rcases List.mem_append.mp he with he | he
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        obtain ⟨q, hq, rfl⟩ := (lift_fst_eq_some _ _).mp hQ
        exact hb e' (List.mem_append_left _ he') q hq
      · rcases List.mem_cons.mp he with rfl | he
        · cases hQ; exact hlast
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
          obtain ⟨q, hq, rfl⟩ := (lift_fst_eq_some _ _).mp hQ
          exact hb e' (List.mem_append_right _ he') q hq
    · rw [List.pairwise_append] at hc
      obtain ⟨hA, hB, hAB⟩ := hc
      rw [List.pairwise_append, List.pairwise_cons, List.pairwise_map, List.pairwise_map]
      refine ⟨hA.imp fun h => (rel_lift _ _).mpr h, ⟨?_, hB.imp fun h => (rel_lift _ _).mpr h⟩, ?_⟩
      · intro b hb' Q Q' hQ hQ' hcol
        cases hQ
        obtain ⟨b, hb'', rfl⟩ := List.mem_map.mp hb'
        obtain ⟨q, hq, rfl⟩ := (lift_fst_eq_some _ _).mp hQ'
        exact absurd hcol.symm (hobs b hb'' q hq)
      · intro a ha' b hb'
        obtain ⟨a, ha'', rfl⟩ := List.mem_map.mp ha'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · intro Q Q' hQ hQ' _
          cases hQ'
          obtain ⟨q, -, rfl⟩ := (lift_fst_eq_some _ _).mp hQ
          exact Fin.castSucc_lt_last q
        · obtain ⟨b, hb'', rfl⟩ := List.mem_map.mp hb'
          exact (rel_lift _ _).mpr (hAB a ha'' b hb'')

/-! ### Following a number through a word with inserted letters -/

/-- `[8]` as a subset of `[8 + d]`. -/
def c8 {d : ℕ} (y : Fin 8) : Fin (8 + d) := Fin.castLE (Nat.le_add_right 8 d) y

@[simp] theorem c8_val {d : ℕ} (y : Fin 8) : ((c8 (d := d) y : Fin (8 + d)) : ℕ) = y := rfl

theorem c8_injective {d : ℕ} : Function.Injective (c8 (d := d)) := fun y z h => by
  have := congrArg Fin.val h
  exact Fin.ext this

theorem info_cons {d : ℕ} (a : Gen (8 + d)) (v : List (Gen (8 + d))) :
    info (a :: v) = (labelOf a, colorC a (restrictWord v)) :: info v := by
  unfold info
  rw [infoC_cons, List.append_nil]

theorem labelOf_of_lt {d : ℕ} {a : Gen (8 + d)} (h : (a.1.2 : ℕ) < 8) : labelOf a = none := by
  unfold labelOf
  simp only [show ¬ 8 ≤ (a.1.2 : ℕ) by omega, ↓reduceDIte]

theorem labelOf_of_ge {d : ℕ} {a : Gen (8 + d)} (h : 8 ≤ (a.1.2 : ℕ)) :
    labelOf a = some ⟨a.1.2 - 8, by have := a.1.2.isLt; omega⟩ := by
  unfold labelOf
  simp only [h, ↓reduceDIte]

theorem labelOf_eq_of_col {d : ℕ} {a b : Gen (8 + d)} (h : a.1.2 = b.1.2) :
    labelOf a = labelOf b := by
  unfold labelOf
  simp only [h]

/-- A step of the proof of Lemma 5.4. Let `v` be a word in which each label occurs at most once
and all smaller indices are in `[8]`, and let `y ∈ [8]`. If no inserted letter of `v` has the color
obtained by following `y` through the restriction of `v`, then following `y` through `v` gives the
same number; otherwise it ends at a label. -/
theorem follow_div {d : ℕ} (v : List (Gen (8 + d))) (hrow : ∀ a ∈ v, (a.1.1 : ℕ) < 8)
    (hcnt : ∀ q, (v.map labelOf).count (some q) ≤ 1) (y : Fin 8) :
    (noObs (info v) (follow (restrictWord v) y) →
        follow v (c8 y) = c8 (follow (restrictWord v) y)) ∧
      (¬ noObs (info v) (follow (restrictWord v) y) → 8 ≤ (follow v (c8 y) : ℕ)) := by
  induction v generalizing y with
  | nil =>
    refine ⟨fun _ => rfl, fun h => absurd (fun b hb => by simp [info] at hb) h⟩
  | cons a v ih =>
    have hrow' : ∀ b ∈ v, (b.1.1 : ℕ) < 8 := fun b hb => hrow b (List.mem_cons_of_mem _ hb)
    have hcnt' : ∀ q, (v.map labelOf).count (some q) ≤ 1 := fun q =>
      le_trans (List.Sublist.count_le _ ((List.sublist_cons_self a v).map _)) (hcnt q)
    rw [info_cons, follow_cons]
    by_cases ha : (a.1.2 : ℕ) < 8
    · -- a letter of `E_8`
      rw [LiftsAux.restrictWord_cons_of_lt ha, follow_cons]
      have hl : labelOf a = none := labelOf_of_lt ha
      have hnob : ∀ c, noObs ((labelOf a, colorC a (restrictWord v)) :: info v) c ↔
          noObs (info v) c := by
        intro c
        constructor
        · intro h b hb q hq
          exact h b (List.mem_cons_of_mem _ hb) q hq
        · intro h b hb q hq
          rcases List.mem_cons.mp hb with rfl | hb
          · rw [hl] at hq; cases hq
          · exact h b hb q hq
      have hp : a.perm (c8 y) = c8 ((LiftsAux.res1 a ha).perm y) := by
        apply Fin.ext
        simp only [Gen.perm, Equiv.swap_apply_def, c8_val]
        simp only [c8, Fin.ext_iff, Fin.val_castLE, LiftsAux.res1]
        split_ifs <;> simp_all
      rw [hnob, hp]
      exact ih hrow' hcnt' _
    · -- an inserted letter `[i, 9+q]` (0-based `(i, 8 + q)`)
      have hge : 8 ≤ (a.1.2 : ℕ) := by omega
      rw [LiftsAux.restrictWord_cons_of_ge hge]
      have hra := hrow a List.mem_cons_self
      have hl := labelOf_of_ge hge
      have hcol : colorC a (restrictWord v) = follow (restrictWord v) ⟨a.1.1, hra⟩ := by
        unfold colorC; simp only [hra, ↓reduceDIte]
      by_cases hy : (y : ℕ) = a.1.1
      · have hyeq : y = ⟨a.1.1, hra⟩ := Fin.ext hy
        have hob : ¬ noObs ((labelOf a, colorC a (restrictWord v)) :: info v)
            (follow (restrictWord v) y) := by
          intro h
          exact h _ List.mem_cons_self _ hl (by rw [hcol, hyeq])
        refine ⟨fun h => absurd h hob, fun _ => ?_⟩
        have hp : a.perm (c8 y) = a.1.2 := by
          rw [Gen.perm]
          have : c8 y = a.1.1 := Fin.ext hy
          rw [this, Equiv.swap_apply_left]
        rw [hp, SlotsAux.follow_fix]
        · exact hge
        · intro b hb
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have := hrow' b hb; rw [h] at this; omega
          · have h1 := hcnt ⟨a.1.2 - 8, by have := a.1.2.isLt; omega⟩
            rw [List.map_cons, List.count_cons, hl] at h1
            simp only [beq_self_eq_true, ↓reduceIte] at h1
            have h2 : (v.map labelOf).count (some ⟨a.1.2 - 8, by have := a.1.2.isLt; omega⟩) = 0 := by
              omega
            rw [List.count_eq_zero] at h2
            apply h2
            rw [← hl, ← labelOf_eq_of_col h]
            exact List.mem_map_of_mem hb
      · have hne : colorC a (restrictWord v) ≠ follow (restrictWord v) y := by
          rw [hcol]
          intro h
          exact hy (congrArg Fin.val (follow_injective _ h)).symm
        have hnob : noObs ((labelOf a, colorC a (restrictWord v)) :: info v)
            (follow (restrictWord v) y) ↔ noObs (info v) (follow (restrictWord v) y) := by
          constructor
          · intro h b hb q hq
            exact h b (List.mem_cons_of_mem _ hb) q hq
          · intro h b hb q hq
            rcases List.mem_cons.mp hb with rfl | hb
            · exact hne
            · exact h b hb q hq
        have hp : a.perm (c8 y) = c8 y := by
          rw [Gen.perm]
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; exact hy (congrArg Fin.val h)
          · intro h; have := congrArg Fin.val h; simp only [c8_val] at this; omega
        rw [hnob, hp]
        exact ih hrow' hcnt' y

/-! ### The largest label occurs exactly once iff `splitLast` succeeds -/

theorem labelOf_eq_last_iff {d : ℕ} (a : Gen (8 + (d + 1))) :
    labelOf a = some (Fin.last d) ↔ Gen.castPred? (M := 8 + d) a = none := by
  have h2 := a.1.2.isLt
  unfold labelOf Gen.castPred?
  by_cases h : 8 ≤ (a.1.2 : ℕ)
  · simp only [h, ↓reduceDIte, Option.some.injEq, Fin.ext_iff, Fin.val_last]
    by_cases h' : (a.1.2 : ℕ) < 8 + d
    · simp only [h', ↓reduceDIte, reduceCtorEq, iff_false]; omega
    · simp only [h', ↓reduceDIte, iff_true]; omega
  · have h' : (a.1.2 : ℕ) < 8 + d := by omega
    simp only [h, h', ↓reduceDIte, reduceCtorEq]

theorem castPredList?_ne_none {M : ℕ} :
    ∀ w : List (Gen (M + 1)), (∀ b ∈ w, Gen.castPred? b ≠ none) → Gen.castPredList? w ≠ none
  | [], _ => by simp [Gen.castPredList?]
  | b :: w, h => by
    obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.mp (h b List.mem_cons_self)
    obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.mp
      (castPredList?_ne_none w fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [Gen.castPredList?, hb', hw']

theorem splitLast_ne_none {d : ℕ} :
    ∀ w : List (Gen (8 + (d + 1))), (w.map labelOf).count (some (Fin.last d)) = 1 →
      splitLast (M := 8 + d) w ≠ none
  | [], h => by simp at h
  | a :: w, h => by
    rw [List.map_cons, List.count_cons] at h
    cases hc : Gen.castPred? (M := 8 + d) a with
    | none =>
      have hl := (labelOf_eq_last_iff a).mpr hc
      rw [hl] at h
      simp only [beq_self_eq_true, ↓reduceIte, Nat.add_eq_right] at h
      rw [List.count_eq_zero] at h
      have hw : ∀ b ∈ w, Gen.castPred? (M := 8 + d) b ≠ none := by
        intro b hb hb'
        exact h ((labelOf_eq_last_iff b).mpr hb' ▸ List.mem_map_of_mem hb)
      obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.mp (castPredList?_ne_none w hw)
      simp [splitLast, hc, hw']
    | some b =>
      have hl : labelOf a ≠ some (Fin.last d) := fun h' => by
        rw [(labelOf_eq_last_iff a).mp h'] at hc; cases hc
      have h' : (w.map labelOf).count (some (Fin.last d)) = 1 := by
        simpa [hl] using h
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (splitLast_ne_none w h')
      simp [splitLast, hc, ht]

/-! ### Lemma 5.4 on lists of labels and colors, by induction on `d` -/

theorem critL_zero (χ : Fin 0 → Fin 8) (L : List (Option (Fin 0) × Fin 8)) : critL χ L :=
  ⟨fun q => q.elim0, fun _ _ q _ => q.elim0, List.pairwise_of_forall fun _ _ q => q.elim0⟩

theorem survive_main (d : ℕ) : ∀ (χ : Fin d → Fin 8) (w : List (Gen (8 + d))),
    (∀ a ∈ w, (a.1.1 : ℕ) < 8) → (deltaChainWord d χ w = some (restrictWord w) ↔ critL χ (info w)) := by
  induction d with
  | zero =>
    intro χ w _
    rw [deltaChainWord_zero, restrictWord_zero]
    exact ⟨fun _ => critL_zero χ _, fun _ => rfl⟩
  | succ d ih =>
    intro χ w hrow
    cases hs : splitLast (M := 8 + d) w with
    | none =>
      have hL : deltaChainWord (d + 1) χ w = none := by
        rw [deltaChainWord_succ]
        unfold deltaWord
        rw [hs]
        rfl
      rw [hL]
      refine ⟨fun h => absurd h (by simp), fun h => absurd hs (splitLast_ne_none w ?_)⟩
      have := h.1 (Fin.last d)
      rwa [info, map_fst_infoC] at this
    | some t =>
      obtain ⟨u, ℓ, v⟩ := t
      have hw := eq_of_splitLast_eq_some hs
      subst hw
      have hℓ : (ℓ : ℕ) < 8 := hrow _ (List.mem_append_right _ List.mem_cons_self)
      have hrowu : ∀ b ∈ u, (b.1.1 : ℕ) < 8 := fun b hb =>
        hrow _ (List.mem_append_left _ (List.mem_map_of_mem hb))
      have hrowv : ∀ b ∈ v, (b.1.1 : ℕ) < 8 := fun b hb =>
        hrow _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hb)))
      have hrowuv : ∀ b ∈ u ++ v, (b.1.1 : ℕ) < 8 := by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hrowu b hb
        · exact hrowv b hb
      have hres : restrictWord (d := d + 1) (u.map Gen.castSucc ++ Gen.toLast ℓ :: v.map Gen.castSucc) =
          restrictWord (u ++ v) := by
        rw [restrictWord_append, restrictWord_cons_toLast, restrictWord_map_castSucc,
          restrictWord_map_castSucc, restrictWord_append]
      have ih' := ih (χ ∘ Fin.castSucc) (u ++ v) hrowuv
      rw [info_append] at ih'
      rw [deltaChainWord_succ, deltaWord_eq, info_split u v ℓ hℓ, critL_split, hres]
      -- the condition for `δ_{N,q_N}`, given conditions (a)–(c) for the other labels
      have key : critL (χ ∘ Fin.castSucc) (infoC (restrictWord v) u ++ info v) →
          (wordPerm v (Fin.castLE (by omega) (χ (Fin.last d))) = ℓ ↔
            follow (restrictWord v) ⟨ℓ, hℓ⟩ = χ (Fin.last d) ∧
              noObs (info v) (follow (restrictWord v) ⟨ℓ, hℓ⟩)) := by
        intro hcrit
        have hcnt : ∀ q, (v.map labelOf).count (some q) ≤ 1 := by
          intro q
          have := hcrit.1 q
          rw [List.map_append, List.count_append] at this
          unfold info at this
          rw [map_fst_infoC [] v] at this
          omega
        have hdiv := follow_div v hrowv hcnt ⟨ℓ, hℓ⟩
        have hℓc : ℓ = c8 ⟨ℓ, hℓ⟩ := Fin.ext rfl
        have hχc : (Fin.castLE (by omega) (χ (Fin.last d)) : Fin (8 + d)) = c8 (χ (Fin.last d)) :=
          Fin.ext rfl
        have hwp : wordPerm v (Fin.castLE (by omega) (χ (Fin.last d))) = ℓ ↔
            follow v ℓ = Fin.castLE (by omega) (χ (Fin.last d)) := by
          rw [follow_eq, Equiv.Perm.inv_eq_iff_eq, eq_comm]
        rw [hwp, hχc]
        conv_lhs => rw [hℓc]
        by_cases hob : noObs (info v) (follow (restrictWord v) ⟨ℓ, hℓ⟩)
        · rw [hdiv.1 hob]
          exact ⟨fun h => ⟨c8_injective h, hob⟩, fun h => by rw [h.1]⟩
        · have h8 := hdiv.2 hob
          refine ⟨fun h => ?_, fun h => absurd h.2 hob⟩
          rw [h, c8_val] at h8
          have := (χ (Fin.last d)).isLt
          omega
      by_cases hc : wordPerm v (Fin.castLE (by omega) (χ (Fin.last d))) = ℓ
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), Option.bind_some, ih']
        exact ⟨fun h => ⟨h, (key h).mp hc⟩, fun h => h.1⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), Option.bind_none]
        exact ⟨fun h => absurd h (by simp), fun h => absurd ((key h.1).mpr h.2) hc⟩

/-! ### Back to positions -/

theorem length_info {d : ℕ} (w : List (Gen (8 + d))) : (info w).length = w.length :=
  length_infoC [] w

theorem critL_info_iff {d : ℕ} (χ : Fin d → Fin 8) (w : List (Gen (8 + d))) :
    critL χ (info w) ↔
      (∀ q : Fin d, (w.filter fun a => labelOf a = some q).length = 1) ∧
      (∀ (t : ℕ) (ht : t < w.length) (q : Fin d), labelOf w[t] = some q → colorAt w t = χ q) ∧
      (∀ (t t' : ℕ) (ht : t < w.length) (ht' : t' < w.length) (q q' : Fin d),
          t < t' → labelOf w[t] = some q → labelOf w[t'] = some q' →
          colorAt w t = colorAt w t' → q < q') := by
  unfold critL
  have hlen := length_info w
  apply and_congr
  · apply forall_congr'
    intro q
    rw [info, map_fst_infoC, List.count, List.countP_map, List.countP_eq_length_filter]
    have : ((fun x => x == some q) ∘ labelOf) = fun a : Gen (8 + d) => decide (labelOf a = some q) := by
      funext a
      by_cases h : labelOf a = some q <;> simp [h]
    rw [this]
  apply and_congr
  · rw [List.forall_mem_iff_getElem]
    constructor
    · intro h t ht q hq
      have := h t (hlen ▸ ht) q
      rw [info_getElem] at this
      exact this hq
    · intro h t ht q hq
      rw [info_getElem] at hq ⊢
      exact h t (hlen ▸ ht) q hq
  · rw [List.pairwise_iff_getElem]
    constructor
    · intro h t t' ht ht' q q' htt' hq hq' hc
      have := h t t' (hlen ▸ ht) (hlen ▸ ht') htt'
      rw [info_getElem, info_getElem] at this
      exact this q q' hq hq' hc
    · intro h t t' ht ht' htt' q q' hq hq' hc
      simp only [info_getElem] at hq hq' hc
      exact h t t' (hlen ▸ ht) (hlen ▸ ht') q q' htt' hq hq' hc

end SurviveAux

/-- Lemma 5.4, with `s = r_1`: for a lift `(p₁, p₂)` of `(m₁, m₂)`, `δ(p₁p₂)` is `0` or `m₁m₂`,
and `p₁p₂` survives `δ` iff conditions (a), (b) and (c) hold. -/
theorem lem_survive (d d₁ d₂ s : ℕ) (hd : d₁ + d₂ = d) (hs : s ≤ 8) (χ : Fin d → Fin 8)
    (m₁ m₂ : List (Gen 8)) (hm₁ : m₁ ∈ HSet 8 3 s) (hm₂ : m₂ ∈ HSet 8 3 (8 - s))
    (p₁ p₂ : List (Gen (8 + d))) (hp₁ : p₁ ∈ HSet (8 + d) 3 (s + d₁))
    (hp₂ : p₂ ∈ HSet (8 + d) 3 (8 - s + d₂))
    (hr₁ : restrictWord p₁ = m₁) (hr₂ : restrictWord p₂ = m₂) :
    (deltaChainWord d χ (p₁ ++ p₂) = none ∨ deltaChainWord d χ (p₁ ++ p₂) = some (m₁ ++ m₂)) ∧
    (deltaChainWord d χ (p₁ ++ p₂) = some (m₁ ++ m₂) ↔
      (∀ q : Fin d, ((p₁ ++ p₂).filter fun a => labelOf a = some q).length = 1) ∧
      (∀ (t : ℕ) (ht : t < (p₁ ++ p₂).length) (q : Fin d),
          labelOf (p₁ ++ p₂)[t] = some q → colorAt (p₁ ++ p₂) t = χ q) ∧
      (∀ (t t' : ℕ) (ht : t < (p₁ ++ p₂).length) (ht' : t' < (p₁ ++ p₂).length) (q q' : Fin d),
          t < t' → labelOf (p₁ ++ p₂)[t] = some q → labelOf (p₁ ++ p₂)[t'] = some q' →
          colorAt (p₁ ++ p₂) t = colorAt (p₁ ++ p₂) t' → q < q')) := by
  -- the hypotheses on `d₁`, `d₂`, `s`, `m₁`, `m₂` are not needed; it suffices that the smaller
  -- indices of `p₁` and `p₂` lie in `[8]`
  have _ := hd; have _ := hs; have _ := hm₁; have _ := hm₂
  have hres : restrictWord (p₁ ++ p₂) = m₁ ++ m₂ := by rw [restrictWord_append, hr₁, hr₂]
  refine ⟨?_, ?_⟩
  · cases h : deltaChainWord d χ (p₁ ++ p₂) with
    | none => exact Or.inl rfl
    | some w₀ =>
      right
      rw [deltaChainWord_eq_some_restrictWord d χ _ w₀ h, hres]
  · have hrow : ∀ a ∈ p₁ ++ p₂, (a.1.1 : ℕ) < 8 := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · have := (((mem_HSet p₁).mp hp₁).2.1 a ha).1; omega
      · have := (((mem_HSet p₂).mp hp₂).2.1 a ha).1; omega
    rw [← hres, SurviveAux.survive_main d χ _ hrow, SurviveAux.critL_info_iff]

end FKNonneg
