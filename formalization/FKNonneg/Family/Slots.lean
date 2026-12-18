import FKNonneg.Family.Follow
import FKNonneg.Basic.HSet
import FKNonneg.Family.DeltaChain

/-!
# Slots and their colors

The `i`-slots of a word in `𝓗_{3,8}(r)` (§5.3) and Lemma 5.3: the colors of the slots of `m₁` are
distinct and form `U_1 = π(m₂)⁻¹(R(m₁))`, and the colors of the slots of `m₂` are distinct and form
`U_2 = R(m₂)` (`lem_colors`); the slot just before a letter `[ic]` of `m₁` has color `π(m₂)⁻¹(c)`
(`lem_colors_before`). In Lean, `s` is the paper's `r_1`.

The file ends with a step of the proof of Lemma 5.4 (`follow_diversion`): following a number of
`[8]` through a word in which each of `9, …, N` occurs at most once.
-/

namespace FKNonneg

/-! ### Slots -/

/-- The slots of a word `m ∈ 𝓗_{k,n}(r)` (§5.3), as pairs `(i, t)`: an `i`-slot at position `t`
of `m`, for each low index `i` (0-based `i < k`). For each `i`, these are the positions of the
letters of the block of `i` (the slot just before that letter) and the position just after the block
(the last `i`-slot). -/
def slots {n : ℕ} (k : ℕ) (m : List (Gen n)) : List (Fin n × ℕ) :=
  ((List.finRange n).filter fun i : Fin n => (i : ℕ) < k).flatMap fun i =>
    ((List.range m.length).filter fun t => (m[t]?.map fun a => a.1.1) = some i).map (fun t => (i, t)) ++
      [(i, (m.filter fun a => a.1.1 ≤ i).length)]

/-! #### Auxiliary lemmas for Lemma 5.3 -/

namespace SlotsAux

/-- A number that no letter of `w` involves is fixed by following it through `w`. -/
theorem follow_fix {n : ℕ} (w : List (Gen n)) (y : Fin n)
    (h : ∀ b ∈ w, b.1.1 ≠ y ∧ b.1.2 ≠ y) : follow w y = y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [follow_cons]
    have ha := h a (by simp)
    have : a.perm y = y := by
      rw [Gen.perm]; exact Equiv.swap_apply_of_ne_of_ne ha.1.symm ha.2.symm
    rw [this]
    exact ih fun b hb => h b (by simp [hb])

/-- The number obtained by following `i` from the slot `(i, t)` through the rest of `m`: the high
index `c` of the letter at position `t` if that letter is `[ic]`, and `i` otherwise. -/
def slotColor {n : ℕ} (m : List (Gen n)) (i : Fin n) (t : ℕ) : Fin n :=
  match m[t]? with
  | some a => if a.1.1 = i then a.1.2 else i
  | none => i

/-- In a word whose letters are sorted by their smaller index, the letters after those with
smaller index `≤ i` all have smaller index `> i`. -/
theorem lt_of_mem_drop_filter {n : ℕ} (l : List (Gen n)) (hl : (l.map fun a => a.1.1).Pairwise (· ≤ ·))
    (i : Fin n) : ∀ b ∈ l.drop (l.filter fun a => a.1.1 ≤ i).length, i < b.1.1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.pairwise_cons] at hl
    by_cases ha : a.1.1 ≤ i
    · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons, List.drop_succ_cons]
      exact ih hl.2
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      have hnil : (l.filter fun a => a.1.1 ≤ i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have := hl.1 b.1.1 (List.mem_map_of_mem hb)
        simp only [decide_eq_true_eq]
        intro hb'
        exact ha (le_trans this hb')
      rw [hnil, List.length_nil, List.drop_zero]
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact lt_of_not_ge ha
      · exact lt_of_lt_of_le (lt_of_not_ge ha) (hl.1 b.1.1 (List.mem_map_of_mem hb))

theorem follow_drop_slot {n k : ℕ} (m : List (Gen n)) (hm : IsHWord k m) (st : Fin n × ℕ)
    (hst : st ∈ slots k m) : follow (m.drop st.2) st.1 = slotColor m st.1 st.2 := by
  obtain ⟨hrc, hrow, hcol⟩ := hm
  simp only [slots, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hst
  obtain ⟨i, hik, ⟨t, ⟨htl, hti⟩, rfl⟩ | rfl⟩ := hst
  · -- the slot before the letter at position `t`
    simp only
    have hmt : m[t]? = some m[t] := List.getElem?_eq_getElem htl
    rw [hmt, Option.map_some, Option.some.injEq] at hti
    rw [List.drop_eq_getElem_cons htl, follow_cons, slotColor, hmt]
    simp only [hti, ite_true]
    have hp : (m[t]).perm i = (m[t]).1.2 := by
      rw [Gen.perm, ← hti, Equiv.swap_apply_left]
    rw [hp]
    apply follow_fix
    intro b hb
    have hbm : b ∈ m := List.mem_of_mem_drop hb
    refine ⟨?_, ?_⟩
    · have h1 := (hrc b hbm).1
      have h2 := (hrc _ (List.getElem_mem htl)).2
      intro h; rw [h] at h1; omega
    · have hsplit : m = m.take t ++ m[t] :: m.drop (t + 1) := by
        rw [← List.drop_eq_getElem_cons htl, List.take_append_drop]
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hcol
      intro h
      exact hcol.2.1.1 (h ▸ List.mem_map_of_mem hb)
  · -- the last `i`-slot, at the end of the block of `i`
    simp only
    have hgt := lt_of_mem_drop_filter m (by simpa using hrow) i
    rw [follow_fix]
    · unfold slotColor
      split
      · rename_i a ha
        have hamem : a ∈ m.drop (m.filter fun a => a.1.1 ≤ i).length := by
          have : (m.drop (m.filter fun a => a.1.1 ≤ i).length)[0]? = some a := by
            rw [List.getElem?_drop, Nat.add_zero]; exact ha
          exact List.mem_of_getElem? this
        have := hgt a hamem
        simp [ne_of_gt this]
      · rfl
    · intro b hb
      have hbm : b ∈ m := List.mem_of_mem_drop hb
      refine ⟨ne_of_gt (hgt b hb), ?_⟩
      have h1 := (hrc b hbm).2
      intro h; rw [h] at h1; omega

/-- Positions filtered through `l[t]?` versus filtering the letters themselves. -/
theorem map_filter_range_getElem? {α β : Type*} (l : List α) (P : Option α → Bool)
    (F : Option α → β) :
    ((List.range l.length).filter fun t => P l[t]?).map (fun t => F l[t]?) =
      (l.filter fun a => P (some a)).map fun a => F (some a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have h1 : ((fun t => P (a :: l)[t]?) ∘ Nat.succ) = fun t => P l[t]? := by
      funext t; simp
    rw [h1]
    by_cases hP : P (some a) = true
    · simp only [List.getElem?_cons_zero, hP, ite_true, List.map_cons, List.filter_cons]
      rw [List.map_map, ← ih]
      congr 1
    · simp only [List.getElem?_cons_zero, hP, List.filter_cons]
      simp only [Bool.false_eq_true, ite_false]
      rw [List.map_map, ← ih]
      simp [Function.comp_def]

/-- The numbers obtained by following each slot of `m` through the rest of `m`, listed by low
index `i`: the high indices of the block of `i`, then `i`. -/
def colsList {n : ℕ} (k : ℕ) (m : List (Gen n)) : List (Fin n) :=
  ((List.finRange n).filter fun i : Fin n => (i : ℕ) < k).flatMap fun i =>
    (m.filter fun a => a.1.1 = i).map (fun a => a.1.2) ++ [i]

theorem slots_colors_eq {n k : ℕ} (m : List (Gen n)) (hm : IsHWord k m) :
    (slots k m).map (fun st => follow (m.drop st.2) st.1) = colsList k m := by
  rw [List.map_congr_left (fun st hst => follow_drop_slot m hm st hst)]
  unfold slots colsList
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  rw [List.map_append, List.map_map, List.map_singleton]
  congr 1
  · have := map_filter_range_getElem? m (fun o => decide ((o.map fun a => a.1.1) = some i))
      (fun o => match o with
        | some a => if a.1.1 = i then a.1.2 else i
        | none => i)
    simp only [Function.comp_def]
    convert this using 1
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      apply List.map_congr_left
      intro a ha
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      simp [ha.2]
  · obtain ⟨hrc, hrow, hcol⟩ := hm
    have hgt := lt_of_mem_drop_filter m (by simpa using hrow) i
    simp only [List.singleton_inj]
    unfold slotColor
    split
    · rename_i a ha
      have hamem : a ∈ m.drop (m.filter fun a => a.1.1 ≤ i).length := by
        have : (m.drop (m.filter fun a => a.1.1 ≤ i).length)[0]? = some a := by
          rw [List.getElem?_drop, Nat.add_zero]; exact ha
        exact List.mem_of_getElem? this
      have := hgt a hamem
      simp [ne_of_gt this]
    · rfl

theorem colsList_nodup {n k : ℕ} {m : List (Gen n)} (hm : IsHWord k m) : (colsList k m).Nodup := by
  obtain ⟨hrc, -, hcol⟩ := hm
  unfold colsList
  rw [List.nodup_flatMap]
  constructor
  · intro i hi
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    rw [List.nodup_append]
    refine ⟨hcol.sublist ((List.filter_sublist).map _), List.nodup_singleton i, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have := (hrc a (List.mem_of_mem_filter ha)).2
    intro h; subst hy; rw [h] at this; omega
  · refine List.Pairwise.imp_of_mem ?_ ((List.nodup_finRange n).filter _)
    intro i j hi hj hij
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi hj
    intro x hxi hxj
    simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_singleton] at hxi hxj
    rcases hxi with ⟨a, ⟨ha, hai⟩, rfl⟩ | rfl
    · rcases hxj with ⟨b, ⟨hb, hbj⟩, hab⟩ | rfl
      · have := List.inj_on_of_nodup_map hcol hb ha hab
        subst this
        exact hij (hai.symm.trans hbj)
      · have := (hrc a ha).2; omega
    · rcases hxj with ⟨b, ⟨hb, hbj⟩, hab⟩ | rfl
      · have := (hrc b hb).2; rw [hab] at this; omega
      · exact hij rfl

theorem mem_colsList {n k : ℕ} {m : List (Gen n)} (hm : IsHWord k m) (x : Fin n) :
    x ∈ colsList k m ↔ (x : ℕ) < k ∨ x ∈ m.map fun a => a.1.2 := by
  obtain ⟨hrc, -, -⟩ := hm
  simp only [colsList, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨i, hi, ⟨a, ⟨ha, -⟩, rfl⟩ | rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
    · exact Or.inl hi
  · rintro (hx | ⟨a, ha, rfl⟩)
    · exact ⟨x, hx, Or.inr rfl⟩
    · exact ⟨a.1.1, (hrc a ha).1, Or.inl ⟨a, ⟨ha, rfl⟩, rfl⟩⟩

theorem colsList_toFinset {m : List (Gen 8)} (hm : IsHWord 3 m) :
    (colsList 3 m).toFinset = Rset m := by
  ext x
  rw [List.mem_toFinset, mem_colsList hm, Rset, Finset.mem_union, List.mem_toFinset]
  apply or_congr_left
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  omega

theorem slots_colors_append {n k : ℕ} (m m' : List (Gen n)) (hm : IsHWord k m) :
    (slots k m).map (fun st => follow (m.drop st.2 ++ m') st.1) = (colsList k m).map (follow m') := by
  simp_rw [follow_append]
  rw [← slots_colors_eq m hm, List.map_map]
  rfl

theorem mem_slots_before {n k : ℕ} (m : List (Gen n)) (hm : IsHWord k m) (p : ℕ)
    (hp : p < m.length) : ((m[p]).1.1, p) ∈ slots k m := by
  simp only [slots, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
  refine ⟨(m[p]).1.1, (hm.1 _ (List.getElem_mem hp)).1, Or.inl ⟨p, ⟨hp, ?_⟩, rfl⟩⟩
  rw [List.getElem?_eq_getElem hp, Option.map_some]

end SlotsAux

/-- Lemma 5.3: the colors of the slots of `m₁` (follow `i` from an `i`-slot through the rest of
`m₁m₂`) are distinct and form `U₁`, and the colors of the slots of `m₂` are distinct and form
`U₂`. -/
theorem lem_colors (s : ℕ) (m₁ m₂ : List (Gen 8)) (h₁ : m₁ ∈ HSet 8 3 s)
    (h₂ : m₂ ∈ HSet 8 3 (8 - s)) :
    ((slots 3 m₁).map fun st => follow (m₁.drop st.2 ++ m₂) st.1).Nodup ∧
      ((slots 3 m₁).map fun st => follow (m₁.drop st.2 ++ m₂) st.1).toFinset = U₁ m₁ m₂ ∧
      ((slots 3 m₂).map fun st => follow (m₂.drop st.2) st.1).Nodup ∧
      ((slots 3 m₂).map fun st => follow (m₂.drop st.2) st.1).toFinset = U₂ m₂ := by
  have hm₁ := ((mem_HSet m₁).mp h₁).2
  have hm₂ := ((mem_HSet m₂).mp h₂).2
  rw [SlotsAux.slots_colors_append m₁ m₂ hm₁, SlotsAux.slots_colors_eq m₂ hm₂]
  refine ⟨(SlotsAux.colsList_nodup hm₁).map (follow_injective m₂), ?_, SlotsAux.colsList_nodup hm₂,
    SlotsAux.colsList_toFinset hm₂⟩
  ext x
  rw [U₁, Finset.mem_image, List.mem_toFinset, List.mem_map]
  simp only [← SlotsAux.colsList_toFinset hm₁, List.mem_toFinset, follow_eq]

/-- Lemma 5.3 for the `i`-slot of `m₁` just before a letter `[ic]` at position `p`: its color is
`π(m₂)⁻¹(c)`. -/
theorem lem_colors_before (s : ℕ) (m₁ m₂ : List (Gen 8)) (h₁ : m₁ ∈ HSet 8 3 s)
    (h₂ : m₂ ∈ HSet 8 3 (8 - s)) (p : ℕ) (hp : p < m₁.length) :
    follow (m₁.drop p ++ m₂) (m₁[p]).1.1 = (wordPerm m₂)⁻¹ (m₁[p]).1.2 := by
  have _ := h₂
  have hm₁ := ((mem_HSet m₁).mp h₁).2
  rw [follow_append, follow_eq]
  congr 1
  have := SlotsAux.follow_drop_slot m₁ hm₁ _ (SlotsAux.mem_slots_before m₁ hm₁ p hp)
  simp only at this
  rw [this, SlotsAux.slotColor, List.getElem?_eq_getElem hp]
  simp

/-! ### A step of the proof of Lemma 5.4 -/

/-- Let `S` be a word in which each of `9, …, N` (0-based indices `≥ 8`) occurs at most once, and
let `y ∈ [8]`. Following `y` through `S` either ends at one of `9, …, N` or gives the same number as
following `y` through the word obtained from `S` by deleting the letters that involve `9, …, N`. -/
theorem follow_diversion {d : ℕ} (S : List (Gen (8 + d)))
    (hS : ∀ q : Fin (8 + d), 8 ≤ (q : ℕ) → (S.filter fun a => a.1.1 = q ∨ a.1.2 = q).length ≤ 1)
    (y : Fin (8 + d)) (hy : (y : ℕ) < 8) :
    8 ≤ (follow S y : ℕ) ∨ (follow S y : ℕ) = follow (restrictWord S) ⟨y, hy⟩ := by
  induction S generalizing y with
  | nil => right; rfl
  | cons a S ih =>
    have hS' : ∀ q : Fin (8 + d), 8 ≤ (q : ℕ) →
        (S.filter fun a => a.1.1 = q ∨ a.1.2 = q).length ≤ 1 := by
      intro q hq
      refine le_trans ?_ (hS q hq)
      exact ((List.sublist_cons_self a S).filter _).length_le
    rw [follow_cons]
    by_cases ha : (a.1.2 : ℕ) < 8
    · -- a letter of `E_8`: it acts in the same way on `y` before and after the deletion
      have hr : restrictWord (a :: S) =
          ⟨(⟨a.1.1, lt_trans (Fin.lt_def.mp a.2) ha⟩, ⟨a.1.2, ha⟩), Fin.lt_def.mpr (Fin.lt_def.mp a.2)⟩ ::
            restrictWord S := by
        simp only [restrictWord, List.filterMap_cons, ha, dite_true]
      have hlt : ((a.perm y : Fin (8 + d)) : ℕ) < 8 := by
        rw [Gen.perm, Equiv.swap_apply_def]
        split_ifs
        · exact ha
        · exact lt_trans (Fin.lt_def.mp a.2) ha
        · exact hy
      rw [hr, follow_cons]
      have heq : (Gen.perm ⟨(⟨a.1.1, lt_trans (Fin.lt_def.mp a.2) ha⟩, ⟨a.1.2, ha⟩),
          Fin.lt_def.mpr (Fin.lt_def.mp a.2)⟩ : Equiv.Perm (Fin 8)) ⟨y, hy⟩ = ⟨a.perm y, hlt⟩ := by
        rw [Fin.ext_iff]
        simp only [Gen.perm, Equiv.swap_apply_def, Fin.ext_iff]
        split_ifs <;> simp_all
      rw [heq]
      exact ih hS' _ hlt
    · -- a letter `[iℓ]` with `ℓ ∈ {9, …, N}` (0-based `≥ 8`)
      have hr : restrictWord (a :: S) = restrictWord S := by
        simp only [restrictWord, List.filterMap_cons, ha, dite_false]
      rw [hr]
      by_cases hya : y = a.1.1
      · left
        have hp : a.perm y = a.1.2 := by rw [Gen.perm, hya, Equiv.swap_apply_left]
        rw [hp, SlotsAux.follow_fix]
        · omega
        · intro b hb
          have h1 := hS a.1.2 (by omega)
          rw [List.filter_cons_of_pos (by simp), List.length_cons] at h1
          have h2 : (S.filter fun a' => a'.1.1 = a.1.2 ∨ a'.1.2 = a.1.2) = [] :=
            List.eq_nil_of_length_eq_zero (by omega)
          rw [List.filter_eq_nil_iff] at h2
          have := h2 b hb
          simp only [decide_eq_true_eq, not_or] at this
          exact this
      · have hp : a.perm y = y := by
          rw [Gen.perm]
          refine Equiv.swap_apply_of_ne_of_ne hya ?_
          intro h; rw [h] at hy; exact ha hy
        rw [hp]
        exact ih hS' y hy

end FKNonneg
