import FKNonneg.Family.DeltaChain
import FKNonneg.Basic.HSet

/-!
# Lifts as insertions into slots

A lift of a word `m ∈ 𝓗_{3,8}(r)` is obtained by inserting letters `[iℓ]` with labels `9 ≤ ℓ ≤ N`
into the `i`-slots of `m` (§5.3). This file describes lifts by the labels inserted into each slot:
`liftWord m A` inserts, for each `x ∈ R(m)`, the letters with the labels of the list `A x` into the
slot named `x`, and every lift of `m` is `liftWord m A` for exactly one such `A`
(`lift_exists_unique`).

The slots of `m` are named by the elements of `R(m)`: the `i`-slot just before a letter `[ic]` is
named `c`, and the last `i`-slot is named `i`. A label `t : Fin d` (often named `q` in Lean) is the
paper's label `ℓ = 9 + t`.
-/

namespace FKNonneg

/-! ### Inserted letters and `liftWord` -/

/-- A letter of `E_8` as a letter of `E_{8+d}`. -/
def Gen.castAdd8 {d : ℕ} (a : Gen 8) : Gen (8 + d) :=
  ⟨(Fin.castAdd d a.1.1, Fin.castAdd d a.1.2), Fin.lt_def.mpr (Fin.lt_def.mp a.2)⟩

/-- The inserted letter `[i, 9+q]` with label `9 + q` (0-based `(i, 8+q)`). -/
def labelLetter {d : ℕ} (i : Fin 8) (q : Fin d) : Gen (8 + d) :=
  ⟨(Fin.castAdd d i, Fin.natAdd 8 q), by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega⟩

/-- The lift of `m ∈ 𝓗_{3,8}(r)` that inserts, for each `x ∈ R(m)`, the letters with the labels
in `A x`, from left to right, into the slot named `x`: the slot just before the letter of `m` with
high index `x`, or the last `x`-slot if `x` is a low index. -/
def liftWord {d : ℕ} (m : List (Gen 8)) (A : Fin 8 → List (Fin d)) : List (Gen (8 + d)) :=
  ((List.finRange 8).filter fun i : Fin 8 => (i : ℕ) < 3).flatMap fun i =>
    ((m.filter fun a => a.1.1 = i).flatMap fun a => (A a.1.2).map (labelLetter i) ++ [Gen.castAdd8 a]) ++
      (A i).map (labelLetter i)

/-! ### Auxiliary lemmas

The structure of `liftWord`: it is the concatenation of the lifts `LiftsAux.rowLift` of the blocks
of the low indices `1, 2, 3`; deleting the inserted letters gives back `m`; its labels are a
permutation of `(List.ofFn A).flatten`; and the part of a lift with low index `i` determines, and is
determined by, the lists of labels in the `i`-slots. -/

namespace LiftsAux

/-! ### Generic list lemmas -/

/-- A list sorted by a key with values in `{0, 1, 2}` is its key-`0` part, then its key-`1` part,
then its key-`2` part. -/
theorem eq_filter3 {α : Type*} (f : α → ℕ) :
    ∀ (l : List α), (l.map f).Pairwise (· ≤ ·) → (∀ a ∈ l, f a < 3) →
      l = l.filter (fun a => f a = 0) ++ l.filter (fun a => f a = 1) ++
        l.filter (fun a => f a = 2)
  | [], _, _ => rfl
  | a :: l, hs, hb => by
    rw [List.map_cons, List.pairwise_cons] at hs
    have hge : ∀ b ∈ l, f a ≤ f b := fun b hb => hs.1 (f b) (List.mem_map_of_mem hb)
    have ih := eq_filter3 f l hs.2 (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
    have ha := hb a (by simp)
    have h0 : f a ≠ 0 → l.filter (fun b => f b = 0) = [] := by
      intro hne
      rw [List.filter_eq_nil_iff]
      intro b hb'
      have := hge b hb'
      simp; omega
    have h1 : f a = 2 → l.filter (fun b => f b = 1) = [] := by
      intro he
      rw [List.filter_eq_nil_iff]
      intro b hb'
      have := hge b hb'
      simp; omega
    conv_lhs => rw [ih]
    rcases (by omega : f a = 0 ∨ f a = 1 ∨ f a = 2) with h | h | h
    · simp [h]
    · simp [h, h0 (by omega)]
    · simp [h, h0 (by omega), h1 h]

/-- Dropping the elements on which `f` is empty does not change `flatMap f`. -/
theorem flatMap_filter_of_nil {α β : Type*} (p : α → Bool) (f : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, p x = false → f x = []) → l.flatMap f = (l.filter p).flatMap f
  | [], _ => rfl
  | a :: l, h => by
    have ih := flatMap_filter_of_nil p f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hpa : p a
    · simp [hpa, h a (by simp) hpa, ih]
    · simp [hpa, ih]

/-! ### Letters of `E_8`, inserted letters and restriction -/

variable {d : ℕ}

theorem Gen.ext' {n : ℕ} {a b : Gen n} (h1 : (a.1.1 : ℕ) = b.1.1) (h2 : (a.1.2 : ℕ) = b.1.2) :
    a = b :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

@[simp] theorem castAdd8_row (a : Gen 8) : ((Gen.castAdd8 (d := d) a).1.1 : ℕ) = a.1.1 := rfl
@[simp] theorem castAdd8_col (a : Gen 8) : ((Gen.castAdd8 (d := d) a).1.2 : ℕ) = a.1.2 := rfl
@[simp] theorem labelLetter_row (i : Fin 8) (q : Fin d) : ((labelLetter i q).1.1 : ℕ) = i := rfl
@[simp] theorem labelLetter_col (i : Fin 8) (q : Fin d) :
    ((labelLetter i q).1.2 : ℕ) = 8 + q := rfl

theorem castAdd8_injective : Function.Injective (Gen.castAdd8 (d := d)) := by
  intro a b h
  exact Gen.ext' (by simpa using congrArg (fun x : Gen (8 + d) => (x.1.1 : ℕ)) h)
    (by simpa using congrArg (fun x : Gen (8 + d) => (x.1.2 : ℕ)) h)

theorem labelLetter_injective (i : Fin 8) : Function.Injective (labelLetter (d := d) i) := by
  intro q q' h
  have := congrArg (fun x : Gen (8 + d) => (x.1.2 : ℕ)) h
  simp only [labelLetter_col] at this
  exact Fin.ext (by omega)

/-- A letter of `E_{8+d}` that does not involve `9, …, N`, as a letter of `E_8`. -/
def res1 (a : Gen (8 + d)) (h : (a.1.2 : ℕ) < 8) : Gen 8 :=
  ⟨(⟨a.1.1, lt_trans (Fin.lt_def.mp a.2) h⟩, ⟨a.1.2, h⟩), Fin.lt_def.mpr (Fin.lt_def.mp a.2)⟩

@[simp] theorem res1_row (a : Gen (8 + d)) (h : (a.1.2 : ℕ) < 8) : ((res1 a h).1.1 : ℕ) = a.1.1 :=
  rfl
@[simp] theorem res1_col (a : Gen (8 + d)) (h : (a.1.2 : ℕ) < 8) : ((res1 a h).1.2 : ℕ) = a.1.2 :=
  rfl

theorem castAdd8_res1 (a : Gen (8 + d)) (h : (a.1.2 : ℕ) < 8) : Gen.castAdd8 (res1 a h) = a :=
  Gen.ext' rfl rfl

theorem restrictWord_cons_of_lt {a : Gen (8 + d)} (h : (a.1.2 : ℕ) < 8)
    (w : List (Gen (8 + d))) : restrictWord (a :: w) = res1 a h :: restrictWord w := by
  simp [restrictWord, h, res1]

theorem restrictWord_cons_of_ge {a : Gen (8 + d)} (h : 8 ≤ (a.1.2 : ℕ))
    (w : List (Gen (8 + d))) : restrictWord (a :: w) = restrictWord w := by
  simp [restrictWord, show ¬ (a.1.2 : ℕ) < 8 by omega]

@[simp] theorem restrictWord_castAdd8_cons (a : Gen 8) (w : List (Gen (8 + d))) :
    restrictWord (Gen.castAdd8 a :: w) = a :: restrictWord w := by
  rw [restrictWord_cons_of_lt (by simp)]
  congr 1

@[simp] theorem restrictWord_labelLetter_cons (i : Fin 8) (q : Fin d) (w : List (Gen (8 + d))) :
    restrictWord (labelLetter i q :: w) = restrictWord w :=
  restrictWord_cons_of_ge (by simp) w

@[simp] theorem restrictWord_map_labelLetter (i : Fin 8) (l : List (Fin d)) :
    restrictWord (l.map (labelLetter i)) = [] := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [ih]

theorem restrictWord_eq_nil_iff (w : List (Gen (8 + d))) :
    restrictWord w = [] ↔ ∀ a ∈ w, 8 ≤ (a.1.2 : ℕ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h : (a.1.2 : ℕ) < 8
    · rw [restrictWord_cons_of_lt h]
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨a, by simp, by omega⟩
    · rw [restrictWord_cons_of_ge (by omega), ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h' => ⟨by omega, h'⟩, fun h' => h'.2⟩

theorem restrictWord_eq_cons {a : Gen 8} {b : List (Gen 8)} :
    ∀ (w : List (Gen (8 + d))), restrictWord w = a :: b →
      ∃ s w', w = s ++ Gen.castAdd8 a :: w' ∧ restrictWord s = [] ∧ restrictWord w' = b
  | [], h => by simp at h
  | c :: w, h => by
    by_cases hc : (c.1.2 : ℕ) < 8
    · rw [restrictWord_cons_of_lt hc] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨[], w, by simp [castAdd8_res1], rfl, rfl⟩
    · rw [restrictWord_cons_of_ge (by omega)] at h
      obtain ⟨s, w', rfl, hs, hw'⟩ := restrictWord_eq_cons w h
      exact ⟨c :: s, w', rfl, by rw [restrictWord_cons_of_ge (by omega), hs], hw'⟩

theorem mem_restrictWord {w : List (Gen (8 + d))} {a : Gen (8 + d)} (ha : a ∈ w)
    (h : (a.1.2 : ℕ) < 8) : res1 a h ∈ restrictWord w := by
  induction w with
  | nil => simp at ha
  | cons c w ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [restrictWord_cons_of_lt h]; simp
    · by_cases hc : (c.1.2 : ℕ) < 8
      · rw [restrictWord_cons_of_lt hc]; exact List.mem_cons_of_mem _ (ih ha)
      · rw [restrictWord_cons_of_ge (by omega)]; exact ih ha

/-- Restriction commutes with selecting the letters whose smaller index is `i`. -/
theorem restrictWord_filter_row (i : Fin 8) (w : List (Gen (8 + d))) :
    restrictWord (w.filter fun a => (a.1.1 : ℕ) = i) =
      (restrictWord w).filter fun a => a.1.1 = i := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases hc : (c.1.2 : ℕ) < 8
    · rw [restrictWord_cons_of_lt hc, List.filter_cons, List.filter_cons]
      by_cases hr : (c.1.1 : ℕ) = i
      · have : res1 c hc |>.1.1 = i := Fin.ext (by simpa using hr)
        simp only [hr, decide_true, ite_true, this, restrictWord_cons_of_lt hc, ih]
      · have : ¬ (res1 c hc |>.1.1 = i) := fun h' => hr (by simpa using congrArg Fin.val h')
        simp only [hr, decide_false, Bool.false_eq_true, ite_false, this, ih]
    · rw [restrictWord_cons_of_ge (by omega), List.filter_cons]
      split_ifs
      · rw [restrictWord_cons_of_ge (by omega), ih]
      · exact ih

/-! ### Labels -/

/-- The label `9 + q` of a letter `[i, 9+q]`, returned as `q`; `none` for a letter of `E_8`. -/
def lab? (a : Gen (8 + d)) : Option (Fin d) :=
  if h : 8 ≤ (a.1.2 : ℕ) then some ⟨a.1.2 - 8, by have := a.1.2.isLt; omega⟩ else none

/-- The labels of a word, left to right. -/
def labelsOf (w : List (Gen (8 + d))) : List (Fin d) := w.filterMap lab?

@[simp] theorem lab?_labelLetter (i : Fin 8) (q : Fin d) : lab? (labelLetter i q) = some q := by
  simp only [lab?, labelLetter_col, Nat.le_add_right, ↓reduceDIte, Option.some.injEq]
  exact Fin.ext (by simp)

@[simp] theorem lab?_castAdd8 (a : Gen 8) : lab? (Gen.castAdd8 (d := d) a) = none := by
  simp [lab?]

@[simp] theorem labelsOf_nil : labelsOf ([] : List (Gen (8 + d))) = [] := rfl

@[simp] theorem labelsOf_append (w w' : List (Gen (8 + d))) :
    labelsOf (w ++ w') = labelsOf w ++ labelsOf w' := by
  simp [labelsOf, List.filterMap_append]

@[simp] theorem labelsOf_castAdd8_cons (a : Gen 8) (w : List (Gen (8 + d))) :
    labelsOf (Gen.castAdd8 a :: w) = labelsOf w := by
  simp [labelsOf]

@[simp] theorem labelsOf_labelLetter_cons (i : Fin 8) (q : Fin d) (w : List (Gen (8 + d))) :
    labelsOf (labelLetter i q :: w) = q :: labelsOf w := by
  simp [labelsOf]

@[simp] theorem labelsOf_map_labelLetter (i : Fin 8) (l : List (Fin d)) :
    labelsOf (l.map (labelLetter i)) = l := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [ih]

/-- Every letter is either a letter of `E_8` or an inserted letter with a label. -/
theorem length_eq_restrict_add_labels (w : List (Gen (8 + d))) :
    w.length = (restrictWord w).length + (labelsOf w).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : (a.1.2 : ℕ) < 8
    · rw [restrictWord_cons_of_lt h]
      have : labelsOf (a :: w) = labelsOf w := by
        simp [labelsOf, lab?, show ¬ 8 ≤ (a.1.2 : ℕ) by omega]
      simp [this, ih]; omega
    · rw [restrictWord_cons_of_ge (by omega)]
      have : labelsOf (a :: w) = ⟨a.1.2 - 8, by have := a.1.2.isLt; omega⟩ :: labelsOf w := by
        simp [labelsOf, lab?, show 8 ≤ (a.1.2 : ℕ) by omega]
      simp [this, ih]; omega

/-- The larger indices of the letters of a word are distinct if those of its restriction are
distinct and its labels are distinct. -/
theorem nodup_cols (w : List (Gen (8 + d)))
    (hr : ((restrictWord w).map fun a => a.1.2).Nodup) (hl : (labelsOf w).Nodup) :
    (w.map fun a => a.1.2).Nodup := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.nodup_cons]
    by_cases h : (a.1.2 : ℕ) < 8
    · rw [restrictWord_cons_of_lt h, List.map_cons, List.nodup_cons] at hr
      have hl' : labelsOf (a :: w) = labelsOf w := by
        simp [labelsOf, lab?, show ¬ 8 ≤ (a.1.2 : ℕ) by omega]
      rw [hl'] at hl
      refine ⟨?_, ih hr.2 hl⟩
      intro hmem
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
      have hb8 : (b.1.2 : ℕ) < 8 := by rw [hba]; exact h
      apply hr.1
      refine List.mem_map.mpr ⟨res1 b hb8, mem_restrictWord hb hb8, Fin.ext ?_⟩
      simp [hba]
    · rw [restrictWord_cons_of_ge (by omega)] at hr
      have hl' : labelsOf (a :: w) = ⟨a.1.2 - 8, by have := a.1.2.isLt; omega⟩ :: labelsOf w := by
        simp [labelsOf, lab?, show 8 ≤ (a.1.2 : ℕ) by omega]
      rw [hl', List.nodup_cons] at hl
      refine ⟨?_, ih hr hl.2⟩
      intro hmem
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
      apply hl.1
      have hb8 : 8 ≤ (b.1.2 : ℕ) := by rw [hba]; omega
      refine List.mem_filterMap.mpr ⟨b, hb, ?_⟩
      simp only [lab?, hb8, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by simp [hba])

/-- A word of inserted letters `[i, 9+q]` with a fixed low index `i` is determined by its list of
labels. -/
theorem eq_map_labelLetter (i : Fin 8) :
    ∀ (s : List (Gen (8 + d))), (∀ a ∈ s, (a.1.1 : ℕ) = i) → (∀ a ∈ s, 8 ≤ (a.1.2 : ℕ)) →
      s = (labelsOf s).map (labelLetter i)
  | [], _, _ => rfl
  | a :: s, hr, hc => by
    have ih := eq_map_labelLetter i s (fun b hb => hr b (List.mem_cons_of_mem _ hb))
      (fun b hb => hc b (List.mem_cons_of_mem _ hb))
    have h8 := hc a (by simp)
    have hl' : labelsOf (a :: s) = ⟨a.1.2 - 8, by have := a.1.2.isLt; omega⟩ :: labelsOf s := by
      simp [labelsOf, lab?, h8]
    rw [hl', List.map_cons, ← ih]
    congr 1
    exact Gen.ext' (by simp [hr a (by simp)]) (by simp; omega)

/-! ### Lifts of a block -/

/-- A list whose elements fail `p`, then one element satisfying `p`: such a decomposition is
unique. -/
theorem append_cons_inj_of_pred {α : Type*} (p : α → Prop) {a₁ a₂ : α} {z₁ z₂ : List α}
    (ha₁ : p a₁) (ha₂ : p a₂) :
    ∀ (x₁ x₂ : List α), (∀ x ∈ x₁, ¬ p x) → (∀ x ∈ x₂, ¬ p x) →
      x₁ ++ a₁ :: z₁ = x₂ ++ a₂ :: z₂ → x₁ = x₂ ∧ a₁ = a₂ ∧ z₁ = z₂
  | [], [], _, _, h => by simpa using h
  | [], b :: x₂, _, h₂, h => by
    obtain ⟨rfl, -⟩ := List.cons.inj h
    exact absurd ha₁ (h₂ _ (by simp))
  | c :: x₁, [], h₁, _, h => by
    obtain ⟨rfl, -⟩ := List.cons.inj h
    exact absurd ha₂ (h₁ _ (by simp))
  | c :: x₁, b :: x₂, h₁, h₂, h => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    obtain ⟨e1, e2, e3⟩ := append_cons_inj_of_pred p ha₁ ha₂ x₁ x₂
      (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) h'
    exact ⟨by rw [e1], e2, e3⟩

/-- The part of `liftWord` with low index `i`, for the block `b` of `i` in `m`. -/
def rowLift (i : Fin 8) (b : List (Gen 8)) (A : Fin 8 → List (Fin d)) : List (Gen (8 + d)) :=
  (b.flatMap fun a => (A a.1.2).map (labelLetter i) ++ [Gen.castAdd8 a]) ++
    (A i).map (labelLetter i)

theorem rows3_eq : ((List.finRange 8).filter fun i : Fin 8 => (i : ℕ) < 3) = [0, 1, 2] := rfl

theorem liftWord_eq (m : List (Gen 8)) (A : Fin 8 → List (Fin d)) :
    liftWord m A = rowLift 0 (m.filter fun a => a.1.1 = 0) A ++
      (rowLift 1 (m.filter fun a => a.1.1 = 1) A ++ rowLift 2 (m.filter fun a => a.1.1 = 2) A) := by
  rw [liftWord, rows3_eq]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

@[simp] theorem rowLift_nil (i : Fin 8) (A : Fin 8 → List (Fin d)) :
    rowLift i [] A = (A i).map (labelLetter i) := by
  simp [rowLift]

theorem rowLift_cons (i : Fin 8) (a : Gen 8) (b : List (Gen 8)) (A : Fin 8 → List (Fin d)) :
    rowLift i (a :: b) A = (A a.1.2).map (labelLetter i) ++ Gen.castAdd8 a :: rowLift i b A := by
  simp [rowLift]

theorem restrictWord_rowLift (i : Fin 8) (b : List (Gen 8)) (A : Fin 8 → List (Fin d)) :
    restrictWord (rowLift i b A) = b := by
  induction b with
  | nil => simp
  | cons a b ih => simp [rowLift_cons, restrictWord_append, ih]

theorem labelsOf_rowLift (i : Fin 8) (b : List (Gen 8)) (A : Fin 8 → List (Fin d)) :
    labelsOf (rowLift i b A) = (b.flatMap fun a => A a.1.2) ++ A i := by
  induction b with
  | nil => simp
  | cons a b ih => simp [rowLift_cons, ih]

theorem mem_rowLift {i : Fin 8} {b : List (Gen 8)} {A : Fin 8 → List (Fin d)} {x : Gen (8 + d)}
    (hx : x ∈ rowLift i b A) : (∃ q, x = labelLetter i q) ∨ ∃ a ∈ b, x = Gen.castAdd8 a := by
  simp only [rowLift, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨a, ha, ⟨q, -, rfl⟩ | rfl⟩ | ⟨q, -, rfl⟩
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr ⟨a, ha, rfl⟩
  · exact Or.inl ⟨q, rfl⟩

theorem row_of_mem_rowLift {i : Fin 8} {b : List (Gen 8)} (hb : ∀ a ∈ b, a.1.1 = i)
    {A : Fin 8 → List (Fin d)} {x : Gen (8 + d)} (hx : x ∈ rowLift i b A) :
    (x.1.1 : ℕ) = i := by
  rcases mem_rowLift hx with ⟨q, rfl⟩ | ⟨a, ha, rfl⟩
  · simp
  · simp [hb a ha]

theorem rowLift_congr (i : Fin 8) (b : List (Gen 8)) {A A' : Fin 8 → List (Fin d)}
    (h : ∀ x, (x = i ∨ x ∈ b.map fun a => a.1.2) → A x = A' x) :
    rowLift i b A = rowLift i b A' := by
  induction b with
  | nil => simp [h i (Or.inl rfl)]
  | cons a b ih =>
    rw [rowLift_cons, rowLift_cons, h a.1.2 (Or.inr (by simp)), ih]
    intro x hx
    rcases hx with hx | hx
    · exact h x (Or.inl hx)
    · exact h x (Or.inr (List.mem_cons_of_mem _ hx))

theorem rowLift_inj (i : Fin 8) (b : List (Gen 8)) {A A' : Fin 8 → List (Fin d)}
    (h : rowLift i b A = rowLift i b A') : A i = A' i ∧ ∀ a ∈ b, A a.1.2 = A' a.1.2 := by
  induction b with
  | nil =>
    rw [rowLift_nil, rowLift_nil] at h
    exact ⟨List.map_injective_iff.mpr (labelLetter_injective i) h, by simp⟩
  | cons a b ih =>
    rw [rowLift_cons, rowLift_cons] at h
    have hlab : ∀ (l : List (Fin d)), ∀ x ∈ l.map (labelLetter i), ¬ (x.1.2 : ℕ) < 8 := by
      intro l x hx
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      simp
    obtain ⟨e1, -, e3⟩ := append_cons_inj_of_pred (fun x : Gen (8 + d) => (x.1.2 : ℕ) < 8)
      (by simp) (by simp) _ _ (hlab _) (hlab _) h
    obtain ⟨h1, h2⟩ := ih e3
    refine ⟨h1, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.map_injective_iff.mpr (labelLetter_injective i) e1
    · exact h2 c hc

/-! ### Slot names -/

/-- The names of the slots of `m`, by low index `i`: the high indices of the block of `i`, then
`i`. -/
def slotList (m : List (Gen 8)) : List (Fin 8) :=
  ((m.filter fun a => a.1.1 = 0).map (fun a => a.1.2) ++ [0]) ++
    (((m.filter fun a => a.1.1 = 1).map (fun a => a.1.2) ++ [1]) ++
      ((m.filter fun a => a.1.1 = 2).map (fun a => a.1.2) ++ [2]))

theorem labelsOf_liftWord (m : List (Gen 8)) (A : Fin 8 → List (Fin d)) :
    labelsOf (liftWord m A) = (slotList m).flatMap A := by
  simp [liftWord_eq, labelsOf_rowLift, slotList, List.flatMap_append, List.flatMap_map]

theorem filter_row_val (m : List (Gen 8)) (r : Fin 8) :
    (m.filter fun a => a.1.1 = r) = m.filter fun a => (a.1.1 : ℕ) = (r : ℕ) := by
  apply List.filter_congr
  intro a _
  simp [Fin.ext_iff]

/-- A word whose smaller indices weakly increase and lie in `{1, 2, 3}` is the concatenation of
its blocks of `1`, `2` and `3`. -/
theorem eq_rows {n : ℕ} (w : List (Gen n)) (hs : (w.map fun a => a.1.1).Pairwise (· ≤ ·))
    (hb : ∀ a ∈ w, (a.1.1 : ℕ) < 3) :
    w = (w.filter fun a => (a.1.1 : ℕ) = 0) ++ ((w.filter fun a => (a.1.1 : ℕ) = 1) ++
      (w.filter fun a => (a.1.1 : ℕ) = 2)) := by
  rw [← List.append_assoc]
  apply eq_filter3 (fun a : Gen n => (a.1.1 : ℕ)) w _ hb
  rw [List.pairwise_map] at hs ⊢
  exact hs.imp fun h => h

theorem eq_rows8 (m : List (Gen 8)) (hm : IsHWord 3 m) :
    m = (m.filter fun a => a.1.1 = 0) ++ ((m.filter fun a => a.1.1 = 1) ++
      (m.filter fun a => a.1.1 = 2)) := by
  rw [filter_row_val, filter_row_val, filter_row_val]
  exact eq_rows m hm.2.1 (fun a ha => (hm.1 a ha).1)

theorem slotList_perm (m : List (Gen 8)) (hm : IsHWord 3 m) :
    (slotList m).Perm ((m.map fun a => a.1.2) ++ [0, 1, 2]) := by
  have e := congrArg (List.map fun a : Gen 8 => a.1.2) (eq_rows8 m hm)
  rw [e]
  unfold slotList
  generalize (m.filter fun a => a.1.1 = 0) = l0
  generalize (m.filter fun a => a.1.1 = 1) = l1
  generalize (m.filter fun a => a.1.1 = 2) = l2
  rw [List.perm_iff_count]
  intro c
  simp only [List.map_append, List.count_append, List.count_cons, List.count_nil]
  omega

theorem slotList_nodup (m : List (Gen 8)) (hm : IsHWord 3 m) : (slotList m).Nodup := by
  rw [(slotList_perm m hm).nodup_iff, List.nodup_append]
  refine ⟨hm.2.2, by decide, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  have h3 := (hm.1 a ha).2
  subst hxy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h <;> rw [h] at h3 <;> simp at h3

theorem mem_slotList (m : List (Gen 8)) (hm : IsHWord 3 m) (x : Fin 8) :
    x ∈ slotList m ↔ x ∈ Rset m := by
  rw [(slotList_perm m hm).mem_iff]
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Rset,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
  rw [or_comm]

theorem labelsOf_liftWord_perm (m : List (Gen 8)) (hm : IsHWord 3 m) (A : Fin 8 → List (Fin d))
    (hA : ∀ x, x ∉ Rset m → A x = []) : (labelsOf (liftWord m A)).Perm (List.ofFn A).flatten := by
  rw [labelsOf_liftWord, List.ofFn_eq_map, ← List.flatMap_def,
    flatMap_filter_of_nil (fun x => decide (x ∈ Rset m)) A (List.finRange 8)
      (fun x _ hx => hA x (by simpa using hx))]
  apply List.Perm.flatMap_right
  rw [List.perm_ext_iff_of_nodup (slotList_nodup m hm) ((List.nodup_finRange 8).filter _)]
  intro x
  simp [mem_slotList m hm]

theorem restrictWord_liftWord (m : List (Gen 8)) (hm : IsHWord 3 m) (A : Fin 8 → List (Fin d)) :
    restrictWord (liftWord m A) = m := by
  rw [liftWord_eq, restrictWord_append, restrictWord_append, restrictWord_rowLift,
    restrictWord_rowLift, restrictWord_rowLift]
  exact (eq_rows8 m hm).symm

theorem filter_row_mem {m : List (Gen 8)} {r : Fin 8} :
    ∀ a ∈ m.filter (fun a => a.1.1 = r), a.1.1 = r := by
  intro a ha
  simpa using (List.mem_filter.mp ha).2

theorem isHWord_liftWord (m : List (Gen 8)) (hm : IsHWord 3 m) (A : Fin 8 → List (Fin d))
    (hA : ∀ x, x ∉ Rset m → A x = []) (hnd : (List.ofFn A).flatten.Nodup) :
    IsHWord 3 (liftWord m A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [liftWord_eq] at hx
    simp only [List.mem_append] at hx
    have key : ∀ r : Fin 8, (r : ℕ) < 3 → x ∈ rowLift r (m.filter fun a => a.1.1 = r) A →
        (x.1.1 : ℕ) < 3 ∧ 3 ≤ (x.1.2 : ℕ) := by
      intro r hr hx
      rcases mem_rowLift hx with ⟨q, rfl⟩ | ⟨a, ha, rfl⟩
      · simp; omega
      · have := hm.1 a (List.mem_filter.mp ha).1
        simpa using this
    rcases hx with hx | hx | hx
    · exact key 0 (by decide) hx
    · exact key 1 (by decide) hx
    · exact key 2 (by decide) hx
  · rw [List.pairwise_map, liftWord_eq]
    have hrow : ∀ r : Fin 8, ∀ x ∈ rowLift r (m.filter fun a => a.1.1 = r) A,
        (x.1.1 : ℕ) = r := fun r x hx => row_of_mem_rowLift filter_row_mem hx
    have hpw : ∀ r : Fin 8, (rowLift r (m.filter fun a => a.1.1 = r) A).Pairwise
        (fun x y : Gen (8 + d) => x.1.1 ≤ y.1.1) := by
      intro r
      apply List.pairwise_of_forall_mem_list
      intro x hx y hy
      rw [Fin.le_def, hrow r x hx, hrow r y hy]
    simp only [List.pairwise_append]
    refine ⟨hpw 0, ⟨hpw 1, hpw 2, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [Fin.le_def, hrow 1 x hx, hrow 2 y hy]; decide
    · intro x hx y hy
      rw [Fin.le_def, hrow 0 x hx]
      simp only [List.mem_append] at hy
      rcases hy with hy | hy
      · rw [hrow 1 y hy]; decide
      · rw [hrow 2 y hy]; decide
  · apply nodup_cols
    · rw [restrictWord_liftWord m hm]; exact hm.2.2
    · exact (labelsOf_liftWord_perm m hm A hA).nodup_iff.mpr hnd

/-! ### Every lift is `liftWord m A` for a unique `A` -/

/-- A word whose letters all have smaller index `i` and whose restriction is the block `b` of `i`
is `rowLift i b A` for some `A`. -/
theorem rowLift_exists (i : Fin 8) :
    ∀ (b : List (Gen 8)) (q : List (Gen (8 + d))), (∀ a ∈ q, (a.1.1 : ℕ) = i) →
      restrictWord q = b → (b.map fun a => a.1.2).Nodup → (∀ a ∈ b, a.1.2 ≠ i) →
      ∃ A : Fin 8 → List (Fin d), q = rowLift i b A ∧
        ∀ x, x ≠ i → x ∉ b.map (fun a => a.1.2) → A x = []
  | [], q, hq, hr, _, _ => by
    refine ⟨fun x => if x = i then labelsOf q else [], ?_, ?_⟩
    · rw [rowLift_nil]
      simp only [ite_true]
      exact eq_map_labelLetter i q hq ((restrictWord_eq_nil_iff q).mp hr)
    · intro x hx _
      simp [hx]
  | a :: b, q, hq, hr, hnd, hne => by
    obtain ⟨s, q', rfl, hs, hq'⟩ := restrictWord_eq_cons q hr
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨A', hA'eq, hA'supp⟩ := rowLift_exists i b q'
      (fun c hc => hq c (by simp [hc])) hq' hnd.2 (fun c hc => hne c (by simp [hc]))
    refine ⟨Function.update A' a.1.2 (labelsOf s), ?_, ?_⟩
    · rw [rowLift_cons, Function.update_self]
      have hcongr : rowLift i b (Function.update A' a.1.2 (labelsOf s)) = rowLift i b A' := by
        apply rowLift_congr
        intro x hx
        apply Function.update_of_ne
        rintro rfl
        rcases hx with hx | hx
        · exact hne a (by simp) hx
        · exact hnd.1 hx
      rw [hcongr, ← hA'eq, ← eq_map_labelLetter i s (fun c hc => hq c (by simp [hc]))
        ((restrictWord_eq_nil_iff s).mp hs)]
    · intro x hx hxb
      rw [List.map_cons, List.mem_cons, not_or] at hxb
      rw [Function.update_of_ne hxb.1]
      exact hA'supp x hx hxb.2

/-- Selecting the letters of `liftWord m A` with low index `r` gives `rowLift r` applied to the
block of `r` in `m`. -/
theorem filter_liftWord (m : List (Gen 8)) (A : Fin 8 → List (Fin d)) (r : Fin 8)
    (hr : (r : ℕ) < 3) :
    (liftWord m A).filter (fun a => (a.1.1 : ℕ) = r) =
      rowLift r (m.filter fun a => a.1.1 = r) A := by
  have hrow : ∀ j : Fin 8, ∀ x ∈ rowLift j (m.filter fun a => a.1.1 = j) A,
      (x.1.1 : ℕ) = j := fun j x hx => row_of_mem_rowLift filter_row_mem hx
  have hself : ∀ j : Fin 8, (rowLift j (m.filter fun a => a.1.1 = j) A).filter
      (fun a => (a.1.1 : ℕ) = j) = rowLift j (m.filter fun a => a.1.1 = j) A := by
    intro j
    rw [List.filter_eq_self]
    intro x hx
    simp [hrow j x hx]
  have hne : ∀ j : Fin 8, (j : ℕ) ≠ r → (rowLift j (m.filter fun a => a.1.1 = j) A).filter
      (fun a => (a.1.1 : ℕ) = r) = [] := by
    intro j hj
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [hrow j x hx, hj]
  rw [liftWord_eq, List.filter_append, List.filter_append]
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by
    rcases r with ⟨r, hr8⟩
    simp only [Fin.ext_iff]
    simp at hr
    omega
  · rw [hself 0, hne 1 (by decide), hne 2 (by decide)]; simp
  · rw [hself 1, hne 0 (by decide), hne 2 (by decide)]; simp
  · rw [hself 2, hne 0 (by decide), hne 1 (by decide)]; simp

theorem liftWord_inj (m : List (Gen 8)) (hm : IsHWord 3 m) {A A' : Fin 8 → List (Fin d)}
    (hA : ∀ x, x ∉ Rset m → A x = []) (hA' : ∀ x, x ∉ Rset m → A' x = [])
    (h : liftWord m A = liftWord m A') : A = A' := by
  have hrow : ∀ r : Fin 8, (r : ℕ) < 3 →
      A r = A' r ∧ ∀ a ∈ m.filter (fun a => a.1.1 = r), A a.1.2 = A' a.1.2 := by
    intro r hr
    apply rowLift_inj r
    rw [← filter_liftWord m A r hr, ← filter_liftWord m A' r hr, h]
  funext x
  by_cases hx : x ∈ Rset m
  · simp only [Rset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, List.mem_map] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨a, ha, rfl⟩
    · exact (hrow 0 (by decide)).1
    · exact (hrow 1 (by decide)).1
    · exact (hrow 2 (by decide)).1
    · exact (hrow a.1.1 (hm.1 a ha).1).2 a (List.mem_filter.mpr ⟨ha, by simp⟩)
  · rw [hA x hx, hA' x hx]

theorem lift_exists (m : List (Gen 8)) (hm : IsHWord 3 m) (p : List (Gen (8 + d)))
    (hp : IsHWord 3 p) (hr : restrictWord p = m) :
    ∃ A : Fin 8 → List (Fin d), (∀ x, x ∉ Rset m → A x = []) ∧ p = liftWord m A := by
  have key : ∀ i : Fin 8, ∃ B : Fin 8 → List (Fin d),
      p.filter (fun a => (a.1.1 : ℕ) = i) = rowLift i (m.filter fun a => a.1.1 = i) B ∧
        ∀ x, x ≠ i → x ∉ (m.filter fun a => a.1.1 = i).map (fun a => a.1.2) → B x = [] := by
    intro i
    apply rowLift_exists
    · intro a ha
      simpa using (List.mem_filter.mp ha).2
    · rw [restrictWord_filter_row, hr]
    · exact hm.2.2.sublist ((List.filter_sublist).map _)
    · intro a ha he
      have h1 := filter_row_mem a ha
      have h2 := a.2
      rw [h1, he] at h2
      exact lt_irrefl _ h2
  choose B hB using key
  -- `B j` vanishes on the slots of the other low indices
  have hBz : ∀ i j : Fin 8, i ≠ j → (i : ℕ) < 3 → (j : ℕ) < 3 → ∀ x,
      (x = i ∨ x ∈ (m.filter fun a => a.1.1 = i).map (fun a => a.1.2)) → B j x = [] := by
    intro i j hij hi hj x hx
    apply (hB j).2
    · rcases hx with rfl | hx
      · exact hij
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        intro he
        have h3 := (hm.1 a (List.mem_filter.mp ha).1).2
        have h4 := filter_row_mem a ha
        have h5 := a.2
        rw [he] at h3
        omega
    · rcases hx with rfl | hx
      · intro hmem
        obtain ⟨a, ha, he⟩ := List.mem_map.mp hmem
        have h3 := (hm.1 a (List.mem_filter.mp ha).1).2
        rw [he] at h3
        omega
      · intro hmem
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
        have hab : b = a := List.inj_on_of_nodup_map hm.2.2 (List.mem_filter.mp hb).1
          (List.mem_filter.mp ha).1 he
        subst hab
        exact hij ((filter_row_mem b ha).symm.trans (filter_row_mem b hb))
  let A : Fin 8 → List (Fin d) := fun x => B 0 x ++ B 1 x ++ B 2 x
  have hAB : ∀ i : Fin 8, (i : ℕ) < 3 →
      rowLift i (m.filter fun a => a.1.1 = i) A =
        rowLift i (m.filter fun a => a.1.1 = i) (B i) := by
    intro i hi
    apply rowLift_congr
    intro x hx
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨i, hi8⟩
      simp only [Fin.ext_iff]
      simp at hi
      omega
    · simp [A, hBz 0 1 (by decide) (by decide) (by decide) x hx,
        hBz 0 2 (by decide) (by decide) (by decide) x hx]
    · simp [A, hBz 1 0 (by decide) (by decide) (by decide) x hx,
        hBz 1 2 (by decide) (by decide) (by decide) x hx]
    · simp [A, hBz 2 0 (by decide) (by decide) (by decide) x hx,
        hBz 2 1 (by decide) (by decide) (by decide) x hx]
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    simp only [Rset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, not_or] at hx
    have hz : ∀ j : Fin 8, x ≠ j → B j x = [] := by
      intro j hj
      apply (hB j).2 x hj
      intro hmem
      exact hx.2 ((List.filter_sublist.map _).subset hmem)
    simp [A, hz 0 hx.1.1, hz 1 hx.1.2.1, hz 2 hx.1.2.2]
  · rw [liftWord_eq, hAB 0 (by decide), hAB 1 (by decide), hAB 2 (by decide), ← (hB 0).1,
      ← (hB 1).1, ← (hB 2).1]
    exact eq_rows p hp.2.1 (fun a ha => (hp.1 a ha).1)

end LiftsAux

/-- If `A` vanishes outside `R(m)` and its labels are distinct, then `liftWord m A` lies in
`𝓗_{3,N}(s + d')`, where `d'` is the number of labels, and its restriction is `m`. -/
theorem liftWord_mem_HSet {d : ℕ} (s : ℕ) (m : List (Gen 8)) (hm : m ∈ HSet 8 3 s)
    (A : Fin 8 → List (Fin d)) (hA : ∀ x, x ∉ Rset m → A x = []) (hnd : (List.ofFn A).flatten.Nodup) :
    liftWord m A ∈ HSet (8 + d) 3 (s + (List.ofFn A).flatten.length) ∧
      restrictWord (liftWord m A) = m := by
  rw [mem_HSet] at hm ⊢
  obtain ⟨hlen, hw⟩ := hm
  have hres := LiftsAux.restrictWord_liftWord m hw A
  refine ⟨⟨?_, LiftsAux.isHWord_liftWord m hw A hA hnd⟩, hres⟩
  rw [LiftsAux.length_eq_restrict_add_labels, hres,
    (LiftsAux.labelsOf_liftWord_perm m hw A hA).length_eq, hlen]

/-- Every lift of `m` is `liftWord m A` for a unique `A` that vanishes outside `R(m)`. -/
theorem lift_exists_unique {d : ℕ} (s t : ℕ) (m : List (Gen 8)) (hm : m ∈ HSet 8 3 s)
    (p : List (Gen (8 + d))) (hp : p ∈ HSet (8 + d) 3 (s + t)) (hr : restrictWord p = m) :
    ∃! A : Fin 8 → List (Fin d), (∀ x, x ∉ Rset m → A x = []) ∧ p = liftWord m A := by
  rw [mem_HSet] at hm hp
  obtain ⟨A, hA, hpA⟩ := LiftsAux.lift_exists m hm.2 p hp.2 hr
  refine ⟨A, ⟨hA, hpA⟩, ?_⟩
  rintro A' ⟨hA', hpA'⟩
  exact LiftsAux.liftWord_inj m hm.2 hA' hA (hpA'.symm.trans hpA)

end FKNonneg
