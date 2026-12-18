import FKNonneg.Vendor.SchubertLift.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Intervals

-- Adapted from SchubertLift, `formal/SchubertLift/Perm/Length.lean` at commit d22d702 (see `CREDITS.md`).

/-!
# From SchubertLift: `Perm/Length.lean`

* Changes from the source, which was written for Lean v4.33.1: `import Mathlib` replaced
  by narrow imports; the deprecated `if_pos`/`if_neg`/`if_true`/`if_false` replaced by
  `ite_eq_left`/`ite_eq_right`/`ite_true`/`ite_false` (same statements).
  Every declaration, statement and proof is otherwise verbatim.
* References to "the paper" in this file are to SchubertLift's own notes, not to the paper
  formalized in `FKNonneg/Paper.lean`.
-/

/-!
# Coxeter length of finitely supported permutations

The Coxeter length `ℓ(w)` of `w ∈ S∞` is the number of inversions
`{(p, q) | p < q ∧ w q < w p}`.  We prove its behaviour under multiplication by simple
reflections (on either side), its relation to descents, the basic theory of words and
reduced words, additivity of length along an increasing prefix, and the length of the
longest element `w₀` of `S_n`.

All indices are 0-based, as in `SchubertLift.Basic`.
-/

namespace SchubertLift.Perm

/-! ### Definitions -/

/-- The inversion set `{(p,q) | p < q ∧ w q < w p}`. -/
def invSet (w : Perm) : Set (ℕ × ℕ) := {p | p.1 < p.2 ∧ w p.2 < w p.1}

theorem mem_invSet {w : Perm} {p : ℕ × ℕ} : p ∈ invSet w ↔ p.1 < p.2 ∧ w p.2 < w p.1 :=
  Iff.rfl

theorem invSet_subset_of_mem_Sn {w : Perm} {n : ℕ} (hw : w ∈ Sn n) :
    invSet w ⊆ (Finset.range n ×ˢ Finset.range n : Finset (ℕ × ℕ)) := by
  rintro ⟨p, q⟩ ⟨hpq, hwpq⟩
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  simp only at hpq hwpq
  constructor
  · by_contra hp
    have hp' : n ≤ p := not_lt.mp hp
    have h1 := apply_of_mem_Sn hw hp'
    have h2 := apply_of_mem_Sn hw (show n ≤ q by omega)
    omega
  · by_contra hq
    have hq' : n ≤ q := not_lt.mp hq
    have h1 := apply_of_mem_Sn hw hq'
    by_cases hp : p < n
    · have := apply_lt_of_mem_Sn hw hp
      omega
    · have := apply_of_mem_Sn hw (not_lt.mp hp)
      omega

theorem invSet_finite (w : Perm) : (invSet w).Finite := by
  obtain ⟨n, hn⟩ := exists_mem_Sn w
  exact (Finset.finite_toSet _).subset (invSet_subset_of_mem_Sn hn)

/-- Coxeter length = number of inversions. -/
noncomputable def length (w : Perm) : ℕ := (invSet w).ncard

/-- Right descent: `w (i+1) < w i` (paper: `ℓ(w sᵢ) = ℓ(w) - 1`). -/
def IsRightDescent (w : Perm) (i : ℕ) : Prop := w (i + 1) < w i

/-- Left descent: `w⁻¹ (i+1) < w⁻¹ i` (paper: `ℓ(sᵢ w) = ℓ(w) - 1`). -/
def IsLeftDescent (w : Perm) (i : ℕ) : Prop := w⁻¹ (i + 1) < w⁻¹ i

/-- Product of a word `[i₁, …, iₚ]` is `s i₁ * ⋯ * s iₚ`. -/
def wordProd (a : List ℕ) : Perm := (a.map s).prod

/-- A word is reduced iff its length equals the length of its product. -/
def IsReduced (a : List ℕ) : Prop := length (wordProd a) = a.length

/-! ### The inversion set as a finset -/

/-- The inversions of `w` inside `[0,n)²`, as a finset. -/
def invFinset (w : Perm) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ w p.2 < w p.1)

theorem mem_invFinset {w : Perm} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ invFinset w n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 ∧ w p.2 < w p.1 := by
  simp only [invFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc]

theorem coe_invFinset_of_mem_Sn {w : Perm} {n : ℕ} (hw : w ∈ Sn n) :
    (invFinset w n : Set (ℕ × ℕ)) = invSet w := by
  ext p
  simp only [Finset.mem_coe, mem_invFinset, mem_invSet]
  constructor
  · rintro ⟨-, -, h⟩
    exact h
  · intro h
    have := invSet_subset_of_mem_Sn hw h
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at this
    exact ⟨this.1, this.2, h⟩

theorem length_eq_card_invFinset {w : Perm} {n : ℕ} (hw : w ∈ Sn n) :
    length w = (invFinset w n).card := by
  rw [length, ← coe_invFinset_of_mem_Sn hw, Set.ncard_coe_finset]

/-! ### Basic facts -/

theorem invSet_one : invSet (1 : Perm) = ∅ := by
  ext ⟨p, q⟩
  simp only [mem_invSet, one_apply, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro h
  exact h.le

@[simp] theorem length_one : length (1 : Perm) = 0 := by
  rw [length, invSet_one, Set.ncard_empty]

theorem apply_ne_apply_succ (w : Perm) (i : ℕ) : w i ≠ w (i + 1) := fun h => by
  have := w.injective h
  omega

@[simp] theorem s_apply_s_apply (i j : ℕ) : s i (s i j) = j := by
  show (s i * s i) j = j
  rw [s_mul_s, one_apply]

@[simp] theorem w0_apply_w0_apply (n j : ℕ) : w0 n (w0 n j) = j := by
  show (w0 n * w0 n) j = j
  rw [w0_mul_w0, one_apply]

theorem exists_isRightDescent_of_ne_one {w : Perm} (h : w ≠ 1) : ∃ i, IsRightDescent w i := by
  by_contra hcon
  simp only [not_exists] at hcon
  apply h
  have hmono : StrictMono (fun i => w i) := strictMono_nat_of_lt_succ (fun i => by
    have h1 := hcon i
    unfold IsRightDescent at h1
    have h2 := apply_ne_apply_succ w i
    show w i < w (i + 1)
    omega)
  have hmono' : StrictMono (fun i => w⁻¹ i) := by
    intro a b hab
    exact hmono.lt_iff_lt.mp (by simpa using hab)
  ext i
  have h1 : i ≤ w i := hmono.le_apply
  have h2 : w i ≤ w⁻¹ (w i) := hmono'.le_apply
  rw [inv_apply_self] at h2
  simp only [one_apply]
  omega

theorem length_eq_zero_iff {w : Perm} : length w = 0 ↔ w = 1 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := exists_isRightDescent_of_ne_one hne
    have hmem : (i, i + 1) ∈ invSet w := mem_invSet.mpr ⟨Nat.lt_succ_self i, hi⟩
    rw [length, Set.ncard_eq_zero (invSet_finite w)] at h
    rw [h] at hmem
    exact hmem
  · rintro rfl
    exact length_one

theorem length_inv (w : Perm) : length w⁻¹ = length w := by
  unfold length
  symm
  refine Set.ncard_congr (fun p _ => (w p.2, w p.1)) ?_ ?_ ?_
  · rintro ⟨p, q⟩ ⟨hpq, hw⟩
    refine mem_invSet.mpr ⟨hw, ?_⟩
    simpa using hpq
  · rintro ⟨p, q⟩ ⟨p', q'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [w.injective h1, w.injective h2]
  · rintro ⟨a, b⟩ ⟨hab, hw⟩
    refine ⟨(w⁻¹ b, w⁻¹ a), mem_invSet.mpr ⟨hw, ?_⟩, ?_⟩
    · simpa using hab
    · simp

/-! ### Multiplication by a simple reflection -/

theorem s_lt_s_iff {i a b : ℕ} (h1 : ¬ (a = i ∧ b = i + 1)) (h2 : ¬ (a = i + 1 ∧ b = i)) :
    s i a < s i b ↔ a < b := by
  simp only [s_apply]
  split_ifs <;> omega

theorem s_pair_of_lt {i a b : ℕ} (hab : a < b) (hne : (a, b) ∉ ({(i, i + 1)} : Set (ℕ × ℕ))) :
    s i a < s i b ∧ (s i a, s i b) ∉ ({(i, i + 1)} : Set (ℕ × ℕ)) := by
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, s_apply] at hne ⊢
  split_ifs <;> omega

/-- The key bijection: `(p,q) ↦ (sᵢ p, sᵢ q)` identifies the inversions of `w sᵢ` other than
`(i,i+1)` with the inversions of `w` other than `(i,i+1)`. -/
theorem ncard_invSet_mul_s_sdiff (w : Perm) (i : ℕ) :
    (invSet (w * s i) \ {(i, i + 1)}).ncard = (invSet w \ {(i, i + 1)}).ncard := by
  refine Set.ncard_congr (fun p _ => (s i p.1, s i p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨⟨hab, hw⟩, hne⟩
    obtain ⟨h1, h2⟩ := s_pair_of_lt (i := i) hab hne
    exact ⟨mem_invSet.mpr ⟨h1, hw⟩, h2⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [(s i).injective h1, (s i).injective h2]
  · rintro ⟨a, b⟩ ⟨⟨hab, hw⟩, hne⟩
    obtain ⟨h1, h2⟩ := s_pair_of_lt (i := i) hab hne
    refine ⟨(s i a, s i b), ⟨mem_invSet.mpr ⟨h1, ?_⟩, h2⟩, ?_⟩
    · simpa using hw
    · simp

/-- Right multiplication by `s i`. -/
theorem length_mul_s_of_lt {w : Perm} {i : ℕ} (h : w i < w (i + 1)) :
    length (w * s i) = length w + 1 := by
  have hmem : (i, i + 1) ∈ invSet (w * s i) :=
    mem_invSet.mpr ⟨Nat.lt_succ_self i, by simpa using h⟩
  have hnot : (i, i + 1) ∉ invSet w := fun hm => by
    have := (mem_invSet.mp hm).2
    simp only at this
    omega
  rw [length, length, ← Set.ncard_sdiff_singleton_add_one hmem (invSet_finite _),
    ← Set.sdiff_singleton_eq_self hnot, ncard_invSet_mul_s_sdiff]

theorem length_mul_s_of_gt {w : Perm} {i : ℕ} (h : w (i + 1) < w i) :
    length w = length (w * s i) + 1 := by
  have hmem : (i, i + 1) ∈ invSet w := mem_invSet.mpr ⟨Nat.lt_succ_self i, h⟩
  have hnot : (i, i + 1) ∉ invSet (w * s i) := fun hm => by
    have := (mem_invSet.mp hm).2
    simp only [mul_apply, s_apply_self, s_apply_succ] at this
    omega
  rw [length, length, ← Set.ncard_sdiff_singleton_add_one hmem (invSet_finite _),
    ← Set.sdiff_singleton_eq_self hnot, ncard_invSet_mul_s_sdiff]

theorem length_mul_s_eq_add_one_iff {w : Perm} {i : ℕ} :
    length (w * s i) = length w + 1 ↔ w i < w (i + 1) := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne (apply_ne_apply_succ w i) with h' | h'
    · exact h'
    · have := length_mul_s_of_gt h'
      omega
  · exact length_mul_s_of_lt

theorem length_mul_s_eq_or (w : Perm) (i : ℕ) :
    length (w * s i) = length w + 1 ∨ length w = length (w * s i) + 1 := by
  rcases lt_or_gt_of_ne (apply_ne_apply_succ w i) with h' | h'
  · exact Or.inl (length_mul_s_of_lt h')
  · exact Or.inr (length_mul_s_of_gt h')

theorem length_mul_s_ne (w : Perm) (i : ℕ) : length (w * s i) ≠ length w := by
  rcases length_mul_s_eq_or w i with h | h <;> omega

theorem length_mul_s_le (w : Perm) (i : ℕ) : length (w * s i) ≤ length w + 1 := by
  rcases length_mul_s_eq_or w i with h | h <;> omega

theorem length_s_mul_eq (w : Perm) (i : ℕ) : length (s i * w) = length (w⁻¹ * s i) := by
  rw [← length_inv, mul_inv_rev, s_inv]

/-- Left multiplication by `s i` (via `length_inv`). Paper's left-ascent criterion:
    `ℓ(sᵢ p) = ℓ(p) + 1 ⟺ p⁻¹(i) < p⁻¹(i+1)`. -/
theorem length_s_mul_of_lt {w : Perm} {i : ℕ} (h : w⁻¹ i < w⁻¹ (i + 1)) :
    length (s i * w) = length w + 1 := by
  rw [length_s_mul_eq, length_mul_s_of_lt h, length_inv]

theorem length_s_mul_of_gt {w : Perm} {i : ℕ} (h : w⁻¹ (i + 1) < w⁻¹ i) :
    length w = length (s i * w) + 1 := by
  rw [length_s_mul_eq, ← length_inv w, length_mul_s_of_gt h]

theorem length_s_mul_eq_add_one_iff {w : Perm} {i : ℕ} :
    length (s i * w) = length w + 1 ↔ w⁻¹ i < w⁻¹ (i + 1) := by
  rw [length_s_mul_eq, ← length_inv w, length_mul_s_eq_add_one_iff]

theorem length_s_mul_ne (w : Perm) (i : ℕ) : length (s i * w) ≠ length w := by
  rw [length_s_mul_eq, ← length_inv w]
  exact length_mul_s_ne _ _

theorem length_s_mul_eq_or (w : Perm) (i : ℕ) :
    length (s i * w) = length w + 1 ∨ length w = length (s i * w) + 1 := by
  rw [length_s_mul_eq, ← length_inv w]
  exact length_mul_s_eq_or _ _

theorem length_s_mul_le (w : Perm) (i : ℕ) : length (s i * w) ≤ length w + 1 := by
  rcases length_s_mul_eq_or w i with h | h <;> omega

/-! ### Descents -/

theorem isLeftDescent_iff_isRightDescent_inv {w : Perm} {i : ℕ} :
    IsLeftDescent w i ↔ IsRightDescent w⁻¹ i :=
  Iff.rfl

theorem isRightDescent_iff {w : Perm} {i : ℕ} :
    IsRightDescent w i ↔ length w = length (w * s i) + 1 := by
  constructor
  · exact length_mul_s_of_gt
  · intro h
    rcases lt_or_gt_of_ne (apply_ne_apply_succ w i) with h' | h'
    · have := length_mul_s_of_lt h'
      omega
    · exact h'

theorem isLeftDescent_iff {w : Perm} {i : ℕ} :
    IsLeftDescent w i ↔ length w = length (s i * w) + 1 := by
  rw [isLeftDescent_iff_isRightDescent_inv, isRightDescent_iff, length_s_mul_eq, length_inv]

theorem not_isRightDescent_iff {w : Perm} {i : ℕ} :
    ¬ IsRightDescent w i ↔ length (w * s i) = length w + 1 := by
  rw [length_mul_s_eq_add_one_iff]
  unfold IsRightDescent
  have := apply_ne_apply_succ w i
  constructor <;> intro h <;> omega

theorem not_isLeftDescent_iff {w : Perm} {i : ℕ} :
    ¬ IsLeftDescent w i ↔ length (s i * w) = length w + 1 := by
  rw [isLeftDescent_iff_isRightDescent_inv, not_isRightDescent_iff, length_s_mul_eq, length_inv]

theorem isLeftDescent_s_mul_iff {w : Perm} {i : ℕ} :
    IsLeftDescent (s i * w) i ↔ ¬ IsLeftDescent w i := by
  unfold IsLeftDescent
  rw [mul_inv_rev, s_inv]
  simp only [mul_apply, s_apply_succ, s_apply_self]
  have := apply_ne_apply_succ w⁻¹ i
  constructor <;> intro h <;> omega

theorem isRightDescent_mul_s_iff {w : Perm} {i : ℕ} :
    IsRightDescent (w * s i) i ↔ ¬ IsRightDescent w i := by
  unfold IsRightDescent
  simp only [mul_apply, s_apply_succ, s_apply_self]
  have := apply_ne_apply_succ w i
  constructor <;> intro h <;> omega

theorem exists_isLeftDescent_of_ne_one {w : Perm} (h : w ≠ 1) : ∃ i, IsLeftDescent w i := by
  obtain ⟨i, hi⟩ := exists_isRightDescent_of_ne_one (inv_ne_one.mpr h)
  exact ⟨i, isLeftDescent_iff_isRightDescent_inv.mpr hi⟩

theorem not_isRightDescent_of_mem_Sn {w : Perm} {n i : ℕ} (hw : w ∈ Sn n) (hi : n ≤ i + 1) :
    ¬ IsRightDescent w i := by
  unfold IsRightDescent
  rw [apply_of_mem_Sn hw hi]
  by_cases h : i < n
  · have := apply_lt_of_mem_Sn hw h
    omega
  · rw [apply_of_mem_Sn hw (not_lt.mp h)]
    omega

theorem not_isLeftDescent_of_mem_Sn {w : Perm} {n i : ℕ} (hw : w ∈ Sn n) (hi : n ≤ i + 1) :
    ¬ IsLeftDescent w i := by
  rw [isLeftDescent_iff_isRightDescent_inv]
  exact not_isRightDescent_of_mem_Sn (inv_mem_Sn hw) hi

/-- If `w ∈ S_n` and `i + 2 ≤ n`, then `i` is a right descent of `w` iff `w (i+1) < w i`
(this is just the definition; recorded for convenience). -/
theorem isRightDescent_of_mem_Sn_lt {w : Perm} {n i : ℕ} (_hw : w ∈ Sn n) (_hi : i + 2 ≤ n)
    (h : w (i + 1) < w i) : IsRightDescent w i := h

@[simp] theorem length_s (i : ℕ) : length (s i) = 1 := by
  have := length_mul_s_of_lt (w := 1) (i := i) (by simp)
  simpa using this

theorem length_mul_le (w v : Perm) : length (w * v) ≤ length w + length v := by
  suffices h : ∀ n, ∀ v : Perm, length v = n → length (w * v) ≤ length w + n from h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    by_cases h1 : v = 1
    · subst h1
      rw [length_one] at hv
      rw [mul_one]
      omega
    · obtain ⟨i, hi⟩ := exists_isRightDescent_of_ne_one h1
      have h2 := length_mul_s_of_gt hi
      have h3 := ih (length (v * s i)) (by omega) (v * s i) rfl
      have h5 : w * v = w * (v * s i) * s i := by
        rw [mul_assoc, mul_assoc, s_mul_s, mul_one]
      rw [h5]
      have := length_mul_s_le (w * (v * s i)) i
      omega

theorem length_mul_ge (w v : Perm) : length w ≤ length (w * v) + length v := by
  have := length_mul_le (w * v) v⁻¹
  rwa [mul_inv_cancel_right, length_inv] at this

/-! ### Words -/

@[simp] theorem wordProd_nil : wordProd [] = 1 := by
  simp [wordProd]

@[simp] theorem wordProd_cons (i : ℕ) (a : List ℕ) : wordProd (i :: a) = s i * wordProd a := by
  simp [wordProd, List.map_cons, List.prod_cons]

@[simp] theorem wordProd_append (a b : List ℕ) : wordProd (a ++ b) = wordProd a * wordProd b := by
  simp [wordProd, List.map_append, List.prod_append]

@[simp] theorem wordProd_singleton (i : ℕ) : wordProd [i] = s i := by
  simp [wordProd]

theorem wordProd_reverse (a : List ℕ) : wordProd a.reverse = (wordProd a)⁻¹ := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [List.reverse_cons, wordProd_append, ih, wordProd_singleton, wordProd_cons, mul_inv_rev,
      s_inv]

theorem length_wordProd_le (a : List ℕ) : length (wordProd a) ≤ a.length := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [wordProd_cons, List.length_cons]
    have := length_s_mul_le (wordProd a) i
    omega

theorem exists_reduced_word (w : Perm) : ∃ a : List ℕ, IsReduced a ∧ wordProd a = w := by
  suffices h : ∀ n, ∀ w : Perm, length w = n → ∃ a : List ℕ, IsReduced a ∧ wordProd a = w from
    h _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases h1 : w = 1
    · exact ⟨[], by simp [IsReduced], by simp [h1]⟩
    · obtain ⟨i, hi⟩ := exists_isLeftDescent_of_ne_one h1
      have h2 := isLeftDescent_iff.mp hi
      obtain ⟨a, ha, hprod⟩ := ih (length (s i * w)) (by omega) (s i * w) rfl
      refine ⟨i :: a, ?_, ?_⟩
      · show length (wordProd (i :: a)) = (i :: a).length
        rw [wordProd_cons, hprod, s_mul_s_mul, List.length_cons, ← ha, hprod]
        exact h2
      · rw [wordProd_cons, hprod, s_mul_s_mul]

theorem isReduced_nil : IsReduced [] := by
  simp [IsReduced]

theorem isReduced_cons_iff {i : ℕ} {a : List ℕ} :
    IsReduced (i :: a) ↔ IsReduced a ∧ length (s i * wordProd a) = length (wordProd a) + 1 := by
  unfold IsReduced
  rw [wordProd_cons, List.length_cons]
  have h1 := length_wordProd_le a
  have h2 := length_s_mul_le (wordProd a) i
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · rintro ⟨h3, h4⟩
    omega

theorem isReduced_append_iff {a b : List ℕ} :
    IsReduced (a ++ b) ↔
      IsReduced a ∧ IsReduced b ∧
        length (wordProd a * wordProd b) = length (wordProd a) + length (wordProd b) := by
  unfold IsReduced
  rw [wordProd_append, List.length_append]
  have h1 := length_wordProd_le a
  have h2 := length_wordProd_le b
  have h3 := length_mul_le (wordProd a) (wordProd b)
  constructor
  · intro h
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h4, h5, h6⟩
    omega

theorem IsReduced.of_append_left {a b : List ℕ} (h : IsReduced (a ++ b)) : IsReduced a :=
  (isReduced_append_iff.mp h).1

theorem IsReduced.of_append_right {a b : List ℕ} (h : IsReduced (a ++ b)) : IsReduced b :=
  (isReduced_append_iff.mp h).2.1

theorem IsReduced.of_cons {i : ℕ} {a : List ℕ} (h : IsReduced (i :: a)) : IsReduced a :=
  (isReduced_cons_iff.mp h).1

theorem IsReduced.reverse {a : List ℕ} (h : IsReduced a) : IsReduced a.reverse := by
  unfold IsReduced at h ⊢
  rw [wordProd_reverse, length_inv, List.length_reverse, h]

theorem isReduced_reverse_iff {a : List ℕ} : IsReduced a.reverse ↔ IsReduced a :=
  ⟨fun h => by simpa using h.reverse, IsReduced.reverse⟩

theorem IsReduced.length_eq {a : List ℕ} (h : IsReduced a) : length (wordProd a) = a.length := h

theorem isReduced_singleton (i : ℕ) : IsReduced [i] := by
  simp [IsReduced]

/-- Every letter of a reduced word of an element of `S_n` satisfies `i + 2 ≤ n`. -/
theorem IsReduced.letter_add_two_le {a : List ℕ} {n : ℕ} (ha : IsReduced a)
    (h : wordProd a ∈ Sn n) : ∀ i ∈ a, i + 2 ≤ n := by
  induction a with
  | nil => simp
  | cons j a ih =>
    obtain ⟨ha', hlen⟩ := isReduced_cons_iff.mp ha
    rw [wordProd_cons] at h
    have hj : j + 2 ≤ n := by
      by_contra hcon
      have hdesc : IsLeftDescent (s j * wordProd a) j := by
        rw [isLeftDescent_iff, s_mul_s_mul]
        exact hlen
      exact not_isLeftDescent_of_mem_Sn h (by omega) hdesc
    have h' : wordProd a ∈ Sn n := by
      have := mul_mem_Sn (s_mem_Sn hj) h
      rwa [s_mul_s_mul] at this
    intro i hi
    rw [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact hj
    · exact ih ha' h' i hi

theorem wordProd_mem_Sn {a : List ℕ} {n : ℕ} (h : ∀ i ∈ a, i + 2 ≤ n) : wordProd a ∈ Sn n := by
  induction a with
  | nil =>
    rw [wordProd_nil]
    exact (Sn n).one_mem
  | cons i a ih =>
    rw [wordProd_cons]
    exact mul_mem_Sn (s_mem_Sn (h i (by simp))) (ih fun j hj => h j (by simp [hj]))

theorem mem_Sn_of_length_add {x z : Perm} {n : ℕ} (h : length (x * z) = length x + length z)
    (hxz : x * z ∈ Sn n) : z ∈ Sn n ∧ x ∈ Sn n := by
  obtain ⟨a, ha, rfl⟩ := exists_reduced_word x
  obtain ⟨b, hb, rfl⟩ := exists_reduced_word z
  have hab : IsReduced (a ++ b) := isReduced_append_iff.mpr ⟨ha, hb, h⟩
  rw [← wordProd_append] at hxz
  have hsmall := hab.letter_add_two_le hxz
  exact ⟨wordProd_mem_Sn fun i hi => hsmall i (List.mem_append_right _ hi),
    wordProd_mem_Sn fun i hi => hsmall i (List.mem_append_left _ hi)⟩

/-! ### Length additivity for an increasing prefix (paper lem:common-prefix) -/

/-- If `q` is strictly increasing on `[0,n)` and `h ∈ S_n`, then `ℓ(q h) = ℓ(q) + ℓ(h)`. -/
theorem length_mul_of_strictMonoOn {q h : Perm} {n : ℕ}
    (hq : ∀ i j, i < j → j < n → q i < q j) (hh : h ∈ Sn n) :
    length (q * h) = length q + length h := by
  obtain ⟨a, ha, rfl⟩ := exists_reduced_word h
  have hsmall := ha.letter_add_two_le hh
  have key : ∀ b : List ℕ, (∀ i ∈ b, i + 2 ≤ n) → IsReduced b.reverse →
      length (q * wordProd b.reverse) = length q + b.length := by
    intro b
    induction b with
    | nil =>
      intro _ _
      simp
    | cons i b ih =>
      intro hb hred
      rw [List.reverse_cons] at hred ⊢
      obtain ⟨hred', -, hlen⟩ := isReduced_append_iff.mp hred
      rw [wordProd_singleton, length_s] at hlen
      have hi : i + 2 ≤ n := hb i (by simp)
      have hb' : ∀ j ∈ b, j + 2 ≤ n := fun j hj => hb j (by simp [hj])
      have ih' := ih hb' hred'
      have hmem : wordProd b.reverse ∈ Sn n := wordProd_mem_Sn (by simpa using hb')
      have hlt : wordProd b.reverse i < wordProd b.reverse (i + 1) :=
        length_mul_s_eq_add_one_iff.mp hlen
      have hlt' : (q * wordProd b.reverse) i < (q * wordProd b.reverse) (i + 1) := by
        simp only [mul_apply]
        exact hq _ _ hlt (apply_lt_of_mem_Sn hmem (by omega))
      rw [wordProd_append, wordProd_singleton, ← mul_assoc, length_mul_s_of_lt hlt', ih',
        List.length_cons, Nat.add_assoc]
  have := key a.reverse (by simpa using hsmall) (by simpa using ha)
  simpa [ha.length_eq] using this

/-! ### The longest element -/

/-- The set of pairs `p < q < n`. -/
def pairsBelow (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2)

theorem mem_pairsBelow {n : ℕ} {p : ℕ × ℕ} : p ∈ pairsBelow n ↔ p.1 < p.2 ∧ p.2 < n := by
  simp only [pairsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem card_pairsBelow (n : ℕ) : (pairsBelow n).card = n * (n - 1) / 2 := by
  rw [pairsBelow, Finset.card_filter, Finset.sum_product_right, ← Finset.sum_range_id]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  rw [Finset.sum_boole, Nat.cast_id]
  have : (Finset.range n).filter (fun p => (p, q).1 < (p, q).2) = Finset.range q := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem invFinset_subset_pairsBelow (w : Perm) (n : ℕ) : invFinset w n ⊆ pairsBelow n := by
  intro p hp
  rw [mem_invFinset] at hp
  rw [mem_pairsBelow]
  exact ⟨hp.2.2.1, hp.2.1⟩

theorem invFinset_w0 (n : ℕ) : invFinset (w0 n) n = pairsBelow n := by
  ext ⟨p, q⟩
  simp only [mem_invFinset, mem_pairsBelow]
  constructor
  · rintro ⟨_, hq, hpq, -⟩
    exact ⟨hpq, hq⟩
  · rintro ⟨hpq, hq⟩
    refine ⟨by omega, hq, hpq, ?_⟩
    rw [w0_apply_of_lt hq, w0_apply_of_lt (by omega)]
    omega

theorem length_w0 (n : ℕ) : length (w0 n) = n * (n - 1) / 2 := by
  rw [length_eq_card_invFinset (w0_mem_Sn n), invFinset_w0, card_pairsBelow]

theorem card_invFinset_mul_w0 {w : Perm} (n : ℕ) :
    (invFinset (w * w0 n) n).card = (pairsBelow n \ invFinset w n).card := by
  refine Finset.card_nbij' (fun p => (w0 n p.2, w0 n p.1)) (fun p => (w0 n p.2, w0 n p.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_coe, mem_invFinset, mul_apply] at hpq
    obtain ⟨hp, hq, hpq, hw⟩ := hpq
    simp only [Finset.mem_coe, Finset.mem_sdiff, mem_pairsBelow, mem_invFinset]
    rw [w0_apply_of_lt hq, w0_apply_of_lt hp] at hw ⊢
    omega
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_sdiff, mem_pairsBelow, mem_invFinset] at hab
    obtain ⟨⟨hab, hb⟩, hnot⟩ := hab
    have hne := w.injective.ne (show a ≠ b by omega)
    simp only [Finset.mem_coe, mem_invFinset, mul_apply, w0_apply_w0_apply]
    rw [w0_apply_of_lt hb, w0_apply_of_lt (by omega)]
    omega
  · rintro ⟨p, q⟩ _
    simp
  · rintro ⟨p, q⟩ _
    simp

theorem length_mul_w0 {w : Perm} {n : ℕ} (hw : w ∈ Sn n) :
    length (w * w0 n) + length w = length (w0 n) := by
  rw [length_eq_card_invFinset (mul_mem_Sn hw (w0_mem_Sn n)), length_eq_card_invFinset hw,
    length_eq_card_invFinset (w0_mem_Sn n), invFinset_w0, card_invFinset_mul_w0,
    Finset.card_sdiff_add_card_eq_card (invFinset_subset_pairsBelow w n)]

theorem length_w0_mul {w : Perm} {n : ℕ} (hw : w ∈ Sn n) :
    length (w0 n * w) + length w = length (w0 n) := by
  have := length_mul_w0 (inv_mem_Sn hw)
  rwa [← length_inv (w⁻¹ * w0 n), mul_inv_rev, inv_inv, w0_inv, length_inv w] at this

theorem length_inv_mul_w0 {w : Perm} {n : ℕ} (hw : w ∈ Sn n) :
    length (w⁻¹ * w0 n) + length w = length (w0 n) := by
  have := length_mul_w0 (inv_mem_Sn hw)
  rwa [length_inv w] at this

theorem length_le_length_w0 {w : Perm} {n : ℕ} (hw : w ∈ Sn n) : length w ≤ length (w0 n) := by
  have := length_mul_w0 hw
  omega

end SchubertLift.Perm
