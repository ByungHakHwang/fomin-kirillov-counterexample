import FKNonneg.Appendix.Grading
import FKNonneg.Basic.HSet

/-!
# Splitting a word of `𝓗_{k,n}(r)` by a predicate on its letters

Appendix A cuts the words of `𝓗_{k,n}(r)` into two subwords in two ways: by a closed set `V` of
high indices (the letters `[ic]` with `c ∈ V` and the others), and by a part `S` of a set partition
(the letters with indices in `S` and the others). Both are instances of the following. For a
predicate `p` on letters, a word is `p`-sorted (`KeySorted p`) if it is sorted by the key
`2i + [p([ic])]` of its letters `[ic]`, that is, its low indices weakly increase and, among the
letters with the same low index, those satisfying `p` come last. For a `p`-sorted word `m` of
`𝓗_{k,n}`, `m = m'' m'` in `E_n`, where `m''` and `m'` are the subwords of the letters without
and with `p` (`mono_eq_split`): letters with different low indices and different high indices
commute. Conversely, `m` is recovered from `m''` and `m'` by merging (`splitMerge`).
-/

namespace FKNonneg

open FKAlg
open scoped List

variable {n : ℕ}

/-! ### Commuting letters -/

/-- Two letters with four distinct indices. -/
def Disjoint4 (a b : Gen n) : Prop :=
  a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2

theorem gen_commute (R : Type*) [CommRing R] {a b : Gen n} (h : Disjoint4 a b) :
    Commute (gen R a) (gen R b) := by
  have := RingQuot.mkAlgHom_rel R (FKRel.comm (R := R) a b h)
  rw [map_mul, map_mul] at this
  exact this

theorem mono_commute (R : Type*) [CommRing R] {u v : List (Gen n)}
    (h : ∀ a ∈ u, ∀ b ∈ v, Disjoint4 a b) : Commute (mono R u) (mono R v) := by
  unfold mono
  refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  exact gen_commute R (h a ha b hb)

/-! ### Words of `𝓗_{k,n}` -/

theorem IsHWord.sublist {k : ℕ} {w w' : List (Gen n)} (hw : IsHWord k w) (h : w' <+ w) :
    IsHWord k w' :=
  ⟨fun a ha => hw.1 a (h.subset ha), hw.2.1.sublist (h.map _), hw.2.2.sublist (h.map _)⟩

theorem IsHWord.filter {k : ℕ} {w : List (Gen n)} (hw : IsHWord k w) (q : Gen n → Bool) :
    IsHWord k (w.filter q) :=
  hw.sublist (List.filter_sublist)

/-- Two letters of a word of `𝓗_{k,n}` with different low indices have four distinct indices. -/
theorem IsHWord.disjoint4 {k : ℕ} {w : List (Gen n)} (hw : IsHWord k w) {a b : Gen n}
    (hab : [a, b] <+ w) (hlow : a.1.1 ≠ b.1.1) : Disjoint4 a b := by
  have ha := hw.1 a (hab.subset (by simp))
  have hb := hw.1 b (hab.subset (by simp))
  have hhigh : a.1.2 ≠ b.1.2 := by
    have := hw.2.2.sublist (hab.map fun a => a.1.2)
    simpa using this
  refine ⟨hlow, ?_, ?_, hhigh⟩
  · intro e; have := congrArg Fin.val e; omega
  · intro e; have := congrArg Fin.val e; omega

/-! ### Sorting by a predicate -/

/-- The key `2i + [p a]` of a letter `a = [ic]`. -/
def splitKey (p : Gen n → Bool) (a : Gen n) : ℕ := 2 * (a.1.1 : ℕ) + (if p a then 1 else 0)

/-- `w` is sorted by `splitKey p`: its low indices weakly increase, and among letters with the
same low index those with `p` come last. -/
def KeySorted (p : Gen n → Bool) (w : List (Gen n)) : Prop :=
  w.Pairwise fun a b => splitKey p a ≤ splitKey p b

/-- Merging two lists by `splitKey p`. -/
def splitMerge (p : Gen n → Bool) (x y : List (Gen n)) : List (Gen n) :=
  List.merge x y fun a b => decide (splitKey p a ≤ splitKey p b)

theorem keySorted_iff (p : Gen n → Bool) {w : List (Gen n)}
    (hw : (w.map fun a => a.1.1).Pairwise (· ≤ ·)) :
    KeySorted p w ↔ w.Pairwise fun a b => a.1.1 = b.1.1 → p a → p b := by
  rw [List.pairwise_map] at hw
  constructor
  · intro h
    refine h.imp fun {a b} hab heq hpa => ?_
    unfold splitKey at hab
    rw [heq] at hab
    by_contra hpb
    simp [hpa, hpb] at hab
  · intro h
    refine (hw.and h).imp fun {a b} ⟨hle, himp⟩ => ?_
    unfold splitKey
    rcases lt_or_eq_of_le hle with hlt | heq
    · have : (a.1.1 : ℕ) < b.1.1 := hlt
      split_ifs <;> omega
    · have := himp heq
      rw [heq]
      split_ifs <;> simp_all

theorem KeySorted.lows {p : Gen n → Bool} {w : List (Gen n)} (h : KeySorted p w) :
    (w.map fun a => a.1.1).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  refine h.imp fun {a b} hab => ?_
  unfold splitKey at hab
  show (a.1.1 : ℕ) ≤ b.1.1
  split_ifs at hab <;> omega

/-- The letters with `p` before a letter without `p` in a `p`-sorted word have a smaller low
index. -/
theorem KeySorted.lt_of_sublist {p : Gen n → Bool} {w : List (Gen n)} (h : KeySorted p w)
    {a b : Gen n} (hab : [a, b] <+ w) (ha : p a = true) (hb : p b = false) :
    (a.1.1 : ℕ) < b.1.1 := by
  have hk := (List.pairwise_iff_forall_sublist.mp h) hab
  unfold splitKey at hk
  simp only [ha, hb, ite_true, Bool.false_eq_true, ite_false] at hk
  omega

/-- A `p`-sorted word is the merge of its subwords without and with `p`. -/
theorem splitMerge_filter (p : Gen n → Bool) {w : List (Gen n)} (h : KeySorted p w) :
    splitMerge p (w.filter fun a => !p a) (w.filter p) = w := by
  induction w with
  | nil => simp [splitMerge]
  | cons a t ih =>
    have ht : KeySorted p t := (List.pairwise_cons.mp h).2
    have hat : ∀ b ∈ t, splitKey p a ≤ splitKey p b := (List.pairwise_cons.mp h).1
    have ih := ih ht
    unfold splitMerge at ih ⊢
    cases hpa : p a
    · rw [List.filter_cons_of_pos (by simp [hpa]), List.filter_cons_of_neg (by simp [hpa])]
      cases hY : t.filter p with
      | nil =>
        rw [hY] at ih
        simp only [List.merge_right] at ih ⊢
        rw [ih]
      | cons b Y =>
        have hb : b ∈ t := (List.mem_filter.mp (hY ▸ List.mem_cons_self)).1
        rw [List.cons_merge_cons_pos _ _ _ (by simpa using hat b hb), ← hY, ih]
    · rw [List.filter_cons_of_neg (by simp [hpa]), List.filter_cons_of_pos (by simp [hpa])]
      cases hX : t.filter fun a => !p a with
      | nil =>
        rw [hX] at ih
        simp only [List.nil_merge] at ih ⊢
        rw [ih]
      | cons b X =>
        have hb := List.mem_filter.mp (hX ▸ List.mem_cons_self)
        have hpb : p b = false := by simpa using hb.2
        have hlt := hat b hb.1
        have hnot : ¬ (decide (splitKey p b ≤ splitKey p a) = true) := by
          unfold splitKey at hlt ⊢
          simp only [hpa, hpb, ite_true, Bool.false_eq_true, ite_false] at hlt ⊢
          simp only [decide_eq_true_eq, not_le]
          omega
        rw [List.cons_merge_cons_neg (fun a b => decide (splitKey p a ≤ splitKey p b)) _ _ hnot,
          ← hX, ih]

theorem filter_splitMerge (p : Gen n → Bool) {x y : List (Gen n)}
    (hx : ∀ a ∈ x, p a = false) (hy : ∀ a ∈ y, p a = true) :
    (splitMerge p x y).filter p = y ∧ (splitMerge p x y).filter (fun a => !p a) = x := by
  unfold splitMerge
  induction x generalizing y with
  | nil =>
    simp only [List.nil_merge]
    exact ⟨List.filter_eq_self.mpr hy, List.filter_eq_nil_iff.mpr fun a ha => by simp [hy a ha]⟩
  | cons a x ihx =>
    induction y with
    | nil =>
      simp only [List.merge_right]
      exact ⟨List.filter_eq_nil_iff.mpr fun b hb => by simp [hx b hb],
        List.filter_eq_self.mpr fun b hb => by simp [hx b hb]⟩
    | cons b y ihy =>
      have hpa := hx a List.mem_cons_self
      have hpb := hy b List.mem_cons_self
      rw [List.cons_merge_cons]
      split
      · have := ihx (fun c hc => hx c (List.mem_cons_of_mem a hc)) (y := b :: y) hy
        simp only [List.filter_cons, hpa, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        exact ⟨this.1, by rw [this.2]⟩
      · have := ihy (fun c hc => hy c (List.mem_cons_of_mem b hc))
        simp only [List.filter_cons, hpb, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
        exact ⟨by rw [this.1], this.2⟩

theorem splitMerge_perm (p : Gen n → Bool) (x y : List (Gen n)) :
    (splitMerge p x y).Perm (x ++ y) :=
  List.merge_perm_append _

theorem keySorted_splitMerge (p : Gen n → Bool) {x y : List (Gen n)}
    (hxl : (x.map fun a => a.1.1).Pairwise (· ≤ ·)) (hyl : (y.map fun a => a.1.1).Pairwise (· ≤ ·))
    (hx : ∀ a ∈ x, p a = false) (hy : ∀ a ∈ y, p a = true) :
    KeySorted p (splitMerge p x y) := by
  have hx' : x.Pairwise fun a b => decide (splitKey p a ≤ splitKey p b) = true := by
    rw [List.pairwise_map] at hxl
    refine List.Pairwise.imp_of_mem ?_ hxl
    intro a b ha hb hab
    have : (a.1.1 : ℕ) ≤ b.1.1 := hab
    simp only [splitKey, hx a ha, hx b hb, decide_eq_true_eq]
    omega
  have hy' : y.Pairwise fun a b => decide (splitKey p a ≤ splitKey p b) = true := by
    rw [List.pairwise_map] at hyl
    refine List.Pairwise.imp_of_mem ?_ hyl
    intro a b ha hb hab
    have : (a.1.1 : ℕ) ≤ b.1.1 := hab
    simp only [splitKey, hy a ha, hy b hb, decide_eq_true_eq]
    omega
  have := List.pairwise_merge (le := fun a b => decide (splitKey p a ≤ splitKey p b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) x y hx' hy'
  unfold KeySorted splitMerge
  exact this.imp fun h => by simpa using h

/-- The merge of two words of `𝓗_{k,n}` without common high indices, one without and one with
`p`, is a `p`-sorted word of `𝓗_{k,n}`. -/
theorem isHWord_splitMerge (p : Gen n → Bool) {k : ℕ} {x y : List (Gen n)} (hxw : IsHWord k x)
    (hyw : IsHWord k y) (hdisj : ∀ a ∈ x, ∀ b ∈ y, a.1.2 ≠ b.1.2)
    (hx : ∀ a ∈ x, p a = false) (hy : ∀ a ∈ y, p a = true) :
    IsHWord k (splitMerge p x y) ∧ KeySorted p (splitMerge p x y) := by
  have hs := keySorted_splitMerge p hxw.2.1 hyw.2.1 hx hy
  have hperm := splitMerge_perm p x y
  refine ⟨⟨fun a ha => ?_, hs.lows, ?_⟩, hs⟩
  · rcases List.mem_append.mp (hperm.subset ha) with h | h
    · exact hxw.1 a h
    · exact hyw.1 a h
  · refine (hperm.map fun a => a.1.2).nodup_iff.mpr ?_
    rw [List.map_append, List.nodup_append]
    refine ⟨hxw.2.2, hyw.2.2, ?_⟩
    intro c hc d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
    exact hdisj a ha b hb

/-- A `p`-sorted word `m` of `𝓗_{k,n}` is `m'' m'` in `E_n`, where `m''` and `m'` are its
subwords of the letters without and with `p`. -/
theorem mono_eq_split (R : Type*) [CommRing R] (p : Gen n → Bool) {k : ℕ} {w : List (Gen n)}
    (hw : IsHWord k w) (h : KeySorted p w) :
    mono R w = mono R (w.filter fun a => !p a) * mono R (w.filter p) := by
  induction w with
  | nil => simp [mono_nil]
  | cons a t ih =>
    have ht : KeySorted p t := (List.pairwise_cons.mp h).2
    have htw : IsHWord k t := hw.sublist (List.sublist_cons_self a t)
    have ih := ih htw ht
    cases hpa : p a
    · rw [List.filter_cons_of_pos (by simp [hpa]), List.filter_cons_of_neg (by simp [hpa]),
        mono_cons, mono_cons, ih, mul_assoc]
    · rw [List.filter_cons_of_neg (by simp [hpa]), List.filter_cons_of_pos (by simp [hpa]),
        mono_cons, mono_cons, ih, ← mul_assoc, ← mul_assoc]
      congr 1
      have hc : Commute (mono R [a]) (mono R (t.filter fun a => !p a)) := by
        refine mono_commute R fun a' ha' b hb => ?_
        rw [List.mem_singleton] at ha'
        subst ha'
        have hb' := List.mem_filter.mp hb
        have hab : [a', b] <+ a' :: t :=
          List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hb'.1)
        exact hw.disjoint4 hab (fun e => by
          have := h.lt_of_sublist hab hpa (by simpa using hb'.2)
          rw [e] at this; omega)
      have hm : mono R [a] = gen R a := by simp [mono]
      rw [hm] at hc
      exact hc.eq

end FKNonneg
