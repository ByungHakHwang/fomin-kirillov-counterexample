import FKNonneg.Appendix.Split

/-!
# Closed sets of high indices and the decomposition (A.1)

For a pair `(m₁, m₂)` of words of `𝓗_{k,n}`, a set `V` of high indices is closed if, for every
low index `i`, the letters `[ic]` with `c ∈ V` form a final segment of the block of `i` in `m₁`
and an initial segment of the block of `i` in `m₂`. Lean phrases this with arrows
(`Arrow`): `c → c'` if, for some low index `i`, the letter `[ic']` comes after `[ic]` in `m₁` or
before `[ic]` in `m₂`; a set is closed if it is closed under arrows (`IsClosedFor`), and the
closure of a set `S` is the set of indices reached from `S` along arrows (`arrowClosure`). It is
the smallest closed set containing `S`.

For a closed set `V`, the subwords `m₁'`, `m₂'` of the letters `[ic]` with `c ∈ V` (`inner`) and
the subwords `m₁''`, `m₂''` of the other letters (`outer`) satisfy (A.1),
`m₁ = m₁'' m₁'` and `m₂ = m₂' m₂''` in `E_n` (`mono_closed`), and `(m₁, m₂) ↦ (outer, inner)` is a
bijection from the pairs for which `V` is closed onto the pairs of pairs of words of `𝓗_{k,n}` with
all high indices outside `V`, respectively in `V` (`sum_closed_decomp`). A subset of `V` is closed
for `(m₁', m₂')` if and only if it is closed for `(m₁, m₂)`, and closures of subsets of `V` agree
(`arrowClosure_inner`).
-/

namespace FKNonneg

open FKAlg
open scoped List Classical

variable {n : ℕ}

/-! ### Pairs, occurrences and arrows -/

/-- A pair of words `(m₁, m₂)`. -/
abbrev WPair (n : ℕ) := List (Gen n) × List (Gen n)

/-- The high indices `c₁, …, c_r` of a word `[i₁c₁] ⋯ [i_rc_r]`. -/
def highs (w : List (Gen n)) : List (Fin n) := w.map fun a => a.1.2

/-- The set of high indices occurring in `m₁ m₂`. -/
def highSet (p : WPair n) : Finset (Fin n) := (highs p.1 ++ highs p.2).toFinset

/-- The set of high indices occurring once in `m₁ m₂` (for words of `𝓗_{k,n}`, an index occurs
at most once in each word). -/
noncomputable def onceSet (p : WPair n) : Finset (Fin n) :=
  (highSet p).filter fun c => (c ∈ highs p.1 ∧ c ∉ highs p.2) ∨ (c ∉ highs p.1 ∧ c ∈ highs p.2)

theorem mem_highs {w : List (Gen n)} {c : Fin n} : c ∈ highs w ↔ ∃ a ∈ w, a.1.2 = c := by
  simp [highs]

theorem mem_highSet {p : WPair n} {c : Fin n} : c ∈ highSet p ↔ c ∈ highs p.1 ∨ c ∈ highs p.2 := by
  simp [highSet]

theorem mem_onceSet {p : WPair n} {c : Fin n} :
    c ∈ onceSet p ↔ (c ∈ highs p.1 ∧ c ∉ highs p.2) ∨ (c ∉ highs p.1 ∧ c ∈ highs p.2) := by
  simp only [onceSet, Finset.mem_filter, mem_highSet]
  tauto

theorem onceSet_subset_highSet (p : WPair n) : onceSet p ⊆ highSet p :=
  Finset.filter_subset _ _

/-- The arrow relation of a pair: `c → c'` if, for some low index `i`, `[ic']` comes after `[ic]`
in `m₁` or before `[ic]` in `m₂`. -/
def Arrow (p : WPair n) (c c' : Fin n) : Prop :=
  (∃ a b, [a, b] <+ p.1 ∧ a.1.1 = b.1.1 ∧ a.1.2 = c ∧ b.1.2 = c') ∨
  (∃ a b, [a, b] <+ p.2 ∧ a.1.1 = b.1.1 ∧ b.1.2 = c ∧ a.1.2 = c')

/-- A set of indices is closed for the pair if it is closed under arrows. -/
def IsClosedFor (p : WPair n) (V : Finset (Fin n)) : Prop :=
  ∀ c c', Arrow p c c' → c ∈ V → c' ∈ V

/-- The closure of `S`: the indices that can be reached from `S` along arrows. -/
noncomputable def arrowClosure (p : WPair n) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun c' => ∃ c ∈ S, Relation.ReflTransGen (Arrow p) c c'

theorem mem_arrowClosure {p : WPair n} {S : Finset (Fin n)} {c' : Fin n} :
    c' ∈ arrowClosure p S ↔ ∃ c ∈ S, Relation.ReflTransGen (Arrow p) c c' := by
  simp [arrowClosure]

theorem subset_arrowClosure (p : WPair n) (S : Finset (Fin n)) : S ⊆ arrowClosure p S :=
  fun c hc => mem_arrowClosure.mpr ⟨c, hc, Relation.ReflTransGen.refl⟩

theorem arrowClosure_isClosedFor (p : WPair n) (S : Finset (Fin n)) :
    IsClosedFor p (arrowClosure p S) := by
  intro c c' h hc
  obtain ⟨d, hd, hdc⟩ := mem_arrowClosure.mp hc
  exact mem_arrowClosure.mpr ⟨d, hd, hdc.tail h⟩

theorem IsClosedFor.reflTransGen {p : WPair n} {V : Finset (Fin n)} (hV : IsClosedFor p V)
    {c c' : Fin n} (h : Relation.ReflTransGen (Arrow p) c c') (hc : c ∈ V) : c' ∈ V := by
  induction h with
  | refl => exact hc
  | tail _ hab ih => exact hV _ _ hab ih

/-- The closure is the smallest closed set containing `S`. -/
theorem arrowClosure_subset {p : WPair n} {S V : Finset (Fin n)} (hSV : S ⊆ V)
    (hV : IsClosedFor p V) : arrowClosure p S ⊆ V := by
  intro c' hc'
  obtain ⟨c, hc, h⟩ := mem_arrowClosure.mp hc'
  exact hV.reflTransGen h (hSV hc)

theorem arrowClosure_mono (p : WPair n) {S S' : Finset (Fin n)} (h : S ⊆ S') :
    arrowClosure p S ⊆ arrowClosure p S' := by
  intro c' hc'
  obtain ⟨c, hc, hcc⟩ := mem_arrowClosure.mp hc'
  exact mem_arrowClosure.mpr ⟨c, h hc, hcc⟩

/-- Arrows end at occurring high indices. -/
theorem Arrow.mem_highSet {p : WPair n} {c c' : Fin n} (h : Arrow p c c') : c' ∈ highSet p := by
  rw [FKNonneg.mem_highSet]
  rcases h with ⟨a, b, hab, -, -, rfl⟩ | ⟨a, b, hab, -, -, rfl⟩
  · exact Or.inl (mem_highs.mpr ⟨b, hab.subset (by simp), rfl⟩)
  · exact Or.inr (mem_highs.mpr ⟨a, hab.subset (by simp), rfl⟩)

theorem arrowClosure_subset_union (p : WPair n) (S : Finset (Fin n)) :
    arrowClosure p S ⊆ S ∪ highSet p := by
  refine arrowClosure_subset Finset.subset_union_left ?_
  intro c c' h _
  exact Finset.mem_union_right _ h.mem_highSet

theorem arrowClosure_subset_highSet {p : WPair n} {S : Finset (Fin n)} (h : S ⊆ highSet p) :
    arrowClosure p S ⊆ highSet p :=
  (arrowClosure_subset_union p S).trans (Finset.union_subset h le_rfl)

/-- The free high indices of a pair: the indices `c` occurring once such that the closure of
`{c}` contains no other index occurring once. -/
noncomputable def freeSet (p : WPair n) : Finset (Fin n) :=
  (onceSet p).filter fun c => ∀ c' ∈ onceSet p, c' ∈ arrowClosure p {c} → c' = c

theorem mem_freeSet {p : WPair n} {c : Fin n} :
    c ∈ freeSet p ↔ c ∈ onceSet p ∧ ∀ c' ∈ onceSet p, c' ∈ arrowClosure p {c} → c' = c := by
  simp [freeSet]

/-! ### Closed sets and sorted words -/

/-- The predicate `c ∈ V` on letters `[ic]`. -/
def inV (V : Finset (Fin n)) (a : Gen n) : Bool := decide (a.1.2 ∈ V)

/-- The predicate `c ∉ V` on letters `[ic]`. -/
def outV (V : Finset (Fin n)) (a : Gen n) : Bool := decide (a.1.2 ∉ V)

theorem not_inV (V : Finset (Fin n)) : (fun a => !inV V a) = outV V := by
  funext a; simp [inV, outV]

theorem not_outV (V : Finset (Fin n)) : (fun a => !outV V a) = inV V := by
  funext a; simp [inV, outV]

/-- For words of `𝓗_{k,n}`, `V` is closed if and only if `m₁` is sorted with the letters of `V`
last in each block and `m₂` with the letters of `V` first in each block. -/
theorem isClosedFor_iff {k : ℕ} {p : WPair n} (h1 : IsHWord k p.1) (h2 : IsHWord k p.2)
    (V : Finset (Fin n)) :
    IsClosedFor p V ↔ KeySorted (inV V) p.1 ∧ KeySorted (outV V) p.2 := by
  rw [keySorted_iff _ h1.2.1, keySorted_iff _ h2.2.1, List.pairwise_iff_forall_sublist,
    List.pairwise_iff_forall_sublist]
  constructor
  · intro hV
    refine ⟨fun {a b} hab heq ha => ?_, fun {a b} hab heq ha => ?_⟩
    · simp only [inV, decide_eq_true_eq] at ha ⊢
      exact hV _ _ (Or.inl ⟨a, b, hab, heq, rfl, rfl⟩) ha
    · simp only [outV, decide_eq_true_eq] at ha ⊢
      exact fun hb => ha (hV _ _ (Or.inr ⟨a, b, hab, heq, rfl, rfl⟩) hb)
  · rintro ⟨hs1, hs2⟩ c c' (⟨a, b, hab, heq, rfl, rfl⟩ | ⟨a, b, hab, heq, rfl, rfl⟩) hc
    · have := hs1 hab heq (by simpa [inV] using hc)
      simpa [inV] using this
    · by_contra ha
      have := hs2 hab heq (by simpa [outV] using ha)
      simp [outV] at this
      exact this hc

/-! ### The words of `𝓗_{k,n}` -/

/-- All words of `𝓗_{k,n}`, of every length. -/
noncomputable def HWords (n k : ℕ) : Finset (List (Gen n)) :=
  (Finset.range (n + 1)).biUnion (HSet n k)

theorem mem_HWords {k : ℕ} {w : List (Gen n)} : w ∈ HWords n k ↔ IsHWord k w := by
  simp only [HWords, Finset.mem_biUnion, Finset.mem_range, mem_HSet]
  constructor
  · rintro ⟨_, _, _, h⟩; exact h
  · intro h; exact ⟨w.length, by have := h.length_le; omega, rfl, h⟩

/-- All pairs of words of `𝓗_{k,n}`. -/
noncomputable def HPairs (n k : ℕ) : Finset (WPair n) := HWords n k ×ˢ HWords n k

theorem mem_HPairs {k : ℕ} {p : WPair n} : p ∈ HPairs n k ↔ IsHWord k p.1 ∧ IsHWord k p.2 := by
  simp [HPairs, mem_HWords]

/-! ### The inner and outer parts of a pair -/

/-- `(m₁', m₂')`: the letters `[ic]` with `c ∈ V`. -/
def inner (V : Finset (Fin n)) (p : WPair n) : WPair n := (p.1.filter (inV V), p.2.filter (inV V))

/-- `(m₁'', m₂'')`: the letters `[ic]` with `c ∉ V`. -/
def outer (V : Finset (Fin n)) (p : WPair n) : WPair n :=
  (p.1.filter (outV V), p.2.filter (outV V))

theorem mem_highs_filter_inV {V : Finset (Fin n)} {w : List (Gen n)} {c : Fin n} :
    c ∈ highs (w.filter (inV V)) ↔ c ∈ highs w ∧ c ∈ V := by
  simp only [mem_highs, List.mem_filter, inV, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, hV⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hV⟩
  · rintro ⟨⟨a, ha, rfl⟩, hV⟩; exact ⟨a, ⟨ha, hV⟩, rfl⟩

theorem mem_highs_filter_outV {V : Finset (Fin n)} {w : List (Gen n)} {c : Fin n} :
    c ∈ highs (w.filter (outV V)) ↔ c ∈ highs w ∧ c ∉ V := by
  simp only [mem_highs, List.mem_filter, outV, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, hV⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hV⟩
  · rintro ⟨⟨a, ha, rfl⟩, hV⟩; exact ⟨a, ⟨ha, hV⟩, rfl⟩

theorem mem_highSet_inner {V : Finset (Fin n)} {p : WPair n} {c : Fin n} :
    c ∈ highSet (inner V p) ↔ c ∈ highSet p ∧ c ∈ V := by
  simp only [mem_highSet, inner, mem_highs_filter_inV]; tauto

theorem mem_highSet_outer {V : Finset (Fin n)} {p : WPair n} {c : Fin n} :
    c ∈ highSet (outer V p) ↔ c ∈ highSet p ∧ c ∉ V := by
  simp only [mem_highSet, outer, mem_highs_filter_outV]; tauto

theorem mem_onceSet_inner {V : Finset (Fin n)} {p : WPair n} {c : Fin n} :
    c ∈ onceSet (inner V p) ↔ c ∈ onceSet p ∧ c ∈ V := by
  simp only [mem_onceSet, inner, mem_highs_filter_inV]; tauto

theorem mem_onceSet_outer {V : Finset (Fin n)} {p : WPair n} {c : Fin n} :
    c ∈ onceSet (outer V p) ↔ c ∈ onceSet p ∧ c ∉ V := by
  simp only [mem_onceSet, outer, mem_highs_filter_outV]; tauto

/-- Arrows of `(m₁', m₂')` are arrows of `(m₁, m₂)`. -/
theorem Arrow.of_inner {V : Finset (Fin n)} {p : WPair n} {c c' : Fin n}
    (h : Arrow (inner V p) c c') : Arrow p c c' := by
  rcases h with ⟨a, b, hab, h1, h2, h3⟩ | ⟨a, b, hab, h1, h2, h3⟩
  · exact Or.inl ⟨a, b, hab.trans List.filter_sublist, h1, h2, h3⟩
  · exact Or.inr ⟨a, b, hab.trans List.filter_sublist, h1, h2, h3⟩

/-- For a closed set `V`, arrows of `(m₁, m₂)` starting in `V` are arrows of `(m₁', m₂')`. -/
theorem Arrow.to_inner {V : Finset (Fin n)} {p : WPair n} (hV : IsClosedFor p V) {c c' : Fin n}
    (h : Arrow p c c') (hc : c ∈ V) : Arrow (inner V p) c c' := by
  have hc' := hV c c' h hc
  rcases h with ⟨a, b, hab, h1, rfl, rfl⟩ | ⟨a, b, hab, h1, rfl, rfl⟩
  · refine Or.inl ⟨a, b, ?_, h1, rfl, rfl⟩
    have := hab.filter (inV V)
    simpa [inner, inV, hc, hc'] using this
  · refine Or.inr ⟨a, b, ?_, h1, rfl, rfl⟩
    have := hab.filter (inV V)
    simpa [inner, inV, hc, hc'] using this

/-- For a closed set `V`, closures of subsets of `V` are the same for `(m₁, m₂)` and for
`(m₁', m₂')`. -/
theorem arrowClosure_inner {V : Finset (Fin n)} {p : WPair n} (hV : IsClosedFor p V)
    {S : Finset (Fin n)} (hS : S ⊆ V) : arrowClosure (inner V p) S = arrowClosure p S := by
  ext c'
  simp only [mem_arrowClosure]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.tail hab.of_inner
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    have key : ∀ d, Relation.ReflTransGen (Arrow p) c d →
        d ∈ V ∧ Relation.ReflTransGen (Arrow (inner V p)) c d := by
      intro d hd
      induction hd with
      | refl => exact ⟨hS hc, Relation.ReflTransGen.refl⟩
      | tail _ hab ih => exact ⟨hV _ _ hab ih.1, ih.2.tail (hab.to_inner hV ih.1)⟩
    exact (key c' h).2

/-- A subset of `V` is closed for `(m₁', m₂')` if and only if it is closed for `(m₁, m₂)`. -/
theorem isClosedFor_inner_iff {V W : Finset (Fin n)} {p : WPair n} (hV : IsClosedFor p V)
    (hW : W ⊆ V) : IsClosedFor (inner V p) W ↔ IsClosedFor p W := by
  constructor
  · intro h c c' hcc hc
    exact h c c' (hcc.to_inner hV (hW hc)) hc
  · intro h c c' hcc hc
    exact h c c' hcc.of_inner hc

/-! ### The decomposition (A.1) -/

/-- (A.1): if `V` is closed for `(m₁, m₂)`, then `m₁ = m₁'' m₁'` and `m₂ = m₂' m₂''` in `E_n`. -/
theorem mono_split_of_closed (R : Type*) [CommRing R] {k : ℕ} {V : Finset (Fin n)} {p : WPair n}
    (h1 : IsHWord k p.1) (h2 : IsHWord k p.2) (hV : IsClosedFor p V) :
    mono R p.1 = mono R (outer V p).1 * mono R (inner V p).1 ∧
      mono R p.2 = mono R (inner V p).2 * mono R (outer V p).2 := by
  obtain ⟨s1, s2⟩ := (isClosedFor_iff h1 h2 V).mp hV
  rw [mono_eq_split R (inV V) h1 s1, mono_eq_split R (outV V) h2 s2, not_inV, not_outV]
  exact ⟨rfl, rfl⟩

/-- (A.1): if `V` is closed for `(m₁, m₂)`, then `m₁ m₂ = m₁'' (m₁' m₂') m₂''` in `E_n`. -/
theorem mono_closed (R : Type*) [CommRing R] {k : ℕ} {V : Finset (Fin n)} {p : WPair n}
    (h1 : IsHWord k p.1) (h2 : IsHWord k p.2) (hV : IsClosedFor p V) :
    mono R p.1 * mono R p.2 =
      mono R (outer V p).1 * (mono R (inner V p).1 * mono R (inner V p).2) *
        mono R (outer V p).2 := by
  obtain ⟨e1, e2⟩ := mono_split_of_closed R h1 h2 hV
  rw [e1, e2]
  simp only [mul_assoc]

/-- Merging back: the outer and inner parts of the merged pair are the given pairs. -/
theorem outer_inner_merge {V : Finset (Fin n)} {x y : WPair n} (hx1 : ∀ c ∈ highs x.1, c ∉ V)
    (hx2 : ∀ c ∈ highs x.2, c ∉ V) (hy1 : ∀ c ∈ highs y.1, c ∈ V)
    (hy2 : ∀ c ∈ highs y.2, c ∈ V) :
    outer V (splitMerge (inV V) x.1 y.1, splitMerge (outV V) y.2 x.2) = x ∧
      inner V (splitMerge (inV V) x.1 y.1, splitMerge (outV V) y.2 x.2) = y := by
  have a1 : ∀ a ∈ x.1, inV V a = false := fun a ha => by
    simpa [inV] using hx1 _ (mem_highs.mpr ⟨a, ha, rfl⟩)
  have b1 : ∀ a ∈ y.1, inV V a = true := fun a ha => by
    simpa [inV] using hy1 _ (mem_highs.mpr ⟨a, ha, rfl⟩)
  have a2 : ∀ a ∈ y.2, outV V a = false := fun a ha => by
    simpa [outV] using hy2 _ (mem_highs.mpr ⟨a, ha, rfl⟩)
  have b2 : ∀ a ∈ x.2, outV V a = true := fun a ha => by
    simpa [outV] using hx2 _ (mem_highs.mpr ⟨a, ha, rfl⟩)
  obtain ⟨f1, g1⟩ := filter_splitMerge (inV V) a1 b1
  obtain ⟨f2, g2⟩ := filter_splitMerge (outV V) a2 b2
  rw [not_inV] at g1
  rw [not_outV] at g2
  exact ⟨Prod.ext g1 f2, Prod.ext f1 g2⟩

/-- The pairs for which `V` is closed correspond to the pairs `(outer, inner)` of pairs of words
of `𝓗_{k,n}` with all high indices outside `V`, respectively in `V`. -/
theorem sum_closed_decomp {M : Type*} [AddCommMonoid M] (k : ℕ) (V : Finset (Fin n))
    (A B : WPair n → Prop) (F : WPair n → WPair n → M) :
    ∑ p ∈ (HPairs n k).filter (fun p => IsClosedFor p V ∧ A (outer V p) ∧ B (inner V p)),
        F (outer V p) (inner V p) =
      ∑ x ∈ (HPairs n k).filter (fun x => (∀ c ∈ highs x.1, c ∉ V) ∧
          (∀ c ∈ highs x.2, c ∉ V) ∧ A x),
        ∑ y ∈ (HPairs n k).filter (fun y => (∀ c ∈ highs y.1, c ∈ V) ∧
          (∀ c ∈ highs y.2, c ∈ V) ∧ B y), F x y := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (outer V p, inner V p))
    (fun z => (splitMerge (inV V) z.1.1 z.2.1, splitMerge (outV V) z.2.2 z.1.2)) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro p hp
    simp only [Finset.mem_filter, mem_HPairs] at hp
    obtain ⟨⟨h1, h2⟩, -, hA, hB⟩ := hp
    simp only [Finset.mem_product, Finset.mem_filter, mem_HPairs]
    refine ⟨⟨⟨h1.filter _, h2.filter _⟩, fun c hc => (mem_highs_filter_outV.mp hc).2,
      fun c hc => (mem_highs_filter_outV.mp hc).2, hA⟩,
      ⟨⟨h1.filter _, h2.filter _⟩, fun c hc => (mem_highs_filter_inV.mp hc).2,
      fun c hc => (mem_highs_filter_inV.mp hc).2, hB⟩⟩
  · rintro ⟨x, y⟩ hz
    simp only [Finset.mem_product, Finset.mem_filter, mem_HPairs] at hz
    obtain ⟨⟨⟨hx1, hx2⟩, hxV1, hxV2, hA⟩, ⟨⟨hy1, hy2⟩, hyV1, hyV2, hB⟩⟩ := hz
    have hd : ∀ (u v : List (Gen n)), (∀ c ∈ highs u, c ∉ V) → (∀ c ∈ highs v, c ∈ V) →
        ∀ a ∈ u, ∀ b ∈ v, a.1.2 ≠ b.1.2 := by
      intro u v hu hv a ha b hb e
      exact hu _ (mem_highs.mpr ⟨a, ha, rfl⟩) (e ▸ hv _ (mem_highs.mpr ⟨b, hb, rfl⟩))
    obtain ⟨m1, s1⟩ := isHWord_splitMerge (inV V) hx1 hy1 (hd _ _ hxV1 hyV1)
      (fun a ha => by simpa [inV] using hxV1 _ (mem_highs.mpr ⟨a, ha, rfl⟩))
      (fun a ha => by simpa [inV] using hyV1 _ (mem_highs.mpr ⟨a, ha, rfl⟩))
    obtain ⟨m2, s2⟩ := isHWord_splitMerge (outV V) hy2 hx2
      (fun a ha b hb e => hd _ _ hxV2 hyV2 b hb a ha e.symm)
      (fun a ha => by simpa [outV] using hyV2 _ (mem_highs.mpr ⟨a, ha, rfl⟩))
      (fun a ha => by simpa [outV] using hxV2 _ (mem_highs.mpr ⟨a, ha, rfl⟩))
    obtain ⟨ho, hi⟩ := outer_inner_merge (x := x) (y := y) hxV1 hxV2 hyV1 hyV2
    simp only [Finset.mem_filter, mem_HPairs]
    refine ⟨⟨m1, m2⟩, (isClosedFor_iff m1 m2 V).mpr ⟨s1, s2⟩, ?_, ?_⟩
    · rw [ho]; exact hA
    · rw [hi]; exact hB
  · intro p hp
    simp only [Finset.mem_filter, mem_HPairs] at hp
    obtain ⟨⟨h1, h2⟩, hV, -, -⟩ := hp
    obtain ⟨s1, s2⟩ := (isClosedFor_iff h1 h2 V).mp hV
    have e1 := splitMerge_filter (inV V) s1
    have e2 := splitMerge_filter (outV V) s2
    rw [not_inV] at e1
    rw [not_outV] at e2
    simp only [outer, inner]
    rw [e1, e2]
  · rintro ⟨x, y⟩ hz
    simp only [Finset.mem_product, Finset.mem_filter, mem_HPairs] at hz
    obtain ⟨⟨-, hxV1, hxV2, -⟩, ⟨-, hyV1, hyV2, -⟩⟩ := hz
    obtain ⟨ho, hi⟩ := outer_inner_merge (x := x) (y := y) hxV1 hxV2 hyV1 hyV2
    simp only [ho, hi]

end FKNonneg
