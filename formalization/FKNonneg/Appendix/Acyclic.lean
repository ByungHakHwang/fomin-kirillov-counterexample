import FKNonneg.Appendix.Closure

/-!
# Arrows have no cycles, and free high indices exist

This file proves the last step of the proof of Lemma A.3. Let `(m₁, m₂)` be a pair of words of
`𝓗_{k,n}` such that `m₁ m₂` is connected and has degree `n - 1`. Then `Γ(m₁ m₂)` is a tree, and
the `n - 1` letters of `m₁ m₂` give distinct edges (`isTree_of_isConn`). There is no cycle
`c₁ → c₂ → ⋯ → c_t → c₁` of arrows (`not_transGen_arrow`), so reachability along arrows is a
partial order on the high indices. Hence, if some high index occurs once, then some high index is
free for the pair (`freeSet_nonempty`).

The paper rules out a cycle of arrows by turning a shortest cycle into a closed walk in the tree
`Γ(m₁ m₂)` that never traverses an edge and then the same edge back. The proof here uses the
depth in the tree instead, that is, the distance from a fixed root. Let `c` be an index of maximal
depth on a cycle, and let `e → c` and `c → d` be the arrows of the cycle into and out of `c`,
coming from letters `[ic]` and `[jc]`. Neither `e` nor `d` is deeper than `c`, so `i` and `j` are
both the neighbour of `c` on the path to the root, and `i = j` (`isTree_dist_add_one_of_adj`).
The letter `[ic]` lies in only one of `m₁` and `m₂`, so both arrows come from the block of `i` in
the same word, and `e → d` (`Arrow.shortcut`). Removing `c` gives a shorter cycle, and a cycle
of length one, `e → e`, is impossible (`not_isChain_cycle`).
-/

namespace FKNonneg

open FKAlg
open scoped List Classical

variable {n : ℕ}

/-! ### Cycles of a relation -/

/-- In a list without repetitions, the relation "comes before" is transitive. -/
theorem pair_sublist_trans {α : Type*} {l : List α} {a b c : α} (hl : l.Nodup)
    (hab : [a, b] <+ l) (hbc : [b, c] <+ l) : [a, c] <+ l := by
  obtain ⟨r₁, r₂, rfl, ha, hb⟩ := List.cons_sublist_iff.mp hab
  obtain ⟨s₁, s₂, he, hb', hc⟩ := List.cons_sublist_iff.mp hbc
  rw [List.singleton_sublist] at hb hc
  rcases List.append_eq_append_iff.mp he with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact List.cons_sublist_iff.mpr ⟨r₁ ++ t, s₂, by simp, List.mem_append_left _ ha,
      List.singleton_sublist.mpr hc⟩
  · exact absurd rfl ((List.nodup_append.mp hl).2.2 b (List.mem_append_left _ hb') b hb)

/-- A cycle `a → l₁ → c → l₂ → a` of a relation, rotated to start at `c`. -/
theorem isChain_cycle_rotate {α : Type*} {R : α → α → Prop} {a c : α} {l₁ l₂ : List α}
    (h : List.IsChain R (a :: (l₁ ++ c :: l₂) ++ [a])) :
    List.IsChain R (c :: (l₂ ++ a :: l₁) ++ [c]) := by
  have e₁ : a :: (l₁ ++ c :: l₂) ++ [a] = (a :: l₁) ++ c :: (l₂ ++ [a]) := by simp
  have e₂ : c :: (l₂ ++ a :: l₁) ++ [c] = (c :: l₂) ++ a :: (l₁ ++ [c]) := by simp
  rw [e₁, List.isChain_split] at h
  rw [e₂, List.isChain_split]
  simp only [List.cons_append] at h ⊢
  exact h.symm

/-- Let `R` be an irreflexive relation and `δ` a function to `ℕ` such that `R e c` and `R c d`
with `δ e ≤ δ c` and `δ d ≤ δ c` imply `R e d`. Then `R` has no cycle `a → l → a`. -/
theorem not_isChain_cycle {α : Type*} {R : α → α → Prop} (δ : α → ℕ) (hirr : ∀ x, ¬ R x x)
    (hcut : ∀ e c d, R e c → R c d → δ e ≤ δ c → δ d ≤ δ c → R e d) (a : α) (l : List α) :
    ¬ List.IsChain R (a :: l ++ [a]) := by
  induction hN : l.length using Nat.strong_induction_on generalizing a l with
  | _ N ih =>
  intro h
  -- a vertex `c` of the cycle at which `δ` is maximal
  obtain ⟨c, hc, hmax⟩ := (a :: l).toFinset.exists_max_image δ ⟨a, by simp⟩
  rw [List.mem_toFinset] at hc
  have hmax' : ∀ x ∈ a :: l, δ x ≤ δ c := fun x hx => hmax x (List.mem_toFinset.mpr hx)
  -- the cycle starting at `c`
  obtain ⟨l', hl', hlen, hsub⟩ : ∃ l' : List α, List.IsChain R (c :: l' ++ [c]) ∧
      l'.length = l.length ∧ ∀ x ∈ l', x ∈ a :: l := by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨l, h, rfl, fun x hx => List.mem_cons_of_mem _ hx⟩
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hc
      refine ⟨t ++ a :: s, isChain_cycle_rotate h, by simp; omega, fun x hx => ?_⟩
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      tauto
  rcases List.eq_nil_or_concat' l' with rfl | ⟨m, e, rfl⟩
  · exact hirr c (List.isChain_pair.mp hl')
  -- the cycle `e → c → d → ⋯ → e`, shortened to `e → d → ⋯ → e`
  have h₁ : List.IsChain R (e :: c :: (m ++ [e])) := isChain_cycle_rotate (l₂ := []) hl'
  obtain ⟨d, m₂, hd⟩ : ∃ d m₂, m ++ [e] = d :: m₂ := List.exists_cons_of_ne_nil (by simp)
  rw [hd, List.isChain_cons_cons, List.isChain_cons_cons] at h₁
  obtain ⟨hec, hcd, hrest⟩ := h₁
  have hed := hcut e c d hec hcd (hmax' e (hsub e (by simp)))
    (hmax' d (hsub d (by rw [hd]; exact List.mem_cons_self)))
  have hm : m.length < N := by simp at hlen; omega
  refine ih m.length hm e m rfl ?_
  change List.IsChain R (e :: (m ++ [e]))
  rw [hd]
  exact List.isChain_cons_cons.mpr ⟨hed, hrest⟩

/-- Under the hypotheses of `not_isChain_cycle`, no element is related to itself by the transitive
closure of `R`. -/
theorem not_transGen_of_shortcut {α : Type*} {R : α → α → Prop} (δ : α → ℕ)
    (hirr : ∀ x, ¬ R x x) (hcut : ∀ e c d, R e c → R c d → δ e ≤ δ c → δ d ≤ δ c → R e d)
    (a : α) : ¬ Relation.TransGen R a a := by
  intro h
  obtain ⟨b, hab, hba⟩ := Relation.TransGen.tail'_iff.mp h
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hab
  have hl' : (a :: l).getLast? = some b := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l), hlast]
  refine not_isChain_cycle δ hirr hcut a l
    (List.isChain_append.mpr ⟨hl, List.isChain_singleton a, fun x hx y hy => ?_⟩)
  rw [hl', Option.mem_some_iff] at hx
  rw [List.head?_cons, Option.mem_some_iff] at hy
  subst hx hy
  exact hba

/-! ### Depth in a tree -/

/-- In a tree, a vertex `v` has at most one neighbour that is closer than `v` to a given
vertex `r`. -/
theorem isTree_eq_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r : V) {u u' v : V}
    (hu : G.Adj u v) (hu' : G.Adj u' v) (hd : G.dist r u + 1 = G.dist r v)
    (hd' : G.dist r u' + 1 = G.dist r v) : u = u' := by
  obtain ⟨q, hq, -⟩ := (hG.connected r v).exists_path_of_dist
  have key : ∀ w, G.Adj w v → G.dist r w + 1 = G.dist r v → w = q.penultimate := by
    intro w hw hdw
    refine hG.isAcyclic.eq_penultimate_of_adj_end hq hw.symm ?_
    obtain ⟨p, hp, hpl⟩ := (hG.connected r w).exists_path_of_dist
    refine hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hw.symm fun hv => ?_
    have h₁ := SimpleGraph.dist_le (p.takeUntil v hv)
    have h₂ := p.length_takeUntil_le_length hv
    omega
  rw [key u hu hd, key u' hu' hd']

/-- In a tree, let `u ≠ v` be neighbours of `i` with `v` at least as far as `u` from a given
vertex `r`. Then `i` is the neighbour of `v` closer to `r`. -/
theorem isTree_dist_add_one_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    {i u v : V} (hu : G.Adj i u) (hv : G.Adj i v) (huv : u ≠ v)
    (hle : G.dist r u ≤ G.dist r v) : G.dist r i + 1 = G.dist r v := by
  rcases hG.dist_eq_dist_add_one_of_adj r hv with h | h
  · rcases hG.dist_eq_dist_add_one_of_adj r hu with h' | h'
    · exact absurd (isTree_eq_of_adj hG r hu.symm hv.symm h'.symm h.symm) huv
    · omega
  · exact h.symm

/-! ### Arrows -/

/-- An arrow `c → c'` comes from letters `x = [ic]` and `y = [ic']` of one word, with `x` before
`y` in `m₁` or after `y` in `m₂`. -/
theorem Arrow.exists_letters {p : WPair n} {c c' : Fin n} (h : Arrow p c c') :
    ∃ x y : Gen n, ([x, y] <+ p.1 ∨ [y, x] <+ p.2) ∧ x.1.1 = y.1.1 ∧ x.1.2 = c ∧ y.1.2 = c' := by
  rcases h with ⟨a, b, hab, hl, ha, hb⟩ | ⟨a, b, hab, hl, hb, ha⟩
  · exact ⟨a, b, Or.inl hab, hl, ha, hb⟩
  · exact ⟨b, a, Or.inr hab, hl.symm, hb, ha⟩

/-- Letters `x = [ic]` and `y = [ic']` of one word, with `x` before `y` in `m₁` or after `y` in
`m₂`, give an arrow `c → c'`. -/
theorem arrow_of_letters {p : WPair n} {x y : Gen n} (h : [x, y] <+ p.1 ∨ [y, x] <+ p.2)
    (hl : x.1.1 = y.1.1) : Arrow p x.1.2 y.1.2 := by
  rcases h with h | h
  · exact Or.inl ⟨x, y, h, hl, rfl, rfl⟩
  · exact Or.inr ⟨y, x, h, hl.symm, rfl, rfl⟩

/-- If no letter occurs twice in `m₁ m₂`, then there is no arrow `c → c`. -/
theorem Arrow.ne {p : WPair n} (hnd : (p.1 ++ p.2).Nodup) {c c' : Fin n} (h : Arrow p c c') :
    c ≠ c' := by
  rintro rfl
  obtain ⟨x, y, hxy, hl, hx, hy⟩ := h.exists_letters
  obtain rfl : x = y := Subtype.ext (Prod.ext hl (hx.trans hy.symm))
  obtain ⟨h₁, h₂, -⟩ := List.nodup_append.mp hnd
  rcases hxy with h | h
  · exact List.nodup_iff_sublist.mp h₁ x h
  · exact List.nodup_iff_sublist.mp h₂ x h

/-- Let `Γ(m₁ m₂)` be a tree and let no letter occur twice in `m₁ m₂`. If `e → c → d` and
neither `e` nor `d` is farther than `c` from a vertex `r`, then `e → d`. -/
theorem Arrow.shortcut {p : WPair n} (hT : (wordGraph (p.1 ++ p.2)).IsTree)
    (hnd : (p.1 ++ p.2).Nodup) (r : Fin n) {e c d : Fin n} (hec : Arrow p e c)
    (hcd : Arrow p c d)
    (he : (wordGraph (p.1 ++ p.2)).dist r e ≤ (wordGraph (p.1 ++ p.2)).dist r c)
    (hd : (wordGraph (p.1 ++ p.2)).dist r d ≤ (wordGraph (p.1 ++ p.2)).dist r c) :
    Arrow p e d := by
  have hadj : ∀ x ∈ p.1 ++ p.2, (wordGraph (p.1 ++ p.2)).Adj x.1.1 x.1.2 := fun x hx =>
    wordGraph_adj.mpr (Or.inl ⟨x, hx, rfl, rfl⟩)
  have hin : ∀ {x y : Gen n}, ([x, y] <+ p.1 ∨ [y, x] <+ p.2) →
      x ∈ p.1 ++ p.2 ∧ y ∈ p.1 ++ p.2 := by
    rintro x y (h | h)
    · exact ⟨List.mem_append_left _ (h.subset (by simp)),
        List.mem_append_left _ (h.subset (by simp))⟩
    · exact ⟨List.mem_append_right _ (h.subset (by simp)),
        List.mem_append_right _ (h.subset (by simp))⟩
  have hne₁ := hec.ne hnd
  have hne₂ := hcd.ne hnd
  obtain ⟨x, y, hxy, hl, rfl, rfl⟩ := hec.exists_letters
  obtain ⟨y', z, hyz, hl', hy', rfl⟩ := hcd.exists_letters
  -- both low indices are the neighbour of `c` closer to `r`
  have hi : (wordGraph (p.1 ++ p.2)).dist r y.1.1 + 1 = (wordGraph (p.1 ++ p.2)).dist r y.1.2 :=
    isTree_dist_add_one_of_adj hT r (hl ▸ hadj x (hin hxy).1) (hadj y (hin hxy).2) hne₁ he
  have hj : (wordGraph (p.1 ++ p.2)).dist r y'.1.1 + 1 =
      (wordGraph (p.1 ++ p.2)).dist r y.1.2 :=
    isTree_dist_add_one_of_adj hT r (hl'.symm ▸ hadj z (hin hyz).2)
      (hy' ▸ hadj y' (hin hyz).1) hne₂.symm hd
  have hij : y'.1.1 = y.1.1 :=
    isTree_eq_of_adj hT r (hy' ▸ (hadj y' (hin hyz).1)) (hadj y (hin hxy).2) hj hi
  obtain rfl : y = y' := Subtype.ext (Prod.ext hij.symm hy'.symm)
  obtain ⟨h₁, h₂, hdisj⟩ := List.nodup_append.mp hnd
  refine arrow_of_letters ?_ (hl.trans hl')
  rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
  · exact Or.inl (pair_sublist_trans h₁ hxy hyz)
  · exact absurd rfl (hdisj y (hxy.subset (by simp)) y (hyz.subset (by simp)))
  · exact absurd rfl (hdisj y (hyz.subset (by simp)) y (hxy.subset (by simp)))
  · exact Or.inr (pair_sublist_trans h₂ hyz hxy)

/-! ### Lemma A.3: no cycles of arrows and a free index -/

/-- If `m₁ m₂` is connected and has degree `n - 1`, then there is no cycle of arrows. -/
theorem not_transGen_arrow {p : WPair n} (hconn : IsConn (p.1 ++ p.2))
    (hlen : (p.1 ++ p.2).length + 1 = n) (c : Fin n) :
    ¬ Relation.TransGen (Arrow p) c c := by
  obtain ⟨hT, hnd⟩ := isTree_of_isConn hconn hlen
  have hnd' : (p.1 ++ p.2).Nodup := hnd.of_map _
  exact not_transGen_of_shortcut (fun x => (wordGraph (p.1 ++ p.2)).dist c x)
    (fun x hx => hx.ne hnd' rfl) (fun _ _ _ hec hcd he hd => hec.shortcut hT hnd' c hcd he hd) c

/-- If `m₁ m₂` is connected and has degree `n - 1`, and some high index occurs once, then some
high index is free for the pair. -/
theorem freeSet_nonempty {p : WPair n} (hconn : IsConn (p.1 ++ p.2))
    (hlen : (p.1 ++ p.2).length + 1 = n) (hne : (onceSet p).Nonempty) : (freeSet p).Nonempty := by
  obtain ⟨c, hc, hmin⟩ := (onceSet p).exists_min_image (fun c => (arrowClosure p {c}).card) hne
  refine ⟨c, mem_freeSet.mpr ⟨hc, fun c' hc' hcc' => ?_⟩⟩
  by_contra hne'
  have hsub : arrowClosure p {c'} ⊆ arrowClosure p {c} :=
    arrowClosure_subset (Finset.singleton_subset_iff.mpr hcc') (arrowClosure_isClosedFor p {c})
  have heq : arrowClosure p {c'} = arrowClosure p {c} :=
    Finset.eq_of_subset_of_card_le hsub (hmin c' hc')
  have hc'c : c ∈ arrowClosure p {c'} := by
    rw [heq]; exact subset_arrowClosure p {c} (Finset.mem_singleton_self c)
  obtain ⟨x, hx, hxc'⟩ := mem_arrowClosure.mp hcc'
  obtain ⟨y, hy, hyc⟩ := mem_arrowClosure.mp hc'c
  rw [Finset.mem_singleton] at hx hy
  subst x y
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxc' with h | h
  · exact hne' h
  · exact not_transGen_arrow hconn hlen c (h.trans_left hyc)

end FKNonneg
