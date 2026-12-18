import FKNonneg.Basic.HSet
import FKNonneg.Basic.Chains

/-!
# Lemma 2.4 for words, with chains

A word of `𝓗_{k,n}(r)` that maps `u` to `v` is the chain word `chainWord k u v`, and the chain
conditions `MoveCondChain` hold (`hword_move`, `hword_bounds`); conversely, these conditions imply
that the chain word lies in `𝓗_{k,n}(r)` and maps `u` to `v` (`chainWord_spec`). The chain of a
low index `i` lists the high indices `c₁, c₂, …` with `v(c₁) = u(i)` and `v(c_{t+1}) = u(c_t)`
(`FKNonneg.Basic.Chains`); `FKNonneg.Rep.MoveCycles` relates it to the cycles of `v⁻¹u` in the
paper's statement.
-/

namespace FKNonneg

namespace MoveWordAux

variable {n : ℕ}

/-- `IncV p z [c₁, …, c_f]`: `z < p c₁ < p c₂ < ⋯ < p c_f`. -/
def IncV (p : Fin n → Fin n) : Fin n → List (Fin n) → Prop
  | _, [] => True
  | z, c :: l => z < p c ∧ IncV p (p c) l

/-- `Linked f g z [c₁, …, c_f]`: `f c₁ = z` and `f c_{t+1} = g c_t`. -/
def Linked (f g : Fin n → Fin n) : Fin n → List (Fin n) → Prop
  | _, [] => True
  | z, c :: l => f c = z ∧ Linked f g (g c) l

/-- The block `[i c₁][i c₂]⋯[i c_f]` of `i` (entries `c ≤ i` are dropped). -/
def blk (i : Fin n) (cs : List (Fin n)) : List (Gen n) :=
  cs.filterMap fun c => if h : i < c then some ⟨(i, c), h⟩ else none

/-- The low indices `0, …, k-1` (0-based), in increasing order. -/
def rowList (n k : ℕ) : List (Fin n) := (List.finRange n).filter fun i : Fin n => (i : ℕ) < k

/-- The second indices `c` of the letters `[i c]` of `w`, in order. -/
def colsOf (w : List (Gen n)) (i : Fin n) : List (Fin n) :=
  (w.filter fun a => a.1.1 = i).map fun a => a.1.2

theorem mem_rowList {k : ℕ} (i : Fin n) : i ∈ rowList n k ↔ (i : ℕ) < k := by
  simp [rowList]

theorem rowList_pairwise (k : ℕ) : (rowList n k).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

theorem chainWord_eq (k : ℕ) (u v : Equiv.Perm (Fin n)) :
    chainWord k u v = (rowList n k).flatMap fun i => blk i (chainCols k u v n (u i)) := rfl

/-! ### Lists -/

theorem getLastD_mem_cons (a : Fin n) (l : List (Fin n)) : l.getLastD a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem _ (ih b)

theorem getLastD_map (f : Fin n → Fin n) (a : Fin n) (l : List (Fin n)) :
    (l.map f).getLastD (f a) = f (l.getLastD a) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.map_cons, List.getLastD_cons, List.getLastD_cons, ih]

/-! ### `IncV` and `Linked` -/

theorem IncV_congr {p q : Fin n → Fin n} (z : Fin n) {l : List (Fin n)}
    (h : ∀ y ∈ l, p y = q y) : IncV p z l ↔ IncV q z l := by
  induction l generalizing z with
  | nil => exact Iff.rfl
  | cons c l ih =>
    simp only [IncV]
    rw [h c (by simp), ih _ (fun y hy => h y (by simp [hy]))]

theorem IncV.lt_of_mem {p : Fin n → Fin n} {z : Fin n} {l : List (Fin n)} (h : IncV p z l) :
    ∀ c ∈ l, z < p c := by
  induction l generalizing z with
  | nil => simp
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := h
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h1
    · exact h1.trans (ih h2 d hd)

theorem IncV.nodup {p : Fin n → Fin n} {z : Fin n} {l : List (Fin n)} (h : IncV p z l) :
    l.Nodup := by
  induction l generalizing z with
  | nil => simp
  | cons c l ih =>
    obtain ⟨_, h2⟩ := h
    exact List.nodup_cons.mpr ⟨fun hc => lt_irrefl _ (h2.lt_of_mem c hc), ih h2⟩

theorem Linked.congr {f f' g : Fin n → Fin n} {z : Fin n} {l : List (Fin n)}
    (h : ∀ y ∈ l, f y = f' y) (hl : Linked f g z l) : Linked f' g z l := by
  induction l generalizing z with
  | nil => trivial
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := hl
    exact ⟨(h c (by simp)).symm.trans h1, ih (fun y hy => h y (by simp [hy])) h2⟩

theorem Linked.comp_left {f h : Fin n → Fin n} {x : Fin n} {l : List (Fin n)}
    (hf : Linked f id x l) (hh : ∀ y ∈ l, h y = y) : Linked (h ∘ f) id (h x) l := by
  induction l generalizing x with
  | nil => trivial
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := hf
    refine ⟨by simp [h1], ?_⟩
    have := ih h2 (fun y hy => hh y (by simp [hy]))
    rw [id, hh c (by simp)] at this
    exact this

theorem Linked.mul {u P : Equiv.Perm (Fin n)} {x : Fin n} {l : List (Fin n)}
    (h : Linked P id x l) : Linked (u * P : Equiv.Perm (Fin n)) u (u x) l := by
  induction l generalizing x with
  | nil => trivial
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [Equiv.Perm.mul_apply, h1], ih h2⟩

theorem Linked.eq_of_walk {u v P : Fin n → Fin n} {x : Fin n} {l : List (Fin n)}
    (hv : Linked v u (u x) l) (hP : Linked P id x l) : ∀ c ∈ l, v c = u (P c) := by
  induction l generalizing x with
  | nil => simp
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := hv
    obtain ⟨h3, h4⟩ := hP
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [h1, h3]
    · exact ih h2 h4 d hd

theorem Linked.incV {u v : Fin n → Fin n} {x : Fin n} {l : List (Fin n)}
    (hv : Linked v u (u x) l) (hlt : ∀ c ∈ l, v c < u c) : IncV u (u x) l := by
  induction l generalizing x with
  | nil => trivial
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := hv
    exact ⟨h1 ▸ hlt c (by simp), ih h2 (fun d hd => hlt d (by simp [hd]))⟩

theorem Linked.walk_lt {u P : Fin n → Fin n} {x : Fin n} {l : List (Fin n)}
    (hP : Linked P id x l) (hinc : IncV u (u x) l) : ∀ c ∈ l, u (P c) < u c := by
  induction l generalizing x with
  | nil => simp
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := hP
    obtain ⟨h3, h4⟩ := hinc
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [h1]; exact h3
    · exact ih h2 h4 d hd

/-- Going back along a chain path: `u⁻¹ ∘ v` sends each entry of the path to the previous one,
and the first entry to the start. -/
theorem Linked.iterate {u v : Equiv.Perm (Fin n)} {l : List (Fin n)} {x : Fin n}
    (hl : Linked v u (u x) l) : ∀ c ∈ l, ∃ t : ℕ,
      (∀ s ≤ t, (fun y => u.symm (v y))^[s] c ∈ l) ∧ (fun y => u.symm (v y))^[t + 1] c = x := by
  induction l generalizing x with
  | nil => simp
  | cons d l ih =>
    obtain ⟨h1, h2⟩ := hl
    have hd : u.symm (v d) = x := by rw [h1]; simp
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨0, fun s hs => ?_, by simpa using hd⟩
      rw [Nat.le_zero.mp hs]
      simp
    · obtain ⟨t, hs, ht⟩ := ih h2 c hc
      refine ⟨t + 1, fun s hs' => ?_, ?_⟩
      · rcases Nat.lt_or_ge s (t + 1) with h | h
        · exact List.mem_cons_of_mem _ (hs s (by omega))
        · rw [show s = t + 1 by omega, ht]; simp
      · rw [Function.iterate_succ_apply', ht, hd]

/-! ### Blocks -/

theorem blk_cons {i c : Fin n} (h : i < c) (cs : List (Fin n)) :
    blk i (c :: cs) = ⟨(i, c), h⟩ :: blk i cs := by
  simp [blk, h]

theorem wordPerm_blk_cons {i c : Fin n} (h : i < c) (cs : List (Fin n)) :
    wordPerm (blk i (c :: cs)) = Equiv.swap i c * wordPerm (blk i cs) := by
  rw [blk_cons h, wordPerm_cons]; rfl

theorem mem_blk {i : Fin n} {cs : List (Fin n)} {a : Gen n} (h : a ∈ blk i cs) :
    a.1.1 = i ∧ a.1.2 ∈ cs := by
  obtain ⟨c, hc, hac⟩ := List.mem_filterMap.mp h
  split_ifs at hac with hic
  cases hac
  exact ⟨rfl, hc⟩

theorem map_col_blk {i : Fin n} {cs : List (Fin n)} (hlt : ∀ c ∈ cs, i < c) :
    (blk i cs).map (fun a => a.1.2) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [blk_cons (hlt c (by simp)), List.map_cons, ih (fun d hd => hlt d (by simp [hd]))]

theorem wordPerm_blk_apply_of_not_mem {i : Fin n} {cs : List (Fin n)} (hlt : ∀ c ∈ cs, i < c)
    {x : Fin n} (hx : x ∉ i :: cs) : wordPerm (blk i cs) x = x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hic := hlt c (by simp)
    simp only [List.mem_cons, not_or] at hx
    rw [wordPerm_blk_cons hic, Equiv.Perm.mul_apply,
      ih (fun d hd => hlt d (by simp [hd])) (by simp [hx.1, hx.2.2])]
    exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1

theorem wordPerm_blk_mem {i : Fin n} {cs : List (Fin n)} (hlt : ∀ c ∈ cs, i < c)
    {x : Fin n} (hx : x ∈ i :: cs) : wordPerm (blk i cs) x ∈ i :: cs := by
  by_contra h
  have h2 := wordPerm_blk_apply_of_not_mem hlt h
  exact h (by rw [(wordPerm (blk i cs)).injective h2]; exact hx)

theorem wordPerm_blk_apply_self {i : Fin n} {cs : List (Fin n)} (hlt : ∀ c ∈ cs, i < c)
    (hnd : cs.Nodup) : wordPerm (blk i cs) i = cs.getLastD i := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hic := hlt c (by simp)
    have hlt' : ∀ d ∈ cs, i < d := fun d hd => hlt d (by simp [hd])
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd
    rw [wordPerm_blk_cons hic, Equiv.Perm.mul_apply, ih hlt' hnd', List.getLastD_cons]
    cases cs with
    | nil => simp
    | cons d cs =>
      rw [List.getLastD_cons, List.getLastD_cons]
      have hm : cs.getLastD d ∈ d :: cs := getLastD_mem_cons d cs
      exact Equiv.swap_apply_of_ne_of_ne (hlt' _ hm).ne' (fun h => hc (h ▸ hm))

theorem linked_wordPerm_blk {i : Fin n} {cs : List (Fin n)} (hlt : ∀ c ∈ cs, i < c)
    (hnd : cs.Nodup) : Linked (wordPerm (blk i cs)) id i cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    have hic := hlt c (by simp)
    have hlt' : ∀ d ∈ cs, i < d := fun d hd => hlt d (by simp [hd])
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd
    rw [wordPerm_blk_cons hic]
    refine ⟨?_, ?_⟩
    · rw [Equiv.Perm.mul_apply,
        wordPerm_blk_apply_of_not_mem hlt' (by simp [hic.ne', hc])]
      exact Equiv.swap_apply_right i c
    · have := (ih hlt' hnd').comp_left (h := Equiv.swap i c)
        (fun y hy => Equiv.swap_apply_of_ne_of_ne (hlt' y hy).ne' (fun (h : y = c) => hc (h ▸ hy)))
      rw [Equiv.swap_apply_left] at this
      rw [Equiv.Perm.coe_mul]
      exact this

theorem actWord_blk (p : Equiv.Perm (Fin n)) (i : Fin n) (cs : List (Fin n))
    (hlt : ∀ c ∈ cs, i < c) (hnd : cs.Nodup) :
    (IncV p (p i) cs → actWord p (blk i cs) = some (p * wordPerm (blk i cs))) ∧
      (¬ IncV p (p i) cs → actWord p (blk i cs) = none) := by
  induction cs generalizing p with
  | nil => simp [blk, IncV, actWord, wordPerm_nil]
  | cons c cs ih =>
    have hic := hlt c (by simp)
    have hlt' : ∀ d ∈ cs, i < d := fun d hd => hlt d (by simp [hd])
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd
    have hstep : IncV (p * Equiv.swap i c : Equiv.Perm (Fin n)) ((p * Equiv.swap i c) i) cs ↔
        IncV p (p c) cs := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      apply IncV_congr
      intro y hy
      rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (hlt' y hy).ne' (fun (h : y = c) => hc (h ▸ hy))]
    have ih' := ih (p * Equiv.swap i c) hlt' hnd'
    rw [wordPerm_blk_cons hic, blk_cons hic]
    simp only [actWord, Gen.perm]
    constructor
    · rintro ⟨h1, h2⟩
      simp only [h1, ↓reduceIte]
      rw [ih'.1 (hstep.mpr h2), mul_assoc]
    · intro hn
      by_cases h1 : p i < p c
      · simp only [h1, ↓reduceIte]
        exact ih'.2 (fun h => hn ⟨h1, hstep.mp h⟩)
      · simp only [h1, ↓reduceIte]

/-- Hypotheses on the blocks `blk i (cs i)`, `i ∈ L`: `i < c` for `c ∈ cs i`, no repeated entry in
`cs i`, and the sets `i :: cs i` pairwise disjoint. -/
structure Blocks (L : List (Fin n)) (cs : Fin n → List (Fin n)) : Prop where
  lt : ∀ i ∈ L, ∀ c ∈ cs i, i < c
  nodup : ∀ i ∈ L, (cs i).Nodup
  disj : L.Pairwise fun i j => ∀ x ∈ i :: cs i, x ∉ j :: cs j

theorem Blocks.tail {i : Fin n} {L : List (Fin n)} {cs : Fin n → List (Fin n)}
    (h : Blocks (i :: L) cs) : Blocks L cs :=
  ⟨fun j hj => h.lt j (by simp [hj]), fun j hj => h.nodup j (by simp [hj]),
    (List.pairwise_cons.mp h.disj).2⟩

theorem wordPerm_flat_apply_of_not_mem {L : List (Fin n)} {cs : Fin n → List (Fin n)}
    (hB : Blocks L cs) {x : Fin n} (hx : ∀ i ∈ L, x ∉ i :: cs i) :
    wordPerm (L.flatMap fun i => blk i (cs i)) x = x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.flatMap_cons, wordPerm_append, Equiv.Perm.mul_apply,
      ih hB.tail (fun j hj => hx j (by simp [hj])),
      wordPerm_blk_apply_of_not_mem (hB.lt i (by simp)) (hx i (by simp))]

theorem wordPerm_flat_apply_of_mem {L : List (Fin n)} {cs : Fin n → List (Fin n)}
    (hB : Blocks L cs) {j : Fin n} (hj : j ∈ L) {x : Fin n} (hx : x ∈ j :: cs j) :
    wordPerm (L.flatMap fun i => blk i (cs i)) x = wordPerm (blk j (cs j)) x := by
  induction L with
  | nil => simp at hj
  | cons i L ih =>
    have hdisj := (List.pairwise_cons.mp hB.disj).1
    rw [List.flatMap_cons, wordPerm_append, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [wordPerm_flat_apply_of_not_mem hB.tail (fun i' hi' => hdisj i' hi' x hx)]
    · rw [ih hB.tail hj']
      apply wordPerm_blk_apply_of_not_mem (hB.lt i (by simp))
      intro hmem
      exact hdisj j hj' _ hmem (wordPerm_blk_mem (hB.lt j (by simp [hj'])) hx)

theorem actWord_flat_ne_none {L : List (Fin n)} {cs : Fin n → List (Fin n)}
    (hB : Blocks L cs) (p : Equiv.Perm (Fin n)) :
    actWord p (L.flatMap fun i => blk i (cs i)) ≠ none ↔ ∀ i ∈ L, IncV p (p i) (cs i) := by
  induction L generalizing p with
  | nil => simp [actWord]
  | cons i L ih =>
    classical
    have hdisj := (List.pairwise_cons.mp hB.disj).1
    have hblk := actWord_blk p i (cs i) (hB.lt i (by simp)) (hB.nodup i (by simp))
    rw [List.flatMap_cons, actWord_append]
    by_cases hi : IncV p (p i) (cs i)
    · rw [hblk.1 hi, Option.bind_some, ih hB.tail]
      simp only [List.mem_cons, forall_eq_or_imp]
      rw [and_iff_right hi]
      refine forall₂_congr fun j hj => ?_
      have hfix : ∀ y ∈ j :: cs j, (p * wordPerm (blk i (cs i))) y = p y := by
        intro y hy
        rw [Equiv.Perm.mul_apply, wordPerm_blk_apply_of_not_mem (hB.lt i (by simp))
          (fun hmem => hdisj j hj y hmem hy)]
      rw [hfix j (by simp)]
      exact IncV_congr _ (fun y hy => hfix y (by simp [hy]))
    · rw [hblk.2 hi]
      simp [hi]

/-! ### Chains -/

section Chain

variable (k : ℕ) (u v : Equiv.Perm (Fin n))

theorem chainCols_mem_moveD : ∀ (f : ℕ) (z : Fin n), ∀ c ∈ chainCols k u v f z, c ∈ moveD k u v
  | 0, z => by simp [chainCols]
  | f + 1, z => by
    intro c hc
    rw [chainCols] at hc
    split_ifs at hc with h
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h
      · exact chainCols_mem_moveD f _ c hc
    · simp at hc

theorem linked_chainCols : ∀ (f : ℕ) (z : Fin n), Linked v u z (chainCols k u v f z)
  | 0, z => by simp [chainCols, Linked]
  | f + 1, z => by
    rw [chainCols]
    split_ifs with h
    · exact ⟨by simp, linked_chainCols f _⟩
    · trivial

theorem chainEnd_eq : ∀ (f : ℕ) (z : Fin n),
    chainEnd k u v f z = ((chainCols k u v f z).map u).getLastD z
  | 0, z => by simp [chainEnd, chainCols]
  | f + 1, z => by
    rw [chainEnd, chainCols]
    split_ifs with h
    · rw [List.map_cons, List.getLastD_cons, chainEnd_eq f]
    · simp

theorem le_chainEnd (h : ∀ c ∈ moveD k u v, v c < u c) :
    ∀ (f : ℕ) (z : Fin n), z ≤ chainEnd k u v f z
  | 0, z => by simp [chainEnd]
  | f + 1, z => by
    rw [chainEnd]
    split_ifs with hz
    · have := h _ hz
      rw [Equiv.apply_symm_apply] at this
      exact this.le.trans (le_chainEnd h f _)
    · exact le_rfl

theorem chainCols_eq_of_linked : ∀ (l : List (Fin n)) (x : Fin n) (f : ℕ),
    Linked v u (u x) l → (∀ c ∈ l, c ∈ moveD k u v) →
    v.symm (u (l.getLastD x)) ∉ moveD k u v → l.length ≤ f →
    chainCols k u v f (u x) = l ∧ chainEnd k u v f (u x) = u (l.getLastD x)
  | [], x, 0, _, _, _, _ => by simp [chainCols, chainEnd]
  | [], x, f + 1, _, _, hend, _ => by
    simp only [List.getLastD_nil] at hend
    simp [chainCols, chainEnd, hend]
  | c :: l, x, 0, _, _, _, hlen => by simp at hlen
  | c :: l, x, f + 1, hlk, hD, hend, hlen => by
    obtain ⟨h1, h2⟩ := hlk
    have hvs : v.symm (u x) = c := by rw [← h1]; simp
    have hcD : c ∈ moveD k u v := hD c (by simp)
    obtain ⟨ih1, ih2⟩ := chainCols_eq_of_linked l c f h2 (fun d hd => hD d (by simp [hd]))
      (by rw [List.getLastD_cons] at hend; exact hend) (by simpa using hlen)
    simp only [chainCols, chainEnd, hvs, hcD, ↓reduceIte, ih1, ih2, List.getLastD_cons, and_self]

theorem chains_disjoint {i i' : Fin n} (hi : (i : ℕ) < k) (hi' : (i' : ℕ) < k) (hne : i ≠ i')
    (f f' : ℕ) :
    ∀ c ∈ chainCols k u v f (u i), c ∉ chainCols k u v f' (u i') := by
  intro c hc hc'
  have hcol : ∀ f z, ∀ d ∈ chainCols k u v f z, k ≤ (d : ℕ) := fun f z d hd =>
    (Finset.mem_filter.mp (chainCols_mem_moveD k u v f z d hd)).2.1
  obtain ⟨t, hs, ht⟩ := (linked_chainCols k u v f (u i)).iterate c hc
  obtain ⟨t', hs', ht'⟩ := (linked_chainCols k u v f' (u i')).iterate c hc'
  rcases lt_trichotomy t t' with h | rfl | h
  · have := hcol _ _ _ (hs' (t + 1) h)
    rw [ht] at this
    omega
  · exact hne (ht.symm.trans ht')
  · have := hcol _ _ _ (hs (t' + 1) h)
    rw [ht'] at this
    omega

end Chain

/-! ### Decomposition of a word of `𝓗_{k,n}(r)` into blocks -/

theorem filter_split {α : Type*} (key : α → Fin n) (b : Fin n) :
    ∀ l : List α, l.Pairwise (fun a a' => key a ≤ key a') → (∀ a ∈ l, b ≤ key a) →
      l = l.filter (fun a => key a = b) ++ l.filter (fun a => key a ≠ b)
  | [], _, _ => rfl
  | a :: l, hs, hb => by
    obtain ⟨hs1, hs2⟩ := List.pairwise_cons.mp hs
    have ih := filter_split key b l hs2 (fun a' ha' => hb a' (by simp [ha']))
    by_cases ha : key a = b
    · rw [List.filter_cons_of_pos (by simpa using ha), List.filter_cons_of_neg (by simpa using ha),
        List.cons_append, ← ih]
    · have hlt : b < key a := lt_of_le_of_ne (hb a (by simp)) (Ne.symm ha)
      have h1 : l.filter (fun a => key a = b) = [] := List.filter_eq_nil_iff.mpr
        (fun a' ha' => by simpa using (lt_of_lt_of_le hlt (hs1 a' ha')).ne')
      have h2 : l.filter (fun a => key a ≠ b) = l := List.filter_eq_self.mpr
        (fun a' ha' => by simpa using (lt_of_lt_of_le hlt (hs1 a' ha')).ne')
      rw [List.filter_cons_of_neg (by simpa using ha), List.filter_cons_of_pos (by simpa using ha),
        h1, h2]
      rfl

theorem flatMap_filter_eq {α : Type*} (key : α → Fin n) :
    ∀ (L : List (Fin n)) (l : List α), L.Pairwise (· < ·) →
      l.Pairwise (fun a a' => key a ≤ key a') → (∀ a ∈ l, key a ∈ L) →
      L.flatMap (fun i => l.filter fun a => key a = i) = l
  | [], l, _, _, hk => by
    cases l with
    | nil => rfl
    | cons a l => exact absurd (hk a (by simp)) (by simp)
  | b :: L, l, hL, hs, hk => by
    obtain ⟨hL1, hL2⟩ := List.pairwise_cons.mp hL
    have hb : ∀ a ∈ l, b ≤ key a := by
      intro a ha
      rcases List.mem_cons.mp (hk a ha) with h | h
      · exact h.ge
      · exact (hL1 _ h).le
    have ih := flatMap_filter_eq key L (l.filter fun a => key a ≠ b) hL2 (hs.filter _)
      (by
        intro a ha
        rw [List.mem_filter] at ha
        rcases List.mem_cons.mp (hk a ha.1) with h | h
        · exact absurd h (by simpa using ha.2)
        · exact h)
    rw [List.flatMap_cons]
    conv_rhs => rw [filter_split key b l hs hb]
    congr 1
    rw [← ih]
    apply List.flatMap_congr
    intro i hi
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    have hbi : i ≠ b := (hL1 i hi).ne'
    by_cases h : key a = i <;> simp [h, hbi]

theorem blk_map_col (i : Fin n) : ∀ l : List (Gen n), (∀ a ∈ l, a.1.1 = i) →
    blk i (l.map fun a => a.1.2) = l
  | [], _ => rfl
  | a :: l, h => by
    have ha : a.1.1 = i := h a (by simp)
    have hi : i < a.1.2 := ha ▸ a.2
    rw [List.map_cons, blk_cons hi, blk_map_col i l (fun b hb => h b (by simp [hb]))]
    congr 1
    apply Subtype.ext
    ext <;> simp [ha]

theorem mem_colsOf {w : List (Gen n)} {i c : Fin n} :
    c ∈ colsOf w i ↔ ∃ a ∈ w, a.1.1 = i ∧ a.1.2 = c := by
  unfold colsOf
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_filter] at ha
    exact ⟨a, ha.1, by simpa using ha.2, rfl⟩
  · rintro ⟨a, ha, hi, rfl⟩
    exact ⟨a, List.mem_filter.mpr ⟨ha, by simpa using hi⟩, rfl⟩

theorem hword_decomp {k : ℕ} {w : List (Gen n)} (hw : IsHWord k w) :
    w = (rowList n k).flatMap fun i => blk i (colsOf w i) := by
  obtain ⟨hrc, hs, _⟩ := hw
  have h1 : ((rowList n k).flatMap fun i => blk i (colsOf w i)) =
      (rowList n k).flatMap fun i => w.filter fun a => a.1.1 = i := by
    apply List.flatMap_congr
    intro i _
    exact blk_map_col i _ (fun a ha => by simpa using (List.mem_filter.mp ha).2)
  rw [h1, flatMap_filter_eq (fun a : Gen n => a.1.1) _ w (rowList_pairwise k)
    (List.pairwise_map.mp hs) (fun a ha => (mem_rowList _).mpr (hrc a ha).1)]

theorem blocks_colsOf {k : ℕ} {w : List (Gen n)} (hw : IsHWord k w) :
    Blocks (rowList n k) (colsOf w) := by
  obtain ⟨hrc, _, hnd⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · intro i _ c hc
    obtain ⟨a, _, rfl, rfl⟩ := mem_colsOf.mp hc
    exact a.2
  · intro i _
    exact hnd.sublist ((List.filter_sublist).map _)
  · refine (rowList_pairwise k).imp_of_mem ?_
    intro i j hi hj hij x hx hx'
    have hik := (mem_rowList i).mp hi
    have hjk := (mem_rowList j).mp hj
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases List.mem_cons.mp hx' with h | h
      · exact hij.ne h
      · obtain ⟨a, ha, _, hax⟩ := mem_colsOf.mp h
        have h1 := (hrc a ha).2
        rw [hax] at h1
        omega
    · obtain ⟨a, ha, hai, hax⟩ := mem_colsOf.mp hx
      have hak := (hrc a ha).2
      rcases List.mem_cons.mp hx' with h | h
      · have h1 : (a.1.2 : ℕ) = j := by rw [hax, h]
        omega
      · obtain ⟨b, hb, hbj, hbx⟩ := mem_colsOf.mp h
        have hab := List.inj_on_of_nodup_map hnd ha hb (hax.trans hbx.symm)
        rw [hab] at hai
        exact hij.ne (hai.symm.trans hbj)

/-! ### The two directions -/

theorem forward_core {k : ℕ} {L : List (Fin n)} {cs : Fin n → List (Fin n)} (hB : Blocks L cs)
    (hrow : ∀ i, i ∈ L ↔ (i : ℕ) < k) (hcol : ∀ i ∈ L, ∀ c ∈ cs i, k ≤ (c : ℕ))
    {u v : Equiv.Perm (Fin n)} (hv : actWord u (L.flatMap fun i => blk i (cs i)) = some v) :
    (∀ c, c ∈ moveD k u v ↔ ∃ i ∈ L, c ∈ cs i) ∧ (∀ c ∈ moveD k u v, v c < u c) ∧
    (∀ i ∈ L, chainCols k u v n (u i) = cs i ∧ chainEnd k u v n (u i) = v i) := by
  have hvP := actWord_eq_some hv
  have hinc : ∀ i ∈ L, IncV u (u i) (cs i) := (actWord_flat_ne_none hB u).mp (by rw [hv]; simp)
  have hwalk : ∀ i ∈ L, Linked (wordPerm (L.flatMap fun i => blk i (cs i))) id i (cs i) :=
    fun i hi => (linked_wordPerm_blk (hB.lt i hi) (hB.nodup i hi)).congr
      (fun y hy => (wordPerm_flat_apply_of_mem hB hi (List.mem_cons_of_mem _ hy)).symm)
  have hlast : ∀ i ∈ L, wordPerm (L.flatMap fun i => blk i (cs i)) i = (cs i).getLastD i :=
    fun i hi => by
      rw [wordPerm_flat_apply_of_mem hB hi List.mem_cons_self,
        wordPerm_blk_apply_self (hB.lt i hi) (hB.nodup i hi)]
  have hvlt : ∀ i ∈ L, ∀ c ∈ cs i, v c < u c := fun i hi c hc => by
    rw [hvP, Equiv.Perm.mul_apply]; exact (hwalk i hi).walk_lt (hinc i hi) c hc
  have hD : ∀ c, c ∈ moveD k u v ↔ ∃ i ∈ L, c ∈ cs i := by
    intro c
    simp only [moveD, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hk, hne⟩
      by_contra hno
      push Not at hno
      apply hne
      rw [hvP, Equiv.Perm.mul_apply, wordPerm_flat_apply_of_not_mem hB]
      intro i hi hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · have := (hrow _).mp hi; omega
      · exact hno i hi hmem
    · rintro ⟨i, hi, hc⟩
      exact ⟨hcol i hi c hc, (hvlt i hi c hc).ne⟩
  refine ⟨hD, fun c hc => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, hci⟩ := (hD c).mp hc
    exact hvlt i hi c hci
  · have hlk : Linked v u (u i) (cs i) := by rw [hvP]; exact (hwalk i hi).mul
    have hvi : v i = u ((cs i).getLastD i) := by rw [hvP, Equiv.Perm.mul_apply, hlast i hi]
    have hiD : i ∉ moveD k u v := by
      have := (hrow i).mp hi
      simp only [moveD, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro h; omega
    obtain ⟨h1, h2⟩ := chainCols_eq_of_linked k u v (cs i) i n hlk
      (fun c hc => (hD c).mpr ⟨i, hi, hc⟩) (by rw [← hvi, Equiv.symm_apply_apply]; exact hiD)
      ((hB.nodup i hi).length_le_card.trans (by simp))
    exact ⟨h1, h2.trans hvi.symm⟩

end MoveWordAux

open MoveWordAux

/-! ### Lemma 2.4 for words -/

/-- A word of `𝓗_{k,n}(r)` that maps `u` to `v` is the chain word, and the chain conditions
(i)–(iii) of `MoveCondChain` hold. -/
theorem hword_move {n : ℕ} (k r : ℕ) (hk : 1 ≤ k) (hkn : k < n) (u v : Equiv.Perm (Fin n))
    (w : List (Gen n)) (hw : w ∈ HSet n k r) (hv : actWord u w = some v) :
    MoveCondChain k r u v ∧ w = chainWord k u v := by
  have _ := hk; have _ := hkn
  obtain ⟨hlen, hH⟩ := (mem_HSet w).mp hw
  have hdec := hword_decomp hH
  have hB := blocks_colsOf hH
  have hrow : ∀ i : Fin n, i ∈ rowList n k ↔ (i : ℕ) < k := mem_rowList
  have hcol : ∀ i ∈ rowList n k, ∀ c ∈ colsOf w i, k ≤ (c : ℕ) := by
    intro i _ c hc
    obtain ⟨a, ha, _, rfl⟩ := mem_colsOf.mp hc
    exact (hH.1 a ha).2
  have hv' : actWord u ((rowList n k).flatMap fun i => blk i (colsOf w i)) = some v := by
    rw [← hdec]; exact hv
  obtain ⟨hD, hlt, hch⟩ := forward_core hB hrow hcol hv'
  have hDeq : moveD k u v = (w.map fun a => a.1.2).toFinset := by
    ext c
    rw [hD c, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, _, hc⟩
      obtain ⟨a, ha, _, rfl⟩ := mem_colsOf.mp hc
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.1.1, (hrow _).mpr (hH.1 a ha).1, mem_colsOf.mpr ⟨a, ha, rfl, rfl⟩⟩
  refine ⟨⟨⟨hlt, ?_⟩, fun i hi => (hch i ((hrow i).mpr hi)).2, fun c hc => ?_⟩, ?_⟩
  · rw [hDeq, List.toFinset_card_of_nodup hH.2.2, List.length_map, hlen]
  · obtain ⟨i, hi, hci⟩ := (hD c).mp hc
    exact ⟨i, (hrow i).mp hi, by rw [(hch i hi).1]; exact hci⟩
  · rw [chainWord_eq]
    conv_lhs => rw [hdec]
    apply List.flatMap_congr
    intro i hi
    rw [(hch i hi).1]

/-- Under the same hypotheses, `u(j) ≤ v(j)` for every low index `j`, `v(c) ≤ u(c)` for every
high index `c`, and `v(c) ≠ u(c)` for exactly `r` high indices `c` (the inequalities shown after
Lemma 2.4, used for admissibility in §4). -/
theorem hword_bounds {n : ℕ} (k r : ℕ) (hk : 1 ≤ k) (hkn : k < n) (u v : Equiv.Perm (Fin n))
    (w : List (Gen n)) (hw : w ∈ HSet n k r) (hv : actWord u w = some v) :
    (∀ j : Fin n, (j : ℕ) < k → u j ≤ v j) ∧ (∀ c : Fin n, k ≤ (c : ℕ) → v c ≤ u c) ∧
      (moveD k u v).card = r := by
  obtain ⟨⟨⟨hlt, hcard⟩, hend, _⟩, _⟩ := hword_move k r hk hkn u v w hw hv
  refine ⟨fun j hj => ?_, fun c hc => ?_, hcard⟩
  · rw [← hend j hj]; exact le_chainEnd k u v hlt n (u j)
  · by_cases hcD : c ∈ moveD k u v
    · exact (hlt c hcD).le
    · simp only [moveD, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hcD
      exact (hcD hc).le

/-- Conversely, under the chain conditions, the chain word lies in `𝓗_{k,n}(r)` and maps `u` to
`v`. -/
theorem chainWord_spec {n : ℕ} (k r : ℕ) (hk : 1 ≤ k) (hkn : k < n) (u v : Equiv.Perm (Fin n))
    (h : MoveCondChain k r u v) :
    chainWord k u v ∈ HSet n k r ∧ actWord u (chainWord k u v) = some v := by
  have _ := hk; have _ := hkn
  obtain ⟨⟨hlt, hcard⟩, hend, hcov⟩ := h
  let cs : Fin n → List (Fin n) := fun i => chainCols k u v n (u i)
  have hmw : chainWord k u v = (rowList n k).flatMap fun i => blk i (cs i) := rfl
  have hrow : ∀ i : Fin n, i ∈ rowList n k ↔ (i : ℕ) < k := mem_rowList
  have hcD : ∀ i, ∀ c ∈ cs i, c ∈ moveD k u v := fun i => chainCols_mem_moveD k u v n (u i)
  have hcolk : ∀ i, ∀ c ∈ cs i, k ≤ (c : ℕ) := fun i c hc =>
    (Finset.mem_filter.mp (hcD i c hc)).2.1
  have hlk : ∀ i, Linked v u (u i) (cs i) := fun i => linked_chainCols k u v n (u i)
  have hinc : ∀ i, IncV u (u i) (cs i) := fun i => (hlk i).incV (fun c hc => hlt c (hcD i c hc))
  have hdisj : ∀ i j : Fin n, (i : ℕ) < k → (j : ℕ) < k → i ≠ j → ∀ c ∈ cs i, c ∉ cs j :=
    fun i j hi hj hij => chains_disjoint k u v hi hj hij n n
  have hB : Blocks (rowList n k) cs := by
    refine ⟨fun i hi c hc => ?_, fun i _ => (hinc i).nodup, ?_⟩
    · have h1 := (hrow i).mp hi
      have h2 := hcolk i c hc
      exact Fin.lt_def.mpr (by omega)
    · refine (rowList_pairwise k).imp_of_mem ?_
      intro i j hi hj hij x hx hx'
      have hik := (hrow i).mp hi
      have hjk := (hrow j).mp hj
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases List.mem_cons.mp hx' with h | h
        · exact hij.ne h
        · have := hcolk j _ h; omega
      · rcases List.mem_cons.mp hx' with h | h
        · have := hcolk i _ hx; rw [h] at this; omega
        · exact hdisj i j hik hjk hij.ne x hx h
  have hne : actWord u (chainWord k u v) ≠ none := by
    rw [hmw, actWord_flat_ne_none hB]; exact fun i _ => hinc i
  obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.mp hne
  have hvv : v' = v := by
    rw [actWord_eq_some hv']
    ext x
    rw [Equiv.Perm.mul_apply, hmw]
    by_cases hx : (x : ℕ) < k
    · have hxL := (hrow x).mpr hx
      rw [wordPerm_flat_apply_of_mem hB hxL List.mem_cons_self,
        wordPerm_blk_apply_self (hB.lt x hxL) (hB.nodup x hxL), ← hend x hx, chainEnd_eq,
        getLastD_map]
    · by_cases hxc : ∃ i ∈ rowList n k, x ∈ cs i
      · obtain ⟨i, hi, hxi⟩ := hxc
        rw [wordPerm_flat_apply_of_mem hB hi (List.mem_cons_of_mem _ hxi)]
        exact congrArg Fin.val
          ((hlk i).eq_of_walk (linked_wordPerm_blk (hB.lt i hi) (hB.nodup i hi)) x hxi).symm
      · push Not at hxc
        rw [wordPerm_flat_apply_of_not_mem hB]
        · have hxD : x ∉ moveD k u v := fun hD => by
            obtain ⟨i, hi, hxi⟩ := hcov x hD
            exact hxc i ((hrow i).mpr hi) hxi
          simp only [moveD, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hxD
          exact congrArg Fin.val (hxD (by omega)).symm
        · intro i hi hmem
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact hx ((hrow _).mp hi)
          · exact hxc i hi hmem
  refine ⟨?_, by rw [hvv] at hv'; exact hv'⟩
  have hcolmap : (chainWord k u v).map (fun a => a.1.2) = (rowList n k).flatMap cs := by
    rw [hmw, List.map_flatMap]
    apply List.flatMap_congr
    intro i hi
    exact map_col_blk (hB.lt i hi)
  have hnd : ((rowList n k).flatMap cs).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (hinc i).nodup, (rowList_pairwise k).imp_of_mem ?_⟩
    intro i j hi hj hij x hx hx'
    exact hdisj i j ((hrow i).mp hi) ((hrow j).mp hj) hij.ne x hx hx'
  have hfin : ((rowList n k).flatMap cs).toFinset = moveD k u v := by
    ext c
    rw [List.mem_toFinset, List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hc⟩; exact hcD i c hc
    · intro hc
      obtain ⟨i, hi, hci⟩ := hcov c hc
      exact ⟨i, (hrow i).mpr hi, hci⟩
  rw [mem_HSet]
  refine ⟨?_, ?_⟩
  · rw [← List.length_map (f := fun a : Gen n => a.1.2), hcolmap,
      ← List.toFinset_card_of_nodup hnd, hfin, hcard]
  unfold IsHWord
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [hmw, List.mem_flatMap] at ha
    obtain ⟨i, hi, ha⟩ := ha
    obtain ⟨hai, hac⟩ := mem_blk ha
    rw [hai]
    exact ⟨(hrow i).mp hi, hcolk i _ hac⟩
  · rw [hmw, List.pairwise_map, List.pairwise_flatMap]
    refine ⟨fun i _ => List.pairwise_of_forall_mem_list ?_, (rowList_pairwise k).imp ?_⟩
    · intro a ha b hb
      rw [(mem_blk ha).1, (mem_blk hb).1]
    · intro i j hij a ha b hb
      rw [(mem_blk ha).1, (mem_blk hb).1]
      exact hij.le
  · rw [hcolmap]; exact hnd

end FKNonneg
