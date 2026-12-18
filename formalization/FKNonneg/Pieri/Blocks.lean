import FKNonneg.Pieri.Commute
import FKNonneg.Basic.HSet
import Mathlib.Data.Fintype.List
import Mathlib.Order.Interval.Finset.Nat

/-!
# Sums of products of blocks

For a list `ρ` of indices, a finite set `A` of indices and `r ≥ 0`, `Pr R ρ A r` is the sum of
`x_{ρ₁}(q⁽¹⁾) ⋯ x_{ρ_s}(q⁽ˢ⁾)` over the tuples of lists of distinct elements of `A`, no element in
two lists, of total length `r`. For the low indices `ρ = [0, …, k-1]` and the high indices
`A = {k, …, n-1}` (0-based), this is `Pblk R n k r`, and `Pblk_eq_sum_HSet` shows that it is the
sum of the words in `𝓗_{k,n}(r)` (§2.2). The file also proves the commutation and reindexing
lemmas for `Pr` used in `FKNonneg.Pieri.TheoremT`.
-/

namespace FKNonneg

/-! ### Lemmas on lists -/

namespace PieriList

theorem append_cons_inj_of_notMem {α : Type*} [DecidableEq α] {a : α} {p p' q q' : List α}
    (hp : a ∉ p) (hp' : a ∉ p') (h : p ++ a :: q = p' ++ a :: q') : p = p' ∧ q = q' := by
  have hl : p.length = p'.length := by
    have := congrArg (List.idxOf a) h
    simpa [List.idxOf_append_of_notMem hp, List.idxOf_append_of_notMem hp'] using this
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  exact ⟨h1, (List.cons.inj h2).2⟩

theorem nodup_append_cons_iff {α : Type*} {a : α} {p q : List α} :
    (p ++ a :: q).Nodup ↔ p.Nodup ∧ q.Nodup ∧ a ∉ p ∧ a ∉ q ∧ ∀ x ∈ p, x ∉ q := by
  rw [List.nodup_append, List.nodup_cons]
  constructor
  · rintro ⟨hp, ⟨haq, hq⟩, hd⟩
    exact ⟨hp, hq, fun h => hd a h a List.mem_cons_self rfl, haq,
      fun x hx hxq => hd x hx x (List.mem_cons_of_mem _ hxq) rfl⟩
  · rintro ⟨hp, hq, hap, haq, hd⟩
    refine ⟨hp, ⟨haq, hq⟩, fun x hx y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact fun e => hap (e ▸ hx)
    · exact fun e => hd x hx (e ▸ hy)

theorem notMem_drop_of_mem_take {α : Type*} {p : List α} (h : p.Nodup) {e : ℕ} {x : α}
    (hx : x ∈ p.take e) : x ∉ p.drop e := by
  rw [← List.take_append_drop e p, List.nodup_append] at h
  exact fun hx' => h.2.2 x hx x hx' rfl

end PieriList

/-! ### The sums `P(ρ; A; r)` and `P_k(r)`, and partial Dunkl elements -/

namespace FKAlg
variable (R : Type*) [CommRing R]

/-- `NL(A)`: the lists of distinct elements of `A`. -/
def NL {n : ℕ} (A : Finset (Fin n)) : Finset (List (Fin n)) :=
  A.powerset.biUnion fun B => (Multiset.lists B.val).toFinset

/-- `P(ρ; A; r)`: the sum of `x_{ρ₁}(q⁽¹⁾) ⋯ x_{ρ_s}(q⁽ˢ⁾)` over the tuples of lists of distinct
elements of `A`, no element in two lists, of total length `r`, by recursion on `ρ`. -/
noncomputable def Pr {n : ℕ} : List (Fin n) → Finset (Fin n) → ℕ → FKAlg R n
  | [], _, r => if r = 0 then 1 else 0
  | i :: ρ, A, r =>
    ∑ q ∈ (NL A).filter (fun q => q.length ≤ r), xRow R i q * Pr ρ (A \ q.toFinset) (r - q.length)

/-- `P_k(r) = P((0, …, k-1); {k, …, n-1}; r)`: the low indices and the high indices, 0-based. -/
noncomputable def Pblk (n k r : ℕ) : FKAlg R n :=
  Pr R ((List.finRange n).filter fun i => (i : ℕ) < k) (Finset.univ.filter fun c : Fin n => k ≤ (c : ℕ)) r

/-- The partial Dunkl element `Θ_j(ρ; A) = Σ_{s ∈ ρ ∪ A} [j s]`. For `ρ = [0, …, m-1]`, `j = m`
and `A = {m+1, …, n-1}` (0-based), it is the Dunkl element `θ_{m+1}`. -/
noncomputable def ThetaPart {n : ℕ} (j : Fin n) (ρ : List (Fin n)) (A : Finset (Fin n)) :
    FKAlg R n :=
  ∑ s ∈ ρ.toFinset ∪ A, br R j s

/-! #### Membership in `NL`, unfolding `Pr`, and the words of `P(ρ; A; r)` -/

section BlocksAux
variable {n : ℕ}

theorem mem_NL_iff (A : Finset (Fin n)) (q : List (Fin n)) : q ∈ NL A ↔ q.Nodup ∧ ∀ x ∈ q, x ∈ A := by
  simp only [NL, Finset.mem_biUnion, Finset.mem_powerset, Multiset.mem_toFinset,
    Multiset.mem_lists_iff]
  constructor
  · rintro ⟨B, hB, hq⟩
    replace hq : B.val = (q : Multiset (Fin n)) := hq
    have hnd : (q : Multiset (Fin n)).Nodup := hq ▸ B.nodup
    refine ⟨Multiset.coe_nodup.mp hnd, fun x hx => hB ?_⟩
    rw [← Finset.mem_val, hq]
    exact Multiset.mem_coe.mpr hx
  · rintro ⟨hnd, hA⟩
    refine ⟨q.toFinset, fun x hx => hA x (List.mem_toFinset.mp hx), ?_⟩
    rw [List.toFinset_val, List.dedup_eq_self.mpr hnd]
    rfl

theorem mem_NL_sdiff (A : Finset (Fin n)) (q p : List (Fin n)) :
    p ∈ NL (A \ q.toFinset) ↔ p.Nodup ∧ ∀ x ∈ p, x ∈ A ∧ x ∉ q := by
  simp [mem_NL_iff]

theorem Pr_nil_eq (A : Finset (Fin n)) (t : ℕ) : Pr R [] A t = if t = 0 then 1 else 0 := by
  simp [Pr]

theorem Pr_cons_eq (i : Fin n) (ρ : List (Fin n)) (A : Finset (Fin n)) (t : ℕ) :
    Pr R (i :: ρ) A t =
      ∑ q ∈ (NL A).filter (fun q => q.length ≤ t), xRow R i q * Pr R ρ (A \ q.toFinset) (t - q.length) := by
  simp [Pr]

/-- The word `[i q₁][i q₂]⋯` of the letters `[i c]`, `c ∈ q`, `i < c` (others are dropped). -/
def rowWord (i : Fin n) (q : List (Fin n)) : List (Gen n) :=
  q.filterMap fun c => if h : i < c then some ⟨(i, c), h⟩ else none

theorem rowWord_nil (i : Fin n) : rowWord i [] = [] := rfl

theorem rowWord_cons (i c : Fin n) (q : List (Fin n)) (h : i < c) :
    rowWord i (c :: q) = ⟨(i, c), h⟩ :: rowWord i q := by
  simp [rowWord, h]

theorem mono_rowWord (i : Fin n) (q : List (Fin n)) (hq : ∀ c ∈ q, i < c) :
    mono R (rowWord i q) = xRow R i q := by
  induction q with
  | nil => simp [rowWord_nil, mono_nil]
  | cons c q ih =>
    rw [rowWord_cons i c q (hq c List.mem_cons_self), mono_cons, gen_eq_br, xRow_cons,
      ih (fun c' h => hq c' (List.mem_cons_of_mem _ h))]

theorem rowWord_rows (i : Fin n) (q : List (Fin n)) : ∀ a ∈ rowWord i q, a.1.1 = i := by
  intro a ha
  simp only [rowWord, List.mem_filterMap] at ha
  obtain ⟨c, -, h⟩ := ha
  split_ifs at h with h'
  cases h
  rfl

theorem rowWord_cols (i : Fin n) (q : List (Fin n)) (hq : ∀ c ∈ q, i < c) :
    (rowWord i q).map (fun a => a.1.2) = q := by
  induction q with
  | nil => rfl
  | cons c q ih =>
    rw [rowWord_cons i c q (hq c List.mem_cons_self), List.map_cons,
      ih (fun c' h => hq c' (List.mem_cons_of_mem _ h))]

theorem length_rowWord (i : Fin n) (q : List (Fin n)) (hq : ∀ c ∈ q, i < c) :
    (rowWord i q).length = q.length := by
  have := congrArg List.length (rowWord_cols i q hq)
  simpa using this

theorem rowWord_append_inj (i : Fin n) {q q₂ : List (Fin n)} {w w₂ : List (Gen n)}
    (hq : ∀ c ∈ q, i < c) (hq₂ : ∀ c ∈ q₂, i < c)
    (hw : ∀ a ∈ w, a.1.1 ≠ i) (hw₂ : ∀ a ∈ w₂, a.1.1 ≠ i)
    (h : rowWord i q ++ w = rowWord i q₂ ++ w₂) : q = q₂ ∧ w = w₂ := by
  induction q generalizing q₂ with
  | nil =>
    cases q₂ with
    | nil => exact ⟨rfl, by simpa [rowWord_nil] using h⟩
    | cons c q₂ =>
      rw [rowWord_nil, rowWord_cons i c q₂ (hq₂ c List.mem_cons_self), List.nil_append,
        List.cons_append] at h
      rw [h] at hw
      exact absurd rfl (hw _ List.mem_cons_self)
  | cons c q ih =>
    cases q₂ with
    | nil =>
      rw [rowWord_nil, rowWord_cons i c q (hq c List.mem_cons_self), List.nil_append,
        List.cons_append] at h
      rw [← h] at hw₂
      exact absurd rfl (hw₂ _ List.mem_cons_self)
    | cons c₂ q₂ =>
      rw [rowWord_cons i c q (hq c List.mem_cons_self),
        rowWord_cons i c₂ q₂ (hq₂ c₂ List.mem_cons_self), List.cons_append, List.cons_append] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      have hc : c = c₂ := by
        have := congrArg (fun a : Gen n => a.1.2) h1
        simpa using this
      obtain ⟨rfl, rfl⟩ := ih (fun c' h => hq c' (List.mem_cons_of_mem _ h))
        (fun c' h => hq₂ c' (List.mem_cons_of_mem _ h)) h2
      exact ⟨by rw [hc], rfl⟩

theorem exists_rowWord_append (i : Fin n) (w : List (Gen n)) :
    ∃ q w', w = rowWord i q ++ w' ∧ (∀ c ∈ q, i < c) ∧ ∀ a ∈ w'.head?, a.1.1 ≠ i := by
  induction w with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a w ih =>
    by_cases ha : a.1.1 = i
    · obtain ⟨q, w', rfl, hq, hw'⟩ := ih
      have hlt : i < a.1.2 := ha ▸ a.2
      refine ⟨a.1.2 :: q, w', ?_, ?_, hw'⟩
      · rw [rowWord_cons i a.1.2 q hlt, List.cons_append]
        congr 1
        exact Subtype.ext (Prod.ext ha rfl)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hlt
        · exact hq c hc
    · exact ⟨[], a :: w, rfl, by simp, by simpa using ha⟩

/-- The words of length `r` whose letters `[i c]` have `i ∈ ρ` and `c ∈ A`, with the first
indices `i` weakly increasing and the second indices `c` distinct. -/
def PrWords (ρ : List (Fin n)) (A : Finset (Fin n)) (r : ℕ) : Finset (List (Gen n)) :=
  ((Finset.univ : Finset (Fin r → Gen n)).image List.ofFn).filter fun w =>
    (∀ a ∈ w, a.1.1 ∈ ρ ∧ a.1.2 ∈ A) ∧ (w.map fun a => a.1.1).Pairwise (· ≤ ·) ∧
      (w.map fun a => a.1.2).Nodup

theorem mem_PrWords (ρ : List (Fin n)) (A : Finset (Fin n)) (r : ℕ) (w : List (Gen n)) :
    w ∈ PrWords ρ A r ↔ w.length = r ∧ (∀ a ∈ w, a.1.1 ∈ ρ ∧ a.1.2 ∈ A) ∧
      (w.map fun a => a.1.1).Pairwise (· ≤ ·) ∧ (w.map fun a => a.1.2).Nodup := by
  simp only [PrWords, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨w.get, List.ofFn_get w⟩

theorem Pr_eq_sum_PrWords (ρ : List (Fin n)) (A : Finset (Fin n)) (r : ℕ)
    (hρ : ρ.Pairwise (· < ·)) (hρA : ∀ i ∈ ρ, ∀ c ∈ A, i < c) :
    Pr R ρ A r = ∑ w ∈ PrWords ρ A r, mono R w := by
  induction ρ generalizing A r with
  | nil =>
    rw [Pr_nil_eq]
    split_ifs with hr
    · subst hr
      have : PrWords [] A 0 = {[]} := by
        ext w
        simp only [mem_PrWords, Finset.mem_singleton]
        constructor
        · rintro ⟨hl, -⟩
          exact List.length_eq_zero_iff.mp hl
        · rintro rfl
          simp
      rw [this, Finset.sum_singleton, mono_nil]
    · have : PrWords [] A r = ∅ := by
        ext w
        simp only [mem_PrWords, Finset.notMem_empty, iff_false]
        rintro ⟨hl, hw, -⟩
        cases w with
        | nil => exact hr hl.symm
        | cons a w => exact List.not_mem_nil (hw a List.mem_cons_self).1
      rw [this, Finset.sum_empty]
  | cons i ρ ih =>
    have hi : ∀ x ∈ ρ, i < x := (List.pairwise_cons.mp hρ).1
    have hρ' := (List.pairwise_cons.mp hρ).2
    have hiρ : i ∉ ρ := fun h => lt_irrefl i (hi i h)
    rw [Pr_cons_eq]
    have step : ∀ q ∈ (NL A).filter (fun q => q.length ≤ r),
        xRow R i q * Pr R ρ (A \ q.toFinset) (r - q.length) =
          ∑ w' ∈ PrWords ρ (A \ q.toFinset) (r - q.length), mono R (rowWord i q ++ w') := by
      intro q hq
      have hqA := ((mem_NL_iff A q).mp (Finset.mem_filter.mp hq).1).2
      rw [ih _ _ hρ' (fun i' hi' c hc =>
        hρA i' (List.mem_cons_of_mem _ hi') c (Finset.mem_sdiff.mp hc).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [mono_append, mono_rowWord R i q (fun c hc => hρA i List.mem_cons_self c (hqA c hc))]
    rw [Finset.sum_congr rfl step, Finset.sum_sigma']
    apply Finset.sum_bij (fun x _ => rowWord i x.1 ++ x.2)
    · rintro ⟨q, w'⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_NL_iff, mem_PrWords, Finset.mem_sdiff,
        List.mem_toFinset] at hx
      obtain ⟨⟨⟨hq, hqA⟩, hqr⟩, hl, hw'1, hw'2, hw'3⟩ := hx
      have hqi : ∀ c ∈ q, i < c := fun c hc => hρA i List.mem_cons_self c (hqA c hc)
      rw [mem_PrWords]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.length_append, length_rowWord i q hqi]
        dsimp only at hl ⊢
        omega
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · have h1 := rowWord_rows i q a ha
          refine ⟨h1 ▸ List.mem_cons_self, hqA _ ?_⟩
          rw [← rowWord_cols i q hqi]
          exact List.mem_map_of_mem ha
        · exact ⟨List.mem_cons_of_mem _ (hw'1 a ha).1, (hw'1 a ha).2.1⟩
      · rw [List.map_append, List.pairwise_append]
        refine ⟨List.pairwise_of_forall_mem_list fun a ha b hb => ?_, hw'2, fun a ha b hb => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
          rw [rowWord_rows i q x hx, rowWord_rows i q y hy]
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
          rw [rowWord_rows i q x hx]
          exact le_of_lt (hi _ (hw'1 y hy).1)
      · rw [List.map_append, List.nodup_append, rowWord_cols i q hqi]
        refine ⟨hq, hw'3, fun a ha b hb e => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        exact (hw'1 x hx).2.2 (e ▸ ha)
    · rintro ⟨q, w'⟩ hx ⟨q₂, w'₂⟩ hx₂ e
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_NL_iff, mem_PrWords] at hx hx₂
      have hqi : ∀ c ∈ q, i < c := fun c hc => hρA i List.mem_cons_self c (hx.1.1.2 c hc)
      have hqi₂ : ∀ c ∈ q₂, i < c := fun c hc => hρA i List.mem_cons_self c (hx₂.1.1.2 c hc)
      have hwi : ∀ a ∈ w', a.1.1 ≠ i := fun a ha h => hiρ (h ▸ (hx.2.2.1 a ha).1)
      have hwi₂ : ∀ a ∈ w'₂, a.1.1 ≠ i := fun a ha h => hiρ (h ▸ (hx₂.2.2.1 a ha).1)
      obtain ⟨rfl, rfl⟩ := rowWord_append_inj i hqi hqi₂ hwi hwi₂ e
      rfl
    · intro w hw
      obtain ⟨q, w', rfl, hqi, hhead⟩ := exists_rowWord_append i w
      rw [mem_PrWords] at hw
      obtain ⟨hl, hw1, hw2, hw3⟩ := hw
      rw [List.map_append, List.nodup_append, rowWord_cols i q hqi] at hw3
      rw [List.map_append, List.pairwise_append] at hw2
      have hrows : ∀ a ∈ w', a.1.1 ∈ ρ := by
        intro a ha
        obtain ⟨b, w'', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ha)
        have hb : b.1.1 ≠ i := hhead b (by simp)
        have hbρ : b.1.1 ∈ ρ := by
          have := (hw1 b (by simp)).1
          rcases List.mem_cons.mp this with h | h
          · exact absurd h hb
          · exact h
        have hba : b.1.1 ≤ a.1.1 := by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact le_rfl
          · rw [List.map_cons, List.pairwise_cons] at hw2
            exact hw2.2.1.1 _ (List.mem_map_of_mem ha')
        have hlt : i < a.1.1 := lt_of_lt_of_le (hi _ hbρ) hba
        rcases List.mem_cons.mp (hw1 a (by simp [ha])).1 with h | h
        · exact absurd h (ne_of_gt hlt)
        · exact h
      refine ⟨⟨q, w'⟩, ?_, rfl⟩
      have hlen : (rowWord i q ++ w').length = q.length + w'.length := by
        rw [List.length_append, length_rowWord i q hqi]
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_NL_iff, mem_PrWords, Finset.mem_sdiff,
        List.mem_toFinset]
      refine ⟨⟨⟨hw3.1, fun c hc => ?_⟩, by omega⟩, by omega, fun a ha => ⟨hrows a ha,
        (hw1 a (List.mem_append_right _ ha)).2, fun hc => hw3.2.2 _ hc _ (List.mem_map_of_mem ha) rfl⟩,
        hw2.2.1, hw3.2.1⟩
      rw [← rowWord_cols i q hqi] at hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact (hw1 a (List.mem_append_left _ ha)).2
    · intros
      rfl

theorem PrWords_eq_HSet (n k r : ℕ) :
    PrWords ((List.finRange n).filter fun i => (i : ℕ) < k)
      (Finset.univ.filter fun c : Fin n => k ≤ (c : ℕ)) r = HSet n k r := by
  ext w
  rw [mem_PrWords, mem_HSet]
  simp only [IsHWord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_univ]

end BlocksAux

/-- `P_k(r) = Σ_{m ∈ 𝓗_{k,n}(r)} m`: cutting a word of `𝓗_{k,n}(r)` into its blocks. -/
theorem Pblk_eq_sum_HSet (n k r : ℕ) : Pblk R n k r = ∑ w ∈ HSet n k r, mono R w := by
  unfold Pblk
  rw [Pr_eq_sum_PrWords R _ _ r ((List.pairwise_lt_finRange n).filter _), PrWords_eq_HSet]
  intro i hi c hc
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ] at hi hc
  exact Fin.lt_def.mpr (by omega)

end FKAlg

/-! ### Commutation with `P(ρ; A; t)`, splitting off the last index, and two bijections -/

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

theorem mem_NL (A : Finset (Fin n)) (q : List (Fin n)) : q ∈ NL A ↔ q.Nodup ∧ ∀ x ∈ q, x ∈ A :=
  mem_NL_iff A q

/-- `[ab]` commutes with `P(ρ; A; t)` if `a, b ∉ ρ ∪ A`. -/
theorem commute_br_Pr (a b : Fin n) (ρ : List (Fin n)) (A : Finset (Fin n)) (t : ℕ)
    (ha : a ∉ ρ ∧ a ∉ A) (hb : b ∉ ρ ∧ b ∉ A) : Commute (br R a b) (Pr R ρ A t) := by
  induction ρ generalizing A t with
  | nil =>
    simp only [Pr]
    split_ifs
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | cons i ρ ih =>
    simp only [Pr]
    apply Commute.sum_right
    intro q hq
    have hq' := ((mem_NL_iff A q).mp (Finset.mem_filter.mp hq).1).2
    apply Commute.mul_right
    · apply commute_br_xRow
      · simp only [List.mem_cons, not_or]
        exact ⟨fun h => ha.1 (h ▸ List.mem_cons_self ..), fun h => ha.2 (hq' a h)⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨fun h => hb.1 (h ▸ List.mem_cons_self ..), fun h => hb.2 (hq' b h)⟩
    · apply ih
      · exact ⟨fun h => ha.1 (List.mem_cons_of_mem _ h), fun h => ha.2 (Finset.mem_sdiff.mp h).1⟩
      · exact ⟨fun h => hb.1 (List.mem_cons_of_mem _ h), fun h => hb.2 (Finset.mem_sdiff.mp h).1⟩

/-- The last index `j` of `ρ ++ [j]` as a right factor:
`P(ρ ++ [j]; A; t) = Σ_{p ∈ NL(A), |p| ≤ t} P(ρ; A ∖ p; t - |p|) · x_j(p)`. -/
theorem Pr_append (ρ : List (Fin n)) (j : Fin n) (A : Finset (Fin n)) (t : ℕ) :
    Pr R (ρ ++ [j]) A t =
      ∑ p ∈ (NL A).filter (fun p => p.length ≤ t), Pr R ρ (A \ p.toFinset) (t - p.length) * xRow R j p := by
  induction ρ generalizing A t with
  | nil =>
    simp only [List.nil_append, Pr_cons_eq, Pr_nil_eq, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul]
  | cons i ρ ih =>
    rw [List.cons_append, Pr_cons_eq]
    simp_rw [ih, Finset.mul_sum, Pr_cons_eq, Finset.sum_mul]
    rw [Finset.sum_comm' (t' := (NL A).filter (fun p => p.length ≤ t))
      (s' := fun p => (NL (A \ p.toFinset)).filter (fun q => q.length ≤ t - p.length))]
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [mul_assoc, sdiff_sdiff_comm, Nat.sub_sub, Nat.sub_sub, Nat.add_comm]
    · intro q p
      simp only [Finset.mem_filter, mem_NL_iff, Finset.mem_sdiff, List.mem_toFinset]
      constructor
      · rintro ⟨⟨⟨hq, hqA⟩, hqt⟩, ⟨hp, hpA⟩, hpt⟩
        exact ⟨⟨⟨hq, fun x hx => ⟨hqA x hx, fun h => (hpA x h).2 hx⟩⟩, by omega⟩,
          ⟨hp, fun x hx => (hpA x hx).1⟩, by omega⟩
      · rintro ⟨⟨⟨hq, hqA⟩, hqt⟩, ⟨hp, hpA⟩, hpt⟩
        exact ⟨⟨⟨hq, fun x hx => (hqA x hx).1⟩, by omega⟩,
          ⟨hp, fun x hx => ⟨hpA x hx, fun h => (hqA x h).2 hx⟩⟩, by omega⟩

/-- For `j ∉ A`, the lists of `NL(A ∪ {j})` are the lists of `NL(A)` and the lists `p ++ j :: q`
with `p, q ∈ NL(A)` disjoint. -/
theorem sum_NL_insert {M : Type*} [AddCommMonoid M] (A : Finset (Fin n)) (j : Fin n) (hj : j ∉ A)
    (f : List (Fin n) → M) :
    ∑ q ∈ NL (insert j A), f q =
      ∑ q ∈ NL A, f q +
        ∑ pq ∈ (NL A ×ˢ NL A).filter (fun pq => Disjoint pq.1.toFinset pq.2.toFinset),
          f (pq.1 ++ j :: pq.2) := by
  rw [← Finset.sum_filter_not_add_sum_filter (NL (insert j A)) (fun q => j ∈ q)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_filter, mem_NL_iff, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hq, hqA⟩, hjq⟩
      exact ⟨hq, fun x hx => (hqA x hx).resolve_left (fun h => hjq (h ▸ hx))⟩
    · rintro ⟨hq, hqA⟩
      exact ⟨⟨hq, fun x hx => Or.inr (hqA x hx)⟩, fun h => hj (hqA j h)⟩
  · symm
    apply Finset.sum_bij (fun pq _ => pq.1 ++ j :: pq.2)
    · rintro ⟨p, q⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, mem_NL_iff, Finset.disjoint_left,
        List.mem_toFinset] at h
      obtain ⟨⟨⟨hp, hpA⟩, hq, hqA⟩, hd⟩ := h
      simp only [Finset.mem_filter, mem_NL_iff, Finset.mem_insert, PieriList.nodup_append_cons_iff]
      refine ⟨⟨⟨hp, hq, fun h => hj (hpA j h), fun h => hj (hqA j h), hd⟩, ?_⟩, by simp⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact Or.inr (hpA x hx)
      · exact Or.inl rfl
      · exact Or.inr (hqA x hx)
    · rintro ⟨p, q⟩ h ⟨p', q'⟩ h' e
      simp only [Finset.mem_filter, Finset.mem_product, mem_NL_iff] at h h'
      have := PieriList.append_cons_inj_of_notMem (fun hh => hj (h.1.1.2 j hh)) (fun hh => hj (h'.1.1.2 j hh)) e
      exact Prod.ext this.1 this.2
    · intro q hq
      simp only [Finset.mem_filter, mem_NL_iff, Finset.mem_insert] at hq
      obtain ⟨⟨hnd, hqA⟩, hjq⟩ := hq
      obtain ⟨p, q'', rfl⟩ := List.append_of_mem hjq
      obtain ⟨hp, hq, hjp, hjq'', hd⟩ := PieriList.nodup_append_cons_iff.mp hnd
      refine ⟨(p, q''), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, mem_NL_iff, Finset.disjoint_left,
        List.mem_toFinset]
      refine ⟨⟨⟨hp, fun x hx => ?_⟩, hq, fun x hx => ?_⟩, hd⟩
      · exact (hqA x (by simp [hx])).resolve_left (fun e => hjp (e ▸ hx))
      · exact (hqA x (by simp [hx])).resolve_left (fun e => hjq'' (e ▸ hx))
    · intros; rfl

/-- Re-splitting: `(p, q'', e) ↦ (take e p ++ q'', e, drop e p)` is a bijection from the triples
with `p, q''` disjoint in `NL(A)` and `1 ≤ e ≤ |p|` to the triples `(q, e, p')` with `q ∈ NL(A)`,
`1 ≤ e ≤ |q|` and `p' ∈ NL(A ∖ q)`. -/
theorem sum_resplit {M : Type*} [AddCommMonoid M] (A : Finset (Fin n))
    (f : List (Fin n) → List (Fin n) → ℕ → M) :
    ∑ pq ∈ (NL A ×ˢ NL A).filter (fun pq => Disjoint pq.1.toFinset pq.2.toFinset),
        ∑ e ∈ Finset.Icc 1 pq.1.length, f (pq.1.take e ++ pq.2) (pq.1.drop e) e =
      ∑ q ∈ NL A, ∑ e ∈ Finset.Icc 1 q.length, ∑ p' ∈ NL (A \ q.toFinset), f q p' e := by
  have hL := Finset.sum_sigma' ((NL A ×ˢ NL A).filter (fun pq => Disjoint pq.1.toFinset pq.2.toFinset))
    (fun pq => Finset.Icc 1 pq.1.length) (fun pq e => f (pq.1.take e ++ pq.2) (pq.1.drop e) e)
  have hR := Finset.sum_sigma' (NL A)
    (fun q => (Finset.Icc 1 q.length).sigma (fun _ => NL (A \ q.toFinset)))
    (fun q y => f q y.2 y.1)
  have hR' : ∀ q : List (Fin n),
      ∑ y ∈ (Finset.Icc 1 q.length).sigma (fun _ => NL (A \ q.toFinset)), f q y.2 y.1 =
        ∑ e ∈ Finset.Icc 1 q.length, ∑ p' ∈ NL (A \ q.toFinset), f q p' e := fun q =>
    (Finset.sum_sigma' (Finset.Icc 1 q.length) (fun _ => NL (A \ q.toFinset))
      (fun e p' => f q p' e)).symm
  simp only [hR'] at hR
  rw [hL, hR]
  refine Finset.sum_bij'
    (fun x _ => (⟨x.1.1.take x.2 ++ x.1.2, ⟨x.2, x.1.1.drop x.2⟩⟩ :
      Σ _ : List (Fin n), Σ _ : ℕ, List (Fin n)))
    (fun y _ => (⟨(y.1.take y.2.1 ++ y.2.2, y.1.drop y.2.1), y.2.1⟩ :
      Σ _ : List (Fin n) × List (Fin n), ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p, q⟩, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, mem_NL_iff,
      Finset.disjoint_left, List.mem_toFinset, Finset.mem_Icc] at h
    obtain ⟨⟨⟨⟨hp, hpA⟩, hq, hqA⟩, hd⟩, he1, he2⟩ := h
    simp only [Finset.mem_sigma, mem_NL_iff, Finset.mem_Icc, Finset.mem_sdiff, List.mem_toFinset,
      List.length_append, List.length_take, List.mem_append, List.nodup_append]
    refine ⟨⟨⟨hp.sublist (List.take_sublist _ _), hq, fun a ha b hb e => ?_⟩, fun x hx => ?_⟩,
      ⟨he1, by omega⟩, hp.sublist (List.drop_sublist _ _), fun x hx => ⟨hpA x (List.mem_of_mem_drop hx),
        ?_⟩⟩
    · exact hd (List.mem_of_mem_take ha) (e ▸ hb)
    · rcases hx with hx | hx
      · exact hpA x (List.mem_of_mem_take hx)
      · exact hqA x hx
    · rintro (h | h)
      · exact PieriList.notMem_drop_of_mem_take hp h hx
      · exact hd (List.mem_of_mem_drop hx) h
  · rintro ⟨q, e, p'⟩ h
    simp only [Finset.mem_sigma, mem_NL_iff, Finset.mem_Icc, Finset.mem_sdiff, List.mem_toFinset] at h
    obtain ⟨⟨hq, hqA⟩, ⟨he1, he2⟩, hp', hp'A⟩ := h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, mem_NL_iff,
      Finset.disjoint_left, List.mem_toFinset, Finset.mem_Icc, List.length_append, List.length_take,
      List.mem_append, List.nodup_append]
    refine ⟨⟨⟨⟨⟨hq.sublist (List.take_sublist _ _), hp', fun a ha b hb e => ?_⟩, fun x hx => ?_⟩,
      hq.sublist (List.drop_sublist _ _), fun x hx => hqA x (List.mem_of_mem_drop hx)⟩, ?_⟩,
      he1, by omega⟩
    · exact (hp'A b hb).2 (e ▸ List.mem_of_mem_take ha)
    · rcases hx with hx | hx
      · exact hqA x (List.mem_of_mem_take hx)
      · exact (hp'A x hx).1
    · rintro x (hx | hx) hx'
      · exact PieriList.notMem_drop_of_mem_take hq hx hx'
      · exact (hp'A x hx).2 (List.mem_of_mem_drop hx')
  · rintro ⟨⟨p, q⟩, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    have hl : (p.take e).length = e := List.length_take_of_le h.2.2
    simp only [List.take_left' hl, List.drop_left' hl, List.take_append_drop]
  · rintro ⟨q, e, p'⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    have hl : (q.take e).length = e := List.length_take_of_le h.2.1.2
    simp only [List.take_left' hl, List.drop_left' hl, List.take_append_drop]
  · intros; rfl

end FKAlg

end FKNonneg
