import FKNonneg.Family.Survive
import FKNonneg.Family.Lifts
import FKNonneg.Symm.Complete

/-!
# Counting the surviving lifts

Lemma 5.5 (`lem_count`) and the example after it (`lem_count_example`): the number of lifts
`(m̂₁, m̂₂) ∈ 𝓗_{3,N}(r_1 + d_1) × 𝓗_{3,N}(r_2 + d_2)` of `(m₁, m₂)` that survive `δ` is
`[x^μ] h_{d_1}(x_{U_1}) h_{d_2}(x_{U_2})`.

The proof matches the surviving lifts with the pairs `(α, β)` of exponent vectors with `α + β = μ`,
`α` supported on `U_1` of degree `d_1` and `β` supported on `U_2` of degree `d_2`
(`CountAux.survivors_eq`). In Lean, `s` is `r_1`, `χ t = q_{9+t} - 1`, and a label `t : Fin d`
(often named `q`) is the paper's `ℓ = 9 + t`.
-/

open MvPolynomial

namespace FKNonneg

/-! ### Auxiliary lemmas -/

namespace CountAux

open SurviveAux LiftsAux

variable {d : ℕ}

/-! ### Generic list lemmas -/

theorem flatMap_ite_eq {α β : Type*} [DecidableEq α] (F : α → List β) (x₀ : α) :
    ∀ (l : List α), l.Nodup → (x₀ ∉ l → F x₀ = []) →
      l.flatMap (fun x => if x = x₀ then F x else []) = F x₀
  | [], _, hF => by simp [hF (List.not_mem_nil)]
  | a :: l, hl, hF => by
    rw [List.flatMap_cons]
    rw [List.nodup_cons] at hl
    by_cases ha : a = x₀
    · subst ha
      simp only [ite_true]
      rw [List.flatMap_eq_nil_iff.mpr, List.append_nil]
      intro x hx
      have hxa : x ≠ a := fun h => hl.1 (h ▸ hx)
      simp only [hxa, ite_false]
    · simp only [ha, ite_false, List.nil_append]
      exact flatMap_ite_eq F x₀ l hl.2 (fun h => hF (by simp [h, Ne.symm ha]))

theorem filter_map_pair (l : List (Fin d)) (y c : Fin 8) :
    (l.map fun q => (q, y)).filter (fun e => e.2 = c) =
      if y = c then l.map (fun q => (q, c)) else [] := by
  split_ifs with h
  · subst h
    rw [List.filter_eq_self]
    intro e he
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp he
    simp
  · rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp he
    simpa using h

/-- The labels `ℓ` with `q_ℓ = c`, in increasing order. -/
def Sc (χ : Fin d → Fin 8) (c : Fin 8) : List (Fin d) := (List.finRange d).filter fun q => χ q = c

theorem mem_Sc (χ : Fin d → Fin 8) (c : Fin 8) (q : Fin d) : q ∈ Sc χ c ↔ χ q = c := by
  simp [Sc]

theorem pairwise_Sc (χ : Fin d → Fin 8) (c : Fin 8) : (Sc χ c).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange d).filter _

theorem nodup_Sc (χ : Fin d → Fin 8) (c : Fin 8) : (Sc χ c).Nodup :=
  (pairwise_Sc χ c).nodup

theorem length_Sc (χ : Fin d → Fin 8) (c : Fin 8) : (Sc χ c).length = muVec χ c := by
  have h1 : muVec χ c = (Finset.univ.filter fun q => χ q = c).card := by
    simp [muVec]
  have h2 : (Finset.univ.filter fun q => χ q = c) = (Sc χ c).toFinset := by
    ext q; simp [mem_Sc]
  rw [h1, h2, List.card_toFinset, (nodup_Sc χ c).dedup]

/-! ### The conditions of Lemma 5.4 on pairs of labels and colors -/

/-- The pairs `(label, color)` of the inserted letters in a list of labels and colors. -/
def lcOf (L : List (Option (Fin d) × Fin 8)) : List (Fin d × Fin 8) :=
  L.filterMap fun e => e.1.map fun q => (q, e.2)

theorem lcOf_append (L L' : List (Option (Fin d) × Fin 8)) :
    lcOf (L ++ L') = lcOf L ++ lcOf L' := List.filterMap_append

/-- Conditions (a), (b) and (c) of Lemma 5.4 on a list of pairs `(label, color)`. -/
def critLC (χ : Fin d → Fin 8) (L : List (Fin d × Fin 8)) : Prop :=
  (∀ q, (L.map Prod.fst).count q = 1) ∧ (∀ e ∈ L, e.2 = χ e.1) ∧
    L.Pairwise fun e e' => e.2 = e'.2 → e.1 < e'.1

theorem count_lcOf (L : List (Option (Fin d) × Fin 8)) (q : Fin d) :
    ((lcOf L).map Prod.fst).count q = (L.map Prod.fst).count (some q) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨o, c⟩ := e
    cases o with
    | none => simpa [lcOf, List.count_cons] using ih
    | some q' =>
      simp only [lcOf, List.filterMap_cons, Option.map_some, List.map_cons, List.count_cons] at ih ⊢
      rw [ih]
      by_cases h : q' = q <;> simp [h]

theorem mem_lcOf (L : List (Option (Fin d) × Fin 8)) (e : Fin d × Fin 8) :
    e ∈ lcOf L ↔ (some e.1, e.2) ∈ L := by
  simp only [lcOf, List.mem_filterMap]
  constructor
  · rintro ⟨⟨o, c⟩, h, h'⟩
    obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact h
  · intro h
    exact ⟨_, h, rfl⟩

theorem critL_iff_critLC (χ : Fin d → Fin 8) (L : List (Option (Fin d) × Fin 8)) :
    critL χ L ↔ critLC χ (lcOf L) := by
  unfold critL critLC
  apply and_congr
  · exact forall_congr' fun q => by rw [count_lcOf]
  apply and_congr
  · constructor
    · intro h e he
      exact h _ ((mem_lcOf L e).mp he) e.1 rfl
    · intro h e he q hq
      obtain ⟨o, c⟩ := e
      simp only at hq
      subst hq
      exact h (q, c) ((mem_lcOf L _).mpr he)
  · unfold lcOf
    rw [List.pairwise_filterMap]
    apply List.Pairwise.iff
    intro e e'
    unfold Rel
    constructor
    · intro h b hb b' hb' hc
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hb'
      exact h q q' hq hq' hc
    · intro h q q' hq hq' hc
      exact h (q, e.2) (by rw [hq]; rfl) (q', e'.2) (by rw [hq']; rfl) hc

/-- A list is pairwise related within each color iff it is so in each color class. -/
theorem pairwise_iff_filter (R : Fin d × Fin 8 → Fin d × Fin 8 → Prop)
    (hR : ∀ e e', e.2 ≠ e'.2 → R e e') :
    ∀ (L : List (Fin d × Fin 8)), L.Pairwise R ↔ ∀ c, (L.filter fun e => e.2 = c).Pairwise R
  | [] => by simp
  | a :: L => by
    rw [List.pairwise_cons, pairwise_iff_filter R hR L]
    constructor
    · rintro ⟨h1, h2⟩ c
      rw [List.filter_cons]
      split_ifs with h
      · rw [List.pairwise_cons]
        exact ⟨fun b hb => h1 b (List.mem_of_mem_filter hb), h2 c⟩
      · exact h2 c
    · intro h
      refine ⟨fun b hb => ?_, fun c => ?_⟩
      · by_cases hab : a.2 = b.2
        · have := h a.2
          simp only [List.filter_cons, decide_true, ite_true, List.pairwise_cons] at this
          exact this.1 b (List.mem_filter.mpr ⟨hb, by simp [hab]⟩)
        · exact hR a b hab
      · exact (h c).sublist ((List.sublist_cons_self a L).filter _)

theorem critLC_iff (χ : Fin d → Fin 8) (L : List (Fin d × Fin 8)) :
    critLC χ L ↔ ∀ c, (L.filter fun e => e.2 = c) = (Sc χ c).map fun q => (q, c) := by
  constructor
  · rintro ⟨hcnt, hcol, hpw⟩ c
    set F := L.filter fun e => e.2 = c with hF
    have hFc : ∀ e ∈ F, e.2 = c := fun e he => by simpa using (List.mem_filter.mp he).2
    have h1 : F = (F.map Prod.fst).map fun q => (q, c) := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id F]
      apply List.map_congr_left
      intro e he
      simp [← hFc e he]
    rw [h1]
    congr 1
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    · rw [List.pairwise_map]
      exact (hpw.filter _).imp_of_mem fun he he' h => h ((hFc _ he).trans (hFc _ he').symm)
    · exact pairwise_Sc χ c
    · intro q
      rw [mem_Sc]
      constructor
      · intro hq
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
        rw [← hcol e (List.mem_of_mem_filter he)]
        exact hFc e he
      · intro hq
        have : q ∈ L.map Prod.fst := List.count_pos_iff.mp (by rw [hcnt q]; omega)
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp this
        exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hcol e he, hq]⟩, rfl⟩
  · intro h
    have hcol : ∀ e ∈ L, e.2 = χ e.1 := by
      intro e he
      have : e ∈ L.filter fun e' => e'.2 = e.2 := List.mem_filter.mpr ⟨he, by simp⟩
      rw [h e.2] at this
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp this
      have := (mem_Sc χ _ q).mp hq
      rw [← hqe]
      exact this.symm
    refine ⟨fun q => ?_, hcol, ?_⟩
    · have hL : L = (L.map Prod.fst).map fun q => (q, χ q) := by
        rw [List.map_map]
        conv_lhs => rw [← List.map_id L]
        apply List.map_congr_left
        intro e he
        simp [← hcol e he]
      have hinj : Function.Injective fun q : Fin d => (q, χ q) := fun a b h => (Prod.mk.inj h).1
      rw [← List.count_map_of_injective _ _ hinj, ← hL,
        ← List.count_filter (p := fun e => e.2 = χ q) (by simp), h (χ q),
        List.count_map_of_injective _ (fun q' => (q', χ q)) (fun a b h => (Prod.mk.inj h).1)]
      exact List.count_eq_one_of_mem (nodup_Sc χ _) ((mem_Sc χ _ q).mpr rfl)
    · rw [pairwise_iff_filter _ (fun e e' h h' => absurd h' h)]
      intro c
      rw [h c, List.pairwise_map]
      refine (pairwise_Sc χ c).imp ?_
      intro a b h _
      exact h

/-! ### Labels and colors of a lift -/

theorem labelOf_labelLetter (i : Fin 8) (q : Fin d) : labelOf (labelLetter i q) = some q :=
  lab?_labelLetter i q

theorem labelOf_castAdd8 (a : Gen 8) : labelOf (Gen.castAdd8 (d := d) a) = none :=
  lab?_castAdd8 a

theorem colorC_labelLetter (i : Fin 8) (q : Fin d) (r : List (Gen 8)) :
    colorC (labelLetter i q) r = follow r i := by
  unfold colorC
  split_ifs with h
  · rfl
  · exact absurd (by simp) h

@[simp] theorem lcOf_nil : lcOf ([] : List (Option (Fin d) × Fin 8)) = [] := rfl

theorem lcOf_cons_some (q : Fin d) (c : Fin 8) (L : List (Option (Fin d) × Fin 8)) :
    lcOf ((some q, c) :: L) = (q, c) :: lcOf L := rfl

theorem lcOf_cons_none (c : Fin 8) (L : List (Option (Fin d) × Fin 8)) :
    lcOf ((none, c) :: L) = lcOf L := rfl

theorem lcOf_infoC_map_labelLetter (ctx : List (Gen 8)) (i : Fin 8) (l : List (Fin d)) :
    lcOf (infoC ctx (l.map (labelLetter i))) = l.map fun q => (q, follow ctx i) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons, infoC_cons, labelOf_labelLetter, colorC_labelLetter,
      restrictWord_map_labelLetter, List.nil_append, lcOf_cons_some, ih, List.map_cons]

theorem follow_cons_row {a : Gen 8} {i : Fin 8} (ha : a.1.1 = i) (w : List (Gen 8)) :
    follow (a :: w) i = follow w a.1.2 := by
  rw [follow_cons, Gen.perm, ← ha, Equiv.swap_apply_left]

theorem lcOf_infoC_rowLift (ctx : List (Gen 8)) (i : Fin 8) (A : Fin 8 → List (Fin d)) :
    ∀ (b : List (Gen 8)), (∀ a ∈ b, a.1.1 = i) → (b.map fun a => a.1.2).Nodup →
      lcOf (infoC ctx (rowLift i b A)) =
        (b.map (fun a => a.1.2) ++ [i]).flatMap fun x => (A x).map fun q => (q, follow ctx x)
  | [], _, _ => by
    rw [rowLift_nil, lcOf_infoC_map_labelLetter]
    simp
  | a :: b, hb, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := lcOf_infoC_rowLift ctx i A b (fun c hc => hb c (List.mem_cons_of_mem _ hc)) hnd.2
    have hai : a.1.1 = i := hb a List.mem_cons_self
    have hf : follow (a :: b ++ ctx) i = follow ctx a.1.2 := by
      rw [List.cons_append, follow_cons_row hai, follow_append, SlotsAux.follow_fix b]
      intro c hc
      refine ⟨?_, ?_⟩
      · rw [hb c (List.mem_cons_of_mem _ hc), ← hai]
        exact ne_of_lt a.2
      · intro h
        exact hnd.1 (List.mem_map.mpr ⟨c, hc, h⟩)
    rw [rowLift_cons, infoC_append, lcOf_append, infoC_cons, labelOf_castAdd8, lcOf_cons_none, ih,
      restrictWord_castAdd8_cons, restrictWord_rowLift, lcOf_infoC_map_labelLetter, hf]
    simp only [List.map_cons, List.cons_append, List.flatMap_cons]

theorem flatMap_append3 {α β : Type*} (f : α → List β) (X₀ X₁ X₂ : List α) :
    (X₀ ++ (X₁ ++ X₂)).flatMap f = X₀.flatMap f ++ (X₁.flatMap f ++ X₂.flatMap f) := by
  simp [List.flatMap_append]

/-- Letters with a larger low index do not involve the names of the `r`-slots. -/
theorem not_involved {m : List (Gen 8)} (hm : IsHWord 3 m) {r x : Fin 8}
    (hx : x ∈ (m.filter fun a => a.1.1 = r).map (fun a => a.1.2) ++ [r]) {y : Gen 8} (hy : y ∈ m)
    (hry : r < y.1.1) : y.1.1 ≠ x ∧ y.1.2 ≠ x := by
  have hy3 := hm.1 y hy
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have ha' := List.mem_filter.mp ha
    have har : a.1.1 = r := by simpa using ha'.2
    have ha3 := hm.1 a ha'.1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg Fin.val h; omega
    · have := List.inj_on_of_nodup_map hm.2.2 hy ha'.1 h
      subst this
      exact absurd hry (by rw [har]; exact lt_irrefl _)
  · rw [List.mem_singleton] at hx
    subst hx
    refine ⟨fun h => absurd hry (by rw [h]; exact lt_irrefl _), fun h => ?_⟩
    have := congrArg Fin.val h
    have : (x : ℕ) < y.1.1 := hry
    omega

theorem lcOf_infoC_liftWord (m : List (Gen 8)) (hm : IsHWord 3 m) (ctx : List (Gen 8))
    (A : Fin 8 → List (Fin d)) :
    lcOf (infoC ctx (liftWord m A)) =
      (slotList m).flatMap fun x => (A x).map fun q => (q, follow ctx x) := by
  have hrow : ∀ r : Fin 8, ∀ a ∈ m.filter (fun a => a.1.1 = r), a.1.1 = r := fun r => filter_row_mem
  have hnd : ∀ r : Fin 8, ((m.filter fun a => a.1.1 = r).map fun a => a.1.2).Nodup :=
    fun r => hm.2.2.sublist (List.filter_sublist.map _)
  rw [liftWord_eq, infoC_append, infoC_append, lcOf_append, lcOf_append, restrictWord_append,
    restrictWord_rowLift, restrictWord_rowLift, lcOf_infoC_rowLift _ _ _ _ (hrow 0) (hnd 0),
    lcOf_infoC_rowLift _ _ _ _ (hrow 1) (hnd 1), lcOf_infoC_rowLift _ _ _ _ (hrow 2) (hnd 2)]
  unfold slotList
  rw [flatMap_append3]
  congr 1
  · apply List.flatMap_congr
    intro x hx
    rw [follow_append, SlotsAux.follow_fix (_ ++ _) x]
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact not_involved hm hx (List.mem_of_mem_filter hy) (by rw [hrow 1 y hy]; decide)
    · exact not_involved hm hx (List.mem_of_mem_filter hy) (by rw [hrow 2 y hy]; decide)
  congr 1
  apply List.flatMap_congr
  intro x hx
  rw [follow_append, SlotsAux.follow_fix (List.filter _ _) x]
  intro y hy
  exact not_involved hm hx (List.mem_of_mem_filter hy) (by rw [hrow 2 y hy]; decide)

theorem row_lt_of_mem_liftWord {m : List (Gen 8)} {A : Fin 8 → List (Fin d)} {a : Gen (8 + d)}
    (ha : a ∈ liftWord m A) : (a.1.1 : ℕ) < 8 := by
  rw [liftWord_eq] at ha
  simp only [List.mem_append] at ha
  have key : ∀ (r : Fin 8) (b : List (Gen 8)), a ∈ rowLift r b A → (a.1.1 : ℕ) < 8 := by
    intro r b h
    rcases mem_rowLift h with ⟨q, rfl⟩ | ⟨c, -, rfl⟩
    · simp
    · simp
  rcases ha with h | h | h
  · exact key _ _ h
  · exact key _ _ h
  · exact key _ _ h

/-! ### Lemma 5.4 for `liftWord m₁ A ++ liftWord m₂ B` -/

/-- A lift `liftWord m₁ A ++ liftWord m₂ B` survives `δ` iff, for every color `c`, the labels in
the slot of `m₁` of color `c` (named `π(m₂)(c)`) followed by the labels in the slot of `m₂` of
color `c` (named `c`) are the labels `ℓ` with `q_ℓ = c`, in increasing order. -/
theorem survive_iff_good (χ : Fin d → Fin 8) {m₁ m₂ : List (Gen 8)} (hm₁ : IsHWord 3 m₁)
    (hm₂ : IsHWord 3 m₂) (A B : Fin 8 → List (Fin d)) (hA : ∀ x, x ∉ Rset m₁ → A x = [])
    (hB : ∀ x, x ∉ Rset m₂ → B x = []) :
    deltaChainWord d χ (liftWord m₁ A ++ liftWord m₂ B) = some (m₁ ++ m₂) ↔
      ∀ c, A (wordPerm m₂ c) ++ B c = Sc χ c := by
  have hres : restrictWord (liftWord m₁ A ++ liftWord m₂ B) = m₁ ++ m₂ := by
    rw [restrictWord_append, restrictWord_liftWord m₁ hm₁, restrictWord_liftWord m₂ hm₂]
  have hrow : ∀ a ∈ liftWord m₁ A ++ liftWord m₂ B, (a.1.1 : ℕ) < 8 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact row_lt_of_mem_liftWord ha
    · exact row_lt_of_mem_liftWord ha
  rw [← hres, survive_main d χ _ hrow, critL_iff_critLC, info_append, lcOf_append,
    restrictWord_liftWord m₂ hm₂, lcOf_infoC_liftWord m₁ hm₁, info, lcOf_infoC_liftWord m₂ hm₂,
    critLC_iff]
  apply forall_congr'
  intro c
  rw [List.filter_append, List.filter_flatMap, List.filter_flatMap]
  simp only [filter_map_pair]
  have e1 : ((slotList m₁).flatMap fun x =>
      if follow m₂ x = c then (A x).map (fun q => (q, c)) else []) =
      (A (wordPerm m₂ c)).map (fun q => (q, c)) := by
    rw [← flatMap_ite_eq (fun x => (A x).map fun q => (q, c)) (wordPerm m₂ c) (slotList m₁)
      (slotList_nodup m₁ hm₁)
      (fun h => by rw [hA _ (fun h' => h ((mem_slotList m₁ hm₁ _).mpr h')), List.map_nil])]
    apply List.flatMap_congr
    intro x _
    simp only [follow_eq, Equiv.Perm.inv_eq_iff_eq]
  have e2 : ((slotList m₂).flatMap fun x =>
      if follow [] x = c then (B x).map (fun q => (q, c)) else []) =
      (B c).map (fun q => (q, c)) := by
    rw [← flatMap_ite_eq (fun x => (B x).map fun q => (q, c)) c (slotList m₂)
      (slotList_nodup m₂ hm₂)
      (fun h => by rw [hB _ (fun h' => h ((mem_slotList m₂ hm₂ _).mpr h')), List.map_nil])]
    rfl
  rw [e1, e2, ← List.map_append]
  exact (List.map_injective_iff.mpr (fun a b h => (Prod.mk.inj h).1)).eq_iff

/-- The number of labels `ℓ` with `q_ℓ = c` in a lift whose slot named `x` only holds labels `ℓ`
with `q_ℓ = e⁻¹(x)`. -/
theorem color_count (χ : Fin d → Fin 8) {m : List (Gen 8)} (hm : IsHWord 3 m)
    (A : Fin 8 → List (Fin d)) (hA : ∀ x, x ∉ Rset m → A x = []) (e : Equiv.Perm (Fin 8))
    (hcol : ∀ x, ∀ q ∈ A x, e (χ q) = x) (c : Fin 8) :
    ((labelsOf (liftWord m A)).filter fun q => χ q = c).length = (A (e c)).length := by
  rw [labelsOf_liftWord, List.filter_flatMap]
  have : ∀ x, (A x).filter (fun q => χ q = c) = if x = e c then A x else [] := by
    intro x
    split_ifs with h
    · rw [List.filter_eq_self]
      intro q hq
      have := hcol x q hq
      rw [h] at this
      simpa using e.injective this
    · rw [List.filter_eq_nil_iff]
      intro q hq h'
      apply h
      rw [← hcol x q hq]
      simp only [decide_eq_true_eq] at h'
      rw [h']
  simp only [this]
  rw [flatMap_ite_eq _ _ _ (slotList_nodup m hm)
    (fun h => hA _ (fun h' => h ((mem_slotList m hm _).mpr h')))]

/-! ### Counting -/

/-- For each `c`, the number of labels `ℓ` of a word with `q_ℓ = c`. -/
noncomputable def colorCount (χ : Fin d → Fin 8) (w : List (Gen (8 + d))) : Fin 8 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun c => ((labelsOf w).filter fun q => χ q = c).length

theorem colorCount_apply (χ : Fin d → Fin 8) (w : List (Gen (8 + d))) (c : Fin 8) :
    colorCount χ w c = ((labelsOf w).filter fun q => χ q = c).length := by
  simp [colorCount]

/-- The labels inserted into `m₁` for an exponent vector `α` (Lean `a`), where `π = π(m₂)`: the
slot named `x`, of color `c = π⁻¹(x)`, receives the first `α_c` labels `ℓ` with `q_ℓ = c`. -/
def Aof (π : Equiv.Perm (Fin 8)) (χ : Fin d → Fin 8) (a : Fin 8 →₀ ℕ) : Fin 8 → List (Fin d) :=
  fun x => (Sc χ (π⁻¹ x)).take (a (π⁻¹ x))

/-- The labels inserted into `m₂` for an exponent vector `α` (Lean `a`): the slot named `x`, of
color `x`, receives the labels `ℓ` with `q_ℓ = x` after the first `α_x` of them. -/
def Bof (χ : Fin d → Fin 8) (a : Fin 8 →₀ ℕ) : Fin 8 → List (Fin d) :=
  fun x => (Sc χ x).drop (a x)

/-- The pairs `(α, β)` with `α + β = μ`, `supp α ⊆ J₁`, `|α| = d₁`, `supp β ⊆ J₂`, `|β| = d₂`.
Their number is `[x^μ] h_{d₁}(x_{J₁}) h_{d₂}(x_{J₂})` (`coeff_eq_card`). -/
noncomputable def Tset (μ : Fin 8 →₀ ℕ) (J₁ J₂ : Finset (Fin 8)) (d₁ d₂ : ℕ) :
    Finset ((Fin 8 →₀ ℕ) × (Fin 8 →₀ ℕ)) :=
  (Finset.antidiagonal μ).filter fun ab =>
    ((∀ j, ab.1 j ≠ 0 → j ∈ J₁) ∧ ab.1.degree = d₁) ∧ ((∀ j, ab.2 j ≠ 0 → j ∈ J₂) ∧ ab.2.degree = d₂)

theorem coeff_eq_card (μ : Fin 8 →₀ ℕ) (J₁ J₂ : Finset (Fin 8)) (d₁ d₂ : ℕ) :
    (hOn J₁ d₁ * hOn J₂ d₂).coeff μ = (Tset μ J₁ J₂ d₁ d₂).card := by
  rw [coeff_mul]
  simp only [coeff_hOn, ite_zero_mul_ite_zero, mul_one]
  rw [Finset.sum_boole]
  rfl

theorem perm_apply_inv (π : Equiv.Perm (Fin 8)) (x : Fin 8) : π (π⁻¹ x) = x :=
  (Equiv.Perm.inv_eq_iff_eq.mp rfl).symm

theorem perm_inv_apply (π : Equiv.Perm (Fin 8)) (x : Fin 8) : π⁻¹ (π x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

theorem sum_length_eq {m : List (Gen 8)} (hm : IsHWord 3 m) (A : Fin 8 → List (Fin d))
    (hA : ∀ x, x ∉ Rset m → A x = []) :
    ∑ x, (A x).length = (labelsOf (liftWord m A)).length := by
  rw [(labelsOf_liftWord_perm m hm A hA).length_eq, List.length_flatten, List.map_ofFn,
    List.sum_ofFn]
  rfl

theorem length_labelsOf_of_mem {s t : ℕ} {m : List (Gen 8)} (hm : m ∈ HSet 8 3 s)
    {p : List (Gen (8 + d))} (hp : p ∈ HSet (8 + d) 3 (s + t)) (hr : restrictWord p = m) :
    (labelsOf p).length = t := by
  have := length_eq_restrict_add_labels p
  rw [hr] at this
  rw [mem_HSet] at hm hp
  omega

/-- The map from pairs `(α, β)` to lifts. -/
def liftOf (χ : Fin d → Fin 8) (m₁ m₂ : List (Gen 8)) (ab : (Fin 8 →₀ ℕ) × (Fin 8 →₀ ℕ)) :
    List (Gen (8 + d)) × List (Gen (8 + d)) :=
  (liftWord m₁ (Aof (wordPerm m₂) χ ab.1), liftWord m₂ (Bof χ ab.1))

/-- The bijection in the proof of Lemma 5.5: the surviving lifts are the images of the pairs
`(α, β)`, and distinct pairs give distinct lifts. -/
theorem survivors_eq (d d₁ d₂ s : ℕ) (χ : Fin d → Fin 8)
    (m₁ m₂ : List (Gen 8)) (hm₁ : m₁ ∈ HSet 8 3 s) (hm₂ : m₂ ∈ HSet 8 3 (8 - s)) :
    ((HSet (8 + d) 3 (s + d₁) ×ˢ HSet (8 + d) 3 (8 - s + d₂)).filter fun p =>
        restrictWord p.1 = m₁ ∧ restrictWord p.2 = m₂ ∧
          deltaChainWord d χ (p.1 ++ p.2) = some (m₁ ++ m₂)) =
      (Tset (muVec χ) (U₁ m₁ m₂) (U₂ m₂) d₁ d₂).image (liftOf χ m₁ m₂) ∧
    Set.InjOn (liftOf χ m₁ m₂) (Tset (muVec χ) (U₁ m₁ m₂) (U₂ m₂) d₁ d₂) := by
  have hw₁ : IsHWord 3 m₁ := ((mem_HSet m₁).mp hm₁).2
  have hw₂ : IsHWord 3 m₂ := ((mem_HSet m₂).mp hm₂).2
  set π := wordPerm m₂ with hπ
  -- the data of a surviving lift
  have hdata : ∀ p ∈ ((HSet (8 + d) 3 (s + d₁) ×ˢ HSet (8 + d) 3 (8 - s + d₂)).filter fun p =>
        restrictWord p.1 = m₁ ∧ restrictWord p.2 = m₂ ∧
          deltaChainWord d χ (p.1 ++ p.2) = some (m₁ ++ m₂)),
      ∃ A B : Fin 8 → List (Fin d), (∀ x, x ∉ Rset m₁ → A x = []) ∧
        (∀ x, x ∉ Rset m₂ → B x = []) ∧ p.1 = liftWord m₁ A ∧ p.2 = liftWord m₂ B ∧
        (∀ c, A (π c) ++ B c = Sc χ c) ∧ (∀ c, colorCount χ p.1 c = (A (π c)).length) ∧
        (∀ c, colorCount χ p.2 c = (B c).length) ∧ (labelsOf p.1).length = d₁ ∧
        (labelsOf p.2).length = d₂ := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hr1, hr2, hL⟩ := hp
    obtain ⟨A, ⟨hA, hpA⟩, -⟩ := lift_exists_unique s d₁ m₁ hm₁ p.1 hp1 hr1
    obtain ⟨B, ⟨hB, hpB⟩, -⟩ := lift_exists_unique (8 - s) d₂ m₂ hm₂ p.2 hp2 hr2
    rw [hpA, hpB] at hL
    have hG := (survive_iff_good χ hw₁ hw₂ A B hA hB).mp hL
    refine ⟨A, B, hA, hB, hpA, hpB, hG, ?_, ?_, length_labelsOf_of_mem hm₁ hp1 hr1,
      length_labelsOf_of_mem hm₂ hp2 hr2⟩
    · intro c
      rw [colorCount_apply, hpA]
      apply color_count χ hw₁ A hA π
      intro x q hq
      have h := hG (π⁻¹ x)
      rw [perm_apply_inv] at h
      have : q ∈ Sc χ (π⁻¹ x) := h ▸ List.mem_append_left _ hq
      rw [(mem_Sc χ _ q).mp this, perm_apply_inv]
    · intro c
      rw [colorCount_apply, hpB]
      apply color_count χ hw₂ B hB 1
      intro x q hq
      have : q ∈ Sc χ x := hG x ▸ List.mem_append_right _ hq
      rw [Equiv.Perm.one_apply, (mem_Sc χ _ q).mp this]
  -- the data of a pair `(α, β)`
  have hTdata : ∀ ab ∈ Tset (muVec χ) (U₁ m₁ m₂) (U₂ m₂) d₁ d₂,
      (∀ x, x ∉ Rset m₁ → Aof π χ ab.1 x = []) ∧ (∀ x, x ∉ Rset m₂ → Bof χ ab.1 x = []) ∧
        (List.ofFn (Aof π χ ab.1)).flatten.Nodup ∧ (List.ofFn (Bof χ ab.1)).flatten.Nodup ∧
        (List.ofFn (Aof π χ ab.1)).flatten.length = d₁ ∧
        (List.ofFn (Bof χ ab.1)).flatten.length = d₂ ∧
        (∀ c, Aof π χ ab.1 (π c) ++ Bof χ ab.1 c = Sc χ c) ∧
        (∀ x, ∀ q ∈ Aof π χ ab.1 x, π (χ q) = x) ∧ (∀ x, ∀ q ∈ Bof χ ab.1 x, (1 : Equiv.Perm (Fin 8)) (χ q) = x) ∧
        (∀ c, (Aof π χ ab.1 (π c)).length = ab.1 c) ∧ (∀ c, (Bof χ ab.1 c).length = ab.2 c) := by
    rintro ⟨a, b⟩ hab
    simp only [Tset, Finset.mem_filter, Finset.mem_antidiagonal] at hab
    obtain ⟨hsum, ⟨hsa, hda⟩, ⟨hsb, hdb⟩⟩ := hab
    have hab' : ∀ c, a c + b c = muVec χ c := fun c => by
      rw [← hsum]; rfl
    have hAmem : ∀ x, ∀ q ∈ Aof π χ a x, π (χ q) = x := by
      intro x q hq
      have := (mem_Sc χ _ q).mp (List.mem_of_mem_take hq)
      rw [this, perm_apply_inv]
    have hBmem : ∀ x, ∀ q ∈ Bof χ a x, (1 : Equiv.Perm (Fin 8)) (χ q) = x := by
      intro x q hq
      rw [Equiv.Perm.one_apply]
      exact (mem_Sc χ _ q).mp (List.mem_of_mem_drop hq)
    have hlenA : ∀ c, (Aof π χ a (π c)).length = a c := by
      intro c
      simp only [Aof, perm_inv_apply, List.length_take, length_Sc]
      have := hab' c
      omega
    have hlenB : ∀ c, (Bof χ a c).length = b c := by
      intro c
      simp only [Bof, List.length_drop, length_Sc]
      have := hab' c
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hAmem, hBmem, hlenA, hlenB⟩
    · intro x hx
      have : a (π⁻¹ x) = 0 := by
        by_contra h
        apply hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hsa _ h)
        have : y = x := by
          have := congrArg π hyx
          rwa [perm_apply_inv, perm_apply_inv] at this
        exact this ▸ hy
      show List.take (a (π⁻¹ x)) _ = []
      rw [this, List.take_zero]
    · intro x hx
      have hb : b x = 0 := by
        by_contra h
        exact hx (hsb x h)
      have := hab' x
      simp only [Bof]
      apply List.drop_eq_nil_of_le
      rw [length_Sc]
      omega
    · rw [List.nodup_flatten, List.pairwise_ofFn]
      refine ⟨fun l hl => ?_, fun i j hij => ?_⟩
      · obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hl
        exact (nodup_Sc χ _).sublist (List.take_sublist _ _)
      · intro q hqi hqj
        have := (hAmem i q hqi).symm.trans (hAmem j q hqj)
        exact absurd this (ne_of_lt hij)
    · rw [List.nodup_flatten, List.pairwise_ofFn]
      refine ⟨fun l hl => ?_, fun i j hij => ?_⟩
      · obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hl
        exact (nodup_Sc χ _).sublist (List.drop_sublist _ _)
      · intro q hqi hqj
        have := (hBmem i q hqi).symm.trans (hBmem j q hqj)
        exact absurd this (ne_of_lt hij)
    · rw [List.length_flatten, List.map_ofFn, List.sum_ofFn, ← hda, Finsupp.degree_eq_sum]
      rw [← Equiv.sum_comp π]
      exact Finset.sum_congr rfl fun c _ => hlenA c
    · rw [List.length_flatten, List.map_ofFn, List.sum_ofFn, ← hdb, Finsupp.degree_eq_sum]
      exact Finset.sum_congr rfl fun c _ => hlenB c
    · intro c
      simp only [Aof, Bof, perm_inv_apply, List.take_append_drop]
  have hright : ∀ ab ∈ Tset (muVec χ) (U₁ m₁ m₂) (U₂ m₂) d₁ d₂,
      (colorCount χ (liftOf χ m₁ m₂ ab).1, colorCount χ (liftOf χ m₁ m₂ ab).2) = ab := by
    intro ab hab
    obtain ⟨hAs, hBs, -, -, -, -, -, hAmem, hBmem, hlenA, hlenB⟩ := hTdata ab hab
    refine Prod.ext ?_ ?_
    · ext c
      simp only [liftOf]
      rw [colorCount_apply, color_count χ hw₁ _ hAs π hAmem c, hlenA]
    · ext c
      simp only [liftOf]
      rw [colorCount_apply, color_count χ hw₂ _ hBs 1 hBmem c, Equiv.Perm.one_apply, hlenB]
  refine ⟨?_, fun ab hab ab' hab' h => by rw [← hright ab hab, ← hright ab' hab', h]⟩
  ext p
  constructor
  · intro hp
    obtain ⟨A, B, hA, hB, hpA, hpB, hG, hα, hβ, hl1, hl2⟩ := hdata p hp
    refine Finset.mem_image.mpr ⟨(colorCount χ p.1, colorCount χ p.2), ?_, ?_⟩
    · simp only [Tset, Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · ext c
        rw [Finsupp.add_apply, hα, hβ, ← List.length_append, hG c, length_Sc]
      · intro j hj
        rw [hα] at hj
        by_contra hU
        apply hj
        rw [hA, List.length_nil]
        intro hmem
        exact hU (Finset.mem_image.mpr ⟨π j, hmem, perm_inv_apply π j⟩)
      · rw [Finsupp.degree_eq_sum]
        simp only [hα]
        rw [Equiv.sum_comp π (fun x => (A x).length), sum_length_eq hw₁ A hA, ← hl1, hpA]
      · intro j hj
        rw [hβ] at hj
        by_contra hU
        exact hj (by rw [hB j hU, List.length_nil])
      · rw [Finsupp.degree_eq_sum]
        simp only [hβ]
        rw [sum_length_eq hw₂ B hB, ← hl2, hpB]
    · have eA : Aof π χ (colorCount χ p.1) = A := by
        funext x
        have h := hG (π⁻¹ x)
        rw [perm_apply_inv] at h
        simp only [Aof, hα, perm_apply_inv]
        rw [← h, List.take_left' rfl]
      have eB : Bof χ (colorCount χ p.1) = B := by
        funext x
        simp only [Bof, hα]
        rw [← hG x, List.drop_left' rfl]
      simp only [liftOf, ← hπ, eA, eB]
      exact Prod.ext hpA.symm hpB.symm
  · intro hp
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hAs, hBs, hndA, hndB, hlA, hlB, hG, -, -, -, -⟩ := hTdata ab hab
    have h1 := liftWord_mem_HSet s m₁ hm₁ _ hAs hndA
    have h2 := liftWord_mem_HSet (8 - s) m₂ hm₂ _ hBs hndB
    rw [hlA] at h1
    rw [hlB] at h2
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2, (survive_iff_good χ hw₁ hw₂ _ _ hAs hBs).mpr hG⟩

theorem card_eq_card_Tset (d d₁ d₂ s : ℕ) (χ : Fin d → Fin 8)
    (m₁ m₂ : List (Gen 8)) (hm₁ : m₁ ∈ HSet 8 3 s) (hm₂ : m₂ ∈ HSet 8 3 (8 - s)) :
    ((HSet (8 + d) 3 (s + d₁) ×ˢ HSet (8 + d) 3 (8 - s + d₂)).filter fun p =>
        restrictWord p.1 = m₁ ∧ restrictWord p.2 = m₂ ∧
          deltaChainWord d χ (p.1 ++ p.2) = some (m₁ ++ m₂)).card =
      (Tset (muVec χ) (U₁ m₁ m₂) (U₂ m₂) d₁ d₂).card := by
  obtain ⟨h, hinj⟩ := survivors_eq d d₁ d₂ s χ m₁ m₂ hm₁ hm₂
  rw [h, Finset.card_image_of_injOn hinj]

theorem muVec_single5 : muVec (![5] : Fin 1 → Fin 8) = Finsupp.single 5 1 := by
  ext j
  simp only [muVec, Finsupp.coe_equivFunOnFinite_symm, Finsupp.single_apply]
  fin_cases j <;> decide

theorem degree_single5 : (Finsupp.single (5 : Fin 8) 1).degree = 1 :=
  Finsupp.degree_single _ _

/-! ### Facts for the example after Lemma 5.5, checked by `decide` -/

theorem ex_hm₁ : (word1 [(1,5),(1,4),(1,6)] : List (Gen 8)) ∈ HSet 8 3 3 := by
  rw [mem_HSet]; decide

theorem ex_hm₂ : (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] : List (Gen 8)) ∈ HSet 8 3 (8 - 3) := by
  rw [mem_HSet]; decide

theorem ex_hU₁ :
    (5 : Fin 8) ∉ U₁ (word1 [(1,5),(1,4),(1,6)]) (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)]) := by
  decide

theorem ex_hU₂ : (5 : Fin 8) ∈ U₂ (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)]) := by
  decide

theorem ex_liftOf : liftOf ![5] (word1 [(1,5),(1,4),(1,6)])
    (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)]) (0, Finsupp.single 5 1) =
      ((word1 [(1,5),(1,4),(1,6)] : List (Gen (8 + 1))),
        (word1 [(2,4),(3,5),(3,7),(3,8),(3,9),(3,6)] : List (Gen (8 + 1)))) := by
  decide

end CountAux

/-! ### Lemma 5.5 -/

/-- Lemma 5.5, with `s = r_1` and `N = 8 + d`: the number of lifts `(p₁, p₂)` of `(m₁, m₂)` with
`p₁ ∈ 𝓗_{3,N}(s + d₁)` and `p₂ ∈ 𝓗_{3,N}(8 - s + d₂)` that survive `δ` is
`[x^μ] h_{d₁}(x_{U₁}) h_{d₂}(x_{U₂})`. -/
theorem lem_count (d d₁ d₂ s : ℕ) (hd : d₁ + d₂ = d) (hs : s ≤ 8) (χ : Fin d → Fin 8)
    (m₁ m₂ : List (Gen 8)) (hm₁ : m₁ ∈ HSet 8 3 s) (hm₂ : m₂ ∈ HSet 8 3 (8 - s)) :
    ((HSet (8 + d) 3 (s + d₁) ×ˢ HSet (8 + d) 3 (8 - s + d₂)).filter fun p =>
        restrictWord p.1 = m₁ ∧ restrictWord p.2 = m₂ ∧
          deltaChainWord d χ (p.1 ++ p.2) = some (m₁ ++ m₂)).card =
      (hOn (U₁ m₁ m₂) d₁ * hOn (U₂ m₂) d₂).coeff (muVec χ) := by
  -- `d₁ + d₂ = d` and `s ≤ 8` are not needed: otherwise both sides vanish
  have _ := hd; have _ := hs
  rw [CountAux.coeff_eq_card, CountAux.card_eq_card_Tset d d₁ d₂ s χ m₁ m₂ hm₁ hm₂]

/-! ### The example after Lemma 5.5 -/

/-- The example after Lemma 5.5: `N = 9`, `q_9 = 6` (Lean `χ = ![5]`), `m₁ = [15][14][16]` and
`m₂ = [24][35][37][38][36]`. No lift with `d₁ = 1` survives `δ`, and exactly one lift with `d₂ = 1`
survives, obtained by inserting `[39]` into the `3`-slot just before `[36]`. -/
theorem lem_count_example :
    ((HSet (8 + 1) 3 (3 + 1) ×ˢ HSet (8 + 1) 3 (8 - 3 + 0)).filter fun p =>
        restrictWord p.1 = word1 [(1,5),(1,4),(1,6)] ∧
          restrictWord p.2 = word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] ∧
          deltaChainWord 1 ![5] (p.1 ++ p.2) =
            some (word1 [(1,5),(1,4),(1,6)] ++ word1 [(2,4),(3,5),(3,7),(3,8),(3,6)])) = ∅ ∧
    ((HSet (8 + 1) 3 (3 + 0) ×ˢ HSet (8 + 1) 3 (8 - 3 + 1)).filter fun p =>
        restrictWord p.1 = word1 [(1,5),(1,4),(1,6)] ∧
          restrictWord p.2 = word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] ∧
          deltaChainWord 1 ![5] (p.1 ++ p.2) =
            some (word1 [(1,5),(1,4),(1,6)] ++ word1 [(2,4),(3,5),(3,7),(3,8),(3,6)])) =
      {(word1 [(1,5),(1,4),(1,6)], word1 [(2,4),(3,5),(3,7),(3,8),(3,9),(3,6)])} := by
  have hm₁ := CountAux.ex_hm₁
  have hm₂ := CountAux.ex_hm₂
  have hU₁ := CountAux.ex_hU₁
  have hU₂ := CountAux.ex_hU₂
  constructor
  · have h := CountAux.card_eq_card_Tset 1 1 0 3 ![5] (word1 [(1,5),(1,4),(1,6)])
      (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)]) hm₁ hm₂
    have hT : CountAux.Tset (muVec ![5]) (U₁ (word1 [(1,5),(1,4),(1,6)])
        (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)])) (U₂ (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)])) 1 0 =
        ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨a, b⟩ hab
      simp only [CountAux.Tset, Finset.mem_filter, Finset.mem_antidiagonal] at hab
      obtain ⟨hsum, ⟨hsa, -⟩, ⟨-, hdb⟩⟩ := hab
      rw [Finsupp.degree_eq_zero_iff] at hdb
      subst hdb
      rw [add_zero, CountAux.muVec_single5] at hsum
      subst hsum
      exact hU₁ (hsa 5 (by simp))
    rw [hT, Finset.card_empty, Finset.card_eq_zero] at h
    exact h
  · have h0 := CountAux.survivors_eq 1 0 1 3 ![5] (word1 [(1,5),(1,4),(1,6)])
      (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)]) hm₁ hm₂
    have h := h0.1
    have hT : CountAux.Tset (muVec ![5]) (U₁ (word1 [(1,5),(1,4),(1,6)])
        (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)])) (U₂ (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)])) 0 1 =
        {(0, Finsupp.single 5 1)} := by
      ext ⟨a, b⟩
      simp only [CountAux.Tset, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton,
        CountAux.muVec_single5, Prod.mk.injEq]
      constructor
      · rintro ⟨hsum, ⟨-, hda⟩, -⟩
        rw [Finsupp.degree_eq_zero_iff] at hda
        subst hda
        rw [zero_add] at hsum
        exact ⟨rfl, hsum⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨zero_add _, ⟨fun j hj => by simp at hj, by simp⟩, ⟨fun j hj => ?_,
          CountAux.degree_single5⟩⟩
        rw [Finsupp.single_apply] at hj
        split_ifs at hj with h
        · rw [← h]; exact hU₂
        · exact absurd rfl hj
    rw [hT, Finset.image_singleton] at h
    rw [h, CountAux.ex_liftOf]

end FKNonneg
