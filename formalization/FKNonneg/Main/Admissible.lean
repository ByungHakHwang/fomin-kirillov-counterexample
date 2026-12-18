import FKNonneg.Basic.Data
import FKNonneg.Basic.Chains
import FKNonneg.Basic.HSet
import FKNonneg.Rep.MoveCycles

/-!
# Lemma 4.1 and Tables 2 and 3

Admissible permutations (`Deg8.Admissible`), Lemma 4.1 (`lem_admissible`), Table 2
(`Deg8.table2`) and Table 3 (`Deg8.table3`). `Deg8.table3_cycles` checks the cycles in the last two
columns of Table 3, and `Deg8.table3_counted` the statement of its caption. The proof of Lemma 4.1
replaces the paper's case analysis by a search checked by the kernel (`decide +kernel`, one
theorem for each `i`), which takes a long time to check.
-/

namespace FKNonneg

/-! ### Admissible permutations and Table 3 -/

namespace Deg8
/-- `v` is admissible for `(i, r)` (§4): with `u = u_i` and `y = u_i g`, `u(j) ≤ v(j) ≤ y(j)` for
the low indices `j`, `y(c) ≤ v(c) ≤ u(c)` for the high indices `c`, and `v` differs from `u` at
exactly `r` and from `y` at exactly `8 - r` high indices. -/
def Admissible (i : Fin 5) (r : ℕ) (v : Equiv.Perm (Fin 8)) : Prop :=
  (∀ j : Fin 8, (j : ℕ) < 3 → u i j ≤ v j ∧ v j ≤ (u i * g) j) ∧
  (∀ c : Fin 8, 3 ≤ (c : ℕ) → (u i * g) c ≤ v c ∧ v c ≤ u i c) ∧
  (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ v c ≠ u i c).card = r ∧
  (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ v c ≠ (u i * g) c).card = 8 - r

instance (i : Fin 5) (r : ℕ) (v : Equiv.Perm (Fin 8)) : Decidable (Admissible i r v) := by
  unfold Admissible; infer_instance

/-- Table 3: the rows `(i, r, v)`, with `v` in one-line notation. -/
def table3 : List (Fin 5 × ℕ × List ℕ) :=
  [(0, 3, [1,5,7,6,3,8,2,4]), (0, 4, [1,5,7,6,4,8,2,3]), (0, 4, [8,5,2,6,3,7,1,4]),
   (0, 5, [8,5,2,6,4,7,1,3]),
   (1, 3, [1,5,8,6,3,7,2,4]), (1, 3, [1,5,7,8,3,6,2,4]), (1, 3, [1,6,7,8,3,5,2,4]),
   (1, 4, [1,5,8,6,4,7,2,3]), (1, 4, [1,5,7,8,4,6,2,3]), (1, 4, [1,6,7,8,4,5,2,3]),
   (1, 4, [2,6,8,7,3,5,1,4]), (1, 4, [2,5,8,7,3,6,1,4]),
   (1, 5, [1,6,8,7,5,4,2,3]), (1, 5, [2,6,8,7,4,5,1,3]), (1, 5, [2,5,8,7,4,6,1,3]),
   (2, 3, [8,5,1,6,2,7,3,4]), (2, 4, [8,5,1,6,3,7,2,4]), (2, 5, [8,5,1,6,4,7,2,3])]
end Deg8

/-! ### Proof of Lemma 4.1

A nested search `∀ a₀ … a₇ : Fin 8` whose hypotheses are the intervals of Table 2 and distinctness,
checked by `decide +kernel` for each `i`, and then applied to `a_k = v k`. The converse is a
`decide` over the 18 rows of Table 3. -/

namespace Deg8

/-- Admissibility for a function `Fin 8 → Fin 8` (same body as `Admissible`). -/
def AdmF (i : Fin 5) (r : ℕ) (v : Fin 8 → Fin 8) : Prop :=
  (∀ j : Fin 8, (j : ℕ) < 3 → u i j ≤ v j ∧ v j ≤ (u i * g) j) ∧
  (∀ c : Fin 8, 3 ≤ (c : ℕ) → (u i * g) c ≤ v c ∧ v c ≤ u i c) ∧
  (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ v c ≠ u i c).card = r ∧
  (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ v c ≠ (u i * g) c).card = 8 - r

instance (i : Fin 5) (r : ℕ) (v : Fin 8 → Fin 8) : Decidable (AdmF i r v) := by
  unfold AdmF; infer_instance

theorem admissible_iff_admF (i : Fin 5) (r : ℕ) (v : Equiv.Perm (Fin 8)) :
    Admissible i r v ↔ AdmF i r ⇑v := Iff.rfl

/-- Lower ends of the intervals of Table 2, 0-based. -/
def admLo : Fin 5 → Fin 8 → Fin 8 :=
  ![![0,4,1,4,1,3,0,2], ![0,4,1,4,1,3,0,2], ![1,4,0,4,0,3,1,2], ![0,4,1,4,1,3,0,2],
    ![0,1,2,1,2,5,0,4]]

/-- Upper ends of the intervals of Table 2, 0-based. -/
def admHi : Fin 5 → Fin 8 → Fin 8 :=
  ![![7,5,6,6,5,7,2,3], ![6,5,7,7,5,6,2,3], ![7,5,6,6,5,7,2,3], ![7,6,5,5,6,7,2,3],
    ![7,3,6,6,3,7,4,5]]

theorem admLo_admHi_row : ∀ (i : Fin 5) (p : Fin 8), (p : ℕ) < 3 →
    admLo i p = u i p ∧ admHi i p = (u i * g) p := by
  decide

theorem admLo_admHi_col : ∀ (i : Fin 5) (p : Fin 8), 3 ≤ (p : ℕ) →
    admLo i p = (u i * g) p ∧ admHi i p = u i p := by
  decide

/-- `a` lies in the interval of position `p` (Table 2). -/
def admInI (i : Fin 5) (p : Fin 8) (a : Fin 8) : Prop := admLo i p ≤ a ∧ a ≤ admHi i p

instance (i : Fin 5) (p : Fin 8) : DecidablePred (admInI i p) := fun _ => by
  unfold admInI; infer_instance

/-- The two cardinality conditions of admissibility, with the endpoints at the high indices taken
from `admLo` and `admHi`. -/
def AdmCards (i : Fin 5) (r : ℕ) (f : Fin 8 → Fin 8) : Prop :=
  (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ f c ≠ admHi i c).card = r ∧
  (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ f c ≠ admLo i c).card = 8 - r

instance (i : Fin 5) (r : ℕ) (f : Fin 8 → Fin 8) : Decidable (AdmCards i r f) := by
  unfold AdmCards; infer_instance

/-- The nested search for one `i`. -/
def AdmSearch (i : Fin 5) : Prop :=
  ∀ a0 : Fin 8, admInI i 0 a0 →
  ∀ a1 : Fin 8, admInI i 1 a1 → a1 ≠ a0 →
  ∀ a2 : Fin 8, admInI i 2 a2 → a2 ≠ a0 → a2 ≠ a1 →
  ∀ a3 : Fin 8, admInI i 3 a3 → a3 ≠ a0 → a3 ≠ a1 → a3 ≠ a2 →
  ∀ a4 : Fin 8, admInI i 4 a4 → a4 ≠ a0 → a4 ≠ a1 → a4 ≠ a2 → a4 ≠ a3 →
  ∀ a5 : Fin 8, admInI i 5 a5 → a5 ≠ a0 → a5 ≠ a1 → a5 ≠ a2 → a5 ≠ a3 → a5 ≠ a4 →
  ∀ a6 : Fin 8, admInI i 6 a6 → a6 ≠ a0 → a6 ≠ a1 → a6 ≠ a2 → a6 ≠ a3 → a6 ≠ a4 → a6 ≠ a5 →
  ∀ a7 : Fin 8, admInI i 7 a7 → a7 ≠ a0 → a7 ≠ a1 → a7 ≠ a2 → a7 ≠ a3 → a7 ≠ a4 → a7 ≠ a5 →
    a7 ≠ a6 →
  ∀ r : Fin 3, AdmCards i ((r : ℕ) + 3) ![a0, a1, a2, a3, a4, a5, a6, a7] →
    (i, (r : ℕ) + 3,
      List.ofFn fun k => ((![a0, a1, a2, a3, a4, a5, a6, a7] : Fin 8 → Fin 8) k : ℕ) + 1) ∈ table3

-- the instance term is large (eight nested binders); raise the synthesis size limit locally
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance (i : Fin 5) : Decidable (AdmSearch i) := by
  unfold AdmSearch; infer_instance

-- One kernel search for each `i`; these are slow to check.
theorem admSearch_0 : AdmSearch 0 := by decide +kernel
theorem admSearch_1 : AdmSearch 1 := by decide +kernel
theorem admSearch_2 : AdmSearch 2 := by decide +kernel
theorem admSearch_3 : AdmSearch 3 := by decide +kernel
theorem admSearch_4 : AdmSearch 4 := by decide +kernel

theorem admSearch (i : Fin 5) : AdmSearch i := by
  fin_cases i
  exacts [admSearch_0, admSearch_1, admSearch_2, admSearch_3, admSearch_4]

theorem adm_card_cols_le (P : Fin 8 → Prop) [DecidablePred P] :
    (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ P c).card ≤ 5 := by
  calc _ ≤ (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
    _ = 5 := by decide

theorem admSearch_apply {i : Fin 5} {f : Fin 8 → Fin 8} (hI : ∀ p, admInI i p (f p))
    (hf : Function.Injective f) (r : Fin 3) (hc : AdmCards i ((r : ℕ) + 3) f) :
    (i, (r : ℕ) + 3, List.ofFn fun k => (f k : ℕ) + 1) ∈ table3 := by
  have hne : ∀ p q : Fin 8, p ≠ q → f p ≠ f q := fun p q h => hf.ne h
  have key := admSearch i (f 0) (hI 0)
    (f 1) (hI 1) (hne 1 0 (by decide))
    (f 2) (hI 2) (hne 2 0 (by decide)) (hne 2 1 (by decide))
    (f 3) (hI 3) (hne 3 0 (by decide)) (hne 3 1 (by decide)) (hne 3 2 (by decide))
    (f 4) (hI 4) (hne 4 0 (by decide)) (hne 4 1 (by decide)) (hne 4 2 (by decide))
      (hne 4 3 (by decide))
    (f 5) (hI 5) (hne 5 0 (by decide)) (hne 5 1 (by decide)) (hne 5 2 (by decide))
      (hne 5 3 (by decide)) (hne 5 4 (by decide))
    (f 6) (hI 6) (hne 6 0 (by decide)) (hne 6 1 (by decide)) (hne 6 2 (by decide))
      (hne 6 3 (by decide)) (hne 6 4 (by decide)) (hne 6 5 (by decide))
    (f 7) (hI 7) (hne 7 0 (by decide)) (hne 7 1 (by decide)) (hne 7 2 (by decide))
      (hne 7 3 (by decide)) (hne 7 4 (by decide)) (hne 7 5 (by decide)) (hne 7 6 (by decide))
  have hfun : (![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] : Fin 8 → Fin 8) = f := by
    funext k; fin_cases k <;> rfl
  rw [hfun] at key
  exact key r hc

theorem admF_inI {i : Fin 5} {r : ℕ} {f : Fin 8 → Fin 8} (h : AdmF i r f) (p : Fin 8) :
    admInI i p (f p) := by
  obtain ⟨hrow, hcol, -, -⟩ := h
  by_cases hp : (p : ℕ) < 3
  · obtain ⟨h1, h2⟩ := admLo_admHi_row i p hp
    unfold admInI; rw [h1, h2]; exact hrow p hp
  · obtain ⟨h1, h2⟩ := admLo_admHi_col i p (by omega)
    unfold admInI; rw [h1, h2]; exact hcol p (by omega)

theorem admF_cards {i : Fin 5} {r : ℕ} {f : Fin 8 → Fin 8} (h : AdmF i r f) : AdmCards i r f := by
  obtain ⟨-, -, h3, h4⟩ := h
  have e1 : (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ f c ≠ admHi i c) =
      Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ f c ≠ u i c :=
    Finset.filter_congr fun c _ => and_congr_right fun hc => by rw [(admLo_admHi_col i c hc).2]
  have e2 : (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ f c ≠ admLo i c) =
      Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ f c ≠ (u i * g) c :=
    Finset.filter_congr fun c _ => and_congr_right fun hc => by rw [(admLo_admHi_col i c hc).1]
  exact ⟨e1 ▸ h3, e2 ▸ h4⟩

/-- Lemma 4.1, forward direction. -/
theorem mem_table3_of_admissible {i : Fin 5} {r : ℕ} {v : Equiv.Perm (Fin 8)}
    (h : Admissible i r v) : (i, r, oneLine v) ∈ table3 := by
  rw [admissible_iff_admF] at h
  have hI := admF_inI h
  have hc := admF_cards h
  obtain ⟨-, -, h3, h4⟩ := h
  have hr1 : r ≤ 5 := by rw [← h3]; exact adm_card_cols_le _
  have hr2 : 8 - r ≤ 5 := by rw [← h4]; exact adm_card_cols_le _
  obtain ⟨r', rfl⟩ : ∃ r' : Fin 3, r = (r' : ℕ) + 3 := ⟨⟨r - 3, by omega⟩, by simp only; omega⟩
  exact admSearch_apply hI v.injective r' hc

/-- A function `Fin 8 → Fin 8` from a 1-based one-line list. -/
def admLineFun (l : List ℕ) : Fin 8 → Fin 8 :=
  fun k => ⟨(l.getD k 0 - 1) % 8, Nat.mod_lt _ (by decide)⟩

theorem table3_admLineFun : ∀ e ∈ table3,
    (List.ofFn fun k => (admLineFun e.2.2 k : ℕ) + 1) = e.2.2 ∧
      AdmF e.1 e.2.1 (admLineFun e.2.2) := by
  decide

/-- Lemma 4.1, converse direction. -/
theorem admissible_of_mem_table3 {i : Fin 5} {r : ℕ} {v : Equiv.Perm (Fin 8)}
    (h : (i, r, oneLine v) ∈ table3) : Admissible i r v := by
  obtain ⟨h1, h2⟩ := table3_admLineFun _ h
  dsimp only at h1 h2
  have hv : (⇑v : Fin 8 → Fin 8) = admLineFun (oneLine v) := by
    have h1' : (List.ofFn fun k => (admLineFun (oneLine v) k : ℕ) + 1) =
        List.ofFn fun k => (v k : ℕ) + 1 := h1
    have := List.ofFn_injective h1'
    funext k
    have hk := congrFun this k
    exact Fin.ext (by omega)
  rw [admissible_iff_admF, hv]
  exact h2

end Deg8

/-- Lemma 4.1: `v` is admissible for `(i, r)` if and only if `(i, r, v)` is a row of Table 3. In
particular, there is no admissible `v` for `i = 3, 4`. -/
theorem lem_admissible (i : Fin 5) (r : ℕ) (v : Equiv.Perm (Fin 8)) :
    Deg8.Admissible i r v ↔ (i, r, oneLine v) ∈ Deg8.table3 :=
  ⟨Deg8.mem_table3_of_admissible, Deg8.admissible_of_mem_table3⟩

/-! ### Table 2, and the last two columns of Table 3 -/

namespace Deg8
/-- The interval of position `p` for `u = u_i`, `y = u_i g` (Table 2), as 1-based endpoints:
`{u(j), …, y(j)}` for a low index `j`, `{y(c), …, u(c)}` for a high index `c`. -/
def interval (i : Fin 5) (p : Fin 8) : ℕ × ℕ :=
  if (p : ℕ) < 3 then ((u i p : ℕ) + 1, ((u i * g) p : ℕ) + 1)
  else (((u i * g) p : ℕ) + 1, (u i p : ℕ) + 1)

/-- Table 2. -/
theorem table2 :
    (List.ofFn fun i => List.ofFn (interval i)) =
      [[(1,8), (5,6), (2,7), (5,7), (2,6), (4,8), (1,3), (3,4)],
       [(1,7), (5,6), (2,8), (5,8), (2,6), (4,7), (1,3), (3,4)],
       [(2,8), (5,6), (1,7), (5,7), (1,6), (4,8), (2,3), (3,4)],
       [(1,8), (5,7), (2,6), (5,6), (2,7), (4,8), (1,3), (3,4)],
       [(1,8), (2,4), (3,7), (2,7), (3,4), (6,8), (1,5), (5,6)]] := by decide

/-- §4: `y(c) < u(c)` for every high index `c`, where `u = u_i` and `y = u_i g`. -/
theorem column_lt : ∀ (i : Fin 5) (c : Fin 8), 3 ≤ (c : ℕ) → (u i * g) c < u i c := by decide

/-- The permutations `v` of Table 3, in the order of `table3`. -/
def table3Perm : List (Equiv.Perm (Fin 8)) :=
  [⟨![0, 4, 6, 5, 2, 7, 1, 3], ![0, 6, 4, 7, 1, 3, 2, 5], by decide, by decide⟩,
   ⟨![0, 4, 6, 5, 3, 7, 1, 2], ![0, 6, 7, 4, 1, 3, 2, 5], by decide, by decide⟩,
   ⟨![7, 4, 1, 5, 2, 6, 0, 3], ![6, 2, 4, 7, 1, 3, 5, 0], by decide, by decide⟩,
   ⟨![7, 4, 1, 5, 3, 6, 0, 2], ![6, 2, 7, 4, 1, 3, 5, 0], by decide, by decide⟩,
   ⟨![0, 4, 7, 5, 2, 6, 1, 3], ![0, 6, 4, 7, 1, 3, 5, 2], by decide, by decide⟩,
   ⟨![0, 4, 6, 7, 2, 5, 1, 3], ![0, 6, 4, 7, 1, 5, 2, 3], by decide, by decide⟩,
   ⟨![0, 5, 6, 7, 2, 4, 1, 3], ![0, 6, 4, 7, 5, 1, 2, 3], by decide, by decide⟩,
   ⟨![0, 4, 7, 5, 3, 6, 1, 2], ![0, 6, 7, 4, 1, 3, 5, 2], by decide, by decide⟩,
   ⟨![0, 4, 6, 7, 3, 5, 1, 2], ![0, 6, 7, 4, 1, 5, 2, 3], by decide, by decide⟩,
   ⟨![0, 5, 6, 7, 3, 4, 1, 2], ![0, 6, 7, 4, 5, 1, 2, 3], by decide, by decide⟩,
   ⟨![1, 5, 7, 6, 2, 4, 0, 3], ![6, 0, 4, 7, 5, 1, 3, 2], by decide, by decide⟩,
   ⟨![1, 4, 7, 6, 2, 5, 0, 3], ![6, 0, 4, 7, 1, 5, 3, 2], by decide, by decide⟩,
   ⟨![0, 5, 7, 6, 4, 3, 1, 2], ![0, 6, 7, 5, 4, 1, 3, 2], by decide, by decide⟩,
   ⟨![1, 5, 7, 6, 3, 4, 0, 2], ![6, 0, 7, 4, 5, 1, 3, 2], by decide, by decide⟩,
   ⟨![1, 4, 7, 6, 3, 5, 0, 2], ![6, 0, 7, 4, 1, 5, 3, 2], by decide, by decide⟩,
   ⟨![7, 4, 0, 5, 1, 6, 2, 3], ![2, 4, 6, 7, 1, 3, 5, 0], by decide, by decide⟩,
   ⟨![7, 4, 0, 5, 2, 6, 1, 3], ![2, 6, 4, 7, 1, 3, 5, 0], by decide, by decide⟩,
   ⟨![7, 4, 0, 5, 3, 6, 1, 2], ![2, 6, 7, 4, 1, 3, 5, 0], by decide, by decide⟩]

theorem table3Perm_oneLine : table3Perm.map oneLine = table3.map fun e => e.2.2 := by decide

/-- `IsCycleList w L`: the lists in `L` are the cycles of length at least two of `w`, 1-based,
each written from its smallest point. That is, the entries of `L` lie in `1..8` and are
distinct; each list `c = [a₁, …, a_s]` of `L` has `s ≥ 2` and starts with its minimum; and for
every point `x`, if `x + 1` occurs in a list `c` of `L`, then `(x + 1, w x + 1)` is one of the
pairs `(a₁, a₂), …, (a_{s-1}, a_s), (a_s, a₁)` of `c.zip (c.rotate 1)`, so that `w` maps
`a₁ ↦ a₂ ↦ ⋯ ↦ a_s ↦ a₁`; otherwise `w` fixes `x`. -/
def IsCycleList (w : Equiv.Perm (Fin 8)) (L : List (List ℕ)) : Prop :=
  (∀ c ∈ L, ∀ a ∈ c, 1 ≤ a ∧ a ≤ 8) ∧ L.flatten.Nodup ∧
  (∀ c ∈ L, 2 ≤ c.length ∧ c.head? = c.min?) ∧
  ∀ x : Fin 8, if (x : ℕ) + 1 ∈ L.flatten then
    ∃ c ∈ L, ((x : ℕ) + 1, (w x : ℕ) + 1) ∈ c.zip (c.rotate 1) else w x = x

instance (w : Equiv.Perm (Fin 8)) (L : List (List ℕ)) : Decidable (IsCycleList w L) := by
  unfold IsCycleList; infer_instance

/-- Table 3, columns `v⁻¹u_i` and `(u_i g)⁻¹v`, in the order of `table3`: the cycles of length
at least two, 1-based, each written from its smallest point. -/
def table3Cycles : List (List (List ℕ) × List (List ℕ)) :=
  [([[3,7,5,4]], [[1,7,5,8,6],[2,4]]),
   ([[3,7,8,5,4]], [[1,7,5,6],[2,4]]),
   ([[1,7,5,4,6]], [[2,4],[3,5,8,6]]),
   ([[1,7,8,5,4,6]], [[2,4],[3,5,6]]),
   ([[3,7,5,4]], [[1,7,5,8,6],[2,4]]),
   ([[3,7,5,6]], [[1,7,5,8,6,2,4,3]]),
   ([[2,6,3,7,5]], [[1,7,5,8,6,4,3]]),
   ([[3,7,8,5,4]], [[1,7,5,6],[2,4]]),
   ([[3,7,8,5,6]], [[1,7,5,6,2,4,3]]),
   ([[2,6,3,7,8,5]], [[1,7,5,6,4,3]]),
   ([[1,7,5,2,6,4,3]], [[1,5,8,6,4]]),
   ([[1,7,5,6,4,3]], [[1,5,8,6,2,4]]),
   ([[2,5],[3,7,8,6,4]], [[1,7,5,4]]),
   ([[1,7,8,5,2,6,4,3]], [[1,5,6,4]]),
   ([[1,7,8,5,6,4,3]], [[1,5,6,2,4]]),
   ([[1,5,4,6]], [[2,4],[3,5,7,8,6]]),
   ([[1,7,5,4,6]], [[2,4],[3,5,8,6]]),
   ([[1,7,8,5,4,6]], [[2,4],[3,5,6]])]

/-- Table 3, last two columns: for every entry, the listed cycles are those of `v⁻¹ u_i` and of
`(u_i g)⁻¹ v`. -/
theorem table3_cycles :
    table3Cycles.length = table3.length ∧
      ∀ e ∈ (table3.zip table3Perm).zip table3Cycles,
        IsCycleList (e.1.2⁻¹ * u e.1.1.1) e.2.1 ∧
          IsCycleList ((u e.1.1.1 * g)⁻¹ * e.1.2) e.2.2 := by
  decide

/-- Table 3, caption: the steps from `u_i` to `v` (by `h_r`) and from `v` to `u_i g` (by
`h_{8-r}`) both satisfy the conditions of Lemma 2.4 exactly for the entries in which no cycle
contains two of the low indices `1, 2, 3`; these are the entries counted in Proposition 4.2. -/
theorem table3_counted :
    ∀ e ∈ (table3.zip table3Perm).zip table3Cycles,
      (MoveCond 3 e.1.1.2.1 (u e.1.1.1) e.1.2 ∧
        MoveCond 3 (8 - e.1.1.2.1) e.1.2 (u e.1.1.1 * g)) ↔
        ∀ c ∈ e.2.1 ++ e.2.2, (c.filter (· ≤ 3)).length ≤ 1 := by
  -- kernel `decide` on the chain form of the conditions, then `moveCond_iff_cyc`
  have key : ∀ e ∈ (table3.zip table3Perm).zip table3Cycles,
      (MoveCondChain 3 e.1.1.2.1 (u e.1.1.1) e.1.2 ∧
        MoveCondChain 3 (8 - e.1.1.2.1) e.1.2 (u e.1.1.1 * g)) ↔
        ∀ c ∈ e.2.1 ++ e.2.2, (c.filter (· ≤ 3)).length ≤ 1 := by
    decide
  intro e he
  rw [← MoveCycAux.moveCond_iff_cyc, ← MoveCycAux.moveCond_iff_cyc]
  exact key e he
end Deg8

end FKNonneg
