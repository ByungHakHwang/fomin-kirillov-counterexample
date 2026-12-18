import FKNonneg.Degree8.Transpositions
import FKNonneg.Basic.Data

/-!
# Lemma 3.3

`lem_factorization` is Lemma 3.3: if `γ = (1 8 4 3)(2 7 5 6)` is a product of eight transpositions
`τ_8 ⋯ τ_1` among which `t_{12}`, `t_{67}` and `t_{78}` occur, then none of `t_{25}`, `t_{35}`,
`t_{45}`, `t_{36}`, `t_{46}` occurs. The statement is 0-based (`swap 0 1` is `t_{12}`), and the list
`L = [τ_8, …, τ_1]` has product `γ`.
-/

namespace FKNonneg

/-! ### Auxiliary lemmas -/

namespace Factorization

open Equiv Equiv.Perm

/-- A nodup list whose entries occur in `L` is a permutation of a sublist of `L`. -/
theorem exists_sublist_perm {β : Type*} [DecidableEq β] (L T : List β) (hT : T.Nodup)
    (hTL : ∀ t ∈ T, t ∈ L) : ∃ S : List β, S.Sublist L ∧ S.Perm T := by
  refine ⟨L.dedup.filter (· ∈ T), List.filter_sublist.trans (List.dedup_sublist L), ?_⟩
  rw [List.perm_ext_iff_of_nodup ((List.nodup_dedup L).filter _) hT]
  intro x
  simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hTL x h, h⟩⟩

/-- Lemma 3.2(a) for chosen factors that pairwise commute: they can be split off in any order. -/
theorem split_off {α : Type*} [DecidableEq α] (L T : List (Perm α)) (hL : ∀ τ ∈ L, τ.IsSwap)
    (hT : T.Nodup) (hc : T.Pairwise Commute) (hTL : ∀ t ∈ T, t ∈ L) :
    ∃ Q : List (Perm α), (∀ τ ∈ Q, τ.IsSwap) ∧ Q.length = L.length - T.length ∧
      Q.prod = T.prod⁻¹ * L.prod ∧
      Subgroup.closure {τ | τ ∈ L} = Subgroup.closure {τ | τ ∈ T ∨ τ ∈ Q} := by
  classical
  obtain ⟨S, hSL, hST⟩ := exists_sublist_perm L T hT hTL
  obtain ⟨Q, hQ, hlen, hprod, hcl⟩ := lem_transpositions_a L S hL hSL
  have hSprod : S.prod = T.prod := hST.prod_eq' ((hST.pairwise_iff fun h => h.symm).mpr hc)
  refine ⟨Q, hQ, by rw [hlen, hST.length_eq], ?_, ?_⟩
  · rw [hprod, ← hSprod, inv_mul_cancel_left]
  · rw [hcl]
    congr 1
    ext τ
    simp only [Set.mem_ofPred_eq, hST.mem_iff]

/-- A permutation all of whose points lie in the orbits of `k` given points has at most `k`
orbits. -/
theorem orbitCount_le_of_reps {α : Type*} {k : ℕ} (σ : Perm α) (r : Fin k → α)
    (h : ∀ x, ∃ i : Fin k, ∃ j : ℕ, (σ ^ j) (r i) = x) : TauCeti.orbitCount σ ≤ k := by
  rw [TauCeti.orbitCount_def]
  have hs : Function.Surjective fun i : Fin k => (Quotient.mk (SameCycle.setoid σ) (r i)) := by
    intro q
    induction q using Quotient.ind with
    | _ x =>
      obtain ⟨i, j, hj⟩ := h x
      exact ⟨i, Quotient.sound ⟨(j : ℤ), by rw [zpow_natCast]; exact hj⟩⟩
  simpa using Nat.card_le_card_of_surjective _ hs

/-- The subgroup of permutations preserving a predicate. -/
def stab {α : Type*} (p : α → Prop) : Subgroup (Perm α) where
  carrier := {σ | ∀ x, p (σ x) ↔ p x}
  one_mem' := fun x => Iff.rfl
  mul_mem' := fun ha hb x => (ha _).trans (hb x)
  inv_mem' := fun {σ} h x => by
    have := h (σ⁻¹ x)
    rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x] at this
    exact this.symm

theorem mem_stab {α : Type*} (p : α → Prop) (σ : Perm α) :
    σ ∈ stab p ↔ ∀ x, p (σ x) ↔ p x := Iff.rfl

theorem swap_mem_stab {α : Type*} [DecidableEq α] (p : α → Prop) (a b : α) (h : p a ↔ p b) :
    swap a b ∈ stab p := by
  intro x
  rw [swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · exact Iff.rfl

theorem sameCycle_stab {α : Type*} (p : α → Prop) (σ : Perm α) (hσ : σ ∈ stab p) {a b : α}
    (h : σ.SameCycle a b) : p a ↔ p b := by
  obtain ⟨i, rfl⟩ := h
  exact ((stab p).zpow_mem hσ i a).symm

/-- The first case of the proof of Lemma 3.3: if three commuting factors `T` occur and
`T.prod⁻¹ γ` is an `8`-cycle (`horb`), then the other five factors would have this product, which
is impossible. -/
theorem case_cycle (L : List (Perm (Fin 8))) (hL : ∀ τ ∈ L, τ.IsSwap) (hlen : L.length = 8)
    (hprod : L.prod = Deg8.gamma) (T : List (Perm (Fin 8))) (hT : T.Nodup)
    (hc : T.Pairwise fun a b => a * b = b * a) (hTL : ∀ t ∈ T, t ∈ L) (hTlen : T.length = 3)
    (horb : ∀ x : Fin 8, ∃ j : Fin 8, ((T.prod⁻¹ * Deg8.gamma) ^ (j : ℕ)) 0 = x) : False := by
  obtain ⟨Q, hQ, hQlen, hQprod, -⟩ := split_off L T hL hT hc hTL
  have h1 := TauCeti.card_le_orbitCount_add_length hQ
  have h2 : TauCeti.orbitCount Q.prod ≤ 1 := by
    rw [hQprod, hprod]
    exact orbitCount_le_of_reps _ ![0] fun x => by
      obtain ⟨j, hj⟩ := horb x
      exact ⟨0, j, hj⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  omega

/-- Data for the first case: `(t₁₂ t₇₈ τ)⁻¹ γ` is an `8`-cycle through `1`, for `τ = t₃₅` (0-based
`swap 2 4`); likewise `orbit_25`, `orbit_34`, `orbit_35` for `t₃₆`, `t₄₅`, `t₄₆`. -/
theorem orbit_24 : ∀ x : Fin 8, ∃ j : Fin 8,
    ((([swap 0 1, swap 6 7, swap 2 4] : List (Perm (Fin 8))).prod⁻¹ * Deg8.gamma) ^ (j : ℕ)) 0 =
      x := by
  decide +kernel

theorem orbit_25 : ∀ x : Fin 8, ∃ j : Fin 8,
    ((([swap 0 1, swap 6 7, swap 2 5] : List (Perm (Fin 8))).prod⁻¹ * Deg8.gamma) ^ (j : ℕ)) 0 =
      x := by
  decide +kernel

theorem orbit_34 : ∀ x : Fin 8, ∃ j : Fin 8,
    ((([swap 0 1, swap 6 7, swap 3 4] : List (Perm (Fin 8))).prod⁻¹ * Deg8.gamma) ^ (j : ℕ)) 0 =
      x := by
  decide +kernel

theorem orbit_35 : ∀ x : Fin 8, ∃ j : Fin 8,
    ((([swap 0 1, swap 6 7, swap 3 5] : List (Perm (Fin 8))).prod⁻¹ * Deg8.gamma) ^ (j : ℕ)) 0 =
      x := by
  decide +kernel

/-- Data for the second case: every point of `(t₂₅ t₆₇)⁻¹ γ = (1 8 4 3)(2 6 5 7)` lies in the
orbit of `1` or of `2`. -/
theorem orbit_14 : ∀ x : Fin 8, ∃ i : Fin 2, ∃ j : Fin 8,
    ((([swap 1 4, swap 5 6] : List (Perm (Fin 8))).prod⁻¹ * Deg8.gamma) ^ (j : ℕ)) (![0, 1] i) =
      x := by
  decide +kernel

/-- The set `{1,3,4,8}` (0-based `{0,2,3,7}`) of the second case. -/
def blk : Fin 8 → Prop := fun x => x ∈ ({0, 2, 3, 7} : Finset (Fin 8))

instance : DecidablePred blk := fun x => inferInstanceAs (Decidable (x ∈ _))

/-- Data for the second case: `(t₂₅ t₆₇)⁻¹ γ` preserves the set `{1,3,4,8}`. -/
theorem stab_14 : ∀ x : Fin 8,
    blk ((([swap 1 4, swap 5 6] : List (Perm (Fin 8))).prod⁻¹ * Deg8.gamma) x) ↔ blk x := by
  decide +kernel

/-- The second case of the proof of Lemma 3.3: after splitting off `t₂₅` and `t₆₇`, the remaining
six factors have product `(1 8 4 3)(2 6 5 7)`, which has two cycles. So every factor preserves
`{1,3,4,8}`, which contradicts `t₁₂`. -/
theorem case_block (L : List (Perm (Fin 8))) (hL : ∀ τ ∈ L, τ.IsSwap) (hlen : L.length = 8)
    (hprod : L.prod = Deg8.gamma) (h01 : swap 0 1 ∈ L) (h14 : swap 1 4 ∈ L)
    (h56 : swap 5 6 ∈ L) : False := by
  have hc : [swap 1 4, swap 5 6].Pairwise fun a b : Perm (Fin 8) => a * b = b * a := by decide
  obtain ⟨Q, hQ, hQlen, hQprod, hcl⟩ := split_off L [swap 1 4, swap 5 6] hL (by decide) hc
    (by simp [h14, h56])
  have h1 := TauCeti.card_le_orbitCount_add_length hQ
  have h2 : TauCeti.orbitCount Q.prod ≤ 2 := by
    rw [hQprod, hprod]
    exact orbitCount_le_of_reps _ ![0, 1] fun x => by
      obtain ⟨i, j, hj⟩ := orbit_14 x
      exact ⟨i, j, hj⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have heq : Nat.card (Fin 8) = TauCeti.orbitCount Q.prod + Q.length := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hQlen, hlen]
    simp only [List.length_cons, List.length_nil] at hQlen ⊢
    omega
  have hsc := Transpositions.sameCycle_of_card_eq Q hQ heq
  have hρ : Q.prod ∈ stab blk := by
    rw [hQprod, hprod, mem_stab]
    exact stab_14
  have hgen : Subgroup.closure {τ | τ ∈ L} ≤ stab blk := by
    rw [hcl, Subgroup.closure_le]
    rintro τ (hτ | hτ)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl
      · exact swap_mem_stab blk 1 4 (by decide)
      · exact swap_mem_stab blk 5 6 (by decide)
    · obtain ⟨a, b, -, rfl⟩ := hQ τ hτ
      exact swap_mem_stab blk a b (sameCycle_stab blk _ hρ (hsc a b hτ))
  have h := (mem_stab blk _).mp (hgen (Subgroup.subset_closure h01)) 0
  revert h
  decide

end Factorization

/-! ### Lemma 3.3 -/

open Equiv in
theorem lem_factorization :
    ¬ ∃ L : List (Perm (Fin 8)), L.length = 8 ∧ (∀ τ ∈ L, τ.IsSwap) ∧ L.prod = Deg8.gamma ∧
      swap 0 1 ∈ L ∧ swap 5 6 ∈ L ∧ swap 6 7 ∈ L ∧
      (swap 1 4 ∈ L ∨ swap 2 4 ∈ L ∨ swap 2 5 ∈ L ∨ swap 3 4 ∈ L ∨ swap 3 5 ∈ L) := by
  rintro ⟨L, hlen, hL, hprod, h01, h56, h67, h14 | h24 | h25 | h34 | h35⟩
  · exact Factorization.case_block L hL hlen hprod h01 h14 h56
  · exact Factorization.case_cycle L hL hlen hprod _ (by decide) (by decide)
      (by simp [h01, h67, h24]) rfl Factorization.orbit_24
  · exact Factorization.case_cycle L hL hlen hprod _ (by decide) (by decide)
      (by simp [h01, h67, h25]) rfl Factorization.orbit_25
  · exact Factorization.case_cycle L hL hlen hprod _ (by decide) (by decide)
      (by simp [h01, h67, h34]) rfl Factorization.orbit_34
  · exact Factorization.case_cycle L hL hlen hprod _ (by decide) (by decide)
      (by simp [h01, h67, h35]) rfl Factorization.orbit_35

end FKNonneg
