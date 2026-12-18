import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Group.Subgroup.Lattice
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Lemma 3.2: products of transpositions

`lem_transpositions_a` and `lem_transpositions_b` are Lemma 3.2 (a) and (b). The inequality in (b)
comes from the Tau Ceti library (`TauCeti.card_le_orbitCount_add_length`).
-/

namespace FKNonneg

/-! ### Auxiliary lemmas -/

namespace Transpositions

open Equiv Equiv.Perm

/-- Conjugating a transposition gives a transposition. -/
theorem isSwap_inv_mul_mul {α : Type*} [DecidableEq α] {τ : Perm α} (hτ : τ.IsSwap)
    (g : Perm α) : (g⁻¹ * τ * g).IsSwap := by
  obtain ⟨x, y, hxy, rfl⟩ := hτ
  refine ⟨g⁻¹ x, g⁻¹ y, fun h => hxy (g⁻¹.injective h), ?_⟩
  rw [swap_apply_apply, inv_inv]

/-- Adjoining the same generator to two generating sets of the same subgroup. -/
theorem closure_insert_congr {G : Type*} [Group G] {X Y : Set G} (a : G)
    (h : Subgroup.closure X = Subgroup.closure Y) :
    Subgroup.closure (insert a X) = Subgroup.closure (insert a Y) := by
  rw [Set.insert_eq, Subgroup.closure_union, h, ← Subgroup.closure_union, ← Set.insert_eq]

/-- Adjoining `a` or its conjugate `g⁻¹ a g` by an element `g` of the subgroup generates the same
subgroup. -/
theorem closure_insert_conj {G : Type*} [Group G] {X : Set G} (a g : G)
    (hg : g ∈ Subgroup.closure X) :
    Subgroup.closure (insert a X) = Subgroup.closure (insert (g⁻¹ * a * g) X) := by
  have hgX : ∀ {Z : Set G}, g ∈ Subgroup.closure (Z ∪ X) := fun {Z} =>
    (Subgroup.closure_mono Set.subset_union_right) hg
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro z (rfl | hz)
    · have hc : g⁻¹ * z * g ∈ Subgroup.closure (insert (g⁻¹ * z * g) X) :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have hg' : g ∈ Subgroup.closure (insert (g⁻¹ * z * g) X) := by
        rw [Set.insert_eq]; exact hgX
      have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hg' hc) (Subgroup.inv_mem _ hg')
      simpa [mul_assoc] using this
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hz)
  · rw [Subgroup.closure_le]
    rintro z (rfl | hz)
    · have ha : a ∈ Subgroup.closure (insert a X) := Subgroup.subset_closure (Set.mem_insert _ _)
      have hg' : g ∈ Subgroup.closure (insert a X) := by
        rw [Set.insert_eq]; exact hgX
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg') ha) hg'
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hz)

/-- The orbit-count form of the equality case of Lemma 3.2(b): if a list of transpositions has
exactly the minimal length `Nat.card α - orbitCount L.prod`, then every factor merges two cycles of
the partial product, so its two points lie in one cycle of the full product. -/
theorem sameCycle_of_card_eq {α : Type*} [Finite α] [DecidableEq α] (L : List (Perm α))
    (hL : ∀ τ ∈ L, τ.IsSwap) (h : Nat.card α = TauCeti.orbitCount L.prod + L.length) :
    ∀ a b : α, swap a b ∈ L → L.prod.SameCycle a b := by
  induction L with
  | nil => simp
  | cons t L ih =>
    obtain ⟨u, v, huv, rfl⟩ := hL t (List.mem_cons_self ..)
    have hL' : ∀ τ ∈ L, τ.IsSwap := fun τ hτ => hL τ (List.mem_cons_of_mem _ hτ)
    have hlow := TauCeti.card_le_orbitCount_add_length hL'
    have hstep := L.prod.orbitCount_le_orbitCount_swap_mul_add_one u v
    rw [List.prod_cons, List.length_cons] at h
    have hmerge : TauCeti.orbitCount L.prod = TauCeti.orbitCount (swap u v * L.prod) + 1 := by
      omega
    have hrest : Nat.card α = TauCeti.orbitCount L.prod + L.length := by omega
    -- a merging step: the two points of the swap lie in different cycles of the partial product
    have hnot : ∀ x y : α, swap x y = swap u v → ¬ L.prod.SameCycle x y := by
      intro x y hxy hsc
      rcases eq_or_ne x y with rfl | hne
      · rw [swap_self] at hxy
        exact huv ((by simpa using congrArg (fun f : Perm α => f u) hxy.symm : v = u)).symm
      · have := TauCeti.orbitCount_swap_mul_of_sameCycle hne hsc
        rw [hxy] at this
        omega
    have hjoin : (swap u v * L.prod).SameCycle u v :=
      TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        (L.prod.injective.mem_periodicPts v) (hnot u v rfl)
    intro a b hab
    rw [List.prod_cons]
    rcases List.mem_cons.mp hab with hab | hab
    · rcases eq_or_ne a b with rfl | hne
      · exact SameCycle.refl _ _
      · rw [← hab]
        have hn := hnot a b hab
        exact TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
          (L.prod.injective.mem_periodicPts b) hn
    · exact hjoin.swap_mul_of_sameCycle (ih hL' hrest a b hab)

end Transpositions

/-! ### Lemma 3.2 -/

/-- Lemma 3.2(a). The list `L = [τ_d, …, τ_1]` has product `τ_d ⋯ τ_1`, and the sublist `S`
lists the chosen factors in the same order, so `S.prod` is the paper's `ρ` and `Q.prod` is `ρ'`. -/
theorem lem_transpositions_a {α : Type*} [DecidableEq α] (L S : List (Equiv.Perm α))
    (hL : ∀ τ ∈ L, τ.IsSwap) (hS : S.Sublist L) :
    ∃ Q : List (Equiv.Perm α), (∀ τ ∈ Q, τ.IsSwap) ∧ Q.length = L.length - S.length ∧
      L.prod = S.prod * Q.prod ∧
      Subgroup.closure {τ | τ ∈ L} = Subgroup.closure {τ | τ ∈ S ∨ τ ∈ Q} := by
  induction hS with
  | slnil => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | @cons S L a hSL ih =>
    obtain ⟨Q, hQ, hlen, hprod, hcl⟩ := ih fun τ hτ => hL τ (List.mem_cons_of_mem _ hτ)
    have hle := hSL.length_le
    refine ⟨(S.prod⁻¹ * a * S.prod) :: Q, ?_, ?_, ?_, ?_⟩
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact Transpositions.isSwap_inv_mul_mul (hL a (List.mem_cons_self ..)) _
      · exact hQ τ hτ
    · simp only [List.length_cons]; omega
    · rw [List.prod_cons, List.prod_cons, hprod]; group
    · have hgS : S.prod ∈ Subgroup.closure {τ | τ ∈ S ∨ τ ∈ Q} :=
        Subgroup.list_prod_mem _ fun τ hτ => Subgroup.subset_closure (Or.inl hτ)
      have e1 : {τ | τ ∈ a :: L} = insert a {τ | τ ∈ L} := by
        ext τ; simp
      have e2 : {τ | τ ∈ S ∨ τ ∈ (S.prod⁻¹ * a * S.prod) :: Q} =
          insert (S.prod⁻¹ * a * S.prod) {τ | τ ∈ S ∨ τ ∈ Q} := by
        ext τ; simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]; tauto
      rw [e1, e2, Transpositions.closure_insert_congr a hcl,
        Transpositions.closure_insert_conj a _ hgS]
  | @cons_cons S L a hSL ih =>
    obtain ⟨Q, hQ, hlen, hprod, hcl⟩ := ih fun τ hτ => hL τ (List.mem_cons_of_mem _ hτ)
    refine ⟨Q, hQ, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · rw [List.prod_cons, List.prod_cons, hprod, mul_assoc]
    · have e1 : {τ | τ ∈ a :: L} = insert a {τ | τ ∈ L} := by
        ext τ; simp
      have e2 : {τ | τ ∈ a :: S ∨ τ ∈ Q} = insert a {τ | τ ∈ S ∨ τ ∈ Q} := by
        ext τ; simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]; tauto
      rw [e1, e2, Transpositions.closure_insert_congr a hcl]

/-- Lemma 3.2(b). `L.prod.partition.parts.card` is `cyc(τ_d ⋯ τ_1)`, the number of cycles
including fixed points. -/
theorem lem_transpositions_b {α : Type*} [Fintype α] [DecidableEq α] (L : List (Equiv.Perm α))
    (hL : ∀ τ ∈ L, τ.IsSwap) :
    Fintype.card α ≤ L.length + L.prod.partition.parts.card ∧
    (L.length + L.prod.partition.parts.card = Fintype.card α →
      ∀ a b : α, a ≠ b → Equiv.swap a b ∈ L → L.prod.SameCycle a b) := by
  have hlow := TauCeti.card_le_orbitCount_add_length hL
  rw [Nat.card_eq_fintype_card, Equiv.Perm.orbitCount_eq_card_parts_partition] at hlow
  refine ⟨by omega, fun h a b _ hab => Transpositions.sameCycle_of_card_eq L hL ?_ a b hab⟩
  rw [Nat.card_eq_fintype_card, Equiv.Perm.orbitCount_eq_card_parts_partition]
  omega

end FKNonneg
