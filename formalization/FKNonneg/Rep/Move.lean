import FKNonneg.Pieri.Complete
import FKNonneg.Rep.MoveWord
import FKNonneg.Rep.Action
import FKNonneg.Rep.MoveCycles

/-!
# Lemma 2.4

`lem_move` and `lem_move_unique` are Lemma 2.4: `⟨u · h_r(θ_1, …, θ_k), v⟩` is `1` if conditions
(i) and (ii) hold (`MoveCond`) and `0` otherwise, and in the first case `cycleWord k u v` is the
only `m ∈ 𝓗_{k,n}(r)` with `u · m = v`. They are deduced from `lem_move_chain` and
`lem_move_chain_unique`, the same statements with the chain conditions of
`FKNonneg.Basic.Chains`.
-/

open MvPolynomial

namespace FKNonneg

namespace MoveAux

/-- The words of `𝓗_{k,n}(r)` that map `u` to `v`: the chain word if `MoveCondChain` holds, and
none otherwise. -/
theorem filter_actWord_HSet {n : ℕ} (k r : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (u v : Equiv.Perm (Fin n)) :
    (HSet n k r).filter (fun w => actWord u w = some v) =
      if MoveCondChain k r u v then {chainWord k u v} else ∅ := by
  split_ifs with h
  · ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hv⟩
      exact (hword_move k r hk hkn u v w hw hv).2
    · rintro rfl
      exact chainWord_spec k r hk hkn u v h
  · ext w
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hw hv
    exact h (hword_move k r hk hkn u v w hw hv).1

end MoveAux

/-! ### Lemma 2.4 with the chain conditions -/

open FKAlg in
theorem lem_move_chain (K : Type*) [Field K] [CharZero K] {n : ℕ} (k r : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (u v : Equiv.Perm (Fin n)) :
    act (Finsupp.single u 1) (hTheta K n k r) v = if MoveCondChain k r u v then 1 else 0 := by
  rw [← coeffForm_apply, pieri_complete K n k r hk hkn, map_sum]
  simp_rw [coeffForm_mono]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    MoveAux.filter_actWord_HSet k r hk hkn u v]
  split_ifs <;> simp

open FKAlg in
open scoped Classical in
theorem lem_move_chain_unique (K : Type*) [Field K] [CharZero K] {n : ℕ} (k r : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (u v : Equiv.Perm (Fin n)) (h : MoveCondChain k r u v) :
    (HSet n k r).filter (fun w => act (Finsupp.single u 1) (mono K w) = Finsupp.single v 1) =
      {chainWord k u v} := by
  have key := MoveAux.filter_actWord_HSet k r hk hkn u v
  simp only [h, ↓reduceIte] at key
  rw [← key]
  apply Finset.filter_congr
  intro w _
  rw [act_mono_eq]
  cases actWord u w with
  | none =>
    exact ⟨fun h0 => absurd h0.symm (Finsupp.single_ne_zero.mpr one_ne_zero),
      fun h0 => by cases h0⟩
  | some y =>
    simp only [Option.elim_some, Option.some.injEq]
    exact Finsupp.single_left_inj one_ne_zero

/-! ### Lemma 2.4 -/

open FKAlg in
/-- Lemma 2.4: `⟨u · h_r(θ_1, …, θ_k), v⟩` is `1` if conditions (i) and (ii) hold, and `0`
otherwise. -/
theorem lem_move (K : Type*) [Field K] [CharZero K] {n : ℕ} (k r : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (u v : Equiv.Perm (Fin n)) :
    act (Finsupp.single u 1) (hTheta K n k r) v = if MoveCond k r u v then 1 else 0 := by
  rw [lem_move_chain K k r hk hkn u v]
  exact if_congr (MoveCycAux.moveCond_iff_cyc k r u v) rfl rfl

open FKAlg in
open scoped Classical in
/-- Lemma 2.4: under conditions (i) and (ii), `cycleWord k u v` is the only `m ∈ 𝓗_{k,n}(r)` with
`u · m = v`. -/
theorem lem_move_unique (K : Type*) [Field K] [CharZero K] {n : ℕ} (k r : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (u v : Equiv.Perm (Fin n)) (h : MoveCond k r u v) :
    (HSet n k r).filter (fun w => act (Finsupp.single u 1) (mono K w) = Finsupp.single v 1) =
      {cycleWord k u v} := by
  rw [← MoveCycAux.chainWord_eq_cycleWord h]
  exact lem_move_chain_unique K k r hk hkn u v ((MoveCycAux.moveCond_iff_cyc k r u v).mpr h)

end FKNonneg
