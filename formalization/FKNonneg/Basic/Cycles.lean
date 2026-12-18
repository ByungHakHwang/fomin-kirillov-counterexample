import FKNonneg.Basic.Gen
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Lemma 2.4: the conditions and the monomial

The conditions (i) and (ii) of Lemma 2.4 (`MoveCond`) and the monomial `m ∈ 𝓗_{k,n}(r)` with
`u · m = v` described there (`cycleWord`), stated with the cycles of `v⁻¹u` as in the paper.
Indices are 0-based: the low indices are `i < k` and the high indices are `c ≥ k`.
-/

namespace FKNonneg

/-! ### Lemma 2.4: conditions (i), (ii) and the monomial -/

section Cycles
variable {n : ℕ}

/-- Conditions (i) and (ii) of Lemma 2.4, with low indices `i < k` and high indices `c ≥ k`:
(i) `v c ≤ u c` for every high index `c`, and `v c < u c` for exactly `r` of them;
(ii) every cycle of `v⁻¹ * u` of length at least two contains exactly one low index, stated as:
every index moved by `v⁻¹ * u` lies in the cycle of exactly one low index. -/
def MoveCond (k r : ℕ) (u v : Equiv.Perm (Fin n)) : Prop :=
  ((∀ c : Fin n, k ≤ (c : ℕ) → v c ≤ u c) ∧
    (Finset.univ.filter fun c : Fin n => k ≤ (c : ℕ) ∧ v c < u c).card = r) ∧
  (∀ a : Fin n, (v⁻¹ * u) a ≠ a → ∃! i : Fin n, (i : ℕ) < k ∧ (v⁻¹ * u).SameCycle a i)

instance (k r : ℕ) (u v : Equiv.Perm (Fin n)) : Decidable (MoveCond k r u v) := by
  unfold MoveCond ExistsUnique; infer_instance

/-- The monomial of Lemma 2.4: for the low indices `i` in increasing order, the letters
`[i c₁] ⋯ [i c_f]`, where `(i c₁ … c_f)` is the cycle of `v⁻¹ * u` containing `i`
(`Equiv.Perm.toList` lists it from `i`, and is empty when `i` is fixed). -/
def cycleWord (k : ℕ) (u v : Equiv.Perm (Fin n)) : List (Gen n) :=
  ((List.finRange n).filter fun i : Fin n => (i : ℕ) < k).flatMap fun i =>
    ((v⁻¹ * u).toList i).tail.filterMap fun c => if h : i < c then some ⟨(i, c), h⟩ else none

end Cycles

end FKNonneg
