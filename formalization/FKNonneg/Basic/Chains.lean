import FKNonneg.Basic.Gen
import Mathlib.Data.Fintype.Card

/-!
# Lemma 2.4 in chain form

An equivalent form of the conditions and of the monomial of Lemma 2.4, used inside the proofs and
not stated in the paper. The chain of a low index `i` lists the high indices `c₁ = v⁻¹(u(i))`,
`c₂ = v⁻¹(u(c₁))`, … (the cycle of `v⁻¹u` through `i`) as long as they lie in the set `D` of high
indices `c` with `v(c) ≠ u(c)`. The paper's cycle form is `MoveCond` and `cycleWord` in
`FKNonneg.Basic.Cycles`, and `FKNonneg.Rep.MoveCycles` proves that the two forms agree. Indices
are 0-based: the low indices are `i < k` and the high indices are `c ≥ k`.
-/

namespace FKNonneg

/-! ### Chains and the conditions (i)–(iii) of the chain form -/

section Chains
variable {n : ℕ}

/-- The set `D` of high indices `c ≥ k` with `v c ≠ u c`. -/
def moveD (k : ℕ) (u v : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun c => k ≤ (c : ℕ) ∧ v c ≠ u c

/-- The high indices of the chain that starts at the value `z`, in order: `c = v⁻¹ z` if `c ∈ D`,
followed by the chain that starts at `u c`. The natural-number argument bounds the length; under
condition (i) the values `u c` strictly increase along a chain, so `n` suffices. -/
def chainCols (k : ℕ) (u v : Equiv.Perm (Fin n)) : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | f + 1, z =>
    if v.symm z ∈ moveD k u v then v.symm z :: chainCols k u v f (u (v.symm z)) else []

/-- The value at which the chain that starts at `z` stops. -/
def chainEnd (k : ℕ) (u v : Equiv.Perm (Fin n)) : ℕ → Fin n → Fin n
  | 0, z => z
  | f + 1, z => if v.symm z ∈ moveD k u v then chainEnd k u v f (u (v.symm z)) else z

/-- The conditions of Lemma 2.4 in chain form: (i) `v c < u c` for every `c ∈ D`, and `D` has `r`
elements; (ii) for every low index `i`, the chain that starts at `u i` ends at `v i`; (iii) every
`c ∈ D` lies on the chain of some low index. They are equivalent to `MoveCond`. -/
def MoveCondChain (k r : ℕ) (u v : Equiv.Perm (Fin n)) : Prop :=
  ((∀ c ∈ moveD k u v, v c < u c) ∧ (moveD k u v).card = r) ∧
  (∀ i : Fin n, (i : ℕ) < k → chainEnd k u v n (u i) = v i) ∧
  (∀ c ∈ moveD k u v, ∃ i : Fin n, (i : ℕ) < k ∧ c ∈ chainCols k u v n (u i))

instance (k r : ℕ) (u v : Equiv.Perm (Fin n)) : Decidable (MoveCondChain k r u v) := by
  unfold MoveCondChain; infer_instance

/-- The monomial of Lemma 2.4 in chain form: for the low indices `i` in increasing order, the
letters `[i c]` for the high indices `c` of the chain of `i`, in order. -/
def chainWord (k : ℕ) (u v : Equiv.Perm (Fin n)) : List (Gen n) :=
  ((List.finRange n).filter fun i : Fin n => (i : ℕ) < k).flatMap fun i =>
    (chainCols k u v n (u i)).filterMap fun c => if h : i < c then some ⟨(i, c), h⟩ else none

end Chains

end FKNonneg
