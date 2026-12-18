import FKNonneg.Basic.Data

/-!
# Codes, shapes and Grassmannian permutations

The code and the shape of a permutation, Grassmannian permutations with descent at `k` (§2.1), and
the facts, checked by `decide`, that `16723458` is Grassmannian with descent at `3` and shape
`(4, 4)` (§4) and that `14567238` is Grassmannian with descent at `5` and shape `(2, 2, 2, 2)`.

* The shape is defined from the code, as the partition formed by its nonzero entries. For a
  Grassmannian permutation `w` with descent at `k`, the code is `(w(1)-1, …, w(k)-k, 0, …, 0)`, so
  this is the paper's `λ(w)`.
-/

namespace FKNonneg

/-! ### Code, shape and Grassmannian permutations; `16723458` and `14567238` -/

/-- The code: `code w i = #{j > i | w j < w i}`. -/
def code {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => i < j ∧ w j < w i).card

/-- The shape: the nonzero entries of the code, as a partition. For a Grassmannian permutation
this is the paper's `λ(w)`. -/
def shape {n : ℕ} (w : Equiv.Perm (Fin n)) : Nat.Partition (∑ i, code w i) :=
  Nat.Partition.ofSums _ (Finset.univ.val.map (code w)) rfl

/-- `w` is Grassmannian with descent at `k`: in the paper's 1-based indices, `w(i) > w(i+1)` if and
only if `i = k`. -/
def IsGrassmannian {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = i + 1 → (w j < w i ↔ (j : ℕ) = k)

instance {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) : Decidable (IsGrassmannian w k) := by
  unfold IsGrassmannian; infer_instance

/-- §4: `16723458` is Grassmannian with descent at `3`, code `(0,4,4,0,…)`, shape `(4,4)`. -/
theorem wMain_grassmannian :
    IsGrassmannian wMain 3 ∧ List.ofFn (code wMain) = [0, 4, 4, 0, 0, 0, 0, 0] ∧
      (shape wMain).parts = {4, 4} := by decide

/-- `14567238` is Grassmannian with descent at `5` and shape `(2,2,2,2)`. -/
theorem wConj_grassmannian :
    IsGrassmannian wConj 5 ∧ (shape wConj).parts = {2, 2, 2, 2} := by decide

end FKNonneg
