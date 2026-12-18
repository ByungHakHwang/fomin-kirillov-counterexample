import FKNonneg.Basic.Gen
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Fintype.Perm

/-!
# The permutations of Theorem 1.2 and Section 3

The permutation `w = 16723458` of Theorem 1.2, the permutation `14567238` of the example after
Corollary 1.4, the permutations `g`, `u_i` and `σ_i` of Table 1, and `γ` of Lemma 3.3, with the
identities `u₀ g u₀⁻¹ = γ` (proof of Proposition 3.4) and `g = π([14][15][16][24][27][28][26][35])`
(Remark 4.4), all checked by `decide`. Permutations are stored 0-based, and `oneLine` prints the
paper's 1-based one-line notation.
-/

namespace FKNonneg

/-! ### Theorem 1.2, Table 1, Lemma 3.3, Remark 4.4 -/

/-- `w = 16723458` (Theorem 1.2). -/
def wMain : Equiv.Perm (Fin 8) :=
  ⟨![0, 5, 6, 1, 2, 3, 4, 7], ![0, 3, 4, 5, 6, 1, 2, 7], by decide, by decide⟩

/-- `14567238` (the example after Corollary 1.4). -/
def wConj : Equiv.Perm (Fin 8) :=
  ⟨![0, 3, 4, 5, 6, 1, 2, 7], ![0, 5, 6, 1, 2, 3, 4, 7], by decide, by decide⟩

namespace Deg8

/-- `g = 65423817`. -/
def g : Equiv.Perm (Fin 8) :=
  ⟨![5, 4, 3, 1, 2, 7, 0, 6], ![6, 3, 4, 2, 1, 0, 7, 5], by decide, by decide⟩

/-- `u₀, …, u₄` of Table 1. -/
def u : Fin 5 → Equiv.Perm (Fin 8) :=
  ![⟨![0, 4, 1, 6, 5, 7, 2, 3], ![0, 2, 6, 7, 1, 4, 3, 5], by decide, by decide⟩,
    ⟨![0, 4, 1, 7, 5, 6, 2, 3], ![0, 2, 6, 7, 1, 4, 5, 3], by decide, by decide⟩,
    ⟨![1, 4, 0, 6, 5, 7, 2, 3], ![2, 0, 6, 7, 1, 4, 3, 5], by decide, by decide⟩,
    ⟨![0, 4, 1, 5, 6, 7, 2, 3], ![0, 2, 6, 7, 1, 3, 4, 5], by decide, by decide⟩,
    ⟨![0, 1, 2, 6, 3, 7, 4, 5], ![0, 1, 2, 4, 6, 7, 3, 5], by decide, by decide⟩]

/-- `σ_i = u_i u₀⁻¹` (Table 1). -/
def sigma (i : Fin 5) : Equiv.Perm (Fin 8) := u i * (u 0)⁻¹

/-- `γ = (1 8 4 3)(2 7 5 6)` of Lemma 3.3. -/
def gamma : Equiv.Perm (Fin 8) := c[0, 7, 3, 2] * c[1, 6, 4, 5]

end Deg8

theorem oneLine_wMain : oneLine wMain = [1, 6, 7, 2, 3, 4, 5, 8] := by decide
theorem oneLine_wConj : oneLine wConj = [1, 4, 5, 6, 7, 2, 3, 8] := by decide
theorem Deg8.oneLine_g : oneLine Deg8.g = [6, 5, 4, 2, 3, 8, 1, 7] := by decide
/-- Table 1, columns `u_i` and `u_i g`. -/
theorem Deg8.table1 :
    (List.ofFn fun i => (oneLine (Deg8.u i), oneLine (Deg8.u i * Deg8.g))) =
      [([1,5,2,7,6,8,3,4], [8,6,7,5,2,4,1,3]), ([1,5,2,8,6,7,3,4], [7,6,8,5,2,4,1,3]),
       ([2,5,1,7,6,8,3,4], [8,6,7,5,1,4,2,3]), ([1,5,2,6,7,8,3,4], [8,7,6,5,2,4,1,3]),
       ([1,2,3,7,4,8,5,6], [8,4,7,2,3,6,1,5])] := by decide
/-- Table 1, column `σ_i`. -/
theorem Deg8.sigma_eq :
    Deg8.sigma 1 = Equiv.swap 6 7 ∧ Deg8.sigma 2 = Equiv.swap 0 1 ∧
      Deg8.sigma 3 = Equiv.swap 5 6 ∧ oneLine (Deg8.sigma 4) = [1, 3, 5, 6, 2, 4, 7, 8] := by decide
/-- Proof of Proposition 3.4: `u₀ g u₀⁻¹ = γ`. -/
theorem Deg8.gamma_eq : Deg8.u 0 * Deg8.g * (Deg8.u 0)⁻¹ = Deg8.gamma := by decide
/-- Remark 4.4: `g = π([14][15][16][24][27][28][26][35])`. -/
theorem Deg8.g_eq_wordPerm :
    wordPerm (word1 [(1,4),(1,5),(1,6),(2,4),(2,7),(2,8),(2,6),(3,5)] : List (Gen 8)) = Deg8.g := by
  decide

end FKNonneg
