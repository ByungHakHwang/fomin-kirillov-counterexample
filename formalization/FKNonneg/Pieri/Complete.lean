import FKNonneg.Pieri.TheoremT
import FKNonneg.Symm.Complete
import FKNonneg.Symm.HE
import FKNonneg.Algebra.Dunkl
import FKNonneg.Algebra.Cone

/-!
# Corollary 2.2

`pieri_complete`, `hTheta_mem_Eplus` and `hTheta_eq_zero` are Corollary 2.2:
`h_r(θ_1, …, θ_k) = Σ_{m ∈ 𝓗_{k,n}(r)} m` for `1 ≤ k < n`. The Lean proof differs from the
paper's. It proves the formula for every `0 ≤ k ≤ n` directly, by induction on `k` and `r` with the
recursion `Pblk_succ` of `FKNonneg.Pieri.TheoremT`, and then deduces the identity
`e_r(θ_{Iᶜ}) = (-1)^r h_r(θ_I)` (`eThetaSet_compl`) from the case `k = n`. Theorem 2.1 is deduced
from these in `FKNonneg.Pieri.Elementary`.
-/

open MvPolynomial

namespace FKNonneg

/-! ### `h_r(θ_1, …, θ_k) = P_k(r)` -/

namespace FKAlg

/-- `h_r` in no variables: `δ_{r0}`. -/
theorem hsymm_fin_zero (R : Type*) [CommRing R] (r : ℕ) :
    hsymm (Fin 0) R r = if r = 0 then 1 else 0 := by
  ext μ
  rw [coeff_hsymm]
  have hμ : μ = 0 := Subsingleton.elim _ _
  subst hμ
  split_ifs with h1 h2 h2
  · simp
  · simp at h1; exact absurd h1.symm h2
  · subst h2; simp at h1
  · simp

/-- `P_0(r) = δ_{r0}`: there are no low indices. -/
theorem Pblk_zero_left (R : Type*) [CommRing R] (n r : ℕ) :
    Pblk R n 0 r = if r = 0 then 1 else 0 := by
  unfold Pblk
  have : (List.finRange n).filter (fun i : Fin n => (i : ℕ) < 0) = [] := by
    simp
  rw [this, Pr_nil_eq]

/-- `h_r(θ_1, …, θ_k) = P_k(r)` for `k ≤ n`: induction on `k`, then on `r`, using the identity
`h_{r+1}(x_1, …, x_k) = h_{r+1}(x_1, …, x_{k-1}) + x_k h_r(x_1, …, x_k)` (`hsymm_succ_last`)
evaluated at `θ` and the recursion `Pblk_succ`. -/
theorem hTheta_eq_Pblk (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∀ k, k ≤ n → ∀ r, hTheta K n k r = Pblk K n k r := by
  intro k
  induction k with
  | zero =>
    intro _ r
    rw [Pblk_zero_left, hTheta, hsymm_fin_zero]
    split_ifs <;> simp
  | succ k ih =>
    intro hk r
    induction r with
    | zero =>
      rw [hTheta, hsymm_zero, map_one]
      unfold Pblk
      rw [Pr_zero]
    | succ r ihr =>
      rw [Pblk_succ K n k r (by omega), ← ih (by omega) (r + 1), ← ihr, hTheta,
        hsymm_succ_last, map_add, map_mul, evalTheta_rename, evalTheta_X]
      rfl

end FKAlg

/-! ### Corollary 2.2 -/

open FKAlg in
/-- Corollary 2.2: `h_r(θ_1, …, θ_k) = Σ_{m ∈ 𝓗_{k,n}(r)} m` for `1 ≤ k < n`. -/
theorem pieri_complete (K : Type*) [Field K] [CharZero K] (n k r : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) : hTheta K n k r = ∑ w ∈ HSet n k r, mono K w := by
  -- `hk` is the paper's standing hypothesis `k ≥ 1`; the identity holds for every `k ≤ n`.
  exact (fun _ : 1 ≤ k => by rw [hTheta_eq_Pblk K n k hkn.le r, Pblk_eq_sum_HSet]) hk

open FKAlg in
/-- Corollary 2.2: `h_r(θ_1, …, θ_k) ∈ E_n⁺`. -/
theorem hTheta_mem_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n k r : ℕ) (hk : 1 ≤ k) (hkn : k < n) : hTheta K n k r ∈ Eplus K n := by
  rw [pieri_complete K n k r hk hkn]
  exact Submodule.sum_mem _ fun w _ => mono_mem_Eplus K w

open FKAlg in
/-- Corollary 2.2: `h_r(θ_1, …, θ_k) = 0` for `r > n - k`. -/
theorem hTheta_eq_zero (K : Type*) [Field K] [CharZero K] (n k r : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hr : n - k < r) : hTheta K n k r = 0 := by
  rw [pieri_complete K n k r hk hkn, HSet_eq_empty_of_lt hr, Finset.sum_empty]

/-! ### The formula of Corollary 2.2 for `0 ≤ k ≤ n`, and `e_r(θ_{Iᶜ}) = (-1)^r h_r(θ_I)` -/

open FKAlg in
/-- The formula of Corollary 2.2 for every `0 ≤ k ≤ n`. -/
theorem hTheta_eq_sum_HSet_of_le (K : Type*) [Field K] [CharZero K] (n k r : ℕ) (hkn : k ≤ n) :
    hTheta K n k r = ∑ w ∈ HSet n k r, mono K w := by
  rw [hTheta_eq_Pblk K n k hkn r, Pblk_eq_sum_HSet]

open FKAlg in
/-- `h_r(θ_1, …, θ_n) = 0` for `r ≥ 1`. -/
theorem hTheta_self_eq_zero (K : Type*) [Field K] [CharZero K] (n r : ℕ) (hr : 1 ≤ r) :
    hTheta K n n r = 0 := by
  rw [hTheta_eq_sum_HSet_of_le K n n r le_rfl, HSet_eq_empty_of_lt (by omega), Finset.sum_empty]

open scoped IsMulCommutative

open FKAlg in
/-- `e_r(θ_{Iᶜ}) = (-1)^r h_r(θ_I)` for every `I ⊆ [n]`. The proof of Corollary 2.2 in the paper
states it for `I = [k]`; the Lean proof of Lemma 5.9 also uses it. -/
theorem eThetaSet_compl (K : Type*) [Field K] [CharZero K] (n : ℕ) (I : Finset (Fin n)) (r : ℕ) :
    eThetaSet K n Iᶜ r =
      (-1) ^ r * evalTheta K n (fun i : ↥I => ((i : Fin n) : ℕ)) (hsymm (↥I) K r) := by
  -- `HE.esymm_compl` in the commutative ring `thetaSub K n`, with `y_i = θ_i`; its hypothesis
  -- `h_r(θ_1, …, θ_n) = 0` is `hTheta_self_eq_zero`. Then apply `(thetaSub K n).val`.
  let y : Fin n → thetaSub K n := fun i => ⟨thetaN K n (i : ℕ), thetaN_mem K (i : ℕ)⟩
  have hy : ∀ r, 1 ≤ r → aeval y (hsymm (Fin n) K r) = 0 := by
    intro r hr
    apply Subtype.val_injective
    exact hTheta_self_eq_zero K n r hr
  have key := congrArg (thetaSub K n).val (HE.esymm_compl y hy I r)
  rw [map_mul, map_pow, map_neg, map_one] at key
  exact key

end FKNonneg
