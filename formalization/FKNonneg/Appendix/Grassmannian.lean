import FKNonneg.Algebra.ConeNat
import FKNonneg.Family.Counterexamples
import FKNonneg.Family.Symmetry
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns

/-!
# Corollary A.5: Grassmannian permutations in `S_n` with `n ≤ 7`

As in Appendix A, an element of `E_n` is *positive* if it is a nonnegative integer combination of
monomials, that is, if it lies in `EplusNat R n`. Corollary A.5 states that `𝔖_w(θ)` is positive
for every Grassmannian permutation `w ∈ S_n` with `n ≤ 7`. This file deduces it from Theorem A.1
(`FKNonneg/Appendix/Three.lean`), which is taken as the hypothesis `H` of
`schubertTheta_mem_EplusNat_of_le_seven`:
`s_{(a,b)}(θ_1, …, θ_k)` is positive for `a ≥ b ≥ 1`, `b ≤ 3` and `1 ≤ k < n`.

The ingredients, stated over any commutative ring `R`, are the positivity of the following
elements:

* `eThetaSet_mem_EplusNat`: `e_r(θ_1, …, θ_k)`, by Theorem 2.1;
* `schurTheta_twoRow_mem_EplusNat_of_le`: Remark 5.8 for `n ≤ a + k`, by (2.2) and
  Corollary 2.2;
* `schurTheta_twoRow_two_mem_EplusNat`: Remark 5.8 for `k = 2`, from
  `s_{(a,b)}(θ_1, θ_2) = e_2(θ_1, θ_2)^b h_{a-b}(θ_1, θ_2)`.

## Proof of Corollary A.5

Let `k` be the descent of `w` and `λ` its shape, so that `𝔖_w(θ) = s_λ(θ_1, …, θ_k)`
(Macdonald's formula). If `w` has no descent, then `λ = ∅` and `𝔖_w(θ) = 1`. Otherwise
`1 ≤ k < n`. Since `n ≤ 7`, one of `k` and `n - k` is at most `3`. If `k > 3`, Lemma 5.9 gives
`ω(s_λ(θ_1, …, θ_k)) = s_{λ'}(θ_1, …, θ_{n-k})`, and `ω` is an involution that preserves
nonnegative integer combinations of monomials, so it suffices to treat `n - k` and `λ'`. Thus
let `1 ≤ k ≤ 3`.

If `λ` has more than `k` parts, then `s_λ(θ_1, …, θ_k) = 0`. Otherwise put `c = λ_3`,
`a = λ_1 - c` and `b = λ_2 - c` (with `λ_3 = 0` for `k ≤ 2`). Prepending `c` full columns of height
`k` multiplies a Schur polynomial in `k` variables by `(x_1 ⋯ x_k)^c = e_k^c`, so
`s_λ(θ_1, …, θ_k) = e_k(θ_1, …, θ_k)^c s_{(a,b)}(θ_1, …, θ_k)`, and `e_k(θ_1, …, θ_k)` is
positive by Theorem 2.1. For the factor `s_{(a,b)}(θ_1, …, θ_k)`:

* if `b = 0`, it is `h_a(θ_1, …, θ_k)`, which is positive by Corollary 2.2;
* if `k = 1` and `b ≥ 1`, it is `0`, and if `k = 2`, it is positive by Remark 5.8;
* if `k = 3` and `1 ≤ b ≤ 3`, it is positive by Theorem A.1;
* if `k = 3` and `b ≥ 4`, then `a ≥ 4`, so `n ≤ 7 ≤ a + k`, and it is positive by Remark 5.8.

The paper also uses that `λ` fits in the `k × (n - k)` rectangle, which gives `a = b = 4 = n - 3`
in the last case. The argument above does not need this bound: the last case only uses `a ≥ 4`.
-/

open MvPolynomial

namespace FKNonneg

open FKAlg

/-! ### Theorem 2.1, Corollary 2.2 and Remark 5.8 with nonnegative integer coefficients -/

/-- Theorem 2.1 for `I = {1, …, k}`: `e_r(θ_1, …, θ_k)` is a nonnegative integer combination of
monomials, since every term `[i₁j₁] ⋯ [i_rj_r]` of Theorem 2.1 has `i_t ≤ k < j_t`. No bound on
`k` is needed: for `k ≥ n`, the set `I` is `[n]` and the same argument applies. -/
theorem eThetaSet_mem_EplusNat (R : Type*) [CommRing R] (n k r : ℕ) :
    eThetaSet R n (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) r ∈ EplusNat R n := by
  rw [pieri R n _ r]
  refine sum_mem_EplusNat R _ fun a _ => sum_mem_EplusNat R _ fun b _ => ?_
  split_ifs with h
  · obtain ⟨-, ha, -, hb⟩ := h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
    have hab : ∀ t, a t < b t := fun t => by
      rw [Fin.lt_def]
      exact lt_of_lt_of_le (ha t) (hb t)
    have : (List.ofFn fun t => br R (a t) (b t)).prod =
        mono R (List.ofFn fun t => (⟨(a t, b t), hab t⟩ : Gen n)) := by
      rw [mono, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun t => ?_))
      simp [gen_eq_br]
    rw [this]
    exact mono_mem_EplusNat R _
  · exact zero_mem _

namespace SmallAux

/-- Corollary 2.2: `h_r(θ_1, …, θ_k)` is a nonnegative integer combination of monomials, for
`k ≤ n`. -/
theorem hTheta_mem_EplusNat (R : Type*) [CommRing R] (n k r : ℕ) (hkn : k ≤ n) :
    hTheta R n k r ∈ EplusNat R n := by
  rw [hTheta_eq_sum_HSet_of_le R n k r hkn]
  exact sum_mem_EplusNat R _ fun w _ => mono_mem_EplusNat R w

end SmallAux

open SmallAux

/-- Remark 5.8 with nonnegative integer coefficients: if `a ≥ b ≥ 1`, `1 ≤ k < n` and
`n ≤ a + k`, then `h_{a+1}(θ_1, …, θ_k) = 0` by Corollary 2.2, so by (2.2)
`s_{(a,b)}(θ_1, …, θ_k) = h_a(θ_1, …, θ_k) h_b(θ_1, …, θ_k)`, a nonnegative integer combination of
monomials. -/
theorem schurTheta_twoRow_mem_EplusNat_of_le (R : Type*) [CommRing R] (a b k n : ℕ) (hba : b ≤ a)
    (hb : 1 ≤ b) (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ a + k) :
    schurTheta R n k (twoRow a b) ∈ EplusNat R n := by
  rw [FamilyAux.schurTheta_twoRow R n k a b hba hb,
    hTheta_eq_zero R n k (a + 1) hk hkn (by omega), zero_mul, sub_zero]
  exact EplusNat_mul R (hTheta_mem_EplusNat R n k a hkn.le) (hTheta_mem_EplusNat R n k b hkn.le)

/-- Remark 5.8 for `k = 2`, with nonnegative integer coefficients:
`s_{(a,b)}(θ_1, θ_2) = e_2(θ_1, θ_2)^b h_{a-b}(θ_1, θ_2)`, a product of elements that are
nonnegative integer combinations of monomials by Theorem 2.1 and Corollary 2.2. -/
theorem schurTheta_twoRow_two_mem_EplusNat (R : Type*) [CommRing R] (a b n : ℕ) (hba : b ≤ a)
    (hn : 2 ≤ n) : schurTheta R n 2 (twoRow a b) ∈ EplusNat R n := by
  unfold schurTheta
  rw [schurPoly_twoRow_fin_two R a b hba, map_mul, map_pow,
    FamilyAux.evalTheta_esymm R n 2 2 hn]
  exact EplusNat_mul R (EplusNat_pow R (eThetaSet_mem_EplusNat R n 2 2) b)
    (hTheta_mem_EplusNat R n 2 (a - b) hn)

/-! ### Auxiliary lemmas: Schur polynomials in at most three variables -/

namespace SmallAux

/-- `e_k(x_1, …, x_k) = x_1 ⋯ x_k`. -/
theorem esymm_fin_self (R : Type*) [CommRing R] (k : ℕ) :
    esymm (Fin k) R k = ∏ i, (X i : MvPolynomial (Fin k) R) := by
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin k))
  rw [Finset.card_fin] at h
  rw [esymm, h, Finset.sum_singleton]

/-- `s_{(a)}(θ_1, …, θ_k) = h_a(θ_1, …, θ_k)`. -/
theorem schurTheta_twoRow_zero (R : Type*) [CommRing R] (n k a : ℕ) :
    schurTheta R n k (twoRow a 0) = hTheta R n k a := by
  unfold schurTheta hTheta
  rw [SchurAux.schurPoly_twoRow_hsymmInt (Fin k) R (Nat.zero_le a),
    TauCeti.hsymmInt_of_neg (by omega)]
  simp

/-- `s_λ(θ_1, …, θ_k) = 0` if `λ` has more than `k` parts. -/
theorem schurTheta_eq_zero_of_lt_colLen (R : Type*) [CommRing R] (n k : ℕ) {m : ℕ}
    (μ : m.Partition) (h : k < (YoungDiagram.ofPartition μ).colLen 0) :
    schurTheta R n k μ = 0 := by
  unfold schurTheta
  rw [Grass.schurPoly_fin_eq, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen h, map_zero]

/-- `s_∅(θ_1, …, θ_k) = 1`. -/
theorem schurTheta_of_eq_zero (R : Type*) [CommRing R] (n k : ℕ) {m : ℕ} (μ : m.Partition)
    (hm : m = 0) : schurTheta R n k μ = 1 := by
  subst hm
  unfold schurTheta
  rw [TauCeti.schurPoly_partition_zero, map_one]

/-- The third row of `(a, b)` is empty. -/
theorem rowLen_twoRow_two {a b : ℕ} (hba : b ≤ a) :
    (YoungDiagram.ofPartition (twoRow a b)).rowLen 2 = 0 :=
  SchurAux.rowLen_eq_of_mem_iff _ _ _ fun j => by rw [SchurAux.mem_twoRow hba]; omega

/-- Prepending `c` full columns of height `k ≤ 3` to `(a, b)`: if `λ` has at most `k` parts and
`λ = (a + c, b + c, c)`, then `s_λ(x_1, …, x_k) = e_k(x_1, …, x_k)^c s_{(a,b)}(x_1, …, x_k)`. -/
theorem schurPoly_eq_esymm_pow_mul_twoRow (R : Type*) [CommRing R] {k m : ℕ} (hk : k ≤ 3)
    (μ : m.Partition) (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ k) {a b c : ℕ}
    (hba : b ≤ a) (ha : (YoungDiagram.ofPartition μ).rowLen 0 = a + c)
    (hb : (YoungDiagram.ofPartition μ).rowLen 1 = b + c)
    (hc : (YoungDiagram.ofPartition μ).rowLen 2 = c) :
    TauCeti.schurPoly (Fin k) R μ =
      esymm (Fin k) R k ^ c * TauCeti.schurPoly (Fin k) R (twoRow a b) := by
  -- The rows of `λ` past the first `k` are empty.
  have hzero : ∀ j, k ≤ j → (YoungDiagram.ofPartition μ).rowLen j = 0 := by
    intro j hj
    by_contra h
    have hmem : (j, 0) ∈ YoungDiagram.ofPartition μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
    have := YoungDiagram.mem_iff_lt_colLen.mp hmem
    omega
  rw [Grass.schurPoly_fin_eq, Grass.schurPoly_fin_eq, esymm_fin_self]
  refine TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R ?_ hμ fun j hj => ?_
  · -- `(a, b)` has at most `k` parts.
    by_contra h
    have hmem := YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_not_ge h)
    rw [SchurAux.mem_twoRow hba] at hmem
    have h0 := hzero k le_rfl
    rcases hmem with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  · have hj3 : j < 3 := by omega
    interval_cases j
    · rw [SchurAux.rowLen_twoRow_zero hba, ha]
    · rw [SchurAux.rowLen_twoRow_one hba, hb]
    · rw [rowLen_twoRow_two hba, hc, zero_add]

/-- For `k ≤ min(3, n)`, if `λ` has at most `k` parts and `λ = (a + c, b + c, c)`, then
`s_λ(θ_1, …, θ_k) = e_k(θ_1, …, θ_k)^c s_{(a,b)}(θ_1, …, θ_k)`. -/
theorem schurTheta_eq_eThetaSet_pow_mul_twoRow (R : Type*) [CommRing R] {n k m : ℕ}
    (hk : k ≤ 3) (hkn : k ≤ n) (μ : m.Partition)
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ k) {a b c : ℕ} (hba : b ≤ a)
    (ha : (YoungDiagram.ofPartition μ).rowLen 0 = a + c)
    (hb : (YoungDiagram.ofPartition μ).rowLen 1 = b + c)
    (hc : (YoungDiagram.ofPartition μ).rowLen 2 = c) :
    schurTheta R n k μ =
      eThetaSet R n (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) k ^ c *
        schurTheta R n k (twoRow a b) := by
  unfold schurTheta
  rw [schurPoly_eq_esymm_pow_mul_twoRow R hk μ hμ hba ha hb hc, map_mul, map_pow,
    FamilyAux.evalTheta_esymm R n k k hkn]

/-- Corollary A.5 for `s_{(a,b)}(θ_1, …, θ_k)` with `a ≥ b`, `1 ≤ k ≤ 3`, `k < n` and `n ≤ 7`,
from Theorem A.1 (the hypothesis `H`). -/
theorem schurTheta_twoRow_mem_EplusNat_of_le_three (R : Type*) [CommRing R]
    (H : ∀ a b k n : ℕ, b ≤ a → 1 ≤ b → b ≤ 3 → 1 ≤ k → k < n →
      schurTheta R n k (twoRow a b) ∈ EplusNat R n)
    {a b k n : ℕ} (hba : b ≤ a) (hn : n ≤ 7) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hkn : k < n) :
    schurTheta R n k (twoRow a b) ∈ EplusNat R n := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [schurTheta_twoRow_zero]
    exact hTheta_mem_EplusNat R n k a hkn.le
  · interval_cases k
    · rw [rmk_small_one R a b n hba hb]
      exact zero_mem _
    · exact schurTheta_twoRow_two_mem_EplusNat R a b n hba hkn.le
    · rcases le_or_gt b 3 with hb3 | hb4
      · exact H a b 3 n hba hb hb3 (by norm_num) hkn
      · exact schurTheta_twoRow_mem_EplusNat_of_le R a b 3 n hba hb (by norm_num) hkn (by omega)

/-- Corollary A.5 for `s_λ(θ_1, …, θ_k)` with `1 ≤ k ≤ 3`, `k < n` and `n ≤ 7`, from Theorem A.1
(the hypothesis `H`). -/
theorem schurTheta_mem_EplusNat_of_le_three (R : Type*) [CommRing R]
    (H : ∀ a b k n : ℕ, b ≤ a → 1 ≤ b → b ≤ 3 → 1 ≤ k → k < n →
      schurTheta R n k (twoRow a b) ∈ EplusNat R n)
    {n k m : ℕ} (hn : n ≤ 7) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hkn : k < n) (μ : m.Partition) :
    schurTheta R n k μ ∈ EplusNat R n := by
  rcases lt_or_ge k ((YoungDiagram.ofPartition μ).colLen 0) with hcol | hcol
  · rw [schurTheta_eq_zero_of_lt_colLen R n k μ hcol]
    exact zero_mem _
  · -- Write `λ = (a + c, b + c, c)` with `a ≥ b`.
    have h01 := (YoungDiagram.ofPartition μ).rowLen_anti 0 1 (by norm_num)
    have h12 := (YoungDiagram.ofPartition μ).rowLen_anti 1 2 (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, (YoungDiagram.ofPartition μ).rowLen 2 = c := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, (YoungDiagram.ofPartition μ).rowLen 0 = a + c :=
      ⟨(YoungDiagram.ofPartition μ).rowLen 0 - c, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, (YoungDiagram.ofPartition μ).rowLen 1 = b + c :=
      ⟨(YoungDiagram.ofPartition μ).rowLen 1 - c, by omega⟩
    have hba : b ≤ a := by omega
    rw [schurTheta_eq_eThetaSet_pow_mul_twoRow R hk3 hkn.le μ hcol hba ha hb hc]
    exact EplusNat_mul R (EplusNat_pow R (eThetaSet_mem_EplusNat R n k k) c)
      (schurTheta_twoRow_mem_EplusNat_of_le_three R H hba hn hk1 hk3 hkn)

end SmallAux

/-! ### Corollary A.5 -/

/-- Corollary A.5 from Theorem A.1: if `n ≤ 7` and `w ∈ S_n` is Grassmannian, then `𝔖_w(θ)` is a
nonnegative integer combination of monomials. Theorem A.1 is the hypothesis `H`:
`s_{(a,b)}(θ_1, …, θ_k)` is a nonnegative integer combination of monomials for `a ≥ b ≥ 1`,
`b ≤ 3` and `1 ≤ k < n`. -/
theorem schubertTheta_mem_EplusNat_of_le_seven (R : Type*) [CommRing R]
    (H : ∀ a b k n : ℕ, b ≤ a → 1 ≤ b → b ≤ 3 → 1 ≤ k → k < n →
      schurTheta R n k (twoRow a b) ∈ EplusNat R n)
    {n : ℕ} (hn : n ≤ 7) (w : Equiv.Perm (Fin n)) (k : ℕ) (hw : IsGrassmannian w k) :
    schubertTheta R w ∈ EplusNat R n := by
  by_cases hk : 1 ≤ k ∧ k < n
  · obtain ⟨hk1, hkn⟩ := hk
    rw [CexAux.schubertTheta_eq_schurTheta_shape R hw hkn.le]
    rcases le_or_gt k 3 with hk3 | hk3
    · exact schurTheta_mem_EplusNat_of_le_three R H hn hk1 hk3 hkn (shape w)
    · -- Lemma 5.9: `ω(s_λ(θ_1, …, θ_k)) = s_{λ'}(θ_1, …, θ_{n-k})`, with `n - k ≤ 3`.
      have h := omegaAut_EplusNat R (schurTheta_mem_EplusNat_of_le_three R H (k := n - k) hn
        (by omega) (by omega) (by omega) (shape w).conjugate)
      rwa [← lem_symmetry R (shape w) n k hk1 hkn, omegaAut_omegaAut] at h
  · -- `w` has no descent, so its shape is empty and `𝔖_w(θ) = 1`.
    have hw0 : IsGrassmannian w 0 := by
      intro i j hij
      rw [hw i j hij]
      have := j.2
      omega
    rw [CexAux.schubertTheta_eq_schurTheta_shape R hw0 (Nat.zero_le n),
      schurTheta_of_eq_zero R n 0 (shape w)
        (Finset.sum_eq_zero fun i _ => Grass.code_eq_zero_of_le hw0 (Nat.zero_le _))]
    exact one_mem_EplusNat R

end FKNonneg
