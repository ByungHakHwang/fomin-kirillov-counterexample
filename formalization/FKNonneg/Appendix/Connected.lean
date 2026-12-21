import FKNonneg.Appendix.Tree
import FKNonneg.Appendix.Grassmannian

/-!
# Lemma A.4

Let `a ≥ b ≥ 0` with `b ≤ 3`, and let `1 ≤ k < n`. Lemma A.4 states that the connected part of
`s_{(a,b)}(θ_1, …, θ_k)` is a nonnegative integer combination of monomials (`lem_connected`).

If `b = 0`, then `s_{(a)}(θ_1, …, θ_k) = h_a` is positive by Corollary 2.2. If `a ≥ n - k` or
`k ≤ 2`, then `s_{(a,b)}(θ_1, …, θ_k)` is positive by Remark 5.8. Otherwise a connected word has
degree at least `n - 1` (`length_ge_of_isConn`), so the connected part of the homogeneous element
`s_{(a,b)}(θ_1, …, θ_k)` of degree `a + b` vanishes unless `a + b ≥ n - 1`
(`connPart_eq_zero_of_isHomog`), which leaves `k = b = 3` and `a = n - 4`, covered by Lemma A.3.
-/

namespace FKNonneg

open FKAlg

variable {n : ℕ}

/-- The connected part of a homogeneous element of degree `d` with `d + 1 < n` is zero. -/
theorem connPart_eq_zero_of_isHomog (R : Type*) [CommRing R] {d : ℕ} (hd : d + 1 < n)
    {x : FKAlg R n} (hx : IsHomog R d x) : connPart R x = 0 := by
  classical
  rw [isHomog_iff_mem_homogSpan] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    rw [connPart_mono, ite_eq_right]
    intro h
    have := length_ge_of_isConn h
    rw [Set.mem_ofPred_eq] at hw
    omega
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- **Lemma A.4.** Let `a ≥ b ≥ 0` with `b ≤ 3`, and let `1 ≤ k < n`. Then the connected part of
`s_{(a,b)}(θ_1, …, θ_k)` is a nonnegative integer linear combination of monomials. -/
theorem lem_connected (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {a b : ℕ}
    (hba : b ≤ a) (hb : b ≤ 3) :
    connPart R (schurTheta R n k (twoRow a b)) ∈ EplusNat R n := by
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · rw [SmallAux.schurTheta_twoRow_zero]
    exact connPart_EplusNat R (SmallAux.hTheta_mem_EplusNat R n k a hkn.le)
  by_cases hsmall : n ≤ a + k ∨ k ≤ 2
  · apply connPart_EplusNat
    rcases hsmall with h | h
    · exact schurTheta_twoRow_mem_EplusNat_of_le R a b k n hba hb1 hk hkn h
    · interval_cases k
      · rw [rmk_small_one R a b n hba hb1]; exact zero_mem _
      · exact schurTheta_twoRow_two_mem_EplusNat R a b n hba (by omega)
  push Not at hsmall
  by_cases hdeg : a + b + 1 < n
  · rw [connPart_eq_zero_of_isHomog R hdeg (schurTheta_isHomog R n k (twoRow a b))]
    exact zero_mem _
  · have hk3 : k = 3 := by omega
    have hb3 : b = 3 := by omega
    have ha : a = n - 3 - 1 := by omega
    subst hk3 hb3 ha
    exact lem_tree R (by norm_num) (by omega)

end FKNonneg
