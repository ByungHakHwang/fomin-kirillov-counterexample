import FKNonneg.Appendix.Free
import FKNonneg.Appendix.Acyclic
import FKNonneg.Family.Theorem

/-!
# Lemma A.3

Let `1 ≤ k` and `n ≥ 2k + 1`, and put `a = n - k - 1`. Lemma A.3 states that the connected part of
`s_{(a,k)}(θ_1, …, θ_k)` is a nonnegative integer combination of monomials (`lem_tree`).

By (2.2), `s_{(a,k)}(θ_1, …, θ_k) = h_k h_a - h_{k-1} h_{a+1}`, and a connected word involves every
index, so the connected part of `h_k h_a` (of `h_{k-1} h_{a+1}`) is the connected part of the sum of
`m₁ m₂` over the pairs of the first (second) kind (`connPart_hTheta_mul`). By
`sum_eFree_eq_sum_epsFree`, the connected part of `s_{(a,k)}(θ_1, …, θ_k)` is the sum of
`(1 - ε(m₁, m₂)) m₁ m₂` over the connected pairs of the first kind and of `(e(m₁, m₂) - 1) m₁ m₂`
over the connected pairs of the second kind. Here `ε(m₁, m₂) ≤ 1` (`epsFree_le_one`), and
`e(m₁, m₂) ≥ 1` for a pair of the second kind with `m₁ m₂` connected (`eFree_pos`): then
`Γ(m₁ m₂)` is a tree, arrows have no cycles, and a free index exists (`freeSet_nonempty`).
-/

namespace FKNonneg

open FKAlg
open scoped List Classical

variable {n : ℕ}

/-- In a connected pair of words of `𝓗_{k,n}`, every high index occurs (`n ≥ 2`). -/
theorem highSet_eq_of_isConn {k : ℕ} (hn : 2 ≤ n) {p : WPair n} (h1 : IsHWord k p.1)
    (h2 : IsHWord k p.2) (hconn : IsConn (p.1 ++ p.2)) : highSet p = highAll n k := by
  refine Finset.Subset.antisymm ?_ fun c hc => ?_
  · rw [highSet_eq_union]; exact Finset.union_subset h1.highs_subset h2.highs_subset
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨y, hy⟩ := exists_ne c
    obtain ⟨a, ha, h | h⟩ := (exists_ne_compRel_iff (p.1 ++ p.2) c).mp ⟨y, hy, hconn c y⟩
    · have := (List.mem_append.mp ha).elim (fun h' => (h1.1 a h').1) (fun h' => (h2.1 a h').1)
      have := mem_highAll.mp hc
      rw [h] at *; omega
    · rw [mem_highSet]
      rcases List.mem_append.mp ha with h' | h'
      · exact Or.inl (mem_highs.mpr ⟨a, h', h⟩)
      · exact Or.inr (mem_highs.mpr ⟨a, h', h⟩)

/-- The connected part of `h_r h_s` is the connected part of the sum of `m₁ m₂` over the pairs in
`𝓗_{k,n}(r) × 𝓗_{k,n}(s)` in which every high index occurs. -/
theorem connPart_hTheta_mul (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (r s : ℕ) :
    connPart R (hTheta R n k r * hTheta R n k s) =
      ∑ p ∈ (HSet n k r ×ˢ HSet n k s).filter (fun p => highSet p = highAll n k),
        connPart R (mono R p.1 * mono R p.2) := by
  rw [hTheta_mul_eq_sum R hk hkn, map_sum]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hp' => ?_).symm
  rw [Finset.mem_product, mem_HSet, mem_HSet] at hp
  rw [← mono_append, connPart_mono, ite_eq_right]
  intro hconn
  exact hp' (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mem_HSet _).mpr hp.1,
    (mem_HSet _).mpr hp.2⟩, highSet_eq_of_isConn (by omega) hp.1.2 hp.2.2 hconn⟩)

/-- For a pair of the first kind, `ε(m₁, m₂) ≤ 1`: exactly one high index is missing from `m₂`. -/
theorem epsFree_le_one {k : ℕ} (hkn : k < n) {p : WPair n} (hp : p ∈ kindOne n k) :
    epsFree p ≤ 1 := by
  rw [kindOne, Finset.mem_filter, Finset.mem_product, mem_HSet, mem_HSet] at hp
  obtain ⟨⟨⟨-, h1⟩, hl2, h2⟩, hhs⟩ := hp
  have hsub : (freeSet p).filter (· ∈ highs p.1) ⊆ highAll n k \ (highs p.2).toFinset := by
    intro c hc
    rw [Finset.mem_filter] at hc
    have ho := mem_onceSet.mp (freeSet_subset_onceSet p hc.1)
    rw [Finset.mem_sdiff, List.mem_toFinset]
    refine ⟨h1.highs_subset (List.mem_toFinset.mpr hc.2), ?_⟩
    rcases ho with h | h
    · exact h.2
    · exact absurd hc.2 h.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset h2.highs_subset, card_highAll, ← h2.length_eq_card, hl2] at hcard
  unfold epsFree
  omega

/-- For a pair of the second kind with `m₁ m₂` connected, `e(m₁, m₂) ≥ 1`. -/
theorem eFree_pos {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) {p : WPair n}
    (hp : p ∈ kindTwo n k) (hconn : IsConn (p.1 ++ p.2)) : 1 ≤ eFree p := by
  rw [kindTwo, Finset.mem_filter, Finset.mem_product, mem_HSet, mem_HSet] at hp
  obtain ⟨⟨⟨hl1, h1⟩, hl2, h2⟩, hhs⟩ := hp
  have hA2 : (highs p.2).toFinset = highAll n k :=
    Finset.eq_of_subset_of_card_le h2.highs_subset
      (by rw [card_highAll, ← h2.length_eq_card, hl2])
  have hne : (onceSet p).Nonempty := by
    by_contra hemp
    have hsub : highAll n k ⊆ (highs p.1).toFinset := by
      intro c hc
      by_contra hc1
      exact hemp ⟨c, mem_onceSet'.mpr (Or.inr ⟨hc1, hA2 ▸ hc⟩)⟩
    have := Finset.card_le_card hsub
    rw [card_highAll, ← h1.length_eq_card, hl1] at this
    omega
  have hlen : (p.1 ++ p.2).length + 1 = n := by
    rw [List.length_append, hl1, hl2]; omega
  exact Finset.card_pos.mpr (freeSet_nonempty hconn hlen hne)

/-- **Lemma A.3.** Let `n ≥ 2k + 1` (with `k ≥ 1`) and `a = n - k - 1`. Then the connected part of
`s_{(a,k)}(θ_1, …, θ_k)` is a nonnegative integer linear combination of monomials. -/
theorem lem_tree (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    connPart R (schurTheta R n k (twoRow (n - k - 1) k)) ∈ EplusNat R n := by
  have hkn : k < n := by omega
  set cp : WPair n → FKAlg R n := fun p => connPart R (mono R p.1 * mono R p.2) with hcp
  have hcp_mem : ∀ p, cp p ∈ EplusNat R n := fun p => by
    simp only [hcp, ← mono_append, connPart_mono]
    split_ifs
    · exact mono_mem_EplusNat R _
    · exact zero_mem _
  have key := congrArg (connPart R) (sum_eFree_eq_sum_epsFree R hk hkn)
  simp only [map_sum, map_nsmul] at key
  have hs : connPart R (schurTheta R n k (twoRow (n - k - 1) k)) =
      ∑ p ∈ kindOne n k, cp p - ∑ p ∈ kindTwo n k, cp p := by
    rw [FamilyAux.schurTheta_twoRow R n k (n - k - 1) k (by omega) hk, map_sub,
      hTheta_mul_comm R k (n - k - 1), hTheta_mul_comm R k (n - k - 1 + 1) (k - 1),
      show n - k - 1 + 1 = n - k by omega, connPart_hTheta_mul R hk hkn,
      connPart_hTheta_mul R hk hkn]
    rfl
  have hs' : ∑ p ∈ kindOne n k, cp p - ∑ p ∈ kindTwo n k, cp p =
      ∑ p ∈ kindOne n k, (1 - epsFree p) • cp p + ∑ p ∈ kindTwo n k, (eFree p - 1) • cp p := by
    have e1 : ∀ p ∈ kindOne n k, cp p = (1 - epsFree p) • cp p + epsFree p • cp p := by
      intro p hp
      rw [← add_smul, Nat.sub_add_cancel (epsFree_le_one hkn hp), one_smul]
    have e2 : ∀ p ∈ kindTwo n k, eFree p • cp p = (eFree p - 1) • cp p + cp p := by
      intro p hp
      by_cases hconn : IsConn (p.1 ++ p.2)
      · conv_lhs => rw [← Nat.sub_add_cancel (eFree_pos hk hn hp hconn)]
        rw [add_smul, one_smul]
      · have : cp p = 0 := by
          simp only [hcp, ← mono_append, connPart_mono, ite_eq_right hconn]
        rw [this, smul_zero, smul_zero, add_zero]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← key,
      Finset.sum_congr rfl e2, Finset.sum_add_distrib]
    abel
  rw [hs, hs']
  exact add_mem (sum_mem_EplusNat R _ fun p _ => nsmul_mem_EplusNat R (hcp_mem p) _)
    (sum_mem_EplusNat R _ fun p _ => nsmul_mem_EplusNat R (hcp_mem p) _)

end FKNonneg
