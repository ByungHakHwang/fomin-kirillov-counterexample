import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-!
# Two-variable Littlewood–Richardson positivity

Let `A` be a ring, not necessarily commutative. A family `F : ℕ → ℕ → A` is viewed as the
coefficient family of a formal power series `∑ F(r, s) y₁^r y₂^s` in two commuting variables with
coefficients in `A`, and the convolution `conv F G` is the coefficient family of the product.
The Schur polynomial `s_{(u,v)}(y₁, y₂)`, for `v ≤ u`, has coefficient `1` at `y₁^r y₂^s` when
`r + s = u + v` and `v ≤ min(r, s)`, and `0` otherwise. For a symmetric family `F` the Schur
coefficients `schurCoeff F u v`, `v ≤ u`, are the coefficients of `F` in the basis of Schur
polynomials.

The main result `schurCoeff_conv_mem` says that, for symmetric `F` and `G` and `b ≤ a`, the Schur
coefficient `σ(F ⋆ G)(a, b)` is a sum of products `σF(u, v) σG(u', v')` with `v ≤ b` and `v' ≤ b`.
This is the nonnegativity of the two-variable Littlewood–Richardson coefficients, kept in a form
that does not require `A` to be commutative. More precisely, `schurCoeff_conv_eq` shows that
`σF(u, v) σG(u', v')` occurs with multiplicity `1` when `IsLR a b u v u' v'` holds and with
multiplicity `0` otherwise.

## Proof outline

1. Pieri inversion: a symmetric family satisfies `F(r, s) = ∑_{j ≤ min(r, s)} σF(r + s - j, j)`.
2. Substituting this into the convolution, the coefficient of `σF(u, v) σG(u', v')` in
   `(F ⋆ G)(r, s)` is `lrCount r s u v u' v'`. When `u + v + u' + v' = r + s`, it counts the
   integers `s₁` with `v ≤ s₁ ≤ u` and `s₁ + v' ≤ s ≤ s₁ + u'`, which form an interval.
3. Comparing the lengths of these intervals for `(a, b)` and `(a + 1, b - 1)` gives the
   multiplicities.
-/

namespace FKNonneg.TwoVar

open Finset

variable {A : Type*} [Ring A]

/-- The "Schur coefficient" `σF(u, v) = F(u, v) - F(u + 1, v - 1)` for `v ≥ 1`, and `F(u, 0)` for
`v = 0`. -/
def schurCoeff (F : ℕ → ℕ → A) (u v : ℕ) : A :=
  if v = 0 then F u 0 else F u v - F (u + 1) (v - 1)

/-- Convolution `(F ⋆ G)(r, s) = Σ_{r₁ + r₂ = r, s₁ + s₂ = s} F(r₁, s₁) G(r₂, s₂)`. -/
def conv (F G : ℕ → ℕ → A) (r s : ℕ) : A :=
  ∑ r₁ ∈ Finset.range (r + 1), ∑ s₁ ∈ Finset.range (s + 1), F r₁ s₁ * G (r - r₁) (s - s₁)

/-- The convolution of two symmetric families is symmetric. -/
theorem conv_symm {F G : ℕ → ℕ → A} (hF : ∀ r s, F r s = F s r) (hG : ∀ r s, G r s = G s r)
    (r s : ℕ) : conv F G r s = conv F G s r := by
  unfold conv
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hF y x, hG (r - y) (s - x)]

/-- Telescoping: every family satisfies `F(r, s) = Σ_{j ≤ s} σF(r + s - j, j)`. -/
theorem sum_schurCoeff (F : ℕ → ℕ → A) (r s : ℕ) :
    ∑ j ∈ range (s + 1), schurCoeff F (r + s - j) j = F r s := by
  induction s generalizing r with
  | zero => simp [schurCoeff]
  | succ s ih =>
    have h : ∑ j ∈ range (s + 1), schurCoeff F (r + (s + 1) - j) j = F (r + 1) s := by
      rw [← ih (r + 1)]
      exact Finset.sum_congr rfl fun j _ => by rw [show r + (s + 1) - j = r + 1 + s - j by omega]
    rw [Finset.sum_range_succ, h]
    simp [schurCoeff]

/-- Pieri inversion: a symmetric family satisfies `F(r, s) = Σ_{j ≤ min(r, s)} σF(r + s - j, j)`,
that is, `F = Σ_{v ≤ u} σF(u, v) s_{(u,v)}`. -/
theorem sum_schurCoeff_min {F : ℕ → ℕ → A} (hF : ∀ r s, F r s = F s r) (r s : ℕ) :
    ∑ j ∈ range (min r s + 1), schurCoeff F (r + s - j) j = F r s := by
  rcases le_total s r with h | h
  · rw [min_eq_right h, sum_schurCoeff]
  · rw [min_eq_left h, hF r s, ← sum_schurCoeff F s r, add_comm s r]

/-- Pieri inversion written as a sum over a box of indices `(u, v)` containing all `(u, v)` with
`u + v = r + s`: the term `σF(u, v)` is kept exactly when `(r, s)` lies in the support of
`s_{(u,v)}`. -/
theorem eq_sum_box {F : ℕ → ℕ → A} (hF : ∀ r s, F r s = F s r) {M r s : ℕ} (h : r + s < M) :
    F r s = ∑ p ∈ range M ×ˢ range M,
      if p.1 + p.2 = r + s ∧ p.2 ≤ r ∧ p.2 ≤ s then schurCoeff F p.1 p.2 else 0 := by
  rw [← Finset.sum_filter, ← sum_schurCoeff_min hF r s]
  refine Finset.sum_nbij' (fun j => (r + s - j, j)) Prod.snd ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range, mem_filter, mem_product] at hj ⊢
    omega
  · rintro ⟨u, v⟩ hp
    simp only [mem_range, mem_filter, mem_product] at hp
    simp only [mem_range, Nat.lt_succ_iff, le_min_iff]
    omega
  · intro j _
    rfl
  · rintro ⟨u, v⟩ hp
    simp only [mem_range, mem_filter, mem_product] at hp
    simp only [Prod.mk.injEq, and_true]
    omega
  · intro j _
    rfl

/-- The number of ways to write `(r, s) = (r₁, s₁) + (r₂, s₂)` with `(r₁, s₁)` in the support of
`s_{(u,v)}` and `(r₂, s₂)` in the support of `s_{(u',v')}`. It is the coefficient of
`s_{(u,v)} s_{(u',v')}` at `y₁^r y₂^s`. -/
def lrCount (r s u v u' v' : ℕ) : ℕ :=
  ((range (r + 1) ×ˢ range (s + 1)).filter fun x =>
    (u + v = x.1 + x.2 ∧ v ≤ x.1 ∧ v ≤ x.2) ∧
      (u' + v' = (r - x.1) + (s - x.2) ∧ v' ≤ r - x.1 ∧ v' ≤ s - x.2)).card

/-- Closed form of `lrCount`: when the degrees match, the decompositions are parametrized by
`s₁` in the interval `max(v, s - u') ≤ s₁ ≤ min(u, s - v')`. -/
theorem lrCount_eq (r s u v u' v' : ℕ) :
    lrCount r s u v u' v' =
      if u + v + u' + v' = r + s ∧ v' ≤ s then min u (s - v') + 1 - max v (s - u') else 0 := by
  unfold lrCount
  split_ifs with h
  · rw [← Nat.card_Icc]
    refine Finset.card_nbij' Prod.snd (fun t => (u + v - t, t)) ?_ ?_ ?_ ?_
    · rintro ⟨r₁, s₁⟩ hx
      simp only [mem_coe, mem_filter, mem_product, mem_range] at hx
      simp only [mem_coe, mem_Icc, max_le_iff, le_min_iff]
      omega
    · intro t ht
      simp only [mem_coe, mem_Icc, max_le_iff, le_min_iff] at ht
      simp only [mem_coe, mem_filter, mem_product, mem_range]
      omega
    · rintro ⟨r₁, s₁⟩ hx
      simp only [mem_coe, mem_filter, mem_product, mem_range] at hx
      simp only [Prod.mk.injEq, and_true]
      omega
    · intro t _
      rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨r₁, s₁⟩ hx
    simp only [mem_product, mem_range] at hx
    omega

/-- The two-variable Littlewood–Richardson condition: `s_{(a,b)}` occurs in
`s_{(u,v)} s_{(u',v')}` (with multiplicity one) exactly when this holds. With `p = u - v`,
`q = u' - v'` and `t = b - v - v'`, it says `0 ≤ t ≤ min(p, q)` together with
`u + v + u' + v' = a + b`. -/
def IsLR (a b u v u' v' : ℕ) : Prop :=
  u + v + u' + v' = a + b ∧ v ≤ u ∧ v + v' ≤ b ∧ b ≤ v + u' ∧ b ≤ u + v'

instance instDecidableIsLR (a b u v u' v' : ℕ) : Decidable (IsLR a b u v u' v') := by
  unfold IsLR; infer_instance

/-- For `b = 0`, the count is the Littlewood–Richardson multiplicity. -/
theorem lrCount_zero (a u v u' v' : ℕ) :
    lrCount a 0 u v u' v' = if IsLR a 0 u v u' v' then 1 else 0 := by
  rw [lrCount_eq]
  unfold IsLR
  split_ifs <;> omega

/-- For `1 ≤ b ≤ a`, the counts at `(a, b)` and `(a + 1, b - 1)` differ by the
Littlewood–Richardson multiplicity. -/
theorem lrCount_succ {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) (u v u' v' : ℕ) :
    lrCount a b u v u' v' =
      lrCount (a + 1) (b - 1) u v u' v' + if IsLR a b u v u' v' then 1 else 0 := by
  rw [lrCount_eq, lrCount_eq]
  unfold IsLR
  split_ifs <;> omega

/-- Expansion of the convolution of symmetric families in products of Schur coefficients. -/
theorem conv_eq_sum_lrCount {F G : ℕ → ℕ → A} (hF : ∀ r s, F r s = F s r)
    (hG : ∀ r s, G r s = G s r) {M r s : ℕ} (h : r + s < M) :
    conv F G r s = ∑ p ∈ range M ×ˢ range M, ∑ q ∈ range M ×ˢ range M,
      lrCount r s p.1 p.2 q.1 q.2 • (schurCoeff F p.1 p.2 * schurCoeff G q.1 q.2) := by
  unfold conv
  rw [← Finset.sum_product' (f := fun r₁ s₁ => F r₁ s₁ * G (r - r₁) (s - s₁))]
  calc _ = ∑ x ∈ range (r + 1) ×ˢ range (s + 1), ∑ p ∈ range M ×ˢ range M,
        ∑ q ∈ range M ×ˢ range M,
          (if p.1 + p.2 = x.1 + x.2 ∧ p.2 ≤ x.1 ∧ p.2 ≤ x.2 then schurCoeff F p.1 p.2 else 0) *
          (if q.1 + q.2 = (r - x.1) + (s - x.2) ∧ q.2 ≤ r - x.1 ∧ q.2 ≤ s - x.2
            then schurCoeff G q.1 q.2 else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [mem_product, mem_range] at hx
        rw [eq_sum_box hF (M := M) (r := x.1) (s := x.2) (by omega),
          eq_sum_box hG (M := M) (r := r - x.1) (s := s - x.2) (by omega), Finset.sum_mul_sum]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [ite_zero_mul_ite_zero]
        rw [← Finset.sum_filter, Finset.sum_const]
        rfl

/-- The two-variable Littlewood–Richardson rule: for symmetric `F`, `G` and `b ≤ a`,
`σ(F ⋆ G)(a, b)` is the sum of the products `σF(u, v) σG(u', v')` over all `(u, v, u', v')`
satisfying `IsLR a b u v u' v'`. -/
theorem schurCoeff_conv_eq {F G : ℕ → ℕ → A} (hF : ∀ r s, F r s = F s r)
    (hG : ∀ r s, G r s = G s r) {a b : ℕ} (hba : b ≤ a) :
    schurCoeff (conv F G) a b =
      ∑ p ∈ range (a + b + 1) ×ˢ range (a + b + 1), ∑ q ∈ range (a + b + 1) ×ˢ range (a + b + 1),
        if IsLR a b p.1 p.2 q.1 q.2 then schurCoeff F p.1 p.2 * schurCoeff G q.1 q.2 else 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hσ : schurCoeff (conv F G) a 0 = conv F G a 0 := by
      simp only [schurCoeff, ↓reduceIte]
    rw [hσ, conv_eq_sum_lrCount hF hG (M := a + 0 + 1) (by omega)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [lrCount_zero]
    split_ifs <;> simp
  · have hσ : schurCoeff (conv F G) a b = conv F G a b - conv F G (a + 1) (b - 1) := by
      simp only [schurCoeff, hb.ne', ↓reduceIte]
    rw [hσ, conv_eq_sum_lrCount hF hG (M := a + b + 1) (by omega),
      conv_eq_sum_lrCount hF hG (M := a + b + 1) (r := a + 1) (s := b - 1) (by omega),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lrCount_succ hb hba, add_nsmul, add_sub_cancel_left]
    split_ifs <;> simp

/-- Positivity of two-variable Littlewood–Richardson coefficients: for symmetric `F`, `G` and
`b ≤ a`, the Schur coefficient `σ(F ⋆ G)(a, b)` is a sum of products `σF(u, v) σG(u', v')` with
`v ≤ u`, `v' ≤ u'`, `v ≤ b` and `v' ≤ b`. -/
theorem schurCoeff_conv_mem {F G : ℕ → ℕ → A} (hF : ∀ r s, F r s = F s r)
    (hG : ∀ r s, G r s = G s r) {a b : ℕ} (hba : b ≤ a) :
    schurCoeff (conv F G) a b ∈ AddSubmonoid.closure
      {x : A | ∃ u v u' v' : ℕ, v ≤ u ∧ v' ≤ u' ∧ v ≤ b ∧ v' ≤ b ∧
        x = schurCoeff F u v * schurCoeff G u' v'} := by
  rw [schurCoeff_conv_eq hF hG hba]
  refine sum_mem fun p _ => sum_mem fun q _ => ?_
  split_ifs with h
  · obtain ⟨-, h₁, h₂, h₃, -⟩ := h
    exact AddSubmonoid.subset_closure ⟨p.1, p.2, q.1, q.2, h₁, by omega, by omega, by omega, rfl⟩
  · exact zero_mem _

/-- Convenience form: positivity is inherited. If the Schur coefficients `σF(u, v)` and
`σG(u, v)` with `v ≤ c` lie in an additive submonoid `P` closed under multiplication, then so do
the Schur coefficients `σ(F ⋆ G)(a, b)` with `b ≤ c`. -/
theorem schurCoeff_conv_mem_of {P : AddSubmonoid A} (hP : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P)
    {F G : ℕ → ℕ → A} (hF : ∀ r s, F r s = F s r) (hG : ∀ r s, G r s = G s r) (c : ℕ)
    (hFc : ∀ u v, v ≤ u → v ≤ c → schurCoeff F u v ∈ P)
    (hGc : ∀ u v, v ≤ u → v ≤ c → schurCoeff G u v ∈ P)
    {a b : ℕ} (hba : b ≤ a) (hbc : b ≤ c) : schurCoeff (conv F G) a b ∈ P := by
  refine AddSubmonoid.closure_le.mpr ?_ (schurCoeff_conv_mem hF hG hba)
  rintro x ⟨u, v, u', v', hvu, hvu', hvb, hvb', rfl⟩
  exact hP _ (hFc u v hvu (hvb.trans hbc)) _ (hGc u' v' hvu' (hvb'.trans hbc))

end FKNonneg.TwoVar
