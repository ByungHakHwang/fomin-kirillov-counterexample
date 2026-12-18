import FKNonneg.Algebra.Presentation

/-!
# Products of letters with a common first index

For an index `a` and a list `q = [q₁, …, q_f]` of indices, `xRow R a q` is the product
`x_a(q) = [a q₁][a q₂] ⋯ [a q_f]`. This file proves the exchange identity
`[lu][lv] = [lv][vu] + [uv][lu]` and rules for commuting a letter or a product `x_j(p)` past
`x_i(q)`. They are used in the Lean proof of Corollary 2.2 (`FKNonneg.Pieri.Complete`).
-/

namespace FKNonneg

/-! ### The products `x_a(q)` -/

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

/-- `x_a(q) = [a q₁][a q₂] ⋯ [a q_f]`, and `x_a([]) = 1`. -/
noncomputable def xRow (a : Fin n) (q : List (Fin n)) : FKAlg R n := (q.map (br R a)).prod
end FKAlg

/-! ### Basic lemmas on `xRow`, and commutation of two letters -/

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

/-- `[ab]` and `[cd]` commute when `a, b ∉ {c, d}` (also when `a = b` or `c = d`, where one
factor is `0`). -/
theorem commute_br_br (a b c d : Fin n) (ha : a ≠ c ∧ a ≠ d) (hb : b ≠ c ∧ b ≠ d) :
    Commute (br R a b) (br R c d) := by
  by_cases hab : a = b
  · subst hab
    rw [br_self]
    exact Commute.zero_left _
  by_cases hcd : c = d
  · subst hcd
    rw [br_self]
    exact Commute.zero_right _
  exact br_comm R a b c d (by simp [hab, ha.1, ha.2, hb.1, hb.2, hcd])

@[simp] theorem xRow_nil (a : Fin n) : xRow R a [] = 1 := by simp [xRow]

@[simp] theorem xRow_cons (a c : Fin n) (q : List (Fin n)) :
    xRow R a (c :: q) = br R a c * xRow R a q := by simp [xRow]

theorem xRow_singleton (a c : Fin n) : xRow R a [c] = br R a c := by simp

theorem xRow_append (a : Fin n) (p q : List (Fin n)) :
    xRow R a (p ++ q) = xRow R a p * xRow R a q := by simp [xRow]

end FKAlg

/-! ### The exchange identity, and commutation of a letter with `x_i(q)` -/

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

/-- The exchange identity `[lu][lv] = [lv][vu] + [uv][lu]` for distinct `l, u, v`. -/
theorem br_exchange (l u v : Fin n) (h : [l, u, v].Nodup) :
    br R l u * br R l v = br R l v * br R v u + br R u v * br R l u := by
  -- The third relation of (1.1) for `(u, l, v)`: `[ul][lv] + [lv][vu] + [vu][ul] = 0`.
  have h' : [u, l, v].Nodup := (List.Perm.swap u l [v]).nodup_iff.mp h
  have key := br_tri R u l v h'
  rw [br_antisymm R l u, br_antisymm R u v] at key
  rw [br_antisymm R u v]
  simp only [mul_neg, neg_mul, neg_neg] at key ⊢
  rw [← sub_eq_zero, ← neg_eq_zero, ← key]
  abel

/-- `[ab]` commutes with `x_i(q)` if `a, b ∉ {i} ∪ q`. -/
theorem commute_br_xRow (a b i : Fin n) (q : List (Fin n)) (ha : a ∉ i :: q) (hb : b ∉ i :: q) :
    Commute (br R a b) (xRow R i q) := by
  unfold xRow
  apply Commute.list_prod_right
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact commute_br_br R a b i c
    ⟨fun e => ha (e ▸ List.mem_cons_self ..), fun e => ha (List.mem_cons_of_mem _ (e ▸ hc))⟩
    ⟨fun e => hb (e ▸ List.mem_cons_self ..), fun e => hb (List.mem_cons_of_mem _ (e ▸ hc))⟩
end FKAlg

/-! ### Commutation of two products -/

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

/-- `x_j(p)` commutes with `x_i(q)` if `j` and all entries of `p` avoid `{i} ∪ q`. -/
theorem commute_xRow_xRow (j i : Fin n) (p q : List (Fin n)) (hj : j ∉ i :: q)
    (hp : ∀ s ∈ p, s ∉ i :: q) : Commute (xRow R j p) (xRow R i q) := by
  conv_lhs => unfold xRow
  apply Commute.list_prod_left
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact commute_br_xRow R j s i q hj (hp s hs)

end FKAlg

end FKNonneg
