import FKNonneg.Rep.Action

/-!
# Lemma 3.1: the values exchanged along a word

For a word `w` (the paper's `m`) and `u ∈ S_n`, `valsAlong u w` lists the pairs `(α_s, β_s)` of
values exchanged by the letters of `w`, starting from `u`. `lem_coupling` and `lem_coupling_step`
are Lemma 3.1.
-/

namespace FKNonneg

/-! ### Lemma 3.1 -/

/-- The exchanged values `(α_s, β_s) = (u^{(s-1)}(i_s), u^{(s-1)}(j_s))` along a word. -/
def valsAlong {n : ℕ} : Equiv.Perm (Fin n) → List (Gen n) → List (Fin n × Fin n)
  | _, [] => []
  | u, a :: w => (u a.1.1, u a.1.2) :: valsAlong (u * a.perm) w

namespace CouplingAux

/-- The word action is defined exactly when every exchanged pair is increasing, and then it is
`u π(w)`. -/
theorem actWord_eq_ite {n : ℕ} (u : Equiv.Perm (Fin n)) (w : List (Gen n)) :
    actWord u w =
      if ∀ p ∈ valsAlong u w, p.1 < p.2 then some (u * wordPerm w) else none := by
  induction w generalizing u with
  | nil => simp [actWord, valsAlong, wordPerm_nil]
  | cons a w ih =>
    simp only [actWord, valsAlong, List.mem_cons, forall_eq_or_imp, ih, wordPerm_cons,
      mul_assoc]
    by_cases h : u a.1.1 < u a.1.2 <;> simp [h]

/-- Relabeling values: the exchanged values of `σ u` are the `σ`-images of those of `u`. -/
theorem valsAlong_mul {n : ℕ} (σ u : Equiv.Perm (Fin n)) (w : List (Gen n)) :
    valsAlong (σ * u) w = (valsAlong u w).map fun p => (σ p.1, σ p.2) := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    simp only [valsAlong, List.map_cons, Equiv.Perm.mul_apply, mul_assoc, ih]

/-- `u π(w) = t_{α_d β_d} ⋯ t_{α_1 β_1} u`, where `d` is the length of `w`. -/
theorem mul_wordPerm {n : ℕ} (u : Equiv.Perm (Fin n)) (w : List (Gen n)) :
    u * wordPerm w = ((valsAlong u w).reverse.map fun p => Equiv.swap p.1 p.2).prod * u := by
  induction w generalizing u with
  | nil => simp [valsAlong, wordPerm_nil]
  | cons a w ih =>
    rw [wordPerm_cons, ← mul_assoc, ih, valsAlong]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc, Gen.perm]
    rw [Equiv.mul_swap_eq_swap_mul]

/-- The exchanged values along `w ++ w'`: those along `w`, then those along `w'` from `u π(w)`. -/
theorem valsAlong_append {n : ℕ} (u : Equiv.Perm (Fin n)) (w w' : List (Gen n)) :
    valsAlong u (w ++ w') = valsAlong u w ++ valsAlong (u * wordPerm w) w' := by
  induction w generalizing u with
  | nil => simp [valsAlong, wordPerm_nil]
  | cons a w ih =>
    simp only [List.cons_append, valsAlong, ih, wordPerm_cons, mul_assoc]

theorem length_valsAlong {n : ℕ} (u : Equiv.Perm (Fin n)) (w : List (Gen n)) :
    (valsAlong u w).length = w.length := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih => simp [valsAlong, ih]

end CouplingAux

/-- Lemma 3.1: if `u · w ≠ 0`, then `α_s < β_s` for every `s`,
`u π(w) = t_{α_d β_d} ⋯ t_{α_1 β_1} u`, and for `σ ∈ S_n`, `(σu) · w` is `σ(u π(w))` if
`σ(α_s) < σ(β_s)` for all `s`, and `0` otherwise. -/
theorem lem_coupling (R : Type*) [CommRing R] {n : ℕ} (u : Equiv.Perm (Fin n))
    (w : List (Gen n)) (h : act (Finsupp.single u 1) (FKAlg.mono R w) ≠ 0) :
    (∀ p ∈ valsAlong u w, p.1 < p.2) ∧
    u * wordPerm w = ((valsAlong u w).reverse.map fun p => Equiv.swap p.1 p.2).prod * u ∧
    ∀ σ : Equiv.Perm (Fin n), act (Finsupp.single (σ * u) 1) (FKAlg.mono R w) =
      if ∀ p ∈ valsAlong u w, σ p.1 < σ p.2 then Finsupp.single (σ * (u * wordPerm w)) 1
      else 0 := by
  refine ⟨?_, CouplingAux.mul_wordPerm u w, fun σ => ?_⟩
  · rw [act_mono_eq, CouplingAux.actWord_eq_ite] at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h
  · rw [act_mono_eq, CouplingAux.actWord_eq_ite, CouplingAux.valsAlong_mul]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mul_assoc]
    split_ifs <;> rfl

/-- Lemma 3.1, step by step. Let `u · w ≠ 0` and `s < d` (0-based: `w[s]` is the paper's letter
`[i_{s+1} j_{s+1}]`). Then `u^{(s)} = u · [i_1 j_1] ⋯ [i_s j_s]` is a permutation `v`, the entry
`s` (0-based) of `valsAlong u w` is `(α_{s+1}, β_{s+1}) = (v(i_{s+1}), v(j_{s+1}))`,
`α_{s+1} < β_{s+1}`, and `u^{(s+1)} = t_{α_{s+1} β_{s+1}} u^{(s)}`. -/
theorem lem_coupling_step (R : Type*) [CommRing R] {n : ℕ} (u : Equiv.Perm (Fin n))
    (w : List (Gen n)) (h : act (Finsupp.single u 1) (FKAlg.mono R w) ≠ 0) (s : ℕ)
    (hs : s < w.length) :
    ∃ v : Equiv.Perm (Fin n),
      act (Finsupp.single u 1) (FKAlg.mono R (w.take s)) = Finsupp.single v 1 ∧
      (valsAlong u w)[s]? = some (v w[s].1.1, v w[s].1.2) ∧ v w[s].1.1 < v w[s].1.2 ∧
      act (Finsupp.single u 1) (FKAlg.mono R (w.take (s + 1))) =
        Finsupp.single (Equiv.swap (v w[s].1.1) (v w[s].1.2) * v) 1 := by
  rw [act_mono_eq] at h
  have hsplit : w = w.take s ++ w[s] :: w.drop (s + 1) := by
    simp
  obtain ⟨x, hx⟩ : ∃ x, actWord u w = some x := by
    cases hw : actWord u w with
    | none => rw [hw] at h; exact absurd rfl h
    | some x => exact ⟨x, rfl⟩
  rw [hsplit, actWord_append] at hx
  obtain ⟨v, hv, hrest⟩ := Option.bind_eq_some_iff.mp hx
  have hlt : v w[s].1.1 < v w[s].1.2 := by
    simp only [actWord] at hrest
    split_ifs at hrest with hc
    · exact hc
  refine ⟨v, ?_, ?_, hlt, ?_⟩
  · rw [act_mono_eq, hv]
    rfl
  · have hvu : v = u * wordPerm (w.take s) := actWord_eq_some hv
    conv_lhs => rw [hsplit, CouplingAux.valsAlong_append]
    rw [List.getElem?_append_right (by simp [CouplingAux.length_valsAlong])]
    simp [CouplingAux.length_valsAlong, valsAlong, ← hvu, Nat.min_eq_left hs.le]
  · have htake : w.take (s + 1) = w.take s ++ [w[s]] := by
      simp [List.take_add_one]
    rw [act_mono_eq, htake, actWord_append, hv]
    simp only [Option.bind_some, actWord, hlt, ↓reduceIte]
    simp only [Option.elim, Gen.perm, Equiv.mul_swap_eq_swap_mul]

end FKNonneg
