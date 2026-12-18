import FKNonneg.Rep.MoveWord
import FKNonneg.Basic.Cycles

/-!
# The chain form and the cycle form of Lemma 2.4

`MoveCycAux.moveCond_iff_cyc` shows that the chain conditions `MoveCondChain` are equivalent to
conditions (i) and (ii) of Lemma 2.4 (`MoveCond`), and `MoveCycAux.chainWord_eq_cycleWord` that the
chain word is the monomial of Lemma 2.4. The file also proves the facts in the paragraph after
Lemma 2.4 (`exists_low_of_cond_i`, `cycle_of_low`).

Put `w = v⁻¹u`. The chain that starts at the value `u(x)` lists `w(x), w²(x), …` as long as these
are high indices `c` with `v(c) ≠ u(c)`. Under (i), `u` increases strictly along a chain, so a
chain has fewer than `n` entries. The chain of a low index `i` ends at the value `v(i)` if and only
if `w` maps its last entry back to `i`, and then the cycle of `w` through `i` is `i` followed by its
chain.
-/

namespace FKNonneg

namespace MoveCycAux

open MoveWordAux

variable {n : ℕ}

section Chain

variable (k : ℕ) (u v : Equiv.Perm (Fin n))

theorem cyc_apply (x : Fin n) : (v⁻¹ * u) x = v.symm (u x) := rfl

/-! ### The chain from `u x` lists `w x, w² x, …` -/

theorem chainCols_eq_map : ∀ (f : ℕ) (x : Fin n),
    chainCols k u v f (u x) =
      (List.range (chainCols k u v f (u x)).length).map fun t => ((v⁻¹ * u) ^ (t + 1)) x
  | 0, x => by simp [chainCols]
  | f + 1, x => by
    rw [chainCols]
    split_ifs with h
    · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      conv_lhs => rw [chainCols_eq_map f]
      congr 1
    · simp

theorem getElem_chainCols (f : ℕ) (x : Fin n) (t : ℕ)
    (ht : t < (chainCols k u v f (u x)).length) :
    (chainCols k u v f (u x))[t] = ((v⁻¹ * u) ^ (t + 1)) x := by
  rw [List.getElem_of_eq (chainCols_eq_map k u v f x)]
  simp

theorem sameCycle_of_mem {f : ℕ} {x c : Fin n} (hc : c ∈ chainCols k u v f (u x)) :
    (v⁻¹ * u).SameCycle x c := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [getElem_chainCols]
  exact Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)

theorem getLastD_chainCols (f : ℕ) (x : Fin n) :
    (chainCols k u v f (u x)).getLastD x = ((v⁻¹ * u) ^ (chainCols k u v f (u x)).length) x := by
  rcases Nat.eq_zero_or_pos (chainCols k u v f (u x)).length with h | h
  · rw [List.length_eq_zero_iff.mp h]; simp
  · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      Option.getD_some, getElem_chainCols, Nat.sub_add_cancel h]

/-- A chain that stops before its fuel runs out stops because the next point is not in `D`. -/
theorem chainCols_stop : ∀ (f : ℕ) (x : Fin n), (chainCols k u v f (u x)).length < f →
    ((v⁻¹ * u) ^ ((chainCols k u v f (u x)).length + 1)) x ∉ moveD k u v
  | 0, x, h => absurd h (Nat.not_lt_zero _)
  | f + 1, x, h => by
    rw [chainCols] at h ⊢
    split_ifs at h ⊢ with hx
    · rw [List.length_cons] at h ⊢
      have := chainCols_stop f (v.symm (u x)) (by omega)
      rwa [pow_succ, Equiv.Perm.mul_apply]
    · simpa using hx

/-- Under (i), `u` strictly increases along a chain, so a chain has fewer than `n` points. -/
theorem chainCols_length_lt (hA : ∀ c ∈ moveD k u v, v c < u c) (x : Fin n) :
    (chainCols k u v n (u x)).length < n := by
  have hinc : IncV u (u x) (chainCols k u v n (u x)) :=
    (linked_chainCols k u v n (u x)).incV fun c hc => hA c (chainCols_mem_moveD k u v n _ c hc)
  have hnd : (x :: chainCols k u v n (u x)).Nodup :=
    List.nodup_cons.mpr ⟨fun hx => lt_irrefl _ (hinc.lt_of_mem x hx), hinc.nodup⟩
  have := hnd.length_le_card
  simp only [List.length_cons, Fintype.card_fin] at this
  omega

/-- Condition (ii) of the chain form for a low index `i`: the chain of `i` ends at `v i` iff
`v⁻¹ u` maps the last point of the chain back to `i`. -/
theorem chainEnd_eq_iff (f : ℕ) (i : Fin n) :
    chainEnd k u v f (u i) = v i ↔
      ((v⁻¹ * u) ^ ((chainCols k u v f (u i)).length + 1)) i = i := by
  rw [chainEnd_eq, getLastD_map, getLastD_chainCols, pow_succ', Equiv.Perm.mul_apply, cyc_apply,
    Equiv.symm_apply_eq]

theorem pow_mod_apply {w : Equiv.Perm (Fin n)} {x : Fin n} {p : ℕ} (hp : (w ^ p) x = x) (j : ℕ) :
    (w ^ j) x = (w ^ (j % p)) x := by
  conv_lhs => rw [← Nat.mod_add_div j p, pow_add, pow_mul, Equiv.Perm.mul_apply,
    Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hp]

/-- If `v⁻¹ u` maps the end of the chain of `x` back to `x`, the cycle of `x` is `x` followed by
its chain. -/
theorem sameCycle_chain {x y : Fin n}
    (hper : ((v⁻¹ * u) ^ ((chainCols k u v n (u x)).length + 1)) x = x)
    (hy : (v⁻¹ * u).SameCycle x y) : y = x ∨ y ∈ chainCols k u v n (u x) := by
  obtain ⟨j, rfl⟩ := hy.exists_nat_pow_eq
  rw [pow_mod_apply hper j]
  have ht : j % ((chainCols k u v n (u x)).length + 1) <
      (chainCols k u v n (u x)).length + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  obtain ⟨t, ht'⟩ | h0 : (∃ t, j % ((chainCols k u v n (u x)).length + 1) = t + 1) ∨
      j % ((chainCols k u v n (u x)).length + 1) = 0 := by
    rcases Nat.eq_zero_or_pos (j % ((chainCols k u v n (u x)).length + 1)) with h | h
    · exact Or.inr h
    · exact Or.inl ⟨_, (Nat.sub_add_cancel h).symm⟩
  · right
    rw [ht', ← getElem_chainCols k u v n x t (by omega)]
    exact List.getElem_mem _
  · left
    rw [h0, pow_zero]
    rfl

/-- Under (i), the point after the chain of a low index is again a low index. -/
theorem next_lt (hA : ∀ c ∈ moveD k u v, v c < u c) {i : Fin n} (hi : (i : ℕ) < k) :
    ((((v⁻¹ * u) ^ ((chainCols k u v n (u i)).length + 1)) i : Fin n) : ℕ) < k := by
  have hstop := chainCols_stop k u v n i (chainCols_length_lt k u v hA i)
  by_contra hk
  push Not at hk
  -- the next point is high and not in `D`, so `v⁻¹ u` fixes it ...
  have hfix : (v⁻¹ * u) (((v⁻¹ * u) ^ ((chainCols k u v n (u i)).length + 1)) i) =
      ((v⁻¹ * u) ^ ((chainCols k u v n (u i)).length + 1)) i := by
    simp only [moveD, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hstop
    rw [cyc_apply, ← hstop hk, Equiv.symm_apply_apply]
  -- ... so it equals the last point of the chain (or `i` itself if the chain is empty)
  have h2 : ((v⁻¹ * u) ^ (chainCols k u v n (u i)).length) i =
      ((v⁻¹ * u) ^ ((chainCols k u v n (u i)).length + 1)) i := by
    apply (v⁻¹ * u).injective
    rw [hfix, pow_succ' _ (chainCols k u v n (u i)).length]
    rfl
  rcases Nat.eq_zero_or_pos (chainCols k u v n (u i)).length with h | h
  · simp only [h, zero_add, pow_zero, pow_one, Equiv.Perm.one_apply] at h2 hk
    rw [← h2] at hk
    omega
  · apply hstop
    rw [← h2, ← Nat.sub_add_cancel h, ← getElem_chainCols k u v n i _ (by omega)]
    exact chainCols_mem_moveD k u v n _ _ (List.getElem_mem _)

/-! ### The two forms of the conditions -/

/-- Condition (i): the chain form and the cycle form agree. -/
theorem cond_i_iff (r : ℕ) :
    ((∀ c ∈ moveD k u v, v c < u c) ∧ (moveD k u v).card = r) ↔
      ((∀ c : Fin n, k ≤ (c : ℕ) → v c ≤ u c) ∧
        (Finset.univ.filter fun c : Fin n => k ≤ (c : ℕ) ∧ v c < u c).card = r) := by
  have key : (∀ c ∈ moveD k u v, v c < u c) ↔ ∀ c : Fin n, k ≤ (c : ℕ) → v c ≤ u c := by
    simp only [moveD, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
    exact ⟨fun h c hc => (eq_or_ne (v c) (u c)).elim le_of_eq fun hne => (h c hc hne).le,
      fun h c hc hne => lt_of_le_of_ne (h c hc) hne⟩
  have hfilt (h : ∀ c ∈ moveD k u v, v c < u c) :
      (Finset.univ.filter fun c : Fin n => k ≤ (c : ℕ) ∧ v c < u c) = moveD k u v := by
    ext c
    simp only [moveD, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨fun hc => ⟨hc.1, hc.2.ne⟩, fun hc => ⟨hc.1, h c hc⟩⟩
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨key.mp h, by rw [hfilt h, hr]⟩
  · rintro ⟨h, hr⟩
    exact ⟨key.mpr h, by rw [← hfilt (key.mpr h), hr]⟩

/-- Under (i), conditions (ii) and (iii) of the chain form are condition (ii) of the cycle
form. -/
theorem cond_ii_iff (hA : ∀ c ∈ moveD k u v, v c < u c) :
    ((∀ i : Fin n, (i : ℕ) < k → chainEnd k u v n (u i) = v i) ∧
      (∀ c ∈ moveD k u v, ∃ i : Fin n, (i : ℕ) < k ∧ c ∈ chainCols k u v n (u i))) ↔
    (∀ a : Fin n, (v⁻¹ * u) a ≠ a → ∃! i : Fin n, (i : ℕ) < k ∧ (v⁻¹ * u).SameCycle a i) := by
  have hD : ∀ c, c ∈ moveD k u v ↔ k ≤ (c : ℕ) ∧ (v⁻¹ * u) c ≠ c := fun c => by
    simp only [moveD, Finset.mem_filter, Finset.mem_univ, true_and, cyc_apply, ne_eq,
      Equiv.symm_apply_eq]
    exact and_congr_right fun _ => not_congr eq_comm
  have hhigh : ∀ i c, c ∈ chainCols k u v n (u i) → k ≤ (c : ℕ) := fun i c hc =>
    ((hD c).mp (chainCols_mem_moveD k u v n _ c hc)).1
  -- a low index whose chain closes up is the only low index of its cycle
  have huniq : ∀ i j : Fin n, (i : ℕ) < k →
      ((v⁻¹ * u) ^ ((chainCols k u v n (u i)).length + 1)) i = i →
      (j : ℕ) < k → (v⁻¹ * u).SameCycle i j → j = i := fun i j _ hper hj hij =>
    (sameCycle_chain k u v hper hij).resolve_right fun hc => by have := hhigh i j hc; omega
  constructor
  · rintro ⟨hB, hC⟩ a ha
    have hper := fun i hi => (chainEnd_eq_iff k u v n i).mp (hB i hi)
    obtain ⟨i, hi, hai⟩ : ∃ i : Fin n, (i : ℕ) < k ∧ (v⁻¹ * u).SameCycle a i := by
      by_cases hak : (a : ℕ) < k
      · exact ⟨a, hak, Equiv.Perm.SameCycle.refl _ _⟩
      · obtain ⟨i, hi, hc⟩ := hC a ((hD a).mpr ⟨by omega, ha⟩)
        exact ⟨i, hi, (sameCycle_of_mem k u v hc).symm⟩
    exact ⟨i, ⟨hi, hai⟩, fun j hj => huniq i j hi (hper i hi) hj.1 (hai.symm.trans hj.2)⟩
  · intro hB'
    have hB : ∀ i : Fin n, (i : ℕ) < k →
        ((v⁻¹ * u) ^ ((chainCols k u v n (u i)).length + 1)) i = i := by
      intro i hi
      by_cases hwi : (v⁻¹ * u) i = i
      · exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hwi _
      · exact (hB' i hwi).unique ⟨next_lt k u v hA hi,
          Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)⟩
          ⟨hi, Equiv.Perm.SameCycle.refl _ _⟩
    refine ⟨fun i hi => (chainEnd_eq_iff k u v n i).mpr (hB i hi), fun c hc => ?_⟩
    obtain ⟨hck, hwc⟩ := (hD c).mp hc
    obtain ⟨i, ⟨hi, hci⟩, -⟩ := hB' c hwc
    refine ⟨i, hi, (sameCycle_chain k u v (hB i hi) hci.symm).resolve_left fun h => ?_⟩
    rw [h] at hck
    omega

/-! ### The chain of a low index is the rest of its cycle -/

/-- Under the conditions, the chain of a low index `i` is the cycle of `v⁻¹ u` through `i`,
listed from `i`, without `i`. -/
theorem chainCols_eq_toList_tail {r : ℕ} (h : MoveCondChain k r u v) {i : Fin n} (hi : (i : ℕ) < k) :
    chainCols k u v n (u i) = ((v⁻¹ * u).toList i).tail := by
  obtain ⟨⟨hA, -⟩, hB, -⟩ := h
  have hper := (chainEnd_eq_iff k u v n i).mp (hB i hi)
  by_cases hwi : (v⁻¹ * u) i = i
  · rw [Equiv.Perm.toList_eq_nil_iff.mpr (Equiv.Perm.notMem_support.mpr hwi), List.tail_nil,
      List.eq_nil_iff_forall_not_mem]
    intro c hc
    have hck := (Finset.mem_filter.mp (chainCols_mem_moveD k u v n _ c hc)).2.1
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [getElem_chainCols, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hwi] at hck
    omega
  · have hinc : IncV u (u i) (chainCols k u v n (u i)) :=
      (linked_chainCols k u v n (u i)).incV fun c hc => hA c (chainCols_mem_moveD k u v n _ c hc)
    have hnd : (i :: chainCols k u v n (u i)).Nodup :=
      List.nodup_cons.mpr ⟨fun hx => lt_irrefl _ (hinc.lt_of_mem i hx), hinc.nodup⟩
    have hsupp : i ∈ (v⁻¹ * u).support := Equiv.Perm.mem_support.mpr hwi
    have hmem : ∀ y, y ∈ (v⁻¹ * u).toList i ↔ y ∈ i :: chainCols k u v n (u i) := by
      intro y
      rw [Equiv.Perm.mem_toList_iff, List.mem_cons]
      constructor
      · rintro ⟨hy, -⟩
        exact sameCycle_chain k u v hper hy
      · rintro (rfl | hy)
        · exact ⟨Equiv.Perm.SameCycle.refl _ _, hsupp⟩
        · exact ⟨sameCycle_of_mem k u v hy, hsupp⟩
    have hlen :=
      ((List.perm_ext_iff_of_nodup (Equiv.Perm.nodup_toList _ _) hnd).mpr hmem).length_eq
    have heq : (v⁻¹ * u).toList i = i :: chainCols k u v n (u i) := by
      apply List.ext_getElem hlen
      intro t h1 h2
      rw [Equiv.Perm.getElem_toList]
      cases t with
      | zero => simp
      | succ t => simp [getElem_chainCols]
    rw [heq, List.tail_cons]

end Chain

/-! ### Lemma 2.4: the chain form and the cycle form agree -/

/-- Lemma 2.4: the conditions in chain form (`MoveCondChain`, (i)-(iii)) are the conditions in cycle
form (`MoveCond`, (i) and (ii)). -/
theorem moveCond_iff_cyc (k r : ℕ) (u v : Equiv.Perm (Fin n)) :
    MoveCondChain k r u v ↔ MoveCond k r u v := by
  unfold MoveCondChain MoveCond
  constructor
  · rintro ⟨hA, hBC⟩
    exact ⟨(cond_i_iff k u v r).mp hA, (cond_ii_iff k u v hA.1).mp hBC⟩
  · rintro ⟨hA', hB'⟩
    have hA := (cond_i_iff k u v r).mpr hA'
    exact ⟨hA, (cond_ii_iff k u v hA.1).mpr hB'⟩

/-- Lemma 2.4: under the conditions, the monomial in chain form (`chainWord`) is the monomial in
cycle form (`cycleWord`). -/
theorem chainWord_eq_cycleWord {k r : ℕ} {u v : Equiv.Perm (Fin n)} (h : MoveCond k r u v) :
    chainWord k u v = cycleWord k u v := by
  have h' := (moveCond_iff_cyc k r u v).mpr h
  unfold chainWord cycleWord
  apply List.flatMap_congr
  intro i hi
  rw [chainCols_eq_toList_tail k u v h' (by simpa using (List.mem_filter.mp hi).2)]

/-! ### The paragraph after Lemma 2.4 -/

/-- Paragraph after Lemma 2.4, first claim: under (i), every cycle of `v⁻¹ u` of length at least
two contains a low index. (Along the cycle, `v⁻¹ u` maps `a` to a high index `b ≠ a` only if
`u a < u b`, so a point of the cycle with the least value of `u` is a low index.) -/
theorem exists_low_of_cond_i {k : ℕ} {u v : Equiv.Perm (Fin n)}
    (hA : ∀ c : Fin n, k ≤ (c : ℕ) → v c ≤ u c) {a : Fin n} (ha : (v⁻¹ * u) a ≠ a) : ∃ i : Fin n, (i : ℕ) < k ∧ (v⁻¹ * u).SameCycle a i := by
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun b => (v⁻¹ * u).SameCycle a b) u
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩⟩
  have hab : (v⁻¹ * u).SameCycle a b := (Finset.mem_filter.mp hb).2
  refine ⟨b, ?_, hab⟩
  by_contra hk
  push Not at hk
  have hwb : (v⁻¹ * u) b ≠ b := fun h => ha (hab.apply_eq_self_iff.mpr h)
  have hvb : v b < u b :=
    lt_of_le_of_ne (hA b hk) fun h => hwb (by rw [cyc_apply, ← h, Equiv.symm_apply_apply])
  -- the preimage of `b` lies in the same cycle and has a smaller value of `u`
  have hpre : u ((v⁻¹ * u).symm b) = v b :=
    (Equiv.symm_apply_eq v).mp ((cyc_apply u v _).symm.trans (Equiv.apply_symm_apply _ b))
  have hmem : (v⁻¹ * u).symm b ∈ Finset.univ.filter fun b => (v⁻¹ * u).SameCycle a b :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hab.trans (Equiv.Perm.sameCycle_symm_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))⟩
  exact absurd (hmin _ hmem) (not_le.mpr (by rw [hpre]; exact hvb))

/-- Paragraph after Lemma 2.4, second claim: under (i) and (ii), let `(i c₁ … c_f)` be the cycle
of `v⁻¹ u` containing a low index `i` (`c₁, …, c_f` is the tail of `(v⁻¹ * u).toList i`). Then
`c₁, …, c_f` are high, `u(i) < u(c₁) < ⋯ < u(c_f)` (`IncV`), and the last of these values
(`u(i)` if `f = 0`) is `v(i)`. -/
theorem cycle_of_low {k r : ℕ} {u v : Equiv.Perm (Fin n)} (h : MoveCond k r u v) {i : Fin n}
    (hi : (i : ℕ) < k) :
    (∀ c ∈ ((v⁻¹ * u).toList i).tail, k ≤ (c : ℕ)) ∧
      IncV u (u i) ((v⁻¹ * u).toList i).tail ∧
      (((v⁻¹ * u).toList i).tail.map u).getLastD (u i) = v i := by
  have h' := (moveCond_iff_cyc k r u v).mpr h
  rw [← chainCols_eq_toList_tail k u v h' hi]
  obtain ⟨⟨hA, -⟩, hB, -⟩ := h'
  refine ⟨fun c hc => (Finset.mem_filter.mp (chainCols_mem_moveD k u v n _ c hc)).2.1,
    (linked_chainCols k u v n (u i)).incV fun c hc => hA c (chainCols_mem_moveD k u v n _ c hc),
    ?_⟩
  rw [← chainEnd_eq]
  exact hB i hi

end MoveCycAux

end FKNonneg
