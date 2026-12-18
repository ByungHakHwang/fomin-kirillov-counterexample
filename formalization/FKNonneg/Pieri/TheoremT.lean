import FKNonneg.Pieri.Cyclic
import FKNonneg.Algebra.Dunkl

/-!
# A recursion for the sums `P(ρ; A; r)`

In the notation of `FKNonneg.Pieri.Blocks`, `theoremT` proves
`P(ρ ++ [j]; A; r+1) = P(ρ; A ∪ {j}; r+1) + Θ_j(ρ; A) · P(ρ ++ [j]; A; r)` for a list `ρ` of
distinct indices, an index `j ∉ ρ` and a set `A` disjoint from `ρ` and `j`, by induction on `ρ`.
For the low indices `ρ = [0, …, m-1]`, `j = m` and `A = {m+1, …, n-1}` (0-based), it gives the
recursion `P_{m+1}(r+1) = P_m(r+1) + θ_{m+1} P_{m+1}(r)` (`Pblk_succ`), from which
`FKNonneg.Pieri.Complete` proves Corollary 2.2. This recursion replaces the use of Theorem 2.1
in the paper's proof of Corollary 2.2.
-/

open MvPolynomial

namespace FKNonneg

/-! ### Auxiliary lemmas: degree `0`, a single first index, commutations, reindexing -/

namespace FKAlg

section TAux
variable (R : Type*) [CommRing R] {n : ℕ}

/-- `P(ρ; A; 0) = 1`: only empty lists contribute in degree `0`. -/
theorem Pr_zero (ρ : List (Fin n)) (A : Finset (Fin n)) : Pr R ρ A 0 = 1 := by
  induction ρ generalizing A with
  | nil => simp [Pr_nil_eq]
  | cons i ρ ih =>
    rw [Pr_cons_eq, Finset.sum_eq_single_of_mem []]
    · simp [ih]
    · simp [mem_NL_iff]
    · intro q hq hne
      simp only [Finset.mem_filter, Nat.le_zero, List.length_eq_zero_iff] at hq
      exact absurd hq.2 hne

/-- `P([j]; A; t) = Σ_{q ∈ NL(A), |q| = t} x_j(q)`. -/
theorem Pr_single (j : Fin n) (A : Finset (Fin n)) (t : ℕ) :
    Pr R [j] A t = ∑ q ∈ (NL A).filter (fun q => q.length = t), xRow R j q := by
  rw [Pr_cons_eq, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pr_nil_eq, mul_ite, mul_one, mul_zero]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `x_j(p)` commutes with `P(ρ; A; t)` if `j` and the entries of `p` lie outside `ρ ∪ A`. -/
theorem commute_xRow_Pr (j : Fin n) (p ρ : List (Fin n)) (A : Finset (Fin n)) (t : ℕ)
    (hj : j ∉ ρ ∧ j ∉ A) (hp : ∀ s ∈ p, s ∉ ρ ∧ s ∉ A) : Commute (xRow R j p) (Pr R ρ A t) := by
  unfold xRow
  apply Commute.list_prod_left
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact commute_br_Pr R j s ρ A t hj (hp s hs)

omit [CommRing R] in
/-- The disjoint pairs of `NL(A)`, fibred over the second list. -/
theorem sum_disjPairs {M : Type*} [AddCommMonoid M] (A : Finset (Fin n))
    (g : List (Fin n) → List (Fin n) → M) :
    ∑ pq ∈ (NL A ×ˢ NL A).filter (fun pq => Disjoint pq.1.toFinset pq.2.toFinset), g pq.1 pq.2 =
      ∑ q ∈ NL A, ∑ p ∈ NL (A \ q.toFinset), g p q := by
  apply Finset.sum_finset_product_right'
  rintro ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_product, mem_NL_iff, Finset.disjoint_left,
    List.mem_toFinset, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨⟨hp, hpA⟩, hq, hqA⟩, hd⟩
    exact ⟨⟨hq, hqA⟩, hp, fun x hx => ⟨hpA x hx, hd hx⟩⟩
  · rintro ⟨⟨hq, hqA⟩, hp, hpA⟩
    exact ⟨⟨⟨hp, fun x hx => (hpA x hx).1⟩, hq, hqA⟩, fun x hx hxq => (hpA x hx).2 hxq⟩

omit [CommRing R] in
/-- Reindexing `e ↦ e + 1` from `Fin m` to `[1, m]`. -/
theorem sum_fin_eq_sum_Icc {M : Type*} [AddCommMonoid M] (m : ℕ) (F : ℕ → M) :
    ∑ e : Fin m, F (e + 1) = ∑ e ∈ Finset.Icc 1 m, F e := by
  rw [Fin.sum_univ_eq_sum_range (fun e => F (e + 1)), ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

omit [CommRing R] in
/-- `Σ_{e=1}^{|q|} g(q_e) = Σ_{s ∈ q} g(s)` for a nodup list `q` (1-based `q_e`). -/
theorem sum_Icc_getD {M : Type*} [AddCommMonoid M] (q : List (Fin n)) (hq : q.Nodup)
    (g : Fin n → M) (d : Fin n) :
    ∑ e ∈ Finset.Icc 1 q.length, g (q.getD (e - 1) d) = ∑ s ∈ q.toFinset, g s := by
  rw [List.sum_toFinset g hq, ← sum_fin_eq_sum_Icc, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

/-- Regroup the pairs `(p, q'')` by `q''` and apply `Pr_append` (a step of `Pr_cons_insert`). -/
theorem sum_T1 (i j : Fin n) (ρ : List (Fin n)) (A : Finset (Fin n)) (r : ℕ) (c : FKAlg R n) :
    ∑ pq ∈ (NL A ×ˢ NL A).filter (fun pq => Disjoint pq.1.toFinset pq.2.toFinset),
      (if pq.1.length + pq.2.length ≤ r then
        c * xRow R i pq.2 * (Pr R ρ ((A \ pq.2.toFinset) \ pq.1.toFinset)
          (r - pq.2.length - pq.1.length) * xRow R j pq.1)
       else 0) =
    ∑ q ∈ (NL A).filter (fun q => q.length ≤ r),
      c * xRow R i q * Pr R (ρ ++ [j]) (A \ q.toFinset) (r - q.length) := by
  refine (sum_disjPairs A (fun p q => if p.length + q.length ≤ r then
    c * xRow R i q * (Pr R ρ ((A \ q.toFinset) \ p.toFinset) (r - q.length - p.length) * xRow R j p)
    else 0)).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · rw [Pr_append, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> first | rfl | (exfalso; omega)
  · exact Finset.sum_eq_zero fun p _ => by split_ifs <;> first | rfl | (exfalso; omega)

end TAux

/-- `Θ_j(ρ; A ∖ q) = [ij] + Σ_{s ∈ q} [sj] + Θ_j(i :: ρ; A)` for `q ⊆ A`. -/
theorem ThetaPart_sdiff (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) (ρ q : List (Fin n))
    (A : Finset (Fin n)) (hiρ : i ∉ ρ) (hA : ∀ s ∈ A, s ≠ j ∧ s ≠ i ∧ s ∉ ρ)
    (hqA : ∀ s ∈ q, s ∈ A) :
    ThetaPart R j ρ (A \ q.toFinset) =
      (br R i j + ∑ s ∈ q.toFinset, br R s j) + ThetaPart R j (i :: ρ) A := by
  have hU : (i :: ρ).toFinset ∪ A = insert i ((ρ.toFinset ∪ (A \ q.toFinset)) ∪ q.toFinset) := by
    ext x
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
      Finset.mem_sdiff]
    have := hqA x
    tauto
  have hi : i ∉ (ρ.toFinset ∪ (A \ q.toFinset)) ∪ q.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff, not_or]
    exact ⟨⟨hiρ, fun h => (hA i h.1).2.1 rfl⟩, fun h => (hA i (hqA i h)).2.1 rfl⟩
  have hdisj : Disjoint (ρ.toFinset ∪ (A \ q.toFinset)) q.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hxq
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff] at hx hxq
    rcases hx with hx | hx
    · exact (hA x (hqA x hxq)).2.2 hx
    · exact hx.2 hxq
  unfold ThetaPart
  have hq : ∑ s ∈ q.toFinset, br R j s = -∑ s ∈ q.toFinset, br R s j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => br_antisymm R s j
  rw [hU, Finset.sum_insert hi, Finset.sum_union hdisj, br_antisymm R i j, hq]
  abel

end FKAlg

/-! ### Moving a letter to the front, the recursion `theoremT`, and the recursion for `P_m` -/

namespace FKAlg

/-- Moving `[lj]` to the front: for distinct `l`, `j` and entries of `p`,
`x_l(p) [lj] = [lj] x_j(p) + Σ_{e=1}^{|p|} [p_e j] · x_l(take e p) · x_j(drop e p)`. -/
theorem move_to_front (R : Type*) [CommRing R] {n : ℕ} (l j : Fin n) (p : List (Fin n))
    (hp : (l :: j :: p).Nodup) :
    xRow R l p * br R l j =
      br R l j * xRow R j p +
        ∑ e : Fin p.length, br R (p.get e) j * xRow R l (p.take (e + 1)) * xRow R j (p.drop (e + 1)) := by
  induction p with
  | nil => simp
  | cons c p ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hp
    obtain ⟨⟨hlj, hlc, hlp⟩, ⟨hjc, hjp⟩, hcp, hpn⟩ := hp
    have ih' := ih (by simp [hlj, hlp, hjp, hpn])
    rw [xRow_cons, mul_assoc, ih', mul_add, ← mul_assoc,
      br_exchange R l c j (by simp [hlj, hlc, Ne.symm hjc])]
    rw [show (∑ e : Fin (c :: p).length, br R ((c :: p).get e) j * xRow R l ((c :: p).take (e + 1)) *
          xRow R j ((c :: p).drop (e + 1))) =
        ∑ e : Fin (p.length + 1), br R ((c :: p).get e) j * xRow R l ((c :: p).take (e + 1)) *
          xRow R j ((c :: p).drop (e + 1)) from rfl, Fin.sum_univ_succ, Finset.mul_sum]
    have hs : ∀ e : Fin p.length, br R l c * (br R (p.get e) j * xRow R l (p.take (e + 1)) *
        xRow R j (p.drop (e + 1))) =
        br R ((c :: p).get e.succ) j * xRow R l ((c :: p).take (e.succ + 1)) *
          xRow R j ((c :: p).drop (e.succ + 1)) := by
      intro e
      have hpe : p.get e ∈ p := List.get_mem p e
      have hcomm := commute_br_br R l c (p.get e) j
        ⟨fun h => hlp (h ▸ hpe), hlj⟩ ⟨fun h => hcp (h ▸ hpe), Ne.symm hjc⟩
      simp only [Fin.val_succ, List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
        List.drop_succ_cons, xRow_cons] at hcomm ⊢
      rw [← mul_assoc, ← mul_assoc, hcomm.eq, mul_assoc (br R _ j)]
    rw [Finset.sum_congr rfl (fun e _ => hs e)]
    simp only [Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero, zero_add,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, xRow_cons,
      xRow_nil, mul_one]
    noncomm_ring

/-- The term `P(i :: ρ; A ∪ {j}; r+1)` of `theoremT` for `i :: ρ`, split by `sum_NL_insert` and
evaluated with `move_to_front`, `Pr_append` and `sum_resplit`. -/
theorem Pr_cons_insert (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) (ρ : List (Fin n))
    (A : Finset (Fin n)) (hij : i ≠ j) (hjρ : j ∉ ρ) (hA : ∀ s ∈ A, s ≠ j ∧ s ≠ i ∧ s ∉ ρ)
    (r : ℕ) :
    Pr R (i :: ρ) (insert j A) (r + 1) =
      ∑ q ∈ (NL A).filter (fun q => q.length ≤ r + 1),
          xRow R i q * Pr R ρ (insert j (A \ q.toFinset)) (r + 1 - q.length) +
        ∑ q ∈ (NL A).filter (fun q => q.length ≤ r),
          (br R i j + ∑ s ∈ q.toFinset, br R s j) * xRow R i q *
            Pr R (ρ ++ [j]) (A \ q.toFinset) (r - q.length) := by
  have hjA : j ∉ A := fun h => (hA j h).1 rfl
  rw [Pr_cons_eq, Finset.sum_filter, sum_NL_insert A j hjA]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hjq : j ∉ q.toFinset := fun h =>
      hjA (((mem_NL_iff A q).mp hq).2 j (List.mem_toFinset.mp h))
    rw [Finset.insert_sdiff_of_notMem _ hjq]
  · set f : List (Fin n) → List (Fin n) → ℕ → FKAlg R n := fun q p' e =>
      if q.length + p'.length ≤ r then
        br R (q.getD (e - 1) j) j * xRow R i q *
          (Pr R ρ ((A \ q.toFinset) \ p'.toFinset) (r - q.length - p'.length) * xRow R j p')
      else 0 with hf
    have step : ∀ pq ∈ (NL A ×ˢ NL A).filter (fun pq => Disjoint pq.1.toFinset pq.2.toFinset),
        (if (pq.1 ++ j :: pq.2).length ≤ r + 1 then
          xRow R i (pq.1 ++ j :: pq.2) *
            Pr R ρ (insert j A \ (pq.1 ++ j :: pq.2).toFinset) (r + 1 - (pq.1 ++ j :: pq.2).length)
         else 0) =
        (if pq.1.length + pq.2.length ≤ r then
          br R i j * xRow R i pq.2 *
            (Pr R ρ ((A \ pq.2.toFinset) \ pq.1.toFinset) (r - pq.2.length - pq.1.length) *
              xRow R j pq.1)
         else 0) +
        ∑ e ∈ Finset.Icc 1 pq.1.length, f (pq.1.take e ++ pq.2) (pq.1.drop e) e := by
      rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_product, mem_NL_iff, Finset.disjoint_left,
        List.mem_toFinset] at hpq
      obtain ⟨⟨⟨hp, hpA⟩, hq, hqA⟩, hd⟩ := hpq
      dsimp only
      have hset : insert j A \ (p ++ j :: q).toFinset = (A \ q.toFinset) \ p.toFinset := by
        ext x
        by_cases hx : x = j
        · subst hx; simp [hjA]
        · simp [hx]; tauto
      have hlen : (p ++ j :: q).length = p.length + q.length + 1 := by simp; omega
      rw [hset, hlen]
      by_cases hr : p.length + q.length ≤ r
      · rw [ite_eq_left (by omega), ite_eq_left hr,
          show r + 1 - (p.length + q.length + 1) = r - q.length - p.length by omega]
        have hpi : ∀ s ∈ p, s ≠ i := fun s hs => (hA s (hpA s hs)).2.1
        have hpj : ∀ s ∈ p, s ≠ j := fun s hs => (hA s (hpA s hs)).1
        have hip : (i :: j :: p).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨hij, fun h => hpi i h rfl⟩, fun h => hpj j h rfl, hp⟩
        have hcomm : ∀ p' : List (Fin n), (∀ s ∈ p', s ∈ p) →
            Commute (xRow R j p') (xRow R i q *
              Pr R ρ ((A \ q.toFinset) \ p.toFinset) (r - q.length - p.length)) := by
          intro p' hp'
          apply Commute.mul_right
          · apply commute_xRow_xRow
            · simp only [List.mem_cons, not_or]
              exact ⟨Ne.symm hij, fun h => hjA (hqA j h)⟩
            · intro s hs
              simp only [List.mem_cons, not_or]
              exact ⟨hpi s (hp' s hs), hd (hp' s hs)⟩
          · apply commute_xRow_Pr
            · refine ⟨hjρ, fun h => hjA ?_⟩
              simp only [Finset.mem_sdiff] at h
              exact h.1.1
            · intro s hs
              refine ⟨(hA s (hpA s (hp' s hs))).2.2, fun h => ?_⟩
              simp only [Finset.mem_sdiff, List.mem_toFinset] at h
              exact h.2 (hp' s hs)
        rw [xRow_append, xRow_cons, ← mul_assoc, move_to_front R i j p hip, add_mul, add_mul,
          Finset.sum_mul, Finset.sum_mul]
        congr 1
        · simp only [mul_assoc]
          rw [(hcomm p (fun s hs => hs)).eq]
          simp only [mul_assoc]
        · rw [← sum_fin_eq_sum_Icc]
          refine Finset.sum_congr rfl fun e _ => ?_
          have he := e.2
          rw [hf]
          dsimp only
          have hlt : (p.take (e + 1)).length = e + 1 := List.length_take_of_le (by omega)
          rw [ite_eq_left (by simp; omega)]
          have hS : (A \ (p.take (e + 1) ++ q).toFinset) \ (p.drop (e + 1)).toFinset =
              (A \ q.toFinset) \ p.toFinset := by
            ext x
            have hx : x ∈ p ↔ x ∈ p.take (e + 1) ∨ x ∈ p.drop (e + 1) := by
              conv_lhs => rw [← List.take_append_drop (e + 1) p]
              exact List.mem_append
            simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, hx]
            tauto
          have ht : r - (p.take (e + 1) ++ q).length - (p.drop (e + 1)).length =
              r - q.length - p.length := by simp; omega
          have hget : (p.take (e + 1) ++ q).getD (e + 1 - 1) j = p.get e := by
            rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by simp only [List.length_append, hlt]; omega),
              List.getElem_append_left (by rw [hlt]; omega), List.getElem_take]
            rfl
          rw [hS, ht, hget, xRow_append]
          simp only [mul_assoc]
          rw [(hcomm _ (fun s hs => List.mem_of_mem_drop hs)).eq]
          simp only [mul_assoc]
      · rw [ite_eq_right (by omega), ite_eq_right hr, zero_add]
        symm
        refine Finset.sum_eq_zero fun e he => ?_
        rw [Finset.mem_Icc] at he
        rw [hf]
        dsimp only
        exact ite_eq_right (by simp; omega)
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, sum_T1, sum_resplit]
    have h2 : ∑ q ∈ NL A, ∑ e ∈ Finset.Icc 1 q.length, ∑ p' ∈ NL (A \ q.toFinset), f q p' e =
        ∑ q ∈ (NL A).filter (fun q => q.length ≤ r),
          (∑ s ∈ q.toFinset, br R s j) * xRow R i q *
            Pr R (ρ ++ [j]) (A \ q.toFinset) (r - q.length) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      split_ifs with hqr
      · have h3 : ∀ e, ∑ p' ∈ NL (A \ q.toFinset), f q p' e =
            br R (q.getD (e - 1) j) j * xRow R i q *
              Pr R (ρ ++ [j]) (A \ q.toFinset) (r - q.length) := by
          intro e
          rw [Pr_append, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [hf]
          dsimp only
          split_ifs <;> first | rfl | (exfalso; omega)
        simp_rw [h3, ← Finset.sum_mul]
        rw [sum_Icc_getD q ((mem_NL_iff A q).mp hq).1 (fun s => br R s j) j]
      · exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun p' _ => by
          rw [hf]
          dsimp only
          split_ifs <;> first | rfl | (exfalso; omega)
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [add_mul, add_mul]

/-- The recursion `P(ρ ++ [j]; A; r+1) = P(ρ; A ∪ {j}; r+1) + Θ_j(ρ; A) · P(ρ ++ [j]; A; r)`
for distinct `ρ`, `j ∉ ρ` and `A` disjoint from `ρ` and `j`. No order on `ρ` is needed. -/
theorem theoremT (K : Type*) [Field K] [CharZero K] {n : ℕ} (j : Fin n) (ρ : List (Fin n))
    (A : Finset (Fin n)) (hρ : ρ.Nodup) (hj : j ∉ ρ) (hA : ∀ s ∈ A, s ≠ j ∧ s ∉ ρ) (r : ℕ) :
    Pr K (ρ ++ [j]) A (r + 1) = Pr K ρ (insert j A) (r + 1) + ThetaPart K j ρ A * Pr K (ρ ++ [j]) A r := by
  induction ρ generalizing A r with
  | nil =>
    have hjA : j ∉ A := fun h => (hA j h).1 rfl
    rw [List.nil_append, Pr_single, Pr_single, Pr_nil_eq, ite_eq_right (Nat.succ_ne_zero r),
      zero_add, ThetaPart, List.toFinset_nil, Finset.empty_union]
    exact single_row_pieri K j A hjA r
  | cons i ρ ih =>
    simp only [List.nodup_cons] at hρ
    obtain ⟨hiρ, hρ'⟩ := hρ
    simp only [List.mem_cons, not_or] at hj
    obtain ⟨hji, hjρ⟩ := hj
    have hA' : ∀ s ∈ A, s ≠ j ∧ s ≠ i ∧ s ∉ ρ := by
      intro s hs
      have := hA s hs
      simp only [List.mem_cons, not_or] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    rw [Pr_cons_insert K i j ρ A (Ne.symm hji) hjρ hA' r, List.cons_append,
      Pr_cons_eq K i (ρ ++ [j]) A (r + 1), Pr_cons_eq K i (ρ ++ [j]) A r]
    have hstep : ∀ q ∈ (NL A).filter (fun q => q.length ≤ r + 1),
        xRow K i q * Pr K (ρ ++ [j]) (A \ q.toFinset) (r + 1 - q.length) =
          xRow K i q * Pr K ρ (insert j (A \ q.toFinset)) (r + 1 - q.length) +
            if q.length ≤ r then
              xRow K i q * (ThetaPart K j ρ (A \ q.toFinset) *
                Pr K (ρ ++ [j]) (A \ q.toFinset) (r - q.length))
            else 0 := by
      intro q hq
      obtain ⟨⟨_, hqA⟩, hqr1⟩ := (Finset.mem_filter.mp hq).imp_left (mem_NL_iff A q).mp
      split_ifs with hqr
      · have hA'' : ∀ s ∈ A \ q.toFinset, s ≠ j ∧ s ∉ ρ := fun s hs =>
          ⟨(hA' s (Finset.mem_sdiff.mp hs).1).1, (hA' s (Finset.mem_sdiff.mp hs).1).2.2⟩
        rw [show r + 1 - q.length = (r - q.length) + 1 by omega,
          ih (A \ q.toFinset) hρ' hjρ hA'' (r - q.length), mul_add]
      · rw [show r + 1 - q.length = 0 by omega, Pr_zero, Pr_zero, add_zero]
    have hF : ((NL A).filter (fun q => q.length ≤ r + 1)).filter (fun q => q.length ≤ r) =
        (NL A).filter (fun q => q.length ≤ r) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_filter, hF, add_assoc]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨⟨_, hqA⟩, _⟩ := (Finset.mem_filter.mp hq).imp_left (mem_NL_iff A q).mp
    have hcomm : Commute (xRow K i q) (ThetaPart K j ρ (A \ q.toFinset)) := by
      unfold ThetaPart
      refine Commute.sum_right _ _ _ fun s hs => (commute_br_xRow K j s i q ?_ ?_).symm
      · simp only [List.mem_cons, not_or]
        exact ⟨hji, fun h => (hA' j (hqA j h)).1 rfl⟩
      · simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff] at hs
        simp only [List.mem_cons, not_or]
        rcases hs with hs | hs
        · exact ⟨fun h => hiρ (h ▸ hs), fun h => (hA' s (hqA s h)).2.2 hs⟩
        · exact ⟨(hA' s hs.1).2.1, hs.2⟩
    rw [← mul_assoc, hcomm.eq, ThetaPart_sdiff K i j ρ q A hiρ hA' hqA, add_mul, add_mul]
    simp only [mul_assoc]

/-- `P_{m+1}(r+1) = P_m(r+1) + θ_{m+1} P_{m+1}(r)` for `m < n`, where `θ_{m+1}` is
`thetaN K n m` (0-based index `m`). -/
theorem Pblk_succ (K : Type*) [Field K] [CharZero K] (n m r : ℕ) (hm : m < n) :
    Pblk K n (m + 1) (r + 1) = Pblk K n m (r + 1) + thetaN K n m * Pblk K n (m + 1) r := by
  have hrows : (List.finRange n).filter (fun i : Fin n => (i : ℕ) < m + 1) =
      (List.finRange n).filter (fun i : Fin n => (i : ℕ) < m) ++ [(⟨m, hm⟩ : Fin n)] := by
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    · exact (List.pairwise_lt_finRange n).filter _
    · rw [List.pairwise_append]
      refine ⟨(List.pairwise_lt_finRange n).filter _, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
      simp only [List.mem_singleton] at hb
      subst hb
      exact Fin.lt_def.mpr ha
    · intro a
      simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_singleton, Fin.ext_iff]
      omega
  have hcols : (Finset.univ.filter fun c : Fin n => m ≤ (c : ℕ)) =
      insert (⟨m, hm⟩ : Fin n) (Finset.univ.filter fun c : Fin n => m + 1 ≤ (c : ℕ)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hθ : ThetaPart K (⟨m, hm⟩ : Fin n) ((List.finRange n).filter (fun i : Fin n => (i : ℕ) < m))
      (Finset.univ.filter fun c : Fin n => m + 1 ≤ (c : ℕ)) = thetaN K n m := by
    rw [thetaN_of_lt K hm, ThetaPart, theta]
    have hU : ((List.finRange n).filter (fun i : Fin n => (i : ℕ) < m)).toFinset ∪
        (Finset.univ.filter fun c : Fin n => m + 1 ≤ (c : ℕ)) = Finset.univ.erase (⟨m, hm⟩ : Fin n) := by
      ext c
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]
      omega
    rw [hU, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m, hm⟩ : Fin n)), br_self, zero_add]
  unfold Pblk
  rw [hrows, hcols, ← hθ]
  apply theoremT
  · exact (List.nodup_finRange n).filter _
  · simp
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [ne_eq, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Fin.ext_iff]
    omega
end FKAlg

end FKNonneg
