import FKNonneg.Pieri.Blocks
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing

/-!
# The cyclic identity and the case of a single first index

For an index `j` and distinct indices `u₁, …, u_m` different from `j`, `cyclic_sum` shows that the
sum over `r` of `[j u_r][j u_{r+1}] ⋯ [j u_m][j u₁] ⋯ [j u_{r-1}] · [j u_r]` vanishes. Summing it
over the rotation classes of arrangements gives `rowSum_mul_sum_NL`, and from it
`single_row_pieri`, the case `ρ = []` of the recursion `theoremT` in `FKNonneg.Pieri.TheoremT`.
-/

namespace FKNonneg

/-! ### The cyclic sum in `drop`/`take` form, and arrangements of a finite set -/

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

/-- `Σ_{r < |u|} x_j(drop r u) · x_j(take (r+1) u)`, the sum of `cyclic_sum` in list form. -/
noncomputable def cycSum (j : Fin n) (u : List (Fin n)) : FKAlg R n :=
  ∑ r ∈ Finset.range u.length, xRow R j (u.drop r) * xRow R j (u.take (r + 1))

theorem cycSum_eq_zero (j : Fin n) :
    ∀ (m : ℕ) (u : List (Fin n)), u.length = m → (j :: u).Nodup → cycSum R j u = 0 := by
  intro m
  induction m with
  | zero =>
    intro u hu _
    rw [List.length_eq_zero_iff.mp hu]
    simp [cycSum]
  | succ m ih =>
    intro u hlen hu
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_eq_add_one hlen)
    by_cases hw : w = []
    · subst hw
      simp [cycSum, br_sq]
    obtain ⟨v, b, rfl⟩ : ∃ v b, w = v ++ [b] :=
      ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩
    -- nodup facts
    have hu' := hu
    simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or,
      List.nodup_append, List.not_mem_nil, or_false, and_true, not_false_eq_true,
      List.nodup_nil] at hu'
    obtain ⟨⟨hja, hjv, hjb⟩, ⟨hav, hab⟩, hv, -, hvb⟩ := hu'
    have hbv : b ∉ v := fun h => hvb b h b rfl rfl
    have hlv : v.length = m - 1 := by simp at hlen; omega
    have hm : m = v.length + 1 := by simp at hlen; omega
    -- the two shorter cyclic sums vanish
    have h1 : cycSum R j (a :: v) = 0 := ih (a :: v) (by simp; omega)
      (hu.sublist (List.Sublist.cons_cons j (List.Sublist.cons_cons a (List.sublist_append_left v [b]))))
    have h2 : cycSum R j (v ++ [b]) = 0 := ih (v ++ [b]) (by simp; omega)
      (hu.sublist (List.Sublist.cons_cons j (List.sublist_cons_self a _)))
    -- commutations
    have cab : ∀ r, Commute (br R a b) (xRow R j (v.take r)) := fun r =>
      commute_br_xRow R a b j _ (by simp only [List.mem_cons, not_or]; exact
        ⟨Ne.symm hja, fun h => hav (List.mem_of_mem_take h)⟩)
        (by simp only [List.mem_cons, not_or]; exact
        ⟨Ne.symm hjb, fun h => hbv (List.mem_of_mem_take h)⟩)
    have cba : ∀ r, Commute (br R b a) (xRow R j (v.drop r)) := fun r =>
      commute_br_xRow R b a j _ (by simp only [List.mem_cons, not_or]; exact
        ⟨Ne.symm hjb, fun h => hbv (List.mem_of_mem_drop h)⟩)
        (by simp only [List.mem_cons, not_or]; exact
        ⟨Ne.symm hja, fun h => hav (List.mem_of_mem_drop h)⟩)
    -- the exchange identity: `[jb][ja] = [ja][ab] + [ba][jb]`
    have hL1 : br R j b * br R j a = br R j a * br R a b + br R b a * br R j b :=
      br_exchange R j b a (by simp [hja, hjb, Ne.symm hab])
    -- the term formula
    set X : ℕ → FKAlg R n := fun r =>
      xRow R j ((a :: v).drop r) * br R j a * br R a b * xRow R j ((v ++ [b]).take r) with hX
    set Y : ℕ → FKAlg R n := fun r =>
      xRow R j ((a :: v).drop r) * br R b a * br R j b * xRow R j ((v ++ [b]).take r) with hY
    have hterm : ∀ r ∈ Finset.range (a :: (v ++ [b])).length,
        xRow R j ((a :: (v ++ [b])).drop r) * xRow R j ((a :: (v ++ [b])).take (r + 1)) =
          X r + Y r := by
      intro r hr
      simp only [Finset.mem_range, List.length_cons, List.length_append, List.length_nil]
        at hr
      have e1 : (a :: (v ++ [b])).drop r = (a :: v).drop r ++ [b] := by
        rw [← List.cons_append, List.drop_append_of_le_length (by simp; omega)]
      rw [e1, List.take_succ_cons, xRow_append, xRow_singleton, xRow_cons, hX, hY]
      simp only
      calc xRow R j (List.drop r (a :: v)) * br R j b * (br R j a * xRow R j (List.take r (v ++ [b])))
          = xRow R j (List.drop r (a :: v)) * (br R j b * br R j a) *
              xRow R j (List.take r (v ++ [b])) := by noncomm_ring
        _ = _ := by rw [hL1]; noncomm_ring
    unfold cycSum
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add]
    rw [Finset.sum_range_succ X, Finset.sum_range_succ' Y]
    -- the bulk of the X-sum is `cycSum (a :: v) · [ab]`
    have hXs : ∑ r ∈ Finset.range (v.length + 1), X r = cycSum R j (a :: v) * br R a b := by
      unfold cycSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr (by simp) fun r hr => ?_
      simp only [Finset.mem_range, List.length_cons] at hr
      rw [hX]
      simp only
      rw [List.take_append_of_le_length (by omega), List.take_succ_cons, xRow_cons,
        mul_assoc _ (br R a b), (cab r).eq]
      noncomm_ring
    -- the bulk of the Y-sum is `[ba] · cycSum (v ++ [b])`
    have hYs : ∑ r ∈ Finset.range (v.length + 1), Y (r + 1) =
        br R b a * cycSum R j (v ++ [b]) := by
      unfold cycSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr (by simp) fun r hr => ?_
      simp only [Finset.mem_range, List.length_append, List.length_cons, List.length_nil] at hr
      rw [hY]
      simp only
      rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega), xRow_append,
        xRow_singleton, ← (cba r).eq]
      noncomm_ring
    rw [hXs, hYs, h1, h2, zero_mul, mul_zero, zero_add, zero_add]
    -- the two leftover terms cancel
    rw [hX, hY]
    simp only
    rw [List.drop_eq_nil_of_le (by simp), List.take_of_length_le (by simp), List.drop_zero,
      List.take_zero, xRow_nil, xRow_append, xRow_singleton, xRow_cons,
      br_antisymm R a b]
    have hc := (commute_br_xRow R a b j v (by simp [Ne.symm hja, hav])
      (by simp [Ne.symm hjb, hbv])).eq
    calc _ = br R j a * (br R a b * xRow R j v) * br R j b -
          br R j a * (xRow R j v * br R a b) * br R j b := by noncomm_ring
      _ = 0 := by rw [hc, sub_self]

/-- The arrangements of `K`: the lists of distinct elements of `K` of length `|K|`. -/
def perms (K : Finset (Fin n)) : Finset (List (Fin n)) :=
  (NL K).filter (fun q => q.length = K.card)

theorem mem_perms (K : Finset (Fin n)) (q : List (Fin n)) :
    q ∈ perms K ↔ q.Nodup ∧ q.toFinset = K := by
  simp only [perms, Finset.mem_filter, mem_NL_iff]
  constructor
  · rintro ⟨⟨hnd, hK⟩, hlen⟩
    refine ⟨hnd, Finset.eq_of_subset_of_card_le (fun x hx => hK x (List.mem_toFinset.mp hx)) ?_⟩
    rw [List.toFinset_card_of_nodup hnd, hlen]
  · rintro ⟨hnd, rfl⟩
    exact ⟨⟨hnd, fun x hx => List.mem_toFinset.mpr hx⟩, (List.toFinset_card_of_nodup hnd).symm⟩

theorem length_of_mem_perms {K : Finset (Fin n)} {q : List (Fin n)} (hq : q ∈ perms K) :
    q.length = K.card := by
  obtain ⟨hnd, rfl⟩ := (mem_perms K q).mp hq
  exact (List.toFinset_card_of_nodup hnd).symm

/-- First-letter decomposition of the arrangements of a nonempty set. -/
theorem sum_perms_cons {M : Type*} [AddCommMonoid M] (K : Finset (Fin n)) (hK : K.Nonempty)
    (f : List (Fin n) → M) :
    ∑ q ∈ perms K, f q = ∑ c ∈ K, ∑ q ∈ perms (K.erase c), f (c :: q) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨c, q⟩ hx
    simp only [Finset.mem_sigma, mem_perms] at hx ⊢
    obtain ⟨hc, hnd, hq⟩ := hx
    have hcq : c ∉ q := by
      intro h
      have h' := List.mem_toFinset.mpr h
      rw [hq] at h'
      simp at h'
    refine ⟨List.nodup_cons.mpr ⟨hcq, hnd⟩, ?_⟩
    rw [List.toFinset_cons, hq, Finset.insert_erase hc]
  · rintro ⟨c, q⟩ _ ⟨d, q'⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro q hq
    rw [mem_perms] at hq
    obtain ⟨hnd, hK'⟩ := hq
    cases q with
    | nil =>
      subst hK'
      simp at hK
    | cons c q =>
      refine ⟨⟨c, q⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, mem_perms]
      have hcq := List.nodup_cons.mp hnd
      refine ⟨hK' ▸ by simp, hcq.2, ?_⟩
      rw [← hK', List.toFinset_cons, Finset.erase_insert (by simpa using hcq.1)]

theorem sum_perms_reverse {M : Type*} [AddCommMonoid M] (K : Finset (Fin n))
    (f : List (Fin n) → M) : ∑ q ∈ perms K, f q.reverse = ∑ q ∈ perms K, f q :=
  Finset.sum_nbij' List.reverse List.reverse (by simp [mem_perms]) (by simp [mem_perms])
    (by simp) (by simp) (by simp)

/-- Last-letter decomposition of the arrangements of a nonempty set. -/
theorem sum_perms_concat {M : Type*} [AddCommMonoid M] (K : Finset (Fin n)) (hK : K.Nonempty)
    (f : List (Fin n) → M) :
    ∑ q ∈ perms K, f q = ∑ c ∈ K, ∑ q ∈ perms (K.erase c), f (q ++ [c]) := by
  rw [← sum_perms_reverse K f, sum_perms_cons K hK]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_perms_reverse (K.erase c) (fun q => f (q ++ [c]))]
  simp

/-- Rotation by `r ≤ |K|` permutes the arrangements of `K`. -/
theorem sum_perms_rotate {M : Type*} [AddCommMonoid M] (K : Finset (Fin n)) (r : ℕ)
    (hr : r ≤ K.card) (f : List (Fin n) → M) :
    ∑ q ∈ perms K, f (q.rotate r) = ∑ q ∈ perms K, f q := by
  refine Finset.sum_nbij' (fun q => q.rotate r) (fun q => q.rotate (K.card - r)) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro q hq
    have hq' := (mem_perms K q).mp hq
    exact (mem_perms K _).mpr ⟨List.nodup_rotate.mpr hq'.1,
      (List.toFinset_eq_of_perm _ _ (List.rotate_perm q r)).trans hq'.2⟩
  · intro q hq
    have hq' := (mem_perms K q).mp hq
    exact (mem_perms K _).mpr ⟨List.nodup_rotate.mpr hq'.1,
      (List.toFinset_eq_of_perm _ _ (List.rotate_perm q _)).trans hq'.2⟩
  · intro q hq
    rw [List.rotate_rotate, Nat.add_sub_cancel' hr, ← length_of_mem_perms hq, List.rotate_length]
  · intro q hq
    rw [List.rotate_rotate, Nat.sub_add_cancel hr, ← length_of_mem_perms hq, List.rotate_length]

end FKAlg

/-! ### The cyclic identity and its consequences -/

namespace FKAlg

/-- The cyclic identity: `Σ_r x_j(u rotated by r) · [j u_r] = 0` for distinct `j, u₁, …, u_m`. -/
theorem cyclic_sum (R : Type*) [CommRing R] {n : ℕ} (j : Fin n) (u : List (Fin n))
    (hu : (j :: u).Nodup) :
    ∑ r : Fin u.length, xRow R j (u.rotate r) * br R j (u.get r) = 0 := by
  have h : ∀ r : Fin u.length, xRow R j (u.rotate r) * br R j (u.get r) =
      xRow R j (u.drop r) * xRow R j (u.take (r + 1)) := by
    intro r
    rw [List.rotate_eq_drop_append_take r.2.le, xRow_append, mul_assoc, ← xRow_singleton,
      ← xRow_append, List.get_eq_getElem, ← List.concat_eq_append, List.take_concat_get]
  rw [Finset.sum_congr rfl (fun r _ => h r),
    Fin.sum_univ_eq_sum_range (fun r => xRow R j (u.drop r) * xRow R j (u.take (r + 1)))]
  exact cycSum_eq_zero R j _ u rfl hu

/-- The arrangements of a set `B ∋ m` are the rotations of the arrangements that start with `m`:
`(q, r) ↦ q` rotated by `r` is a bijection onto `perms B` from the pairs of an arrangement `q`
starting with `m` and `r < |B|`. -/
theorem sum_perms_eq_sum_rotate {M : Type*} [AddCommMonoid M] {n : ℕ} (B : Finset (Fin n))
    {m : Fin n} (hm : m ∈ B) (F : List (Fin n) → M) :
    ∑ q ∈ perms B, F q =
      ∑ q ∈ (perms B).filter (fun q => q.head? = some m), ∑ r ∈ Finset.range B.card,
        F (q.rotate r) := by
  set L := B.card with hL
  have hLpos : 0 < L := Finset.card_pos.mpr ⟨m, hm⟩
  have hrot : ∀ q ∈ perms B, ∀ r, q.rotate r ∈ perms B := by
    intro q hq r
    have hq' := (mem_perms B q).mp hq
    exact (mem_perms B _).mpr ⟨List.nodup_rotate.mpr hq'.1,
      (List.toFinset_eq_of_perm _ _ (List.rotate_perm q r)).trans hq'.2⟩
  have hmem : ∀ q ∈ perms B, m ∈ q := fun q hq =>
    List.mem_toFinset.mp (((mem_perms B q).mp hq).2 ▸ hm)
  have hmod : ∀ r, r < L → (r + (L - r) % L) % L = 0 := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp
    · rw [Nat.mod_eq_of_lt (by omega : L - r < L), Nat.add_sub_cancel' hr.le, Nat.mod_self]
  have hrot0 : ∀ q ∈ perms B, ∀ r, r < L → (q.rotate r).rotate ((L - r) % L) = q := by
    intro q hq r hr
    rw [List.rotate_rotate, ← List.rotate_mod, length_of_mem_perms hq, ← hL, hmod r hr,
      List.rotate_zero]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => x.1.rotate x.2)
    (fun p => (p.rotate (p.idxOf m), (L - p.idxOf m) % L)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨q, r⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter] at hx
    exact hrot q hx.1.1 r
  · intro p hp
    have hi : p.idxOf m < L := by
      rw [hL, ← length_of_mem_perms hp]; exact List.idxOf_lt_length_of_mem (hmem p hp)
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨hrot p hp _, ?_⟩, Nat.mod_lt _ hLpos⟩
    rw [List.head?_rotate (by rw [length_of_mem_perms hp]; exact hi)]
    exact List.getElem?_idxOf (hmem p hp)
  · rintro ⟨q, r⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hq, hhead⟩, hr⟩ := hx
    have hlen : (q.rotate r).length = L := by rw [List.length_rotate, length_of_mem_perms hq]
    have hidx : (q.rotate r).idxOf m = (L - r) % L := by
      have hlt : (L - r) % L < (q.rotate r).length := by rw [hlen]; exact Nat.mod_lt _ hLpos
      have hget : (q.rotate r)[(L - r) % L]'hlt = m := by
        rw [List.getElem_rotate]
        have h0 : ((L - r) % L + r) % q.length = 0 := by
          rw [length_of_mem_perms hq, ← hL, Nat.add_comm]; exact hmod r hr
        have hq0 : 0 < q.length := by rw [length_of_mem_perms hq]; exact hLpos
        simp only [h0]
        cases q with
        | nil => simp at hq0
        | cons a q => simpa using hhead
      rw [← hget]
      exact List.Nodup.idxOf_getElem (List.nodup_rotate.mpr ((mem_perms B q).mp hq).1) _ _
    simp only [hidx, Prod.mk.injEq]
    refine ⟨hrot0 q hq r hr, ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp
    · rw [Nat.mod_eq_of_lt (by omega : L - r < L), Nat.sub_sub_self hr.le, Nat.mod_eq_of_lt hr]
  · intro p hp
    have hi : p.idxOf m < L := by
      rw [hL, ← length_of_mem_perms hp]; exact List.idxOf_lt_length_of_mem (hmem p hp)
    exact hrot0 p hp _ hi

/-- For a finite set `B ∌ j`, the sum of `x_j(q) · [j q₁]` over the arrangements `q` of `B`
vanishes. The proof splits the arrangements into rotation classes (`sum_perms_eq_sum_rotate`), and
the sum over each class vanishes by `cyclic_sum`. -/
theorem headRepeat_sum (R : Type*) [CommRing R] {n : ℕ} (j : Fin n)
    (B : Finset (Fin n)) (hj : j ∉ B) :
    ∑ q ∈ (NL B).filter (fun q => q.length = B.card), xRow R j q * br R j (q.headD j) = 0 := by
  change ∑ q ∈ perms B, xRow R j q * br R j (q.headD j) = 0
  set F : List (Fin n) → FKAlg R n := fun q => xRow R j q * br R j (q.headD j) with hF
  change ∑ q ∈ perms B, F q = 0
  rcases B.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · refine Finset.sum_eq_zero fun q hq => ?_
    have hl : q = [] := List.length_eq_zero_iff.mp (by simpa using length_of_mem_perms hq)
    simp [hF, hl, br_self]
  -- every rotation-orbit sum vanishes (`cyclic_sum`)
  have horbit : ∀ q ∈ perms B, ∑ r ∈ Finset.range B.card, F (q.rotate r) = 0 := by
    intro q hq
    have hq' := (mem_perms B q).mp hq
    have hjq : j ∉ q := fun h => hj (hq'.2 ▸ List.mem_toFinset.mpr h)
    rw [← length_of_mem_perms hq, ← Fin.sum_univ_eq_sum_range (fun r => F (q.rotate r))]
    rw [← cyclic_sum R j q (List.nodup_cons.mpr ⟨hjq, hq'.1⟩)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hF, List.headD_eq_head?_getD, List.head?_rotate r.2, List.get_eq_getElem,
      List.getElem?_eq_getElem r.2, Option.getD_some]
  rw [sum_perms_eq_sum_rotate B hm F]
  exact Finset.sum_eq_zero fun q hq => horbit q (Finset.mem_filter.mp hq).1

/-- `(Σ_{s ∈ B} [j s]) · Σ_q x_j(q) = 0`, where `q` runs over the arrangements of a finite set
`B ∌ j`. -/
theorem rowSum_mul_sum_NL (K : Type*) [CommRing K] {n : ℕ} (j : Fin n)
    (B : Finset (Fin n)) (hj : j ∉ B) :
    (∑ s ∈ B, br K j s) * ∑ q ∈ (NL B).filter (fun q => q.length = B.card), xRow K j q = 0 := by
  change (∑ s ∈ B, br K j s) * ∑ q ∈ perms B, xRow K j q = 0
  induction B using Finset.strongInduction with
  | H B ih =>
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  rw [sum_perms_concat B hB, Finset.mul_sum]
  have hterm : ∀ c ∈ B, (∑ s ∈ B, br K j s) * ∑ q ∈ perms (B.erase c), xRow K j (q ++ [c]) =
      ((∑ s ∈ B.erase c, br K j s) * ∑ q ∈ perms (B.erase c), xRow K j q) * br K j c +
        ∑ q ∈ perms (B.erase c), xRow K j (c :: q) * br K j ((c :: q).headD j) := by
    intro c hc
    have e1 : ∑ q ∈ perms (B.erase c), xRow K j (q ++ [c]) =
        (∑ q ∈ perms (B.erase c), xRow K j q) * br K j c := by
      rw [Finset.sum_mul]
      simp [xRow_append]
    have e2 : ∑ q ∈ perms (B.erase c), xRow K j (c :: q) * br K j ((c :: q).headD j) =
        br K j c * (∑ q ∈ perms (B.erase c), xRow K j q) * br K j c := by
      rw [Finset.mul_sum, Finset.sum_mul]
      simp [mul_assoc]
    rw [e1, e2, ← Finset.add_sum_erase B _ hc]
    noncomm_ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have h1 : ∑ c ∈ B, ((∑ s ∈ B.erase c, br K j s) * ∑ q ∈ perms (B.erase c), xRow K j q) *
      br K j c = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [ih (B.erase c) (Finset.erase_ssubset hc) (fun h => hj (Finset.mem_of_mem_erase h)),
      zero_mul]
  rw [h1, zero_add, ← sum_perms_cons B hB (fun q => xRow K j q * br K j (q.headD j))]
  exact headRepeat_sum K j B hj

/-- For `j ∉ A`, `Σ_{|q| = r+1} x_j(q) = (Σ_{s ∈ A} [j s]) · Σ_{|q| = r} x_j(q)`, the sums over
`q ∈ NL(A)`. This is the case `ρ = []` of `theoremT`. -/
theorem single_row_pieri (K : Type*) [CommRing K] {n : ℕ} (j : Fin n)
    (A : Finset (Fin n)) (hj : j ∉ A) (r : ℕ) :
    ∑ q ∈ (NL A).filter (fun q => q.length = r + 1), xRow K j q =
      (∑ s ∈ A, br K j s) * ∑ q ∈ (NL A).filter (fun q => q.length = r), xRow K j q := by
  rw [Finset.mul_sum]
  have hsplit : ∀ q ∈ (NL A).filter (fun q => q.length = r),
      (∑ s ∈ A, br K j s) * xRow K j q =
        ∑ s ∈ A \ q.toFinset, xRow K j (s :: q) + (∑ s ∈ q.toFinset, br K j s) * xRow K j q := by
    intro q hq
    have hsub : q.toFinset ⊆ A := by
      intro x hx
      exact ((mem_NL_iff A q).mp (Finset.mem_filter.mp hq).1).2 x (List.mem_toFinset.mp hx)
    rw [← Finset.sum_sdiff hsub, add_mul, Finset.sum_mul]
    simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- the terms with a repeated second index vanish (`rowSum_mul_sum_NL`)
  have h2 : ∑ q ∈ (NL A).filter (fun q => q.length = r),
      (∑ s ∈ q.toFinset, br K j s) * xRow K j q = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q => q.toFinset) (t := A.powersetCard r)]
    · refine Finset.sum_eq_zero fun B hB => ?_
      rw [Finset.mem_powersetCard] at hB
      have hfilt : ((NL A).filter (fun q => q.length = r)).filter (fun q => q.toFinset = B) =
          perms B := by
        ext q
        simp only [Finset.mem_filter, mem_NL_iff, mem_perms]
        constructor
        · rintro ⟨⟨⟨hnd, -⟩, -⟩, hB'⟩
          exact ⟨hnd, hB'⟩
        · rintro ⟨hnd, rfl⟩
          refine ⟨⟨⟨hnd, fun x hx => hB.1 (List.mem_toFinset.mpr hx)⟩, ?_⟩, rfl⟩
          rw [← hB.2, List.toFinset_card_of_nodup hnd]
      rw [hfilt, Finset.sum_congr rfl (fun q hq => by rw [((mem_perms B q).mp hq).2]),
        ← Finset.mul_sum]
      exact rowSum_mul_sum_NL K j B (fun h => hj (hB.1 h))
    · intro q hq
      obtain ⟨⟨hnd, hA⟩, hlen⟩ := Finset.mem_filter.mp hq |>.imp_left (mem_NL_iff A q).mp
      rw [Finset.mem_powersetCard]
      exact ⟨fun x hx => hA x (List.mem_toFinset.mp hx), by
        rw [List.toFinset_card_of_nodup hnd, hlen]⟩
  rw [h2, add_zero, Finset.sum_sigma']
  -- the terms with a new second index are the lists of length `r + 1`
  refine Finset.sum_nbij' (fun q => ⟨q.tail, q.headD j⟩) (fun x => x.2 :: x.1) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, mem_NL_iff] at hq
    obtain ⟨⟨hnd, hA⟩, hlen⟩ := hq
    cases q with
    | nil => simp at hlen
    | cons c q =>
      simp only [List.nodup_cons] at hnd
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_NL_iff, List.tail_cons,
        List.headD_cons, Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨⟨⟨hnd.2, fun x hx => hA x (List.mem_cons_of_mem c hx)⟩, by simpa using hlen⟩,
        hA c List.mem_cons_self, hnd.1⟩
  · rintro ⟨q, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_NL_iff, Finset.mem_sdiff,
      List.mem_toFinset] at hx
    obtain ⟨⟨⟨hnd, hA⟩, hlen⟩, hs, hsq⟩ := hx
    simp only [Finset.mem_filter, mem_NL_iff, List.nodup_cons, List.mem_cons, List.length_cons]
    refine ⟨⟨⟨hsq, hnd⟩, ?_⟩, by rw [hlen]⟩
    rintro x (rfl | hx)
    · exact hs
    · exact hA x hx
  · intro q hq
    simp only [Finset.mem_filter] at hq
    cases q with
    | nil => simp at hq
    | cons c q => rfl
  · rintro ⟨q, s⟩ _
    rfl
  · intro q hq
    simp only [Finset.mem_filter] at hq
    cases q with
    | nil => simp at hq
    | cons c q => rfl
end FKAlg

end FKNonneg

