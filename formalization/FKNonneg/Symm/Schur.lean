import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Two-part partitions and the Jacobi–Trudi identity

The partitions `(a, b)` (`twoRow`) and `(2^b, 1^{a-b})` (`twoCol`), which are conjugate
(`twoRow_conjugate`), the Jacobi–Trudi identity (2.2) `s_{(a,b)} = h_a h_b - h_{a+1} h_{b-1}`
(`schurPoly_twoRow`, derived from Tau Ceti's general Jacobi–Trudi identity), and the identity
`s_{(a,b)}(x_1, x_2) = e_2(x_1, x_2)^b h_{a-b}(x_1, x_2)` of Remark 5.8
(`schurPoly_twoRow_fin_two`).
-/

open MvPolynomial

namespace FKNonneg

/-! ### The partitions `(a, b)` and `(2^b, 1^{a-b})` -/

/-- The partition `(a, b)` (a zero part is dropped). -/
def twoRow (a b : ℕ) : Nat.Partition (a + b) :=
  Nat.Partition.ofSums (a + b) {a, b} (by simp)

/-- The partition `(2^b, 1^{a-b})` for `b ≤ a`. -/
def twoCol (a b : ℕ) (h : b ≤ a) : Nat.Partition (a + b) :=
  Nat.Partition.ofSums (a + b) (Multiset.replicate b 2 + Multiset.replicate (a - b) 1)
    (by simp; omega)

/-! ### Auxiliary lemmas: Young diagrams of `twoRow`, `twoCol`; two-row Jacobi–Trudi -/

namespace SchurAux

/-- The Young diagram of a partition whose parts are a given decreasing list. -/
theorem ofPartition_eq_ofRowLens {n : ℕ} (p : n.Partition) (l : List ℕ) (hl : l.SortedGE)
    (h : (l : Multiset ℕ) = p.parts) :
    YoungDiagram.ofPartition p = YoungDiagram.ofRowLens l hl := by
  have hs : p.parts.sort (· ≥ ·) = l := by
    rw [← h, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hl.pairwise
  unfold YoungDiagram.ofPartition
  congr

theorem mem_ofPartition_iff {n : ℕ} (p : n.Partition) (l : List ℕ) (hl : l.SortedGE)
    (h : (l : Multiset ℕ) = p.parts) (i j : ℕ) :
    (i, j) ∈ YoungDiagram.ofPartition p ↔ ∃ h : i < l.length, j < l[i] := by
  rw [ofPartition_eq_ofRowLens p l hl h, YoungDiagram.mem_ofRowLens]

/-- The cells of the Young diagram of `(a, b)`. -/
theorem mem_twoRow {a b : ℕ} (hba : b ≤ a) (i j : ℕ) :
    (i, j) ∈ YoungDiagram.ofPartition (twoRow a b) ↔ (i = 0 ∧ j < a) ∨ (i = 1 ∧ j < b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [mem_ofPartition_iff (twoRow 0 0) [] List.sortedGE_nil (by decide)]
      simp
    · rw [mem_ofPartition_iff (twoRow a 0) [a] (by simp [List.sortedGE_iff_pairwise])
        (by simp [twoRow, ha.ne'])]
      simp
  · rw [mem_ofPartition_iff (twoRow a b) [a, b] (by simp [List.sortedGE_iff_pairwise, hba])
      (by simp [twoRow, Multiset.filter_singleton, hb.ne', (hb.trans_le hba).ne']; rfl)]
    rcases i with _ | _ | i <;> simp

/-- The cells of the Young diagram of `(2^b, 1^{a-b})`. -/
theorem mem_twoCol {a b : ℕ} (hba : b ≤ a) (i j : ℕ) :
    (i, j) ∈ YoungDiagram.ofPartition (twoCol a b hba) ↔ (j = 0 ∧ i < a) ∨ (j = 1 ∧ i < b) := by
  have hl : (List.replicate b 2 ++ List.replicate (a - b) 1).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    simp [List.pairwise_replicate]
  rw [mem_ofPartition_iff (twoCol a b hba) _ hl (by
    simp only [twoCol, Nat.Partition.ofSums_parts, ← Multiset.coe_add, ← Multiset.coe_replicate]
    rw [Multiset.filter_eq_self.mpr]
    intro x hx
    simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_replicate] at hx
    omega)]
  simp only [List.length_append, List.length_replicate, List.getElem_append,
    List.getElem_replicate]
  constructor
  · rintro ⟨h, hj⟩
    split_ifs at hj <;> omega
  · intro h
    refine ⟨by omega, ?_⟩
    split_ifs <;> omega

theorem transpose_twoRow {a b : ℕ} (hba : b ≤ a) :
    (YoungDiagram.ofPartition (twoRow a b)).transpose =
      YoungDiagram.ofPartition (twoCol a b hba) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    Prod.swap_prod_mk, mem_twoRow hba, mem_twoCol hba]

theorem rowLen_eq_of_mem_iff (μ : YoungDiagram) (i c : ℕ) (h : ∀ j, (i, j) ∈ μ ↔ j < c) :
    μ.rowLen i = c :=
  eq_of_forall_lt_iff fun j => YoungDiagram.mem_iff_lt_rowLen.symm.trans (h j)

theorem rowLen_twoRow_zero {a b : ℕ} (hba : b ≤ a) :
    (YoungDiagram.ofPartition (twoRow a b)).rowLen 0 = a :=
  rowLen_eq_of_mem_iff _ _ _ fun j => by rw [mem_twoRow hba]; omega

theorem rowLen_twoRow_one {a b : ℕ} (hba : b ≤ a) :
    (YoungDiagram.ofPartition (twoRow a b)).rowLen 1 = b :=
  rowLen_eq_of_mem_iff _ _ _ fun j => by rw [mem_twoRow hba]; omega

theorem card_parts_twoRow (a b : ℕ) : (twoRow a b).parts.card ≤ 2 := by
  simp only [twoRow, Nat.Partition.ofSums_parts]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)

/-- The two-row Jacobi–Trudi identity (Tau Ceti's Jacobi–Trudi identity with `r = 2`), valid also
for `b = 0`, with the integer-indexed `h_{b-1}` (`= 0` for `b = 0`). -/
theorem schurPoly_twoRow_hsymmInt (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*)
    [CommRing R] {a b : ℕ} (hba : b ≤ a) :
    TauCeti.schurPoly σ R (twoRow a b) =
      hsymm σ R a * hsymm σ R b - hsymm σ R (a + 1) * TauCeti.hsymmInt σ R ((b : ℤ) - 1) := by
  rw [TauCeti.schurPoly_eq_det_hsymmInt (twoRow a b) (card_parts_twoRow a b), Matrix.det_fin_two]
  simp only [Matrix.of_apply, rowLen_twoRow_zero hba, rowLen_twoRow_one hba, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, add_zero]
  have e1 : ((b : ℤ) - 1 + 1) = (b : ℕ) := by ring
  have e2 : ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, TauCeti.hsymmInt_natCast, TauCeti.hsymmInt_natCast, TauCeti.hsymmInt_natCast]

/-- `h_d` in two variables as a sum of monomials. -/
theorem hsymm_fin_two_eq_sum (R : Type*) [CommRing R] (d : ℕ) :
    hsymm (Fin 2) R d =
      ∑ i ∈ Finset.range (d + 1), (X 0 : MvPolynomial (Fin 2) R) ^ i * X 1 ^ (d - i) := by
  rw [← TauCeti.eval_hsymm_fin_two (R := MvPolynomial (Fin 2) R) X d]
  simp [hsymm, map_sum, map_multiset_prod, Multiset.map_map]

/-- `h_{d+1}(x_1, x_2) = x_1^{d+1} + x_2 h_d(x_1, x_2)`. -/
theorem hsymm_fin_two_succ (R : Type*) [CommRing R] (d : ℕ) :
    hsymm (Fin 2) R (d + 1) =
      (X 0 : MvPolynomial (Fin 2) R) ^ (d + 1) + X 1 * hsymm (Fin 2) R d := by
  rw [hsymm_fin_two_eq_sum, hsymm_fin_two_eq_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero,
    mul_one, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show d + 1 - i = (d - i) + 1 by omega, pow_succ]
  ring

/-- `h_{d+2} = e_1 h_{d+1} - e_2 h_d` in two variables. -/
theorem hsymm_fin_two_rec (R : Type*) [CommRing R] (d : ℕ) :
    hsymm (Fin 2) R (d + 2) =
      ((X 0 : MvPolynomial (Fin 2) R) + X 1) * hsymm (Fin 2) R (d + 1) -
        X 0 * X 1 * hsymm (Fin 2) R d := by
  rw [hsymm_fin_two_succ R (d + 1), hsymm_fin_two_succ R d]
  ring

theorem esymm_fin_two_two (R : Type*) [CommRing R] :
    esymm (Fin 2) R 2 = (X 0 : MvPolynomial (Fin 2) R) * X 1 := by
  rw [esymm, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by decide]
  simp [Fin.prod_univ_two]

/-- `h_{c+1} h_{e+1} - h_{c+2} h_e = (x_1 x_2)^{e+1} h_{c-e}` in two variables, `e ≤ c`. -/
theorem hsymm_fin_two_twoRow (R : Type*) [CommRing R] (e c : ℕ) (hec : e ≤ c) :
    hsymm (Fin 2) R (c + 1) * hsymm (Fin 2) R (e + 1) -
        hsymm (Fin 2) R (c + 2) * hsymm (Fin 2) R e =
      ((X 0 : MvPolynomial (Fin 2) R) * X 1) ^ (e + 1) * hsymm (Fin 2) R (c - e) := by
  induction e generalizing c with
  | zero =>
    have h1 := hsymm_fin_two_succ R 0
    have hr := hsymm_fin_two_rec R c
    simp only [hsymm_zero, zero_add, pow_one, mul_one] at h1 hr ⊢
    rw [Nat.sub_zero, h1, hr]
    ring
  | succ e ih =>
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have ih' := ih c (by omega)
    have hre := hsymm_fin_two_rec R e
    have hrc := hsymm_fin_two_rec R (c + 1)
    rw [show c + 1 - (e + 1) = c - e by omega]
    rw [show c + 1 + 1 = c + 2 by ring, show c + 1 + 2 = c + 3 by ring,
      show e + 1 + 1 = e + 2 by ring]
    rw [show c + 1 + 2 = c + 3 by ring, show c + 1 + 1 = c + 2 by ring] at hrc
    linear_combination (hsymm (Fin 2) R (c + 2)) * hre - hsymm (Fin 2) R (e + 1) * hrc +
      (X 0 * X 1 : MvPolynomial (Fin 2) R) * ih'

end SchurAux

theorem twoRow_conjugate (a b : ℕ) (h : b ≤ a) : (twoRow a b).conjugate = twoCol a b h := by
  ext1
  change ((YoungDiagram.ofPartition (twoRow a b)).transpose.rowLens : Multiset ℕ) = _
  rw [SchurAux.transpose_twoRow h, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.sort_eq]

/-- (2.2): `s_{(a,b)} = h_a h_b - h_{a+1} h_{b-1}` in any number of variables, for `a ≥ b ≥ 1`. -/
theorem schurPoly_twoRow (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    (a b : ℕ) (hba : b ≤ a) (hb : 1 ≤ b) :
    TauCeti.schurPoly σ R (twoRow a b) =
      hsymm σ R a * hsymm σ R b - hsymm σ R (a + 1) * hsymm σ R (b - 1) := by
  rw [SchurAux.schurPoly_twoRow_hsymmInt σ R hba,
    show ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) by omega, TauCeti.hsymmInt_natCast]

/-- Remark 5.8, `k = 2`: `s_{(a,b)}(x_1, x_2) = e_2(x_1, x_2)^b h_{a-b}(x_1, x_2)`. -/
theorem schurPoly_twoRow_fin_two (R : Type*) [CommRing R] (a b : ℕ) (hba : b ≤ a) :
    TauCeti.schurPoly (Fin 2) R (twoRow a b) = esymm (Fin 2) R 2 ^ b * hsymm (Fin 2) R (a - b) := by
  rw [SchurAux.schurPoly_twoRow_hsymmInt (Fin 2) R hba, SchurAux.esymm_fin_two_two]
  rcases b with _ | e
  · rw [TauCeti.hsymmInt_of_neg (by omega)]
    simp
  · obtain ⟨c, rfl⟩ : ∃ c', a = c' + 1 := ⟨a - 1, by omega⟩
    rw [show ((e + 1 : ℕ) : ℤ) - 1 = (e : ℕ) by push_cast; ring, TauCeti.hsymmInt_natCast,
      show c + 1 + 1 = c + 2 by ring, show c + 1 - (e + 1) = c - e by omega]
    exact SchurAux.hsymm_fin_two_twoRow R e c (by omega)

end FKNonneg
