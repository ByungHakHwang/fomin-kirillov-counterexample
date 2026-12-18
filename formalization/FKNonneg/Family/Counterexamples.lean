import FKNonneg.Family.Theorem
import FKNonneg.Family.Conjugate
import FKNonneg.Schubert.Grassmannian

/-!
# The cases of Theorem 1.3 and Corollary 5.10(a) are counterexamples

For `a ≥ b ≥ 1`, `2 ≤ k < n` and `a ≤ n - k`, there is a Grassmannian permutation `w` with descent
at `k` and shape `(a, b)`, and `𝔖_w(θ) = s_{(a,b)}(θ_1, …, θ_k)` by Macdonald's formula
[Mac91, (4.8)] (paragraph before Theorem 1.3). Hence each case of Theorem 1.3
(`family_counterexample`) and of Corollary 5.10(a) (`conjugate_counterexample`, sentence after
Corollary 5.10) is a counterexample to Conjecture 1.1 as Fomin and Kirillov state it, with
nonnegative integer coefficients.
-/

open MvPolynomial

namespace FKNonneg

/-! ### Auxiliary lemmas

Explicit Grassmannian permutations of shapes `(a, b)` and `(2^b, 1^{a-b})`, and
`𝔖_w(θ) = s_{λ(w)}(θ_1, …, θ_k)` for `w` Grassmannian with descent at `k` [Mac91, (4.8)]. -/

namespace CexAux

variable {n k : ℕ}

/-- A permutation increasing on `[0, k)` and on `[k, n)`, with a descent at `k`, is
Grassmannian with descent at `k`. -/
theorem isGrassmannian_of_mono (w : Equiv.Perm (Fin n)) (hk1 : 1 ≤ k) (hkn : k < n)
    (h1 : ∀ i j : Fin n, i < j → (j : ℕ) < k → w i < w j)
    (h2 : ∀ i j : Fin n, k ≤ (i : ℕ) → i < j → w i < w j)
    (h3 : w ⟨k, hkn⟩ < w ⟨k - 1, by omega⟩) : IsGrassmannian w k := by
  intro i j hij
  constructor
  · intro hlt
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hlt (not_lt.mpr (h1 i j (Fin.lt_def.mpr (by omega)) h).le)
    · exact absurd hlt (not_lt.mpr (h2 i j (by omega) (Fin.lt_def.mpr (by omega))).le)
  · intro hjk
    have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by simp only; omega)
    have hj : j = ⟨k, hkn⟩ := Fin.ext hjk
    calc w j = w ⟨k, hkn⟩ := congrArg w hj
      _ < w ⟨k - 1, by omega⟩ := h3
      _ = w i := congrArg w hi.symm

/-- The code of a Grassmannian permutation at a position `i < k` is `w i - i`. -/
theorem code_add_of_lt {w : Equiv.Perm (Fin n)} (hw : IsGrassmannian w k) {i : Fin n}
    (hi : (i : ℕ) < k) : code w i + i = w i := by
  classical
  have hA : (Finset.univ.filter fun j : Fin n => w j < w i).card = (w i : ℕ) := by
    have : (Finset.univ.filter fun j : Fin n => w j < w i) =
        (Finset.univ.filter fun v : Fin n => (v : ℕ) < (w i : ℕ)).map w.symm.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro h
        exact ⟨w j, Fin.lt_def.mp h, by simp⟩
      · rintro ⟨v, hv, rfl⟩
        rw [Equiv.apply_symm_apply]
        exact Fin.lt_def.mpr hv
    rw [this, Finset.card_map, Fin.card_filter_val_lt]
    omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun j : Fin n => w j < w i) (fun j : Fin n => j < i)
  rw [Finset.filter_filter, Finset.filter_filter, hA] at hsplit
  have hlow : (Finset.univ.filter fun j : Fin n => w j < w i ∧ j < i) =
      Finset.univ.filter fun j : Fin n => (j : ℕ) < (i : ℕ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩
      exact Fin.lt_def.mp h
    · intro h
      exact ⟨Grass.grass_lt hw (Fin.lt_def.mpr h) (Or.inl hi), Fin.lt_def.mpr h⟩
  have hhigh : (Finset.univ.filter fun j : Fin n => w j < w i ∧ ¬ j < i) =
      Finset.univ.filter fun j : Fin n => i < j ∧ w j < w i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rcases lt_or_eq_of_le (not_lt.mp h2) with h | h
      · exact h
      · subst h
        exact absurd h1 (lt_irrefl _)
    · rintro ⟨h1, h2⟩
      exact ⟨h2, not_lt.mpr h1.le⟩
  rw [hlow, hhigh, Fin.card_filter_val_lt] at hsplit
  unfold code
  have : min n (i : ℕ) = i := by omega
  omega

/-- A list given by three blocks of constant values. -/
theorem ofFn_eq_blocks {k : ℕ} (p q x y : ℕ) (hpq : p + q ≤ k) (f : Fin k → ℕ)
    (hf : ∀ j : Fin k, f j = if (j : ℕ) < p then x else if (j : ℕ) < p + q then y else 0) :
    List.ofFn f = List.replicate p x ++ List.replicate q y ++ List.replicate (k - p - q) 0 := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  rw [List.getElem_ofFn, hf]
  simp only [List.getElem_append, List.length_append, List.length_replicate,
    List.getElem_replicate]
  split_ifs <;> omega

/-- The shape of a Grassmannian permutation whose code, read from position `k - 1` downwards, is
`p` copies of `x`, then `q` copies of `y`, then zeros. -/
theorem shape_parts_of_blocks {w : Equiv.Perm (Fin n)} (hw : IsGrassmannian w k) (hk : k ≤ n)
    (p q x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (hpq : p + q ≤ k)
    (hc : ∀ (j : ℕ) (hj : j < k), code w ⟨k - 1 - j, by omega⟩ =
      if j < p then x else if j < p + q then y else 0) :
    (shape w).parts = Multiset.replicate p x + Multiset.replicate q y := by
  rw [Grass.parts_shape hw hk, ofFn_eq_blocks p q x y hpq _ (fun j => by
    rw [← hc j j.2]; rfl)]
  rw [List.filter_append, List.filter_append]
  have h0 : (List.replicate (k - p - q) 0).filter (fun t => decide (t ≠ 0)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    rw [List.eq_of_mem_replicate ht]
    simp
  have hxl : (List.replicate p x).filter (fun t => decide (t ≠ 0)) = List.replicate p x := by
    rw [List.filter_eq_self]
    intro t ht
    rw [List.eq_of_mem_replicate ht]
    simpa using hx
  have hyl : (List.replicate q y).filter (fun t => decide (t ≠ 0)) = List.replicate q y := by
    rw [List.filter_eq_self]
    intro t ht
    rw [List.eq_of_mem_replicate ht]
    simpa using hy
  rw [h0, hxl, hyl, List.append_nil, ← Multiset.coe_add, Multiset.coe_replicate,
    Multiset.coe_replicate]

/-- `𝔖_w(θ) = s_{λ(w)}(θ_1, …, θ_k)` for `w` Grassmannian with descent at `k`, by Macdonald's
formula [Mac91, (4.8)]. -/
theorem schubertTheta_eq_schurTheta_shape (R : Type*) [CommRing R] {w : Equiv.Perm (Fin n)}
    (hw : IsGrassmannian w k) (hk : k ≤ n) :
    schubertTheta R w = FKAlg.schurTheta R n k (shape w) := by
  rw [schubertTheta, schubertPoly_grassmannian R w k hk hw, FKAlg.thetaEval,
    FKAlg.evalTheta_rename]
  rfl

/-- `s_μ(θ_1, …, θ_k)` depends only on the parts of `μ`. -/
theorem schurTheta_congr_parts (R : Type*) [CommRing R] (n k : ℕ) {m m' : ℕ}
    (μ : m.Partition) (ν : m'.Partition) (h : μ.parts = ν.parts) :
    FKAlg.schurTheta R n k μ = FKAlg.schurTheta R n k ν := by
  have hm : m = m' := by rw [← μ.parts_sum, ← ν.parts_sum, h]
  subst hm
  rw [Nat.Partition.ext h]

/-! ### The two-row Grassmannian permutation -/

/-- One-line values (0-based) of the Grassmannian permutation with descent at `k` and shape
`(a, b)`: code `(0, …, 0, b, a, 0, …)`. -/
def twoRowFun (a b k i : ℕ) : ℕ :=
  if i + 2 < k then i else if i + 2 = k then i + b else if i + 1 = k then i + a
  else if i < k + b then i - 2 else if i < k + a then i - 1 else i

section TwoRow

variable {a b : ℕ} (hba : b ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) (hkn : k < n) (ha : a ≤ n - k)

include hba hb hk hkn ha in
theorem twoRowFun_lt {i : ℕ} (hi : i < n) : twoRowFun a b k i < n := by
  unfold twoRowFun; split_ifs <;> omega

include hba hb hk hkn ha in
theorem twoRowFun_injective : Function.Injective
    (fun i : Fin n => (⟨twoRowFun a b k i, twoRowFun_lt hba hb hk hkn ha i.2⟩ : Fin n)) := by
  intro i j h
  simp only [Fin.mk.injEq] at h
  have hi := i.2
  have hj := j.2
  ext
  unfold twoRowFun at h
  split_ifs at h <;> omega

/-- The Grassmannian permutation with descent at `k` and shape `(a, b)`. -/
noncomputable def twoRowPerm : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (twoRowFun_injective hba hb hk hkn ha))

theorem val_twoRowPerm (i : Fin n) :
    ((twoRowPerm hba hb hk hkn ha i : Fin n) : ℕ) = twoRowFun a b k i := rfl

theorem twoRowPerm_grass : IsGrassmannian (twoRowPerm hba hb hk hkn ha) k := by
  apply isGrassmannian_of_mono _ (by omega) hkn
  · intro i j hij hj
    rw [Fin.lt_def, val_twoRowPerm, val_twoRowPerm]
    rw [Fin.lt_def] at hij
    unfold twoRowFun
    split_ifs <;> omega
  · intro i j hi hij
    rw [Fin.lt_def, val_twoRowPerm, val_twoRowPerm]
    rw [Fin.lt_def] at hij
    have := j.2
    unfold twoRowFun
    split_ifs <;> omega
  · rw [Fin.lt_def, val_twoRowPerm, val_twoRowPerm]
    unfold twoRowFun
    simp only
    split_ifs <;> omega

theorem twoRowPerm_shape : (shape (twoRowPerm hba hb hk hkn ha)).parts = (twoRow a b).parts := by
  rw [shape_parts_of_blocks (twoRowPerm_grass hba hb hk hkn ha) hkn.le 1 1 a b (by omega)
    (by omega) (by omega)]
  · simp [twoRow, Nat.Partition.ofSums, Multiset.filter_singleton, show a ≠ 0 by omega,
      show b ≠ 0 by omega]
  · intro j hj
    have := code_add_of_lt (twoRowPerm_grass hba hb hk hkn ha) (i := ⟨k - 1 - j, by omega⟩)
      (by simp only; omega)
    rw [val_twoRowPerm] at this
    simp only at this
    unfold twoRowFun at this
    split_ifs at this ⊢ <;> omega

end TwoRow

/-! ### The two-column Grassmannian permutation -/

/-- One-line values (0-based) of the Grassmannian permutation with descent at `k` and shape
`(2^b, 1^(a-b))`: code `(0, …, 0, 1^(a-b), 2^b, 0, …)`. -/
def twoColFun (a b k i : ℕ) : ℕ :=
  if i + a < k then i else if i + b < k then i + 1 else if i < k then i + 2
  else if i = k then k - a else if i = k + 1 then k - b + 1 else i

section TwoCol

variable {a b : ℕ} (hba : b ≤ a) (hb : 1 ≤ b) (hak : a ≤ k) (hkn : k + 2 ≤ n)

include hba hb hak hkn in
theorem twoColFun_lt {i : ℕ} (hi : i < n) : twoColFun a b k i < n := by
  unfold twoColFun; split_ifs <;> omega

include hba hb hak hkn in
theorem twoColFun_injective : Function.Injective
    (fun i : Fin n => (⟨twoColFun a b k i, twoColFun_lt hba hb hak hkn i.2⟩ : Fin n)) := by
  intro i j h
  simp only [Fin.mk.injEq] at h
  have hi := i.2
  have hj := j.2
  ext
  unfold twoColFun at h
  split_ifs at h <;> omega

/-- The Grassmannian permutation with descent at `k` and shape `(2^b, 1^(a-b))`. -/
noncomputable def twoColPerm : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (twoColFun_injective hba hb hak hkn))

theorem val_twoColPerm (i : Fin n) :
    ((twoColPerm hba hb hak hkn i : Fin n) : ℕ) = twoColFun a b k i := rfl

theorem twoColPerm_grass : IsGrassmannian (twoColPerm hba hb hak hkn) k := by
  apply isGrassmannian_of_mono _ (by omega) (by omega)
  · intro i j hij hj
    rw [Fin.lt_def, val_twoColPerm, val_twoColPerm]
    rw [Fin.lt_def] at hij
    unfold twoColFun
    split_ifs <;> omega
  · intro i j hi hij
    rw [Fin.lt_def, val_twoColPerm, val_twoColPerm]
    rw [Fin.lt_def] at hij
    have := j.2
    unfold twoColFun
    split_ifs <;> omega
  · rw [Fin.lt_def, val_twoColPerm, val_twoColPerm]
    unfold twoColFun
    simp only
    split_ifs <;> omega

theorem twoColPerm_shape :
    (shape (twoColPerm hba hb hak hkn)).parts = (twoCol a b hba).parts := by
  rw [shape_parts_of_blocks (twoColPerm_grass hba hb hak hkn) (by omega) b (a - b) 2 1
    (by omega) (by omega) (by omega)]
  · symm
    show (Multiset.replicate b 2 + Multiset.replicate (a - b) 1).filter (· ≠ 0) = _
    rw [Multiset.filter_eq_self]
    intro t ht
    rcases Multiset.mem_add.mp ht with h | h <;> rw [Multiset.eq_of_mem_replicate h] <;> omega
  · intro j hj
    have := code_add_of_lt (twoColPerm_grass hba hb hak hkn) (i := ⟨k - 1 - j, by omega⟩)
      (by simp only; omega)
    rw [val_twoColPerm] at this
    simp only at this
    unfold twoColFun at this
    split_ifs at this ⊢ <;> omega

end TwoCol

/-- If `𝔖_w(θ) ∉ E_n⁺` over `ℚ`, then `𝔖_w(θ)` over `ℤ` is not a nonnegative integer combination
of monomials. -/
theorem schubertTheta_int_not_mem {n : ℕ} {w : Equiv.Perm (Fin n)}
    (h : schubertTheta ℚ w ∉ Eplus ℚ n) : schubertTheta ℤ w ∉ EplusNat ℤ n := by
  intro hZ
  have := FKAlg.map_mem_Eplus_of_mem_EplusNat ℚ hZ
  rw [schubertTheta_map] at this
  exact h this

end CexAux

/-! ### Counterexamples to Conjecture 1.1 -/

open FKAlg in
/-- The paragraph before Theorem 1.3: for `a ≥ b ≥ 1`, `2 ≤ k < n` and `a ≤ n - k`, a Grassmannian
permutation `w` with descent at `k` and shape `(a, b)` exists, and every such `w` satisfies
`𝔖_w(θ) = s_{(a,b)}(θ_1, …, θ_k)`. -/
theorem schurTheta_twoRow_eq_schubertTheta (R : Type*) [CommRing R] (a b k n : ℕ) (hba : b ≤ a)
    (hb : 1 ≤ b) (hk : 2 ≤ k) (hkn : k < n) (ha : a ≤ n - k) :
    (∃ w : Equiv.Perm (Fin n), IsGrassmannian w k ∧ (shape w).parts = (twoRow a b).parts) ∧
      ∀ w : Equiv.Perm (Fin n), IsGrassmannian w k → (shape w).parts = (twoRow a b).parts →
        schubertTheta R w = schurTheta R n k (twoRow a b) :=
  ⟨⟨CexAux.twoRowPerm hba hb hk hkn ha, CexAux.twoRowPerm_grass hba hb hk hkn ha,
      CexAux.twoRowPerm_shape hba hb hk hkn ha⟩,
    fun _ hw hsh => (CexAux.schubertTheta_eq_schurTheta_shape R hw hkn.le).trans
      (CexAux.schurTheta_congr_parts R n k _ _ hsh)⟩

open FKAlg in
/-- Each case of Theorem 1.3 is a counterexample to Conjecture 1.1: `s_{(a,b)}(θ_1, …, θ_k)` is
`𝔖_w(θ)` for a Grassmannian `w`, and `𝔖_w(θ)` over `ℤ` is not a nonnegative integer combination of
monomials. -/
theorem family_counterexample (a b k n : ℕ) (hba : b ≤ a) (hb : 4 ≤ b) (hk : 3 ≤ k)
    (hn : k + a + b ≤ n + 3) :
    ∃ w : Equiv.Perm (Fin n), IsGrassmannian w k ∧ (shape w).parts = (twoRow a b).parts ∧
      schubertTheta ℚ w = schurTheta ℚ n k (twoRow a b) ∧ schubertTheta ℤ w ∉ EplusNat ℤ n := by
  have hlt := thm_family_a_lt a b k n hba hb hk hn
  obtain ⟨⟨w, hw, hsh⟩, heq⟩ := schurTheta_twoRow_eq_schubertTheta ℚ a b k n hba (by omega)
    (by omega) (by omega) hlt.le
  have hQ : schubertTheta ℚ w = schurTheta ℚ n k (twoRow a b) := heq w hw hsh
  refine ⟨w, hw, hsh, hQ, CexAux.schubertTheta_int_not_mem ?_⟩
  rw [hQ]
  exact thm_family a b k n hba hb hk hn

open FKAlg in
/-- The sentence after Corollary 5.10: each case of Corollary 5.10(a) is a counterexample to
Conjecture 1.1. -/
theorem conjugate_counterexample (a b k n : ℕ) (hba : b ≤ a) (hb : 4 ≤ b) (hk : a + b ≤ k + 3)
    (hn : k + 3 ≤ n) :
    ∃ w : Equiv.Perm (Fin n), IsGrassmannian w k ∧ (shape w).parts = (twoCol a b hba).parts ∧
      schubertTheta ℚ w = schurTheta ℚ n k (twoCol a b hba) ∧
        schubertTheta ℤ w ∉ EplusNat ℤ n := by
  have hak : a ≤ k := by omega
  have hkn : k + 2 ≤ n := by omega
  set w := CexAux.twoColPerm hba (by omega : 1 ≤ b) hak hkn
  have hw : IsGrassmannian w k := CexAux.twoColPerm_grass hba (by omega) hak hkn
  have hsh : (shape w).parts = (twoCol a b hba).parts :=
    CexAux.twoColPerm_shape hba (by omega) hak hkn
  have hQ : schubertTheta ℚ w = schurTheta ℚ n k (twoCol a b hba) :=
    (CexAux.schubertTheta_eq_schurTheta_shape ℚ hw (by omega)).trans
      (CexAux.schurTheta_congr_parts ℚ n k _ _ hsh)
  refine ⟨w, hw, hsh, hQ, CexAux.schubertTheta_int_not_mem ?_⟩
  rw [hQ]
  exact cor_conjugate_a a b k n hba hb hk hn

end FKNonneg
