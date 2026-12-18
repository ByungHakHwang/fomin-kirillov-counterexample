import FKNonneg.Vendor.SchubertLift.NilCoxeter

-- Adapted from SchubertLift, `formal/SchubertLift/Schubert/Double.lean` at commit d22d702 (see `CREDITS.md`).

/-!
# From SchubertLift: `Schubert/Double.lean`

* Changes from the source, which was written for Lean v4.33.1: `import Mathlib` replaced
  by narrow imports; the deprecated `if_pos`/`if_neg`/`if_true`/`if_false` replaced by
  `ite_eq_left`/`ite_eq_right`/`ite_true`/`ite_false` (same statements).
  Every declaration, statement and proof is otherwise verbatim.
* References to "the paper" in this file are to SchubertLift's own notes, not to the paper
  formalized in `FKNonneg/Paper.lean`.
-/

/-!
# Double Schubert polynomials

Paper §2.2, 0-based.  The top polynomial is
`P_n(x;y) = ∏_{i+j ≤ n-2} (x_i - y_j)` (indices from 0), and `𝔖_w(x;y) = ∂_{w⁻¹ w₀} P_n(x;y)`
for any `n` with `w ∈ S_n` (stability).  The coefficient sequence `y : ℕ → A` is arbitrary:
this gives `𝔖_w(x;y)` (for `A = ℤ[y]`), `𝔖_w(x;t)`, and the ordinary
`𝔖_w(x) = 𝔖_w(x;0)` uniformly.

Main results: stability, the divided-difference recursion `∂ᵢ 𝔖_w = 𝔖_{w sᵢ}` (or `0`),
the word action `∂_z 𝔖_w = 𝔖_{w z⁻¹}` (or `0`), homogeneity and degree, variable support,
naturality in the coefficient ring, the diagonal vanishing `𝔖_w(y;y) = δ_{w,1}`, and the
coefficient functional `(∂_z 𝔖_w)(y;y) = δ_{z,w}`.
-/

namespace SchubertLift

open MvPolynomial Perm

variable {A : Type*} [CommRing A]

/-! ### Definitions -/

/-- `P_n(x;y) = ∏_{i < n-1} ∏_{j < n-1-i} (x_i - y_j)` (paper eq:double-top). -/
noncomputable def top (n : ℕ) (y : ℕ → A) : Poly A :=
  ∏ i ∈ Finset.range (n - 1), ∏ j ∈ Finset.range (n - 1 - i), (X i - C (y j))

/-- `𝔖_w(x;y)` computed inside `S_n` (paper eq:double-definition). -/
noncomputable def dSchN (n : ℕ) (w : Perm) (y : ℕ → A) : Poly A := ddPerm (w⁻¹ * w0 n) (top n y)

open scoped Classical in
/-- The least `n` with `w ∈ S_n`. -/
noncomputable def bound (w : Perm) : ℕ := Nat.find (exists_mem_Sn w)

/-- The double Schubert polynomial `𝔖_w(x;y)`, an element of `S∞`-stable form. -/
noncomputable def dSch (w : Perm) (y : ℕ → A) : Poly A := dSchN (bound w) w y

/-- The ordinary Schubert polynomial `𝔖_w(x) = 𝔖_w(x;0)`. -/
noncomputable abbrev sch (w : Perm) : Poly A := dSch w (fun _ => 0)

/-! ### Arithmetic helper -/

/-- `(n+1)n/2 = n(n-1)/2 + n`. -/
theorem tri_succ (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [← Finset.sum_range_id, ← Finset.sum_range_id, Finset.sum_range_succ]

/-! ### The top polynomial -/

theorem top_zero (y : ℕ → A) : top 0 y = 1 := by
  simp [top]

theorem top_one (y : ℕ → A) : top 1 y = 1 := by
  simp [top]

theorem top_two (y : ℕ → A) : top 2 y = X 0 - C (y 0) := by
  simp [top]

/-- `P_{n+1} = P_n · ∏_{i+j = n-1} (x_i - y_j)`. -/
theorem top_succ (n : ℕ) (y : ℕ → A) :
    top (n + 1) y = top n y * ∏ i ∈ Finset.range n, (X i - C (y (n - 1 - i))) := by
  cases n with
  | zero => simp [top]
  | succ m =>
    unfold top
    simp only [Nat.add_sub_cancel]
    rw [Finset.prod_range_succ, Finset.prod_range_succ (fun i => X i - C (y (m - i)))]
    have h : ∀ i ∈ Finset.range m, ∏ j ∈ Finset.range (m + 1 - i), (X i - C (y j))
        = (∏ j ∈ Finset.range (m - i), (X i - C (y j))) * (X i - C (y (m - i))) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show m + 1 - i = m - i + 1 by omega, Finset.prod_range_succ]
    rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Nat.add_sub_cancel_left,
      Finset.prod_range_one, Nat.sub_self]
    ring

theorem varsLt_top (n : ℕ) (y : ℕ → A) : VarsLt (top n y) (n - 1) := by
  unfold top
  refine VarsLt.prod fun i hi => VarsLt.prod fun j _ => ?_
  rw [Finset.mem_range] at hi
  exact (varsLt_X hi).sub (varsLt_C _ _)

theorem totalDegree_X_le' (i : ℕ) : (X i : Poly A).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le (Finsupp.single i 1) (1 : A)).trans ?_
  rw [Finsupp.sum_single_index rfl]
  exact le_rfl

theorem totalDegree_X_sub_C_le (i : ℕ) (a : A) : (X i - C a : Poly A).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_X_le' i) (by rw [totalDegree_C]; omega))

theorem totalDegree_top_le (n : ℕ) (y : ℕ → A) : (top n y).totalDegree ≤ n * (n - 1) / 2 := by
  induction n with
  | zero => simp [top_zero]
  | succ n ih =>
    rw [top_succ, tri_succ]
    refine (totalDegree_mul _ _).trans (add_le_add ih ?_)
    refine (totalDegree_finsetProd _ _).trans ?_
    have h : ∑ i ∈ Finset.range n, (X i - C (y (n - 1 - i))).totalDegree
        ≤ ∑ i ∈ Finset.range n, 1 :=
      Finset.sum_le_sum fun i _ => totalDegree_X_sub_C_le i _
    simpa using h

theorem isHomogeneous_top_zero (n : ℕ) :
    IsHomogeneous (top n (fun _ => (0 : A))) (n * (n - 1) / 2) := by
  induction n with
  | zero => simpa [top_zero] using isHomogeneous_one ℕ A
  | succ n ih =>
    rw [top_succ, tri_succ]
    refine ih.mul ?_
    have h : ∀ i ∈ Finset.range n,
        IsHomogeneous (X i - C ((fun _ => (0 : A)) (n - 1 - i))) ((fun _ => 1) i) := fun i _ => by
      simp only [map_zero, sub_zero]
      exact isHomogeneous_X _ _
    have := IsHomogeneous.prod (Finset.range n) _ _ h
    simpa using this

theorem map_top {B : Type*} [CommRing B] (φ : A →+* B) (n : ℕ) (y : ℕ → A) :
    map φ (top n y) = top n (φ ∘ y) := by
  simp [top, Function.comp]

/-- `P_n(y_v; y) = 0` for `v ∈ S_n`, `v ≠ w₀`: some factor `y_{v i} - y_j` with `v i = j`,
`i + j ≤ n-2`, vanishes. -/
theorem aeval_top_eq_zero {n : ℕ} {v : Perm} (hv : v ∈ Sn n) (hne : v ≠ w0 n) (y : ℕ → A) :
    aeval (fun i => y (v i)) (top n y) = 0 := by
  have hex : ∃ i, i < n - 1 ∧ v i < n - 1 - i := by
    by_contra hcon
    apply hne
    -- every `i < n` satisfies `n - 1 ≤ i + v i`
    have hall : ∀ i, i < n → n - 1 ≤ i + v i := by
      intro i hi
      by_contra hlt
      exact hcon ⟨i, by omega, by omega⟩
    have key : ∀ i, i < n → v i = n - 1 - i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        have h1 := hall i hi
        have h2 := apply_lt_of_mem_Sn hv hi
        by_contra hne'
        have hk : n - 1 - v i < i := by omega
        have h3 := ih (n - 1 - v i) hk (by omega)
        have h4 : v (n - 1 - v i) = v i := by omega
        have := v.injective h4
        omega
    ext i
    by_cases hi : i < n
    · rw [key i hi, w0_apply_of_lt hi]
    · rw [apply_of_mem_Sn hv (not_lt.mp hi), w0_apply_of_le (not_lt.mp hi)]
  obtain ⟨i, hi, hvi⟩ := hex
  unfold top
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hvi)
  simp

/-! ### The chain `∂_{n-1} ⋯ ∂_0 P_{n+1} = P_n` -/

section TopChain

variable (n : ℕ) (y : ℕ → A)

/-- The number of `y`-factors attached to `x_i` after applying `∂_0, …, ∂_{k-1}` to `P_{n+1}`. -/
private def topMul (n k i : ℕ) : ℕ := n - i - if i < k then 1 else 0

/-- The intermediate polynomials `Q_k` in the chain from `P_{n+1}` to `P_n`. -/
private noncomputable def topChain (k : ℕ) : Poly A :=
  ∏ i ∈ Finset.range (n + 1), ∏ j ∈ Finset.range (topMul n k i), (X i - C (y j))

private theorem topChain_zero : topChain n y 0 = top (n + 1) y := by
  unfold topChain top topMul
  simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero, Nat.add_sub_cancel]
  rw [Finset.prod_range_succ, Nat.sub_self, Finset.prod_range_zero, mul_one]

private theorem topChain_self : topChain n y n = top n y := by
  unfold topChain top
  symm
  have h1 : ∀ i ∈ Finset.range (n + 1), i ∉ Finset.range (n - 1) →
      ∏ j ∈ Finset.range (n - 1 - i), (X i - C (y j)) = 1 := by
    intro i hi hi'
    rw [Finset.mem_range] at hi hi'
    rw [show n - 1 - i = 0 by omega, Finset.prod_range_zero]
  rw [Finset.prod_subset (Finset.range_mono (show n - 1 ≤ n + 1 by omega)) h1]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have : n - 1 - i = topMul n n i := by
    unfold topMul; split_ifs <;> omega
  rw [this]

private theorem topChain_succ_mul {k : ℕ} (hk : k < n) :
    topChain n y k = topChain n y (k + 1) * (X k - C (y (n - 1 - k))) := by
  unfold topChain
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have h1 : ∀ i ∈ (Finset.range (n + 1)).erase k, topMul n k i = topMul n (k + 1) i := by
    intro i hi
    rw [Finset.mem_erase] at hi
    unfold topMul
    split_ifs <;> omega
  have e : ∏ i ∈ (Finset.range (n + 1)).erase k, ∏ j ∈ Finset.range (topMul n k i), (X i - C (y j))
      = ∏ i ∈ (Finset.range (n + 1)).erase k,
          ∏ j ∈ Finset.range (topMul n (k + 1) i), (X i - C (y j)) :=
    Finset.prod_congr rfl fun i hi => by rw [h1 i hi]
  have h2 : topMul n k k = topMul n (k + 1) k + 1 := by
    unfold topMul; split_ifs <;> omega
  have h3 : topMul n (k + 1) k = n - 1 - k := by
    unfold topMul; split_ifs <;> omega
  rw [e, h2, Finset.prod_range_succ, h3]
  ring

private theorem s_smul_topChain_succ {k : ℕ} (hk : k < n) :
    s k • topChain n y (k + 1) = topChain n y (k + 1) := by
  unfold topChain
  simp only [smul_prod, smul_sub', smul_X, smul_C]
  have hm : ∀ i, topMul n (k + 1) (s k i) = topMul n (k + 1) i := by
    intro i
    unfold topMul
    rw [Perm.s_apply]
    split_ifs <;> omega
  have hmaps : ∀ i ∈ Finset.range (n + 1), s k i ∈ Finset.range (n + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    rw [Perm.s_apply]
    split_ifs <;> omega
  refine Finset.prod_nbij' (s k) (s k) hmaps hmaps (fun i _ => s_apply_s_apply k i)
    (fun i _ => s_apply_s_apply k i) fun i _ => ?_
  rw [hm]

private theorem ddWord_topChain {k : ℕ} (hk : k ≤ n) :
    ddWord (List.range k).reverse (topChain n y 0) = topChain n y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      ddWord_apply_cons, ih (by omega), topChain_succ_mul n y (by omega),
      dd_mul_of_smul_eq (s_smul_topChain_succ n y (by omega)), dd_sub, dd_X_self, dd_C, sub_zero,
      mul_one]

end TopChain

/-- The chain `∂_{n-1} ⋯ ∂_0` sends `P_{n+1}` to `P_n`. -/
theorem ddWord_top_succ (n : ℕ) (y : ℕ → A) :
    ddWord (List.range n).reverse (top (n + 1) y) = top n y := by
  rw [← topChain_zero, ddWord_topChain n y le_rfl, topChain_self]

/-! ### The longest element and the word `[n-1, …, 0]` -/

theorem wordProd_range_reverse_apply (n i : ℕ) :
    wordProd (List.range n).reverse i = if i = 0 then n else if i ≤ n then i - 1 else i := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.reverse_nil, wordProd_nil, one_apply]
    split_ifs <;> omega
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      wordProd_cons, Perm.mul_apply, ih, Perm.s_apply]
    split_ifs <;> omega

theorem w0_succ (n : ℕ) : w0 (n + 1) = w0 n * wordProd (List.range n).reverse := by
  ext i
  rw [Perm.mul_apply, wordProd_range_reverse_apply, w0_apply, w0_apply]
  split_ifs <;> omega

theorem wordProd_range_reverse_eq (n : ℕ) :
    wordProd (List.range n).reverse = w0 n * w0 (n + 1) := by
  rw [w0_succ, ← mul_assoc, w0_mul_w0, one_mul]

theorem length_w0_succ (n : ℕ) : length (w0 (n + 1)) = length (w0 n) + n := by
  rw [length_w0, length_w0, tri_succ]

theorem isReduced_range_reverse (n : ℕ) : Perm.IsReduced (List.range n).reverse := by
  unfold Perm.IsReduced
  rw [List.length_reverse, List.length_range, wordProd_range_reverse_eq]
  have := length_mul_w0 (Sn_mono (Nat.le_add_right n 1) (w0_mem_Sn n))
  rw [length_w0_succ] at this
  omega

/-! ### Stability -/

theorem dSchN_succ {n : ℕ} {w : Perm} (hw : w ∈ Sn n) (y : ℕ → A) :
    dSchN (n + 1) w y = dSchN n w y := by
  unfold dSchN
  have hw' : w ∈ Sn (n + 1) := Sn_mono (Nat.le_add_right n 1) hw
  have hlen : length (w⁻¹ * w0 n * wordProd (List.range n).reverse)
      = length (w⁻¹ * w0 n) + length (wordProd (List.range n).reverse) := by
    rw [mul_assoc, ← w0_succ, (isReduced_range_reverse n).length_eq, List.length_reverse,
      List.length_range]
    have h1 := length_inv_mul_w0 hw
    have h2 := length_inv_mul_w0 hw'
    rw [length_w0_succ] at h2
    omega
  rw [w0_succ, ← mul_assoc, ddPerm_mul_of_length_add hlen,
    ← ddWord_eq_ddPerm (isReduced_range_reverse n), LinearMap.comp_apply, ddWord_top_succ]

theorem dSchN_eq_of_le {n m : ℕ} {w : Perm} (hw : w ∈ Sn n) (h : n ≤ m) (y : ℕ → A) :
    dSchN m w y = dSchN n w y := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => rw [dSchN_succ (Sn_mono hnm hw), ih]

open scoped Classical in
theorem mem_Sn_bound (w : Perm) : w ∈ Sn (bound w) := Nat.find_spec (exists_mem_Sn w)

open scoped Classical in
theorem bound_le {w : Perm} {n : ℕ} (h : w ∈ Sn n) : bound w ≤ n := Nat.find_min' _ h

/-- eq:double-stability. -/
theorem dSch_eq_dSchN {n : ℕ} {w : Perm} (hw : w ∈ Sn n) (y : ℕ → A) : dSch w y = dSchN n w y :=
  (dSchN_eq_of_le (mem_Sn_bound w) (bound_le hw) y).symm

/-- eq:double-top. -/
theorem dSch_w0 (n : ℕ) (y : ℕ → A) : dSch (w0 n) y = top n y := by
  rw [dSch_eq_dSchN (w0_mem_Sn n), dSchN, w0_inv, w0_mul_w0, ddPerm_one, LinearMap.id_apply]

theorem w0_zero : w0 0 = 1 := by
  ext i
  rw [w0_apply_of_le (Nat.zero_le i), one_apply]

theorem dSch_one (y : ℕ → A) : dSch 1 y = 1 := by
  rw [← w0_zero, dSch_w0, top_zero]

theorem varsLt_dSch {w : Perm} {n : ℕ} (hw : w ∈ Sn n) (y : ℕ → A) : VarsLt (dSch w y) n := by
  rw [dSch_eq_dSchN hw, dSchN]
  exact ((varsLt_top n y).mono (Nat.sub_le n 1)).ddPerm (mul_mem_Sn (inv_mem_Sn hw) (w0_mem_Sn n))

theorem map_dSch {B : Type*} [CommRing B] (φ : A →+* B) (w : Perm) (y : ℕ → A) :
    map φ (dSch w y) = dSch w (φ ∘ y) := by
  unfold dSch dSchN
  rw [map_ddPerm, map_top]

theorem totalDegree_dSch_le (w : Perm) (y : ℕ → A) : (dSch w y).totalDegree ≤ length w := by
  unfold dSch dSchN
  by_cases h : ddPerm (w⁻¹ * w0 (bound w)) (top (bound w) y) = 0
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · have h1 := totalDegree_ddPerm_add_length_le h
    have h2 := totalDegree_top_le (bound w) y
    have h3 := length_inv_mul_w0 (mem_Sn_bound w)
    rw [← length_w0] at h2
    omega

theorem isHomogeneous_sch (w : Perm) : IsHomogeneous (sch (A := A) w) (length w) := by
  show IsHomogeneous (ddPerm (w⁻¹ * w0 (bound w)) (top (bound w) fun _ => (0 : A))) (length w)
  have h := isHomogeneous_top_zero (A := A) (bound w)
  rw [← length_w0, ← length_inv_mul_w0 (mem_Sn_bound w), add_comm] at h
  exact h.ddPerm

theorem map_sch {B : Type*} [CommRing B] (φ : A →+* B) (w : Perm) : map φ (sch w) = sch w := by
  rw [sch, map_dSch]
  congr 1
  funext i
  simp

/-! ### The divided-difference recursion -/

/-- `i` is a left descent of `w⁻¹ w₀` iff it is not a right descent of `w` (for `i + 2 ≤ n`). -/
theorem isLeftDescent_inv_mul_w0_iff {w : Perm} {n i : ℕ} (hw : w ∈ Sn n) (hi : i + 2 ≤ n) :
    IsLeftDescent (w⁻¹ * w0 n) i ↔ ¬ IsRightDescent w i := by
  unfold IsLeftDescent IsRightDescent
  rw [mul_inv_rev, inv_inv, w0_inv]
  simp only [Perm.mul_apply]
  have h1 := apply_lt_of_mem_Sn hw (show i < n by omega)
  have h2 := apply_lt_of_mem_Sn hw (show i + 1 < n by omega)
  have h3 := apply_ne_apply_succ w i
  rw [w0_apply_of_lt h1, w0_apply_of_lt h2]
  constructor <;> intro h <;> omega

open scoped Classical in
/-- eq:double-recursion, valid for every `i`. -/
theorem dd_dSch (i : ℕ) (w : Perm) (y : ℕ → A) :
    dd i (dSch w y) = if IsRightDescent w i then dSch (w * s i) y else 0 := by
  obtain ⟨n, hw, hi⟩ : ∃ n, w ∈ Sn n ∧ i + 2 ≤ n :=
    ⟨bound w + i + 2, Sn_mono (by omega) (mem_Sn_bound w), by omega⟩
  have hws : w * s i ∈ Sn n := mul_mem_Sn hw (s_mem_Sn hi)
  have hdesc := isLeftDescent_inv_mul_w0_iff hw hi
  rw [dSch_eq_dSchN hw, dSchN, ← LinearMap.comp_apply, dd_comp_ddPerm]
  split_ifs with h1 h2 h2
  · exact absurd h2 (hdesc.mp h1)
  · exact LinearMap.zero_apply _
  · rw [dSch_eq_dSchN hws, dSchN, mul_inv_rev, s_inv, mul_assoc]
  · exact absurd (hdesc.mpr h2) h1

theorem dd_dSch_of_isRightDescent {i : ℕ} {w : Perm} (h : IsRightDescent w i) (y : ℕ → A) :
    dd i (dSch w y) = dSch (w * s i) y := by
  classical
  rw [dd_dSch, ite_eq_left h]

theorem dd_dSch_of_not_isRightDescent {i : ℕ} {w : Perm} (h : ¬ IsRightDescent w i) (y : ℕ → A) :
    dd i (dSch w y) = 0 := by
  classical
  rw [dd_dSch, ite_eq_right h]

theorem varsLt_dSch_pred {w : Perm} {n : ℕ} (hw : w ∈ Sn n) (y : ℕ → A) :
    VarsLt (dSch w y) (n - 1) := by
  cases n with
  | zero =>
    have h1 : w = 1 := Perm.ext fun i => hw i (Nat.zero_le i)
    rw [h1, dSch_one]
    exact varsLt_one _
  | succ m =>
    show VarsLt (dSch w y) m
    refine (varsLt_dSch hw y).of_succ_of_s_smul_eq ?_
    rw [← dd_eq_zero_iff, dd_dSch_of_not_isRightDescent (not_isRightDescent_of_mem_Sn hw le_rfl)]

/-! ### The word action -/

open scoped Classical in
/-- eq:word-action: `∂_z 𝔖_w = 𝔖_{w z⁻¹}` if `ℓ(w z⁻¹) = ℓ(w) - ℓ(z)`, else `0`. -/
theorem ddPerm_dSch (z w : Perm) (y : ℕ → A) :
    ddPerm z (dSch w y) =
      if length (w * z⁻¹) + length z = length w then dSch (w * z⁻¹) y else 0 := by
  obtain ⟨n, hw, hz⟩ : ∃ n, w ∈ Sn n ∧ z ∈ Sn n :=
    ⟨bound w + bound z, Sn_mono (by omega) (mem_Sn_bound w), Sn_mono (by omega) (mem_Sn_bound z)⟩
  have hwz : w * z⁻¹ ∈ Sn n := mul_mem_Sn hw (inv_mem_Sn hz)
  have h1 := length_inv_mul_w0 hwz
  have h2 := length_inv_mul_w0 hw
  have e : z * (w⁻¹ * w0 n) = (w * z⁻¹)⁻¹ * w0 n := by
    rw [mul_inv_rev, inv_inv, mul_assoc]
  rw [dSch_eq_dSchN hw, dSchN, ← LinearMap.comp_apply, ddPerm_comp_ddPerm]
  split_ifs with h3 h4 h4
  · rw [e, dSch_eq_dSchN hwz, dSchN]
  · exfalso
    rw [e] at h3
    omega
  · exfalso
    apply h3
    rw [e]
    omega
  · exact LinearMap.zero_apply _

theorem ddPerm_dSch_of_length_add {z w : Perm} (h : length (w * z⁻¹) + length z = length w)
    (y : ℕ → A) : ddPerm z (dSch w y) = dSch (w * z⁻¹) y := by
  classical
  rw [ddPerm_dSch, ite_eq_left h]

theorem ddPerm_dSch_eq_zero {z w : Perm} (h : length (w * z⁻¹) + length z ≠ length w)
    (y : ℕ → A) : ddPerm z (dSch w y) = 0 := by
  classical
  rw [ddPerm_dSch, ite_eq_right h]

theorem ddPerm_dSch_self (w : Perm) (y : ℕ → A) : ddPerm w (dSch w y) = 1 := by
  rw [ddPerm_dSch_of_length_add (by rw [mul_inv_cancel, length_one, zero_add]), mul_inv_cancel,
    dSch_one]

theorem ddPerm_dSch_eq_zero_of_length_eq {z w : Perm} (h : length z = length w) (hne : z ≠ w)
    (y : ℕ → A) : ddPerm z (dSch w y) = 0 := by
  apply ddPerm_dSch_eq_zero
  intro h'
  have h0 : length (w * z⁻¹) = 0 := by omega
  rw [length_eq_zero_iff, mul_inv_eq_one] at h0
  exact hne h0.symm

theorem ddPerm_dSch_eq_zero_of_lt {z w : Perm} (h : length w < length z) (y : ℕ → A) :
    ddPerm z (dSch w y) = 0 :=
  ddPerm_dSch_eq_zero (by omega) y

/-! ### Evaluation and the diagonal vanishing -/

/-- Evaluation formula for `∂ᵢ`: `(y_{v i} - y_{v (i+1)}) · (∂ᵢ f)(y_v) = f(y_v) - f(y_{v sᵢ})`. -/
theorem aeval_dd_mul (y : ℕ → A) (v : Perm) (i : ℕ) (f : Poly A) :
    (y (v i) - y (v (i + 1))) * aeval (fun k => y (v k)) (dd i f) =
      aeval (fun k => y (v k)) f - aeval (fun k => y ((v * s i) k)) f := by
  have h := congrArg (aeval (fun k => y (v k))) (dd_spec i f)
  rw [map_mul, map_sub, map_sub, aeval_X, aeval_X, aeval_smul] at h
  exact h

/-- Universal vanishing: in `ℤ[Y]`, `(∂_u P_n)(Y_v) = 0` whenever `u, v ∈ S_n` and
`ℓ(u) + ℓ(v) < ℓ(w₀)`. -/
theorem aeval_ddPerm_top_eq_zero {n : ℕ} {u v : Perm} (hu : u ∈ Sn n) (hv : v ∈ Sn n)
    (h : length u + length v < length (w0 n)) :
    aeval (fun i => (X (v i) : MvPolynomial ℕ ℤ))
      (ddPerm u (top n (fun j => (X j : MvPolynomial ℕ ℤ)))) = 0 := by
  suffices key : ∀ m, ∀ u v : Perm, u ∈ Sn n → v ∈ Sn n → length u = m →
      length u + length v < length (w0 n) →
      aeval (fun i => (X (v i) : MvPolynomial ℕ ℤ))
        (ddPerm u (top n (fun j => (X j : MvPolynomial ℕ ℤ)))) = 0 from
    key _ u v hu hv rfl h
  intro m
  induction m with
  | zero =>
    intro u v hu hv hm h
    rw [length_eq_zero_iff] at hm
    subst hm
    rw [ddPerm_one, LinearMap.id_apply]
    apply aeval_top_eq_zero hv
    rintro rfl
    rw [length_one, zero_add] at h
    exact lt_irrefl _ h
  | succ m ih =>
    intro u v hu hv hm h
    have hne : u ≠ 1 := fun h1 => by rw [h1, length_one] at hm; omega
    obtain ⟨i, hi⟩ := exists_isLeftDescent_of_ne_one hne
    have hi2 : i + 2 ≤ n := by
      by_contra hcon
      exact not_isLeftDescent_of_mem_Sn hu (by omega) hi
    have hu' : s i * u ∈ Sn n := mul_mem_Sn (s_mem_Sn hi2) hu
    have hlen := length_s_mul_of_isLeftDescent hi
    have hvs : v * s i ∈ Sn n := mul_mem_Sn hv (s_mem_Sn hi2)
    have hlvs := length_mul_s_le v i
    rw [ddPerm_apply_of_isLeftDescent hi]
    have key : ((X (v i) : MvPolynomial ℕ ℤ) - X (v (i + 1))) *
        aeval (fun k => (X (v k) : MvPolynomial ℕ ℤ))
          (dd i (ddPerm (s i * u) (top n (fun j => (X j : MvPolynomial ℕ ℤ))))) =
        aeval (fun k => (X (v k) : MvPolynomial ℕ ℤ))
            (ddPerm (s i * u) (top n (fun j => (X j : MvPolynomial ℕ ℤ)))) -
          aeval (fun k => (X ((v * s i) k) : MvPolynomial ℕ ℤ))
            (ddPerm (s i * u) (top n (fun j => (X j : MvPolynomial ℕ ℤ)))) :=
      aeval_dd_mul (fun j => (X j : MvPolynomial ℕ ℤ)) v i _
    rw [ih (s i * u) v hu' hv (by omega) (by omega),
      ih (s i * u) (v * s i) hu' hvs (by omega) (by omega), sub_zero] at key
    exact (X_sub_X_mul_eq_zero_iff (apply_ne_apply_succ v i)).mp key

/-- Transport of evaluation along a ring homomorphism of coefficients. -/
theorem aeval_map_eq_apply_aeval {A₀ : Type*} [CommRing A₀] (φ : A₀ →+* A) {y : ℕ → A}
    {Y : ℕ → A₀} (hφ : ∀ j, φ (Y j) = y j) (F : Poly A₀) :
    aeval y (map φ F) = φ (aeval Y F) := by
  rw [map_aeval, coe_eval₂Hom, aeval_def, eval₂_map]
  simp only [Algebra.algebraMap_self, RingHom.id_comp, RingHom.comp_id, hφ]

open scoped Classical in
/-- Diagonal vanishing eq:diagonal-vanishing: `𝔖_w(y;y) = δ_{w,1}`, for every `A` and `y`. -/
theorem aeval_dSch_self (w : Perm) (y : ℕ → A) : aeval y (dSch w y) = if w = 1 then 1 else 0 := by
  split_ifs with h1
  · rw [h1, dSch_one, map_one]
  · -- the universal case `A = ℤ[Y]`, `y = X`
    have huniv : aeval (fun i => (X i : MvPolynomial ℕ ℤ))
        (dSch w (fun j => (X j : MvPolynomial ℕ ℤ))) = 0 := by
      unfold dSch dSchN
      have hlen := length_inv_mul_w0 (mem_Sn_bound w)
      have hpos : 0 < length w := Nat.pos_of_ne_zero fun h0 => h1 (length_eq_zero_iff.mp h0)
      exact aeval_ddPerm_top_eq_zero (v := 1)
        (mul_mem_Sn (inv_mem_Sn (mem_Sn_bound w)) (w0_mem_Sn _)) (Sn _).one_mem
        (by rw [length_one]; omega)
    -- transport along `φ = aeval y : ℤ[Y] → A`
    let φ : MvPolynomial ℕ ℤ →+* A := (aeval y : MvPolynomial ℕ ℤ →ₐ[ℤ] A).toRingHom
    have hφ : ∀ j, φ (X j) = y j := fun j => by simp [φ]
    have hφ' : (φ ∘ fun j => (X j : MvPolynomial ℕ ℤ)) = y := funext hφ
    have e := map_dSch φ w (fun j => (X j : MvPolynomial ℕ ℤ))
    rw [hφ'] at e
    rw [← e, aeval_map_eq_apply_aeval φ hφ, huniv, map_zero]

open scoped Classical in
/-- Coefficient functional eq:coefficient-functional: `(∂_z 𝔖_w(x;y))|_{x=y} = δ_{z,w}`. -/
theorem aeval_ddPerm_dSch (z w : Perm) (y : ℕ → A) :
    aeval y (ddPerm z (dSch w y)) = if z = w then 1 else 0 := by
  rw [ddPerm_dSch]
  split_ifs with h1 h2 h2
  · rw [h2, mul_inv_cancel, dSch_one, map_one]
  · rw [aeval_dSch_self, ite_eq_right]
    intro h3
    rw [mul_inv_eq_one] at h3
    exact h2 h3.symm
  · exfalso
    apply h1
    rw [h2, mul_inv_cancel, length_one, zero_add]
  · exact map_zero _

open scoped Classical in
theorem constantCoeff_sch (w : Perm) : constantCoeff (sch (A := A) w) = if w = 1 then 1 else 0 := by
  have h := aeval_dSch_self w (fun _ => (0 : A))
  rwa [aeval_zero', Algebra.algebraMap_self, RingHom.id_apply] at h

open scoped Classical in
theorem constantCoeff_ddPerm_sch (z w : Perm) :
    constantCoeff (ddPerm z (sch (A := A) w)) = if z = w then 1 else 0 := by
  have h := aeval_ddPerm_dSch z w (fun _ => (0 : A))
  rwa [aeval_zero', Algebra.algebraMap_self, RingHom.id_apply] at h

/-! ### Test vectors -/

theorem w0_two : w0 2 = s 0 := by
  ext i
  rw [w0_apply, Perm.s_apply]
  split_ifs <;> omega

theorem top_three (y : ℕ → A) :
    top 3 y = (X 0 - C (y 0)) * (X 0 - C (y 1)) * (X 1 - C (y 0)) := by
  simp [top, Finset.prod_range_succ]

example : sch (A := ℤ) (s 0) = X 0 := by
  rw [sch, dSch_eq_dSchN (s_mem_Sn (n := 2) le_rfl), dSchN, w0_two, s_inv, s_mul_s, ddPerm_one,
    LinearMap.id_apply, top_two]
  simp

example (y : ℕ → ℤ) : dSch (s 0) y = X 0 - C (y 0) := by
  rw [dSch_eq_dSchN (s_mem_Sn (n := 2) le_rfl), dSchN, w0_two, s_inv, s_mul_s, ddPerm_one,
    LinearMap.id_apply, top_two]

/-- `𝔖_{132} = x₀ + x₁` (paper `𝔖_{132} = x₁ + x₂`). -/
example : sch (A := ℤ) (s 1) = X 0 + X 1 := by
  have e : (s 1)⁻¹ * w0 3 = s 0 * s 1 := by
    ext i
    simp only [s_inv, Perm.mul_apply, Perm.s_apply, w0_apply]
    split_ifs <;> first | omega | contradiction
  have hlen : length (s 0 * s 1) = length (s 0) + length (s 1) := by
    rw [length_s 1, length_mul_s_of_lt]
    simp [Equiv.swap_apply_def]
  have h1 : dd 1 (X 0 * X 0 * X 1 : Poly ℤ) = X 0 * X 0 := by
    apply dd_eq_of_mul_eq
    simp [smul_mul', smul_X, Equiv.swap_apply_def]
    ring
  have h0 : dd 0 (X 0 * X 0 : Poly ℤ) = X 0 + X 1 := by
    apply dd_eq_of_mul_eq
    simp [smul_mul', smul_X]
    ring
  rw [sch, dSch_eq_dSchN (s_mem_Sn (n := 3) le_rfl), dSchN, e, ddPerm_mul_of_length_add hlen,
    LinearMap.comp_apply, ddPerm_s, ddPerm_s, top_three]
  simp only [map_zero, sub_zero]
  rw [h1, h0]

/-- `𝔖_{231} = x₀ x₁` (paper `𝔖_{231} = x₁x₂`). -/
example : sch (A := ℤ) (s 0 * s 1) = X 0 * X 1 := by
  have e : (s 0 * s 1)⁻¹ * w0 3 = s 0 := by
    ext i
    simp only [mul_inv_rev, s_inv, Perm.mul_apply, Perm.s_apply, w0_apply]
    split_ifs <;> omega
  have h0 : dd 0 (X 0 * X 0 * X 1 : Poly ℤ) = X 0 * X 1 := by
    apply dd_eq_of_mul_eq
    simp [smul_mul', smul_X]
    ring
  rw [sch, dSch_eq_dSchN (mul_mem_Sn (s_mem_Sn (n := 3) (by norm_num)) (s_mem_Sn le_rfl)),
    dSchN, e, ddPerm_s, top_three]
  simp only [map_zero, sub_zero]
  rw [h0]

/-- `𝔖_{312} = x₀²` (paper `𝔖_{312} = x₁²`). -/
example : sch (A := ℤ) (s 1 * s 0) = X 0 ^ 2 := by
  have e : (s 1 * s 0)⁻¹ * w0 3 = s 1 := by
    ext i
    simp only [mul_inv_rev, s_inv, Perm.mul_apply, Perm.s_apply, w0_apply]
    split_ifs <;> first | omega | contradiction
  have h1 : dd 1 (X 0 * X 0 * X 1 : Poly ℤ) = X 0 ^ 2 := by
    apply dd_eq_of_mul_eq
    simp [smul_mul', smul_X, Equiv.swap_apply_def]
    ring
  rw [sch, dSch_eq_dSchN (mul_mem_Sn (s_mem_Sn (n := 3) le_rfl) (s_mem_Sn (by norm_num))),
    dSchN, e, ddPerm_s, top_three]
  simp only [map_zero, sub_zero]
  rw [h1]

end SchubertLift
