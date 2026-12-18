import FKNonneg.Algebra.Presentation
import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# The cone `E_n⁺`

`Eplus K n` is the set of nonnegative `K`-linear combinations of monomials, the paper's `E_n⁺` for
`K = ℚ` (§1), and `EplusNat R n` is the smaller set of nonnegative integer combinations used by
Fomin and Kirillov. The file proves the closure properties of §2.1 (`E_n⁺` contains the monomials
and is closed under products), that linear maps sending monomials to monomials or `0` preserve
`E_n⁺`, and that a linear form that is nonnegative on monomials is nonnegative on `E_n⁺`.
-/

namespace FKNonneg

/-! ### The set `E_n⁺` and Fomin–Kirillov's integer combinations -/

/-- `E_n⁺`: the nonnegative `K`-linear combinations of monomials (the paper's `E_n⁺` for
`K = ℚ`). -/
noncomputable def Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) :
    PointedCone K (FKAlg K n) :=
  PointedCone.hull K (Set.range (FKAlg.mono K (n := n)))

/-! #### Membership of monomials, scaling, induction -/

private theorem mono_mem_Eplus_aux (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (w : List (Gen n)) : FKAlg.mono K w ∈ Eplus K n :=
  PointedCone.subset_hull ⟨w, rfl⟩

/-- `E_n⁺` is closed under multiplication by nonnegative scalars. -/
theorem smul_mem_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    {c : K} (hc : 0 ≤ c) {x : FKAlg K n} (hx : x ∈ Eplus K n) : c • x ∈ Eplus K n :=
  (Eplus K n).smul_mem hc hx

/-- Induction principle for `E_n⁺`: a property of the elements of `E_n⁺` that holds for monomials
and `0` and is stable under sums and nonnegative scalings holds on all of `E_n⁺`. -/
@[elab_as_elim]
theorem Eplus_induction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    {P : (x : FKAlg K n) → x ∈ Eplus K n → Prop}
    (mono : ∀ w, P (FKAlg.mono K w) (mono_mem_Eplus_aux K w))
    (zero : P 0 (zero_mem _))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x + y) (add_mem hx hy))
    (smul : ∀ (c : K) x (hc : 0 ≤ c) hx, P x hx → P (c • x) (smul_mem_Eplus K hc hx))
    {x : FKAlg K n} (hx : x ∈ Eplus K n) : P x hx := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨w, rfl⟩ := hy; exact mono w
  | zero => exact zero
  | add x y hx' hy' hx hy => exact add x y hx' hy' hx hy
  | smul c x hx' hx => exact smul (c : K) x c.2 hx' hx

theorem mem_Eplus_iff (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (x : FKAlg K n) :
    x ∈ Eplus K n ↔ ∃ (s : Finset (List (Gen n))) (c : List (Gen n) → K),
      (∀ w ∈ s, 0 ≤ c w) ∧ x = ∑ w ∈ s, c w • FKAlg.mono K w := by
  constructor
  · intro hx
    have key : ∃ f : List (Gen n) →₀ K, (∀ w, 0 ≤ f w) ∧
        x = Finsupp.linearCombination K (FKAlg.mono K (n := n)) f := by
      induction hx using Eplus_induction with
      | mono w => exact ⟨Finsupp.single w 1, fun v => by
          rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp⟩
      | zero => exact ⟨0, fun _ => le_rfl, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨f, hf, rfl⟩ := hx
        obtain ⟨g, hg, rfl⟩ := hy
        exact ⟨f + g, fun w => add_nonneg (hf w) (hg w), by simp⟩
      | smul c x hc _ hx =>
        obtain ⟨f, hf, rfl⟩ := hx
        exact ⟨c • f, fun w => mul_nonneg hc (hf w), by simp⟩
    obtain ⟨f, hf, rfl⟩ := key
    exact ⟨f.support, f, fun w _ => hf w, by rw [Finsupp.linearCombination_apply]; rfl⟩
  · rintro ⟨s, c, hc, rfl⟩
    exact Submodule.sum_mem _ fun w hw => smul_mem_Eplus K (hc w hw) (mono_mem_Eplus_aux K w)

/-- Fomin–Kirillov's `E_n⁺`: nonnegative integer combinations of monomials. -/
noncomputable def EplusNat (R : Type*) [CommRing R] (n : ℕ) : AddSubmonoid (FKAlg R n) :=
  AddSubmonoid.closure (Set.range (FKAlg.mono R (n := n)))

/-- The nonnegative integer combinations of monomials (`EplusNat K n`) lie in `Eplus K n`. -/
theorem mem_Eplus_of_mem_EplusNat (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {x : FKAlg K n} (hx : x ∈ EplusNat K n) : x ∈ Eplus K n := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => obtain ⟨w, rfl⟩ := hy; exact mono_mem_Eplus_aux K w
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy

/-! ### `E_n⁺` contains the monomials and is closed under products (§2.1) -/

theorem mono_mem_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (w : List (Gen n)) : FKAlg.mono K w ∈ Eplus K n :=
  mono_mem_Eplus_aux K w

theorem one_mem_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ} :
    (1 : FKAlg K n) ∈ Eplus K n := by
  have h : FKAlg.mono K ([] : List (Gen n)) = 1 := by simp [FKAlg.mono]
  rw [← h]; exact mono_mem_Eplus K []

theorem Eplus_mul (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    {x y : FKAlg K n} (hx : x ∈ Eplus K n) (hy : y ∈ Eplus K n) : x * y ∈ Eplus K n := by
  induction hx using Eplus_induction with
  | mono w =>
    induction hy using Eplus_induction with
    | mono w' =>
      have h : FKAlg.mono K w * FKAlg.mono K w' = FKAlg.mono K (w ++ w') := by
        simp [FKAlg.mono, List.map_append, List.prod_append]
      rw [h]; exact mono_mem_Eplus K _
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | smul c y hc _ hy => rw [mul_smul_comm]; exact smul_mem_Eplus K hc hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
  | smul c x hc _ hx => rw [smul_mul_assoc]; exact smul_mem_Eplus K hc hx

/-- A linear map sending every monomial to a monomial or to `0` maps `E_n⁺` into `E_m⁺`. -/
theorem Eplus_map_of_mono (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n m : ℕ} (f : FKAlg K n →ₗ[K] FKAlg K m)
    (hf : ∀ w : List (Gen n),
      f (FKAlg.mono K w) = 0 ∨ ∃ w' : List (Gen m), f (FKAlg.mono K w) = FKAlg.mono K w')
    {x : FKAlg K n} (hx : x ∈ Eplus K n) : f x ∈ Eplus K m := by
  induction hx using Eplus_induction with
  | mono w =>
    rcases hf w with h | ⟨w', h⟩
    · rw [h]; exact zero_mem _
    · rw [h]; exact mono_mem_Eplus K w'
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x hc _ hx => rw [map_smul]; exact smul_mem_Eplus K hc hx

/-- A linear form that is `≥ 0` on all monomials is `≥ 0` on `E_n⁺`. -/
theorem nonneg_of_mem_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (T : FKAlg K n →ₗ[K] K) (hT : ∀ w : List (Gen n), 0 ≤ T (FKAlg.mono K w))
    {x : FKAlg K n} (hx : x ∈ Eplus K n) : 0 ≤ T x := by
  induction hx using Eplus_induction with
  | mono w => exact hT w
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  | smul c x hc _ hx => rw [map_smul, smul_eq_mul]; exact mul_nonneg hc hx

end FKNonneg
