import FKNonneg.Algebra.Cone
import FKNonneg.Algebra.Dunkl
import FKNonneg.Algebra.Descent
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The grading of `E_n` by degree

The projections `degProj d` of `E_n` onto its homogeneous components, homogeneity (`IsHomog`), the
homogeneity of `f(θ)` for homogeneous `f`, and the fact of §2.1 that a homogeneous element of
degree `d` in `E_n⁺` is a nonnegative combination of monomials of degree `d`
(`Eplus_homogeneous`). The form of this fact used in the proofs of Theorems 1.2 and 1.3 is
`nonneg_of_mem_Eplus_of_isHomog`.
-/

open MvPolynomial

namespace FKNonneg

/-! ### Auxiliary lemmas -/

namespace FKAlg

section GradingAux
variable (R : Type*) [CommRing R] {n : ℕ}

private theorem mono_ctx (P Q : List (Gen n)) (a b : Gen n) :
    mono R (P ++ a :: b :: Q) = mono R P * (gen R a * gen R b) * mono R Q := by
  simp only [mono_append, mono_cons, mul_assoc]

/-- The monomial map itself respects the defining relations of §2.1 in every context. -/
private theorem wordRel_mono : WordRel R (mono R (n := n)) := by
  refine ⟨fun P Q a => ?_, fun P Q a b hab => ?_, fun P Q i j k hij hjk => ?_,
    fun P Q i j k hij hjk => ?_⟩
  · rw [mono_ctx, gen_eq_br, br_sq, mul_zero, zero_mul]
  · have h := RingQuot.mkAlgHom_rel R (FKRel.comm (R := R) a b hab)
    rw [map_mul, map_mul] at h
    rw [mono_ctx, mono_ctx]
    exact congrArg (fun z => mono R P * z * mono R Q) h
  · have h := RingQuot.mkAlgHom_rel R (FKRel.tri₁ (R := R) i j k hij hjk)
    rw [map_mul, map_add, map_mul, map_mul] at h
    rw [mono_ctx, mono_ctx, mono_ctx, ← add_mul, ← mul_add]
    exact congrArg (fun z => mono R P * z * mono R Q) h
  · have h := RingQuot.mkAlgHom_rel R (FKRel.tri₂ (R := R) i j k hij hjk)
    rw [map_mul, map_add, map_mul, map_mul] at h
    rw [mono_ctx, mono_ctx, mono_ctx, ← add_mul, ← mul_add]
    exact congrArg (fun z => mono R P * z * mono R Q) h

/-- Cutting a word function to the words of length `d` preserves `WordRel` (the relations of §2.1
are homogeneous of degree two). -/
private theorem wordRel_lengthCut {M : Type*} [AddCommGroup M] [Module R M]
    {φ : List (Gen n) → M} (hφ : WordRel R φ) (d : ℕ) :
    WordRel R (fun w => if w.length = d then φ w else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hφ
  refine ⟨fun P Q a => ?_, fun P Q a b hab => ?_, fun P Q i j k hij hjk => ?_,
    fun P Q i j k hij hjk => ?_⟩
  · simp [h1]
  · simp only [List.length_append, List.length_cons]
    rw [h2 P Q a b hab]
  · simp only [List.length_append, List.length_cons]
    split_ifs <;> simp [h3 P Q i j k hij hjk]
  · simp only [List.length_append, List.length_cons]
    split_ifs <;> simp [h4 P Q i j k hij hjk]

/-- The span of the monomials of length `d` (the degree-`d` component of `E_n`). -/
noncomputable def homogSpan (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) : Submodule R (FKAlg R n) :=
  Submodule.span R (mono R '' {w | w.length = d})

theorem mono_mem_homogSpan (w : List (Gen n)) : mono R w ∈ homogSpan R w.length :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

theorem one_mem_homogSpan : (1 : FKAlg R n) ∈ homogSpan R 0 := by
  rw [← mono_nil R]; exact mono_mem_homogSpan R []

theorem homogSpan_mul {d e : ℕ} {x y : FKAlg R n} (hx : x ∈ homogSpan R d)
    (hy : y ∈ homogSpan R e) : x * y ∈ homogSpan R (d + e) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w', hw', rfl⟩ := hy
      rw [← mono_append]
      refine Submodule.subset_span ⟨w ++ w', ?_, rfl⟩
      change w.length = d at hw
      change w'.length = e at hw'
      change (w ++ w').length = d + e
      rw [List.length_append, hw, hw']
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem pow_mem_homogSpan {x : FKAlg R n} (hx : x ∈ homogSpan R 1) (k : ℕ) :
    x ^ k ∈ homogSpan R k := by
  induction k with
  | zero => rw [pow_zero]; exact one_mem_homogSpan R
  | succ k ih => rw [pow_succ]; exact homogSpan_mul R ih hx

theorem gen_mem_homogSpan (a : Gen n) : gen R a ∈ homogSpan R 1 := by
  have h : mono R [a] = gen R a := by simp [mono]
  rw [← h]; exact mono_mem_homogSpan R [a]

theorem br_mem_homogSpan (i j : Fin n) : br R i j ∈ homogSpan R 1 := by
  unfold br
  split_ifs
  · exact gen_mem_homogSpan R _
  · exact Submodule.neg_mem _ (gen_mem_homogSpan R _)
  · exact Submodule.zero_mem _

theorem theta_mem_homogSpan (i : Fin n) : theta R i ∈ homogSpan R 1 :=
  Submodule.sum_mem _ fun j _ => br_mem_homogSpan R i j

theorem thetaN_mem_homogSpan (i : ℕ) : thetaN R n i ∈ homogSpan R 1 := by
  unfold thetaN
  split
  · exact theta_mem_homogSpan R _
  · exact Submodule.zero_mem _

theorem evalTheta_monomial_mem_homogSpan {σ : Type*} (v : σ → ℕ) (m : σ →₀ ℕ) (c : R) :
    evalTheta R n v (monomial m c) ∈ homogSpan R m.degree := by
  have h1 : ∀ m : σ →₀ ℕ, evalTheta R n v (monomial m 1) ∈ homogSpan R m.degree := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero =>
      rw [monomial_zero', map_one, map_one, map_zero]
      exact one_mem_homogSpan R
    | add f g hf hg =>
      rw [← one_mul (1 : R), ← monomial_mul_monomial, map_mul, map_add]
      exact homogSpan_mul R hf hg
    | single s k =>
      rw [← X_pow_eq_monomial, map_pow, evalTheta_X, Finsupp.degree_single]
      exact pow_mem_homogSpan R (thetaN_mem_homogSpan R _) k
  have h2 : monomial m c = c • monomial m (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h2, map_smul]
  exact Submodule.smul_mem _ c (h1 m)

theorem evalTheta_mem_homogSpan {σ : Type*} (v : σ → ℕ) {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) : evalTheta R n v p ∈ homogSpan R d := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hd : m.degree = d := by
    have := hp (mem_support_iff.mp hm)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [← hd]
  exact evalTheta_monomial_mem_homogSpan R v m _

private theorem isHomogeneous_multiset_prod_X {σ : Type*} (s : Multiset σ) :
    (s.map (X : σ → MvPolynomial σ R)).prod.IsHomogeneous (Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one σ R
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (isHomogeneous_X R a).mul ih

theorem isHomogeneous_hsymm_grading (σ : Type*) [Fintype σ] [DecidableEq σ] (r : ℕ) :
    (hsymm σ R r).IsHomogeneous r := by
  unfold hsymm
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  simpa [s.2] using isHomogeneous_multiset_prod_X R s.1

end GradingAux

end FKAlg

/-! ### The grading by degree (§2.1) -/

/-- The projection of `E_n` onto its degree-`d` component. It is determined by `degProj_mono`,
since the monomials span `E_n`. -/
noncomputable def degProj (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) :
    FKAlg R n →ₗ[R] FKAlg R n :=
  FKAlg.wordLinear R (fun w => if w.length = d then FKAlg.mono R w else 0)
    (FKAlg.wordRel_lengthCut R (FKAlg.wordRel_mono R) d)

theorem degProj_mono (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) (w : List (Gen n)) :
    degProj R d (FKAlg.mono R w) = if w.length = d then FKAlg.mono R w else 0 :=
  FKAlg.wordLinear_mono R _ _ w

/-- §2.1: a homogeneous element of degree `d` in `E_n⁺` is a nonnegative combination of
monomials of degree `d`. -/
theorem Eplus_homogeneous (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (d : ℕ) (x : FKAlg K n) (hx : x ∈ Eplus K n) (hd : degProj K d x = x) :
    x ∈ PointedCone.hull K (FKAlg.mono K '' {w | w.length = d}) := by
  have key : ∀ y (hy : y ∈ Eplus K n),
      degProj K d y ∈ PointedCone.hull K (FKAlg.mono K '' {w | w.length = d}) := by
    intro y hy
    induction hy using Eplus_induction with
    | mono w =>
      rw [degProj_mono]
      split_ifs with h
      · exact PointedCone.subset_hull ⟨w, h, rfl⟩
      · exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x hc _ hx => rw [map_smul]; exact PointedCone.smul_mem _ hc hx
  rw [← hd]; exact key x hx

/-! ### Homogeneity; the degree of `f(θ)` -/

namespace FKAlg

/-- `x` is homogeneous of degree `d`. -/
def IsHomog (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) (x : FKAlg R n) : Prop := degProj R d x = x

/-! #### `IsHomog d` is membership in `homogSpan d` -/

theorem degProj_mem_homogSpan (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) (x : FKAlg R n) :
    degProj R d x ∈ homogSpan R d := by
  induction x using induction_mono R with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul c x hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | hmono w =>
    rw [degProj_mono]
    split_ifs with h
    · exact Submodule.subset_span ⟨w, h, rfl⟩
    · exact Submodule.zero_mem _

theorem degProj_of_mem_homogSpan (R : Type*) [CommRing R] {n : ℕ} {d : ℕ} {x : FKAlg R n}
    (hx : x ∈ homogSpan R d) : degProj R d x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [degProj_mono, ite_eq_left (show w.length = d from hw)]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

theorem isHomog_iff_mem_homogSpan (R : Type*) [CommRing R] {n : ℕ} {d : ℕ} {x : FKAlg R n} :
    IsHomog R d x ↔ x ∈ homogSpan R d :=
  ⟨fun h => h ▸ degProj_mem_homogSpan R d x, degProj_of_mem_homogSpan R⟩

theorem isHomog_mono (R : Type*) [CommRing R] {n : ℕ} (w : List (Gen n)) :
    IsHomog R w.length (mono R w) := by
  unfold IsHomog; rw [degProj_mono, ite_eq_left rfl]

theorem IsHomog.add {R : Type*} [CommRing R] {n d : ℕ} {x y : FKAlg R n} (hx : IsHomog R d x)
    (hy : IsHomog R d y) : IsHomog R d (x + y) := by
  unfold IsHomog at *; rw [map_add, hx, hy]

theorem IsHomog.sub {R : Type*} [CommRing R] {n d : ℕ} {x y : FKAlg R n} (hx : IsHomog R d x)
    (hy : IsHomog R d y) : IsHomog R d (x - y) := by
  unfold IsHomog at *; rw [map_sub, hx, hy]

theorem IsHomog.smul {R : Type*} [CommRing R] {n d : ℕ} {x : FKAlg R n} (c : R)
    (hx : IsHomog R d x) : IsHomog R d (c • x) := by
  unfold IsHomog at *; rw [map_smul, hx]

theorem IsHomog.mul {R : Type*} [CommRing R] {n d e : ℕ} {x y : FKAlg R n} (hx : IsHomog R d x)
    (hy : IsHomog R e y) : IsHomog R (d + e) (x * y) := by
  rw [isHomog_iff_mem_homogSpan] at *
  exact homogSpan_mul R hx hy

/-- `f(θ)` is homogeneous of degree `d` if `f` is (each `θ_i` has degree one). -/
theorem evalTheta_isHomog (R : Type*) [CommRing R] (n : ℕ) {σ : Type*} (v : σ → ℕ)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) : IsHomog R d (evalTheta R n v p) :=
  (isHomog_iff_mem_homogSpan R).mpr (evalTheta_mem_homogSpan R v hp)

theorem hTheta_isHomog (R : Type*) [CommRing R] (n k r : ℕ) : IsHomog R r (hTheta R n k r) :=
  evalTheta_isHomog R n _ (isHomogeneous_hsymm_grading R (Fin k) r)

theorem schurTheta_isHomog (R : Type*) [CommRing R] (n k : ℕ) {m : ℕ} (μ : m.Partition) :
    IsHomog R m (schurTheta R n k μ) :=
  evalTheta_isHomog R n _ (TauCeti.isHomogeneous_schurPoly (σ := Fin k) (R := R) μ)

/-! #### Further lemmas -/

theorem isHomog_zero (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) : IsHomog R d (0 : FKAlg R n) :=
  map_zero _

theorem isHomog_one (R : Type*) [CommRing R] {n : ℕ} : IsHomog R 0 (1 : FKAlg R n) :=
  (isHomog_iff_mem_homogSpan R).mpr (one_mem_homogSpan R)

theorem IsHomog.neg {R : Type*} [CommRing R] {n d : ℕ} {x : FKAlg R n} (hx : IsHomog R d x) :
    IsHomog R d (-x) := by
  unfold IsHomog at *; rw [map_neg, hx]

theorem IsHomog.sum {R : Type*} [CommRing R] {n d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → FKAlg R n} (hf : ∀ i ∈ s, IsHomog R d (f i)) : IsHomog R d (∑ i ∈ s, f i) :=
  (isHomog_iff_mem_homogSpan R).mpr
    (Submodule.sum_mem _ fun i hi => (isHomog_iff_mem_homogSpan R).mp (hf i hi))

theorem isHomog_br (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) : IsHomog R 1 (br R i j) :=
  (isHomog_iff_mem_homogSpan R).mpr (br_mem_homogSpan R i j)

theorem isHomog_thetaN (R : Type*) [CommRing R] (n i : ℕ) : IsHomog R 1 (thetaN R n i) :=
  (isHomog_iff_mem_homogSpan R).mpr (thetaN_mem_homogSpan R i)

end FKAlg

/-- A linear form `≥ 0` on the monomials of degree `d` is `≥ 0` on the homogeneous elements of
degree `d` of `E_n⁺` (§2.1, used in the proofs of Theorems 1.2 and 1.3). -/
theorem nonneg_of_mem_Eplus_of_isHomog (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (d : ℕ) (T : FKAlg K n →ₗ[K] K)
    (hT : ∀ w : List (Gen n), w.length = d → 0 ≤ T (FKAlg.mono K w)) {x : FKAlg K n}
    (hx : x ∈ Eplus K n) (hd : FKAlg.IsHomog K d x) : 0 ≤ T x := by
  have h := nonneg_of_mem_Eplus K (T ∘ₗ degProj K d) (fun w => by
    rw [LinearMap.comp_apply, degProj_mono]
    split_ifs with h
    · exact hT w h
    · rw [map_zero]) hx
  have hd' : degProj K d x = x := hd
  rwa [LinearMap.comp_apply, hd'] at h

end FKNonneg
