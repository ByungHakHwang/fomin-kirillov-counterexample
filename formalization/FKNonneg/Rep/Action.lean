import FKNonneg.Algebra.Presentation
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The action of `E_n` on permutations

The right action (2.3) of `E_n` on `R[S_n]` (Lean `V R n`, the paper's `ℚ[S_n]` for `R = ℚ`),
Lemma 2.3 (`rep`, `act_mono`), and the linear forms `coeffForm R u y : z ↦ ⟨u · z, y⟩` of §2.3.
-/

namespace FKNonneg

namespace RepAux
variable {R : Type*} [CommRing R] {n : ℕ}

/-- The operator (2.3) of the generator `a` on `R[S_n]`. -/
noncomputable def genOp (a : Gen n) : Module.End R (Equiv.Perm (Fin n) →₀ R) :=
  Finsupp.linearCombination R fun u =>
    if u a.1.1 < u a.1.2 then Finsupp.single (u * a.perm) (1 : R) else 0

theorem genOp_single (a : Gen n) (u : Equiv.Perm (Fin n)) (b : R) :
    genOp a (Finsupp.single u b) =
      if u a.1.1 < u a.1.2 then Finsupp.single (u * a.perm) b else 0 := by
  unfold genOp
  rw [Finsupp.linearCombination_single]
  split_ifs <;> simp

theorem genOp_sq (a : Gen n) : (genOp a : Module.End R _) * genOp a = 0 := by
  refine Finsupp.lhom_ext fun u b => ?_
  rw [Module.End.mul_apply, genOp_single]
  split_ifs with h
  · have : ¬ (u * a.perm) a.1.1 < (u * a.perm) a.1.2 := by
      simp only [Gen.perm, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact lt_asymm h
    simp only [genOp_single, this, ↓reduceIte, LinearMap.zero_apply]
  · simp

theorem swap_mul_swap_of_disjoint {i j k l : Fin n} (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k)
    (h4 : j ≠ l) : Equiv.swap i j * Equiv.swap k l = Equiv.swap k l * Equiv.swap i j := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem genOp_comm (a b : Gen n)
    (h : a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2) :
    (genOp b : Module.End R _) * genOp a = genOp a * genOp b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine Finsupp.lhom_ext fun u c => ?_
  have ea1 : (u * b.perm) a.1.1 = u a.1.1 := by
    simp [Gen.perm, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have ea2 : (u * b.perm) a.1.2 = u a.1.2 := by
    simp [Gen.perm, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have eb1 : (u * a.perm) b.1.1 = u b.1.1 := by
    simp [Gen.perm, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
  have eb2 : (u * a.perm) b.1.2 = u b.1.2 := by
    simp [Gen.perm, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
  have ep : u * a.perm * b.perm = u * b.perm * a.perm := by
    rw [mul_assoc, mul_assoc, Gen.perm, Gen.perm, swap_mul_swap_of_disjoint h1 h2 h3 h4]
  simp only [Module.End.mul_apply, genOp_single]
  by_cases ha : u a.1.1 < u a.1.2 <;> by_cases hb : u b.1.1 < u b.1.2 <;>
    simp [ha, hb, genOp_single, ea1, ea2, eb1, eb2, ep]

theorem swap_tri₁ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Equiv.swap i j * Equiv.swap j k = Equiv.swap j k * Equiv.swap i k ∧
      Equiv.swap i j * Equiv.swap j k = Equiv.swap i k * Equiv.swap i j := by
  constructor <;>
  · ext x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all

theorem swap_tri₂ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Equiv.swap j k * Equiv.swap i j = Equiv.swap i k * Equiv.swap j k ∧
      Equiv.swap j k * Equiv.swap i j = Equiv.swap i j * Equiv.swap i k := by
  constructor <;>
  · ext x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all

theorem ite_split {M : Type*} [AddMonoid M] {p q r : Prop} [Decidable p] [Decidable q]
    [Decidable r] (x : M) (h : p ↔ q ∨ r) (h' : ¬ (q ∧ r)) :
    (if p then x else 0) = (if q then x else 0) + (if r then x else 0) := by
  by_cases hq : q <;> by_cases hr : r <;> simp_all

theorem genOp_tri₁ (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    (genOp ⟨(j, k), hjk⟩ : Module.End R _) * genOp ⟨(i, j), hij⟩ =
      genOp ⟨(i, k), hij.trans hjk⟩ * genOp ⟨(j, k), hjk⟩ +
        genOp ⟨(i, j), hij⟩ * genOp ⟨(i, k), hij.trans hjk⟩ := by
  have hij' : i ≠ j := hij.ne
  have hjk' : j ≠ k := hjk.ne
  have hik' : i ≠ k := (hij.trans hjk).ne
  refine Finsupp.lhom_ext fun u c => ?_
  obtain ⟨p1, p2⟩ := swap_tri₁ hij' hjk' hik'
  have e1 : u * Equiv.swap j k * Equiv.swap i k = u * Equiv.swap i j * Equiv.swap j k := by
    rw [mul_assoc, mul_assoc, p1]
  have e2 : u * Equiv.swap i k * Equiv.swap i j = u * Equiv.swap i j * Equiv.swap j k := by
    rw [mul_assoc, mul_assoc, p2]
  have hBC : u j ≠ u k := u.injective.ne hjk'
  have v1 : (u * Equiv.swap i j) j = u i := by simp
  have v2 : (u * Equiv.swap i j) k = u k := by
    simp [Equiv.swap_apply_of_ne_of_ne hik'.symm hjk'.symm]
  have v3 : (u * Equiv.swap j k) i = u i := by
    simp [Equiv.swap_apply_of_ne_of_ne hij' hik']
  have v4 : (u * Equiv.swap j k) k = u j := by simp
  have v5 : (u * Equiv.swap i k) i = u k := by simp
  have v6 : (u * Equiv.swap i k) j = u j := by
    simp [Equiv.swap_apply_of_ne_of_ne hij'.symm hjk']
  simp only [Module.End.mul_apply, LinearMap.add_apply, genOp_single, Gen.perm]
  simp only [apply_ite (genOp _), genOp_single, map_zero, Gen.perm, v1, v2, v3, v4, v5, v6, e1, e2,
    ← ite_and]
  refine ite_split _ ?_ ?_
  · constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hBC with h | h
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h2, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h2, h2.trans h1⟩
      · exact ⟨h1.trans h2, h1⟩
  · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
    exact lt_asymm h1 h2

theorem genOp_tri₂ (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    (genOp ⟨(i, j), hij⟩ : Module.End R _) * genOp ⟨(j, k), hjk⟩ =
      genOp ⟨(j, k), hjk⟩ * genOp ⟨(i, k), hij.trans hjk⟩ +
        genOp ⟨(i, k), hij.trans hjk⟩ * genOp ⟨(i, j), hij⟩ := by
  have hij' : i ≠ j := hij.ne
  have hjk' : j ≠ k := hjk.ne
  have hik' : i ≠ k := (hij.trans hjk).ne
  refine Finsupp.lhom_ext fun u c => ?_
  obtain ⟨p1, p2⟩ := swap_tri₂ hij' hjk' hik'
  have e1 : u * Equiv.swap i k * Equiv.swap j k = u * Equiv.swap j k * Equiv.swap i j := by
    rw [mul_assoc, mul_assoc, p1]
  have e2 : u * Equiv.swap i j * Equiv.swap i k = u * Equiv.swap j k * Equiv.swap i j := by
    rw [mul_assoc, mul_assoc, p2]
  have hAB : u i ≠ u j := u.injective.ne hij'
  have v1 : (u * Equiv.swap j k) i = u i := by
    simp [Equiv.swap_apply_of_ne_of_ne hij' hik']
  have v2 : (u * Equiv.swap j k) j = u k := by simp
  have v3 : (u * Equiv.swap i k) j = u j := by
    simp [Equiv.swap_apply_of_ne_of_ne hij'.symm hjk']
  have v4 : (u * Equiv.swap i k) k = u i := by simp
  have v5 : (u * Equiv.swap i j) i = u j := by simp
  have v6 : (u * Equiv.swap i j) k = u k := by
    simp [Equiv.swap_apply_of_ne_of_ne hik'.symm hjk'.symm]
  simp only [Module.End.mul_apply, LinearMap.add_apply, genOp_single, Gen.perm]
  simp only [apply_ite (genOp _), genOp_single, map_zero, Gen.perm, v1, v2, v3, v4, v5, v6, e1, e2,
    ← ite_and]
  refine ite_split _ ?_ ?_
  · constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hAB with h | h
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl ⟨h2, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h2.trans h1, h1⟩
      · exact ⟨h2, h1.trans h2⟩
  · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
    exact lt_asymm h1 h2

/-- The generators acting by the operators `genOp`, on the free algebra. -/
noncomputable def repFree (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra R (Gen n) →ₐ[R] (Module.End R (Equiv.Perm (Fin n) →₀ R))ᵐᵒᵖ :=
  FreeAlgebra.lift R fun a => MulOpposite.op (genOp a)

theorem repFree_ι (a : Gen n) :
    repFree R n (FreeAlgebra.ι R a) = MulOpposite.op (genOp a) := by
  simp [repFree]

/-- Lemma 2.3: the operators satisfy the defining relations of §2.1 (`FKRel`: squares,
commutators, the triangle relations (2.1)). -/
theorem repFree_rel (R : Type*) [CommRing R] (n : ℕ) :
    ∀ ⦃x y : FreeAlgebra R (Gen n)⦄, FKRel R n x y → repFree R n x = repFree R n y := by
  intro x y h
  apply MulOpposite.unop_injective
  cases h with
  | sq a => simp only [map_mul, repFree_ι, map_zero, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_zero, genOp_sq]
  | comm a b h => simp only [map_mul, repFree_ι, MulOpposite.unop_mul, MulOpposite.unop_op,
      genOp_comm a b h]
  | tri₁ i j k hij hjk => simp only [map_mul, map_add, repFree_ι, MulOpposite.unop_mul,
      MulOpposite.unop_add, MulOpposite.unop_op, genOp_tri₁ i j k hij hjk]
  | tri₂ i j k hij hjk => simp only [map_mul, map_add, repFree_ι, MulOpposite.unop_mul,
      MulOpposite.unop_add, MulOpposite.unop_op, genOp_tri₂ i j k hij hjk]

end RepAux

/-! ### The action (2.3) and Lemma 2.3 -/

section Rep
variable (R : Type*) [CommRing R] (n : ℕ)

/-- `R[S_n]`: the free `R`-module with basis `S_n`. -/
abbrev V : Type _ := Equiv.Perm (Fin n) →₀ R

/-- Lemma 2.3: the operators (2.3) satisfy the relations of `E_n`, so they define a right action
of `E_n` on `R[S_n]`, that is, an algebra map into the opposite of `End(R[S_n])`. It is determined
by `act_gen`, since the generators generate `E_n`. -/
noncomputable def rep : FKAlg R n →ₐ[R] (Module.End R (V R n))ᵐᵒᵖ :=
  RingQuot.liftAlgHom R ⟨RepAux.repFree R n, RepAux.repFree_rel R n⟩

variable {R n}

/-- The right action `x · z` of `z ∈ E_n` on `x ∈ R[S_n]`. -/
noncomputable def act (x : V R n) (X : FKAlg R n) : V R n := (rep R n X).unop x

theorem act_gen (u : Equiv.Perm (Fin n)) (a : Gen n) :
    act (Finsupp.single u 1) (FKAlg.gen R a) =
      if u a.1.1 < u a.1.2 then Finsupp.single (u * a.perm) 1 else 0 := by
  have : rep R n (FKAlg.gen R a) = MulOpposite.op (RepAux.genOp a) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R (RepAux.repFree R n) (RepAux.repFree_rel R n)
      (FreeAlgebra.ι R a)).trans (RepAux.repFree_ι a)
  rw [act, this, MulOpposite.unop_op, RepAux.genOp_single]

theorem act_mul (x : V R n) (X Y : FKAlg R n) : act x (X * Y) = act (act x X) Y := by
  simp only [act, map_mul, MulOpposite.unop_mul, Module.End.mul_apply]

theorem act_one (x : V R n) : act x (1 : FKAlg R n) = x := by
  simp only [act, map_one, MulOpposite.unop_one, Module.End.one_apply]

theorem act_mono_eq (u : Equiv.Perm (Fin n)) (w : List (Gen n)) :
    act (Finsupp.single u 1) (FKAlg.mono R w) =
      (actWord u w).elim 0 (fun v => Finsupp.single v 1) := by
  induction w generalizing u with
  | nil => simp [FKAlg.mono, act_one, actWord]
  | cons a w ih =>
    have hm : FKAlg.mono R (a :: w) = FKAlg.gen R a * FKAlg.mono R w := by
      simp [FKAlg.mono]
    rw [hm, act_mul, act_gen]
    by_cases h : u a.1.1 < u a.1.2
    · simp only [h, ite_true, ih, actWord]
    · simp only [h, ite_false, actWord, Option.elim_none, act, map_zero]

/-- Lemma 2.3, last assertion: `u · m ∈ {0, u π(m)}`. -/
theorem act_mono (u : Equiv.Perm (Fin n)) (w : List (Gen n)) :
    act (Finsupp.single u 1) (FKAlg.mono R w) = 0 ∨
      act (Finsupp.single u 1) (FKAlg.mono R w) = Finsupp.single (u * wordPerm w) 1 := by
  rw [act_mono_eq]
  rcases h : actWord u w with _ | v
  · exact Or.inl rfl
  · exact Or.inr (by rw [actWord_eq_some h]; rfl)

variable (R) in
/-- The linear form `z ↦ ⟨u · z, y⟩`, the coefficient of `y` in `u · z`. -/
noncomputable def coeffForm (u y : Equiv.Perm (Fin n)) : FKAlg R n →ₗ[R] R :=
  { toFun := fun X => act (Finsupp.single u 1) X y
    map_add' := fun X Y => by simp only [act, map_add, MulOpposite.unop_add,
      LinearMap.add_apply, Finsupp.add_apply]
    map_smul' := fun c X => by simp only [act, map_smul, MulOpposite.unop_smul,
      LinearMap.smul_apply, Finsupp.smul_apply, RingHom.id_apply] }

theorem coeffForm_apply (u y : Equiv.Perm (Fin n)) (X : FKAlg R n) :
    coeffForm R u y X = act (Finsupp.single u 1) X y := rfl

end Rep

/-! ### Matrix coefficients of monomials -/

theorem coeffForm_mono (R : Type*) [CommRing R] {n : ℕ} (u y : Equiv.Perm (Fin n))
    (w : List (Gen n)) :
    coeffForm R u y (FKAlg.mono R w) = if actWord u w = some y then 1 else 0 := by
  rw [coeffForm_apply, act_mono_eq]
  rcases actWord u w with _ | v
  · simp
  · simp only [Option.elim_some, Option.some.injEq, Finsupp.single_apply]

end FKNonneg
