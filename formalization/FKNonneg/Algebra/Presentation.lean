import FKNonneg.Algebra.Defs

/-!
# The presentation (1.1) of `E_n`

The elements `[ij]` (`br`) satisfy `[ji] = -[ij]` and the relations (1.1), and `E_n` has the
universal property of the presentation of §1 by these generators and relations
(`presentation_universal`), so the presentations of §1 and §2.1 agree. The file also shows that the
monomials span `E_n`, with the resulting extensionality and induction principles.
-/

namespace FKNonneg

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

/-! ### Auxiliary lemmas -/

private theorem br_of_lt' {i j : Fin n} (h : i < j) : br R i j = gen R ⟨(i, j), h⟩ := by
  simp [br, h]

private theorem br_of_gt' {i j : Fin n} (h : j < i) : br R i j = -gen R ⟨(j, i), h⟩ := by
  simp [br, h, not_lt_of_gt h]

private theorem gen_sq' (a : Gen n) : gen R a * gen R a = 0 := by
  have := RingQuot.mkAlgHom_rel R (FKRel.sq (R := R) a)
  rw [map_mul, map_zero] at this
  exact this

private theorem gen_comm' (a b : Gen n)
    (h : a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2) :
    gen R a * gen R b = gen R b * gen R a := by
  have := RingQuot.mkAlgHom_rel R (FKRel.comm (R := R) a b h)
  rw [map_mul, map_mul] at this
  exact this

private theorem gen_tri₁ (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    gen R ⟨(i, j), hij⟩ * gen R ⟨(j, k), hjk⟩ =
      gen R ⟨(j, k), hjk⟩ * gen R ⟨(i, k), hij.trans hjk⟩ +
        gen R ⟨(i, k), hij.trans hjk⟩ * gen R ⟨(i, j), hij⟩ := by
  have := RingQuot.mkAlgHom_rel R (FKRel.tri₁ (R := R) i j k hij hjk)
  rw [map_mul, map_add, map_mul, map_mul] at this
  exact this

private theorem gen_tri₂ (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    gen R ⟨(j, k), hjk⟩ * gen R ⟨(i, j), hij⟩ =
      gen R ⟨(i, k), hij.trans hjk⟩ * gen R ⟨(j, k), hjk⟩ +
        gen R ⟨(i, j), hij⟩ * gen R ⟨(i, k), hij.trans hjk⟩ := by
  have := RingQuot.mkAlgHom_rel R (FKRel.tri₂ (R := R) i j k hij hjk)
  rw [map_mul, map_add, map_mul, map_mul] at this
  exact this

/-- `br i j = ε • gen a` for some sign `ε` and some generator with endpoints `{i, j}`. -/
private theorem br_eq_sign (i j : Fin n) (h : i ≠ j) :
    ∃ (a : Gen n) (ε : R), ((a.1.1 = i ∧ a.1.2 = j) ∨ (a.1.1 = j ∧ a.1.2 = i)) ∧
      br R i j = ε • gen R a := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨⟨(i, j), h⟩, 1, Or.inl ⟨rfl, rfl⟩, by rw [br_of_lt' R h, one_smul]⟩
  · exact ⟨⟨(j, i), h⟩, -1, Or.inr ⟨rfl, rfl⟩, by rw [br_of_gt' R h, neg_one_smul]⟩

/-- The three-term relation for `x < y < z` in the order `(x, y, z)` (from `tri₁`). -/
private theorem br_tri_lt (x y z : Fin n) (hxy : x < y) (hyz : y < z) :
    br R x y * br R y z + br R y z * br R z x + br R z x * br R x y = 0 := by
  rw [br_of_lt' R hxy, br_of_lt' R hyz, br_of_gt' R (hxy.trans hyz), gen_tri₁ R x y z hxy hyz]
  simp only [mul_neg, neg_mul]
  abel

/-- The three-term relation for `x < y < z` in the order `(x, z, y)` (from `tri₂`). -/
private theorem br_tri_gt (x y z : Fin n) (hxy : x < y) (hyz : y < z) :
    br R x z * br R z y + br R z y * br R y x + br R y x * br R x z = 0 := by
  rw [br_of_lt' R (hxy.trans hyz), br_of_gt' R hyz, br_of_gt' R hxy]
  simp only [mul_neg, neg_mul, neg_neg, gen_tri₂ R x y z hxy hyz]
  abel

private theorem rot3 {A : Type*} [AddCommGroup A] {a b c : A} (h : a + b + c = 0) :
    b + c + a = 0 := by
  rw [← h]; abel

private theorem mono_append' (w w' : List (Gen n)) : mono R (w ++ w') = mono R w * mono R w' := by
  simp [mono, List.prod_append]

private theorem gen_eq_br' (a : Gen n) : gen R a = br R a.1.1 a.1.2 := by
  rw [br_of_lt' R a.2]

private theorem algHom_ext' {A : Type*} [Semiring A] [Algebra R A] {f g : FKAlg R n →ₐ[R] A}
    (h : ∀ a : Gen n, f (gen R a) = g (gen R a)) : f = g :=
  RingQuot.ringQuot_ext' (S := R) f g (FreeAlgebra.hom_ext (funext h))

/-- The span of the monomials is closed under multiplication. -/
private theorem mul_mem_span_mono {x y : FKAlg R n}
    (hx : x ∈ Submodule.span R (Set.range (mono R (n := n))))
    (hy : y ∈ Submodule.span R (Set.range (mono R (n := n)))) :
    x * y ∈ Submodule.span R (Set.range (mono R (n := n))) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w', rfl⟩ := hy
      exact Submodule.subset_span ⟨w ++ w', mono_append' R w w'⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

end FKAlg

/-! ### The presentations of §1 and §2.1 agree -/

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

theorem br_antisymm (i j : Fin n) : br R j i = -br R i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [br_of_gt' R h, br_of_lt' R h]
  · simp [br]
  · rw [br_of_lt' R h, br_of_gt' R h, neg_neg]
theorem br_self (i : Fin n) : br R i i = 0 := by
  simp [br]
theorem br_sq (i j : Fin n) : br R i j * br R i j = 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [br_of_lt' R h, gen_sq']
  · simp [br]
  · rw [br_of_gt' R h, neg_mul_neg, gen_sq']
theorem br_comm (i j k l : Fin n) (h : [i, j, k, l].Nodup) :
    br R i j * br R k l = br R k l * br R i j := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    not_or, List.nodup_nil, and_true] at h
  obtain ⟨⟨hij, hik, hil⟩, ⟨hjk, hjl⟩, hkl⟩ := h
  obtain ⟨a, ε, ha, hab⟩ := br_eq_sign R i j hij
  obtain ⟨b, δ, hb, hb'⟩ := br_eq_sign R k l hkl
  rw [hab, hb', smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ε δ,
    gen_comm' R a b (by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        subst h1 h2 h3 h4 <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩)]
theorem br_tri (i j k : Fin n) (h : [i, j, k].Nodup) :
    br R i j * br R j k + br R j k * br R k i + br R k i * br R i j = 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    not_or, List.nodup_nil, and_true] at h
  obtain ⟨⟨hij, hik⟩, hjk⟩ := h
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hik with h2 | h2 <;>
    rcases lt_or_gt_of_ne hjk with h3 | h3
  · exact br_tri_lt R i j k h1 h3
  · exact br_tri_gt R i k j h2 h3
  · exact absurd (h2.trans h1) (lt_asymm h3)
  · exact rot3 (br_tri_lt R k i j h2 h1)
  · exact rot3 (rot3 (br_tri_gt R j i k h1 h2))
  · exact absurd (h1.trans h2) (lt_asymm h3)
  · exact rot3 (rot3 (br_tri_lt R j k i h3 h2))
  · exact rot3 (br_tri_gt R k j i h3 h1)

/-- The presentation of §1: `E_n` is universal for families `f i j` (`i ≠ j`) with
`f j i = -f i j` and the relations (1.1). -/
theorem presentation_universal {A : Type*} [Ring A] [Algebra R A] (f : Fin n → Fin n → A)
    (hanti : ∀ i j, i ≠ j → f j i = -f i j)
    (hsq : ∀ i j, i ≠ j → f i j * f i j = 0)
    (hcomm : ∀ i j k l, [i, j, k, l].Nodup → f i j * f k l = f k l * f i j)
    (htri : ∀ i j k, [i, j, k].Nodup → f i j * f j k + f j k * f k i + f k i * f i j = 0) :
    ∃! φ : FKAlg R n →ₐ[R] A, ∀ i j, i ≠ j → φ (br R i j) = f i j := by
  let F : FreeAlgebra R (Gen n) →ₐ[R] A := FreeAlgebra.lift R fun a => f a.1.1 a.1.2
  have hF : ∀ ⦃x y⦄, FKRel R n x y → F x = F y := by
    intro x y hxy
    cases hxy with
    | sq a =>
      simp only [F, map_mul, map_zero, FreeAlgebra.lift_ι_apply]
      exact hsq _ _ a.2.ne
    | comm a b h =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [F, map_mul, FreeAlgebra.lift_ι_apply]
      refine hcomm _ _ _ _ ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        not_or, List.nodup_nil, and_true]
      exact ⟨⟨a.2.ne, h1, h2⟩, ⟨h3, h4⟩, b.2.ne⟩
    | tri₁ i j k hij hjk =>
      simp only [F, map_mul, map_add, FreeAlgebra.lift_ι_apply]
      have h := htri i j k (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          not_or, List.nodup_nil, and_true]
        exact ⟨⟨hij.ne, (hij.trans hjk).ne⟩, hjk.ne⟩)
      rw [hanti i k (hij.trans hjk).ne] at h
      simp only [mul_neg, neg_mul] at h
      rw [← sub_eq_zero, ← h]
      abel
    | tri₂ i j k hij hjk =>
      simp only [F, map_mul, map_add, FreeAlgebra.lift_ι_apply]
      have h := htri i k j (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          not_or, List.nodup_nil, and_true]
        exact ⟨⟨(hij.trans hjk).ne, hij.ne⟩, hjk.ne'⟩)
      rw [hanti j k hjk.ne, hanti i j hij.ne] at h
      simp only [mul_neg, neg_mul] at h
      rw [← sub_eq_zero, ← h]
      abel
  let φ : FKAlg R n →ₐ[R] A := RingQuot.liftAlgHom R ⟨F, hF⟩
  have hgen : ∀ a : Gen n, φ (gen R a) = f a.1.1 a.1.2 := by
    intro a
    exact (RingQuot.liftAlgHom_mkAlgHom_apply R F hF (FreeAlgebra.ι R a)).trans
      (FreeAlgebra.lift_ι_apply _ _)
  refine ⟨φ, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [br_of_lt' R h, hgen]
    · rw [br_of_gt' R h, map_neg, hgen, hanti j i h.ne]
  · intro ψ hψ
    refine algHom_ext' R fun a => ?_
    rw [hgen, gen_eq_br', hψ _ _ a.2.ne]

end FKAlg

/-! ### The monomials span `E_n`; extensionality -/

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

theorem mono_nil : mono R ([] : List (Gen n)) = 1 := by
  simp [mono]

theorem mono_cons (a : Gen n) (w : List (Gen n)) : mono R (a :: w) = gen R a * mono R w := by
  simp [mono]

theorem mono_append (w w' : List (Gen n)) : mono R (w ++ w') = mono R w * mono R w' :=
  mono_append' R w w'

theorem gen_eq_br (a : Gen n) : gen R a = br R a.1.1 a.1.2 := gen_eq_br' R a

theorem span_mono : Submodule.span R (Set.range (mono R (n := n))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (FKRel R n) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], rfl⟩)
  | grade1 a => exact Submodule.subset_span ⟨[a], show mono R [a] = gen R a by simp [mono]⟩
  | mul a b ha hb => rw [map_mul]; exact mul_mem_span_mono R ha hb
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

theorem induction_mono {P : FKAlg R n → Prop} (x : FKAlg R n) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : R) x, P x → P (c • x))
    (hmono : ∀ w, P (mono R w)) : P x := by
  have hx : x ∈ Submodule.span R (Set.range (mono R (n := n))) := by
    rw [span_mono]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨w, rfl⟩ := hx; exact hmono w
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : FKAlg R n →ₐ[R] A}
    (h : ∀ a : Gen n, f (gen R a) = g (gen R a)) : f = g := algHom_ext' R h

theorem linearMap_ext_mono {M : Type*} [AddCommMonoid M] [Module R M] {f g : FKAlg R n →ₗ[R] M}
    (h : ∀ w, f (mono R w) = g (mono R w)) : f = g :=
  LinearMap.ext_on_range (span_mono R) h

end FKAlg

end FKNonneg
