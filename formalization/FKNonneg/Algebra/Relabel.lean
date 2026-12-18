import FKNonneg.Algebra.Dunkl
import FKNonneg.Algebra.Cone

/-!
# Algebra maps between Fomin–Kirillov algebras

The restriction `res_S` of §5.1 and Lemma 5.1 (`res`), the identification `E_m ≅ E_{m'}` for
`m = m'` used in the proof of Theorem 1.3 (`FKAlg.castAlgEquiv`), the relabeling automorphisms
`[ij] ↦ [σ(i) σ(j)]` used in the proof of Theorem 2.1 (`FKAlg.relabel`), base change of
coefficients (`FKAlg.map`, which passes from Fomin–Kirillov's integer setting to `ℚ`), and the
involution `ω` of §5.6 with the first assertion of Lemma 5.9 (`omegaAut`). All of them are built
from families satisfying the relations (1.1) (`FKAlg.IsBrFamily`, `FKAlg.liftBr`).
-/

open MvPolynomial

namespace FKNonneg

/-! ### Algebra maps out of `E_n` from families satisfying (1.1) -/

namespace FKAlg

section Lift
variable (R : Type*) [CommRing R] {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- A family `f i j` satisfying the relations (1.1) of `E_n` (with `f i i = 0`). -/
structure IsBrFamily (f : Fin n → Fin n → A) : Prop where
  self : ∀ i, f i i = 0
  anti : ∀ i j, i ≠ j → f j i = -f i j
  sq : ∀ i j, i ≠ j → f i j * f i j = 0
  comm : ∀ i j k l, [i, j, k, l].Nodup → f i j * f k l = f k l * f i j
  tri : ∀ i j k, [i, j, k].Nodup → f i j * f j k + f j k * f k i + f k i * f i j = 0

variable {R} in
/-- The algebra map `E_n → A`, `[ij] ↦ f i j`, of a family satisfying (1.1). -/
noncomputable def liftBr {f : Fin n → Fin n → A} (hf : IsBrFamily f) : FKAlg R n →ₐ[R] A :=
  (presentation_universal R f hf.anti hf.sq hf.comm hf.tri).exists.choose

theorem liftBr_br {f : Fin n → Fin n → A} (hf : IsBrFamily f) (i j : Fin n) :
    liftBr (R := R) hf (br R i j) = f i j := by
  by_cases hij : i = j
  · subst hij
    rw [br_self, map_zero, hf.self]
  · exact (presentation_universal R f hf.anti hf.sq hf.comm hf.tri).exists.choose_spec i j hij

theorem liftBr_gen {f : Fin n → Fin n → A} (hf : IsBrFamily f) (a : Gen n) :
    liftBr (R := R) hf (gen R a) = f a.1.1 a.1.2 := by
  rw [gen_eq_br, liftBr_br]

end Lift

section Families
variable (R : Type*) [CommRing R] {n m : ℕ}

theorem isBrFamily_br : IsBrFamily (fun i j : Fin n => br R i j) where
  self i := br_self R i
  anti i j _ := br_antisymm R i j
  sq i j _ := br_sq R i j
  comm i j k l h := br_comm R i j k l h
  tri i j k h := br_tri R i j k h

theorem isBrFamily_comp {A : Type*} [Ring A] {f : Fin m → Fin m → A} (hf : IsBrFamily f)
    {g : Fin n → Fin m}
    (hg : Function.Injective g) : IsBrFamily (fun i j => f (g i) (g j)) where
  self i := hf.self (g i)
  anti i j h := hf.anti (g i) (g j) (hg.ne h)
  sq i j h := hf.sq (g i) (g j) (hg.ne h)
  comm i j k l h := hf.comm (g i) (g j) (g k) (g l) (by simpa using h.map hg)
  tri i j k h := hf.tri (g i) (g j) (g k) (by simpa using h.map hg)

theorem isBrFamily_neg {A : Type*} [Ring A] {f : Fin n → Fin n → A} (hf : IsBrFamily f) :
    IsBrFamily (fun i j => -f i j) where
  self i := by simp [hf.self i]
  anti i j h := by simp [hf.anti i j h]
  sq i j h := by simp [hf.sq i j h]
  comm i j k l h := by simp [hf.comm i j k l h]
  tri i j k h := by simpa using hf.tri i j k h

theorem isBrFamily_swap {A : Type*} [Ring A] {f : Fin n → Fin n → A} (hf : IsBrFamily f) :
    IsBrFamily (fun i j => f j i) where
  self i := hf.self i
  anti i j h := hf.anti j i (Ne.symm h)
  sq i j h := by rw [hf.anti i j h, neg_mul_neg, hf.sq i j h]
  comm i j k l h := by
    rw [hf.anti i j (by simp_all), hf.anti k l (by simp_all), neg_mul_neg, neg_mul_neg,
      hf.comm i j k l h]
  tri i j k h := by
    have hij : i ≠ j := by simp_all
    have hjk : j ≠ k := by simp_all
    have hki : k ≠ i := by intro e; simp_all
    rw [hf.anti i j hij, hf.anti j k hjk, hf.anti k i hki, neg_mul_neg, neg_mul_neg, neg_mul_neg,
      add_comm, ← add_assoc]
    have := hf.tri i j k h
    rw [← this]; abel

/-- An algebra map sending each generator to `0` or a generator sends each monomial to `0` or a
monomial. -/
theorem algHom_mono_of_gen {m : ℕ} (F : FKAlg R n →ₐ[R] FKAlg R m)
    (hF : ∀ a : Gen n, F (gen R a) = 0 ∨ ∃ b : Gen m, F (gen R a) = gen R b) (w : List (Gen n)) :
    F (mono R w) = 0 ∨ ∃ w' : List (Gen m), F (mono R w) = mono R w' := by
  induction w with
  | nil => exact Or.inr ⟨[], by rw [mono_nil, mono_nil, map_one]⟩
  | cons a w ih =>
    rw [mono_cons, map_mul]
    rcases hF a with h | ⟨b, hb⟩
    · exact Or.inl (by rw [h, zero_mul])
    · rcases ih with h | ⟨w', hw'⟩
      · exact Or.inl (by rw [h, mul_zero])
      · exact Or.inr ⟨b :: w', by rw [hb, hw', mono_cons]⟩

end Families

end FKAlg

/-! ### Restriction to a set of indices (§5.1, Lemma 5.1) -/

/-- The increasing bijection `ι : S → [|S|]`. -/
noncomputable def posIn {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) : Fin S.card :=
  (S.orderIsoOfFin rfl).symm ⟨i, hi⟩

theorem posIn_lt {n : ℕ} (S : Finset (Fin n)) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i < j) : posIn S i hi < posIn S j hj :=
  (S.orderIsoOfFin rfl).symm.lt_iff_lt.mpr (by exact hij)

theorem posIn_inj {n : ℕ} (S : Finset (Fin n)) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    posIn S i hi = posIn S j hj ↔ i = j := by
  unfold posIn
  rw [(S.orderIsoOfFin rfl).symm.injective.eq_iff, Subtype.mk.injEq]

theorem sum_posIn {n : ℕ} {M : Type*} [AddCommMonoid M] (S : Finset (Fin n))
    (g : Fin S.card → M) :
    (∑ j : Fin n, if h : j ∈ S then g (posIn S j h) else 0) = ∑ k, g k := by
  have hF : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ∉ S →
      (if h : j ∈ S then g (posIn S j h) else 0) = 0 := fun j _ hj => dite_eq_right hj
  rw [← Finset.sum_subset (Finset.subset_univ S) hF, ← Finset.sum_coe_sort S,
    ← (S.orderIsoOfFin rfl).symm.toEquiv.sum_comp g]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dite_eq_left x.2]
  rfl

namespace FKAlg

/-- The family `[ij] ↦ [ι i, ι j]` on `S`, `0` off `S`. -/
noncomputable def resFamily (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n))
    (i j : Fin n) : FKAlg R S.card :=
  if h : i ∈ S ∧ j ∈ S then br R (posIn S i h.1) (posIn S j h.2) else 0

theorem isBrFamily_res (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n)) :
    IsBrFamily (resFamily R S) where
  self i := by unfold resFamily; split <;> simp [br_self]
  anti i j _ := by
    unfold resFamily
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [hi, hj, br_antisymm R (posIn S i hi)]
      · simp [hi, hj]
    · simp [hi]
  sq i j _ := by unfold resFamily; split <;> simp [br_sq]
  comm i j k l h := by
    unfold resFamily
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
      by_cases hl : l ∈ S <;> simp only [hi, hj, hk, hl, and_self, dite_true, dite_false,
        and_false, false_and, zero_mul, mul_zero]
    apply br_comm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
    simp only [posIn_inj]
    tauto
  tri i j k h := by
    unfold resFamily
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
      simp only [hi, hj, hk, and_self, dite_true, dite_false,
        and_false, false_and, zero_mul, mul_zero, add_zero]
    apply br_tri
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
    simp only [posIn_inj]
    tauto

end FKAlg

/-- `res_S : E_n → E_{|S|}` of §5.1, determined by `res_br`. -/
noncomputable def res (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n)) :
    FKAlg R n →ₐ[R] FKAlg R S.card := FKAlg.liftBr (FKAlg.isBrFamily_res R S)

open FKAlg in
theorem res_br (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    res R S (br R i j) =
      if h : i ∈ S ∧ j ∈ S then br R (posIn S i h.1) (posIn S j h.2) else 0 :=
  liftBr_br R (isBrFamily_res R S) i j

open FKAlg in
theorem res_gen (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n)) (a : Gen n) :
    res R S (gen R a) = 0 ∨ ∃ b : Gen S.card, res R S (gen R a) = gen R b := by
  rw [gen_eq_br, res_br]
  split
  · next h => exact Or.inr ⟨⟨(posIn S a.1.1 h.1, posIn S a.1.2 h.2), posIn_lt S h.1 h.2 a.2⟩,
      by rw [gen_eq_br]⟩
  · exact Or.inl rfl

/-- Lemma 5.1: `res_S(E_n⁺) ⊆ E_{|S|}⁺`. -/
theorem res_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (S : Finset (Fin n)) (x : FKAlg K n) (hx : x ∈ Eplus K n) : res K S x ∈ Eplus K S.card :=
  Eplus_map_of_mono K (res K S).toLinearMap
    (FKAlg.algHom_mono_of_gen K (res K S) (res_gen K S)) hx

open FKAlg in
/-- Lemma 5.1: `res_S(θ_i) = θ_{ι(i)}` for `i ∈ S`, and `res_S(θ_i) = 0` for `i ∉ S`. -/
theorem res_theta (R : Type*) [CommRing R] {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    res R S (theta R i) = if h : i ∈ S then theta R (posIn S i h) else 0 := by
  unfold theta
  rw [map_sum]
  simp only [res_br]
  split
  · next hi =>
    simp only [hi, true_and]
    exact sum_posIn S (fun k => br R (posIn S i hi) k)
  · next hi => simp [hi]

/-! ### `E_m ≅ E_{m'}` for `m = m'` (proof of Theorem 1.3) -/

/-- `E_m ≅ E_{m'}` for `m = m'`, determined by `castAlgEquiv_br`. -/
noncomputable def FKAlg.castAlgEquiv (R : Type*) [CommRing R] {m m' : ℕ} (h : m = m') :
    FKAlg R m ≃ₐ[R] FKAlg R m' := h ▸ AlgEquiv.refl

open FKAlg in
theorem FKAlg.castAlgEquiv_br (R : Type*) [CommRing R] {m m' : ℕ} (h : m = m') (i j : Fin m) :
    castAlgEquiv R h (br R i j) = br R (Fin.cast h i) (Fin.cast h j) := by
  subst h
  rfl

open FKAlg in
theorem FKAlg.castAlgEquiv_evalTheta (R : Type*) [CommRing R] {m m' : ℕ} (h : m = m')
    {σ : Type*} (v : σ → ℕ) (p : MvPolynomial σ R) :
    castAlgEquiv R h (evalTheta R m v p) = evalTheta R m' v p := by
  subst h
  rfl

theorem FKAlg.castAlgEquiv_mem_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m m' : ℕ} (h : m = m') (x : FKAlg K m) :
    FKAlg.castAlgEquiv K h x ∈ Eplus K m' ↔ x ∈ Eplus K m := by
  subst h
  rfl

/-! ### Relabeling indices; base change of coefficients -/

namespace FKAlg

/-- The algebra map `[ij] ↦ [σ i, σ j]`; `relabel` is the corresponding automorphism. -/
noncomputable def relabelHom (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    FKAlg R n →ₐ[R] FKAlg R n :=
  liftBr (isBrFamily_comp (isBrFamily_br R) σ.injective)

theorem relabelHom_br (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    relabelHom R σ (br R i j) = br R (σ i) (σ j) :=
  liftBr_br R _ i j

theorem relabelHom_comp (R : Type*) [CommRing R] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (relabelHom R σ).comp (relabelHom R τ) = relabelHom R (σ * τ) :=
  algHom_ext R fun a => by
    rw [AlgHom.comp_apply, gen_eq_br, relabelHom_br, relabelHom_br, relabelHom_br]
    rfl

theorem relabelHom_one (R : Type*) [CommRing R] {n : ℕ} :
    relabelHom R (1 : Equiv.Perm (Fin n)) = AlgHom.id R (FKAlg R n) :=
  algHom_ext R fun a => by
    rw [gen_eq_br, relabelHom_br]
    rfl

/-- The automorphism `[ij] ↦ [σ i, σ j]` of `E_n`, determined by `relabel_br`. -/
noncomputable def relabel (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    FKAlg R n ≃ₐ[R] FKAlg R n :=
  AlgEquiv.ofAlgHom (relabelHom R σ) (relabelHom R σ⁻¹)
    (by rw [relabelHom_comp, mul_inv_cancel, relabelHom_one])
    (by rw [relabelHom_comp, inv_mul_cancel, relabelHom_one])

theorem relabel_br (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    relabel R σ (br R i j) = br R (σ i) (σ j) :=
  relabelHom_br R σ i j

theorem relabel_theta (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    relabel R σ (theta R i) = theta R (σ i) := by
  unfold theta
  rw [map_sum]
  simp only [relabel_br]
  exact Equiv.sum_comp σ (fun j => br R (σ i) j)

theorem relabel_mono (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (w : List (Gen n)) :
    relabel R σ (mono R w) = (w.map fun a => br R (σ a.1.1) (σ a.1.2)).prod := by
  unfold mono
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [Function.comp_apply, gen_eq_br, relabel_br]

/-- The `R`-algebra structure on `E_n` over `S` given by `f : R →+* S`. -/
noncomputable abbrev mapAlgebra {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    Algebra R (FKAlg S n) :=
  Algebra.compHom (FKAlg S n) f

/-- Base change of coefficients along `f : R →+* S`, determined by `map_gen` and
`map_algebraMap`. -/
noncomputable def map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} :
    FKAlg R n →+* FKAlg S n :=
  letI := mapAlgebra f n
  (liftBr (R := R) (isBrFamily_br S (n := n))).toRingHom

theorem map_br {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (i j : Fin n) :
    map f (br R i j) = br S i j := by
  let _ := mapAlgebra f n
  exact liftBr_br R (isBrFamily_br S (n := n)) i j

theorem map_gen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (a : Gen n) :
    map f (gen R a) = gen S a := by
  rw [gen_eq_br, gen_eq_br, map_br]

theorem map_algebraMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (c : R) :
    map f (algebraMap R (FKAlg R n) c) = algebraMap S (FKAlg S n) (f c) := by
  let _ := mapAlgebra f n
  exact (liftBr (R := R) (isBrFamily_br S (n := n))).commutes c

theorem map_mono {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (w : List (Gen n)) : map f (mono R w) = mono S w := by
  unfold mono
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [Function.comp_apply, map_gen]

theorem map_theta {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (i : Fin n) :
    map f (theta R i) = theta S i := by
  unfold theta
  rw [map_sum]
  simp only [map_br]

theorem map_thetaN {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (i : ℕ) :
    map f (thetaN R n i) = thetaN S n i := by
  unfold thetaN
  split
  · exact map_theta f _
  · exact map_zero _

theorem map_evalTheta {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    {σ : Type*} (v : σ → ℕ) (p : MvPolynomial σ R) :
    map f (evalTheta R n v p) = evalTheta S n v (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, MvPolynomial.algHom_C, MvPolynomial.algHom_C, map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.map_X, evalTheta_X, evalTheta_X,
      map_thetaN]

theorem map_mem_Eplus_of_mem_EplusNat (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {x : FKAlg ℤ n} (hx : x ∈ EplusNat ℤ n) :
    map (Int.castRingHom K) x ∈ Eplus K n := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [map_mono]
    exact mono_mem_Eplus K w
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
end FKAlg

/-! ### The involution `ω` of §5.6; the first assertion of Lemma 5.9 -/

namespace FKAlg

/-- The algebra map `[ij] ↦ [n+1-j, n+1-i]`; `omegaAut` is the corresponding automorphism `ω`. -/
noncomputable def omegaHom (R : Type*) [CommRing R] (n : ℕ) : FKAlg R n →ₐ[R] FKAlg R n :=
  liftBr (isBrFamily_swap (isBrFamily_comp (isBrFamily_br R (n := n)) Fin.rev_injective))

theorem omegaHom_br (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) :
    omegaHom R n (br R i j) = br R (Fin.rev j) (Fin.rev i) :=
  liftBr_br R _ i j

theorem omegaHom_omegaHom (R : Type*) [CommRing R] (n : ℕ) :
    (omegaHom R n).comp (omegaHom R n) = AlgHom.id R (FKAlg R n) :=
  algHom_ext R fun a => by
    rw [AlgHom.comp_apply, gen_eq_br, omegaHom_br, omegaHom_br, Fin.rev_rev, Fin.rev_rev]
    rfl

end FKAlg

/-- The involution `ω` of §5.6 [FK99, §11.1], determined by `omegaAut_br`. -/
noncomputable def omegaAut (R : Type*) [CommRing R] (n : ℕ) : FKAlg R n ≃ₐ[R] FKAlg R n :=
  AlgEquiv.ofAlgHom (FKAlg.omegaHom R n) (FKAlg.omegaHom R n) (FKAlg.omegaHom_omegaHom R n)
    (FKAlg.omegaHom_omegaHom R n)

open FKAlg in
/-- `ω([ij]) = [n+1-j, n+1-i]` (`Fin.rev` is `i ↦ n+1-i` in the paper's 1-based indices). -/
theorem omegaAut_br (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) :
    omegaAut R n (br R i j) = br R (Fin.rev j) (Fin.rev i) :=
  omegaHom_br R i j

/-- Lemma 5.9: `ω² = id`. -/
theorem omegaAut_omegaAut (R : Type*) [CommRing R] (n : ℕ) (x : FKAlg R n) : omegaAut R n (omegaAut R n x) = x :=
  DFunLike.congr_fun (FKAlg.omegaHom_omegaHom R n) x

open FKAlg in
theorem omegaAut_gen (R : Type*) [CommRing R] {n : ℕ} (a : Gen n) :
    omegaAut R n (gen R a) = gen R ⟨(Fin.rev a.1.2, Fin.rev a.1.1), Fin.rev_lt_rev.mpr a.2⟩ := by
  rw [gen_eq_br, omegaAut_br, gen_eq_br]

/-- Lemma 5.9: `ω(E_n⁺) = E_n⁺`. -/
theorem omegaAut_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) :
    (omegaAut K n) '' (Eplus K n : Set (FKAlg K n)) = Eplus K n := by
  have hsub : ∀ x ∈ Eplus K n, omegaAut K n x ∈ Eplus K n := fun x hx =>
    Eplus_map_of_mono K (omegaAut K n).toAlgHom.toLinearMap
      (FKAlg.algHom_mono_of_gen K (omegaAut K n).toAlgHom
        (fun a => Or.inr ⟨_, omegaAut_gen K a⟩)) hx
  refine Set.Subset.antisymm ?_ fun x hx => ⟨omegaAut K n x, hsub x hx, omegaAut_omegaAut K n x⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hsub x hx

open FKAlg in
/-- `ω(θ_i) = -θ_{n+1-i}` [FK99, (11.2)]. -/
theorem omegaAut_theta (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    omegaAut R n (theta R i) = -theta R (Fin.rev i) := by
  unfold theta
  rw [map_sum, ← Finset.sum_neg_distrib]
  simp only [omegaAut_br]
  rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.revPerm_apply, Fin.rev_rev, br_antisymm]

end FKNonneg
