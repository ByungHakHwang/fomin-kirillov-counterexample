import FKNonneg.Vendor.SchubertLift.Double
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Rev

/-!
# Schubert polynomials

The Schubert polynomial `𝔖_w ∈ R[x_1, …, x_n]` of `w ∈ S_n` (`schubertPoly`), defined through the
vendored SchubertLift library. `schubertPoly_w0` and `schubertPoly_step` are the two properties by
which §2.1 determines `𝔖_w`, and `schubertPoly_unique` shows that they determine it over a domain.
The file also proves that `𝔖_w` is unchanged by adding fixed points and commutes with base change.
-/

open MvPolynomial

namespace FKNonneg

/-! ### Auxiliary: the bridge `Equiv.Perm (Fin n) → S∞` and restriction to `Fin n` variables -/

namespace SchubertBasic

/-- Embed `Equiv.Perm (Fin n)` into `S∞` (0-based values, fixing every `i ≥ n`). -/
def ofFinPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : SchubertLift.Perm :=
  ⟨σ.extendDomain Fin.equivSubtype, n, fun _ hi =>
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (not_lt.mpr hi)⟩

theorem ofFinPerm_mem_Sn {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ofFinPerm σ ∈ SchubertLift.Perm.Sn n := fun _ hi =>
  Equiv.Perm.extendDomain_apply_not_subtype _ _ (not_lt.mpr hi)

theorem ofFinPerm_apply_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    ofFinPerm σ i = (σ ⟨i, hi⟩ : ℕ) := by
  show σ.extendDomain Fin.equivSubtype i = _
  rw [Equiv.Perm.extendDomain_apply_subtype σ Fin.equivSubtype (b := i) hi]
  rfl

theorem ofFinPerm_apply_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ofFinPerm σ i = (σ i : ℕ) :=
  ofFinPerm_apply_lt σ i.2

theorem ofFinPerm_apply_of_le {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : n ≤ i) :
    ofFinPerm σ i = i :=
  ofFinPerm_mem_Sn σ i hi

theorem ofFinPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    ofFinPerm σ i = if h : i < n then (σ ⟨i, h⟩ : ℕ) else i := by
  split_ifs with h
  · exact ofFinPerm_apply_lt σ h
  · exact ofFinPerm_apply_of_le σ (not_lt.mp h)

theorem ofFinPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ofFinPerm (σ * τ) = ofFinPerm σ * ofFinPerm τ :=
  Subtype.ext (Equiv.Perm.extendDomain_mul _ _ _).symm

theorem ofFinPerm_one {n : ℕ} : ofFinPerm (1 : Equiv.Perm (Fin n)) = 1 :=
  Subtype.ext (Equiv.Perm.extendDomain_one _)

theorem ofFinPerm_injective {n : ℕ} : Function.Injective (ofFinPerm (n := n)) := by
  intro σ τ h
  ext i
  have := congrArg (fun v : SchubertLift.Perm => v i) h
  simpa only [ofFinPerm_apply_fin] using this

theorem ofFinPerm_swap {n : ℕ} (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    ofFinPerm (Equiv.swap i j) = SchubertLift.Perm.s i := by
  ext k
  have hj := j.2
  rw [ofFinPerm_apply, SchubertLift.Perm.s_apply]
  by_cases hk : k < n
  · rw [dite_eq_left hk, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]
  · rw [dite_eq_right hk, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem ofFinPerm_revPerm (n : ℕ) :
    ofFinPerm (Fin.revPerm : Equiv.Perm (Fin n)) = SchubertLift.Perm.w0 n := by
  ext k
  rw [ofFinPerm_apply, SchubertLift.Perm.w0_apply]
  split_ifs with h
  · simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  · rfl

/-- Restriction of a polynomial in `x₀, x₁, …` to the variables `x₀, …, x_{n-1}` (the others go
to `0`). -/
noncomputable def restrictFin (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial ℕ R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => if h : i < n then X ⟨i, h⟩ else 0

theorem rename_val_restrictFin {R : Type*} [CommRing R] {n : ℕ} {f : MvPolynomial ℕ R}
    (hf : SchubertLift.VarsLt f n) : rename Fin.val (restrictFin R n f) = f := by
  rw [restrictFin, ← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply f]
  refine hf.aeval_congr fun i hi => ?_
  simp [hi]

theorem rename_val_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (rename (R := R) (Fin.val : Fin n → ℕ)) :=
  rename_injective _ Fin.val_injective

end SchubertBasic

open SchubertBasic

/-! ### Definition of Schubert polynomials (§2.1) -/

/-- The Schubert polynomial `𝔖_w ∈ R[x_1..x_n]`: the SchubertLift polynomial `sch` of `w`,
restricted to the variables `x_1, …, x_n`. By `schubertPoly_w0`, `schubertPoly_step` and
`schubertPoly_unique`, over a domain this is the definition of §2.1. -/
noncomputable def schubertPoly (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) R :=
  restrictFin R n (SchubertLift.sch (ofFinPerm w))

/-- `𝔖_w` viewed in `ℕ`-indexed variables is the vendored SchubertLift `sch` of `w ∈ S∞`. -/
theorem rename_val_schubertPoly (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rename Fin.val (schubertPoly R w) = SchubertLift.sch (ofFinPerm w) :=
  rename_val_restrictFin (SchubertLift.varsLt_dSch (ofFinPerm_mem_Sn w) _)

/-- `𝔖_{w₀} = x_1^{n-1} x_2^{n-2} ⋯ x_{n-1}`. -/
theorem schubertPoly_w0 (R : Type*) [CommRing R] (n : ℕ) :
    schubertPoly R (Fin.revPerm : Equiv.Perm (Fin n)) = ∏ i : Fin n, X i ^ (n - 1 - (i : ℕ)) := by
  apply rename_val_injective R n
  rw [rename_val_schubertPoly, ofFinPerm_revPerm]
  show SchubertLift.dSch _ (fun _ => (0 : R)) = _
  rw [SchubertLift.dSch_w0, SchubertLift.top, map_prod]
  simp only [map_pow, rename_X, map_zero, sub_zero, Finset.prod_const, Finset.card_range]
  rw [Fin.prod_univ_eq_prod_range (fun i => (X i : MvPolynomial ℕ R) ^ (n - 1 - i))]
  cases n with
  | zero => simp
  | succ m => simp [Finset.prod_range_succ]

/-- `𝔖_{w s_i} = ∂_i 𝔖_w` whenever `w(i) > w(i+1)`, in the form
`(x_i - x_{i+1}) 𝔖_{w s_i} = 𝔖_w - s_i 𝔖_w`, where `s_i` on the right exchanges `x_i` and
`x_{i+1}`. In Lean the positions `i` and `j = i + 1` are 0-based. -/
theorem schubertPoly_step (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (i j : Fin n) (hij : (j : ℕ) = i + 1) (hw : w j < w i) :
    (X i - X j) * schubertPoly R (w * Equiv.swap i j) =
      schubertPoly R w - rename (Equiv.swap i j) (schubertPoly R w) := by
  apply rename_val_injective R n
  have hdesc : SchubertLift.Perm.IsRightDescent (ofFinPerm w) i := by
    show ofFinPerm w (i + 1) < ofFinPerm w i
    rw [← hij, ofFinPerm_apply_fin, ofFinPerm_apply_fin]
    exact hw
  have hfun : (Fin.val ∘ ⇑(Equiv.swap i j) : Fin n → ℕ) = ⇑(SchubertLift.Perm.s i) ∘ Fin.val := by
    funext k
    have := congrArg (fun v : SchubertLift.Perm => v k) (ofFinPerm_swap i j hij)
    simp only [ofFinPerm_apply_fin] at this
    exact this
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename, hfun, ← rename_rename,
    rename_val_schubertPoly, rename_val_schubertPoly, ofFinPerm_mul, ofFinPerm_swap i j hij, hij]
  show _ * SchubertLift.dSch _ (fun _ => (0 : R)) = _
  rw [← SchubertLift.dd_dSch_of_isRightDescent hdesc, SchubertLift.dd_spec,
    SchubertLift.smul_def]

/-- Over a domain, the two properties above determine `𝔖`. -/
theorem schubertPoly_unique (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}
    (S : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R)
    (h0 : S Fin.revPerm = ∏ i : Fin n, X i ^ (n - 1 - (i : ℕ)))
    (hstep : ∀ (w : Equiv.Perm (Fin n)) (i j : Fin n), (j : ℕ) = i + 1 → w j < w i →
      (X i - X j) * S (w * Equiv.swap i j) = S w - rename (Equiv.swap i j) (S w)) :
    S = schubertPoly R := by
  open SchubertLift SchubertLift.Perm in
  have key : ∀ m (w : Equiv.Perm (Fin n)),
      length (w0 n) - length (ofFinPerm w) = m → S w = schubertPoly R w := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w hm
      by_cases hw0 : w = Fin.revPerm
      · rw [hw0, h0, schubertPoly_w0]
      · have hmem := ofFinPerm_mem_Sn w
        have hne : (ofFinPerm w)⁻¹ * w0 n ≠ 1 := by
          intro h
          apply hw0
          apply ofFinPerm_injective
          rw [ofFinPerm_revPerm]
          exact inv_mul_eq_one.mp h
        obtain ⟨i, hi⟩ := exists_isLeftDescent_of_ne_one hne
        have hi2 : i + 2 ≤ n := by
          by_contra hcon
          exact not_isLeftDescent_of_mem_Sn (mul_mem_Sn (inv_mem_Sn hmem) (w0_mem_Sn n))
            (by omega) hi
        have hasc := (isLeftDescent_inv_mul_w0_iff hmem hi2).mp hi
        let a : Fin n := ⟨i, by omega⟩
        let b : Fin n := ⟨i + 1, by omega⟩
        have hab : w a < w b := by
          have h1 : ¬ ofFinPerm w (i + 1) < ofFinPerm w i := hasc
          have h2 := apply_ne_apply_succ (ofFinPerm w) i
          rw [ofFinPerm_apply_lt w (show i < n by omega),
            ofFinPerm_apply_lt w (show i + 1 < n by omega)] at h1 h2
          show (w ⟨i, by omega⟩ : ℕ) < w ⟨i + 1, by omega⟩
          omega
        set w' := w * Equiv.swap a b with hw'
        have hlen : length (ofFinPerm w') = length (ofFinPerm w) + 1 := by
          rw [hw', ofFinPerm_mul, ofFinPerm_swap a b rfl]
          apply length_mul_s_of_lt
          rw [ofFinPerm_apply_lt w (show i < n by omega),
            ofFinPerm_apply_lt w (show i + 1 < n by omega)]
          exact hab
        have hle : length (ofFinPerm w') ≤ length (w0 n) :=
          length_le_length_w0 (ofFinPerm_mem_Sn _)
        have IH := ih _ (by omega) w' rfl
        have hdesc : w' b < w' a := by
          simp only [hw', Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact hab
        have e1 := hstep w' a b rfl hdesc
        have e2 := schubertPoly_step R w' a b rfl hdesc
        have hw'w : w' * Equiv.swap a b = w := by
          rw [hw', mul_assoc, Equiv.swap_mul_self, mul_one]
        rw [hw'w, IH] at e1
        rw [hw'w] at e2
        have e3 := e1.trans e2.symm
        apply rename_val_injective R n
        apply X_sub_X_mul_cancel (show i ≠ i + 1 by omega)
        have := congrArg (rename (Fin.val : Fin n → ℕ)) e3
        simpa only [map_mul, map_sub, rename_X] using this
  funext w
  exact key _ w rfl

/-- A permutation of `[m]` followed by the fixed points `m+1, …, n`, determined by
`extendFix_apply`. -/
def extendFix {m n : ℕ} (hmn : m ≤ n) (w : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  { toFun := fun i => if h : (i : ℕ) < m then Fin.castLE hmn (w ⟨i, h⟩) else i
    invFun := fun i => if h : (i : ℕ) < m then Fin.castLE hmn (w.symm ⟨i, h⟩) else i
    left_inv := fun i => by
      by_cases h : (i : ℕ) < m
      · have h' : ((Fin.castLE hmn (w ⟨i, h⟩) : Fin n) : ℕ) < m := (w ⟨i, h⟩).2
        simp only [h, h', ↓reduceDIte]
        ext
        simp
      · simp only [h, ↓reduceDIte]
    right_inv := fun i => by
      by_cases h : (i : ℕ) < m
      · have h' : ((Fin.castLE hmn (w.symm ⟨i, h⟩) : Fin n) : ℕ) < m := (w.symm ⟨i, h⟩).2
        simp only [h, h', ↓reduceDIte]
        ext
        simp
      · simp only [h, ↓reduceDIte] }

theorem extendFix_apply {m n : ℕ} (hmn : m ≤ n) (w : Equiv.Perm (Fin m)) (i : Fin n) :
    extendFix hmn w i = if h : (i : ℕ) < m then Fin.castLE hmn (w ⟨i, h⟩) else i := rfl

theorem ofFinPerm_extendFix {m n : ℕ} (hmn : m ≤ n) (w : Equiv.Perm (Fin m)) :
    ofFinPerm (extendFix hmn w) = ofFinPerm w := by
  ext k
  rw [ofFinPerm_apply, ofFinPerm_apply]
  by_cases hk : k < m
  · rw [dite_eq_left (show k < n by omega), dite_eq_left hk, extendFix_apply,
      dite_eq_left (show ((⟨k, by omega⟩ : Fin n) : ℕ) < m from hk)]
    rfl
  · rw [dite_eq_right hk]
    split_ifs with h
    · rw [extendFix_apply, dite_eq_right (show ¬ ((⟨k, h⟩ : Fin n) : ℕ) < m from hk)]
    · rfl

/-- Stability: adding fixed points does not change `𝔖_w`. -/
theorem schubertPoly_extendFix (R : Type*) [CommRing R] {m n : ℕ} (hmn : m ≤ n)
    (w : Equiv.Perm (Fin m)) :
    schubertPoly R (extendFix hmn w) = rename (Fin.castLE hmn) (schubertPoly R w) := by
  apply rename_val_injective R n
  rw [rename_rename, show (Fin.val ∘ Fin.castLE hmn : Fin m → ℕ) = Fin.val from rfl,
    rename_val_schubertPoly, rename_val_schubertPoly, ofFinPerm_extendFix]

/-- Base change: `schubertPoly` commutes with every ring homomorphism, so `𝔖_w` over any ring is
the image of `𝔖_w` over `ℤ`. -/
theorem schubertPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (w : Equiv.Perm (Fin n)) : MvPolynomial.map f (schubertPoly R w) = schubertPoly S w := by
  apply rename_val_injective S n
  rw [← map_rename, rename_val_schubertPoly, rename_val_schubertPoly, SchubertLift.map_sch]

end FKNonneg
