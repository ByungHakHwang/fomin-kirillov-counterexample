import FKNonneg.Schubert.Basic
import FKNonneg.Schubert.Code
import FKNonneg.Symm.Schur
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Grassmannian Schubert polynomials are Schur polynomials

The formula [Mac91, (4.8)], which §2.1 cites without proof: if `w ∈ S_n` is Grassmannian with
descent at `k` and shape `λ`, then `𝔖_w = s_λ(x_1, …, x_k)` (`schubertPoly_grassmannian`). The
proof formalized here is outlined below.

## Proof of [Mac91, (4.8)]

Let `w` be Grassmannian with descent at `k` and shape `λ`.

1. **Dominant permutations** (`schubertPoly_dominant`): if the code `c` of `u` is weakly
   decreasing, then `𝔖_u = x^c`. Induction on `∑ᵢ (n - 1 - i - cᵢ)`: if no two adjacent code
   entries are equal then `u` has a descent everywhere and is `w₀` (`schubertPoly_w0`);
   otherwise, for the smallest `i` with `cᵢ = c_{i+1}`, `u' = u sᵢ` is dominant with code
   `c + eᵢ` (`Grass.code_mul_swap_*`), and `𝔖_u = ∂ᵢ x^{c + eᵢ} = x^c` (`schubertPoly_step`).
2. **Reduction to `w₀^{(k)}`**: `u = w · w₀^{(k)}` (`Grass.revFirst`: reverse the first `k`
   positions) is dominant with code `λ + δ_k` (`Grass.code_mul_revFirst_of_lt`,
   `Grass.rowLen_shape`), and `ℓ(u) = ℓ(w) + ℓ(w₀^{(k)})` (vendored
   `length_mul_of_strictMonoOn`), so `𝔖_w = ∂_{w₀^{(k)}} x^{λ+δ_k}` (`Grass.sch_ofFinPerm_grass`).
3. **`∂_{w₀^{(k)}} x^{λ+δ} = s_λ(x_1..x_k)`** (`Grass.ddPerm_w0_xpow_betaNumber`), without the
   antisymmetrizer formula: with `D = ∂_{w₀^{(k)}}`, `D(σ f) = sgn(σ) D f` for `σ ∈ S_k`
   (`Grass.ddPerm_w0_ofFinPerm_smul`), so `D a_α = k! · D x^α` for every alternant
   (`Grass.ddPerm_w0_rename_alternant`); `D` is linear over polynomials symmetric in
   `x_1..x_k` (`Grass.ddPerm_mul_of_smul_eq`) and `D x^δ = 1`. Applying `D` to Tau Ceti's
   bialternant formula `s_λ a_δ = a_{λ+δ}` gives `k! · s_λ = k! · D x^{λ+δ}` over `ℤ`; cancel
   `k!` and base change to any commutative ring (`TauCeti.map_schurPoly`, vendored `map_ddPerm`).
-/

open MvPolynomial

namespace FKNonneg

/-! ### Dominant permutations -/

/-- `w` is dominant: its code is weakly decreasing. -/
def IsDominant {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop := Antitone (code w)

/-! #### Auxiliary: the code under `w ↦ w sᵢ`, and dominant permutations -/

namespace Grass

variable {n : ℕ}

theorem mem_code_filter {w : Equiv.Perm (Fin n)} {i t : Fin n} :
    t ∈ (Finset.univ.filter fun j => i < j ∧ w j < w i) ↔ i < t ∧ w t < w i := by
  simp

theorem code_le (w : Equiv.Perm (Fin n)) (i : Fin n) : code w i ≤ n - 1 - i := by
  unfold code
  calc _ ≤ (Finset.Ioi i).card :=
        Finset.card_le_card fun j hj => by
          rw [mem_code_filter] at hj
          exact Finset.mem_Ioi.mpr hj.1
    _ = n - 1 - i := Fin.card_Ioi i

/-- An ascent does not increase the code. -/
theorem code_le_of_lt (w : Equiv.Perm (Fin n)) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (h : w i < w j) : code w i ≤ code w j := by
  unfold code
  apply Finset.card_le_card
  intro t ht
  rw [mem_code_filter] at ht ⊢
  refine ⟨?_, ht.2.trans h⟩
  have htj : t ≠ j := by
    rintro rfl
    exact absurd ht.2 (not_lt.mpr h.le)
  rw [Fin.lt_def] at ht ⊢
  have := Fin.val_ne_of_ne htj
  omega

/-- A descent strictly decreases the code. -/
theorem code_lt_of_lt (w : Equiv.Perm (Fin n)) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (h : w j < w i) : code w j < code w i := by
  unfold code
  have hsub : (Finset.univ.filter fun t => j < t ∧ w t < w j) ⊆
      (Finset.univ.filter fun t => i < t ∧ w t < w i) := by
    intro t ht
    rw [mem_code_filter] at ht ⊢
    refine ⟨?_, ht.2.trans h⟩
    rw [Fin.lt_def] at ht ⊢
    omega
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨j, ?_, ?_⟩
  · rw [mem_code_filter]
    exact ⟨by rw [Fin.lt_def]; omega, h⟩
  · rw [mem_code_filter]
    exact fun h' => lt_irrefl _ h'.1

theorem code_mul_swap_self (w : Equiv.Perm (Fin n)) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (h : w i < w j) : code (w * Equiv.swap i j) i = code w j + 1 := by
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  unfold code
  rw [← Finset.card_insert_of_notMem (s := Finset.univ.filter fun t => j < t ∧ w t < w j)
    (a := j) (by rw [mem_code_filter]; exact fun h' => lt_irrefl _ h'.1)]
  congr 1
  ext t
  rw [mem_code_filter, Finset.mem_insert, mem_code_filter]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  constructor
  · rintro ⟨hit, ht⟩
    by_cases htj : t = j
    · exact Or.inl htj
    · right
      have hti : t ≠ i := ne_of_gt hit
      rw [Equiv.swap_apply_of_ne_of_ne hti htj] at ht
      refine ⟨?_, ht⟩
      rw [Fin.lt_def] at hit ⊢
      have := Fin.val_ne_of_ne htj
      omega
  · rintro (rfl | ⟨hjt, ht⟩)
    · rw [Equiv.swap_apply_right]
      exact ⟨by rw [Fin.lt_def]; omega, h⟩
    · have hti : t ≠ i := by
        rintro rfl
        rw [Fin.lt_def] at hjt
        omega
      have htj : t ≠ j := ne_of_gt hjt
      rw [Equiv.swap_apply_of_ne_of_ne hti htj]
      refine ⟨?_, ht⟩
      rw [Fin.lt_def] at hjt ⊢
      omega

theorem code_mul_swap_succ (w : Equiv.Perm (Fin n)) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (h : w i < w j) : code (w * Equiv.swap i j) j = code w i := by
  unfold code
  congr 1
  ext t
  rw [mem_code_filter, mem_code_filter]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  constructor
  · rintro ⟨hjt, ht⟩
    have hti : t ≠ i := by
      rintro rfl
      rw [Fin.lt_def] at hjt
      omega
    have htj : t ≠ j := ne_of_gt hjt
    rw [Equiv.swap_apply_of_ne_of_ne hti htj] at ht
    refine ⟨?_, ht⟩
    rw [Fin.lt_def] at hjt ⊢
    omega
  · rintro ⟨hit, ht⟩
    have htj : t ≠ j := by
      rintro rfl
      exact absurd ht (not_lt.mpr h.le)
    have hti : t ≠ i := ne_of_gt hit
    rw [Equiv.swap_apply_of_ne_of_ne hti htj]
    refine ⟨?_, ht⟩
    rw [Fin.lt_def] at hit ⊢
    have := Fin.val_ne_of_ne htj
    omega

theorem code_mul_swap_of_ne (w : Equiv.Perm (Fin n)) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    {m : Fin n} (hmi : m ≠ i) (hmj : m ≠ j) : code (w * Equiv.swap i j) m = code w m := by
  unfold code
  refine (Finset.card_equiv (Equiv.swap i j) fun t => ?_).symm
  rw [mem_code_filter, mem_code_filter]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj, Equiv.swap_apply_self]
  apply and_congr_left'
  have hmi' := Fin.val_ne_of_ne hmi
  have hmj' := Fin.val_ne_of_ne hmj
  rw [Fin.lt_def, Fin.lt_def]
  rcases eq_or_ne t i with rfl | hti
  · rw [Equiv.swap_apply_left]
    omega
  rcases eq_or_ne t j with rfl | htj
  · rw [Equiv.swap_apply_right]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hti htj]

theorem strictAnti_of_adjacent {α : Type*} [Preorder α] (f : Fin n → α)
    (h : ∀ a b : Fin n, (b : ℕ) = a + 1 → f b < f a) : StrictAnti f := by
  intro a b hab
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  rw [Fin.mk_lt_mk] at hab
  induction b, hab using Nat.le_induction with
  | base => exact h _ _ rfl
  | succ m hm ih => exact (h ⟨m, by omega⟩ ⟨m + 1, hb⟩ rfl).trans (ih (by omega))

theorem eq_revPerm_of_strictAnti (w : Equiv.Perm (Fin n)) (hw : StrictAnti w) :
    w = Fin.revPerm := by
  have hmono : StrictMono fun t => Fin.rev (w t) := fun a b hab => Fin.rev_lt_rev.mpr (hw hab)
  have hsurj : Function.Surjective fun t => Fin.rev (w t) := fun t =>
    ⟨w.symm (Fin.rev t), by simp⟩
  let e := StrictMono.orderIsoOfSurjective _ hmono hsurj
  ext t
  have := Fin.coe_orderIso_apply e t
  simp only [e, StrictMono.coe_orderIsoOfSurjective, Fin.val_rev] at this
  rw [Fin.revPerm_apply, Fin.val_rev]
  omega

theorem code_revPerm (i : Fin n) : code (Fin.revPerm : Equiv.Perm (Fin n)) i = n - 1 - i := by
  rw [← Fin.card_Ioi i]
  unfold code
  congr 1
  ext t
  rw [mem_code_filter, Finset.mem_Ioi, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  exact and_iff_left_of_imp id

theorem rename_swap_prod_X_pow (R : Type*) [CommRing R] (c : Fin n → ℕ) {i j : Fin n}
    (hc : c i = c j) :
    rename (Equiv.swap i j) (∏ t, (X t : MvPolynomial (Fin n) R) ^ c t) = ∏ t, X t ^ c t := by
  rw [map_prod]
  simp only [map_pow, rename_X]
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun t => ?_
  congr 1
  rcases eq_or_ne t i with rfl | hti
  · rw [Equiv.swap_apply_left, hc]
  rcases eq_or_ne t j with rfl | htj
  · rw [Equiv.swap_apply_right, hc]
  rw [Equiv.swap_apply_of_ne_of_ne hti htj]

theorem X_sub_X_mul_cancel_fin (R : Type*) [CommRing R] {i j : Fin n} (hij : i ≠ j)
    {g₁ g₂ : MvPolynomial (Fin n) R} (e : (X i - X j) * g₁ = (X i - X j) * g₂) : g₁ = g₂ := by
  apply SchubertBasic.rename_val_injective R n
  apply SchubertLift.X_sub_X_mul_cancel (Fin.val_ne_of_ne hij)
  have := congrArg (rename (Fin.val : Fin n → ℕ)) e
  simpa only [map_mul, map_sub, rename_X] using this

theorem schubertPoly_dominant_aux (R : Type*) [CommRing R] (m : ℕ) :
    ∀ w : Equiv.Perm (Fin n), IsDominant w → ∑ t : Fin n, (n - 1 - (t : ℕ) - code w t) = m →
      schubertPoly R w = ∏ t, X t ^ code w t := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hw hm
  classical
  by_cases hex : ∃ a : ℕ, ∃ h : a + 1 < n, code w ⟨a, by omega⟩ = code w ⟨a + 1, h⟩
  · obtain ⟨ha1, hac⟩ := Nat.find_spec hex
    set a := Nat.find hex with ha
    have hmin : ∀ b < a, ¬ ∃ h : b + 1 < n, code w ⟨b, by omega⟩ = code w ⟨b + 1, h⟩ :=
      fun b hb => Nat.find_min hex hb
    set i : Fin n := ⟨a, by omega⟩ with hi
    set j : Fin n := ⟨a + 1, ha1⟩ with hj
    have hij : (j : ℕ) = i + 1 := rfl
    have hne : i ≠ j := fun e => by rw [Fin.ext_iff] at e; simp [hi, hj] at e
    have hasc : w i < w j := by
      rcases lt_or_gt_of_ne (w.injective.ne hne) with h | h
      · exact h
      · exact absurd hac (code_lt_of_lt w hij h).ne'
    set w' := w * Equiv.swap i j with hw'
    have hc' : ∀ t, code w' t = code w t + if t = i then 1 else 0 := by
      intro t
      rcases eq_or_ne t i with rfl | hti
      · rw [hw', code_mul_swap_self w hij hasc, ite_eq_left rfl]
        exact congrArg (· + 1) hac.symm
      rcases eq_or_ne t j with rfl | htj
      · rw [hw', code_mul_swap_succ w hij hasc, ite_eq_right hti, add_zero]
        exact hac
      rw [hw', code_mul_swap_of_ne w hij hti htj, ite_eq_right hti, add_zero]
    have hdom' : IsDominant w' := by
      intro s t hst
      rw [hc', hc']
      by_cases hti : t = i
      · rw [hti] at hst ⊢
        by_cases hsi : s = i
        · rw [hsi]
        have hslt : (s : ℕ) < a := lt_of_le_of_ne hst (Fin.val_ne_of_ne hsi)
        have hpos : 0 < a := by omega
        have hprev : code w ⟨a, by omega⟩ < code w ⟨a - 1, by omega⟩ := by
          have h1 : code w ⟨a, by omega⟩ ≤ code w ⟨a - 1, by omega⟩ :=
            hw (show (⟨a - 1, by omega⟩ : Fin n) ≤ ⟨a, by omega⟩ from by
              rw [Fin.mk_le_mk]; omega)
          have h2 := hmin (a - 1) (by omega)
          refine lt_of_le_of_ne h1 fun e => h2 ⟨by omega, ?_⟩
          rw [← e]
          congr 2
          omega
        have h3 : code w ⟨a - 1, by omega⟩ ≤ code w s :=
          hw (show s ≤ ⟨a - 1, by omega⟩ from by rw [Fin.le_def]; simp; omega)
        rw [ite_eq_left rfl, ite_eq_right hsi]
        exact Nat.succ_le_of_lt (lt_of_lt_of_le hprev h3)
      · rw [ite_eq_right hti]
        exact (hw hst).trans (Nat.le_add_right _ _)
    have hlt : ∑ t : Fin n, (n - 1 - (t : ℕ) - code w' t) < m := by
      rw [← hm]
      apply Finset.sum_lt_sum
      · intro t _
        rw [hc']
        omega
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        have := code_le w' i
        rw [hc', ite_eq_left rfl] at this ⊢
        omega
    have IH := ih _ hlt w' hdom' rfl
    have hdesc : w' j < w' i := by
      simp only [hw', Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hasc
    have e := schubertPoly_step R w' i j hij hdesc
    rw [show w' * Equiv.swap i j = w by rw [hw', mul_assoc, Equiv.swap_mul_self, mul_one],
      IH] at e
    have hprod : ∏ t, (X t : MvPolynomial (Fin n) R) ^ code w' t =
        X i * ∏ t, X t ^ code w t := by
      simp_rw [hc', pow_add, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      rw [Finset.prod_eq_single i (fun t _ hti => by rw [ite_eq_right hti, pow_zero])
        (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl, pow_one]
    rw [hprod, map_mul, rename_X, Equiv.swap_apply_left,
      rename_swap_prod_X_pow R (code w) hac] at e
    apply X_sub_X_mul_cancel_fin R hne
    rw [e]
    ring
  · push Not at hex
    have hdesc : ∀ a b : Fin n, (b : ℕ) = a + 1 → w b < w a := by
      intro s t hst
      have hcne : code w s ≠ code w t := by
        have := hex s (by omega)
        convert this using 3
      rcases lt_or_gt_of_ne (w.injective.ne (show t ≠ s from fun e => by
        rw [e] at hst; omega)) with h | h
      · exact h
      · exfalso
        have h1 := code_le_of_lt w hst h
        have h2 : code w t ≤ code w s := hw (by rw [Fin.le_def]; omega)
        exact hcne (le_antisymm h1 h2)
    have hrev := eq_revPerm_of_strictAnti w (strictAnti_of_adjacent w hdesc)
    subst hrev
    rw [schubertPoly_w0]
    simp_rw [code_revPerm]

end Grass

/-- Dominant permutations have monomial Schubert polynomials, `𝔖_w = x^{code w}`. -/
theorem schubertPoly_dominant (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (hw : IsDominant w) : schubertPoly R w = ∏ i, X i ^ code w i :=
  Grass.schubertPoly_dominant_aux R _ w hw rfl

/-! ### Auxiliary: `∂_{w₀^{(k)}}`, alternants, and the combinatorics of Grassmannian permutations -/

namespace Grass

open SchubertLift SchubertLift.Perm SchubertBasic

section Alg

variable {A : Type*} [CommRing A]

theorem dd_s_smul (i : ℕ) (f : Poly A) : dd i (s i • f) = - dd i f := by
  apply dd_eq_of_mul_eq
  rw [smul_smul, s_mul_s, one_smul, mul_neg, dd_spec]
  ring

theorem isRightDescent_w0 {k i : ℕ} (hi : i + 2 ≤ k) : IsRightDescent (w0 k) i := by
  show w0 k (i + 1) < w0 k i
  rw [w0_apply_of_lt (by omega), w0_apply_of_lt (by omega)]
  omega

theorem ddPerm_w0_s_smul {k i : ℕ} (hi : i + 2 ≤ k) (f : Poly A) :
    ddPerm (w0 k) (s i • f) = - ddPerm (w0 k) f := by
  rw [ddPerm_eq_comp_dd_of_isRightDescent (isRightDescent_w0 hi), LinearMap.comp_apply,
    LinearMap.comp_apply, dd_s_smul, map_neg]

theorem ddPerm_w0_ofFinPerm_smul (k : ℕ) (τ : Equiv.Perm (Fin k)) (f : Poly A) :
    ddPerm (w0 k) (ofFinPerm τ • f) = Equiv.Perm.sign τ • ddPerm (w0 k) f := by
  cases k with
  | zero =>
    have : τ = 1 := Subsingleton.elim _ _
    subst this
    simp [ofFinPerm_one]
  | succ m =>
    have hmem : τ ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hmem using Submonoid.closure_induction generalizing f with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [ofFinPerm_swap _ _ (by simp), Fin.val_castSucc,
        ddPerm_w0_s_smul (by omega), Equiv.Perm.sign_swap (by simp [Fin.ext_iff]),
        Units.neg_smul, one_smul]
    | one => simp [ofFinPerm_one]
    | mul x y _ _ hx hy =>
      rw [ofFinPerm_mul, mul_smul, hx, hy, smul_smul, Equiv.Perm.sign_mul, mul_comm]

theorem ddWord_mul_of_smul_eq {a : List ℕ} {g : Poly A} (hg : ∀ i ∈ a, s i • g = g)
    (f : Poly A) : ddWord a (g * f) = g * ddWord a f := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [ddWord_apply_cons, ddWord_apply_cons, ih (fun j hj => hg j (by simp [hj])),
      dd_mul_of_smul_eq (hg i (by simp))]

theorem ddPerm_mul_of_smul_eq {w : Perm} {n : ℕ} (hw : w ∈ Sn n) {g : Poly A}
    (hg : ∀ i, i + 2 ≤ n → s i • g = g) (f : Poly A) :
    ddPerm w (g * f) = g * ddPerm w f := by
  rw [ddPerm_def]
  apply ddWord_mul_of_smul_eq
  intro i hi
  exact hg i ((reducedWord_isReduced w).letter_add_two_le
    (by rwa [wordProd_reducedWord]) i hi)

/-- The monomial `x^α` in the first `k` variables. -/
noncomputable def xpow {k : ℕ} (α : Fin k → ℕ) : Poly A := ∏ i : Fin k, X (i : ℕ) ^ α i

theorem rename_val_alternant (k : ℕ) (α : Fin k → ℕ) :
    rename Fin.val (TauCeti.alternant (Fin k) A α) =
      ∑ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ • (ofFinPerm τ • xpow (A := A) α) := by
  rw [TauCeti.alternant_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, xpow, smul_def, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, rename_X, rename_X, ofFinPerm_apply_fin]

theorem ddPerm_w0_rename_alternant (k : ℕ) (α : Fin k → ℕ) :
    ddPerm (w0 k) (rename Fin.val (TauCeti.alternant (Fin k) A α)) =
      (k.factorial : ℕ) • ddPerm (w0 k) (xpow (A := A) α) := by
  rw [rename_val_alternant, map_sum]
  have h : ∀ τ : Equiv.Perm (Fin k), ddPerm (w0 k)
      (Equiv.Perm.sign τ • (ofFinPerm τ • xpow (A := A) α)) = ddPerm (w0 k) (xpow α) := by
    intro τ
    rw [Units.smul_def, map_zsmul, ← Units.smul_def, ddPerm_w0_ofFinPerm_smul, smul_smul,
      Int.units_mul_self, one_smul]
  rw [Finset.sum_congr rfl (fun τ _ => h τ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

theorem xpow_staircase (k : ℕ) :
    xpow (A := A) (fun j : Fin k => k - 1 - (j : ℕ)) = top k (fun _ => 0) := by
  rw [xpow, top, Fin.prod_univ_eq_prod_range (fun i => (X i : Poly A) ^ (k - 1 - i))]
  simp only [map_zero, sub_zero, Finset.prod_const, Finset.card_range]
  cases k with
  | zero => simp
  | succ m => simp [Finset.prod_range_succ]

theorem ddPerm_w0_xpow_staircase (k : ℕ) :
    ddPerm (w0 k) (xpow (A := A) (fun j : Fin k => k - 1 - (j : ℕ))) = 1 := by
  rw [xpow_staircase, ← dSch_w0, ddPerm_dSch_self]

theorem s_smul_rename_val_of_isSymmetric {k : ℕ} {p : MvPolynomial (Fin k) A}
    (hp : p.IsSymmetric) {i : ℕ} (hi : i + 2 ≤ k) : s i • rename Fin.val p = rename Fin.val p := by
  rw [smul_def, rename_rename]
  have hfun : (⇑(s i) ∘ Fin.val : Fin k → ℕ) =
      Fin.val ∘ ⇑(Equiv.swap (⟨i, by omega⟩ : Fin k) ⟨i + 1, by omega⟩) := by
    funext t
    have := congrArg (fun v : Perm => v t)
      (ofFinPerm_swap (⟨i, by omega⟩ : Fin k) ⟨i + 1, by omega⟩ rfl)
    simp only [ofFinPerm_apply_fin] at this
    exact this.symm
  rw [hfun, ← rename_rename, hp]

theorem schurPoly_fin_eq (k : ℕ) {n : ℕ} (μ : n.Partition) :
    TauCeti.schurPoly (Fin k) A μ = TauCeti.diagramSchurPoly k A (YoungDiagram.ofPartition μ) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

/-- The main step of the proof of [Mac91, (4.8)], over `ℤ`:
`∂_{w₀^{(k)}} x^{λ+δ} = s_λ(x_1, …, x_k)`. -/
theorem ddPerm_w0_xpow_betaNumber_int (k : ℕ) {n : ℕ} (μ : n.Partition)
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ k) :
    ddPerm (w0 k) (xpow (A := ℤ) (fun j : Fin k => (YoungDiagram.ofPartition μ).betaNumber k j)) =
      rename Fin.val (TauCeti.schurPoly (Fin k) ℤ μ) := by
  have hbial := congrArg (rename (Fin.val : Fin k → ℕ))
    (TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) k (YoungDiagram.ofPartition μ) hμ)
  rw [← schurPoly_fin_eq, map_mul] at hbial
  have hsym : ∀ i, i + 2 ≤ k → s i • rename Fin.val (TauCeti.schurPoly (Fin k) ℤ μ) =
      rename Fin.val (TauCeti.schurPoly (Fin k) ℤ μ) :=
    fun i hi => s_smul_rename_val_of_isSymmetric (TauCeti.schurPoly_isSymmetric μ) hi
  have h := congrArg (ddPerm (A := ℤ) (w0 k)) hbial
  rw [ddPerm_mul_of_smul_eq (w0_mem_Sn k) hsym, ddPerm_w0_rename_alternant,
    ddPerm_w0_rename_alternant, ddPerm_w0_xpow_staircase, mul_smul_comm, mul_one] at h
  exact (smul_right_injective _ (Nat.factorial_ne_zero k) h).symm

/-- `∂_{w₀^{(k)}} x^{λ+δ} = s_λ(x_1, …, x_k)` over any commutative ring. -/
theorem ddPerm_w0_xpow_betaNumber (k : ℕ) {n : ℕ} (μ : n.Partition)
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ k) :
    ddPerm (w0 k) (xpow (A := A) (fun j : Fin k => (YoungDiagram.ofPartition μ).betaNumber k j)) =
      rename Fin.val (TauCeti.schurPoly (Fin k) A μ) := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom A))
    (ddPerm_w0_xpow_betaNumber_int k μ hμ)
  rw [map_ddPerm, map_rename, TauCeti.map_schurPoly] at h
  rw [← h]
  congr 1
  simp [xpow, map_prod]

end Alg

section Grassmannian

variable {n k : ℕ} {w : Equiv.Perm (Fin n)}

theorem grass_adj (hw : IsGrassmannian w k) {a b : Fin n} (hab : (b : ℕ) = a + 1)
    (hbk : (b : ℕ) ≠ k) : w a < w b := by
  have hnot : ¬ w b < w a := fun h => hbk ((hw a b hab).mp h)
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  rcases lt_or_gt_of_ne (w.injective.ne hne) with h | h
  · exact h
  · exact absurd h hnot

/-- A Grassmannian permutation with descent at `k` increases on `[0, k)` and on `[k, n)`. -/
theorem grass_lt (hw : IsGrassmannian w k) {a b : Fin n} (hab : a < b)
    (h : (b : ℕ) < k ∨ k ≤ (a : ℕ)) : w a < w b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  rw [Fin.mk_lt_mk] at hab
  simp only at h
  induction b, hab using Nat.le_induction with
  | base => exact grass_adj hw rfl (by simp only; omega)
  | succ m hm ih =>
    exact (ih (by omega) (by omega)).trans (grass_adj hw rfl (by simp only; omega))

theorem code_eq_zero_of_le (hw : IsGrassmannian w k) {i : Fin n} (hi : k ≤ (i : ℕ)) :
    code w i = 0 := by
  unfold code
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro t - ⟨hit, ht⟩
  exact absurd ht (not_lt.mpr (grass_lt hw hit (Or.inr hi)).le)

theorem code_mono (hw : IsGrassmannian w k) {a b : Fin n} (hab : a ≤ b) (hb : (b : ℕ) < k) :
    code w a ≤ code w b := by
  unfold code
  apply Finset.card_le_card
  intro t ht
  rw [mem_code_filter] at ht ⊢
  have hbt : b < t := by
    by_contra hcon
    rw [not_lt] at hcon
    have := grass_lt hw ht.1 (Or.inl (lt_of_le_of_lt (Fin.le_def.mp hcon) hb))
    exact absurd ht.2 (not_lt.mpr this.le)
  refine ⟨hbt, ht.2.trans_le ?_⟩
  rcases eq_or_lt_of_le hab with e | hlt
  · rw [e]
  · exact (grass_lt hw hlt (Or.inl hb)).le

/-- The permutation reversing the first `k` positions. -/
def revFirst (hk : k ≤ n) : Equiv.Perm (Fin n) := extendFix hk Fin.revPerm

theorem val_revFirst (hk : k ≤ n) (t : Fin n) :
    ((revFirst hk t : Fin n) : ℕ) = if (t : ℕ) < k then k - 1 - t else t := by
  rw [revFirst, extendFix_apply]
  split_ifs with h
  · simp [Fin.revPerm_apply, Fin.val_rev]
    omega
  · rfl

theorem code_mul_revFirst_of_lt (hw : IsGrassmannian w k) (hk : k ≤ n) {i : Fin n}
    (hi : (i : ℕ) < k) :
    code (w * revFirst hk) i = code w ⟨k - 1 - i, by omega⟩ + (k - 1 - i) := by
  set i' : Fin n := ⟨k - 1 - i, by omega⟩ with hi'
  have hρi : revFirst hk i = i' := by
    ext
    rw [val_revFirst, ite_eq_left hi]
  have hρ : ∀ t : Fin n, (t : ℕ) < k → revFirst hk t = ⟨k - 1 - t, by omega⟩ := by
    intro t ht
    ext
    rw [val_revFirst, ite_eq_left ht]
  have hρ' : ∀ t : Fin n, k ≤ (t : ℕ) → revFirst hk t = t := by
    intro t ht
    ext
    rw [val_revFirst, ite_eq_right (by omega)]
  let S1 := Finset.univ.filter fun t : Fin n => i < t ∧ (t : ℕ) < k
  let S2 := Finset.univ.filter fun t : Fin n => k ≤ (t : ℕ) ∧ w t < w i'
  have hS : (Finset.univ.filter fun t => i < t ∧ (w * revFirst hk) t < (w * revFirst hk) i) =
      S1 ∪ S2 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2,
      Equiv.Perm.mul_apply, hρi]
    by_cases htk : (t : ℕ) < k
    · rw [hρ t htk]
      constructor
      · rintro ⟨hit, -⟩
        exact Or.inl ⟨hit, htk⟩
      · rintro (⟨hit, -⟩ | ⟨hkt, -⟩)
        · refine ⟨hit, grass_lt hw ?_ (Or.inl (by simp only [hi']; omega))⟩
          rw [Fin.lt_def] at hit ⊢
          simp only [hi']
          omega
        · omega
    · rw [hρ' t (by omega)]
      constructor
      · rintro ⟨-, h⟩
        exact Or.inr ⟨by omega, h⟩
      · rintro (⟨-, h⟩ | ⟨-, h⟩)
        · omega
        · exact ⟨by rw [Fin.lt_def]; omega, h⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter, S1, S2] at h1 h2
    omega
  have hS1 : S1.card = k - 1 - i := by
    have : S1.map Fin.valEmbedding = Finset.Ioo (i : ℕ) k := by
      ext t
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S1,
        Fin.valEmbedding_apply, Finset.mem_Ioo]
      constructor
      · rintro ⟨t, ⟨hit, htk⟩, rfl⟩
        exact ⟨hit, htk⟩
      · rintro ⟨hit, htk⟩
        exact ⟨⟨t, by omega⟩, ⟨hit, htk⟩, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ioo]
    omega
  have hS2 : S2.card = code w i' := by
    unfold code
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2]
    constructor
    · rintro ⟨hkt, h⟩
      exact ⟨by rw [Fin.lt_def]; simp only [hi']; omega, h⟩
    · rintro ⟨hit, h⟩
      refine ⟨?_, h⟩
      by_contra hcon
      exact absurd h (not_lt.mpr (grass_lt hw hit (Or.inl (by omega))).le)
  show (Finset.univ.filter fun t => i < t ∧ (w * revFirst hk) t < (w * revFirst hk) i).card = _
  rw [hS, Finset.card_union_of_disjoint hdisj, hS1, hS2, add_comm]

theorem code_mul_revFirst_of_le (hw : IsGrassmannian w k) (hk : k ≤ n) {i : Fin n}
    (hi : k ≤ (i : ℕ)) : code (w * revFirst hk) i = 0 := by
  have hρ' : ∀ t : Fin n, k ≤ (t : ℕ) → revFirst hk t = t := by
    intro t ht
    ext
    rw [val_revFirst, ite_eq_right (by omega)]
  unfold code
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro t - ⟨hit, ht⟩
  have hkt : k ≤ (t : ℕ) := le_trans hi (Fin.le_def.mp hit.le)
  simp only [Equiv.Perm.mul_apply, hρ' t hkt, hρ' i hi] at ht
  exact absurd ht (not_lt.mpr (grass_lt hw hit (Or.inr hi)).le)

theorem isDominant_mul_revFirst (hw : IsGrassmannian w k) (hk : k ≤ n) :
    IsDominant (w * revFirst hk) := by
  intro a b hab
  by_cases hb : (b : ℕ) < k
  · have ha : (a : ℕ) < k := lt_of_le_of_lt (Fin.le_def.mp hab) hb
    rw [code_mul_revFirst_of_lt hw hk hb, code_mul_revFirst_of_lt hw hk ha]
    have hab' := Fin.le_def.mp hab
    have := code_mono hw (show (⟨k - 1 - b, by omega⟩ : Fin n) ≤ ⟨k - 1 - a, by omega⟩ from by
      rw [Fin.mk_le_mk]; omega) (by simp only; omega)
    omega
  · rw [code_mul_revFirst_of_le hw hk (by omega)]
    exact Nat.zero_le _

/-- Dropping the zeros of a weakly decreasing list does not change its entries (padded by `0`). -/
theorem list_getD_filter_ne_zero {l : List ℕ} (hl : l.SortedGE) (j : ℕ) :
    (l.filter (· ≠ 0)).getD j 0 = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp
  | cons a t ih =>
    have hpair := List.sortedGE_iff_pairwise.mp hl
    rw [List.pairwise_cons] at hpair
    have ht : t.SortedGE := List.sortedGE_iff_pairwise.mpr hpair.2
    by_cases ha : a = 0
    · subst ha
      have hzero : ∀ x ∈ t, x = 0 := fun x hx => Nat.le_zero.mp (hpair.1 x hx)
      have hf : (t.filter (· ≠ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [hzero x hx]
      rw [List.filter_cons_of_neg (by simp), hf]
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getD_nil, List.getD_cons_succ]
        by_cases hj : j < t.length
        · rw [List.getD_eq_getElem _ _ hj, hzero _ (List.getElem_mem hj)]
        · rw [List.getD_eq_default _ _ (by omega)]
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      cases j with
      | zero => simp
      | succ j => simp only [List.getD_cons_succ, ih ht]

/-- The embedding `j ↦ k - 1 - j` of `Fin k` into `Fin n`. -/
def revEmb (hk : k ≤ n) : Fin k ↪ Fin n :=
  ⟨fun j => ⟨k - 1 - j, by omega⟩, fun a b h => by
    simp only [Fin.mk.injEq] at h
    ext
    omega⟩

@[simp] theorem val_revEmb (hk : k ≤ n) (j : Fin k) : ((revEmb hk j : Fin n) : ℕ) = k - 1 - j :=
  rfl

theorem parts_shape (hw : IsGrassmannian w k) (hk : k ≤ n) :
    (shape w).parts = (((List.ofFn fun j : Fin k => code w (revEmb hk j)).filter (· ≠ 0) :
      List ℕ) : Multiset ℕ) := by
  classical
  show (Finset.univ.val.map (code w)).filter (· ≠ 0) = _
  rw [← Multiset.filter_coe, ← Fin.univ_val_map,
    Multiset.filter_map, Multiset.filter_map, ← Finset.filter_val, ← Finset.filter_val]
  have hset : (Finset.univ.filter ((· ≠ 0) ∘ code w)) =
      (Finset.univ.filter ((· ≠ 0) ∘ fun j : Fin k => code w (revEmb hk j))).map
        (revEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Finset.mem_map]
    constructor
    · intro hi
      have hik : (i : ℕ) < k := by
        by_contra hcon
        exact hi (code_eq_zero_of_le hw (by omega))
      refine ⟨⟨k - 1 - i, by omega⟩, ?_, ?_⟩
      · have : revEmb hk ⟨k - 1 - i, by omega⟩ = i := by
          ext
          simp only [val_revEmb]
          omega
        rwa [this]
      · ext
        simp only [val_revEmb]
        omega
    · rintro ⟨j, hj, rfl⟩
      exact hj
  rw [hset, Finset.map_val, Multiset.map_map]
  rfl

/-- The row lengths of the shape of a Grassmannian permutation with descent at `k`: row `j` is the
code at position `k - 1 - j`. -/
theorem rowLen_shape (hw : IsGrassmannian w k) (hk : k ≤ n) (j : ℕ) :
    (YoungDiagram.ofPartition (shape w)).rowLen j =
      if h : j < k then code w (revEmb hk ⟨j, h⟩) else 0 := by
  have hf : Antitone fun j : Fin k => code w (revEmb hk j) := by
    intro a b hab
    apply code_mono hw
    · rw [Fin.le_def]
      simp only [val_revEmb]
      have := Fin.le_def.mp hab
      omega
    · simp only [val_revEmb]
      omega
  have hsorted := hf.sortedGE_ofFn
  have hl : ((List.ofFn fun j : Fin k => code w (revEmb hk j)).filter (· ≠ 0)).SortedGE :=
    List.sortedGE_iff_pairwise.mpr ((List.sortedGE_iff_pairwise.mp hsorted).filter _)
  have hsort : (shape w).parts.sort (· ≥ ·) =
      (List.ofFn fun j : Fin k => code w (revEmb hk j)).filter (· ≠ 0) := by
    rw [parts_shape hw hk, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hl.pairwise
  rw [YoungDiagram.rowLen_ofPartition, hsort, list_getD_filter_ne_zero hsorted]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

theorem colLen_shape_le (hw : IsGrassmannian w k) (hk : k ≤ n) :
    (YoungDiagram.ofPartition (shape w)).colLen 0 ≤ k := by
  by_contra h
  have hmem : ((k, 0) : ℕ × ℕ) ∈ YoungDiagram.ofPartition (shape w) :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_shape hw hk, dite_eq_right (lt_irrefl k)] at hmem
  exact Nat.lt_irrefl 0 hmem

theorem ofFinPerm_mul_revFirst (hk : k ≤ n) (w : Equiv.Perm (Fin n)) :
    ofFinPerm (w * revFirst hk) = ofFinPerm w * w0 k := by
  rw [ofFinPerm_mul, revFirst, ofFinPerm_extendFix, ofFinPerm_revPerm]

theorem length_ofFinPerm_mul_w0 (hw : IsGrassmannian w k) (hk : k ≤ n) :
    length (ofFinPerm w * w0 k) = length (ofFinPerm w) + length (w0 k) := by
  apply length_mul_of_strictMonoOn _ (w0_mem_Sn k)
  intro a b hab hb
  rw [ofFinPerm_apply_lt w (show a < n by omega), ofFinPerm_apply_lt w (show b < n by omega)]
  exact Fin.lt_def.mp (grass_lt hw (Fin.mk_lt_mk.mpr hab) (Or.inl hb))

/-- `𝔖_w = ∂_{w₀^{(k)}} 𝔖_{w w₀^{(k)}}` for `w` Grassmannian with descent at `k`. -/
theorem sch_ofFinPerm_grass (A : Type*) [CommRing A] (hw : IsGrassmannian w k) (hk : k ≤ n) :
    SchubertLift.sch (A := A) (ofFinPerm w) =
      ddPerm (w0 k) (SchubertLift.sch (A := A) (ofFinPerm (w * revFirst hk))) := by
  rw [ofFinPerm_mul_revFirst]
  show _ = ddPerm (w0 k) (dSch _ (fun _ => (0 : A)))
  rw [ddPerm_dSch_of_length_add (by rw [mul_inv_cancel_right, length_ofFinPerm_mul_w0 hw hk]),
    mul_inv_cancel_right]

theorem rename_val_prod_code_mul_revFirst (A : Type*) [CommRing A] (hw : IsGrassmannian w k)
    (hk : k ≤ n) :
    rename Fin.val (∏ i : Fin n, (X i : MvPolynomial (Fin n) A) ^ code (w * revFirst hk) i) =
      xpow (A := A) (fun j : Fin k => (YoungDiagram.ofPartition (shape w)).betaNumber k j) := by
  rw [map_prod]
  simp only [map_pow, rename_X]
  let F : ℕ → Poly A := fun i =>
    X i ^ (if h : i < k then code w ⟨k - 1 - i, by omega⟩ + (k - 1 - i) else 0)
  have h1 : ∀ i : Fin n, (X (i : ℕ) : Poly A) ^ code (w * revFirst hk) i = F i := by
    intro i
    simp only [F]
    split_ifs with h
    · rw [code_mul_revFirst_of_lt hw hk h]
    · rw [code_mul_revFirst_of_le hw hk (by omega)]
  have h2 : ∀ j : Fin k,
      (X (j : ℕ) : Poly A) ^ (YoungDiagram.ofPartition (shape w)).betaNumber k j = F j := by
    intro j
    simp only [F, YoungDiagram.betaNumber_def, rowLen_shape hw hk, dite_eq_left j.2]
    rfl
  rw [xpow, Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_congr rfl (fun j _ => h2 j),
    Fin.prod_univ_eq_prod_range F n, Fin.prod_univ_eq_prod_range F k]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr hk)
  intro i _ hik
  rw [Finset.mem_range] at hik
  simp only [F, dite_eq_right hik, pow_zero]

end Grassmannian

end Grass

/-! ### [Mac91, (4.8)]: Grassmannian Schubert polynomials are Schur polynomials -/

/-- [Mac91, (4.8)]: `𝔖_w = s_λ(x_1, …, x_k)` for `w` Grassmannian with descent at `k` and shape
`λ = shape w`. -/
theorem schubertPoly_grassmannian (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k ≤ n) (hw : IsGrassmannian w k) :
    schubertPoly R w = rename (Fin.castLE hk) (TauCeti.schurPoly (Fin k) R (shape w)) := by
  apply SchubertBasic.rename_val_injective R n
  rw [rename_val_schubertPoly, rename_rename,
    show (Fin.val ∘ Fin.castLE hk : Fin k → ℕ) = Fin.val from rfl,
    ← Grass.ddPerm_w0_xpow_betaNumber k (shape w) (Grass.colLen_shape_le hw hk),
    Grass.sch_ofFinPerm_grass R hw hk, ← rename_val_schubertPoly,
    schubertPoly_dominant R _ (Grass.isDominant_mul_revFirst hw hk),
    Grass.rename_val_prod_code_mul_revFirst R hw hk]

end FKNonneg
