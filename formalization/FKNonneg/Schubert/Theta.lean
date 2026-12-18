import FKNonneg.Schubert.Basic
import FKNonneg.Algebra.Dunkl
import FKNonneg.Algebra.Relabel

/-!
# The element `𝔖_w(θ)`

The element `𝔖_w(θ) = 𝔖_w(θ_1, …, θ_n)` of `E_n` (§1), and its compatibility with base change of
coefficients, which relates Fomin–Kirillov's integer setting to the rational one.
-/

open MvPolynomial

namespace FKNonneg

/-! ### The element `𝔖_w(θ)` -/

/-- `𝔖_w(θ) ∈ E_n`. -/
noncomputable def schubertTheta (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    FKAlg R n :=
  FKAlg.thetaEval R n (schubertPoly R w)

/-! ### `𝔖_w(θ)` commutes with base change, for example `ℤ → ℚ` -/

theorem schubertTheta_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (w : Equiv.Perm (Fin n)) : FKAlg.map f (schubertTheta R w) = schubertTheta S w := by
  unfold schubertTheta FKAlg.thetaEval
  rw [FKAlg.map_evalTheta, schubertPoly_map]

end FKNonneg
