/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Ported from TauCeti TauCeti/RingTheory/MvPolynomial/Symmetric/Elementary.lean @ b38e00ea for FKNonneg (namespace FKNonneg.Port)
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# `FKNonneg.Port.TauCeti.EsymmInt`

`e_m` for `m ∈ ℤ` (`Port.esymmInt`), ported from Tau Ceti main @ b38e00ea
`RingTheory/MvPolynomial/Symmetric/Elementary.lean:363` (Apache-2.0).

* Ported API (Tau Ceti main `Elementary.lean:369-400`, section `esymmInt`):
  `esymmInt_of_nonneg`, `esymmInt_of_neg`, `esymmInt_natCast`, `esymmInt_zero`,
  `map_esymmInt`, `rename_esymmInt`.
-/

open MvPolynomial

namespace FKNonneg

/-! ### ported: e_m for m ∈ ℤ -/

namespace Port
/-- `e_m` for `m ≥ 0`, and `0` for `m < 0` (Tau Ceti `esymmInt`, ported). -/
noncomputable def esymmInt (σ : Type*) [Fintype σ] (R : Type*) [CommSemiring R] (m : ℤ) :
    MvPolynomial σ R :=
  if 0 ≤ m then esymm σ R m.toNat else 0
end Port

/-! ### Ported API of `esymmInt` (Tau Ceti main `Elementary.lean`, section `esymmInt`) -/

namespace Port

section esymmInt

variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]

/-- In a nonnegative degree, `FKNonneg.Port.esymmInt` is `MvPolynomial.esymm`. -/
@[simp]
theorem esymmInt_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    esymmInt σ R m = MvPolynomial.esymm σ R m.toNat := by
  simp [esymmInt, hm]

/-- In a negative degree, `FKNonneg.Port.esymmInt` vanishes. -/
@[simp]
theorem esymmInt_of_neg {m : ℤ} (hm : m < 0) : esymmInt σ R m = 0 := by
  simp [esymmInt, not_le.mpr hm]

/-- In a natural-number degree, `FKNonneg.Port.esymmInt` is `MvPolynomial.esymm`. -/
theorem esymmInt_natCast (n : ℕ) : esymmInt σ R n = MvPolynomial.esymm σ R n := by
  simp [esymmInt]

/-- `e_0 = 1`. -/
theorem esymmInt_zero : esymmInt σ R 0 = 1 := by
  simp

/-- Changing the coefficients along a ring homomorphism preserves `FKNonneg.Port.esymmInt`. -/
@[simp]
theorem map_esymmInt {S : Type*} [CommSemiring S] (m : ℤ) (f : R →+* S) :
    MvPolynomial.map f (esymmInt σ R m) = esymmInt σ S m := by
  unfold esymmInt
  split_ifs <;> simp [MvPolynomial.map_esymm]

/-- Renaming the variables along a bijection preserves `FKNonneg.Port.esymmInt`. -/
@[simp]
theorem rename_esymmInt {τ : Type*} [Fintype τ] (m : ℤ) (e : σ ≃ τ) :
    MvPolynomial.rename e (esymmInt σ R m) = esymmInt τ R m := by
  unfold esymmInt
  split_ifs <;> simp [MvPolynomial.rename_esymm]

end esymmInt

end Port

end FKNonneg
