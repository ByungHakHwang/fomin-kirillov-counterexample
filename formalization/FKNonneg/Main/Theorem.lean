import FKNonneg.Main.Coefficients
import FKNonneg.Degree8.Inequality
import FKNonneg.Algebra.Grading
import FKNonneg.Schubert.Instances
import FKNonneg.Schubert.Theta
import FKNonneg.Symm.Schur
import FKNonneg.Algebra.Relabel
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Theorem 1.2

`thm_main` is Theorem 1.2: `𝔖_{16723458}(θ) = s_{(4,4)}(θ_1, θ_2, θ_3)` does not lie in `E_8⁺`.
The file also states Conjecture 1.1 in `E_n` over `ℤ`, where Fomin and Kirillov define `E_n`,
proves that it fails (`not_FKConjecture`, `thm_main_int`), and proves
Remark 4.3 for real coefficients (`thm_main_real`).
-/

open MvPolynomial

namespace FKNonneg

namespace MainAux

/-- `s_{(4,4)} = h_4 h_4 - h_3 h_5` in `x_1, x_2, x_3`, by the Jacobi–Trudi identity (2.2). -/
theorem schurPoly_44 (R : Type*) [CommRing R] :
    TauCeti.schurPoly (Fin 3) R (twoRow 4 4) =
      hsymm (Fin 3) R 4 * hsymm (Fin 3) R 4 - hsymm (Fin 3) R 3 * hsymm (Fin 3) R 5 := by
  rw [schurPoly_twoRow (Fin 3) R 4 4 le_rfl (by norm_num)]
  rw [show (4 : ℕ) + 1 = 5 from rfl, show (4 : ℕ) - 1 = 3 from rfl]
  ring

open FKAlg in
/-- `s_{(4,4)}(θ_{[3]}) = h_4(θ_{[3]})² - h_3(θ_{[3]}) h_5(θ_{[3]})` in `E_8`. -/
theorem schurTheta_44 (R : Type*) [CommRing R] :
    schurTheta R 8 3 (twoRow 4 4) =
      hTheta R 8 3 4 * hTheta R 8 3 4 - hTheta R 8 3 3 * hTheta R 8 3 5 := by
  unfold schurTheta hTheta
  rw [schurPoly_44, map_sub, map_mul, map_mul]

open FKAlg in
/-- `ψ(s_{(4,4)}(θ_{[3]})) = -1` (Proposition 4.2). -/
theorem psi_schurTheta_44 (K : Type*) [Field K] [CharZero K] :
    Deg8.psi K (schurTheta K 8 3 (twoRow 4 4)) = -1 := by
  rw [schurTheta_44]
  exact psi_s44 K

open FKAlg in
/-- `s_{(4,4)}(θ_{[3]}) ∉ E_8⁺` over any ordered field (Theorem 1.2 and Remark 4.3): `ψ ≥ 0` on
the homogeneous elements of degree eight of `E_8⁺` (Proposition 3.4 and §2.1), but
`ψ(s_{(4,4)}(θ_{[3]})) = -1`. -/
theorem schurTheta_44_not_mem_Eplus (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : schurTheta K 8 3 (twoRow 4 4) ∉ Eplus K 8 := by
  intro h
  have hhom : IsHomog K 8 (schurTheta K 8 3 (twoRow 4 4)) :=
    schurTheta_isHomog K 8 3 (twoRow 4 4)
  have hnn := nonneg_of_mem_Eplus_of_isHomog K 8 (Deg8.psi K)
    (fun w hw => Deg8.psi_mono_nonneg K w hw) h hhom
  rw [psi_schurTheta_44] at hnn
  norm_num at hnn

open FKAlg in
/-- The case `n = 0` of `FKConjecture` holds: `S_0` is trivial, and `𝔖_{w_0}(θ) = 1 = mono []` in
`E_0`. So every counterexample to `FKConjecture` has `n ≥ 1`. -/
theorem FKConjecture_zero (w : Equiv.Perm (Fin 0)) : schubertTheta ℤ w ∈ EplusNat ℤ 0 := by
  have hw : w = Fin.revPerm := Subsingleton.elim _ _
  subst hw
  have h1 : schubertTheta ℤ (Fin.revPerm : Equiv.Perm (Fin 0)) = mono ℤ ([] : List (Gen 0)) := by
    rw [mono_nil]
    show thetaEval ℤ 0 (schubertPoly ℤ _) = 1
    rw [schubertPoly_w0]
    simp
  rw [h1]
  exact AddSubmonoid.subset_closure ⟨[], rfl⟩

end MainAux

open MainAux

/-! ### Theorem 1.2, Conjecture 1.1 and Remark 4.3 -/

/-- `𝔖_{16723458} = s_{(4,4)}(x_1, x_2, x_3)`, the case of [Mac91, (4.8)] used in the first
display of §4. -/
theorem schubertPoly_wMain :
    schubertPoly ℚ wMain =
      rename (Fin.castLE (by decide : 3 ≤ 8)) (TauCeti.schurPoly (Fin 3) ℚ (twoRow 4 4)) := by
  rw [schubertPoly_wMain_eq_hsymm, schurPoly_44, sq]

open FKAlg in
/-- Theorem 1.2: `𝔖_{16723458}(θ) = s_{(4,4)}(θ_1, θ_2, θ_3)` in `E_8`, and this element does not
lie in `E_8⁺`. -/
theorem thm_main :
    schubertTheta ℚ wMain = schurTheta ℚ 8 3 (twoRow 4 4) ∧
      schurTheta ℚ 8 3 (twoRow 4 4) ∉ Eplus ℚ 8 := by
  refine ⟨?_, schurTheta_44_not_mem_Eplus ℚ⟩
  unfold schubertTheta thetaEval schurTheta
  rw [schubertPoly_wMain, evalTheta_rename]
  rfl

/-- Conjecture 1.1 ([FK99, Conjecture 8.1]): for every `n` and every `w ∈ S_n`, `𝔖_w(θ)` is a
nonnegative integer combination of monomials in `E_n`, defined over `ℤ` as Fomin and Kirillov
define it. The case `n = 0` holds trivially (`FKConjecture_zero`). -/
def FKConjecture : Prop :=
  ∀ (n : ℕ) (w : Equiv.Perm (Fin n)), schubertTheta ℤ w ∈ EplusNat ℤ n

/-- Theorem 1.2, "In particular, Conjecture 1.1 fails". -/
theorem not_FKConjecture : ¬ FKConjecture := by
  intro h
  have h1 := FKAlg.map_mem_Eplus_of_mem_EplusNat ℚ (h 8 wMain)
  rw [schubertTheta_map, thm_main.1] at h1
  exact thm_main.2 h1

/-- Theorem 1.2, last sentence: Conjecture 1.1 fails for `w = 16723458`, that is,
`𝔖_{16723458}(θ)` is not a nonnegative integer combination of monomials of `E_8`. -/
theorem thm_main_int : schubertTheta ℤ wMain ∉ EplusNat ℤ 8 := by
  intro h
  have h1 := FKAlg.map_mem_Eplus_of_mem_EplusNat ℚ h
  rw [schubertTheta_map, thm_main.1] at h1
  exact thm_main.2 h1

open FKAlg in
/-- Remark 4.3, in `E_8` over `ℝ`: `s_{(4,4)}(θ_{[3]})` is not a nonnegative real combination of
monomials either. -/
theorem thm_main_real : schurTheta ℝ 8 3 (twoRow 4 4) ∉ Eplus ℝ 8 :=
  schurTheta_44_not_mem_Eplus ℝ

end FKNonneg
