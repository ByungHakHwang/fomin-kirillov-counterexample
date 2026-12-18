import FKNonneg.Schubert.Basic
import FKNonneg.Basic.Data
import FKNonneg.Symm.Complete

/-!
# Two explicit Schubert polynomials

`𝔖_{16723458} = h_4² - h_3 h_5` in `x_1, x_2, x_3` (the first display of §4, where the paper
obtains it from [Mac91, (4.8)] and (2.2)) and `𝔖_{14567238} = e_4² - e_3 e_5` in `x_1, …, x_5`
(by the dual Jacobi–Trudi identity, this is `s_{(2,2,2,2)}(x_1, …, x_5)`, the polynomial of the
example after Corollary 1.4), both computed directly by chains of divided differences.

## Method

Through `rename_val_schubertPoly`, `𝔖_w` is the vendored `SchubertLift.sch (ofFinPerm w)`. For
`w = wMain` and `w = wConj` we write `ofFinPerm w = w₀ · s_{j₁} ⋯ s_{j₂₀}` (checked by kernel
`decide`, together with the fact that every `j_k` is a right descent along the way, `descB`), so
`𝔖_w = ∂_{j₂₀} ⋯ ∂_{j₁} x^δ` (`foldl_dd_dSch`, from the vendored `dd_dSch_of_isRightDescent`).
Each of the 20 divided differences is one explicit step lemma (`wMain_step*`, `wConj_step*`),
proved by `dd_eq_of_mul_eq` and `ring`; the step lemmas are machine-generated. Finally
`h_k(x_0, x_1, x_2)` is expanded by the recursion `hsymm_succ_last` (`rename_val_hsymm_succ`) and
`e_k(x_0, …, x_4)` by listing `powersetCard k (Fin 5)` with `decide`, and `ring` closes the
identity.
-/

open MvPolynomial

namespace FKNonneg

namespace SchubertInstances

open SchubertLift SchubertLift.Perm

/-! ### Chains of right descents -/

theorem eq_of_forall_lt {n : ℕ} {v w : SchubertLift.Perm} (hv : v ∈ Sn n) (hw : w ∈ Sn n)
    (h : ∀ i < n, v i = w i) : v = w := by
  ext i
  by_cases hi : i < n
  · exact h i hi
  · rw [hv i (by omega), hw i (by omega)]

/-- `true` iff `j₁, j₂, …` is a chain of right descents starting from `v`: `j₁` is a right
descent of `v`, `j₂` one of `v s_{j₁}`, and so on. -/
def descB : SchubertLift.Perm → List ℕ → Bool
  | _, [] => true
  | v, j :: js => decide (v (j + 1) < v j) && descB (v * s j) js

/-- Along a chain of right descents, `∂_{j_k} ⋯ ∂_{j₁} 𝔖_v = 𝔖_{v s_{j₁} ⋯ s_{j_k}}`. -/
theorem foldl_dd_dSch {A : Type*} [CommRing A] (y : ℕ → A) :
    ∀ (v : SchubertLift.Perm) (js : List ℕ), descB v js = true →
      js.foldl (fun f j => dd j f) (dSch v y) = dSch (v * wordProd js) y
  | v, [], _ => by simp
  | v, j :: js, h => by
    simp only [descB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.foldl_cons, dd_dSch_of_isRightDescent h.1, foldl_dd_dSch y (v * s j) js h.2,
      wordProd_cons, mul_assoc]

theorem top_eight {R : Type*} [CommRing R] :
    top 8 (fun _ => (0 : R)) = X 0 ^ 7 * X 1 ^ 6 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6 := by
  simp [top, Finset.prod_range_succ]

/-- The chain for `wMain = 16723458` (0-based). -/
def jsMain : List ℕ := [0, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 2, 3, 4, 2, 3, 2, 0, 1, 0]

theorem descB_jsMain : descB (w0 8) jsMain = true := by decide

theorem ofFinPerm_wMain : SchubertBasic.ofFinPerm wMain = w0 8 * wordProd jsMain := by
  have key : ∀ i : Fin 8, (w0 8 * wordProd jsMain) i = (wMain i : ℕ) := by decide
  refine eq_of_forall_lt (n := 8) (SchubertBasic.ofFinPerm_mem_Sn _)
    (mul_mem_Sn (w0_mem_Sn 8) (wordProd_mem_Sn (by decide))) fun i hi => ?_
  rw [SchubertBasic.ofFinPerm_apply_lt _ hi]
  exact (key ⟨i, hi⟩).symm

/-- The chain for `wConj = 14567238` (0-based). -/
def jsConj : List ℕ := [0, 1, 2, 3, 4, 5, 6, 4, 5, 4, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0]

theorem descB_jsConj : descB (w0 8) jsConj = true := by decide

theorem ofFinPerm_wConj : SchubertBasic.ofFinPerm wConj = w0 8 * wordProd jsConj := by
  have key : ∀ i : Fin 8, (w0 8 * wordProd jsConj) i = (wConj i : ℕ) := by decide
  refine eq_of_forall_lt (n := 8) (SchubertBasic.ofFinPerm_mem_Sn _)
    (mul_mem_Sn (w0_mem_Sn 8) (wordProd_mem_Sn (by decide))) fun i hi => ?_
  rw [SchubertBasic.ofFinPerm_apply_lt _ hi]
  exact (key ⟨i, hi⟩).symm

/-! ### `h_k(x_0, …, x_{m-1})` and `e_k(x_0, …, x_4)` in `ℕ`-indexed variables -/

theorem hsymm_fin_zero_succ (R : Type*) [CommRing R] (k : ℕ) : hsymm (Fin 0) R (k + 1) = 0 := by
  ext μ
  rw [coeff_hsymm, Subsingleton.elim μ 0]
  simp

theorem rename_val_hsymm_zero (R : Type*) [CommRing R] (m : ℕ) :
    rename (Fin.val : Fin m → ℕ) (hsymm (Fin m) R 0) = 1 := by
  rw [hsymm_zero, map_one]

theorem rename_val_hsymm_fin_zero (R : Type*) [CommRing R] (k : ℕ) :
    rename (Fin.val : Fin 0 → ℕ) (hsymm (Fin 0) R (k + 1)) = 0 := by
  rw [hsymm_fin_zero_succ, map_zero]

/-- `h_{k+1}(x_0..x_m) = h_{k+1}(x_0..x_{m-1}) + x_m h_k(x_0..x_m)`. -/
theorem rename_val_hsymm_succ (R : Type*) [CommRing R] (m k : ℕ) :
    rename (Fin.val : Fin (m + 1) → ℕ) (hsymm (Fin (m + 1)) R (k + 1)) =
      rename (Fin.val : Fin m → ℕ) (hsymm (Fin m) R (k + 1)) +
        X m * rename (Fin.val : Fin (m + 1) → ℕ) (hsymm (Fin (m + 1)) R k) := by
  rw [hsymm_succ_last, map_add, map_mul, rename_X, rename_rename]
  rfl

theorem powersetCard_three_fin_five :
    Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)) =
      {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4},
        {1, 3, 4}, {2, 3, 4}} := by
  decide

theorem powersetCard_four_fin_five :
    Finset.powersetCard 4 (Finset.univ : Finset (Fin 5)) =
      {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}} := by
  decide

theorem powersetCard_five_fin_five :
    Finset.powersetCard 5 (Finset.univ : Finset (Fin 5)) = {{0, 1, 2, 3, 4}} := by
  decide

theorem rename_val_esymm_three (R : Type*) [CommRing R] :
    rename (Fin.val : Fin 5 → ℕ) (esymm (Fin 5) R 3) =
      X 0 * X 1 * X 2 + X 0 * X 1 * X 3 + X 0 * X 1 * X 4 + X 0 * X 2 * X 3 + X 0 * X 2 * X 4 +
        X 0 * X 3 * X 4 + X 1 * X 2 * X 3 + X 1 * X 2 * X 4 + X 1 * X 3 * X 4 + X 2 * X 3 * X 4 := by
  simp (config := { decide := true }) only [esymm, powersetCard_three_fin_five,
    Finset.sum_insert, Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton,
    Finset.mem_insert, Finset.mem_singleton, map_add, map_mul, rename_X]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  ring

theorem rename_val_esymm_four (R : Type*) [CommRing R] :
    rename (Fin.val : Fin 5 → ℕ) (esymm (Fin 5) R 4) =
      X 0 * X 1 * X 2 * X 3 + X 0 * X 1 * X 2 * X 4 + X 0 * X 1 * X 3 * X 4 +
        X 0 * X 2 * X 3 * X 4 + X 1 * X 2 * X 3 * X 4 := by
  simp (config := { decide := true }) only [esymm, powersetCard_four_fin_five,
    Finset.sum_insert, Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton,
    Finset.mem_insert, Finset.mem_singleton, map_add, map_mul, rename_X]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  ring

theorem rename_val_esymm_five (R : Type*) [CommRing R] :
    rename (Fin.val : Fin 5 → ℕ) (esymm (Fin 5) R 5) = X 0 * X 1 * X 2 * X 3 * X 4 := by
  simp (config := { decide := true }) only [esymm, powersetCard_five_fin_five,
    Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, map_mul, rename_X]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  ring

/-! ### The divided-difference steps (machine-generated) -/

/-- One divided-difference step `∂_j f = g`, checked through `(x_j - x_{j+1}) g = f - s_j f`. -/
local macro "dd_step" : tactic =>
  `(tactic| (apply dd_eq_of_mul_eq
             simp only [smul_def, map_add, map_mul, map_pow, rename_X, Perm.s_apply]
             norm_num
             ring))

section Steps

variable {R : Type*} [CommRing R]

theorem wMain_step1 :
    dd 0 ((X 0 ^ 7 * X 1 ^ 6 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 6 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wMain_step2 :
    dd 1 ((X 0 ^ 6 * X 1 ^ 6 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wMain_step3 :
    dd 2 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wMain_step4 :
    dd 3 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 3 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wMain_step5 :
    dd 4 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wMain_step6 :
    dd 5 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 * X 6 := by
  dd_step

theorem wMain_step7 :
    dd 6 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 := by
  dd_step

theorem wMain_step8 :
    dd 2 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 3 * X 3 ^ 3 * X 4 ^ 2 * X 5 := by
  dd_step

theorem wMain_step9 :
    dd 3 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 3 * X 3 ^ 3 * X 4 ^ 2 * X 5) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 3 * X 3 ^ 2 * X 4 ^ 2 * X 5 := by
  dd_step

theorem wMain_step10 :
    dd 4 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 3 * X 3 ^ 2 * X 4 ^ 2 * X 5) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 3 * X 3 ^ 2 * X 4 * X 5 := by
  dd_step

theorem wMain_step11 :
    dd 5 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 3 * X 3 ^ 2 * X 4 * X 5) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 3 * X 3 ^ 2 * X 4 := by
  dd_step

theorem wMain_step12 :
    dd 2 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 3 * X 3 ^ 2 * X 4) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 2 * X 3 ^ 2 * X 4 := by
  dd_step

theorem wMain_step13 :
    dd 3 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 2 * X 3 ^ 2 * X 4) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 2 * X 3 * X 4 := by
  dd_step

theorem wMain_step14 :
    dd 4 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 2 * X 3 * X 4) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 2 * X 3 := by
  dd_step

theorem wMain_step15 :
    dd 2 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 2 * X 3) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 * X 3 := by
  dd_step

theorem wMain_step16 :
    dd 3 ((X 0 ^ 6 * X 1 ^ 5 * X 2 * X 3) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 := by
  dd_step

theorem wMain_step17 :
    dd 2 ((X 0 ^ 6 * X 1 ^ 5 * X 2) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 := by
  dd_step

theorem wMain_step18 :
    dd 0 ((X 0 ^ 6 * X 1 ^ 5) : Poly R) =
      X 0 ^ 5 * X 1 ^ 5 := by
  dd_step

theorem wMain_step19 :
    dd 1 ((X 0 ^ 5 * X 1 ^ 5) : Poly R) =
      X 0 ^ 5 * X 1 ^ 4 + X 0 ^ 5 * X 1 ^ 3 * X 2 + X 0 ^ 5 * X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 5 * X 1 * X 2 ^ 3 + X 0 ^ 5 * X 2 ^ 4 := by
  dd_step

theorem wMain_step20 :
    dd 0 ((X 0 ^ 5 * X 1 ^ 4 + X 0 ^ 5 * X 1 ^ 3 * X 2 + X 0 ^ 5 * X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 5 * X 1 * X 2 ^ 3 + X 0 ^ 5 * X 2 ^ 4) : Poly R) =
      X 0 ^ 4 * X 1 ^ 4 + X 0 ^ 4 * X 1 ^ 3 * X 2 + X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 4 * X 1 * X 2 ^ 3 + X 0 ^ 4 * X 2 ^ 4 + X 0 ^ 3 * X 1 ^ 4 * X 2 + X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 2 + X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 3 + X 0 ^ 3 * X 1 * X 2 ^ 4 + X 0 ^ 2 * X 1 ^ 4 * X 2 ^ 2 + X 0 ^ 2 * X 1 ^ 3 * X 2 ^ 3 + X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 4 + X 0 * X 1 ^ 4 * X 2 ^ 3 + X 0 * X 1 ^ 3 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 4 := by
  dd_step

theorem wConj_step1 :
    dd 0 ((X 0 ^ 7 * X 1 ^ 6 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 6 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wConj_step2 :
    dd 1 ((X 0 ^ 6 * X 1 ^ 6 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wConj_step3 :
    dd 2 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 5 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wConj_step4 :
    dd 3 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 4 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 3 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wConj_step5 :
    dd 4 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 3 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 ^ 2 * X 6 := by
  dd_step

theorem wConj_step6 :
    dd 5 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 ^ 2 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 * X 6 := by
  dd_step

theorem wConj_step7 :
    dd 6 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 * X 6) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5 := by
  dd_step

theorem wConj_step8 :
    dd 4 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 ^ 2 * X 5) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 * X 5 := by
  dd_step

theorem wConj_step9 :
    dd 5 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 * X 5) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4 := by
  dd_step

theorem wConj_step10 :
    dd 4 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 * X 4) : Poly R) =
      X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 := by
  dd_step

theorem wConj_step11 :
    dd 0 ((X 0 ^ 6 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3) : Poly R) =
      X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3 := by
  dd_step

theorem wConj_step12 :
    dd 1 ((X 0 ^ 5 * X 1 ^ 5 * X 2 ^ 4 * X 3 ^ 3) : Poly R) =
      X 0 ^ 5 * X 1 ^ 4 * X 2 ^ 4 * X 3 ^ 3 := by
  dd_step

theorem wConj_step13 :
    dd 0 ((X 0 ^ 5 * X 1 ^ 4 * X 2 ^ 4 * X 3 ^ 3) : Poly R) =
      X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 4 * X 3 ^ 3 := by
  dd_step

theorem wConj_step14 :
    dd 2 ((X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 4 * X 3 ^ 3) : Poly R) =
      X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 3 * X 3 ^ 3 := by
  dd_step

theorem wConj_step15 :
    dd 1 ((X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 3 * X 3 ^ 3) : Poly R) =
      X 0 ^ 4 * X 1 ^ 3 * X 2 ^ 3 * X 3 ^ 3 := by
  dd_step

theorem wConj_step16 :
    dd 0 ((X 0 ^ 4 * X 1 ^ 3 * X 2 ^ 3 * X 3 ^ 3) : Poly R) =
      X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 3 * X 3 ^ 3 := by
  dd_step

theorem wConj_step17 :
    dd 3 ((X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 3 * X 3 ^ 3) : Poly R) =
      X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 3 * X 3 ^ 2 + X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 3 * X 3 * X 4 + X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 3 * X 4 ^ 2 := by
  dd_step

theorem wConj_step18 :
    dd 2 ((X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 3 * X 3 ^ 2 + X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 3 * X 3 * X 4 + X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 3 * X 4 ^ 2) : Poly R) =
      X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 2 * X 3 * X 4 + X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 2 * X 4 ^ 2 + X 0 ^ 3 * X 1 ^ 3 * X 2 * X 3 ^ 2 * X 4 + X 0 ^ 3 * X 1 ^ 3 * X 2 * X 3 * X 4 ^ 2 + X 0 ^ 3 * X 1 ^ 3 * X 3 ^ 2 * X 4 ^ 2 := by
  dd_step

theorem wConj_step19 :
    dd 1 ((X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 2 * X 3 * X 4 + X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 2 * X 4 ^ 2 + X 0 ^ 3 * X 1 ^ 3 * X 2 * X 3 ^ 2 * X 4 + X 0 ^ 3 * X 1 ^ 3 * X 2 * X 3 * X 4 ^ 2 + X 0 ^ 3 * X 1 ^ 3 * X 3 ^ 2 * X 4 ^ 2) : Poly R) =
      X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 2 * X 3 * X 4 + X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 2 * X 4 ^ 2 + X 0 ^ 3 * X 1 ^ 2 * X 2 * X 3 ^ 2 * X 4 + X 0 ^ 3 * X 1 ^ 2 * X 2 * X 3 * X 4 ^ 2 + X 0 ^ 3 * X 1 ^ 2 * X 3 ^ 2 * X 4 ^ 2 + X 0 ^ 3 * X 1 * X 2 ^ 2 * X 3 ^ 2 * X 4 + X 0 ^ 3 * X 1 * X 2 ^ 2 * X 3 * X 4 ^ 2 + X 0 ^ 3 * X 1 * X 2 * X 3 ^ 2 * X 4 ^ 2 + X 0 ^ 3 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 := by
  dd_step

-- The statement alone (a 10-term and a 15-term polynomial) needs more than the default
-- heartbeats to elaborate.
set_option maxHeartbeats 400000 in
theorem wConj_step20 :
    dd 0 ((X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 2 * X 3 * X 4 + X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 2 * X 4 ^ 2 + X 0 ^ 3 * X 1 ^ 2 * X 2 * X 3 ^ 2 * X 4 + X 0 ^ 3 * X 1 ^ 2 * X 2 * X 3 * X 4 ^ 2 + X 0 ^ 3 * X 1 ^ 2 * X 3 ^ 2 * X 4 ^ 2 + X 0 ^ 3 * X 1 * X 2 ^ 2 * X 3 ^ 2 * X 4 + X 0 ^ 3 * X 1 * X 2 ^ 2 * X 3 * X 4 ^ 2 + X 0 ^ 3 * X 1 * X 2 * X 3 ^ 2 * X 4 ^ 2 + X 0 ^ 3 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2) : Poly R) =
      X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 * X 3 * X 4 + X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 * X 4 ^ 2 + X 0 ^ 2 * X 1 ^ 2 * X 2 * X 3 ^ 2 * X 4 + X 0 ^ 2 * X 1 ^ 2 * X 2 * X 3 * X 4 ^ 2 + X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 2 * X 4 ^ 2 + X 0 ^ 2 * X 1 * X 2 ^ 2 * X 3 ^ 2 * X 4 + X 0 ^ 2 * X 1 * X 2 ^ 2 * X 3 * X 4 ^ 2 + X 0 ^ 2 * X 1 * X 2 * X 3 ^ 2 * X 4 ^ 2 + X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 + X 0 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 * X 4 + X 0 * X 1 ^ 2 * X 2 ^ 2 * X 3 * X 4 ^ 2 + X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 * X 4 ^ 2 + X 0 * X 1 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 + X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 := by
  dd_step

end Steps

end SchubertInstances

open SchubertInstances

/-! ### The two explicit Schubert polynomials -/

/-- `𝔖_{16723458} = h_4² - h_3 h_5` in `x_1, x_2, x_3` (the first display of §4). -/
theorem schubertPoly_wMain_eq_hsymm (R : Type*) [CommRing R] :
    schubertPoly R wMain = rename (Fin.castLE (by decide : 3 ≤ 8))
      (hsymm (Fin 3) R 4 ^ 2 - hsymm (Fin 3) R 3 * hsymm (Fin 3) R 5) := by
  apply SchubertBasic.rename_val_injective R 8
  rw [rename_val_schubertPoly, ofFinPerm_wMain, rename_rename]
  show SchubertLift.dSch _ (fun _ => (0 : R)) = rename (Fin.val : Fin 3 → ℕ) _
  rw [← foldl_dd_dSch _ (SchubertLift.Perm.w0 8) jsMain descB_jsMain, SchubertLift.dSch_w0,
    top_eight]
  simp only [jsMain, List.foldl_cons, List.foldl_nil]
  rw [wMain_step1, wMain_step2, wMain_step3, wMain_step4, wMain_step5, wMain_step6, wMain_step7,
    wMain_step8, wMain_step9, wMain_step10, wMain_step11, wMain_step12, wMain_step13,
    wMain_step14, wMain_step15, wMain_step16, wMain_step17, wMain_step18, wMain_step19,
    wMain_step20]
  simp only [map_sub, map_mul, map_pow, rename_val_hsymm_succ, rename_val_hsymm_zero,
    rename_val_hsymm_fin_zero]
  ring

/-- `𝔖_{14567238} = e_4² - e_3 e_5` in `x_1, …, x_5`, which is `s_{(2,2,2,2)}(x_1, …, x_5)` by the
dual Jacobi–Trudi identity. -/
theorem schubertPoly_wConj_eq_esymm (R : Type*) [CommRing R] :
    schubertPoly R wConj = rename (Fin.castLE (by decide : 5 ≤ 8))
      (esymm (Fin 5) R 4 ^ 2 - esymm (Fin 5) R 3 * esymm (Fin 5) R 5) := by
  apply SchubertBasic.rename_val_injective R 8
  rw [rename_val_schubertPoly, ofFinPerm_wConj, rename_rename]
  show SchubertLift.dSch _ (fun _ => (0 : R)) = rename (Fin.val : Fin 5 → ℕ) _
  rw [← foldl_dd_dSch _ (SchubertLift.Perm.w0 8) jsConj descB_jsConj, SchubertLift.dSch_w0,
    top_eight]
  simp only [jsConj, List.foldl_cons, List.foldl_nil]
  rw [wConj_step1, wConj_step2, wConj_step3, wConj_step4, wConj_step5, wConj_step6, wConj_step7,
    wConj_step8, wConj_step9, wConj_step10, wConj_step11, wConj_step12, wConj_step13,
    wConj_step14, wConj_step15, wConj_step16, wConj_step17, wConj_step18, wConj_step19,
    wConj_step20]
  rw [map_sub, map_mul, map_pow, rename_val_esymm_three, rename_val_esymm_four,
    rename_val_esymm_five]
  ring

end FKNonneg
