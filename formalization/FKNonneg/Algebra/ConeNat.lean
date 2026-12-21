import FKNonneg.Algebra.Relabel

/-!
# Nonnegative integer combinations of monomials

Closure properties of `EplusNat R n`, the nonnegative integer combinations of monomials of
`E_n` over a commutative ring `R`: it contains the monomials, it is closed under sums and
products, and linear maps that send every monomial to a monomial or to `0` preserve it.
-/

namespace FKNonneg

variable (R : Type*) [CommRing R] {n : ℕ}

theorem mono_mem_EplusNat (w : List (Gen n)) : FKAlg.mono R w ∈ EplusNat R n :=
  AddSubmonoid.subset_closure ⟨w, rfl⟩

theorem one_mem_EplusNat : (1 : FKAlg R n) ∈ EplusNat R n := by
  rw [← FKAlg.mono_nil R]; exact mono_mem_EplusNat R []

theorem gen_mem_EplusNat (a : Gen n) : FKAlg.gen R a ∈ EplusNat R n := by
  have h : FKAlg.mono R [a] = FKAlg.gen R a := by simp [FKAlg.mono]
  rw [← h]; exact mono_mem_EplusNat R [a]

/-- Induction principle for `EplusNat`. -/
@[elab_as_elim]
theorem EplusNat_induction {P : (x : FKAlg R n) → x ∈ EplusNat R n → Prop}
    (mono : ∀ w, P (FKAlg.mono R w) (mono_mem_EplusNat R w))
    (zero : P 0 (zero_mem _))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x + y) (add_mem hx hy))
    {x : FKAlg R n} (hx : x ∈ EplusNat R n) : P x hx := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => obtain ⟨w, rfl⟩ := hy; exact mono w
  | zero => exact zero
  | add x y hx' hy' hx hy => exact add x y hx' hy' hx hy

theorem nsmul_mem_EplusNat {x : FKAlg R n} (hx : x ∈ EplusNat R n) (c : ℕ) :
    c • x ∈ EplusNat R n :=
  AddSubmonoid.nsmul_mem _ hx c

theorem sum_mem_EplusNat {ι : Type*} (s : Finset ι) {f : ι → FKAlg R n}
    (hf : ∀ i ∈ s, f i ∈ EplusNat R n) : ∑ i ∈ s, f i ∈ EplusNat R n :=
  AddSubmonoid.sum_mem _ hf

theorem EplusNat_mul {x y : FKAlg R n} (hx : x ∈ EplusNat R n) (hy : y ∈ EplusNat R n) :
    x * y ∈ EplusNat R n := by
  induction hx using EplusNat_induction with
  | mono w =>
    induction hy using EplusNat_induction with
    | mono w' => rw [← FKAlg.mono_append]; exact mono_mem_EplusNat R _
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'

theorem EplusNat_pow {x : FKAlg R n} (hx : x ∈ EplusNat R n) (m : ℕ) : x ^ m ∈ EplusNat R n := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem_EplusNat R
  | succ m ih => rw [pow_succ]; exact EplusNat_mul R ih hx

/-- A linear map sending every monomial to a monomial or to `0` maps `EplusNat R n` into
`EplusNat R m`. -/
theorem EplusNat_map_of_mono {m : ℕ} (f : FKAlg R n →ₗ[R] FKAlg R m)
    (hf : ∀ w : List (Gen n),
      f (FKAlg.mono R w) = 0 ∨ ∃ w' : List (Gen m), f (FKAlg.mono R w) = FKAlg.mono R w')
    {x : FKAlg R n} (hx : x ∈ EplusNat R n) : f x ∈ EplusNat R m := by
  induction hx using EplusNat_induction with
  | mono w =>
    rcases hf w with h | ⟨w', h⟩
    · rw [h]; exact zero_mem _
    · rw [h]; exact mono_mem_EplusNat R w'
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- An algebra map sending every generator to a generator or to `0` preserves `EplusNat`. -/
theorem EplusNat_map_of_gen {m : ℕ} (F : FKAlg R n →ₐ[R] FKAlg R m)
    (hF : ∀ a : Gen n, F (FKAlg.gen R a) = 0 ∨ ∃ b : Gen m, F (FKAlg.gen R a) = FKAlg.gen R b)
    {x : FKAlg R n} (hx : x ∈ EplusNat R n) : F x ∈ EplusNat R m :=
  EplusNat_map_of_mono R F.toLinearMap (FKAlg.algHom_mono_of_gen R F hF) hx

/-- The automorphism `ω` of §5.6 preserves `EplusNat`. -/
theorem omegaAut_EplusNat {x : FKAlg R n} (hx : x ∈ EplusNat R n) :
    omegaAut R n x ∈ EplusNat R n :=
  EplusNat_map_of_gen R (omegaAut R n).toAlgHom (fun a => Or.inr ⟨_, omegaAut_gen R a⟩) hx

end FKNonneg
