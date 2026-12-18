import FKNonneg.Vendor.SchubertLift.DividedDiff

-- Adapted from SchubertLift, `formal/SchubertLift/Newton/Chain.lean` at commit d22d702 (see `CREDITS.md`).

/-!
# From SchubertLift: `Newton/Chain.lean`

* Changes from the source, which was written for Lean v4.33.1: `import Mathlib` replaced
  by narrow imports; the deprecated `if_pos`/`if_neg`/`if_true`/`if_false` replaced by
  `ite_eq_left`/`ite_eq_right`/`ite_true`/`ite_false` (same statements).
  Every declaration, statement and proof is otherwise verbatim.
* References to "the paper" in this file are to SchubertLift's own notes, not to the paper
  formalized in `FKNonneg/Paper.lean`.
-/

/-!
# The Newton chain lemma

`H k p s = h_k(x_p, …, x_{p+s})` is the complete homogeneous symmetric polynomial of degree `k`
in the `s + 1` consecutive variables `x_p, …, x_{p+s}`, and `chain p s = ∂_{p+s-1} ∘ ⋯ ∘ ∂_p`.
The main result (paper §6, `lem:newton-chain`, 0-based) is

  `(∂_{p+s-1} ⋯ ∂_p)(x_p^k) = h_{k-s}(x_p, …, x_{p+s})` for `s ≤ k`, and `0` for `k < s`,

which follows from the one-step identity `∂_{p+s} h_{k+1}(x_p..x_{p+s}) = h_k(x_p..x_{p+s+1})`.
-/

namespace SchubertLift.Newton

open MvPolynomial
open SchubertLift.Perm (s Sn)

variable {A : Type*} [CommRing A]

/-! ### Complete homogeneous symmetric polynomials in consecutive variables -/

/-- `H k p s = h_k(x_p, …, x_{p+s})`, the complete homogeneous symmetric polynomial of degree `k`
in the `s+1` consecutive variables `x_p, …, x_{p+s}` (with `h_0 = 1`). -/
noncomputable def H (k p : ℕ) : ℕ → Poly A
  | 0 => X p ^ k
  | s + 1 => ∑ a ∈ Finset.range (k + 1), X (p + s + 1) ^ a * H (k - a) p s

@[simp] theorem H_zero (k p : ℕ) : H (A := A) k p 0 = X p ^ k := rfl

@[simp] theorem H_succ (k p s : ℕ) :
    H (A := A) k p (s + 1) = ∑ a ∈ Finset.range (k + 1), X (p + s + 1) ^ a * H (k - a) p s := rfl

theorem H_deg_zero (p s : ℕ) : H (A := A) 0 p s = 1 := by
  induction s with
  | zero => rw [H_zero, pow_zero]
  | succ s ih => rw [H_succ, Finset.sum_range_one, pow_zero, one_mul, Nat.zero_sub, ih]

theorem isHomogeneous_H (k p s : ℕ) : IsHomogeneous (H (A := A) k p s) k := by
  induction s generalizing k with
  | zero => rw [H_zero]; exact isHomogeneous_X_pow p k
  | succ s ih =>
    rw [H_succ]
    apply IsHomogeneous.sum
    intro a ha
    rw [Finset.mem_range] at ha
    have e : k = a + (k - a) := by omega
    conv_rhs => rw [e]
    exact (isHomogeneous_X_pow _ a).mul (ih (k - a))

theorem varsLt_H (k p s : ℕ) : VarsLt (H (A := A) k p s) (p + s + 1) := by
  induction s generalizing k with
  | zero => rw [H_zero]; exact (varsLt_X (by omega)).pow k
  | succ s ih =>
    rw [H_succ]
    apply VarsLt.sum
    intro a _
    exact ((varsLt_X (by omega)).pow a).mul ((ih (k - a)).mono (by omega))

theorem constantCoeff_H (k p s : ℕ) :
    constantCoeff (H (A := A) k p s) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; rw [H_deg_zero, map_one]
  · rw [constantCoeff_eq]
    exact (isHomogeneous_H k p s).coeff_eq_zero (by simpa using Ne.symm hk)

theorem aeval_zero_H (k p s : ℕ) :
    aeval (fun _ => (0 : A)) (H (A := A) k p s) = if k = 0 then 1 else 0 := by
  rw [aeval_zero', constantCoeff_H, Algebra.algebraMap_self, RingHom.id_apply]

/-- The standard recurrence `h_{k+1}(x_p..x_{p+s+1}) = h_{k+1}(x_p..x_{p+s}) + x_{p+s+1} h_k(x_p..x_{p+s+1})`. -/
theorem H_succ_succ (k p s : ℕ) :
    H (A := A) (k + 1) p (s + 1) = H (k + 1) p s + X (p + s + 1) * H k p (s + 1) := by
  rw [H_succ, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, add_comm, H_succ,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.add_sub_add_right, pow_succ', mul_assoc]

/-- `h_{k+1}(x_p..x_{p+s}) = G + x_{p+s} h_k(x_p..x_{p+s})` with `G` not involving `x_{p+s}, x_{p+s+1}, …`. -/
theorem exists_H_succ_eq (k p s : ℕ) :
    ∃ G : Poly A, VarsLt G (p + s) ∧ H (k + 1) p s = G + X (p + s) * H k p s := by
  cases s with
  | zero =>
    refine ⟨0, varsLt_zero _, ?_⟩
    rw [H_zero, H_zero, zero_add, pow_succ']
    rfl
  | succ s =>
    refine ⟨H (k + 1) p s, varsLt_H (k + 1) p s, ?_⟩
    rw [H_succ_succ]
    rfl

theorem dd_H_zero (p s : ℕ) : dd (p + s) (H (A := A) 0 p s) = 0 := by
  rw [H_deg_zero, dd_one]

/-- `∂_{p+s} h_{k+1}(x_p..x_{p+s}) = h_k(x_p..x_{p+s+1})`. -/
theorem dd_H_succ (k p s : ℕ) : dd (p + s) (H (A := A) (k + 1) p s) = H k p (s + 1) := by
  induction k with
  | zero =>
    obtain ⟨G, hG, e⟩ := exists_H_succ_eq (A := A) 0 p s
    rw [e, dd_add, dd_eq_zero_of_varsLt hG le_rfl, H_deg_zero, mul_one, dd_X_self, zero_add,
      H_deg_zero]
  | succ k ih =>
    obtain ⟨G, hG, e⟩ := exists_H_succ_eq (A := A) (k + 1) p s
    rw [e, dd_add, dd_eq_zero_of_varsLt hG le_rfl, dd_mul, dd_X_self, smul_X, Perm.s_apply_self,
      ih, one_mul, zero_add, H_succ_succ]

/-! ### The chain `∂_{p+s-1} ∘ ⋯ ∘ ∂_p` -/

/-- The chain `∂_{p+s-1} ∘ ⋯ ∘ ∂_p` (empty when `s = 0`). -/
noncomputable def chain (p : ℕ) : ℕ → Module.End A (Poly A)
  | 0 => LinearMap.id
  | s + 1 => dd (p + s) ∘ₗ chain p s

@[simp] theorem chain_zero (p : ℕ) : chain (A := A) p 0 = LinearMap.id := rfl

@[simp] theorem chain_succ (p s : ℕ) : chain (A := A) p (s + 1) = dd (p + s) ∘ₗ chain p s := rfl

theorem chain_zero_apply (p : ℕ) (f : Poly A) : chain p 0 f = f := rfl

theorem chain_succ_apply (p s : ℕ) (f : Poly A) :
    chain p (s + 1) f = dd (p + s) (chain p s f) := rfl

/-- lem:newton-chain: `(∂_{p+s-1} ⋯ ∂_p)(x_p^k) = h_{k-s}(x_p, …, x_{p+s})` for `s ≤ k`. -/
theorem chain_X_pow_of_le {p s k : ℕ} (h : s ≤ k) :
    chain (A := A) p s (X p ^ k) = H (k - s) p s := by
  induction s with
  | zero => rw [chain_zero_apply, Nat.sub_zero, H_zero]
  | succ s ih =>
    rw [chain_succ_apply, ih (by omega)]
    have e : k - s = (k - (s + 1)) + 1 := by omega
    rw [e, dd_H_succ]

/-- lem:newton-chain: `(∂_{p+s-1} ⋯ ∂_p)(x_p^k) = 0` for `k < s`. -/
theorem chain_X_pow_of_lt {p s k : ℕ} (h : k < s) : chain (A := A) p s (X p ^ k) = 0 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [chain_succ_apply]
    rcases Nat.lt_or_ge k s with hk | hk
    · rw [ih hk, dd_zero]
    · have hks : k = s := by omega
      subst hks
      rw [chain_X_pow_of_le le_rfl, Nat.sub_self, dd_H_zero]

theorem constantCoeff_chain_X_pow (p s k : ℕ) :
    constantCoeff (chain (A := A) p s (X p ^ k)) = if k = s then 1 else 0 := by
  rcases Nat.lt_or_ge k s with h | h
  · rw [chain_X_pow_of_lt h, map_zero, ite_eq_right (by omega)]
  · rw [chain_X_pow_of_le h, constantCoeff_H]
    by_cases hks : k = s
    · rw [ite_eq_left hks, ite_eq_left (by omega)]
    · rw [ite_eq_right hks, ite_eq_right (by omega)]

/-- The chain is linear over polynomials not involving `x_p, …, x_{p+s}`. -/
theorem chain_mul_of_dd_eq_zero {p s : ℕ} {g : Poly A} (hg : ∀ j, j < s → dd (p + j) g = 0)
    (f : Poly A) : chain p s (g * f) = g * chain p s f := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [chain_succ_apply, chain_succ_apply, ih (fun j hj => hg j (by omega)),
      dd_mul_of_smul_eq (dd_eq_zero_iff.mp (hg s (Nat.lt_succ_self s)))]

theorem chain_C_mul (p s : ℕ) (c : A) (f : Poly A) : chain p s (C c * f) = C c * chain p s f :=
  chain_mul_of_dd_eq_zero (fun j _ => dd_C (p + j) c) f

/-- A monomial-support criterion for `∂ᵢ g = 0`. -/
theorem dd_eq_zero_of_support {i : ℕ} {g : Poly A}
    (h : ∀ m ∈ g.support, m i = 0 ∧ m (i + 1) = 0) : dd i g = 0 := by
  apply dd_eq_zero_of_smul_eq
  rw [smul_def, g.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [rename_monomial, Finsupp.mapDomain_congr (g := id) (fun j hj => ?_), Finsupp.mapDomain_id]
  obtain ⟨h1, h2⟩ := h m hm
  have hj' := Finsupp.mem_support_iff.mp hj
  exact Perm.s_apply_of_ne i (by rintro rfl; exact hj' h1) (by rintro rfl; exact hj' h2)

/-- Naturality of the chain in the coefficient ring. -/
theorem map_chain {B : Type*} [CommRing B] (φ : A →+* B) (p s : ℕ) (f : Poly A) :
    map φ (chain p s f) = chain p s (map φ f) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [chain_succ_apply, chain_succ_apply, map_dd, ih]

theorem VarsLt.chain {f : Poly A} {N p s : ℕ} (hf : VarsLt f N) (h : p + s + 1 ≤ N) :
    VarsLt (chain p s f) N := by
  induction s with
  | zero => exact hf
  | succ s ih =>
    rw [chain_succ_apply]
    exact (ih (by omega)).dd (by omega)

theorem IsHomogeneous.chain {f : Poly A} {d p s : ℕ} (hf : IsHomogeneous f (d + s)) :
    IsHomogeneous (chain p s f) d := by
  induction s generalizing d with
  | zero => exact hf
  | succ s ih =>
    rw [chain_succ_apply]
    exact (ih (d := d + 1) (by rwa [add_assoc, add_comm 1 s])).dd (p + s)

/-- Dot-notation alias of `VarsLt.chain` (so that `hf.chain h` works for `hf : VarsLt f N`,
as `hf.dd` does). No such alias is provided for `IsHomogeneous.chain`: one in the
`MvPolynomial` namespace would make `IsHomogeneous.chain` ambiguous in files opening both
`MvPolynomial` and `SchubertLift.Newton`. -/
protected theorem _root_.SchubertLift.VarsLt.chain {f : Poly A} {N p s : ℕ} (hf : VarsLt f N)
    (h : p + s + 1 ≤ N) : VarsLt (chain p s f) N :=
  SchubertLift.Newton.VarsLt.chain hf h

end SchubertLift.Newton
