import FKNonneg.Degree8.Forms
import FKNonneg.Rep.Coupling
import FKNonneg.Degree8.Factorization
import FKNonneg.Algebra.Cone

/-!
# Proposition 3.4

`prop_inequality` is Proposition 3.4: `φ_0(m) ≤ φ_1(m) + φ_2(m) + φ_3(m) + φ_4(m)` for every
monomial `m` of degree eight in `E_8`, over any ordered field. `Deg8.psi_mono_nonneg` restates it as
`ψ(m) ≥ 0`.
-/

namespace FKNonneg

/-! ### Auxiliary lemmas -/

namespace InequalityAux

open Equiv

/-- The pairs reversed by `σ₁ = t₇₈` (0-based `(6,7)`). -/
theorem reversed_one : ∀ a b : Fin 8, a < b → ¬ Deg8.sigma 1 a < Deg8.sigma 1 b →
    a = 6 ∧ b = 7 := by decide

/-- The pairs reversed by `σ₂ = t₁₂` (0-based `(0,1)`). -/
theorem reversed_two : ∀ a b : Fin 8, a < b → ¬ Deg8.sigma 2 a < Deg8.sigma 2 b →
    a = 0 ∧ b = 1 := by decide

/-- The pairs reversed by `σ₃ = t₆₇` (0-based `(5,6)`). -/
theorem reversed_three : ∀ a b : Fin 8, a < b → ¬ Deg8.sigma 3 a < Deg8.sigma 3 b →
    a = 5 ∧ b = 6 := by decide

/-- The pairs reversed by `σ₄ = 13562478`. -/
theorem reversed_four : ∀ a b : Fin 8, a < b → ¬ Deg8.sigma 4 a < Deg8.sigma 4 b →
    (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4) ∨
      (a = 3 ∧ b = 5) := by decide

theorem u_eq_sigma_mul (i : Fin 5) : Deg8.u i = Deg8.sigma i * Deg8.u 0 := by
  simp [Deg8.sigma]

theorem length_valsAlong {n : ℕ} (u : Equiv.Perm (Fin n)) (w : List (Gen n)) :
    (valsAlong u w).length = w.length := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih => simp [valsAlong, ih]

/-- If `π(w) = g` and `σ_i` reverses no pair of values exchanged along `w` from `u₀`, then
`u_i · w = u_i g`. -/
theorem actWord_u_of_not_reversed (w : List (Gen 8)) (hg : wordPerm w = Deg8.g) (i : Fin 5)
    (hi : ∀ p ∈ valsAlong (Deg8.u 0) w, Deg8.sigma i p.1 < Deg8.sigma i p.2) :
    actWord (Deg8.u i) w = some (Deg8.u i * Deg8.g) := by
  rw [CouplingAux.actWord_eq_ite, hg, u_eq_sigma_mul i, CouplingAux.valsAlong_mul]
  have h : ∀ q ∈ (valsAlong (Deg8.u 0) w).map (fun p => (Deg8.sigma i p.1, Deg8.sigma i p.2)),
      q.1 < q.2 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact hi p hp
  split_ifs
  rfl

/-- The main step of the proof of Proposition 3.4: if `u₀ · w = u₀ g` for a word `w` of length
eight, then `u_i · w = u_i g` for some `i ≥ 1`. -/
theorem exists_good (w : List (Gen 8)) (hw : w.length = 8)
    (h0 : actWord (Deg8.u 0) w = some (Deg8.u 0 * Deg8.g)) :
    actWord (Deg8.u 1) w = some (Deg8.u 1 * Deg8.g) ∨
      actWord (Deg8.u 2) w = some (Deg8.u 2 * Deg8.g) ∨
      actWord (Deg8.u 3) w = some (Deg8.u 3 * Deg8.g) ∨
      actWord (Deg8.u 4) w = some (Deg8.u 4 * Deg8.g) := by
  rw [CouplingAux.actWord_eq_ite] at h0
  split_ifs at h0 with hinc
  have hg : wordPerm w = Deg8.g := mul_left_cancel (Option.some.inj h0)
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcon
  have bad : ∀ i : Fin 5, actWord (Deg8.u i) w ≠ some (Deg8.u i * Deg8.g) →
      ∃ p ∈ valsAlong (Deg8.u 0) w, ¬ Deg8.sigma i p.1 < Deg8.sigma i p.2 := by
    intro i hi
    by_contra hb
    simp only [not_exists, not_and, not_not] at hb
    exact hi (actWord_u_of_not_reversed w hg i hb)
  set V := valsAlong (Deg8.u 0) w with hV
  set L : List (Perm (Fin 8)) := V.reverse.map fun p => swap p.1 p.2 with hL
  have memL : ∀ p ∈ V, ∀ a b : Fin 8, p.1 = a → p.2 = b → swap a b ∈ L := by
    rintro p hp a b rfl rfl
    exact List.mem_map.mpr ⟨p, List.mem_reverse.mpr hp, rfl⟩
  obtain ⟨p1, hp1, hr1⟩ := bad 1 hc1
  obtain ⟨p2, hp2, hr2⟩ := bad 2 hc2
  obtain ⟨p3, hp3, hr3⟩ := bad 3 hc3
  obtain ⟨p4, hp4, hr4⟩ := bad 4 hc4
  obtain ⟨e11, e12⟩ := reversed_one p1.1 p1.2 (hinc p1 hp1) hr1
  obtain ⟨e21, e22⟩ := reversed_two p2.1 p2.2 (hinc p2 hp2) hr2
  obtain ⟨e31, e32⟩ := reversed_three p3.1 p3.2 (hinc p3 hp3) hr3
  apply lem_factorization
  refine ⟨L, ?_, ?_, ?_, memL p2 hp2 0 1 e21 e22, memL p3 hp3 5 6 e31 e32,
    memL p1 hp1 6 7 e11 e12, ?_⟩
  · rw [hL, List.length_map, List.length_reverse, hV, length_valsAlong, hw]
  · intro τ hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact ⟨p.1, p.2, (hinc p (List.mem_reverse.mp hp)).ne, rfl⟩
  · have h := CouplingAux.mul_wordPerm (Deg8.u 0) w
    rw [hg] at h
    rw [← Deg8.gamma_eq, h, mul_inv_cancel_right]
  · rcases reversed_four p4.1 p4.2 (hinc p4 hp4) hr4 with
      ⟨ea, eb⟩ | ⟨ea, eb⟩ | ⟨ea, eb⟩ | ⟨ea, eb⟩ | ⟨ea, eb⟩
    · exact Or.inl (memL p4 hp4 _ _ ea eb)
    · exact Or.inr (Or.inl (memL p4 hp4 _ _ ea eb))
    · exact Or.inr (Or.inr (Or.inl (memL p4 hp4 _ _ ea eb)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (memL p4 hp4 _ _ ea eb))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (memL p4 hp4 _ _ ea eb))))

end InequalityAux

/-! ### Proposition 3.4 -/

/-- Proposition 3.4, for the monomial `mono K w` of a word `w` of length eight. -/
theorem prop_inequality (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : List (Gen 8)) (hw : w.length = 8) :
    Deg8.phi K 0 (FKAlg.mono K w) ≤
      Deg8.phi K 1 (FKAlg.mono K w) + Deg8.phi K 2 (FKAlg.mono K w) + Deg8.phi K 3 (FKAlg.mono K w) +
        Deg8.phi K 4 (FKAlg.mono K w) := by
  have hnn : ∀ i : Fin 5, (0 : K) ≤ Deg8.phi K i (FKAlg.mono K w) := by
    intro i
    rw [Deg8.phi_mono]
    split_ifs <;> norm_num
  rw [Deg8.phi_mono K 0]
  split_ifs with h0
  · have hge : ∀ i : Fin 5, actWord (Deg8.u i) w = some (Deg8.u i * Deg8.g) →
        (1 : K) ≤ Deg8.phi K i (FKAlg.mono K w) := by
      intro i hgood
      rw [Deg8.phi_mono]
      simp [hgood]
    have h1' := hnn 1
    have h2' := hnn 2
    have h3' := hnn 3
    have h4' := hnn 4
    rcases InequalityAux.exists_good w hw h0 with h | h | h | h
    · linarith [hge 1 h]
    · linarith [hge 2 h]
    · linarith [hge 3 h]
    · linarith [hge 4 h]
  · have h1' := hnn 1
    have h2' := hnn 2
    have h3' := hnn 3
    have h4' := hnn 4
    linarith

/-! ### `ψ(m) ≥ 0` for monomials of degree eight -/

theorem Deg8.psi_mono_nonneg (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : List (Gen 8)) (hw : w.length = 8) : 0 ≤ Deg8.psi K (FKAlg.mono K w) := by
  have h := prop_inequality K w hw
  simp only [Deg8.psi, LinearMap.sub_apply, LinearMap.add_apply]
  linarith

end FKNonneg
