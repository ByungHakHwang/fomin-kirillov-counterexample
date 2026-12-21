import FKNonneg.Appendix.Connected
import FKNonneg.Appendix.Embed
import FKNonneg.Appendix.Factor

/-!
# Theorem A.1

Let `a ≥ b ≥ 0` with `b ≤ 3`, and let `1 ≤ k < n`. Theorem A.1 states that
`s_{(a,b)}(θ_1, …, θ_k)` is a nonnegative integer combination of monomials (`thm_three`).

For a set partition `ρ` of `[n]`, put `F_ρ(r, s) = pr_ρ(h_r h_s)` (`prPair`). The generating
function `Σ F(r, s) y₁^r y₂^s` of a symmetric family `F` is `Σ_λ σF(λ) s_λ(y₁, y₂)` over the
partitions `λ = (u, v)`, where `σF(u, v) = F(u, v) - F(u+1, v-1)` (`TwoVar.schurCoeff`); for
`F = F_ρ` this is `pr_ρ(s_{(u,v)}(θ_1, …, θ_k))` by (2.2) (`schurCoeff_prPair`). The proof of the
paper factors the generating function of `F_ρ` as the product over the parts `S ∈ ρ` of those of
`F_{ρ_S}`, and uses the Littlewood–Richardson rule in two variables. Lean splits off one part at a
time: if `S` is a part of `ρ`, then `F_ρ` is the convolution of `F_{ρ_S}` and `F_{ρ'}`, where `ρ'`
is `ρ` with `S` split into singletons (`prRho_hTheta_mul_eq_conv`), and the coefficients
`σ(F ⋆ G)(a, b)` with `b ≤ 3` are nonnegative integer combinations of products of coefficients
`σF(u, v)` and `σG(u', v')` with `v, v' ≤ 3` (`TwoVar.schurCoeff_conv_mem_of`). Induction on the
number of pairs of distinct elements in one part of `ρ` (`three_aux`) reduces the theorem to the
partitions `ρ_S`, where `pr_{ρ_S}(s_{(u,v)}(θ_1, …, θ_k))` is the image under `j` of the connected
part of `s_{(u,v)}(θ_1, …, θ_{k'})` in `E_{|S|}` (`prRho_rhoIn_hTheta_mul`), positive by
Lemma A.4 (`part_mem`).
-/

namespace FKNonneg

open FKAlg
open scoped Classical

variable {n : ℕ}

/-- `F_ρ(r, s) = pr_ρ(h_r h_s)`, with `h_r = h_r(θ_1, …, θ_k)`. -/
noncomputable def prPair (R : Type*) [CommRing R] (n k : ℕ) (ρ : Fin n → Fin n → Prop)
    (r s : ℕ) : FKAlg R n :=
  prRho R ρ (hTheta R n k r * hTheta R n k s)

theorem prPair_symm (R : Type*) [CommRing R] (k : ℕ) (ρ : Fin n → Fin n → Prop) (r s : ℕ) :
    prPair R n k ρ r s = prPair R n k ρ s r := by
  rw [prPair, prPair, hTheta_mul_comm]

theorem hTheta_zero_eq_one (R : Type*) [CommRing R] (n k : ℕ) : hTheta R n k 0 = 1 := by
  unfold hTheta
  rw [MvPolynomial.hsymm_zero, map_one]

/-- `σF(u, v)` commutes with additive maps. -/
theorem schurCoeff_map {M N : Type*} [Ring M] [Ring N] (f : M →+ N) (F : ℕ → ℕ → M)
    (u v : ℕ) : TwoVar.schurCoeff (fun r s => f (F r s)) u v = f (TwoVar.schurCoeff F u v) := by
  unfold TwoVar.schurCoeff
  split_ifs <;> simp [map_sub]

/-- (2.2): `σ(h_r h_s)(u, v) = s_{(u,v)}(θ_1, …, θ_k)`. -/
theorem schurCoeff_hTheta_mul (R : Type*) [CommRing R] (n k : ℕ) {u v : ℕ} (hvu : v ≤ u) :
    TwoVar.schurCoeff (fun r s => hTheta R n k r * hTheta R n k s) u v =
      schurTheta R n k (twoRow u v) := by
  unfold TwoVar.schurCoeff
  dsimp only
  split_ifs with hv
  · subst hv
    rw [SmallAux.schurTheta_twoRow_zero, hTheta_zero_eq_one, mul_one]
  · rw [FamilyAux.schurTheta_twoRow R n k u v hvu (Nat.pos_of_ne_zero hv)]

/-- `σF_ρ(u, v) = pr_ρ(s_{(u,v)}(θ_1, …, θ_k))`. -/
theorem schurCoeff_prPair (R : Type*) [CommRing R] (k : ℕ) (ρ : Fin n → Fin n → Prop)
    {u v : ℕ} (hvu : v ≤ u) :
    TwoVar.schurCoeff (prPair R n k ρ) u v = prRho R ρ (schurTheta R n k (twoRow u v)) := by
  rw [← schurCoeff_hTheta_mul R n k hvu]
  exact schurCoeff_map (prRho R ρ).toAddMonoidHom _ u v

/-- The coefficients `σF(u, v)` with `v ≤ 3` are nonnegative integer combinations of
monomials. -/
def CoeffsPos (R : Type*) [CommRing R] (F : ℕ → ℕ → FKAlg R n) : Prop :=
  ∀ u v, v ≤ u → v ≤ 3 → TwoVar.schurCoeff F u v ∈ EplusNat R n

/-- The case of a single part: `pr_{ρ_S}(s_{(u,v)}(θ_1, …, θ_k))` is positive for every
`S ⊆ [n]` and `v ≤ 3`. -/
theorem part_mem (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (S : Finset (Fin n)) : CoeffsPos R (prPair R n k (rhoIn S)) := by
  intro u v hvu hv
  set k' := (S.filter fun i : Fin n => (i : ℕ) < k).card with hk'
  by_cases hS1 : S.card ≤ 1
  · have hF : prPair R n k (rhoIn S) = fun r s => if r = 0 ∧ s = 0 then 1 else 0 := by
      funext r s
      exact prRho_rhoIn_hTheta_mul_of_card_le_one R hk hkn S hS1 r s
    rw [hF]
    unfold TwoVar.schurCoeff
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · simp only [ite_true, and_true]
      split_ifs
      · exact one_mem_EplusNat R
      · exact zero_mem _
    · simp [Nat.pos_iff_ne_zero.mp hv0]
  by_cases hkS : k' = 0 ∨ k' = S.card
  · have hF : prPair R n k (rhoIn S) = fun _ _ => 0 := by
      funext r s
      exact prRho_rhoIn_hTheta_mul_eq_zero R hk hkn S (by omega) hkS r s
    rw [hF]
    unfold TwoVar.schurCoeff
    simp
  push Not at hkS
  have hk'S : k' ≤ S.card := Finset.card_filter_le _ _
  have hF : prPair R n k (rhoIn S) = fun r s =>
      (embSub R S).toLinearMap.toAddMonoidHom.comp (connPart R).toAddMonoidHom
        (hTheta R S.card k' r * hTheta R S.card k' s) := by
    funext r s
    exact prRho_rhoIn_hTheta_mul R S (Nat.pos_of_ne_zero hkS.1) (lt_of_le_of_ne hk'S hkS.2) r s
  rw [hF, schurCoeff_map, schurCoeff_hTheta_mul R S.card k' hvu]
  exact embSub_mem_EplusNat R S (lem_connected R (Nat.pos_of_ne_zero hkS.1)
    (lt_of_le_of_ne hk'S hkS.2) hvu hv)

/-- The number of ordered pairs of distinct elements in one part of `ρ`. -/
noncomputable def offDiag (ρ : Fin n → Fin n → Prop) : ℕ :=
  (Finset.univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2 ∧ ρ q.1 q.2).card

theorem prRho_eq_zero_of_not_equivalence (R : Type*) [CommRing R] {ρ : Fin n → Fin n → Prop}
    (hρ : ¬ Equivalence ρ) (x : FKAlg R n) : prRho R ρ x = 0 := by
  induction x using induction_mono R with
  | h0 => exact map_zero _
  | hadd x y hx hy => rw [map_add, hx, hy, add_zero]
  | hsmul c x hx => rw [map_smul, hx, smul_zero]
  | hmono w =>
    rw [prRho_mono, ite_eq_right]
    intro h
    exact hρ (h ▸ Relation.EqvGen.is_equivalence _)

/-- Theorem A.1 for the components `pr_ρ`, by induction on `offDiag ρ`. -/
theorem three_aux (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ∀ m (ρ : Fin n → Fin n → Prop), offDiag ρ = m → CoeffsPos R (prPair R n k ρ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro ρ hm
  by_cases hρ : Equivalence ρ
  swap
  · have hF : prPair R n k ρ = fun _ _ => 0 := by
      funext r s
      exact prRho_eq_zero_of_not_equivalence R hρ _
    intro u v _ _
    rw [hF]
    unfold TwoVar.schurCoeff
    simp
  by_cases hdiag : ∃ x₀ y, x₀ ≠ y ∧ ρ x₀ y
  · obtain ⟨x₀, y₀, hxy, hρxy⟩ := hdiag
    set S := Finset.univ.filter (ρ x₀) with hSdef
    have hS : ∀ y, y ∈ S ↔ ρ x₀ y := fun y => by simp [hSdef]
    have hconv : prPair R n k ρ = TwoVar.conv (prPair R n k (rhoIn S))
        (prPair R n k (rhoOff S ρ)) := by
      funext r s
      exact prRho_hTheta_mul_eq_conv R hk hkn ρ hρ S x₀ hS r s
    have hlt : offDiag (rhoOff S ρ) < m := by
      rw [← hm]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨(x₀, y₀), ?_, ?_⟩)
      · intro q hq
        rw [Finset.mem_filter] at hq ⊢
        obtain ⟨-, hne, h | h⟩ := hq
        · exact absurd h hne
        · exact ⟨Finset.mem_univ _, hne, h.2.2⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hxy, hρxy⟩
      · rw [Finset.mem_filter]
        rintro ⟨-, -, h | h⟩
        · exact hxy h
        · exact h.1 ((hS x₀).mpr (hρ.refl x₀))
    intro u v hvu hv
    rw [hconv]
    exact TwoVar.schurCoeff_conv_mem_of (fun x hx y hy => EplusNat_mul R hx hy)
      (prPair_symm R k _) (prPair_symm R k _) 3 (part_mem R hk hkn S)
      (ih _ hlt _ rfl) hvu hv
  · push Not at hdiag
    have hEq : ρ = rhoIn ∅ := by
      funext x y
      apply propext
      simp only [rhoIn, Finset.notMem_empty, false_and, or_false]
      exact ⟨fun h => by_contra fun hne => hdiag x y hne h, fun h => h ▸ hρ.refl x⟩
    rw [hEq]
    exact part_mem R hk hkn ∅

/-- **Theorem A.1.** Let `a ≥ b ≥ 0` with `b ≤ 3`, and let `1 ≤ k < n`. Then
`s_{(a,b)}(θ_1, …, θ_k)` is a nonnegative integer linear combination of monomials. -/
theorem schurTheta_twoRow_mem_EplusNat_of_snd_le_three (R : Type*) [CommRing R] {a b k : ℕ}
    (hba : b ≤ a) (hb : b ≤ 3) (hk : 1 ≤ k) (hkn : k < n) :
    schurTheta R n k (twoRow a b) ∈ EplusNat R n := by
  refine mem_EplusNat_of_prRho R fun ρ => ?_
  rw [← schurCoeff_prPair R k ρ hba]
  exact three_aux R hk hkn _ ρ rfl a b hba hb

end FKNonneg
