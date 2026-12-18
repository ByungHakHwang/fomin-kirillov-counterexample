import FKNonneg.Family.Symmetry
import FKNonneg.Family.Theorem
import FKNonneg.Schubert.Instances
import FKNonneg.Schubert.Theta

/-!
# Conjugate partitions

Corollary 5.10 (`cor_conjugate`, `cor_conjugate_a`, `cor_conjugate_b`):
`s_λ(θ_1, …, θ_k) ∈ E_n⁺` iff `s_{λ'}(θ_1, …, θ_{n-k}) ∈ E_n⁺`, and parts (a) and (b) for
`λ = (2^b, 1^{a-b})`. As in Lemma 5.9, the Lean statement of `cor_conjugate` has no hypothesis that
`λ` fits in the `k × (n-k)` rectangle. The file also proves the example of §1,
`𝔖_{14567238}(θ) = s_{(2,2,2,2)}(θ_1, …, θ_5) ∉ E_8⁺` (`wConj_not_mem`).
-/

open MvPolynomial

namespace FKNonneg

namespace ConjugateAux

/-- The conjugate of `(2^b, 1^(a-b))` is `(a, b)`. -/
theorem twoCol_conjugate (a b : ℕ) (h : b ≤ a) : (twoCol a b h).conjugate = twoRow a b := by
  rw [← twoRow_conjugate a b h, Nat.Partition.conjugate_conjugate]

/-- `ω` preserves and reflects membership in `E_n⁺` (Lemma 5.9, first assertions). -/
theorem omegaAut_mem_Eplus_iff (n : ℕ) (x : FKAlg ℚ n) :
    omegaAut ℚ n x ∈ Eplus ℚ n ↔ x ∈ Eplus ℚ n := by
  have hE := omegaAut_Eplus ℚ n
  have hsub : ∀ y ∈ Eplus ℚ n, omegaAut ℚ n y ∈ Eplus ℚ n := fun y hy => by
    have : omegaAut ℚ n y ∈ (omegaAut ℚ n) '' (Eplus ℚ n : Set (FKAlg ℚ n)) := Set.mem_image_of_mem _ hy
    rw [hE] at this
    exact this
  refine ⟨fun h => ?_, hsub x⟩
  have := hsub _ h
  rwa [omegaAut_omegaAut] at this

end ConjugateAux

/-! ### Corollary 5.10 and the example `14567238` -/

open FKAlg in
/-- Corollary 5.10, first assertion, for every partition `μ` (the paper's `λ`), without the
hypothesis that `μ` fits in the `k × (n-k)` rectangle. -/
theorem cor_conjugate {m : ℕ} (μ : m.Partition) (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    schurTheta ℚ n k μ ∈ Eplus ℚ n ↔ schurTheta ℚ n (n - k) μ.conjugate ∈ Eplus ℚ n := by
  rw [← lem_symmetry ℚ μ n k hk hkn, ConjugateAux.omegaAut_mem_Eplus_iff]

open FKAlg in
/-- Corollary 5.10(a). -/
theorem cor_conjugate_a (a b k n : ℕ) (hba : b ≤ a) (hb : 4 ≤ b) (hk : a + b ≤ k + 3)
    (hn : k + 3 ≤ n) : schurTheta ℚ n k (twoCol a b hba) ∉ Eplus ℚ n := by
  -- `(2^b, 1^(a-b))' = (a, b)`; Theorem 1.3 with `n - k` in place of `k`
  rw [cor_conjugate _ n k (by omega) (by omega), ConjugateAux.twoCol_conjugate]
  exact thm_family a b (n - k) n hba hb (by omega) (by omega)

open FKAlg in
/-- Corollary 5.10(b). -/
theorem cor_conjugate_b (a k n : ℕ) (ha : 4 ≤ a) (hk : 1 ≤ k) (hn : k + 3 ≤ n) :
    schurTheta ℚ n k (twoCol a 4 ha) ∈ Eplus ℚ n ↔ k ≤ a := by
  -- `(2^4, 1^(a-4))' = (a, 4)`; Corollary 1.4 with `n - k` in place of `k`
  rw [cor_conjugate _ n k hk (by omega), ConjugateAux.twoCol_conjugate,
    cor_sharp a (n - k) n ha (by omega) (by omega)]
  omega

/-- `𝔖_{14567238} = s_{(2,2,2,2)}(x_1, …, x_5)` (example after Corollary 1.4). -/
theorem schubertPoly_wConj :
    schubertPoly ℚ wConj =
      rename (Fin.castLE (by decide : 5 ≤ 8)) (TauCeti.schurPoly (Fin 5) ℚ (twoCol 4 4 le_rfl)) := by
  -- `𝔖_{14567238} = e_4^2 - e_3 e_5` and the two-column dual Jacobi–Trudi identity
  rw [schubertPoly_wConj_eq_esymm, schurPoly_twoCol (Fin 5) ℚ 4 4 le_rfl (by decide)]
  congr 1
  ring

/-- `𝔖_{14567238}(θ) = s_{(2,2,2,2)}(θ_1, …, θ_5)` in `E_8`. -/
theorem ConjugateAux.schubertTheta_wConj :
    schubertTheta ℚ wConj = FKAlg.schurTheta ℚ 8 5 (twoCol 4 4 le_rfl) := by
  unfold schubertTheta FKAlg.thetaEval FKAlg.schurTheta
  rw [schubertPoly_wConj, FKAlg.evalTheta_rename]
  rfl

/-- The example after Corollary 1.4: `𝔖_{14567238}(θ) ∉ E_8⁺`. -/
theorem wConj_not_mem : schubertTheta ℚ wConj ∉ Eplus ℚ 8 := by
  -- Corollary 5.10(a) with `a = b = 4`, `k = 5`, `n = 8`
  rw [ConjugateAux.schubertTheta_wConj]
  exact cor_conjugate_a 4 4 5 8 le_rfl le_rfl (by decide) (by decide)

end FKNonneg
