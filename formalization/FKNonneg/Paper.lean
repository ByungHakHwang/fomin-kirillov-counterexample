import FKNonneg.Basic.Gen
import FKNonneg.Basic.HSet
import FKNonneg.Basic.Data
import FKNonneg.Basic.Chains
import FKNonneg.Basic.Cycles
import FKNonneg.Algebra.Defs
import FKNonneg.Algebra.Presentation
import FKNonneg.Algebra.Dunkl
import FKNonneg.Algebra.Cone
import FKNonneg.Algebra.Descent
import FKNonneg.Algebra.Grading
import FKNonneg.Algebra.Relabel
import FKNonneg.Symm.Schur
import FKNonneg.Symm.Complete
import FKNonneg.Schubert.Basic
import FKNonneg.Schubert.Code
import FKNonneg.Schubert.Instances
import FKNonneg.Schubert.Theta
import FKNonneg.Schubert.Grassmannian
import FKNonneg.Pieri.Commute
import FKNonneg.Pieri.Blocks
import FKNonneg.Pieri.Complete
import FKNonneg.Pieri.Elementary
import FKNonneg.Rep.Action
import FKNonneg.Rep.MoveWord
import FKNonneg.Rep.Move
import FKNonneg.Rep.MoveCycles
import FKNonneg.Rep.Coupling
import FKNonneg.Degree8.Transpositions
import FKNonneg.Degree8.Factorization
import FKNonneg.Degree8.Forms
import FKNonneg.Degree8.Inequality
import FKNonneg.Main.Admissible
import FKNonneg.Main.Coefficients
import FKNonneg.Main.Theorem
import FKNonneg.Family.DeltaWord
import FKNonneg.Family.Deletion
import FKNonneg.Family.DeltaChain
import FKNonneg.Family.Follow
import FKNonneg.Family.Slots
import FKNonneg.Family.Survive
import FKNonneg.Family.Count
import FKNonneg.Family.Pairs
import FKNonneg.Family.Evaluation
import FKNonneg.Family.Theorem
import FKNonneg.Family.Symmetry
import FKNonneg.Family.Conjugate
import FKNonneg.Family.Counterexamples
import FKNonneg.Appendix.Three
import FKNonneg.Appendix.Grassmannian

/-!
# The results of the paper

This file states the results of Sections 1–5 and Appendix A of *A counterexample to the
Fomin–Kirillov nonnegativity conjecture*, in the order of the paper, and proves each of them from
the library.
Each numbered result is stated by a theorem named after its LaTeX label (`thm_main` is
Theorem 1.2, `lem_move` is Lemma 2.4, and so on). The definitions, examples and tables of the paper that the
proofs use are stated here as well. `FKNonneg/Audit.lean` checks that every theorem of this file
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Conventions:

* Indices are 0-based: the paper's index `p ∈ [n]` is `p - 1 : Fin n`. Thus the low indices
  `1, 2, 3` of §4 and §5 are `0, 1, 2`, and the high indices `4, …, 8` are `3, …, 7`. `word1`
  reads a word from 1-based pairs `(i, j)`, and `oneLine` prints a permutation in 1-based one-line
  notation, so data and tables are written as in the paper.
* A monomial `[i₁j₁] ⋯ [i_dj_d]` with `i_s < j_s` is a word `w : List (Gen n)`, and
  `FKAlg.mono K w` is its image in `E_n = FKAlg K n`.
* The paper works over `ℚ`. Statements that hold over other scalars are stated over a commutative
  ring `R`, a field `K` of characteristic zero, or a linearly ordered field `K`. Conjecture 1.1 is
  stated over `ℤ`, as Fomin and Kirillov state it.
* Where the paper writes `λ` for a partition, Lean writes `μ` (`λ` is a keyword).
* Sections 6 and 7 of the paper are not formalized.
-/

open MvPolynomial

namespace FKNonneg.Paper

open FKNonneg FKNonneg.FKAlg

/-! ## §1 Introduction -/

/-! ### The algebra `E_n` and its relations (1.1) -/

section
variable (R : Type*) [CommRing R] {n : ℕ}

/-- (1.1): `[ji] = -[ij]`. -/
theorem br_antisymm (i j : Fin n) : br R j i = -br R i j :=
  FKNonneg.FKAlg.br_antisymm R i j

/-- `[ii] = 0` (a convention of `br`; the paper uses `[ij]` only for distinct `i, j`). -/
theorem br_self (i : Fin n) : br R i i = 0 :=
  FKNonneg.FKAlg.br_self R i

/-- (1.1): `[ij]² = 0`. -/
theorem br_sq (i j : Fin n) : br R i j * br R i j = 0 :=
  FKNonneg.FKAlg.br_sq R i j

/-- (1.1): `[ij][kl] = [kl][ij]` for distinct `i, j, k, l`. -/
theorem br_comm (i j k l : Fin n) (h : [i, j, k, l].Nodup) :
    br R i j * br R k l = br R k l * br R i j :=
  FKNonneg.FKAlg.br_comm R i j k l h

/-- (1.1): `[ij][jk] + [jk][ki] + [ki][ij] = 0` for distinct `i, j, k`. -/
theorem br_tri (i j k : Fin n) (h : [i, j, k].Nodup) :
    br R i j * br R j k + br R j k * br R k i + br R k i * br R i j = 0 :=
  FKNonneg.FKAlg.br_tri R i j k h

/-- `E_n` is presented by the generators `[ij]` and the relations (1.1). (The library defines
`E_n` by the presentation of §2.1, with generators `[ij]` for `i < j`.) -/
theorem presentation (A : Type*) [Ring A] [Algebra R A] (f : Fin n → Fin n → A)
    (hanti : ∀ i j, i ≠ j → f j i = -f i j)
    (hsq : ∀ i j, i ≠ j → f i j * f i j = 0)
    (hcomm : ∀ i j k l, [i, j, k, l].Nodup → f i j * f k l = f k l * f i j)
    (htri : ∀ i j k, [i, j, k].Nodup → f i j * f j k + f j k * f k i + f k i * f i j = 0) :
    ∃! φ : FKAlg R n →ₐ[R] A, ∀ i j, i ≠ j → φ (br R i j) = f i j :=
  FKNonneg.FKAlg.presentation_universal R f hanti hsq hcomm htri

/-- §1: the Dunkl element `θ_i = Σ_{j ≠ i} [ij]` (the term `j = i` of the sum is `[ii] = 0`). -/
theorem theta_def (i : Fin n) : theta R i = ∑ j, br R i j := rfl

/-- §1 and §2.1, cited from [FK99, Corollary 5.2] and proved here: the Dunkl elements commute. -/
theorem theta_commute (i j : Fin n) : Commute (theta R i) (theta R j) :=
  FKNonneg.FKAlg.theta_commute R i j

end

/-! ### Nonnegative combinations of monomials -/

/-- §1: `E_n⁺` is the set of nonnegative combinations of monomials (the paper takes `K = ℚ`). -/
theorem mem_Eplus_iff (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (x : FKAlg K n) :
    x ∈ Eplus K n ↔ ∃ (s : Finset (List (Gen n))) (c : List (Gen n) → K),
      (∀ w ∈ s, 0 ≤ c w) ∧ x = ∑ w ∈ s, c w • FKAlg.mono K w :=
  FKNonneg.mem_Eplus_iff K x

/-- §1: the nonnegative integer combinations of monomials, the set Fomin and Kirillov call
`E_n⁺`, form the additive submonoid generated by the monomials. -/
theorem EplusNat_def (R : Type*) [CommRing R] (n : ℕ) :
    EplusNat R n = AddSubmonoid.closure (Set.range (FKAlg.mono R (n := n))) := rfl

/-! ### Conjecture 1.1 and Theorem 1.2 -/

/-- **Conjecture 1.1** ([FK99, Conjecture 8.1]) is the proposition `FKConjecture`: for every `n`
and every `w ∈ S_n`, `𝔖_w(θ)` is a nonnegative integer combination of monomials of `E_n`
over `ℤ`. (For `n = 0` this holds trivially.) -/
theorem conj_FK_iff :
    FKConjecture ↔ ∀ (n : ℕ) (w : Equiv.Perm (Fin n)), schubertTheta ℤ w ∈ EplusNat ℤ n :=
  Iff.rfl

/-- **Theorem 1.2.** Let `n = 8` and `w = 16723458`. Then `𝔖_w(θ) = s_{(4,4)}(θ_1, θ_2, θ_3)`
does not belong to `E_8⁺`. In particular, Conjecture 1.1 fails for this `w`: over `ℤ`, `𝔖_w(θ)`
is not a nonnegative integer combination of monomials. -/
theorem thm_main :
    oneLine wMain = [1, 6, 7, 2, 3, 4, 5, 8] ∧
      schubertTheta ℚ wMain = schurTheta ℚ 8 3 (twoRow 4 4) ∧
      schurTheta ℚ 8 3 (twoRow 4 4) ∉ Eplus ℚ 8 ∧
      schubertTheta ℤ wMain ∉ EplusNat ℤ 8 :=
  ⟨FKNonneg.oneLine_wMain, FKNonneg.thm_main.1, FKNonneg.thm_main.2, FKNonneg.thm_main_int⟩

/-- Theorem 1.2, last sentence: Conjecture 1.1 is false. -/
theorem not_conj_FK : ¬ FKConjecture :=
  FKNonneg.not_FKConjecture

/-- §1, after Theorem 1.2: Conjecture 1.1 holds for every Grassmannian permutation in `S_n` with
`n ≤ 7` (Corollary A.5), so `n = 8` is the smallest `n` for which Conjecture 1.1 fails for a
Grassmannian permutation in `S_n`. -/
theorem grassmannian_minimal :
    (∀ n ≤ 7, ∀ (w : Equiv.Perm (Fin n)) (k : ℕ), IsGrassmannian w k →
      schubertTheta ℤ w ∈ EplusNat ℤ n) ∧
      IsGrassmannian wMain 3 ∧ schubertTheta ℤ wMain ∉ EplusNat ℤ 8 :=
  ⟨fun _ hn w k hw => FKNonneg.schubertTheta_mem_EplusNat_of_le_seven ℤ
      (fun _ _ _ _ hba _ hb hk hkn =>
        FKNonneg.schurTheta_twoRow_mem_EplusNat_of_snd_le_three ℤ hba hb hk hkn) hn w k hw,
    FKNonneg.wMain_grassmannian.1, FKNonneg.thm_main_int⟩

/-! ### Theorem 1.3 and Corollary 1.4 -/

/-- §1, paragraph before Theorem 1.3: for `a ≥ b ≥ 1` and `2 ≤ k < n` with `a ≤ n - k`, there is a
Grassmannian permutation `w ∈ S_n` with descent at `k` and shape `(a, b)`, and for every such `w`,
`s_{(a,b)}(θ_1, …, θ_k) = 𝔖_w(θ)`. -/
theorem schurTheta_twoRow_eq_schubertTheta (R : Type*) [CommRing R] (a b k n : ℕ) (hba : b ≤ a)
    (hb : 1 ≤ b) (hk : 2 ≤ k) (hkn : k < n) (ha : a ≤ n - k) :
    (∃ w : Equiv.Perm (Fin n), IsGrassmannian w k ∧ (shape w).parts = (twoRow a b).parts) ∧
      ∀ w : Equiv.Perm (Fin n), IsGrassmannian w k → (shape w).parts = (twoRow a b).parts →
        schubertTheta R w = schurTheta R n k (twoRow a b) :=
  FKNonneg.schurTheta_twoRow_eq_schubertTheta R a b k n hba hb hk hkn ha

/-- **Theorem 1.3.** Let `a ≥ b ≥ 4`, `k ≥ 3` and `n ≥ a + b + k - 3`. Then
`s_{(a,b)}(θ_1, …, θ_k) ∉ E_n⁺`. -/
theorem thm_family (a b k n : ℕ) (hba : b ≤ a) (hb : 4 ≤ b) (hk : 3 ≤ k)
    (hn : a + b + k - 3 ≤ n) : schurTheta ℚ n k (twoRow a b) ∉ Eplus ℚ n :=
  FKNonneg.thm_family a b k n hba hb hk (by omega)

/-- §1, Theorem 1.3 with the paragraph before it: each case of Theorem 1.3 is `𝔖_w(θ)` for a
Grassmannian permutation `w` with descent at `k` and shape `(a, b)`, so it is a counterexample to
Conjecture 1.1. -/
theorem family_counterexample (a b k n : ℕ) (hba : b ≤ a) (hb : 4 ≤ b) (hk : 3 ≤ k)
    (hn : a + b + k - 3 ≤ n) :
    ∃ w : Equiv.Perm (Fin n), IsGrassmannian w k ∧ (shape w).parts = (twoRow a b).parts ∧
      schubertTheta ℚ w = schurTheta ℚ n k (twoRow a b) ∧ schubertTheta ℤ w ∉ EplusNat ℤ n :=
  FKNonneg.family_counterexample a b k n hba hb hk (by omega)

/-- `extendFix h w` is `w ∈ S_m` followed by the fixed points `m + 1, …, n`. -/
theorem extendFix_apply {m n : ℕ} (hmn : m ≤ n) (w : Equiv.Perm (Fin m)) (i : Fin n) :
    extendFix hmn w i = if h : (i : ℕ) < m then Fin.castLE hmn (w ⟨i, h⟩) else i :=
  FKNonneg.extendFix_apply hmn w i

/-- Schubert polynomials are stable under adding fixed points. -/
theorem schubertPoly_extendFix (R : Type*) [CommRing R] {m n : ℕ} (hmn : m ≤ n)
    (w : Equiv.Perm (Fin m)) :
    schubertPoly R (extendFix hmn w) = rename (Fin.castLE hmn) (schubertPoly R w) :=
  FKNonneg.schubertPoly_extendFix R hmn w

/-- §1, after Theorem 1.3: Conjecture 1.1 fails for every `n ≥ 8`, for `16723458` followed by the
fixed points `9, …, n`. -/
theorem counterexample_of_le (n : ℕ) (hn : 8 ≤ n) :
    schubertTheta ℚ (extendFix hn wMain) ∉ Eplus ℚ n ∧
      schubertTheta ℤ (extendFix hn wMain) ∉ EplusNat ℤ n :=
  FKNonneg.wMain_counterexample n hn

/-- **Corollary 1.4.** Let `a ≥ 4` and `3 ≤ k < n`. Then `s_{(a,4)}(θ_1, …, θ_k) ∈ E_n⁺` if and
only if `n ≤ a + k`. -/
theorem cor_sharp (a k n : ℕ) (ha : 4 ≤ a) (hk : 3 ≤ k) (hkn : k < n) :
    schurTheta ℚ n k (twoRow a 4) ∈ Eplus ℚ n ↔ n ≤ a + k := by
  rw [Nat.add_comm a k]
  exact FKNonneg.cor_sharp a k n ha hk hkn

/-- §1, after Corollary 1.4: `w = 14567238` is Grassmannian with descent at `5` and shape
`(2,2,2,2)`, `𝔖_w = s_{(2,2,2,2)}(x_1, …, x_5)`, and `𝔖_w(θ) ∉ E_8⁺`. -/
theorem example_wConj :
    oneLine wConj = [1, 4, 5, 6, 7, 2, 3, 8] ∧
      (IsGrassmannian wConj 5 ∧ (shape wConj).parts = {2, 2, 2, 2}) ∧
      schubertPoly ℚ wConj =
        rename (Fin.castLE (by decide : 5 ≤ 8)) (TauCeti.schurPoly (Fin 5) ℚ (twoCol 4 4 le_rfl)) ∧
      schubertTheta ℚ wConj ∉ Eplus ℚ 8 :=
  ⟨FKNonneg.oneLine_wConj, FKNonneg.wConj_grassmannian, FKNonneg.schubertPoly_wConj,
    FKNonneg.wConj_not_mem⟩

/-! ## §2 The Fomin–Kirillov algebra -/

/-! ### §2.1 Conventions -/

/-- (2.1): for `i < j < k`, `[ij][jk] = [jk][ik] + [ik][ij]` and
`[jk][ij] = [ik][jk] + [ij][ik]`. -/
theorem eq_triangle {R : Type*} [CommRing R] {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    br R i j * br R j k = br R j k * br R i k + br R i k * br R i j ∧
      br R j k * br R i j = br R i k * br R j k + br R i j * br R i k := by
  have hik := hij.trans hjk
  simp only [br, hij, hjk, hik, dite_true]
  exact ⟨DeltaAux.gen_tri₁ R i j k hij hjk, DeltaAux.gen_tri₂ R i j k hij hjk⟩

/-- §2.1: `π(m) = t_{i₁j₁} ⋯ t_{i_dj_d}` for a word `m = [i₁j₁] ⋯ [i_dj_d]`. -/
theorem wordPerm_def {n : ℕ} (w : List (Gen n)) : wordPerm w = (w.map Gen.perm).prod := rfl

/-- §2.1: `E_n` is graded by degree: the projection to degree `d` maps a monomial to itself if it
has degree `d`, and to `0` otherwise. -/
theorem degProj_mono (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) (w : List (Gen n)) :
    degProj R d (FKAlg.mono R w) = if w.length = d then FKAlg.mono R w else 0 :=
  FKNonneg.degProj_mono R d w

/-- §2.1: a homogeneous element of degree `d` that lies in `E_n⁺` is a nonnegative combination of
monomials of degree `d`. -/
theorem Eplus_homogeneous (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (d : ℕ) (x : FKAlg K n) (hx : x ∈ Eplus K n) (hd : degProj K d x = x) :
    x ∈ PointedCone.hull K (FKAlg.mono K '' {w | w.length = d}) :=
  FKNonneg.Eplus_homogeneous K d x hx hd

/-- §2.1: `E_n⁺` is closed under multiplication. -/
theorem Eplus_mul (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    {x y : FKAlg K n} (hx : x ∈ Eplus K n) (hy : y ∈ Eplus K n) : x * y ∈ Eplus K n :=
  FKNonneg.Eplus_mul K hx hy

/-- §2.1: the Dunkl elements lie in a commutative subalgebra of `E_n`, so `f(θ)` is well defined
(`thetaN R n i` is `θ_{i+1}` for `i < n`). -/
theorem thetaN_mem (R : Type*) [CommRing R] (n i : ℕ) : thetaN R n i ∈ thetaSub R n :=
  FKNonneg.FKAlg.thetaN_mem R i

/-- §2.1, definition of Schubert polynomials: `𝔖_{w₀} = x_1^{n-1} x_2^{n-2} ⋯ x_{n-1}`
(`Fin.revPerm` is `w₀`). -/
theorem schubertPoly_w0 (R : Type*) [CommRing R] (n : ℕ) :
    schubertPoly R (Fin.revPerm : Equiv.Perm (Fin n)) = ∏ i : Fin n, X i ^ (n - 1 - (i : ℕ)) :=
  FKNonneg.schubertPoly_w0 R n

/-- §2.1, definition of Schubert polynomials: `𝔖_{w s_i} = ∂_i 𝔖_w` whenever `w(i) > w(i+1)`,
written without division (`j = i + 1`). -/
theorem schubertPoly_step (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (i j : Fin n) (hij : (j : ℕ) = i + 1) (hw : w j < w i) :
    (X i - X j) * schubertPoly R (w * Equiv.swap i j) =
      schubertPoly R w - rename (Equiv.swap i j) (schubertPoly R w) :=
  FKNonneg.schubertPoly_step R w i j hij hw

/-- §2.1: the two properties above determine the Schubert polynomials. -/
theorem schubertPoly_unique (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}
    (S : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R)
    (h0 : S Fin.revPerm = ∏ i : Fin n, X i ^ (n - 1 - (i : ℕ)))
    (hstep : ∀ (w : Equiv.Perm (Fin n)) (i j : Fin n), (j : ℕ) = i + 1 → w j < w i →
      (X i - X j) * S (w * Equiv.swap i j) = S w - rename (Equiv.swap i j) (S w)) :
    S = schubertPoly R :=
  FKNonneg.schubertPoly_unique R S h0 hstep

/-- Schubert polynomials have integer coefficients: `schubertPoly` commutes with every change of
scalars. -/
theorem schubertPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (w : Equiv.Perm (Fin n)) : MvPolynomial.map f (schubertPoly R w) = schubertPoly S w :=
  FKNonneg.schubertPoly_map f w

/-- §2.1, cited from [Mac91, (4.8)] and proved here: `𝔖_w = s_{λ(w)}(x_1, …, x_k)` for a
Grassmannian permutation `w` with descent at `k`. -/
theorem schubertPoly_grassmannian (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k ≤ n) (hw : IsGrassmannian w k) :
    schubertPoly R w = rename (Fin.castLE hk) (TauCeti.schurPoly (Fin k) R (shape w)) :=
  FKNonneg.schubertPoly_grassmannian R w k hk hw

/-- (2.2), the Jacobi–Trudi identity: `s_{(a,b)} = h_a h_b - h_{a+1} h_{b-1}` in any number of
variables, for `a ≥ b ≥ 1`. -/
theorem eq_JT (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]
    (a b : ℕ) (hba : b ≤ a) (hb : 1 ≤ b) :
    TauCeti.schurPoly σ R (twoRow a b) =
      hsymm σ R a * hsymm σ R b - hsymm σ R (a + 1) * hsymm σ R (b - 1) :=
  FKNonneg.schurPoly_twoRow σ R a b hba hb

/-! ### §2.2 The Pieri formula -/

open scoped Classical in
/-- **Theorem 2.1** ([Pos99, Theorem 3.1], classical case, proved here). Let `I ⊆ [n]`,
`J = [n] ∖ I` and `r ≥ 0`. Then `e_r(θ_I)` is the sum of `[i₁j₁] ⋯ [i_rj_r]` over all sequences of
distinct `i₁, …, i_r ∈ I` and all sequences `j₁ ≤ ⋯ ≤ j_r` in `J`. -/
theorem thm_pieri (K : Type*) [Field K] [CharZero K] (n : ℕ) (I : Finset (Fin n)) (r : ℕ) :
    eThetaSet K n I r =
      ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        if Function.Injective a ∧ (∀ t, a t ∈ I) ∧ Monotone b ∧ (∀ t, b t ∉ I) then
          (List.ofFn fun t => br K (a t) (b t)).prod
        else 0 :=
  FKNonneg.pieri K n I r

/-- §2.2: `𝓗_{k,n}(r)` is the set of words of length `r` whose letters `[ic]` have a low index `i`
(`i < k`, 0-based) and a high index `c` (`c ≥ k`), with the low indices weakly increasing and the
high indices distinct. -/
theorem mem_HSet {n k r : ℕ} (w : List (Gen n)) :
    w ∈ HSet n k r ↔ w.length = r ∧ IsHWord k w :=
  FKNonneg.mem_HSet w

/-- **Corollary 2.2.** For `1 ≤ k < n` and `r ≥ 0`, `h_r(θ_1, …, θ_k) = Σ_{m ∈ 𝓗_{k,n}(r)} m`. In
particular, `h_r(θ_1, …, θ_k) ∈ E_n⁺`, and `h_r(θ_1, …, θ_k) = 0` for `r > n - k`. -/
theorem cor_pieri (n k r : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    hTheta ℚ n k r = ∑ w ∈ HSet n k r, mono ℚ w ∧ hTheta ℚ n k r ∈ Eplus ℚ n ∧
      (n - k < r → hTheta ℚ n k r = 0) :=
  ⟨FKNonneg.pieri_complete ℚ n k r hk hkn, FKNonneg.hTheta_mem_Eplus ℚ n k r hk hkn,
    FKNonneg.hTheta_eq_zero ℚ n k r hk hkn⟩

/-- Proof of Corollary 2.2, display: `e_r(θ_J) = (-1)^r h_r(θ_I)` for `J = [n] ∖ I`. -/
theorem cor_pieri_complement (K : Type*) [Field K] [CharZero K] (n : ℕ) (I : Finset (Fin n))
    (r : ℕ) :
    eThetaSet K n Iᶜ r =
      (-1) ^ r * evalTheta K n (fun i : ↥I => ((i : Fin n) : ℕ)) (hsymm (↥I) K r) :=
  FKNonneg.eThetaSet_compl K n I r

/-- Theorem 2.1 gives `e_r(θ_1, …, θ_k) ∈ E_n⁺` (used in Remark 5.8). -/
theorem eThetaSet_mem_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n k r : ℕ) (hkn : k ≤ n) :
    eThetaSet K n (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) r ∈ Eplus K n :=
  FKNonneg.eThetaSet_mem_Eplus K n k r hkn

/-! ### §2.3 An action on permutations -/

section
variable {R : Type*} [CommRing R] {n : ℕ}

/-- (2.3): for `i < j`, `u · [ij] = u t_{ij}` if `u(i) < u(j)`, and `0` otherwise. Here `act x X`
is `x · X` for `x ∈ R[S_n]` (`V R n`), and `Finsupp.single u 1` is the basis element `u`. -/
theorem eq_action (u : Equiv.Perm (Fin n)) (a : Gen n) :
    act (Finsupp.single u 1) (FKAlg.gen R a) =
      if u a.1.1 < u a.1.2 then Finsupp.single (u * a.perm) 1 else 0 :=
  FKNonneg.act_gen u a

/-- **Lemma 2.3.** The operators (2.3) satisfy the defining relations of `E_n` (this is what makes
`act` well defined), so `R[S_n]` is a right `E_n`-module. For every monomial `m` and every
`u ∈ S_n`, `u · m` is `u π(m)` or `0`. -/
theorem lem_module :
    (∀ (x : V R n) (X Y : FKAlg R n), act x (X * Y) = act (act x X) Y) ∧
      (∀ x : V R n, act x (1 : FKAlg R n) = x) ∧
      (∀ (u : Equiv.Perm (Fin n)) (w : List (Gen n)),
        act (Finsupp.single u 1) (FKAlg.mono R w) = 0 ∨
          act (Finsupp.single u 1) (FKAlg.mono R w) = Finsupp.single (u * wordPerm w) 1) :=
  ⟨fun x X Y => FKNonneg.act_mul x X Y, fun x => FKNonneg.act_one x,
    fun u w => FKNonneg.act_mono u w⟩

/-- Lemma 2.3, at the level of words: `u · m` is computed letter by letter by `actWord`, which
returns `none` when a letter kills the permutation. -/
theorem act_mono_eq (u : Equiv.Perm (Fin n)) (w : List (Gen n)) :
    act (Finsupp.single u 1) (FKAlg.mono R w) =
      (actWord u w).elim 0 (fun v => Finsupp.single v 1) :=
  FKNonneg.act_mono_eq u w

/-- §2.3: `coeffForm R u y` is the linear form `z ↦ ⟨u · z, y⟩`, the coefficient of `y` in
`u · z`. -/
theorem coeffForm_apply (u y : Equiv.Perm (Fin n)) (X : FKAlg R n) :
    coeffForm R u y X = act (Finsupp.single u 1) X y :=
  FKNonneg.coeffForm_apply u y X

end

open scoped Classical in
/-- **Lemma 2.4.** Let `1 ≤ k < n`, `r ≥ 0` and `u, v ∈ S_n`. Then `⟨u · h_r(θ_1, …, θ_k), v⟩` is
`1` if conditions (i) and (ii) hold (`MoveCond k r u v`), and `0` otherwise. In that case,
exactly one `m ∈ 𝓗_{k,n}(r)` satisfies `u · m = v`, namely `cycleWord k u v`: the product over the
low indices `i`, in increasing order, of `[ic₁] ⋯ [ic_f]`, where `(i c₁ … c_f)` is the cycle of
`v⁻¹u` containing `i`. -/
theorem lem_move (K : Type*) [Field K] [CharZero K] {n : ℕ} (k r : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (u v : Equiv.Perm (Fin n)) :
    act (Finsupp.single u 1) (hTheta K n k r) v = (if MoveCond k r u v then 1 else 0) ∧
      (MoveCond k r u v →
        (HSet n k r).filter
            (fun w => act (Finsupp.single u 1) (mono K w) = Finsupp.single v 1) =
          {cycleWord k u v}) :=
  ⟨FKNonneg.lem_move K k r hk hkn u v, FKNonneg.lem_move_unique K k r hk hkn u v⟩

/-- Conditions (i) and (ii) of Lemma 2.4, with low indices `i < k` and high indices `c ≥ k`. -/
theorem moveCond_iff {n : ℕ} (k r : ℕ) (u v : Equiv.Perm (Fin n)) :
    MoveCond k r u v ↔
      ((∀ c : Fin n, k ≤ (c : ℕ) → v c ≤ u c) ∧
        (Finset.univ.filter fun c : Fin n => k ≤ (c : ℕ) ∧ v c < u c).card = r) ∧
      (∀ a : Fin n, (v⁻¹ * u) a ≠ a → ∃! i : Fin n, (i : ℕ) < k ∧ (v⁻¹ * u).SameCycle a i) :=
  Iff.rfl

/-- Example after Lemma 2.4: for `k = 3`, `u = 15276834` (this is `u_0` of Table 1) and
`v = 15763824`, we have `v⁻¹u = (3 7 5 4)`, conditions (i) and (ii) hold for `r = 3`,
`⟨u · h_3(θ_1, θ_2, θ_3), v⟩ = 1`, and the monomial is `[37][35][34]`. -/
theorem lem_move_example :
    ∃ v : Equiv.Perm (Fin 8), oneLine (Deg8.u 0) = [1, 5, 2, 7, 6, 8, 3, 4] ∧
      oneLine v = [1, 5, 7, 6, 3, 8, 2, 4] ∧ Deg8.IsCycleList (v⁻¹ * Deg8.u 0) [[3, 7, 5, 4]] ∧
      MoveCond 3 3 (Deg8.u 0) v ∧ act (Finsupp.single (Deg8.u 0) 1) (hTheta ℚ 8 3 3) v = 1 ∧
      cycleWord 3 (Deg8.u 0) v = word1 [(3,7),(3,5),(3,4)] := by
  refine ⟨⟨![0, 4, 6, 5, 2, 7, 1, 3], ![0, 6, 4, 7, 1, 3, 2, 5], by decide, by decide⟩,
    by decide, by decide, by decide, by decide, ?_, by decide⟩
  rw [(FKNonneg.lem_move ℚ 3 3 (by norm_num) (by norm_num) _ _), ite_eq_left (by decide)]

/-- Paragraph after Lemma 2.4: if (i) holds, every cycle of `v⁻¹u` of length at least two contains
a low index. -/
theorem lem_move_cycle_low {n : ℕ} {k : ℕ} {u v : Equiv.Perm (Fin n)}
    (hA : ∀ c : Fin n, k ≤ (c : ℕ) → v c ≤ u c) {a : Fin n} (ha : (v⁻¹ * u) a ≠ a) :
    ∃ i : Fin n, (i : ℕ) < k ∧ (v⁻¹ * u).SameCycle a i :=
  MoveCycAux.exists_low_of_cond_i hA ha

/-- Paragraph after Lemma 2.4: if (i) and (ii) hold and `(i c₁ … c_f)` is the cycle of `v⁻¹u`
containing a low index `i`, then `c₁, …, c_f` are high, `u(i) < u(c₁) < ⋯ < u(c_f)`, and
`u(c_f) = v(i)` (`v(i) = u(i)` if `f = 0`). Here `(v⁻¹u).toList i` is `[i, c₁, …, c_f]` (empty
if `f = 0`), and `IncV u (u i) [c₁, …, c_f]` means `u(i) < u(c₁) < ⋯ < u(c_f)`. -/
theorem lem_move_cycle {n : ℕ} {k r : ℕ} {u v : Equiv.Perm (Fin n)} (h : MoveCond k r u v)
    {i : Fin n} (hi : (i : ℕ) < k) :
    (∀ c ∈ ((v⁻¹ * u).toList i).tail, k ≤ (c : ℕ)) ∧
      MoveWordAux.IncV u (u i) ((v⁻¹ * u).toList i).tail ∧
      (((v⁻¹ * u).toList i).tail.map u).getLastD (u i) = v i :=
  MoveCycAux.cycle_of_low h hi

/-! ## §3 An inequality for monomials of degree eight -/

/-- §3: `g = 65423817`. -/
theorem g_oneLine : oneLine Deg8.g = [6, 5, 4, 2, 3, 8, 1, 7] :=
  FKNonneg.Deg8.oneLine_g

/-- Table 1, columns `u_i` and `u_i g`. -/
theorem table1 :
    (List.ofFn fun i => (oneLine (Deg8.u i), oneLine (Deg8.u i * Deg8.g))) =
      [([1,5,2,7,6,8,3,4], [8,6,7,5,2,4,1,3]), ([1,5,2,8,6,7,3,4], [7,6,8,5,2,4,1,3]),
       ([2,5,1,7,6,8,3,4], [8,6,7,5,1,4,2,3]), ([1,5,2,6,7,8,3,4], [8,7,6,5,2,4,1,3]),
       ([1,2,3,7,4,8,5,6], [8,4,7,2,3,6,1,5])] :=
  FKNonneg.Deg8.table1

/-- Table 1, last column: `σ_i = u_i u_0⁻¹`, with `σ_1 = t_{78}`, `σ_2 = t_{12}`, `σ_3 = t_{67}`
(0-based `swap 6 7`, `swap 0 1`, `swap 5 6`) and `σ_4 = 13562478`. -/
theorem table1_sigma :
    (∀ i, Deg8.sigma i = Deg8.u i * (Deg8.u 0)⁻¹) ∧
      Deg8.sigma 1 = Equiv.swap 6 7 ∧ Deg8.sigma 2 = Equiv.swap 0 1 ∧
      Deg8.sigma 3 = Equiv.swap 5 6 ∧ oneLine (Deg8.sigma 4) = [1, 3, 5, 6, 2, 4, 7, 8] :=
  ⟨fun _ => rfl, FKNonneg.Deg8.sigma_eq⟩

/-- §3: `φ_i(z) = ⟨u_i · z, u_i g⟩`, and `φ_i(m)` is `1` if `u_i · m = u_i g` and `0` otherwise, for
every monomial `m`. -/
theorem phi_def (R : Type*) [CommRing R] (i : Fin 5) :
    Deg8.phi R i = coeffForm R (Deg8.u i) (Deg8.u i * Deg8.g) ∧
      ∀ w : List (Gen 8), Deg8.phi R i (FKAlg.mono R w) =
        if actWord (Deg8.u i) w = some (Deg8.u i * Deg8.g) then 1 else 0 :=
  ⟨rfl, FKNonneg.Deg8.phi_mono R i⟩

/-- **Lemma 3.1.** Let `m = [i₁j₁] ⋯ [i_dj_d]` and `u ∈ S_n` with `u · m ≠ 0`, and let `α_s < β_s`
be the values exchanged by the `s`th letter (`valsAlong u w` lists the pairs `(α_s, β_s)`). Then
`u · m = t_{α_dβ_d} ⋯ t_{α_1β_1} u`, and for `σ ∈ S_n`, `(σu) · m` is `σ(u · m)` if
`σ(α_s) < σ(β_s)` for all `s`, and `0` otherwise. -/
theorem lem_coupling (R : Type*) [CommRing R] {n : ℕ} (u : Equiv.Perm (Fin n))
    (w : List (Gen n)) (h : act (Finsupp.single u 1) (FKAlg.mono R w) ≠ 0) :
    (∀ p ∈ valsAlong u w, p.1 < p.2) ∧
    u * wordPerm w = ((valsAlong u w).reverse.map fun p => Equiv.swap p.1 p.2).prod * u ∧
    ∀ σ : Equiv.Perm (Fin n), act (Finsupp.single (σ * u) 1) (FKAlg.mono R w) =
      if ∀ p ∈ valsAlong u w, σ p.1 < σ p.2 then Finsupp.single (σ * (u * wordPerm w)) 1
      else 0 :=
  FKNonneg.lem_coupling R u w h

/-- Lemma 3.1, step by step (0-based `s`, so `w[s]` is the `(s+1)`st letter): after the first `s`
letters, `u` has become a permutation `v`; the next letter exchanges the values
`v(i_{s+1}) < v(j_{s+1})`, which form the `s`th entry of `valsAlong u w`; and the next permutation
is `t_{α β} v` for these values. -/
theorem lem_coupling_step (R : Type*) [CommRing R] {n : ℕ} (u : Equiv.Perm (Fin n))
    (w : List (Gen n)) (h : act (Finsupp.single u 1) (FKAlg.mono R w) ≠ 0) (s : ℕ)
    (hs : s < w.length) :
    ∃ v : Equiv.Perm (Fin n),
      act (Finsupp.single u 1) (FKAlg.mono R (w.take s)) = Finsupp.single v 1 ∧
      (valsAlong u w)[s]? = some (v w[s].1.1, v w[s].1.2) ∧ v w[s].1.1 < v w[s].1.2 ∧
      act (Finsupp.single u 1) (FKAlg.mono R (w.take (s + 1))) =
        Finsupp.single (Equiv.swap (v w[s].1.1) (v w[s].1.2) * v) 1 :=
  FKNonneg.lem_coupling_step R u w h s hs

/-- **Lemma 3.2 (a).** Choosing some factors `S` (a sublist) of a product `L` of transpositions,
`L.prod = S.prod * Q.prod` for a product `Q` of `|L| - |S|` transpositions, and the factors of `S`
and `Q` generate the same subgroup as those of `L`. -/
theorem lem_transpositions_a {α : Type*} [DecidableEq α] (L S : List (Equiv.Perm α))
    (hL : ∀ τ ∈ L, τ.IsSwap) (hS : S.Sublist L) :
    ∃ Q : List (Equiv.Perm α), (∀ τ ∈ Q, τ.IsSwap) ∧ Q.length = L.length - S.length ∧
      L.prod = S.prod * Q.prod ∧
      Subgroup.closure {τ | τ ∈ L} = Subgroup.closure {τ | τ ∈ S ∨ τ ∈ Q} :=
  FKNonneg.lem_transpositions_a L S hL hS

/-- **Lemma 3.2 (b).** For a product of `d` transpositions, `d ≥ n - cyc(τ_d ⋯ τ_1)` (the number of
cycles is the number of parts of the cycle type), and if equality holds, each factor exchanges two
numbers in one cycle of the product. -/
theorem lem_transpositions_b {α : Type*} [Fintype α] [DecidableEq α] (L : List (Equiv.Perm α))
    (hL : ∀ τ ∈ L, τ.IsSwap) :
    Fintype.card α ≤ L.length + L.prod.partition.parts.card ∧
    (L.length + L.prod.partition.parts.card = Fintype.card α →
      ∀ a b : α, a ≠ b → Equiv.swap a b ∈ L → L.prod.SameCycle a b) :=
  FKNonneg.lem_transpositions_b L hL

/-- §3: `γ = (1 8 4 3)(2 7 5 6)` (0-based cycles). -/
theorem gamma_def : Deg8.gamma = c[0, 7, 3, 2] * c[1, 6, 4, 5] := rfl

open Equiv in
/-- **Lemma 3.3.** If `τ_8 ⋯ τ_1 = γ` for transpositions `τ_1, …, τ_8` among which `t_{12}`,
`t_{67}` and `t_{78}` occur, then none of `t_{25}, t_{35}, t_{45}, t_{36}, t_{46}` occurs (0-based
below). -/
theorem lem_factorization :
    ¬ ∃ L : List (Perm (Fin 8)), L.length = 8 ∧ (∀ τ ∈ L, τ.IsSwap) ∧ L.prod = Deg8.gamma ∧
      swap 0 1 ∈ L ∧ swap 5 6 ∈ L ∧ swap 6 7 ∈ L ∧
      (swap 1 4 ∈ L ∨ swap 2 4 ∈ L ∨ swap 2 5 ∈ L ∨ swap 3 4 ∈ L ∨ swap 3 5 ∈ L) :=
  FKNonneg.lem_factorization

/-- Proof of Lemma 3.3, displays: `t_{78} t_{12} γ = (1 7 5 6)(2 8 4 3)` and
`t_{67} t_{25} γ = (1 8 4 3)(2 6 5 7)` (0-based cycles). -/
theorem lem_factorization_displays :
    Equiv.swap (6 : Fin 8) 7 * Equiv.swap 0 1 * Deg8.gamma = c[0, 6, 4, 5] * c[1, 7, 3, 2] ∧
      Equiv.swap (5 : Fin 8) 6 * Equiv.swap 1 4 * Deg8.gamma = c[0, 7, 3, 2] * c[1, 5, 4, 6] := by
  decide

/-- Proof of Proposition 3.4: `u_0 g u_0⁻¹ = γ`. -/
theorem prop_inequality_gamma : Deg8.u 0 * Deg8.g * (Deg8.u 0)⁻¹ = Deg8.gamma :=
  FKNonneg.Deg8.gamma_eq

/-- Proof of Proposition 3.4: the pairs `α < β` with `σ_i(α) > σ_i(β)` are `{7,8}`, `{1,2}` and
`{6,7}` for `i = 1, 2, 3`, and `{2,5}, {3,5}, {4,5}, {3,6}, {4,6}` for `i = 4` (0-based). -/
theorem prop_inequality_reversed :
    (List.finRange 5).map (fun i => (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
        p.1 < p.2 ∧ Deg8.sigma i p.2 < Deg8.sigma i p.1)) =
      [∅, {(6, 7)}, {(0, 1)}, {(5, 6)}, {(1, 4), (2, 4), (3, 4), (2, 5), (3, 5)}] :=
  FKNonneg.Deg8.sigma_reversed

/-- **Proposition 3.4.** For every monomial `m` of degree eight in `E_8`,
`φ_0(m) ≤ φ_1(m) + φ_2(m) + φ_3(m) + φ_4(m)`. -/
theorem prop_inequality (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : List (Gen 8)) (hw : w.length = 8) :
    Deg8.phi K 0 (FKAlg.mono K w) ≤
      Deg8.phi K 1 (FKAlg.mono K w) + Deg8.phi K 2 (FKAlg.mono K w) +
        Deg8.phi K 3 (FKAlg.mono K w) + Deg8.phi K 4 (FKAlg.mono K w) :=
  FKNonneg.prop_inequality K w hw

/-- §3: `ψ = φ_1 + φ_2 + φ_3 + φ_4 - φ_0`. -/
theorem psi_def (R : Type*) [CommRing R] :
    Deg8.psi R = Deg8.phi R 1 + Deg8.phi R 2 + Deg8.phi R 3 + Deg8.phi R 4 - Deg8.phi R 0 := rfl

/-- §3, after Proposition 3.4: `ψ(m) ≥ 0` for every monomial `m` of degree eight. -/
theorem psi_nonneg (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : List (Gen 8)) (hw : w.length = 8) : 0 ≤ Deg8.psi K (FKAlg.mono K w) :=
  FKNonneg.Deg8.psi_mono_nonneg K w hw

/-! ## §4 Proof of Theorem 1.2 -/

/-- §4, first display: `w = 16723458` is Grassmannian with descent at `3` and shape `(4,4)`,
`𝔖_w = s_{(4,4)}(x_1, x_2, x_3) = h_4(x_1, x_2, x_3)² - h_3(x_1, x_2, x_3) h_5(x_1, x_2, x_3)`, and
in `E_8`, `s_{(4,4)}(θ_{[3]}) = h_4(θ_{[3]})² - h_3(θ_{[3]}) h_5(θ_{[3]})`. -/
theorem schubert_wMain :
    (IsGrassmannian wMain 3 ∧ (shape wMain).parts = {4, 4}) ∧
      schubertPoly ℚ wMain =
        rename (Fin.castLE (by decide : 3 ≤ 8)) (TauCeti.schurPoly (Fin 3) ℚ (twoRow 4 4)) ∧
      schubertPoly ℚ wMain = rename (Fin.castLE (by decide : 3 ≤ 8))
        (hsymm (Fin 3) ℚ 4 ^ 2 - hsymm (Fin 3) ℚ 3 * hsymm (Fin 3) ℚ 5) ∧
      schurTheta ℚ 8 3 (twoRow 4 4) =
        hTheta ℚ 8 3 4 * hTheta ℚ 8 3 4 - hTheta ℚ 8 3 3 * hTheta ℚ 8 3 5 :=
  ⟨⟨FKNonneg.wMain_grassmannian.1, FKNonneg.wMain_grassmannian.2.2⟩, FKNonneg.schubertPoly_wMain,
    FKNonneg.schubertPoly_wMain_eq_hsymm ℚ, MainAux.schurTheta_44 ℚ⟩

/-- §4: `v` is admissible for `(i, r)` if `u(j) ≤ v(j) ≤ y(j)` for every low index `j`,
`y(c) ≤ v(c) ≤ u(c)` for every high index `c`, and `v` differs from `u` at exactly `r` high
indices and from `y` at exactly `8 - r` high indices, where `u = u_i` and `y = u_i g`. -/
theorem admissible_iff (i : Fin 5) (r : ℕ) (v : Equiv.Perm (Fin 8)) :
    Deg8.Admissible i r v ↔
      (∀ j : Fin 8, (j : ℕ) < 3 → Deg8.u i j ≤ v j ∧ v j ≤ (Deg8.u i * Deg8.g) j) ∧
      (∀ c : Fin 8, 3 ≤ (c : ℕ) → (Deg8.u i * Deg8.g) c ≤ v c ∧ v c ≤ Deg8.u i c) ∧
      (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ v c ≠ Deg8.u i c).card = r ∧
      (Finset.univ.filter fun c : Fin 8 => 3 ≤ (c : ℕ) ∧ v c ≠ (Deg8.u i * Deg8.g) c).card =
        8 - r :=
  Iff.rfl

/-- §4: `y(c) < u(c)` for every high index `c`, where `u = u_i` and `y = u_i g`. -/
theorem high_lt : ∀ (i : Fin 5) (c : Fin 8), 3 ≤ (c : ℕ) → (Deg8.u i * Deg8.g) c < Deg8.u i c :=
  FKNonneg.Deg8.column_lt

/-- Table 2: the endpoints of the intervals, 1-based, for the positions `1, …, 8`. -/
theorem table2 :
    (List.ofFn fun i => List.ofFn (Deg8.interval i)) =
      [[(1,8), (5,6), (2,7), (5,7), (2,6), (4,8), (1,3), (3,4)],
       [(1,7), (5,6), (2,8), (5,8), (2,6), (4,7), (1,3), (3,4)],
       [(2,8), (5,6), (1,7), (5,7), (1,6), (4,8), (2,3), (3,4)],
       [(1,8), (5,7), (2,6), (5,6), (2,7), (4,8), (1,3), (3,4)],
       [(1,8), (2,4), (3,7), (2,7), (3,4), (6,8), (1,5), (5,6)]] :=
  FKNonneg.Deg8.table2

/-- Table 3, columns `i`, `r` and `v` (one-line notation of `v`). -/
theorem table3_def :
    Deg8.table3 =
      [(0, 3, [1,5,7,6,3,8,2,4]), (0, 4, [1,5,7,6,4,8,2,3]), (0, 4, [8,5,2,6,3,7,1,4]),
       (0, 5, [8,5,2,6,4,7,1,3]),
       (1, 3, [1,5,8,6,3,7,2,4]), (1, 3, [1,5,7,8,3,6,2,4]), (1, 3, [1,6,7,8,3,5,2,4]),
       (1, 4, [1,5,8,6,4,7,2,3]), (1, 4, [1,5,7,8,4,6,2,3]), (1, 4, [1,6,7,8,4,5,2,3]),
       (1, 4, [2,6,8,7,3,5,1,4]), (1, 4, [2,5,8,7,3,6,1,4]),
       (1, 5, [1,6,8,7,5,4,2,3]), (1, 5, [2,6,8,7,4,5,1,3]), (1, 5, [2,5,8,7,4,6,1,3]),
       (2, 3, [8,5,1,6,2,7,3,4]), (2, 4, [8,5,1,6,3,7,2,4]), (2, 5, [8,5,1,6,4,7,2,3])] :=
  rfl

/-- **Lemma 4.1.** For `i = 3, 4` and every `r`, there is no admissible `v`. For `i = 0, 1, 2`, the
admissible `v` are exactly the permutations listed in Table 3. -/
theorem lem_admissible (i : Fin 5) (r : ℕ) (v : Equiv.Perm (Fin 8)) :
    Deg8.Admissible i r v ↔ (i, r, oneLine v) ∈ Deg8.table3 :=
  FKNonneg.lem_admissible i r v

/-- Table 3: `table3Perm` lists the permutations `v` of Table 3. -/
theorem table3_perm : Deg8.table3Perm.map oneLine = Deg8.table3.map fun e => e.2.2 :=
  FKNonneg.Deg8.table3Perm_oneLine

/-- Table 3, last two columns: the cycles of length at least two of `v⁻¹u_i` and of `(u_i g)⁻¹v`,
1-based, each written starting from its smallest number. -/
theorem table3_cycles :
    Deg8.table3Cycles =
        [([[3,7,5,4]], [[1,7,5,8,6],[2,4]]),
         ([[3,7,8,5,4]], [[1,7,5,6],[2,4]]),
         ([[1,7,5,4,6]], [[2,4],[3,5,8,6]]),
         ([[1,7,8,5,4,6]], [[2,4],[3,5,6]]),
         ([[3,7,5,4]], [[1,7,5,8,6],[2,4]]),
         ([[3,7,5,6]], [[1,7,5,8,6,2,4,3]]),
         ([[2,6,3,7,5]], [[1,7,5,8,6,4,3]]),
         ([[3,7,8,5,4]], [[1,7,5,6],[2,4]]),
         ([[3,7,8,5,6]], [[1,7,5,6,2,4,3]]),
         ([[2,6,3,7,8,5]], [[1,7,5,6,4,3]]),
         ([[1,7,5,2,6,4,3]], [[1,5,8,6,4]]),
         ([[1,7,5,6,4,3]], [[1,5,8,6,2,4]]),
         ([[2,5],[3,7,8,6,4]], [[1,7,5,4]]),
         ([[1,7,8,5,2,6,4,3]], [[1,5,6,4]]),
         ([[1,7,8,5,6,4,3]], [[1,5,6,2,4]]),
         ([[1,5,4,6]], [[2,4],[3,5,7,8,6]]),
         ([[1,7,5,4,6]], [[2,4],[3,5,8,6]]),
         ([[1,7,8,5,4,6]], [[2,4],[3,5,6]])] ∧
      Deg8.table3Cycles.length = Deg8.table3.length ∧
      ∀ e ∈ (Deg8.table3.zip Deg8.table3Perm).zip Deg8.table3Cycles,
        Deg8.IsCycleList (e.1.2⁻¹ * Deg8.u e.1.1.1) e.2.1 ∧
          Deg8.IsCycleList ((Deg8.u e.1.1.1 * Deg8.g)⁻¹ * e.1.2) e.2.2 :=
  ⟨rfl, FKNonneg.Deg8.table3_cycles⟩

/-- Table 3, caption: conditions (i) and (ii) of Lemma 2.4 hold for the pairs `(u_i, v)` with `r`
and `(v, u_i g)` with `8 - r` exactly in the rows in which no cycle contains two of the indices
`1, 2, 3`. -/
theorem table3_counted :
    ∀ e ∈ (Deg8.table3.zip Deg8.table3Perm).zip Deg8.table3Cycles,
      (MoveCond 3 e.1.1.2.1 (Deg8.u e.1.1.1) e.1.2 ∧
        MoveCond 3 (8 - e.1.1.2.1) e.1.2 (Deg8.u e.1.1.1 * Deg8.g)) ↔
        ∀ c ∈ e.2.1 ++ e.2.2, (c.filter (· ≤ 3)).length ≤ 1 :=
  FKNonneg.Deg8.table3_counted

/-- **Proposition 4.2.** `(φ_0, …, φ_4)(h_4(θ_{[3]})²) = (2,1,1,0,0)` and
`(φ_0, …, φ_4)(h_3(θ_{[3]}) h_5(θ_{[3]})) = (1,1,1,0,0)`. Consequently,
`(φ_0, …, φ_4)(s_{(4,4)}(θ_{[3]})) = (1,0,0,0,0)` and `ψ(s_{(4,4)}(θ_{[3]})) = -1`. -/
theorem prop_coefficients (K : Type*) [Field K] [CharZero K] :
    (fun i => Deg8.phi K i (hTheta K 8 3 4 * hTheta K 8 3 4)) = ![2, 1, 1, 0, 0] ∧
      (fun i => Deg8.phi K i (hTheta K 8 3 3 * hTheta K 8 3 5)) = ![1, 1, 1, 0, 0] ∧
      (fun i => Deg8.phi K i (schurTheta K 8 3 (twoRow 4 4))) = ![1, 0, 0, 0, 0] ∧
      Deg8.psi K (schurTheta K 8 3 (twoRow 4 4)) = -1 := by
  refine ⟨FKNonneg.prop_coefficients_h4h4 K, FKNonneg.prop_coefficients_h3h5 K, ?_,
    MainAux.psi_schurTheta_44 K⟩
  rw [MainAux.schurTheta_44]
  exact FKNonneg.prop_coefficients_s44 K

/-- **Remark 4.3.** `s_{(4,4)}(θ_1, θ_2, θ_3)` is not a nonnegative real combination of
monomials. -/
theorem rmk_real : schurTheta ℝ 8 3 (twoRow 4 4) ∉ Eplus ℝ 8 :=
  FKNonneg.thm_main_real

/-- **Remark 4.4**, first sentence: `g = π([14][15][16][24][27][28][26][35])`. -/
theorem rmk_computations :
    wordPerm (word1 [(1,4),(1,5),(1,6),(2,4),(2,7),(2,8),(2,6),(3,5)] : List (Gen 8)) = Deg8.g :=
  FKNonneg.Deg8.g_eq_wordPerm

/-! ## §5 Partitions with two parts -/

/-! ### §5.1 Restriction to a set of indices -/

/-- **Lemma 5.1.** The map `res_S : E_n → E_{|S|}` is an algebra homomorphism with
`[ij] ↦ [ι(i) ι(j)]` if `i, j ∈ S` and `[ij] ↦ 0` otherwise, where `ι = posIn S` is the increasing
bijection `S → [|S|]`. It maps `E_n⁺` into `E_{|S|}⁺`, and `res_S(θ_i)` is `θ_{ι(i)}` for `i ∈ S`
and `0` for `i ∉ S`. -/
theorem lem_restriction {n : ℕ} (S : Finset (Fin n)) :
    (∀ i j : Fin n, res ℚ S (br ℚ i j) =
      if h : i ∈ S ∧ j ∈ S then br ℚ (posIn S i h.1) (posIn S j h.2) else 0) ∧
      (∀ x : FKAlg ℚ n, x ∈ Eplus ℚ n → res ℚ S x ∈ Eplus ℚ S.card) ∧
      (∀ i : Fin n, res ℚ S (theta ℚ i) = if h : i ∈ S then theta ℚ (posIn S i h) else 0) :=
  ⟨FKNonneg.res_br ℚ S, FKNonneg.res_Eplus ℚ S, FKNonneg.res_theta ℚ S⟩

/-! ### §5.2 Deleting an index that occurs once -/

/-- §5.2, definition of `δ_{n,q}` on words, for `n = M + 1` and `q ∈ [n - 1]`: a word survives
`δ_{n,q}`, with image `m'm''`, if and only if `m = m'[in]m''` with `n` not in `m'` or `m''` and
`π(m'')(q) = i`. (`Gen.toLast i` is the letter `[i n]`, and `Gen.castSucc` views a letter of
`E_{n-1}` as a letter of `E_n`.) -/
theorem delta_def {M : ℕ} (q : Fin M) (w : List (Gen (M + 1))) (w₀ : List (Gen M)) :
    deltaWord q w = some w₀ ↔
      ∃ (w' w'' : List (Gen M)) (i : Fin M),
        w = w'.map Gen.castSucc ++ Gen.toLast i :: w''.map Gen.castSucc ∧
        wordPerm w'' q = i ∧ w₀ = w' ++ w'' :=
  FKNonneg.deltaWord_eq_some_iff q w w₀

/-- **Lemma 5.2.** The map `δ_{n,q}` extends linearly to a well-defined map `E_n → E_{n-1}`
(`n = M + 1`), and `δ_{n,q}(E_n⁺) ⊆ E_{n-1}⁺`. -/
theorem lem_deletion {M : ℕ} (q : Fin M) :
    (∀ w : List (Gen (M + 1)),
      deltaMap ℚ q (FKAlg.mono ℚ w) = (deltaWord q w).elim 0 (FKAlg.mono ℚ)) ∧
      ∀ x : FKAlg ℚ (M + 1), x ∈ Eplus ℚ (M + 1) → deltaMap ℚ q x ∈ Eplus ℚ M :=
  ⟨FKNonneg.deltaMap_mono ℚ q, FKNonneg.deltaMap_Eplus ℚ q⟩

/-! ### §5.3 Preimages under the deletion maps -/

/-- (5.1): `δ = δ_{9,q_9} ∘ ⋯ ∘ δ_{N,q_N}` with `N = 8 + d`, on monomials. Here `q t` is the
0-based `q_{9+t}`, and `deltaChainWord d q m` is `some` of the image if `m` survives `δ` and
`none` otherwise. -/
theorem eq_delta (R : Type*) [CommRing R] (d : ℕ) (q : Fin d → Fin 8)
    (w : List (Gen (8 + d))) :
    deltaChain R d q (FKAlg.mono R w) = (deltaChainWord d q w).elim 0 (FKAlg.mono R) :=
  FKNonneg.deltaChain_mono R d q w

/-- §5.3: following `j` through `m` ends at `π(m)⁻¹(j)`. -/
theorem follow_eq {n : ℕ} (m : List (Gen n)) (j : Fin n) : follow m j = (wordPerm m)⁻¹ j :=
  FKNonneg.follow_eq m j

/-- §5.3: `R(m)` is `{1, 2, 3}` together with the high indices of `m`; `U_1 = π(m_2)⁻¹(R(m_1))`;
`U_2 = R(m_2)`. Lemma 5.3 shows that these are the sets of colors of the slots. -/
theorem Rset_U_def (m₁ m₂ : List (Gen 8)) :
    Rset m₂ = {0, 1, 2} ∪ (m₂.map fun a => a.1.2).toFinset ∧
      U₁ m₁ m₂ = (Rset m₁).image (fun x => (wordPerm m₂)⁻¹ x) ∧ U₂ m₂ = Rset m₂ :=
  ⟨rfl, rfl, rfl⟩

/-- **Lemma 5.3.** Let `m_1 ∈ 𝓗_{3,8}(r_1)` and `m_2 ∈ 𝓗_{3,8}(8 - r_1)`. A slot is a pair
`(i, t)` in `slots 3 m` (low index `i`, position `t`), and its color is obtained by following `i`
through the letters after it. In `m_1`, the `i`-slot just before a letter `[ic]` has color
`π(m_2)⁻¹(c)`, and the last `i`-slot has color `π(m_2)⁻¹(i)`. In `m_2`, these colors are `c` and
`i`. (`SlotsAux.slotColor m i t` is `c` if the letter at position `t` of `m` is `[ic]`, and `i`
otherwise.) Hence different slots of `m_1` have different colors, and their set of colors is
`U_1 = π(m_2)⁻¹(R(m_1))`; similarly, different slots of `m_2` have different colors, and their set
of colors is `U_2 = R(m_2)`. -/
theorem lem_colors (r₁ : ℕ) (m₁ m₂ : List (Gen 8)) (h₁ : m₁ ∈ HSet 8 3 r₁)
    (h₂ : m₂ ∈ HSet 8 3 (8 - r₁)) :
    (∀ st ∈ slots 3 m₁, follow (m₁.drop st.2 ++ m₂) st.1 =
        (wordPerm m₂)⁻¹ (SlotsAux.slotColor m₁ st.1 st.2)) ∧
      (∀ st ∈ slots 3 m₂, follow (m₂.drop st.2) st.1 = SlotsAux.slotColor m₂ st.1 st.2) ∧
      ((slots 3 m₁).map fun st => follow (m₁.drop st.2 ++ m₂) st.1).Nodup ∧
      ((slots 3 m₁).map fun st => follow (m₁.drop st.2 ++ m₂) st.1).toFinset = U₁ m₁ m₂ ∧
      ((slots 3 m₂).map fun st => follow (m₂.drop st.2) st.1).Nodup ∧
      ((slots 3 m₂).map fun st => follow (m₂.drop st.2) st.1).toFinset = U₂ m₂ := by
  have hm₁ := ((FKNonneg.mem_HSet m₁).mp h₁).2
  have hm₂ := ((FKNonneg.mem_HSet m₂).mp h₂).2
  refine ⟨fun st hst => ?_, fun st hst => SlotsAux.follow_drop_slot m₂ hm₂ st hst,
    FKNonneg.lem_colors r₁ m₁ m₂ h₁ h₂⟩
  rw [FKNonneg.follow_append, SlotsAux.follow_drop_slot m₁ hm₁ st hst, FKNonneg.follow_eq]

/-- Example after Lemma 5.3: for `m_1 = [15][14][16]` and `m_2 = [24][35][37][38][36]`,
`π(m_2) = 14623857`, the colors of the slots of `m_1` are `7, 2, 3, 1, 4, 5` and those of `m_2`
are `1, 4, 2, 5, 7, 8, 6, 3` (slots of `1`, then of `2`, then of `3`, each from left to right),
`U_1 = [8] ∖ {6, 8}` and `U_2 = [8]`. -/
theorem lem_colors_example :
    oneLine (wordPerm (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] : List (Gen 8))) =
        [1, 4, 6, 2, 3, 8, 5, 7] ∧
      (slots 3 (word1 [(1,5),(1,4),(1,6)] : List (Gen 8))).map (fun st =>
        (follow ((word1 [(1,5),(1,4),(1,6)] : List (Gen 8)).drop st.2 ++
          word1 [(2,4),(3,5),(3,7),(3,8),(3,6)]) st.1 : ℕ) + 1) = [7, 2, 3, 1, 4, 5] ∧
      (slots 3 (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] : List (Gen 8))).map (fun st =>
        (follow ((word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] : List (Gen 8)).drop st.2) st.1 : ℕ) +
          1) = [1, 4, 2, 5, 7, 8, 6, 3] ∧
      U₁ (word1 [(1,5),(1,4),(1,6)]) (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)]) =
        Finset.univ \ {5, 7} ∧
      U₂ (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)]) = Finset.univ := by
  decide

/-- **Lemma 5.4.** Let `(l_1, l_2)` be a lift of `(m_1, m_2)`, that is, `l_1 ∈ 𝓗_{3,N}(r_1 + d_1)`
and `l_2 ∈ 𝓗_{3,N}(r_2 + d_2)` restrict to `m_1` and `m_2`, where `N = 8 + d`. If `l_1l_2`
survives `δ`, then `δ(l_1l_2) = m_1m_2`. The word `l_1l_2` survives `δ` if and only if (a) each
label occurs exactly once, (b) the letter with label `ℓ` lies in a slot of color `q_ℓ`, and
(c) for every color, the labels of the letters in slots of that color increase from left to
right. (Labels `ℓ` are 0-based elements of `Fin d`; the color `q_ℓ` is `q ℓ`.) -/
theorem lem_survive (d d₁ d₂ r₁ : ℕ) (hd : d₁ + d₂ = d) (hr₁ : r₁ ≤ 8) (q : Fin d → Fin 8)
    (m₁ m₂ : List (Gen 8)) (hm₁ : m₁ ∈ HSet 8 3 r₁) (hm₂ : m₂ ∈ HSet 8 3 (8 - r₁))
    (l₁ l₂ : List (Gen (8 + d))) (hl₁ : l₁ ∈ HSet (8 + d) 3 (r₁ + d₁))
    (hl₂ : l₂ ∈ HSet (8 + d) 3 (8 - r₁ + d₂))
    (hr₁' : restrictWord l₁ = m₁) (hr₂' : restrictWord l₂ = m₂) :
    (deltaChainWord d q (l₁ ++ l₂) = none ∨ deltaChainWord d q (l₁ ++ l₂) = some (m₁ ++ m₂)) ∧
    (deltaChainWord d q (l₁ ++ l₂) = some (m₁ ++ m₂) ↔
      (∀ ℓ : Fin d, ((l₁ ++ l₂).filter fun a => labelOf a = some ℓ).length = 1) ∧
      (∀ (t : ℕ) (ht : t < (l₁ ++ l₂).length) (ℓ : Fin d),
          labelOf (l₁ ++ l₂)[t] = some ℓ → colorAt (l₁ ++ l₂) t = q ℓ) ∧
      (∀ (t t' : ℕ) (ht : t < (l₁ ++ l₂).length) (ht' : t' < (l₁ ++ l₂).length) (ℓ ℓ' : Fin d),
          t < t' → labelOf (l₁ ++ l₂)[t] = some ℓ → labelOf (l₁ ++ l₂)[t'] = some ℓ' →
          colorAt (l₁ ++ l₂) t = colorAt (l₁ ++ l₂) t' → ℓ < ℓ')) :=
  FKNonneg.lem_survive d d₁ d₂ r₁ hd hr₁ q m₁ m₂ hm₁ hm₂ l₁ l₂ hl₁ hl₂ hr₁' hr₂'

/-- §5.3: `h_d(x_J)` is the complete homogeneous symmetric polynomial of degree `d` in the
variables `x_j`, `j ∈ J`, and `h_d(x_J) = 0` for `d < 0` (`hOnZ`, with an integer index). -/
theorem hOn_def (J : Finset (Fin 8)) :
    (∀ d : ℕ, hOn J d = rename (Subtype.val : J → Fin 8) (hsymm J ℕ d)) ∧
      ∀ e : ℤ, hOnZ J e = if 0 ≤ e then hOn J e.toNat else 0 :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- §5.3: `μ_j = #{ℓ : q_ℓ = j}`. -/
theorem muVec_apply {d : ℕ} (q : Fin d → Fin 8) (j : Fin 8) :
    muVec q j = (Finset.univ.filter fun ℓ => q ℓ = j).card := by
  simp [muVec]

/-- **Lemma 5.5.** Let `d_1 + d_2 = N - 8 = d`. The number of lifts
`(l_1, l_2) ∈ 𝓗_{3,N}(r_1 + d_1) × 𝓗_{3,N}(r_2 + d_2)` of `(m_1, m_2)` for which `l_1l_2` survives
`δ` is `[x^μ] h_{d_1}(x_{U_1}) h_{d_2}(x_{U_2})`. -/
theorem lem_count (d d₁ d₂ r₁ : ℕ) (hd : d₁ + d₂ = d) (hr₁ : r₁ ≤ 8) (q : Fin d → Fin 8)
    (m₁ m₂ : List (Gen 8)) (hm₁ : m₁ ∈ HSet 8 3 r₁) (hm₂ : m₂ ∈ HSet 8 3 (8 - r₁)) :
    ((HSet (8 + d) 3 (r₁ + d₁) ×ˢ HSet (8 + d) 3 (8 - r₁ + d₂)).filter fun l =>
        restrictWord l.1 = m₁ ∧ restrictWord l.2 = m₂ ∧
          deltaChainWord d q (l.1 ++ l.2) = some (m₁ ++ m₂)).card =
      (hOn (U₁ m₁ m₂) d₁ * hOn (U₂ m₂) d₂).coeff (muVec q) :=
  FKNonneg.lem_count d d₁ d₂ r₁ hd hr₁ q m₁ m₂ hm₁ hm₂

/-- Example after Lemma 5.5: `N = 9`, `q_9 = 6`, `m_1 = [15][14][16]`,
`m_2 = [24][35][37][38][36]`. No lift with `d_1 = 1` survives `δ`, and for `d_2 = 1` exactly one
lift survives, obtained by inserting `[39]` into the `3`-slot just before `[36]`. -/
theorem lem_count_example :
    ((HSet (8 + 1) 3 (3 + 1) ×ˢ HSet (8 + 1) 3 (8 - 3 + 0)).filter fun l =>
        restrictWord l.1 = word1 [(1,5),(1,4),(1,6)] ∧
          restrictWord l.2 = word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] ∧
          deltaChainWord 1 ![5] (l.1 ++ l.2) =
            some (word1 [(1,5),(1,4),(1,6)] ++ word1 [(2,4),(3,5),(3,7),(3,8),(3,6)])) = ∅ ∧
    ((HSet (8 + 1) 3 (3 + 0) ×ˢ HSet (8 + 1) 3 (8 - 3 + 1)).filter fun l =>
        restrictWord l.1 = word1 [(1,5),(1,4),(1,6)] ∧
          restrictWord l.2 = word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] ∧
          deltaChainWord 1 ![5] (l.1 ++ l.2) =
            some (word1 [(1,5),(1,4),(1,6)] ++ word1 [(2,4),(3,5),(3,7),(3,8),(3,6)])) =
      {(word1 [(1,5),(1,4),(1,6)], word1 [(2,4),(3,5),(3,7),(3,8),(3,9),(3,6)])} :=
  FKNonneg.lem_count_example

/-! ### §5.4 Pairs of monomials in `E_8` -/

/-- Table 4, columns `r_1`, `m_1`, `m_2` and `i` (0-based list of the `i` with
`φ_i(m_1m_2) = 1`). -/
theorem table4_def :
    Deg8.table4 =
      [(3, word1 [(3,7),(3,5),(3,4)], word1 [(1,7),(1,5),(1,8),(1,6),(2,4)], [0, 1]),
       (3, word1 [(1,5),(1,4),(1,6)], word1 [(2,4),(3,5),(3,7),(3,8),(3,6)], [2]),
       (4, word1 [(1,7),(1,5),(1,4),(1,6)], word1 [(2,4),(3,5),(3,8),(3,6)], [0, 2]),
       (4, word1 [(3,7),(3,8),(3,5),(3,4)], word1 [(1,7),(1,5),(1,6),(2,4)], [0, 1]),
       (5, word1 [(1,7),(1,8),(1,5),(1,4),(1,6)], word1 [(2,4),(3,5),(3,6)], [0, 2]),
       (5, word1 [(2,5),(3,7),(3,8),(3,6),(3,4)], word1 [(1,7),(1,5),(1,4)], [1])] :=
  rfl

/-- Table 4: each row is a pair `(m_1, m_2) ∈ 𝓗_{3,8}(r_1) × 𝓗_{3,8}(8 - r_1)`. -/
theorem table4_wf :
    Deg8.table4.length = 6 ∧
      ∀ e ∈ Deg8.table4, e.2.1 ∈ HSet 8 3 e.1 ∧ e.2.2.1 ∈ HSet 8 3 (8 - e.1) :=
  FKNonneg.table4_wf

/-- **Lemma 5.6.** For `(m_1, m_2) ∈ 𝓗_{3,8}(r_1) × 𝓗_{3,8}(8 - r_1)` and `0 ≤ i ≤ 4`,
`φ_i(m_1m_2) = 1` if `(m_1, m_2)` is a row of Table 4 in which `i` is listed, and
`φ_i(m_1m_2) = 0` otherwise. So the pairs with `φ_i(m_1m_2) = 1` for some `i` are the six pairs of
Table 4. -/
theorem lem_pairs (R : Type*) [CommRing R] (r₁ : ℕ) (m₁ m₂ : List (Gen 8))
    (h₁ : m₁ ∈ HSet 8 3 r₁) (h₂ : m₂ ∈ HSet 8 3 (8 - r₁)) (i : Fin 5) :
    Deg8.phi R i (FKAlg.mono R (m₁ ++ m₂)) =
      if ∃ e ∈ Deg8.table4, e.1 = r₁ ∧ e.2.1 = m₁ ∧ e.2.2.1 = m₂ ∧ i ∈ e.2.2.2 then 1
      else 0 :=
  FKNonneg.lem_pairs R r₁ m₁ m₂ h₁ h₂ i

/-- Table 4, column `i`: for each row, `φ_i(m_1m_2) = 1` exactly for the listed `i`. -/
theorem table4_phi (R : Type*) [CommRing R] :
    ∀ e ∈ Deg8.table4, ∀ i : Fin 5,
      Deg8.phi R i (FKAlg.mono R (e.2.1 ++ e.2.2.1)) = if i ∈ e.2.2.2 then 1 else 0 :=
  FKNonneg.table4_phi R

/-- Table 4, columns `[8] ∖ U_1` and `[8] ∖ U_2` (0-based). -/
theorem table4_U :
    Deg8.table4.map (fun e => (Finset.univ \ U₁ e.2.1 e.2.2.1, Finset.univ \ U₂ e.2.2.1)) =
      [({0, 5}, ∅), ({5, 7}, ∅), ({5}, {6}), ({0}, {7}), (∅, {6, 7}), (∅, {5, 7})] :=
  FKNonneg.table4_U

/-- Table 4, column `ψ(m_1m_2)`. -/
theorem table4_psi (R : Type*) [CommRing R] :
    Deg8.table4.map (fun e => Deg8.psi R (FKAlg.mono R (e.2.1 ++ e.2.2.1))) =
      [0, 1, 0, 0, 0, 1] :=
  FKNonneg.table4_psi R

/-- Lemma 5.7: `U = [8] ∖ {6, 8}` (0-based `{5, 7}`). -/
theorem Uset_def : Uset = Finset.univ \ {5, 7} := rfl

/-- **Lemma 5.7.** Let `N = 8 + d`, `q_9, …, q_N ∈ [8]`, `δ` the map (5.1) and
`U = [8] ∖ {6, 8}`. For `r + r' = N`, in `E_N`,
`ψ(δ(h_r(θ_{[3]}) h_{r'}(θ_{[3]}))) = [x^μ](h_{r-3}(x_U) h_{r'-5}(x_{[8]}) + h_{r-5}(x_{[8]}) h_{r'-3}(x_U))`. -/
theorem lem_evaluation (K : Type*) [Field K] [CharZero K] (d : ℕ) (q : Fin d → Fin 8)
    (r r' : ℕ) (hr : r + r' = 8 + d) :
    Deg8.psi K (deltaChain K d q (hTheta K (8 + d) 3 r * hTheta K (8 + d) 3 r')) =
      (((hOnZ Uset ((r : ℤ) - 3) * hOnZ Finset.univ ((r' : ℤ) - 5) +
          hOnZ Finset.univ ((r : ℤ) - 5) * hOnZ Uset ((r' : ℤ) - 3)).coeff (muVec q) : ℕ) : K) :=
  FKNonneg.lem_evaluation K d q r r' hr

/-! ### §5.5 Proofs of Theorem 1.3 and Corollary 1.4 -/

/-- **Remark 5.8.** `s_{(a,b)}(θ_1, …, θ_k) ∈ E_n⁺` for all `a ≥ b ≥ 1` whenever `n ≤ a + k`. For
`k = 2`, `s_{(a,b)}(x_1, x_2) = e_2(x_1, x_2)^b h_{a-b}(x_1, x_2)`, and
`s_{(a,b)}(θ_1, θ_2) ∈ E_n⁺`. For `k = 1`, the element is zero. -/
theorem rmk_small :
    (∀ a b k n : ℕ, b ≤ a → 1 ≤ b → 1 ≤ k → k < n → n ≤ a + k →
      schurTheta ℚ n k (twoRow a b) ∈ Eplus ℚ n) ∧
      (∀ a b : ℕ, b ≤ a → TauCeti.schurPoly (Fin 2) ℚ (twoRow a b) =
        esymm (Fin 2) ℚ 2 ^ b * hsymm (Fin 2) ℚ (a - b)) ∧
      (∀ a b n : ℕ, b ≤ a → 2 < n → schurTheta ℚ n 2 (twoRow a b) ∈ Eplus ℚ n) ∧
      (∀ a b n : ℕ, b ≤ a → 1 ≤ b → schurTheta ℚ n 1 (twoRow a b) = 0) :=
  ⟨fun a b k n hba hb hk hkn hn =>
      FKNonneg.rmk_small_mem a b k n hba hb hk hkn (by omega),
    fun a b hba => FKNonneg.schurPoly_twoRow_fin_two ℚ a b hba,
    fun a b n hba hn => FKNonneg.rmk_small_two a b n hba hn,
    fun a b n hba hb => FKNonneg.rmk_small_one ℚ a b n hba hb⟩

/-! ### §5.6 Conjugate partitions -/

/-- §5.6: `ω([ij]) = [n+1-j, n+1-i]` (`Fin.rev i` is the 0-based `n+1-i`). -/
theorem omega_br (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) :
    omegaAut R n (br R i j) = br R (Fin.rev j) (Fin.rev i) :=
  FKNonneg.omegaAut_br R i j

/-- §5.6, cited from [FK99, (11.2)] and proved here: `ω(θ_i) = -θ_{n+1-i}`. -/
theorem omega_theta (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    omegaAut R n (theta R i) = -theta R (Fin.rev i) :=
  FKNonneg.omegaAut_theta R i

/-- **Lemma 5.9.** `ω² = id` and `ω(E_n⁺) = E_n⁺`. For `1 ≤ k < n` and a partition `μ`,
`ω(s_μ(θ_1, …, θ_k)) = s_{μ'}(θ_1, …, θ_{n-k})`. (The paper assumes that `μ` fits in the
`k × (n - k)` rectangle; the Lean statement does not need this.) -/
theorem lem_symmetry (n : ℕ) :
    (∀ x : FKAlg ℚ n, omegaAut ℚ n (omegaAut ℚ n x) = x) ∧
      (omegaAut ℚ n) '' (Eplus ℚ n : Set (FKAlg ℚ n)) = Eplus ℚ n ∧
      ∀ (k : ℕ) {m : ℕ} (μ : m.Partition), 1 ≤ k → k < n →
        omegaAut ℚ n (schurTheta ℚ n k μ) = schurTheta ℚ n (n - k) μ.conjugate :=
  ⟨FKNonneg.omegaAut_omegaAut ℚ n, FKNonneg.omegaAut_Eplus ℚ n,
    fun k _ μ hk hkn => FKNonneg.lem_symmetry ℚ μ n k hk hkn⟩

/-- Proof of Corollary 5.10: the conjugate of `(a, b)` is `(2^b, 1^{a-b})`. -/
theorem twoRow_conjugate (a b : ℕ) (h : b ≤ a) : (twoRow a b).conjugate = twoCol a b h :=
  FKNonneg.twoRow_conjugate a b h

/-- **Corollary 5.10.** Let `1 ≤ k < n` and let `μ` be a partition. Then
`s_μ(θ_1, …, θ_k) ∈ E_n⁺` if and only if `s_{μ'}(θ_1, …, θ_{n-k}) ∈ E_n⁺`. (The paper assumes that
`μ` fits in the `k × (n - k)` rectangle; the Lean statement does not need this.) In particular:
(a) if `a ≥ b ≥ 4`, `k ≥ a + b - 3` and `n ≥ k + 3`, then
`s_{(2^b, 1^{a-b})}(θ_1, …, θ_k) ∉ E_n⁺`; (b) if `a ≥ 4` and `n ≥ k + 3`, then
`s_{(2^4, 1^{a-4})}(θ_1, …, θ_k) ∈ E_n⁺` if and only if `k ≤ a`. -/
theorem cor_conjugate :
    (∀ (n k : ℕ) {m : ℕ} (μ : m.Partition), 1 ≤ k → k < n →
      (schurTheta ℚ n k μ ∈ Eplus ℚ n ↔ schurTheta ℚ n (n - k) μ.conjugate ∈ Eplus ℚ n)) ∧
      (∀ (a b k n : ℕ) (hba : b ≤ a), 4 ≤ b → a + b - 3 ≤ k → k + 3 ≤ n →
        schurTheta ℚ n k (twoCol a b hba) ∉ Eplus ℚ n) ∧
      (∀ (a k n : ℕ) (ha : 4 ≤ a), 1 ≤ k → k + 3 ≤ n →
        (schurTheta ℚ n k (twoCol a 4 ha) ∈ Eplus ℚ n ↔ k ≤ a)) :=
  ⟨fun n k _ μ hk hkn => FKNonneg.cor_conjugate μ n k hk hkn,
    fun a b k n hba hb hk hn => FKNonneg.cor_conjugate_a a b k n hba hb (by omega) hn,
    fun a k n ha hk hn => FKNonneg.cor_conjugate_b a k n ha hk hn⟩

/-- §5.6, after Corollary 5.10: under the hypotheses of Corollary 5.10 (a), the element is
`𝔖_w(θ)` for a Grassmannian permutation `w` with descent at `k`, and thus a counterexample to
Conjecture 1.1. -/
theorem conjugate_counterexample (a b k n : ℕ) (hba : b ≤ a) (hb : 4 ≤ b)
    (hk : a + b - 3 ≤ k) (hn : k + 3 ≤ n) :
    ∃ w : Equiv.Perm (Fin n), IsGrassmannian w k ∧ (shape w).parts = (twoCol a b hba).parts ∧
      schubertTheta ℚ w = schurTheta ℚ n k (twoCol a b hba) ∧
        schubertTheta ℤ w ∉ EplusNat ℤ n :=
  FKNonneg.conjugate_counterexample a b k n hba hb (by omega) hn

/-! ## Appendix A: Partitions with second part at most three

In this section an element of `E_n` is *positive* if it is a nonnegative integer linear
combination of monomials, that is, if it lies in `EplusNat R n` (`EplusNat_def`). The results are
stated over any commutative ring `R`; for `R = ℤ` they are the statements of the paper. -/

section AppendixA
variable (R : Type*) [CommRing R] {n : ℕ}

/-- **Theorem A.1.** Let `a ≥ b ≥ 1` with `b ≤ 3`, and let `1 ≤ k < n`. Then
`s_{(a,b)}(θ_1, …, θ_k)` is a nonnegative integer linear combination of monomials. (The Lean
statement also covers `b = 0`, where the element is `h_a(θ_1, …, θ_k)`.) -/
theorem thm_three {a b k : ℕ} (hba : b ≤ a) (hb : b ≤ 3) (hk : 1 ≤ k) (hkn : k < n) :
    schurTheta R n k (twoRow a b) ∈ EplusNat R n :=
  FKNonneg.schurTheta_twoRow_mem_EplusNat_of_snd_le_three R hba hb hk hkn

/-- Appendix A: `Π(m)` is the equivalence relation on `[n]` generated by the letters of `m`, and
its classes are the vertex sets of the connected components of `Γ(m)`. -/
theorem rho_def (w : List (Gen n)) (x y : Fin n) :
    compRel w = Relation.EqvGen (letterRel w) ∧
      (compRel w x y ↔ (wordGraph w).Reachable x y) :=
  ⟨rfl, FKNonneg.wordGraph_reachable_iff.symm⟩

open scoped Classical in
/-- Appendix A: all terms of a defining relation have the same `Π` (as observed by Blasiak, Liu and
Mészáros), so `E_n` is graded by the set partitions of `[n]`. The projection `pr_ρ` onto the
component of `ρ` keeps the words `m` with `Π(m) = ρ`, and the connected part keeps the connected
words. -/
theorem prRho_mono (ρ : Fin n → Fin n → Prop) (w : List (Gen n)) :
    prRho R ρ (mono R w) = (if compRel w = ρ then mono R w else 0) ∧
      connPart R (mono R w) = if IsConn w then mono R w else 0 :=
  ⟨FKNonneg.prRho_mono R ρ w, FKNonneg.connPart_mono R w⟩

/-- Appendix A: `pr_ρ` maps positive elements to positive elements, and an element `z` is positive
if `pr_ρ(z)` is positive for every `ρ`. -/
theorem prRho_positive :
    (∀ (ρ : Fin n → Fin n → Prop) (x : FKAlg R n), x ∈ EplusNat R n →
      prRho R ρ x ∈ EplusNat R n) ∧
      ∀ x : FKAlg R n, (∀ ρ, prRho R ρ x ∈ EplusNat R n) → x ∈ EplusNat R n :=
  ⟨fun ρ _ hx => FKNonneg.prRho_EplusNat R ρ hx, fun _ h => FKNonneg.mem_EplusNat_of_prRho R h⟩

/-- Appendix A: a set `V` of high indices is closed for `(m₁, m₂)` if and only if, for every low
index `i`, the letters `[ic]` with `c ∈ V` form a final segment of the block of `i` in `m₁` and an
initial segment of the block of `i` in `m₂`. (`IsClosedFor` defines closed sets by arrows, as in the
proof of Lemma A.3; `KeySorted` sorts the letters of each block by the predicate.) -/
theorem closed_iff {k : ℕ} {p : WPair n} (h1 : IsHWord k p.1) (h2 : IsHWord k p.2)
    (V : Finset (Fin n)) :
    IsClosedFor p V ↔ KeySorted (inV V) p.1 ∧ KeySorted (outV V) p.2 :=
  FKNonneg.isClosedFor_iff h1 h2 V

/-- Appendix A: the closure of a set `S` of high indices is the smallest closed set containing
`S`. -/
theorem closure_spec (p : WPair n) (S : Finset (Fin n)) :
    S ⊆ arrowClosure p S ∧ IsClosedFor p (arrowClosure p S) ∧
      ∀ V, S ⊆ V → IsClosedFor p V → arrowClosure p S ⊆ V :=
  ⟨FKNonneg.subset_arrowClosure p S, FKNonneg.arrowClosure_isClosedFor p S,
    fun _ hSV hV => FKNonneg.arrowClosure_subset hSV hV⟩

/-- (A.1): if `V` is closed for `(m₁, m₂)`, then `m₁ = m₁'' m₁'` and `m₂ = m₂' m₂''` in `E_n`,
where `m₁'`, `m₂'` (`inner V`) are formed by the letters `[ic]` with `c ∈ V` and `m₁''`, `m₂''`
(`outer V`) by the other letters. -/
theorem eq_split {k : ℕ} {V : Finset (Fin n)} {p : WPair n} (h1 : IsHWord k p.1)
    (h2 : IsHWord k p.2) (hV : IsClosedFor p V) :
    mono R p.1 = mono R (outer V p).1 * mono R (inner V p).1 ∧
      mono R p.2 = mono R (inner V p).2 * mono R (outer V p).2 :=
  FKNonneg.mono_split_of_closed R h1 h2 hV

/-- Appendix A, after (A.1): a subset of `V` is closed for `(m₁', m₂')` if and only if it is closed
for `(m₁, m₂)`. -/
theorem closed_inner_iff {V W : Finset (Fin n)} {p : WPair n} (hV : IsClosedFor p V)
    (hW : W ⊆ V) : IsClosedFor (inner V p) W ↔ IsClosedFor p W :=
  FKNonneg.isClosedFor_inner_iff hV hW

open scoped Classical in
/-- Appendix A, after (A.1): the pairs `(m₁, m₂)` for which `V` is closed correspond bijectively,
by `(m₁, m₂) ↦ ((m₁'', m₂''), (m₁', m₂'))`, to the pairs of pairs of words of `𝓗_{k,n}` with no high
index in `V`, respectively all high indices in `V`; the inverse sorts the letters of `m₁'' m₁'`
and of `m₂' m₂''` by low index. Stated as an identity of sums. -/
theorem split_bijection {M : Type*} [AddCommMonoid M] (k : ℕ) (V : Finset (Fin n))
    (A B : WPair n → Prop) (F : WPair n → WPair n → M) :
    ∑ p ∈ (HPairs n k).filter (fun p => IsClosedFor p V ∧ A (outer V p) ∧ B (inner V p)),
        F (outer V p) (inner V p) =
      ∑ x ∈ (HPairs n k).filter (fun x => (∀ c ∈ highs x.1, c ∉ V) ∧
          (∀ c ∈ highs x.2, c ∉ V) ∧ A x),
        ∑ y ∈ (HPairs n k).filter (fun y => (∀ c ∈ highs y.1, c ∈ V) ∧
          (∀ c ∈ highs y.2, c ∈ V) ∧ B y), F x y :=
  FKNonneg.sum_closed_decomp k V A B F

/-- Appendix A: `f_U(r, s)` is the sum of `m₁ m₂` over the pairs
`(m₁, m₂) ∈ 𝓗_{k,n}(r) × 𝓗_{k,n}(s)` such that `U` is the set of high indices occurring in
`m₁ m₂` and `U` is the closure of the set of high indices occurring once in `m₁ m₂`. -/
theorem fU_def (k : ℕ) (U : Finset (Fin n)) (r s : ℕ) (p : WPair n) :
    fU R n k U r s = ∑ q ∈ fPairs n k U r s, mono R q.1 * mono R q.2 ∧
      (p ∈ fPairs n k U r s ↔ (p.1 ∈ HSet n k r ∧ p.2 ∈ HSet n k s) ∧
        highSet p = U ∧ arrowClosure p (onceSet p) = U) := by
  refine ⟨rfl, ?_⟩
  rw [fPairs, Finset.mem_filter, Finset.mem_product]

/-- **Lemma A.2.** Let `1 ≤ k < n`. For every set `U` of high indices and all `r, s ≥ 0`, we have
`f_U(r, s) = f_U(s, r)` in `E_n`. -/
theorem lem_swap {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (U : Finset (Fin n)) (r s : ℕ) :
    fU R n k U r s = fU R n k U s r :=
  FKNonneg.lem_swap R hk hkn U r s

/-- Proof of Lemma A.2: `g_U(r, s) = g_U(s, r)`, where `g_U(r, s)` is the sum of `m₁ m₂` over the
pairs in `𝓗_{k,n}(r) × 𝓗_{k,n}(s)` in which the set of high indices occurring is `U`, and the
display `g_U(r, s) = Σ_{V ⊆ U} Σ_{m₁'', m₂''} m₁'' f_V(r - |U ∖ V|, s - |U ∖ V|) m₂''`, where
`m₁''` and `m₂''` run over the words of `𝓗_{k,n}(|U ∖ V|)` whose set of high indices is `U ∖ V`
(the terms with `|U ∖ V| > r` or `|U ∖ V| > s` are zero). -/
theorem lem_swap_proof {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (U : Finset (Fin n)) (r s : ℕ) :
    gU R n k U r s = gU R n k U s r ∧
      gU R n k U r s = ∑ V ∈ U.powerset,
        if (U \ V).card ≤ r ∧ (U \ V).card ≤ s then
          ∑ x₁ ∈ HSetOn n k (U \ V), ∑ x₂ ∈ HSetOn n k (U \ V),
            mono R x₁ * fU R n k V (r - (U \ V).card) (s - (U \ V).card) * mono R x₂
        else 0 :=
  ⟨FKNonneg.gU_symm R hk hkn U r s, FKNonneg.gU_decomp R k U r s⟩

/-- Proof of Lemma A.3: a pair `(m₁, m₂)` in which all `n - k` high indices occur is of the first
kind if it lies in `𝓗_{k,n}(k) × 𝓗_{k,n}(a)` and of the second kind if it lies in
`𝓗_{k,n}(k-1) × 𝓗_{k,n}(a+1)` (`a = n - k - 1`). A high index `c` is free for the pair if it
occurs once and the closure of `{c}` contains no other high index that occurs once; `e(m₁, m₂)` is
the number of free high indices, and `ε(m₁, m₂)` is the number of free high indices of `m₁`,
which for a pair of the first kind is `1` if the high index of `m₁` that occurs once is free and
`0` otherwise. -/
theorem free_def (k : ℕ) (p : WPair n) (c : Fin n) :
    (p ∈ kindOne n k ↔ (p.1 ∈ HSet n k k ∧ p.2 ∈ HSet n k (n - k - 1)) ∧
        highSet p = highAll n k) ∧
      (p ∈ kindTwo n k ↔ (p.1 ∈ HSet n k (k - 1) ∧ p.2 ∈ HSet n k (n - k)) ∧
        highSet p = highAll n k) ∧
      (c ∈ freeSet p ↔ c ∈ onceSet p ∧ ∀ c' ∈ onceSet p, c' ∈ arrowClosure p {c} → c' = c) ∧
      eFree p = (freeSet p).card ∧ epsFree p = ((freeSet p).filter (· ∈ highs p.1)).card := by
  refine ⟨?_, ?_, FKNonneg.mem_freeSet, rfl, rfl⟩ <;>
    simp only [kindOne, kindTwo, Finset.mem_filter, Finset.mem_product]

/-- (A.2): `z = Σ (1 - ε(m₁, m₂)) m₁ m₂ + Σ (e(m₁, m₂) - 1) m₁ m₂`, where the first sum runs over
the pairs of the first kind and the second over the pairs of the second kind, and `z` is the
projection of `h_k h_a - h_{k-1} h_{a+1}` onto the span of the words in which every high index
occurs (`a = n - k - 1`). (The paper assumes `n ≥ 2k + 1`; the identity holds for `1 ≤ k < n`.) -/
theorem eq_free {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    prHigh R k (highAll n k)
        (hTheta R n k k * hTheta R n k (n - k - 1) - hTheta R n k (k - 1) * hTheta R n k (n - k)) =
      ∑ p ∈ kindOne n k, ((1 : ℤ) - epsFree p) • (mono R p.1 * mono R p.2) +
        ∑ p ∈ kindTwo n k, ((eFree p : ℤ) - 1) • (mono R p.1 * mono R p.2) :=
  FKNonneg.eq_free_prHigh R hk hkn

/-- Proof of Lemma A.3: (A.2) says that the sum of `e(m₁, m₂) m₁ m₂` over the pairs of the second
kind equals the sum of `ε(m₁, m₂) m₁ m₂` over the pairs of the first kind. -/
theorem eq_free_sums {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ∑ p ∈ kindTwo n k, eFree p • (mono R p.1 * mono R p.2) =
      ∑ p ∈ kindOne n k, epsFree p • (mono R p.1 * mono R p.2) :=
  FKNonneg.sum_eFree_eq_sum_epsFree R hk hkn

/-- Proof of Lemma A.3, last paragraph: if `m₁ m₂` is connected of degree `n - 1`, then there is no
cycle of arrows, and if some high index occurs once, then some high index is free. -/
theorem lem_tree_free {p : WPair n} (hconn : IsConn (p.1 ++ p.2))
    (hlen : (p.1 ++ p.2).length + 1 = n) :
    (∀ c, ¬ Relation.TransGen (Arrow p) c c) ∧ ((onceSet p).Nonempty → (freeSet p).Nonempty) :=
  ⟨FKNonneg.not_transGen_arrow hconn hlen, FKNonneg.freeSet_nonempty hconn hlen⟩

/-- **Lemma A.3.** Let `1 ≤ k`, `n ≥ 2k + 1` and `a = n - k - 1`. Then the connected part of
`s_{(a,k)}(θ_1, …, θ_k)` is a nonnegative integer linear combination of monomials. -/
theorem lem_tree {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    connPart R (schurTheta R n k (twoRow (n - k - 1) k)) ∈ EplusNat R n :=
  FKNonneg.lem_tree R hk hn

/-- **Lemma A.4.** Let `a ≥ b ≥ 0` with `b ≤ 3`, and let `1 ≤ k < n`. Then the connected part of
`s_{(a,b)}(θ_1, …, θ_k)` is a nonnegative integer linear combination of monomials. -/
theorem lem_connected {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {a b : ℕ} (hba : b ≤ a) (hb : b ≤ 3) :
    connPart R (schurTheta R n k (twoRow a b)) ∈ EplusNat R n :=
  FKNonneg.lem_connected R hk hkn hba hb

/-- Proof of Theorem A.1, first displays: for a part `S` of a set partition `ρ` of `[n]`, the
generating function `Σ_{r,s} pr_ρ(h_r h_s) y₁^r y₂^s` is the product of the generating functions of
`ρ_S` (`rhoIn S`) and of `ρ` with `S` split into singletons (`rhoOff S ρ`). Repeating this over the
parts of `ρ` gives the product over all `S ∈ ρ` of the paper. Products of generating functions are
written as convolutions `TwoVar.conv`. -/
theorem three_factor {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (ρ : Fin n → Fin n → Prop)
    (hρ : Equivalence ρ) (S : Finset (Fin n)) (x₀ : Fin n) (hS : ∀ y, y ∈ S ↔ ρ x₀ y) (r s : ℕ) :
    prRho R ρ (hTheta R n k r * hTheta R n k s) =
      TwoVar.conv (fun r s => prRho R (rhoIn S) (hTheta R n k r * hTheta R n k s))
        (fun r s => prRho R (rhoOff S ρ) (hTheta R n k r * hTheta R n k s)) r s :=
  FKNonneg.prRho_hTheta_mul_eq_conv R hk hkn ρ hρ S x₀ hS r s

/-- Proof of Theorem A.1, the Littlewood–Richardson rule in two variables: for symmetric `F` and
`G`, the coefficient `σ(F ⋆ G)(a, b)` of `s_{(a,b)}(y₁, y₂)` in the product of the generating
functions is a nonnegative integer combination of the products `σF(u, v) σG(u', v')` with
`v, v' ≤ b`. Here `σF(u, v) = F(u, v) - F(u+1, v-1)` (`TwoVar.schurCoeff`). -/
theorem three_LR {F G : ℕ → ℕ → FKAlg R n} (hF : ∀ r s, F r s = F s r)
    (hG : ∀ r s, G r s = G s r) {a b : ℕ} (hba : b ≤ a) :
    TwoVar.schurCoeff (TwoVar.conv F G) a b ∈ AddSubmonoid.closure
      {x | ∃ u v u' v' : ℕ, v ≤ u ∧ v' ≤ u' ∧ v ≤ b ∧ v' ≤ b ∧
        x = TwoVar.schurCoeff F u v * TwoVar.schurCoeff G u' v'} :=
  TwoVar.schurCoeff_conv_mem hF hG hba

/-- Proof of Theorem A.1, last paragraph: for `S ⊆ [n]` with `n' = |S|` and `k' = |S ∩ [k]|`,
`0 < k' < n'`, `pr_{ρ_S}(h_r h_s)` is the image under `ι^* : E_{n'} → E_n`
(`ι^*([ι(i) ι(i')]) = [ii']`) of the connected part of `h_r(θ_1, …, θ_{k'}) h_s(θ_1, …, θ_{k'})`,
and `ι^*` maps positive elements to positive elements. -/
theorem three_part (S : Finset (Fin n)) {k : ℕ}
    (hk1 : 1 ≤ (S.filter fun i : Fin n => (i : ℕ) < k).card)
    (hk2 : (S.filter fun i : Fin n => (i : ℕ) < k).card < S.card) (r s : ℕ) :
    prRho R (rhoIn S) (hTheta R n k r * hTheta R n k s) =
      embSub R S (connPart R
        (hTheta R S.card (S.filter fun i : Fin n => (i : ℕ) < k).card r *
          hTheta R S.card (S.filter fun i : Fin n => (i : ℕ) < k).card s)) ∧
      ∀ x, x ∈ EplusNat R S.card → embSub R S x ∈ EplusNat R n :=
  ⟨FKNonneg.prRho_rhoIn_hTheta_mul R S hk1 hk2 r s, fun _ hx => FKNonneg.embSub_mem_EplusNat R S hx⟩

/-- **Corollary A.5.** Let `n ≤ 7`, and let `w ∈ S_n` be a Grassmannian permutation. Then `𝔖_w(θ)`
is a nonnegative integer linear combination of monomials. -/
theorem cor_small (hn : n ≤ 7) (w : Equiv.Perm (Fin n)) (k : ℕ) (hw : IsGrassmannian w k) :
    schubertTheta R w ∈ EplusNat R n :=
  FKNonneg.schubertTheta_mem_EplusNat_of_le_seven R
    (fun _ _ _ _ hba _ hb hk hkn =>
      FKNonneg.schurTheta_twoRow_mem_EplusNat_of_snd_le_three R hba hb hk hkn) hn w k hw

end AppendixA

end FKNonneg.Paper
