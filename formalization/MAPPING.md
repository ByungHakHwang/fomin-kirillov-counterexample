# From the paper to the Lean code

Every item of Sections 1–5 of the paper is listed below with the theorems of
`FKNonneg/Paper.lean` that state it (all in namespace `FKNonneg.Paper`). Each theorem's
docstring repeats the paper's statement, and its proof calls the library.

## Conventions

* Indices are 0-based: the paper's index `p ∈ [n]` is `p - 1 : Fin n`. `word1` reads words from
  1-based pairs and `oneLine` prints permutations in 1-based one-line notation, so data and
  tables are written as in the paper.
* A monomial is a word `w : List (Gen n)` of letters `[ij]` with `i < j`, and `FKAlg.mono K w` is
  its image in `E_n = FKAlg K n`.
* The paper works over `ℚ`. Results that hold over other scalars are stated over a commutative
  ring, a field of characteristic zero, or a linearly ordered field.

## Section 1

| Paper | Lean |
|---|---|
| (1.1), Dunkl elements and their commutation [FK99, Corollary 5.2] | `br_antisymm`, `br_self`, `br_sq`, `br_comm`, `br_tri`, `presentation`, `theta_def`, `theta_commute` |
| `E_n⁺` and nonnegative integer combinations | `mem_Eplus_iff`, `EplusNat_def` |
| Conjecture 1.1 | `conj_FK_iff` |
| Theorem 1.2 | `thm_main`, `not_conj_FK` |
| Paragraph before Theorem 1.3 | `schurTheta_twoRow_eq_schubertTheta` |
| Theorem 1.3 | `thm_family`, `family_counterexample` |
| Conjecture 1.1 fails for every `n ≥ 8` | `counterexample_of_le`, with `extendFix_apply`, `schubertPoly_extendFix` |
| Corollary 1.4 | `cor_sharp` |
| The example `14567238` | `example_wConj` |

## Section 2

| Paper | Lean |
|---|---|
| §2.1: `π(m)`, grading, `E_n⁺` | `wordPerm_def`, `degProj_mono`, `Eplus_homogeneous`, `Eplus_mul`, `thetaN_mem` |
| §2.1: Schubert polynomials | `schubertPoly_w0`, `schubertPoly_step`, `schubertPoly_unique`, `schubertPoly_map` |
| §2.1: [Mac91, (4.8)] | `schubertPoly_grassmannian` |
| (2.2) | `eq_JT` |
| Theorem 2.1 | `thm_pieri`, and `eThetaSet_mem_Eplus` |
| `𝓗_{k,n}(r)` | `mem_HSet` |
| Corollary 2.2 and its proof | `cor_pieri`, `cor_pieri_complement` |
| (2.3), the form `⟨·,·⟩` | `eq_action`, `coeffForm_apply` |
| Lemma 2.3 | `lem_module`, `act_mono_eq` |
| Lemma 2.4 | `lem_move`, `moveCond_iff` |
| Example after Lemma 2.4 | `lem_move_example` |
| Paragraph after that example | `lem_move_cycle_low`, `lem_move_cycle` |

## Section 3

| Paper | Lean |
|---|---|
| `g`, Table 1 | `g_oneLine`, `table1`, `table1_sigma` |
| `φ_i` | `phi_def` |
| Lemma 3.1 | `lem_coupling`, `lem_coupling_step` |
| Lemma 3.2 | `lem_transpositions_a`, `lem_transpositions_b` |
| Lemma 3.3 and its proof | `gamma_def`, `lem_factorization`, `lem_factorization_displays` |
| Proposition 3.4 and its proof | `prop_inequality`, `prop_inequality_gamma`, `prop_inequality_reversed` |
| `ψ` | `psi_def`, `psi_nonneg` |

## Section 4

| Paper | Lean |
|---|---|
| First display | `schubert_wMain` |
| Admissible permutations, `y(c) < u(c)` | `admissible_iff`, `high_lt` |
| Table 2 | `table2` |
| Lemma 4.1 | `lem_admissible` |
| Table 3 | `table3_def`, `table3_perm`, `table3_cycles`, `table3_counted` |
| Proposition 4.2 | `prop_coefficients` |
| Remark 4.3 | `rmk_real` |
| Remark 4.4, first sentence | `rmk_computations` |

## Section 5

| Paper | Lean |
|---|---|
| Lemma 5.1 | `lem_restriction` |
| `δ_{n,q}` | `delta_def` |
| Lemma 5.2 | `lem_deletion` |
| (5.1) | `eq_delta` |
| Following a number, `R(m)`, `U_1`, `U_2` | `follow_eq`, `Rset_U_def` |
| Lemma 5.3 | `lem_colors` |
| Example after Lemma 5.3 | `lem_colors_example` |
| Lemma 5.4 | `lem_survive` |
| `μ`, `h_d(x_J)` | `muVec_apply`, `hOn_def` |
| Lemma 5.5 | `lem_count` |
| Example after Lemma 5.5 | `lem_count_example` |
| Table 4 | `table4_def`, `table4_wf`, `table4_phi`, `table4_U`, `table4_psi` |
| Lemma 5.6 | `lem_pairs` |
| Lemma 5.7 | `lem_evaluation`, `Uset_def` |
| Remark 5.8 | `rmk_small` |
| `ω`, [FK99, (11.2)] | `omega_br`, `omega_theta` |
| Lemma 5.9 | `lem_symmetry` |
| Corollary 5.10 and its proof | `cor_conjugate`, `twoRow_conjugate` |
| Sentence after Corollary 5.10 | `conjugate_counterexample` |

The proofs of Theorems 1.2 and 1.3 and of Corollary 1.4 are the proofs of the corresponding
theorems.

## Differences in form

* Conjecture 1.1 is stated over `ℤ`, as Fomin and Kirillov state it, and for every `n ≥ 0`. The
  case `n = 0` holds trivially.
* Lemma 2.4 is proved through an equivalent form of conditions (i) and (ii) (`MoveCondChain`),
  which does not appear in the paper.
* Remark 4.3 is stated over `ℝ`. Its conclusion concerns nonnegative real combinations, and `ℂ`
  is not an ordered field.
* Lemma 4.1 is proved by a finite computation, not by the case analysis of the paper.
* In Lemmas 5.4 and 5.5, a lift `(m̂_1, m̂_2)` is a pair of words `(l₁, l₂)` that restrict to
  `(m_1, m_2)`. Labels are 0-based (`ℓ : Fin d` stands for `9 + ℓ`), and the colors `q_9, …, q_N`
  are a map `q : Fin d → Fin 8`.
* Lemma 5.6 is stated for every `r_1`, not only for `r_1 ∈ {3, 4, 5}`.
* Lemma 5.9 and Corollary 5.10 do not assume that the partition fits in the `k × (n - k)`
  rectangle. The paper cites Lemma 5.9 from [FK99]; the Lean proof uses the dual Jacobi–Trudi
  identity instead of [FK99, (11.3)].

## Not formalized

* §1: the statements about the literature, and the computer calculation of the entries of the
  matrix of `s_{(4,4)}(θ_1, θ_2, θ_3)`.
* §2.1: the bijection between partitions in the `k × (n - k)` rectangle and Grassmannian
  permutations with descent at `k` (only the case of two rows is used, in
  `schurTheta_twoRow_eq_schubertTheta`).
* Remark 4.4, except its first sentence.
* §5.2: the description of `δ_{n,q}` by the operators `∇_{ab}` of [BLM16].
* §5.6: [FK99, (11.3)].
* Sections 6 and 7.
