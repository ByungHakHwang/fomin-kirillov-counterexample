import FKNonneg.Paper
import FKNonneg.AuditCmd

/-!
# Axiom audit

`#assert_std_axioms c` (defined in `FKNonneg/AuditCmd.lean`) fails unless the constant `c` depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`. It is run below on every
theorem of `FKNonneg/Paper.lean`, so building the library checks all of them. `#print axioms`
then prints the axioms of the main results.

The last section checks that every word literal `word1 [...]` of `FKNonneg/Paper.lean` keeps all
its letters: `word1` drops every pair that is not of the form `1 ≤ i < j ≤ n`, so a mistyped
literal would give a shorter word.
-/

/-! ### Every theorem of `FKNonneg/Paper.lean` -/

#assert_std_axioms FKNonneg.Paper.br_antisymm
#assert_std_axioms FKNonneg.Paper.br_self
#assert_std_axioms FKNonneg.Paper.br_sq
#assert_std_axioms FKNonneg.Paper.br_comm
#assert_std_axioms FKNonneg.Paper.br_tri
#assert_std_axioms FKNonneg.Paper.presentation
#assert_std_axioms FKNonneg.Paper.theta_def
#assert_std_axioms FKNonneg.Paper.theta_commute
#assert_std_axioms FKNonneg.Paper.mem_Eplus_iff
#assert_std_axioms FKNonneg.Paper.EplusNat_def
#assert_std_axioms FKNonneg.Paper.conj_FK_iff
#assert_std_axioms FKNonneg.Paper.thm_main
#assert_std_axioms FKNonneg.Paper.not_conj_FK
#assert_std_axioms FKNonneg.Paper.grassmannian_minimal
#assert_std_axioms FKNonneg.Paper.schurTheta_twoRow_eq_schubertTheta
#assert_std_axioms FKNonneg.Paper.thm_family
#assert_std_axioms FKNonneg.Paper.family_counterexample
#assert_std_axioms FKNonneg.Paper.extendFix_apply
#assert_std_axioms FKNonneg.Paper.schubertPoly_extendFix
#assert_std_axioms FKNonneg.Paper.counterexample_of_le
#assert_std_axioms FKNonneg.Paper.cor_sharp
#assert_std_axioms FKNonneg.Paper.example_wConj
#assert_std_axioms FKNonneg.Paper.eq_triangle
#assert_std_axioms FKNonneg.Paper.wordPerm_def
#assert_std_axioms FKNonneg.Paper.degProj_mono
#assert_std_axioms FKNonneg.Paper.Eplus_homogeneous
#assert_std_axioms FKNonneg.Paper.Eplus_mul
#assert_std_axioms FKNonneg.Paper.thetaN_mem
#assert_std_axioms FKNonneg.Paper.schubertPoly_w0
#assert_std_axioms FKNonneg.Paper.schubertPoly_step
#assert_std_axioms FKNonneg.Paper.schubertPoly_unique
#assert_std_axioms FKNonneg.Paper.schubertPoly_map
#assert_std_axioms FKNonneg.Paper.schubertPoly_grassmannian
#assert_std_axioms FKNonneg.Paper.eq_JT
#assert_std_axioms FKNonneg.Paper.thm_pieri
#assert_std_axioms FKNonneg.Paper.mem_HSet
#assert_std_axioms FKNonneg.Paper.cor_pieri
#assert_std_axioms FKNonneg.Paper.cor_pieri_complement
#assert_std_axioms FKNonneg.Paper.eThetaSet_mem_Eplus
#assert_std_axioms FKNonneg.Paper.eq_action
#assert_std_axioms FKNonneg.Paper.lem_module
#assert_std_axioms FKNonneg.Paper.act_mono_eq
#assert_std_axioms FKNonneg.Paper.coeffForm_apply
#assert_std_axioms FKNonneg.Paper.lem_move
#assert_std_axioms FKNonneg.Paper.moveCond_iff
#assert_std_axioms FKNonneg.Paper.lem_move_example
#assert_std_axioms FKNonneg.Paper.lem_move_cycle_low
#assert_std_axioms FKNonneg.Paper.lem_move_cycle
#assert_std_axioms FKNonneg.Paper.g_oneLine
#assert_std_axioms FKNonneg.Paper.table1
#assert_std_axioms FKNonneg.Paper.table1_sigma
#assert_std_axioms FKNonneg.Paper.phi_def
#assert_std_axioms FKNonneg.Paper.lem_coupling
#assert_std_axioms FKNonneg.Paper.lem_coupling_step
#assert_std_axioms FKNonneg.Paper.lem_transpositions_a
#assert_std_axioms FKNonneg.Paper.lem_transpositions_b
#assert_std_axioms FKNonneg.Paper.gamma_def
#assert_std_axioms FKNonneg.Paper.lem_factorization
#assert_std_axioms FKNonneg.Paper.lem_factorization_displays
#assert_std_axioms FKNonneg.Paper.prop_inequality_gamma
#assert_std_axioms FKNonneg.Paper.prop_inequality_reversed
#assert_std_axioms FKNonneg.Paper.prop_inequality
#assert_std_axioms FKNonneg.Paper.psi_def
#assert_std_axioms FKNonneg.Paper.psi_nonneg
#assert_std_axioms FKNonneg.Paper.schubert_wMain
#assert_std_axioms FKNonneg.Paper.admissible_iff
#assert_std_axioms FKNonneg.Paper.high_lt
#assert_std_axioms FKNonneg.Paper.table2
#assert_std_axioms FKNonneg.Paper.table3_def
#assert_std_axioms FKNonneg.Paper.lem_admissible
#assert_std_axioms FKNonneg.Paper.table3_perm
#assert_std_axioms FKNonneg.Paper.table3_cycles
#assert_std_axioms FKNonneg.Paper.table3_counted
#assert_std_axioms FKNonneg.Paper.prop_coefficients
#assert_std_axioms FKNonneg.Paper.rmk_real
#assert_std_axioms FKNonneg.Paper.rmk_computations
#assert_std_axioms FKNonneg.Paper.lem_restriction
#assert_std_axioms FKNonneg.Paper.delta_def
#assert_std_axioms FKNonneg.Paper.lem_deletion
#assert_std_axioms FKNonneg.Paper.eq_delta
#assert_std_axioms FKNonneg.Paper.follow_eq
#assert_std_axioms FKNonneg.Paper.Rset_U_def
#assert_std_axioms FKNonneg.Paper.lem_colors
#assert_std_axioms FKNonneg.Paper.lem_colors_example
#assert_std_axioms FKNonneg.Paper.lem_survive
#assert_std_axioms FKNonneg.Paper.hOn_def
#assert_std_axioms FKNonneg.Paper.muVec_apply
#assert_std_axioms FKNonneg.Paper.lem_count
#assert_std_axioms FKNonneg.Paper.lem_count_example
#assert_std_axioms FKNonneg.Paper.table4_def
#assert_std_axioms FKNonneg.Paper.table4_wf
#assert_std_axioms FKNonneg.Paper.lem_pairs
#assert_std_axioms FKNonneg.Paper.table4_phi
#assert_std_axioms FKNonneg.Paper.table4_U
#assert_std_axioms FKNonneg.Paper.table4_psi
#assert_std_axioms FKNonneg.Paper.Uset_def
#assert_std_axioms FKNonneg.Paper.lem_evaluation
#assert_std_axioms FKNonneg.Paper.rmk_small
#assert_std_axioms FKNonneg.Paper.omega_br
#assert_std_axioms FKNonneg.Paper.omega_theta
#assert_std_axioms FKNonneg.Paper.lem_symmetry
#assert_std_axioms FKNonneg.Paper.twoRow_conjugate
#assert_std_axioms FKNonneg.Paper.cor_conjugate
#assert_std_axioms FKNonneg.Paper.conjugate_counterexample
#assert_std_axioms FKNonneg.Paper.thm_three
#assert_std_axioms FKNonneg.Paper.rho_def
#assert_std_axioms FKNonneg.Paper.prRho_mono
#assert_std_axioms FKNonneg.Paper.prRho_positive
#assert_std_axioms FKNonneg.Paper.closed_iff
#assert_std_axioms FKNonneg.Paper.closure_spec
#assert_std_axioms FKNonneg.Paper.eq_split
#assert_std_axioms FKNonneg.Paper.closed_inner_iff
#assert_std_axioms FKNonneg.Paper.split_bijection
#assert_std_axioms FKNonneg.Paper.fU_def
#assert_std_axioms FKNonneg.Paper.lem_swap
#assert_std_axioms FKNonneg.Paper.lem_swap_proof
#assert_std_axioms FKNonneg.Paper.free_def
#assert_std_axioms FKNonneg.Paper.eq_free
#assert_std_axioms FKNonneg.Paper.eq_free_sums
#assert_std_axioms FKNonneg.Paper.lem_tree_free
#assert_std_axioms FKNonneg.Paper.lem_tree
#assert_std_axioms FKNonneg.Paper.lem_connected
#assert_std_axioms FKNonneg.Paper.three_factor
#assert_std_axioms FKNonneg.Paper.three_LR
#assert_std_axioms FKNonneg.Paper.three_part
#assert_std_axioms FKNonneg.Paper.cor_small

/-! ### The main results -/

#print axioms FKNonneg.Paper.thm_main
#print axioms FKNonneg.Paper.not_conj_FK
#print axioms FKNonneg.Paper.thm_family
#print axioms FKNonneg.Paper.cor_sharp
#print axioms FKNonneg.Paper.cor_conjugate
#print axioms FKNonneg.Paper.thm_three
#print axioms FKNonneg.Paper.cor_small

/-! ### Word literals -/

open FKNonneg

example : (word1 [(1,4),(1,5),(1,6),(2,4),(2,7),(2,8),(2,6),(3,5)] : List (Gen 8)).length = 8 := by decide
example : (word1 [(3,7),(3,5),(3,4)] : List (Gen 8)).length = 3 := by decide
example : (word1 [(1,5),(1,4),(1,6)] : List (Gen 8)).length = 3 := by decide
example : (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] : List (Gen 8)).length = 5 := by decide
example : (word1 [(1,7),(1,5),(1,8),(1,6),(2,4)] : List (Gen 8)).length = 5 := by decide
example : (word1 [(1,7),(1,5),(1,4),(1,6)] : List (Gen 8)).length = 4 := by decide
example : (word1 [(2,4),(3,5),(3,8),(3,6)] : List (Gen 8)).length = 4 := by decide
example : (word1 [(3,7),(3,8),(3,5),(3,4)] : List (Gen 8)).length = 4 := by decide
example : (word1 [(1,7),(1,5),(1,6),(2,4)] : List (Gen 8)).length = 4 := by decide
example : (word1 [(1,7),(1,8),(1,5),(1,4),(1,6)] : List (Gen 8)).length = 5 := by decide
example : (word1 [(2,4),(3,5),(3,6)] : List (Gen 8)).length = 3 := by decide
example : (word1 [(2,5),(3,7),(3,8),(3,6),(3,4)] : List (Gen 8)).length = 5 := by decide
example : (word1 [(1,7),(1,5),(1,4)] : List (Gen 8)).length = 3 := by decide
example : (word1 [(1,5),(1,4),(1,6)] : List (Gen (8 + 1))).length = 3 := by decide
example : (word1 [(2,4),(3,5),(3,7),(3,8),(3,6)] : List (Gen (8 + 1))).length = 5 := by decide
example : (word1 [(2,4),(3,5),(3,7),(3,8),(3,9),(3,6)] : List (Gen (8 + 1))).length = 6 := by decide
-- an out-of-range pair is dropped, so the checks above are not vacuous
example : (word1 [(1,9)] : List (Gen 8)).length = 0 := by decide
