/-
Prints the axioms behind every formalized theorem in `Deorbit`
(matching `anthropics/formal-math/lattices/scripts/PrintAxioms.lean`):
    lake build && lake env lean scripts/PrintAxioms.lean
No theorem uses `sorry` or any axiom outside `{propext, Classical.choice, Quot.sound}`.
-/
import Deorbit

-- Part 3 Compression Bounds (Theorems 1A–1D)
#print axioms Deorbit.part3_1A_root_linear_bound
#print axioms Deorbit.part3_1B_split_bootstrap_ineq
#print axioms Deorbit.part3_1C_optimal_alpha_decoupling
#print axioms Deorbit.part3_1D_decoupled_sketching_theta

-- Phase 1 Class-State Preparation Reductions (Theorems P1A–P1C)
#print axioms Deorbit.phase1_P1A_generalized_smoothing_gap
#print axioms Deorbit.phase1_P1B_samples_tight_coeff
#print axioms Deorbit.phase1_P1C_factored_F_prime_associativity

-- Phase 2 Orthogonal Congruence Subgroup & 2b Quotient Reduction (Theorems P2.1 & P2.2)
#print axioms Deorbit.mul_one_plus_two_AG
#print axioms Deorbit.theorem_P2_1a_closure
#print axioms Deorbit.theorem_P2_1b_inverse
#print axioms Deorbit.theorem_P2_1c_hensel_step
#print axioms Deorbit.theorem_P2_1d_mod4_skew
#print axioms Deorbit.theorem_P2_2_2b_width_reduction

-- Phase 3 Bi-Integral Unitary & Minimal Special-Unitary Subgroups (Theorems P3.2 & P3.3)
#print axioms Deorbit.theorem_P3_2a_unitary_closure
#print axioms Deorbit.theorem_P3_2b_newton_hensel_quadratic
#print axioms Deorbit.theorem_P3_2c_mod4_skew_surjectivity
#print axioms Deorbit.theorem_P3_3a_reflection_det_pm1
#print axioms Deorbit.theorem_P3_3b_su_pm_closure
#print axioms Deorbit.theorem_P3_3c_su2_det_trace_expansion
#print axioms Deorbit.theorem_P3_3d_su_layer_dimension

-- Phase 3 Quantum Search Uniqueness & Quotient Register Space (Theorems P3.1 & P3.4)
#print axioms Deorbit.theorem_P3_1_bdd_uniqueness
#print axioms Deorbit.theorem_P3_4_hiding_pointwise_fixed
