# `Deorbit`: Lean 4 (`v4.34.1`) Kernel Formalization

This package formalizes 22 algebraic, analytical, and Hilbert-space theorems from our non-asymptotic audit of Anthropic Paper 1. It pins the exact toolchain (`leanprover/lean4:v4.34.1`) and Mathlib revision (`d13f23b723b8a846827a245b89c10fc7d3f11612`) used by `anthropics/formal-math/lattices`, under the [MIT License](LICENSE).

## Formalized Modules and Theorems (Zero `sorry`, `warningAsError = true`)

| File | Formalized Theorems | Mathematical Result |
| :--- | :--- | :--- |
| [`Deorbit/Part3Bounds.lean`](Deorbit/Part3Bounds.lean) | `part3_1A_root_linear_bound`, `part3_1B_split_bootstrap_ineq`, `part3_1C_optimal_alpha_decoupling`, `part3_1D_decoupled_sketching_theta` | Linear root bound `1+2l ≤ 2(1+l)`, affine split bootstrap `c(l)`, closed-form optimal `α*` eliminating `CM = 27,700,000` cross-multiplication, and quadratic sketching `Θ = 6 i n_s^2 + 1`. |
| [`Deorbit/Phase1Prep.lean`](Deorbit/Phase1Prep.lean) | `phase1_P1A_generalized_smoothing_gap`, `phase1_P1B_samples_tight_coeff`, `phase1_P1C_factored_F_prime_associativity` | Generalized modulus `c ≥ 3` smoothing gap `≥ 11/45 > 15/64`, tight `Lemma 34.8` prefactors (`< 3.396`, `< 2.359`), and universal matrix associativity `s * (Tᵀ * G * T) = ((s * Tᵀ) * G) * T`. |
| [`Deorbit/OrthogonalSubgroup.lean`](Deorbit/OrthogonalSubgroup.lean) | `mul_one_plus_two_AG`, `theorem_P2_1a_closure`, `theorem_P2_1b_inverse`, `theorem_P2_1c_hensel_step`, `theorem_P2_1d_mod4_skew`, `theorem_P2_2_2b_width_reduction` | Subgroup and inverse closure of `O_κ(G)` for arbitrary `G ∈ M_r(ℤ)`, Hensel step `A ↦ A - 2^(t-1) B₀`, mod-4 skew-symmetry constraint, and `2b` register width collapse `14 m^2 → 5 m^2`. |
| [`Deorbit/UnitaryAndSpecialUnitary.lean`](Deorbit/UnitaryAndSpecialUnitary.lean) | `theorem_P3_2a_unitary_closure`, `theorem_P3_2b_newton_hensel_quadratic`, `theorem_P3_2c_mod4_skew_surjectivity`, `theorem_P3_3a_reflection_det_pm1`, `theorem_P3_3b_su_pm_closure`, `theorem_P3_3c_su2_det_trace_expansion`, `theorem_P3_3d_su_layer_dimension` | Determinant-free `U_κ(e)` closure, quadratic Newton-Hensel step, and mod-4 surjectivity in any `StarRing R`; exact `±1`-determinant reflections over any `[IsDomain A]`, exact `d ≡ ±1 (mod c A)` closure of `SU^±_κ`, `2×2` determinant-trace expansion with full-depth `2 ∣ trace(X)` vanishing, and the `(u^2 - 1)n / 2` layer floor. |
| [`Deorbit/QuantumSearchAndSpace.lean`](Deorbit/QuantumSearchAndSpace.lean) | `theorem_P3_1_bdd_uniqueness`, `theorem_P3_4_hiding_pointwise_fixed` | Unique BDD below distance `1/2` in integral lattices; Cauchy-Schwarz pointwise invariance `U Φ = Φ` for quotient group registers `ℂ[Γ / Γ_i]`. |

## Palomar and `leanprover/comparator` Interface

Matches the `Challenge` and `Solution` specification layout of [`anthropics/formal-math`](https://github.com/anthropics/formal-math):

- [`Statements.lean`](Statements.lean): Standalone theorem definitions (`Statements.*`) importing Mathlib alone.
- [`Challenge.lean`](Challenge.lean): Specification target (`sorry` stubs pinned to `Statements.lean`).
- [`Solution.lean`](Solution.lean): Zero-`sorry` proof witnesses mapped from `Deorbit`.
- [`comparator.json`](comparator.json): Configuration for [`leanprover/comparator`](https://github.com/leanprover/comparator) (`permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`).

## Verification Commands

```sh
lake build
lake build Challenge
lake env leanchecker Solution
lake env lean scripts/PrintAxioms.lean
```
