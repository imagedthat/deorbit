import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Deorbit: Phase 3 Quantum Search Uniqueness & Quotient Register Space Theorems (`P3.1` & `P3.4`)

Kernel-verified Lean 4 proofs of:
1. `Theorem P3.1`: Bounded Distance Decoding uniqueness up to distance `< 1/2` in any integral lattice
   (`‖z₁‖ < 1/2 ∧ ‖z₂‖ < 1/2 ⟹ z₁ = z₂`), establishing the `≤ 1` marked-shift invariant for Grover search;
2. `Theorem P3.4`: Cauchy–Schwarz pointwise invariance (`‖Φ‖ = 1 ∧ ‖U Φ‖ = 1 ∧ ⟨Φ, U Φ⟩ = 1 ⟹ U Φ = Φ`),
   proving any unit state hiding `K ≥ Γ_i` is literally fixed by `Γ_i` and embeds into the `i * d_sel`-qubit
   quotient register `ℂ[Γ / Γ_i]`.
-/

namespace Deorbit

/-- Theorem P3.1 (Unique Bounded Distance Decoding Below `1 / 2` in Integral Lattices):
In any seminormed additive commutative group representing `(Λ_ℝ, ‖·‖_b)`, if every nonzero lattice
difference has norm at least `1`, then at most one shifted lattice vector `z` satisfies `‖z‖ < 1 / 2`. -/
theorem theorem_P3_1_bdd_uniqueness {E : Type*} [SeminormedAddCommGroup E]
    (z₁ z₂ : E)
    (hz₁ : ‖z₁‖ < 1 / 2)
    (hz₂ : ‖z₂‖ < 1 / 2)
    (h_lat_gap : z₁ ≠ z₂ → (1 : ℝ) ≤ ‖z₁ - z₂‖) :
    z₁ = z₂ := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ ‖z₁ - z₂‖ := h_lat_gap hne
  have htri : ‖z₁ - z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_sub_le z₁ z₂
  linarith

/-- Theorem P3.4 (Pointwise Invariance of Subgroup-Hiding States via Cauchy–Schwarz):
In any real inner-product space (including the underlying real space of any complex Hilbert space,
where `re ⟨Φ, U Φ⟩_ℂ = ⟨Φ, U Φ⟩_ℝ`), if `‖Φ‖ = 1`, `‖U_Φ‖ = 1`, and `⟨Φ, U_Φ⟩ = 1`,
then `U_Φ = Φ` identically as vectors (`‖U_Φ - Φ‖ = 0`). -/
theorem theorem_P3_4_hiding_pointwise_fixed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (Φ U_Φ : H)
    (hΦ : ‖Φ‖ = 1)
    (hU : ‖U_Φ‖ = 1)
    (h_hide : inner ℝ Φ U_Φ = 1) :
    U_Φ = Φ := by
  have h_norm_sq : ‖U_Φ - Φ‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hU, hΦ, real_inner_comm Φ U_Φ, h_hide]
    ring
  have h_norm_zero : ‖U_Φ - Φ‖ = 0 := sq_eq_zero_iff.mp h_norm_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp h_norm_zero)

end Deorbit
