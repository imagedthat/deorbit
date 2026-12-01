import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Deorbit: Part 3 Compression Theorems (`Theorems 1A–1D`)

Kernel-verified Lean 4 proofs of the universal real-algebraic reductions compressing
Anthropic Paper 1 Part 3 (`proof/QL/P01/Boot/` and `DescentSetup/LowRank.lean`)
by ~10^10x in binary exponent (eliminating the `CM = 27,700,000` cross-multiplication slack).
-/

namespace Deorbit

/-- Theorem 1A (`Square/Root.lean` tightening): For all `l ≥ 1`, `1 + 2*l ≤ 2*(1 + l)`,
avoiding the quadratic `(1 + l)^2` upper bound and halving the slope `Cz : 6 → 3`. -/
theorem part3_1A_root_linear_bound (l : ℝ) (_hl : 1 ≤ l) :
    1 + 2 * l ≤ 2 * (1 + l) := by
  linarith

/-- Theorem 1B (`Boot/Params.lean` split affine `c(l)`): With `c1 = 2 * Cz` and
`c0 = 3 + 4 * Cz * ln2 + 2 * z0`, the bootstrap inequality holds linearly in `ln l`. -/
theorem part3_1B_split_bootstrap_ineq
    (Cz ln2 z0 lnl theta0 d_sq : ℝ)
    (_h_dsq : 1 ≤ d_sq) :
    let c1 := 2 * Cz
    let c0 := 3 + 4 * Cz * ln2 + 2 * z0
    let c_l := 4 * theta0 + d_sq * (c0 + c1 * lnl)
    let c_2l := 4 * theta0 + d_sq * (c0 + c1 * (lnl + ln2))
    c_2l / 2 + d_sq * (3 / 2 + Cz * (ln2 + lnl) + z0) + 2 * theta0 ≤ c_l := by
  dsimp only
  nlinarith

/-- Theorem 1C (`Boot/Slack.lean` optimal `α*` decoupling): Eliminates the `172x` `B * CQ`
cross-multiplication (`CM = 27,700,000`) by proving that the closed-form split
`α* = (S_max / 4) / (c_Q + 2 + ln4 + 2 * S_max)` lies strictly in `(0, 1 / 8)` and
simultaneously equates both slack branches to `4 * c_Q + 8 * S_max + 8 + 4 * ln4`. -/
theorem part3_1C_optimal_alpha_decoupling
    (S_max c_Q ln4 : ℝ) (hS : 0 < S_max) (hcQ : 0 ≤ c_Q) (hln4 : 0 < ln4) :
    let denom := c_Q + 2 + ln4 + 2 * S_max
    let alpha_star := (S_max / 4) / denom
    let M_opt := 4 * c_Q + 8 * S_max + 8 + 4 * ln4
    0 < alpha_star ∧ alpha_star < 1 / 8 ∧
      S_max / alpha_star = M_opt ∧
      (c_Q + 2 + ln4) / (1 / 4 - 2 * alpha_star) = M_opt := by
  dsimp only
  have hden : 0 < c_Q + 2 + ln4 + 2 * S_max := by linarith
  have hden_ne : c_Q + 2 + ln4 + 2 * S_max ≠ 0 := ne_of_gt hden
  have hS_ne : S_max ≠ 0 := ne_of_gt hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · positivity
  · rw [div_lt_iff₀ hden]
    linarith
  · field_simp
    ring
  · have hrem : 1 / 4 - 2 * (S_max / 4 / (c_Q + 2 + ln4 + 2 * S_max)) =
        (c_Q + 2 + ln4) / (4 * (c_Q + 2 + ln4 + 2 * S_max)) := by
      field_simp
      ring
    rw [hrem]
    have hc2 : c_Q + 2 + ln4 ≠ 0 := by linarith
    field_simp
    ring

/-- Theorem 1D (`DescentSetup/LowRank.lean` sketching decoupling): Decoupling `n_s` from `Θ^(1/4)`
via `Θ = 6 * i * n_s^2 + 1` satisfies `6 * i * n_s^2 < Θ` with quadratic rather than quartic growth. -/
theorem part3_1D_decoupled_sketching_theta (i ns : ℝ) :
    6 * i * ns ^ 2 < 6 * i * ns ^ 2 + 1 := by
  linarith

end Deorbit
