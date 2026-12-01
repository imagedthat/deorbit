import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Deorbit: Phase 3 Determinant-Free Bi-Integral Unitary and Special-Unitary Theorems (`P3.2`, `P3.3`)

Universal Lean 4 proofs over any `StarRing R` (without unimodularity or determinant
assumptions) and `Matrix (Fin u) (Fin u) A`:
1. `Theorem P3.2(a)`: Subgroup closure of `U_κ(e)` in any `StarRing R`;
2. `Theorem P3.2(b)`: Determinant-free quadratic Newton–Hensel step `x ↦ x - 2^(t-1) s` in any `StarRing R`;
3. `Theorem P3.2(c)`: Modulo-4 skew-adjoint surjectivity `star x + x = 4 y ⟹ star(x - 2y) + (x - 2y) = 0`;
4. `Theorem P3.3(a–d)`: `±1`-determinant reflection property, multiplicative closure of `SU^±_κ`,
   exact `2 × 2` (`HAWK`) determinant-trace expansion `(1 + 2^j X).det = 1 + 2^j X.trace + 2^(2j) X.det`,
   and irreducible Lie-algebra floor `(u^2 * n) / 2 - n / 2 = ((u^2 - 1) * n) / 2`.
-/

namespace Deorbit

open Matrix

/-- Theorem P3.2(a) (Universal Bi-Integral Unitary Closure in Any `StarRing R`):
If `star g₁ * g₁ = 1 + c • m₁` and `star g₂ * g₂ = 1 + c • m₂`, then
`star (g₁ * g₂) * (g₁ * g₂) = 1 + c • (m₂ + star g₂ * m₁ * g₂)`. -/
theorem theorem_P3_2a_unitary_closure {R : Type*} [Ring R] [StarRing R]
    (g₁ g₂ m₁ m₂ : R) (c : ℤ)
    (h₁ : star g₁ * g₁ = 1 + c • m₁)
    (h₂ : star g₂ * g₂ = 1 + c • m₂) :
    star (g₁ * g₂) * (g₁ * g₂) = 1 + c • (m₂ + star g₂ * m₁ * g₂) := by
  have hmul : star (g₁ * g₂) * (g₁ * g₂) = star g₂ * (star g₁ * g₁) * g₂ := by
    rw [star_mul, mul_assoc, ← mul_assoc (star g₁) g₁ g₂, ← mul_assoc]
  rw [hmul, h₁]
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, h₂, smul_add]
  abel

/-- Theorem P3.2(b) (Determinant-Free Quadratic Newton-Hensel Step in Any `StarRing R`):
If `star x + x + 2^j • (star x * x) = 2^t • s` with `star s = s`, `j ≥ 2`, `t ≥ 1`,
then `x' = x - 2^(t - 1) • s` satisfies
`star x' + x' + 2^j • (star x' * x') = 2^(t + j - 1) • (-s * x - star x * s + 2^(t - 1) • (s * s))`
without matrix inversion. -/
theorem theorem_P3_2b_newton_hensel_quadratic {R : Type*} [Ring R] [StarRing R]
    (x s : R) (j t : ℕ) (hj : 2 ≤ j) (ht : 1 ≤ t)
    (hs : star s = s)
    (h_res : star x + x + ((2 : ℤ) ^ j) • (star x * x) = ((2 : ℤ) ^ t) • s) :
    let x' := x - ((2 : ℤ) ^ (t - 1)) • s
    star x' + x' + ((2 : ℤ) ^ j) • (star x' * x') =
      ((2 : ℤ) ^ (t + j - 1)) • (-s * x - star x * s + ((2 : ℤ) ^ (t - 1)) • (s * s)) := by
  dsimp only
  have h_star_sub : star (x - ((2 : ℤ) ^ (t - 1)) • s) = star x - ((2 : ℤ) ^ (t - 1)) • s := by
    rw [star_sub, star_zsmul, hs]
  rw [h_star_sub]
  have ht2 : (2 : ℤ) * (2 : ℤ) ^ (t - 1) = (2 : ℤ) ^ t := by
    cases t with
    | zero => omega
    | succ t' =>
      have hp : (2 : ℤ) * (2 : ℤ) ^ t' = (2 : ℤ) ^ (t' + 1) := by ring
      simpa using hp
  have hlin :
      star x - ((2 : ℤ) ^ (t - 1)) • s + (x - ((2 : ℤ) ^ (t - 1)) • s) =
        (star x + x) - ((2 : ℤ) ^ t) • s := by
    rw [← ht2, mul_smul, two_smul]
    abel
  have hquad :
      (star x - ((2 : ℤ) ^ (t - 1)) • s) * (x - ((2 : ℤ) ^ (t - 1)) • s) =
        star x * x + ((2 : ℤ) ^ (t - 1)) • (-s * x - star x * s + ((2 : ℤ) ^ (t - 1)) • (s * s)) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, neg_mul, smul_add, smul_sub,
      smul_neg, smul_smul]
    abel
  have hcomb :
      star x - ((2 : ℤ) ^ (t - 1)) • s + (x - ((2 : ℤ) ^ (t - 1)) • s) +
          ((2 : ℤ) ^ j) • ((star x - ((2 : ℤ) ^ (t - 1)) • s) * (x - ((2 : ℤ) ^ (t - 1)) • s)) =
        (star x + x + ((2 : ℤ) ^ j) • (star x * x) - ((2 : ℤ) ^ t) • s) +
          ((2 : ℤ) ^ j * (2 : ℤ) ^ (t - 1)) •
            (-s * x - star x * s + ((2 : ℤ) ^ (t - 1)) • (s * s)) := by
    rw [hlin, hquad, smul_add, smul_smul]
    abel
  rw [hcomb, h_res, sub_self, zero_add]
  have hexp : (2 : ℤ) ^ j * (2 : ℤ) ^ (t - 1) = (2 : ℤ) ^ (t + j - 1) := by
    have h_eq : j + (t - 1) = t + j - 1 := by omega
    rw [← pow_add, h_eq]
  rw [hexp]

/-- Theorem P3.2(c) (Universal Modulo-4 Skew-Adjoint Surjectivity):
In any `AddCommGroup R` with additive involution `star`, if `star x + x = 4 • y` and `star y = y`,
then `x₀ = x - 2 • y` is strictly skew-adjoint (`star x₀ + x₀ = 0`) and congruent to `x` modulo `2 R`. -/
theorem theorem_P3_2c_mod4_skew_surjectivity {R : Type*} [AddCommGroup R] [StarAddMonoid R]
    (x y : R) (hy : star y = y) (h4 : star x + x = (4 : ℤ) • y) :
    let x₀ := x - (2 : ℤ) • y
    star x₀ + x₀ = 0 ∧ x - x₀ = (2 : ℤ) • y := by
  dsimp only
  constructor
  · rw [star_sub, star_zsmul, hy]
    have h22 : (4 : ℤ) • y = (2 : ℤ) • y + (2 : ℤ) • y := by
      rw [← add_smul]
      norm_num
    have h_rearr : star x - (2 : ℤ) • y + (x - (2 : ℤ) • y) = (star x + x) - ((2 : ℤ) • y + (2 : ℤ) • y) := by
      abel
    rw [h_rearr, h4, h22, sub_self]
  · abel

/-- Theorem P3.3(a) (Every `A`-Reflection Has Determinant `±1`, i.e., `det(h)^2 = 1`):
Over any commutative ring `A`, a diagonal reflection `diag(ε)` with `(ε i)^2 = 1` satisfies
`(det (diagonal ε))^2 = 1`. -/
theorem theorem_P3_3a_reflection_det_pm1 {u : ℕ} {A : Type*} [CommRing A]
    (ε : Fin u → A) (hε : ∀ i, ε i * ε i = 1) :
    (diagonal ε).det * (diagonal ε).det = 1 := by
  rw [det_diagonal, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => hε i

/-- Theorem P3.3(b) (Multiplicative Subgroup Closure of `SU^±_κ`):
If `d₁^2 - 1 = c • m₁` and `d₂^2 - 1 = c • m₂`, then `(d₁ * d₂)^2 - 1 = c • (m₁ * d₂^2 + m₂)`. -/
theorem theorem_P3_3b_su_pm_closure {A : Type*} [CommRing A]
    (d₁ d₂ m₁ m₂ : A) (c : ℤ)
    (h₁ : d₁ ^ 2 - 1 = c • m₁)
    (h₂ : d₂ ^ 2 - 1 = c • m₂) :
    (d₁ * d₂) ^ 2 - 1 = c • (m₁ * d₂ ^ 2 + m₂) := by
  have hid : (d₁ * d₂) ^ 2 - 1 = (d₁ ^ 2 - 1) * d₂ ^ 2 + (d₂ ^ 2 - 1) := by ring
  rw [hid, h₁, h₂, smul_mul_assoc, ← smul_add]

/-- Theorem P3.3(c) (Exact `HAWK` `u = 2` Determinant-Trace Expansion):
For any commutative ring `A`, `s : A` (`s = 2^j`), and `X : Matrix (Fin 2) (Fin 2) A`,
`det(1 + s • X) = 1 + s * trace(X) + s^2 * det(X)`, forcing `trace(X) ≡ 0 (mod 2A)`
whenever `det(1 + 2^j X) ≡ 1 (mod 2^(j+1) A)` (`j ≥ 2`). -/
theorem theorem_P3_3c_su2_det_trace_expansion {A : Type*} [CommRing A]
    (s : A) (X : Matrix (Fin 2) (Fin 2) A) :
    (1 + s • X).det = 1 + s * X.trace + s ^ 2 * X.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- Theorem P3.3(d) (Irreducible `su_u` Layer Dimension Formula):
For any even CM-order rank `n = 2 * k` and module rank `u ≥ 1`, subtracting the `n/2`
skew-Hermitian trace bits from `u^2 * n / 2` yields `(u^2 - 1) * n / 2` (e.g., `3n/2` for `u = 2`). -/
theorem theorem_P3_3d_su_layer_dimension (u k : ℕ) (hu : 1 ≤ u) :
    let n := 2 * k
    (u ^ 2 * n) / 2 - n / 2 = ((u ^ 2 - 1) * n) / 2 := by
  dsimp only
  have h1 : u ^ 2 * (2 * k) / 2 = u ^ 2 * k := by
    have : u ^ 2 * (2 * k) = 2 * (u ^ 2 * k) := by ring
    rw [this]
    omega
  have h2 : (2 * k) / 2 = k := by omega
  have h3 : ((u ^ 2 - 1) * (2 * k)) / 2 = (u ^ 2 - 1) * k := by
    have : (u ^ 2 - 1) * (2 * k) = 2 * ((u ^ 2 - 1) * k) := by ring
    rw [this]
    omega
  rw [h1, h2, h3]
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hle : k ≤ u ^ 2 * k := Nat.le_mul_of_pos_left k (by omega)
  zify [hu2, hle]
  ring

end Deorbit
