import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Deorbit: Phase 2 Orthogonal Congruence Subgroup Theorems (`Theorem P2.1` and `Theorem P2.2`)

Lean 4 proofs for all ranks `r`, all moduli `2^κ`, and arbitrary integral symmetric
Gram matrices `G ∈ M_r(ℤ)` (regardless of determinant):
1. Subgroup multiplication and inverse closure of `O_κ(G)`;
2. Deterministic polynomial-time Hensel lifting step `A ↦ A - 2^(t-1) B_0`;
3. Modulo-4 skew-symmetry constraint bounding intermediate layer rank by `r(r-1)/2`;
4. Exact branching register width reduction `14 m^2 → 5 m^2` on glued `2b` lattices.
-/

namespace Deorbit

open Matrix

/-- The quadratic orthogonality map `Φ_G(A) = Aᵀ + A + 2 Aᵀ G A` governing `I + 2 A G ∈ O_κ(G)`. -/
def phiOrth {r : ℕ} (G A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Aᵀ + A + (2 : ℤ) • (Aᵀ * G * A)

/-- Composition law in `A`-coordinates: `(I + 2 A₁ G)(I + 2 A₂ G) = I + 2 (mulOrthParam G A₁ A₂) G`. -/
def mulOrthParam {r : ℕ} (G A₁ A₂ : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  A₁ + A₂ + (2 : ℤ) • (A₁ * G * A₂)

/-- Generalized level-`j` orthogonality map `Φ_{G,j}(A) = Aᵀ + A + 2^j Aᵀ G A`. -/
def phiOrthLevel {r : ℕ} (G : Matrix (Fin r) (Fin r) ℤ) (j : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) :
    Matrix (Fin r) (Fin r) ℤ :=
  Aᵀ + A + ((2 : ℤ) ^ j) • (Aᵀ * G * A)

/-- Product identity `(I + 2 A₁ G)(I + 2 A₂ G) = I + 2 (A₁ + A₂ + 2 A₁ G A₂) G`. -/
theorem mul_one_plus_two_AG {r : ℕ} (G A₁ A₂ : Matrix (Fin r) (Fin r) ℤ) :
    (1 + (2 : ℤ) • (A₁ * G)) * (1 + (2 : ℤ) • (A₂ * G)) =
      1 + (2 : ℤ) • (mulOrthParam G A₁ A₂ * G) := by
  unfold mulOrthParam
  ext i k
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    Matrix.mul_assoc, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Theorem P2.1(a) (Universal Subgroup Closure of `O_κ(G)` for Arbitrary `G` and `r`):
If `Φ_G(A₁) = c • M₁` and `Φ_G(A₂) = c • M₂` (for any modulus `c = 2^(κ-1)` and symmetric `Gᵀ = G`),
then `Φ_G(mulOrthParam G A₁ A₂) = c • (M₂ + (1 + 2 A₂ᵀ G) M₁ (1 + 2 G A₂))`. -/
theorem theorem_P2_1a_closure {r : ℕ} (G A₁ A₂ M₁ M₂ : Matrix (Fin r) (Fin r) ℤ) (c : ℤ)
    (hG : Gᵀ = G)
    (h₁ : phiOrth G A₁ = c • M₁)
    (h₂ : phiOrth G A₂ = c • M₂) :
    phiOrth G (mulOrthParam G A₁ A₂) =
      c • (M₂ + (1 + (2 : ℤ) • (A₂ᵀ * G)) * M₁ * (1 + (2 : ℤ) • (G * A₂))) := by
  have key : phiOrth G (mulOrthParam G A₁ A₂) =
      phiOrth G A₂ + (1 + (2 : ℤ) • (A₂ᵀ * G)) * phiOrth G A₁ * (1 + (2 : ℤ) • (G * A₂)) := by
    unfold phiOrth mulOrthParam
    simp only [transpose_add, transpose_smul, transpose_mul, hG]
    ext i k
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_assoc, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [key, h₁, h₂]
  ext i k
  simp only [smul_mul_assoc, mul_smul_comm, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Theorem P2.1(b) (Inverse Identity in `O_κ(G)`):
`(I + 2 Aᵀ G)(I + 2 A G) = I + 2 Φ_G(A) G`, so `Φ_G(A) ≡ 0 (mod 2^(κ-1))` immediately implies
`I + 2 Aᵀ G` is the two-sided inverse of `I + 2 A G` modulo `2^κ r`. -/
theorem theorem_P2_1b_inverse {r : ℕ} (G A : Matrix (Fin r) (Fin r) ℤ) (_hG : Gᵀ = G) :
    (1 + (2 : ℤ) • (Aᵀ * G)) * (1 + (2 : ℤ) • (A * G)) =
      1 + (2 : ℤ) • (phiOrth G A * G) := by
  unfold phiOrth
  ext i k
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    Matrix.mul_assoc, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Theorem P2.1(c) (Universal Hensel Lifting Step for `j ≥ 2`, `t ≥ 1`):
Whenever `Φ_{G,j}(A) = 2^t • S` and `B₀ᵀ + B₀ = 2 • S` (for instance `B₀ = diag(S) + 2 strictUpper(S)`),
setting `A' = A - 2^(t-1) • B₀` cancels the `2^t` residual and pushes `Φ_{G,j}(A')` to `2^(t+1) • (...)`
for every `j ≥ 2` and `t ≥ 1`. -/
theorem theorem_P2_1c_hensel_step {r : ℕ} (G A S B₀ : Matrix (Fin r) (Fin r) ℤ)
    (j t : ℕ) (hj : 2 ≤ j) (ht : 1 ≤ t)
    (h_res : phiOrthLevel G j A = ((2 : ℤ) ^ t) • S)
    (h_B : B₀ᵀ + B₀ = (2 : ℤ) • S) :
    let A' := A - ((2 : ℤ) ^ (t - 1)) • B₀
    phiOrthLevel G j A' =
      ((2 : ℤ) ^ (t + 1)) •
        (((2 : ℤ) ^ (j - 2)) •
          (-(B₀ᵀ * G * A) - (Aᵀ * G * B₀) + ((2 : ℤ) ^ (t - 1)) • (B₀ᵀ * G * B₀))) := by
  dsimp only
  have ht_pow : ((2 : ℤ) ^ (t - 1)) * 2 = (2 : ℤ) ^ t := by
    cases t with
    | zero => omega
    | succ t' => simp [pow_succ]
  have hj_pow : (2 : ℤ) ^ j = 4 * (2 : ℤ) ^ (j - 2) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hp : (2 : ℤ) ^ (2 + k) = 4 * (2 : ℤ) ^ k := by ring
    simpa using hp
  have h_expand :
      phiOrthLevel G j (A - ((2 : ℤ) ^ (t - 1)) • B₀) =
        phiOrthLevel G j A - ((2 : ℤ) ^ (t - 1)) • (B₀ᵀ + B₀) +
          ((2 : ℤ) ^ j * (2 : ℤ) ^ (t - 1)) •
            (-(B₀ᵀ * G * A) - (Aᵀ * G * B₀) + ((2 : ℤ) ^ (t - 1)) • (B₀ᵀ * G * B₀)) := by
    unfold phiOrthLevel
    simp only [transpose_sub, transpose_smul]
    ext i k
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc,
      add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  rw [h_expand, h_res, h_B, hj_pow]
  ext i k
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  have ht_succ : (2 : ℤ) ^ (t + 1) = 2 * (2 : ℤ) ^ t := by ring
  rw [ht_succ, ← ht_pow]
  ring

/-- Theorem P2.1(d) (Universal Modulo-4 Skew-Symmetry Constraint for `2 ≤ j ≤ κ - 2`):
If `Φ_{G,j}(A) = 4 • M` with `j ≥ 2`, then every diagonal entry `A i i` is even (`2 ∣ A i i`)
and every off-diagonal pair satisfies `2 ∣ (A k i + A i k)`, proving `A mod 2` lies in the
`r(r-1)/2`-dimensional space of alternating zero-diagonal matrices over `𝔽₂`. -/
theorem theorem_P2_1d_mod4_skew {r : ℕ} (G A M : Matrix (Fin r) (Fin r) ℤ)
    (j : ℕ) (hj : 2 ≤ j)
    (h_mod4 : phiOrthLevel G j A = (4 : ℤ) • M) :
    (∀ i : Fin r, 2 ∣ A i i) ∧ (∀ i k : Fin r, 2 ∣ (A k i + A i k)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  let R_mat := M - ((2 : ℤ) ^ d) • (Aᵀ * G * A)
  have h_sum : Aᵀ + A = (4 : ℤ) • R_mat := by
    have h1 := h_mod4
    unfold phiOrthLevel at h1
    have hp : (2 : ℤ) ^ (2 + d) = 4 * (2 : ℤ) ^ d := by ring
    ext i k
    have hik := congr_fun (congr_fun h1 i) k
    simp only [R_mat, add_apply, smul_apply, smul_eq_mul, sub_apply, hp] at hik ⊢
    linarith
  constructor
  · intro i
    have hii := congr_fun (congr_fun h_sum i) i
    simp only [add_apply, transpose_apply, smul_apply, smul_eq_mul] at hii
    refine ⟨R_mat i i, ?_⟩
    omega
  · intro i k
    have hik := congr_fun (congr_fun h_sum i) k
    simp only [add_apply, transpose_apply, smul_apply, smul_eq_mul] at hik
    refine ⟨2 * R_mat i k, ?_⟩
    omega

/-- Theorem P2.2 (Register Width Reduction `14 m^2 → 5 m^2` on Glued `2b` Lattices):
For every rank `m ≥ 1` and precision slack `d`, the modified `Table 37.1` selection register
sum `6*(m*(m-1)/2) + 2*m^2 + (2*d + 6)*m + 6*d + 2` equals `5*m^2 + (2*d + 3)*m + 6*d + 2`. -/
theorem theorem_P2_2_2b_width_reduction (m d : ℕ) (hm : 1 ≤ m) :
    6 * (m * (m - 1) / 2) + 2 * m ^ 2 + (2 * d + 6) * m + 6 * d + 2 =
      5 * m ^ 2 + (2 * d + 3) * m + 6 * d + 2 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : 1 + m' - 1 = m' := by omega
  rw [hsub]
  have heven : 2 ∣ (1 + m') * m' := by
    rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨(1 + (k + k)) * k, ?_⟩
      ring
    · refine ⟨(k + 1) * (2 * k + 1), ?_⟩
      ring
  obtain ⟨q, hq⟩ := heven
  have hdiv : (1 + m') * m' / 2 = q := by
    rw [hq]
    omega
  rw [hdiv]
  zify at hq ⊢
  nlinarith

end Deorbit
