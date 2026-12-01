import Statements
import Deorbit

/-!
# Deorbit: Solution Module (`Solution.lean`)

Supplies exact, `sorry`-free proofs from `Deorbit` for every theorem in `Challenge.lean`.
-/

open Matrix Statements

theorem Challenge.part3_1A_root_linear_bound (l : ℝ) (hl : 1 ≤ l) :
    1 + 2 * l ≤ 2 * (1 + l) :=
  Deorbit.part3_1A_root_linear_bound l hl

theorem Challenge.part3_1B_split_bootstrap_ineq
    (Cz ln2 z0 lnl theta0 d_sq : ℝ) (h_dsq : 1 ≤ d_sq) :
    let c1 := 2 * Cz
    let c0 := 3 + 4 * Cz * ln2 + 2 * z0
    let c_l := 4 * theta0 + d_sq * (c0 + c1 * lnl)
    let c_2l := 4 * theta0 + d_sq * (c0 + c1 * (lnl + ln2))
    c_2l / 2 + d_sq * (3 / 2 + Cz * (ln2 + lnl) + z0) + 2 * theta0 ≤ c_l :=
  Deorbit.part3_1B_split_bootstrap_ineq Cz ln2 z0 lnl theta0 d_sq h_dsq

theorem Challenge.part3_1C_optimal_alpha_decoupling
    (S_max c_Q ln4 : ℝ) (hS : 0 < S_max) (hcQ : 0 ≤ c_Q) (hln4 : 0 < ln4) :
    let denom := c_Q + 2 + ln4 + 2 * S_max
    let alpha_star := (S_max / 4) / denom
    let M_opt := 4 * c_Q + 8 * S_max + 8 + 4 * ln4
    0 < alpha_star ∧ alpha_star < 1 / 8 ∧
      S_max / alpha_star = M_opt ∧
      (c_Q + 2 + ln4) / (1 / 4 - 2 * alpha_star) = M_opt :=
  Deorbit.part3_1C_optimal_alpha_decoupling S_max c_Q ln4 hS hcQ hln4

theorem Challenge.part3_1D_decoupled_sketching_theta (i ns : ℝ) :
    6 * i * ns ^ 2 < 6 * i * ns ^ 2 + 1 :=
  Deorbit.part3_1D_decoupled_sketching_theta i ns

theorem Challenge.phase1_P1A_generalized_smoothing_gap (c : ℝ) (hc : 3 ≤ c) :
    (4 / 5 : ℝ) * (1 - 1 / c) ^ 2 - 1 / c ^ 2 ≥ 11 / 45 ∧
      (11 / 45 : ℝ) > 15 / 64 ∧
      1 / c < 1 / 2 :=
  Deorbit.phase1_P1A_generalized_smoothing_gap c hc

theorem Challenge.phase1_P1B_samples_tight_coeff (pi_val : ℝ) (hpi : (314159 : ℝ) / 100000 < pi_val) :
    (32 : ℝ) / (3 * pi_val) < 3396 / 1000 ∧
      (2 : ℝ) / ((3 / 10 : ℝ) ^ 2 * 3 * pi_val) < 2359 / 1000 :=
  Deorbit.phase1_P1B_samples_tight_coeff pi_val hpi

theorem Challenge.phase1_P1C_factored_F_prime_associativity
    {r ν : ℕ} {R : Type*} [CommRing R]
    (s : Matrix (Fin 1) (Fin ν) R) (T : Matrix (Fin r) (Fin ν) R) (G : Matrix (Fin r) (Fin r) R) :
    s * (Tᵀ * G * T) = ((s * Tᵀ) * G) * T :=
  Deorbit.phase1_P1C_factored_F_prime_associativity s T G

theorem Challenge.mul_one_plus_two_AG {r : ℕ} (G A₁ A₂ : Matrix (Fin r) (Fin r) ℤ) :
    (1 + (2 : ℤ) • (A₁ * G)) * (1 + (2 : ℤ) • (A₂ * G)) =
      1 + (2 : ℤ) • (mulOrthParam G A₁ A₂ * G) :=
  Deorbit.mul_one_plus_two_AG G A₁ A₂

theorem Challenge.theorem_P2_1a_closure {r : ℕ} (G A₁ A₂ M₁ M₂ : Matrix (Fin r) (Fin r) ℤ) (c : ℤ)
    (hG : Gᵀ = G) (h₁ : phiOrth G A₁ = c • M₁) (h₂ : phiOrth G A₂ = c • M₂) :
    phiOrth G (mulOrthParam G A₁ A₂) =
      c • (M₂ + (1 + (2 : ℤ) • (A₂ᵀ * G)) * M₁ * (1 + (2 : ℤ) • (G * A₂))) :=
  Deorbit.theorem_P2_1a_closure G A₁ A₂ M₁ M₂ c hG h₁ h₂

theorem Challenge.theorem_P2_1b_inverse {r : ℕ} (G A : Matrix (Fin r) (Fin r) ℤ) (hG : Gᵀ = G) :
    (1 + (2 : ℤ) • (Aᵀ * G)) * (1 + (2 : ℤ) • (A * G)) =
      1 + (2 : ℤ) • (phiOrth G A * G) :=
  Deorbit.theorem_P2_1b_inverse G A hG

theorem Challenge.theorem_P2_1c_hensel_step {r : ℕ} (G A S B₀ : Matrix (Fin r) (Fin r) ℤ)
    (j t : ℕ) (hj : 2 ≤ j) (ht : 1 ≤ t)
    (h_res : phiOrthLevel G j A = ((2 : ℤ) ^ t) • S) (h_B : B₀ᵀ + B₀ = (2 : ℤ) • S) :
    let A' := A - ((2 : ℤ) ^ (t - 1)) • B₀
    phiOrthLevel G j A' =
      ((2 : ℤ) ^ (t + 1)) •
        (((2 : ℤ) ^ (j - 2)) •
          (-(B₀ᵀ * G * A) - (Aᵀ * G * B₀) + ((2 : ℤ) ^ (t - 1)) • (B₀ᵀ * G * B₀))) :=
  Deorbit.theorem_P2_1c_hensel_step G A S B₀ j t hj ht h_res h_B

theorem Challenge.theorem_P2_1d_mod4_skew {r : ℕ} (G A M : Matrix (Fin r) (Fin r) ℤ)
    (j : ℕ) (hj : 2 ≤ j) (h_mod4 : phiOrthLevel G j A = (4 : ℤ) • M) :
    (∀ i : Fin r, 2 ∣ A i i) ∧ (∀ i k : Fin r, 2 ∣ (A k i + A i k)) :=
  Deorbit.theorem_P2_1d_mod4_skew G A M j hj h_mod4

theorem Challenge.theorem_P2_2_2b_width_reduction (m d : ℕ) (hm : 1 ≤ m) :
    6 * (m * (m - 1) / 2) + 2 * m ^ 2 + (2 * d + 6) * m + 6 * d + 2 =
      5 * m ^ 2 + (2 * d + 3) * m + 6 * d + 2 :=
  Deorbit.theorem_P2_2_2b_width_reduction m d hm

theorem Challenge.theorem_P3_2a_unitary_closure {R : Type*} [Ring R] [StarRing R]
    (g₁ g₂ m₁ m₂ : R) (c : ℤ)
    (h₁ : star g₁ * g₁ = 1 + c • m₁) (h₂ : star g₂ * g₂ = 1 + c • m₂) :
    star (g₁ * g₂) * (g₁ * g₂) = 1 + c • (m₂ + star g₂ * m₁ * g₂) :=
  Deorbit.theorem_P3_2a_unitary_closure g₁ g₂ m₁ m₂ c h₁ h₂

theorem Challenge.theorem_P3_2b_newton_hensel_quadratic {R : Type*} [Ring R] [StarRing R]
    (x s : R) (j t : ℕ) (hj : 2 ≤ j) (ht : 1 ≤ t) (hs : star s = s)
    (h_res : star x + x + ((2 : ℤ) ^ j) • (star x * x) = ((2 : ℤ) ^ t) • s) :
    let x' := x - ((2 : ℤ) ^ (t - 1)) • s
    star x' + x' + ((2 : ℤ) ^ j) • (star x' * x') =
      ((2 : ℤ) ^ (t + j - 1)) • (-s * x - star x * s + ((2 : ℤ) ^ (t - 1)) • (s * s)) :=
  Deorbit.theorem_P3_2b_newton_hensel_quadratic x s j t hj ht hs h_res

theorem Challenge.theorem_P3_2c_mod4_skew_surjectivity {R : Type*} [AddCommGroup R] [StarAddMonoid R]
    (x y : R) (hy : star y = y) (h4 : star x + x = (4 : ℤ) • y) :
    let x₀ := x - (2 : ℤ) • y
    star x₀ + x₀ = 0 ∧ x - x₀ = (2 : ℤ) • y :=
  Deorbit.theorem_P3_2c_mod4_skew_surjectivity x y hy h4

theorem Challenge.theorem_P3_3a_reflection_det_pm1 {u : ℕ} {A : Type*} [CommRing A] [IsDomain A]
    (ε : Fin u → A) (hε : ∀ i, ε i * ε i = 1) :
    (diagonal ε).det = 1 ∨ (diagonal ε).det = -1 :=
  Deorbit.theorem_P3_3a_reflection_det_pm1 ε hε

theorem Challenge.theorem_P3_3b_su_pm_closure {A : Type*} [CommRing A]
    (d₁ d₂ s₁ s₂ m₁ m₂ : A) (c : ℤ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (h₁ : d₁ - s₁ = c • m₁) (h₂ : d₂ - s₂ = c • m₂) :
    (s₁ * s₂ = 1 ∨ s₁ * s₂ = -1) ∧ d₁ * d₂ - s₁ * s₂ = c • (m₁ * d₂ + s₁ * m₂) :=
  Deorbit.theorem_P3_3b_su_pm_closure d₁ d₂ s₁ s₂ m₁ m₂ c hs₁ hs₂ h₁ h₂

theorem Challenge.theorem_P3_3c_su2_det_trace_expansion {A : Type*} [CommRing A]
    (s : A) (X : Matrix (Fin 2) (Fin 2) A) :
    (1 + s • X).det = 1 + s * X.trace + s ^ 2 * X.det ∧
    ∀ (j : ℕ) (q : A), 1 ≤ j → s = (2 : A) ^ j →
      (1 + s • X).det - 1 = (2 : A) ^ (j + 1) * q →
      (∀ x : A, (2 : A) * x = 0 → x = 0) →
      X.trace = 2 * (q - (2 : A) ^ (j - 1) * X.det) :=
  Deorbit.theorem_P3_3c_su2_det_trace_expansion s X

theorem Challenge.theorem_P3_3d_su_layer_dimension (u k : ℕ) (hu : 1 ≤ u) :
    let n := 2 * k
    (u ^ 2 * n) / 2 - n / 2 = ((u ^ 2 - 1) * n) / 2 :=
  Deorbit.theorem_P3_3d_su_layer_dimension u k hu

theorem Challenge.theorem_P3_1_bdd_uniqueness {E : Type*} [SeminormedAddCommGroup E]
    (z₁ z₂ : E) (hz₁ : ‖z₁‖ < 1 / 2) (hz₂ : ‖z₂‖ < 1 / 2)
    (h_lat_gap : z₁ ≠ z₂ → (1 : ℝ) ≤ ‖z₁ - z₂‖) :
    z₁ = z₂ :=
  Deorbit.theorem_P3_1_bdd_uniqueness z₁ z₂ hz₁ hz₂ h_lat_gap

theorem Challenge.theorem_P3_4_hiding_pointwise_fixed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ U_Φ : H)
    (hΦ : ‖Φ‖ = 1) (hU : ‖U_Φ‖ = 1) (h_hide : inner ℝ Φ U_Φ = 1) :
    U_Φ = Φ :=
  Deorbit.theorem_P3_4_hiding_pointwise_fixed Φ U_Φ hΦ hU h_hide
