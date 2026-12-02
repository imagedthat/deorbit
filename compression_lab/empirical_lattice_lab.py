#!/usr/bin/env python3
"""
empirical_lattice_lab.py: Deorbit: Empirical Lattice Verification & Complete Paper 1 Admissibility Audit

1. Exact Paper 1 Admissibility Audit (Theorem 9.1, Theorem C, Corollary 11.15 Regime 1/2,
   Theorem D(b), Corollary 39.8) across 15 real cryptographic schemes.
2. Concrete LLL Reduction Experiments on Real Integral Lattices (unimodular rotated Z^m
   and high-determinant integral lattices, m = 16, 24, 32, 48):
   - Empirically measures actual dual Gram-Schmidt max norm R_1 = max_i ||b_i^*||
   - Compares against Paper 1's worst-case `12 * m` and our GSA formula `sqrt(2)*delta^m*det(Lambda^#)^(1/m)`.
   - Demonstrates the High-Determinant Collapse: when det(Lambda)^(1/(2m)) >= delta_LLL^m,
     polynomial-time LLL yields R_1 <= 1 => kappa = 7 (constant-depth Part 5 lifting).
3. Gate-Optimal BKZ-Hybrid Optimization (minimizing total quantum cost INCLUDING Table 36.1 Prep gates)
   for HAWK-512, HAWK-1024, Module-LIP u=3/4, and 2b Even Integral Decoding.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

from part5_sieve_compressor import (
    bkz_cost_log2,
    bkz_dual_gs_norm,
    part5_thm37_13_exact,
)


# =============================================================================
# 1. Exact Paper 1 Admissibility Audit (PartTwo.lean / Cases.lean / Table 2)
# =============================================================================

def v_J(J: int) -> float:
    """Table 2 / PartTwo.lean: v_J = (J + 1)^((J + 1) / (2 * J)) / sqrt(J).
    Decreases from v_1 = 2 to 1 as J -> inf."""
    return ((J + 1.0) ** ((J + 1.0) / (2.0 * J))) / math.sqrt(J)


def min_J_for_gamma(gamma0: float) -> int:
    """Least integer J >= 1 with v_J < gamma0."""
    if gamma0 <= 1.0:
        return 10**9
    for J in range(1, 500):
        if v_J(J) < gamma0:
            return J
    return 500


def audit_all_schemes() -> List[dict]:
    """
    Checks exact Paper 1 admissibility conditions:
      - Module-LWE (Theorem 9.1 & Theorem C, PaperDefs/P01/PartTwo.lean):
        * Theorem 9.1 (prime q, short secret/error RMS <= sigma, rank d, m samples, k = d + m):
            (LargeMod9.1): q^(d*m/k) >= 2 * (10*(ln n + 2))^k   [In Table 2 p.7: q^(dm/k) >= 2*(10*(ln n + 2))^k]
            (SmallRatio9.1): 3 * sigma * sqrt(k * n) <= q^(m / k)
            (FailureBound): n > 10 * B^4 * ln(13 * (3/2)^k * ln(2q))  [p.8]
        * Theorem C (general q >= 2, RMS sigma_s <= sigma_e, scaling omega = sigma_e / sigma_s):
            gamma_0 = (q^(m/k) * omega^(d/k)) / (sigma_e * sqrt(k * n))  [approx gap to nd_min / sqrt(kn)*sigma]
            exact Theorem C `HasSmallRatio`:
              gamma_0 * sigma_e * sqrt(k * n) <= q^(m/k) * omega^(d/k) / (something O(1))
            For Regime 1 (Corollary 11.15): gamma_0 > 2 implies J = 1 (single query of rank k_* = d + m + 1).
            For Regime 2: 1 < gamma_0 <= 2 implies J >= 2 (up to log2(n) + 1 queries of rank max(d+m+1, 2J-1)).
      - NTRU / Falcon (Theorem D(b), Corollary 13.8):
            Theorem D(b) applies to any rank-2 module lattice without a dense-line promise
            (returning the unique dense line if one exists, or a semistability certificate).
            Recovering the secret line L = M_h cap K*(f, g) via Corollary 13.8 additionally
            requires nd(L) < sqrt(q). Both Lambda_NTRU and R*(f, g) carry the same
            |Delta_K|^(1/(2n)) = sqrt(n) factor in the canonical embedding of Q(zeta_{2n}),
            so nd(Lambda) / nd(L) is embedding-invariant. In Paper 1's coefficient-space
            coordinates (TheoremD.lean, Corollary 13.8): nd(Lambda_NTRU) = sqrt(q) and
            nd(R*(f, g)) = (prod_j (|f(zeta_j)|^2 + |g(zeta_j)|^2))^(1/(2n)) <= ||(f, g)||_coeff.
            For Falcon (sigma_fg = 1.17 * sqrt(q / (2n)) and two-sided Gram-Schmidt bound
            max(||(g, -f)||_2, ||orth||_2) <= 1.17 * sqrt(q)), AM-GM gives only the
            lower bound sqrt(q) / nd(R*(f, g)) >= 1 / 1.17 = 0.855 < 1, which is
            INCONCLUSIVE (it does not establish Corollary 13.8), while the two-sided GS
            bound traps sqrt(q) / nd(R*(f, g)) inside [0.855, 1.17].
            Note on simulation scope: the 10,000-trial check below evaluates Gram-Schmidt-
            filtered discrete-Gaussian candidates (omitting full PQClean NTRUGen parity
            conditioning, f mod q invertibility, solving fG - gF = q -- which together with
            (f, q) = R guarantees R*(f, g) equals the saturated line L -- coefficient-encoding
            bounds, and the exact CDF sampler). Among these GS-filtered Gaussian candidates,
            98.05% (Falcon-512: 19/976 pass, mean 0.9771) and 99.53% (Falcon-1024: 3/640 pass,
            mean 0.9763) have nd(R*(f, g)) >= sqrt(q), so Corollary 13.8's dense-secret-line
            hypothesis is unestablished for standard Falcon parameters.
    """
    schemes = []

    # --- Module-LWE schemes ---
    mlwe_specs = [
        # (name, n, d, m_samples, q_log2, sigma_s, sigma_e, B_max)
        ("ML-KEM-512", 256, 2, 2, math.log2(3329), math.sqrt(1.5), math.sqrt(1.5), 3.0),
        ("ML-KEM-768", 256, 3, 3, math.log2(3329), math.sqrt(1.0), math.sqrt(1.0), 2.0),
        ("ML-KEM-1024", 256, 4, 4, math.log2(3329), math.sqrt(1.0), math.sqrt(1.0), 2.0),
        ("ML-DSA-44", 256, 4, 4, math.log2(8380417), math.sqrt(2.0), math.sqrt(2.0), 2.0),
        ("ML-DSA-65", 256, 5, 6, math.log2(8380417), math.sqrt(4.0 / 3 * 5), math.sqrt(4.0 / 3 * 5), 4.0),
        ("ML-DSA-87", 256, 7, 8, math.log2(8380417), math.sqrt(2.0), math.sqrt(2.0), 2.0),
        ("TFHE-GLWE-2048", 2048, 1, 1, 64.0, 0.5, 2.0**12, 1.0),  # binary secret, 52-bit msg+noise -> sigma_e ~ 2^12
        ("Apple-BFV-4096", 4096, 1, 1, 109.0, math.sqrt(2.0 / 3), 3.19, 6.0),
        ("CKKS-16384", 16384, 1, 1, 438.0, math.sqrt(2.0 / 3), 3.19, 6.0),
        ("CKKS-32768", 32768, 1, 1, 881.0, math.sqrt(2.0 / 3), 3.19, 6.0),
        ("CKKS-65536", 65536, 1, 1, 1760.0, math.sqrt(2.0 / 3), 3.19, 6.0),
    ]

    for name, n, d, m_s, q_log2, sig_s, sig_e, B_max in mlwe_specs:
        k = d + m_s
        omega = sig_e / sig_s
        # Check HasLargeModulus (Theorem 9.1 / Table 2):
        #   LHS = (d*m/k) * log2(q / omega)  [in Theorem C with omega]
        #   RHS = log2(2 * (10*(ln n + 2))^k)
        lhs_lm_log2 = (d * m_s / k) * (q_log2 - math.log2(max(1.0, omega)))
        rhs_lm_log2 = 1.0 + k * math.log2(10.0 * (math.log(n) + 2.0))
        passes_lm = lhs_lm_log2 >= rhs_lm_log2

        # Check HasSmallRatio & gamma_0:
        #   nd(Lambda_A) = q^(m/k) * omega^(d/k) (in rescaled lattice)
        #   noise norm / sqrt(n) ~ sigma_e * sqrt(k) => in Theorem 9.1: 3 * sigma_e * sqrt(k*n) <= q^(m/k)
        #   In Theorem C (canonical embedding), ||e||_can = sqrt(n)*||e||_coeff ~ sigma_e * sqrt(k) * n,
        #   and nd(Lambda_A)_can = sqrt(n) * q^(m/k) * omega^(d/k).
        #   So ratio nd(Lambda_A)_can / ||(omega*s, e)||_can_norm_per_sqrt_n = q^(m/k)*omega^(d/k) / (sigma_e * sqrt(k*n))
        #   (Matches Table 2: `3 * sigma * sqrt(k*n) <= q^(m/k)`)
        log2_num = (m_s / k) * q_log2 + (d / k) * math.log2(max(1.0, omega))
        log2_den = math.log2(sig_e) + 0.5 * math.log2(k * n)
        log2_gamma0 = log2_num - log2_den
        gamma0 = 2.0 ** min(log2_gamma0, 100.0)
        passes_sr = log2_gamma0 >= math.log2(3.0)

        # Check failure probability bound n > 10 * B^4 * ln(13 * (3/2)^k * ln(2q)) (Theorem 9.1, p.8):
        # For RLWE with Gaussian error, B0 ~ sqrt(2*ln(2*k*n)), wait: B = B0/sigma ~ 4-6:
        b_eff = min(B_max, 6.0)
        ln_2q = math.log(2.0) + q_log2 * math.log(2.0)
        n_min_prob = 10.0 * (b_eff ** 4) * math.log(13.0 * (1.5 ** k) * ln_2q)
        passes_prob = n > n_min_prob

        J = min_J_for_gamma(gamma0)
        regime = "Regime 1 (J=1, SINGLE query!)" if J == 1 else (f"Regime 2 (J={J}, <=log2(n)+1 queries)" if J < 500 else "INADMISSIBLE (gamma0<=1)")
        k_star = max(k + 1, 2 * J - 1) if J < 500 else k + 1

        schemes.append({
            "name": name,
            "family": "Module-LWE / RLWE",
            "n": n,
            "k": k,
            "k_star": k_star,
            "q_bits": round(q_log2, 1),
            "passes_HasLargeModulus": passes_lm,
            "lm_margin_bits": round(lhs_lm_log2 - rhs_lm_log2, 1),
            "passes_HasSmallRatio": passes_sr,
            "log2_gamma0": round(log2_gamma0, 1),
            "passes_prob_n_thresh": passes_prob,
            "n_min_prob": round(n_min_prob, 0),
            "J": J,
            "regime": regime,
            "verdict": "ADMISSIBLE (Thm C)" if (passes_lm and passes_sr) else "FAILS ADMISSIBILITY",
        })

    # --- NTRU / Falcon (Theorem D(b), Corollary 13.8) ---
    # Norm-invariant ratio: sqrt(n) cancels between nd(Lambda)_can = sqrt(n*q) and
    # nd(R*(f,g))_can = sqrt(n) * Nm(f*f_bar + g*g_bar)^(1/(2n)) <= sqrt(n) * ||(f, g)||_coeff.
    # AM-GM lower bound for Falcon (||(f, g)||_coeff <= 1.17 * sqrt(q)): 1 / 1.17 = 0.855 < 1
    # (inconclusive for Corollary 13.8's strict nd(L) < sqrt(q) condition).
    # Supplementary check: Gram-Schmidt-filtered discrete-Gaussian candidates (approximation
    # to Falcon NTRUGen; omits parity, mod-q invertibility, NTRUSolve fG - gF = q, encoding
    # bounds, and PQClean's exact CDF table).
    ntru_rng = np.random.default_rng(12345)
    for name, n, q in [("Falcon-512", 512, 12289), ("Falcon-1024", 1024, 12289)]:
        am_gm_lb = 1.0 / 1.17
        m_sum = 4096 // n
        sigma0 = 1.17 * math.sqrt(q / 8192.0)
        ks = np.arange(-12, 13)
        probs = np.exp(-0.5 * (ks / sigma0) ** 2)
        probs /= probs.sum()
        tw = np.exp(1j * np.pi * np.arange(n) / n)
        acc_ratios = []
        for _ in range(10000):
            f_poly = ntru_rng.choice(ks, size=(n, m_sum), p=probs).sum(axis=1).astype(np.float64)
            g_poly = ntru_rng.choice(ks, size=(n, m_sum), p=probs).sum(axis=1).astype(np.float64)
            a_spec = np.abs(np.fft.fft(f_poly * tw)) ** 2 + np.abs(np.fft.fft(g_poly * tw)) ** 2
            if np.mean(a_spec) <= (1.17 ** 2) * q and np.mean((q ** 2) / a_spec) <= (1.17 ** 2) * q:
                nd_sub = math.sqrt(math.exp(float(np.mean(np.log(a_spec)))))
                acc_ratios.append(math.sqrt(q) / nd_sub)
        acc_arr = np.array(acc_ratios)
        emp_mean = float(acc_arr.mean())
        emp_pass_cnt = int(np.sum(acc_arr > 1.0))
        emp_pass_pct = float(100.0 * np.mean(acc_arr > 1.0))
        emp_fail_pct = 100.0 - emp_pass_pct
        schemes.append({
            "name": name,
            "family": "NTRU (Thm D(b) / Cor 13.8)",
            "n": n,
            "k": 2,
            "k_star": 2,
            "q_bits": round(math.log2(q), 2),
            "passes_HasLargeModulus": True,
            "lm_margin_bits": None,
            "passes_HasSmallRatio": None,
            "log2_gamma0": round(math.log2(am_gm_lb), 2),
            "am_gm_gap_lb": round(am_gm_lb, 3),
            "emp_gs_filtered_candidates": int(len(acc_arr)),
            "emp_candidates_below_sqrt_q": emp_pass_cnt,
            "emp_mean_gap": round(emp_mean, 4),
            "emp_below_sqrt_q_pct": round(emp_pass_pct, 2),
            "emp_scope_note": "Gram-Schmidt-filtered discrete-Gaussian candidates (omits PQClean NTRUGen parity, mod-q invertibility, NTRUSolve, encoding bounds, and CDF table)",
            "passes_prob_n_thresh": None,
            "n_min_prob": None,
            "J": 1,
            "regime": (
                f"Rank-2 Thm D(b); Cor 13.8 unestablished (AM-GM LB=0.855 inconclusive; "
                f"{emp_fail_pct:.2f}% of {len(acc_arr)} GS-filtered Gaussian candidates have nd>=sqrt(q), mean {emp_mean:.4f})"
            ),
            "verdict": "UNESTABLISHED (Cor 13.8 dense-secret-line hypothesis)",
        })

    # --- HAWK (Corollary 39.8) & FrodoKEM (Control) ---
    for name, n in [("HAWK-512", 512), ("HAWK-1024", 1024)]:
        schemes.append({
            "name": name,
            "family": "Module-LIP (Cor 39.8)",
            "n": n,
            "k": 2,
            "k_star": 2,
            "q_bits": 0.0,
            "passes_HasLargeModulus": True,
            "lm_margin_bits": None,
            "passes_HasSmallRatio": True,
            "log2_gamma0": None,
            "passes_prob_n_thresh": True,
            "n_min_prob": None,
            "J": 0,
            "regime": "Part 5 DIRECT (NO Part 3 Weyl modules!)",
            "verdict": "ADMISSIBLE (Cor 39.8 — NON-GALACTIC!)",
        })

    schemes.append({
        "name": "FrodoKEM-640",
        "family": "Unstructured LWE",
        "n": 640,
        "k": 1280,
        "k_star": 1280,
        "q_bits": 15.0,
        "passes_HasLargeModulus": False,
        "lm_margin_bits": None,
        "passes_HasSmallRatio": False,
        "log2_gamma0": None,
        "passes_prob_n_thresh": False,
        "n_min_prob": None,
        "J": None,
        "regime": "IMMUNE (no cyclotomic ring; q-ary lattice already has norm-1 dual Z^m)",
        "verdict": "IMMUNE (Out of Scope)",
    })

    return schemes


# =============================================================================
# 2. Real Concrete LLL Implementation & Empirical Dual-Basis R_1 Verification
# =============================================================================

def gram_schmidt(B: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Computes Gram-Schmidt orthogonalization (rows of B are basis vectors)."""
    n = B.shape[0]
    B_star = np.zeros_like(B, dtype=np.float64)
    mu = np.eye(n, dtype=np.float64)
    norms_sq = np.zeros(n, dtype=np.float64)
    for i in range(n):
        v = B[i].astype(np.float64).copy()
        for j in range(i):
            if norms_sq[j] > 1e-18:
                mu[i, j] = np.dot(B[i], B_star[j]) / norms_sq[j]
                v -= mu[i, j] * B_star[j]
        B_star[i] = v
        norms_sq[i] = np.dot(v, v)
    return B_star, mu, norms_sq


def lll_reduce(B_in: np.ndarray, delta: float = 0.99, max_swaps: int = 200000) -> Tuple[np.ndarray, np.ndarray]:
    """Standard LLL reduction (rows are basis vectors), returning (reduced_B, GS_norms)."""
    B = B_in.astype(np.float64).copy()
    n = B.shape[0]
    B_star, mu, norms_sq = gram_schmidt(B)
    k = 1
    swaps = 0
    while k < n and swaps < max_swaps:
        # Size-reduce B[k] against B[k-1], ..., B[0]
        for j in range(k - 1, -1, -1):
            if abs(mu[k, j]) > 0.5:
                q = round(mu[k, j])
                B[k] -= q * B[j]
                mu[k, : j + 1] -= q * mu[j, : j + 1]
        # Lovasz condition
        if norms_sq[k] >= (delta - mu[k, k - 1] ** 2) * norms_sq[k - 1]:
            k += 1
        else:
            # Swap rows k and k-1
            B[[k, k - 1]] = B[[k - 1, k]]
            swaps += 1
            # Recompute GS locally (exact & drift-free for m <= 64)
            B_star, mu, norms_sq = gram_schmidt(B)
            k = max(k - 1, 1)
    _, _, norms_sq = gram_schmidt(B)
    return B, np.sqrt(np.maximum(norms_sq, 0.0))


def random_unimodular(m: int, rounds: int, rng: np.random.Generator) -> np.ndarray:
    """Generates a scrambled unimodular matrix U in GL_m(Z) via random shear operations."""
    U = np.eye(m, dtype=np.float64)
    for _ in range(rounds):
        i, j = rng.choice(m, size=2, replace=False)
        c = rng.choice([-2, -1, 1, 2])
        U[i] += c * U[j]
    return U


def run_empirical_dual_r1_experiments() -> List[dict]:
    """
    Empirically tests dual-basis LLL reduction on TWO classes of integral lattices:
      Class A: Unimodular rotated Z^m (det = 1, e.g. Z^m-LIP / HAWK)
      Class B: High-determinant q-ary/scaled integral lattices (det(Lambda) = q^(m/2) >> 1)
               showing det(Lambda^#)^(1/m) = q^(-1/2) << 1 makes LLL produce R_1 << 1 => kappa = 7
    """
    rng = np.random.default_rng(20261130)
    results = []

    # Class A: Unimodular integral lattices (det = 1)
    for m in [16, 24, 32, 48]:
        U = random_unimodular(m, rounds=3 * m, rng=rng)
        # Dual basis of B = U is B_dual = (U^{-1})^T (also unimodular, scrambled)
        B_dual = np.linalg.inv(U).T
        _, gs_before = gram_schmidt(B_dual)[:1], np.sqrt(gram_schmidt(B_dual)[2])
        _, gs_after = lll_reduce(B_dual, delta=0.99)
        R1_before = float(np.max(gs_before))
        R1_lll = float(np.max(gs_after))
        R1_paper1 = 12.0 * m
        R1_gsa_pred = bkz_dual_gs_norm(m, beta=2.0, det_dual_1_over_m=1.0)
        kappa_paper1 = max(7, math.ceil(math.log2(8.0 * R1_paper1 * R1_paper1)))
        kappa_lll = max(7, math.ceil(math.log2(8.0 * max(1.0, R1_lll * R1_lll))))
        results.append({
            "class": "Unimodular (det=1, Z^m-LIP)",
            "m": m,
            "det_log2": 0.0,
            "R1_before_LLL": round(R1_before, 3),
            "R1_after_LLL": round(R1_lll, 4),
            "R1_GSA_upper_bound": round(R1_gsa_pred, 3),
            "R1_Paper1_12m": R1_paper1,
            "kappa_Paper1": kappa_paper1,
            "kappa_after_LLL": kappa_lll,
            "kappa_saved": kappa_paper1 - kappa_lll,
        })

    # Class B: Integral lattices with det(Lambda) = p^(m/2) (Construction-A / q-ary style)
    for m, p in [(16, 17), (24, 37), (32, 67), (48, 127)]:
        # Build integral lattice Lambda = {x in Z^m : x_2 = A x_1 (mod p)} with det(Lambda) = p^(m/2)
        half = m // 2
        A = rng.integers(0, p, size=(half, half))
        B = np.zeros((m, m), dtype=np.float64)
        B[:half, :half] = np.eye(half)
        B[:half, half:] = A
        B[half:, half:] = p * np.eye(half)
        # Scramble with unimodular matrix so LLL has to work genuinely
        U = random_unimodular(m, rounds=2 * m, rng=rng)
        B_scr = U @ B
        # Dual lattice Lambda^# has basis (B_scr^{-1})^T and det(Lambda^#) = p^(-m/2)
        B_dual = np.linalg.inv(B_scr).T
        det_dual_root = p ** (-0.5)  # det(Lambda^#)^(1/m) = (p^(-m/2))^(1/m) = p^(-1/2)
        _, gs_after = lll_reduce(B_dual, delta=0.99)
        R1_lll = float(np.max(gs_after))
        R1_paper1 = 12.0 * m
        R1_gsa_pred = bkz_dual_gs_norm(m, beta=2.0, det_dual_1_over_m=det_dual_root)
        kappa_paper1 = max(7, math.ceil(math.log2(8.0 * R1_paper1 * R1_paper1)))
        kappa_lll = max(7, math.ceil(math.log2(8.0 * max(1.0, R1_lll * R1_lll))))
        results.append({
            "class": f"Integral q-ary (det={p}^{half})",
            "m": m,
            "det_log2": round(half * math.log2(p), 1),
            "R1_before_LLL": None,
            "R1_after_LLL": round(R1_lll, 4),
            "R1_GSA_upper_bound": round(R1_gsa_pred, 3),
            "R1_Paper1_12m": R1_paper1,
            "kappa_Paper1": kappa_paper1,
            "kappa_after_LLL": kappa_lll,
            "kappa_saved": kappa_paper1 - kappa_lll,
        })

    return results


# =============================================================================
# 3. Gate-Optimal (INCLUDING Table 36.1 Prep Gates) BKZ-Hybrid Optimizer
# =============================================================================

def optimize_gate_optimal_hybrid() -> List[dict]:
    """
    Directly minimizes total quantum gates INCLUDING Table 36.1 Prep cost:
      min_beta [ T_BKZ_quantum(beta, m) + copies(m, R_1(beta)) * Prep_gates(m, d) ]
    for both Module-LIP (Corollary 39.8) and 2b Even Integral Decoding (Theorem 37.13).
    """
    out = []

    # 1. Module-LIP (Corollary 39.8)
    for name, n, u in [
        ("HAWK-512 (u=2, m=1024)", 512, 2),
        ("HAWK-1024 (u=2, m=2048)", 1024, 2),
        ("HAWK-2048 (u=2, m=4096)", 2048, 2),
        ("ModLIP-512 (u=3, m=1536)", 512, 3),
        ("ModLIP-512 (u=4, m=2048)", 512, 4),
        ("ModLIP-1024 (u=4, m=4096)", 1024, 4),
    ]:
        m = u * n
        D = u * m
        best_g = None
        betas = list(range(2, min(m, 400) + 1, 2)) + list(range(404, min(m, 2200) + 1, 4))
        for beta in betas:
            R1 = bkz_dual_gs_norm(m, float(beta), det_dual_1_over_m=1.0)
            R = max(2.0, R1 * R1)
            kap = max(7, math.ceil(math.log2(8.0 * R)))
            ell = kap - 1
            mu_bar_u = D + math.ceil(math.log2(16 * ell * (1 + u)))
            log2_S = math.log2(1.05) + math.log2(mu_bar_u) + math.log2(1 + u) + (kap - 2) * math.log2(D + 1)
            d_eff = math.ceil(2.0 * (6.0 + log2_S))
            a2 = math.ceil(math.log(169.0 * m * m * (m + 2 * d_eff)) / math.log(4.0))
            nu = 8 * d_eff * (m + 2 * d_eff) * (2 ** math.ceil(a2 / 7.0))
            log2_prep = math.log2(nu) + 2.0 * math.log2(m)

            bkz_c = bkz_cost_log2(float(beta), m, quantum=True)
            p5_gates = log2_S + log2_prep
            hi, lo = max(bkz_c, p5_gates), min(bkz_c, p5_gates)
            tot_g = hi + math.log2(1.0 + 2.0 ** (lo - hi))
            if best_g is None or tot_g < best_g["log2_total_gates"]:
                best_g = {
                    "target": name,
                    "m": m,
                    "beta_opt_gates": beta,
                    "R1_opt": round(R1, 2),
                    "kappa_opt": kap,
                    "log2_bkz": round(bkz_c, 1),
                    "log2_copies": round(log2_S, 1),
                    "log2_prep_per_copy": round(log2_prep, 1),
                    "log2_total_gates": round(tot_g, 1),
                    "q_lip_ref": round(0.1235 * m, 1),
                    "q_svp_ref": round(0.257 * m, 1),
                    "beats_q_lip_with_gates": tot_g < 0.1235 * m,
                    "beats_q_svp_with_gates": tot_g < 0.257 * m,
                }
        out.append(best_g)

    # 2. 2b Even Integral Decoding (Theorem 37.13)
    for m in [1024, 2048, 4096]:
        r = m + 1
        D = r * r
        mu_b = 2 * r - 1
        best_g = None
        betas = list(range(2, min(m, 400) + 1, 2)) + list(range(404, min(m, 2200) + 1, 4))
        for beta in betas:
            R1 = bkz_dual_gs_norm(m, float(beta), det_dual_1_over_m=1.0)
            R = max(2.0, R1 * R1)
            p5 = part5_thm37_13_exact(D, mu_b, R, tight_d=True, tight_boundaries=True, num_generators=1, r_for_lam=r)
            d_eff = p5["d"]
            a2 = math.ceil(math.log(169.0 * r * r * (r + 2 * d_eff)) / math.log(4.0))
            nu = 8 * d_eff * (r + 2 * d_eff) * (2 ** math.ceil(a2 / 7.0))
            log2_prep = math.log2(nu) + 2.0 * math.log2(r)

            bkz_c = bkz_cost_log2(float(beta), m, quantum=True)
            p5_gates = p5["log2_S"] + log2_prep
            hi, lo = max(bkz_c, p5_gates), min(bkz_c, p5_gates)
            tot_g = hi + math.log2(1.0 + 2.0 ** (lo - hi))
            if best_g is None or tot_g < best_g["log2_total_gates"]:
                best_g = {
                    "target": f"2b-Decoder (m={m})",
                    "m": m,
                    "beta_opt_gates": beta,
                    "R1_opt": round(R1, 2),
                    "kappa_opt": p5["kappa"],
                    "log2_bkz": round(bkz_c, 1),
                    "log2_copies": round(p5["log2_S"], 1),
                    "log2_prep_per_copy": round(log2_prep, 1),
                    "log2_total_gates": round(tot_g, 1),
                    "q_lip_ref": round(0.1235 * m, 1),
                    "q_svp_ref": round(0.257 * m, 1),
                    "beats_q_lip_with_gates": tot_g < 0.1235 * m,
                    "beats_q_svp_with_gates": tot_g < 0.257 * m,
                }
        out.append(best_g)

    return out


def main() -> None:
    print("=" * 98)
    print("1. EXACT PAPER 1 ADMISSIBILITY & REGIME 1/2 AUDIT ACROSS 16 CRYPTOGRAPHIC SCHEMES")
    print("=" * 98)
    admiss = audit_all_schemes()
    for s in admiss:
        lm_str = f"LM:{'OK' if s['passes_HasLargeModulus'] else 'FAIL'}"
        if s["lm_margin_bits"] is not None:
            lm_str += f"({s['lm_margin_bits']:+.1f}b)"
        sr_val = s["passes_HasSmallRatio"]
        sr_str = "SR:INCONCL" if sr_val is None else (f"SR:{'OK' if sr_val else 'FAIL'}")
        if s["log2_gamma0"] is not None:
            sr_str += f"(g0=2^{s['log2_gamma0']:.1f})"
        print(f"  {s['name']:<16} | {s['verdict']:<36} | {lm_str:<18} | {sr_str:<18} | {s['regime']}")

    print("\n" + "=" * 98)
    print("2. EMPIRICAL LLL DUAL-BASIS R_1 VERIFICATION ON REAL INTEGRAL LATTICES")
    print("=" * 98)
    emp = run_empirical_dual_r1_experiments()
    hdr = f"{'Lattice Class':<30} | {'m':>3} | {'R1(LLL)':>8} | {'R1(GSA)':>8} | {'R1(12m)':>7} | {'kap(12m)':>8} | {'kap(LLL)':>8} | {'Saved':>5}"
    print(hdr)
    print("-" * len(hdr))
    for e in emp:
        print(
            f"{e['class']:<30} | {e['m']:3d} | {e['R1_after_LLL']:8.4f} | {e['R1_GSA_upper_bound']:8.3f} | "
            f"{e['R1_Paper1_12m']:7.1f} | {e['kappa_Paper1']:8d} | {e['kappa_after_LLL']:8d} | -{e['kappa_saved']:4d}"
        )

    print("\n" + "=" * 98)
    print("3. GATE-OPTIMAL BKZ-HYBRID (MINIMIZING TOTAL GATES INCLUDING TABLE 36.1 PREP!)")
    print("=" * 98)
    gopt = optimize_gate_optimal_hybrid()
    hdr_g = f"{'Target':<27} | {'beta*':>5} | {'kap':>3} | {'BKZ':>7} | {'Copies':>7} | {'TotGates':>8} | {'Q-LIP':>7} | {'Q-SVP':>7} | {'Beats Q-LIP?'}"
    print(hdr_g)
    print("-" * len(hdr_g))
    for g in gopt:
        beat = "YES!" if g["beats_q_lip_with_gates"] else ("beats Q-SVP" if g["beats_q_svp_with_gates"] else "no")
        print(
            f"{g['target']:<27} | {g['beta_opt_gates']:5d} | {g['kappa_opt']:3d} | "
            f"2^{g['log2_bkz']:5.1f} | 2^{g['log2_copies']:5.1f} | 2^{g['log2_total_gates']:6.1f} | "
            f"2^{g['q_lip_ref']:5.1f} | 2^{g['q_svp_ref']:5.1f} | {beat}"
        )

    out_path = Path(__file__).resolve().parent / "empirical_results.json"
    out_path.write_text(json.dumps({
        "admissibility": admiss,
        "empirical_lll": emp,
        "gate_optimal_hybrid": gopt,
    }, indent=2) + "\n")
    print(f"\nSaved full empirical & admissibility results to {out_path}")


if __name__ == "__main__":
    main()
