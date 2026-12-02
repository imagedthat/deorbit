# Deorbit: Architectural Audit and Bound Compression of Anthropic Paper 1

**Repository Audited:** `anthropics/formal-math` (`lattices/`, commit `487d55985d80f85f6b749248c513ec43eae38336`)  
**Lean 4 (`v4.34.1`) Formalization (`0` `sorry`, `leanchecker` OK):** [`lean_proofs/`](lean_proofs/README.md) ([`Part3Bounds.lean`](lean_proofs/Deorbit/Part3Bounds.lean), [`Phase1Prep.lean`](lean_proofs/Deorbit/Phase1Prep.lean), [`OrthogonalSubgroup.lean`](lean_proofs/Deorbit/OrthogonalSubgroup.lean), [`UnitaryAndSpecialUnitary.lean`](lean_proofs/Deorbit/UnitaryAndSpecialUnitary.lean), [`QuantumSearchAndSpace.lean`](lean_proofs/Deorbit/QuantumSearchAndSpace.lean))  
**Verification Suite:** [`run_all_verifications.py`](run_all_verifications.py), [`z3_part3_compressor.py`](compression_lab/z3_part3_compressor.py), [`phase1_prep_and_gates.py`](compression_lab/phase1_prep_and_gates.py), [`phase2_group_and_quantum_verifier.py`](compression_lab/phase2_group_and_quantum_verifier.py), [`phase3_shored_up_upgrades.py`](compression_lab/phase3_shored_up_upgrades.py), [`phase4_precommit_hardening.py`](compression_lab/phase4_precommit_hardening.py)  
**Part 5 Monograph (Phases 1 to 4, Lean-Verified and Hardened):** [`deorbit_report.md`](deorbit_report.md)

---

## 1. Executive Summary

Auditing the Lean 4 formalization and 283-page proof of Anthropic Paper 1 (*"Galactic quasi-polynomial quantum algorithms for integral and module lattices"*) exposes an architectural split between its two algorithmic tracks.

### Part 3 (Weyl-module canonical filtration) stays galactic after a $10^{10}\times$ exponent reduction
Part 3 targets Module-LWE, RLWE/FHE, and NTRU/Falcon through high-degree Weyl modules. Using five Z3 `UNSAT` reductions, exact partition-sum evaluation of `cLow`, optimal $\alpha^*$-splitting of the bootstrap tail, decoupled sketching (`LowRank.lean`), exact Weyl dimensions, cryptographic gap tolerance ($\eta = 1$), BKZ hybridization of `RankTwo`, and Part 5's $T_1(m) = m^{2\log_2 m}$, we cut the binary exponent $\log_2 T$ of Anthropic's Lean 4 formalization by **$2.9 \times 10^9\times$ to $1.4 \times 10^{10}\times$**. For `Falcon-512`, the bound drops from $2^{1.78 \times 10^{20}}$ to $2^{1.88 \times 10^{10}}$; for `Enterprise-CKKS-65536`, it drops from $2^{4.75 \times 10^{21}}$ to $2^{3.33 \times 10^{11}}$.

Constant-level tightening of Part 3 cannot reach cryptographic relevance. Even at Part 3's structural limit (`Stage 3b*`), `Falcon-512` still queries the integral-lattice sampler at rank $m \approx 2^{31{,}836}$ ($T \approx 2^{10^9}$ vs. Quantum BKZ $2^{110}$). Attacking `Falcon`, `ML-KEM`, `ML-DSA`, or `CKKS` via this approach would require replacing the degree-$D$ Weyl-module bootstrap altogether (or finding an $\mathcal{O}_N$ analogue of continued fractions or LLL, as noted in Remark 23.8).

### Part 1 and Part 5 (integral lattices, `2b` decoding, LIP, and Module-LIP) cross below exponential baselines
Part 1 and Part 5 do not use Weyl modules. They operate directly on the rank-$m$ integral lattice and yield immediate non-asymptotic reductions.

- **Pure proof compression (Phase 0, no BKZ, no new assumptions):** Tightening the error budget from $d = 2^9 \lambda^2$ to $\lceil 2\log_2(64 S)\rceil$, replacing `Theorem 37.13`'s loose $2(D+1)^8$ boundary overhead with the Step 3 count $2(\mu_c+1)^2 \cdot (\mu_b+1)^2(\mu_c+1)(D+1)$, and replacing $\ell(1+\ell D)$ with exact generator rank (`1` for `2b` decoding, `u` for `Corollary 39.8` Module-LIP) reduces Anthropic's Part 5 `2b` decoder at $m = 1024$ by 185 bits ($2^{622.3} \to 2^{437.8}$, vs. Part 1's $2^{840.1}$) and `Corollary 39.8` (`HAWK-1024`) by 93 bits ($2^{478.5} \to 2^{385.7}$).
- **Phases 1 to 3 (compiled Clifford+T gates and minimal congruence subgroups; full benchmarks in [`deorbit_report.md`](deorbit_report.md) with symmetric `+20.0b` quantum and `+16.4b` classical `[BDGL16]` sieving overheads):**
  - **Module-LIP (`Corollary 39.8` and `Theorem 31.5` via $\mathcal{SU}^\pm_\kappa(\mathfrak{e})$ of layer width $\frac{(u^2-1)n}{2}$ and determinant-free $\mathcal{U}_\kappa(\mathfrak{e})$):** On `HAWK-1024` ($u = 2, m = 2048$, layer width $4n \to \frac{3}{2}n$), concrete T-gates drop from $2^{598.4}$ to **$2^{250.2}$** ($\beta^* = 824 < 933$; low-qubit mode $2^{255.0}$ gates on $2^{38.4}$ logical qubits; zero-QRAM classical-BKZ hybrid $2^{261.1}$ gates). This beats generic half-dimension QRAM `Q-LIP` (`[DvW22]`+`[HKKL26]`, $2^{272.9}$) by 22.7 bits (11.8 bits with zero QRAM), generic `C-LIP` (`[DvW22]`+`[BDGL16]`, $2^{315.4}$) by 65.2 bits, and concrete `Q-SVP` ($2^{546.3}$) by 296.1 bits. For rank-2 $\mathrm{SL}_2$ `HAWK`, `[SW26]` provides a faster classical reduction to dimension $n/2+1$ uSVP; for rank-4 standard Hermitian $\mathbb{Z}[\zeta_{2n}]^4$, `[LJP26]` reduces to dimension $3n/2+1$ $\sqrt{2}$-SVP ($2^{209.9}$ QRAM at `ModLIP-512`, faster than our $2^{267.8}$, and $2^{399.5}$ QRAM / $2^{465.2}$ classical at `ModLIP-1024`, which our $2^{371.1}$ `Q-Hyb` and $2^{384.5}$ `Zero-QRAM` beat by 28.4 bits quantum and 80.7 bits classical). On general non-orthonormal `Theorem 31.5` Module-LIP ($m = 2048$), neither `[SW26]`, `[LJP26]`, nor `[DvW22]` applies, and Deorbit reaches $2^{369.7}$ vs. `Q-SVP` $2^{546.3}$.
  - **Bounded Distance Decoding (`2b`-BDD via `Proposition 38.1(a)` and $\mathcal{O}_\kappa(G)$ shrinking $14m^2 \to 5m^2$):** In forward polynomial-space sequential-$q$ mode (`Definition 32.1` mid-circuit reset valid, including `Proposition 38.1`'s $\lceil\frac{1}{2}\log_2(2q)\rceil$ union-bound factor), circuits require **$2^{253.1}$ T-gates on $2^{44.8}$ qubits** at $m = 1024$ ($\beta^* = 832$, 30.1 bits below concrete `Q-SVP/BDD` at $2^{283.2}$) and **$2^{440.0}$ T-gates** ($2^{460.1}$ zero QRAM at $\beta^* = 1448$) on $2^{55.5}$ to $2^{55.8}$ qubits at $m = 4096$ (85.9 bits below generic `Q-LIP` at $2^{525.9}$ and 632.7 bits below `Q-SVP/BDD` at $2^{1072.7}$). Coherent Grover-$\sqrt{q}$ (`Theorem P3.1`) saves 4.9 to 7.1 additional bits ($2^{246.0}$ at $m = 1024$; $2^{435.1}$ at $m = 4096$ with `c_mod = 3.0`, $2^{440.0}$ with `c_mod = 4.0`) in `Theorem 38.3(c)`'s coherent-space regime.
  - **Track A (analytical worst-case estimates, no lattice-reduction heuristics):** Using Paper 1's provable $R_1 = 12 m$ (`Theorem 38.3(a)`), our Phase 1 to 3 circuits reduce analytical worst-case compiled gate estimates by **171.6 to 228.7 bits** (`HAWK-2048`: $2^{665.4} \to \mathbf{2^{476.0}}$, beating generic heuristic QRAM $\mathbb{Z}^m$-LIP at $2^{525.9}$ by 49.9 bits without lattice heuristics).
- **High-determinant collapse on balanced $q$-ary lattices (empirically verified):** For balanced (GSA-regular) integral lattices such as standard $q$-ary lattices with $\log_2 \det(\Lambda) \gtrsim 0.0625\, m^2$, polynomial-time classical LLL on $\Lambda^\#$ reaches $R_1 < 1$ and collapses Part 5's lifting modulus to the floor $\kappa = 7$ (note that unbalanced direct sums such as $\mathbb{Z}^{m-1} \oplus M\mathbb{Z}$ retain unit-norm dual directions regardless of covolume). We verified this across $q$-ary integral lattices in dimensions $m = 16$ to $48$.

---

## 2. Architecture Extracted from `anthropics/formal-math`

Informal summaries often describe Paper 1 as a single recursive $n \to n/2$ module-branching algorithm. In the Lean 4 formalization, the proof is a three-layer stack paired with Parts 4 and 5:

| Layer | Paper Sections | Core Lean Files | What It Solves | Exact Printed / Lean Complexity |
| :--- | :--- | :--- | :--- | :--- |
| **Part 1** | §§1–8 | [`PartOne.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartOne.lean), [`Lifting.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDetails/P01/Lifting.lean) | Arbitrary integral lattice dual Gaussian sampling ($s \ge O(\sqrt{m})$), BDD to dist $1/2$, $\mathbb{Z}^m$-LIP (`Thm 1.1`), unimodular summands | $T(m,\beta) = m^{4\log_2 m + 4\log_2\log_2(4m)}\beta^C$; **$2^{840}$ copies** at $m=1024$ (`Lifting.lean:61-79`, PDF §8 p.40) |
| **Part 5** | §§31–42 | [`PartFive.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean), [`Stabilizers.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDetails/P01/Stabilizers.lean), [`Chains.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDetails/P01/Chains.lean) | 2-bit lifting (`Thm 37.13`) on $2G$ even forms (`Cor 38.4`), poly-space decoding (`Thm 38.3`), Ideal-SVP (`Thm 38.5`), Module-LIP (`Thm 31.5`, `Cor 39.8`), Barnes-Wall (`Thm 31.7`) | $T_k(m,\beta) = (k_2 m)^{2\log_2 m}\beta^C$ with $k_2=1$ for $2G$; **$2^{551}$ copies** ($2^{635}$ bound) at $m=1024$ (PDF §31.5 p.200); **$(um)^{2\log_2 m}\beta^C$** for `Cor 39.8` |
| **Part 3** | §§14–25 | [`Constants.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/P01/Constants.lean), [`Boot/Params.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/P01/Boot/Params.lean), [`Boot/Slack.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/P01/Boot/Slack.lean), [`LowRank.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/P01/DescentSetup/LowRank.lean) | Harder-Narasimhan canonical filtration of rank-$\delta$ Hermitian bundles over $\mathcal{O}_N = \mathbb{Z}[\zeta_{4N}]^+$ via Weyl modules $L_{D\omega_g}(U)$ and `RankTwo_N` tower induction | $m_{\text{sampler}} = N(2D+1)^{\delta(\delta-1)/2}$ with `CM = 27,700,000` (`Boot/Params.lean:194`); printed lower bound $m_{\text{sampler}} > n^{52k^2}$ (PDF Remark 23.9 p.154) |
| **Part 2** | §§9–13 | [`PartTwo.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean), [`Cases.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean) | Non-recursive reduction of Module-LWE (`Thm 9.1`, `Thm C`), NTRU/Falcon (`Thm D(b)`), Module-SIS (`Thm D(a)`), and SVP/SIVP/CVP (`Thm B`) to $\le \log_2 n + 1$ filtration queries (1 query when $\gamma_0 > 2$, `Cor 11.15`) | $2^{C(k_*^2 \log n + k_*^4)^2}\beta^C$ via wrapper $m_* = \lceil (2n)^{C k_*^2} 2^{C k_*^4} \rceil$ (PDF Table 2 p.7) |

---

## 3. Paper 1 Admissibility and Regime Audit (16 Schemes)

Computed directly from [`PartTwo.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean) (`HasLargeModulus`, `HasSmallRatio`, `v_J = (J+1)^{(J+1)/(2J)}/\sqrt{J}`, `Corollary 11.15`, `Theorem D(b)`) in [`empirical_lattice_lab.py`](compression_lab/empirical_lattice_lab.py):

| Scheme | Family | $(n, k, k_*)$ | $\log_2 q$ | `HasLargeModulus` | `HasSmallRatio` ($\gamma_0$) | Regime / Query Count | Paper 1 Verdict |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| **ML-KEM-512** | Module-LWE | $(256, 4, 5)$ | 11.7 | **FAIL** ($-14.2$ b) | **FAIL** ($2^{0.6}$) | Regime 2 ($J=3$, $\le 9$ queries) | Inadmissible at $n=256$ (`Cases.lean` needs $n \ge 2^{29}$) |
| **ML-KEM-768** | Module-LWE | $(256, 6, 7)$ | 11.7 | **FAIL** ($-20.9$ b) | **FAIL** ($2^{0.6}$) | Regime 2 ($J=3$, $\le 9$ queries) | Inadmissible at $n=256$ |
| **ML-KEM-1024** | Module-LWE | $(256, 8, 11)$ | 11.7 | **FAIL** ($-27.5$ b) | **FAIL** ($2^{0.4}$) | Regime 2 ($J=6$, $\le 9$ queries) | Inadmissible at $n=256$ |
| **ML-DSA-44** | Module-LWE | $(256, 8, 9)$ | 23.0 | **FAIL** ($-4.9$ b) | **PASS** ($2^{5.5}$) | **Regime 1 ($J=1$, 1 query)** | Fails `HasLargeModulus` by 4.9 bits |
| **ML-DSA-65** | Module-LWE | $(256, 11, 12)$ | 23.0 | **FAIL** ($-6.9$ b) | **PASS** ($2^{5.4}$) | **Regime 1 ($J=1$, 1 query)** | Fails `HasLargeModulus` by 6.9 bits |
| **ML-DSA-87** | Module-LWE | $(256, 15, 16)$ | 23.0 | **FAIL** ($-8.7$ b) | **PASS** ($2^{5.8}$) | **Regime 1 ($J=1$, 1 query)** | Fails `HasLargeModulus` by 8.7 bits |
| **TFHE-GLWE-2048** | RLWE (FHE) | $(2048, 2, 3)$ | 64.0 | **PASS** ($+11.3$ b) | **PASS** ($2^{20.5}$) | **Regime 1 ($J=1$, 1 query)** | **ADMISSIBLE (`Thm C`)** |
| **Apple-BFV-4096** | RLWE (FHE) | $(4096, 2, 3)$ | 109.0 | **PASS** ($+39.1$ b) | **PASS** ($2^{47.3}$) | **Regime 1 ($J=1$, 1 query)** | **ADMISSIBLE (`Thm C`)** |
| **CKKS-16384** | Word-wise FHE | $(16384, 2, 3)$ | 438.0 | **PASS** ($+203.3$ b) | **PASS** ($2^{210.8}$) | **Regime 1 ($J=1$, 1 query)** | **ADMISSIBLE (`Thm C`)** |
| **CKKS-32768** | Word-wise FHE | $(32768, 2, 3)$ | 881.0 | **PASS** ($+424.6$ b) | **PASS** ($2^{431.8}$) | **Regime 1 ($J=1$, 1 query)** | **ADMISSIBLE (`Thm C`)** |
| **CKKS-65536** | Word-wise FHE | $(65536, 2, 3)$ | 1760.0 | **PASS** ($+864.0$ b) | **PASS** ($2^{870.8}$) | **Regime 1 ($J=1$, 1 query)** | **ADMISSIBLE (`Thm C`)** |
| **Falcon-512** | NTRU (`Thm D(b)` / `Cor 13.8`) | $(512, 2, 2)$ | 13.59 | N/A | **INCONCLUSIVE** ($0.855$ AM-GM LB) | Rank-2 `Thm D(b)`; `Cor 13.8` unestablished ($98.05\%$ of $976$ GS-filtered Gaussian candidates have $\mathrm{nd} \ge \sqrt{q}$; mean $0.9771$) | **UNESTABLISHED** (`Cor 13.8` dense-line hypothesis) |
| **Falcon-1024** | NTRU (`Thm D(b)` / `Cor 13.8`) | $(1024, 2, 2)$ | 13.59 | N/A | **INCONCLUSIVE** ($0.855$ AM-GM LB) | Rank-2 `Thm D(b)`; `Cor 13.8` unestablished ($99.53\%$ of $640$ GS-filtered Gaussian candidates have $\mathrm{nd} \ge \sqrt{q}$; mean $0.9763$) | **UNESTABLISHED** (`Cor 13.8` dense-line hypothesis) |
| **HAWK-512** | Module-LIP | $(512, 2, 2)$ | N/A | N/A | N/A | **Part 5 direct (no Part 3)** | **ADMISSIBLE (`Cor 39.8`, non-galactic)** |
| **HAWK-1024** | Module-LIP | $(1024, 2, 2)$ | N/A | N/A | N/A | **Part 5 direct (no Part 3)** | **ADMISSIBLE (`Cor 39.8`, non-galactic)** |
| **FrodoKEM-640** | Unstructured LWE | $(640, 1280, \text{N/A})$ | 15.0 | **FAIL** | **FAIL** | Out of scope ($\mathbb{Z}^m \subseteq \Lambda^\#$) | **IMMUNE** |

Word-wise FHE (`BFV`, `CKKS`, `TFHE`) satisfies Paper 1's hypotheses in Regime 1, requiring a single filtration query of rank $k_* = 3$. By contrast, `ML-KEM` and `ML-DSA` fail `HasLargeModulus`. For `Falcon-512` and `Falcon-1024`, `Theorem D(b)` applies to any rank-2 module lattice without a dense-line promise, but **Corollary 13.8's dense-secret-line hypothesis** ($\mathrm{nd}(L) < \sqrt{q}$, which guarantees recovery of the secret key's line) is **not established**: both $\mathrm{nd}(\Lambda_{\mathrm{NTRU}})$ and $\mathrm{nd}(R(f,g))$ scale by $|\Delta_K|^{1/(2n)} = \sqrt{n}$ in the canonical embedding, so $\sqrt{n}$ cancels and the AM-GM lower bound is $1 / 1.17 = 0.855 < 1$ (inconclusive). Falcon's two-sided $1.17\sqrt{q}$ Gram-Schmidt check traps $\sqrt{q}/\mathrm{nd}(R(f,g))$ inside $[0.855, 1.17]$. As a supplementary numerical check, `empirical_lattice_lab.py` evaluates 10,000 **Gram-Schmidt-filtered discrete-Gaussian candidates** (an approximation to Falcon `NTRUGen` that omits PQClean's parity conditioning, $f \bmod q$ invertibility, solving $fG - gF = q$ (which, together with $(f, q) = R$, equates $R(f,g)$ to the saturated line $L$), coefficient-encoding bounds, and exact CDF table); among those filtered candidates, $98.05\%$ (`Falcon-512`, 19 of 976 below $\sqrt{q}$, mean gap $0.9771$) and $99.53\%$ (`Falcon-1024`, 3 of 640 below $\sqrt{q}$, mean gap $0.9763$) have $\mathrm{nd}(R(f,g)) \ge \sqrt{q}$. Meanwhile `HAWK` bypasses Part 3 and lands directly in Part 5 (`Corollary 39.8`). *(Correction: an earlier revision omitted the $\sqrt{n}$ discriminant factor on $\mathrm{nd}(L)_{\mathrm{can}}$ in `empirical_lattice_lab.py`; credit to Nick Sullivan for catching it.)*

---

## 4. Track 1: Z3-Verified Compression of Part 3

### 4.1 Sources of Slack in `proof/QL/P01/`

Every constant driving Paper 1's formalized Part 3 bound comes from [`Constants.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/P01/Constants.lean), [`Boot/Params.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/P01/Boot/Params.lean), [`Approx/Output.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/P01/Approx/Output.lean), and [`Exact/Numbers.lean`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/P01/Exact/Numbers.lean):

| Constant | Lean Source | Value | Root Cause of Slack |
| :--- | :--- | :---: | :--- |
| `Cz` | `Square/Root.lean:150` | `6` | Bounded $1 + 2l \le (1+l)^2$ (squaring exponent) instead of $2(1+l)$ |
| `Cc` | `Boot/Params.lean:25` | `38` | Used one constant for both $1$ and $\ln l$, dividing by $(1-\ln 2)/2 = 0.1534$ |
| `Ca` | `Constants.lean:66` | $2^{880}$ | $2\exp(1 + 16 C_c)$ from `RankTwo/Up.lean:193` calling `Approx` at $\delta = 4$ |
| `cLow(δ)` | `Three/Maps.lean:302` | $2^{10 \delta^2}$ | Loose bound on $\sum_{\lvert\alpha\rvert<e_*} 2^t \binom{t+e}{t}^2$; $2^{122.6}\times$ loose at $\delta=4$ and $2^{497.6}\times$ loose at $\delta=8$ |
| `CTheta` | `Constants.lean:100` | `182` | Coupled $n_s = \Theta^{1/4}$ (squaring $\Theta$ from $n_s^2 \to n_s^4$), `two_pow_le 15` instead of `4`, and absorbed $a_0 = 2^{880}$ into $\Delta^{180}$ |
| `CQ` | `Constants.lean:157` | `4,004` | $22 \cdot C_\Theta$ |
| **`CM`** | `Boot/Params.lean:194` | **`27,700,000`** | `172×` cross-multiplication: multiplied $B = 32 C_c + 160 = 1376$ by $(1 + C_Q) = 4005$, even though `small_le` and `two_mul_rpow_le` are decoupled |
| `CD, CR, CA` | `Output.lean`, `Numbers.lean` | $4\times 10^7 \to 4.35\times 10^{10}$ | $1088\times$ asymptotic wrapper inflation around `CM` |

### 4.2 Five Stage-1 Reductions Proved via Z3 (`UNSAT`)

Executed in [`z3_part3_compressor.py`](compression_lab/z3_part3_compressor.py), all five return `z3.unsat` over the reals:

1. **`1A_root_1_plus_2l_no_squaring` (`UNSAT`):** For all $l \ge 1$, $1 + 2l \le 2(1+l)$. This halves the $\ln(1+2l)$ slope in `Square/Root.lean` (`Cz: 6 -> 3.0` universally, `1.5` at $\delta = 2$).
2. **`1B_split_c_function` (`UNSAT`):** Splitting $c(l) = 4\vartheta_0(N) + \delta^2(c_0 + c_1 \ln l)$ satisfies bootstrap inequality `(16.2)` with $c_1 = 2 C_z$ and $c_0 = 3 + 4 C_z \ln 2 + 2 z_0$. This holds at $(c_0, c_1) = (20, 12)$ for $C_z = 6$ and $(16, 6)$ for $C_z = 3$, replacing Lean's $C_c = 38$.
3. **`1C_decouple_and_optimal_alpha_slack` (`UNSAT`):** For any split $\alpha \in (0, 1/8)$ in `Boot/Slack.lean:153-166`, $\ln M \ge \max(S_{\max}/\alpha,\; (c_Q + 2 + \ln 4)/(1/4 - 2\alpha))$ simultaneously yields `small_le`, geometric ratio $\le 1/2$, and `two_mul_rpow_le`. Setting $\alpha^* = \frac{S_{\max}/4}{c_Q + 2 + \ln 4 + 2 S_{\max}}$ eliminates the $172\times$ `B * CQ` cross-multiplication and cuts the $c_Q$ coefficient from $8 c_Q$ to $4 c_Q + 8 S_{\max} + 13.54$.
4. **`1D_decouple_nsketch_and_i0` (`UNSAT`):** Decoupling $n_s$ from $\Theta^{1/4}$ in `LowRank.lean:257-327` with $2^i \ge 34 c_* R$ and $\Theta \ge 6 i n_s^2 + 1$ satisfies `normLe_rest` and `traceCond`. This lowers $\Theta$ from $O(n_s^4)$ to $O(i n_s^2)$.
5. **`1E_direct_large_e_tail` (`UNSAT`):** The direct tail inequality $A_* M^{1/4}/(4\delta_0) \ge (1+2\delta^2)\ln D + \ln\delta_0 + 2c(D) + c_\phi/2 + c_Q + 2 + \ln 2$ removes the $\ln M \ge 4096$ floor.

Evaluating the exact combinatorial sum in `Square/Alpha.lean:98` (`sum_low_le`) quantifies the slack in `cLow(δ) = 2^{10 δ²}`:

| $\delta$ | Worst $g$ | Exact $c_*$ (`sum_low_le`) | Lean `cLow(δ)` | Slack in $c_*$ | Slack in $c_*^4$ (entering $\Theta$) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 2 | 1 | $2^{10.34}$ ($1{,}300$) | $2^{40}$ | $2^{29.66}\times$ | $2^{118.62}\times$ |
| 4 (`Falcon`) | 2 | $2^{37.42}$ | $2^{160}$ | $2^{122.58}\times$ | $2^{490.31}\times$ |
| 6 (`CKKS`/`BFV`) | 3 | $2^{81.50}$ | $2^{360}$ | $2^{278.50}\times$ | $2^{1113.99}\times$ |
| 8 (`ML-KEM-512`) | 4 | $2^{142.45}$ | $2^{640}$ | $2^{497.55}\times$ | $2^{1990.18}\times$ |
| 16 (`ML-KEM-1024`) | 8 | $2^{552.91}$ | $2^{2560}$ | $2^{2007.09}\times$ | $2^{8028.35}\times$ |

### 4.3 Multi-Stage Part 3 Compression and the Structural Wall

All entries below are verified to 80-digit precision (`mpmath`) against every `Boot` and `Descent` constraint. They report total quantum step count $T$ using Part 1's $m^{4\log_2 m}$ for Stage 0 and Part 5's `Corollary 38.4` $m^{2\log_2 m}$ for Stages 1 to 3. Note that the `Falcon-512` and `Falcon-1024` rows report Part 3's rank-2 `Theorem D(b)` canonical-filtration cost at $(\delta = 4, N = 256/512)$ (where $\eta \in [1/N, 1]$ is mathematically non-binding because `small_le` dominates `M` by $>60\times$), while `Corollary 13.8`'s dense-secret-line recovery hypothesis is unestablished for standard Falcon parameters (§3):

| Scheme ($\delta, N$) | Stage 0: Exact Lean 4 (`CM=27.7M`) | Stage 1: Z3 Universal Compression | Stage 2: Cryptographic Gap $\eta = 1$ | Stage 3: BKZ-Hybrid `RankTwo` Cutoff | Stage 3b*: Structural Limit ($c_Q = 4\ln\Theta, R_1 = \sqrt{m}$) | Q-BKZ Baseline |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Falcon-512** ($4, 256$) | $2^{1.78 \times 10^{20}}$ | $2^{6.06 \times 10^{10}}$ (**$2.9\times 10^9\times$**) | $2^{6.06 \times 10^{10}}$ | $2^{1.88 \times 10^{10}}$ (**$9.4\times 10^9\times$**) | $2^{1.01 \times 10^9}$ | $2^{110}$ |
| **Falcon-1024** ($4, 512$) | $2^{1.96 \times 10^{20}}$ | $2^{6.17 \times 10^{10}}$ | $2^{6.17 \times 10^{10}}$ | $2^{1.89 \times 10^{10}}$ | $2^{1.02 \times 10^9}$ | $2^{237}$ |
| **TFHE-GLWE-2048** ($6, 1024$) | $2^{3.67 \times 10^{21}}$ | $2^{4.20 \times 10^{11}}$ | $2^{4.20 \times 10^{11}}$ | $2^{3.30 \times 10^{11}}$ | $2^{2.03 \times 10^{10}}$ | $2^{118}$ |
| **Apple-BFV-4096** ($6, 2048$) | $2^{3.88 \times 10^{21}}$ | $2^{4.28 \times 10^{11}}$ | $2^{4.28 \times 10^{11}}$ | $2^{3.30 \times 10^{11}}$ | $2^{2.04 \times 10^{10}}$ | $2^{115}$ |
| **CKKS-16384** ($6, 8192$) | $2^{4.30 \times 10^{21}}$ | $2^{4.41 \times 10^{11}}$ | $2^{4.41 \times 10^{11}}$ | $2^{3.32 \times 10^{11}}$ | $2^{2.06 \times 10^{10}}$ | $2^{118}$ |
| **CKKS-65536** ($6, 32768$) | $2^{4.75 \times 10^{21}}$ | $2^{4.55 \times 10^{11}}$ (**$1.0\times 10^{10}\times$**) | $2^{4.55 \times 10^{11}}$ | $2^{3.33 \times 10^{11}}$ (**$1.4\times 10^{10}\times$**) | $2^{2.08 \times 10^{10}}$ | $2^{118}$ |
| **ML-KEM-512** ($8, 128$) | $2^{2.77 \times 10^{22}}$ | $2^{2.91 \times 10^{12}}$ | $2^{2.78 \times 10^{12}}$ | $2^{2.78 \times 10^{12}}$ | $2^{1.80 \times 10^{11}}$ | $2^{107}$ |
| **ML-KEM-1024** ($16, 128$) | $2^{6.53 \times 10^{24}}$ | $2^{5.87 \times 10^{14}}$ | $2^{5.80 \times 10^{14}}$ | $2^{5.80 \times 10^{14}}$ | $2^{4.09 \times 10^{13}}$ | $2^{232}$ |

Three constraints lock Part 3 into this wall on `Falcon-512`:
1. With exact $c_* = 2^{37.42}$ and decoupled $n_s$, matrix sketching (`Lemma 22.18`) requires $\Theta \ge 6 i_0 n_s^2 \propto c_*^4$, giving $\log_2 \Theta = 225$.
2. The bootstrap tail (`two_mul_rpow_le`) must beat $e^{-c_Q} = \Theta^{-22}$ with $M^{-1/4}$, forcing $\log_2 D \approx 88 \log_2 \Theta + \dots = 24{,}238$ (still $7{,}958$ even if $c_Q$ drops to $4\ln\Theta$).
3. The Weyl module $L_{D\omega_2}(U)$ at $\delta = 4$ has dimension $\sim D^4 / 12$, driving the integral-lattice sampler rank to $m_{\text{sampler}} = N \cdot \dim V_{D\omega_2} \approx 2^{96{,}956}$ ($2^{31{,}836}$ at Stage 3b*; Paper 1 Remark 23.9 already gives a lower bound of $m_{\text{sampler}} \ge 512^{208} = 2^{1{,}872}$).

Reaching the $2^{100}$ to $2^{300}$ regime for Part 3 requires an architectural change: either removing the sketching and $M^{-1/4}$ bootstrap so $D = O(\delta^2)$ instead of $\Theta^{O(1)}$, or constructing a canonical-filtration algorithm over $\mathcal{O}_N$ without degree-$D$ Weyl modules (Paper 1, Remark 23.8).

---

## 5. Track 2: Initial (Phase 0) Compression of Part 1 and Part 5

Part 1 and Part 5 act directly on the rank-$m$ integral lattice without Weyl-module inflation.

### 5.1 Four Phase-0 Reductions on Part 5

1. **`C1`: Tighter error-budget $d$ allocation (`Stabilizers.lean:131, 177`):**
   `Table 36.1` sets $d = 2^9 \lambda^2 \approx 819{,}200$ at $m = 1024$. `Theorem 37.13` requires only $4 S \cdot 2^{-d/2} \le 1/16$, so $d = \lceil 2\log_2(64 S)\rceil \approx 900\text{--}1{,}100$ (about $750\times$ smaller). This reduces $w_W$ and saves 109 bits.
2. **`C2`: Exact boundary and generator-rank counting (`Theorem 37.13` Step 3, PDF p. 227):**
   - For odd $\kappa$, the bottommost `W_{\kappa-4}` call needs $H V_2 \times H V_2$ with $V_2 = \Gamma(2^{\kappa-2}\mathfrak{c} + 2^\kappa\mathfrak{b})$. That costs $2(\mu_c+1)^2$ copies rather than $2(D+1)^4$, saving $(D+1)^2 \approx m^4 = 2^{40}$ at $m = 1024$. When $\kappa$ is even, incrementing $\kappa \to \kappa + 1$ often lowers total cost.
   - At the top boundary, `U(4r)` uses the Step 3 count $(\mu_b+1)^2(\mu_c+1)(D+1)$ instead of $(D+1)^4$, saving $(D/\mu_b)^2 \approx 2^{18}$ at $m = 1024$.
   - For `2b` decoding, the glued lattice has at most 1 unimodular norm-1 summand ($|H| \le 2$, rank $\le 1$). For `Corollary 39.8` Module-LIP on $A^u$, $O(\Lambda; 2\mathfrak{r})$ has rank $\le u$ ($u = 2$ for `HAWK`). Summing the geometrically decaying levels instead of multiplying the worst level by $\ell(1+\ell D)$ saves another 29 bits.
3. **`C3`: Optimal BKZ-$\beta$ dual-basis preprocessing (`Table 36.1`: $2^\kappa \ge 8 R_1 R_2$):**
   Every positive-definite integral lattice satisfies $\det(\Lambda) \ge 1$, so $\det(\Lambda^\#) = \det(\Lambda)^{-1} \le 1$. Running BKZ-$\beta$ on $\Lambda^\#$ yields maximum Gram-Schmidt norm $R_1(\beta) \approx \sqrt{2}\,\delta_\beta^m \det(\Lambda^\#)^{1/m} \le \sqrt{2}\,\delta_\beta^m$, replacing Paper 1's $R_1 = 12 m$ (or $96 m$ in `Proposition 39.3`). Balancing $T_{\text{BKZ}}(\beta)$ against $T_{\text{Part5}}(R_1(\beta))$ minimizes total cost in both copies and `Prep` quantum gates ($\nu = 8d(r+2d)2^{\lceil a^2/7\rceil}$, `Prep` $\approx \nu r^2$ gates).
4. **`C4`: Direct unimodular pair for `Corollary 39.8` (`HAWK` and $A^u$ Module-LIP):**
   For $A = \mathbb{Z}[\zeta_{2n}]$ under the normalized trace form $\frac{1}{n}\operatorname{Tr}(x\bar{y})$, $A^u$ is unimodular ($\Lambda = \Lambda^\#$), avoiding `Proposition 39.3`'s 8-fold lattice ($8\times$ rank and $R_1 = 96 m$).

### 5.2 Track 2A: Phase-0 Diagnostic Table for `2b` Decoding

> [!NOTE]
> **Historical Phase-0 diagnostic table:** Sections 5.2 to 5.4 record the initial Phase-0 analysis, which used Paper 1's full $\Gamma(2\mathfrak{r})$ group, unfactored `Table 36.1` `Prep` estimates, single-call `2b` invocation, and bare Core-SVP exponents. All numbers below are superseded by our Lean-verified Phase 1 to 4 Clifford+T compiler and minimal congruence subgroup (`O_κ(G)` and `SU^±_κ(e)`) benchmarks (including symmetric `+20.0b` quantum / `+16.4b` classical BDGL16 overheads and `Definition 32.1` sequential-$q$ vs. coherent Grover-$\sqrt{q}$ accounting) in Section 1 and [`deorbit_report.md`](deorbit_report.md).

Values below are $\log_2$ of class-state copies or total quantum gates (from [`part5_sieve_compressor.py`](compression_lab/part5_sieve_compressor.py) and [`empirical_lattice_lab.py`](compression_lab/empirical_lattice_lab.py)):

| Rank $m$ | Part 1 (`§8`) | Part 5 `Thm 32.16` | Part 5 `Thm 37.13` (`§31.5`) | Pure Proof `C1+C2` (No BKZ) | **Gate-Optimal Q-BKZ Hybrid (w/ `Prep`)** | **Zero-QRAM C-BKZ Hybrid (w/ `Prep`)** | Q-LIP ($0.1235 m$) | Q-SVP ($0.257 m$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **256** | $2^{608.4}$ | $2^{441.7}$ | $2^{491.6}$ | $2^{326.9}$ | $2^{180.5}$ ($2^{140.6}$ cop) | N/A | $2^{31.6}$ | $2^{65.8}$ |
| **512** | $2^{720.2}$ | $2^{531.8}$ | $2^{555.8}$ | $2^{380.0}$ | $2^{198.7}$ ($2^{156.2}$ cop) | N/A | $2^{63.2}$ | $2^{131.6}$ |
| **1024** | **$2^{840.1}$** | **$2^{629.9}$** | **$2^{622.3}$** ($2^{551}$ cop) | **$2^{437.8}$** (**$-184.5$ b**) | **$2^{241.5}$** ($\beta^*=864, \kappa=11$, **$2^{196.0}$ cop**) | **$2^{253.6}$** ($\beta^*=824$) | $2^{126.5}$ | **$2^{263.2}$** *(beaten)* |
| **2048** | $2^{990.1}$ | $2^{736.0}$ | $2^{691.1}$ | $2^{500.1}$ | **$2^{314.3}$** ($\beta^*=1132, \kappa=15$, $2^{265.6}$ cop) | **$2^{340.5}$** ($\beta^*=908$) | $2^{252.9}$ | **$2^{526.3}$** *(beaten by 212 b)* |
| **4096** | $2^{1128.0}$ | $2^{850.2}$ | $2^{762.2}$ | $2^{566.9}$ | **$2^{424.2}$** ($\beta^*=1576, \kappa=21$, $2^{371.1}$ cop) | **$2^{452.2}$** ($\beta^*=1368$) | **$2^{505.9}$** *(beaten by 82 b)* | **$2^{1052.7}$** *(beaten by 629 b)* |

### 5.3 Track 2B: Phase-0 Diagnostic Table for Module-LIP (`Corollary 39.8`)

| Target ($n, u, m, D$) | Printed Asymp $(um)^{2\log_2 m}$ | Exact Orig `Cor 39.8` | Pure Proof `No8+u` | **Gate-Optimal Q-BKZ Hybrid (w/ `Prep`)** | **Zero-QRAM C-BKZ Hybrid (w/ `Prep`)** | Q-LIP ($0.1235 m$) | C-LIP ($0.146 m$) | Q-SVP ($0.257 m$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **HAWK-512** ($512, 2, 1024, 2048$) | $2^{220.0}$ | $2^{417.4}$ | $2^{331.7}$ | **$2^{178.4}$** ($\beta^*=584, \kappa=13$, $2^{133.7}$ cop) | **$2^{183.6}$** | $2^{126.5}$ | $2^{149.5}$ | **$2^{263.2}$** *(beaten)* |
| **HAWK-1024** ($1024, 2, 2048, 4096$) | $2^{264.0}$ | $2^{478.5}$ | $2^{385.7}$ | **$2^{247.4}$** ($\beta^*=908, \kappa=17$, $2^{193.7}$ cop) | **$2^{255.3}$** ($\beta^*=824$) | **$2^{252.9}$** *(beaten)* | **$2^{299.0}$** *(beaten by 44 b)* | **$2^{526.3}$** *(beaten by 279 b)* |
| **HAWK-2048** ($2048, 2, 4096, 8192$) | $2^{312.0}$ | $2^{543.7}$ | $2^{443.7}$ | **$2^{353.3}$** ($\beta^*=1280, \kappa=24$, $2^{300.7}$ cop) | **$2^{367.0}$** ($\beta^*=1200$) | **$2^{505.9}$** *(beaten by 153 b)* | **$2^{598.0}$** *(beaten by 231 b)* | **$2^{1052.7}$** |
| **ModLIP-512, $u=3$** ($512, 3, 1536, 4608$) | $2^{257.6}$ | $2^{472.9}$ | $2^{379.4}$ | **$2^{219.3}$** ($\beta^*=780, \kappa=15$, $2^{172.5}$ cop) | N/A | $2^{189.7}$ | $2^{224.3}$ | **$2^{394.8}$** *(beaten)* |
| **ModLIP-512, $u=4$** ($512, 4, 2048, 8192$) | $2^{286.0}$ | $2^{517.5}$ | $2^{418.4}$ | **$2^{258.7}$** ($\beta^*=928, \kappa=17$, $2^{210.4}$ cop) | N/A | $2^{252.9}$ | $2^{299.0}$ | **$2^{526.3}$** *(beaten)* |
| **ModLIP-1024, $u=4$** ($1024, 4, 4096, 16384$) | $2^{336.0}$ | $2^{584.6}$ | $2^{478.4}$ | **$2^{366.7}$** ($\beta^*=1368, \kappa=23$, $2^{310.4}$ cop) | **$2^{388.8}$** ($\beta^*=1280$) | **$2^{505.9}$** *(beaten by 139 b)* | **$2^{598.0}$** *(beaten by 209 b)* | **$2^{1052.7}$** *(beaten by 686 b)* |

*Sensitivity note: Increasing `Prep` gate complexity by a factor of $r$ ($r^3$ instead of $r^2$ inside `Theorem 34.3`) adds 10 to 12 bits to `p5_gates`, raises $\beta^*$ by 25 to 35, and shifts total gates by 6 to 9 bits. All $m = 4096$ and `Q-SVP` crossovers remain intact.*

### 5.4 Phase-0 Crossover Dimensions $m^*$

| Comparison | Part 1 Original | Part 5 Original | Pure Proof Compressed | Tight-$R_1 = \sqrt{m}$ Limit | **With BKZ-Hybrid (w/ `Prep` Gates)** |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `2b`-Decoder vs. **Quantum SVP** ($2^{0.257 m}$) | $m^* = 4{,}431$ | $m^* = 2{,}750$ | $m^* = 1{,}934$ | $m^* = 834$ | **$m^* \approx 920$** ($2^{241.5} < 2^{263.2}$ at $1024$) |
| `2b`-Decoder vs. **QRAM $\mathbb{Z}^m$-LIP** ($2^{0.1235 m}$) | $m^* = 10{,}856$ | $m^* = 6{,}369$ | $m^* = 4{,}651$ | $m^* = 2{,}166$ | **$m^* \approx 3{,}100$** ($2^{424.2} < 2^{505.9}$ at $4096$) |
| `HAWK` (`Cor 39.8`) vs. **Quantum SVP** ($2^{0.257 m}$) | N/A | $m^* = 1{,}786$ | $m^* = 1{,}387$ | $m^* = 423$ | **$m^* \approx 640$** ($2^{178.4} < 2^{263.2}$ at $1024$) |
| `HAWK` (`Cor 39.8`) vs. **QRAM $\mathbb{Z}^m$-LIP** ($2^{0.1235 m}$) | N/A | $m^* = 4{,}441$ | $m^* = 3{,}418$ | $m^* = 1{,}195$ | **$m^* \approx 1{,}960$** ($2^{247.4} < 2^{252.9}$ at $2048$) |

### 5.5 Assessment of Ideal-SVP (`Theorem 38.5(b)`) and Multi-Bit ($b \ge 3$) Lifting

- **Ideal-SVP (`Theorem 38.5(b)`):** Although `Theorem 38.5(b)` runs in quasi-polynomial time $n^{2\log_2 n}\beta^C$ ($2^{162}$ to $2^{200}$ asymptotically; $2^{156}$ to $2^{220}$ compressed BKZ-hybrid copies at $n = 512$ to $1024$), its approximation factor is $\gamma = C n^2 \sqrt{\ln(2n)}$. At $n \in \{256, 512, 1024, 2048\}$, classical LLL, BKZ-38, and BKZ-133 already achieve $\gamma = n^2 \sqrt{\ln 2n}$ in $2^{22}$ to $2^{48}$ operations. `Theorem 38.5(b)` beats classical BKZ only at high degrees ($n \gtrsim 8{,}192$) where $(n^2)^{1/n} \to 1$.
- **Why $b \ge 3$ multi-bit lifting under $2^s G$ scaling stalls:**
  In `Lemma 37.3(c)`, scaling to `2G` ($s = 1$) permits 2-bit lifting because $2\mathfrak{r}\cdot\mathfrak{c} \subseteq 4\mathfrak{r}$ makes $\Gamma(2^i\mathfrak{c})/\Gamma(2^{i+2}\mathfrak{r})$ central in $\Gamma(2\mathfrak{r})/\Gamma(2^{i+2}\mathfrak{r})$. Attempting $b = s+1 \ge 3$ bits via $2^s G$ scaling runs into two obstructions:
  1. **Rank-1 glued coordinate:** Gluing target $t$ with a norm-1 vector forces Smith invariant $d_1 = 1$, leaving $\mu_b = 2m + 1$ coordinates whose commutators with $\Gamma(2\mathfrak{r})$ still land in $2^{i+1}\mathfrak{r}$ (centrality depth $\le 2$).
  2. **Radius shrinkage:** Scaling $G \mapsto 2^s G$ shrinks the BDD decoding radius from $1/\sqrt{2}$ to $2^{-(s+1)/2}$, inflating the dual Gaussian width in Regev's quantum step by $2^{s/2}$ and $R$ by $2^s$, which adds $+s$ to $\kappa$.

  Improving beyond Part 5's $m^{2\log_2 m}$ asymptotic exponent requires either decoupling the 1D glued coordinate from the $\mu_b$ lifting step or designing a non-abelian HSP algorithm for $\Gamma(2\mathfrak{r})$ beyond 2-bit signed linear systems over $\mathbb{F}_2$.

---

## 6. Empirical Validation: Dual-Basis LLL and High-Determinant Collapse

Executed in [`empirical_lattice_lab.py`](compression_lab/empirical_lattice_lab.py) on scrambled unimodular rotated $\mathbb{Z}^m$ lattices and scrambled integral $q$-ary lattices ($\det \Lambda = p^{m/2}$):

| Integral Lattice Class | Rank $m$ | Empirical $R_1(\text{LLL})$ | Conservative GSA Bound | Paper 1 Bound (`12m`) | $\kappa(12m)$ | $\kappa(\text{LLL})$ | $\kappa$ Saved |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Unimodular ($\det = 1$, $\mathbb{Z}^m$-LIP) | 16 | `1.0000` | `2.000` | `192.0` | 19 | **7** | **$-12$** |
| Unimodular ($\det = 1$, $\mathbb{Z}^m$-LIP) | 32 | `1.0000` | `2.829` | `384.0` | 21 | **7** | **$-14$** |
| Unimodular ($\det = 1$, $\mathbb{Z}^m$-LIP) | 48 | `1.0000` | `4.001` | `576.0` | 22 | **7** | **$-15$** |
| Integral $q$-ary ($\det = 17^8$) | 16 | **`0.2726`** | `0.485` | `192.0` | 19 | **7** | **$-12$** |
| Integral $q$-ary ($\det = 37^{12}$) | 24 | **`0.2245`** | `0.391` | `288.0` | 20 | **7** | **$-13$** |
| Integral $q$-ary ($\det = 67^{16}$) | 32 | **`0.2205`** | `0.346` | `384.0` | 21 | **7** | **$-14$** |
| Integral $q$-ary ($\det = 127^{24}$) | 48 | **`0.2397`** | `0.355` | `576.0` | 22 | **7** | **$-15$** |

In every small-dimensional test case, empirical LLL dual reduction stays below our GSA upper bound (`bkz_dual_gs_norm`), supporting (at small dimension) the conservativeness of our Track 2 crossover estimates. For balanced (GSA-regular) integral lattices such as these $q$-ary families, whenever $\det(\Lambda)^{1/(2m)} \ge \delta_{\text{LLL}}^m$ ($\log_2 \det \Lambda \gtrsim 0.0625\, m^2$), polynomial-time LLL drives $R_1 < 1$ and reduces Part 5's lifting tree to constant depth $\kappa = 7$. Large covolume alone is not sufficient for arbitrary integral lattices (for example, $\mathbb{Z}^{m-1} \oplus M\mathbb{Z}$ has $\det = M$ arbitrarily large while its dual $\mathbb{Z}^{m-1} \oplus \frac{1}{M}\mathbb{Z}$ keeps $m-1$ unit-length directions), so this collapse requires balanced dual geometry.

---

## 7. Open Research Directions

1. **Part 5 (algebraic and quantum extensions beyond Phases 1 to 4):**
   - Port the 22 Mathlib theorems in [`lean_proofs/`](lean_proofs/README.md) into imperative `Crypto.Prog` quantum word-RAM transcripts inside `anthropics/formal-math`'s `proof/QL/P01/` execution DSL.
   - Revisit the rank-1 glued coordinate obstruction (`Lemma 37.2`): because $\mu_b = m$ in $\mathcal{O}_\kappa(G)$ `2b` decoding comes from a single rank-1 glued vector ($d_1 = 1$), test whether isolating that 1D reflection eliminates the $2\mu_b^2 = 2m^2$ mod-4 subsystem and allows $b \ge 3$-bit central quotients.
2. **Part 3 (structural open problem):**
   - Constant tightening of the degree-$D$ Weyl-module bootstrap cannot approach $2^{1000}$ even at `Stage 3b*`.
   - Further progress on Part 3 depends on Paper 1's Remark 23.8 open problem: constructing a direct $\mathcal{O}_N$-lattice reduction or canonical-filtration algorithm in rank $\delta = 2$ to $6$ without lifting to Weyl modules of dimension $D^{\lfloor \delta^2/4 \rfloor}$.

---

## 8. References

- **Anthropic Paper 1:** *Galactic quasi-polynomial quantum algorithms for integral and module lattices*, [`anthropics/formal-math`](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336/lattices) (`lattices/`, commit `487d55985d80f85f6b749248c513ec43eae38336`, Nov. 30, 2026).
- **`[BDGL16]`:** A. Becker, L. Ducas, N. Gama, and T. Laarhoven, *New directions in nearest neighbor searching with applications to lattice sieving*, SODA 2016.
- **`[DPPvW22]`:** L. Ducas, E. W. Postlethwaite, L. N. Pulles, and W. van Woerden, *Hawk: module LIP makes lattice signatures fast, compact and simple*, ASIACRYPT 2022 (`ePrint 2022/1155`).
- **`[DvW22]`:** L. Ducas and W. van Woerden, *On the lattice isomorphism problem, quadratic forms, remarkable lattices, and cryptography*, EUROCRYPT 2022 (`ePrint 2021/1332`).
- **`[HKKL26]`:** M. Hhan, J. Kim, S. Kim, and T. Laarhoven, *Superlattice methods for the shortest vector problem and discrete Gaussian sampling*, `ePrint 2026/2761` (2026).
- **`[LJP26]`:** H. Luo, K. Jiang, and Y. Pan, *Lifting symmetries for dimension reduction in module-LIP: rank 2 and rank 4*, `ePrint 2026/2198` (2026).
- **`[SW26]`:** Z. Straznickas and S. A. Weis, *HAWK-$n$ key recovery reduces to SVP in dimension $n/2 + 1$*, `ePrint 2026/1593` (2026).
- **`[YLC14]`:** T. J. Yoder, G. H. Low, and I. L. Chuang, *Fixed-point quantum search with an optimal number of queries*, Phys. Rev. Lett. 113, 210501 (2014).
