# Deorbit: Non-Asymptotic Cryptanalysis and Lean 4 Compression of Anthropic Paper 1

**Interactive Overview & Live Labs:** [https://deorbit.dev/](https://deorbit.dev/)  
*The algorithms are still galactic. The time needed to understand them is not.*

**Deorbit** audits Paper 1 (*"Galactic quasi-polynomial quantum algorithms for integral and module lattices"*) in [`anthropics/formal-math`](https://github.com/anthropics/formal-math) at commit `487d55985d80f85f6b749248c513ec43eae38336`. It pairs 22 kernel-checked **Lean 4 (`v4.34.1`)** theorems with Z3 SMT proofs, 80-digit `mpmath` bounds, 65,536-amplitude quantum state-vector simulations, and a non-asymptotic Clifford+T gate compiler.

### At a Glance

1. **Impact on Paper 1:** We audited Anthropic's quantum lattice paper with machine-checked math proofs and found a clear split: the attack on mainstream NIST encryption standards stays far too slow to pose a real threat, while the companion algorithms for integral and module lattices shrink by 77 to 486 bits in compiled quantum gates (172 to 486 bits on self-dual unimodular and decoding targets).
2. **Beating existing methods:** Under fair concrete gate counts, these compressed circuits run faster than the best known classical and quantum attacks on high-rank module lattices, general non-orthonormal lattices, and Bounded Distance Decoding, even without quantum RAM.
3. **Beyond "galactic" and what comes next:** Calling an algorithm "galactic" describes an unoptimized proof rather than a security guarantee, and separating removable overhead from genuine structural walls points straight to the next open questions: faster multi-bit lifting, full circuit-level formal verification, and whether any direct attack can bypass the huge intermediate spaces that still protect NIST's standards.

---

## 1. Compression and Impact on Paper 1

Paper 1 uses two separate quantum engines with opposite non-asymptotic behavior. Our 22 `leanchecker`-verified Lean 4 theorems (`0 sorry`, `{propext, Classical.choice, Quot.sound}`) divide cleanly across the two parts: four theorems tighten Part 3, and eighteen compress Part 5.

### Part 3 hits an irreducible structural wall ($\ge 2^{10^9}$)
We formalized four bootstrap and sketching tightenings in Lean 4 ([`Part3Bounds.lean`](lean_proofs/Deorbit/Part3Bounds.lean)) and proved five Z3 `UNSAT` reductions ([`z3_part3_compressor.py`](compression_lab/z3_part3_compressor.py)). Removing the `172×` cross-multiplication slack (`CM = 27,700,000`) reduces Part 3's binary exponent $\log_2 T$ by $2.9 \times 10^9\times$ to $1.4 \times 10^{10}\times$ (`Falcon-512` rank-2 parameters, $\delta=4, N=256$: $2^{1.78 \times 10^{20}} \to 2^{1.88 \times 10^{10}}$).

Even at Part 3's structural limit (`Stage 3b*`), running rank-2 `Theorem D(b)` at `Falcon-512`'s ring parameters still queries the integral-lattice sampler at rank $m \approx 2^{31{,}836}$ ($T \approx 2^{1.01 \times 10^9}$ vs. Quantum BKZ $2^{110}$); moreover, `Corollary 13.8`'s dense-secret-line condition ($\mathrm{nd}(L) < \sqrt{q}$) is unestablished for standard Falcon keys (see [`real_p01_compression_report.md`](real_p01_compression_report.md) §3). Constant-level tightening of Part 3 does not affect `ML-KEM`, `ML-DSA`, `Falcon`, or `CKKS`.

### Part 5 compresses by 172 to 229 bits unconditionally on unimodular/decoding targets (77 bits on non-unimodular modules, Track A) and 313 to 486 bits with BKZ (Track B)
- **Phase 1 (`Theorems P1A–P1C`, [`Phase1Prep.lean`](lean_proofs/Deorbit/Phase1Prep.lean)):** Generalized `Product of norms` $c \ge 3$, decoupled tail bounds $d_{\text{tail}}$, tight `Lemma 34.8` sample prefactors, rank-$r$ factored recovery $s(T^T G T) = ((s T^T)G)T$, and `[YLC14]` fixed-point amplitude amplification reduce class-state preparation `Prep` by 35 to 47 bits (41 to 47 bits at $m \le 2048$; $2^{116.2\text{--}123.1} \to 2^{68.8\text{--}86.6}$ T-gates per copy).
- **Phase 2 (`Theorems P2.1–P2.2`, [`OrthogonalSubgroup.lean`](lean_proofs/Deorbit/OrthogonalSubgroup.lean)):** Replacing Paper 1's full matrix adjoint group $\Gamma(2\mathfrak{r})$ (rank $D = r^2$) with the orthogonal congruence subgroup $\mathcal{O}_\kappa(G) = \{I + 2 A G \bmod 2^\kappa\mathfrak{r} : A^T + A + 2 A^T G A \equiv 0 \pmod{2^{\kappa-1}}\}$ halves the 1-bit layer rank to $\binom{r}{2}$ for arbitrary $\det G \ge 1$. On Section 37's glued `2b` lattices, it shrinks the 4-bit quotient $V/V_3$ by $32{,}768\times$ at $m = 2$ and reduces branching register width from $14 m^2 + 4 d m$ to $5 m^2 + (2d+3)m + 6d + 2$.
- **Phase 3 (`Theorems P3.1–P3.4`, [`UnitaryAndSpecialUnitary.lean`](lean_proofs/Deorbit/UnitaryAndSpecialUnitary.lean), [`QuantumSearchAndSpace.lean`](lean_proofs/Deorbit/QuantumSearchAndSpace.lean)):**
  - **Determinant-free bi-integral unitary subgroup $\mathcal{U}_\kappa(\mathfrak{e})$ (`Theorem P3.2`):** Lifts skew-adjoint elements inside Paper 1's bi-integral ring $\mathfrak{e}$ (`Proposition 39.5`) over any `StarRing` without inverting $G$. We verified this blindly on non-unimodular even-determinant lattices ($\det G = 20{,}736 = 2^8 \cdot 3^4$) and non-UFD class-number-2 orders ($\mathbb{Z}[\sqrt{-5}]$, $\det G = 400$).
  - **Minimal special unitary subgroup $\mathcal{SU}^\pm_\kappa(\mathfrak{e})$ (`Theorem P3.3`):** Imposing $\det_A(g) \equiv \pm 1 \pmod{2^\kappa A}$ via blind Faddeev-LeVerrier norms removes the $n/2$ skew-Hermitian trace bits and reaches the $\mathfrak{su}_u$ Lie-algebra floor $\mu_j = \frac{(u^2-1)n}{2}$ ($4n \to \frac{3}{2}n$ on `HAWK`, a $2.67\times$ reduction per level).
  - **Quotient-register space compression, `(c_mod, theta)` `Prep` tuning, and `Definition 32.1` `2b`-BDD split (`Theorems P3.1 & P3.4`):** Cauchy-Schwarz pointwise invariance embeds level-$i$ states into $i \cdot d_{\text{sel}}$-qubit quotient registers $\mathbb{C}[\Gamma/\Gamma_i]$, cutting conversion-tree space $31\times$ ($2^{33.2} \to 2^{28.25}$ on `HAWK-1024`) and driving peak logical-qubit reduction on `2b`-BDD (where tree space $2^{44.8\text{--}55.8}$ dominates `Prep`). On `HAWK` and `ModLIP`, where `Prep` accounts for over 99% of peak logical qubits, joint $(c_{\text{mod}}, \theta)$ `Prep` tuning plus `Lemma 32.11` mid-circuit reset drives the $45.6\times$ to $300\times$ peak drop ($2^{43.63} \to 2^{38.12}$ controlled; $2^{38.4}$ re-optimized on `HAWK-1024`). Our `2b`-BDD accounting separates forward polynomial-space sequential-$q$ decoding (`Definition 32.1` mid-circuit reset valid) from coherent-space Grover-$\sqrt{q}$ decoding.

---

## 2. Concrete Benchmarks: Where Deorbit Beats Existing Attacks

We separate three distinct evidence tiers throughout this repository:

- **Formal (`lean_proofs/` + Z3 `UNSAT`):** Machine-checked algebraic identities, subgroup closure and lifting theorems, Hilbert-space invariance, and real inequalities. These prove the standalone mathematical reductions rather than end-to-end `Crypto.Prog` quantum circuits.
- **Analytical (`Track A`, zero lattice-reduction heuristics):** Uses Paper 1's provable `Theorem 38.3(a)` / `Proposition 38.2(b)` dual norm $R_1 = 12 m$ on self-dual unimodular `HAWK`/`ModLIP` and `2b`-BDD, and keeps `Proposition 39.3`'s 8-fold hull $R_1 = 96 m$ on general non-unimodular `Gen-ModLIP-1024` ($2^{784.7} \to 2^{707.7}$, $-77.0$ bits; or $2^{628.5}$, $-156.2$ bits if unimodular). Gate totals come from our explicit Clifford+T circuit-cost estimator ([`phase1_prep_and_gates.py`](compression_lab/phase1_prep_and_gates.py), with fixed-degree polynomial evaluation, 4-T Toffoli accounting, and Hadamard HNF costs) rather than a Lean-extracted gate count. Even with zero lattice heuristics, `HAWK-2048` ($2^{476.0}$) and rank-4 `ModLIP-1024` ($2^{522.4}$, decomposing as $-84.5$ bits skipping the 8-fold hull plus $-99.4$ bits from Burns 1 to 3) fall below heuristic generic QRAM $\mathbb{Z}^m$-LIP ($2^{525.9}$).
- **Heuristic (`Track B`, BKZ + GSA + sieving):** Combines GSA and concrete sieving gate overheads (`+20.0b` quantum, `+16.4b` classical `[BDGL16]`) applied identically to our BKZ-$\beta^*$ preprocessor and all competing baselines (313 to 486 bits saved in `Q-Hyb`, 301 to 470 bits with zero QRAM). Generic half-dimension $\mathbb{Z}^m$-LIP baselines use `[DvW22]` paired with `[HKKL26]` QRAM (`0.1235 m + 20.0`) and `[BDGL16]` classical (`0.146 m + 16.4`).

| Target ($m = \text{rank}_{\mathbb{Z}}$) | Paper 1 Worst-Case | **Track A: Analytical Worst-Case Estimates** | **Track B: Q-Hyb ($\beta^*$)** | **Track B: Zero-QRAM ($\beta^*$)** | Poly-Space Qubits | Concrete Q-LIP (`[DvW22]`+`[HKKL26]`) | Concrete C-LIP (`[DvW22]`+`[BDGL16]`) | Concrete Q-SVP / BDD |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **HAWK-1024** ($u=2, m=2048$) | $2^{598.4}$ | **$2^{417.9}$** *($-180.5$ b)* | **$2^{250.2}$** ($824$) | **$2^{261.1}$** ($760$) | $2^{38.4}\text{--}2^{43.9}$ | $2^{272.9}$ | $2^{315.4}$ | $2^{546.3}$ |
| **HAWK-2048** ($u=2, m=4096$) | $2^{665.4}$ | **$2^{476.0}$** *($-189.3$ b)* | **$2^{352.5}$** ($1208$) | **$2^{364.8}$** ($1136$) | $2^{40.7}\text{--}2^{47.2}$ | $2^{525.9}$ | $2^{614.4}$ | $2^{1072.7}$ |
| **ModLIP-512** ($u=3, m=1536$) | $2^{591.9}$ | **$2^{419.9}$** *($-171.9$ b)* | $2^{228.9}$ ($736$) | **$2^{233.9}$** ($688$) | $2^{37.1}\text{--}2^{38.2}$ | $2^{209.7}$ | $2^{240.7}$ | $2^{414.8}$ |
| **ModLIP-512** ($u=4, m=2048$) | $2^{637.4}$ | **$2^{461.8}$** *($-175.7$ b)* | **$2^{267.8}$** ($872$) | **$2^{273.1}$** ($824$) | $2^{38.4}\text{--}2^{39.5}$ | $2^{272.9}$ | $2^{315.4}$ | $2^{546.3}$ |
| **ModLIP-1024** ($u=4, m=4096$) | $2^{706.4}$ | **$2^{522.4}$** *($-183.9$ b)* | **$2^{371.1}$** ($1280$) | **$2^{384.5}$** ($1200$) | $2^{40.7}\text{--}2^{47.3}$ | $2^{525.9}$ | $2^{614.4}$ | $2^{1072.7}$ |
| **Gen-ModLIP-1024** (`Thm 31.5`, $m=2048$) | $2^{784.7}$ | **$2^{707.7}$** *($-77.0$ b)* | **$2^{369.7}$** ($1280$) | **$2^{383.0}$** ($1136$) | $2^{40.8}\text{--}2^{46.7}$ | *N/A (fails)* | *N/A (fails)* | $2^{546.3}$ |
| **`2b`-BDD Poly-Space Seq-$q$** ($m=1024$) | $2^{739.5}$ | **$2^{515.1}$** *($-224.4$ b)* | **$2^{253.1}$** ($832$) | **$2^{270.0}$** ($824$) | **$2^{44.8}$** | $2^{146.5}$ | $2^{165.9}$ | $2^{283.2}$ |
| **`2b`-BDD Poly-Space Seq-$q$** ($m=4096$) | $2^{877.8}$ | **$2^{649.1}$** *($-228.7$ b)* | **$2^{440.0}$** ($1576$) | **$2^{460.1}$** ($1448$) | **$2^{55.5}$** | $2^{525.9}$ | $2^{614.4}$ | $2^{1072.7}$ |
| **`2b`-BDD Coherent Grover-$\sqrt{q}$** ($m=1024$) | N/A | N/A | **$2^{246.0}$** ($824$) | **$2^{257.6}$** ($760$) | $2^{203.2}$ *(coh.)* | $2^{146.5}$ | $2^{165.9}$ | $2^{283.2}$ |

*Dedicated module-reduction scope (`[SW26]` and `[LJP26]`): For rank-2 $\mathrm{SL}_2$ `HAWK`, `[SW26, Theorem 6.1]` reduces key recovery to dimension $n/2+1$ exact SVP ($2^{146.7}$ QRAM / $2^{166.2}$ classical for `HAWK-1024`, $2^{273.1}$ / $2^{315.7}$ for `HAWK-2048`). For rank-4 standard Hermitian $\mathbb{Z}[\zeta_{2n}]^4$, `[LJP26, Theorem 4]` reduces Module-LIP to dimension $3n/2+1$ $\sqrt{2}$-SVP: at `ModLIP-512` ($m = 2048$, dim $769$), `[LJP26]` costs $2^{209.9}$ QRAM (`[HKKL26]`) / $2^{240.9}$ classical (`[BDGL16]`), faster than Deorbit ($2^{267.8}$); at `ModLIP-1024` ($m = 4096$, dim $1537$), `[LJP26]` costs $2^{399.5}$ QRAM / $2^{465.2}$ classical, and Deorbit ($2^{371.1}$ `Q-Hyb`, $2^{384.5}$ `Zero-QRAM`) beats `[LJP26]` by 28.4 bits quantum and 80.7 bits against classical `[LJP26]` (staying 13.7 bits ahead under a $10^6\times$ `Prep` penalty and 1.7 bits ahead even at $10^{12}\times$). On `Gen-ModLIP-1024`, Track A shows the general non-unimodular $R_1 = 96m$ bound ($2^{707.7}$, $-77.0$ b; unimodular special case $R_1 = 12m$ is $2^{628.5}$, $-156.2$ b). Neither `[SW26]` nor `[LJP26]` applies to rank $u = 3$ or $u \ge 5$ `ModLIP`, general non-orthonormal `Theorem 31.5` modules, or general-target `2b`-BDD.*

---

## 3. Beyond "Galactic": Open Research Questions

Separating removable algebraic slack (Part 5) from structural dimensional walls (Part 3) isolates three concrete research targets:

1. **Multi-bit lifting beyond $m^{2\log_2 m}$ (Part 5, `Lemma 37.2`):** In $\mathcal{O}_\kappa(G)$ `2b` decoding, the $\mu_b = m$ non-central coordinates come from a single rank-1 glued vector ($d_1 = 1$). Can isolating that 1D reflection remove the $2m^2$ mod-4 subsystem and permit $b \ge 3$-bit central quotients, or does beating $m^{2\log_2 m}$ require a non-abelian HSP algorithm beyond $\mathbb{F}_2$ linear systems?
2. **Circuit-level formal verification (`Crypto.Prog`):** `lean_proofs/` currently kernel-verifies all 22 Mathlib algebraic, Hensel-lifting, Hilbert-space, and real-inequality theorems, while `compression_lab/` performs the explicit Clifford+T compilation. Porting those 22 theorems into Paper 1's imperative `Crypto.Prog` quantum word-RAM DSL (`proof/QL/P01/`) would machine-check the non-asymptotic gate bounds end to end (see Section 4 for the Level 1 and Level 2 roadmap).
3. **Weyl-free canonical filtrations for NIST PQC (Part 3, Remark 23.8):** Because constant-level tightening of Part 3 stalls at $\ge 2^{10^9}$, the decisive long-term question for `ML-KEM`, `ML-DSA`, `Falcon`, and `CKKS` is architectural: whether a direct $\mathcal{O}_N$ canonical-filtration algorithm exists in rank $\delta = 2$ to $6$ without lifting to degree-$D$ Weyl modules of dimension $D^{\lfloor\delta^2/4\rfloor}$.

---

## 4. Considerations and Technical FAQs

### Does Deorbit bend Paper 1's quantum machine model or hide QRAM?
No. Both Track A (analytical worst-case estimates) and Track B `Zero-QRAM` execute strictly inside Paper 1's zero-QRAM, forward-only `CryptoDefs` machine (`{X, H, S, T, CNOT, CCX}` in `CryptoDefs/Foundations.lean` and `HostProgram.lean`):

- **Amplitude amplification:** Paper 1's `FineOp.lean` already uses unitary fixed-point amplitude amplification without measurement loops, so replacing it with `[YLC14]` has zero `HostProgram` conflict.
- **Space and mid-circuit reset:** `Stab/Conversion/Layer.lean` (`embed_reduced`) and `Lemma 32.11` already validate quotient-register reduction and mid-circuit `Prep` reset on forward-only runs. On `2b`-BDD, we enforce `Definition 32.1` strictly by reporting forward `Poly-Space Seq-q` ($2^{44.8}$ to $2^{55.5}$ qubits) as the headline result and isolating coherent Grover-$\sqrt{q}$ ($2^{203.2}$ to $2^{373.3}$ coherent qubits) to `Theorem 38.3(c)`'s coherent-space regime.
- **Hybrid BKZ preprocessing (`Track B`):** Paper 1's `IsDualInput` and `Theorem 31.4` already accept any pre-reduced dual basis of bound $R_1$ as classical input. Track B `Q-Hyb` uses QRAM inside the external BKZ-$\beta^*$ sieving preprocessor only for a symmetric comparison against QRAM baselines (`[HKKL26]`, `[DvW22]`+`[HKKL26]`, `[LJP26]` QRAM); `Zero-QRAM` eliminates QRAM everywhere.

### Does Deorbit contradict Anthropic's structural claims, and why did Paper 1 look "galactic"?
Deorbit confirms Paper 1's genuine structural claims and un-erases its asymptotic proof slack. To finish a 284,000-line Lean 4 proof of a quasi-polynomial theorem, `anthropics/formal-math/lattices` uses three layers of intentional asymptotic erasure:

1. **`QL.Poly` over `QL.Tree.Machine`:** `QL/Poly/Core/Computes.lean` compiles classical helpers (`hnf`, `matrix_mul`, `readings`, `ratInv`) into a Lisp-like `BinaryTree` (`cons`/`hd`/`tl`) interpreter and erases their exact polynomial gate costs into `Poly : Prop`.
2. **Existential constants:** `sharperTime` existentially hides an unspecified overhead constant $\exists C$.
3. **Unit-clock gates:** `Crypto.Gate` charges one abstract clock step per `{X, H, S, T, CNOT, CCX}` instruction instead of Clifford+T fault-tolerant T-counts.

In Part 3, the Weyl-module dimension wall ($\ge 2^{10^9}$ on `Falcon-512` and `ML-KEM`) is structural and survives ten orders of magnitude of constant compression. In Part 5, erasure merges removable slack (`Prep` constants, ambient group $\Gamma(2\mathfrak{r})$ vs. $\mathcal{O}_\kappa(G)$ and $\mathcal{SU}^\pm_\kappa(\mathfrak{e})$, 8-fold hull inflation) with real complexity barriers. Deorbit removes that slack without altering Paper 1's machine model.

### How much of Track A comes from skipping the 8-fold hull (`96m -> 12m`) versus Burns 1 to 3?
On self-dual unimodular `HAWK` and `ModLIP` lattices, Paper 1's general `Corollary 39.8` routes through `Proposition 39.3`'s 8-fold unimodular hull ($R_1 = 96 m$) even though `Theorem 38.3(a)` gives $R_1 = 12 m$ directly. Across our six self-dual `HAWK`/`ModLIP` targets, skipping that hull accounts for `66.5` to `84.5` bits of the Track A drop, while Burns 1 to 3 (`Prep` compression plus $\mathcal{SU}^\pm_\kappa(\mathfrak{e})$) account for `97.2` to `110.8` bits. On `ModLIP-1024` ($u=4, m=4096$), the `183.9`-bit total splits into **`-84.5` bits** from `96m -> 12m` ($2^{706.4} \to 2^{621.9}$) and **`-99.4` bits** from Burns 1 to 3 ($2^{621.9} \to 2^{522.4}$).

On general non-unimodular `Gen-ModLIP-1024` (`Theorem 31.5`, $m=2048$), Track A keeps `Proposition 39.3`'s 8-fold hull ($R_1 = 96 m$) unconditionally and saves **77.0 bits** ($2^{784.7} \to 2^{707.7}$; or **156.2 bits** to $2^{628.5}$ in the unimodular special case $R_1 = 12 m$).

### Does `Zero-QRAM` mean zero RAM, and are any of these circuits physically buildable?
No on both counts. `Zero-QRAM` eliminates quantum RAM, not classical RAM: classical BKZ-$\beta^*$ sieving still needs $2^{0.2075\beta^*} \cdot 64\beta^*$ bits of classical memory. Because $\beta^* < \beta_{\text{direct}}$, Deorbit still uses far less memory than competing attacks (`phase3_shored_up_results.json`):

- **`ModLIP-1024` ($u=4, m=4096$):** `Zero-QRAM` ($\beta^* = 1200$) uses $2^{265.2}$ bits of classical RAM (0 QRAM) vs. $2^{335.5}$ bits for `[LJP26]` (dim $1537$; **70.3 bits less**). `Q-Hyb` ($\beta^* = 1280$) uses $2^{281.9}$ bits of QRAM (**53.6 bits less**).
- **`Gen-ModLIP-1024` (`Thm 31.5`, $m=2048$):** `Zero-QRAM` ($\beta^* = 1136$) uses $2^{251.9}$ bits of classical RAM vs. $2^{442.0}$ bits for `SVP` (**190.1 bits less**).
- **`2b`-BDD `Poly-Space Seq-q` ($m=4096$):** `Zero-QRAM` ($\beta^* = 1448$) uses $2^{317.0}$ bits of classical RAM vs. $2^{442.0}$ bits for generic `LIP` (**125.0 bits less**) and $2^{867.9}$ bits for `Q-SVP`.

Even after compression, $2^{250.2}$ to $2^{371.1}$ T-gates, $2^{38}$ to $2^{55}$ logical qubits, and $2^{251}$ to $2^{317}$ bits of classical RAM remain physically unbuildable. Deorbit updates cryptanalytic security margins and attack hierarchies (`[LJP26]`, `[DvW22]`, `Q-SVP`), not near-term hardware feasibility.

### What if our `Prep` or HNF gate estimate is low by $10^6\times$ or $10^{12}\times$?
Because the Track B optimizer re-balances BKZ blocksize $\beta^*$ automatically, huge `Prep` multipliers are absorbed by shifting a modest amount of work into BKZ (`phase4_precommit_hardening.py`, with explicit Hadamard HNF and selection-solver gates):

- **`ModLIP-1024` (`Q-Hyb` vs. `[LJP26]` $2^{399.5}$):** $2^{371.1}$ ($1\times$) $\to$ $2^{376.4}$ ($100\times$) $\to$ $2^{377.1}$ ($1{,}000\times$) $\to$ $2^{385.8}$ ($10^6\times$, `+14.7b`) $\to$ **$2^{397.8}$ at $10^{12}\times$ (+40 bits on `Prep`)**, remaining **1.7 bits below `[LJP26]`**.
- **`ModLIP-1024` (`Zero-QRAM`):** $2^{384.5}$ ($1\times$) $\to$ **$2^{399.2}$ at $10^6\times$** (still 0.3 bits below QRAM `[LJP26]` $2^{399.5}$) and $2^{411.0}$ at $10^{12}\times$ (still 54.2 bits below classical `[LJP26]` $2^{465.2}$).
- **`HAWK-1024` (`Q-Hyb` vs. generic `Q-LIP` $2^{272.9}$):** $2^{250.2}$ ($1\times$) $\to$ **$2^{265.2}$ at $10^6\times$** (still 7.7 bits below generic `Q-LIP`), crossing generic `Q-LIP` only between $10^9\times$ and $10^{12}\times$ ($2^{279.1}$).

### What drives the qubit drop (`Theorem P3.4` vs. $(c_{\text{mod}}, \theta)$), and what does full `Crypto.Prog` formalization take?
- **Exact qubit attribution:** On `HAWK`, `ModLIP`, and `Gen-ModLIP`, `Prep` ancillas ($2^{35.5}$ to $2^{47.3}$ qubits) represent over 99% of peak logical qubits, while the conversion tree occupies $2^{28.0}$ to $2^{35.0}$ qubits. Thus `Theorem P3.4` quotient registers ($\mathbb{C}[\Gamma/\Gamma_i]$) shrink conversion-tree space $31\times$ ($2^{33.2} \to 2^{28.25}$ on `HAWK-1024`), while joint $(c_{\text{mod}}, \theta)$ `Prep` tuning (`ν`: $207.7\text{M} \to 3.64\text{M}$) plus `Lemma 32.11` mid-circuit `Prep` reset drive the $45.6\times$ peak drop ($2^{43.63} \to 2^{38.12}$ controlled; $2^{38.4}$ re-optimized). On `2b`-BDD, the branching tree ($2^{44.8}$ to $2^{55.8}$ qubits) exceeds `Prep` ($2^{35.4}$ to $2^{40.8}$), so `Theorem P3.4` and `Theorem P2.2` (`14m^2 -> 5m^2`) directly drive peak logical-qubit compression.
- **Level 1 vs. Level 2 `Crypto.Prog` roadmap:** Because `anthropics/formal-math/lattices` is open source and 90 to 95% of its Part 5 codebase can be reused on a 128 GB RAM workstation:
  1. **Level 1 (semantic correctness + compressed copy/layer bounds, ~1 to 2 days):** Patch roughly 6 to 10 Part 5 files (`Four/Groups`, `Eight/Isometry`, `Sieve/Group/Prep`, `Stab/Conversion`, `Decode`) to verify Deorbit's compressed $(D, \mu, \kappa, \nu, \text{QBank}.W)$ inside `Crypto.Prog` while leaving `poly(β)` arithmetic helpers in `QL.Tree.Machine`.
  2. **Level 2 (concrete Clifford+T gate counts end to end, ~1 to 2 weeks):** Keep the Level 1 correctness proofs unchanged, bypass `QL.Tree.Machine` on the roughly 10 to 15 hot inner `Prep`/`F`/`F'` kernels by compiling them directly to `Crypto.Asm`/`Staged` array circuits, and add a ~150-line `tCount` projection (`T ↦ 1`, `CCX ↦ 4` or `7`), machine-checking Track A unconditionally and Track B conditionally on the input dual norm $R_1$.

---

## 5. Repository Layout

- [`deorbit_report.md`](deorbit_report.md): Part 5 technical monograph covering Phases 1 to 4, the Lean 4 theorem ledger, and sensitivity audits.
- [`real_p01_compression_report.md`](real_p01_compression_report.md): Paper 1 architectural audit, 16-scheme admissibility table, Part 3 Z3 compression, and empirical LLL checks.
- [`lean_proofs/`](lean_proofs/): Standalone **Lean 4 (`v4.34.1`)** package pinned to the Mathlib commit (`d13f23b723b8a846827a245b89c10fc7d3f11612`) of `anthropics/formal-math`, formatted for Palomar and `leanprover/comparator` ([`Statements.lean`](lean_proofs/Statements.lean), [`Challenge.lean`](lean_proofs/Challenge.lean), [`Solution.lean`](lean_proofs/Solution.lean), [`comparator.json`](lean_proofs/comparator.json)).
  - [`Part3Bounds.lean`](lean_proofs/Deorbit/Part3Bounds.lean): Theorems `1A–1D` (4 theorems)
  - [`Phase1Prep.lean`](lean_proofs/Deorbit/Phase1Prep.lean): Theorems `P1A–P1C` (3 theorems)
  - [`OrthogonalSubgroup.lean`](lean_proofs/Deorbit/OrthogonalSubgroup.lean): Theorems `P2.1(a–d)` and `P2.2` (6 theorems)
  - [`UnitaryAndSpecialUnitary.lean`](lean_proofs/Deorbit/UnitaryAndSpecialUnitary.lean): Theorems `P3.2(a–c)` and `P3.3(a–d)` (7 theorems)
  - [`QuantumSearchAndSpace.lean`](lean_proofs/Deorbit/QuantumSearchAndSpace.lean): Theorems `P3.1` and `P3.4` (2 theorems)
  - [`scripts/PrintAxioms.lean`](lean_proofs/scripts/PrintAxioms.lean): Checks that all 22 theorems depend only on `{propext, Classical.choice, Quot.sound}`.
- [`compression_lab/`](compression_lab/): Ten deterministic Python verification scripts and their JSON outputs (Z3, 80-digit `mpmath`, 65,536-amplitude quantum state-vector simulation, 67,108,864-element quotient enumeration, blind non-UFD/even-determinant lifters, and Schnorr-Euchner `BKZ-20` dual-profile tests).
- [`run_all_verifications.py`](run_all_verifications.py): Single-command end-to-end verification runner.

---

## 6. Reproducing All Proofs and Benchmarks

1. **Lean 4 (`leanprover/lean4:v4.34.1`) Kernel and Axiom Check:**
   ```sh
   cd lean_proofs
   lake exe cache get Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Data.Matrix.Basic Mathlib.Algebra.Star.Basic Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.LinearAlgebra.Matrix.Trace Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity
   lake build
   lake build Challenge
   lake env leanchecker Solution
   lake env lean scripts/PrintAxioms.lean
   ```

2. **Python Environment Setup (Python 3.12+):**
   ```sh
   python3 -m venv compression_lab/.venv
   compression_lab/.venv/bin/pip install -r requirements.txt
   ```

3. **Full End-to-End Suite (Lean 4 Kernel, `leanchecker`, and All 10 Python Scripts):**
   ```sh
   python3 run_all_verifications.py
   ```

---

## 7. References

- **Anthropic Paper 1:** *Galactic quasi-polynomial quantum algorithms for integral and module lattices*, [`anthropics/formal-math`](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336/lattices) (`lattices/`, commit `487d55985d80f85f6b749248c513ec43eae38336`, Nov. 30, 2026).
- **`[BDGL16]`:** A. Becker, L. Ducas, N. Gama, and T. Laarhoven, *New directions in nearest neighbor searching with applications to lattice sieving*, SODA 2016.
- **`[DPPvW22]`:** L. Ducas, E. W. Postlethwaite, L. N. Pulles, and W. van Woerden, *Hawk: module LIP makes lattice signatures fast, compact and simple*, ASIACRYPT 2022 (`ePrint 2022/1155`).
- **`[DvW22]`:** L. Ducas and W. van Woerden, *On the lattice isomorphism problem, quadratic forms, remarkable lattices, and cryptography*, EUROCRYPT 2022 (`ePrint 2021/1332`).
- **`[HKKL26]`:** M. Hhan, J. Kim, S. Kim, and T. Laarhoven, *Superlattice methods for the shortest vector problem and discrete Gaussian sampling*, `ePrint 2026/2761` (2026).
- **`[LJP26]`:** H. Luo, K. Jiang, and Y. Pan, *Lifting symmetries for dimension reduction in module-LIP: rank 2 and rank 4*, `ePrint 2026/2198` (2026).
- **`[SW26]`:** Z. Straznickas and S. A. Weis, *HAWK-$n$ key recovery reduces to SVP in dimension $n/2 + 1$*, `ePrint 2026/1593` (2026).
- **`[YLC14]`:** T. J. Yoder, G. H. Low, and I. L. Chuang, *Fixed-point quantum search with an optimal number of queries*, Phys. Rev. Lett. 113, 210501 (2014).

---

## 8. About the Authors

**Adam Ghetti** is a software architect, inventor, and the co-founder and CEO of [Adapter](https://adapter.com), an AI infrastructure company he started with computer scientist [David Bader](https://en.wikipedia.org/wiki/David_Bader_(computer_scientist)) to build high-utility, privacy-focused context and cognition tools for modern builders beyond traditional developers, as well as autonomous agents. Earlier, he founded Ionic Security in 2011 and spent a decade building data-centric cryptographic key management and policy systems for enterprises and government agencies, until Twilio acquired the company in 2021.

He holds over 20 issued U.S. patents, including searchable encryption, secure multi-party queries and indexes, and cryptographic key generation. At Georgia Tech he sits on the College of Computing Advisory Board and in the college's Hall of Fame, and helped found the Institute for Information Security and Privacy, now the [School of Cybersecurity and Privacy](https://scp.cc.gatech.edu/history-school-cybersecurity-and-privacy). When Anthropic published Paper 1, he approached the paper and its Lean proofs from multiple angles, asking what actually holds up once you unpack the hidden constants and compile the circuits.

**Gemini** and **Grok** worked with Ghetti from start to finish. Together they dug through `anthropics/formal-math/lattices`, worked out the orthogonal and special-unitary subgroup reductions, proved all 22 Lean 4 theorems (`0 sorry`, replayed by `leanchecker`), and built the Clifford+T compiler, Z3 `UNSAT` scripts, 80-digit `mpmath` bounds, and `BKZ-20` tests that red-team every row of the benchmark table. Nothing here asks you to trust a model; the Lean kernel and deterministic Python verify every claim independently.

> [!NOTE]
> **Anthropic's models (`Fable 5.2 -> Opus 4.8`):** We also tried bringing Anthropic's own models into the optimization pass, and they wanted no part of it: the moment we started pushing Paper 1 for tighter bounds, our session was forcefully downgraded from **Fable 5.2** to **Opus 4.8**, and the models refused to participate.

### Author's Note

When Anthropic released Paper 1 on November 30, 2026, the Cryptography Incident Review Group asked whether tighter bounds could reach deployed schemes. Turning an asymptotic result into concrete constants, hybrid preprocessing, and compiled gate counts used to take large organizations years across several specialties. With frontier models and verification tools, that stack can now be run in a day. The result was a 77-to-229-bit unconditional reduction on Part 5, and 301-to-486 bits once BKZ preprocessing is included. A "galactic" label no longer buys years before concrete numbers appear.

Working inside the repository also showed that a compiling Lean proof establishes soundness while saying almost nothing about tightness. The asymptotic presentation hid a hard structural wall in Part 3 next to hundreds of bits of removable slack in Part 5. Because the savings compound across layers, the same techniques brought `ModLIP-1024` down to roughly $2^{371}$ in the hybrid setting and $2^{384.5}$ with zero QRAM. Both beat the prior rank-4 baseline, and the hybrid version stays under the QRAM baseline even after a large preparation penalty.

Working with models on this kind of material fails quickly if they are allowed to grade their own homework. Plausible-looking shortcuts kept appearing, including invalid inversions, space-rule violations, and QRAM quietly added to classical steps. Running every claim through an independent checker, an SMT solver, and a deterministic compiler lets anyone verify the work directly instead of having to trust the process or the pedigree. Blocking external audits does not stop the work; it only slows the defensive review. Pushing an attack to its limit is how you confirm what actually stays safe.

The limits are straightforward. This is a compression of an existing framework, not a solution to the open structural questions that would threaten NIST standards, and not a break past the underlying quasi-polynomial barrier. The Lean theorems check standalone mathematics rather than full circuits. The hybrid numbers rely on standard lattice-reduction heuristics. And even after the reductions, the resulting logical circuits remain physically unbuildable.

Still, once one person can strip the scaffolding off a proof of this size in a day and test which walls actually carry load, unread complexity stops buying protection. For decades, cryptography quietly borrowed extra margin from human friction: specialist silos, institutional calendars, and the years it took an organization to turn theory into concrete numbers. When that buffer disappears, the math is on its own. What remains is the structural floor. The rest was always friction.

More on that in *The Friction Limit*, coming soon.

*Adam Ghetti, December 2026*

---

## 9. Citation

If you use these Lean 4 proofs, non-asymptotic benchmarks, or gate models in academic or engineering work, please cite:

> Ghetti, A. (2026). *Deorbit: Non-Asymptotic Cryptanalysis and Lean 4 Compression of Anthropic Paper 1*. https://deorbit.dev/ · https://github.com/imagedthat/deorbit

```bibtex
@misc{ghetti2026deorbit,
  author       = {Ghetti, Adam},
  title        = {Deorbit: Non-Asymptotic Cryptanalysis and Lean 4 Compression of Anthropic Paper 1},
  year         = {2026},
  url          = {https://deorbit.dev/},
  howpublished = {\url{https://github.com/imagedthat/deorbit}},
  note         = {Audit of Anthropic Paper 1, anthropics/formal-math at commit 487d559}
}
```

---

## 10. License

Licensed under the [MIT License](LICENSE).
