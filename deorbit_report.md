# Deorbit: Non-Asymptotic Compression of Anthropic Paper 1 (Part 5)

*Lean 4 Kernel Formalization (`Deorbit`), Clifford+T Gate Compilation, and Minimal Special-Unitary and Orthogonal Congruence Subgroups*

**Target Upstream Repository:** `anthropics/formal-math` (`lattices/`, commit `487d55985d80f85f6b749248c513ec43eae38336`, Paper 1 Part 5 §§31–42 and Appendices A, E)  
**Lean 4 (`v4.34.1`) Formalization (`0` `sorry`, `warningAsError = true`, `leanchecker` verified):**
- [`lean_proofs/Deorbit/Part3Bounds.lean`](lean_proofs/Deorbit/Part3Bounds.lean) (`Theorems 1A–1D`)
- [`lean_proofs/Deorbit/Phase1Prep.lean`](lean_proofs/Deorbit/Phase1Prep.lean) (`Theorems P1A–P1C`)
- [`lean_proofs/Deorbit/OrthogonalSubgroup.lean`](lean_proofs/Deorbit/OrthogonalSubgroup.lean) (`Theorems P2.1(a–d)` and `P2.2`)
- [`lean_proofs/Deorbit/UnitaryAndSpecialUnitary.lean`](lean_proofs/Deorbit/UnitaryAndSpecialUnitary.lean) (`Theorems P3.2(a–c)` and `P3.3(a–d)`)
- [`lean_proofs/Deorbit/QuantumSearchAndSpace.lean`](lean_proofs/Deorbit/QuantumSearchAndSpace.lean) (`Theorems P3.1` and `P3.4`)
- [`lean_proofs/scripts/PrintAxioms.lean`](lean_proofs/scripts/PrintAxioms.lean) (Confirms all 22 theorems depend only on `{propext, Classical.choice, Quot.sound}`)

**Verification, Quantum Simulation, BKZ-20, and Audit Suite ([`run_all_verifications.py`](run_all_verifications.py)):**
- Phase 1 (`Theorem 34.3` Z3, 80-digit `mpmath`, and Clifford+T compiler): [`phase1_prep_and_gates.py`](compression_lab/phase1_prep_and_gates.py) → [`phase1_gate_results.json`](compression_lab/phase1_gate_results.json)
- Phase 2 (orthogonal/unitary subgroup checks and 65,536-amplitude quantum state-vector simulation): [`phase2_group_and_quantum_verifier.py`](compression_lab/phase2_group_and_quantum_verifier.py) → [`phase2_verification.json`](compression_lab/phase2_verification.json)
- Phase 2 unified benchmark and exhaustive $67{,}108{,}864$-element quotient enumeration: [`phase2_unified_cryptanalysis.py`](compression_lab/phase2_unified_cryptanalysis.py) → [`phase2_unified_results.json`](compression_lab/phase2_unified_results.json)
- Referee audit (blind scrambled-basis Newton-Hensel lifter and selection solver): [`phase2_referee_audit.py`](compression_lab/phase2_referee_audit.py) → [`phase2_referee_audit.json`](compression_lab/phase2_referee_audit.json)
- Adversarial audit (dense non-diagonal `2b` Gram matrix, Hadamard HNF, symmetric concrete sieve overheads): [`red_team_audit.py`](compression_lab/red_team_audit.py) → [`red_team_audit.json`](compression_lab/red_team_audit.json)
- Phase 3 upgrades (`Theorems P3.1–P3.4`): [`phase3_shored_up_upgrades.py`](compression_lab/phase3_shored_up_upgrades.py) → [`phase3_shored_up_results.json`](compression_lab/phase3_shored_up_results.json)
- Phase 4 hardening (Track A worst-case bounds across all 10 targets, `Definition 32.1` space split, Eisenstein and non-UFD $\mathbb{Z}[\sqrt{-5}]$ orders, Schnorr-Euchner `BKZ-20`, $100\times$ to $10^{12}\times$ `Prep` sensitivity): [`phase4_precommit_hardening.py`](compression_lab/phase4_precommit_hardening.py) → [`phase4_hardening_results.json`](compression_lab/phase4_hardening_results.json)

---

## 1. Summary of Results

Anthropic Paper 1 classifies its Part 5 quantum algorithms for integral lattices, Bounded Distance Decoding, and module isometries (`Theorem 37.13`, `Proposition 38.1`, `Corollary 39.8`, `Theorem 31.5`) as galactic. At rank $m = 1024$, the paper cites $2^{840}$ class-state copies in Part 1 (§8) and $2^{551}$ copies ($2^{635}$ upper bound) in Part 5 (§31.5). Adding uncompiled `poly(β)` state preparation ($2^{116.2}$ to $2^{123.1}$ T-gates per copy as written) raises worst-case compiled totals to $2^{535.5}$ to $2^{877.8}$ T-gates.

We reduce these bounds across four verified phases. Our results rest on 22 Lean 4 (`v4.34.1`) kernel-checked theorems (`leanchecker`-replayed, zero `sorry`), Z3 `UNSAT` proofs, 80-digit `mpmath` bounds, exhaustive 67-million-element quotient checks, 65,536-amplitude quantum state-vector simulations, blind non-UFD and even-determinant lifters, and Schnorr-Euchner `BKZ-20` empirical tests. We report unconditional worst-case bounds (Track A) separately from BKZ-hybrid cryptanalytic estimates (Track B).

### Track A: Unconditional worst-case quantum bounds (no heuristics)
Using Paper 1's provable dual-basis bound ($R_1 = 12 m$ from `Theorem 38.3(a)` and `Proposition 38.2(b)` on self-dual unimodular `HAWK`/`ModLIP` and `2b`-BDD), our Phase 1 to 3 circuits cut compiled worst-case T-gates by **171.6 to 228.7 bits**. On `HAWK-2048` ($m = 4096$), the unconditional count drops from $2^{665.4}$ to **$2^{476.0}$**, sitting 49.9 bits below generic half-dimension QRAM $\mathbb{Z}^m$-LIP (`[DvW22]`+`[HKKL26]`, $2^{525.9}$) and 3,415 bits below provable worst-case quantum SVP. On `ModLIP-1024` ($u = 4, m = 4096$), the unconditional count drops from $2^{706.4}$ to **$2^{522.4}$** (`-183.9` bits total: `-84.5` bits from skipping `Proposition 39.3`'s 8-fold unimodular hull $96m \to 12m$ on a self-dual lattice, plus `-99.4` bits from Burns 1 to 3), also below generic QRAM $\mathbb{Z}^m$-LIP with no heuristics. On general non-unimodular `Gen-ModLIP-1024` (`Theorem 31.5`, $m = 2048$), Track A keeps `Proposition 39.3`'s 8-fold hull ($R_1 = 96m$) and drops **77.0 bits** ($2^{784.7} \to 2^{707.7}$; or **156.2 bits** to $2^{628.5}$ in the unimodular special case $R_1 = 12m$).

### Track B: Concrete BKZ-hybrid estimates (GSA and symmetric `[BDGL16]` overheads)
Pre-reducing the dual lattice with BKZ-$\beta^*$ cuts total concrete T-gates by **313 to 486 bits** (`Q-Hyb`) and **301 to 470 bits** (`Zero-QRAM`). Every target at $m \ge 2048$ satisfies $\beta^* < \beta_{\text{direct LIP}}$, so BKZ alone cannot solve the instance.

- **`HAWK-1024` ($u=2, m=2048$):** **$2^{250.2}$ T-gates** (`Q-Hyb`) and **$2^{261.1}$ T-gates with zero QRAM** (`0-QRAM`), on $2^{38.4}$ to $2^{43.9}$ logical qubits. This beats generic QRAM $\mathbb{Z}^m$-LIP ($2^{272.9}$) by 22.7 bits (11.8 bits with zero QRAM) and generic classical $\mathbb{Z}^m$-LIP ($2^{315.4}$) by 65.2 bits. *(For rank-2 $\mathrm{SL}_2$ `HAWK` specifically, `[SW26]` provides a faster classical reduction to dimension $n/2+1$ SVP: $2^{146.7}$ QRAM / $2^{166.2}$ classical at `HAWK-1024`.)*
- **`ModLIP-512` ($u=4, m=2048$) and `ModLIP-1024` ($u=4, m=4096$, outside `[SW26]`):** **$2^{267.8}$** and **$2^{371.1}$ T-gates** ($2^{273.1}$ and $2^{384.5}$ with zero QRAM). Both beat generic QRAM $\mathbb{Z}^m$-LIP by 5.1 to 154.8 bits. Against the dedicated rank-4 reduction of `[LJP26, Theorem 4]` (dim $3n/2+1$ $\sqrt{2}$-SVP), `[LJP26]` is faster at `ModLIP-512` ($2^{209.9}$ QRAM / $2^{240.9}$ classical), whereas at `ModLIP-1024` (dim $1537$: $2^{399.5}$ QRAM `[HKKL26]`, $2^{465.2}$ classical `[BDGL16]`) Deorbit beats `[LJP26]` by **28.4 bits quantum** and **80.7 bits against classical `[LJP26]`** with zero QRAM.
- **General non-orthonormal `ModLIP` (`Theorem 31.5`, $m=2048$, outside `[SW26]`, `[LJP26]`, and `[DvW22]`):** **$2^{369.7}$ T-gates** ($2^{383.0}$ with zero QRAM) versus concrete `Q-SVP` at $2^{546.3}$ (a 176.6-bit reduction, or 156.0 bits below `[HKKL26]` QRAM SVP at $2^{525.7}$).
- **Bounded Distance Decoding (`2b`-BDD, under Paper 1 `Definition 32.1`):**
  - *Poly-space forward sequential-$q$* (mid-circuit reset valid, including `Proposition 38.1`'s $\lceil\frac{1}{2}\log_2(2q)\rceil$ union-bound factor): **$2^{253.1}$ T-gates** ($\beta^* = 832$) on $2^{44.8}$ qubits at $m = 1024$ (30.1 bits below `Q-SVP/BDD` at $2^{283.2}$), and **$2^{440.0}$ T-gates** ($\beta^* = 1576$; $2^{460.1}$ zero QRAM at $\beta^* = 1448$) on $2^{55.5}$ to $2^{55.8}$ qubits at $m = 4096$ (85.9 bits below generic `Q-LIP` at $2^{525.9}$ and 632.7 bits below `Q-SVP/BDD` at $2^{1072.7}$).
  - *Coherent Grover-$\sqrt{q}$* (`Theorem P3.1`, in `Theorem 38.3(c)`'s coherent-space regime): **$2^{246.0}$ T-gates** at $m = 1024$ ($\beta^* = 824$, $2^{203.2}$ coherent qubits) and **$2^{435.1}$ T-gates** at $m = 4096$ (`c_mod = 3.0`, $\beta^* = 1528$; $2^{440.0}$ at `c_mod = 4.0`, $\beta^* = 1576$, $2^{373.3}$ coherent qubits), saving 4.9 to 7.1 bits when coherent space is unconstrained.

---

## 2. Track A (Unconditional Worst-Case) and Track B (Concrete Hybrid) Benchmarks

> [!IMPORTANT]
> **Three-tier evidence model and symmetric accounting:**
> - **Formal (Lean 4 + Z3 `UNSAT`):** Machine-checked algebraic identities, subgroup closure and lifting theorems, Hilbert-space invariance, and real inequalities ([`lean_proofs/`](lean_proofs/README.md) and Z3 scripts). These verify standalone mathematical components rather than end-to-end `Crypto.Prog` quantum circuits.
> - **Analytical (Track A, zero lattice-reduction heuristics):** Uses Paper 1's provable dual Gram-Schmidt bound $R_1 = 12 m$ (`Theorem 38.3(a)` / `Proposition 38.2(b)`) on self-dual unimodular `HAWK`/`ModLIP` and `2b`-BDD, and retains `Proposition 39.3`'s 8-fold hull $R_1 = 96 m$ on general non-unimodular `Gen-ModLIP-1024`. Gate counts come from our explicit analytical Clifford+T resource estimator ([`phase1_prep_and_gates.py`](compression_lab/phase1_prep_and_gates.py), incorporating fixed-degree polynomial evaluation, 4-T Toffoli accounting, and pessimistic Hadamard HNF and selection-solver gates inside `Prep`) rather than a Lean-extracted circuit upper bound.
> - **Heuristic (Track B, BKZ + GSA + sieving):** Applies identical Lattice Estimator concrete sieving gate overheads (`+20.0` bits quantum, `+16.4` bits classical `[BDGL16]`) to both our BKZ-$\beta^*$ preprocessor (including the `log2(8m)` tour factor) and all baselines (`Q-LIP`, `C-LIP`, `Q-SVP`, `[SW26]`, `[LJP26]`). It also includes pessimistic $\omega = 3$ Hadamard-bound HNF costs inside `Prep` and the exact $1/\sqrt{2}$ dual-determinant scaling of `2b` lattices.
> - Generic half-dimension $\mathbb{Z}^m$-LIP columns use `[DvW22]` ($m/2$ SVP) with `[HKKL26]` (`0.1235 m + 20.0`) and `[BDGL16]` (`0.146 m + 16.4`). Dedicated module reductions (`[SW26]` for $u=2$ `HAWK`, `[LJP26]` for $u=4$ standard Hermitian) are listed separately in Section 1 and the table footnote.

| Target ($m = \text{rank}_{\mathbb{Z}}$) | Paper 1 Worst-Case | **Track A: Unconditional Worst-Case** | **Track B: Q-Hyb ($\beta^*$)** | **Track B: Low-Qubit (Qubits)** | **Track B: Zero-QRAM ($\beta^*$)** | Concrete Q-LIP (`[DvW22]`+`[HKKL26]`) | Concrete C-LIP (`[DvW22]`+`[BDGL16]`) | Concrete Q-SVP / BDD |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **HAWK-512** ($u=2, m=1024$) | $2^{535.5}$ | **$2^{363.8}$** *($-171.6$ b)* | $2^{183.4}$ ($584$) | $2^{185.7}$ (**$2^{35.5}$** q) | $2^{190.7}$ ($552$) | $2^{146.5}$ | $2^{165.9}$ | **$2^{283.2}$** *($-99.8$ b)* |
| **HAWK-1024** ($u=2, m=2048$) | $2^{598.4}$ | **$2^{417.9}$** *($-180.5$ b)* | **$2^{250.2}$** ($824$) | **$2^{255.0}$** (**$2^{38.4}$** q) | **$2^{261.1}$** ($760$) | **$2^{272.9}$** *($-22.7$ b)* | **$2^{315.4}$** *($-65.2$ b)* | **$2^{546.3}$** *($-296.1$ b)* |
| **HAWK-2048** ($u=2, m=4096$) | $2^{665.4}$ | **$2^{476.0}$** *($-189.3$ b)* | **$2^{352.5}$** ($1208$) | **$2^{357.7}$** (**$2^{40.7}$** q) | **$2^{364.8}$** ($1136$) | **$2^{525.9}$** *($-173.4$ b)* | **$2^{614.4}$** *($-261.9$ b)* | **$2^{1072.7}$** *($-720.2$ b)* |
| **ModLIP-512** ($u=3, m=1536$) | $2^{591.9}$ | **$2^{419.9}$** *($-171.9$ b)* | $2^{228.9}$ ($736$) | $2^{233.1}$ (**$2^{37.1}$** q) | **$2^{233.9}$** ($688$) | $2^{209.7}$ | **$2^{240.7}$** *($-11.8$ b)* | **$2^{414.8}$** *($-185.9$ b)* |
| **ModLIP-512** ($u=4, m=2048$) | $2^{637.4}$ | **$2^{461.8}$** *($-175.7$ b)* | **$2^{267.8}$** ($872$) | **$2^{268.8}$** (**$2^{38.4}$** q) | **$2^{273.1}$** ($824$) | **$2^{272.9}$** *($-5.1$ b)* | **$2^{315.4}$** *($-47.6$ b)* | **$2^{546.3}$** *($-278.5$ b)* |
| **ModLIP-1024** ($u=4, m=4096$) | $2^{706.4}$ | **$2^{522.4}$** *($-183.9$ b)* | **$2^{371.1}$** ($1280$) | **$2^{377.8}$** (**$2^{40.7}$** q) | **$2^{384.5}$** ($1200$) | **$2^{525.9}$** *($-154.8$ b)* | **$2^{614.4}$** *($-243.3$ b)* | **$2^{1072.7}$** *($-701.6$ b)* |
| **Gen-ModLIP-1024** (`Thm 31.5`, $m=2048$) | $2^{784.7}$ | **$2^{707.7}$** *($-77.0$ b)* | **$2^{369.7}$** ($1280$) | **$2^{376.6}$** (**$2^{40.8}$** q) | **$2^{383.0}$** ($1136$) | *N/A (fails)* | *N/A (fails)* | **$2^{546.3}$** *($-176.6$ b)* |
| **`2b`-BDD** ($t \in \Lambda^\#, q=1, m=1024$) | $2^{714.6}$ | **$2^{489.7}$** *($-224.8$ b)* | $2^{244.8}$ ($824$) | $2^{255.6}$ (**$2^{45.5}$** q) | $2^{252.1}$ ($760$) | $2^{146.5}$ | $2^{165.9}$ | **$2^{283.2}$** *($-38.4$ b)* |
| **`2b`-BDD Poly-Space Seq-$q$** ($m=1024$) | $2^{739.5}$ | **$2^{515.1}$** *($-224.4$ b)* | $2^{253.1}$ ($832$) | $2^{253.1}$ (**$2^{44.8}$** q) | $2^{270.0}$ ($824$) | $2^{146.5}$ | $2^{165.9}$ | **$2^{283.2}$** *($-30.1$ b)* |
| **`2b`-BDD Poly-Space Seq-$q$** ($m=4096$) | $2^{877.8}$ | **$2^{649.1}$** *($-228.7$ b)* | **$2^{440.0}$** ($1576$) | **$2^{440.0}$** (**$2^{55.5}$** q) | **$2^{460.1}$** ($1448$) | **$2^{525.9}$** *($-85.9$ b)* | **$2^{614.4}$** *($-174.4$ b)* | **$2^{1072.7}$** *($-632.7$ b)* |
| **`2b`-BDD Coherent Grover-$\sqrt{q}$** ($m=1024$) | N/A | N/A | $2^{246.0}$ ($824$) | *($2^{203.2}$ coh. q)* | $2^{257.6}$ ($760$) | $2^{146.5}$ | $2^{165.9}$ | **$2^{283.2}$** *($-37.2$ b)* |

*Track A decomposition and dedicated baselines: On self-dual unimodular `HAWK`/`ModLIP`, skipping Paper 1's 8-fold unimodular hull (`96m -> 12m`) accounts for `66.5` to `84.5` bits of the Track A drop (`84.5` bits on `ModLIP-1024`, $2^{706.4} \to 2^{621.9}$), and Burns 1 to 3 account for the remaining `97.2` to `110.8` bits (`99.4` bits on `ModLIP-1024`, $2^{621.9} \to 2^{522.4}$). On `Gen-ModLIP-1024`, the table shows the general non-unimodular Track A bound ($R_1 = 96m$: $2^{784.7} \to 2^{707.7}$, $-77.0$ b); if the pair lattice is unimodular ($R_1 = 12m$), Track A drops to $2^{628.5}$ ($-156.2$ b). Dedicated rank-2 and rank-4 concrete SVP reductions: `[SW26]` (dim $n/2+1$) gives $2^{83.5}$/$2^{91.4}$ (`HAWK-512`), $2^{146.7}$/$2^{166.2}$ (`HAWK-1024`), and $2^{273.1}$/$2^{315.7}$ (`HAWK-2048`) under `[HKKL26]`/`[BDGL16]`. `[LJP26]` (dim $3n/2+1$, rank-4 standard Hermitian only) gives $2^{209.9}$/$2^{240.9}$ (`ModLIP-512`, $u=4$) and $2^{399.5}$/$2^{465.2}$ (`ModLIP-1024`, $u=4$, beaten by Deorbit at $2^{371.1}$ `Q-Hyb` and $2^{384.5}$ `Zero-QRAM`).*

---

## 3. Lean 4 (`v4.34.1`) Kernel-Verified Theorem Ledger

Every theorem in [`lean_proofs/`](lean_proofs/README.md) compiles under `leanprover/lean4:v4.34.1` (`warningAsError = true`), passes `leanchecker Solution`, and is audited by [`scripts/PrintAxioms.lean`](lean_proofs/scripts/PrintAxioms.lean). None uses `sorry`, and all depend only on `{propext, Classical.choice, Quot.sound}`.

| Theorem ID | Lean 4 Declaration and File | Universal Statement Proved in Lean 4 |
| :--- | :--- | :--- |
| **`1A–1D`** | `part3_1A_root_linear_bound` .. `part3_1D_decoupled_sketching_theta` ([`Part3Bounds.lean`](lean_proofs/Deorbit/Part3Bounds.lean)) | Linear root bound $1 + 2l \le 2(1+l)$, affine split bootstrap $c(l)$, exact optimal $\alpha^*$ removing the `172×` `CM = 27.7M` cross-multiplication, and quadratic sketching $\Theta = 6 i n_s^2 + 1$. |
| **`P1A`** | `phase1_P1A_generalized_smoothing_gap` ([`Phase1Prep.lean`](lean_proofs/Deorbit/Phase1Prep.lean)) | For all $c \ge 3$, $\frac{4}{5}(1 - 1/c)^2 - 1/c^2 \ge \frac{11}{45} > \frac{15}{64}$ and $1/c < 1/2$. |
| **`P1B`** | `phase1_P1B_samples_tight_coeff` ([`Phase1Prep.lean`](lean_proofs/Deorbit/Phase1Prep.lean)) | Tight `Lemma 34.8` `Samples` prefactors $< 3.396$ ($s = 1/4$) and $< 2.359$ ($s = 3/10$) vs. Paper 1's `8`. |
| **`P1C`** | `phase1_P1C_factored_F_prime_associativity` ([`Phase1Prep.lean`](lean_proofs/Deorbit/Phase1Prep.lean)) | For all $r, \nu \in \mathbb{N}$ and `[CommRing R]`, $s (T^T G T) = ((s T^T) G) T$, reducing `O(r ν^2)` to `2 r^2 ν + r^3`. |
| **`P2.1(a–d)`** | `theorem_P2_1a_closure` .. `theorem_P2_1d_mod4_skew` ([`OrthogonalSubgroup.lean`](lean_proofs/Deorbit/OrthogonalSubgroup.lean)) | Subgroup closure, two-sided inverse, Hensel step $A \mapsto A - 2^{t-1} B_0$, and mod-4 zero-diagonal skew-symmetry ($2 \mid A_{ii}$, $2 \mid (A_{ki}+A_{ik})$) of $\mathcal{O}_\kappa(G)$ for all $r \in \mathbb{N}$ and symmetric $G \in M_r(\mathbb{Z})$. |
| **`P2.2`** | `theorem_P2_2_2b_width_reduction` ([`OrthogonalSubgroup.lean`](lean_proofs/Deorbit/OrthogonalSubgroup.lean)) | For all $m \ge 1$ and $d \in \mathbb{N}$, $6\binom{m}{2} + 2m^2 + (2d+6)m + 6d + 2 = 5m^2 + (2d+3)m + 6d + 2$ (`14m^2 -> 5m^2`). |
| **`P3.1`** | `theorem_P3_1_bdd_uniqueness` ([`QuantumSearchAndSpace.lean`](lean_proofs/Deorbit/QuantumSearchAndSpace.lean)) | Unique BDD below distance $1/2$ in any integral lattice ($\lVert z_1\rVert < 1/2 \land \lVert z_2\rVert < 1/2 \implies z_1 = z_2$). |
| **`P3.2(a–c)`** | `theorem_P3_2a_unitary_closure` .. `theorem_P3_2c_mod4_skew_surjectivity` ([`UnitaryAndSpecialUnitary.lean`](lean_proofs/Deorbit/UnitaryAndSpecialUnitary.lean)) | Determinant-free unitary closure, quadratic Newton-Hensel step $x \mapsto x - 2^{t-1} s$, and mod-4 skew-adjoint surjectivity over any `StarRing R`, with no unimodularity requirement. |
| **`P3.3(a–d)`** | `theorem_P3_3a_reflection_det_pm1` .. `theorem_P3_3d_su_layer_dimension` ([`UnitaryAndSpecialUnitary.lean`](lean_proofs/Deorbit/UnitaryAndSpecialUnitary.lean)) | Exact reflection determinant $\det(\operatorname{diag}(\varepsilon)) \in \{+1, -1\}$ over any `[IsDomain A]`, exact signed multiplicative closure $d \equiv \pm 1 \pmod{c A}$ of $\mathcal{SU}^\pm_\kappa$ (excluding spurious $d^2 \equiv 1$ roots such as $5^2 \equiv 1 \pmod 8$), exact $2\times 2$ (`HAWK`) expansion $\det(1 + s X) = 1 + s\operatorname{tr}(X) + s^2\det(X)$ with full-depth $2 \mid \operatorname{tr}(X)$ witness through $j = \kappa - 1$, and $\mathfrak{su}_u$ layer floor $\frac{u^2 n}{2} - \frac{n}{2} = \frac{(u^2-1)n}{2}$. |
| **`P3.4`** | `theorem_P3_4_hiding_pointwise_fixed` ([`QuantumSearchAndSpace.lean`](lean_proofs/Deorbit/QuantumSearchAndSpace.lean)) | Cauchy-Schwarz pointwise invariance $\lVert\Phi\rVert=1 \land \lVert U\Phi\rVert=1 \land \langle\Phi, U\Phi\rangle = 1 \implies U\Phi = \Phi$, justifying $i \cdot d_{\text{sel}}$-qubit quotient registers $\mathbb{C}[\Gamma/\Gamma_i]$ (`31×` tree-register cut on `HAWK-1024`, peak-qubit driver on `2b`-BDD; paired with joint $(c_{\text{mod}}, \theta)$ tuning + `Lemma 32.11` reset for the `45.6×` peak cut on `HAWK-1024`). |

---

## 4. Phase 4 Empirical and Sensitivity Checks ([`phase4_precommit_hardening.py`](compression_lab/phase4_precommit_hardening.py))

1. **Order-agnostic non-cyclotomic and non-UFD even-determinant CM orders:**
   Using generic `A_- = ker_Z(I_n + Conj_A)` without $G^{-1}$ inversion, `Theorems P3.2` and `P3.3` pass `256/256` blind lifts on Eisenstein integers $A = \mathbb{Z}[\zeta_3]$ ($u = 3$, $2$ inert, $\det G = 27 > 1$, $D = 18 \to \mathcal{U}_\kappa = 9 \to \mathcal{SU}^\pm_\kappa = 8$) and `8/8` blind lifts on the class-number-2 non-UFD order $A = \mathbb{Z}[\sqrt{-5}]$ ($u = 2$, even determinant $\det G = 400$, $D = 8 \to \mathcal{U}_\kappa = 4 \to \mathcal{SU}^\pm_\kappa = 3$).
2. **Schnorr-Euchner `BKZ-20` empirical dual Gram-Schmidt check:**
   We ran multi-tour Schnorr-Euchner `BKZ-20` on three scrambled dual lattices: `HAWK` ($m = 64$: $R_1 = 1.0000 \le 2.2284$ GSA), `2b` ($m = 60$: $R_1 = 0.7071 \le 1.4976$ GSA), and prime-determinant Goldstein-Mayer ($m = 54, p = 2^{30}+3$: `BKZ-20` lowers LLL $R_1$ from `3.0000` to `2.6458 <= 2.8840` GSA). All three empirical dual profiles stay below the GSA model.
3. **Extreme pessimistic `Prep` sensitivity ($100\times$ to $10^{12}\times$, with explicit HNF and selection-solver gates):**
   Multiplying every reversible arithmetic, HNF, and selection gate inside `Prep` by $100\times$ (`+6.64b`), $1{,}000\times$ (`+9.97b`), $10^6\times$ (`+19.93b`), or $10^{12}\times$ (`+39.86b`) triggers automatic re-balancing of BKZ blocksize $\beta^*$:
   - **`ModLIP-1024` (`Q-Hyb`):** $2^{371.1}$ ($1\times$) $\to$ $2^{376.4}$ ($100\times$, `+5.27b`) $\to$ $2^{377.1}$ ($1{,}000\times$, `+5.97b`) $\to$ $2^{385.8}$ ($10^6\times$, `+14.71b`, still 13.7 bits below dedicated `[LJP26]` $2^{399.5}$) $\to$ **$2^{397.8}$ ($10^{12}\times$, `+26.65b`, still 1.7 bits below `[LJP26]` $2^{399.5}$)**.
   - **`ModLIP-1024` (`Zero-QRAM`):** $2^{384.5}$ ($1\times$) $\to$ $2^{390.9}$ ($100\times$) $\to$ $2^{394.3}$ ($1{,}000\times$) $\to$ **$2^{399.2}$ ($10^6\times$, still 0.3 bits below QRAM `[LJP26]` $2^{399.5}$)** $\to$ $2^{411.0}$ ($10^{12}\times$, still 54.2 bits below classical `[LJP26]` $2^{465.2}$).
   - **`HAWK-1024` (`Q-Hyb`):** $2^{250.2}$ ($1\times$) $\to$ $2^{256.8}$ ($100\times$, `+6.58b`) $\to$ $2^{258.3}$ ($1{,}000\times$, `+8.05b`) $\to$ **$2^{265.2}$ ($10^6\times$, `+14.93b`, still 7.7 bits below generic `Q-LIP` $2^{272.9}$)** $\to$ $2^{279.1}$ ($10^{12}\times$, crossing generic `Q-LIP` between $10^9\times$ and $10^{12}\times$).
4. **Classical RAM vs. QRAM accounting (`phase3_shored_up_results.json`):**
   `Zero-QRAM` eliminates quantum RAM entirely, not classical RAM: classical BKZ-$\beta^*$ sieving still requires $2^{0.2075\beta^*}\cdot 64\beta^*$ bits of classical memory. Even so, because $\beta^* < \beta_{\text{direct}}$, Deorbit needs substantially less memory than competing attacks: on `ModLIP-1024`, `Zero-QRAM` ($\beta^* = 1200$) uses $2^{265.2}$ bits of classical RAM (zero QRAM) versus $2^{335.5}$ bits for `[LJP26]` (dim $1537$; 70.3 bits less RAM, and `Q-Hyb` at $\beta^* = 1280$ uses $2^{281.9}$ bits of QRAM, 53.6 bits less). On `Gen-ModLIP-1024`, `Zero-QRAM` ($\beta^* = 1136$) uses $2^{251.9}$ bits vs. $2^{442.0}$ bits for `C-SVP`/`Q-SVP` (190.1 bits less); on `2b`-BDD ($m = 4096$), `Zero-QRAM` ($\beta^* = 1448$) uses $2^{317.0}$ bits vs. $2^{442.0}$ bits for `C-LIP`/`Q-LIP` (125.0 bits less).

---

## 5. References

- **Anthropic Paper 1:** *Galactic quasi-polynomial quantum algorithms for integral and module lattices*, [`anthropics/formal-math`](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336/lattices) (`lattices/`, commit `487d55985d80f85f6b749248c513ec43eae38336`, Nov. 30, 2026).
- **`[BDGL16]`:** A. Becker, L. Ducas, N. Gama, and T. Laarhoven, *New directions in nearest neighbor searching with applications to lattice sieving*, SODA 2016.
- **`[DPPvW22]`:** L. Ducas, E. W. Postlethwaite, L. N. Pulles, and W. van Woerden, *Hawk: module LIP makes lattice signatures fast, compact and simple*, ASIACRYPT 2022 (`ePrint 2022/1155`).
- **`[DvW22]`:** L. Ducas and W. van Woerden, *On the lattice isomorphism problem, quadratic forms, remarkable lattices, and cryptography*, EUROCRYPT 2022 (`ePrint 2021/1332`).
- **`[HKKL26]`:** M. Hhan, J. Kim, S. Kim, and T. Laarhoven, *Superlattice methods for the shortest vector problem and discrete Gaussian sampling*, `ePrint 2026/2761` (2026).
- **`[LJP26]`:** H. Luo, K. Jiang, and Y. Pan, *Lifting symmetries for dimension reduction in module-LIP: rank 2 and rank 4*, `ePrint 2026/2198` (2026).
- **`[SW26]`:** Z. Straznickas and S. A. Weis, *HAWK-$n$ key recovery reduces to SVP in dimension $n/2 + 1$*, `ePrint 2026/1593` (2026).
- **`[YLC14]`:** T. J. Yoder, G. H. Low, and I. L. Chuang, *Fixed-point quantum search with an optimal number of queries*, Phys. Rev. Lett. 113, 210501 (2014).
