#!/usr/bin/env python3
"""
run_all_verifications.py: Deorbit End-to-End CI Verification Runner (Lean 4 Kernel + Z3 + mpmath + Quantum Sim + BKZ)

Deorbit: bringing Anthropic Paper 1's "galactic" lattice algorithms closer back to earth.

Executes:
  1. Lean 4 (`v4.34.1`) `lake build` + `leanchecker` + `scripts/PrintAxioms.lean` axiom audit:
     Verifies all 22 formalized theorems (`Deorbit` and Palomar `Solution`) compile with
     `warningAsError = true`, pass `leanchecker`, and depend only on standard Lean axioms
     `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`).
  2. Complete Python Formal & Simulation Suite (10 scripts):
     - Z3 `UNSAT` proofs (Part 3 `1A-1E`, Phase 1 `P1A-P1C`, Phase 3 `P3.1`)
     - 80-digit `mpmath` parameter & tail-bound verifiers
     - 65,536-amplitude quantum state-vector simulation & 67,108,864-element `2b` quotient check
     - Blind scrambled-basis lifters (including even-determinant `det(G) = 20,736`, Eisenstein `Z[zeta_3]`,
       and class-number-2 non-UFD `Z[sqrt(-5)]`)
     - Schnorr-Euchner `BKZ-20` empirical dual Gram-Schmidt verification & red-team sensitivity audits.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_DIR = ROOT / "lean_proofs"
LAB_DIR = ROOT / "compression_lab"
VENV_PY = LAB_DIR / ".venv" / "bin" / "python"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_bin_dir() -> Path | None:
    local_tc = ROOT / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin"
    if (local_tc / "lake").exists():
        return local_tc
    home_tc = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin"
    if (home_tc / "lake").exists():
        return home_tc
    home_elan_shims = Path.home() / ".elan" / "bin"
    if (home_elan_shims / "lake").exists():
        return home_elan_shims
    if shutil.which("lake") is not None:
        return None  # already on PATH
    raise RuntimeError("Lean 4 `lake` binary not found in .elan, ~/.elan, or PATH")


def verify_lean4_kernel() -> dict:
    tc_bin = find_lean_bin_dir()
    env = os.environ.copy()
    if tc_bin is not None:
        env["PATH"] = f"{tc_bin}:{env.get('PATH', '/usr/bin:/bin')}"

    t0 = time.time()
    print("[1/3] Running `lake build` in lean_proofs/ (warningAsError = true)...")
    subprocess.run(["lake", "build", "Statements", "Deorbit", "Solution", "Challenge"], cwd=LEAN_DIR, env=env, check=True)

    print("[2/3] Replaying compiled environment through `leanchecker Solution`...")
    subprocess.run(["lake", "env", "leanchecker", "Solution"], cwd=LEAN_DIR, env=env, check=True)

    print("[3/3] Auditing theorem axioms via `lake env lean scripts/PrintAxioms.lean`...")
    proc = subprocess.run(
        ["lake", "env", "lean", "scripts/PrintAxioms.lean"],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout.strip()
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    assert len(lines) == 22, f"Expected 22 theorem axiom reports, got {len(lines)}:\n{out}"

    verified_theorems = []
    for ln in lines:
        if "does not depend on any axioms" in ln:
            thm = ln.split("'")[1]
            verified_theorems.append((thm, []))
            continue
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
        assert m is not None, f"Unexpected PrintAxioms output line: {ln}"
        thm_name = m.group(1)
        axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
        bad = set(axioms) - ALLOWED_AXIOMS
        assert not bad, f"DISALLOWED AXIOM(S) {bad} in {thm_name}! Full line: {ln}"
        verified_theorems.append((thm_name, axioms))
        print(f"  [LEAN KERNEL OK] {thm_name} -> {axioms}")

    elapsed = round(time.time() - t0, 2)
    print(f"  => All {len(verified_theorems)} Lean 4 theorems kernel-verified & `leanchecker`-replayed in {elapsed}s (0 sorryAx!).\n")
    return {"theorem_count": len(verified_theorems), "elapsed_sec": elapsed}


def verify_python_suites() -> list[dict]:
    scripts = [
        "z3_part3_compressor.py",
        "part5_sieve_compressor.py",
        "empirical_lattice_lab.py",
        "phase1_prep_and_gates.py",
        "phase2_group_and_quantum_verifier.py",
        "phase2_unified_cryptanalysis.py",
        "phase2_referee_audit.py",
        "red_team_audit.py",
        "phase3_shored_up_upgrades.py",
        "phase4_precommit_hardening.py",
    ]
    py_exe = str(VENV_PY) if VENV_PY.exists() else sys.executable
    results = []
    for idx, scr in enumerate(scripts, 1):
        t0 = time.time()
        print(f"[Python {idx}/{len(scripts)}] Executing {scr}...")
        subprocess.run([py_exe, str(LAB_DIR / scr)], cwd=LAB_DIR, check=True, stdout=subprocess.DEVNULL)
        dt = round(time.time() - t0, 2)
        print(f"  [PASS] {scr} ({dt}s)")
        results.append({"script": scr, "elapsed_sec": dt})
    return results


def main() -> None:
    print("=" * 96)
    print("DEORBIT MASTER VERIFICATION SUITE: LEAN 4.34.1 KERNEL + Z3 SMT + 80-DPS MPMATH + QUANTUM SIM + BKZ-20")
    print("=" * 96)
    lean_res = verify_lean4_kernel()
    py_res = verify_python_suites()
    print("\n" + "=" * 96)
    print(
        f"ALL CHECKS PASSED: {lean_res['theorem_count']} Lean 4 theorems (0 sorryAx, leanchecker OK) "
        f"+ {len(py_res)}/10 formal/simulation Python suites exited 0."
    )
    print("=" * 96)


if __name__ == "__main__":
    main()
