# Verification Record — `nonconvergent-bounded-orbits-94-176`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `nonconvergent-bounded-orbits-94-176-lean.zip`
- **SHA-256:** `47732ee2e695c0f57a70618b6311b00a67c6601db79aef777d93d940537ba2b3`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-nonconvergent-bounded-orbits-94-176/nonconvergent-bounded-orbits-94-176-lean`
- **Build Command:** `lake -d /tmp/verify-nonconvergent-bounded-orbits-94-176/nonconvergent-bounded-orbits-94-176-lean build`
- **Result:** `Build completed successfully (6609 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **15** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **22** audited declarations (the 15 headline theorems plus 7 internal structural theorems across `NonconvergentOrbits`) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `uniform_eventual_absorbing_bounds` | `[Mathlib, Init]` (`26` consts) | `[propext, Classical.choice, Quot.sound]` |
| `shared_unit_circle_spectrum` | `[Init, Mathlib]` (`48` consts) | `[propext, Classical.choice, Quot.sound]` |
| `herman_circle_lift_aperiodic` | `[Mathlib, Init]` (`39` consts) | `[propext, Classical.choice, Quot.sound]` |
| `equilibrium_and_boundary_case_94` | `[Init, Mathlib]` (`39` consts) | `[propext, Classical.choice, Quot.sound]` |
| `linearization_and_spectrum_case_94` | `[Init, Mathlib]` (`113` consts) | `[propext, Classical.choice, Quot.sound]` |
| `transversality_case_94` | `[Init, Mathlib]` (`78` consts) | `[propext, Classical.choice, Quot.sound]` |
| `taylor_and_lyapunov_case_94` | `[Init, Mathlib]` (`97` consts) | `[propext, Classical.choice, Quot.sound]` |
| `neimark_sacker_hypotheses_case_94` | `[Init, Mathlib]` (`158` consts) | `[propext, Classical.choice, Quot.sound]` |
| `conjecture_5_94_2_conditional` | `[Mathlib, Init]` (`66` consts) | `[propext, Classical.choice, Quot.sound]` |
| `equilibrium_and_boundary_case_176` | `[Init, Mathlib]` (`40` consts) | `[propext, Classical.choice, Quot.sound]` |
| `linearization_and_spectrum_case_176` | `[Init, Mathlib]` (`113` consts) | `[propext, Classical.choice, Quot.sound]` |
| `transversality_case_176` | `[Init, Mathlib]` (`83` consts) | `[propext, Classical.choice, Quot.sound]` |
| `taylor_and_lyapunov_case_176` | `[Init, Mathlib]` (`97` consts) | `[propext, Classical.choice, Quot.sound]` |
| `neimark_sacker_hypotheses_case_176` | `[Init, Mathlib]` (`158` consts) | `[propext, Classical.choice, Quot.sound]` |
| `conjecture_5_176_2_conditional` | `[Mathlib, Init]` (`66` consts) | `[propext, Classical.choice, Quot.sound]` |

- **Automated Audit Verifier:** Automated `#statement_constants` & `#print axioms` log check -> `AUDIT_OK`.

## 3. Independent Exact-Arithmetic & Numerical Check (`checks/`)

- **Command:** `python3 -I checks/verify_nonconvergent_94_176.py`
- **Output:**
  - `Case #94  (0, 5, 1/2):       3-route exact d = -8291/1833192 (-0.004522712), m'(1/2) = -40/207, R4 bound = 5/144`
  - `Case #176 (4/3, 11/3, 1/4):  3-route exact d = -9587/2146176 (-0.004467015), m'(1/4) = -5/18, R4 bound = 23/720`
  - `Case #94  at C=0.99*(1/2):   sim half-width = 0.16475 vs pred = 0.16341, rot = 0.133789 (lim 0.133860)`
  - `Case #176 at C=0.99*(1/4):   sim half-width = 0.14029 vs pred = 0.13940, rot = 0.133802 (lim 0.133860)`
  - `PASS (0.316s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/nonconvergent-bounded-orbits-94-176.pdf` (`19` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `nonconvergent-bounded-orbits-94-176-lean.zip` (`6609` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `15` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `22` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/nonconvergent-bounded-orbits-94-176.pdf` (`19` pages) all verified.
