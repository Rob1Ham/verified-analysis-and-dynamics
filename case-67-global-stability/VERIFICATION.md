# Verification Record — `case-67-global-stability`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `case-67-global-stability-lean.zip`
- **SHA-256:** `af9b70e94ab0d1c5af990836835b116b2a4cf024ced66389190048af9f8e7d75`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-case-67-global-stability/case-67-global-stability-lean`
- **Build Command:** `lake -d /tmp/verify-case-67-global-stability/case-67-global-stability-lean build`
- **Result:** `Build completed successfully (6639 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **12** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **31** audited declarations (`12` headline theorems + `19` internal structural theorems) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (31 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `Case67Statements.case67_orbit_existence_and_absorbing_box` | `[Mathlib, Init]` (`44` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case67_unnormalized_gas_iff` | `[Mathlib, Init]` (`44` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case67_gas_A_ge_one` | `[Mathlib, Init]` (`51` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case67_exact_jury_stability_domain` | `[Mathlib, Init]` (`54` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case67_jin_li_sun_refutation` | `[Init, Mathlib]` (`85` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case67_schwarzian_sum_of_squares_and_gas` | `[Mathlib, Init]` (`64` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case67_three_piece_quadratic_gas` | `[Mathlib, Init]` (`54` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case67_eventual_log_box_contraction_gas` | `[Init, Mathlib]` (`95` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case67_benchmark_3div5_thompson_gas` | `[Init, Mathlib]` (`90` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case66_sage_lyapunov_benchmark_gas` | `[Init, Mathlib]` (`52` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case66_newton_polytope_obstruction` | `[Mathlib, Init]` (`36` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case67Statements.case66_and_case67_log_volume_determinants` | `[Mathlib, Init]` (`69` consts) | `[propext, Classical.choice, Quot.sound]` |

Audited internal structural declarations (all `[propext, Classical.choice, Quot.sound]`):
`existsUnique_case67_orbit`, `case67_absorbing_box`, `case67_envelope_gas`, `case67_charPoly_trichotomy`, `case67_jury_param_trichotomy`, `jin_li_sun_2025_thm6_counterexample`, `jin_li_sun_aux_map_obstruction`, `case67_schwarzian_identity`, `case67Phi_no_distinct_two_cycle`, `case67_schwarzian_gas`, `case67_threePiece_quadratic_gas`, `case67_gas_of_one_le_A`, `iv67EucMVIter_sound`, `case67_log_jacobian_grid_sound`, `case67_benchmark_3div5_gas`, `case66_sage_benchmark_gas`, `case66_newton_polytope_necessary`, `case66_log_jacobian_det`, `case67_log_jacobian_det`.

## 3. Independent Exact-Rational, Symbolic, & Numerical Check (`checks/`)

- **Command:** `python3 -I checks/verify_case_67.py`
- **Output:**
  - `[1/5] Jury trichotomy (60 grid + NS boundary) & Jin-Li-Sun (1/5, 1/2) refutation (|lambda| = 1.060178 > 1) verified`
  - `[2/5] Symbolic Schwarzian SOS identity & 3-piece quadratic elimination verified over Q`
  - `[3/5] Benchmark (A, p) = (3/5, 3/5): 45 psi + 23 MV-T^7 stages -> [239/250, 261/250], G=4^3 max ||D(T^8)_log||_{inf,w} <= 0.935170 <= 47/50 < 1`
  - `[4/5] Companion #66 SAGE decomposition 1600 P = P_AGE^(1) (2375) + P_AGE^(2) (820) & extremal rays verified over Q`
  - `[5/5] 350 extreme-start orbits in [e^-25, e^25]: max GAS tail error = 6.66e-16; (1/5, 1/2) oscillation span = 31.23`
  - `PASS (0.106s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/case-67-global-stability.pdf` (`21` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `case-67-global-stability-lean.zip` (`6639` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `12` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `31` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/case-67-global-stability.pdf` (`21` pages) all verified.
