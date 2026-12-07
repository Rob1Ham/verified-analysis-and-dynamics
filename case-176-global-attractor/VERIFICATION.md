# Verification Record — `case-176-global-attractor`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `case-176-global-attractor-lean.zip`
- **SHA-256:** `fdc4eedc1e8308b333e2d8251e4210ad7e4ff555629629406d736789a6217681`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-case-176-global-attractor/case-176-global-attractor-lean`
- **Build Command:** `lake -d /tmp/verify-case-176-global-attractor/case-176-global-attractor-lean build`
- **Result:** `Build completed successfully (4593 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **13** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **28** audited declarations (`13` headline theorems + `15` internal structural theorems) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (28 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `Case176Statements.case176_segment_C2` | `[Mathlib, Init]` (`45` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.case94_endpoint_beta2_C2` | `[Init, Mathlib]` (`43` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.case176_unnormalized_gas_iff` | `[Mathlib, Init]` (`44` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.case176_segment_unnormalized` | `[Mathlib, Init]` (`48` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.compact_absorbing_box_case176` | `[Mathlib, Init]` (`40` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.one_step_lipschitz_obstruction_gt_one` | `[Mathlib, Init]` (`80` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.rational_companion_log_jacobian_simplex` | `[Mathlib, Init]` (`72` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.eventual_log_box_lipschitz_contraction_gas` | `[Init, Mathlib]` (`57` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.eventual_log_box_jacobian_contraction_gas` | `[Init, Mathlib]` (`93` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.case176_benchmark_2_6div5_1` | `[Mathlib, Init]` (`54` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.case176_benchmark_1_3div2_1` | `[Mathlib, Init]` (`54` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.case176_benchmark_5_3div2_1` | `[Mathlib, Init]` (`54` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case176Statements.case176_benchmark_2_2_2` | `[Mathlib, Init]` (`54` consts) | `[propext, Classical.choice, Quot.sound]` |

Audited internal structural declarations (all `[propext, Classical.choice, Quot.sound]`):
`journal_theorem_one`, `variant_compact_absorbing_box`, `two_step_upper_poly`, `small_core`, `hardG_nonneg`, `stage_core`, `stages_chain`, `entry_box`, `converges`, `stable`, `convergence_of_tail_box`, `three_step_eq_general`, `stage_chain_sound`, `log_jacobian_grid_sound`, `certified_case176_gas`.

## 3. Independent Exact-Rational & Numerical Check (`checks/`)

- **Command:** `python3 -I checks/verify_case_176.py`
- **Output:**
  - `[1/4] HardCase Handelman certificates: 195 terms [55, 43, 42, 55], exact over Q`
  - `[2/4] Segment C=2 (0 < beta <= 2): Lemmas U/S/H + 60 quadratics verified (min margin = 0.002048)`
  - `[3/4] Benchmark (2, 6/5, 1):  9 Bernstein stages -> [63/40, 357/200], G=4^3 max ||D(T^6)_log||_{inf,w} <= 0.560890 <= 29/50 < 1`
  - `[3/4] Benchmark (1, 3/2, 1):  7 Bernstein stages -> [147/100, 41/25], G=4^3 max ||D(T^6)_log||_{inf,w} <= 0.674668 <= 17/25 < 1`
  - `[3/4] Benchmark (5, 3/2, 1): 14 Bernstein stages -> [53/25, 251/100], G=4^3 max ||D(T^6)_log||_{inf,w} <= 0.758976 <= 19/25 < 1`
  - `[3/4] Benchmark (2, 2, 2): 44 Bernstein stages -> [1329/1000, 397/250], G=4^3 max ||D(T^6)_log||_{inf,w} <= 0.817863 <= 41/50 < 1`
  - `[4/4] 1,200 extreme-start simulations in [e^-30, e^30]^3: max tail error = 8.88e-16`
  - `PASS (0.111s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/case-176-global-attractor.pdf` (`20` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `case-176-global-attractor-lean.zip` (`4593` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `13` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `28` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/case-176-global-attractor.pdf` (`20` pages) all verified.
