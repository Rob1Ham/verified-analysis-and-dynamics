# Verification Record — `hall-projection-counterexample`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `hall-projection-counterexample-lean.zip`
- **SHA-256:** `5bad26102b814b0affd98f4ffb5d1a31ed766e0aa74df4f333098672d9577b56`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Root package name:** `hall_projection_counterexample` (`lean/lakefile.toml` and `lean/lake-manifest.json` agree)
- **Cold Extraction Path:** `/tmp/verify-hall-projection-counterexample/hall-projection-counterexample-lean`
- **Build Command:** `lake -d /tmp/verify-hall-projection-counterexample/hall-projection-counterexample-lean build`
- **Result:** `Build completed successfully (8251 jobs)`, exit code `0`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`. All 142 project modules reachable from the default targets `Statement` and `Audit` compiled (including 26 unmodified vendored modules in `lean/BrownianMotion/`). The log contains only linter warnings (unused variables, unused tactics, and similar style notes).

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **12** headline theorems in `lean/Statement.lean` passed `#statement_constants`: every constant in each statement is declared in `[Init, Mathlib]`. All **54** audited declarations passed `#print axioms` with only the standard axioms `[propext, Classical.choice, Quot.sound]` (Automated `#statement_constants` & `#print axioms` log check -> `AUDIT_OK (54 declarations verified, standard axioms only)`). The `example` in `Audit.lean` confirms that the construction parameter `HallGrid.ExtraDimensions` has no global instance.

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `HallProjectionConjecture.hall_projection_counterexample_riccati` | `[Init, Mathlib]` (`158` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.quantitative_every_dimension_riccati` | `[Init, Mathlib]` (`163` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.riccati_variational_optimality` | `[Init, Mathlib]` (`42` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.hall_projection_counterexample` | `[Init, Mathlib]` (`159` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.hall_projection_conjecture_fails_all_large_dimensions` | `[Init, Mathlib]` (`120` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.quantitative_every_dimension` | `[Init, Mathlib]` (`124` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.hitting_probability_all_large_dimensions` | `[Init, Mathlib]` (`115` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.hall_projection_conjecture_fails` | `[Mathlib, Init]` (`110` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.quantitative` | `[Init, Mathlib]` (`126` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.hitting_probability_small` | `[Mathlib, Init]` (`106` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.normalized_projection_area_eq_one` | `[Init, Mathlib]` (`104` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HallProjectionConjecture.harmonicOnNhd_iff` | `[Init, Mathlib]` (`72` consts) | `[propext, Classical.choice, Quot.sound]` |

The other 42 audited internal declarations (Riccati tree, phases, hit bounds, scales, grid geometry, Perron/Dirichlet solution and uniqueness, Wiener/Kakutani hitting identities, `ProbabilityTheory.isBrownianReal_brownian`, and `HallCaps.*`) all report `[propext, Classical.choice, Quot.sound]`. Three of them (`HallGrid.dimension_def`, `HallGrid.dimension_def_riccati`, `HallGrid.base_le_dimension`) report only `[propext]`.

*(Scope note: All twelve headline theorems in `lean/Statement.lean` are unconditional in Mathlib4. None takes a classical analytic or probabilistic input as an explicit `Prop` hypothesis. The Perron existence, barrier regularity, Dirichlet uniqueness, Kakutani hitting identity and Brownian construction are all proved inside the project. The only hypotheses are the theorem premises themselves: dimension thresholds, the full-projection premise of `normalized_projection_area_eq_one`, and the recursion, cushion and budget premises of `riccati_variational_optimality`.)*

## 3. Independent Numerical & Analytical Check (`checks/`)

- **Command:** `python3 -I checks/verify_hall_counterexample.py` (standard library only: `decimal`, `fractions`, `math`, `random`, `time`)
- **Output:**
  - `1. Scale hierarchy (P1)-(P4) exact Q check: PASS (d_1^ric = 2^96, d_1^union = 2^228)`
  - `2. Riccati n=1 bound: 1955/2048 = 0.954590 < 1; max exact prefactor = 58.6758 < 152 (closed-form max = 78.8446 < 152)`
  - `3. Variational optimality (Theorem 1.5) min ratio log(d)/LB = 112.6326 >= 1.0`
  - `4. Binary tree survival (K = 64n)`: critical `q_n`, Riccati `q_n^*` and Monte Carlo agree for `n = 1..7` (e.g. `n=1: q_ric=0.9521, MC=0.9574`; `n=6: q_ric=0.4825, MC=0.4806`; `n=7: q_ric=0.4391, MC=0.4402`). The naive union bound at `K = 64n` exceeds `1` for every `n`.
  - `PASS (0.257s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/hall-projection-counterexample.pdf` (`26` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `hall-projection-counterexample-lean.zip` (`8251` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `12` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `54` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/hall-projection-counterexample.pdf` (`26` pages) all verified.
