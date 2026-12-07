# Verification Record — `critical-period-two-cases-99-181`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `critical-period-two-cases-99-181-lean.zip`
- **SHA-256:** `f00a47040655c1c4853ba27d76380ba229cc27c6b03a773effeab40afa39ac93`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-critical-period-two-cases-99-181/critical-period-two-cases-99-181-lean`
- **Build Command:** `lake -d /tmp/verify-critical-period-two-cases-99-181/critical-period-two-cases-99-181-lean build`
- **Result:** `Build completed successfully (6629 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.
- **Automated Audit Check:** Automated `#statement_constants` & `#print axioms` log check -> `AUDIT_OK (42 declarations verified, standard axioms only)`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **27** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Mathlib, Init]` / `[Init, Mathlib]`) and all **42** audited declarations passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `CriticalPeriodTwoStatements.solution_exists` | `[Mathlib, Init]` (`18` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.critical_case_alpha_nonneg` | `[Mathlib, Init]` (`34` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.critical_case_original_coefficients` | `[Mathlib, Init]` (`32` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.bounded_and_persists_at_gamma_eq_delta` | `[Mathlib, Init]` (`24` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.conjecture_5_99_3` | `[Mathlib, Init]` (`30` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.conjecture_5_99_3_as_printed` | `[Mathlib, Init]` (`34` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.conjecture_5_99_1_b` | `[Mathlib, Init]` (`39` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.case_99_original_coefficients` | `[Mathlib, Init]` (`30` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.open_problem_5_99_1` | `[Init, Mathlib]` (`21` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.subcritical_gamma_le_one_boundedness` | `[Mathlib, Init]` (`26` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.subcritical_gamma_le_delta_boundedness` | `[Mathlib, Init]` (`24` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.conjecture_5_181_2` | `[Mathlib, Init]` (`30` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.conjecture_5_181_2_as_printed` | `[Mathlib, Init]` (`34` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.conjecture_5_181_2_original_coefficients` | `[Mathlib, Init]` (`30` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.bounded_at_gamma_one` | `[Mathlib, Init]` (`24` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.energy_contraction` | `[Mathlib, Init]` (`48` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.energy_geometric` | `[Mathlib, Init]` (`58` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.two_cycle_hyperbola_characterization` | `[Mathlib, Init]` (`27` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.prime_two_cycle_of_small_initial_energy` | `[Mathlib, Init]` (`58` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.large_middle_prime_two_cycle` | `[Mathlib, Init]` (`46` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.case_99_limits_can_differ` | `[Mathlib, Init]` (`37` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.case_181_limits_can_differ` | `[Mathlib, Init]` (`37` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.equilibrium_limits_can_coincide` | `[Mathlib, Init]` (`35` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.two_cycle_jacobian_charpoly` | `[Mathlib, Init]` (`121` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.two_cycle_normal_hyperbolicity` | `[Mathlib, Init]` (`50` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.discrete_gronwall_prod_le_exp` | `[Mathlib, Init]` (`33` consts) | `[propext, Classical.choice, Quot.sound]` |
| `CriticalPeriodTwoStatements.iterated_jacobian_gronwall_bound` | `[Mathlib, Init]` (`57` consts) | `[propext, Classical.choice, Quot.sound]` |

## 3. Independent Exact-Rational & Numerical Check (`checks/`)

- **Command:** `python3 -I checks/verify_cases_99_181.py`
- **Output:**
  - `Exact Q checks: 400 five-term ratios, 1200 normalizations, 64 3x3 charpolys`
  - `80-digit contraction checks: 8 orbits, worked #99 (U=0.442318627, V=1.352838874, q=0.989552), worked #181 (U=0.546843176, V=2.414944364, q=0.989552)`
  - `Jury hyperbolicity (210 hyperbola points): max |mu_2,3| = 0.947081 < 1`
  - `Cycle selection Phi_infty Lipschitz/FD (#99 sup||DG^m||=9.4278, FD err=4.61e-09; #181 sup||DG^m||=3.1632, FD err=2.68e-09)`
  - `PASS (0.254s)` (warm) / `PASS (1.062s)` (cold)

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/critical-period-two-cases-99-181.pdf` (`19` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `critical-period-two-cases-99-181-lean.zip` (`6629` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `27` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `42` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/critical-period-two-cases-99-181.pdf` (`19` pages) all verified.
