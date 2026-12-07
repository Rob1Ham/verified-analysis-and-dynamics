# Verification Record — `case-70-and-powerlaw-cycles`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `case-70-and-powerlaw-cycles-lean.zip` (`74.25 KiB` / `76,035` bytes)
- **SHA-256:** `09955b6d360629f29a7d8d491ae30361f1d80a7a11e3ff57a19026639390518f`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-case-70-and-powerlaw-cycles/case-70-and-powerlaw-cycles-lean`
- **Build Command:** `lake -d /tmp/verify-case-70-and-powerlaw-cycles/case-70-and-powerlaw-cycles-lean build`
- **Result:** `Build completed successfully (6631 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.
- **Saved Cold Build Log:** `/tmp/verify-case-70-and-powerlaw-cycles/cold_build.log`
- **Automated Audit Check:** Automated `#statement_constants` & `#print axioms` log check -> `AUDIT_OK (41 declarations verified, standard axioms only)`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **25** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Mathlib, Init]` / `[Init, Mathlib]`) and all **41** audited declarations (`25` headline statements + `16` internal theorems) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `Case70AndPowerLawStatements.case70_positive_solution_exists` | `[Mathlib, Init]` (`22` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.solution_exists` | `[Init, Mathlib]` (`25` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.conjecture_5_70_1` | `[Init, Mathlib]` (`40` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.conjecture_5_70_1_limits` | `[Init, Mathlib]` (`36` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.conjecture_5_70_1_monotone` | `[Init, Mathlib]` (`27` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.critical_limit_structure` | `[Mathlib, Init]` (`45` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.critical_limit_enclosure` | `[Mathlib, Init]` (`38` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.critical_constant_start` | `[Mathlib, Init]` (`43` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.critical_periodic_solutions` | `[Mathlib, Init]` (`31` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.critical_six_cycle_family` | `[Mathlib, Init]` (`29` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.case70_equilibrium_and_log_volume_contraction` | `[Mathlib, Init]` (`91` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.case70_compound_matrix_nonneg_and_primitive` | `[Mathlib, Init]` (`60` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.case70_compound_equilibrium_threshold` | `[Mathlib, Init]` (`88` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.case70_certified_local_thompson_basin` | `[Mathlib, Init]` (`88` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.case70_one_step_corner_excursion` | `[Mathlib, Init]` (`76` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.case70_general_m_corner_excursion` | `[Mathlib, Init]` (`80` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.tropical_somos4_exists_unique` | `[Mathlib, Init]` (`20` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.tropical_somos4_strict_periodic_quadratic` | `[Init, Mathlib]` (`131` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.tropical_somos4_cluster_seed_quadratic` | `[Init, Mathlib]` (`66` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.powerlaw_positive_solution_exists` | `[Mathlib, Init]` (`23` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.powerlaw_prime_two_cycle_bijection` | `[Mathlib, Init]` (`40` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.powerlaw_branch_derivative_and_descartes` | `[Mathlib, Init]` (`75` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.powerlaw_unique_fold_and_unimodality` | `[Mathlib, Init]` (`44` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.powerlaw_five_regime_count` | `[Mathlib, Init]` (`53` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case70AndPowerLawStatements.powerlaw_two_step_stability_and_instability` | `[Mathlib, Init]` (`125` consts) | `[propext, Classical.choice, Quot.sound]` |

Additional internal proof modules audited via `#print axioms` (`[propext, Classical.choice, Quot.sound]`):
`CriticalSix.critical_orbit`, `CriticalSix.limit_between`, `Orbit222.values`, `Orbit222.enclosures`, `Supercritical70.case70LogJac_det`, `Supercritical70.case70Compound2_equilibrium_threshold`, `Supercritical70.singleBox70_cert_20_1`, `Supercritical70.certified_thompson_basin_20_1`, `Supercritical70.general_m_excursion_obstruction`, `TropicalSomos4.Pi8_sub_one_pow_three`, `TropicalSomos4.strictSeq_pattern_period_eight`, `PowerLaw26.hasDerivAt_branchF`, `PowerLaw26.descartes_transform_Q`, `PowerLaw26.five_regime_classification`, `PowerLaw26.branch_multiplier_classification`, `PowerLaw26.nonlinear_instability_all_prime_cycles`.

## 3. Independent Exact-Rational & High-Precision Check (`checks/`)

- **Command:** `python3 -I checks/verify_case_70_powerlaw.py`
- **Dependencies:** Python 3 standard library only (`fractions.Fraction`, `decimal`, `math`, `time`; zero SymPy, zero third-party packages).
- **Checks Executed:**
  1. Exact `Fraction` iterates of $x_{n+3} = (1 + x_{n+2})/(x_{n+1} + x_n)$ from $(2, 2, 2)$ through $n = 19$, primality enclosure $[2, 8/3]$ at $n = 1$, exact rational six-decimal enclosures for $\ell_0, \dots, \ell_5$ from $x_{15}, \dots, x_{19}$, residue-class monotonicity over $30$ six-blocks, and exact rational verification of the critical six-cycle family on $\alpha C^2 = 1$ at $(\alpha, C) = (1/4, 2)$.
  2. Exact `Fraction` checks of $\det \mathrm{D}T_{\log} \in (-1, 0)$, nonnegativity of $\bigwedge^2 \mathrm{D}T_{\log}$, 3-step primitivity $(\bigwedge^2 \mathrm{D}T_{\log})^3 > 0$, supercritical equilibrium threshold $\|(\bigwedge^2 \mathrm{D}T_{\log}(\bar{u}))^3\|_\infty < 1 \iff \alpha C^2 > 1$, exact integer-scaled rational interval Jacobian certificate on $B = [67/20, 699/200]^3$ at $(\alpha, C) = (20, 1)$ ($\sup \|\mathrm{D}(T^{12})_{\log}\|_\infty \le 19/20 < 1$ and $T^{12}(B) \subseteq B$), and tropical large-box corner excursion for $m = 1, \dots, 12$.
  3. Exact `Fraction` arithmetic on tropical Somos-4 from $(0, 2, 3, 7)$ through $n = 123$ (zero ties, minimal period-$8$ pattern `+ - + + - + - -`, exact $\Pi \in \mathbb{Z}^{4 \times 4}$, Faddeev–LeVerrier $\det(X I - \Pi) = (X - 1)^4$, $(\Pi - I)^3 = 0$, $(\Pi - I)^2 \ne 0$, $d_n \ge n^2/8$) and from $(0, 0, 0, 1)$ ($(n^2 - 4)/16 \le d_n$).
  4. Exact `Fraction` polynomial checks for $x_{n+2} = x_n^2 + b x_{n+1}^6$ (derivative numerator identity $(S_8 + 4 w S_8') S_7 - 5 w S_8 S_7' = (1 - w) Q(w)$, ascending Descartes coefficients `[1, 14, 90, 350, 910, 1638, 2002, 1464, 240, -700, -756, -336, -56]` with `1` sign change, $f(1) = 4096/16807$, certified rational brackets `0.5766279415 < w_* < 0.5766279416` and `0.25868852 < b_* < 0.25868854`, characteristic-value identity $1 - \operatorname{tr}(J) + \det(J) = -(1 - w)^2 Q(w)/S_8(w)^2$, 60-digit `Decimal` multiplier classification across `(0, w_*)`, `w_*`, `(w_*, 1)`, and super-exponential escape at $w_*$).
- **Result:** `ALL_CHECKS_OK (0.011s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/case-70-and-powerlaw-cycles.pdf` (`18` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `case-70-and-powerlaw-cycles-lean.zip` (`6631` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `25` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `41` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/case-70-and-powerlaw-cycles.pdf` (`18` pages) all verified.
