# Verification Record — `szego-fixed-pole-smooth-counterexample`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `szego-fixed-pole-smooth-counterexample-lean.zip`
- **SHA-256:** `2f38075a73dcbfb91b76470dcb4357020e55430effd29d4c0e24a18f418588e1`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-szego-fixed-pole-smooth-counterexample/szego-fixed-pole-smooth-counterexample-lean`
- **Dependency Cache Note:** The source-only archive is extracted into a fresh out-of-tree directory with an empty project `.lake/build` directory and `.lake/packages` linked to a shared prebuilt Mathlib4 package cache pinned at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, so every module in `SzegoFixedPoleSmooth`, `Statement.lean`, and `Audit.lean` is compiled from scratch out-of-tree.
- **Build Command:** `lake -d /tmp/verify-szego-fixed-pole-smooth-counterexample/szego-fixed-pole-smooth-counterexample-lean build`
- **Result:** `Build completed successfully (5941 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **13** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Mathlib, Init]`) and all **25** audited declarations (the 13 headline theorems in `SzegoFixedPoleStatements` plus 12 core library theorems in `SzegoFixedPoleSmooth`) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (25 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` | Scope |
|---|---|---|---|
| `SzegoFixedPoleStatements.smooth_abs_smoothing_exists` | `[Mathlib, Init]` (`51` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SzegoFixedPoleStatements.smooth_two_torus_domain_geometry` | `[Mathlib, Init]` (`128` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SzegoFixedPoleStatements.planar_projection_and_perturbation_localization` | `[Mathlib, Init]` (`116` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SzegoFixedPoleStatements.invariant_subspace_projection_and_torus_sup` | `[Mathlib, Init]` (`90` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SzegoFixedPoleStatements.holomorphic_disk_mean_value_and_compact_eval_bound` | `[Mathlib, Init]` (`88` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SzegoFixedPoleStatements.reproducing_kernel_perturbation_identity` | `[Mathlib, Init]` (`31` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SzegoFixedPoleStatements.mobius_cusp_and_lens_strip_ray` | `[Mathlib, Init]` (`63` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SzegoFixedPoleStatements.strip_laplace_weight_and_simple_pole` | `[Mathlib, Init]` (`69` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SzegoFixedPoleStatements.fixed_pole_noncancellation_at_ten_neg_twenty` | `[Mathlib, Init]` (`117` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SzegoFixedPoleStatements.fixed_pole_szego_blowup_in_dim_three` | `[Mathlib, Init]` (`209` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `SzegoFixedPoleStatements.ball_cavity_szego_uniform_bound` | `[Init, Mathlib]` (`113` consts) | `[propext, Classical.choice, Quot.sound]` | Ball uncond.; cav. hyp. |
| `SzegoFixedPoleStatements.circular_domain_mode_summability_and_bound` | `[Mathlib, Init]` (`59` consts) | `[propext, Classical.choice, Quot.sound]` | Sum uncond.; mode hyp. |
| `SzegoFixedPoleStatements.bidisc_topological_boundary_fixed_pole_bound` | `[Mathlib, Init]` (`66` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |

Audited internal library declarations (`SzegoFixedPoleSmooth`, all `[propext, Classical.choice, Quot.sound]`):
`smoothAbs_admissible`, `gradSmoothed_ne_zero_of_nonneg`, `isPathConnected_domainD`, `frontier_domainD_and_fderiv_ne_zero`, `planar_projection_eq_lensUnionG`, `holomorphic_disk_l2_mean_value`, `compact_evaluation_sup_bound`, `reproducing_kernel_perturbation`, `fixed_pole_noncancellation_theorem`, `fixed_pole_szego_blowup_synthesis`, `ball_cavity_szego_bound`, `circular_domain_mode_bound`.

## 3. Independent Exact-Rational & Numerical Check (`checks/`)

- **Command:** `python3 -I checks/verify_szego_fixed_pole.py` (Python standard library only: `cmath`, `fractions`, `math`, `time`)
- **Output:**
  - `Geometry OK: d^2 = 83/25 < 4, actual Area_X = 38.8545 < 16*pi*sqrt(22) = 235.7660, nu_UB = 91.9689 < 200, TV_UB = 98.2521 < 1000`
  - `Strip & Pole OK: c = 9/(8*sqrt(2)*pi) = 0.253213963919, max |K_W - lead|/e^(7x/8) = 0.308380`
  - `Non-cancellation OK (r = 10^-20): sup_K |L| <= 35136.42 < 10^5, |pert|/|L(w)| <= 2.000000e-04 << 1, |A(w)|*r >= 9.9980e+14`
  - `Companions OK: circular mode series (<1e-12 err), ball cavity bound finite, topological-boundary bidisc |S| = 0.019383 <= 0.475760`
  - `PASS (0.008s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/szego-fixed-pole-smooth-counterexample.pdf` (`16` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `szego-fixed-pole-smooth-counterexample-lean.zip` (`5941` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `13` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `25` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/szego-fixed-pole-smooth-counterexample.pdf` (`16` pages) all verified.
