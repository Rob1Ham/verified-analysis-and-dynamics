# Verification Record — `discrete-lattice-maximal-bounds`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `discrete-lattice-maximal-bounds-lean.zip`
- **SHA-256:** `e36fd0fd1d6632e383124d7e7c5ad7f490025a4d4ba32f8ebaa79d49d4983832`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-discrete-lattice-maximal-bounds/discrete-lattice-maximal-bounds-lean`
- **Build Command:** `lake -d /tmp/verify-discrete-lattice-maximal-bounds/discrete-lattice-maximal-bounds-lean build`
- **Result:** `Build completed successfully (5827 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **15** headline theorems in `lean/Statement.lean` (`10` completely unconditional theorems + `5` synthesis/transference theorems with explicit pure-Mathlib4 hypotheses, and unconditional `.1`/`.2.1` conjunct scoping in `1.2(b)` and `1.2(d)`) passed `#statement_constants` (100% of constants in `[Init, Mathlib]`), and all **27** audited declarations passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `DiscreteLatticeStatements.resolvent_pde_factorization_and_normalization` | `[Mathlib, Init]` (`77` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.delannoy_symmetry_and_saddle_duality` | `[Init, Mathlib]` (`55` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.delannoy_volume_sandwich` | `[Init, Mathlib]` (`73` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.coordinate_fubini_lp_lift` | `[Init, Mathlib]` (`64` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.resolvent_maximal_lp_norm_le_conjugate` | `[Init, Mathlib]` (`121` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.cross_polytope_maximal_lp_bound` | `[Mathlib, Init]` (`134` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.cross_polytope_full_radius_weak_one_one` | `[Init, Mathlib]` (`117` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.cross_polytope_dyadic_weak_one_one` | `[Init, Mathlib]` (`120` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.discrete_obstacle_balayage_and_boundary_flux` | `[Init, Mathlib]` (`71` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.discrete_bessel_heat_unit_ball_and_corner` | `[Init, Mathlib]` (`73` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.discrete_euclid_ball_volume_and_bucket_l1` | `[Init, Mathlib]` (`97` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.discrete_euclid_ball_weak_one_one_bounds` | `[Mathlib, Init]` (`124` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.active_shell_freeze_and_continuum_jump` | `[Init, Mathlib]` (`81` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.delannoy_active_shell_microdoubling` | `[Init, Mathlib]` (`61` consts) | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteLatticeStatements.bipartite_shell_jump_and_minkowski_sum` | `[Init, Mathlib]` (`62` consts) | `[propext, Classical.choice, Quot.sound]` |

## 3. Independent Numerical & Combinatorial Check (`checks/`)

- **Command:** `python3 -I checks/verify_discrete_lattice_bounds.py`
- **Output:**
  - `[PASS] Theorem 1.1: 1D/3D exact rational resolvent PDE, Laplace quadrature, Delannoy symmetry & saddle duality (max err 3.84e-13), max Lambda_res/sqrt(min(d,R)) = 2.684863 < e = 2.718282, exact rational volume sandwich.`
  - `[PASS] Theorem 1.2: Concentric l1-shell summation-by-parts domination, restricted-radius l^p ratios on 1 < p < 2, R < d^(3/2) (max empirical/theoretical = 0.1418), small-scale R <= d^2 bucket ratio <= 0.2885.`
  - `[PASS] Theorem 1.3: Gamma-resolvent Stirling ratio <= 1.0000, 2D obstacle KKT & boundary flux, unit-ball Bessel heat dom <= 2.678079 < e, telescopic Bessel product, k >= d^3 Euclidean sandwich & bucket ratio <= 0.2623.`
  - `[PASS] Theorem 1.4: Active-shell freeze verified across 20100 (d, k) pairs (vs continuum r = 1 - eps jump 2d + 1), Delannoy m >= 2d^2 ratio <= 1.621540 < e^(3/4) = 2.117000, bipartite shell-jump verified across 350 shells (217 strict cumulative jumps), and B_(k+1)^d <= B_k^d + B_1^d.`
  - `ALL CHECKS PASSED in 0.071s` (`0.117s` on repeat cold run)

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/discrete-lattice-maximal-bounds.pdf` (`18` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `discrete-lattice-maximal-bounds-lean.zip` (`5827` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `15` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `27` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/discrete-lattice-maximal-bounds.pdf` (`18` pages) all verified.
