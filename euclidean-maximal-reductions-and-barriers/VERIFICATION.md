# Verification Record — `euclidean-maximal-reductions-and-barriers`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `euclidean-maximal-reductions-and-barriers-lean.zip`
- **SHA-256:** `7bb27ec5bc5f183ecbd2fc81f70d0dfefedaa3ceb2e0c90b86acfadc5ac10566`
- **Lean Package Name (`lakefile.toml` & `lake-manifest.json`):** `euclidean_maximal_reductions_and_barriers`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-euclidean-maximal-reductions-and-barriers/euclidean-maximal-reductions-and-barriers-lean`
- **Dependency Cache Note:** The source-only archive was extracted with an empty project `.lake/build` directory and `.lake/packages` linked to a prebuilt Mathlib4 package cache pinned at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, so every module in `EuclideanMaximal/` (all 16 files), `Statement.lean`, and `Audit.lean` is compiled from scratch out-of-tree.
- **Build Command:** `lake -d /tmp/verify-euclidean-maximal-reductions-and-barriers/euclidean-maximal-reductions-and-barriers-lean build` (and `lake -d /tmp/verify-euclidean-maximal-reductions-and-barriers/euclidean-maximal-reductions-and-barriers-lean env lean /tmp/verify-euclidean-maximal-reductions-and-barriers/euclidean-maximal-reductions-and-barriers-lean/Audit.lean`, logged to `/tmp/verify-euclidean-maximal-reductions-and-barriers/cold_build.log`)
- **Result:** `Build completed successfully (5973 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **28** headline theorems in `lean/Statement.lean` (`0` local `def` wrappers) passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **45** audited declarations (the 28 headline theorems in `EuclideanMaximalStatements` plus 17 core library theorems across `EuclideanMaximal`) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (45 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` | Scope |
|---|---|---|---|
| `EuclideanMaximalStatements.spector_stockdale_pointwise_comparison_and_optimality` | `[Init, Mathlib]` (`146` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.heat_maximal_weak_bound_implies_ball_weak_bound` | `[Init, Mathlib]` (`141` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit `Prop` transfer |
| `EuclideanMaximalStatements.euclidean_ball_microdoubling_and_cubic_tauberian` | `[Init, Mathlib]` (`97` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.windowed_heat_log_one_third_synthesis` | `[Init, Mathlib]` (`46` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit `hNT`, `hTaub`, `hOct` |
| `EuclideanMaximalStatements.rellich_spatiotemporal_divergence_cancellation` | `[Init, Mathlib]` (`103` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.coupled_collar_quartic_absorption_and_volume_encroachment` | `[Mathlib, Init]` (`137` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit collar/encr. hyp. |
| `EuclideanMaximalStatements.cutoff_free_rellich_poon_inhomogeneous_bound` | `[Mathlib, Init]` (`108` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit `hderiv` hyp. |
| `EuclideanMaximalStatements.curl_free_hessian_null_lagrangian_and_miranda_nirenberg_nine` | `[Init, Mathlib]` (`115` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional (on $C_c^3$) |
| `EuclideanMaximalStatements.sz_nagy_sharp_1d_constant_and_sub_lambda_spatial_square` | `[Mathlib, Init]` (`117` consts) | `[propext, Classical.choice, Quot.sound]` | (a)–(c) uncond.; (d) `hdissip` |
| `EuclideanMaximalStatements.stopping_time_minimax_duality_and_finite_lp_farkas` | `[Mathlib, Init]` (`88` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.supercritical_heat_paraboloid_and_star_focal_bounds` | `[Init, Mathlib]` (`139` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.tangent_ball_sector_enclosure_and_radial_le_four` | `[Init, Mathlib]` (`122` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.deterministic_multiwindow_blossom_localization` | `[Init, Mathlib]` (`136` consts) | `[propext, Classical.choice, Quot.sound]` | (a),(c) uncond.; (b) `hWin` |
| `EuclideanMaximalStatements.laguerre_flag_nerve_ray_inclusion_and_star_cones` | `[Init, Mathlib]` (`109` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.ball_union_surface_area_dichotomy` | `[Init, Mathlib]` (`151` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.moment_barycenter_undivided_nongrazing_and_predivision_counterexample` | `[Init, Mathlib]` (`121` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.dyadic_layercake_nongrazing_shell_sharpening` | `[Init, Mathlib]` (`126` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit `hray_pred` |
| `EuclideanMaximalStatements.concavity_ball_cut_and_fixed_k_thin_shell_vanishing` | `[Init, Mathlib]` (`88` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.unconditional_octave_separated_and_conditional_windowed_trees` | `[Init, Mathlib]` (`161` consts) | `[propext, Classical.choice, Quot.sound]` | (a) uncond.; (b) flux hyp. |
| `EuclideanMaximalStatements.ambient_sphere_lt_535_and_spherical_polar_factorization` | `[Init, Mathlib]` (`126` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.unconditional_product_and_torus_bellman_cascades` | `[Init, Mathlib]` (`87` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit 1D factor tail hyp. |
| `EuclideanMaximalStatements.solid_ellipsoid_invariance_vs_surface_condition_number` | `[Init, Mathlib]` (`195` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.oblate_ellipsoid_trough_and_amplification` | `[Init, Mathlib]` (`64` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.pedestal_cloud_sqrt_dim_temporal_and_collar_obstruction` | `[Mathlib, Init]` (`101` consts) | `[propext, Classical.choice, Quot.sound]` | (a)–(b) uncond.; (c) explicit hyp. |
| `EuclideanMaximalStatements.unified_three_pow_half_dim_laguerre_and_rota_bridge_obstructions` | `[Init, Mathlib]` (`112` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.spherical_sagitta_three_sqrt_three_div_four_crowding_obstruction` | `[Init, Mathlib]` (`136` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.two_latitude_isotropic_code_and_star_cone_avoidance` | `[Init, Mathlib]` (`132` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `EuclideanMaximalStatements.cesaro_cubic_thue_morse_and_parallel_disk_obstructions` | `[Mathlib, Init]` (`138` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |

## 3. Independent Symbolic-Polynomial, Rational, & Numerical Suite (`checks/`)

- **Command:** `python3 -I checks/verify_euclidean_maximal_suite.py`
- **Summary of Checks (`status: ALL_CHECKS_PASSED`):**
  1. `spector_stockdale_bridge`: $\sqrt{\pi e / 2} \approx 2.0663656771$, $A_2 = e$, $\min_{2 \le n \le 120} A_n = e \approx 2.7182818285$, and exact boundary saturation at $t = r^2 / (2n)$.
  2. `tauberian_hessian_sz_nagy`: cubic Tauberian prefactors $3.966903 < 3.967$ and $4.997985 < 4.998$, exact $\mathbb{Q}$-polynomial symbolic identity $(\Delta\psi)^2 - \|D^2\psi\|_{\mathrm{HS}}^2 = \operatorname{div}((\Delta\psi)\nabla\psi - (D^2\psi)\nabla\psi)$, rank-1 Hessian bracket vanishing, and $9/\pi^2 \approx 0.91189065 \in (0.91189, 0.91190)$ with exact soliton saturation.
  3. `stopping_minimax_star_radial`: exact $2 \times 2$ rational LP saddle identity, supercritical Bessel $z = 0$ bound $\le 1$, and paraboloid outer micro-shell maximum $0.61878689 < \frac{2}{e-1} \approx 1.16395341 < \frac{e}{e-1} \approx 1.58197671$.
  4. `blossom_localization`: residue counts $q(n, 1/n) = 2$, $q(\sqrt{n}, 1/n) = 3$, and $q(2, 1/n) = \lceil\log_2 n\rceil + 1$ ($7$ at $n = 64$) with $(1 + 1/n)^{n/2} < \sqrt{e}$.
  5. `laguerre_sphere_ellipsoid`: planar 3-atom pre-division mean $-0.15173792 < 0$ with valid reverse-Markov fraction $\le 1/3$, Jacobi-theta tail in $(e^{-39}, \frac{4}{3}e^{-39})$, and oblate amplification $\frac{\sqrt{7}+3}{4} \approx 1.41143783 > 1.4114$.
  6. `high_dim_obstructions`: $\Omega(\sqrt{n})$ transition log-width bound, **exhaustive check across all $2^{12} - 1 = 4{,}095$ nonempty subsets** at $d = 4$ ($n = 8$) certifying all $3^4 = 81$ transversal $4$-cells are simultaneously strictly Laguerre-exposed (minimum gap $0.06939514 > 0$), Rota bridge ratio $\ge \frac{2}{3(n+1)}3^{n/2}$, sagitta base $\frac{3\sqrt{3}}{4} \approx 1.29903811 > 1.299$, $4(n-1)$-atom isotropic covariance, and Thue–Morse product identity.

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/euclidean-maximal-reductions-and-barriers.pdf` (`33` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `euclidean-maximal-reductions-and-barriers-lean.zip` (`5973` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `28` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `45` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/euclidean-maximal-reductions-and-barriers.pdf` (`33` pages) all verified.
