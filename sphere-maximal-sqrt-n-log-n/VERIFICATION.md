# Verification Record — `sphere-maximal-sqrt-n-log-n`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `sphere-maximal-sqrt-n-log-n-lean.zip`
- **SHA-256:** `5bd2da36f00f53da562bfd204f2faee0bf959496b140a3118151c5ba79afadc4`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-sphere-maximal-sqrt-n-log-n/sphere-maximal-sqrt-n-log-n-lean`
- **Dependency Cache Note:** The source-only archive was extracted with an empty project `.lake/build` directory and `.lake/packages` linked to a prebuilt Mathlib4 package cache pinned at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, so every project module, `Statement.lean`, and `Audit.lean` was compiled from scratch out-of-tree.
- **Build Command:** `lake -d /tmp/verify-sphere-maximal-sqrt-n-log-n/sphere-maximal-sqrt-n-log-n-lean build`
- **Result:** `Build completed successfully (7743 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **14** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **27** audited declarations (the 14 headline theorems in `SphericalMaximalStatements` plus 13 core library theorems across `SphericalMaximal`, `ZonalMaximal`, `PolarAmbientSphere`, `TangentPlaneTransfer`, `SphericalLpDichotomy`, and `ProjectiveSpacesAndErlang`) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (27 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` | Scope |
|---|---|---|---|
| `SphericalMaximalStatements.pure_spherical_heat_kernel_properties` | `[Init, Mathlib]` (`141` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.spherical_pointwise_cap_to_heat_and_vitali` | `[Init, Mathlib]` (`184` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.abel_schur_mellin_and_supersolution_bounds` | `[Init, Mathlib]` (`113` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.heat_to_cap_weak_one_one_transfer` | `[Init, Mathlib]` (`180` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.spherical_heat_and_cap_maximal_of_stage2` | `[Init, Mathlib]` (`197` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit `hStage2` |
| `SphericalMaximalStatements.zonal_spherical_cap_and_heat_weak_le_four` | `[Init, Mathlib]` (`181` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.ambient_sphere_surface_and_polar_factorization` | `[Init, Mathlib]` (`126` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.orthogonal_graph_metric_and_laplace_beltrami` | `[Init, Mathlib]` (`183` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.euclidean_to_spherical_weakL1_and_Lp_transfer` | `[Init, Mathlib]` (`154` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.euclidean_to_spherical_heat_weakL1_transfer` | `[Init, Mathlib]` (`174` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit `hBlowup` |
| `SphericalMaximalStatements.shifted_bernstein_and_antipodal_cap_Lp_witness` | `[Init, Mathlib]` (`167` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.spherical_Lp_norm_dichotomy` | `[Mathlib, Init]` (`152` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit $L^p$ hyp. |
| `SphericalMaximalStatements.real_and_hopf_projective_maximal_bounds` | `[Init, Mathlib]` (`188` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `SphericalMaximalStatements.erlang_maximal_and_windowed_gaussian_bounds` | `[Init, Mathlib]` (`175` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |

Core internal theorems audited via `#print axioms` in `lean/Audit.lean` (`[propext, Classical.choice, Quot.sound]` only):
- `SphericalMaximal.density_eq_pureHeatKernel`
- `SphericalMaximal.global_heat_supersolution_pde`
- `SphericalMaximal.spherical_pointwise_comparison`
- `SphericalMaximal.sphericalCapMaximalImproved_of_stage2`
- `ZonalMaximal.zonal_chordalMaximal_weak_le_four`
- `PolarAmbientSphere.polar_llogl_weak_factorization_direct`
- `TangentPlaneTransfer.intrinsicLaplaceBeltrami_eq_formula`
- `TangentPlaneTransfer.c_d_le_spherical_weak_norm`
- `SphericalLpDichotomy.ballPoisson_subordinated_to_heat`
- `SphericalLpDichotomy.spherical_Lp_unconditional_lower_bounds`
- `ProjectiveSpacesAndErlang.realProjective_sqrt_n_log_n_of_stage2`
- `ProjectiveSpacesAndErlang.hopf_quotient_sqrt_n_log_n_of_stage2`
- `ProjectiveSpacesAndErlang.sphericalErlang_log_n_of_stage2`

## 3. Independent Numerical & Quadrature Check (`checks/`)

- **Command:** `python3 -I checks/verify_sphere_maximal.py`
- **Output:**
  - `Check 1: Stage-1 C_1(d)/sqrt(d) max=5.436564 <= 2*sqrt(pi*e)=5.844565; acute q_tau min_rel_slack=9.225e-01`
  - `Check 2: Schur col_max=0.729733<=1, row_max=0.735201<=2; Mellin min=0.682569>=e^(-1/2)=0.606531; macro_tail_max=0.623702<0.7667`
  - `Check 3: Zonal 1D interval maximal ratio=1.877994<=4; ambient sphere ratio=0.612500<5.35`
  - `Check 4: Sherman-Morrison inv_err=1.11e-16; deg-3 harmonic Laplace-Beltrami rel_err=1.42e-11`
  - `Check 5: Bernstein eigenvalue err=0.0e+00; antipodal p=2 witness=1.1180339887=sqrt(5)/2`
  - `Check 6: CP^m and HP^m normalized geodesic-ball volume quadrature max_err=5.33e-12`
  - `Check 7: Erlang unit-mass max_err=6.51e-09; (1+1/(nN))^(nN/2) < sqrt(e)=1.648721 < (1+2)^(1/2)=sqrt(3)=1.732051 < e`
  - `ALL 7 VERIFICATION SUITES PASSED in 0.479s`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/sphere-maximal-sqrt-n-log-n.pdf` (`16` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `sphere-maximal-sqrt-n-log-n-lean.zip` (`7743` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `15` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `27` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/sphere-maximal-sqrt-n-log-n.pdf` (`16` pages) all verified.
