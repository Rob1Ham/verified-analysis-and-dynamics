# Verification Record — `dimension-free-riesz-hessian-bounds`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `dimension-free-riesz-hessian-bounds-lean.zip`
- **SHA-256:** `768c365f6b7315b4e71611b9a62d27d6cd66def1adbfed50d1f88d9262aed73d`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-dimension-free-riesz-hessian-bounds/dimension-free-riesz-hessian-bounds-lean`
- **Dependency Cache Note:** The source-only archive was extracted with an empty project `.lake/build` directory and `.lake/packages` linked to a prebuilt Mathlib4 package cache pinned at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, so every module in `RieszHessianBounds`, `Statement.lean`, and `Audit.lean` is compiled from scratch out-of-tree.
- **Build Command:** `lake -d /tmp/verify-dimension-free-riesz-hessian-bounds/dimension-free-riesz-hessian-bounds-lean build`
- **Result:** `Build completed successfully (5863 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **15** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **24** audited declarations (the 15 headline theorems in `RieszHessianStatements` plus 9 core library theorems in `RieszHessianBounds`) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (24 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` | Scope |
|---|---|---|---|
| `RieszHessianStatements.real_tikhonov_riesz_weak_one_one_le_two` | `[Mathlib, Init]` (`79` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `RieszHessianStatements.bochner_hessian_grad_real_weak_one_one_le_two` | `[Mathlib, Init]` (`80` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `RieszHessianStatements.u1_phase_integral_eight_over_pi_identities` | `[Mathlib, Init]` (`50` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `RieszHessianStatements.universal_complex_eight_over_pi_weak_bound` | `[Mathlib, Init]` (`72` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `RieszHessianStatements.bochner_hessian_grad_complex_eight_over_pi` | `[Mathlib, Init]` (`108` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `RieszHessianStatements.mean_sensitive_probability_weak_one_one` | `[Mathlib, Init]` (`80` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `RieszHessianStatements.constant_drift_hessian_flatness_and_isometry_symbol` | `[Init, Mathlib]` (`130` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `RieszHessianStatements.constant_drift_order2_real_and_complex_weak_bounds` | `[Init, Mathlib]` (`162` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `RieszHessianStatements.drift_bellman_pointwise_and_sqrt_two_lt_inv_log_two` | `[Mathlib, Init]` (`93` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `RieszHessianStatements.drift_bellman_integral_real_and_complex_upper_bound` | `[Mathlib, Init]` (`77` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `RieszHessianStatements.hardy_minus_id_and_drift_hessian_weak_upper_bound_inv_log_two` | `[Mathlib, Init]` (`103` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `RieszHessianStatements.hardy_minus_id_and_drift_hessian_weak_lower_bound_inv_log_two` | `[Mathlib, Init]` (`105` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `RieszHessianStatements.dunkl_schrodinger_real_and_complex_halving` | `[Mathlib, Init]` (`128` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `RieszHessianStatements.poincare_spherical_mehler_and_ou_chaos_bridge` | `[Init, Mathlib]` (`97` consts) | `[propext, Classical.choice, Quot.sound]` | (a),(c) uncond.; (b) `heig` |
| `RieszHessianStatements.subordinated_poisson_variation_and_weak_one_one` | `[Mathlib, Init]` (`132` consts) | `[propext, Classical.choice, Quot.sound]` | (a)–(b) uncond.; (c) `hM_weak` |

## 3. Independent Exact-Rational & Numerical Check (`checks/`)

- **Command:** `python3 -I checks/verify_riesz_hessian_bounds.py`
- **Output:**
  - `Check 1: 1/ln(2) Bellman inequality verified on 279,001 (r, s_par, s_perp) points (max_violation=1.78e-15, contact_slack=0.00e+00)`
  - `Check 2: Integral Bellman & extremal h_{M,eps} verified for v != 0 (M=10 ratio=1.4426950408 -> 1/ln(2)=1.4426950409 > sqrt(2)=1.4142135624)`
  - `Check 3: Complex 8/pi=2.5464790895 phase integral (err=2.31e-14) & four-quadrant clamping verified`
  - `Check 4: Constant-drift 1D Blaschke unimodularity & n-D HS symbol verified`
  - `Check 5: Subordinated Poisson C_{1/2}=1.1418316262804376 in (1.141831, 1.141832) (quad_err=1.73e-13, ergodic_IBP_err=2.89e-09)`
  - `Check 6: Complex-time Mehler L^1(gamma_1) Gaussian integral formula verified (max_rel_err=2.22e-15)`
  - `ALL 6 VERIFICATION SUITES PASSED in 0.103s`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/dimension-free-riesz-hessian-bounds.pdf` (`19` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `dimension-free-riesz-hessian-bounds-lean.zip` (`5863` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `15` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `24` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/dimension-free-riesz-hessian-bounds.pdf` (`19` pages) all verified.
