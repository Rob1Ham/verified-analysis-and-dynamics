# Verification Record — `radial-heat-bv-lemniscate-norm`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `radial-heat-bv-lemniscate-norm-lean.zip`
- **SHA-256:** `f5c9fd9af8ae5cf874dc43e3576f93d0fd5df0f52d248384a630643ba0d26284`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-radial-heat-bv-lemniscate-norm/radial-heat-bv-lemniscate-norm-lean`
- **Build Command:** `lake -d /tmp/verify-radial-heat-bv-lemniscate-norm/radial-heat-bv-lemniscate-norm-lean build`
- **Result:** `Build completed successfully (5897 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **12** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **22** audited declarations passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (22 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `RadialHeatBVStatements.euler_reflection_one_quarter` | `[Init, Mathlib]` (`21` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.lemniscate_improper_integral` | `[Init, Mathlib]` (`54` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.radial_coarea_layer_cake_identity` | `[Init, Mathlib]` (`68` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.radial_improper_ibp_identity` | `[Init, Mathlib]` (`79` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.amos_bessel_riccati_and_time_sandwich` | `[Init, Mathlib]` (`38` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.funk_hecke_spherical_bessel_ratio_sandwich` | `[Init, Mathlib]` (`56` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.funk_hecke_critical_time_exists_unique` | `[Init, Mathlib]` (`48` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.olver_saddle_phase_cancellation_and_prefactor` | `[Init, Mathlib]` (`54` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.olver_saddle_exponent_amos_bracket_bound` | `[Mathlib, Init]` (`44` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.radial_heat_bv_lemniscate_asymptotic` | `[Init, Mathlib]` (`81` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.radial_upward_variation_contractivity` | `[Init, Mathlib]` (`52` consts) | `[propext, Classical.choice, Quot.sound]` |
| `RadialHeatBVStatements.signed_radial_bv_max_two_norm_bound` | `[Init, Mathlib]` (`58` consts) | `[propext, Classical.choice, Quot.sound]` |

*(Scope note: Eleven of the twelve headline theorems in `lean/Statement.lean` are unconditional in Mathlib4; `RadialHeatBVStatements.radial_heat_bv_lemniscate_asymptotic` takes the uniform Olver modified-Bessel envelope remainder bound on `g_d` as an explicit pure-Mathlib hypothesis, as disclosed on Page 1 of `README.md` and `paper/radial-heat-bv-lemniscate-norm.pdf`, where complete written proofs of all steps are given.)*

## 3. Independent Numerical & Analytical Check (`checks/`)

- **Command:** `python3 -I checks/verify_radial_heat_bv.py`
- **Output:**
  - `Gauss-lemniscate c_* = 0.739668779797 (quad error 8.88e-16)`
  - `Exact threshold d=1..64: V_4 = 1.860288804 < 2 < V_5 = 2.047716354 (V_5 LB = 2.0098771, V_6 Amos LB = 2.116029, V_7 closed LB = 2.008498 / Amos LB = 2.265931)`
  - `Asymptotic convergence: (V_64 - 1/2)/sqrt(64) = 0.735998414, (V_256 - 1/2)/sqrt(256) = 0.738751962, (V_1024 - 1/2)/sqrt(1024) = 0.739439624 -> 0.739668780`
  - `PASS (6.972s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/radial-heat-bv-lemniscate-norm.pdf` (`16` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `radial-heat-bv-lemniscate-norm-lean.zip` (`5897` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `12` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `22` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/radial-heat-bv-lemniscate-norm.pdf` (`16` pages) all verified.
