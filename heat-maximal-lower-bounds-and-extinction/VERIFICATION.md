# Verification Record — `heat-maximal-lower-bounds-and-extinction`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `heat-maximal-lower-bounds-and-extinction-lean.zip`
- **SHA-256:** `28b0eac5246a3a5c248d751c605984ff8c124ab8601c5e6a943c5a68732f3548`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-heat-maximal-lower-bounds-and-extinction/heat-maximal-lower-bounds-and-extinction-lean`
- **Build Command:** `lake -d /tmp/verify-heat-maximal-lower-bounds-and-extinction/heat-maximal-lower-bounds-and-extinction-lean build`
- **Result:** `Build completed successfully (5943 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **14** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **22** audited declarations passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `HeatMaximalStatements.heat_subordinated_to_hl_maximal` | `[Init, Mathlib]` (`131` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.one_le_heat_maximal_weak_constant` | `[Init, Mathlib]` (`130` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.heat_maximal_weak_constant_mono` | `[Init, Mathlib]` (`127` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.heat_maximal_lower_bound_dim_ge_two` | `[Init, Mathlib]` (`133` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.hl_maximal_lower_bound_dim_ge_two` | `[Init, Mathlib]` (`115` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.heat_maximal_lower_bound_dim_ge_three` | `[Init, Mathlib]` (`133` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.hl_maximal_lower_bound_dim_ge_three` | `[Init, Mathlib]` (`115` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.lin_exterior_heat_root_exists_unique` | `[Init, Mathlib]` (`61` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.lin_exterior_heat_strict_mono` | `[Init, Mathlib]` (`59` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.lin_exterior_heat_sub_two_iff` | `[Init, Mathlib]` (`59` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.lin_exterior_heat_gt_two_of_ge_27` | `[Init, Mathlib]` (`58` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.lin_exterior_heat_lt_sqrt` | `[Init, Mathlib]` (`59` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.exterior_above_two_kappa_extinction` | `[Mathlib, Init]` (`92` consts) | `[propext, Classical.choice, Quot.sound]` |
| `HeatMaximalStatements.heat_semigroup_temporal_harnack` | `[Init, Mathlib]` (`114` consts) | `[propext, Classical.choice, Quot.sound]` |

## 3. Independent Exact-Rational & Numerical Check (`checks/`)

- **Command:** `python3 -I checks/verify_heat_bounds_and_extinction.py`
- **Output:**
  - `B=2 40-cell min Q lower bound: 1.007534871 > r1=1.007515071 => h_2 >= 1.015086619`
  - `B=3 37-cell min Q lower bound: 1.010574711 > r1^2=1.010559082 => h_3 >= 1.015880360`
  - `C_Delta(26) = 1.984449076 < 2 < C_Delta(27) = 2.010690396 < C_Delta(28) = 2.036494307`
  - `PASS (0.128s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/heat-maximal-lower-bounds-and-extinction.pdf` (`16` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `heat-maximal-lower-bounds-and-extinction-lean.zip` (`5943` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `14` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `22` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/heat-maximal-lower-bounds-and-extinction.pdf` (`16` pages) all verified.
