# Verification Record — `polydisc-sharp-szego-bounds`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `polydisc-sharp-szego-bounds-lean.zip`
- **SHA-256:** `611ef7129af2f527a305c6e14e55c923102578bf03b37c5383d963db298750d5`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-polydisc-sharp-szego-bounds/polydisc-sharp-szego-bounds-lean`
- **Dependency Cache Note:** The source-only archive was extracted with an empty project `.lake/build` directory and `.lake/packages` linked to a prebuilt Mathlib4 package cache pinned at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, so every module in `PolydiscSharp`, all bidisc, Bergman, and polydisc surface modules, `Statement.lean`, and `Audit.lean` was compiled from scratch out-of-tree.
- **Build Command:** `lake -d /tmp/verify-polydisc-sharp-szego-bounds/polydisc-sharp-szego-bounds-lean build`
- **Result:** `Build completed successfully (7973 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **12** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **35** audited declarations (the 12 headline theorems in `PolydiscSharpStatements`, 20 core library theorems in `PolydiscSharp`, and 3 foundational theorems `CauchyLp.bounded_szego_norm`, `PolydiscBergman.disk_operator_bound`, and `PolydiscSurface.published_theorem`) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (35 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` | Scope |
|---|---|---|---|
| `PolydiscSharpStatements.bidisc_szego_extension_unique` | `[Mathlib, Init]` (`166` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.bidisc_szego_sharp_Lp_bounds` | `[Mathlib, Init]` (`179` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.bidisc_szego_orlicz_endpoint` | `[Mathlib, Init]` (`186` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.bidisc_szego_endpoint_sharpness` | `[Mathlib, Init]` (`193` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.polydisc_schwinger_kernel_identities` | `[Init, Mathlib]` (`86` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.polydisc_schwinger_cone_lower_bound` | `[Init, Mathlib]` (`87` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.polydisc_corner_density_and_cone_L1` | `[Init, Mathlib]` (`191` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.polydisc_szego_Lp_lower_bounds_all_dim` | `[Init, Mathlib]` (`177` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.polydisc_strong_and_weak_L1_sharpness` | `[Init, Mathlib]` (`207` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.yano_extrapolation_modular_and_luxemburg` | `[Mathlib, Init]` (`172` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.polydisc_modulation_and_wojciechowski_M1` | `[Init, Mathlib]` (`95` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `PolydiscSharpStatements.polydisc_sharp_upper_and_orlicz_from_multiplier` | `[Init, Mathlib]` (`218` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. `hWoj` (`(1.18)`) |

### Audited Internal & Foundational Library Declarations (`#print axioms`)

- `PolydiscSharp.schwinger_integral_eq` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.schwinger_ibp_eq` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.schwinger_cone_lower_bound` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.cornerDensity_monomial_moment` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.cornerDatum_projection_eq_reprKernel` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.cornerProjection_L1_lower` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.polydisc_extension_norm_lower` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.polydisc_strong_L1_psi_sharp` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.cornerProjection_weak_L1_lower` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.polydisc_weak_L1_log_sharp` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.orthogonal_extension_norm_symm` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.polydisc_extension_norm_lower_ge_two` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.bidisc_szego_norm_all_exponents` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.yano_power_ineq` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.yano_extrapolation_finite_measure` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.bidisc_orlicz_endpoint_bounds` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.face_modulation_zero_remainder` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.modShiftOne_isometry_and_conjugation` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.wojciechowski_M1_symbol_bounds` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSharp.polydisc_sharp_bounds_from_wojciechowski` — `[propext, Classical.choice, Quot.sound]`
- `CauchyLp.bounded_szego_norm` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscBergman.disk_operator_bound` — `[propext, Classical.choice, Quot.sound]`
- `PolydiscSurface.published_theorem` — `[propext, Classical.choice, Quot.sound]`

## 3. Independent Exact-Rational & Numerical Check (`checks/`)

- **Command:** `python3 -I checks/verify_polydisc_szego.py`
- **Output:**
  - `1. Exact constants & Yano inequality check: PASS (ext_prod=1332.8 > 1, max Yano LHS/RHS=0.6511 <= 1)`
  - `2. Schwinger integral & IBP check (n=2,3,4): PASS (Diaz diff=3.40e-15, IBP diff=1.55e-14, series diff=2.21e-13)`
  - `3. Theorem 1.2(b) cone lower bound check (n=2,3,4): PASS (n=2: min |S_n|/LB=50.91 > 1, n=3: min |S_n|/LB=458.21 > 1, n=4: min |S_n|/LB=4123.85 > 1)`
  - `4. Cone L^1 & weak-L^1 scaling check: PASS (n=2 cone ||k_w||_1 / L^2 = [0.0375, 0.039, 0.0401])`
  - `5. Zero-remainder modulation (750 exact Q multi-indices) & (M_1) frame check: PASS (max frame/bound=0.0000 <= 1)`
  - `PASS (0.118s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/polydisc-sharp-szego-bounds.pdf` (`20` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `polydisc-sharp-szego-bounds-lean.zip` (`7973` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `12` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `35` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/polydisc-sharp-szego-bounds.pdf` (`20` pages) all verified.
