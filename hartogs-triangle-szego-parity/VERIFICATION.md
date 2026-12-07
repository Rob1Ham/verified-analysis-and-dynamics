# Verification Record — `hartogs-triangle-szego-parity`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `hartogs-triangle-szego-parity-lean.zip`
- **SHA-256:** `bc0211d7a66fc5b3219e7f6aa1ce935d1a2b8af43d82ba025184c75ab5911dae`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-hartogs-triangle-szego-parity/hartogs-triangle-szego-parity-lean`
- **Dependency Cache Note:** The source-only archive was extracted with an empty project `.lake/build` directory and `.lake/packages` linked to a prebuilt Mathlib4 package cache pinned at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, so every module in `HartogsSzegoParity`, `Statement.lean`, and `Audit.lean` was compiled from scratch out-of-tree.
- **Build Command:** `lake -d /tmp/verify-hartogs-triangle-szego-parity/hartogs-triangle-szego-parity-lean build`
- **Result:** `Build completed successfully (5825 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **14** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **24** audited declarations (the 14 headline theorems in `HartogsSzegoParityStatements` plus 10 core library theorems in `HartogsSzegoParity`) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (24 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` | Scope |
|---|---|---|---|
| `HartogsSzegoParityStatements.hartogs2d_surface_mass_moments_and_orthogonality` | `[Mathlib, Init]` (`127` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `HartogsSzegoParityStatements.hartogs2d_rank_one_blowup_and_asymptotic_constants` | `[Init, Mathlib]` (`130` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `HartogsSzegoParityStatements.hartogs2d_lorentz_identity_and_critical_orlicz_counterexample` | `[Init, Mathlib]` (`136` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `HartogsSzegoParityStatements.hartogs2d_conditional_upper_bounds_and_lorentz_orlicz` | `[Init, Mathlib]` (`127` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `HartogsSzegoParityStatements.iterated_hartogs_exponents_and_naive_refutation` | `[Init, Mathlib]` (`35` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `HartogsSzegoParityStatements.iterated_hartogs_measures_moments_and_laurent_lattice` | `[Init, Mathlib]` (`157` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `HartogsSzegoParityStatements.iterated_hartogs_unconditional_blowup_and_critical_orlicz` | `[Init, Mathlib]` (`153` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `HartogsSzegoParityStatements.iterated_hartogs_conditional_upper_bounds` | `[Init, Mathlib]` (`113` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `HartogsSzegoParityStatements.fat_hartogs_parity_alternation` | `[Init, Mathlib]` (`35` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `HartogsSzegoParityStatements.fat_hartogs_measures_and_laurent_lattice` | `[Init, Mathlib]` (`138` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `HartogsSzegoParityStatements.fat_hartogs_unconditional_blowup_and_critical_orlicz` | `[Init, Mathlib]` (`147` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `HartogsSzegoParityStatements.fat_hartogs_conditional_upper_bounds` | `[Init, Mathlib]` (`115` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `HartogsSzegoParityStatements.self_adjoint_duality_and_two_sided_marcinkiewicz` | `[Mathlib, Init]` (`106` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit hyp. |
| `HartogsSzegoParityStatements.orlicz_to_lorentz_rearrangement_embedding` | `[Mathlib, Init]` (`68` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |

## 3. Independent Numerical & Quadrature Verification (`checks/`)

- **Command:** `python3 -I checks/verify_hartogs_szego_parity.py`
- **Output:**
  - `Check 1 [2D Hartogs bH]: kernel_err=1.11e-14, slopes=(-0.333309, -0.333235) vs -1/3, limits=(0.738822, 0.465429), beta=1/2 growth=0.67->2.08`
  - `Check 2 [Iterated bH_n, n=2..6]: simplex_quad_err=2.49e-14, max_blowup_slope_err=2.16e-05, naive_(2n-1)_refuted_n>=3=True`
  - `Check 3 [Fat Hartogs bH_(k), k=1..8]: parity_alternation=PASS, max_blowup_slope_err=1.31e-05, covering_err=0.00e+00, sheared_mixed_sup=0.0200 (raw_n_blowup=24.31)`
  - `ALL 3 VERIFICATION SUITES PASSED in 0.019s`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/hartogs-triangle-szego-parity.pdf` (`16` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `hartogs-triangle-szego-parity-lean.zip` (`5825` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `14` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `24` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/hartogs-triangle-szego-parity.pdf` (`16` pages) all verified.
