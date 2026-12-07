# Verification Record — `case-99-subcritical-equilibrium`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `case-99-subcritical-equilibrium-lean.zip`
- **SHA-256:** `a3e688b47fb78a52d2c445815303019ab6034139161faaa2d38f5c41d52ea24d`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-case-99-subcritical-equilibrium/case-99-subcritical-equilibrium-lean`
- **Build Command:** `lake -d /tmp/verify-case-99-subcritical-equilibrium/case-99-subcritical-equilibrium-lean build`
- **Result:** `Build completed successfully (6625 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **14** headline theorems in `lean/Statement.lean` passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **30** audited declarations (`14` headline theorems + `16` internal structural theorems) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (30 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` |
|---|---|---|
| `Case99SubcriticalStatements.case99_exists_unique_positive_orbit` | `[Mathlib, Init]` (`23` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_unnormalized_gas_iff` | `[Mathlib, Init]` (`39` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.subcritical_persistence_and_boundedness` | `[Init, Mathlib]` (`26` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_non_projectivity_obstruction` | `[Mathlib, Init]` (`36` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_log_jacobian_simplex_and_volume` | `[Mathlib, Init]` (`82` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_equilibrium_linearization_and_jury` | `[Init, Mathlib]` (`172` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_orbit_independent_asymptotic_bounds` | `[Mathlib, Init]` (`37` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_spurious_mm_saddle_characterization` | `[Mathlib, Init]` (`39` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_algebraic_gas_normalized` | `[Mathlib, Init]` (`45` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_algebraic_gas_unnormalized` | `[Mathlib, Init]` (`45` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.eventual_log_box_jacobian_contraction_gas` | `[Init, Mathlib]` (`95` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_saddle_boundary_1div4_1div2_gas` | `[Init, Mathlib]` (`55` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_beyond_saddle_2div5_3div4_gas` | `[Init, Mathlib]` (`55` consts) | `[propext, Classical.choice, Quot.sound]` |
| `Case99SubcriticalStatements.case99_super_threshold_1div2_5div2_basin` | `[Init, Mathlib]` (`54` consts) | `[propext, Classical.choice, Quot.sound]` |

Audited internal structural declarations in `Case99Subcritical` (all `[propext, Classical.choice, Quot.sound]`):
`exists_unique_positive_orig_orbit`, `bounded_and_persists`, `case99_non_projectivity`, `case99_log_jacobian_identities`, `case99_equilibrium_linearization`, `case99_charpoly_trichotomy`, `case99_jury_threshold_and_curve`, `eventual_adjacent_sum_ge`, `eventual_lower_bound_mExact`, `eventual_upper_bound_direct`, `spurious_mm_saddle_iff`, `algebraic_gas_of_mExact_gt_g`, `local_log_ball_jacobian_basin`, `box_tighten_chain_sound`, `log_jacobian_grid_sound`, `certified_case99_global_gas`.

## 3. Independent Exact-Rational & Numerical Check (`checks/`)

- **Command:** `python3 -I checks/verify_case_99_subcritical.py`
- **Output:**
  - `[1/4] Exact Q[g,b] Jury/Orlando identities, spurious saddle [g, 1/b], & 57 algebraic GAS grid points verified`
  - `[2/4] Saddle boundary (1/4, 1/2) (m_exact = 1/4 = g): 1 tighten stage -> [3/5, 1], G=4^3 max ||D(T^6)_log||_{inf,w} <= 0.169677 <= 1/5 < 1`
  - `[2/4] Beyond saddle (2/5, 3/4) (m_exact = 64/225 < 2/5): 3 tighten stages -> [71/100, 89/100], G=5^3 max ||D(T^6)_log||_{inf,w} <= 0.192876 <= 1/5 < 1`
  - `[3/4] Super-threshold (1/2, 5/2) (b = 5/2 > 1 + sqrt(2)): [8/21, 27/56]^3 G=6^3 max ||D(T^8)_log||_inf <= 0.876205 <= 9/10 < 1`
  - `[4/4] 1,000 extreme-start & basin simulations: max tail error = 2.22e-16`
  - `PASS (0.132s)`

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/case-99-subcritical-equilibrium.pdf` (`17` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `case-99-subcritical-equilibrium-lean.zip` (`6625` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `14` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `30` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/case-99-subcritical-equilibrium.pdf` (`17` pages) all verified.
