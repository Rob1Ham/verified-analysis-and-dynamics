# Verification Record — `lagrangian-self-shrinkers-higher-genus`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `lagrangian-self-shrinkers-higher-genus-lean.zip`
- **SHA-256:** `fd838443e8d967dc95e6be4f80944ddd122aa420f523b485120372e6f76bc096`
- **Lean Package Name (`lakefile.toml` & `lake-manifest.json`):** `lagrangian_self_shrinkers_higher_genus`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-lagrangian-self-shrinkers-higher-genus/lagrangian-self-shrinkers-higher-genus-lean`
- **Dependency Cache Note:** The source-only archive was extracted with an empty project `.lake/build` directory and `.lake/packages` linked to a prebuilt Mathlib4 package cache pinned at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, so every module in `HigherGenusShrinkers/` (all 5 files), `Statement.lean`, and `Audit.lean` is compiled from scratch out-of-tree.
- **Build Command:** `lake -d /tmp/verify-lagrangian-self-shrinkers-higher-genus/lagrangian-self-shrinkers-higher-genus-lean build` (logged to `/tmp/verify-lagrangian-self-shrinkers-higher-genus/cold_build.log`)
- **Result:** `Build completed successfully (4683 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **15** headline theorems in `lean/Statement.lean` (`0` local `def` wrappers) passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **32** audited declarations (the 15 headline theorems in `LagrangianSelfShrinkerStatements` plus 17 core library theorems across `HigherGenusShrinkers`) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (32 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` | Scope |
|---|---|---|---|
| `LagrangianSelfShrinkerStatements.whitney_conformality_lagrangian_and_primitive` | `[Init, Mathlib]` (`78` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.whitney_shrinker_pde_and_koranyi` | `[Init, Mathlib]` (`85` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.product_whitney_balance_and_unstable_eigenmodes` | `[Init, Mathlib]` (`64` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.castro_lerma_torus_shrinker_and_maslov` | `[Init, Mathlib]` (`68` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.whitney_torus_heisenberg_crossings` | `[Init, Mathlib]` (`40` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.higher_genus_obstructions` | `[Init, Mathlib]` (`43` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.conformal_pullback_shrinker_invariance` | `[Init, Mathlib]` (`65` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.branched_shrinkers_all_genera_and_riemann_hurwitz` | `[Init, Mathlib]` (`39` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.dual_chirality_special_lagrangian_catenoid` | `[Mathlib, Init]` (`85` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.generating_function_gluing_and_period_obstruction` | `[Mathlib, Init]` (`65` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.origin_crossing_neck_pinching_barriers` | `[Mathlib, Init]` (`65` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.symplectic_symmetry_moment_annihilation` | `[Init, Mathlib]` (`41` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.biharmonic_indicial_gap_and_collar_scaling` | `[Init, Mathlib]` (`44` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.off_origin_unitary_lyapunov_schmidt_balance` | `[Mathlib, Init]` (`71` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.conditional_conjecture_1_all_genera` | `[Init, Mathlib]` (`79` consts) | `[propext, Classical.choice, Quot.sound]` | Explicit weighted-Schauder `Prop` hyp. |

## 3. Independent Symbolic, Rational, & Spectral Suite (`checks/`)

- **Command:** `python3 -I checks/verify_higher_genus_shrinkers.py`
- **Summary of Checks (`status: ALL_CHECKS_PASSED`):**
  1. `whitney_and_products`: stereographic Whitney immersion $W_n$ conformality, Lagrangianity $\omega_0 = 0$, exact Liouville primitive $f_W(t) = (t^2 - 1)/(4(1 + t^2))$, conformal Laplace–Beltrami residual $< 10^{-14}$ across $n \in \{1, 2, 3, 4\}$, Korányi unit-sphere identity $\Vert W_n\Vert^4 + 4\varphi_W^2 = 1$, and exact $-24$ eigenvalue of $\varphi_1 - \varphi_2$ on $W_1 \times W_1$.
  2. `castro_lerma_tori_and_crossings`: twisted torus profile positivity $D_N(\sigma) \ge (\sqrt{N+1} - \sqrt{N})^2 > 0$ and shrinker ODE residual $< 10^{-12}$ across $N \in \{1, 2, 3, 4\}$, transverse $c = 2$ Heisenberg crossings $\zeta_*^\pm = \frac{3}{4} \pm i\frac{\sqrt{23}}{4}$, and $N = 1, 2$ profile intersection $x_* = (5\sqrt{3} + 3)/132$.
  3. `branched_conformal_shrinkers`: Cauchy–Riemann conformal pullback invariance $\Delta_{\tilde{g}}\tilde{\theta} + 16\tilde{\varphi} = 0$ (residual $< 10^{-14}$), hyperelliptic separability across $0 \le g \le 6$, and Riemann–Hurwitz branch-order positivity $2d + 2g - 2 \ge 2g > 0$ for $g \ge 1$.
  4. `catenoid_necks_and_origin_barriers`: dual-chirality special-Lagrangian catenoid necks $N_\varepsilon^{(\sigma)}$ ($\sigma = \pm 1$) with $\theta \equiv 0$, waist period $0$, radial collar jump $-\sigma\varepsilon^2(1 + 2\log(1/\varepsilon))$, eigenfunction cancellation $1 + 2(-1/2) = 0$, pointwise normal identity $(\partial_{\varepsilon^2} N_\varepsilon^{(\sigma)})^\perp = \sigma J\,dN_\varepsilon^{(\sigma)}(\nabla_g\log r)$ to $< 10^{-14}$, and leading-order neck pinching $\varepsilon^2 - \varepsilon^2 = 0$.
  5. `off_origin_unitary_gluing_and_spectral_gap`: $(\mathcal{C}\text{-odd}, \mathcal{R}_2\text{-even})$ discrete symmetry annihilation of all four $\mathfrak{u}(2)$ moment generators, $32 \times 32$ Fourier spectral verification on $W_1 \times W_1$ confirming $\sigma_{\min}(L_0\vert_{V_{\mathrm{sym}}}) \approx 1.116011 > 1.0$, even-mode biharmonic indicial positivity on $(0, 2)$, $\Phi_{\mathrm{ht}}'(1/2) = 24/25$, and unique Lyapunov–Schmidt root $s_1(\varepsilon) \in (1/2, \sqrt{2/3})$ across $\varepsilon \in \{1/7, 1/10, 1/20, 1/50, 1/100\}$.

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/lagrangian-self-shrinkers-higher-genus.pdf` (`17` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `lagrangian-self-shrinkers-higher-genus-lean.zip` (`4683` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `15` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `32` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/lagrangian-self-shrinkers-higher-genus.pdf` (`17` pages) all verified.
