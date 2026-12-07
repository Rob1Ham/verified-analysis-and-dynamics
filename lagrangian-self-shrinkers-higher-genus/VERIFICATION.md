# Verification Record — `lagrangian-self-shrinkers-higher-genus`

## 1. Cold Out-of-Tree Bundle Build & SHA-256 Digest

- **Archive:** `lagrangian-self-shrinkers-higher-genus-lean.zip`
- **SHA-256:** `621df681140c467406a324b6cc3dfbc0a5f8e10750c9741a74bc51559bea946b`
- **Lean Package Name (`lakefile.toml` & `lake-manifest.json`):** `lagrangian_self_shrinkers_higher_genus`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib4 Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Cold Extraction Path:** `/tmp/verify-lagrangian-self-shrinkers-higher-genus/lagrangian-self-shrinkers-higher-genus-lean`
- **Dependency Cache Note:** The source-only archive was extracted with an empty project `.lake/build` directory and `.lake/packages` linked to a prebuilt Mathlib4 package cache pinned at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, so every module in `HigherGenusShrinkers/` (all `11` files), `Statement.lean`, and `Audit.lean` was compiled from scratch out-of-tree.
- **Build Command:** `lake -d /tmp/verify-lagrangian-self-shrinkers-higher-genus/lagrangian-self-shrinkers-higher-genus-lean build` (logged to `/tmp/verify-lagrangian-self-shrinkers-higher-genus/cold_build.log`)
- **Result:** `Build completed successfully (5365 jobs)`, `0` errors, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.

## 2. Mechanical Statement Purity & Axiom Audit (`lean/Audit.lean`)

All **21** headline theorems in `lean/Statement.lean` (`0` local `def` wrappers) passed `#statement_constants` (100% of constants in `[Init, Mathlib]`) and all **62** audited declarations (the `21` headline theorems in `LagrangianSelfShrinkerStatements` plus `41` core library theorems and lemmas across the `11` `HigherGenusShrinkers` modules) passed `#print axioms` with standard axioms `[propext, Classical.choice, Quot.sound]` only (`AUDIT_OK (62 declarations verified, standard axioms only)`):

| Declaration | `#statement_constants` | `#print axioms` | Lean Scope |
|---|---|---|---|
| `LagrangianSelfShrinkerStatements.whitney_conformality_lagrangian_and_primitive` | `[Init, Mathlib]` (`93` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.whitney_shrinker_pde_and_koranyi` | `[Init, Mathlib]` (`99` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.product_whitney_balance_and_unstable_eigenmodes` | `[Init, Mathlib]` (`79` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.lagrangian_shrinker_criterion_and_homothety` | `[Init, Mathlib]` (`118` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.castro_lerma_torus_shrinker_and_maslov` | `[Init, Mathlib]` (`83` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.whitney_torus_heisenberg_crossings` | `[Init, Mathlib]` (`40` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.higher_genus_obstructions` | `[Init, Mathlib]` (`43` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.conformal_pullback_shrinker_invariance` | `[Init, Mathlib]` (`65` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.branched_shrinkers_all_genera_and_riemann_hurwitz` | `[Init, Mathlib]` (`39` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.dual_chirality_special_lagrangian_catenoid` | `[Mathlib, Init]` (`100` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.generating_function_gluing_and_period_obstruction` | `[Mathlib, Init]` (`80` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.origin_crossing_neck_pinching_barriers` | `[Mathlib, Init]` (`65` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.symplectic_symmetry_moment_annihilation` | `[Init, Mathlib]` (`41` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.biharmonic_indicial_gap_and_collar_scaling` | `[Init, Mathlib]` (`44` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.off_origin_unitary_lyapunov_schmidt_balance` | `[Mathlib, Init]` (`86` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.unbranched_cover_genus_two_to_all_genera` | `[Init, Mathlib]` (`30` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.weinstein_graph_lagrangian_immersion` | `[Mathlib, Init]` (`84` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.hyperkahler_lawlor_neck_and_cswap_jacobian` | `[Init, Mathlib]` (`93` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.parametric_banach_ift_perturbation` | `[Mathlib, Init]` (`69` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.arclength_linearized_garding_and_spliced_parametrix` | `[Init, Mathlib]` (`126` consts) | `[propext, Classical.choice, Quot.sound]` | Unconditional |
| `LagrangianSelfShrinkerStatements.conjecture_1_all_genera_via_genus_two_and_covers` | `[Mathlib, Init]` (`296` consts) | `[propext, Classical.choice, Quot.sound]` | Closed smooth 2-manifolds (`g = 0, 1` & covers unconditional; `g = 2` Schauder hyp.) |

## 3. Independent Symbolic, Rational, Lawlor-Neck, & Spectral Suite (`checks/`)

- **Command:** `python3 -I checks/verify_higher_genus_shrinkers.py`
- **Summary of Checks (`status: ALL_CHECKS_PASSED`):**
  1. `sec2_whitney_and_products`: stereographic Whitney immersion $W_n$ conformality, Lagrangianity $\omega_0 = 0$, exact Liouville primitive $f_W(t) = (t^2 - 1)/(4(1 + t^2))$, conformal Laplace–Beltrami residual $< 10^{-14}$ across $n \in \{1, 2, 3, 4\}$, Korányi unit-sphere identity $\Vert W_n\Vert^4 + 4\varphi_W^2 = 1$, exact $-24$ eigenvalue of $\varphi_1 - \varphi_2$ on $W_1 \times W_1$, half-dimensional Lagrangian frame completeness, and homothetic collapse ODE $\rho'(t) = -c/\rho(t)^3$.
  2. `sec3_tori_crossings_and_obstructions`: twisted torus profile positivity $D_N(\sigma) \ge (\sqrt{N+1} - \sqrt{N})^2 > 0$ and shrinker ODE residual $< 10^{-14}$ across $1 \le N \le 6$, transverse $c = 2$ Heisenberg crossings $\zeta_*^\pm = \frac{3}{4} \pm i\frac{\sqrt{23}}{4}$, $N = 1, 2$ profile intersection $x_* = (5\sqrt{3} + 3)/132$, and higher-genus Gauss–Bonnet curvature gap $8\pi(g - 1) > 0$.
  3. `sec4_branched_conformal_shrinkers`: Cauchy–Riemann conformal pullback invariance $\Delta_{\tilde{g}}\tilde{\theta} + 16\tilde{\varphi} = 0$ (residual $< 10^{-15}$), hyperelliptic separability across $0 \le g \le 5$, and Riemann–Hurwitz branch-order positivity $2d + 2g - 2 \ge 2g > 0$ for $g \ge 1$.
  4. `sec5_catenoid_necks_and_origin_barriers`: dual-chirality special-Lagrangian catenoid necks $N_\varepsilon^{(\sigma)}$ ($\sigma = \pm 1$) with $\theta \equiv 0$, waist period $0$, radial collar jump $-\sigma\varepsilon^2(1 + 2\log(1/\varepsilon))$, eigenfunction cancellation $1 + 2(-1/2) = 0$, pointwise normal identity $(\partial_{\varepsilon^2} N_\varepsilon^{(\sigma)})^\perp = \sigma J\,dN_\varepsilon^{(\sigma)}(\nabla_g\log r)$ to $< 10^{-15}$, and leading-order neck pinching $\varepsilon^2 - \varepsilon^2 = 0$.
  5. `sec6_lawlor_weinstein_and_covers`: $(g - 1)$-sheeted unbranched covering Euler reduction $(g - 1)(-2) = 2 - 2g$, curved Weinstein cotangent-graph Lagrangian immersion verification, closed-form hyperkähler special-Lagrangian Lawlor neck $N_{\varepsilon, 24/7}$ identities to $< 10^{-14}$, $\mathcal{C}_{\mathrm{swap}}$ $(7 \pm 24i)/25$ Kähler angle diagonalization on $(t_{A,1}, t_{A,2})$ ($\det_{\mathbb{C}} = -i$), exact $\mathcal{C}_{\mathrm{swap}}$-Lawlor neck involution $(r, \tau) \mapsto (\frac{7}{25 r}, \pi - \tau)$ with fixed waist circle $r_* = \frac{\sqrt{7}}{5}$, full-spectrum non-antipodal biharmonic indicial bound $\vert P_k(\frac{3}{2})\vert \ge \frac{9}{16}$ across $0 \le k \le 11$, 2D periodic arclength Gårding energy identity to $1.4 \times 10^{-14}$, exact rational $4 \times 4$ $\mathfrak{u}(2)$ neck-jet determinant $\det M_4(m) = \frac{432}{625}(1 - 5m) \approx 0.44400369 > 0$ ($\bar{\mu} \approx 0.22847329$), $32 \times 32$ Fourier spectral verification $\sigma_{\min}(\mathcal{L}_{\mathrm{shr}}\vert_{V_{\mathrm{sym}}}) \approx 1.116011 > 1.0$, and unique Lyapunov–Schmidt root $s_1(\varepsilon) \in (1/2, \sqrt{2/3})$ across $\varepsilon \in (0, 1/7]$.

## 4. White Paper Compilation (`paper/`)

- **Compiler:** `tectonic`
- **Output:** `paper/lagrangian-self-shrinkers-higher-genus.pdf` (`22` pages, `0` errors, `0` undefined references or citations).

## 5. Verification Summary

- **Status:** **`PASS`** — Cold out-of-tree `lake build` of `lagrangian-self-shrinkers-higher-genus-lean.zip` (`5365` jobs), `#statement_constants` purity (`[Init, Mathlib]` only) across all `21` theorems in `lean/Statement.lean`, `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) across all `62` declarations in `lean/Audit.lean`, independent standard-library check script in `checks/`, and compiled white paper `paper/lagrangian-self-shrinkers-higher-genus.pdf` (`22` pages) all verified.
