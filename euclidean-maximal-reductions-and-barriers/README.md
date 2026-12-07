# Euclidean Maximal Reductions, Restricted Weak-Type $(1,1)$ Regimes, and High-Dimensional Structural Barriers

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Kernel Verification:** `0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`, and `#statement_constants` confirms every theorem in `lean/Statement.lean` uses only Mathlib4 and Lean 4 core declarations.  
> **Scope & Transparency on Hypotheses:** Whether the centered Euclidean Hardy–Littlewood maximal weak-type $(1,1)$ constant $c_n$ on $\mathbb{R}^n$ (Stein–Strömberg, *Ark. Mat.* **21**, 1983, 259–269) or the centered Euclidean heat maximal weak-type $(1,1)$ constant $h_n$ is bounded independently of dimension ($c_n = O(1)$, $h_n = O(1)$) **remains open**. In `lean/Statement.lean`, **unconditional** theorems proved from first principles cover the sharp $\sqrt{\pi e/2}\,\sqrt{n}$ and exact $A_n = \Gamma(\frac{n}{2}+1)(\frac{2e}{n})^{n/2}$ pointwise ball-to-heat comparison and optimality (Theorem 1.1), Euclidean ball microdoubling and cubic Tauberian constants (Theorem 2.1), pointwise $C^2$ Rellich and $C^3$ curl-free Hessian null-Lagrangian identities, rank-1 Hessian bracket vanishing, compactly supported $C^3$ all-dimension Miranda–Nirenberg constant $9$, sharp 1D single-lobe Sz.-Nagy constant $9/\pi^2$, and $C^{1,1}$ Stampacchia primitive (Theorems 2.3, 2.6, 2.7(a)–(c)), $t = 0$ stopping-time Tonelli dual certification, finite-set LP minimax equality, supercritical Bessel $z = 0$ bound, paraboloid outer micro-shell $< 2/(e-1)$, sharp-ball focal bound $\le e/(e-1)$, tangent-ball sector enclosure $\le 2\omega_n\rho^n$, and radial maximal bound $\le 4$ (Theorems 3.1–3.3), blossom residue geometry and $[1, n] / [1, \sqrt{n}] / [1, 2]$ window factors (Theorem 3.4(a),(c)), Laguerre flag-nerve disjointness, $[0, 2]$ ray contraction, universal star-cone disjointness, $< 4\max(1, S/r_{\min})$ exposed surface area, sign-immune reverse-Markov non-grazing, fixed-$k$ thin-shell vanishing, and $1{,}785{,}600$ octave-separated windowed laminar trees (Theorems 4.1–4.3, 4.5, 4.6(a)), ambient sphere $< 5.35$ and polar $L\log L(S^{n-1})$ factorization via the centered spherical-cap maximal operator on $S^{n-1}$, solid-ellipsoid $\mathrm{GL}(\mathbb{R}^n)$ invariance vs. $\|A\|\|A^{-1}\|$ surface Jacobian oscillation, and oblate-ellipsoid amplification (Theorems 5.1, 5.3, 5.4), together with the $3^{n/2}$ orthogonal-triangle Laguerre and Rota Brownian-bridge obstructions, $(3\sqrt{3}/4)^n$ sagitta crowding blowup, $4(n-1)$-atom isotropic spherical codes, multi-scale star-cone avoidance, Cesàro cubic, Thue–Morse parabolic Cantor, and parallel $(n-1)$-disk wake barriers (Theorems 6.1(a)–(b), 6.2–6.5). By contrast, **conditional reductions and explicit-interface theorems** state every external analytic or single-window input directly in the signature of `lean/Statement.lean`: `HeatMaximalWeakBound → SpectorStockdaleMainTheorem` (Theorem 1.2, formalizing the transfer of Spector–Stockdale, `arXiv:2609.05377v2`, while keeping their heat bound `HeatMaximalWeakBound` as an unassumed `Prop`), `NaorTaoScaleLocalization` (`hNT`, Theorem 2.2), integrated collar / Rellich–Poon / Stampacchia dissipation hypotheses (Theorems 2.4, 2.5, 2.7(d), 6.1(c)), single-window minimax hypothesis `hWin` in the $[1, W] \Rightarrow \text{global}$ blossom transfer (Theorem 3.4(b)), `HasRayTransversalityBound` (`hray_pred`, Theorem 4.4), `MovingBallChainFluxHypothesis` (Theorem 4.6(b)), and 1D factor tail hypotheses in product/torus Bellman cascades (Theorem 5.2).  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (comprehensive MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. Mathematical Context and Main Results

Let $\mathcal{M}f(x) = \sup_{r > 0} (\omega_n r^n)^{-1}\int_{B(x, r)} |f(y)|\,dy$ ($\omega_n = \pi^{n/2}/\Gamma(\frac{n}{2}+1)$) and $\mathcal{H}_* f(x) = \sup_{t > 0} |(h_t * f)(x)|$ ($h_t(z) = (4\pi t)^{-n/2}e^{-\|z\|^2/(4t)}$) denote the centered Euclidean Hardy–Littlewood and heat maximal operators on $\mathbb{R}^n$, with weak-type $(1,1)$ operator norms $c_n$ and $h_n$. Since E. M. Stein (*Bull. Amer. Math. Soc. (N.S.)* **7** (1982), no. 2, 359–376; **9** (1983), no. 1, 71–73) proved dimension-free $L^p(\mathbb{R}^n)$ bounds ($p > 1$) and E. M. Stein and J.-O. Strömberg (*Ark. Mat.* **21** (1983), no. 2, 259–269) proved $c_n = O(n)$ for Euclidean balls and $O(n\log n)$ for arbitrary norms, determining the asymptotic growth of $c_n$ as $n \to \infty$ has remained one of the central open problems of high-dimensional harmonic analysis (cf. P. M. Knopf, *Studia Math.* **67** (1980), 73–84; *Ark. Mat.* **24** (1986), no. 1, 103–118; *Pacific J. Math.* **129** (1987), no. 1, 77–84; H.-Q. Li, *Pacific J. Math.* **263** (2013), no. 1, 253–256; J. Bourgain, *Amer. J. Math.* **108** (1986), no. 6, 1467–1476; *Israel J. Math.* **54** (1986), no. 3, 257–265; **203** (2014), 275–293; A. Carbery, *Bull. Amer. Math. Soc. (N.S.)* **14** (1986), no. 2, 269–273; D. Müller, *Pacific J. Math.* **142** (1990), no. 2, 297–312; A. Naor and T. Tao, *J. Funct. Anal.* **259** (2010), no. 3, 731–779; J. M. Aldaz, *Ann. of Math.* (2) **173** (2011), no. 2, 1013–1023; *J. Math. Anal. Appl.* **449** (2017), no. 2, 1741–1753; D. Spector and C. B. Stockdale, `arXiv:2609.05377v2`, 2026; E. Carneiro and J. Weigt, `arXiv:2610.18544v1`, 2026; V. Ciccone, M. Hormozi, J. Madrid, J. Niksiński, and B. Wróbel, `arXiv:2610.10247v1`, 2026).

This package provides self-contained proofs and Lean 4 formalizations across six interconnected directions:

1. **Optimal $\sqrt{\pi e/2}\,\sqrt{n}$ ball-to-heat comparison and conditional weak-$(1,1)$ transfer (`SpectorStockdaleBridge.lean`):**  
   At the optimal caloric scale $t = r^2/(2n)$, Theorem 1.1 proves $\mathbf{1}_{B(0,r)}/|B(0,r)| \le A_n h_{r^2/(2n)} \le \sqrt{\pi e/2}\,\sqrt{n}\,h_{r^2/(2n)}$ with $A_n = \Gamma(\frac{n}{2}+1)(\frac{2e}{n})^{n/2}$, establishes optimality of $A_n$ across all $t > 0$ and of $\sqrt{\pi e/2} \approx 2.06636568$ at $n = 1$, and proves $\mathcal{M}f(x) \le A_n\mathcal{H}_*|f|(x) \le \sqrt{\pi e/2}\,\sqrt{n}\,\mathcal{H}_*|f|(x)$ everywhere on $\mathbb{R}^n$ for arbitrary $f : \mathbb{R}^n \to \mathbb{R}$. Theorem 1.2 formalizes both the unconditional implication `HeatMaximalWeakBound → SpectorStockdaleMainTheorem` (Spector–Stockdale, `arXiv:2609.05377v2`, Theorems 1.2 and 1.1) and the explicit constant transfer $C' = \sqrt{\pi e/2}\,C$.

2. **Parabolic Tauberian bounds, Rellich–Cordes collar absorption, curl-free Hessian null Lagrangians, Miranda–Nirenberg constant $9$, & sub-$\Lambda$ spatial square functions (`HeatWindowedTauberian.lean`, `HeatCollarQuarticAbsorption.lean`, `CurlFreeHessianAndSpatialSquare.lean`):**  
   Theorems 2.1–2.5 formalize $(1 + 1/n)^n < e < 5$ ball microdoubling, padded cubic Tauberian constants $< 3.967$ (global) and $< 4.998$ (single octave), conditional $(\log n)^{1/3}$ windowed heat synthesis under `NaorTaoScaleLocalization`, pointwise $C^2$ Rellich mixed-derivative cancellation, coupled order-0/order-1 collar quartic absorption $\kappa m Q_{>2\kappa} \le \min(2I_{\mathrm{src}}^{(2)}, I_{\mathrm{src}}^{(0)}) + I_{\mathrm{quart}}$, volume-radius encroachment, and cutoff-free inhomogeneous Rellich–Poon backward-Gaussian square completion. Theorem 2.6 proves unconditionally the pointwise $C^3$ curl-free Hessian null-Lagrangian divergence identity
   

$$
(\Delta\psi)^2 - \|D^2\psi\|_{\mathrm{HS}}^2 = \operatorname{div}\bigl((\Delta\psi)\nabla\psi - (D^2\psi)\nabla\psi\bigr),
$$

   identical vanishing of all three weighted null-Lagrangian brackets on rank-1 Hessians $\tau v\otimes v$, and—for every $\psi \in C_c^3(\mathbb{R}^n)$ with $|\psi| \le B$—the $L^2$ isometry $\int \|D^2\psi\|_{\mathrm{HS}}^2 = \int (\Delta\psi)^2$ and dimension-free Miranda–Nirenberg inequality $\int |\nabla\psi|^4 \le 9B^2\int (\Delta\psi)^2$. Theorem 2.7 proves the sharp 1D single-lobe Sz.-Nagy bound $\int_a^b (f')^4 \le \frac{9}{\pi^2}B^2\int_a^b (f'')^2$ ($\frac{9}{\pi^2} \approx 0.91189065$, saturated on $(u_*')^2 = u_* - u_*^4$), the $C^{1,1}$ Stampacchia truncation primitive $\Theta_\Lambda$, and the sub-$\Lambda$ vertical spatial square-function bound $\le \Lambda m$.

3. **$t = 0$ stopping-time $T_\tau^*$ minimax duality, star-shaped focal $\le \frac{e}{e-1}$ & radial $\le 4$ bounds, and deterministic $[1, W]$ blossom localization (`StoppingTimeMinimaxAndStarFocal.lean`, `DeterministicBlossomLocalization.lean`):**  
   Theorem 3.1 proves Tonelli stopping-time dual certification and exact finite-set LP minimax equality on $\Delta_M \times \Delta_N$. Theorem 3.2 proves via Gamma rising-factorial domination that the spherically averaged heat power series is bounded by $1$ at $s \ge r^2/(2n)$, establishes $A_n \ge A_2 = e$ ($n \ge 2$), bounds forward/backward paraboloid outer micro-shells strictly below $\frac{2}{e-1} < \frac{e}{e-1}$, and proves the direct sharp-ball star-shaped/annular focal bound $|E|\,\|T_r^*\mu_{\mathrm{exp}}\|_{L^\infty(\mathbb{R}^n)} \le \frac{e}{e-1} \approx 1.58197671$ across all $n \ge 1$. Theorem 3.3 proves the Euclidean tangent-ball sector enclosure $\operatorname{vol}(D_{t,\rho}) \le 2\operatorname{vol}(B(0,\rho))$ ($n \ge 1$) and 1D two-chain interval covering $\le 2$, yielding the dimension-free radial maximal bound $\le 4$ (cf. M. T. Menárguez and F. Soria, *Collect. Math.* **43** (1992), no. 3, 243–251; *Rend. Circ. Mat. Palermo* (2) **41** (1992), no. 3, 342–352). Theorem 3.4 formalizes the deterministic top-down $(1 + \tau)$-blossom recursion on $\mathbb{R}^n$, transferring any single-window $[1, W]$ minimax bound $C_W$ to
   

$$
c_n \le \bigl(\lceil\log(1/\tau)/\log W\rceil + 1\bigr)\bigl(\sqrt{C_W} + (1 + \tau)^{n/2}\bigr)^2,
$$

   giving factor $2$ on $[1, n]$, factor $3$ on $[1, \sqrt{n}]$, and factor $\lceil\log_2 n\rceil + 1$ on a single dyadic octave $[1, 2]$ ($C_{[1,2]} = O(1) \Rightarrow c_n = O(\log n)$).

4. **Laguerre arrangement geometry, $< 4\max(1, S/r_{\min})$ surface area, non-grazing, & windowed laminar trees (`LaguerreFlagNerveAndStarCones.lean`, `LaguerreBallSurfaceDichotomy.lean`, `LaguerreMomentBarycenterNonGrazing.lean`, `LaguerreWindowedTreeLemma.lean`):**  
   Theorems 4.1–4.6 formalize Aurenhammer flag-nerve disjointness of incomparable moment-ball Laguerre cells (cf. Aurenhammer, *SIAM J. Comput.* **16** (1987), no. 1, 78–96), $[0, 2]$ subdifferential ray contraction, universal outer-cap star-cone disjointness, the sharp dimension-free ball-union exposed surface-area bound $< 4\max(1, S/r_{\min})\,n\omega_n S^{n-1}$ (sharpening to $< 2(S/r_{\min})\,n\omega_n S^{n-1}$ for $r_{\min} \le \frac{\log 2}{n}S$), sign-immune reverse-Markov non-grazing $\ge \frac{\rho_i}{2 - \rho_i} > \frac{\rho_i}{2}$ paired with an explicit planar 3-atom pre-division counterexample, conditional dyadic $\delta_*^{-2}\log(2W)$ sharpening under `HasRayTransversalityBound`, fixed-$k$ thin-shell vanishing $\delta^{(n-2)/2} \to 0$ ($n \ge 3$), and the unconditional $C_{\mathrm{oct}} = 1{,}785{,}600$ octave-separated laminar windowed tree bound alongside the conditional `MovingBallChainFluxHypothesis` reduction with explicit constant $57{,}536{,}000$.

5. **Ambient sphere $< 5.35$, polar $L\log L(S^{n-1})$ factorization, Bellman cascades, & ellipsoid invariance vs. amplification (`SpherePolarAndBellman.lean`, `EllipsoidComparisons.lean`):**  
   Theorems 5.1–5.4 prove the dimension-free ambient sphere weak-$(1,1)$ bound $\le 5.35$ on $S^{n-1} \subset \mathbb{R}^n$ ($n \ge 3$) and polar factorization through the intrinsic centered spherical-cap maximal operator on $S^{n-1}$, the $B$-fold Bellman product cascade $\le 2h + 2c$ (cf. Nazarov–Treil–Volberg, *Acta Math.* **190** (2003), 151–239; Melas, *Ann. of Math.* **157** (2003), 647–688) and Clifford-torus Besicovitch cascade $\le 8 + 2e^{-39}$, solid-ellipsoid $\mathrm{GL}(\mathbb{R}^n)$ invariance vs. exact $\|A\|\|A^{-1}\|$ surface normal-Jacobian oscillation, and oblate-ellipsoid interior trough $< 2$ alongside $\frac{\sqrt{7}+3}{4} > 1.4114$ amplification over round spheres ($> 1.48$ for $n \ge 8$).

6. **High-dimensional structural obstructions (`HighDimStructuralObstructions.lean`, `IsotropicCodeAndPiercingObstruction.lean`, `ThueMorseAndParallelDiskObstructions.lean`):**  
   - *$\Omega(\sqrt{n})$ cylindrical-shell pedestal + strip-cloud obstruction (Theorem 6.1):* across the $O(n^{-3/2})$ spherical-shell transition window $[t_1, t_2]$, $\log(t_2/t_1) \le 12\sqrt{2}/\sqrt{n}$, forcing $Q_{\mathrm{time}} \ge c_0\sqrt{n}$ and $\min(2I_{\mathrm{src}}^{(2)}, I_{\mathrm{src}}^{(0)}) + I_{\mathrm{quart}} \ge c_0\sqrt{n}\,\kappa m$.
   - *Unified $3^{n/2}$ Laguerre & Rota Brownian-bridge obstructions (Theorem 6.2):* in $\mathbb{R}^{2d}$, $N = 3d$ orthogonal-plane equilateral-triangle unit atoms generate $3^d = 3^{n/2}$ simultaneously strictly exposed ultra-collapsed Laguerre $d$-cells ($1 - \sigma^2/R_d^2 = \delta_*$), while the single-atom Rota Brownian-bridge exterior concentration ratio satisfies $Q_{\mathrm{Rota}}(n) \ge \frac{2}{3(n+1)}\,3^{n/2} \to +\infty$.
   - *$(3\sqrt{3}/4)^n$ spherical-sagitta symmetric crowding blowup (Theorem 6.3):* parallelogram unit-ball intersection volume bound $\le (1 - \|y-z\|^2/4)^{n/2}\omega_n$, exact cubic maximum $\frac{1}{2}(1-z_1)(1+z_1)^2 \le \frac{16}{27} = (\frac{4}{3\sqrt{3}})^2$ at $z_1 = \frac{1}{3}$, and exponential blowup $(3\sqrt{3}/4)^n / n^{3/2} \to +\infty$ ($\frac{3\sqrt{3}}{4} > 1.299$) for inverse-crowding $T_r T_r^*$ weights.
   - *Isotropic spherical codes, Cesàro cubic, Thue–Morse Cantor, & parallel $(n-1)$-disks (Theorems 6.4–6.5).*

---

## 2. One-to-One Concordance: README, White Paper, and `lean/Statement.lean`

| Result | White Paper | Plain Mathlib4 Theorem (`lean/Statement.lean`) | Scope |
|---|---|---|---|
| Optimal $\sqrt{\pi e/2}\sqrt{n}$ & $A_n$ ball-to-heat comparison & sharpness | Theorem 1.1 | `EuclideanMaximalStatements.spector_stockdale_pointwise_comparison_and_optimality` | Unconditional |
| Conditional transfer `HeatMaximalWeakBound → SpectorStockdaleMainTheorem` | Theorem 1.2 | `EuclideanMaximalStatements.heat_maximal_weak_bound_implies_ball_weak_bound` | Explicit `Prop` transfer |
| Ball microdoubling $< e$ & cubic Tauberian $< 3.967, 4.998$ | Theorem 2.1 | `EuclideanMaximalStatements.euclidean_ball_microdoubling_and_cubic_tauberian` | Unconditional |
| Conditional $(\log n)^{1/3}$ windowed heat synthesis | Theorem 2.2 | `EuclideanMaximalStatements.windowed_heat_log_one_third_synthesis` | Explicit `hNT`, `hTaub`, `hOct` |
| Pointwise $C^2$ Rellich spatiotemporal divergence cancellation | Theorem 2.3 | `EuclideanMaximalStatements.rellich_spatiotemporal_divergence_cancellation` | Unconditional |
| Coupled order-0/1 collar quartic absorption & volume encroachment | Theorem 2.4 | `EuclideanMaximalStatements.coupled_collar_quartic_absorption_and_volume_encroachment` | Explicit collar/encr. hyp. |
| Cutoff-free inhomogeneous Rellich–Poon Gaussian identity & bound | Theorem 2.5 | `EuclideanMaximalStatements.cutoff_free_rellich_poon_inhomogeneous_bound` | Explicit `hderiv` hyp. |
| $C^3$ curl-free Hessian null Lagrangian, rank-1 vanishing & $C_c^3$ constant $9$ | Theorem 2.6 | `EuclideanMaximalStatements.curl_free_hessian_null_lagrangian_and_miranda_nirenberg_nine` | Unconditional (on $C_c^3$) |
| Sharp 1D Sz.-Nagy $9/\pi^2$, soliton, Stampacchia & sub-$\Lambda$ square fn. | Theorem 2.7 | `EuclideanMaximalStatements.sz_nagy_sharp_1d_constant_and_sub_lambda_spatial_square` | (a)–(c) uncond.; (d) `hdissip` |
| $t = 0$ stopping-time $T_\tau^*$ dual certification & finite LP minimax | Theorem 3.1 | `EuclideanMaximalStatements.stopping_time_minimax_duality_and_finite_lp_farkas` | Unconditional |
| Supercritical Bessel $z = 0$, paraboloid $< \frac{2}{e-1}$ & focal $\le \frac{e}{e-1}$ | Theorem 3.2 | `EuclideanMaximalStatements.supercritical_heat_paraboloid_and_star_focal_bounds` | Unconditional |
| Tangent-ball sector $\le 2\omega_n\rho^n$, 1D two-chain & radial $\le 4$ | Theorem 3.3 | `EuclideanMaximalStatements.tangent_ball_sector_enclosure_and_radial_le_four` | Unconditional |
| Deterministic $[1, W]$ $(1+\tau)$-blossom transfer & $[1, 2] \Rightarrow O(\log n)$ | Theorem 3.4 | `EuclideanMaximalStatements.deterministic_multiwindow_blossom_localization` | (a),(c) uncond.; (b) `hWin` |
| Aurenhammer flag nerve, $[0, 2]$ ray contraction & disjoint star-cones | Theorem 4.1 | `EuclideanMaximalStatements.laguerre_flag_nerve_ray_inclusion_and_star_cones` | Unconditional |
| Ball-union exposed surface area $< 4\max(1, S/r_{\min})\,n\omega_n S^{n-1}$ | Theorem 4.2 | `EuclideanMaximalStatements.ball_union_surface_area_dichotomy` | Unconditional |
| Sign-immune reverse-Markov non-grazing & 3-atom planar counterexample | Theorem 4.3 | `EuclideanMaximalStatements.moment_barycenter_undivided_nongrazing_and_predivision_counterexample` | Unconditional |
| Conditional dyadic layer-cake $\delta_*^{-2}\log(2W)$ shell sharpening | Theorem 4.4 | `EuclideanMaximalStatements.dyadic_layercake_nongrazing_shell_sharpening` | Explicit `hray_pred` |
| Moment-radius concavity, ball-cut equality & fixed-$k$ thin-shell vanishing | Theorem 4.5 | `EuclideanMaximalStatements.concavity_ball_cut_and_fixed_k_thin_shell_vanishing` | Unconditional |
| Unconditional $1{,}785{,}600$ octave-separated & conditional windowed trees | Theorem 4.6 | `EuclideanMaximalStatements.unconditional_octave_separated_and_conditional_windowed_trees` | (a) uncond.; (b) flux hyp. |
| Ambient sphere $< 5.35$ & polar factorization via spherical-cap maximal | Theorem 5.1 | `EuclideanMaximalStatements.ambient_sphere_lt_535_and_spherical_polar_factorization` | Unconditional |
| Product $\le 2h + 2c$ & Clifford-torus $\le 8 + 2e^{-39}$ Bellman cascades | Theorem 5.2 | `EuclideanMaximalStatements.unconditional_product_and_torus_bellman_cascades` | Explicit 1D factor tail hyp. |
| Solid-ellipsoid $\mathrm{GL}(\mathbb{R}^n)$ invariance vs. $\Vert A\Vert\Vert A^{-1}\Vert$ surface weight | Theorem 5.3 | `EuclideanMaximalStatements.solid_ellipsoid_invariance_vs_surface_condition_number` | Unconditional |
| Oblate-ellipsoid trough $< 2$ vs. $\frac{\sqrt{7}+3}{4} > 1.4114$ amplification | Theorem 5.4 | `EuclideanMaximalStatements.oblate_ellipsoid_trough_and_amplification` | Unconditional |
| Pedestal + strip-cloud $\Omega(\sqrt{n})$ temporal & collar obstruction | Theorem 6.1 | `EuclideanMaximalStatements.pedestal_cloud_sqrt_dim_temporal_and_collar_obstruction` | (a)–(b) uncond.; (c) explicit hyp. |
| Unified $3^{n/2}$ orthogonal-triangle Laguerre & Rota bridge obstructions | Theorem 6.2 | `EuclideanMaximalStatements.unified_three_pow_half_dim_laguerre_and_rota_bridge_obstructions` | Unconditional |
| $(3\sqrt{3}/4)^n$ spherical-sagitta symmetric crowding blowup | Theorem 6.3 | `EuclideanMaximalStatements.spherical_sagitta_three_sqrt_three_div_four_crowding_obstruction` | Unconditional |
| $4(n-1)$-atom isotropic spherical code & multi-scale star-cone avoidance | Theorem 6.4 | `EuclideanMaximalStatements.two_latitude_isotropic_code_and_star_cone_avoidance` | Unconditional |
| Cesàro cubic, Thue–Morse Cantor $> 0.0545\cdot 2^{k+1}$ & parallel disks | Theorem 6.5 | `EuclideanMaximalStatements.cesaro_cubic_thue_morse_and_parallel_disk_obstructions` | Unconditional |

---

## 3. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Scope and hypothesis disclosure, mathematical overview, 28-theorem concordance, and build instructions |
| `paper/euclidean-maximal-reductions-and-barriers.pdf` | 33-page self-contained mathematical white paper (compiled from `.tex`) |
| `lean/Statement.lean` | All 28 headline theorems stated purely in Mathlib4 and Lean 4 core types |
| `lean/EuclideanMaximal/` | 16 modular Lean 4 proof files (`Defs.lean`, `SpectorStockdaleBridge.lean`, `HeatWindowedTauberian.lean`, `HeatCollarQuarticAbsorption.lean`, `CurlFreeHessianAndSpatialSquare.lean`, `StoppingTimeMinimaxAndStarFocal.lean`, `DeterministicBlossomLocalization.lean`, `LaguerreFlagNerveAndStarCones.lean`, `LaguerreBallSurfaceDichotomy.lean`, `LaguerreMomentBarycenterNonGrazing.lean`, `LaguerreWindowedTreeLemma.lean`, `SpherePolarAndBellman.lean`, `EllipsoidComparisons.lean`, `HighDimStructuralObstructions.lean`, `IsotropicCodeAndPiercingObstruction.lean`, `ThueMorseAndParallelDiskObstructions.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit across all 28 headline theorems and 17 core library theorems |
| `euclidean-maximal-reductions-and-barriers-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_euclidean_maximal_suite.py` | Fast (`~1s`) stdlib-only symbolic-polynomial, rational, and numerical check script (including exhaustive $d = 4$, $4{,}095$-subset Laguerre exposure check) |
| `VERIFICATION.md` | Cold out-of-tree rebuild log, SHA-256 digest, statement-constant & axiom audit record, and hygiene verification |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip euclidean-maximal-reductions-and-barriers-lean.zip -d /tmp/verify-euclidean-maximal-reductions-and-barriers
(cd /tmp/verify-euclidean-maximal-reductions-and-barriers/euclidean-maximal-reductions-and-barriers-lean && lake build)
python3 -I checks/verify_euclidean_maximal_suite.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. J. M. Aldaz, *The weak type $(1,1)$ bounds for the maximal function associated to cubes grow to infinity with the dimension*, Ann. of Math. (2) **173** (2011), no. 2, 1013–1023, [doi:10.4007/annals.2011.173.2.10](https://doi.org/10.4007/annals.2011.173.2.10).
2. J. M. Aldaz, *The Stein–Strömberg covering theorem in metric spaces*, J. Math. Anal. Appl. **449** (2017), no. 2, 1741–1753, [doi:10.1016/j.jmaa.2016.11.070](https://doi.org/10.1016/j.jmaa.2016.11.070).
3. F. Aurenhammer, *Power diagrams: properties, algorithms and applications*, SIAM J. Comput. **16** (1987), no. 1, 78–96, [doi:10.1137/0216006](https://doi.org/10.1137/0216006).
4. J. Bourgain, *On high dimensional maximal functions associated to convex bodies*, Amer. J. Math. **108** (1986), no. 6, 1467–1476, [doi:10.2307/2374532](https://doi.org/10.2307/2374532).
5. J. Bourgain, *On the $L^p$-bounds for maximal functions associated to convex bodies in $\mathbb{R}^n$*, Israel J. Math. **54** (1986), no. 3, 257–265, [doi:10.1007/BF02764950](https://doi.org/10.1007/BF02764950).
6. J. Bourgain, *On the Hardy–Littlewood maximal function for the cube*, Israel J. Math. **203** (2014), 275–293, [doi:10.1007/s11856-014-1059-2](https://doi.org/10.1007/s11856-014-1059-2).
7. A. Carbery, *An almost-orthogonality principle with applications to maximal functions associated to convex bodies*, Bull. Amer. Math. Soc. (N.S.) **14** (1986), no. 2, 269–273, [doi:10.1090/S0273-0979-1986-15434-0](https://doi.org/10.1090/S0273-0979-1986-15434-0).
8. E. Carneiro and J. Weigt, *On the variation and asymptotics of maximal functions*, preprint (2026), [arXiv:2610.18544v1](https://arxiv.org/abs/2610.18544).
9. V. Ciccone, M. Hormozi, J. Madrid, J. Niksiński, and B. Wróbel, *On $L^p$ norms of maximal operators*, preprint (2026), [arXiv:2610.10247v1](https://arxiv.org/abs/2610.10247).
10. P. M. Knopf, *Weak-type multipliers*, Studia Math. **67** (1980), no. 1, 73–84, [doi:10.4064/sm-67-1-73-84](https://doi.org/10.4064/sm-67-1-73-84).
11. P. M. Knopf, *A variant of Hall's lemma and maximal functions on the unit $n$-sphere*, Ark. Mat. **24** (1986), no. 1, 103–118, [doi:10.1007/BF02384392](https://doi.org/10.1007/BF02384392).
12. P. M. Knopf, *Maximal functions on the unit $n$-sphere*, Pacific J. Math. **129** (1987), no. 1, 77–84, [doi:10.2140/pjm.1987.129.77](https://doi.org/10.2140/pjm.1987.129.77).
13. H.-Q. Li, *Remark on “Maximal functions on the unit $n$-sphere” by Peter M. Knopf (1987)*, Pacific J. Math. **263** (2013), no. 1, 253–256, [doi:10.2140/pjm.2013.263.253](https://doi.org/10.2140/pjm.2013.263.253).
14. Y. Lin, *Two partial balayage principles for weak-type estimates*, preprint (2026).
15. A. D. Melas, *The best constant for the centered Hardy–Littlewood maximal inequality*, Ann. of Math. (2) **157** (2003), no. 2, 647–688, [doi:10.4007/annals.2003.157.647](https://doi.org/10.4007/annals.2003.157.647).
16. M. T. Menárguez and F. Soria, *On the maximal operator associated to a convex body in $\mathbb{R}^n$*, Collect. Math. **43** (1992), no. 3, 243–251; see also *Weak type $(1,1)$ inequalities of maximal convolution operators*, Rend. Circ. Mat. Palermo (2) **41** (1992), no. 3, 342–352.
17. D. Müller, *A geometric bound for maximal functions associated to convex bodies*, Pacific J. Math. **142** (1990), no. 2, 297–312, [doi:10.2140/pjm.1990.142.297](https://doi.org/10.2140/pjm.1990.142.297).
18. A. Naor and T. Tao, *Random martingales and localization of maximal inequalities*, J. Funct. Anal. **259** (2010), no. 3, 731–779, [doi:10.1016/j.jfa.2009.12.009](https://doi.org/10.1016/j.jfa.2009.12.009).
19. F. Nazarov, S. Treil, and A. Volberg, *The Bellman functions and two-weight inequalities for Haar multipliers*, J. Amer. Math. Soc. **12** (1999), no. 4, 909–928, [doi:10.1090/S0894-0347-99-00310-0](https://doi.org/10.1090/S0894-0347-99-00310-0); see also *The $Tb$-theorem on non-homogeneous spaces*, Acta Math. **190** (2003), no. 2, 151–239, [doi:10.1007/BF02392690](https://doi.org/10.1007/BF02392690).
20. D. Spector and C. B. Stockdale, *The weak-type $(1,1)$ bound for the Hardy–Littlewood maximal function is $O(\sqrt{n}\log n)$*, preprint (2026), [arXiv:2609.05377v2](https://arxiv.org/abs/2609.05377).
21. E. M. Stein, *The development of square functions in the work of A. Zygmund*, Bull. Amer. Math. Soc. (N.S.) **7** (1982), no. 2, 359–376, [doi:10.1090/S0273-0979-1982-15040-6](https://doi.org/10.1090/S0273-0979-1982-15040-6); see also *Some results in harmonic analysis in $\mathbb{R}^n$, for $n \to \infty$*, Bull. Amer. Math. Soc. (N.S.) **9** (1983), no. 1, 71–73, [doi:10.1090/S0273-0979-1983-15157-1](https://doi.org/10.1090/S0273-0979-1983-15157-1).
22. E. M. Stein and J.-O. Strömberg, *Behavior of maximal functions in $\mathbb{R}^n$ for large $n$*, Ark. Mat. **21** (1983), no. 2, 259–269, [doi:10.1007/BF02384314](https://doi.org/10.1007/BF02384314).
