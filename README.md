# Mechanically Verified Lean 4 Formalizations and Mathematical White Papers

> **Toolchain & Mathlib4 Pin:** `leanprover/lean4:v4.36.0` · Mathlib4 commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
> **Kernel Verification Standard:** **17** standalone packages · **276** plain-Mathlib4 headline theorems (`lean/Statement.lean`) · **561** mechanically audited declarations (`lean/Audit.lean`) · **332** pages of self-contained mathematical white papers (`paper/<slug>.pdf`) · `0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports exclusively `[propext, Classical.choice, Quot.sound]`, and `#statement_constants` verifies that every theorem in every `Statement.lean` uses only declarations from Lean 4 core and Mathlib4 (`[Init, Mathlib, Batteries, Std, Lean]`).  
> **Methodology & Scope Disclosure:** These formalizations and white papers were developed with AI assistance and verified mechanically in the Lean 4 kernel. Whenever a theorem takes an external classical result or analytic reduction interface not yet formalized in Mathlib4 as an input, that hypothesis is stated explicitly as a plain-Mathlib4 `Prop` assumption in `lean/Statement.lean` and disclosed on Page 1 of both the package `README.md` and `paper/<slug>.pdf`. Following scholarly convention prior to external refereeing and bibliographic database review, results are described as *proved here* rather than claimed as priority results.

---

## 1. Overview

This repository contains 17 self-contained Lean 4 (`v4.36.0` / Mathlib4) formalizations and mathematical white papers across harmonic analysis and maximal operators, several complex variables and Szegő projections, nonlinear rational and piecewise-linear discrete dynamical systems, and geometric analysis and symplectic flows.

Each subdirectory `<slug>/` is a self-contained mathematical and formal-verification bundle pairing:
1. **A self-contained mathematical white paper (`paper/<slug>.pdf` and `paper/<slug>.tex`):** Readable end-to-end without Lean ("Lean verifies" never substitutes for a written mathematical proof), opening each major section with geometric or analytic intuition and concluding with a Theorem-to-Lean Concordance Appendix.
2. **A pure-Mathlib4 statement interface (`lean/Statement.lean`) and mechanical axiom audit (`lean/Audit.lean`):** Every headline theorem is stated directly in Mathlib4 types without project-specific wrappers and compiles out-of-tree from `<slug>-lean.zip`.
3. **An independent standard-library check script (`checks/*.py`):** Fast (`< 10s`, `python3 -I`) exact-rational, symbolic, or numerical verification recorded alongside build provenance in `VERIFICATION.md`.

---

## 2. Package Catalog

### Part I — Harmonic Analysis, Maximal Operators, and Potential Theory

1. **[`euclidean-maximal-reductions-and-barriers/`](./euclidean-maximal-reductions-and-barriers/README.md)** — *Euclidean Maximal Reductions, Restricted Weak-Type $(1,1)$ Regimes, and High-Dimensional Structural Barriers*  
   - **Metrics:** `28` headline theorems · `45` audited declarations · `33`-page [PDF](./euclidean-maximal-reductions-and-barriers/paper/euclidean-maximal-reductions-and-barriers.pdf)  
   - **Summary:** Optimal $\sqrt{\pi e / 2}\sqrt{n}$ ball-to-heat comparison constant (building on Stein 1982, Stein–Strömberg 1983, Knopf 1986/1987, Li 2013, Bourgain 1986/2014, Naor–Tao 2010, and Spector–Stockdale 2026), $t = 0$ stopping-time minimax and finite-LP Farkas duality, dimension-free star-shaped focal ($\le e/(e-1)$) and radial ($\le 4$, cf. Menárguez–Soria 1992) bounds, deterministic $[1, 2] \Rightarrow O(\log n)$ blossom localization, curl-free Hessian null-Lagrangian identity and Miranda–Nirenberg constant $9$, Aurenhammer Laguerre flag-nerve and $< 4\max(1, S/r_{\min})$ surface dichotomy, octave-separated laminar tree bound $1{,}785{,}600$, ambient sphere $< 5.35$ and polar factorization, product/Clifford-torus Bellman cascades, solid vs. oblate ellipsoid dichotomy, and quantitative $\Omega(\sqrt{n})$, $3^{n/2}$, and $(3\sqrt{3}/4)^n$ barriers (with open status of $c_n = O(1)$ and $h_n = O(1)$ and explicit reduction interfaces disclosed on Page 1).

2. **[`sphere-maximal-sqrt-n-log-n/`](./sphere-maximal-sqrt-n-log-n/README.md)** — *An $O(\sqrt{n}\log n)$ Weak-Type $(1,1)$ Bound and Companion Geometry for Maximal Operators on the Unit Sphere $S^{n-1}$*  
   - **Metrics:** `14` headline theorems · `27` audited declarations · `16`-page [PDF](./sphere-maximal-sqrt-n-log-n/paper/sphere-maximal-sqrt-n-log-n.pdf)  
   - **Summary:** Building on the spherical semigroup and tangent-plane transfer architecture of Knopf (1986, 1987; see also Li 2013) and the partial-balayage program of Spector–Stockdale (2026): unconditional two-sided spherical cap/heat comparison $\mathcal{M}_{S^{n-1}} f \le 2\sqrt{\pi e}\sqrt{n-1}\,\mathcal{H}^*_{S^{n-1}}\vert f\vert$ ($n \ge 3$) and $\mathcal{H}^*_{S^{n-1}} f \le \mathcal{M}_{S^{n-1}} f$ ($n \ge 2$), Stage-2 Abel–Schur, Euler-product Mellin, and global supersolution components, dimension-free zonal weak-$(1,1)$ bound $\le 4$, ambient-sphere $< 5.35$ and polar $L\log L(S^{n-1}) \to L^{1,\infty}(\mathbb{R}^n)$ factorization, constant-$1$ tangent-hyperplane Euclidean-to-sphere transfers (Knopf 1986), spherical $L^p$ norm dichotomy (cf. Madrid 2026; Ciccone–Hormozi–Madrid–Niksiński–Wróbel 2026), rank-one projective transfers on $\mathbb{R}\mathrm{P}^{n-1}, \mathbb{C}\mathrm{P}^m, \mathbb{H}\mathrm{P}^m$, and $N$-fold Erlang $\sqrt{e}$ bounds.

3. **[`heat-maximal-lower-bounds-and-extinction/`](./heat-maximal-lower-bounds-and-extinction/README.md)** — *Certified Lower Bounds Above One for the Euclidean Heat Maximal Operator and the Dimension-26 Exterior Extinction Threshold*  
   - **Metrics:** `14` headline theorems · `22` audited declarations · `16`-page [PDF](./heat-maximal-lower-bounds-and-extinction/paper/heat-maximal-lower-bounds-and-extinction.pdf)  
   - **Summary:** Unconditional strict lower bounds $h_3 \ge (2100/2089)^3 > 1$ and $h_2 \ge (12200/12109)^2 > 1$ for the centered Euclidean heat maximal weak-type $(1,1)$ constant (answering whether $h_n = 1$ at the $p \downarrow 1$ limit of Ciccone–Hormozi–Madrid–Niksiński–Wróbel 2026, in the program of Stein–Strömberg 1983, Knopf 1986/1987, Melas 2003, Aldaz 2011, and Spector–Stockdale 2026), dimension monotonicity $c_n \ge h_n \ge h_3 > 1$ for all $n \ge 3$, and exact exterior-Laplacian positivity threshold $C_\Delta(n) < 2 \iff 1 \le n \le 26$ (refining Lin 2026).

4. **[`radial-heat-bv-lemniscate-norm/`](./radial-heat-bv-lemniscate-norm/README.md)** — *High-Dimensional Radial Total Variation Asymptotics and the Exact Gauss–Lemniscate Norm of the Euclidean Heat Maximal Operator*  
   - **Metrics:** `12` headline theorems · `22` audited declarations · `16`-page [PDF](./radial-heat-bv-lemniscate-norm/paper/radial-heat-bv-lemniscate-norm.pdf)  
   - **Summary:** Resolving the high-dimensional radial total-variation problem for the Gaussian heat kernel left open by Carneiro–Weigt (2026; cf. Carneiro–Svaiter 2013, Amos 1974, Olver 1974, Stein–Strömberg 1983, Knopf 1986/1987): exact operator norm of the centered heat maximal operator on $\mathrm{BV}_{\mathrm{rad}}(\mathbb{R}^d)$ for $d \ge 5$, given by the Gauss–lemniscate asymptotic $\mathcal{V}_d(\mathcal{H}_*) = c_*\sqrt{d} + \frac{1}{2} + O(d^{-1/2})$ ($c_* = \Gamma(1/4)^2 / (4\pi\sqrt{2})$), eliminating the $\log d$ factor from radial ball-subordination bounds.

5. **[`discrete-lattice-maximal-bounds/`](./discrete-lattice-maximal-bounds/README.md)** — *Discrete Lattice Maximal Bounds: Tensor-Product Cross-Polytope Resolvents, Discrete Bessel Heat, and Combinatorial Shell Jumps*  
   - **Metrics:** `15` headline theorems · `27` audited declarations · `18`-page [PDF](./discrete-lattice-maximal-bounds/paper/discrete-lattice-maximal-bounds.pdf)  
   - **Summary:** Closing the sub-Gaussian $1 < p < 2$, $R < d^{3/2}$ discrete cross-polytope $\ell^p(\mathbb{Z}^d)$ gap posed by Kosz–Niksiński–Wróbel (2026; cf. Magyar–Stein–Wainger 2002, Ionescu 2004, Kosz–Mirek–Plewa–Wróbel 2023, Niksiński 2026, Hormozi–Niksiński–Wróbel 2026) via tensor-product 1D discrete Laplace resolvents and Delannoy saddle duality, paired with discrete $I_0$-Bessel heat identities, divisible-sandpile partial-balayage bounds (cf. Levine–Peres 2009, Spector–Stockdale 2026), $O(d\log d)$ full-radius vs. $O(\sqrt{d}\log d)$ dyadic discrete Euclidean ball bounds, and combinatorial shell-jump theorems.

6. **[`dimension-free-riesz-hessian-bounds/`](./dimension-free-riesz-hessian-bounds/README.md)** — *Dimension-Free Weak-Type $(1,1)$ Bounds for Bakry–Émery Riesz, Hessian, Constant-Drift, Dunkl, and Subordinated Semigroup Operators*  
   - **Metrics:** `15` headline theorems · `24` audited declarations · `19`-page [PDF](./dimension-free-riesz-hessian-bounds/paper/dimension-free-riesz-hessian-bounds.pdf)  
   - **Summary:** Building on Stein (1970, 1983), Bakry (1987), Meyer (1984), Pisier (1988), Knopf (1986, 1987), Junge–Xu (2007), and the partial-balayage program of Ouyang–Spector–Stockdale (2026), Lin (2026), Chen–Jiang–Li–Li (2026), Chen–Chewi–Lu–Zhang (2026), Gutiérrez–Manfredi (2026), and Mukherjee (2026): universal dimension-free weak-$(1,1)$ bounds $\le 2$ (real) and $\le 8/\pi$ (complex) for order-$1$ Bakry–Émery Riesz transforms and order-$2$ Euclidean/constant-drift directional Hessians, unconditional exact 1D constant-drift maximal norm $1/\log 2 > \sqrt{2}$ (cf. Guerra 2026), Dunkl–Schrödinger $M_k + 2$ bound, spherical-to-OU Mehler limits, and Lévy $\frac{1}{2}$-stable subordination constant $C_{1/2} \in (1.141831, 1.141832)$.

7. **[`hall-projection-counterexample/`](./hall-projection-counterexample/README.md)** — *Disproof of the Dimension-Free Hall Projection Conjecture for Harmonic Measure in High Dimensions*  
   - **Metrics:** `12` headline theorems · `54` audited declarations · `26`-page [PDF](./hall-projection-counterexample/paper/hall-projection-counterexample.pdf)  
   - **Summary:** Unconditional formalization (using the Lean 4 Brownian motion library of Degenne–Ledvinka–Marion–Pfaffelhuber 2025) disproving the dimension-free high-dimensional Hall projection conjecture for harmonic measure on the unit ball $B^d \subset \mathbb{R}^d$ posed by Knopf (1986, p. 104; cf. Hall 1937, Øksendal 1983, Marshall–Sundberg 1989, Sznitman 1998, Knopf 2001), establishing the quantitative filtration-Riccati envelope $\kappa(d) \le \frac{152\log\log d}{\log d} \to 0$ across every dimension $d \ge 2^{96}$.

### Part II — Several Complex Variables and Szegő Projections

8. **[`hartogs-triangle-szego-parity/`](./hartogs-triangle-szego-parity/README.md)** — *Endpoint Blow-Up Rates, Critical Zygmund–Orlicz Spaces, and Parity Alternation for Szegő Projections on Hartogs Triangles*  
   - **Metrics:** `14` headline theorems · `24` audited declarations · `16`-page [PDF](./hartogs-triangle-szego-parity/paper/hartogs-triangle-szego-parity.pdf)  
   - **Summary:** Completing the endpoint and higher-dimensional/fat-triangle theory following Choi–Koenig (2026), Edholm–McNeal (2016, 2017), Chakrabarti–Zeytuncu (2016), Lanzani–Stein (2017), Knopf (1989, 1991), and Gallagher–Gupta–Lanzani–Vivas (2021): sharp $\vert p_\pm - p\vert^{-1/3}$ endpoint operator-norm blowup and critical $L^{3/2}(\operatorname{log^+} L)^\beta$ threshold ($\beta > 1/2$) on $b\mathbb{H} \subset \mathbb{C}^2$, higher-dimensional iterated Hartogs range $(\frac{2n-1}{n}, \frac{2n-1}{n-1})$ and $\vert p - p_\pm\vert^{-(n-1)/(2n-1)}$ blowup on $b\mathbb{H}_n \subset \mathbb{C}^n$, and even/odd exponent parity alternation against Edholm–McNeal's bulk Bergman range on fat Hartogs triangles $b\mathbb{H}_{(k)}$.

9. **[`szego-fixed-pole-smooth-counterexample/`](./szego-fixed-pole-smooth-counterexample/README.md)** — *An Unbounded Fixed-Pole Szegő Kernel on a Smooth Bounded Domain in $\mathbb{C}^3$ and Positive Companion Bounds*  
   - **Metrics:** `13` headline theorems · `25` audited declarations · `16`-page [PDF](./szego-fixed-pole-smooth-counterexample/paper/szego-fixed-pole-smooth-counterexample.pdf)  
   - **Summary:** Explicit $C^\infty$-smooth bounded connected domain $D \subset \mathbb{C}^3$ and interior pole $W_0 \in D$ where $\vert S_D(Z, W_0)\vert \ge c\,h^{-1/4} \to +\infty$ as $Z$ approaches a boundary two-torus (answering MathOverflow Question 424812 negatively in $\mathbb{C}^3$, contrasting with finite-type and complete-Hartogs regularity of Boas 1985/1987, Boas–Straube 1989, Nagel–Rosay–Stein–Wainger 1989, McNeal–Stein 1997, and worm-domain analysis of Barrett–Ehsani–Peloso 2015), paired with unconditional ball-cavity, circular-domain (cf. Chen 1991), and topological-boundary bidisc (Knopf 1989, 1991) positive companion bounds.

10. **[`polydisc-sharp-szego-bounds/`](./polydisc-sharp-szego-bounds/README.md)** — *Sharp $L^p$ and Zygmund–Orlicz Bounds for the Szegő Projection on the Topological Boundary of the Polydisc*  
   - **Metrics:** `12` headline theorems · `35` audited declarations · `20`-page [PDF](./polydisc-sharp-szego-bounds/paper/polydisc-sharp-szego-bounds.pdf)  
   - **Summary:** Sharpening the topological-boundary polydisc Szegő bounds of Knopf (1989, 1991; cf. Stein 1970, Fefferman–Stein 1972, Phong–Stein 1977, Chang–Fefferman 1980, Diaz 1986, Wojciechowski 2000, Lanzani–Stein 2017): unconditional proof across every complex dimension $n \ge 1$ on $\partial\Delta^n = \bigcup_{j=1}^n T_j$ of the exact two-sided norm growth $\Vert S_n\Vert_{L^p \to L^p} \asymp_n \max((p - 1)^{-n}, p^n)$ ($1 < p < \infty$, closing the $(p-1)^{-(2n-1)}$ vs. $(p-1)^{-n}$ exponent gap) and sharp endpoint Zygmund–Orlicz boundedness $L(\operatorname{log^+} L)^n(\partial\Delta^n) \to L^1(\partial\Delta^n)$ via Yano (1951) extrapolation.

### Part III — Rational and Piecewise-Linear Discrete Dynamical Systems

11. **[`critical-period-two-cases-99-181/`](./critical-period-two-cases-99-181/README.md)** — *Global Period-Two Convergence, Geometric Contraction, and Strict Normal Hyperbolicity for Critical Third-Order Rational Difference Equations (Cases 99 and 181)*  
   - **Metrics:** `27` headline theorems · `42` audited declarations · `19`-page [PDF](./critical-period-two-cases-99-181/paper/critical-period-two-cases-99-181.pdf)  
   - **Summary:** Unconditional proofs of Conjectures 5.99.1(b), 5.99.3, and 5.181.2 of Camouzis–Ladas (2008; building on Amleh–Ladas 2001, Kulenović–Ladas 2002, Camouzis–DeVault–Papaschinopoulos 2005, Kalikow–Knopf–Huang–Nyerges 2007, and Huang–Knopf 2012) without any a priori boundedness assumption, establishing global convergence to positive period-two limits, explicit geometric contraction rates, and strict normal hyperbolicity addressing Open Problems 4.3.1–4.3.3.

12. **[`case-99-subcritical-equilibrium/`](./case-99-subcritical-equilibrium/README.md)** — *Subcritical Equilibrium Dynamics, Algebraic Global Stability, and Multi-Step Thompson Contraction for Rational Difference Equation #99*  
   - **Metrics:** `14` headline theorems · `30` audited declarations · `17`-page [PDF](./case-99-subcritical-equilibrium/paper/case-99-subcritical-equilibrium.pdf)  
   - **Summary:** Building on subcritical persistence and boundedness of Huang–Knopf (2012; cf. Kulenović–Ladas 2002, Camouzis–DeVault–Papaschinopoulos 2005, Camouzis–Ladas 2008, Huang–Knopf 2011, and Lemmens–Nussbaum 2012): unconditional resolution of Camouzis–Ladas Conjectures 5.99.1(a) and 5.99.2 on explicit parameter regions via an exact rational lower barrier $m_{\mathrm{exact}}(g, b) > g$ and weighted multi-step Thompson log-box contraction.

13. **[`case-176-global-attractor/`](./case-176-global-attractor/README.md)** — *Global Asymptotic Stability on and off the $C = 2$ Segment of Rational Difference Equation #176 via Eventual Log-Box Contraction*  
   - **Metrics:** `13` headline theorems · `28` audited declarations · `20`-page [PDF](./case-176-global-attractor/paper/case-176-global-attractor.pdf)  
   - **Summary:** Building on uniform eventual boundedness and local stability of Knopf–Huang (2007; cf. Kulenović–Ladas 2002, Camouzis–Ladas 2008, Handelman 1988, Huang–Knopf 2011, and Lemmens–Nussbaum 2012): unconditional proof of global asymptotic stability on the critical segment $C = 2, 0 < \beta \le 2$ of Equation `#176` (Camouzis–Ladas Conjecture 5.176.1) via a fifteen-stage ascent and Handelman-certified two-step contraction, extended constructively to three-dimensional parameter benchmarks via six-step log-Jacobian contraction.

14. **[`nonconvergent-bounded-orbits-94-176/`](./nonconvergent-bounded-orbits-94-176/README.md)** — *Nonconvergent Bounded Orbits in the Third-Order Rational Difference Equations `#94` and `#176`*  
   - **Metrics:** `15` headline theorems · `22` audited declarations · `19`-page [PDF](./nonconvergent-bounded-orbits-94-176/paper/nonconvergent-bounded-orbits-94-176.pdf)  
   - **Summary:** Building on Knopf–Huang (2007, 2008), Amleh–Camouzis–Ladas (2006), and Camouzis–Ladas (2008): unconditional Mathlib4 verification of eventual permanence, unit-circle spectrum, irrational non-resonance, strict transversality, and negative Kuznetsov (2004) first-Lyapunov coefficients (`-63/200` and `-111/640`), paired with an explicit Marsden–McCracken (1976) / Herman (1979) discrete Neimark–Sacker `Prop` interface for Camouzis–Ladas Conjectures 5.94.2 and 5.176.2.

15. **[`case-67-global-stability/`](./case-67-global-stability/README.md)** — *Global Asymptotic Stability, Exact Jury Domain, and Cone and SAGE Certificates for Rational Difference Equations #67 and #66*  
   - **Metrics:** `12` headline theorems · `31` audited declarations · `21`-page [PDF](./case-67-global-stability/paper/case-67-global-stability.pdf)  
   - **Summary:** Building on Kulenović–Ladas (2002), Camouzis–Ladas (2008), Singer (1978), Merino (2011), Huang–Knopf (2011), Lemmens–Nussbaum (2012), and Chandrasekaran–Shah (2016): unconditional global asymptotic stability for Equation `#67` (Camouzis–Ladas Conjecture 5.67.1) across $A \ge 1$, exact complex-root Jury stability domain (refuting Theorem 6 of Jin–Li–Sun 2025), sum-of-squares negative-Schwarzian and three-piece quadratic GAS domains in $0 < A < 1$ following Huang–Knopf (2011), eight-step Thompson contraction at $(A, p) = (3/5, 3/5)$, and relative-entropy SAGE certificates on Companion `#66`.

16. **[`case-70-and-powerlaw-cycles/`](./case-70-and-powerlaw-cycles/README.md)** — *Critical Period-Six Convergence, Supercritical Compound-Matrix Thresholds, Tropical Somos-4, and Complete Power-Law Two-Cycle Bifurcation*  
   - **Metrics:** `25` headline theorems · `41` audited declarations · `18`-page [PDF](./case-70-and-powerlaw-cycles/paper/case-70-and-powerlaw-cycles.pdf)  
   - **Summary:** Building on Amleh–Ladas (2001), Camouzis–Ladas (2008), Li–Muldowney (1996), Lemmens–Nussbaum (2012), Fordy–Hone (2014), Huang–Knopf (2018, 2020, 2026), Spahn–Zeilberger (2024), and Zeraoulia (2026): unconditional proof of critical period-six convergence and Conjecture 5.70.1 for Equation `#70`, supercritical second-compound contraction threshold $\alpha C^2 > 1$ and pure-Thompson basin (Conjecture 4.7.1(a)), unipotent period-eight tropical Somos-4 quadratic divergence, and complete five-regime prime two-cycle bifurcation for $x_{n+2} = x_n^2 + b x_{n+1}^6$.

### Part IV — Geometric Analysis and Symplectic Flows

17. **[`lagrangian-self-shrinkers-higher-genus/`](./lagrangian-self-shrinkers-higher-genus/README.md)** — *Higher-Genus Lagrangian Self-Shrinkers for the Hamiltonian Volume Flow: Obstructions, Branched Covers, Neck-Pinching Barriers, and Hyperkähler Lawlor Gluing*  
   - **Metrics:** `21` headline theorems · `62` audited declarations · `22`-page [PDF](./lagrangian-self-shrinkers-higher-genus/paper/lagrangian-self-shrinkers-higher-genus.pdf)  
   - **Summary:** Resolving Conjecture 1 of Chen–Warren (2026, `arXiv:2611.33504`; building on Harvey–Lawson 1982, Lawlor 1989, Oh 1990/1993, Castro–Urbano 1993/1998, Schoen–Wolfson 2001, Butscher 2003, Joyce 2004, Haskins–Kapouleas 2007, Castro–Lerma 2010/2014, Joyce–Lee–Schoen 2011, Butscher–Corvino 2012, Edwards et al. 2015, Pigati–Rivière 2024, Chen–Warren 2024, Chen 2025, Chen–Coulibaly 2025, and the Lean 4 libraries `micah541/HSLflow-Whitney` and `micah541/parabolic-short-time-lean`): stereographic Whitney shrinker PDE $\Delta_g\theta_n + 2n(n+2)\varphi_W = 0$, Korányi unit-sphere identity $\Vert W_n\Vert^4 + 4\varphi_W^2 = 1$, equal-collapse-time product balance $c_i / a_i^4 = c$, $-4c$ unstable eigenmodes, pointwise half-dimensional shrinker criterion, and homothetic collapse ODE $\rho' = -c/\rho^3$; Castro–Lerma twisted-torus ODE ($c_N = 4/(N(N+1))$), transverse $c = 2$ Heisenberg crossings, $g \ge 2$ covering/$S^1$-symmetry no-go theorems, and Gauss–Bonnet curvature gap $\int_{M_g}\vert B\vert^2 = \int_{M_g}\vert H\vert^2 + 8\pi(g - 1)$; explicit hyperelliptic branched conformal self-shrinkers in every genus $g \ge 0$ with sharp Riemann–Hurwitz bound $2d + 2g - 2 \ge 2g$; dual-chirality special-Lagrangian catenoids $N_\varepsilon^{(\sigma)}$ ($\sigma = \pm 1$) and two origin neck-pinching barriers; and reduction of every genus $g \ge 2$ via connected $(g - 1)$-sheeted unbranched covers $\pi_{g-1} : M_g \to \Sigma_2$ ($\chi(M_g) = (g - 1)(-2) = 2 - 2g$) to a single genus-$2$ shrinker $F_2 : \Sigma_2 \looparrowright \mathbb{C}^2$ constructed by gluing $L_A = U(W_1 \times W_1)$ and $L_B = \mathcal{C}_{\mathrm{swap}}(L_A)$ along one closed-form hyperkähler special-Lagrangian Lawlor neck $N_{\varepsilon, 24/7}$ at $p_0 \in \operatorname{Fix}(\mathcal{C}_{\mathrm{swap}})$ with $(7 \pm 24i)/25$ Kähler angle diagonalization, $\mathcal{C}_{\mathrm{swap}}$-Lawlor neck involution $(r, \tau) \mapsto (7/(25r), \pi - \tau)$, nondegenerate $4 \times 4$ $\mathfrak{u}(2)$ neck-jet Jacobian $\det M_4(m) = \frac{432}{625}(1 - 5m) > 0$, arclength 2D Gårding divergence identity, full-spectrum non-antipodal indicial bound $\vert P_k(3/2)\vert \ge 9/16$, Banach-space Neumann-series spliced parametrix isomorphism, Parametric Banach Implicit Function Theorem contraction, and Weinstein cotangent-graph realization (20 unconditional Mathlib4 theorems + concrete smooth oriented closed 2-manifold synthesis across all $g \ge 0$ with unconditional $g = 0$ on $S^2$, unconditional $g = 1$ on $T^2$, unconditional $(g - 1)$-sheeted smooth unbranched covering pullbacks $M_g \to M_2$ for all $g \ge 2$, and explicit $g = 2$ weighted-Schauder realization hypothesis on $M_2 \subset \mathbb{R}^3$).

---

## 3. Foundational Literature & Cited Sources

Every white paper (`paper/<slug>.pdf` and `paper/<slug>.tex`) and every package `README.md` (`<slug>/README.md`) includes a full **References** bibliography (`250` bibliography entries across the 17 packages, with journal volume/page data and clickable DOI / arXiv identifiers) crediting the foundational works on which each analysis builds:

- **Part I — Harmonic Analysis, Maximal Operators, and Potential Theory:** T. Hall (1937); E. M. Stein (1970, 1982, 1983); E. M. Stein and J.-O. Strömberg (1983); B. Øksendal (1983); P.-A. Meyer (1984); T. J. Lyons, K. B. MacGibbon, and J. C. Taylor (1984); J. Bourgain (1986, 2014); A. Carbery (1986); P. M. Knopf (1980, 1986, 1987, 2001); D. Bakry (1987); F. Aurenhammer (1987); G. Pisier (1988); D. E. Marshall and C. Sundberg (1989, 1996); D. Müller (1990); M. T. Menárguez and F. Soria (1992); I. Benjamini, R. Pemantle, and Y. Peres (1995); A.-S. Sznitman (1998); Á. Magyar, E. M. Stein, and S. Wainger (2002); A. D. Melas (2003); F. Nazarov, S. Treil, and A. Volberg (1999, 2003); A. D. Ionescu (2004); M. Junge and Q. Xu (2007); L. Levine and Y. Peres (2009); A. Naor and T. Tao (2010); J. M. Aldaz (2011, 2017); E. Carneiro and B. F. Svaiter (2013); H.-Q. Li (2013); D. Bakry, I. Gentil, and M. Ledoux (2014); B. Gustafsson and J. Roos (2018); D. Kosz, M. Mirek, P. Plewa, and B. Wróbel (2023); R. Degenne, D. Ledvinka, E. Marion, and P. Pfaffelhuber (2025); D. Spector and C. B. Stockdale (2026); E. Carneiro and J. Weigt (2026); D. Kosz, J. Niksiński, and B. Wróbel (2026); J. Niksiński (2026); M. Hormozi, J. Niksiński, and B. Wróbel (2026); V. Ciccone, M. Hormozi, J. Madrid, J. Niksiński, and B. Wróbel (2026); V. Ciccone and B. Wróbel (2026); J. Madrid (2026); Y. Ouyang, D. Spector, and C. B. Stockdale (2026); Y. Lin (2026); A. Guerra (2026); R. Chen, R. Jiang, B. Li, and H.-Q. Li (2026); F. Chen, S. Chewi, J. Lu, and M. S. Zhang (2026); C. E. Gutiérrez and J. Manfredi (2026); and S. Mukherjee (2026).
- **Part II — Several Complex Variables and Szegő Projections:** A. Zygmund (1949, 1959); S. Yano (1951); W. Rudin (1969); E. M. Stein (1970, 1972, 1993); C. Fefferman and E. M. Stein (1972); F. Forelli and W. Rudin (1974); D. H. Phong and E. M. Stein (1977); R. F. Gundy and E. M. Stein (1979); S.-Y. A. Chang and R. Fefferman (1980); H. P. Boas (1985, 1987); R. Diaz (1986); P. M. Knopf (1989, 1991); H. P. Boas and E. J. Straube (1989, 1991); A. Nagel, J.-P. Rosay, E. M. Stein, and S. Wainger (1989); S.-C. Chen (1991); J. D. McNeal and E. M. Stein (1997); M. Wojciechowski (2000); E. J. Straube (2010); D. E. Barrett, D. Ehsani, and M. M. Peloso (2015); D. Chakrabarti and Y. E. Zeytuncu (2016); L. D. Edholm and J. D. McNeal (2016, 2017); L. Lanzani and E. M. Stein (2014, 2017); A. Monguzzi and M. M. Peloso (2017); L. Chen (2017); Z. Huo and B. D. Wick (2020); A.-K. Gallagher, P. Gupta, L. Lanzani, and L. Vivas (2021); A. Monguzzi (2021); A. B. Christopherson and K. D. Koenig (2023, 2024); and D.-J. Choi and K. D. Koenig (2026).
- **Part III — Rational and Piecewise-Linear Discrete Dynamical Systems:** J. E. Marsden and M. McCracken (1976); D. Singer (1978); M. R. Herman (1979); D. Handelman (1988); M. Y. Li and J. S. Muldowney (1996); A. M. Amleh and G. Ladas (2001); M. R. S. Kulenović and G. Ladas (2002); W. T. Patula and H. D. Voulov (2003); E. Camouzis, C. H. Gibbons, and G. Ladas (2003); Yu. A. Kuznetsov (2004); E. Camouzis, R. DeVault, and G. Papaschinopoulos (2005); E. Camouzis (2006); A. M. Amleh, E. Camouzis, and G. Ladas (2006); S. Kalikow, P. M. Knopf, Y. S. Huang, and G. Nyerges (2007); P. M. Knopf and Y. S. Huang (2007, 2008); E. Camouzis and G. Ladas (2008); H. A. El-Morshedy and V. Jiménez López (2008); O. Merino (2011); Y. S. Huang and P. M. Knopf (2011, 2012, 2018, 2020, 2026); B. Lemmens and R. Nussbaum (2012); Z. He and J. Qiu (2013); A. P. Fordy and A. N. W. Hone (2014); V. Chandrasekaran and P. Shah (2016); G. Spahn and D. Zeilberger (2024); B. Jin, Y. Li, and T. Sun (2025); and R. Zeraoulia (2026).
- **Part IV — Geometric Analysis and Symplectic Flows:** J. E. D'Atri (1979); R. Harvey and H. B. Lawson, Jr. (1982); M. Gromov (1985); U. Abresch and J. Langer (1986); G. Lawlor (1989); Y.-G. Oh (1990, 1993); I. Castro and F. Urbano (1993, 1998); K. Smoczyk (2000); R. Schoen and J. Wolfson (2001); A. Butscher (2003); D. Joyce (2004); M. Haskins and N. Kapouleas (2007); I. Castro and A. M. Lerma (2010, 2014); D. Joyce, Y.-I. Lee, and R. Schoen (2011); A. Butscher and J. Corvino (2012); T. Ekholm, Y. Eliashberg, E. Murphy, and I. Smith (2013); M. Edwards, A. Gerhardt-Bourke, J. McCoy, G. Wheeler, and V.-M. Wheeler (2015); A. Pigati and T. Rivière (2024); J. Chen (2025); J. Chen and P. Coulibaly (2025); J. Chen and M. Warren (2024, 2026); and M. Warren (2026).

---

## 4. Archive Checksums & Metrics

Every `<slug>-lean.zip` archive contains pure Lean 4 source and manifest files only (`0` `.lake/`, `*.olean`, or `*.ilean` artifacts) pinned to `leanprover/lean4:v4.36.0` and Mathlib4 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

| Package (`<slug>`) | `Statement.lean` Theorems | `Audit.lean` Decls | Cold Jobs | Paper Pages | `<slug>-lean.zip` SHA-256 |
|---|---:|---:|---:|---:|---|
| [`case-176-global-attractor`](./case-176-global-attractor/VERIFICATION.md) | 13 | 28 | 4593 | 20 | `fdc4eedc1e8308b333e2d8251e4210ad7e4ff555629629406d736789a6217681` |
| [`case-67-global-stability`](./case-67-global-stability/VERIFICATION.md) | 12 | 31 | 6639 | 21 | `af9b70e94ab0d1c5af990836835b116b2a4cf024ced66389190048af9f8e7d75` |
| [`case-70-and-powerlaw-cycles`](./case-70-and-powerlaw-cycles/VERIFICATION.md) | 25 | 41 | 6631 | 18 | `09955b6d360629f29a7d8d491ae30361f1d80a7a11e3ff57a19026639390518f` |
| [`case-99-subcritical-equilibrium`](./case-99-subcritical-equilibrium/VERIFICATION.md) | 14 | 30 | 6625 | 17 | `a3e688b47fb78a52d2c445815303019ab6034139161faaa2d38f5c41d52ea24d` |
| [`critical-period-two-cases-99-181`](./critical-period-two-cases-99-181/VERIFICATION.md) | 27 | 42 | 6629 | 19 | `f00a47040655c1c4853ba27d76380ba229cc27c6b03a773effeab40afa39ac93` |
| [`dimension-free-riesz-hessian-bounds`](./dimension-free-riesz-hessian-bounds/VERIFICATION.md) | 15 | 24 | 5863 | 19 | `768c365f6b7315b4e71611b9a62d27d6cd66def1adbfed50d1f88d9262aed73d` |
| [`discrete-lattice-maximal-bounds`](./discrete-lattice-maximal-bounds/VERIFICATION.md) | 15 | 27 | 5827 | 18 | `e36fd0fd1d6632e383124d7e7c5ad7f490025a4d4ba32f8ebaa79d49d4983832` |
| [`euclidean-maximal-reductions-and-barriers`](./euclidean-maximal-reductions-and-barriers/VERIFICATION.md) | 28 | 45 | 5973 | 33 | `7bb27ec5bc5f183ecbd2fc81f70d0dfefedaa3ceb2e0c90b86acfadc5ac10566` |
| [`hall-projection-counterexample`](./hall-projection-counterexample/VERIFICATION.md) | 12 | 54 | 8251 | 26 | `5bad26102b814b0affd98f4ffb5d1a31ed766e0aa74df4f333098672d9577b56` |
| [`hartogs-triangle-szego-parity`](./hartogs-triangle-szego-parity/VERIFICATION.md) | 14 | 24 | 5825 | 16 | `bc0211d7a66fc5b3219e7f6aa1ce935d1a2b8af43d82ba025184c75ab5911dae` |
| [`heat-maximal-lower-bounds-and-extinction`](./heat-maximal-lower-bounds-and-extinction/VERIFICATION.md) | 14 | 22 | 5943 | 16 | `28b0eac5246a3a5c248d751c605984ff8c124ab8601c5e6a943c5a68732f3548` |
| [`lagrangian-self-shrinkers-higher-genus`](./lagrangian-self-shrinkers-higher-genus/VERIFICATION.md) | 21 | 62 | 5365 | 22 | `621df681140c467406a324b6cc3dfbc0a5f8e10750c9741a74bc51559bea946b` |
| [`nonconvergent-bounded-orbits-94-176`](./nonconvergent-bounded-orbits-94-176/VERIFICATION.md) | 15 | 22 | 6609 | 19 | `47732ee2e695c0f57a70618b6311b00a67c6601db79aef777d93d940537ba2b3` |
| [`polydisc-sharp-szego-bounds`](./polydisc-sharp-szego-bounds/VERIFICATION.md) | 12 | 35 | 7973 | 20 | `611ef7129af2f527a305c6e14e55c923102578bf03b37c5383d963db298750d5` |
| [`radial-heat-bv-lemniscate-norm`](./radial-heat-bv-lemniscate-norm/VERIFICATION.md) | 12 | 22 | 5897 | 16 | `f5c9fd9af8ae5cf874dc43e3576f93d0fd5df0f52d248384a630643ba0d26284` |
| [`sphere-maximal-sqrt-n-log-n`](./sphere-maximal-sqrt-n-log-n/VERIFICATION.md) | 14 | 27 | 7743 | 16 | `5bd2da36f00f53da562bfd204f2faee0bf959496b140a3118151c5ba79afadc4` |
| [`szego-fixed-pole-smooth-counterexample`](./szego-fixed-pole-smooth-counterexample/VERIFICATION.md) | 13 | 25 | 5941 | 16 | `2f38075a73dcbfb91b76470dcb4357020e55430effd29d4c0e24a18f418588e1` |
| **Total (17 Packages)** | **276** | **561** | — | **332** | — |

---

## 5. Three-Command Cold Verification (Any Package `<slug>`)

With `elan` / Lean 4 (`leanprover/lean4:v4.36.0`) and Python 3 installed, run from `<slug>/`:

```bash
unzip <slug>-lean.zip -d /tmp/verify-<slug>
(cd /tmp/verify-<slug>/<slug>-lean && lake build)
python3 -I checks/verify_*.py
```

`lake build` compiles every module in `<slug>-lean` from source along with `Statement.lean` and `Audit.lean`, printing `#statement_constants` purity checks (`[Init, Mathlib]` only) and `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) to standard output. *(Never run `lake update`.)*

To run all 17 standalone Python check scripts from the repository root:

```bash
for f in */checks/verify_*.py; do python3 -I "$f"; done
```

---

## 6. License

Dual-licensed under the [Apache License, Version 2.0](./LICENSE-Apache-2.0.txt) and the [MIT License](./LICENSE-MIT) (`Apache-2.0 OR MIT`), at your option.
