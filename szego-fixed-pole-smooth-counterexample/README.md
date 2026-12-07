# An Unbounded Fixed-Pole Szegő Kernel on a Smooth Bounded Domain in $\mathbb{C}^3$ and Positive Companion Bounds

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Kernel Verification:** `0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`), and `#statement_constants` confirms every theorem in `lean/Statement.lean` uses exclusively Mathlib4 and Lean 4 core declarations.  
> **Scope & Transparency on Hypotheses:** **10 of the 13** headline theorems in `lean/Statement.lean`—together with the sharp ball Szegő bounds in Theorem 1.5(a) and polynomial-geometric summability in Theorem 1.5(b)—are proved **100% unconditionally** in Mathlib4: the explicit $C^\infty$ convex even smoothing $\chi_\eta$ (`Theorem 1.1(a)`), all $\mathbb{C}^3$ two-torus domain geometry ($d^2 = \frac{83}{25} < 4$, fiber bounds $u_1, u_2 \in (\frac{3}{2}, 5)$, $\nabla m \ne 0$ and $dM \ne 0$ boundary smoothness, axial star-shapedness $H \ge \frac{17}{100}$ and path-connectedness of $D \subset \mathbb{C}^3$, `Theorem 1.1(b)`), exact planar projection $\pi_z(D) = G = U_1 \cup U_2$, compact localization $K \Subset G$, witness disk separation, and area/total-variation margins $\le 16\pi\sqrt{22}$, $\frac{1000\sqrt{22}}{51} < 200$, $< 1000$ (`Theorem 1.1(c)`), Hilbert orthogonal projection and $[0, 2\pi]^2$ torus-maximum comparison (`Theorem 1.2(a)`), the holomorphic disk $L^2$ mean-value inequality and Maximum-Modulus compact evaluation bound $\sup_K |g| \le 200\|g\|_{L^2(\nu)}$ (`Theorem 1.2(b)`), the reproducing-kernel perturbation identity (`Theorem 1.2(c)`), the Möbius lens-to-strip cusp map and strip Laplace simple pole $M(-\frac{3}{4}i) = 0$, $M'(-\frac{3}{4}i) = -\frac{8\sqrt{2}i\pi}{9} \ne 0$, $c = \frac{9}{8\sqrt{2}\pi} > 0$ (`Theorems 1.3(a)–(b)`), certified non-cancellation $|A(w)| \ge \frac{4\cdot 10^{14}}{r} > 0$ at $r = 10^{-20}$ (`Theorem 1.4(a)`), and the topological-boundary bidisc fixed-pole bound (`Theorem 1.5(c)`). By contrast, three synthesis theorems take explicit pure-Mathlib analytic interface hypotheses: `Theorem 1.4(b)` (`fixed_pole_szego_blowup_in_dim_three`) assumes the $(K_\nu, \nu, \lambda_\pm)$ pushforward/reproducing conditions, conformal pullback, the strip contour-shift remainder $|K_W(x, t) - c\,e^{(3/4)(x - \bar{t})}| \le C_{\mathrm{rem}} e^{7x/8}$, $(K, \lambda_\pm)$ integrability and perturbation at $z = z_h$, and $[0, 2\pi]^2$ torus continuity together with the 3D surface-measure torus-average trace relation; `Theorem 1.5(a)` (`ball_cavity_szego_uniform_bound`) assumes boundary integrability and the Hartogs trace-extension reproducing/self-reproducing identities on $B$ and $B \setminus K$ ($\|z\| < 1$); and `Theorem 1.5(b)` (`circular_domain_mode_summability_and_bound`) assumes homogeneous mode scaling, the $L^\infty$-to-$H^2$ polynomial bound, mode continuity on $\overline{D}$, and interior series convergence on $D$. Complete, self-contained written proofs of every analytic step are provided in `paper/szego-fixed-pole-smooth-counterexample.pdf`. **Whether every smooth bounded domain in $\mathbb{C}^2$ has bounded fixed-pole Szegő columns remains open.**  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (comprehensive MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. Problem Statement, Context, and Main Results

Let $\Omega \subset \mathbb{C}^n$ ($n \ge 1$) be a bounded connected open domain with $C^\infty$-smooth boundary $\partial\Omega$, endowed with ordinary $(2n - 1)$-dimensional Euclidean surface measure $\sigma = \mathcal{H}^{2n-1}\llcorner\partial\Omega$ and Hardy space $H^2(\partial\Omega, \sigma) = \overline{\{f|_{\partial\Omega} : f \in \mathcal{O}(\Omega) \cap C(\overline{\Omega})\}}^{L^2(\sigma)}$. MathOverflow Question 424812 (`https://mathoverflow.net/questions/424812`, posed June 16, 2022) asks whether every fixed interior pole $w \in \Omega$ yields a bounded Szegő column:

$$
\sup_{z \in \Omega} |S_\Omega(z, w)| \le C(\Omega, w) < \infty \qquad (\text{?}).
$$

Classically, global regularity $S : C^\infty(\partial\Omega) \to C^\infty(\partial\Omega)$ (Condition R) is equivalent to derivative bounds on $S_\Omega(\cdot, w)$ uniformly in the first variable for $w$ in compact interior subsets (H. P. Boas, *Indiana Univ. Math. J.* **34** (1985), no. 1, 217–223, `doi:10.1512/iumj.1985.34.34013`), and holds under Catlin's property (P) (H. P. Boas, *Trans. Amer. Math. Soc.* **300** (1987), no. 1, 109–132), on smooth bounded convex domains of finite type (J. D. McNeal and E. M. Stein, *Math. Z.* **224** (1997), no. 4, 519–553, `doi:10.1007/PL00004593`), and on all smooth bounded complete Hartogs domains in $\mathbb{C}^2$ (H. P. Boas and E. J. Straube, *Math. Z.* **201** (1989), no. 3, 441–454, `doi:10.1007/BF01214907`; see also H. P. Boas and E. J. Straube, *Math. Z.* **206** (1991), no. 1, 81–88, `doi:10.1007/BF02571327`, for global $\bar{\partial}$-Neumann and Bergman regularity on smooth bounded domains admitting a defining function plurisubharmonic on the boundary). Even on the non-smooth piecewise-smooth bidisc $\mathbb{D}^2 \subset \mathbb{C}^2$ with Euclidean 3-area on $\partial(\mathbb{D}^2)$ (and polydisc boundaries $\partial\mathbb{D}^n$; cf. P. M. Knopf, *Indiana Univ. Math. J.* **38** (1989), no. 1, 59–74, Lemma 3.2(a), p. 61; *Illinois J. Math.* **35** (1991), no. 2, 331–338), every fixed interior pole is uniformly bounded up to $\overline{\mathbb{D}^2}$. Conversely, on Diederich–Fornæss worm domains, boundary winding produces explicit Fourier–Laplace strip poles that limit Sobolev regularity (D. E. Barrett, D. Ehsani, and M. M. Peloso, *Doc. Math.* **20** (2015), 1207–1225, `doi:10.4171/DM/517`).

What is proved here resolves MathOverflow Question 424812 **negatively in $\mathbb{C}^3$** (and hence in $\mathbb{C}^n$ for all $n \ge 3$) while establishing broad positive companion regimes across smooth pseudoconvex, nonpseudoconvex, circular, and piecewise-smooth domains:

1. **Smooth bounded connected counterexample in $\mathbb{C}^3$ (`DomainGeometry.lean`, `HardyKernelPerturbation.lean`, `MobiusStripBlowup.lean`):**  
   There exist an explicit bounded path-connected domain $D \subset \mathbb{C}^3$ with $C^\infty$-smooth boundary and an explicit interior pole $W_0 = (z_{10^{-20}}, 3, \frac{17}{5}) \in D$ ($z_r = \frac{i}{2}\frac{1-r}{1+r}$, $r = 10^{-20}$) such that
   

$$
\sup_{Z \in D} |S_D(Z, W_0)| = +\infty,
$$

   with the $\mathbb{T}^2$-invariant component blowing up at the algebraic rate $h^{-1/4}$ as $Z$ approaches the lifted boundary lens corner $(i/2, 3e^{i\theta_1}, \frac{17}{5}e^{i\theta_2}) \in \partial D$.

2. **Harmonic Poisson reduction & infinite-type non-Reinhardt Hartogs domains (`paper` §6.1):**  
   Via $k_w = S p_w$ ($p_w \in C^\infty(\partial\Omega)$ the Euclidean Poisson kernel density at $w$), boundedness of $S : H^s(\partial\Omega) \to H^s(\partial\Omega)$ at a single $s > \frac{2n - 1}{2}$ implies $\sup_{z \in \Omega}|S_\Omega(z, w)| < \infty$, covering all smooth bounded complete Hartogs domains in $\mathbb{C}^2$ (including the explicit infinite-type non-Reinhardt convex domain $x^2 + 2y^2 + \Phi(|v|^2) < 1$ with $\Phi(t) = \int_0^t e^{-1/s}\,ds$).

3. **Smooth interior cavity removal in $\mathbb{C}^n$, $n \ge 2$ (`PositiveCompanions.lean`):**  
   Removing any smooth compact interior cavity $K \Subset B \subset \mathbb{C}^n$ ($n \ge 2$, $\partial K \subset \overline{B}_R$, $R < 1$, yielding nonpseudoconvex boundaries) preserves uniform fixed-pole boundedness via Hartogs extension $H^2(\partial(B \setminus K)) = H^2(\partial B)$ and the exact perturbation formula $S_{B\setminus K}(z, w) = S_B(z, w) - \int_{\partial K} S_B(z, \eta)S_{B\setminus K}(\eta, w)\,d\sigma_K(\eta)$, with explicit bound
   

$$
|S_{B \setminus K}(z, w)| \le \frac{1}{A(1 - \|w\|)^n} + \frac{\sqrt{A_K}}{A(1 - R)^n\sqrt{A(1 - \|w\|^2)^n}}.
$$

4. **Circular outer domains & piecewise-smooth bidisc contrast (`PositiveCompanions.lean`):**  
   Using S.-C. Chen's circle invariance of boundary surface measure and the Szegő kernel on smooth bounded circular domains (*Pacific J. Math.* **148** (1991), no. 2, 225–235, Lemmas 2.2–2.3, pp. 227–228, inducing the unitary homogeneous-mode decomposition), homogeneous polynomial scaling $K_j(z, w) = t^{-j} K_j(z, tw)$ ($t > 1$), and the boundary-to-interior Markov–Bernstein inequality $\|P\|_{L^\infty(D)} \le C_D(1 + j)^n\|P\|_{H^2(\partial D)}$, every fixed-pole column $S_D(\cdot, w)$ on a smooth bounded circular domain $D \subset \mathbb{C}^n$ ($0 \in D$, no pseudoconvexity required) extends continuously to $\overline{D}$ (and remains bounded after removing symmetry-breaking smooth cavities when $n \ge 2$). Likewise, the topological-boundary bidisc integral formula yields $|S_{\mathbb{D}^2}(z, w)| \le [4\pi^2(1 - |w_1|)^2(1 - |w_2|)^2]^{-1}$ across $\overline{\mathbb{D}^2}$.

---

## 2. Geometric Intuition Behind the $\mathbb{C}^3$ Counterexample

1. **Smoothing a planar lens corner inside disjoint torus fibers:**  
   In $X = (\operatorname{Re} z, \operatorname{Im} z, u_1, u_2) \in \mathbb{R}^4$ ($u_k = |\zeta_k|$), take two unit four-balls $f_j(X) = |z - c_j|^2 + |u - b_j|^2 - 1 < 0$ with $c_1 = \frac{\sqrt{3}}{2}$, $c_2 = -\frac{\sqrt{3}}{2}$, $b_1 = (3, \frac{17}{5})$, and $b_2 = (\frac{17}{5}, 3)$. Their $z$-projections are the two unit disks $U_j = \{|z - c_j| < 1\}$, whose union $G = U_1 \cup U_2$ has interior lens corners of opening $\frac{\pi}{3}$ (exterior opening $\frac{5\pi}{3}$) at $z = \pm \frac{i}{2}$. Because $b_1 \ne b_2$, near $z = \pm \frac{i}{2}$ the two four-spheres sit in disjoint $(u_1, u_2)$ regions, while near $z = 0$ their 4D center distance $d = \sqrt{3 + \frac{8}{25}} = \sqrt{\frac{83}{25}} < 2$ makes them overlap! Taking the smoothed minimum $m(X) = \frac{1}{2}(f_1 + f_2 - \chi_\eta(f_1 - f_2)) < 0$ at $\eta = 10^{-4}$ yields a **connected** $C^\infty$-smooth domain $D \subset \mathbb{C}^3$ ($\nabla m \ne 0$ everywhere on $\{m = 0\}$) whose entire smoothing and overlap locus projects into a compact interior set $K \Subset G$ at distance $\ge 0.03$ from $\pm \frac{i}{2}$.

2. **Exact spherical Jacobian cancellation outside $K$:**  
   Over $U_j \setminus K$, integrating the $\mathbb{T}^2$ factor $(2\pi)^2 u_1 u_2$ along $u(\alpha) = b_j + R(z)(\cos\alpha, \sin\alpha)$ ($R(z) = \sqrt{1 - |z - c_j|^2}$) cancels $\sqrt{1 + |\nabla R|^2} = 1/R$ identically and averages $u_1 u_2$ to $b_{j1}b_{j2} = \frac{51}{5}$. Thus scaled 5-area on $\partial D$ pushes forward on $G \setminus K$ to the **exact** flat sum $d\mu = (\mathbf{1}_{U_1} + \mathbf{1}_{U_2})\,dA$, with compact signed perturbation $\lambda = \nu - \mu$ supported in $K$ ($\|\lambda\|_{\mathrm{TV}} < 1000$).

3. **Simple pole $\xi_0 = -\frac{3}{4}i$ and $5000\times$ non-cancellation margin at $r = 10^{-20}$:**  
   Under $s(z) = \operatorname{Log} T(z)$, $T(z) = \frac{i/2 - z}{z + i/2}$, $G$ maps onto the strip $|\operatorname{Im} s| < \frac{5\pi}{6}$ with Fourier–Laplace weight $M(\xi) = \frac{2\sinh(\pi\xi)\cosh(2\pi\xi/3)}{\xi}$. Its closest lower-half-plane zero is the simple zero $\xi_0 = -\frac{3}{4}i$ ($M'(\xi_0) = -\frac{8\sqrt{2}i\pi}{9} \ne 0$, exponent $\gamma = \frac{3}{4} < 1$). Along $z_h = \frac{i}{2}\frac{1-h}{1+h}$ ($h \downarrow 0^+$), $|s'(z_h)|\,h^\gamma \asymp h^{-1} h^{3/4} = h^{-1/4} \to +\infty$. Placing the fixed pole at $w = z_r$ ($r = 10^{-20}$) makes the unperturbed coefficient $|L(w)| = (1+r)^2 r^{-7/4} > \frac{10^{15}}{r}$ exceed the compact-$K$ perturbation $\le \frac{2\cdot 10^{11}}{r}$ by a factor of $5000$, certifying $|A(w)| \ge \frac{4\cdot 10^{14}}{r} > 0$.

---

## 3. One-to-One Concordance: README, White Paper, and `lean/Statement.lean`

| Result | White Paper | Plain Mathlib4 Theorem (`lean/Statement.lean`) | Scope |
|---|---|---|---|
| Existence of $C^\infty$ convex even smoothing $\chi_\eta$ of $\vert\cdot\vert$ | Theorem 1.1(a) | `SzegoFixedPoleStatements.smooth_abs_smoothing_exists` | Unconditional |
| $C^\infty$ smooth bounded path-connected domain $D \subset \mathbb{C}^3$ ($dM \ne 0$) | Theorem 1.1(b) | `SzegoFixedPoleStatements.smooth_two_torus_domain_geometry` | Unconditional |
| Exact projection $\pi_z(D) = G$, $K \Subset G$ localization & area/TV bounds | Theorem 1.1(c) | `SzegoFixedPoleStatements.planar_projection_and_perturbation_localization` | Unconditional |
| Orthogonal projection pairing & $[0, 2\pi]^2$ torus-maximum vs. average | Theorem 1.2(a) | `SzegoFixedPoleStatements.invariant_subspace_projection_and_torus_sup` | Unconditional |
| Holomorphic disk $L^2$ mean-value & $\sup_K \vert g\vert \le 200\Vert g\Vert_{L^2(\nu)}$ | Theorem 1.2(b) | `SzegoFixedPoleStatements.holomorphic_disk_mean_value_and_compact_eval_bound` | Unconditional |
| Hermitian symmetry & reproducing-kernel perturbation identity | Theorem 1.2(c) | `SzegoFixedPoleStatements.reproducing_kernel_perturbation_identity` | Unconditional |
| Möbius cusp map $T(z_h) = h$, $\vert s'(z_h)\vert = \frac{(1+h)^2}{h}$ & ray $e^{5\pi i/6}$ | Theorem 1.3(a) | `SzegoFixedPoleStatements.mobius_cusp_and_lens_strip_ray` | Unconditional |
| Laplace strip weight $M(\xi)$ & simple zero $M(-\frac{3}{4}i) = 0$, $M'(-\frac{3}{4}i) \ne 0$ | Theorem 1.3(b) | `SzegoFixedPoleStatements.strip_laplace_weight_and_simple_pole` | Unconditional |
| Certified $r = 10^{-20}$ non-cancellation $\vert A(w)\vert \ge 4\cdot 10^{14}/r > 0$ | Theorem 1.4(a) | `SzegoFixedPoleStatements.fixed_pole_noncancellation_at_ten_neg_twenty` | Unconditional |
| $h^{-1/4}$ corner blow-up & $\sup_{Z \in D}\vert S_D(Z, W_0)\vert = +\infty$ in $\mathbb{C}^3$ | Theorem 1.4(b) | `SzegoFixedPoleStatements.fixed_pole_szego_blowup_in_dim_three` | Explicit hyp. |
| Smooth ball cavity removal identity & uniform fixed-pole bound ($n \ge 2$) | Theorem 1.5(a) | `SzegoFixedPoleStatements.ball_cavity_szego_uniform_bound` | Ball uncond.; cav. hyp. |
| Circular-domain mode summability $\sum (1+j)^n t^{-j} < \infty$ & $\overline{D}$ bound | Theorem 1.5(b) | `SzegoFixedPoleStatements.circular_domain_mode_summability_and_bound` | Sum uncond.; mode hyp. |
| Topological-boundary bidisc fixed-pole bound | Theorem 1.5(c) | `SzegoFixedPoleStatements.bidisc_topological_boundary_fixed_pole_bound` | Unconditional |

---

## 4. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Scope and hypothesis disclosure, mathematical overview, concordance, and build instructions |
| `paper/szego-fixed-pole-smooth-counterexample.pdf` | Self-contained 16-page mathematical white paper (compiled from `.tex`) |
| `lean/Statement.lean` | All 13 headline theorems stated purely in Mathlib4 and Lean 4 core types |
| `lean/SzegoFixedPoleSmooth/` | Modular Lean 4 proofs (`DomainGeometry.lean`, `HardyKernelPerturbation.lean`, `MobiusStripBlowup.lean`, `PositiveCompanions.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit across 25 declarations |
| `szego-fixed-pole-smooth-counterexample-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_szego_fixed_pole.py` | Fast (`< 0.02s`) stdlib-only exact-rational & numerical check script (`fractions`/`math`/`cmath`) |
| `VERIFICATION.md` | Cold out-of-tree rebuild log, SHA-256 digest, `#statement_constants` / `#print axioms` table, and text hygiene record |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip szego-fixed-pole-smooth-counterexample-lean.zip -d /tmp/verify-szego-fixed-pole
(cd /tmp/verify-szego-fixed-pole/szego-fixed-pole-smooth-counterexample-lean && lake build)
python3 -I checks/verify_szego_fixed_pole.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. D. E. Barrett, D. Ehsani, and M. M. Peloso, *Regularity of projection operators attached to worm domains*, Doc. Math. **20** (2015), 1207–1225, [doi:10.4171/DM/517](https://doi.org/10.4171/DM/517).
2. H. P. Boas, *Regularity of the Szegő projection in weakly pseudoconvex domains*, Indiana Univ. Math. J. **34** (1985), no. 1, 217–223, [doi:10.1512/iumj.1985.34.34013](https://doi.org/10.1512/iumj.1985.34.34013).
3. H. P. Boas, *The Szegő projection: Sobolev estimates in regular domains*, Trans. Amer. Math. Soc. **300** (1987), no. 1, 109–132, [doi:10.1090/S0002-9947-1987-0871667-7](https://doi.org/10.1090/S0002-9947-1987-0871667-7).
4. H. P. Boas and E. J. Straube, *Complete Hartogs domains in $\mathbb{C}^2$ have regular Bergman and Szegő projections*, Math. Z. **201** (1989), no. 3, 441–454, [doi:10.1007/BF01214907](https://doi.org/10.1007/BF01214907).
5. H. P. Boas and E. J. Straube, *Sobolev estimates for the $\bar{\partial}$-Neumann operator on domains in $\mathbb{C}^n$ admitting a defining function that is plurisubharmonic on the boundary*, Math. Z. **206** (1991), no. 1, 81–88, [doi:10.1007/BF02571327](https://doi.org/10.1007/BF02571327).
6. S.-C. Chen, *Real analytic regularity of the Szegő projection on circular domains*, Pacific J. Math. **148** (1991), no. 2, 225–235, [doi:10.2140/pjm.1991.148.225](https://doi.org/10.2140/pjm.1991.148.225).
7. P. M. Knopf, *Mapping properties of the Szegő operator for the bidisc*, Indiana Univ. Math. J. **38** (1989), no. 1, 59–74, [doi:10.1512/iumj.1989.38.38002](https://doi.org/10.1512/iumj.1989.38.38002).
8. P. M. Knopf, *$L^p$ and Sobolev space mapping properties of the Szegő operator for the polydisc*, Illinois J. Math. **35** (1991), no. 2, 331–338, [doi:10.1215/ijm/1255987901](https://doi.org/10.1215/ijm/1255987901).
9. J. D. McNeal and E. M. Stein, *The Szegő projection on convex domains*, Math. Z. **224** (1997), no. 4, 519–553, [doi:10.1007/PL00004593](https://doi.org/10.1007/PL00004593).
10. MathOverflow Question 424812, *Do Szegő kernel in one variable by fixing another variable in a $C^\infty$ bounded domain be bounded?*, posed June 16, 2022, [https://mathoverflow.net/questions/424812](https://mathoverflow.net/questions/424812).
11. A. Monguzzi and M. M. Peloso, *Regularity of the Szegő projection on model worm domains*, Complex Var. Elliptic Equ. **62** (2017), no. 9, 1287–1313, [doi:10.1080/17476933.2016.1250409](https://doi.org/10.1080/17476933.2016.1250409), [arXiv:1602.02615](https://arxiv.org/abs/1602.02615).
12. A. Nagel, J.-P. Rosay, E. M. Stein, and S. Wainger, *Estimates for the Bergman and Szegő kernels in $\mathbb{C}^2$*, Ann. of Math. (2) **129** (1989), no. 1, 113–149, [doi:10.2307/1971487](https://doi.org/10.2307/1971487).
13. E. M. Stein, *Boundary Behavior of Holomorphic Functions of Several Complex Variables*, Mathematical Notes, no. 11, Princeton University Press, Princeton, NJ, 1972.
14. E. J. Straube, *Lectures on the $L^2$-Sobolev Theory of the $\bar{\partial}$-Neumann Problem*, ESI Lectures in Mathematics and Physics, European Mathematical Society, Zürich, 2010, [doi:10.4171/076](https://doi.org/10.4171/076).
