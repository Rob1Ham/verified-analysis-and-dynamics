# Disproof of the Dimension-Free Hall Projection Conjecture for Harmonic Measure in High Dimensions

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Status:** `100%` unconditional in Mathlib4 (`0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. What Questions Are Solved Here — and Why They Matter

Let $B = \{x \in \mathbb{R}^d : |x| < 1\}$ ($d \ge 2$) be the open unit ball, $S = \partial B$ the unit sphere with normalized surface measure $\sigma$ ($\sigma(S) = 1$), and $E \subset B$ a closed obstacle such that $D = B \setminus E$ is connected ($0 \in D$) and every boundary point of $E \cup S$ is regular for the Dirichlet problem. Denote by $\omega_E \in C(\overline{D})$ the harmonic measure of $E$ in $D$ ($\Delta \omega_E = 0$ in $D$, $\omega_E = 1$ on $E$, $\omega_E = 0$ on $S$) — equivalently, by Kakutani's theorem, the probability that standard $d$-dimensional Brownian motion started at $0$ visits $E$ before exiting $B$ — and by $E^* = \{x/|x| : x \in E\} \subset S$ the radial projection of $E$ onto the sphere, whose Poisson harmonic measure at the origin is $\omega_{E^*}(0) = \sigma(E^*)$.

In the plane, classical symmetrization and projection theorems of A. Beurling and R. Nevanlinna (1933) and T. Hall (*Ark. Mat. Astr. Fys.* **25A** (1937), no. 28, 1–8; studied alongside circular and radial projection bounds by W. K. Hayman and A. Weitsman, C. H. FitzGerald, B. Rodin, and S. E. Warschawski, and D. E. Marshall and C. Sundberg) compare harmonic measure against circular or radial boundary projections with universal constants. In higher dimensions $d \ge 2$ (following qualitative radial bounds of T. J. Lyons, K. B. MacGibbon, and J. C. Taylor and B. Øksendal), P. M. Knopf (*Ark. Mat.* **24** (1986), no. 1, 103–118, `doi:10.1007/BF02384392`, Main Theorem, pp. 105–106) proved that there exists a universal constant $c > 0$ independent of $d$ such that for all $d \ge 2$,

$$
\omega_E(0) \;\ge\; \frac{c}{\sqrt{d}}\,\omega_{E^*}(0),
$$

using this projection inequality to derive dimensional weak-type $(1,1)$ bounds for Poisson radial and spherical-cap maximal operators and to recover the Euclidean maximal theorem of E. M. Stein and J.-O. Strömberg (*Ark. Mat.* **21** (1983), 259–269). On p. 104 of that work, Knopf posed **the high-dimensional Hall projection conjecture for harmonic measure**, asking whether a dimension-free lower bound $\omega_E(0) \ge c\,\omega_{E^*}(0)$ holds with $c > 0$ independent of the dimension:

> *"The author conjectures that $\omega_E(0) \ge c\,\omega_{E^*}(0)$ with $c$ independent of $n$. The methods in this paper are not sharp enough to obtain this result."*

Equivalently, setting $\kappa(d) := \inf_E \omega_E(0)/\sigma(E^*)$, the 1986 radial projection bound establishes $\kappa(d) \ge c/\sqrt{d}$, while the high-dimensional Hall projection conjecture asserts $\inf_{d \ge 2} \kappa(d) > 0$.

This package settles the high-dimensional Hall projection conjecture for harmonic measure negatively and establishes three quantitative results:

1. **Filtration-Riccati Disproof in Every Dimension $d \ge 2^{96}$ (`hall_projection_counterexample_riccati` & `quantitative_every_dimension_riccati`):**  
   In **every** integer dimension $d \ge 2^{96}$, there exists a compact obstacle $E \subset \{\frac{1}{2} < |x| < \frac{3}{4}\} \subset \mathbb{R}^d$ satisfying all perforated-ball regularity and connectivity hypotheses ($D = B \setminus E$ open and path-connected, $0 \in D$, explicit local strict subharmonic barriers at every point of $E \cup S$, full radial projection $E^* = S$ with normalized surface area $\sigma(E^*) = 1$, unique classical Dirichlet solution $u = \omega_E$, and Kakutani Brownian hitting identity $\mathbb{P}(X \text{ visits } E \text{ before leaving } B) = u(0)$) such that
   

$$
\omega_E(0) \;\le\; \frac{1955}{2048} \;<\; 1 \qquad\text{and}\qquad \omega_E(0) \;\le\; \frac{152\,\log\log d}{\log d}.
$$

   More precisely, for every depth $n \ge 1$ and every $d \ge d_n^{\mathrm{Ric}} = 2^{18}(64n)^{12n+1}$ ($d_1^{\mathrm{Ric}} = 2^{96}$),
   

$$
\omega_E(0) \;\le\; q_n^*\!\left(\frac{1}{2} + \frac{9}{32n}\right) + \frac{5}{2048\,n} \;\le\; \frac{4}{n+4}\left(1 + \frac{9}{16n}\right)^n + \frac{5}{2048\,n},
$$

   dropping strictly below $\frac{1}{2}$ already at $n = 6$ ($d \ge 2^{645}$, where $\omega_E(0) < 0.483$) and forcing $\lim_{d\to\infty}\kappa(d) = 0$.

2. **Nodewise Union-Bound Disproof in Every Dimension $d \ge 2^{228}$ (`hall_projection_counterexample`):**  
   An elementary nodewise union-bound variant with $K = 2^{2n+8}$ and $\gamma = 5$ covers every dimension $d \ge d_1^{\mathrm{UB}} = 2^{228}$ with $\omega_E(0) \le \frac{37}{40}$ and $\omega_E(0) \le \frac{5\sqrt{40\log 2}}{\sqrt{\log d}} \le \frac{27}{\sqrt{\log d}}$.

3. **Variational Optimality of $\Theta(\frac{\log\log d}{\log d})$ (`riccati_variational_optimality`):**  
   For any $c_0, c_1 > 0$ and *any* choice of variable level scales $(K_0, \dots, K_{n-1})$ ($K_j \ge 4 c_0$) in the tree survival recursion $q_0 = 1$, $q_{k+1} = 2 p_{n-1-k} q_k - p_{n-1-k}^2 q_k^2$ with two-sided integer-boundary cushion $\frac{1}{2} + \frac{c_0}{K_j} \le p_j \le 1$ and dimension budget $\log d \ge c_1 \sum_{j=0}^{n-1} \log\frac{K_j}{2 c_0}$, achieving $q_n = \delta \in (0, \frac{1}{4}]$ necessarily requires
   

$$
\log d \;\ge\; \frac{3 c_1}{16\,\delta}\log\frac{1}{4\delta}, \qquad\text{hence}\qquad \delta \;\ge\; \Omega\!\left(\frac{\log\log d}{\log d}\right).
$$

---

## 2. Why Naive Approaches Fail

- **Connected shells or single porous spheres either trap Brownian motion or miss rays:** A single concentric sphere $|x| = R$ has $E^* = S$ but disconnects $B$ and has $\omega_E(0) = 1$; puncturing tiny holes on a single sphere leaves either $\sigma(E^*) < 1$ or harmonic capacity so dense that Brownian motion still hits $E$ with probability $\approx 1$.
- **Boundary-shell obstacles cannot beat a dimension-free constant:** In the outer shell $\{1 - 1/d < |x| < 1\}$, the Green-potential boundary-shell estimate ($v_2 \le C$, Knopf 1986, Lemma 4, p. 112) proves $\omega_E(0) \ge c\,\sigma(E^*)$ *independently of $d$*. Any counterexample must sit deep inside the ball (such as $\frac{1}{2} < |x| < \frac{3}{4}$), where the inner Green potential $v_1$ loses $\sqrt{d}$.
- **Cylinder lifts lose full projection:** Lifting a fixed obstacle $E_0 \subset \mathbb{R}^{d_0}$ into $\mathbb{R}^d$ ($d > d_0$) fails to cover directions orthogonal to $\mathbb{R}^{d_0}$; the cap grid and angular radius $\alpha$ must be built natively in all $d$ coordinates.
- **Naive union bounds over $2^{n+1}$ tree nodes inflate the dimension from $2^{96}$ to $2^{228}$:** Summing per-node integer-cushion probabilities $17/K$ over $|\mathcal{W}| = 2^{n+1}-2$ nodes forces $K \ge 2^{2n+8}$ and $\log_2 d_n \asymp 40 n^2$, degrading the decay rate from $\frac{\log\log d}{\log d}$ to $\frac{1}{\sqrt{\log d}}$.

---

## 3. How the Proofs Work Intuitively

1. **The radial clock and radius-encoded coordinate parities (`GridProjection.lean`, `VisitsLocal.lean`):**  
   On the slow Brownian clock $Y_t = d^{-1/2}(B_0(t), \dots, B_{d-1}(t))$, Doob's $L^2$ inequality concentrates $|Y_t|^2 = t \pm O(d^{-1/2})$ uniformly on $[0, 2]$, while each magnified coordinate $\sqrt{d}\,Y_t^{(i)} = B_i(t)$ remains an independent $O(1)$ Brownian motion. For each lattice direction $u_k = k/|k| \in S$, we read $n$ parity bits $\lambda_i(u_k) = \pm 1$ from the even/odd floor of $L_i \sqrt{d}\,u_{k,i}$ ($0 \le i < n$) and place a spherical cap $C_k$ at squared radius $R_k^2 \approx t_{v(u_k)} = \frac{3}{8} + \frac{1}{2}\sum_{i < n} \lambda_i(u_k) h_i$ (plus a tiny injective shell offset so distinct caps sit on disjoint spheres, keeping $D = B \setminus E$ path-connected!).

2. **First-moment sphere covering vs. critical Galton–Watson clustering (`RiccatiTree.lean`, `RiccatiPhases.lean`):**  
   With $L_i^2 h_i = K^2 \gg 1$ and $L_i^2 h_{i+1} \ll K^{-2}$, hitting a cap at leaf $v \in \{\pm 1\}^n$ forces every ancestor node $w = v|_{i+1}$ ($0 \le i < n$) to belong to the localized open-edge event $E_w = \{\xi_w = v_i\} \cup \mathcal{N}_w^1 \cup \mathcal{N}_{w,\mathbb{Q}}^3$. Ordering all $2^{n+1}-2$ nodes by their **window-end clocks** $\tau_w = t_w + h_{i+1}$ guarantees that every earlier node on coordinate $i$ finishes before $s = \tau_w - h_i < t_w - h_{i+1}$, leaving a fresh forward Brownian increment of variance $\ge K^2$. Thus $\mathbb{P}(E_w \mid \text{past}) \le \frac{1}{2} + \frac{18}{K} = p_n$. By upward-closed monotone stochastic domination (inspired by Sznitman's recursive obstacle percolation), survival is bounded directly by exact $\mathrm{Bernoulli}(p_n)$ tree percolation $q_n^*(p_n) \asymp 4/n$ with zero additive union-bound loss, allowing linear $K = 64n$ ($d_1^{\mathrm{Ric}} = 2^{96}$).

3. **Explicit fourth-root slit-plane rim barriers (`RimBarrier.lean`, `CapBarrier.lean`, `PerronSolution.lean`):**  
   To satisfy classical Dirichlet boundary regularity without unproved PDE assumptions, every cap rim point is mapped to $0 \in \mathbb{C}$ with the cap sent to $(-\infty, 0]$, where $-\beta(x) = -\sqrt{\operatorname{Re}(Z(x)^{1/4})} - |x - p|^2$ has strictly positive Laplacian $\Delta(-\beta) > 0$ off the cap; Perron's envelope and Itô/Dynkin stopping-time comparison then establish classical Dirichlet solvability, uniqueness, and Kakutani's Brownian hitting identity from first principles.

---

## 4. One-to-One Map: README, White Paper, and `lean/Statement.lean`

| Result | White Paper (`paper/hall-projection-counterexample.pdf`) | Plain Mathlib4 Theorem (`lean/Statement.lean`) |
|---|---|---|
| Full Sznitman–Riccati counterexample ($\forall d \ge 2^{96}$: $\sigma(E^*)=1$, Kakutani hit, $u(0) \le \frac{1955}{2048}$ & $\le \frac{152\log\log d}{\log d}$) | Theorem 1.1 | `HallProjectionConjecture.hall_projection_counterexample_riccati` |
| Depth-$n$ Riccati counterexample ($\forall n \ge 1, \forall d \ge 2^{18}(64n)^{12n+1}$: $\le \frac{4}{n+4}(1 + \frac{9}{16n})^n + \frac{5}{2048n}$) | Theorem 1.2 | `HallProjectionConjecture.quantitative_every_dimension_riccati` |
| Variational optimality across variable scale profiles $(K_0, \dots, K_{n-1})$ ($\log d \ge \frac{3c_1}{16\delta}\log\frac{1}{4\delta}$) | Theorem 1.5 | `HallProjectionConjecture.riccati_variational_optimality` |
| Combined union-bound counterexample ($\forall d \ge 2^{228}$: $\sigma(E^*)=1$, Kakutani hit, $u(0) \le \frac{37}{40}$ & $\le \frac{27}{\sqrt{\log d}}$) | Theorem 1.4 | `HallProjectionConjecture.hall_projection_counterexample` |
| PDE counterexample in all dimensions $d \ge 2^{228}$ ($\le \frac{37}{40}$, $\le \frac{5\sqrt{40\log 2}}{\sqrt{\log d}} \le \frac{27}{\sqrt{\log d}}$) | Theorem 1.4 | `HallProjectionConjecture.hall_projection_conjecture_fails_all_large_dimensions` |
| Depth-$n$ union-bound PDE counterexample ($\forall n \ge 1, \forall d \ge 2^{40n^2+162n+26}$: $\le \frac{4}{n+4} + 2^{-n-2}$) | Theorem 1.4 | `HallProjectionConjecture.quantitative_every_dimension` |
| Brownian hitting counterexample in all dimensions $d \ge 2^{228}$ ($\le \frac{27}{\sqrt{\log d}}$) | Theorem 1.4 | `HallProjectionConjecture.hitting_probability_all_large_dimensions` |
| Per-$c > 0$ PDE refutation ($\forall c > 0, \exists d \ge 2, u(0) < c$) | Corollary 1.3 | `HallProjectionConjecture.hall_projection_conjecture_fails` |
| Constructed base-dimension PDE bound ($d = 2^{40n^2+162n+26}$, $\le \frac{5\sqrt{228\log 2}}{\sqrt{\log d_n}}$) | Theorem 1.4 | `HallProjectionConjecture.quantitative` |
| Per-$c > 0$ Brownian hitting refutation ($\forall c > 0, \exists d \ge 2, \mathbb{P}(\text{hit}) = u(0) < c$) | Corollary 1.3 | `HallProjectionConjecture.hitting_probability_small` |
| Full radial projection implies normalized spherical surface measure $1$ | Proposition 5.1 | `HallProjectionConjecture.normalized_projection_area_eq_one` |
| Equivalence of `HarmonicOnNhd` with local $C^2$ regularity and $\Delta u = 0$ | Section 3.1 | `HallProjectionConjecture.harmonicOnNhd_iff` |

---

## 5. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Accessible overview, proof intuition, theorem concordance, and verification guide |
| `paper/hall-projection-counterexample.pdf` | Self-contained mathematical white paper (compiled from `paper/hall-projection-counterexample.tex`) |
| `lean/Statement.lean` | All 12 headline theorems stated purely in Mathlib4 and Lean core types |
| `lean/*.lean` & `lean/BrownianMotion/` | Modular Lean 4 proofs (142 compiled modules, including Apache-2.0 vendored Brownian motion library) |
| `lean/Audit.lean` | Mechanical `#statement_constants` (12 theorems) and `#print axioms` (54 declarations) audit |
| `hall-projection-counterexample-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_hall_counterexample.py` | Fast (`< 0.3s`) stdlib-only exact-rational, Riccati, variational, and Monte Carlo check script |
| `VERIFICATION.md` | Cold rebuild record, SHA-256 digest, axiom audit output, and hygiene verification |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip hall-projection-counterexample-lean.zip -d /tmp/verify-hall-projection-counterexample
(cd /tmp/verify-hall-projection-counterexample/hall-projection-counterexample-lean && lake build)
python3 -I checks/verify_hall_counterexample.py
```

*(Note: after unpacking, if Mathlib build artifacts are not already cached locally, run `lake exe cache get` inside `/tmp/verify-hall-projection-counterexample/hall-projection-counterexample-lean` before `lake build`. `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification directly to standard output.)*

---

## References

1. S. Axler, P. Bourdon, and W. Ramey, *Harmonic Function Theory*, 2nd ed., Graduate Texts in Mathematics 137, Springer, New York, 2001. [doi:10.1007/978-1-4757-8137-3](https://doi.org/10.1007/978-1-4757-8137-3).
2. A. Baernstein II, *Symmetrization in Analysis*, with D. Drasin and R. S. Laugesen, New Mathematical Monographs 36, Cambridge University Press, Cambridge, 2019. [doi:10.1017/9781139020244](https://doi.org/10.1017/9781139020244).
3. I. Benjamini, R. Pemantle, and Y. Peres, Martin capacity for Markov chains, *Ann. Probab.* **23** (1995), 1332–1346. [doi:10.1214/aop/1176988187](https://doi.org/10.1214/aop/1176988187).
4. R. Degenne, D. Ledvinka, E. Marion, and P. Pfaffelhuber, Formalization of Brownian motion in Lean, preprint (2025), [arXiv:2511.20118](https://arxiv.org/abs/2511.20118).
5. T. Hall, Sur la mesure harmonique de certains ensembles, *Ark. Mat. Astr. Fys.* **25A** (1937), no. 28, 1–8.
6. W. K. Hayman and P. B. Kennedy, *Subharmonic Functions*, vol. I, London Mathematical Society Monographs 9, Academic Press, London, 1976.
7. P. M. Knopf, A variant of Hall's lemma and maximal functions on the unit $n$-sphere, *Ark. Mat.* **24** (1986), no. 1, 103–118. [doi:10.1007/BF02384392](https://doi.org/10.1007/BF02384392).
8. P. M. Knopf, Maximal functions on the unit $n$-sphere, *Pacific J. Math.* **129** (1987), no. 1, 77–84. [doi:10.2140/pjm.1987.129.77](https://doi.org/10.2140/pjm.1987.129.77).
9. P. M. Knopf, Projection theorems for harmonic measure in NTA domains, *Potential Anal.* **14** (2001), no. 2, 107–122. [doi:10.1023/A:1008791022455](https://doi.org/10.1023/A:1008791022455).
10. H.-Q. Li, Remark on “Maximal functions on the unit $n$-sphere” by Peter M. Knopf (1987), *Pacific J. Math.* **263** (2013), no. 1, 253–256. [doi:10.2140/pjm.2013.263.253](https://doi.org/10.2140/pjm.2013.263.253).
11. T. J. Lyons, K. B. MacGibbon, and J. C. Taylor, Projection theorems for hitting probabilities and a theorem of Littlewood, *J. Funct. Anal.* **59** (1984), 470–489. [doi:10.1016/0022-1236(84)90061-2](https://doi.org/10.1016/0022-1236(84)90061-2).
12. D. E. Marshall and C. Sundberg, Harmonic measure and radial projection, *Trans. Amer. Math. Soc.* **316** (1989), 81–95. [doi:10.1090/S0002-9947-1989-0948195-5](https://doi.org/10.1090/S0002-9947-1989-0948195-5).
13. D. E. Marshall and C. Sundberg, Harmonic measure of curves in the disk, *J. Anal. Math.* **70** (1996), 175–224. [doi:10.1007/BF02820444](https://doi.org/10.1007/BF02820444).
14. P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press, Cambridge, 2010. [doi:10.1017/CBO9780511750489](https://doi.org/10.1017/CBO9780511750489).
15. B. Øksendal, Projection estimates for harmonic measure, *Ark. Mat.* **21** (1983), 191–203. [doi:10.1007/BF02384309](https://doi.org/10.1007/BF02384309).
16. E. M. Stein and J.-O. Strömberg, Behavior of maximal functions in $\mathbb{R}^n$ for large $n$, *Ark. Mat.* **21** (1983), 259–269. [doi:10.1007/BF02384314](https://doi.org/10.1007/BF02384314).
17. A.-S. Sznitman, *Brownian Motion, Obstacles and Random Media*, Springer Monographs in Mathematics, Springer, Berlin, 1998. [doi:10.1007/978-3-662-11281-6](https://doi.org/10.1007/978-3-662-11281-6).
