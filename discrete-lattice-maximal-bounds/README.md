# Discrete Lattice Maximal Bounds: Tensor-Product Cross-Polytope Resolvents, Discrete Bessel Heat, and Combinatorial Shell Jumps

Self-contained mathematical exposition, standalone numerical/combinatorial checks, and mechanically verified Lean 4 (`v4.36.0` / Mathlib4) proofs for centered discrete maximal operators on the integer lattice $\mathbb{Z}^d$ associated with discrete $\ell_1^d$ cross-polytopes, discrete $\ell_2^d$ Euclidean balls, and the continuous-time Bessel heat semigroup.

---

## Overview of Main Results

Passing from $\mathbb{R}^d$ to the integer lattice $\mathbb{Z}^d$ breaks dilation invariance: below the macroscopic Gaussian threshold $R \sim d^{3/2}$, lattice balls grow in arithmetic jumps at integer shells rather than smoothly with radius, and unit-cube transference from $\mathbb{R}^d$ incurs exponential volumetric distortion whenever $R \lesssim d$. This package formalizes four interconnected families of results (`15` pure-Mathlib4 headline theorems in `lean/Statement.lean`):

### 1. Tensor-Product Discrete Resolvents and Closing the Sub-Gaussian Cross-Polytope $\ell^p(\mathbb{Z}^d)$ Gap (Theorems 1.1 & 1.2)
For the discrete cross-polytope $B_1^d(m) = \{y \in \mathbb{Z}^d : \|y\|_1 \le m\}$ of Delannoy cardinality $D(d, m) = |B_1^d(m)|$ (building on continuum high-dimensional maximal theory of Stein–Strömberg 1983, Knopf 1986/1987, Li 2013, Bourgain 1986/2014, Naor–Tao 2010, and Spector–Stockdale 2026, and discrete lattice theory of Magyar–Stein–Wainger 2002, Ionescu 2004, Kosz–Mirek–Plewa–Wróbel 2023, Niksiński 2026, and Hormozi–Niksiński–Wróbel 2026), Kosz, Niksiński, and Wróbel (`arXiv:2604.15844v1`, 2026) left open whether restricted-radius cross-polytope maximal operators satisfy dimension-free or sub-polynomial $\ell^p(\mathbb{Z}^d)$ bounds in the sub-Gaussian regime $1 < p < 2$, $R < d^{3/2}$.

* **Why isotropic kernels struggle vs. why tensor-product resolvents succeed:** Isotropic heat and Gaussian kernels have spherical $\ell_2^d$ level sets that mismatch octahedral $\ell_1^d$ facets. By contrast, the $1$-dimensional discrete Laplace resolvent $G_r(n) = \frac{1-r}{1+r}\,r^{|n|}$ ($\tau = r/(1-r)^2$) solves $(I - \tau\Delta_{\mathbb{Z}})G_r = \delta_0$, so its $d$-fold tensor product
  

$$
G_r^{\otimes d}(y) = \prod_{j=1}^d G_r(y_j) = \left(\frac{1 - r}{1 + r}\right)^d r^{\sum_{j=1}^d |y_j|}
$$

  is constant on every $\ell_1^d$ sphere while simultaneously representing a probability mixture of symmetric Markov semigroups on $\mathbb{Z}^d$.
* **Exact $(d \leftrightarrow R)$ Delannoy saddle duality & volume sandwich (*Unconditional*):** Optimizing $r \in (0, 1)$ at the saddle parameter $r(d, R) = (\sqrt{d^2 + R^2} - d)/R$ satisfies the exact Möbius duality $(1 + r(d, R))/(1 - r(d, R)) = 1 / r(R, d)$ and domination-ratio symmetry $\Lambda_{\mathrm{res}}(d, R) = \Lambda_{\mathrm{res}}(R, d)$ (alongside $D(d, R) = D(R, d)$, boundary bounds $\Lambda_{\mathrm{res}}(1, R), \Lambda_{\mathrm{res}}(d, 1) < e$, and the exact trapezoidal-secant / unit-cube volume sandwich $(2\lfloor R\rfloor)^d / d! \le D(d, \lfloor R\rfloor) \le (2R + d)^d / d!$).
* **Restricted-radius $\ell^p(\mathbb{Z}^d)$ and weak-type $(1,1)$ bounds:** Combining saddle domination with the symmetric Markov semigroup $p/(p-1)$ maximal inequality yields
  

$$
\bigl\|\mathcal{M}_{*, E, B_1^d}^{\mathbb{Z}^d} f\bigr\|_{\ell^p(\mathbb{Z}^d)} \le C_* \sqrt{\min\bigl(d, \max(1, R_{\max})\bigr)}\,\frac{p}{p - 1}\,\|f\|_{\ell^p(\mathbb{Z}^d)} \qquad (1 < p < \infty),
$$

  giving dimension-free $O_p(\sqrt{R_{\max}})$ bounds for bounded radii and uniform $O_p(\sqrt{d})$ bounds across all radii on $1 < p < \infty$ (closing the $1 < p < 2, R < d^{3/2}$ gap), alongside $20\,d\log(1 + d) + e\,C_{\mathrm{cont}}$ full-radius weak-type $(1,1)$ bounds and $(2\log_2 d + 1) + \lceil\log_2(d + 1)\rceil e\,C_{\mathrm{lac}}$ dyadic weak-type $(1,1)$ bounds ($d \ge 2$).

### 2. Discrete Bessel Heat, Obstacle Partial Balayage, and Discrete Euclidean Balls (Theorem 1.3)
For discrete Euclidean balls $B_k^d = \{z \in \mathbb{Z}^d : \|z\|_2^2 \le k\}$ and the continuous-time Bessel heat kernel $p_t^{\mathbb{Z}^d}(z) = \prod_{j=1}^d e^{-2t} I_{|z_j|}(2t)$:

* **Zero-$2d$-loss exterior boundary flux (*Unconditional*):** In divisible-sandpile partial balayage on $\Omega \subseteq Q \subset \mathbb{Z}^d$, at every exterior site $x \notin \Omega$ ($u(x) = 0$) the discrete Laplacian equals the entire neighbor sum $\Delta_{\mathbb{Z}^d} u(x) = \sum_{y \in N(x) \cap \Omega} u(y) \le \kappa$, bounding the Gamma-resolvent boundary-flux layer by $0 \le \rho_j(x) \le (j + 1)^{-1/2}\kappa$ with zero $2d$ vertex-degree loss.
* **Cutoff-$k = d^3$ synthesis ($O(\sqrt{d}\log d)$ dyadic vs. $O(d\log d)$ full-radius):** Above $k > d^3$, telescopic Bessel-ratio bounds and Stirling cancellation dominate $\mathrm{Avg}_k f \le C_{\mathrm{dom}}\sqrt{d}\,\mathcal{H}_*^{\mathbb{Z}^d}|f|$ ($C_{\mathrm{dom}} = 3e / c_{\mathrm{bessel}}$) without Jacobi theta minor-arc estimates. Below $k \le d^3$, there are only $\le 5\log(1 + d)$ dyadic scales $(2^m)^2 \le d^3$, yielding $(5 + C_{\mathrm{dom}} C_{\mathrm{heat}})\sqrt{d}\log(1 + d)$ dyadic weak-type $(1,1)$ bounds versus $(22 + C_{\mathrm{dom}} C_{\mathrm{heat}})\,d\log(1 + d)$ full-radius weak-type $(1,1)$ bounds via $2^q$-cardinality buckets.

### 3. Combinatorial Active-Shell Freeze and Bipartite Shell Jumps (Theorem 1.4, *Unconditional*)
* **Active-shell freeze vs. continuum jump:** For continuum radii $r = 1 - \varepsilon$ ($0 < \varepsilon \le \frac{1}{3d+1}$), $(1 + \frac{1}{3d})$-thickening on $\mathbb{Z}^d$ jumps from $B_0^d = \{0\}$ (size $1$) to $B_1^d$ (size $2d + 1$). Restricted to *active integer shells* $r = \sqrt{k}$ with $1 \le k \le d$, however, $\lfloor k(1 + \frac{1}{3d})^2\rfloor = k$, so $B_2(0, (1 + \frac{1}{3d})\sqrt{k}) \cap \mathbb{Z}^d = B_2(0, \sqrt{k}) \cap \mathbb{Z}^d$ and the active-shell microdoubling constant equals $1$ identically. On $(\mathbb{Z}^d, \|\cdot\|_1)$, $(1 + \frac{1}{2d})$-thickening freezes $D(d, m)$ for $1 \le m < 2d$ and satisfies $D(d, \lfloor m(1 + \frac{1}{2d})\rfloor) < e^{3/4} D(d, m)$ for $m \ge 2d^2$.
* **Sub-mesoscopic bipartite shell-jump lower bound:** Double-counting $0 \mapsto \pm 1$ coordinate flips between $S_m^d = \{z \in \mathbb{Z}^d : \|z\|_2^2 = m\}$ and $S_{m+1}^d$ proves
  

$$
2(d - m)\,|S_m^d| \le (m + 1)\,|S_{m+1}^d| \qquad (0 \le m \le d),
$$

  summing to the strict cumulative ball jump $2(d - k)|B_k^d| < (k + 1)|B_{k+1}^d|$ whenever $3k + 1 < 2d$ (in particular $4|B_k^d| < |B_{k+1}^d|$ for $3(k + 1) \le d$), alongside the Minkowski sum inclusion $B_{k+1}^d \subseteq B_k^d + B_1^d$.

### Transparency on Hypotheses
Ten of the fifteen headline theorems in `lean/Statement.lean` (`Theorems 1.1(a)–(c)`, `1.2(a)`, `1.3(a)–(c)`, `1.4(a)–(c)`) are proved **unconditionally** from first principles. The remaining five synthesis and transference theorems (`Theorems 1.2(b)–(e)` and `1.3(d)`) take external analytic bounds—symmetric Markov semigroup $p/(p-1)$ maximal inequalities (Stein 1970; Ciccone–Hormozi–Madrid–Niksiński–Wróbel 2026), uniform Delannoy saddle asymptotics $C_*$ (Kosz–Niksiński–Wróbel 2026), continuous centered and $d$-lacunary $\ell_1^d$ weak-type $(1,1)$ constants $C_{\mathrm{cont}}, C_{\mathrm{lac}}$ (Stein–Strömberg 1983; Aldaz 2017), an explicit discrete-lattice Bessel-heat logarithmic weak-type $(1,1)$ constant $C_{\mathrm{heat}}$ (the $\mathbb{Z}^n$ counterpart of Spector–Stockdale 2026, Theorem 1.2), and the macroscopic $k > n^3$ Bessel heat lower bound $c_{\mathrm{bessel}}$ on $B_k^n$—as explicit, pure-Mathlib4 hypotheses in their theorem signatures rather than as axioms (with the unconditional $\ell^\infty$, shell-domination, and small-scale $R \le d^2$ strong $\ell^1$ conjuncts of `Theorems 1.2(b)` and `1.2(d)` scoped outside those hypotheses so `.1` and `.2.1` project unconditionally).

---

## Theorem-to-Lean Concordance

Every theorem in `lean/Statement.lean` uses exclusively definitions from Mathlib4 and the Lean 4 core libraries (verified mechanically in `lean/Audit.lean` via `#statement_constants` and `#print axioms`).

| Paper Theorem | Lean 4 Declaration (`lean/Statement.lean`) | Library Module (`lean/DiscreteLatticeBounds/`) | Status |
| :--- | :--- | :--- | :--- |
| Theorem 1.1(a) (resolvent PDE & mixture) | `DiscreteLatticeStatements.resolvent_pde_factorization_and_normalization` | `DiscreteCrossPolytopeResolvent.lean` | Unconditional |
| Theorem 1.1(b) (Delannoy saddle duality) | `DiscreteLatticeStatements.delannoy_symmetry_and_saddle_duality` | `DiscreteCrossPolytopeResolvent.lean` | Unconditional |
| Theorem 1.1(c) (Delannoy volume sandwich) | `DiscreteLatticeStatements.delannoy_volume_sandwich` | `DiscreteCrossPolytopeResolvent.lean` | Unconditional |
| Theorem 1.2(a) (Fubini $\ell^p/\ell^\infty$ lift) | `DiscreteLatticeStatements.coordinate_fubini_lp_lift` | `DiscreteCrossPolytopeResolvent.lean` | Unconditional |
| Theorem 1.2(b) ($\Vert G_*^{\otimes d}\Vert_{\ell^p} \le p'$, $\ell^\infty$, dom.) | `DiscreteLatticeStatements.resolvent_maximal_lp_norm_le_conjugate` | `DiscreteCrossPolytopeResolvent.lean` | Explicit hyp. (semigroup $p'$) |
| Theorem 1.2(c) (cross-polytope $\ell^p$ bound) | `DiscreteLatticeStatements.cross_polytope_maximal_lp_bound` | `DiscreteCrossPolytopeResolvent.lean` | Explicit hyp. ($C_*$, semigroup $p'$) |
| Theorem 1.2(d) (full weak-$(1,1)$ $O(d\log d)$) | `DiscreteLatticeStatements.cross_polytope_full_radius_weak_one_one` | `DiscreteCrossPolytopeResolvent.lean` | Explicit hyp. ($C_{\mathrm{cont}}$; small $R$ uncond.) |
| Theorem 1.2(e) (dyadic weak-$(1,1)$ $O(\log d)$) | `DiscreteLatticeStatements.cross_polytope_dyadic_weak_one_one` | `DiscreteCrossPolytopeResolvent.lean` | Explicit hyp. ($C_{\mathrm{lac}}$) |
| Theorem 1.3(a) (obstacle balayage & flux) | `DiscreteLatticeStatements.discrete_obstacle_balayage_and_boundary_flux` | `DiscreteLatticeBalls.lean` | Unconditional |
| Theorem 1.3(b) (Bessel $k=1$, corner, ratio) | `DiscreteLatticeStatements.discrete_bessel_heat_unit_ball_and_corner` | `DiscreteLatticeBalls.lean` | Unconditional |
| Theorem 1.3(c) ($B_k^d$ sandwich & buckets) | `DiscreteLatticeStatements.discrete_euclid_ball_volume_and_bucket_l1` | `DiscreteLatticeBalls.lean` | Unconditional |
| Theorem 1.3(d) ($B_k^d$ weak-$(1,1)$ bounds) | `DiscreteLatticeStatements.discrete_euclid_ball_weak_one_one_bounds` | `DiscreteLatticeBalls.lean` | Explicit hyp. ($C_{\mathrm{heat}}, c_{\mathrm{bessel}}$) |
| Theorem 1.4(a) (active-shell $\ell_2^d$ freeze) | `DiscreteLatticeStatements.active_shell_freeze_and_continuum_jump` | `ShellJumpAndMicrodoubling.lean` | Unconditional |
| Theorem 1.4(b) (Delannoy $(2d)$-freeze) | `DiscreteLatticeStatements.delannoy_active_shell_microdoubling` | `ShellJumpAndMicrodoubling.lean` | Unconditional |
| Theorem 1.4(c) (bipartite shell jump) | `DiscreteLatticeStatements.bipartite_shell_jump_and_minkowski_sum` | `ShellJumpAndMicrodoubling.lean` | Unconditional |

---

## Repository Layout
```text
discrete-lattice-maximal-bounds/
├── README.md                                       # Package overview, concordance, and verification guide
├── VERIFICATION.md                                 # Cold-build audit log, SHA-256, and axiom report
├── discrete-lattice-maximal-bounds-lean.zip        # Distributable cold-verifiable Lean 4 archive
├── checks/
│   └── verify_discrete_lattice_bounds.py           # Pure Python 3 stdlib verification (< 0.1s)
├── paper/
│   ├── discrete-lattice-maximal-bounds.tex         # Self-contained mathematical white paper
│   └── discrete-lattice-maximal-bounds.pdf         # Compiled PDF white paper
└── lean/
    ├── lean-toolchain                              # leanprover/lean4:v4.36.0
    ├── lakefile.toml                               # Default targets: Statement and Audit
    ├── lake-manifest.json                          # Pinned Mathlib4 commit fc4f59e577...
    ├── Statement.lean                              # All 15 headline theorems in pure Mathlib4 terms
    ├── Audit.lean                                  # Mechanical #statement_constants + #print axioms audit
    └── DiscreteLatticeBounds/
        ├── Defs.lean                               # Shared continuous L1 ball, weak-(1,1), & volume helpers
        ├── DiscreteCrossPolytopeResolvent.lean     # Tensor resolvents, Delannoy duality, & cross-polytopes
        ├── DiscreteLatticeBalls.lean               # Obstacle balayage, Bessel heat, & discrete Euclidean balls
        └── ShellJumpAndMicrodoubling.lean          # Active-shell freeze & bipartite shell-jump bounds
```

---

## Quick Verification Guide

### 1. Cold Lean 4 Verification (3 Commands)
Requires [`elan`](https://github.com/leanprover/elan) (which automatically fetches `leanprover/lean4:v4.36.0`). Extract the archive to a clean directory and run `lake build` inside a subshell:
```bash
mkdir -p /tmp/verify-discrete-lattice-maximal-bounds
unzip -q discrete-lattice-maximal-bounds-lean.zip -d /tmp/verify-discrete-lattice-maximal-bounds
(cd /tmp/verify-discrete-lattice-maximal-bounds/discrete-lattice-maximal-bounds-lean && lake exe cache get && lake build)
```

*(Note: `lake exe cache get` downloads precompiled Mathlib4 `.olean` binaries so compilation of the local modules and `Audit.lean` finishes in under two minutes; omitting `lake exe cache get` builds Mathlib4 from source.)*

### 2. Standalone Numerical & Combinatorial Check (`< 0.1s`, Python 3 Standard Library Only)
```bash
python3 -I checks/verify_discrete_lattice_bounds.py
```

### 3. Recompiling the White Paper Offline
```bash
tectonic --only-cached paper/discrete-lattice-maximal-bounds.tex
```

---

## Methodology and Formal Verification Disclosure

This exposition and its accompanying Lean 4 formalization were developed with AI assistance and verified mechanically against the Lean 4 kernel (`leanprover/lean4:v4.36.0`, Mathlib4 commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with zero `sorry` placeholders, zero custom axioms, and zero `native_decide` calls; every theorem depends solely on `[propext, Classical.choice, Quot.sound]`. Following scholarly practice when MathSciNet and zbMATH bibliographic checks have not yet been carried out, results established in this work are described as *proved here* rather than claimed as priority results.

---

## References

1. J. M. Aldaz, *The Stein–Strömberg covering theorem in metric spaces*, J. Math. Anal. Appl. **449** (2017), no. 2, 1741–1753, [doi:10.1016/j.jmaa.2016.11.070](https://doi.org/10.1016/j.jmaa.2016.11.070).
2. D. E. Amos, *Computation of modified Bessel functions and their ratios*, Math. Comp. **28** (1974), no. 125, 239–251, [doi:10.1090/S0025-5718-1974-0333287-7](https://doi.org/10.1090/S0025-5718-1974-0333287-7).
3. J. Bourgain, *On high dimensional maximal functions associated to convex bodies*, Amer. J. Math. **108** (1986), no. 6, 1467–1476, [doi:10.2307/2374532](https://doi.org/10.2307/2374532).
4. J. Bourgain, *On the Hardy–Littlewood maximal function for the cube*, Israel J. Math. **203** (2014), 275–293, [doi:10.1007/s11856-014-1081-y](https://doi.org/10.1007/s11856-014-1081-y).
5. V. Ciccone, M. Hormozi, J. Madrid, J. Niksiński, and B. Wróbel, *On $L^p$ norms of maximal operators*, preprint (2026), [arXiv:2610.10247v1](https://arxiv.org/abs/2610.10247).
6. M. Hormozi, J. Niksiński, and B. Wróbel, *Dimension-free estimates for full discrete maximal functions associated with Euclidean balls and spheres*, preprint (2026), [arXiv:2609.10763v1](https://arxiv.org/abs/2609.10763).
7. A. D. Ionescu, *An endpoint estimate for the discrete spherical maximal function*, Proc. Amer. Math. Soc. **132** (2004), no. 5, 1411–1417, [doi:10.1090/S0002-9939-03-07207-1](https://doi.org/10.1090/S0002-9939-03-07207-1).
8. P. M. Knopf, *A variant of Hall's lemma and maximal functions on the unit $n$-sphere*, Ark. Mat. **24** (1986), no. 1, 103–118, [doi:10.1007/BF02384392](https://doi.org/10.1007/BF02384392).
9. P. M. Knopf, *Maximal functions on the unit $n$-sphere*, Pacific J. Math. **129** (1987), no. 1, 77–84, [doi:10.2140/pjm.1987.129.77](https://doi.org/10.2140/pjm.1987.129.77).
10. D. Kosz, M. Mirek, P. Plewa, and B. Wróbel, *Some remarks on dimension-free estimates for the discrete Hardy–Littlewood maximal functions*, Israel J. Math. **254** (2023), no. 1, 1–38, [doi:10.1007/s11856-022-2382-7](https://doi.org/10.1007/s11856-022-2382-7).
11. D. Kosz, J. Niksiński, and B. Wróbel, *Uniform estimates for Delannoy numbers and dimension-free estimates for discrete maximal functions over cross-polytopes*, preprint (2026), [arXiv:2604.15844v1](https://arxiv.org/abs/2604.15844).
12. L. Levine and Y. Peres, *Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile*, Potential Anal. **30** (2009), no. 1, 1–27, [doi:10.1007/s11118-008-9104-6](https://doi.org/10.1007/s11118-008-9104-6).
13. H.-Q. Li, *Remark on “Maximal functions on the unit $n$-sphere” by Peter M. Knopf (1987)*, Pacific J. Math. **263** (2013), no. 1, 253–256, [doi:10.2140/pjm.2013.263.253](https://doi.org/10.2140/pjm.2013.263.253).
14. Á. Magyar, E. M. Stein, and S. Wainger, *Discrete analogues in harmonic analysis: spherical averages*, Ann. of Math. (2) **155** (2002), no. 1, 189–208, [doi:10.2307/3062154](https://doi.org/10.2307/3062154).
15. A. Naor, *Probabilistic clustering of high dimensional norms*, Proc. 28th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2017), SIAM, 2017, pp. 690–709, [doi:10.1137/1.9781611974782.44](https://doi.org/10.1137/1.9781611974782.44).
16. A. Naor and T. Tao, *Random martingales and localization of maximal inequalities*, J. Funct. Anal. **259** (2010), no. 3, 731–779, [doi:10.1016/j.jfa.2009.12.009](https://doi.org/10.1016/j.jfa.2009.12.009).
17. J. Niksiński, *High-dimensional discrete $1$-symmetric convex bodies and dimension-free estimates for maximal functions*, preprint (2026), [arXiv:2608.17302v1](https://arxiv.org/abs/2608.17302).
18. D. Spector and C. B. Stockdale, *The weak-type $(1,1)$ bound for the Hardy–Littlewood maximal function is $O(\sqrt{n}\log n)$*, preprint (2026), [arXiv:2609.05377v2](https://arxiv.org/abs/2609.05377).
19. E. M. Stein, *Topics in Harmonic Analysis Related to the Littlewood–Paley Theory*, Annals of Mathematics Studies, no. 63, Princeton Univ. Press, Princeton, NJ, 1970.
20. E. M. Stein and J.-O. Strömberg, *Behavior of maximal functions in $\mathbb{R}^n$ for large $n$*, Ark. Mat. **21** (1983), no. 2, 259–269, [doi:10.1007/BF02384314](https://doi.org/10.1007/BF02384314).
