# An $O(\sqrt{n}\log n)$ Weak-Type $(1,1)$ Bound and Companion Geometry for Maximal Operators on the Unit Sphere $S^{n-1}$

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Kernel Verification:** `0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`, and `#statement_constants` confirms every theorem in `lean/Statement.lean` uses exclusively Mathlib4 and Lean 4 core declarations (`[Init, Mathlib]`).  
> **Scope & Transparency on Hypotheses:** Proved **unconditionally** in Lean 4 are: (i) the Poisson–Taylor spherical heat kernel properties and harmonic eigenmode reproduction, ambient-Gaussian subordination, two-sided cap/heat pointwise comparison $\mathcal{M}_{S^{n-1}} f \le 2\sqrt{\pi e}\sqrt{n-1}\,\mathcal{H}^*_{S^{n-1}}|f|$ ($n \ge 3$) and $\mathcal{H}^*_{S^{n-1}} f \le \mathcal{M}_{S^{n-1}} f$ ($n \ge 2$), $S^1$/$S^2$ Vitali bounds, and the Stage-2 Gamma/Stirling, Abel–Schur, complex-Gamma Mellin, and global heat supersolution PDE/decay bounds (Theorem 1.1); (ii) the unconditional heat-to-cap weak-$(1,1)$ transfer (Theorem 1.2(a)); (iii) the dimension-free zonal weak-$(1,1)$ bound $\le 4$ on $L^1(S^{n-1}, \sigma)$ across all $n \ge 2$ (Theorem 1.3); (iv) the ambient Euclidean-ball spherical surface bound $< 5.35\,\sigma(S^{n-1})$ and polar $L\log L(S^{n-1}) \to L^{1,\infty}(\mathbb{R}^n)$ factorization for $n \ge 3$ (Theorem 1.4); (v) the Sherman–Morrison metric, coordinate and intrinsic Laplace–Beltrami identities, $(1+O(\delta))$ measure sandwich, and constant-$1$ Euclidean-to-sphere weak-$(1,1)$ and strong-$(p,p)$ transfers $\|\mathcal{M}_{\mathbb{R}^d}\|_{1\to 1,\infty} \le \|\mathcal{M}_{S^d}\|_{1\to 1,\infty}$ and $\|\mathcal{M}_{\mathbb{R}^d}\|_{p\to p} \le \|\mathcal{M}_{S^d}\|_{p\to p}$ (Theorem 1.5(a)–(b)); (vi) complete monotonicity of $\Phi_n(\lambda) = \sqrt{\lambda + ((n-2)/2)^2} - (n-2)/2$, ball-Poisson subordination, and the antipodal-hole cap $L^p$ witness $\ge (1 + \frac{1}{p}(1-\frac{1}{p})^{p-1})^{p^{-1}}$ (Theorem 1.6(a)); and (vii) $\mathbb{R}\mathrm{P}^{n-1}$ cap-pair dichotomy, pointwise $\mathbb{R}\mathrm{P}^{n-1}$ domination, $\mathbb{R}\mathrm{P}^{n-1}$ zonal $\le 4$ bound, normalized geodesic-ball volumes on $\mathbb{C}\mathrm{P}^m$ and $\mathbb{H}\mathrm{P}^m$, general constant-fiber submersion transfer, $N$-fold Erlang unit mass and $< \sqrt{e}$ domination, and micro-windowed Gaussian bounds (Theorem 1.7). By contrast, three families of PDE and external inputs enter as **explicit `Prop` hypotheses** in `lean/Statement.lean` (never as axioms), with complete human-checkable proofs in `paper/sphere-maximal-sqrt-n-log-n.pdf`: (1) in Theorem 1.2(b), `hStage2` (`SphericalStage2Estimates`) packages the $d \ge 3$ high-threshold obstacle open set $\Omega$ ($\sigma(\Omega) \le m_0/\kappa$) and log-time Fourier high-frequency ($|\xi| > 2d$) $L^1$ and low-frequency ($|\xi| \le B$) weighted $L^2$ bounds, proved analytically in §§3–5 of the white paper (with conditional $\mathbb{R}\mathrm{P}^{n-1}$/Hopf/Erlang corollaries under `hStage2` and `HopfSubmersionCapLift` proved in `ProjectiveSpacesAndErlang.lean` and audited in `lean/Audit.lean`); (2) in Theorem 1.5(c), `hBlowup` packages short-time parabolic convergence on $S^d$ (proved in §7.1); and (3) in Theorem 1.6(b), the circular Rising-Sun $S^1$ upper bound (proved in §7.2) and the Euclidean $L^p$ lower bounds of J. Madrid (`arXiv:2609.12440v2`, 2026) and V. Ciccone, M. Hormozi, J. Madrid, J. Niksiński, and B. Wróbel (`arXiv:2610.10247v1`, 2026) enter explicitly.  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (comprehensive MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. Mathematical Context and Main Results

On flat Euclidean space $\mathbb{R}^n$, E. M. Stein and J.-O. Strömberg (*Ark. Mat.* **21** (1983), no. 2, 259–269; cf. E. M. Stein, *Topics in Harmonic Analysis Related to the Littlewood–Paley Theory*, Princeton Univ. Press, 1970) established dimension-free $L^p(\mathbb{R}^n)$ bounds ($1 < p \le \infty$) and an $O(n)$ weak-type $(1,1)$ bound for the centered ball Hardy–Littlewood maximal operator (see also J. Bourgain, *Amer. J. Math.* **108** (1986), 1467–1476; *Israel J. Math.* **203** (2014), 275–293; A. Naor and T. Tao, *J. Funct. Anal.* **259** (2010), 731–779), recently sharpened at $p = 1$ to $O(\sqrt{n}\log n)$ by D. Spector and C. B. Stockdale (`arXiv:2609.05377v2`, 2026) via Newtonian partial balayage (cf. B. Gustafsson and J. Roos, *J. Math. Pures Appl.* (9) **118** (2018), 82–127) and a killed Schrödinger–Abel Mellin square function.

On the unit sphere $S^{n-1} \subset \mathbb{R}^n$ ($n \ge 2$) equipped with standard Hausdorff surface measure $\sigma$, the centered spherical-cap maximal operator $\mathcal{M}_{S^{n-1}}$ averages over closed spherical caps $S(x, r) = \{y \in S^{n-1} : |y - x| \le r\}$ ($0 < r \le 2$). P. M. Knopf (*Ark. Mat.* **24** (1986), no. 1, 103–118) proved a radial harmonic-measure projection variant of Hall's lemma yielding an $O(\sqrt{n})$ weak-type $(1,1)$ bound for the ball-Poisson maximal operator $u^*$, an $O(n^{3/2})$ bound for $\mathcal{M}_{S^{n-1}}$, and a tangent-hyperplane derivation of Stein and Strömberg's $O(n)$ Euclidean ball theorem; subsequently P. M. Knopf (*Pacific J. Math.* **129** (1987), no. 1, 77–84; see also H.-Q. Li, *Pacific J. Math.* **263** (2013), no. 1, 253–256) improved the weak-type $(1,1)$ bound for $\mathcal{M}_{S^{n-1}}$ to $O(n)$ by subordinating the unit-ball Poisson integral to the Laplace–Beltrami heat semigroup $H_t = e^{t\Delta_{S^{n-1}}}$ and integrating by parts against Cesàro ergodic heat averages.

This package combines spherical heat-semigroup subordination with penalized spherical partial balayage and develops seven interconnected results across `lean/` and `paper/sphere-maximal-sqrt-n-log-n.pdf`:

1. **Two-sided cap/heat pointwise comparison and Stage-2 building blocks (`PureHeatKernel.lean`, `AmbientSubordination.lean`, `PointwiseComparison.lean`, `GlobalSupersolution.lean`):**  
   Subordinating the ambient-Gaussian radial-projection kernel $q_\tau(x\cdot y) = \int_0^\infty (4\pi\tau)^{-n/2} e^{-|ry-x|^2/(4\tau)} r^{n-1}\,dr$ to $H_t$ via an annular Trotter–Kato splitting and Newtonian harmonic barrier, and evaluating at $\tau_\theta = \frac{\tan^2\theta}{2(n-1)}$, cancels linear curvature drift across all acute caps $\theta \in (0, \pi/2)$ while ergodic convergence $H_t|f| \to \sigma(S^{n-1})^{-1}\|f\|_{L^1}$ controls obtuse caps $\theta \in [\pi/2, \pi]$, yielding unconditionally for all $n \ge 3$ and $f \in L^1(S^{n-1}, \sigma)$:
   

$$
\mathcal{H}^*_{S^{n-1}} f(x) \le \mathcal{M}_{S^{n-1}} f(x) \le 2\sqrt{\pi e}\,\sqrt{n - 1}\,\mathcal{H}^*_{S^{n-1}}|f|(x).
$$

2. **$O(\log n)$ spherical heat maximal bound and $O(\sqrt{n-1}\log n)$ spherical-cap maximal bound (`AbelAndMellinSynthesis.lean`, §§3–5 of the white paper):**  
   Splitting thresholds at $\frac{4 L_d m_0}{\sigma(S^d)}$ ($d = n - 1 \ge 3$, $L_d = \log(2ed)$) ensures $\sigma(\Omega) = m_0/\kappa < \frac{1}{2}\sigma(S^d)$ on high thresholds, unlocking a self-contained $L^p$-penalized obstacle construction without external free-boundary regularity theorems, a sub-hemispherical Dirichlet Poincaré gap $\lambda_1(-\Delta_{\Omega, S^d}) \ge \frac{d}{2}$, favorable constant-mode sign cancellation $\lim_{s\to 0^+} E_N(s) = +\frac{m_0^2}{\sigma(S^d)} \ge 0$ in the zero-layer Abel energy identity, and a Davies complex-sector contour shift powered by the global supersolution $W_d(\cos\theta, t)$ that cancels $\Gamma(d/2+1)$ against $\sigma(S^d)^{-1}$. Under the explicit Stage-2 interface `hStage2` in Lean (proved analytically in §§3–5), this yields $\|\mathcal{H}^*_{S^{n-1}} f\|_{L^{1,\infty}} \le C_0 \log n\,\|f\|_{L^1}$ and $\|\mathcal{M}_{S^{n-1}} f\|_{L^{1,\infty}} \le C\sqrt{n-1}\log n\,\|f\|_{L^1}$ across all $n \ge 2$. Positive Ricci curvature $\operatorname{Ric}_{S^{n-1}} = (n-2)g$ further extinguishes the absorbed-heat collar identically for $t \ge \frac{\log(2n)}{n-1}$ (§5.2).

3. **Unconditional dimension-free weak-$(1,1)$ bound $\le 4$ on pole-zonal functions (`ZonalMaximalBound.lean`):**  
   For every $n \ge 2$, every pole $p \in S^{n-1}$, and every $p$-zonal $f \in L^1(S^{n-1}, \sigma)$, enclosing each chordal cap $B(\xi_0, t)$ inside a meridian sector-band $D$ whose colatitude fibers $[a(\alpha), b(\alpha)]$ all contain $\theta_0$ (via an equal-radius shifted tangent cap $S(\xi_{\mathrm{tan}}, t)$ on sub-polar acute caps so $D \subseteq S(\xi_{\mathrm{tan}}, t) \cup S(\xi_0, t)$ and $\sigma(D) \le 2\sigma(S(\xi_0, t))$) dominates $\mathcal{M}_{S^{n-1}} f(\xi_0)$ by $2$ times the 1D weighted interval maximal operator on $([0, \pi], \sin^{n-2}\theta\,d\theta)$, where Besicovitch two-chain interval selection gives weak-$(1,1)$ constant $2$, proving unconditionally $\|\mathcal{H}^*_{S^{n-1}} f\|_{L^{1,\infty}} \le \|\mathcal{M}_{S^{n-1}} f\|_{L^{1,\infty}} \le 4\|f\|_{L^1}$.

4. **Unconditional ambient sphere surface bound $< 5.35$ and polar $L\log L$ factorization (`PolarAmbientSphere.lean`):**  
   For all $n \ge 3$, the ambient Euclidean-ball maximal function of $\sigma$ on $\mathbb{R}^n$ satisfies $b\,\mathrm{vol}(\{\mathcal{M}^{(n)}\sigma > b\}) \le \frac{535}{100}\,\sigma(S^{n-1})$, and polar integration in $\mathbb{R}^n \setminus \{0\} \cong (0, \infty) \times S^{n-1}$ yields $a\,\mathrm{vol}(\{\mathcal{M}^{(n)}(f\,d\sigma) > a\}) \le \frac{535}{100}\int_{S^{n-1}} \mathcal{M}_{S^{n-1}} f\,d\sigma$.

5. **Orthogonal-graph Sherman–Morrison geometry and constant-$1$ Euclidean transfers (`TangentPlaneTransfer.lean`):**  
   In the orthogonal-graph chart $\Phi(w) = (\sqrt{1 - |w|^2}, w)$ on $B_{\mathbb{R}^d}(0, 1)$ (cf. Knopf 1986, pp. 116–118), we formalize unconditionally $g_{ij}(w) = \delta_{ij} + \frac{w_i w_j}{1-|w|^2}$, $g^{ij}(w) = \delta_{ij} - w_i w_j$, $\det g(w) = (1 - |w|^2)^{-1}$, the coordinate and intrinsic Laplace–Beltrami formulas $\Delta_{S^d}(h\circ\Phi^{-1})(\Phi(w)) = \Delta_{\mathbb{R}^d} h(w) - \sum_{i,j} w_i w_j\partial_i\partial_j h(w) - d\sum_j w_j\partial_j h(w)$, the $(1+O(\delta))$ Hausdorff measure sandwich, and the unconditional constant-$1$ norm inequalities $\|\mathcal{M}_{\mathbb{R}^d}\|_{1\to 1,\infty} \le \|\mathcal{M}_{S^d}\|_{1\to 1,\infty}$ and $\|\mathcal{M}_{\mathbb{R}^d}\|_{p\to p} \le \|\mathcal{M}_{S^d}\|_{p\to p}$ (plus heat weak-$(1,1)$ transfer under `hBlowup`).

6. **Shifted Bernstein subordination, antipodal-hole witness, and spherical $L^p$ norm dichotomy (`SphericalLpDichotomy.lean`):**  
   Unconditionally, $\Phi_n(\lambda) = \sqrt{\lambda + ((n-2)/2)^2} - (n-2)/2$ satisfies $\Phi_n(\ell(\ell+n-2)) = \ell$ and $(-1)^{k-1}\Phi_n^{(k)}(\lambda) > 0$, subordinating the unit-ball Poisson integral directly to $e^{t\Delta_{S^{n-1}}}$, while the cap $A_p$ of measure $(1 - 1/p)\sigma(S^{n-1})$ yields the dimension-free lower bound $\|\mathcal{M}_{S^{n-1}}\|_{p\to p} \ge (1 + \frac{1}{p}(1-\frac{1}{p})^{p-1})^{1/p} > 1$ ($= \frac{\sqrt{5}}{2}$ at $p = 2$). Combined with the circular Rising-Sun $S^1$ bound and the Euclidean $L^p$ lower bounds of Madrid (2026) and Ciccone–Hormozi–Madrid–Niksiński–Wróbel (2026), this yields $\|\mathcal{M}_{S^1}\|_{p\to p} = p'$ versus $\|\mathcal{M}_{S^{n-1}}\|_{p\to p} > p'$ for all $n \ge 3$.

7. **Compact rank-one symmetric spaces and $N$-fold Erlang bounds (`ProjectiveSpacesAndErlang.lean`):**  
   Unconditionally establishes the $\sqrt{2}$ antipodal cap-pair dichotomy and zonal $\le 4$ bound on $\mathbb{R}\mathrm{P}^{n-1}$, normalized geodesic-ball volume formulas on $\mathbb{C}\mathrm{P}^m$ and $\mathbb{H}\mathrm{P}^m$, general constant-fiber submersion weak-$(1,1)$ transfer, $N$-fold Erlang density unit mass with constant-$1 < \sqrt{e}$ heat domination $\mathcal{E}^*_N f \le \mathcal{H}^*_{S^{n-1}} f < \sqrt{e}\,\mathcal{H}^*_{S^{n-1}} f$, and micro-windowed Euclidean Gaussian bounds $(1 + \frac{1}{nN})^{nN/2} < \sqrt{e}$, $(1 + \frac{2}{nN})^{nN/4} < \sqrt{e}$, and $(1 + \frac{2}{nN})^{nN/2} < e$ across all $n, N \ge 1$.

---

## 2. Structural Mechanisms

- **Drift cancellation at $\tau_\theta = \frac{\tan^2\theta}{2(n-1)}$:** Expanding $r = \sec\theta + s$ ($s \ge 0$) in $q_{\tau_\theta}(\cos\theta)$ cancels $\pm(n-1)s\cos\theta$ identically, replacing exponential Cheeger–Yau volume loss on positively curved $S^{n-1}$ by a polynomial $\sqrt{n-1}$ factor across all acute caps $\theta \in (0, \pi/2)$.
- **Zero-mode sign cancellation and log-derivative Mellin transfer:** On compact $S^d$, $\lim_{s\to 0^+} A_s^N = \Pi_0 \ne 0$ contributes $+\frac{m_0^2}{\sigma(S^d)} \ge 0$ with a favorable minus sign in the zero-layer energy identity, while $\partial_v(H_{e^v}\eta)$ annihilates constants identically on low Mellin frequencies.
- **Global spherical heat supersolution $W_d(\cos\theta, t)$:** Because $M_d'/M_d = -d\beta_d$ and $-\beta_d' = 2\beta_d^2 + d\beta_d$ for $\beta_d(t) = \frac{d}{2(e^{dt}-1)}$, both the $(1-\cos\theta)^0$ and $(1-\cos\theta)^1$ terms in $(\partial_t - \Delta_{S^d})W_d$ vanish identically, leaving $\beta_d(t)^2(1-\cos\theta)^2 W_d \ge 0$ globally for all $t > 0$ and $\theta \in [0, \pi]$.
- **Shifted tangent-cap sector enclosure and 1D two-chain selection for pole-zonal functions:** Enclosing each cap $B(\xi_0, t)$ inside a meridian sector-band $D \subseteq S(\xi_{\mathrm{tan}}, t) \cup S(\xi_0, t)$ of area $\sigma(D) \le 2\sigma(S(\xi_0, t))$ whose colatitude fibers all contain $\theta_0$ reduces zonal spherical cap averages to 1D intervals on $[0, \pi]$ with dimension-free overlap multiplicity $\le 2$, yielding $2 \times 2 = 4$.

---

## 3. One-to-One Concordance: README, White Paper, and `lean/Statement.lean`

| Result | White Paper | Plain Mathlib4 Theorem (`lean/Statement.lean`) | Scope |
|---|---|---|---|
| Poisson–Taylor heat kernel properties & harmonic eigenmodes | Theorem 1.1(a) | `SphericalMaximalStatements.pure_spherical_heat_kernel_properties` | Unconditional |
| Ambient-Gaussian subordination, cap/heat comparison & $S^1, S^2$ Vitali | Theorem 1.1(b) | `SphericalMaximalStatements.spherical_pointwise_cap_to_heat_and_vitali` | Unconditional |
| Gamma/Stirling, Abel–Schur, Mellin & global supersolution bounds | Theorem 1.1(c) | `SphericalMaximalStatements.abel_schur_mellin_and_supersolution_bounds` | Unconditional |
| Operator-norm transfer $\mathcal{H}^*_{S^{n-1}} = O(\log n) \implies \mathcal{M}_{S^{n-1}} = O(\sqrt{n-1}\log n)$ | Theorem 1.2(a) | `SphericalMaximalStatements.heat_to_cap_weak_one_one_transfer` | Unconditional |
| Stage-2 dyadic synthesis $\mathcal{H}^*_{S^{n-1}} = O(\log n)$ & $\mathcal{M}_{S^{n-1}} = O(\sqrt{n-1}\log n)$ | Theorem 1.2(b) | `SphericalMaximalStatements.spherical_heat_and_cap_maximal_of_stage2` | Explicit `hStage2` |
| Dimension-free weak-$(1,1)$ bound $\le 4$ on pole-zonal functions ($n \ge 2$) | Theorem 1.3 | `SphericalMaximalStatements.zonal_spherical_cap_and_heat_weak_le_four` | Unconditional |
| Ambient sphere surface bound $< 5.35$ & polar $L\log L$ factorization ($n \ge 3$) | Theorem 1.4 | `SphericalMaximalStatements.ambient_sphere_surface_and_polar_factorization` | Unconditional |
| Orthogonal-graph Sherman–Morrison metric, Laplace–Beltrami & measure sandwich | Theorem 1.5(a) | `SphericalMaximalStatements.orthogonal_graph_metric_and_laplace_beltrami` | Unconditional |
| Constant-$1$ Euclidean-to-sphere weak-$(1,1)$ and strong-$(p,p)$ cap transfers | Theorem 1.5(b) | `SphericalMaximalStatements.euclidean_to_spherical_weakL1_and_Lp_transfer` | Unconditional |
| Constant-$1$ Euclidean-to-sphere heat weak-$(1,1)$ transfer | Theorem 1.5(c) | `SphericalMaximalStatements.euclidean_to_spherical_heat_weakL1_transfer` | Explicit `hBlowup` |
| Shifted Bernstein $\Phi_n$, ball-Poisson subordination & antipodal $L^p$ witness | Theorem 1.6(a) | `SphericalMaximalStatements.shifted_bernstein_and_antipodal_cap_Lp_witness` | Unconditional |
| Spherical $L^p$ norm dichotomy ($= p'$ on $S^1$ vs. $> p'$ for $n \ge 3$) | Theorem 1.6(b) | `SphericalMaximalStatements.spherical_Lp_norm_dichotomy` | Explicit $L^p$ hyp. |
| $\mathbb{R}\mathrm{P}^{n-1}$ cap dichotomy, zonal $\le 4$, $\mathbb{C}\mathrm{P}^m$/$\mathbb{H}\mathrm{P}^m$ volumes & submersion transfer | Theorem 1.7(a) | `SphericalMaximalStatements.real_and_hopf_projective_maximal_bounds` | Unconditional |
| $N$-fold Erlang unit mass, $< \sqrt{e}$ heat bound & windowed Gaussian bounds | Theorem 1.7(b) | `SphericalMaximalStatements.erlang_maximal_and_windowed_gaussian_bounds` | Unconditional |

---

## 4. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Scope and hypothesis disclosure, mathematical overview, concordance, and build instructions |
| `paper/sphere-maximal-sqrt-n-log-n.pdf` | Self-contained 16-page mathematical white paper (compiled from `.tex`) |
| `lean/Statement.lean` | All 14 headline theorems stated purely in Mathlib4 and Lean 4 core types |
| `lean/*.lean` | Modular Lean 4 proofs (`PureHeatKernel.lean`, `AmbientSubordination.lean`, `PointwiseComparison.lean`, `GlobalSupersolution.lean`, `AbelAndMellinSynthesis.lean`, `ZonalMaximalBound.lean`, `PolarAmbientSphere.lean`, `TangentPlaneTransfer.lean`, `SphericalLpDichotomy.lean`, `ProjectiveSpacesAndErlang.lean`, and supporting modules) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit across 27 declarations |
| `sphere-maximal-sqrt-n-log-n-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_sphere_maximal.py` | Fast (`~0.4s`) stdlib-only numerical & quadrature verification script (`python3 -I`) |
| `VERIFICATION.md` | Cold out-of-tree rebuild log, SHA-256 digest, axiom audit table, and check outputs |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip sphere-maximal-sqrt-n-log-n-lean.zip -d /tmp/verify-sphere-maximal-sqrt-n-log-n
(cd /tmp/verify-sphere-maximal-sqrt-n-log-n/sphere-maximal-sqrt-n-log-n-lean && lake build)
python3 -I checks/verify_sphere_maximal.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for all 14 headline statements and 13 core library theorems directly to standard output.)*

---

## References

1. D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*, Grundlehren der mathematischen Wissenschaften, vol. 348, Springer, Cham, 2014, [doi:10.1007/978-3-319-00227-9](https://doi.org/10.1007/978-3-319-00227-9).
2. J. Bourgain, *On high dimensional maximal functions associated to convex bodies*, Amer. J. Math. **108** (1986), no. 6, 1467–1476, [doi:10.2307/2374532](https://doi.org/10.2307/2374532).
3. J. Bourgain, *On the Hardy–Littlewood maximal function for the cube*, Israel J. Math. **203** (2014), 275–293, [arXiv:1212.2661v1](https://arxiv.org/abs/1212.2661), [doi:10.1007/s11856-014-1081-y](https://doi.org/10.1007/s11856-014-1081-y).
4. V. Ciccone, M. Hormozi, J. Madrid, J. Niksiński, and B. Wróbel, *On $L^p$ norms of maximal operators*, preprint (2026), [arXiv:2610.10247v1](https://arxiv.org/abs/2610.10247).
5. V. Ciccone and B. Wróbel, *High-dimensional limits and extremizers for maximal functions associated with log-concave densities*, preprint (2026), [arXiv:2607.06041v1](https://arxiv.org/abs/2607.06041).
6. B. Gustafsson and J. Roos, *Partial balayage on Riemannian manifolds*, J. Math. Pures Appl. (9) **118** (2018), 82–127, [doi:10.1016/j.matpur.2017.07.013](https://doi.org/10.1016/j.matpur.2017.07.013).
7. P. M. Knopf, *Weak-type multipliers*, Studia Math. **67** (1980), no. 1, 73–84, [doi:10.4064/sm-67-1-73-84](https://doi.org/10.4064/sm-67-1-73-84).
8. P. M. Knopf, *A variant of Hall's lemma and maximal functions on the unit $n$-sphere*, Ark. Mat. **24** (1986), no. 1, 103–118, [doi:10.1007/BF02384392](https://doi.org/10.1007/BF02384392).
9. P. M. Knopf, *Maximal functions on the unit $n$-sphere*, Pacific J. Math. **129** (1987), no. 1, 77–84, [doi:10.2140/pjm.1987.129.77](https://doi.org/10.2140/pjm.1987.129.77).
10. H.-Q. Li, *Remark on “Maximal functions on the unit $n$-sphere” by Peter M. Knopf (1987)*, Pacific J. Math. **263** (2013), no. 1, 253–256, [doi:10.2140/pjm.2013.263.253](https://doi.org/10.2140/pjm.2013.263.253).
11. J. Madrid, *The norm of the centered Hardy–Littlewood maximal operator*, preprint (2026), [arXiv:2609.12440v2](https://arxiv.org/abs/2609.12440).
12. A. Naor and T. Tao, *Random martingales and localization of maximal inequalities*, J. Funct. Anal. **259** (2010), no. 3, 731–779, [doi:10.1016/j.jfa.2009.12.009](https://doi.org/10.1016/j.jfa.2009.12.009).
13. D. Spector and C. B. Stockdale, *The weak-type $(1,1)$ bound for the Hardy–Littlewood maximal function is $O(\sqrt{n}\log n)$*, preprint (2026), [arXiv:2609.05377v2](https://arxiv.org/abs/2609.05377).
14. E. M. Stein, *Topics in Harmonic Analysis Related to the Littlewood–Paley Theory*, Annals of Mathematics Studies, no. 63, Princeton Univ. Press, Princeton, NJ, 1970.
15. E. M. Stein and J.-O. Strömberg, *Behavior of maximal functions in $\mathbb{R}^n$ for large $n$*, Ark. Mat. **21** (1983), no. 2, 259–269, [doi:10.1007/BF02384314](https://doi.org/10.1007/BF02384314).
