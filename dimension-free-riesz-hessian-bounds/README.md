# Dimension-Free Weak-Type $(1,1)$ Bounds for Bakry–Émery Riesz, Hessian, Constant-Drift, Dunkl, and Subordinated Semigroup Operators

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Kernel Verification:** `0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`, and `#statement_constants` confirms every theorem in `lean/Statement.lean` uses only Mathlib4 and Lean 4 core declarations.  
> **Scope & Transparency on Hypotheses:** For the concrete 1D operators $T_H$ on $(0, \infty)$ and $\mathcal{H}_v^{(1)}$ on $(\mathbb{R}, e^{2vx}dx)$ ($v \ne 0$) in Theorem 1.4, both the operator-level weak-type $(1,1)$ upper bound $\le 1/\log 2$ and matching lower bound $\ge 1/\log 2$ over $\mathbb{R}$ and $\mathbb{C}$ are formalized unconditionally on `MeasureTheory.Integrable`, as are the calculus, symbol, Bellman, Mehler-exponent, and Kummer identities in Theorems 1.2(a), 1.3(a), 1.4(a)–(b), 1.6(a),(c), and 1.7(a)–(b). By contrast, no manifold Riesz transform, higher-dimensional Hessian, Dunkl–Schrödinger operator, spherical Laplacian, or general Markovian semigroup is constructed in Lean: Theorems 1.1, 1.2(b)–(d), 1.3(b), 1.5, 1.6(b), and 1.7(c) take their PDE and operator analytic inputs as explicit hypotheses in `lean/Statement.lean`—namely signed partial-balayage existence and exterior locality (`hμp…hloc`, `hbal_r/re/im`), $L^2$ contractivity (`hT_L2`, `hL2`), integrated Bochner and resolvent contractions (`hbochner`, `hres`), four-quadrant bounds (`hquad`, `hquad_c`), reflected-orbit amplification $\nu_k(\Omega^\sharp) \le (M_k + 1)\nu_k(\Omega)$, exact finite-$n$ eigenmodes (`heig`), and the Hopf–Dunford–Schwartz maximal weak-$(1,1)$ bound (`hM_weak`, with improper integration by parts formalized on bounded continuous trajectories and $P_*$ via the Cesàro integral).  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (comprehensive MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. Mathematical Context and Main Results

On Euclidean spaces, weighted Riemannian manifolds, Gaussian spaces, and reflection geometries, Riesz transforms and second-order Riesz–Hessian operators satisfy dimension-free $L^p$ bounds ($1 < p < \infty$) (E. M. Stein, *Bull. Amer. Math. Soc.* **9** (1983), 71–73; D. Bakry, *Séminaire de Probabilités XXI* (1987), 137–172; P.-A. Meyer (1984); G. Pisier (1988)). At the endpoint $p = 1$, classical Calderón–Zygmund decompositions encounter exponential cube-doubling growth in high dimension (cf. E. M. Stein and J.-O. Strömberg, *Ark. Mat.* **21** (1983), 259–269).

Variational partial-balayage (obstacle-problem) methods bypass metric doubling for Riesz and Hessian singular integrals (Y. Ouyang, D. Spector, and C. B. Stockdale, *A dimension-free weak-type $(1,1)$ bound for the vector Riesz transform on $\mathbb{R}^n$*, `arXiv:2608.18068v1`, 2026; Y. Lin, *Two partial balayage principles for weak-type estimates*, 2026; R. Chen, R. Jiang, B. Li, and H.-Q. Li, `arXiv:2609.23503v1`, 2026; F. Chen, S. Chewi, J. Lu, and M. S. Zhang, `arXiv:2609.32851v1`, 2026; C. E. Gutiérrez and J. Manfredi, `arXiv:2610.26478v2`, 2026; S. Mukherjee, `arXiv:2609.21458v2` and `arXiv:2609.08492v1`, 2026). This package provides written proofs and Lean 4 formalizations across five themes:

1. **Abstract real $\le 2$, complex $\le \frac{8}{\pi}$, and joint order-2 Hessian-gradient deductions (`ObstacleWeakOneOne.lean`, `ComplexEightOverPi.lean`):**  
   On complete Riemannian manifolds and on Dirichlet spaces with local calculus (covering weighted manifolds), R. Chen, R. Jiang, B. Li, and H.-Q. Li (`arXiv:2609.23503v1`, Theorems 1.1 and 5.1) proved the real order-1 Riesz weak-type $(1,1)$ bound $\le 2$, while C. E. Gutiérrez and J. Manfredi (`arXiv:2610.26478v2`, Remark 5.2 and Corollary 5.5) introduced the $\frac{8}{\pi}$ phase-averaging constant and the probability-space mean-sensitive refinement $2\|f\|_{L^1(\mu)} - (\int f\,d\mu)^2/\lambda$. Under explicit signed partial-balayage, integrated Bochner ($c \ge 0$), and four-quadrant hypotheses on arbitrary measure spaces $(X, \mu)$, Theorems 1.1 and 1.2 isolate these deductions and extend them to the order-2 joint Hessian-gradient modulus $\sqrt{\|\mathrm{Hess}\,u\|^2 + c\|\mathrm{Grad}\,u\|^2}$.

2. **Constant-drift calculus identities and conditional order-2 Hessian bounds (`ConstantDriftOrder2Hessian.lean`):**  
   On $(\mathbb{R}^n, e^{2\langle v, x\rangle}dx)$ with $L_v u = \Delta u + 2\langle v, \nabla u\rangle$, Theorem 1.3(a) proves unconditionally that $\nabla^2(2\langle v, x\rangle) \equiv 0$, $-e^{\langle v, x\rangle}L_v(e^{-\langle v, \cdot\rangle}h) = (-\Delta + \|v\|^2)h$, the conjugated Hilbert–Schmidt symbol equals $(\|\xi\|^2 + \|v\|^2)^2$, and the 1D multiplier ($v_1 \ne 0$) is the unimodular Blaschke factor $\frac{v_1 - i\xi_1}{v_1 + i\xi_1}$. Under explicit $L^2(\mu_v)$ contractivity and order-2 partial-balayage / locality hypotheses (`hbal_r`, `hbal_re`, `hbal_im`), Theorem 1.3(b) derives the weak-$(1,1)$ bounds $\le 2$ (real) and $\le \frac{8}{\pi}$ (complex).

3. **Unconditional exact constant $\frac{1}{\log 2} > \sqrt{2}$ for the 1D constant-drift Hessian (`DriftBellmanAndSubordinatedPoisson.lean`):**  
   Whereas the unweighted 1D operator $\frac{d^2}{dx^2}(-\frac{d^2}{dx^2})^{-1} = -\mathrm{Id}$ has norm $1$ and the 2D Euclidean Hessian $\nabla^2(-\Delta)^{-1}$ has sharp real constant $\sqrt{2} \approx 1.41421356$ (deduced by Y. Lin, 2026, Corollary A.1, from the Burkholder-quasiconvexity bounds of A. Guerra, `arXiv:2608.23388v1`, Theorem 1.1 and Corollary 1.2), Theorem 1.4 proves unconditionally in Lean 4 that for **every nonzero drift $v \ne 0$** ($v > 0$ via $u = e^{2vx}$ and $v < 0$ via $x \mapsto -x$ reflection), the exact weak-$(1,1)$ operator norm of $\mathcal{H}_v^{(1)}$ over **both** $\mathbb{R}$ and $\mathbb{C}$ is
   

$$
\bigl\|\mathcal{H}_v^{(1)}\bigr\|_{L^1(\mu_v;\,\mathbb{R}) \to L^{1,\infty}(\mu_v)} = \bigl\|\mathcal{H}_v^{(1)}\bigr\|_{L^1(\mu_v;\,\mathbb{C}) \to L^{1,\infty}(\mu_v)} = \frac{1}{\log 2} \approx 1.44269504 > \frac{10}{7} > \sqrt{2}.
$$

4. **Conditional Dunkl–Schrödinger halving and spherical-to-OU scalar/Mehler analysis (`DunklOrnsteinUhlenbeckAndPoincareLimit.lean`):**  
   Under explicit $L^2(\nu_k)$ contractivity, reflected-orbit signed balayage (`hbal_r`), and four-quadrant (`hquad_c`) hypotheses, Theorem 1.5 derives the bounds $M_k + 2$ (real) and $\frac{4}{\pi}(M_k + 2)$ (complex) (halving the Duhamel bound $2(M_k + 2)$). Theorem 1.6 proves scalar convergence of the rescaled spherical heat multiplier $\exp(-t k(n-2+k)/n) \to e^{-tk}$ (matching the radial harmonic extension factor $r^k$ at $r = e^{-t}$ on $S^{n-1}$ in P. M. Knopf, *Ark. Mat.* **24** (1986), eq. (1), p. 105), an abstract normed-space finite-chaos approximation lemma under exact eigenmodes `heig` (which holds literally for radial harmonic extension at $r = e^{-t}$, whereas spherical heat operators have $n$-dependent eigenvalues $e^{-t\lambda_{j,n}}$), an elementary arithmetic comparison $2\sqrt{2} + 1 < \sqrt{n - 1}$ ($n \ge 16$) for Arcozzi's degree-1 multiplier (*Ark. Mat.* **36** (1998), eq. (36), p. 214), Epperson's $p = 1$ holomorphy angle collapse $\varphi_1 = 0$, and the exact Gaussian completion-of-squares formula and super-Gaussian divergence of the integrated $L^1(\gamma_n)$ norm of the off-real Mehler kernel.

5. **Subordinated Poisson variation constant $C_{1/2} \in (1.141831, 1.141832)$ (`DriftBellmanAndSubordinatedPoisson.lean`):**  
   Integrating against Cesàro ergodic averages by parts to bound a subordinated maximal operator with factor $\int_0^\infty s|\varphi'(s)|\,ds$ builds on classical semigroup subordination (E. M. Stein, *Topics in Harmonic Analysis Related to the Littlewood–Paley Theory*, Princeton Univ. Press, 1970, Ch. III), P. M. Knopf (*Pacific J. Math.* **129** (1987), Lemma 2, p. 80 & Lemma 3, eqs. (14)–(18), pp. 81–82; see also H.-Q. Li, *Pacific J. Math.* **263** (2013), 253–256), and M. Junge and Q. Xu (*J. Amer. Math. Soc.* **20** (2007), Corollary 4.6, proof p. 408; Remark 4.7, p. 408). What is proved here (Theorem 1.7) is the exact closed-form evaluation of $C_{1/2}$ for the Lévy $\frac{1}{2}$-stable density $\psi_{1/2}(s) = \frac{1}{2\sqrt{\pi}} s^{-3/2} e^{-1/(4s)}$ together with its certified six-decimal Kummer rational bracket (plus the Lean 4 formalization of improper integration by parts on bounded continuous trajectories and the weak-$(1,1)$ bound for the Cesàro-defined maximal operator under `hM_weak`):
   

$$
C_{1/2} = \int_0^\infty s\,\bigl|\psi_{1/2}'(s)\bigr|\,ds = 1 - 2\operatorname{erfc}\bigl(\sqrt{3/2}\bigr) + \sqrt{\frac{6}{\pi}}\,e^{-3/2} \in \left(\frac{1{,}141{,}831}{1{,}000{,}000},\, \frac{1{,}141{,}832}{1{,}000{,}000}\right).
$$

---

## 2. Structural Mechanisms

- **Signed clamping at full height keeps $2$ instead of $4$:** Splitting $f = f^+ - f^-$ at threshold $\lambda/2$ loses a factor of $2$; clamping $f^+$ and $f^-$ separately at height $\lambda$ drops $-2\mu_+\mu_- \le 0$ in $(\mu_+ - \mu_-)^2 \le \lambda(\mu_+ + \mu_-)$, keeping $1 + 1 = 2$.
- **Four-quadrant clamping + $U(1)$ phase averaging gives $\frac{8}{\pi}$:** Simultaneous four-quadrant clamping gives $2\int(|\operatorname{Re} f| + |\operatorname{Im} f|)\,d\mu \le 2\sqrt{2}\|f\|_{L^1}$; averaging over $f \mapsto e^{i\theta}f$ replaces $\sqrt{2}$ by $\frac{1}{2\pi}\int_0^{2\pi}(|\cos\theta| + |\sin\theta|)\,d\theta = \frac{4}{\pi}$, yielding $\frac{8}{\pi}$ (Gutiérrez–Manfredi, Remark 5.2).
- **Nonzero 1D drift jumps from $1$ to $\frac{1}{\log 2} > \sqrt{2}$:** At $v = 0$, $\mathcal{H}_0^{(1)} = -\mathrm{Id}$ has norm $1$, whereas for every $v \ne 0$ ($v > 0$ via $u = e^{2vx}$, $v < 0$ via $x \mapsto -x$ reflection to $-v > 0$), $\mathcal{H}_v^{(1)}$ is conjugate to Hardy-minus-identity $(T_H h)(u) = -h(u) + \frac{1}{u}\int_0^u h(s)\,ds$ of exact norm $\frac{1}{\log 2}$ over both $\mathbb{R}$ and $\mathbb{C}$.
- **Single sign change of $\psi_{1/2}'$ at $s_* = \frac{1}{6}$:** Because $\psi_{1/2}'(s) = \frac{1 - 6s}{4s^2}\psi_{1/2}(s)$ changes sign at $s_* = \frac{1}{6}$, $\int_0^\infty (-s\psi_{1/2}'(s))\,ds = 1$ becomes $\int_0^\infty s|\psi_{1/2}'(s)|\,ds = C_{1/2} \approx 1.14183163$.

---

## 3. Proof Highlights for the Unconditional Concrete Constants

1. **Closed-form $C^1$ radial Bellman function $\psi$ and $L^1$ density passage (`DriftBellmanAndSubordinatedPoisson.lean`):**  
   In logarithmic coordinates $u = e^t$, setting $m(t) = e^{-t}\int_0^{e^t} h(s)\,ds$ turns $-(T_H h)(e^t) = m'(t)$ and $h(e^t) = m(t) + m'(t)$ into an ODE control inequality. Requiring zero Bellman slack along $s_\parallel = -1, s_\perp = 0$ on $(r_0, 1)$ with $C^1$ pasting at both free boundaries pins down $r_0 = 1 - \log 2$, $C = \frac{1}{\log 2}$, and
   

$$
\psi(r) = \begin{cases} 0, & r \le 1 - \log 2, \\ \dfrac{2e^{r-1} - r}{\log 2} - 1, & 1 - \log 2 < r < 1, \\ \dfrac{r}{\log 2} - 1, & r \ge 1. \end{cases}
$$

   Approximating $h \in L^1((0,\infty); \mathbb{C})$ by compactly supported continuous functions cut off on $(-\infty, \delta_k]$, exhausting $(0,\infty)$ by $(0, B]$, and passing to an a.e.-convergent subsequence yields the unconditional operator-level upper bound on $L^1$, while $h_{M,\varepsilon}(u) = \frac{M}{\varepsilon}\mathbf{1}_{(0,\varepsilon)}(u) + (M - 1 - \log u)\mathbf{1}_{(1, 2e^{M-1})}(u)$ proves the matching lower bound over $\mathbb{R}$ and $\mathbb{C}$.

2. **Degree-12 Kummer polynomial enclosure for $C_{1/2}$ (`DriftBellmanAndSubordinatedPoisson.lean`):**  
   Splitting $(0, \infty)$ at $s_* = \frac{1}{6}$ via $(s\psi_{1/2}(s) + \operatorname{erf}(\frac{1}{2\sqrt{s}}))' = s\psi_{1/2}'(s)$ expresses $C_{1/2}$ through $\int_0^{\sqrt{3/2}} e^{-x^2}\,dx$, which is bracketed to six decimals in pure rational arithmetic via $\frac{d}{dx}(e^{-x^2}\sum_{k=0}^{12} c_k x^{2k+1}) = e^{-x^2}(1 - 2c_{12}x^{26})$ ($c_k = \frac{2^k}{(2k+1)!!} \in \mathbb{Q}$).

---

## 4. One-to-One Concordance: README, White Paper, and `lean/Statement.lean`

| Result | White Paper | Plain Mathlib4 Theorem (`lean/Statement.lean`) | Scope |
|---|---|---|---|
| Abstract real partial-balayage $\le 2$ & Fatou limit | Theorem 1.1(a) | `RieszHessianStatements.real_tikhonov_riesz_weak_one_one_le_two` | Explicit hyp. |
| Abstract order-2 joint Hessian-gradient real bound $\le 2$ | Theorem 1.1(b) | `RieszHessianStatements.bochner_hessian_grad_real_weak_one_one_le_two` | Explicit hyp. |
| $U(1)$ phase integral $= \frac{8}{\pi}$ & benchmark hierarchy | Theorem 1.2(a) | `RieszHessianStatements.u1_phase_integral_eight_over_pi_identities` | Unconditional |
| Abstract non-$\sigma$-finite complex $\frac{8}{\pi}$ upgrade | Theorem 1.2(b) | `RieszHessianStatements.universal_complex_eight_over_pi_weak_bound` | Explicit hyp. |
| Conditional complex order-2 joint Hessian-gradient $\frac{8}{\pi}$ | Theorem 1.2(c) | `RieszHessianStatements.bochner_hessian_grad_complex_eight_over_pi` | Explicit hyp. |
| Conditional mean-sensitive probability bound | Theorem 1.2(d) | `RieszHessianStatements.mean_sensitive_probability_weak_one_one` | Explicit hyp. |
| Constant-drift flatness, ground-state conjugation & Blaschke | Theorem 1.3(a) | `RieszHessianStatements.constant_drift_hessian_flatness_and_isometry_symbol` | Unconditional |
| Conditional constant-drift order-2 Hessian $\le 2, \frac{8}{\pi}$ | Theorem 1.3(b) | `RieszHessianStatements.constant_drift_order2_real_and_complex_weak_bounds` | Explicit hyp. |
| $C^1$ Bellman $\psi$, derivative bounds & $\frac{1}{\log 2} > \sqrt{2}$ | Theorem 1.4(a) | `RieszHessianStatements.drift_bellman_pointwise_and_sqrt_two_lt_inv_log_two` | Unconditional |
| Integral $\frac{1}{\log 2}$ Bellman bound over $\mathbb{R}$ and $\mathbb{C}$ | Theorem 1.4(b) | `RieszHessianStatements.drift_bellman_integral_real_and_complex_upper_bound` | Unconditional |
| Unconditional operator upper bound $\le \frac{1}{\log 2}$ ($v \ne 0$, $\mathbb{R},\mathbb{C}$) | Theorem 1.4(c) | `RieszHessianStatements.hardy_minus_id_and_drift_hessian_weak_upper_bound_inv_log_two` | Unconditional |
| Unconditional matching lower bound $\ge \frac{1}{\log 2}$ ($v \ne 0$, $\mathbb{R},\mathbb{C}$) | Theorem 1.4(d) | `RieszHessianStatements.hardy_minus_id_and_drift_hessian_weak_lower_bound_inv_log_two` | Unconditional |
| Conditional Dunkl–Schrödinger halving $M_k + 2$ & $\frac{4}{\pi}(M_k + 2)$ | Theorem 1.5 | `RieszHessianStatements.dunkl_schrodinger_real_and_complex_halving` | Explicit hyp. |
| Spherical-to-OU scalar limits, `heig` chaos & Mehler $L^1(\gamma_n)$ | Theorem 1.6 | `RieszHessianStatements.poincare_spherical_mehler_and_ou_chaos_bridge` | (a),(c) uncond.; (b) `heig` |
| Subordinated Poisson $C_{1/2} \in (1.141831, 1.141832)$ & Cesàro bound | Theorem 1.7 | `RieszHessianStatements.subordinated_poisson_variation_and_weak_one_one` | (a)–(b) uncond.; (c) `hM_weak` |

---

## 5. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Scope and hypothesis disclosure, mathematical overview, concordance, and build instructions |
| `paper/dimension-free-riesz-hessian-bounds.pdf` | Self-contained 19-page mathematical white paper (compiled from `.tex`) |
| `lean/Statement.lean` | All 15 headline theorems stated purely in Mathlib4 types |
| `lean/RieszHessianBounds/` | Modular Lean 4 proofs (`Defs.lean`, `ObstacleWeakOneOne.lean`, `ComplexEightOverPi.lean`, `ConstantDriftOrder2Hessian.lean`, `DunklOrnsteinUhlenbeckAndPoincareLimit.lean`, `DriftBellmanAndSubordinatedPoisson.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit |
| `dimension-free-riesz-hessian-bounds-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_riesz_hessian_bounds.py` | Fast (`~0.1s`) stdlib-only exact-rational & numerical check script |
| `VERIFICATION.md` | Cold rebuild log, SHA-256 digest, axiom audit output, and verification sign-off |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip dimension-free-riesz-hessian-bounds-lean.zip -d /tmp/verify-dimension-free-riesz-hessian-bounds
(cd /tmp/verify-dimension-free-riesz-hessian-bounds/dimension-free-riesz-hessian-bounds-lean && lake build)
python3 -I checks/verify_riesz_hessian_bounds.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. N. Arcozzi, *Riesz transforms on compact Lie groups, spheres and Gauss space*, Ark. Mat. **36** (1998), no. 2, 201–231, [doi:10.1007/BF02384766](https://doi.org/10.1007/BF02384766).
2. D. Bakry, *Étude des transformations de Riesz dans les variétés riemanniennes à courbure de Ricci minorée*, Séminaire de Probabilités XXI, Lecture Notes in Math., vol. 1247, Springer, Berlin, 1987, pp. 137–172.
3. V. Casarino, P. Ciatti, and P. Sjögren, *On the maximal operator of a general Ornstein–Uhlenbeck semigroup*, Math. Z. **301** (2022), 2393–2413; see also *Riesz transforms of a general Ornstein–Uhlenbeck semigroup*, Calc. Var. Partial Differential Equations **60** (2021), Paper No. 135.
4. F. Chen, S. Chewi, J. Lu, and M. S. Zhang, *Sharp Gaussian Divergence and Bernstein–Markov Inequalities*, preprint (2026), [arXiv:2609.32851v1](https://arxiv.org/abs/2609.32851).
5. R. Chen, R. Jiang, B. Li, and H.-Q. Li, *The Coulhon–Duong conjecture for the Riesz transform on complete Riemannian manifolds*, preprint (2026), [arXiv:2609.23503v1](https://arxiv.org/abs/2609.23503).
6. B. Davis, *On the weak type $(1,1)$ inequality for conjugate functions*, Proc. Amer. Math. Soc. **44** (1974), 307–311, [doi:10.1090/S0002-9939-1974-0348381-6](https://doi.org/10.1090/S0002-9939-1974-0348381-6).
7. J. B. Epperson, *The hypercontractive approach to exactly bounding an operator with complex Gaussian kernel*, J. Funct. Anal. **87** (1989), no. 1, 1–30.
8. E. B. Fabes, C. E. Gutiérrez, and R. Scotto, *Weak-type estimates for the Riesz transforms associated with the Gaussian measure*, Rev. Mat. Iberoamericana **10** (1994), no. 2, 229–281.
9. J. García-Cuerva, G. Mauceri, S. Meda, P. Sjögren, and J. L. Torrea, *Maximal operators for the holomorphic Ornstein–Uhlenbeck semigroup*, J. London Math. Soc. (2) **67** (2003), no. 1, 219–234.
10. A. Guerra, *Quasiconvexity of the Burkholder function on symmetric matrices*, preprint (2026), [arXiv:2608.23388v1](https://arxiv.org/abs/2608.23388).
11. C. E. Gutiérrez and J. Manfredi, *A direct obstacle proof of a dimension-free weak-type $(1,1)$ bound for the Gaussian Riesz transforms*, preprint (2026), [arXiv:2610.26478v2](https://arxiv.org/abs/2610.26478).
12. M. Junge and Q. Xu, *Noncommutative maximal ergodic theorems*, J. Amer. Math. Soc. **20** (2007), no. 2, 385–439, [doi:10.1090/S0894-0347-06-00533-9](https://doi.org/10.1090/S0894-0347-06-00533-9).
13. P. M. Knopf, *A variant of Hall's lemma and maximal functions on the unit $n$-sphere*, Ark. Mat. **24** (1986), no. 1, 103–118, [doi:10.1007/BF02384392](https://doi.org/10.1007/BF02384392).
14. P. M. Knopf, *Maximal functions on the unit $n$-sphere*, Pacific J. Math. **129** (1987), no. 1, 77–84, [doi:10.2140/pjm.1987.129.77](https://doi.org/10.2140/pjm.1987.129.77).
15. H.-Q. Li, *Remark on “Maximal functions on the unit $n$-sphere” by Peter M. Knopf (1987)*, Pacific J. Math. **263** (2013), no. 1, 253–256, [doi:10.2140/pjm.2013.263.253](https://doi.org/10.2140/pjm.2013.263.253).
16. Y. Lin, *Two partial balayage principles for weak-type estimates*, preprint (2026), §2.3 and Corollary A.1.
17. P.-A. Meyer, *Transformations de Riesz pour les lois gaussiennes*, Séminaire de Probabilités XVIII, Lecture Notes in Math., vol. 1059, Springer, Berlin, 1984, pp. 179–193.
18. S. Mukherjee, *Dimension-free weak $(1,1)$ estimates for Riesz transforms with constant drift*, preprint (2026), [arXiv:2609.21458v2](https://arxiv.org/abs/2609.21458).
19. S. Mukherjee, *Dimension free weak-type endpoint estimates for the vectors of the Dunkl–Riesz transform*, preprint (2026), [arXiv:2609.08492v1](https://arxiv.org/abs/2609.08492).
20. Y. Ouyang, D. Spector, and C. B. Stockdale, *A dimension-free weak-type $(1,1)$ bound for the vector Riesz transform on $\mathbb{R}^n$*, preprint (2026), [arXiv:2608.18068v1](https://arxiv.org/abs/2608.18068).
21. G. Pisier, *Riesz transforms: a simpler analytic proof of P.-A. Meyer's inequality*, Séminaire de Probabilités XXII, Lecture Notes in Math., vol. 1321, Springer, Berlin, 1988, pp. 485–501.
22. P. Sjögren, *On the maximal function for the Mehler kernel*, Harmonic Analysis (Cortona, 1982), Lecture Notes in Math., vol. 992, Springer, Berlin, 1983, pp. 73–82.
23. E. M. Stein, *Topics in Harmonic Analysis Related to the Littlewood–Paley Theory*, Annals of Mathematics Studies, no. 63, Princeton Univ. Press, Princeton, NJ, 1970.
24. E. M. Stein, *Some results in harmonic analysis in $\mathbb{R}^n$, for $n \to \infty$*, Bull. Amer. Math. Soc. (N.S.) **9** (1983), no. 1, 71–73.
25. E. M. Stein and J.-O. Strömberg, *Behavior of maximal functions in $\mathbb{R}^n$ for large $n$*, Ark. Mat. **21** (1983), no. 2, 259–269, [doi:10.1007/BF02384314](https://doi.org/10.1007/BF02384314).
