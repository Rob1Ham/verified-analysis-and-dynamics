# High-Dimensional Radial Total Variation Asymptotics and the Exact Gauss–Lemniscate Norm of the Euclidean Heat Maximal Operator

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Formal Verification Scope:** `0 sorry`, `0` custom `axiom`, `0 native_decide`; `#statement_constants` verifies that all **12** headline theorems in `lean/Statement.lean` use `[Init, Mathlib]` constants exclusively, and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`. Eleven of the twelve headline theorems in `lean/Statement.lean` (Theorems 1.1(a,b), 1.2(a,b), 1.3(a,b,c), 1.4(a,b), and 1.5(a,b)) are unconditional in Mathlib4; Theorem 1.4(c) (`radial_heat_bv_lemniscate_asymptotic`) states the uniform Olver modified-Bessel envelope remainder bound on $g_d$ as an explicit pure-Mathlib hypothesis (Mathlib4 at `v4.36.0` does not yet formalize Olver's differential-equation remainder theorem for $I_\nu(\nu z)$). Complete written mathematical proofs of every theorem—including the Bessel envelope remainder, the distributional $\mathrm{BV}_{\mathrm{rad}}(\mathbb{R}^d)$ bridge, and the dimension-$5$ cutoff $\mathcal{V}_d(\mathcal{H}_*) > 2$ for all $d \ge 5$—are given in `paper/radial-heat-bv-lemniscate-norm.pdf`.  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. What Questions Are Solved Here — and Why They Matter

For an integer $d \ge 1$ and a locally integrable function $f \in L^1_{\mathrm{loc}}(\mathbb{R}^d)$ of tempered growth, compare two canonical maximal operators on $\mathbb{R}^d$:
- the **centered Euclidean-ball Hardy–Littlewood maximal operator**
  

$$
\mathcal{M}^{(d)} f(x) = \sup_{r > 0} \frac{1}{|B(x, r)|}\int_{B(x, r)} |f(y)|\,dy,
$$

- and the **Gaussian heat maximal operator** (together with its inside-modulus variant $\mathrm{M}_\varphi f = \mathcal{H}_*^{(d)}|f|$)
  

$$
\mathcal{H}_*^{(d)} f(x) = \sup_{t > 0} \left|\int_{\mathbb{R}^d} (4\pi t)^{-d/2} e^{-|x - y|^2/(4t)} f(y)\,dy\right|,
$$

acting on the space $\mathrm{BV}_{\mathrm{rad}}(\mathbb{R}^d)$ of rotationally invariant functions of bounded distributional variation $\operatorname{Var}_{\mathbb{R}^d}(u) = \sup\left\{\int_{\mathbb{R}^d} u\,\operatorname{div}\Phi\,dx : \Phi \in C_c^1(\mathbb{R}^d; \mathbb{R}^d),\; \|\Phi\|_{L^\infty} \le 1\right\}$.

High-dimensional maximal inequalities linking heat/Poisson semigroups with Euclidean ball and spherical cap geometry originate in E. M. Stein and J.-O. Strömberg (*Ark. Mat.* **21** (1983), no. 2, 259–269, Theorems 3–4, pp. 264–266) and P. M. Knopf (*Ark. Mat.* **24** (1986), no. 1, 103–118; *Pacific J. Math.* **129** (1987), no. 1, 77–84; see also H.-Q. Li, *Pacific J. Math.* **263** (2013), no. 1, 253–256). On total-variation spaces, E. Carneiro and B. F. Svaiter (*J. Funct. Anal.* **265** (2013), no. 5, 837–865, Theorem 1) proved that in dimension $d = 1$ the heat maximal operator is a strict variation contraction ($\operatorname{Var}_{\mathbb{R}}(\mathcal{H}_*^{(1)} f) \le \operatorname{Var}_{\mathbb{R}}(f)$).

In October 2026, E. Carneiro and J. Weigt (*On the variation and asymptotics of maximal functions*, `arXiv:2610.18544v1`, Theorem 1.4, Corollary 1.5, Corollary 1.7, and Theorem 1.8) showed that on $\mathbb{R}^d$ the centered ball maximal operator amplifies the variation of the unit-ball indicator $\mathbf{1}_{B_1}$ at the two-sided rate $\sqrt{d}\log d$:

$$
\frac{\operatorname{Var}_{\mathbb{R}^d}(\mathcal{M}^{(d)}\mathbf{1}_{B_1})}{\operatorname{Var}_{\mathbb{R}^d}(\mathbf{1}_{B_1})} \asymp \sqrt{d}\log d \qquad (d \ge 2),
$$

deducing $O(\sqrt{d}\log d)$ radial variation bounds for radially decreasing convolution kernels via the pointwise domination $\mathrm{M}_\varphi f \le \mathcal{M}^{(d)} f$ and leaving sharp kernel-dependent asymptotics open (`arXiv:2610.18544v1`, p. 5).

This package resolves the high-dimensional radial total-variation asymptotics and exact operator norm of $\mathcal{H}_*^{(d)}$ on $\mathrm{BV}_{\mathrm{rad}}(\mathbb{R}^d)$:

1. **Elimination of the $\log d$ factor and two-term Gauss–lemniscate asymptotic:**  
   For the unit-ball variation ratio $\mathcal{V}_d(\mathcal{H}_*) := \operatorname{Var}_{\mathbb{R}^d}(\mathcal{H}_*^{(d)}\mathbf{1}_{B_1}) / \operatorname{Var}_{\mathbb{R}^d}(\mathbf{1}_{B_1})$, smooth saddle-phase cancellation eliminates $\log d$ completely:
   

$$
\mathcal{V}_d(\mathcal{H}_*) = c_*\sqrt{d} + \frac{1}{2} + O\bigl(d^{-1/2}\bigr), \qquad c_* := \frac{\Gamma(1/4)^2}{4\pi\sqrt{2}} \approx 0.739668779797.
$$

2. **Sharp maximizer-time sandwich and exact Olver phase cancellation:**  
   At every exterior radius $r = |x| > 1$ in dimension $d \ge 2$, $t \mapsto (e^{t\Delta}\mathbf{1}_{B_1})(r e_1)$ attains its unique maximum at $t_*(r) = \frac{r}{2\beta_*(r)}$, where $\beta_*(r)$ solves the compact-$[0, \pi]$ Funk–Hecke spherical Bessel-ratio equation $I_{d/2}(\beta_*)/I_{d/2-1}(\beta_*) = 1/r$ and obeys D. E. Amos's (*Math. Comp.* **28** (1974), 239–251) two-sided sandwich
   

$$
\frac{r^2 - 1}{2d} < t_*(r) < \frac{r^2 - 1}{2(d - 1)}.
$$

   At the limiting scaled argument $z_0(r) = \frac{2r}{r^2 - 1}$, F. W. J. Olver's (*Asymptotics and Special Functions*, 1974, Ch. 10, §7.3) radial envelope phase $\Phi_r(z)$ satisfies **both** $\Phi_r(z_0(r)) = 0$ and $\Phi_r'(z_0(r)) = 0$ identically for all $r > 1$, with $|\nu\Phi_r(z)| < \frac{1}{2\nu}$ uniformly across Amos's bracket.
3. **Signed $\mathrm{BV}_{\mathrm{rad}}(\mathbb{R}^d)$ norm and exact $d = 5$ transition:**  
   For every $d \ge 2$ and every (possibly sign-changing and oscillatory) radial function $f \in \mathrm{BV}_{\mathrm{rad}}(\mathbb{R}^d)$, both $\mathcal{H}_*^{(d)} f$ and $\mathrm{M}_\varphi f = \mathcal{H}_*^{(d)}|f|$ satisfy
   

$$
\operatorname{Var}_{\mathbb{R}^d}\bigl(\mathcal{H}_*^{(d)} f\bigr) \le \max\bigl(2,\, \mathcal{V}_d(\mathcal{H}_*)\bigr)\,\operatorname{Var}_{\mathbb{R}^d}(f),
$$

   with $\mathcal{V}_4(\mathcal{H}_*) \approx 1.860288804 < 2 < \mathcal{V}_5(\mathcal{H}_*) \approx 2.047716354$ and $\mathcal{V}_d(\mathcal{H}_*) > 2$ for every integer $d \ge 5$. Hence for every $d \ge 5$, the exact operator norm on $\mathrm{BV}_{\mathrm{rad}}(\mathbb{R}^d)$ is achieved by the unit ball $\mathbf{1}_{B_1}$ and equals $\mathcal{V}_d(\mathcal{H}_*) = c_*\sqrt{d} + \frac{1}{2} + O(d^{-1/2})$.

---

## 2. Why Subordination to Ball Averages Leaves an Artificial $\log d$ Factor

- **Hard spherical-cap truncation creates a $1/r$ tail on $[2, 2\sqrt{d}]$:** For the ball operator $\mathcal{M}^{(d)}\mathbf{1}_{B_1}(r e_1)$, across $2 \le r \le 2\sqrt{d}$ the optimal ball $B(r e_1, R)$ slices $B_1$ sharply near its tangent cap, producing $\mathcal{M}^{(d)}\mathbf{1}_{B_1}(r e_1) \asymp \frac{r^{1-d}}{\sqrt{d}}$. Multiplying by the radial coarea weight $r^{d-2}$ leaves $\asymp \frac{1}{\sqrt{d}\,r}$, whose integral over $[2, 2\sqrt{d}]$ grows of order $\sqrt{d}\log d$.
- **Pointwise kernel subordination loses radial phase cancellation:** Decomposing $h_t^{(d)}$ as a convex superposition of ball averages bounds $\mathcal{H}_*^{(d)}\mathbf{1}_{B_1}(r e_1)$ pointwise by $\mathcal{M}^{(d)}\mathbf{1}_{B_1}(r e_1)$ and inherits the full $\sqrt{d}\log d$ factor.
- **Smooth Gaussian tilt replaces $dr/r$ by the integrable lemniscate kernel $dr/\sqrt{r^4 - 1}$:** Evaluating the radial envelope derivative $-g_d'(r)$ directly at $t_*(r)$ concentrates the Gaussian tilt $e^{\beta\cos\theta}(\sin\theta)^{d-2}$ smoothly around $\cos\theta \approx 1/r$. Exact vanishing of $\Phi_r(z_0(r)) = 0$ removes all exponential growth in $d$, while the curvature factor $(1 + z_0(r)^2)^{-1/4}\,z_0(r)/r = \frac{2}{\sqrt{r^4 - 1}}$ converts $1/r$ into $(r^4 - 1)^{-1/2}$, whose improper integral on $(1, \infty)$ converges to $\frac{\Gamma(1/4)^2}{4\sqrt{2\pi}}$.

---

## 3. How the Proofs Work Intuitively

1. **Radial coarea layer-cake and boundary-jump integration by parts (`Theorem 1.2`):**  
   On $B_1$, $g_d(r) := (\mathcal{H}_*^{(d)}\mathbf{1}_{B_1})(r e_1) \equiv 1$; at $r = 1^+$, planar Gaussian half-space diffusion forces the jump $g_d(1^+) = 1/2$ (`1 - 1/2 = 1/2` boundary jump). Combining the jump with the exterior radial derivative gives
   

$$
\mathcal{V}_d(\mathcal{H}_*) = 1 + (d - 1)\int_1^\infty r^{d-2} g_d(r)\,dr = \frac{1}{2} + \int_1^\infty r^{d-1}\bigl(-g_d'(r)\bigr)\,dr \qquad (d \ge 2).
$$

2. **Compact-$[0, \pi]$ Funk–Hecke Bessel ratio and Amos's critical-time sandwich (`Theorem 1.3`):**  
   Integrating $e^{-|r e_1 - y|^2/(4t)}$ in polar coordinates on $B_1$ and differentiating in $t$ expresses $\partial_t u_d(r, t)$ through the spherical Funk–Hecke moment ratio
   

$$
m_d(\beta) = \frac{\int_0^\pi \cos\theta\,e^{\beta\cos\theta}(\sin\theta)^{d-2}\,d\theta}{\int_0^\pi e^{\beta\cos\theta}(\sin\theta)^{d-2}\,d\theta} = \frac{I_{d/2}(\beta)}{I_{d/2-1}(\beta)} \qquad \left(\beta = \frac{r}{2t}\right).
$$

   Double-integral symmetrization gives $m_d'(\beta) > 0$ (strict log-convexity of the denominator), while trigonometric integration by parts establishes the Bessel three-term recurrence and Riccati inequality $m_d'(\beta) = 1 - \frac{d-1}{\beta}m_d(\beta) - m_d(\beta)^2 > 0$. Amos's algebraic elimination then pins $m_d(\beta) = 1/r$ strictly inside $\frac{(d-1)r}{r^2 - 1} < \beta_*(r) < \frac{dr}{r^2 - 1}$.

3. **Olver saddle phase cancellation and Euler's Gauss–lemniscate integral (`Theorems 1.1 & 1.4`):**  
   By the envelope identity $\partial_t u_d(r, t_*(r)) = 0$, $-g_d'(r) = -\partial_r u_d(r, t_*(r))$ collapses to a single boundary-sphere modified-Bessel term with exponential factor $e^{\nu\Phi_r(\beta_*(r)/\nu)}$ ($\nu = \frac{d}{2} - 1$). At $z_0(r) = \frac{2r}{r^2 - 1}$, $\sqrt{1 + z_0^2} = \frac{r^2 + 1}{r^2 - 1}$ and $\frac{1 + \sqrt{1 + z_0^2}}{z_0} = r$, making $\Phi_r(z_0(r)) = 0$ and $\Phi_r'(z_0(r)) = 0$ identically! Because $\Phi_r''(z) = -\frac{\sqrt{1+z^2}}{z^2} < 0$, Taylor's theorem across Amos's bracket $[z_0, (1 + 1/\nu)z_0]$ traps $-\frac{1}{2\nu} < \nu\Phi_r(\beta_*/\nu) \le 0$ uniformly for all $r > 1$. Substituting $u = r^{-4}$ reduces $\frac{1}{\sqrt{\pi}}\int_1^\infty (r^4 - 1)^{-1/2}\,dr$ to $\frac{1}{4\sqrt{\pi}}\mathrm{B}(\frac{1}{4}, \frac{1}{2})$, which Euler's reflection formula $\Gamma(\frac{1}{4})\Gamma(\frac{3}{4}) = \pi\sqrt{2}$ evaluates to $c_* = \frac{\Gamma(1/4)^2}{4\pi\sqrt{2}}$.

4. **Harmonic-coordinate Schwarz convexity and signed $\max(2, \mathcal{V}_d)$ bound (`Theorem 1.5`):**  
   For general signed $f \in \mathrm{BV}_{\mathrm{rad}}(\mathbb{R}^d)$, on any detachment interval $(a_k, b_k)$ where $g(r) = (\mathcal{H}_*^{(d)} f)(r e_1) > |f(r e_1)|$ and $g(r) > |c_\infty|$, interior time attainment forces $\Delta(\epsilon_0 e^{t_0\Delta} f)(r_0 e_1) = 0$. Supporting $g$ from below by radial harmonic functions makes $g$ convex in the harmonic coordinate $s(r)$ ($\log r$ for $d = 2$, $-r^{-(d-2)}$ for $d \ge 3$), so $r^{d-1}g'(r)$ is non-decreasing. Integrating by parts against the running maximum $M_k(r) = \max_{[c_k, r]}|f|$ contracts all upward variation with constant $1$, while downward variation is controlled by $\mathcal{V}_d(\mathcal{H}_*)$ via radially decreasing majorization, giving $\max(2, \mathcal{V}_d(\mathcal{H}_*)) = \mathcal{V}_d(\mathcal{H}_*)$ for all $d \ge 5$.

---

## 4. One-to-One Map: README, White Paper, and `lean/Statement.lean`

| Result | White Paper (`paper/radial-heat-bv-lemniscate-norm.pdf`) | Plain Mathlib4 Theorem (`lean/Statement.lean`) |
|---|---|---|
| Euler reflection $\Gamma(1/4)\Gamma(3/4) = \pi\sqrt{2}$ | Theorem 1.1(a) / §2 | `RadialHeatBVStatements.euler_reflection_one_quarter` |
| Gauss–lemniscate integral $\frac{1}{\sqrt{\pi}}\int_1^\infty (r^4-1)^{-1/2}\,dr = c_*$ | Theorem 1.1(b) / §2 | `RadialHeatBVStatements.lemniscate_improper_integral` |
| Radial Tonelli & Bochner layer-cake identity ($d \ge 2$) | Theorem 1.2(a) / §2 | `RadialHeatBVStatements.radial_coarea_layer_cake_identity` |
| Improper radial IBP with $1/2$ boundary jump ($d \ge 2$) | Theorem 1.2(b) / §2 | `RadialHeatBVStatements.radial_improper_ibp_identity` |
| Riccati + 3-term recurrence $\implies$ Amos & $t_*$ sandwich | Theorem 1.3(a) / §3 | `RadialHeatBVStatements.amos_bessel_riccati_and_time_sandwich` |
| Unconditional $[0, \pi]$ Funk–Hecke monotonicity & Amos bounds | Theorem 1.3(b) / §3 | `RadialHeatBVStatements.funk_hecke_spherical_bessel_ratio_sandwich` |
| Unconditional unique root $\beta_*(r)$ on $\mathbb{R}$ & sharp $t_*(r)$ sandwich | Theorem 1.3(c) / §3 | `RadialHeatBVStatements.funk_hecke_critical_time_exists_unique` |
| Exact Olver vanishing $\Phi_r(z_0) = \Phi_r'(z_0) = 0$ & prefactor | Theorem 1.4(a) / §4 | `RadialHeatBVStatements.olver_saddle_phase_cancellation_and_prefactor` |
| Uniform $O(1/\nu)$ saddle-exponent bound on Amos's bracket | Theorem 1.4(b) / §4 | `RadialHeatBVStatements.olver_saddle_exponent_amos_bracket_bound` |
| Two-term asymptotic $c_*\sqrt{d} + \frac{1}{2} + O(d^{-1/2})$ (from `holver`) | Theorem 1.4(c) / §4 | `RadialHeatBVStatements.radial_heat_bv_lemniscate_asymptotic` |
| Upward radial variation contractivity via 1D IBP ($d \ge 2$) | Theorem 1.5(a) / §5 | `RadialHeatBVStatements.radial_upward_variation_contractivity` |
| Signed $\mathrm{BV}_{\mathrm{rad}}(\mathbb{R}^d)$ $\max(2, V_d)$ norm synthesis | Theorem 1.5(b) / §5 | `RadialHeatBVStatements.signed_radial_bv_max_two_norm_bound` |

---

## 5. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Accessible overview, scope disclosure, proof intuition, theorem map, and verification guide |
| `paper/radial-heat-bv-lemniscate-norm.pdf` | Self-contained 16-page mathematical white paper (compiled from `.tex`) |
| `lean/Statement.lean` | All 12 headline theorems stated purely in Mathlib4 types |
| `lean/RadialHeatBV/` | Modular Lean 4 formalization (`Defs.lean`, `Main.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit |
| `radial-heat-bv-lemniscate-norm-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_radial_heat_bv.py` | Fast (`< 8s`) stdlib-only numerical & analytical check script ($d = 1..64, 256, 1024$) |
| `VERIFICATION.md` | Cold rebuild log, SHA-256 digest, axiom audit output, and hygiene verification |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip radial-heat-bv-lemniscate-norm-lean.zip -d /tmp/verify-radial-heat-bv-lemniscate-norm
(cd /tmp/verify-radial-heat-bv-lemniscate-norm/radial-heat-bv-lemniscate-norm-lean && lake build)
python3 -I checks/verify_radial_heat_bv.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. D. E. Amos, *Computation of modified Bessel functions and their ratios*, Math. Comp. **28** (1974), no. 125, 239–251, [doi:10.1090/S0025-5718-1974-0333287-7](https://doi.org/10.1090/S0025-5718-1974-0333287-7).
2. E. Carneiro and B. F. Svaiter, *On the variation of maximal operators of convolution type*, J. Funct. Anal. **265** (2013), no. 5, 837–865, [doi:10.1016/j.jfa.2013.05.012](https://doi.org/10.1016/j.jfa.2013.05.012).
3. E. Carneiro and J. Weigt, *On the variation and asymptotics of maximal functions*, preprint (2026), [arXiv:2610.18544v1](https://arxiv.org/abs/2610.18544).
4. P. M. Knopf, *A variant of Hall's lemma and maximal functions on the unit $n$-sphere*, Ark. Mat. **24** (1986), no. 1, 103–118, [doi:10.1007/BF02384392](https://doi.org/10.1007/BF02384392).
5. P. M. Knopf, *Maximal functions on the unit $n$-sphere*, Pacific J. Math. **129** (1987), no. 1, 77–84, [doi:10.2140/pjm.1987.129.77](https://doi.org/10.2140/pjm.1987.129.77).
6. H.-Q. Li, *Remark on “Maximal functions on the unit $n$-sphere” by Peter M. Knopf (1987)*, Pacific J. Math. **263** (2013), no. 1, 253–256, [doi:10.2140/pjm.2013.263.253](https://doi.org/10.2140/pjm.2013.263.253).
7. F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, New York, 1974, Ch. 10, §7.3.
8. E. M. Stein and J.-O. Strömberg, *Behavior of maximal functions in $\mathbb{R}^n$ for large $n$*, Ark. Mat. **21** (1983), no. 2, 259–269, [doi:10.1007/BF02384314](https://doi.org/10.1007/BF02384314).
