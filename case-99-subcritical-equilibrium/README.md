# Subcritical Equilibrium Dynamics, Algebraic Global Stability, and Multi-Step Thompson Contraction for Rational Difference Equation #99

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Status:** `100%` unconditional in Mathlib4 (`0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. What Questions Are Solved Here — and Why They Matter

Consider the third-order rational difference equation

$$
x_{n+1} = \frac{\gamma x_{n-1} + \delta x_{n-2}}{B x_n + D x_{n-2}}, \qquad n = 0, 1, \dots,
$$

with positive parameters $\gamma, \delta, B, D > 0$ in the subcritical regime $\gamma < \delta$ and positive initial conditions $x_{-2}, x_{-1}, x_0 > 0$. In the classification of E. Camouzis and G. Ladas (*Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, 2008, §5.99, pp. 279–280), this recurrence is **Equation #99**. Rescaling $y_n = (D/\delta)x_n$ with $g := \gamma/\delta \in (0, 1)$ and $b := B/D > 0$ (and indexing from $0$ via $(y_0, y_1, y_2) = (y_{-2}, y_{-1}, y_0)$) puts the equation in normalized two-parameter form:

$$
y_{n+3} = \frac{g y_{n+1} + y_n}{b y_{n+2} + y_n}, \qquad 0 < g < 1,\quad b > 0,
$$

with unique positive equilibrium $\bar{y} = \frac{g + 1}{b + 1}$ (corresponding to $\bar{x} = \frac{\gamma + \delta}{B + D}$).

In 2012, Y. S. Huang and P. M. Knopf (*J. Difference Equ. Appl.* **18** (2012), no. 1, 27–55, `doi:10.1080/10236198.2010.491826`, Theorem, p. 28) proved that across the entire subcritical domain $0 < g < 1, b > 0$, every positive solution is bounded above and bounded away from zero. Camouzis and Ladas conjectured that every positive solution converges to $\bar{y}$ whenever $0 < b \le 1 + \sqrt{2}$ (**Conjecture 5.99.1(a)**, p. 280) and throughout the full locally asymptotically stable parameter region (**Conjecture 5.99.2**, p. 280), which consists of $0 < b \le 1 + \sqrt{2}$ together with the above-threshold branch $b > 1 + \sqrt{2}$, $g_{\mathrm{crit}}(b) < g < 1$.

This package proves the following unconditional results in Lean 4:

1. **Positive Well-Posedness, Four-Parameter Scaling Conjugacy, and Subcritical Boundedness:**  
   Unique positive global orbit existence without division-by-zero conventions, exact equivalence of global asymptotic stability between $(g, b)$ and $(\gamma, \delta, B, D)$, and subcritical persistence and boundedness across $0 < g < 1, b > 0$ (`Boundedness.lean`).
2. **Non-Projectivity Obstruction, Simplex Log-Jacobian Geometry, and Complete Complex Jury Trichotomy:**  
   Proof that degree-$0$ homogeneity prevents $T$ from descending to $\mathbb{R}\mathrm{P}_+^2$; exact logarithmic Jacobian identities showing Euler row-sum zero $\mathrm{D}T_{\log}(u)\mathbf{1} = (1, 1, 0)^\top$, bottom-row $\ell_1$ norm $2\max(p_1, q_2) < 2$, and global log-Haar determinant $\det \mathrm{D}T_{\log}(u) \in (-1, 1)$; and a complete complex Jury/Orlando classification proving universal linear stability on $0 < b \le 1 + \sqrt{2}$ and the exact stability/unit-circle/instability trichotomy along $g_{\mathrm{crit}}(b)$ for $b > 1 + \sqrt{2}$ (`LinearStabilityAndGeometry.lean`).
3. **Orbit-Independent Floor $m_{\mathrm{exact}}(g, b) > 0$, Spurious Saddle $[g, 1/b]$, and Closed-Form Algebraic GAS:**  
   Proof of the universal orbit-independent asymptotic floor $m_{\mathrm{exact}}(g, b) = \min\bigl(\frac{r s_*}{b + s_*}, \frac{g s_*}{b}, \theta\bigr) > 0$ and direct ceiling $\frac{m_0}{(b + 1)m_0 - g}$, proof that for $b \ne 1$ the one-step monotone-interval ($M$–$m$) operator has a unique non-diagonal fixed point $[L, U] = [g, 1/b]$ if and only if $b < 1$, nonlinear Lyapunov stability across $0 < b \le 1$, and **unconditional global asymptotic stability** across the nonempty open algebraic domain $m_{\mathrm{exact}}(g, b) > g$ in both normalized and four-parameter coordinates (`AsymptoticBoundsAndAlgebraicGAS.lean`).
4. **Crossing the $m_{\mathrm{exact}} = g$ Saddle Barrier and Certifying a Macroscopic Basin Above $1 + \sqrt{2}$:**  
   Using an **Eventual Convex Log-Box Contraction Principle** (without forward box invariance) and kernel-checked (`decide +kernel`) integer-scaled interval propagation of $T^m$ and $\mathrm{D}(T^m)_{\log}$ (`LogBoxContraction.lean`):
   - **Unconditional GAS on the saddle boundary $(g, b) = (\tfrac{1}{4}, \tfrac{1}{2})$** ($m_{\mathrm{exact}} = \tfrac{1}{4} = g$, $\bar{y} = \tfrac{5}{6}$) at geometric rate $(1/5)^{1/6}$;
   - **Unconditional GAS strictly beyond the saddle boundary at $(g, b) = (\tfrac{2}{5}, \tfrac{3}{4})$** ($m_{\mathrm{exact}} = \tfrac{64}{225} < \tfrac{2}{5} = g$, $\bar{y} = \tfrac{4}{5}$) at geometric rate $(1/5)^{1/6}$;
   - **Nonlinear Lyapunov stability and $T^8$-forward-invariant Thompson basin $[\tfrac{8}{21}, \tfrac{27}{56}]^3$ above $1 + \sqrt{2}$ at $(g, b) = (\tfrac{1}{2}, \tfrac{5}{2})$** ($b = \tfrac{5}{2} > 1 + \sqrt{2}$, $g_{\mathrm{crit}}(\tfrac{5}{2}) < \tfrac{1}{2}$, $\bar{y} = \tfrac{3}{7}$, Conjecture 5.99.2).

---

## 2. Why Naive Approaches Fail

- **Projective Hilbert-metric and autonomous ratio reductions fail globally:** Although the numerator $g z_1 + z_0$ and denominator $b z_2 + z_0$ are linear, their quotient $F(z)$ is homogeneous of degree $0$ rather than $+1$. Scaling $z \mapsto \lambda z$ ($\lambda \ne 1$) leaves $F(\lambda z) = F(z)$ fixed while scaling the shifted state coordinates $(z_1, z_2)$ by $\lambda$, so $T(\lambda\bar{z})$ is not collinear with $T(\bar{z})$ and consecutive ratios scale by $\lambda^{-1}$ (Proposition 1.3(a)).
- **One-step $M$–$m$ interval iteration stalls at the spurious saddle $[g, 1/b]$ when $b < 1$:** For $0 < b < 1$, the exact one-step interval map $(\Phi_-, \Phi_+)$ has a genuine off-diagonal fixed point $[g, 1/b]$ strictly enclosing $\bar{y}$ (Theorem 1.5(b)). Whenever the initial absorbing interval encloses $[g, 1/b]$ (in particular whenever $m_{\mathrm{exact}}(g, b) \le g$), one-step $M$–$m$ iteration halts at $[g, 1/b]$.
- **One-step unweighted Thompson contraction fails infinitesimally when $b > 1$:** At $(\ln\bar{y}, \ln\bar{y}, \ln\bar{y})$, the bottom row of $\mathrm{D}T_{\log}$ has exact $\ell_1$ norm $2\max\bigl(\frac{g}{g+1}, \frac{b}{b+1}\bigr) = \frac{2b}{b+1} > 1$ for every $b > 1$ (Proposition 1.3(b)).

---

## 3. How the Proofs Work Intuitively

1. **Discrete Orlando factorization for the cubic Jury criterion (`LinearStabilityAndGeometry.lean`):**  
   At $z = \pm 1$, the characteristic cubic $P(z)$ satisfies $P(-1) = -\frac{1 - g}{g + 1} < 0 < 1 = P(1)$, guaranteeing a real root $r \in (-1, 1)$ by the Intermediate Value Theorem. Factoring $P(z) = (z - r)(z^2 + \beta z + \gamma)$ and applying the algebraic identity $(1 - a_3^2) - (a_2 - a_1 a_3) = (1 - \gamma)(1 + r\beta + r^2\gamma)$ with $1 + r\beta + r^2\gamma > 0$ equates stability of all three complex eigenvalues directly to positivity of $N_{J4}(g, b)$ without Cardano formulas.
2. **Erasing initial-data dependence and slipping inside $[g, 1/b]$ (`AsymptoticBoundsAndAlgebraicGAS.lean`):**  
   Starting from orbit-dependent bounds $(m_{\mathrm{orb}}, M_{\mathrm{orb}})$, any orbit whose adjacent sums remain below $s_* = \min(1, g/b)$ gains a uniform positive drift $\delta_0 > 0$ per step, forcing eventual entry above every $\sigma < s_*$. A two-step denominator cancellation then ratchets the individual floor up to $m_{\mathrm{exact}}(g, b)$ in finitely many steps of size $\eta > 0$. Whenever $m_{\mathrm{exact}}(g, b) > g$, every positive orbit eventually enters $[L_0, U_0]$ with $L_0 > g$—strictly inside the spurious saddle $[g, 1/b]$—where clamped $M$–$m$ limits collapse uniquely to $\bar{y}$.
3. **Multi-step logarithmic contraction across the saddle and above $1 + \sqrt{2}$ (`LogBoxContraction.lean`):**  
   Composing $m = 6$ or $m = 8$ steps mixes the delayed coordinates and contracts tangent vectors in Thompson's logarithmic coordinates $u = \ln z$. By the 1D Mean-Value Theorem on the convex log-box $[\ln L, \ln U]^3$, bounding $\sup \|\mathrm{D}(T^m)_{\log}\|_{\infty, w} \le \kappa < 1$ implies contraction toward $\bar{u}$ along every eventually absorbed orbit without requiring $T([L, U]^3) \subseteq [L, U]^3$. Outward integer-scaled ($S = 10^6$) interval propagation verifies multi-step tightening and Jacobian contraction directly inside Lean's kernel.

---

## 4. One-to-One Map: README, White Paper, and `lean/Statement.lean`

| Result | White Paper (`paper/case-99-subcritical-equilibrium.pdf`) | Plain Mathlib4 Theorem (`lean/Statement.lean`) |
|---|---|---|
| Unique positive orbit existence (cleared-denominator & fractional equivalence) | Theorem 1.1(a) | `Case99SubcriticalStatements.case99_exists_unique_positive_orbit` |
| Exact four-parameter $(\gamma, \delta, B, D)$ global asymptotic stability conjugacy | Theorem 1.1(b) | `Case99SubcriticalStatements.case99_unnormalized_gas_iff` |
| Subcritical persistence and boundedness ($0 < g < 1, b > 0$) | Theorem 1.2 | `Case99SubcriticalStatements.subcritical_persistence_and_boundedness` |
| Zero-homogeneity non-projectivity obstruction ($\mathbb{R}\mathrm{P}_+^2$ non-descent) | Proposition 1.3(a) | `Case99SubcriticalStatements.case99_non_projectivity_obstruction` |
| Simplex log-Jacobian, Euler row-sum zero, $2\max(p_1, q_2)$ norm, & $\det \in (-1, 1)$ | Proposition 1.3(b) | `Case99SubcriticalStatements.case99_log_jacobian_simplex_and_volume` |
| Equilibrium linearization & complete complex Jury trichotomy ($b \le 1 + \sqrt{2}$ & $g_{\mathrm{crit}}$) | Theorem 1.4 | `Case99SubcriticalStatements.case99_equilibrium_linearization_and_jury` |
| Orbit-independent asymptotic floor $m_{\mathrm{exact}}(g, b) > 0$ & direct ceiling | Theorem 1.5(a) | `Case99SubcriticalStatements.case99_orbit_independent_asymptotic_bounds` |
| Exact spurious one-step $M$–$m$ saddle $[g, 1/b]$ ($b < 1$) & $b \le 1$ Lyapunov stability | Theorem 1.5(b) | `Case99SubcriticalStatements.case99_spurious_mm_saddle_characterization` |
| Closed-form algebraic GAS on $m_{\mathrm{exact}}(g, b) > g$ (normalized + 5 witnesses) | Theorem 1.6(a) | `Case99SubcriticalStatements.case99_algebraic_gas_normalized` |
| Four-parameter unnormalized algebraic GAS for $\gamma/\delta < m_{\mathrm{exact}}(\gamma/\delta, B/D)$ | Theorem 1.6(b) | `Case99SubcriticalStatements.case99_algebraic_gas_unnormalized` |
| Eventual Convex Log-Box Contraction Principle ($C^1$ log-Jacobian form) | Theorem 1.7 | `Case99SubcriticalStatements.eventual_log_box_jacobian_contraction_gas` |
| Unconditional GAS at saddle boundary $(g, b) = (1/4, 1/2)$ ($\bar{y} = 5/6$, rate $(1/5)^{1/6}$) | Theorem 1.8(a) | `Case99SubcriticalStatements.case99_saddle_boundary_1div4_1div2_gas` |
| Unconditional GAS beyond saddle at $(g, b) = (2/5, 3/4)$ ($\bar{y} = 4/5$, rate $(1/5)^{1/6}$) | Theorem 1.8(b) | `Case99SubcriticalStatements.case99_beyond_saddle_2div5_3div4_gas` |
| Macroscopic Thompson basin $[8/21, 27/56]^3$ & Lyapunov stability at $(1/2, 5/2)$ | Theorem 1.9 | `Case99SubcriticalStatements.case99_super_threshold_1div2_5div2_basin` |

---

## 5. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Accessible overview, structural obstructions, proof intuition, theorem map, and verification guide |
| `paper/case-99-subcritical-equilibrium.pdf` | Self-contained 17-page mathematical white paper (compiled from `paper/case-99-subcritical-equilibrium.tex`) |
| `lean/Statement.lean` | All 14 headline theorems stated purely in Mathlib4 and Lean core types |
| `lean/Case99Subcritical/` | Modular Lean 4 proofs (`Boundedness.lean`, `LinearStabilityAndGeometry.lean`, `AsymptoticBoundsAndAlgebraicGAS.lean`, `LogBoxContraction.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit |
| `case-99-subcritical-equilibrium-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_case_99_subcritical.py` | Fast (`< 1s`) stdlib-only exact-rational & numerical check script |
| `VERIFICATION.md` | Cold rebuild log, SHA-256 digest, `#statement_constants` & `#print axioms` audit table, and check outputs |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip case-99-subcritical-equilibrium-lean.zip -d /tmp/verify-case-99
(cd /tmp/verify-case-99/case-99-subcritical-equilibrium-lean && lake build)
python3 -I checks/verify_case_99_subcritical.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. E. Camouzis, R. DeVault, and G. Papaschinopoulos, *On the recursive sequence $x_{n+1} = (\gamma x_{n-1} + \delta x_{n-2})/(x_n + x_{n-2})$*, Adv. Difference Equ. **2005**:1 (2005), 31–40, [doi:10.1155/ADE.2005.31](https://doi.org/10.1155/ADE.2005.31).
2. E. Camouzis and G. Ladas, *Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Advances in Discrete Mathematics and Applications, vol. 5, Chapman & Hall/CRC, Boca Raton, FL, 2008 (Definition 1.1, pp. 3–4; Theorem 1.6.5, p. 10; Theorem 3.3.1, p. 90; §5.99, pp. 279–280; Appendix A, p. 479).
3. Y. S. Huang and P. M. Knopf, *Contracting invariant intervals and convergence properties of difference equations*, J. Difference Equ. Appl. **17** (2011), no. 1, 85–102, [doi:10.1080/10236190902976897](https://doi.org/10.1080/10236190902976897).
4. Y. S. Huang and P. M. Knopf, *Boundedness and some convergence properties of the difference equation $x_{n+1} = (\gamma x_{n-1} + \delta x_{n-2})/(B x_n + D x_{n-2})$*, J. Difference Equ. Appl. **18** (2012), no. 1, 27–55, [doi:10.1080/10236198.2010.491826](https://doi.org/10.1080/10236198.2010.491826).
5. M. R. S. Kulenović and G. Ladas, *Dynamics of Second Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, Boca Raton, FL, 2002, [doi:10.1201/9781420035384](https://doi.org/10.1201/9781420035384).
6. B. Lemmens and R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Tracts in Mathematics, vol. 189, Cambridge University Press, Cambridge, 2012, [doi:10.1017/CBO9781139026079](https://doi.org/10.1017/CBO9781139026079) (Proposition 2.2.1, p. 35).
7. L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science, vol. 12699, Springer, Cham, 2021, pp. 625–635, [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).
8. The mathlib Community, *The Lean mathematical library*, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, New York, 2020, pp. 367–381, [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).
