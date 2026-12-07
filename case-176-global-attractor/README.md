# Global Asymptotic Stability on and off the $C = 2$ Segment of Rational Difference Equation #176 via Eventual Log-Box Contraction

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Status:** `100%` unconditional in Mathlib4 (`0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. What Questions Are Solved Here — and Why They Matter

Consider the third-order rational difference equation

$$
x_{n+1} = \frac{\alpha + \beta x_n + \delta x_{n-2}}{C x_{n-1} + D x_{n-2}}, \qquad n = 0, 1, \dots,
$$

with nonnegative numerator constant $\alpha \ge 0$, positive parameters $\beta, \delta, C, D > 0$, and positive initial conditions $x_{-2}, x_{-1}, x_0 > 0$. In the classification of E. Camouzis and G. Ladas (*Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, 2008), this recurrence is **Equation #176** when $\alpha > 0$ (§5.176, p. 383) and **Equation #94** when $\alpha = 0$ (§5.94, pp. 269–270). Rescaling $y_n = (D/\delta)x_n$ places the equation in normalized form ($\delta = D = 1$):

$$
x_{n+1} = \frac{\alpha + \beta x_n + x_{n-2}}{C x_{n-1} + x_{n-2}}.
$$

In 2007, P. M. Knopf and Y. S. Huang (*J. Difference Equ. Appl.* **13** (2007), no. 11, 1059–1063, `doi:10.1080/10236190701414801`) proved two foundational results for all $\alpha \ge 0$ and $\beta, C > 0$:
1. **Theorem 1 (pp. 1060–1061):** Every positive solution enters an explicit compact interval $[L, U] \subset (0, \infty)$ depending only on $(\alpha, \beta, C)$ from the fifth iterate onward (upper bound) and ninth iterate onward (positive lower bound).
2. **Theorem 2 (pp. 1061–1063):** The unique positive equilibrium $\bar{x} = \frac{\beta + 1 + \sqrt{(\beta + 1)^2 + 4(C + 1)\alpha}}{2(C + 1)}$ is locally asymptotically stable whenever $\bar{x} = 1$ (the plane $\alpha + \beta = C$) or whenever $\bar{x} \ne 1$ and $Q := C\bar{x}^2 + (2 - \beta)\bar{x} + \beta - 1 > 0$.

Camouzis and Ladas conjectured (**Conjecture 5.176.1**, p. 383; **Conjecture 5.94.1**, p. 270) that for these equations, *local asymptotic stability implies global attractivity* of $\bar{x}$ for all positive solutions.

This package establishes two complementary families of unconditional results in Lean 4:

1. **Unconditional Global Asymptotic Stability Across the Continuum Segment $C = 2$, $\alpha = 2 - \beta$, $0 < \beta \le 2$:**  
   We prove that $\bar{x} = 1$ is the unique positive equilibrium, is Lyapunov stable, and attracts every positive solution of
   

$$
x_{n+3} = \frac{(2 - \beta) + \beta x_{n+2} + x_n}{2 x_{n+1} + x_n}, \qquad 0 < \beta \le 2,
$$

   confirming Conjecture 5.176.1 across $0 < \beta < 2$, Conjecture 5.94.1 at the boundary endpoint $(\beta, C) = (2, 2)$ ($\alpha = 0$), and the five-parameter unnormalized family $C = 2D$, $\alpha D + \beta\delta = 2\delta^2$, $0 < \beta \le 2\delta$ with $\bar{x} = \delta/D$.

2. **Eventual Convex Log-Box Contraction Principle & Certified Global Stability Beyond $\beta \le 1$ and Off $\alpha + \beta = C$:**  
   We prove that whenever $\beta > 1$ and $\alpha + \beta \ge C$, the first-order partial derivatives at $(\bar{x}, \bar{x}, \bar{x})$ satisfy $\sum_j |\partial_j F(\bar{x})| = 1 + \frac{\beta - 1}{(C + 1)\bar{x}} > 1$ in both Euclidean and logarithmic coordinates. To overcome both this equilibrium one-step obstruction and off-orbit corner blowup, we prove a general **Eventual Convex Log-Box Contraction Principle** on $(0, \infty)^3$ (**without** requiring forward box invariance $T([L, U]^3) \subseteq [L, U]^3$) and establish unconditional global asymptotic stability with explicit geometric convergence rates at four benchmarks having $\beta > 1$ and $\alpha + \beta \ne C$:
   - $(\alpha, \beta, C) = (2, \tfrac{6}{5}, 1)$: $\bar{x} = \frac{11 + \sqrt{521}}{20} \approx 1.6913$, rate $(29/50)^{1/6} \approx 0.9132$;
   - $(\alpha, \beta, C) = (1, \tfrac{3}{2}, 1)$: $\bar{x} = \frac{5 + \sqrt{57}}{8} \approx 1.5687$, rate $(17/25)^{1/6} \approx 0.9378$;
   - $(\alpha, \beta, C) = (5, \tfrac{3}{2}, 1)$: $\bar{x} = \frac{5 + \sqrt{185}}{8} \approx 2.3252$, rate $(19/25)^{1/6} \approx 0.9553$;
   - $(\alpha, \beta, C) = (2, 2, 2)$: $\bar{x} = \frac{3 + \sqrt{33}}{6} \approx 1.4574$, rate $(41/50)^{1/6} \approx 0.9675$.

---

## 2. Why Naive Approaches Fail

- **One-step $M$–$m$ and unweighted Thompson contractions fail infinitesimally for $\beta > 1$:** By Proposition 1.5 (`one_step_lipschitz_obstruction_gt_one`), whenever $\beta > 1$ and $\alpha + \beta \ge C$, the sum of absolute partial derivatives of $F$ (and of $\ln \circ F \circ \exp$) at $(\bar{x}, \bar{x}, \bar{x})$ equals $1 + \frac{\beta - 1}{(C + 1)\bar{x}} > 1$. Any one-step monotone-interval system or unweighted one-step Thompson-metric contraction therefore stalls at a nondegenerate interval around $\bar{x}$.
- **Coordinate boxes $[L, U]^3$ are not forward invariant:** At the off-orbit corner $(L, L, U)$ with $L \ll U$, one step gives $F(L, L, U) = \frac{\alpha + \beta U + L}{(C + 1)L} \gg U$, so $T([L, U]^3) \not\subseteq [L, U]^3$, ruling out classical Banach contractions on forward-invariant boxes.
- **Degeneration of absorbing bounds as $\beta \downarrow 0$:** On the segment $C = 2, 0 < \beta \le 2$, the absorbing lower bound $L \asymp \beta^3$ tends to $0$ as $\beta \downarrow 0$, so finite numerical parameter coverings cannot reach $\beta = 0$.

---

## 3. How the Proofs Work Intuitively

1. **Parameter-uniform two-step identities and look-back certificates on $C = 2$ (`Entry.lean`, `HardCase.lean`, `Stability.lean`):**  
   Eliminating one intermediate step gives $x_{n+4}(2w + v)(2v + u) = N_\beta(u, v, w)$, which immediately yields the sharp upper bound $x_{n+4} \le 1 + \frac{(1 - l)(6l + 1)}{9l^2}$ whenever $x_n, x_{n+1}, x_{n+2} \ge l$ (Lemma 4.1). For small lower bounds $l \le 2/5$, looking back two earlier steps prevents consecutive large values and multiplies any tail lower bound $l$ by $\frac{11}{10}$ uniformly for all $\beta \in [0, 2]$ (Lemmas 4.2–4.3, discharged over `ℚ` by four degree-5 Handelman certificates with `195` nonnegative terms). Fifteen explicit quadratic stages (Lemma 4.4) lift $2/5$ to $91/100$, where a two-step contraction of factor $640/729 < 1$ (Lemma 4.5) proves both global convergence and Lyapunov stability.

2. **Decoupling eventual box entry from convex log-box contraction (`LogBoxContraction.lean`):**  
   In logarithmic coordinates $u_i = \ln z_i$ (the coordinatewise isometry between Thompson's metric on $(0, \infty)^3$ and $(\mathbb{R}^3, \|\cdot\|_\infty)$; see B. Lemmens and R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Univ. Press, 2012, Proposition 2.2.1, p. 35), every positive rational companion map has bottom-row Jacobian $p(e^u) - q(e^u)$ with $p, q$ in the sub-probability simplex (Proposition 2.1). Once an orbit satisfies $T^n(z_0) \in [L, U]^3$ for all $n \ge N_0$, both $u^{(n)} = \ln T^n(z_0)$ and $\bar{u} = \ln\bar{z}$ lie in the **convex** cube $[\ln L, \ln U]^3$, so applying the 1D Mean-Value Theorem to $T^m_{\log}$ along the line segment from $\bar{u}$ to $u^{(n)}$ yields geometric contraction $\|u^{(n+m)} - \bar{u}\|_{\infty, w} \le \kappa\|u^{(n)} - \bar{u}\|_{\infty, w}$ with **no** forward-invariance hypothesis on off-orbit corners (Theorem 1.6).

3. **Three-step Bernstein-$(2, 2)$ tightening and exact integer-scaled `D(T^6)_log` certification (`LogBoxContraction.lean`):**  
   Eliminating two intermediate steps produces $x_{n+5} = \mathcal{N}_3(t, u, v)/\mathcal{D}_3(t, u, v)$, whose cleared-denominator residual is affine in $t = x_n$ and quadratic of degree $(2, 2)$ in $(u, v) = (x_{n+1}, x_{n+2})$ (Lemma 6.1). Expanding in the nonnegative bivariate Bernstein basis via $B = M(l, s) C_{\mathrm{poly}} M(l, s)^\top$ shrinks $[L_0, U_0]$ to a tight rational box $[L_*, U_*]$ around $\bar{x}$ with **zero 3D grid subdivision** (Lemma 6.2, Proposition 6.3). On $[L_*, U_*]^3$, outward integer-scaled ($S = 10^6$) monotonic interval arithmetic over $4^3 = 64$ cells certifies $\sup_{[\ln L_*, \ln U_*]^3} \|\mathrm{D}(T^6)_{\log}\|_{\infty, w} \le \kappa < 1$ inside Lean's kernel via `decide +kernel`.

---

## 4. One-to-One Map: README, White Paper, and `lean/Statement.lean`

| Result | White Paper (`paper/case-176-global-attractor.pdf`) | Plain Mathlib4 Theorem (`lean/Statement.lean`) |
|---|---|---|
| Global asymptotic stability on $C = 2, \alpha = 2 - \beta, 0 < \beta \le 2$ | Theorem 1.1 | `Case176Statements.case176_segment_C2` |
| Case #94 endpoint $(\beta, C) = (2, 2)$ ($\alpha = 0$) | Corollary 1.2 | `Case176Statements.case94_endpoint_beta2_C2` |
| Five-parameter unnormalized scaling equivalence ($\alpha, \beta, \delta, C, D$) | Theorem 1.3(a) | `Case176Statements.case176_unnormalized_gas_iff` |
| Unnormalized $C = 2D, \alpha D + \beta\delta = 2\delta^2$ segment ($\bar{x} = \delta/D$) | Theorem 1.3(b) | `Case176Statements.case176_segment_unnormalized` |
| Uniform compact absorbing box $[L, U]$ for #176 | Proposition 1.4 | `Case176Statements.compact_absorbing_box_case176` |
| Equilibrium one-step Lipschitz obstruction $1 + \frac{\beta - 1}{(C + 1)\bar{x}} > 1$ | Proposition 1.5 | `Case176Statements.one_step_lipschitz_obstruction_gt_one` |
| Universal simplex-difference companion log-Jacobian ($\sum \vert p_j - q_j\vert  \le 2$) | Proposition 2.1 | `Case176Statements.rational_companion_log_jacobian_simplex` |
| Eventual Convex Log-Box Contraction Principle (Lipschitz form) | Theorem 1.6(a) | `Case176Statements.eventual_log_box_lipschitz_contraction_gas` |
| Eventual Convex Log-Box Contraction Principle ($C^1$ Jacobian form) | Theorem 1.6(b) | `Case176Statements.eventual_log_box_jacobian_contraction_gas` |
| Certified GAS at $(\alpha, \beta, C) = (2, 6/5, 1)$, $\kappa = 29/50$ | Theorem 1.7(a) | `Case176Statements.case176_benchmark_2_6div5_1` |
| Certified GAS at $(\alpha, \beta, C) = (1, 3/2, 1)$, $\kappa = 17/25$ | Theorem 1.7(b) | `Case176Statements.case176_benchmark_1_3div2_1` |
| Certified GAS at $(\alpha, \beta, C) = (5, 3/2, 1)$, $\kappa = 19/25$ | Theorem 1.7(c) | `Case176Statements.case176_benchmark_5_3div2_1` |
| Certified GAS at $(\alpha, \beta, C) = (2, 2, 2)$, $\kappa = 41/50$ | Theorem 1.7(d) | `Case176Statements.case176_benchmark_2_2_2` |

---

## 5. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Accessible overview, proof intuition, theorem map, and verification instructions |
| `paper/case-176-global-attractor.pdf` | Self-contained 20-page mathematical white paper (compiled from `paper/case-176-global-attractor.tex` + `paper/certificates.tex`) |
| `lean/Statement.lean` | All 13 headline theorems stated purely in Mathlib4 and Lean core types |
| `lean/Case176GlobalAttractor/` | Modular Lean 4 proofs (`AbsorbingBox.lean`, `HardCase.lean`, `Entry.lean`, `Results.lean`, `Stability.lean`, `LogBoxContraction.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit |
| `case-176-global-attractor-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_case_176.py` | Fast (`< 1s`) stdlib-only exact-rational & numerical check script |
| `VERIFICATION.md` | Cold rebuild log, SHA-256 digest, `#statement_constants` & `#print axioms` audit table, and check outputs |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip case-176-global-attractor-lean.zip -d /tmp/verify-case-176-global-attractor
(cd /tmp/verify-case-176-global-attractor/case-176-global-attractor-lean && lake build)
python3 -I checks/verify_case_176.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. E. Camouzis and G. Ladas, *Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Advances in Discrete Mathematics and Applications, vol. 5, Chapman & Hall/CRC, Boca Raton, FL, 2008 (Definition 1.1, pp. 3–4; Theorem 1.6.5, p. 10; Theorem 2.9.1, pp. 72–74; §5.94, pp. 269–270; §5.176, p. 383; Appendix A, p. 496).
2. D. Handelman, *Representing polynomials by positive linear functions on compact convex polyhedra*, Pacific J. Math. **132** (1988), no. 1, 35–62, [doi:10.2140/pjm.1988.132.35](https://doi.org/10.2140/pjm.1988.132.35).
3. Y. S. Huang and P. M. Knopf, *Contracting invariant intervals and convergence properties of difference equations*, J. Difference Equ. Appl. **17** (2011), no. 1, 85–102, [doi:10.1080/10236190902976897](https://doi.org/10.1080/10236190902976897).
4. P. M. Knopf and Y. S. Huang, *On the boundedness and local stability of $x_{n+1} = (\alpha + \beta x_n + x_{n-2})/(C x_{n-1} + x_{n-2})$*, J. Difference Equ. Appl. **13** (2007), no. 11, 1059–1063, [doi:10.1080/10236190701414801](https://doi.org/10.1080/10236190701414801).
5. M. R. S. Kulenović and G. Ladas, *Dynamics of Second Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, Boca Raton, FL, 2002, [doi:10.1201/9781420035384](https://doi.org/10.1201/9781420035384).
6. B. Lemmens and R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Tracts in Mathematics, vol. 189, Cambridge University Press, Cambridge, 2012, [doi:10.1017/CBO9781139026079](https://doi.org/10.1017/CBO9781139026079) (Proposition 2.2.1, p. 35).
7. L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science, vol. 12699, Springer, Cham, 2021, pp. 625–635, [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).
8. The mathlib Community, *The Lean mathematical library*, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, New York, 2020, pp. 367–381, [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).
