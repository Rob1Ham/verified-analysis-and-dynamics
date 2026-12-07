# Global Asymptotic Stability, Exact Jury Domain, and Cone and SAGE Certificates for Rational Difference Equations #67 and #66

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Status:** `100%` unconditional in Mathlib4 (`0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. What Questions Are Solved Here — and Why They Matter

Consider the third-order rational difference equation

$$
x_{n+1} = \frac{\alpha + \beta x_n}{A + D x_{n-2}}, \qquad n = 0, 1, \dots,
$$

with positive parameters $\alpha, \beta, A, D > 0$ and nonnegative initial conditions $x_{-2}, x_{-1}, x_0 \ge 0$, cataloged as **Equation #67** in E. Camouzis and G. Ladas (*Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, 2008, §5.67, pp. 225–226). Rescaling $y_n = (D/\beta)x_n$ places the recurrence in two-parameter normalized form ($p := \alpha D/\beta^2 > 0$, $A' := A/\beta > 0$), written with zero-based indexing $(x_0, x_1, x_2) = (x_{-2}, x_{-1}, x_0)$ as

$$
x_{n+3} = \frac{p + x_{n+2}}{A + x_n}, \qquad n \ge 0, \qquad x_0, x_1, x_2 \ge 0,
$$

with unique nonnegative equilibrium $\bar{x} = \frac{1 - A + \sqrt{(1 - A)^2 + 4p}}{2} > 0$. Camouzis and Ladas proved boundedness of every nonnegative solution (Theorem 2.3.4, p. 45), noted global asymptotic stability for $A \ge 1$ via Theorems 5.23.2–5.23.3 (pp. 150–152, 226), and posed **Conjecture 5.67.1** (p. 226) asking for global asymptotic stability of $\bar{x}$ across the remaining locally asymptotically stable domain in $0 < A < 1$ (either $\frac{1}{2} \le A < 1$ or display `(5.67.3)`), together with **Conjecture 5.67.2** (p. 226) asking for solutions converging neither to $\bar{x}$ nor to a periodic solution.

Immediately preceding §5.67 in the monograph is the second-order companion recurrence (**Equation #66**, §5.66, pp. 223–225; Kulenović and Ladas, 2002, §6.3, pp. 79–83 and Conjecture 6.10.1, p. 124):

$$
x_{n+2} = \frac{a + b x_{n+1}}{A + x_n}, \qquad a, b, A > 0, \qquad x_0, x_1 \ge 0.
$$

Global attractivity of the equilibrium $\bar{x}_{66} = \frac{b - A + \sqrt{(b - A)^2 + 4a}}{2}$ of Equation #66 across **all** positive parameters $a, b, A > 0$ was settled by O. Merino (*J. Difference Equ. Appl.* **17** (2011), no. 1, 33–41, `doi:10.1080/10236190902932718`), alongside the contracting-invariant-interval global stability theorem of Y. S. Huang and P. M. Knopf (*J. Difference Equ. Appl.* **17** (2011), no. 1, 85–102, `doi:10.1080/10236190902976897`, Theorem 2, pp. 87–88) covering all $(a, b, A)$ with $A \ge b$ or $\bigl(A < b \text{ and } a \le \frac{2A(A^2 + b^2)}{(b - A)^2}\bigr)$ (extending the classical $a \le 2A(b + A)$ regime of Kulenović and Ladas, 2002, Theorem 6.3.3, p. 81).

This package establishes five groups of unconditional, kernel-verified results in Lean 4:

1. **Division-by-Zero-Free Foundations, Four-Parameter Scaling, Absorbing Box, and Unconditional GAS for All $A \ge 1, p > 0$:**  
   We prove unique orbit existence under $(A + x_n)x_{n+3} = p + x_{n+2}$ with $A + x_n > 0$ at every step (no reliance on `r / 0 = 0`), exact four-parameter scaling equivalence ($\alpha, \beta, A, D > 0$), entry into the compact absorbing box $[L_{\min}, M_{\max}] \subset (0, \infty)$, and self-contained global asymptotic stability of $\bar{x}$ across the classical $A \ge 1, p > 0$ regime.

2. **Exact Complex-Root Jury Stability Domain & Refutation of Jin, Li, and Sun (2025, Theorem 6):**  
   We prove that all roots of $P(\lambda) = \lambda^3 - \frac{1}{A+\bar{x}}\lambda^2 + \frac{\bar{x}}{A+\bar{x}}$ in $\mathbb{C}$ satisfy $|\lambda| < 1$ if and only if $(1 - 2A)\bar{x} < A^2$, if and only if either $A \ge 1/2$ or $A_{\mathrm{gold}} < A < 1/2$ and $p < p_{\mathrm{NS}}(A) := \frac{A^2(-A^2 + 3A - 1)}{(1 - 2A)^2}$, where $A_{\mathrm{gold}} := \frac{3 - \sqrt{5}}{2} \in (1/3, 1/2)$ refines the printed endpoint $1/3$ in display `(5.67.3)` (p. 225). As an explicit corollary, $(A, p) = (1/5, 1/2)$ satisfies $0 < A < p$ yet has a complex root of modulus $\approx 1.06018 > 1$, refuting Theorem 6 of S. Jin, X. Li, and B. Sun (*Mathematics* **13** (2025), no. 7, Art. 1148, p. 12), and their auxiliary map $F_{A, p}(x) = \frac{(A + \bar{x})^2(p + x)}{(A + x)^3}$ satisfies $\{(A, p) : 0 < A \le 1,\ A < p,\ F'_{A, p}(\bar{x}) \ge -1\} = \emptyset$.

3. **Single-Map Negative-Schwarzian and Three-Piece Quadratic GAS Criteria in $0 < A < 1$:**  
   Using monotone and mixed contracting-interval envelopes (cf. El-Morshedy and Jiménez López, 2008; Huang and Knopf, 2011, Theorems 1 and 3, pp. 86–90), we establish (a) a single-map negative-Schwarzian GAS criterion for $p \ge \frac{A}{A^2 + A + 1}$ and $p u_*^2 + 2(p + 1)u_* + 3(p - A) \le u_*^4$ ($u_* = A + \bar{x}$) via an exact sum-of-squares Schwarzian identity paired with Singer two-cycle exclusion, and (b) a three-piece quadratic GAS criterion for $0 < p \le A$ via the exact elimination identity $A L U = p + 1$, resolving explicit subregions of Conjecture 5.67.1 inside $0 < A < 1$.

4. **Eventual Convex Log-Box Contraction & Certified $m = 8$ Thompson Contraction at $(A, p) = (3/5, 3/5)$ ($\bar{x} = 1$):**  
   At $(A, p) = (3/5, 3/5)$, both analytic envelope criteria 3(a) and 3(b) fail strictly. We prove a general **Eventual Convex Log-Box Contraction Principle** on $(0, \infty)^3$ (**without** requiring forward box invariance $T([L, U]^3) \subseteq [L, U]^3$), tighten $[L_{\min}, M_{\max}] = [27/272, 49/9]$ to $[239/250, 261/250]$, and certify $\sup_{[\ln(239/250), \ln(261/250)]^3} \|\mathrm{D}(T^8)_{\log}\|_{\infty, (10, 8, 9)} \le \frac{47}{50} < 1$ via `decide +kernel`, establishing unconditional GAS at geometric rate $(47/50)^{1/8} \approx 0.99230$.

5. **Companion #66 — Exact-Integer SAGE Lyapunov Proof, Newton-Polytope Obstruction, and Log-Volume Contraction:**  
   For Companion #66 (global attractivity settled by Merino 2011), at $(a, b, A) = (29/5, 1/10, 1)$ ($\bar{x}_{66} = 2$, inside $a > 2A(b + A)$), we construct an exact-integer level-0 SAGE / AM–GM decomposition $1600\,\mathcal{P}(u, v) = P_{\mathrm{AGE}}^{(1)}(u, v) + P_{\mathrm{AGE}}^{(2)}(u, v) \ge 0$ proving global asymptotic stability, prove the sharp Newton-polytope necessary condition $(r - q)^2 \ge q$ for separable KL Lyapunov functions, and establish $|\det \mathrm{D}T_{\log}(u)| = \frac{e^{u_0}}{A + e^{u_0}} \in (0, 1)$ for both #66 and #67.

---

## 2. Why Naive Approaches Fail

- **Decoupled scalar envelopes bifurcate into spurious two-cycles:** At $(A, p) = (3/5, 3/5)$, $\varphi'(8/5) = -\frac{65}{64} < -1$ and $c_2 u^2 + c_1 u + c_0$ has two distinct roots above $A$, so every one-dimensional or three-piece monotone envelope stalls at a nondegenerate interval around $\bar{x} = 1$.
- **Coordinate boxes $[L, U]^3$ are not forward invariant under $T$:** At the off-orbit corner $(L, L, U)$ with $L < 1 < U$, $\frac{3/5 + U}{3/5 + L} > U$, ruling out classical Banach contraction on forward-invariant coordinate cubes.
- **Auxiliary one-step map slopes violate $\ge -1$ throughout $0 < A \le 1, A < p$:** Proposition 1.5 (`case67_jin_li_sun_refutation`) proves $F'_{A, p}(\bar{x}) = \frac{1 - 3\bar{x}}{A + \bar{x}} < -1$ identically on $0 < A \le 1, A < p$, and Theorem 1.4 exhibits complex characteristic roots outside the unit disk whenever $0 < A \le \frac{3 - \sqrt{5}}{2}$ or $p > p_{\mathrm{NS}}(A)$.
- **Separable KL Lyapunov functions on #66 hit a Newton-polytope cone barrier:** Evaluating the cleared dissipation polynomial along $(u, v) = (t^{-1}, t^2)$ and $(t^2, t^{-1})$ forces $\frac{r}{r - q} \le c_2 \le p$, which has a solution $c_2 > 0$ only when $q < r$ and $(r - q)^2 \ge q$.

---

## 3. How the Proofs Work Intuitively

1. **Two-step substitution and $A \ge 1$ contraction (`Basic.lean`, `SchwarzianCriteria.lean`):**  
   Substituting the recurrence twice into its own numerator matches $p + x_{n+2}$ against $A + x_{n+2}$ in the denominator, yielding the universal upper bound $M_{\max}$ for $n \ge 5$ and lower bound $L_{\min}$ for $n \ge 8$. When $A > 1$, the one-step interval map $(a, b) \mapsto \bigl(\frac{p + a}{A + b}, \frac{p + b}{A + a}\bigr)$ forces $(A - 1)(U - L) = 0$; at $A = 1$, Theorems 1.6(a)–(b) partition $(0, 1]$ and $(1, \infty)$ cleanly.
2. **Exact cubic factorization over $\mathbb{C}$ (`Jury.lean`):**  
   The depressed-linear cubic $\lambda^3 - a\lambda^2 + b$ always has a unique negative root $r \in (-1, 0)$; factoring out $\lambda - r$ leaves a quadratic whose linear Jury inequalities hold automatically and whose root product $q = -b/r$ crosses $1$ precisely when $r = -b$, i.e., $(1 - 2A)\bar{x} = A^2$.
3. **Sum-of-squares Schwarzian identity and $A L U = p + 1$ elimination (`SchwarzianCriteria.lean`):**  
   For $p \ge \frac{A}{A^2 + A + 1}$, the three-variable two-step map is decreasing in all three variables on $[A, \infty)^3$, and $2 u^2 Q(u)^2 S\varphi(u) = -12\bigl[((p + 1)u + 2(p - A))^2 + p(A - p)u^2 + 2(p - A)^2\bigr] < 0$ makes $(\varphi \circ \varphi)'^{-1/2}$ strictly convex, ruling out two-cycles whenever $\varphi'(u_*) \ge -1$. For $0 < p \le A$, subtracting the coupled fixed-point equations of $H(u, v)$ cancels to $A L U = p + 1$, reducing two-cycle exclusion to a single quadratic $c_2 u^2 + c_1 u + c_0$.
4. **Eventual log-box contraction and two-phase box tightening at $(3/5, 3/5)$ (`ThompsonContraction.lean`):**  
   Once an orbit stays in $[L, U]^3$, $u^{(n)} = \ln z^{(n)}$ and $\bar{u} = \ln\bar{z}$ both lie in the convex cube $[\ln L, \ln U]^3$, so applying the Mean-Value Theorem to $T^m_{\log}$ along segments to $\bar{u}$ yields geometric contraction without forward box invariance. Forty-five scalar $\psi$ steps shrink $[27/272, 49/9]$ to $[527/1000, 899/500]$, twenty-three $7$-step Euclidean Mean-Value + $\psi$ stages shrink it past the envelope barrier to $[239/250, 261/250]$, and a $4^3$-cell integer-scaled ($S = 10^6$) interval propagation certifies $\|\mathrm{D}(T^8)_{\log}\|_{\infty, (10, 8, 9)} \le \frac{47}{50} < 1$.
5. **Relative-entropy (SAGE) decomposition on Companion #66 (`Companion66.lean`):**  
   At $(a, b, A) = (29/5, 1/10, 1)$ ($c_2 = 5/4$), $1600\,\mathcal{P}(u, v)$ splits into $P_{\mathrm{AGE}}^{(1)}$ (proved $\ge 0$ via ten applications of $1 + \delta \le e^\delta$ whose linear terms cancel identically at barycenter $(1, 1)$) plus $P_{\mathrm{AGE}}^{(2)} = 260 u^2(v - 1)^2 + 100 v(2u + 1)(u - 1)^2 \ge 0$, which simultaneously provides the quantitative quadratic dissipation bound squeezing $(x_n - 2)^2 \to 0$.

---

## 4. One-to-One Map: README, White Paper, and `lean/Statement.lean`

| Result | White Paper (`paper/case-67-global-stability.pdf`) | Plain Mathlib4 Theorem (`lean/Statement.lean`) |
|---|---|---|
| Orbit existence (no `r/0 = 0`), two-step identity, & absorbing box $[L_{\min}, M_{\max}]$ | Theorem 1.1 | `Case67Statements.case67_orbit_existence_and_absorbing_box` |
| Four-parameter unnormalized scaling equivalence ($\alpha, \beta, A, D > 0$) | Theorem 1.2 | `Case67Statements.case67_unnormalized_gas_iff` |
| Unconditional global asymptotic stability for all $A \ge 1, p > 0$ | Theorem 1.3 | `Case67Statements.case67_gas_A_ge_one` |
| Exact complex-root Jury domain & Neimark–Sacker trichotomy ($A_{\mathrm{gold}} = \frac{3-\sqrt{5}}{2}$) | Theorem 1.4 | `Case67Statements.case67_exact_jury_stability_domain` |
| Counterexample $(1/5, 1/2)$ & empty slope set refuting Jin–Li–Sun (2025, Thm. 6) | Proposition 1.5 | `Case67Statements.case67_jin_li_sun_refutation` |
| Single-map negative-Schwarzian GAS criterion & SOS identity in $0 < A < 1$ | Theorem 1.6(a) | `Case67Statements.case67_schwarzian_sum_of_squares_and_gas` |
| Three-piece quadratic GAS criterion in $0 < p \le A < 1$ | Theorem 1.6(b) | `Case67Statements.case67_three_piece_quadratic_gas` |
| Eventual Convex Log-Box Contraction Principle on $(0, \infty)^3$ | Theorem 1.7 | `Case67Statements.case67_eventual_log_box_contraction_gas` |
| Certified $m = 8$ Thompson contraction GAS at $(A, p) = (3/5, 3/5)$ ($\kappa = 47/50$) | Theorem 1.8 | `Case67Statements.case67_benchmark_3div5_thompson_gas` |
| Exact-integer level-0 SAGE Lyapunov certificate & GAS on #66 at $(29/5, 1/10, 1)$ | Theorem 1.9 | `Case67Statements.case66_sage_lyapunov_benchmark_gas` |
| Newton-polytope necessary condition $(r - q)^2 \ge q$ on Companion #66 | Proposition 1.10 | `Case67Statements.case66_newton_polytope_obstruction` |
| Exact log-canonical volume determinants $\vert \det \mathrm{D}T_{\log}\vert  = \frac{e^{u_0}}{A + e^{u_0}} \in (0, 1)$ | Proposition 1.11 | `Case67Statements.case66_and_case67_log_volume_determinants` |

---

## 5. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Accessible overview, proof intuition, theorem map, and verification instructions |
| `paper/case-67-global-stability.pdf` | Self-contained 21-page mathematical white paper (compiled from `paper/case-67-global-stability.tex`) |
| `lean/Statement.lean` | All 12 headline theorems stated purely in Mathlib4 and Lean core types |
| `lean/Case67GlobalStability/` | Modular Lean 4 proofs (`Basic.lean`, `Jury.lean`, `SchwarzianCriteria.lean`, `ThompsonContraction.lean`, `Companion66.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit (`31` declarations) |
| `case-67-global-stability-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_case_67.py` | Fast (`< 1s`) stdlib-only exact-rational, symbolic, & numerical check script |
| `VERIFICATION.md` | Cold rebuild log, SHA-256 digest, `#statement_constants` & `#print axioms` audit table, and check outputs |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip case-67-global-stability-lean.zip -d /tmp/verify-case-67
(cd /tmp/verify-case-67/case-67-global-stability-lean && lake build)
python3 -I checks/verify_case_67.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. E. Camouzis and G. Ladas, *Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Advances in Discrete Mathematics and Applications, vol. 5, Chapman & Hall/CRC, Boca Raton, FL, 2008 (Definition 1.1, pp. 3–4; Theorem 2.3.4, p. 45; Theorems 5.23.2–5.23.3, pp. 150–152; §5.66, pp. 223–225; §5.67, pp. 225–226, Conjectures 5.67.1–5.67.2).
2. V. Chandrasekaran and P. Shah, *Relative entropy relaxations for signomial optimization*, SIAM J. Optim. **26** (2016), no. 2, 1147–1173, [doi:10.1137/140988978](https://doi.org/10.1137/140988978).
3. H. A. El-Morshedy and V. Jiménez López, *Global attractors for difference equations dominated by one-dimensional maps*, J. Difference Equ. Appl. **14** (2008), no. 4, 391–410, [doi:10.1080/10236190701671632](https://doi.org/10.1080/10236190701671632).
4. Y. S. Huang and P. M. Knopf, *Contracting invariant intervals and convergence properties of difference equations*, J. Difference Equ. Appl. **17** (2011), no. 1, 85–102, [doi:10.1080/10236190902976897](https://doi.org/10.1080/10236190902976897) (Theorem 1, pp. 86–87; Theorem 2, pp. 87–88; Theorem 3, pp. 89–90).
5. S. Jin, X. Li, and B. Sun, *Global dynamics of a rational difference equation and its solutions to several conjectures*, Mathematics **13** (2025), no. 7, Art. 1148, 16 pp., [doi:10.3390/math13071148](https://doi.org/10.3390/math13071148) (Lemma 4, p. 5, applied pp. 9–10; Theorem 6, p. 12).
6. M. R. S. Kulenović and G. Ladas, *Dynamics of Second Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, Boca Raton, FL, 2002 (§6.3, pp. 79–83, Theorem 6.3.3, p. 81; Conjecture 6.10.1, p. 124).
7. B. Lemmens and R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Tracts in Mathematics, vol. 189, Cambridge University Press, Cambridge, 2012, [doi:10.1017/CBO9781139026079](https://doi.org/10.1017/CBO9781139026079) (Proposition 2.2.1, p. 35).
8. O. Merino, *Global attractivity of the equilibrium of a difference equation: an elementary proof assisted by computer algebra system*, J. Difference Equ. Appl. **17** (2011), no. 1, 33–41, [doi:10.1080/10236190902932718](https://doi.org/10.1080/10236190902932718).
9. D. Singer, *Stable orbits and bifurcation of maps of the interval*, SIAM J. Appl. Math. **35** (1978), no. 2, 260–267, [doi:10.1137/0135020](https://doi.org/10.1137/0135020).
10. L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science, vol. 12699, Springer, Cham, 2021, pp. 625–635, [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).
11. The mathlib Community, *The Lean mathematical library*, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, New York, 2020, pp. 367–381, [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).
