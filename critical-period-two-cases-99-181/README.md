# Global Period-Two Convergence, Geometric Contraction, and Strict Normal Hyperbolicity for Critical Third-Order Rational Difference Equations (Cases 99 and 181)

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Status:** `100%` unconditional in Mathlib4 (`0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. What Questions Are Solved Here — and Why They Matter

Consider the five-parameter third-order rational difference equation

$$
x_{n+1} = \frac{\alpha + \gamma x_{n-1} + \delta x_{n-2}}{B x_n + D x_{n-2}}, \qquad n = 0, 1, \dots,
$$

with $\alpha \ge 0$, $\gamma, \delta, B, D > 0$, and arbitrary positive initial data $x_{-2}, x_{-1}, x_0 > 0$. In the classification of E. Camouzis and G. Ladas (*Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, 2008, `doi:10.1201/9781584887669`), this family unifies **Equation #99** ($\alpha = 0$, §5.99, pp. 279–280) and **Equation #181** ($\alpha > 0$, §5.181, pp. 391–392). Rescaling $y_n = (D/\delta) x_n$ brings the critical balance $\gamma = \delta$ to the normalized form

$$
x_{n+1} = \frac{\alpha + x_{n-1} + x_{n-2}}{B x_n + x_{n-2}}, \qquad n = 0, 1, \dots \qquad (\alpha \ge 0,\; B > 0),
$$

where prime period-two cycles $\dots, U, V, U, V, \dots$ exist and sweep out the one-dimensional hyperbola

$$
\mathcal{H}_{\alpha, B} = \bigl\{(U, V) \in (0, \infty)^2 : (1 + B) U V = \alpha + U + V\bigr\}.
$$

This package resolves three linked sets of open problems and conjectures at the critical threshold $\gamma = \delta$:

1. **Equation #99 ($\alpha = 0$): Conjectures `5.99.1(b)` and `5.99.3` (Camouzis–Ladas 2008, p. 280).**  
   In 2012, Y. S. Huang and P. M. Knopf (*J. Difference Equ. Appl.* **18** (2012), no. 1, 27–55, `doi:10.1080/10236198.2010.491826`) proved that every positive solution of Equation #99 is bounded whenever $0 < \gamma \le \delta$ (settling **Open Problem `5.99.1`** and removing the redundant boundedness hypothesis at $\gamma = \delta$) and established prime period-two convergence on an explicit large-middle cone $x_{-1} \ge M \ge \rho^\rho$, $x_{-2}, x_0 \le x_{-1}^{1/3}$. We prove unconditionally in Lean 4 that for **every** $B > 0$ and **every** positive initial triple $(x_{-2}, x_{-1}, x_0) \in (0, \infty)^3$, $(x_{2k})$ and $(x_{2k+1})$ converge geometrically to positive limits $(U, V) \in \mathcal{H}_{0, B}$ (settling Conjectures `5.99.1(b)` and `5.99.3`), alongside complete Lean 4 formalizations of subcritical boundedness ($0 < \gamma \le \delta$) and large-middle prime two-cycle separation ($0 < U < V$).

2. **Equation #181 ($\alpha > 0$): Conjecture `5.181.2` Without Boundedness (Camouzis–Ladas 2008, p. 391).**  
   Camouzis and Ladas conjectured that at $\gamma = 1$, every *bounded* positive solution with $\alpha, B > 0$ converges to a period-two solution. Direct collation of E. Camouzis (*J. Difference Equ. Appl.* **12** (2006), no. 1, 69–94, `doi:10.1080/10236190500405166`, cited as `[49]` on p. 391 of the monograph) shows that its Theorems 2.1, 3.1, and 4.1 treat only twenty-two single-lag denominator equations ($A + x_n$, $A + x_{n-1}$, or $A + x_{n-2}$) and never cover Equation #181 ($B x_n + x_{n-2}$). We prove unconditionally in Lean 4—**without assuming boundedness**—that every positive solution at $\gamma = \delta$ is bounded away from $0$ and $\infty$ and converges geometrically to a positive two-cycle $(U, V) \in \mathcal{H}_{\alpha, B}$.

3. **Cycle Selection, Strict Normal Hyperbolicity, and Isochrons (Open Problems `4.3.1–4.3.3`, Camouzis–Ladas 2008, p. 126).**  
   Addressing Open Problems `4.3.1–4.3.3` of Camouzis and Ladas (2008, p. 126) and Open Problem `2.9.4` of Kulenović and Ladas (2002, pp. 43–44) for third-order critical recurrences, we prove in Lean 4 that at **every** point $(U, V) \in \mathcal{H}_{\alpha, B}$ ($\alpha \ge 0, B > 0$), the $3 \times 3$ Jacobian of the two-step map $G = T^2$ at $(U, V, U)$ has characteristic polynomial $(z - 1)(z^2 - \tau z + \Delta)$, satisfies all three strict Jury stability inequalities $|\Delta| < 1$, $1 + \Delta - \tau > 0$, $1 + \Delta + \tau > \frac{1}{2}$, and has both transverse complex eigenvalues strictly inside the open unit disk ($|\mu_2|, |\mu_3| < 1$). Combining `energy_geometric` with Lean-verified scalar and noncommutative discrete Grönwall product bounds establishes in the white paper that the limiting cycle-selection map $\Phi_\infty : (0, \infty)^3 \to \mathcal{H}_{\alpha, B}$ is real-analytic ($C^\omega$), obeys an explicit compact-box Lipschitz constant $L_{\mathrm{Lip}}(K)$, and foliates tubular neighborhoods of the cycle curve into smooth codimension-$1$ stable isochrons.

---

## 2. Why Naive Approaches Fail at $\gamma = \delta$

- **A continuum of equilibria of $T^2$, not an isolated fixed point:** Because every point of the unbounded hyperbola $\mathcal{H}_{\alpha, B}$ generates a stationary two-cycle $(U, V, U)$ of $G = T^2$, any global Lyapunov functional must vanish identically along the entire curve $\mathcal{M}_{\alpha, B}$ while still contracting transversely across all scales in $(0, \infty)^3$.
- **Failure of componentwise monotonicity:** The update function $(u, v, w) \mapsto (\alpha + v + w)/(B u + w)$ has lag-two partial derivative $\partial_w = (B u - \alpha - v)/(B u + w)^2$, which changes sign across $(0, \infty)^3$. Standard monotone-map trichotomies therefore do not apply.
- **Breakdown of the monograph's algebraic period-two criterion:** Theorem 4.3.1 of Camouzis–Ladas (2008, p. 120) requires $\beta(\delta + D) = \delta(\beta + B) = 0$, whereas here $\beta = 0$ and $\delta(\beta + B) = \delta B > 0$.

---

## 3. How the Proofs Work Intuitively

1. **Hexagonal logarithmic same-parity contraction (`Case99Parity.lean`, `Case181Parity.lean`):**  
   Scale $t_n = (1 + B)x_n$, $p = B/(1 + B) \in (0, 1)$, and $s = (1 + B)\alpha \ge 0$, and track same-parity log-ratios $X_n = \log(x_{n+2}/x_n)$. Because $\gamma = 1$ gives $t_{n-1}$ and $t_{n-2}$ equal unit weights in $s + t_{n-1} + t_{n-2}$, grouping $s$ with $t_{n+1}$ inside the modified height $H_n = (s + t_{n+1})/t_n$ yields an exact five-term identity whose logarithm reduces by the Mean Value Theorem to the secant update
   

$$
X_{n+2} = (1 - a_n)(X_{n+1} - X_n) + \ell_n X_n, \qquad a_n, \ell_n \in (0, 1).
$$

   In the $(X, Y)$-plane, the unit ball of $E_n = \max(|X_n|, |X_{n+1}|, |X_{n+1} - X_n|)$ is a centrally symmetric hexagon. Convex decompositions give $E_{n+1} \le E_n \le E_{-2}$ at **every** step, trapping $a_n \in [\eta, 1 - \eta]$. Meanwhile $H_n H_{n+1} \ge (t_{n+1}/t_n)(t_{n+2}/t_{n+1}) = e^{X_n} \ge e^{-E_{-2}}$ forces $\max(H_n, H_{n+1}) \ge e^{-E_{-2}/2}$, so $1 - \ell \ge \delta_0$ holds on at least one of every two consecutive steps, contracting all three coordinates of $E$ within three steps: $E_{n+3} \le (1 - \eta^2\delta_0) E_n = q E_n$.

2. **Subcritical parity warmup and large-middle descent (`PositiveBounds.lean`, `PositiveWindows.lean`, `PositiveRun.lean`, `Separation.lean`):**  
   For $\alpha = 0$ and $0 < \gamma < 1$, $E_n$ need not be monotone, but adjacent sums $y_n + y_{n+1} \ge s_0 > 0$ yield a positive floor $y_n \ge m_0 > 0$, and any long high-parity excursion ratchets the opposite parity geometrically past $\theta = \frac{\gamma}{B+1} + \frac{1-\gamma}{2} > \frac{\gamma}{B+1}$, turning the next high step into an affine contraction. At $\gamma = 1$, large-middle data $x_{-1} \ge \rho^\rho$, $x_{-2}, x_0 \le x_{-1}^{1/3}$ enter an invariant separation box in $N = \lceil K_B^6 \rceil$ pairs of steps, certifying $0 < U < V$.

3. **Log-coordinate companion Jacobian, Jury stability, and adapted-norm discrete Grönwall (`NormalHyperbolicity.lean`):**  
   Conjugating the Fréchet Jacobian $\mathrm{D}G(U, V, U)$ by $\operatorname{diag}(U, V, U)$ turns $J = \mathrm{D}G(U, V, U)$ into a product of two $3 \times 3$ log-companion matrices $M = J_{\mathrm{odd}} J_{\mathrm{even}}$ fixing the hyperbola tangent vector and having characteristic polynomial $(z - 1)(z^2 - \tau z + \Delta)$ with $\tau = p^2 + 1 - (a_u + a_v)$ and $\Delta = (p - a_u)(p - a_v)$ ($a_u = 1 - \frac{1}{(1+B)U} \in (0, 1)$, $a_v = 1 - \frac{1}{(1+B)V} \in (0, 1)$). Elementary polynomial identities verify $|\Delta| < 1$, $1 + \Delta - \tau = (1 - p)(a_u + a_v) + a_u a_v > 0$, and $1 + \Delta + \tau > (1 - p)^2 + p^2 \ge \frac{1}{2}$ everywhere on $\mathcal{H}_{\alpha, B}$, forcing $|z| < 1$ for every complex root of $z^2 - \tau z + \Delta = 0$. Finite-horizon adapted seminorms $\Phi_N(w) = \max_{0 \le j \le N}\|A^j w\|$ then bound noncommutative perturbed Jacobian products $\prod_{k=0}^{m-1}(A + E_k)$ uniformly in $m$.

---

## 4. One-to-One Map: README, White Paper, and `lean/Statement.lean`

| Result | White Paper (`paper/critical-period-two-cases-99-181.pdf`) | Plain Mathlib4 Theorem (`lean/Statement.lean`) |
|---|---|---|
| Existence of recurrence sequences for all initial triples | Theorem 1.1(a) | `CriticalPeriodTwoStatements.solution_exists` |
| Unified critical convergence ($\alpha \ge 0$, normalized) | Theorem 1.1(a) | `CriticalPeriodTwoStatements.critical_case_alpha_nonneg` |
| Unified critical convergence ($\gamma = \delta$, 5-parameter) | Theorem 1.1(b) | `CriticalPeriodTwoStatements.critical_case_original_coefficients` |
| Unconditional persistence & boundedness ($0 < m \le x_n \le M$) | Theorem 1.1(c) | `CriticalPeriodTwoStatements.bounded_and_persists_at_gamma_eq_delta` |
| Conjecture `5.99.3` (parity convergence for all $B > 0$) | Theorem 1.2(a) | `CriticalPeriodTwoStatements.conjecture_5_99_3` |
| Conjecture `5.99.3` (printed $p_{n+2} = p_n$, $x_n - p_n \to 0$) | Theorem 1.2(a) | `CriticalPeriodTwoStatements.conjecture_5_99_3_as_printed` |
| Conjecture `5.99.1(b)` ($0 < B \le 1 + \sqrt{2}$) | Theorem 1.2(b) | `CriticalPeriodTwoStatements.conjecture_5_99_1_b` |
| Case #99 four-parameter critical convergence ($\gamma = \delta$) | Theorem 1.2(c) | `CriticalPeriodTwoStatements.case_99_original_coefficients` |
| Open Problem `5.99.1` (boundedness at $\gamma = B = 1$) | Theorem 1.2(d) | `CriticalPeriodTwoStatements.open_problem_5_99_1` |
| Subcritical and critical boundedness ($0 < \gamma \le 1$, normalized) | Theorem 1.2(d) | `CriticalPeriodTwoStatements.subcritical_gamma_le_one_boundedness` |
| Subcritical and critical boundedness ($0 < \gamma \le \delta$, 4-parameter) | Theorem 1.2(d) | `CriticalPeriodTwoStatements.subcritical_gamma_le_delta_boundedness` |
| Conjecture `5.181.2` without boundedness ($\alpha, B > 0$) | Theorem 1.3(a) | `CriticalPeriodTwoStatements.conjecture_5_181_2` |
| Conjecture `5.181.2` (printed $p_{n+2} = p_n$, $x_n - p_n \to 0$) | Theorem 1.3(a) | `CriticalPeriodTwoStatements.conjecture_5_181_2_as_printed` |
| Conjecture `5.181.2` five-parameter form ($\gamma = \delta$) | Theorem 1.3(b) | `CriticalPeriodTwoStatements.conjecture_5_181_2_original_coefficients` |
| Unconditional persistence & boundedness for Case #181 | Theorem 1.3(b) | `CriticalPeriodTwoStatements.bounded_at_gamma_one` |
| Three-step contraction $E_{n+1} \le E_n$, $E_{n+3} \le q E_n$ | Theorem 1.4(a) | `CriticalPeriodTwoStatements.energy_contraction` |
| Explicit geometric rate $r = q^{1/3}$ & $\sum \vert X_n\vert \le \frac{3E_{-2}}{1-q}$ | Theorem 1.4(b) | `CriticalPeriodTwoStatements.energy_geometric` |
| Hyperbola parameterization & equilibrium $U = V \iff U = \bar{x}_{\alpha,B}$ | Theorem 1.5(a) | `CriticalPeriodTwoStatements.two_cycle_hyperbola_characterization` |
| Log-limit enclosure & open-set prime two-cycle criterion ($U \ne V$) | Theorem 1.5(b) | `CriticalPeriodTwoStatements.prime_two_cycle_of_small_initial_energy` |
| Large-middle prime two-cycle cone ($0 < U < V$) | Theorem 1.5(c) | `CriticalPeriodTwoStatements.large_middle_prime_two_cycle` |
| Explicit prime period-two witness ($U \ne V$) for Case #99 | Theorem 1.5(d) | `CriticalPeriodTwoStatements.case_99_limits_can_differ` |
| Explicit prime period-two witness ($U \ne V$) for Case #181 | Theorem 1.5(d) | `CriticalPeriodTwoStatements.case_181_limits_can_differ` |
| Equilibrium realization ($U = V = \bar{x}_{\alpha,B}$) | Theorem 1.5(d) | `CriticalPeriodTwoStatements.equilibrium_limits_can_coincide` |
| Fréchet Jacobian $\mathrm{D}G(U,V,U)$, tangent fixpoint, & $(z-1)(z^2 - \tau z + \Delta)$ | Theorem 1.6(a) | `CriticalPeriodTwoStatements.two_cycle_jacobian_charpoly` |
| Strict Jury inequalities & normal hyperbolicity ($\vert z\vert < 1$ on $\mathbb{C}$) | Theorem 1.6(b) | `CriticalPeriodTwoStatements.two_cycle_normal_hyperbolicity` |
| Scalar discrete Grönwall bound $\prod_{k < m}(1 + C r^k) \le \exp(C/(1-r))$ | Theorem 1.7(a) | `CriticalPeriodTwoStatements.discrete_gronwall_prod_le_exp` |
| Noncommutative iterated-Jacobian discrete Grönwall bound | Theorem 1.7(b) | `CriticalPeriodTwoStatements.iterated_jacobian_gronwall_bound` |

*(Theorem 4.1 of the white paper combines Theorems 1.4, 1.6, and 1.7 analytically to establish quantitative compact-box Lipschitz continuity $L_{\mathrm{Lip}}(K)$, global real-analyticity $C^\omega$, and codimension-$1$ stable isochrons of $\Phi_\infty$.)*

---

## 5. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Accessible overview, proof intuition, theorem map, and verification instructions |
| `paper/critical-period-two-cases-99-181.pdf` | Self-contained 19-page mathematical white paper (compiled from `.tex`) |
| `lean/Statement.lean` | All 27 headline theorems stated purely in Mathlib4/Init types |
| `lean/CriticalPeriodTwo/` | Modular Lean 4 proofs (`Case99Parity.lean`, `Case181Parity.lean`, `PositiveBounds.lean`, `PositiveWindows.lean`, `PositiveRun.lean`, `Separation.lean`, `NormalHyperbolicity.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit |
| `critical-period-two-cases-99-181-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_cases_99_181.py` | Fast (`< 0.3s`) stdlib-only exact-rational, Jury, and Lipschitz check script |
| `VERIFICATION.md` | Cold rebuild record, SHA-256 digest, axiom audit output, and check summary |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip critical-period-two-cases-99-181-lean.zip -d /tmp/verify-critical-period-two-cases-99-181
(cd /tmp/verify-critical-period-two-cases-99-181/critical-period-two-cases-99-181-lean && lake build)
python3 -I checks/verify_cases_99_181.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. A. M. Amleh and G. Ladas, *Convergence to periodic solutions*, J. Difference Equ. Appl. **7** (2001), no. 4, 621–631, [doi:10.1080/10236190108808292](https://doi.org/10.1080/10236190108808292).
2. Dž. Burgić, S. Kalabušić, and M. R. S. Kulenović, *Period-two trichotomies of a difference equation of order higher than two*, Sarajevo J. Math. **4(16)** (2008), no. 1, 73–90.
3. E. Camouzis, *On the boundedness of some rational difference equations*, J. Difference Equ. Appl. **12** (2006), no. 1, 69–94, [doi:10.1080/10236190500405166](https://doi.org/10.1080/10236190500405166).
4. E. Camouzis, R. DeVault, and G. Papaschinopoulos, *On the recursive sequence $x_{n+1} = (\gamma x_{n-1} + \delta x_{n-2})/(x_n + x_{n-2})$*, Adv. Difference Equ. **2005** (2005), no. 1, 31–40, [doi:10.1155/ADE.2005.31](https://doi.org/10.1155/ADE.2005.31).
5. E. Camouzis, C. H. Gibbons, and G. Ladas, *On period-two convergence in rational equations*, J. Difference Equ. Appl. **9** (2003), no. 5, 535–540, [doi:10.1080/1023619031000076533](https://doi.org/10.1080/1023619031000076533).
6. E. Camouzis and G. Ladas, *Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, Boca Raton, FL, 2008, [doi:10.1201/9781584887669](https://doi.org/10.1201/9781584887669).
7. E. Camouzis, G. Ladas, and H. D. Voulov, *On the dynamics of $x_{n+1} = (\alpha + \gamma x_{n-1} + \delta x_{n-2})/(A + x_{n-2})$*, J. Difference Equ. Appl. **9** (2003), no. 8, 731–738, [doi:10.1080/1023619021000042153](https://doi.org/10.1080/1023619021000042153).
8. Y. S. Huang and P. M. Knopf, *Boundedness and some convergence properties of the difference equation $x_{n+1} = (\gamma x_{n-1} + \delta x_{n-2})/(B x_n + D x_{n-2})$*, J. Difference Equ. Appl. **18** (2012), no. 1, 27–55, [doi:10.1080/10236198.2010.491826](https://doi.org/10.1080/10236198.2010.491826).
9. S. Kalikow, P. M. Knopf, Y. S. Huang, and G. Nyerges, *Convergence properties in the nonhyperbolic case $x_{n+1} = x_{n-1}/(1 + f(x_n))$*, J. Math. Anal. Appl. **326** (2007), no. 1, 456–467, [doi:10.1016/j.jmaa.2006.03.018](https://doi.org/10.1016/j.jmaa.2006.03.018).
10. M. R. S. Kulenović and G. Ladas, *Dynamics of Second Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, Boca Raton, FL, 2002, [doi:10.1201/9781420035384](https://doi.org/10.1201/9781420035384).
11. W. T. Patula and H. D. Voulov, *On the oscillation and periodic character of a third order rational difference equation*, Proc. Amer. Math. Soc. **131** (2003), no. 3, 905–909, [doi:10.1090/S0002-9939-02-06611-X](https://doi.org/10.1090/S0002-9939-02-06611-X).
