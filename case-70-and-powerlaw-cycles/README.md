# Critical Period-Six Convergence, Supercritical Compound-Matrix Thresholds, Tropical Somos-4, and Complete Power-Law Two-Cycle Bifurcation

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Status:** `100%` unconditional in Mathlib4 (`0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. What Questions Are Solved Here — and Why They Matter

This package presents complete mathematical proofs and unconditional Lean 4 / Mathlib4 formalizations across four linked problems in nonlinear rational, piecewise-linear max-plus, and polynomial difference equations:

### Part I — Critical Surface $\alpha C^2 = 1$ of Equation #70 and Camouzis–Ladas Conjecture `5.70.1`

In the monograph of E. Camouzis and G. Ladas (*Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, 2008, `doi:10.1201/9781584887669`, §5.70, pp. 228–229), **Equation #70** is

$$
z_{n+3} = \frac{\alpha + z_{n+2}}{C z_{n+1} + z_n}, \qquad n = 0, 1, \dots \qquad (\alpha, C > 0,\; z_0, z_1, z_2 > 0).
$$

Y. S. Huang and P. M. Knopf (*J. Difference Equ. Appl.* **24** (2018), no. 10, 1541–1587, `doi:10.1080/10236198.2018.1506447`, Theorem 3.1, p. 1561) proved that every positive solution of Equation #70 is bounded if and only if $\alpha C^2 \ge 1$. On the critical surface $\alpha C^2 = 1$, G. Spahn and D. Zeilberger (*J. Difference Equ. Appl.* **30** (2024), no. 10, 1733–1746, `doi:10.1080/10236198.2023.2284829`, arXiv:`2306.11929`) gave a semi-rigorous computer-assisted proof of Amleh–Ladas Conjecture 4 at $\alpha = C = 1$, and R. Zeraoulia (Preprints.org, 15 June 2026, `doi:10.20944/preprints202606.1084.v1`) first announced that every positive orbit converges to a six-cycle and that every nonconstant six-periodic solution has prime period $6$.

Proved here independently from first principles in Lean 4 are:
- Complete six-subsequence convergence on the critical surface $\alpha C^2 = 1$ via the normalized coordinate $x_n = C z_n$ ($q = 1/C$), showing that every positive orbit splits into six monotone residue-class subsequences $(z_{6k+i})_{k \ge 0}$ converging to positive limits $\ell_0, \dots, \ell_5$ inside an explicit two-number enclosure between $z_n$ and $z_{n+1}/(C z_{n+2})$, together with a finite-step certificate test for prime period $6$.
- Unconditional resolution of **Camouzis–Ladas Conjecture `5.70.1`** (2008, p. 229): the orbit of $x_{n+3} = (1 + x_{n+2})/(x_{n+1} + x_n)$ from $(2, 2, 2)$ converges to a positive six-cycle of **prime period $6$**, with non-increasing even residue classes and non-decreasing odd residue classes for all $k \ge 0$, and certified six-decimal limit enclosures of width $\le 2.4 \times 10^{-5}$:
  `1.273929 ≤ ℓ_0 ≤ 1.273949`, `2.381358 ≤ ℓ_1 ≤ 2.381382`, `1.869293 ≤ ℓ_2 ≤ 1.869302`, `0.784961 ≤ ℓ_3 ≤ 0.784974`, `0.419924 ≤ ℓ_4 ≤ 0.419929`, `0.534959 ≤ ℓ_5 ≤ 0.534962`.
- Complete classification of constant-initial-triple orbits $z_0 = z_1 = z_2 = t > 0$ (converging to a prime six-cycle whenever $t \ne 1/C$) and parametrization of the full two-parameter manifold of positive critical six-cycles.

### Part II — Supercritical Equation #70 ($\alpha C^2 > 1$): Log-Volume Contraction, Second Compound Matrix, Certified Thompson Basin, and Large-Box Obstruction

In the supercritical regime $\alpha C^2 > 1$, Camouzis–Ladas **Conjecture `4.7.1(a)`** (2008, pp. 132, 228) asks whether the unique positive equilibrium $\bar{z} = (1 + \sqrt{1 + 4(C+1)\alpha}) / (2(C+1))$ attracts every positive orbit in $(0, \infty)^3$. **Global attractivity of $\bar{z}$ across all $(0, \infty)^3$ for $\alpha C^2 > 1$ (`Conjecture 4.7.1(a)`) remains open.** Proved here in Lean 4 are four exact structural and quantitative theorems clarifying both the supercritical mechanism and the obstruction to naive box-contraction arguments:
- **Global log-volume contraction:** Under $u_k = \log z_k$, the logarithmic map $T_{\log}$ satisfies $\det \mathrm{D}T_{\log}(u) = -z_0 / (z_0 + C z_1) \in (-1, 0)$ everywhere on $\mathbb{R}^3$.
- **Positive primitive second multiplicative compound matrix and supercritical threshold:** Following M. Y. Li and J. S. Muldowney (*SIAM J. Math. Anal.* **27** (1996), no. 4, 1070–1083, `doi:10.1137/S0036141094266449`), the second exterior power $\bigwedge^2 \mathrm{D}T_{\log}(u)$ is **entrywise nonnegative** at every $u \in \mathbb{R}^3$ (despite negative signs in $\mathrm{D}T_{\log}$), its cube $(\bigwedge^2 \mathrm{D}T_{\log}(u))^3$ has all $9$ entries **strictly positive** (3-step primitivity), and at the equilibrium $\bar{u}$ one has the exact row-sum equivalence
  

$$
\bigl\|\bigl(\textstyle\bigwedge^2 \mathrm{D}T_{\log}(\bar{u})\bigr)^3\bigr\|_\infty < 1 \iff \theta_3(\bar{z}) < \theta_2(\bar{z}) \iff C \bar{z} > 1 \iff \alpha C^2 > 1
$$

  (with equality $= 1 \iff \alpha C^2 = 1$), forcing complex spectral radius $\rho(\bigwedge^2 \mathrm{D}T_{\log}(\bar{u})) < 1$ whenever $\alpha C^2 > 1$.
- **Certified local pure-Thompson contraction basin:** In unweighted Thompson metric on $(0, \infty)^3$ (B. Lemmens and R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge University Press, 2012, `doi:10.1017/CBO9781139026079`), at $(\alpha, C) = (20, 1)$ around $\bar{z} = (1 + \sqrt{161})/4 \approx 3.422144$, the rational box $B = [67/20, 699/200]^3 = [3.35, 3.495]^3$ satisfies $T^{12}(B) \subseteq B$, $\sup_{u \in \log B} \|\mathrm{D}(T^{12})_{\log}(u)\|_\infty \le \frac{19}{20} < 1$, and exponential orbit convergence at rate $(19/20)^{1/12} < 1$.
- **Large-box corner excursion obstruction (`m = 1` and all fixed `m ≥ 1`):** For every $\alpha, C > 0$ and every fixed horizon $m \ge 1$, large log-cubes $Q_R = [\bar{u} - R, \bar{u} + R]^3$ fail both forward invariance ($T_{\log}^m(Q_R) \not\subseteq Q_R$) and uniform pure-Thompson contraction ($\sup_{Q_R} \|\mathrm{D}(T^m)_{\log}\|_\infty > \frac{3}{2} > 1$).

### Part III — Tropical Somos-4 and Periodic Pattern Repetition at Unit Spectral Radius

For the fourth-order tropical Somos-4 max-plus recurrence of A. P. Fordy and A. N. W. Hone (*Comm. Math. Phys.* **325** (2014), no. 2, 527–584, `doi:10.1007/s00220-013-1867-y`, Example 3.6)

$$
d_{n+4} + d_n = \max(d_{n+3} + d_{n+1},\; 2 d_{n+2}), \qquad n = 0, 1, \dots,
$$

complementing periodic pattern repetition for unbounded trajectories driven by hyperbolic ($|\lambda| > 1$) companion-matrix products (Y. S. Huang and P. M. Knopf, *J. Difference Equ. Appl.* **26** (2020), no. 7, 871–912, `doi:10.1080/10236198.2020.1800660`, §2, pp. 888–903) at **unit spectral radius $\rho(\Pi) = 1$**, proved here in Lean 4 are:
- From the explicit integer seed $(0, 2, 3, 7)$, **every** step $n \ge 0$ selects a **strict** winning branch ($d_{n+3} + d_{n+1} \ne 2 d_{n+2}$, zero ties) with **minimal period $8$** (`+ - + + - + - -`), while the 8-step homogeneous linear companion product $\Pi \in \mathbb{Z}^{4 \times 4}$ is **unipotent** with characteristic polynomial $(X - 1)^4$, sole complex eigenvalue $\mu = 1$, $(\Pi - I)^3 = 0$, and $(\Pi - I)^2 \ne 0$ (a size-$3$ Jordan block), driving exact quadratic divergence $d_n \ge n^2/8$ and $d_n / n^2 \to \frac{1}{8}$.
- From the Fordy–Hone cluster seed $(0, 0, 0, 1)$, $(n^2 - 4)/16 \le d_n$, $d_n / n^2 \to \frac{1}{16}$, and $d_n \to +\infty$.

### Part IV — Complete 5-Regime Classification and Stability of Prime Two-Cycles for $x_{n+2} = x_n^2 + b x_{n+1}^6$

Motivated by Y. S. Huang and P. M. Knopf (*J. Math. Sci. Model.* **9** (2026), no. 2, 94–106, `doi:10.33187/jmsm.1881364`) on global dynamics and bifurcations of second-order nonlinear power-law recurrences, for the prototype asymmetric $(2, 6)$ power-law recurrence

$$
x_{n+2} = x_n^2 + b x_{n+1}^6, \qquad b > 0,
$$

proved here **100% in Lean 4** (with zero external computer algebra) are:
- **Exact ratio bijection:** Ordered positive prime two-cycles $(u, v)$ ($0 < v < u$, $u = u^2 + b v^6$, $v = v^2 + b u^6$) stand in bijection with ratio roots $\{w \in (0, 1) : f(w) = b\}$, where $S_j(w) = \sum_{i=0}^{j-1} w^i$, $u(w) = S_7(w)/S_8(w)$, $v(w) = w u(w)$, $f(w) = w S_8(w)^4 / S_7(w)^5$, and $f(1) = b_0 = \frac{4096}{16807} \approx 0.24370798$.
- **Exact derivative, Descartes transformation, unique fold, and strict unimodality:** $f'(w) = (1 - w) S_8(w)^3 Q(w) / S_7(w)^6$ for a symmetric degree-$12$ reciprocal polynomial $Q(w)$ whose Möbius transform $(1 + t)^{12} Q(t/(1 + t))$ has **exactly one** coefficient sign change on $t > 0$; hence $Q$ has a unique root $w_* \in (0, 1)$ (`0.5766279415 < w_* < 0.5766279416`) at fold peak $b_* = f(w_*)$ (`0.25868852 < b_* < 0.25868854`), and $f$ is strictly increasing on $[0, w_*]$ and strictly decreasing on $[w_*, 1]$.
- **Exact 5-regime count of ordered positive prime two-cycles $(u, v)$ ($0 < v < u$, equivalently unordered prime two-cycles $\{u, v\}$):**
  1. $0 < b < \frac{4096}{16807}$: **1** cycle;
  2. $b = \frac{4096}{16807}$: **1** cycle;
  3. $\frac{4096}{16807} < b < b_*$: **2** cycles;
  4. $b = b_*$: **1** cycle (fold coalescence);
  5. $b > b_*$: **0** cycles.
- **Complete two-step Jacobian multiplier and nonlinear instability classification:** Along the entire branch, the Fréchet Jacobian $J = \mathrm{D}G_b(u, v)$ of $G_b = F_b \circ F_b$ satisfies $P_w(1) = 1 - \operatorname{tr} J + \det J = -(1 - w)^2 Q(w) / S_8(w)^2$ (derived via the exact cancellation $b^2 (u v)^5 = w^7 / S_8(w)^2$) and has distinct real multipliers $0 < \mu_{\mathrm{small}} < \mu_{\mathrm{large}}$ with $\mu_{\mathrm{large}} > 2 u(w) > 1$:
  - **hyperbolic saddle** ($0 < \mu_{\mathrm{small}} < 1 < \mu_{\mathrm{large}}$) for $w \in (0, w_*)$;
  - **nonhyperbolic unstable fold** ($\mu_{\mathrm{small}} = 1 < \mu_{\mathrm{large}}$) at $w = w_*$ ($b = b_*$);
  - **hyperbolic repeller** ($1 < \mu_{\mathrm{small}} < \mu_{\mathrm{large}}$) for $w \in (w_*, 1)$;
  together with nonlinear Lyapunov instability (escape to $+\infty$ in both coordinates from arbitrarily close positive perturbations $x^{(0)} \in (0, \infty)^2$) at **every** positive prime two-cycle, including the nonhyperbolic fold $b = b_*$.

---

## 2. How the Proofs Work Intuitively

1. **Critical Equation #70 (`CriticalSix.lean`, `Enclosure.lean`, `Critical.lean`, `Orbit222.lean`):**  
   In the normalized variable $x_n = C z_n$ with $q = 1/C$, Equation #70 on $\alpha C^2 = 1$ becomes $x_{n+3} = (q + x_{n+2})/(x_{n+1} + q x_n)$, and the neighbor-product ratio $r_n = x_n x_{n+2}/x_{n+1} > 0$ obeys the fractional-linear reflection
   

$$
r_{n+1} = \frac{q + x_{n+2}}{x_{n+2} + q r_n}, \qquad r_{n+1} - 1 = -\frac{q(r_n - 1)}{x_{n+2} + q r_n}, \qquad r_n r_{n+1} - 1 = \frac{x_{n+2}(r_n - 1)}{x_{n+2} + q r_n},
$$

   which strictly reflects $r_n$ across $1$ at every step while contracting $\rho_n = |\log r_n|$. Because $x_m x_{m+3} = r_m r_{m+1}$, step-$3$ log sums $\log x_{n+3j} + \log x_{n+3j+3}$ alternate in sign with decreasing amplitude $\rho_{n+3j} - \rho_{n+3j+1} \ge 0$, locking each mod-$6$ residue class $(x_{n+6k})_{k \ge 0}$ into a monotone sequence trapped *a priori* between $x_n$ and $x_{n+1}/x_{n+2}$. For $(2, 2, 2)$ at $\alpha = C = 1$, $n = 1$ traps $\ell_1 \in [2, 8/3]$ immediately (settling prime period $6$), and exact rational iterates $x_{15}, \dots, x_{19}$ deliver the six-decimal limit enclosures.

2. **Supercritical Equation #70 (`Supercritical70.lean`):**  
   In log coordinates $u = \log z$, the bottom row of $\mathrm{D}T_{\log}(u)$ has two negative entries $-(1 - \theta_2)$ and $-\theta_2$, preventing positivity of $\mathrm{D}T_{\log}$ itself. Passing to $2 \times 2$ minors flips those signs via the upper shift block of $\mathrm{D}T_{\log}$, making $\bigwedge^2 \mathrm{D}T_{\log}(u) \ge 0$ everywhere and $(\bigwedge^2 \mathrm{D}T_{\log}(u))^3 > 0$. Locally around $\bar{z}$ at $(20, 1)$, exact rational interval bounds on the $12$-fold chain-rule Jacobian certify pure-Thompson contraction on $[67/20, 699/200]^3$; globally on large log-cubes $Q_R$, corners $(\bar{z}/\rho, \bar{z}/\rho, \rho \bar{z})$ jump in one step past $\rho^2/(C+1)$, ruling out naive uniform box contraction for any fixed $m \ge 1$.

3. **Tropical Somos-4 (`TropicalSomos4.lean`):**  
   Tropicalizing $x_{n+4} x_n = x_{n+3} x_{n+1} + x_{n+2}^2$ gives a **homogeneous** piecewise-linear max-plus recurrence whose $8$-step block update along $+ - + + - + - -$ is $v_{8(k+1)} = \Pi v_{8k}$ (with zero constant shift). Although $\Pi$ has sole eigenvalue $1$, it carries a size-$3$ unipotent Jordan block $(\Pi - I)^3 = 0 \ne (\Pi - I)^2$: iterating $\Pi^k v_0 = v_0 + k(\Pi - I)v_0 + \binom{k}{2}(\Pi - I)^2 v_0$ with $(\Pi - I)^2 v_0 \ne 0$ generates exact quadratic growth $d_{8k+r} = 8 k^2 + (15 + 2 r) k + c_r$, while the discrete second difference $\Delta_n = (d_{n+3} + d_{n+1}) - 2 d_{n+2}$ cancels both $k^2$ and $k$ identically so all eight branch-comparison gaps stay strictly nonzero forever as $d_n \sim n^2 / 8 \to +\infty$.

4. **Power-Law Two-Cycles (`PowerLaw26.lean`):**  
   Eliminating $b$ between $u = u^2 + b v^6$ and $v = v^2 + b u^6$ at $w = v/u \in (0, 1)$ ($v = w u$) yields $u - w^7 u = u^2 - w^8 u^2$, i.e., $1 - u = w^7(1 - w u)$ and hence $u(1 - w^8) = 1 - w^7$; canceling $1 - w \ne 0$ gives $u(w) = S_7(w)/S_8(w)$ and $b = f(w) = w S_8(w)^4 / S_7(w)^5$. Both $f'(w)$ and $1 - \operatorname{tr}\mathrm{D}G_b + \det\mathrm{D}G_b$ factor through the **same** reciprocal polynomial $Q(w)$ because along the branch $b^2 (u v)^5$ collapses algebraically to $w^7 / S_8(w)^2$, aligning the fold bifurcation $f'(w_*) = 0$ with the multiplier crossing $\mu_{\mathrm{small}}(w_*) = 1$.

---

## 3. One-to-One Map: README, White Paper, and `lean/Statement.lean`

| Result | White Paper (`paper/case-70-and-powerlaw-cycles.pdf`) | Plain Mathlib4 Theorem (`lean/Statement.lean`) |
|---|---|---|
| Positive existence of orbits for Equation #70 | Section 1 | `Case70AndPowerLawStatements.case70_positive_solution_exists` |
| Positive non-vacuity of $x_{n+3}=(1+x_{n+2})/(x_{n+1}+x_n)$ at $(2,2,2)$ | Section 1 | `Case70AndPowerLawStatements.solution_exists` |
| Critical $\alpha C^2 = 1$ period-six convergence & prime-period-6 test | Theorem 2.1 | `Case70AndPowerLawStatements.critical_limit_structure` |
| Explicit two-number enclosure for critical limits | Theorem 2.2 | `Case70AndPowerLawStatements.critical_limit_enclosure` |
| Constant-start $z_0 = z_1 = z_2 = t > 0$ prime six-cycle theorem | Theorem 2.3 | `Case70AndPowerLawStatements.critical_constant_start` |
| Prime-period-6 dichotomy for critical periodic solutions | Theorem 2.4 | `Case70AndPowerLawStatements.critical_periodic_solutions` |
| Two-parameter manifold of positive critical six-cycles | Theorem 2.4 | `Case70AndPowerLawStatements.critical_six_cycle_family` |
| Camouzis–Ladas Conjecture `5.70.1` (prime period $6$ from $(2,2,2)$) | Theorem 2.5(a) | `Case70AndPowerLawStatements.conjecture_5_70_1` |
| Residue-class monotonicity of all six residue classes from $(2,2,2)$ | Theorem 2.5(b) | `Case70AndPowerLawStatements.conjecture_5_70_1_monotone` |
| Six-decimal certified limit enclosures & ratios for $\ell_0, \dots, \ell_5$ | Theorem 2.5(c) | `Case70AndPowerLawStatements.conjecture_5_70_1_limits` |
| Unique equilibrium $\bar{z}$ and global $\det \mathrm{D}T_{\log}(u) \in (-1, 0)$ | Theorem 3.1 | `Case70AndPowerLawStatements.case70_equilibrium_and_log_volume_contraction` |
| Nonnegativity $\bigwedge^2 \mathrm{D}T_{\log}(u) \ge 0$ and 3-step primitivity $M^3 > 0$ | Theorem 3.2(a) | `Case70AndPowerLawStatements.case70_compound_matrix_nonneg_and_primitive` |
| Exact supercritical threshold $\Vert M(\bar{u})^3\Vert_\infty < 1 \iff \alpha C^2 > 1$ | Theorem 3.2(b) | `Case70AndPowerLawStatements.case70_compound_equilibrium_threshold` |
| Certified local Thompson contraction basin $[67/20, 699/200]^3$ at $(20,1)$ | Theorem 3.3 | `Case70AndPowerLawStatements.case70_certified_local_thompson_basin` |
| Explicit one-step large-box corner excursion ($m = 1$) | Theorem 3.4(a) | `Case70AndPowerLawStatements.case70_one_step_corner_excursion` |
| General fixed-horizon large-box excursion obstruction ($\forall m \ge 1$) | Theorem 3.4(b) | `Case70AndPowerLawStatements.case70_general_m_corner_excursion` |
| Existence and uniqueness of tropical Somos-4 sequences | Section 4 | `Case70AndPowerLawStatements.tropical_somos4_exists_unique` |
| Strict period-$8$ pattern, Jordan block $(\Pi-I)^3=0\ne(\Pi-I)^2$, $d_n/n^2\to 1/8$ | Theorem 4.1 | `Case70AndPowerLawStatements.tropical_somos4_strict_periodic_quadratic` |
| Fordy–Hone cluster seed $(0,0,0,1)$ quadratic growth $d_n/n^2 \to 1/16$ | Theorem 4.2 | `Case70AndPowerLawStatements.tropical_somos4_cluster_seed_quadratic` |
| Positive existence of orbits for $x_{n+2} = x_n^2 + b x_{n+1}^6$ | Section 5 | `Case70AndPowerLawStatements.powerlaw_positive_solution_exists` |
| Exact bijection between ordered prime two-cycles and ratio roots $f(w) = b$ | Theorem 5.1 | `Case70AndPowerLawStatements.powerlaw_prime_two_cycle_bijection` |
| Exact branch derivative $f'(w)$ and single-sign-change Descartes transform | Theorem 5.2(a)–(b) | `Case70AndPowerLawStatements.powerlaw_branch_derivative_and_descartes` |
| Unique fold $(w_*, b_*)$, certified brackets, and strict unimodality of $f$ | Theorem 5.2(c) | `Case70AndPowerLawStatements.powerlaw_unique_fold_and_unimodality` |
| Exact 5-regime count (`1, 1, 2, 1, 0`) of positive prime two-cycles | Theorem 5.3 | `Case70AndPowerLawStatements.powerlaw_five_regime_count` |
| Complete two-step Jacobian multiplier & nonlinear escape classification | Theorem 5.4 | `Case70AndPowerLawStatements.powerlaw_two_step_stability_and_instability` |

---

## 4. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Overview, mathematical context, proof intuition, theorem concordance, and verification guide |
| `paper/case-70-and-powerlaw-cycles.pdf` | Self-contained 18-page mathematical white paper (compiled from `paper/case-70-and-powerlaw-cycles.tex`) |
| `lean/Statement.lean` | All 25 headline theorems stated purely in Mathlib4/Init types |
| `lean/Case70PowerLaw/` | Modular Lean 4 proofs (`CriticalSix.lean`, `Enclosure.lean`, `Critical.lean`, `Orbit222.lean`, `Supercritical70.lean`, `TropicalSomos4.lean`, `PowerLaw26.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit across all 25 headline theorems and 16 internal theorems |
| `case-70-and-powerlaw-cycles-lean.zip` | Portable source-only Lean 4 archive (no `.lake/` or build artifacts) |
| `checks/verify_case_70_powerlaw.py` | Fast (`< 0.02s`) stdlib-only exact-rational (`fractions.Fraction`) and high-precision (`decimal`) check script |
| `VERIFICATION.md` | Cold rebuild log, SHA-256 digest, axiom audit summary, check-script output, and PDF build record |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip case-70-and-powerlaw-cycles-lean.zip -d /tmp/verify-case-70
(cd /tmp/verify-case-70/case-70-and-powerlaw-cycles-lean && lake build)
python3 -I checks/verify_case_70_powerlaw.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. A. M. Amleh and G. Ladas, *Convergence to periodic solutions*, J. Difference Equ. Appl. **7** (2001), no. 4, 621–631, [doi:10.1080/10236190108808292](https://doi.org/10.1080/10236190108808292).
2. E. Camouzis and G. Ladas, *Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, Boca Raton, FL, 2008, [doi:10.1201/9781584887669](https://doi.org/10.1201/9781584887669).
3. A. P. Fordy and A. N. W. Hone, *Discrete integrable systems and Poisson algebras from cluster maps*, Comm. Math. Phys. **325** (2014), no. 2, 527–584, [doi:10.1007/s00220-013-1867-y](https://doi.org/10.1007/s00220-013-1867-y).
4. Y. S. Huang and P. M. Knopf, *On the boundedness of solutions of a class of third-order rational difference equations*, J. Difference Equ. Appl. **24** (2018), no. 10, 1541–1587, [doi:10.1080/10236198.2018.1506447](https://doi.org/10.1080/10236198.2018.1506447).
5. Y. S. Huang and P. M. Knopf, *Periodic pattern repetition for unbounded solutions to finite difference equations*, J. Difference Equ. Appl. **26** (2020), no. 7, 871–912, [doi:10.1080/10236198.2020.1800660](https://doi.org/10.1080/10236198.2020.1800660).
6. Y. S. Huang and P. M. Knopf, *Dynamics and bifurcation for a class of second-order nonlinear difference equations*, J. Math. Sci. Model. **9** (2026), no. 2, 94–106, [doi:10.33187/jmsm.1881364](https://doi.org/10.33187/jmsm.1881364).
7. B. Lemmens and R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Tracts in Mathematics, vol. 189, Cambridge University Press, Cambridge, 2012, [doi:10.1017/CBO9781139026079](https://doi.org/10.1017/CBO9781139026079).
8. M. Y. Li and J. S. Muldowney, *A geometric approach to global-stability problems*, SIAM J. Math. Anal. **27** (1996), no. 4, 1070–1083, [doi:10.1137/S0036141094266449](https://doi.org/10.1137/S0036141094266449).
9. G. Spahn and D. Zeilberger, *Experimenting with discrete dynamical systems*, J. Difference Equ. Appl. **30** (2024), no. 10, 1733–1746, [doi:10.1080/10236198.2023.2284829](https://doi.org/10.1080/10236198.2023.2284829) (arXiv:[`2306.11929`](https://arxiv.org/abs/2306.11929)).
10. R. Zeraoulia, *Critical period-six convergence for a third-order rational difference equation*, preprint, Preprints.org, posted 15 June 2026, [doi:10.20944/preprints202606.1084.v1](https://doi.org/10.20944/preprints202606.1084.v1).
