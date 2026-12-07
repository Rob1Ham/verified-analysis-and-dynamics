# Nonconvergent Bounded Orbits in the Third-Order Rational Difference Equations `#94` and `#176`

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Lean 4 Status:** `15` pure-Mathlib4 headline theorems in `lean/Statement.lean` (`0 sorry`, `0` custom `axiom`, `0 native_decide`; `#statement_constants` verifies 100% of statement constants reside in `[Init, Mathlib]`, and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).  
> **Classical Interface Disclosure:** All algebraic, spectral, non-resonance, transversality, Taylor-remainder, Kuznetsov first-Lyapunov-coefficient (`d = -8291/1833192 < 0` for `#94` and `d = -9587/2146176 < 0` for `#176`), uniform eventual boundedness, circle-lift aperiodicity, and topological/Intermediate-Value/uncountability theorems are proved unconditionally in Lean 4. Because smooth center-manifold reduction and planar Neimark–Sacker invariant-curve existence are not yet in Mathlib4, the classical existence of compact forward-invariant curves $\Gamma_C \subset (0, \infty)^3$ with continuous rotation number $\rho(C) \to \arccos(2/3)/(2\pi)$ as $C \uparrow C^\ast$ (J. E. Marsden and M. McCracken, *The Hopf Bifurcation and Its Applications*, 1976, Theorems 2.1, 2.3, and 6.2; M. R. Herman, *Publ. Math. IHÉS* **49** (1979), Ch. II, Propositions 2.3, 2.7, and 5.3) enters `conjecture_5_94_2_conditional` and `conjecture_5_176_2_conditional` as an explicit, transparent pure-Mathlib4 hypothesis.  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. What Questions Are Solved Here — and Why They Matter

Consider the third-order rational difference equation

$$
x_{n+1} = \frac{\alpha + \beta x_n + x_{n-2}}{C x_{n-1} + x_{n-2}}, \qquad n = 0, 1, 2, \dots,
$$

with parameters $\alpha \ge 0$, $\beta > 0$, $C > 0$ and positive initial conditions $x_{-2}, x_{-1}, x_0 \in (0, \infty)$. In the systematic numbering of E. Camouzis and G. Ladas (*Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Chapman & Hall/CRC, 2008), this equation is designated **`#94`** when $\alpha = 0$ (§5.94, pp. 269–270) and **`#176`** when $\alpha > 0$ (§5.176, p. 383).

In 2007, P. M. Knopf and Y. S. Huang (*J. Difference Equ. Appl.* **13** (2007), no. 11, 1059–1063) established two foundational results across all $\alpha \ge 0$, $\beta > 0$, $C > 0$:
1. **Uniform eventual positive boundedness** (Theorem 1, pp. 1060–1061, confirming Conjecture 1 of A. M. Amleh, E. Camouzis, and G. Ladas, *J. Difference Equ. Appl.* **12** (2006), 637–650): every positive solution enters an explicit compact interval $[L, U] \subset (0, \infty)$ depending only on $(\alpha, \beta, C)$ for all $n \ge 9$.
2. **Exact local stability boundary** (Theorem 2, p. 1061): the unique positive equilibrium $\bar{x}$, defined by $(C + 1)\bar{x}^2 - (\beta + 1)\bar{x} - \alpha = 0$, satisfies $Q > 0$ in the locally asymptotically stable regime and $Q < 0$ in the linearly unstable regime, where
   

$$
Q := C\bar{x}^2 + (2 - \beta)\bar{x} + \beta - 1,
$$

   and at $Q = 0$ ($\bar{x} \ne 1$) its linearized characteristic polynomial factors into a stable real root in $(-1, 1)$ and a conjugate pair on the unit circle.

Camouzis and Ladas subsequently posed **Conjecture 5.94.2** (p. 270, for $\alpha = 0$) and **Conjecture 5.176.2** (p. 383, for $\alpha > 0$): *show that `#94` and `#176` admit positive solutions that converge neither to $\bar{x}$ nor to any periodic solution.* (Subsequent Neimark–Sacker analyses by Z. He and J. Qiu, *J. Difference Equ. Appl.* **19** (2013), no. 9, 1513–1522, `doi:10.1080/10236198.2013.764998`, and M. Aloqeili and A. Shareef, *Fundam. J. Math. Appl.* **2** (2019), no. 1, 40–49, treat single-lag constant-shift denominators $1 + x_{n-1}$ (`#91`) and $A + x_{n-1}$ rather than the homogeneous two-lag denominator $C x_{n-1} + x_{n-2}$ of `#94` and `#176`.)

This package establishes:
1. **Unconditional exact $\mathbb{Q}(i\sqrt{5})$ supercritical Neimark–Sacker certificates for both `#94` and `#176` (`neimark_sacker_hypotheses_case_94`, `neimark_sacker_hypotheses_case_176`):**
   - **Equation `#94` ($\alpha = 0$)** at $(\beta, C^\ast) = (5, \frac{1}{2})$: unique positive equilibrium $\bar{x} = 4$, characteristic polynomial $\frac{1}{6}(2z + 1)(3z^2 - 4z + 3)$ with roots $-\frac{1}{2}$ and $\lambda, \bar{\lambda} = \frac{2 \pm i\sqrt{5}}{3}$ ($\lambda^n \ne 1$ for all $n \ge 1$, $\arccos(2/3)/(2\pi) \notin \mathbb{Q}$), strict transversality $m'(\frac{1}{2}) = -\frac{40}{207} < 0$ ($|\lambda|'(\frac{1}{2}) = -\frac{20}{207}$), Kuznetsov first Lyapunov coefficient $d_{94} = -\frac{8291}{1{,}833{,}192} \approx -0.00452271 < 0$, and uniform positive boundedness.
   - **Equation `#176` ($\alpha = \frac{4}{3} > 0$)** at $(\alpha, \beta, C^\ast) = (\frac{4}{3}, \frac{11}{3}, \frac{1}{4})$: moving equilibrium $\bar{x}(C) = \frac{7 + \sqrt{61 + 12C}}{3(C + 1)}$ with $\bar{x}(\frac{1}{4}) = 4$ and $Q_{176}(C) = (4 - \bar{x}(C))(\bar{x}(C) + 1)$, characteristic polynomial $\frac{1}{15}(5z + 3)(3z^2 - 4z + 3)$ sharing the **exact same** unit-circle pair $\frac{2 \pm i\sqrt{5}}{3}$ alongside $-\frac{3}{5} \in (-1, 1)$, strict transversality $m'(\frac{1}{4}) = -\frac{5}{18} < 0$ ($|\lambda|'(\frac{1}{4}) = -\frac{5}{36}$), Kuznetsov first Lyapunov coefficient $d_{176} = -\frac{9587}{2{,}146{,}176} \approx -0.00446701 < 0$, and uniform positive boundedness.
2. **Complete Lean 4 deduction of uncountably many nonconvergent parameters (`conjecture_5_94_2_conditional`, `conjecture_5_176_2_conditional`):**  
   Granting the classical Marsden–McCracken / Herman invariant-curve and continuous-rotation-number principle on $(C^\ast - \delta, C^\ast)$, in **every** left neighborhood $(C^\ast - \varepsilon, C^\ast)$ ($\varepsilon > 0$, $C^\ast = \frac{1}{2}$ or $\frac{1}{4}$) the set of parameters $C$ admitting positive bounded solutions that converge neither to a constant nor to any periodic sequence of any period $k \ge 1$ is **uncountable**.

---

## 2. Why Naive Approaches Fail

- **Linear instability plus boundedness does not exclude periodic locking:** Knowing $Q < 0$ and $x_n \in [L, U]$ only proves trajectories starting near $\bar{x}$ leave small neighborhoods of $\bar{x}$ while staying bounded; in 3D discrete dynamics, such orbits frequently converge to attracting periodic cycles inside Arnold tongues.
- **Generic boundary points live in intractable algebraic number fields:** At a generic point on $Q = 0$ with $\alpha > 0$, $\bar{x} = \frac{\beta + 1 + \sqrt{(\beta + 1)^2 + 4\alpha(C + 1)}}{2(C + 1)}$ and the unit-circle roots lie in nested quadratic extensions, making exact normal-form verification cumbersome.
- **Denjoy's $C^2$ theorem does not apply to general Neimark–Sacker curves:** Center manifolds and graph-transform invariant curves possess only finite smoothness, so topological conjugacy to an irrational rotation cannot be invoked without extra regularity assumptions that fail generically away from the bifurcation point.

---

## 3. How the Proofs Work Intuitively

1. **Shared $\mathbb{Q}(i\sqrt{5})$ arithmetic across `#94` and `#176` (`Spectrum.lean`, `Case176Exact.lean`):**  
   Choosing $(\alpha, \beta, C^\ast) = (0, 5, \frac{1}{2})$ for `#94` and $(\alpha, \beta, C^\ast) = (\frac{4}{3}, \frac{11}{3}, \frac{1}{4})$ for `#176` makes $61 + 12C^\ast = 64 = 8^2$, locking both equilibria at $\bar{x} = 4$ and factoring both characteristic cubics through $3z^2 - 4z + 3 = 0$. Every eigenvector, resolvent $(I - J)^{-1}$ and $(\lambda^2 I - J)^{-1}$, and multilinear inner product in Kuznetsov's $\mathbb{R}^3$ formula `(5.54)` lies in the single quadratic field $\mathbb{Q}(i\sqrt{5})$.
2. **Real-root polynomial elimination for 1D transversality (`Transversality.lean`, `Case176Exact.lean`):**  
   Instead of invoking a multivariable complex implicit function theorem, we parameterize $C = C_{\mathrm{par}}(r)$ along the simple real root ($r_0 = -\frac{1}{2}$ for `#94`; $r_0 = -\frac{3}{5}$ for `#176` via the polynomial resultant identity eliminating $(C + 1)\bar{x}$), invert $C_{\mathrm{par}}$ by the 1D real inverse function theorem in Mathlib4, factor out $z - r(C)$, and differentiate the exact Vieta product $m(C)$ of the conjugate pair.
3. **Rank-one Taylor jet (`Lyapunov.lean`, `Case176Exact.lean`):**  
   At $(4 + x, 4 + y, 4 + z)$, the scalar update collapses to $4 + \ell(h)/(1 + L(h))$ where $\ell$ is the linear gradient and $L$ depends only on $(x, y)$. The geometric identity $(1 + L)^{-1} = 1 - L + L^2 - L^3/(1 + L)$ yields the exact symmetric bilinear and trilinear Taylor tensors $B, T$ and an explicit rational bound on the quartic remainder ($\le \frac{5}{144}\|h\|_\infty^4$ for `#94` and $\le \frac{23}{720}\|h\|_\infty^4$ for `#176` on $|x|, |y| \le 1$).
4. **Denjoy-free topological nonconvergence (`NonconvergenceDeduction.lean`):**  
   Because $\rho(C) \to \arccos(2/3)/(2\pi) \notin \mathbb{Q}$ continuously as $C \uparrow C^\ast$, either $\rho$ is constant (hence irrational on the whole interval, which is uncountable) or $\rho$ takes two distinct values and crosses uncountably many irrationals by the Intermediate Value Theorem. Whenever $\rho(C) \notin \mathbb{Q}$, $F_C$ has no periodic point on the compact invariant set $\Gamma_C$; if an orbit on $\Gamma_C$ satisfied $x_n - p_n \to 0$ for a $k$-periodic sequence $(p_n)$, then $F_C^{nk}(X_0) \to P = (p_0, p_1, p_2) \in \Gamma_C$ by closedness of $\Gamma_C$ and $F_C^k(P) = P$ by continuity of $F_C^k$ on $(0, \infty)^3$, a contradiction.

---

## 4. One-to-One Map: README, White Paper, and `lean/Statement.lean`

| Result | White Paper (`paper/nonconvergent-bounded-orbits-94-176.pdf`) | Plain Mathlib4 Theorem (`lean/Statement.lean`) |
|---|---|---|
| Uniform eventual positive absorbing bounds ($[L, U]$) | Theorem 2.1 | `uniform_eventual_absorbing_bounds` |
| Shared unit-circle spectrum $\frac{2 \pm i\sqrt{5}}{3}$, $\lambda^n \ne 1$, $\frac{\theta_0}{2\pi} \notin \mathbb{Q}$ | Proposition 3.1 | `shared_unit_circle_spectrum` |
| Herman (1979) circle-lift aperiodicity ($\rho \notin \mathbb{Q} \implies$ no periodic point) | Lemma 2.7 | `herman_circle_lift_aperiodic` |
| `#94` equilibrium $\bar{x}(C) = \frac{6}{C+1}$, 3D fixed point, $Q_{94}$ sign | Proposition 3.2 | `equilibrium_and_boundary_case_94` |
| `#94` Fréchet derivative, moving cubic, critical factorization | Proposition 3.3 | `linearization_and_spectrum_case_94` |
| `#94` transversality $m'(\frac{1}{2}) = -\frac{40}{207}$, $\vert\lambda\vert'(\frac{1}{2}) = -\frac{20}{207}$ | Proposition 3.4 | `transversality_case_94` |
| `#94` Taylor tensors, quartic bound, $d_{94} = -\frac{8291}{1833192} < 0$ | Proposition 3.5 | `taylor_and_lyapunov_case_94` |
| `#94` complete supercritical Neimark–Sacker certificate | Theorem 1.1 | `neimark_sacker_hypotheses_case_94` |
| Conjecture 5.94.2 uncountable-parameter nonconvergence (`#94`) | Theorem 1.3 | `conjecture_5_94_2_conditional` |
| `#176` moving $\bar{x}(C)$ at $(\frac{4}{3}, \frac{11}{3})$, $Q_{176} = (4 - \bar{x})(\bar{x} + 1)$ | Proposition 4.1 | `equilibrium_and_boundary_case_176` |
| `#176` Fréchet derivative, moving cubic, shared unit-circle factor | Proposition 4.2 | `linearization_and_spectrum_case_176` |
| `#176` transversality $m'(\frac{1}{4}) = -\frac{5}{18}$, $\vert\lambda\vert'(\frac{1}{4}) = -\frac{5}{36}$ | Proposition 4.3 | `transversality_case_176` |
| `#176` Taylor tensors, quartic bound, $d_{176} = -\frac{9587}{2146176} < 0$ | Proposition 4.4 | `taylor_and_lyapunov_case_176` |
| `#176` complete supercritical Neimark–Sacker certificate ($\alpha = \frac{4}{3} > 0$) | Theorem 1.2 | `neimark_sacker_hypotheses_case_176` |
| Conjecture 5.176.2 uncountable-parameter nonconvergence (`#176`) | Theorem 1.3 | `conjecture_5_176_2_conditional` |

---

## 5. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Accessible overview, classical-interface disclosure, proof intuition, theorem map, and verification guide |
| `paper/nonconvergent-bounded-orbits-94-176.pdf` | Self-contained 19-page mathematical white paper (compiled offline from `.tex`) |
| `lean/Statement.lean` | All 15 headline theorems stated purely in Mathlib4 types |
| `lean/NonconvergentOrbits/` | Modular Lean 4 proofs (`AbsorbingBox.lean`, `PrintedBounds.lean`, `Spectrum.lean`, `Equilibrium.lean`, `Linearization.lean`, `Transversality.lean`, `Lyapunov.lean`, `Case176Exact.lean`, `NonconvergenceDeduction.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit |
| `nonconvergent-bounded-orbits-94-176-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_nonconvergent_94_176.py` | Fast (`< 1s`) stdlib-only 3-route exact `ℚ(i√5)` & numerical check script |
| `VERIFICATION.md` | Cold rebuild log, SHA-256 digest, axiom audit output, and hygiene verification record |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip nonconvergent-bounded-orbits-94-176-lean.zip -d /tmp/verify-nonconvergent-bounded-orbits-94-176
(cd /tmp/verify-nonconvergent-bounded-orbits-94-176/nonconvergent-bounded-orbits-94-176-lean && lake build)
python3 -I checks/verify_nonconvergent_94_176.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. A. M. Amleh, E. Camouzis, and G. Ladas, *On the boundedness character of rational equations, part 2*, J. Difference Equ. Appl. **12** (2006), no. 6, 637–650, [doi:10.1080/10236190500539279](https://doi.org/10.1080/10236190500539279).
2. M. Aloqeili and A. Shareef, *Neimark–Sacker bifurcation of a third order difference equation*, Fundam. J. Math. Appl. **2** (2019), no. 1, 40–49, [doi:10.33401/fujma.527572](https://doi.org/10.33401/fujma.527572).
3. E. Camouzis and G. Ladas, *Dynamics of Third-Order Rational Difference Equations with Open Problems and Conjectures*, Advances in Discrete Mathematics and Applications, vol. 5, Chapman & Hall/CRC, Boca Raton, FL, 2008.
4. Z. He and J. Qiu, *Neimark–Sacker bifurcation of a third-order rational difference equation*, J. Difference Equ. Appl. **19** (2013), no. 9, 1513–1522, [doi:10.1080/10236198.2013.764998](https://doi.org/10.1080/10236198.2013.764998).
5. M. R. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des rotations*, Publ. Math. Inst. Hautes Études Sci. **49** (1979), 5–233, [doi:10.1007/BF02684798](https://doi.org/10.1007/BF02684798).
6. P. M. Knopf and Y. S. Huang, *On the boundedness and local stability of $x_{n+1} = (\alpha + \beta x_n + x_{n-2})/(C x_{n-1} + x_{n-2})$*, J. Difference Equ. Appl. **13** (2007), no. 11, 1059–1063, [doi:10.1080/10236190701414801](https://doi.org/10.1080/10236190701414801).
7. P. M. Knopf and Y. S. Huang, *On the boundedness character of some rational difference equations*, J. Difference Equ. Appl. **14** (2008), no. 7, 769–777, [doi:10.1080/10236190701852695](https://doi.org/10.1080/10236190701852695).
8. Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Applied Mathematical Sciences, vol. 112, Springer-Verlag, New York, 2004.
9. J. E. Marsden and M. McCracken, *The Hopf Bifurcation and Its Applications*, Applied Mathematical Sciences, vol. 19, Springer-Verlag, New York, 1976, [doi:10.1007/978-1-4612-6374-6](https://doi.org/10.1007/978-1-4612-6374-6).
