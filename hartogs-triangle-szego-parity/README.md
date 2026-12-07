# Endpoint Blow-Up Rates, Critical Zygmund–Orlicz Spaces, and Parity Alternation for Szegő Projections on Hartogs Triangles

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Kernel Verification:** `0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`, and `#statement_constants` confirms every theorem in `lean/Statement.lean` uses only Mathlib4 and Lean 4 core declarations.  
> **Scope & Transparency on Hypotheses:** Unconditionally formalized in Lean 4 are all concrete boundary measures ($\sigma$ on $b\mathbb{H}$, $\sigma_{n,\kappa}$ for both slice weights $\kappa \equiv 1$ and Euclidean $(2n - 1)$-dimensional Hausdorff weights $\kappa = (\sqrt{2},\dots,\sqrt{2},1)$ on $b\mathbb{H}_n$, and both $d\sigma_{(k)}$ and Euclidean $d\mathcal{H}^3|_{b\mathbb{H}_{(k)}}$ on $b\mathbb{H}_{(k)}$), mutual measure commensurabilities, complete $L^2$ Laurent lattice characterizations and pairwise angular orthogonality, exponent hierarchies (even/odd parity alternation against bulk Bergman on $b\mathbb{H}_{(k)}$ and refutation of the naive $(2n - 1)$ heuristic on $b\mathbb{H}_n$), exact rank-1 singular projection norms and two-sided $|p_\pm - p|^{-\beta}$ lower bounds (with global non-asymptotic bounds and exact endpoint limits $\frac{2}{3}(\frac{7}{6})^{2/3}$ and $4^{-1/3}\frac{2}{3}(\frac{7}{6})^{2/3}$ on $b\mathbb{H}$), outside-range $L^p$ unboundedness, the Lorentz radial substitution and general Orlicz-to-Lorentz rearrangement embedding, and explicit radial counterexamples $f_V$ proving simultaneous unboundedness in $L^{p_-}$, $L^{p_-,\infty}$, $L^1$, and $L^{1,\infty}$ for all $0 \le \beta \le \beta_{\mathrm{crit}}$ (Theorems 1.1(a)–(c), 1.2(a)–(c), 1.3(a)–(c), and 1.4(b)). By contrast, the full multi-mode singular-integral Szegő projections $\mathcal{S}$, $\mathcal{S}_n$, and $\mathcal{S}_{(k)}^\mu$ and their upper-endpoint weak-type $(p_+, p_+)$ singular-integral and product Marcinkiewicz-multiplier bounds (D.-J. Choi and K. D. Koenig, *J. Geom. Anal.* **36** (2026), Art. 374, Theorem 1.1 on $b\mathbb{H}$, the monoidal gauge reduction on $b\mathbb{H}_n$, and the residue-class / $k$-sheeted covering $\Phi_k$ reduction on $b\mathbb{H}_{(k)}$, all proved in full by hand in §§3–5 of the accompanying white paper) are not constructed from scratch in Lean: Theorems 1.1(d), 1.2(d), 1.3(d), and 1.4(a) quantify over an operator $S$ on bounded measurable functions satisfying measurability (`hS_meas`), level-set truncation subadditivity (`hS_sub`), $L^2$ symmetry (`hS_symm`), $L^2$ contractivity (`hL2`), and weak-type $(p_+, p_+)$ (`hweak`), deducing $L^p \leftrightarrow L^{p'}$ norm duality, matching two-sided $|p_\pm - p|^{-\beta}$ upper bounds without complex Riesz–Thorin interpolation, and Lorentz $L^{p_-, 1} \to L^{p_-}$ boundedness.  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (comprehensive MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. Mathematical Context and Main Results

On smooth strongly pseudoconvex boundaries, the Szegő projection is bounded on $L^p$ for all $1 < p < \infty$ and satisfies weak-type $(1,1)$ (E. M. Stein, *Boundary Behavior of Holomorphic Functions of Several Complex Variables*, Princeton Univ. Press, 1972; J. D. McNeal and E. M. Stein, *Math. Z.* **224** (1997), 519–553; L. Lanzani and E. M. Stein, *Duke Math. J.* **166** (2017), 125–176). On product and singular Reinhardt boundaries, full-topological-boundary integration changes both the interior $L^p$ range and the endpoint theory: on the full boundary $\partial\mathbb{D}^n$ of the polydisc, P. M. Knopf (*Indiana Univ. Math. J.* **38** (1989), no. 1, 59–74; *Illinois J. Math.* **35** (1991), no. 2, 331–338) established $L^p$ boundedness for $1 < p < \infty$ via face-to-face Cauchy–Bergman factorizations and discrete rational multipliers while showing failure of weak-type $(1,1)$; on the classical Hartogs triangle $\mathbb{H} = \{|z_1| < |z_2| < 1\} \subset \mathbb{C}^2$, D. Chakrabarti and Y. E. Zeytuncu (*Proc. Amer. Math. Soc.* **144** (2016), 1643–1653) established the bulk Bergman $L^p$ range $(\frac{4}{3}, 4)$ (extended to fat Hartogs triangles $\mathbb{H}_{(k)}$ by L. D. Edholm and J. D. McNeal, *Proc. Amer. Math. Soc.* **144** (2016), 2185–2196; *J. Geom. Anal.* **27** (2017), 2658–2683, and to rational and higher-dimensional Hartogs triangles by L. Chen, *J. Math. Anal. Appl.* **448** (2017), 598–610, and A. B. Christopherson and K. D. Koenig, *Proc. Amer. Math. Soc.* **151** (2023), 1643–1653; *Complex Anal. Oper. Theory* **18** (2024), Paper No. 180; see also Z. Huo and B. D. Wick, *Bull. Lond. Math. Soc.* **52** (2020), 891–906; for Szegő regularity on model worm domains, A. Monguzzi and M. M. Peloso, *Complex Var. Elliptic Equ.* **62** (2017), 1287–1313; for holomorphic function spaces on $\mathbb{H}$, A. Monguzzi, *Math. Nachr.* **294** (2021), 2209–2231; A.-K. Gallagher, P. Gupta, L. Lanzani, and L. Vivas, *Math. Z.* **299** (2021), 2171–2197). Recently, D.-J. Choi and K. D. Koenig (*J. Geom. Anal.* **36** (2026), Art. 374) proved on $(b\mathbb{H}, d\sigma)$ that the full-boundary Szegő projection $\mathcal{S}$ is bounded on $L^p(b\mathbb{H})$ iff $\frac{3}{2} < p < 3$, is weak-type $(3,3)$, and fails weak-type $(\frac{3}{2}, \frac{3}{2})$.

This package provides complete mathematical proofs and Lean 4 formalizations across four main theorems:

1. **Classical 2D Hartogs triangle $b\mathbb{H} \subset \mathbb{C}^2$: two-sided cube-root blow-up and critical $\beta = \frac{1}{2}$ obstruction (`Hartogs2D.lean`, Theorem 1.1):**  
   Rather than asymmetrical $(3 - p)^{-1}$ or $(p - \frac{3}{2})^{-2}$ growth, $\mathcal{S}$ obeys exact two-sided cube-root blow-up at both endpoints:
   

$$
c_+(3 - p)^{-1/3} \le \|\mathcal{S}\|_{L^p(b\mathbb{H}) \to L^p(b\mathbb{H})} \le K_+(3 - p)^{-1/3} \quad (2 \le p < 3), \qquad c_-\bigl(p - \tfrac{3}{2}\bigr)^{-1/3} \le \|\mathcal{S}\|_{L^p(b\mathbb{H}) \to L^p(b\mathbb{H})} \le K_-\bigl(p - \tfrac{3}{2}\bigr)^{-1/3} \quad (\tfrac{3}{2} < p \le 2),
$$

   with the rank-1 projection $P_{0,-1}$ onto $\varphi_{0,-1}(z) = \frac{1}{\sqrt{6}\,\pi z_2}$ achieving global non-asymptotic bounds and exact endpoint limits $\frac{2}{3}(\frac{7}{6})^{2/3} \approx 0.738822$ ($p \uparrow 3^-$) and $4^{-1/3}\frac{2}{3}(\frac{7}{6})^{2/3} \approx 0.465429$ ($p \downarrow \frac{3}{2}^+$). At the failed lower endpoint $p = \frac{3}{2}$, $\mathcal{S}$ maps Lorentz $L^{3/2, 1}(b\mathbb{H}) \to L^{3/2}(b\mathbb{H})$ boundedly and maps Zygmund–Orlicz $L^{3/2}(\operatorname{log^+} L)^\beta(b\mathbb{H}) \to L^{3/2}(b\mathbb{H})$ boundedly **if and only if $\beta > \frac{1}{2}$**: at the critical exponent $\beta = \frac{1}{2}$ (and for all $0 \le \beta \le \frac{1}{2}$), the explicit radial family $f_V$ has uniform Orlicz modular $\le 32\pi^2\sqrt{3}$ while $\mathcal{S} f_V$ diverges simultaneously in $L^{3/2}$, $L^{3/2,\infty}$, $L^1$, and $L^{1,\infty}$.

2. **Higher-dimensional iterated Hartogs triangles $b\mathbb{H}_n = \partial\{z = (z_0,\dots,z_{n-1}) \in \mathbb{C}^n : |z_0| < |z_1| < \dots < |z_{n-1}| < 1\}$ ($n \ge 2$) (`IteratedHartogs.lean`, Theorem 1.2):**  
   In $0$-indexed coordinates $(z_0, \dots, z_{n-1}) \in \mathbb{C}^n$, for both the slice boundary measure ($\kappa \equiv 1$) and exact $(2n - 1)$-dimensional Euclidean Hausdorff measure ($\kappa = (\sqrt{2},\dots,\sqrt{2},1)$), a Laurent monomial $z^\alpha$ belongs to $L^2(b\mathbb{H}_n)$ iff $\alpha_0 \ge 0$ and $\sum_{j=0}^m \alpha_j \ge -m$ for all $1 \le m \le n - 1$ (forming a complete orthogonal basis of $H^2(b\mathbb{H}_n)$). Because $\psi_{\min}^{(n)}(z) = (z_1\cdots z_{n-1})^{-1}$ belongs to $H^2(b\mathbb{H}_n)$ with total radial degree $-(n - 1)$, the naive boundary heuristic $\bigl(\frac{2n-1}{2n-2}, 2n - 1\bigr)$ fails for every $n \ge 3$: the exact $L^p$ range of $\mathcal{S}_n$ is
   

$$
p_-(n) = \frac{2n - 1}{n} < p < \frac{2n - 1}{n - 1} = p_+(n),
$$

   strictly narrower than the bulk Bergman range $\bigl(\frac{2n}{n+1}, \frac{2n}{n-1}\bigr)$ in every dimension $n \ge 2$, with two-sided blow-up $|p_\pm(n) - p|^{-(n-1)/(2n-1)}$, Lorentz $L^{p_-(n), 1} \to L^{p_-(n)}$ boundedness, and critical Zygmund–Orlicz exponent $\beta_{\mathrm{crit}}(n) = \frac{n - 1}{n}$.

3. **Fat Hartogs triangles $b\mathbb{H}_{(k)} \subset \mathbb{C}^2$ ($k \ge 1$) and even/odd parity alternation (`FatHartogs.lean`, Theorem 1.3):**  
   For both $d\sigma_{(k)}$ and Euclidean $3$-dimensional Hausdorff measure $d\mathcal{H}^3|_{b\mathbb{H}_{(k)}}$, $z_1^m z_2^n \in L^2(b\mathbb{H}_{(k)})$ iff $m + k n \ge -m_k$ with $m_k = \lfloor\frac{k+1}{2}\rfloor$ (attained by $\psi_{\min}^{(k)}(z) = z_1^{\lfloor k/2\rfloor} z_2^{-1}$), and $\mathcal{S}_{(k)}^\mu$ is bounded on $L^p(b\mathbb{H}_{(k)}, \mu)$ iff $p \in \bigl(\frac{k+2}{k+2-m_k}, \frac{k+2}{m_k}\bigr)$, alternating by parity against Edholm and McNeal's bulk Bergman range $\bigl(\frac{2k+2}{k+2}, \frac{2k+2}{k}\bigr)$:

   | Degree $k$ | $m_k = \lfloor\frac{k+1}{2}\rfloor$ | $\psi_{\min}^{(k)}(z)$ | Boundary Szegő $(p_-(k), p_+(k))$ | Bulk Bergman $(\frac{2k+2}{k+2}, \frac{2k+2}{k})$ | Comparison | Blow-Up / $\beta_{\mathrm{crit}}(k)$ |
   |---|---|---|---|---|---|---|
   | $k = 1$ (odd) | $1$ | $z_2^{-1}$ | $(\frac{3}{2}, 3)$ | $(\frac{4}{3}, 4)$ | Strictly narrower | $\frac{1}{3}$ / $\frac{1}{2}$ |
   | $k = 2$ (even) | $1$ | $z_1 z_2^{-1}$ | $(\frac{4}{3}, 4)$ | $(\frac{3}{2}, 3)$ | **Strictly wider** | $\frac{1}{4}$ / $\frac{1}{3}$ |
   | $k = 3$ (odd) | $2$ | $z_1 z_2^{-1}$ | $(\frac{5}{3}, \frac{5}{2})$ | $(\frac{8}{5}, \frac{8}{3})$ | Strictly narrower | $\frac{2}{5}$ / $\frac{2}{3}$ |
   | $k = 4$ (even) | $2$ | $z_1^2 z_2^{-1}$ | $(\frac{3}{2}, 3)$ | $(\frac{5}{3}, \frac{5}{2})$ | **Strictly wider** | $\frac{1}{3}$ / $\frac{1}{2}$ |

4. **Self-adjoint Marcinkiewicz midpoint reflection and Orlicz-to-Lorentz core (`MarcinkiewiczAndOrlicz.lean`, Theorem 1.4):**  
   Using clamped bounded phase witnesses $g_N(x) = \min(|S f(x)|^{p-1}, N + 1)\frac{S f(x)}{|S f(x)|}$, Theorem 1.4(a) establishes exact $L^p \leftrightarrow L^{p'}$ norm duality on finite measure spaces, reflects the midpoint $p_{\mathrm{mid}} = \frac{2+q}{2}$ to $r_0 = \frac{2+q}{q} \in (1, 2)$ to eliminate the spurious $(p - 2)^{-1}$ factor without complex Riesz–Thorin interpolation, proves two-sided $|q - p|^{-1/q}$ and $|p - q'|^{-1/q}$ upper bounds using $(q - p)^{-1/p} \le e^{1/4}(q - p)^{-1/q}$ ($0 < q - p \le 1$), and derives Lorentz $L^{q', 1} \to L^{q'}$ boundedness via Kolmogorov's set-integral inequality. Theorem 1.4(b) proves the decreasing-rearrangement embedding $\int_0^{M_0} f_*(t)t^{-1/q}\,dt \lesssim M_0^{1-1/q} + (q\int_0^\infty \psi(s)^{-(q-1)}ds)^{1/q}(\int_0^{M_0} f_*^{q'}\psi(\operatorname{log^+} f_*)\,dt)^{1-1/q}$.

---

## 2. Structural Mechanisms

- **Taking the $p$-th root as $p \uparrow q^-$ produces $(q - p)^{-1/q}$, not $(q - p)^{-1}$:** Real-variable Marcinkiewicz interpolation between $L^2 \to L^2$ and weak-type $(q, q)$ yields $\|S f\|_{L^p}^p \lesssim (q - p)^{-1}\|f\|_{L^p}^p$; extracting the $p$-th root at $p \uparrow q^-$ gives exponent $-1/q$ ($-1/3$ on $b\mathbb{H}$, $-\frac{n-1}{2n-1}$ on $b\mathbb{H}_n$, and $-\frac{m_k}{k+2}$ on $b\mathbb{H}_{(k)}$), transferred to $p \downarrow q'^+$ by $L^2$ self-adjointness.
- **Boundary expulsion of $z_2^{-1}$ at $k = 2$ flips Szegő wider than Bergman:** On the bulk domain $\mathbb{H}_{(2)} = \{|z_1|^2 < |z_2| < 1\}$, $\int_{\mathbb{H}_{(2)}} |z_2|^{-2}\,dV = 4\pi^2\int_0^1 r_2^{-2}\bigl(\int_0^{\sqrt{r_2}} r_1\,dr_1\bigr)r_2\,dr_2 = 2\pi^2\int_0^1 dr_2 < \infty$, so $z_2^{-1} \in A^2(\mathbb{H}_{(2)})$; on the boundary face $E_{1,2} = \{|z_1|^2 = |z_2|\}$, $|z_2|^{-2} r^{k+1}\,dr = r^{-4}\cdot r^3\,dr = r^{-1}\,dr$ diverges logarithmically, expelling $z_2^{-1}$ from $H^2(b\mathbb{H}_{(2)})$ and widening the $L^p$ range from $(\frac{3}{2}, 3)$ to $(\frac{4}{3}, 4)$.
- **$k$-sheeted proper holomorphic covering $\Phi_k(\theta_1, \theta_2) = (k\theta_1 - \theta_2, \theta_2)$ tames $d\mathcal{H}^3$:** Under the irrational Jacobian $\sqrt{1 + k^2 r^{2(k-1)}}$, the ratio $\Lambda_{r_0}$ between $d\mathcal{H}^3$ and $d\sigma_{(k)}$ multipliers violates the product Marcinkiewicz condition in raw $(m, n)$ coordinates along fixed-$s$ rays, but satisfies $|\partial_j^{\alpha_1}\partial_s^{\alpha_2}\Lambda_{r_0}(j, s)| \lesssim (j + 1)^{-\alpha_1}(s + 1)^{-\alpha_2}$ in sheared $(j, s) \in \mathbb{N}^2$ coordinates pulled back via $\Phi_k : \mathbb{T}^2 \to \mathbb{T}^2$.

---

## 3. One-to-One Concordance: README, White Paper, and `lean/Statement.lean`

| Result | White Paper | Plain Mathlib4 Theorem (`lean/Statement.lean`) | Scope |
|---|---|---|---|
| Surface mass $\frac{10\pi^2}{3}$, $\varphi_{0,-1}$ moments, angular orthogonality & radial Hölder | Theorem 1.1(a) | `HartogsSzegoParityStatements.hartogs2d_surface_mass_moments_and_orthogonality` | Unconditional |
| Exact rank-1 norm $N_0(p)$, cube-root limits & outside-range blow-up on $b\mathbb{H}$ | Theorem 1.1(b) | `HartogsSzegoParityStatements.hartogs2d_rank_one_blowup_and_asymptotic_constants` | Unconditional |
| Lorentz radial identity & critical $\beta = \frac{1}{2}$ counterexample $f_V$ on $b\mathbb{H}$ | Theorem 1.1(c) | `HartogsSzegoParityStatements.hartogs2d_lorentz_identity_and_critical_orlicz_counterexample` | Unconditional |
| Conditional cube-root upper bounds, $L^{3/2,1} \to L^{3/2}$ & $\beta > \frac{1}{2}$ on $b\mathbb{H}$ | Theorem 1.1(d) | `HartogsSzegoParityStatements.hartogs2d_conditional_upper_bounds_and_lorentz_orlicz` | Explicit hyp. |
| Iterated $b\mathbb{H}_n$ exponents, Bergman inclusion & $(2n - 1)$ refutation ($n \ge 3$) | Theorem 1.2(a) | `HartogsSzegoParityStatements.iterated_hartogs_exponents_and_naive_refutation` | Unconditional |
| $\sigma_{n,\mathrm{slice}} \asymp \sigma_{n,\mathrm{euclid}}$, moments, $\mathcal{L}_n$ & $\psi_{\min}^{(n)}$ divergence | Theorem 1.2(b) | `HartogsSzegoParityStatements.iterated_hartogs_measures_moments_and_laurent_lattice` | Unconditional |
| Two-sided $\vert p_\pm(n)-p\vert^{-\gamma(n)}$ blow-up & $\beta_{\mathrm{crit}}(n) = \frac{n-1}{n}$ failure | Theorem 1.2(c) | `HartogsSzegoParityStatements.iterated_hartogs_unconditional_blowup_and_critical_orlicz` | Unconditional |
| Conditional $\vert p_\pm(n)-p\vert^{-\gamma(n)}$ upper bounds & $L^{p_-(n),1} \to L^{p_-(n)}$ on $b\mathbb{H}_n$ | Theorem 1.2(d) | `HartogsSzegoParityStatements.iterated_hartogs_conditional_upper_bounds` | Explicit hyp. |
| Even/odd parity alternation on fat Hartogs $b\mathbb{H}_{(k)}$ vs. bulk Bergman | Theorem 1.3(a) | `HartogsSzegoParityStatements.fat_hartogs_parity_alternation` | Unconditional |
| $d\sigma_{(k)} \asymp d\mathcal{H}^3$, Laurent lattice $\mathcal{L}_{(k)}$ & expulsion of $z_2^{-1}$ ($k \ge 2$) | Theorem 1.3(b) | `HartogsSzegoParityStatements.fat_hartogs_measures_and_laurent_lattice` | Unconditional |
| Two-sided $\vert p_\pm(k)-p\vert^{-m_k/(k+2)}$ blow-up & $\beta_{\mathrm{crit}}(k)$ failure on $b\mathbb{H}_{(k)}$ | Theorem 1.3(c) | `HartogsSzegoParityStatements.fat_hartogs_unconditional_blowup_and_critical_orlicz` | Unconditional |
| Conditional $\vert p_\pm(k)-p\vert^{-m_k/(k+2)}$ upper bounds & $L^{p_-(k),1} \to L^{p_-(k)}$ on $b\mathbb{H}_{(k)}$ | Theorem 1.3(d) | `HartogsSzegoParityStatements.fat_hartogs_conditional_upper_bounds` | Explicit hyp. |
| Self-adjoint $L^p \leftrightarrow L^{p'}$ duality, midpoint reflection & Lorentz $L^{q',1} \to L^{q'}$ | Theorem 1.4(a) | `HartogsSzegoParityStatements.self_adjoint_duality_and_two_sided_marcinkiewicz` | Explicit hyp. |
| Orlicz-to-Lorentz decreasing-rearrangement embedding & $\beta > \frac{1}{q-1}$ iff | Theorem 1.4(b) | `HartogsSzegoParityStatements.orlicz_to_lorentz_rearrangement_embedding` | Unconditional |

---

## 4. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Scope and hypothesis disclosure, mathematical overview, concordance, and build instructions |
| `paper/hartogs-triangle-szego-parity.pdf` | Self-contained 16-page mathematical white paper (compiled from `.tex`) |
| `lean/Statement.lean` | All 14 headline theorems stated purely in Mathlib4 and Lean 4 core types |
| `lean/HartogsSzegoParity/` | Modular Lean 4 proofs (`MarcinkiewiczAndOrlicz.lean`, `Hartogs2D.lean`, `IteratedHartogs.lean`, `FatHartogs.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit |
| `hartogs-triangle-szego-parity-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_hartogs_szego_parity.py` | Fast (`~0.02s`) stdlib-only numerical & quadrature verification suite |
| `VERIFICATION.md` | Cold rebuild log, SHA-256 digest, axiom audit table, and check output |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip hartogs-triangle-szego-parity-lean.zip -d /tmp/verify-hartogs-triangle-szego-parity
(cd /tmp/verify-hartogs-triangle-szego-parity/hartogs-triangle-szego-parity-lean && lake build)
python3 -I checks/verify_hartogs_szego_parity.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. D. Chakrabarti and Y. E. Zeytuncu, *$L^p$ mapping properties of the Bergman projection on the Hartogs triangle*, Proc. Amer. Math. Soc. **144** (2016), no. 4, 1643–1653, [doi:10.1090/proc/12820](https://doi.org/10.1090/proc/12820).
2. L. Chen, *The $L^p$ boundedness of the Bergman projection for a class of bounded Hartogs domains*, J. Math. Anal. Appl. **448** (2017), no. 1, 598–610, [doi:10.1016/j.jmaa.2016.11.024](https://doi.org/10.1016/j.jmaa.2016.11.024).
3. D.-J. Choi and K. D. Koenig, *Sharp $L^p$ regularity of the Szegő projection on the Hartogs triangle*, J. Geom. Anal. **36** (2026), Art. 374, 31 pp., [doi:10.1007/s12220-026-02617-4](https://doi.org/10.1007/s12220-026-02617-4).
4. A. B. Christopherson and K. D. Koenig, *Weak-type regularity of the Bergman projection on rational Hartogs triangles*, Proc. Amer. Math. Soc. **151** (2023), no. 4, 1643–1653.
5. A. B. Christopherson and K. D. Koenig, *Endpoint behavior of the Bergman projection on a class of $n$-dimensional Hartogs triangles*, Complex Anal. Oper. Theory **18** (2024), no. 8, Paper No. 180, [doi:10.1007/s11785-024-01624-z](https://doi.org/10.1007/s11785-024-01624-z).
6. L. D. Edholm and J. D. McNeal, *The Bergman projection on fat Hartogs triangles: $L^p$ boundedness*, Proc. Amer. Math. Soc. **144** (2016), no. 5, 2185–2196, [doi:10.1090/proc/12878](https://doi.org/10.1090/proc/12878).
7. L. D. Edholm and J. D. McNeal, *Bergman subspaces and subkernels: degenerate $L^p$ mapping and zeroes*, J. Geom. Anal. **27** (2017), no. 4, 2658–2683, [doi:10.1007/s12220-017-9777-2](https://doi.org/10.1007/s12220-017-9777-2).
8. A.-K. Gallagher, P. Gupta, L. Lanzani, and L. Vivas, *Hardy spaces for a class of singular domains*, Math. Z. **299** (2021), no. 3–4, 2171–2197, [doi:10.1007/s00209-021-02755-1](https://doi.org/10.1007/s00209-021-02755-1).
9. Z. Huo and B. D. Wick, *Weak-type estimates for the Bergman projection on the polydisc and the Hartogs triangle*, Bull. Lond. Math. Soc. **52** (2020), no. 5, 891–906, [doi:10.1112/blms.12369](https://doi.org/10.1112/blms.12369).
10. P. M. Knopf, *Mapping properties of the Szegő operator for the bidisc*, Indiana Univ. Math. J. **38** (1989), no. 1, 59–74, [doi:10.1512/iumj.1989.38.38002](https://doi.org/10.1512/iumj.1989.38.38002).
11. P. M. Knopf, *$L^p$ and Sobolev space mapping properties of the Szegő operator for the polydisc*, Illinois J. Math. **35** (1991), no. 2, 331–338, [doi:10.1215/ijm/1255987901](https://doi.org/10.1215/ijm/1255987901).
12. L. Lanzani and E. M. Stein, *The Cauchy integral in $\mathbb{C}^n$ for domains with minimal smoothness*, Adv. Math. **264** (2014), 776–830, [doi:10.1016/j.aim.2014.07.016](https://doi.org/10.1016/j.aim.2014.07.016); see also *The Cauchy–Szegő projection for domains in $\mathbb{C}^n$ with minimal smoothness*, Duke Math. J. **166** (2017), no. 1, 125–176, [doi:10.1215/00127094-3714757](https://doi.org/10.1215/00127094-3714757).
13. J. D. McNeal and E. M. Stein, *The Szegö projection on convex domains*, Math. Z. **224** (1997), no. 4, 519–553, [doi:10.1007/PL00004593](https://doi.org/10.1007/PL00004593).
14. A. Monguzzi, *Holomorphic function spaces on the Hartogs triangle*, Math. Nachr. **294** (2021), no. 11, 2209–2231, [doi:10.1002/mana.201900477](https://doi.org/10.1002/mana.201900477).
15. A. Monguzzi and M. M. Peloso, *Regularity of the Szegő projection on model worm domains*, Complex Var. Elliptic Equ. **62** (2017), no. 9, 1287–1313, [doi:10.1080/17476933.2016.1250409](https://doi.org/10.1080/17476933.2016.1250409) ([arXiv:1602.02615](https://arxiv.org/abs/1602.02615)).
16. E. M. Stein, *Boundary Behavior of Holomorphic Functions of Several Complex Variables*, Mathematical Notes, vol. 11, Princeton Univ. Press, Princeton, NJ, 1972.
