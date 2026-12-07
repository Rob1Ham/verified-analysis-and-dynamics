# Certified Lower Bounds Above One for the Euclidean Heat Maximal Operator and the Dimension-26 Exterior Extinction Threshold

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Status:** `100%` unconditional in Mathlib4 (`0 sorry`, `0` custom `axiom`, `0 native_decide`; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. What Questions Are Solved Here — and Why They Matter

For an integrable function $f \in L^1(\mathbb{R}^n)$, compare two central maximal operators of harmonic analysis:
- the **centered Euclidean-ball Hardy–Littlewood maximal operator**
  

$$
\mathcal{M}^{(n)} f(x) = \sup_{r > 0} \frac{1}{|B(x, r)|}\int_{B(x, r)} |f(y)|\,dy,
$$

- and the **Gaussian heat maximal operator**
  

$$
\mathcal{H}_*^{(n)} f(x) = \sup_{t > 0} \left|\int_{\mathbb{R}^n} (4\pi t)^{-n/2} e^{-|x - y|^2/(4t)} f(y)\,dy\right|,
$$

with best weak-type $(1, 1)$ constants $c_n = \|\mathcal{M}^{(n)}\|_{L^1 \to L^{1,\infty}}$ and $h_n = \|\mathcal{H}_*^{(n)}\|_{L^1 \to L^{1,\infty}}$.

Since E. M. Stein and J.-O. Strömberg (*Ark. Mat.* **21** (1983), 259–269) proved $c_n = O(n)$ via Cesàro heat averages and Hopf–Dunford–Schwartz ergodic theory (Theorem 3, pp. 264–265) alongside the pointwise comparison $\mathcal{M}^{(n)} f \le A_n \mathcal{H}_*^{(n)}|f|$ with $A_n \sim \sqrt{\pi n}$ (Theorem 4, pp. 265–266), and P. M. Knopf (*Ark. Mat.* **24** (1986), 103–118; *Pacific J. Math.* **129** (1987), 77–84; see also H.-Q. Li, *Pacific J. Math.* **263** (2013), no. 1, 253–256) established harmonic-measure projection and ergodic heat integration-by-parts bounds on $S^{n-1}$ with tangent-hyperplane Euclidean recovery, bounding $h_n$ has stood at the core of the dimension-free maximal-function program (most recently $h_n = O(\log n)$ and $c_n = O(\sqrt{n}\log n)$ in D. Spector and C. B. Stockdale, `arXiv:2609.05377v2`, 2026).

This package settles two concrete quantitative questions about $\mathcal{H}_*^{(n)}$:

1. **Does the weak-$(1,1)$ heat constant $h_n$ jump strictly above $1$?**  
   In 2026, V. Ciccone, M. Hormozi, J. Madrid, J. Niksiński, and B. Wróbel (`arXiv:2610.10247v1`) proved that for every $1 < p < \infty$ and every $n \ge 1$, the strong $L^p(\mathbb{R}^n)$ norm of $\mathcal{H}_*^{(n)}$ is **exactly** $p/(p - 1)$, so $\lim_{p \downarrow 1}(p - 1)\|\mathcal{H}_*^{(n)}\|_{L^p \to L^p} = 1$. We prove unconditionally in Lean 4 that the weak-$(1,1)$ endpoint jumps strictly above $1$:
   

$$
c_n \ge h_n \ge h_2 \ge \left(\frac{12{,}200}{12{,}109}\right)^2 > 1.0150866 \quad (n \ge 2), \qquad c_n \ge h_n \ge h_3 \ge \left(\frac{2100}{2089}\right)^3 > 1.0158803 \quad (n \ge 3).
$$

2. **In which dimensions does the exterior partial-balayage heat potential stay strictly below $2\kappa$?**  
   Under Laplacian partial balayage ($-\Delta u + \kappa\mathbf{1}_\Omega = \nu$, $\Omega = \{u > 0\}$), Yongxi Lin (*Two partial balayage principles for weak-type estimates*, 2026, Principle 2, §3.2, pp. 6–7; Corollary 4.1, §4.2, p. 8; §4.5, pp. 10–11) showed that $\sup_{x \in \Omega^c,\, t > 0} H_t^{(n)}\nu(x) \le C_\Delta(n)\kappa$ for an explicit variational constant $C_\Delta(n)$. In parabolic Rellich and cube-root Tauberian reductions, exterior square-function terms act on the excess $(H_t^{(n)}\nu - 2\kappa)_+$. We prove unconditionally in Lean 4 that $C_\Delta(n)$ is strictly increasing in $n$, satisfies $C_\Delta(n) < \sqrt{n}$ ($n \ge 2$), and obeys the **exact dimensional phase transition**
   

$$
C_\Delta(n) < 2 \iff 1 \le n \le 26 \qquad \bigl(C_\Delta(26) \approx 1.98445 < 2 < C_\Delta(27) \approx 2.01069\bigr),
$$

   forcing complete extinction of $(H_t^{(n)}\nu - 2\kappa)_+$ and its exterior temporal square function across all dimensions $1 \le n \le 26$, alongside the same-point temporal Harnack inequality $t(-\partial_t H_t f(x))_+/H_t f(x) \le \sqrt{\frac{1}{2}n\log n}$ for $n \ge 2$.

---

## 2. Why Naive Approaches Fail

- **Single bumps never beat $1$:** Because the heat kernel integrates to $1$ and is positive, $H_t^{(n)}\mathbf{1}_B(x) < 1$ everywhere for any measurable set $B$, giving weak-$(1,1)$ ratio at most $1$.
- **Single 1D gap-plus-atom truncation dilutes to $1$:** Removing $(-1, 1)$ from Lebesgue measure on $\mathbb{R}$ and placing $2\delta_0$ at the origin creates a heat wave strictly above $1$ on $[-1, 1]$, but its total mass on $\mathbb{R}$ is infinite. Truncating to $[-R, R]$ gives mass $2R$ while the excess lives only on $(-1, 1)$, so the gain over $1$ decays as $O(1/R) \to 0$.
- **Floating-point interval arithmetic is not a kernel proof:** Numerically plotting a 1D periodic heat profile is easy, but a genuine Lean 4 proof with `0 native_decide` and `0` custom axioms requires rational special-function enclosures proved sound from real calculus.

---

## 3. How the Proofs Work Intuitively

1. **Multi-scale lacunary block-tensoring (`CertifiedHeatLowerBounds.lean`):**  
   Periodize the gap-plus-atom measure on period $P > 2$ with atom mass $m < 2$. Rescaling to unit mean multiplies the flat plateau $[1, P - 1]$ by $r_1 = \frac{P}{P - 2 + m} > 1$. Now take the product of $B$ copies across coordinates $x_1, \dots, x_B$ stretched by powers $1, \Lambda, \dots, \Lambda^{B-1}$ ($\Lambda \gg 1$). At any point $x$, look at the **coarsest** coordinate $b_0$ landing in a gap and pick heat time $t \asymp \Lambda^{2(b_0 - 1)}$:
   - finer coordinates ($b < b_0$) have already homogenized to mean $1$;
   - coarser coordinates ($b > b_0$) sit on the plateau of height $r_1$ and have barely diffused (contributing $r_1^{B - b_0}$);
   - coordinate $b_0$ catches the central Dirac atom's Gaussian wave ($\ge r_1 \gamma_{\min} > r_1^B$).  
   Multiplying across coordinates exceeds $r_1^B$ everywhere on the period box! Cellwise lower bounds on $[0, 1]$ (`40` dyadic cells for $B = 2$, `37` dyadic cells for $B = 3$) are certified in pure `ℚ` via positive reciprocal-Taylor polynomials and the exact telescoping Kummer–Dawson remainder integral $\int_0^w \frac{2^{K+1}t^{2K+2}}{(2K+1)!!}e^{-t^2}\,dt \ge 0$.

2. **Beta-projection monotonicity and exact $n = 26 \to 27$ transition (`HeatSubTwoKappaThreshold.lean`):**  
   Integrating out one coordinate of Lin's $(n+1)$-dimensional radial subharmonic majorant produces a radially subharmonic majorant on $\mathbb{R}^n$ whose total mass equals $C_\Delta(n+1)$ by the Euler Beta integral and strictly exceeds the minimal $n$-dimensional majorant mass $C_\Delta(n)$. At $n = 26$ ($n/2 = 13 \in \mathbb{N}$, $a(26) \in (12.3, 12.32)$), the incomplete Gamma integral collapses to an exact degree-$12$ polynomial sum bounded strictly below $2$; at $n = 27$ ($n/2 = 27/2$), evaluating $J_{27, \rho_{\mathrm{lo}}}(a_0)$ at $a_0 = 64/5$ and rational square $b_0 = (397/100)^2$ ($\rho_{\mathrm{lo}} = b_0/a_0 < \rho_{27}$) via $8$-step integration by parts cancels $\Gamma(27/2)$ into $\Gamma(k + \frac{1}{2}) = \sqrt{\pi}\prod_{j=0}^{k-1}(j + \frac{1}{2})$ and certifies $C_\Delta(27) > 2$.

3. **Same-point Jensen temporal Harnack (`HeatSubTwoKappaThreshold.lean`):**  
   Writing $-t\partial_t H_t f(x)/H_t f(x) = \frac{n}{2} - \mathbb{E}_{\gamma_{x,t}}[|x - y|^2/(4t)]$ under the heat-weighted probability measure $\gamma_{x,t}$ and comparing $H_t f(x) \ge \kappa$ against $H_{t/(1+\eta)} f(x) \le \sqrt{n}\kappa$ at the **identical exterior point $x$** via Jensen's inequality at $\eta = \sqrt{2\log n / n}$ yields $\sqrt{\frac{1}{2}n\log n}$.

---

## 4. One-to-One Map: README, White Paper, and `lean/Statement.lean`

| Result | White Paper (`paper/heat-maximal-lower-bounds-and-extinction.pdf`) | Plain Mathlib4 Theorem (`lean/Statement.lean`) |
|---|---|---|
| Radial subordination $h_n \le c_n$ | Theorem 1.1(a) / Lemma 2.1 | `HeatMaximalStatements.heat_subordinated_to_hl_maximal` |
| Unit lower bound $1 \le h_n$ ($n \ge 1$) | Theorem 1.1(b) | `HeatMaximalStatements.one_le_heat_maximal_weak_constant` |
| Dimension monotonicity $h_m \le h_n$ ($1 \le m \le n$) | Theorem 1.1(c) | `HeatMaximalStatements.heat_maximal_weak_constant_mono` |
| Heat lower bound $h_n \ge (12200/12109)^2 > 1.0150866$ ($n \ge 2$) | Theorem 1.2(a) | `HeatMaximalStatements.heat_maximal_lower_bound_dim_ge_two` |
| Ball lower bound $c_n \ge (12200/12109)^2$ ($n \ge 2$) | Theorem 1.2(a) | `HeatMaximalStatements.hl_maximal_lower_bound_dim_ge_two` |
| Heat lower bound $h_n \ge (2100/2089)^3 > 1.0158803$ ($n \ge 3$) | Theorem 1.2(b) | `HeatMaximalStatements.heat_maximal_lower_bound_dim_ge_three` |
| Ball lower bound $c_n \ge (2100/2089)^3$ ($n \ge 3$) | Theorem 1.2(b) | `HeatMaximalStatements.hl_maximal_lower_bound_dim_ge_three` |
| Unique root $a(n) \in (n/(2\rho_n), n/2)$ & variational maximum | Theorem 1.3(a) | `HeatMaximalStatements.lin_exterior_heat_root_exists_unique` |
| Strict dimension monotonicity $C_\Delta(m) < C_\Delta(n)$ ($1 \le m < n$) | Theorem 1.3(b) / Prop. 4.1 | `HeatMaximalStatements.lin_exterior_heat_strict_mono` |
| Exact cutoff $C_\Delta(n) < 2 \iff n \le 26$ ($n \ge 1$) | Theorem 1.3(b) | `HeatMaximalStatements.lin_exterior_heat_sub_two_iff` |
| Super-$2$ regime $C_\Delta(n) > 2$ ($n \ge 27$) | Theorem 1.3(b) | `HeatMaximalStatements.lin_exterior_heat_gt_two_of_ge_27` |
| Universal cap $C_\Delta(n) < \sqrt{n}$ ($n \ge 2$) | Theorem 1.3(b) | `HeatMaximalStatements.lin_exterior_heat_lt_sqrt` |
| Exterior above-$2\kappa$ extinction ($1 \le k \le 26$) | Theorem 1.3(c) | `HeatMaximalStatements.exterior_above_two_kappa_extinction` |
| Same-point temporal Harnack $\le \sqrt{\frac{1}{2}n\log n}$ | Theorem 1.4 | `HeatMaximalStatements.heat_semigroup_temporal_harnack` |

---

## 5. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Accessible overview, proof intuition, theorem map, and verification instructions |
| `paper/heat-maximal-lower-bounds-and-extinction.pdf` | Self-contained mathematical white paper (compiled from `.tex`) |
| `lean/Statement.lean` | All 14 headline theorems stated purely in Mathlib4 types |
| `lean/HeatMaximalBounds/` | Modular Lean 4 proofs (`Defs.lean`, `CertifiedHeatLowerBounds.lean`, `HeatSubTwoKappaThreshold.lean`) |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit |
| `heat-maximal-lower-bounds-and-extinction-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_heat_bounds_and_extinction.py` | Fast (`< 0.2s`) stdlib-only exact-rational & numerical check script |
| `VERIFICATION.md` | Cold rebuild record, SHA-256 digest, axiom audit output, and check summary |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip heat-maximal-lower-bounds-and-extinction-lean.zip -d /tmp/verify-heat-maximal-lower-bounds-and-extinction
(cd /tmp/verify-heat-maximal-lower-bounds-and-extinction/heat-maximal-lower-bounds-and-extinction-lean && lake build)
python3 -I checks/verify_heat_bounds_and_extinction.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. J. M. Aldaz, *The weak type $(1,1)$ bounds for the maximal function associated to cubes grow to infinity with the dimension*, Ann. of Math. (2) **173** (2011), no. 2, 1013–1023, [doi:10.4007/annals.2011.173.2.10](https://doi.org/10.4007/annals.2011.173.2.10).
2. V. Ciccone, M. Hormozi, J. Madrid, J. Niksiński, and B. Wróbel, *On $L^p$ norms of maximal operators*, preprint (2026), [arXiv:2610.10247v1](https://arxiv.org/abs/2610.10247).
3. V. Ciccone and B. Wróbel, *High-dimensional limits and extremizers for maximal functions associated with log-concave densities*, preprint (2026), [arXiv:2607.06041v1](https://arxiv.org/abs/2607.06041).
4. P. M. Knopf, *A variant of Hall's lemma and maximal functions on the unit $n$-sphere*, Ark. Mat. **24** (1986), no. 1, 103–118, [doi:10.1007/BF02384392](https://doi.org/10.1007/BF02384392).
5. P. M. Knopf, *Maximal functions on the unit $n$-sphere*, Pacific J. Math. **129** (1987), no. 1, 77–84, [doi:10.2140/pjm.1987.129.77](https://doi.org/10.2140/pjm.1987.129.77).
6. H.-Q. Li, *Remark on “Maximal functions on the unit $n$-sphere” by Peter M. Knopf (1987)*, Pacific J. Math. **263** (2013), no. 1, 253–256, [doi:10.2140/pjm.2013.263.253](https://doi.org/10.2140/pjm.2013.263.253).
7. Y. Lin, *Two partial balayage principles for weak-type estimates*, preprint (2026), Principle 2 (§3.2, pp. 6–7), Corollary 4.1 (§4.2, p. 8), and §4.5 (pp. 10–11).
8. A. D. Melas, *The best constant for the centered Hardy–Littlewood maximal inequality*, Ann. of Math. (2) **157** (2003), no. 2, 647–688, [doi:10.4007/annals.2003.157.647](https://doi.org/10.4007/annals.2003.157.647).
9. D. Spector and C. B. Stockdale, *The weak-type $(1,1)$ bound for the Hardy–Littlewood maximal function is $O(\sqrt{n}\log n)$*, preprint (2026), [arXiv:2609.05377v2](https://arxiv.org/abs/2609.05377).
10. E. M. Stein and J.-O. Strömberg, *Behavior of maximal functions in $\mathbb{R}^n$ for large $n$*, Ark. Mat. **21** (1983), no. 2, 259–269, [doi:10.1007/BF02384314](https://doi.org/10.1007/BF02384314).
