# Sharp $L^p$ and Zygmund–Orlicz Bounds for the Szegő Projection on the Topological Boundary of the Polydisc

> **Public Standalone Formalization & White-Paper Package (`leanprover/lean4:v4.36.0` / Mathlib4)**  
> **Formal Verification Scope:** `0 sorry`, `0` custom `axiom`, `0 native_decide`; `#statement_constants` verifies that all **12** headline theorems in `lean/Statement.lean` use `[Init, Mathlib]` constants exclusively, and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`. Eleven of the twelve headline theorems in `lean/Statement.lean`—including all two-sided sharp $L^p(\partial\mathbb{D}^2)$ and $L(\log^+ L)^2(\partial\mathbb{D}^2) \to L^1(\partial\mathbb{D}^2)$ bounds on the bidisc and, for *all* dimensions $n \ge 2$, the Schwinger kernel identities, cone lower bound, corner representing density $f_w$, matching $(p-1)^{-n}$ and $(p-1)^n$ $L^p(\partial\mathbb{D}^n)$ lower bounds, strong-$L^1$ sharpness across $0 \le \beta < n$, weak-$L^1$ sharpness across $0 \le \beta < n - 1$, finite-measure Yano extrapolation, the positive-orthant shift $\ell = k + \mathbf{1}$, and Wojciechowski's $(M_1)$ dyadic $r$-frame bounds—are unconditional in Mathlib4. Theorem 1.5(b) (`polydisc_sharp_upper_and_orlicz_from_multiplier`) states the $p$-uniform periodic multiplier bound `hWoj` (eq. `(1.18)` in the white paper) on $(0, 2\pi]^n$ ($1 \le q \le 2$, resting on M. Wojciechowski, *Studia Math.* **140** (2000), Theorem 1(i), pp. 275–276) as an explicit pure-Mathlib4 hypothesis (Mathlib4 at `v4.36.0` does not yet contain product-domain $H^1(\mathbb{R}\times\cdots\times\mathbb{R})$ multiplier theory) and deduces the sharp $n \ge 3$ $(p-1)^{-n}$ / $p^n$ upper bounds and $L(\log^+ L)^n \to L^1$ endpoint from it unconditionally. Complete self-contained written proofs of every theorem—including band-limited periodic transference down to $q = 1$ in Proposition 4.1—are given in `paper/polydisc-sharp-szego-bounds.pdf`.  
> **Methodology Disclosure:** Developed with AI assistance and mechanically verified in Lean 4. Results are described as *proved here* (MathSciNet and zbMATH bibliographic checks have not been performed).

---

## 1. Mathematical Overview & Foundational Framework

Let $\mathbb{D}^n \subset \mathbb{C}^n$ ($n \ge 2$) be the unit polydisc, equipped with $(2n - 1)$-dimensional Hausdorff surface measure $\sigma_n = \sum_{k=1}^n \sigma_{n,k}$ on its full topological boundary

$$
\partial\mathbb{D}^n = \bigcup_{k=1}^n \overline{E}_k, \qquad E_k := \mathbb{D}^{k-1} \times \partial\mathbb{D} \times \mathbb{D}^{n-k}, \qquad \sigma_n(\partial\mathbb{D}^n) = 2n\pi^n,
$$

and let $P_s : L^2(\partial\mathbb{D}^n, \sigma_n) \to H^2(\partial\mathbb{D}^n)$ denote the orthogonal Szegő projection onto the $L^2(\sigma_n)$-closure of the holomorphic polynomials $\mathbb{C}[z_1, \dots, z_n]$.

Whereas on smooth or minimally smooth strongly pseudoconvex domains in $\mathbb{C}^n$ the Cauchy–Szegő projection is bounded on $L^p$ across $1 < p < \infty$ with norm $O((p - 1)^{-1})$ near $p = 1$ and satisfies weak-type $(1, 1)$ (D. H. Phong and E. M. Stein, *Duke Math. J.* **44** (1977), 695–704; L. Lanzani and E. M. Stein, *Adv. Math.* **264** (2014), 776–830; *Duke Math. J.* **166** (2017), 125–176), and on the $n$-dimensional Shilov torus $\mathbb{T}^n = (\partial\mathbb{D})^n$ it factors as an $n$-fold tensor product of one-dimensional Riesz projections (C. Fefferman and E. M. Stein, *Acta Math.* **129** (1972), 137–193), each open face $E_k \subset \partial\mathbb{D}^n$ mixes one circle coordinate with $(n - 1)$ solid-disc Bergman coordinates and couples across the corner $\mathbb{T}^n$ to every other face $E_m$. Prior work established the baseline $L^p$ and Zygmund–Orlicz mapping theory of $P_s$ on $\partial\mathbb{D}^n$:

- **The bidisc ($n = 2$):** Using K. Diaz's rational-logarithmic closed form for $S_2$ together with Phong–Stein mixed Cauchy–Bergman kernel estimates, P. M. Knopf (*Indiana Univ. Math. J.* **38** (1989), no. 1, 59–74, `doi:10.1512/iumj.1989.38.38002`, Theorem 3.1, p. 60, Corollary 3.4, p. 67, and Theorem 4.1, pp. 68–70) proved boundedness of $P_s$ on $L^p(\partial\mathbb{D}^2)$ across all $1 < p < \infty$ with rate $\|P_s\|_{L^p \to L^p} \le C(p - 1)^{-2}$ near $p = 1$, deduced $L(\log^+ L)^2(\partial\mathbb{D}^2) \to L^1(\partial\mathbb{D}^2)$ boundedness via S. Yano's extrapolation method (*J. Math. Soc. Japan* **3** (1951), 296–305), and proved that $P_s$ is not of weak type $(1, 1)$ on $\partial\mathbb{D}^2$.
- **Higher-dimensional polydiscs ($n \ge 3$):** P. M. Knopf (*Illinois J. Math.* **35** (1991), no. 2, 331–338, `doi:10.1215/ijm/1255987901`, Lemma 2.1, pp. 332–333, Theorem 2.2, pp. 334–336, Lemma 2.3, pp. 335–336, and Section 3, Remark (c), p. 337) derived the power-series formula
  

$$
S_n(z, w) = \frac{1}{2\pi^n}\sum_{k \in \mathbb{N}^n} \frac{\prod_{j=1}^n (k_j + 1)}{\sum_{j=1}^n (k_j + 1)} \prod_{j=1}^n (z_j \overline{w}_j)^{k_j}
$$

  and factored the face-pair action of $P_s$ into the bidisc Szegő projection on $(z_1, z_2)$, $(n - 2)$ one-dimensional disc Bergman projections on $z_3, \dots, z_n$, and the toral Fourier multiplier $m_{\mathrm{face}}(k) = \frac{k_1 + k_2 + 2}{\sum_{j=1}^n (k_j + 1)}$. Combining Marcinkiewicz–Mikhlin multiplier bounds on $\mathbb{T}^n$ ($(p - 1)^{-(n-1)}$ near $p = 1$) with the bidisc ($(p - 1)^{-2}$) and Bergman ($(p - 1)^{-(n-2)}$) factors established $L^p(\partial\mathbb{D}^n)$ boundedness for all $1 < p < \infty$ with norm $O_n((p - 1)^{-(2n-1)})$ as $p \to 1^+$, while noting that $P_s$ fails weak-type $(1, 1)$ for $n \ge 3$.

It is *proved here* that for **every dimension $n \ge 2$**, the exact $L^p$ blow-up exponent as $p \to 1^+$, the exact large-$p$ growth exponent as $p \to \infty$, and the sharp strong-$L^1$ Zygmund–Orlicz exponent on $\partial\mathbb{D}^n$ are all equal to the complex dimension $n$:

1. **Two-sided sharp $L^p(\partial\mathbb{D}^n)$ operator norm across $1 < p < \infty$ ($n \ge 2$):**
   

$$
\|P_s\|_{L^p(\partial\mathbb{D}^n) \to L^p(\partial\mathbb{D}^n)} \asymp_n (p - 1)^{-n} \quad (1 < p \le 2), \qquad \|P_s\|_{L^p(\partial\mathbb{D}^n) \to L^p(\partial\mathbb{D}^n)} \asymp_n p^n \quad (2 \le p < \infty),
$$

   with explicit global constants on the bidisc ($n = 2$):
   

$$
\frac{1}{18432\,e^3\,(p - 1)^2} \le \|P_s\|_{L^p(\partial\mathbb{D}^2) \to L^p(\partial\mathbb{D}^2)} \le \frac{65536}{(p - 1)^2} \quad (1 < p \le 2), \qquad \frac{(p - 1)^2}{18432\,e^3} \le \|P_s\|_{L^p(\partial\mathbb{D}^2) \to L^p(\partial\mathbb{D}^2)} \le 16384\,p^2 \quad (2 \le p < \infty).
$$

2. **Sharp strong-$L^1$ Zygmund–Orlicz endpoint at $\beta = n$:**  
   For every $n \ge 2$, $P_s$ maps $L(\log^+ L)^n(\partial\mathbb{D}^n)$ boundedly into $L^1(\partial\mathbb{D}^n)$ (in both modular and homogeneous Luxemburg norm forms) and is **unbounded** into $L^1(\partial\mathbb{D}^n)$ on $L\psi(L)(\partial\mathbb{D}^n)$ for every non-decreasing $\psi(t) = o((\log^+ t)^n)$ as $t \to \infty$—in particular failing to map $L(\log^+ L)^\beta(\partial\mathbb{D}^n) \to L^1(\partial\mathbb{D}^n)$ for every $0 \le \beta < n$.
3. **Weak-$L^1$ box-simplex lower bound and failure below $n - 1$:**  
   For every $n \ge 2$, corner testing at $r = 1 - e^{-L}$ yields $\lambda\,\sigma_n(\{|P_s f_w| > \lambda\}) \gtrsim_n L^{n-1}$, proving that $P_s$ is **unbounded** from $L(\log^+ L)^\beta(\partial\mathbb{D}^n)$ into weak-$L^1(\partial\mathbb{D}^n)$ for every $0 \le \beta < n - 1$ (recovering weak-type $(1, 1)$ failure at $\beta = 0$ for all $n \ge 2$).

> **Open Endpoint Problem ($n - 1 \le \beta < n$):** Whether $P_s$ maps $L(\log^+ L)^\beta(\partial\mathbb{D}^n)$ boundedly into weak-$L^1(\partial\mathbb{D}^n)$ in the intermediate strip $n - 1 \le \beta < n$—and in particular whether $P_s : L(\log^+ L)^1(\partial\mathbb{D}^2) \to L^{1,\infty}(\partial\mathbb{D}^2)$ holds at the critical exponent $\beta = n - 1$—remains an open question (see Remark 1.7 in `paper/polydisc-sharp-szego-bounds.pdf`).

---

## 2. Three Key Ideas Behind the Proofs

1. **Schwinger integral representation, corner density $f_w \ge 0$, and weak-$L^1$ fiber collapse (`Theorems 1.2 & 1.3`):**  
   Writing $\frac{1}{\sum_{j=1}^n (k_j + 1)} = \int_0^1 t^{n-1+\sum k_j}\,dt$ sums the kernel power series into the compact Schwinger integral
   

$$
2\pi^n S_n(x_1, \dots, x_n) = \int_0^1 \frac{t^{n-1}}{\prod_{j=1}^n (1 - t x_j)^2}\,dt.
$$

   Integrating $(1 - t x_1)^{-2}$ by parts once on the separated corner cone $\{1 - r \le \theta \le \theta_n,\; M_n\theta \le s_k \le \frac{1}{2},\; |v_k| \le s_k\}$ isolates the exact corner pole $|S_n(x)| \ge \gamma_n / \bigl(\theta \prod_{k=2}^n s_k^2\bigr)$ with zero alternating-sign partial-fraction cancellation. Pairing $S_n$ with a nonnegative corner density $f_w \ge 0$ supported on $E_1$ (Poisson kernel in $z_1 \in \partial\mathbb{D}$ times normalized disc averages on $|z_k - r| < \frac{1-r}{2}$ for $k \ge 2$) enforces exact holomorphic moment reproduction $P_s f_w = k_w$ with $\|f_w\|_{L^1} = 1$ and $\|f_w\|_{L^\infty} \le 2^{n-1}(1 - r)^{-(2n-1)}$. Integrating $\bigl(\theta\prod_{k=2}^n s_k^2\bigr)^{-1}$ over $E_1$ produces $n$ independent logarithms ($\|P_s f_w\|_{L^1} \gtrsim_n (\log\frac{1}{1-r})^n$), whereas in weak-$L^1$ one disc sector area $\int_0^{s_2^{\max}} 2s_2\,ds_2 = (s_2^{\max})^2 \asymp (\lambda\theta\prod_{k=3}^n s_k^2)^{-1}$ is integrable at its upper endpoint and collapses one logarithm into $\lambda^{-1}$, leaving $\lambda\,\sigma_n(\{|P_s f_w| > \lambda\}) \gtrsim_n (\log\frac{1}{1-r})^{n-1}$.

2. **Zero-remainder positive-orthant modulation $\ell = k + \mathbf{1}$ (`Theorem 1.5(a)(i)`):**  
   Although $m_{\mathrm{face}}(k) = \frac{k_1 + k_2 + 2}{\sum_{j=1}^n (k_j + 1)}$ appears inhomogeneous at $k = 0$, holomorphic modes live exclusively on $k \in \mathbb{Z}_{\ge 0}^n$. Conjugating by the unitary character $(U_1 g)(\theta) = e^{i(\theta_1 + \cdots + \theta_n)} g(\theta)$—an exact isometry on $L^q(\mathbb{T}^n)$ for every $1 \le q \le \infty$—shifts the frequency support onto the strictly positive orthant $\ell = k + \mathbf{1} \in \mathbb{Z}_{\ge 1}^n$, where $m_{\mathrm{face}}(k) = \frac{\ell_1 + \ell_2}{\ell_1 + \cdots + \ell_n}$ agrees with the degree-$0$ homogeneous rational symbol $(\xi_1 + \xi_2)/(\xi_1 + \cdots + \xi_n)$ with identically zero remainder.

3. **Wojciechowski's $(M_1)$ multiplier condition and band-limited transference (`Theorem 1.5 & Proposition 4.1`):**  
   Inside each sign orthant, $M(\xi) = \frac{|\xi_1| + |\xi_2|}{|\xi_1| + \cdots + |\xi_n|}$ has a single isotropic $\ell^1$-denominator $\sum_{j=1}^n |\xi_j|$, giving $|\partial^\alpha M(\xi)| \lesssim_\alpha (\sum_j |\xi_j|)^{-|\alpha|}$ and verifying Condition $(M_1)$ of Wojciechowski (*Studia Math.* **140** (2000), p. 275) across all dyadic $r$-frames $Y_r = \prod_{j=1}^n \{r_j < |\xi_j| \le 2r_j\}$ with bound $4^n(|m| + 1)!$ (in particular across $m \in \{0, 1, 2\}^n$). Specializing Wojciechowski's Theorem 1(i) (pp. 275–276) to $k = n$ and $d_1 = \dots = d_n = 1$, $T_M$ is bounded on the product Hardy space $H^1(\mathbb{R}\times\cdots\times\mathbb{R})$; modulating $S + \mathbf{1} \subset [1, \infty)^n$ by $\varepsilon^n\varphi(\varepsilon x)$ with $\operatorname{supp}\widehat{\varphi} \subset B(0, \frac{1}{8})$ keeps $\operatorname{supp}\widehat{F}_\varepsilon \subset [\frac{7}{8}, \infty)^n \subset (0, \infty)^n$, where all coordinate Hilbert multipliers $\xi_j / |\xi_j|$ equal $+1$, giving $\|F_\varepsilon\|_{H^1(\mathbb{R}\times\cdots\times\mathbb{R})} = 2^n \|F_\varepsilon\|_{L^1(\mathbb{R}^n)}$ and transferring $H^1(\mathbb{R}\times\cdots\times\mathbb{R}) \to L^1(\mathbb{R}^n)$ directly down to a **$p$-uniform** bound on $L^q(\mathbb{T}^n)$ ($1 \le q \le 2$). Replacing $(p - 1)^{-(n-1)}$ by $O_n(1)$ in the face-pair product factorization leaves $(p - 1)^{-2} \cdot (p - 1)^{-(n-2)} = (p - 1)^{-n}$.

---

## 3. One-to-One Concordance: White Paper and `lean/Statement.lean`

| Result | White Paper (`paper/polydisc-sharp-szego-bounds.pdf`) | Pure-Mathlib4 Declaration (`lean/Statement.lean`) | Scope |
|---|---|---|---|
| Surface mass $4\pi^2$ & unique $L^p(\partial\mathbb{D}^2)$ extension | Theorem 1.1(a) / §2 | `PolydiscSharpStatements.bidisc_szego_extension_unique` | Unconditional |
| Two-sided sharp $L^p(\partial\mathbb{D}^2)$ bounds ($1 < p < \infty$) | Theorem 1.1(b) / §2 | `PolydiscSharpStatements.bidisc_szego_sharp_Lp_bounds` | Unconditional |
| Bidisc $L(\log^+ L)^2(\partial\mathbb{D}^2) \to L^1(\partial\mathbb{D}^2)$ modular & Luxemburg | Theorem 1.1(c) / §2 | `PolydiscSharpStatements.bidisc_szego_orlicz_endpoint` | Unconditional |
| Bidisc strong-$L^1$ sharpness ($\beta < 2$) & weak-$(1,1)$ failure | Theorem 1.1(d) / §2 | `PolydiscSharpStatements.bidisc_szego_endpoint_sharpness` | Unconditional |
| Schwinger integral & integration-by-parts decomposition of $S_n$ | Theorem 1.2(a) / §3.1 | `PolydiscSharpStatements.polydisc_schwinger_kernel_identities` | Unconditional |
| Separated-cone kernel lower bound $\vert S_n(x)\vert  \ge \gamma_n / (\theta\prod s_k^2)$ | Theorem 1.2(b) / §3.1 | `PolydiscSharpStatements.polydisc_schwinger_cone_lower_bound` | Unconditional |
| Corner density $f_w \ge 0$, $P_s f_w = k_w$, & cone $L^1 \gtrsim_n (\log\frac{1}{1-r})^n$ | Theorem 1.3(a) / §3.2 | `PolydiscSharpStatements.polydisc_corner_density_and_cone_L1` | Unconditional |
| Matching $(p-1)^{-n}$ & $(p-1)^n$ $L^p(\partial\mathbb{D}^n)$ lower bounds ($n \ge 2$) | Theorem 1.3(b) / §3.2 | `PolydiscSharpStatements.polydisc_szego_Lp_lower_bounds_all_dim` | Unconditional |
| Strong-$L^1$ failure ($\beta < n$) & weak-$L^1$ box-simplex bound ($\beta < n - 1$) | Theorem 1.3(c) / §3.2 | `PolydiscSharpStatements.polydisc_strong_and_weak_L1_sharpness` | Unconditional |
| Finite-measure Yano extrapolation ($u^{(m+1)/(m+2)} \le 2u + 2^{-m/2}$, modular & Luxemburg) | Theorem 1.4(a,b) / §4.1 | `PolydiscSharpStatements.yano_extrapolation_modular_and_luxemburg` | Unconditional |
| Zero-remainder shift $\ell = k + \mathbf{1}$ & Wojciechowski $(M_1)$ $r$-frame bounds | Theorem 1.5(a) / §4.2 | `PolydiscSharpStatements.polydisc_modulation_and_wojciechowski_M1` | Unconditional |
| Sharp $n \ge 3$ $(p-1)^{-n}$ / $p^n$ & $L(\log^+ L)^n \to L^1$ bounds (from `hWoj`) | Theorem 1.5(b) / §4.3 | `PolydiscSharpStatements.polydisc_sharp_upper_and_orlicz_from_multiplier` | Explicit hyp. `hWoj` (`(1.18)`) |
| Band-limited periodic transference of Wojciechowski's $H^1(\mathbb{R}\times\cdots\times\mathbb{R})$ bound | Proposition 4.1, Theorem 1.6 / §4.2 | Analytical proof in §4.2 + `checks/verify_polydisc_szego.py` | Written proof + stdlib checks |

---

## 4. Folder Contents & Three-Command Verification Guide

| Path | Description |
|---|---|
| `README.md` | Overview, formal verification scope disclosure, proof intuition, concordance table, and verification guide |
| `paper/polydisc-sharp-szego-bounds.pdf` | Self-contained 20-page mathematical white paper (compiled from `paper/polydisc-sharp-szego-bounds.tex`) |
| `lean/Statement.lean` | All 12 headline theorems stated purely in `[Init, Mathlib]` types |
| `lean/PolydiscSharp/` | All-dimension $n \ge 2$ modules (`SchwingerKernel`, `CornerDensity`, `ConeLowerBounds`, `DualityAndYano`, `MultiplierAndTransfer`, `Main`) |
| `lean/*.lean` | Complete bidisc ($n = 2$), Bergman, and polydisc surface formalization |
| `lean/Audit.lean` | Mechanical `#statement_constants` and `#print axioms` audit across 35 declarations |
| `polydisc-sharp-szego-bounds-lean.zip` | Portable source-only Lean 4 archive (no build artifacts) |
| `checks/verify_polydisc_szego.py` | Fast (`< 1s`) stdlib-only numerical & exact rational verification script ($n = 2, 3, 4$) |
| `VERIFICATION.md` | Cold rebuild log, SHA-256 digest, full `#statement_constants` & `#print axioms` audit table, and hygiene verification |

### Verify the Formal Proof & Independent Checks Locally

With Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` installed, run from this package directory:
```bash
unzip polydisc-sharp-szego-bounds-lean.zip -d /tmp/verify-polydisc-szego
(cd /tmp/verify-polydisc-szego/polydisc-sharp-szego-bounds-lean && lake build)
python3 -I checks/verify_polydisc_szego.py
```

*(Note: `lake build` compiles both `Statement` and `Audit`, printing `#statement_constants` and `#print axioms` verification for every theorem directly to standard output.)*

---

## References

1. S.-Y. A. Chang and R. Fefferman, *A continuous version of duality of $H^1$ with $\mathrm{BMO}$ on the bi-disc*, Ann. of Math. (2) **112** (1980), no. 1, 179–201, [doi:10.2307/1971324](https://doi.org/10.2307/1971324).
2. K. de Leeuw, *On $L_p$ multipliers*, Ann. of Math. (2) **81** (1965), no. 2, 364–379, [doi:10.2307/1970621](https://doi.org/10.2307/1970621).
3. K. Diaz, *The Szegő kernel as a singular integral kernel on a family of weakly pseudoconvex domains*, Ph.D. dissertation, Princeton University, 1986.
4. C. Fefferman and E. M. Stein, *$H^p$ spaces of several variables*, Acta Math. **129** (1972), no. 3–4, 137–193, [doi:10.1007/BF02392215](https://doi.org/10.1007/BF02392215).
5. F. Forelli and W. Rudin, *Projections on spaces of holomorphic functions in balls*, Indiana Univ. Math. J. **24** (1974), no. 6, 593–602, [doi:10.1512/iumj.1974.24.24044](https://doi.org/10.1512/iumj.1974.24.24044).
6. R. F. Gundy and E. M. Stein, *$H^p$ theory for the poly-disc*, Proc. Nat. Acad. Sci. U.S.A. **76** (1979), no. 3, 1026–1029, [doi:10.1073/pnas.76.3.1026](https://doi.org/10.1073/pnas.76.3.1026).
7. B. Jessen, J. Marcinkiewicz, and A. Zygmund, *Note on the differentiability of multiple integrals*, Fund. Math. **25** (1935), 217–234, [doi:10.4064/fm-25-1-217-234](https://doi.org/10.4064/fm-25-1-217-234).
8. P. M. Knopf, *Mapping properties of the Szegő operator for the bidisc*, Indiana Univ. Math. J. **38** (1989), no. 1, 59–74, [doi:10.1512/iumj.1989.38.38002](https://doi.org/10.1512/iumj.1989.38.38002).
9. P. M. Knopf, *$L^p$ and Sobolev space mapping properties of the Szegő operator for the polydisc*, Illinois J. Math. **35** (1991), no. 2, 331–338, [doi:10.1215/ijm/1255987901](https://doi.org/10.1215/ijm/1255987901).
10. L. Lanzani and E. M. Stein, *The Cauchy integral in $\mathbb{C}^n$ for domains with minimal smoothness*, Adv. Math. **264** (2014), 776–830, [doi:10.1016/j.aim.2014.07.016](https://doi.org/10.1016/j.aim.2014.07.016); see also *The Cauchy–Szegő projection for domains in $\mathbb{C}^n$ with minimal smoothness*, Duke Math. J. **166** (2017), no. 1, 125–176, [doi:10.1215/00127094-3714757](https://doi.org/10.1215/00127094-3714757).
11. D. H. Phong and E. M. Stein, *Estimates for the Bergman and Szegő projections on strongly pseudo-convex domains*, Duke Math. J. **44** (1977), no. 3, 695–704, [doi:10.1215/S0012-7094-77-04429-5](https://doi.org/10.1215/S0012-7094-77-04429-5).
12. W. Rudin, *Function Theory in Polydiscs*, Mathematics Lecture Note Series, W. A. Benjamin, Inc., New York–Amsterdam, 1969.
13. E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton Mathematical Series, no. 30, Princeton University Press, Princeton, NJ, 1970.
14. E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton Mathematical Series, no. 43, Princeton University Press, Princeton, NJ, 1993.
15. E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton Mathematical Series, no. 32, Princeton University Press, Princeton, NJ, 1971.
16. M. Wojciechowski, *A Marcinkiewicz type multiplier theorem for $H^1$ spaces on product domains*, Studia Math. **140** (2000), no. 3, 273–287, [doi:10.4064/sm-140-3-273-287](https://doi.org/10.4064/sm-140-3-273-287).
17. S. Yano, *Notes on Fourier analysis. XXIX. An extrapolation theorem*, J. Math. Soc. Japan **3** (1951), no. 2, 296–305, [doi:10.2969/jmsj/00320296](https://doi.org/10.2969/jmsj/00320296).
18. A. Zygmund, *On the boundary values of functions of several complex variables, I*, Fund. Math. **36** (1949), 207–235, [doi:10.4064/fm-36-1-207-235](https://doi.org/10.4064/fm-36-1-207-235).
19. A. Zygmund, *Trigonometric Series*, 2nd ed., vols. I–II, Cambridge University Press, Cambridge, 1959.
