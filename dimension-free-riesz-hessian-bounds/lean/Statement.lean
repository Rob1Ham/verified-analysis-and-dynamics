import RieszHessianBounds.ObstacleWeakOneOne
import RieszHessianBounds.ComplexEightOverPi
import RieszHessianBounds.ConstantDriftOrder2Hessian
import RieszHessianBounds.DunklOrnsteinUhlenbeckAndPoincareLimit
import RieszHessianBounds.DriftBellmanAndSubordinatedPoisson

/-!
# Headline Statements: Dimension-Free Weak-Type `(1, 1)` Bounds for Riesz, Hessian, Constant-Drift, Dunkl, and Subordinated Semigroups

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Scope & Hypothesis Transparency

* **Unconditional concrete theorems:** `u1_phase_integral_eight_over_pi_identities` (`1.2(a)`),
  `constant_drift_hessian_flatness_and_isometry_symbol` (`1.3(a)`),
  `drift_bellman_pointwise_and_sqrt_two_lt_inv_log_two` (`1.4(a)`),
  `drift_bellman_integral_real_and_complex_upper_bound` (`1.4(b)`),
  `hardy_minus_id_and_drift_hessian_weak_upper_bound_inv_log_two` (`1.4(c)`), and
  `hardy_minus_id_and_drift_hessian_weak_lower_bound_inv_log_two` (`1.4(d)`), together with the
  concrete scalar/calculus/Kummer clauses of `1.6` and `1.7`, are completely unconditional. In
  particular, for the concrete 1D Hardy-minus-identity operator `T_H` on `(0, ∞)` and the concrete
  1D constant-drift Hessian `H_v^{(1)}` on `(ℝ, exp(2vx) dx)` (`v ≠ 0`), both the operator-level
  weak-type `(1, 1)` upper bound `≤ 1 / log 2` and the matching sharp lower bound `≥ 1 / log 2`
  over `ℝ` and `ℂ` are formalized directly on `MeasureTheory.Integrable`.
* **Abstract operator-interface theorems:** No manifold Riesz transform, higher-dimensional
  Bakry-Émery or constant-drift Hessian, Dunkl-Schrödinger operator, spherical Laplacian, or
  general Markovian semigroup is constructed in Lean. Instead, Theorems `1.1(a)–(b)`, `1.2(b)–(d)`,
  `1.3(b)`, `1.5`, the normed-space chaos clause of `1.6`, and the maximal clause of `1.7` take
  their PDE/operator-theoretic analytic inputs as explicit hypotheses in the theorem signatures:
  signed partial-balayage existence and exterior locality (`hμp…hloc`, `hbal_r`, `hbal_re`,
  `hbal_im`), `L²` contractivity (`hT_L2`, `hL2`), integrated Bochner and resolvent contractions
  (`hbochner`, `hres`), four-quadrant distribution bounds (`hquad`, `hquad_c`), reflected-orbit
  measure amplification `ν_k(Ω_sharp) ≤ (M_k + 1) ν_k(Ω)`, exact finite-`n` eigenmodes (`heig`),
  and the Hopf-Dunford-Schwartz ergodic maximal weak-`(1, 1)` bound (`hM_weak`). Where real
  linearity is stated on raw functions `(X → ℝ) → X → H` (`1.2(c)`, `1.3(b)`, `1.5`), any linear
  operator defined on `L¹ + L²` a.e.-equivalence classes realizes this interface by selecting a
  representative on each `L¹ + L²` class and extending real-linearly across a Hamel basis
  complement.

## Summary of Main Theorems (Aligned with White-Paper Numbering)

1. **Theorem 1.1 — Abstract Real Weak-`(1, 1)` Constant `≤ 2` Under Partial-Balayage Hypotheses:**
   * `real_tikhonov_riesz_weak_one_one_le_two` (`Theorem 1.1(a)`): Under explicit signed
     partial-balayage clamping, exterior locality, and `L²(μ)` contractivity hypotheses, proves
     weak-type `(1, 1)` constant `≤ 2` at height `λ > 0`, and proves via Fatou's lemma that
     `μ`-a.e. norm convergence `‖F_k x‖ → ‖F x‖` preserves the bound across all `a > 0`.
   * `bochner_hessian_grad_real_weak_one_one_le_two` (`Theorem 1.1(b)`): Under explicit signed
     partial-balayage, exterior locality, integrated Bochner (`c ≥ 0`), and resolvent `L²`
     contraction hypotheses, proves weak-type `(1, 1)` constant `≤ 2` for both the pure Hessian
     and the joint Hessian-gradient transform.

2. **Theorem 1.2 — `U(1)` Complexification Constant `8 / π` and Mean-Sensitive Refinement:**
   * `u1_phase_integral_eight_over_pi_identities` (`Theorem 1.2(a)`): Exact `U(1)` phase integral
     `∫_{0..2π} (|cos θ| + |sin θ|) dθ = 8`, complex expectation `(8 / π) ‖ζ‖`, and strict
     benchmark hierarchy `2 / √π < √(π / 2) < 8 / π < 2 √2 < 4` (with `2 / √π` and `√(π / 2)`
     the complex and real Gaussian linear-test lower-bound benchmarks of Gutiérrez and Manfredi,
     `arXiv:2610.26478v2`, Corollary 5.4 and eq. (5.17)).
   * `universal_complex_eight_over_pi_weak_bound` (`Theorem 1.2(b)`): Under `U(1)` phase invariance
     `hphase` and the four-quadrant distribution hypothesis `hquad`, proves the complex weak-type
     `(1, 1)` bound `≤ 8 / π` on arbitrary measure spaces `(X, μ)` (cf. Gutiérrez and Manfredi,
     Remark 5.2).
   * `bochner_hessian_grad_complex_eight_over_pi` (`Theorem 1.2(c)`): Under real linearity,
     `c ≥ 0`, and the four-quadrant distribution hypothesis `hquad`, proves automatic `U(1)` phase
     invariance by inner-product cross-term cancellation and deduces weak-type `(1, 1)` constant
     `≤ 8 / π` for both the pure complex Hessian and the joint complex Hessian-gradient modulus.
   * `mean_sensitive_probability_weak_one_one` (`Theorem 1.2(d)`): Under explicit balayage clamping
     `0 ≤ μ_± ≤ λ`, mass conservation, active-set control `λ μ(Ω) ≤ ∫ |f|`, exterior locality, and
     variance contraction on a probability space `(X, μ)`, proves the mean-sensitive refinement
     `λ μ({‖T f‖ > λ}) ≤ 2 ‖f‖_{L¹} - (∫ f)² / λ` (cf. Gutiérrez and Manfredi, Corollary 5.5).

3. **Theorem 1.3 — Constant-Drift Calculus Identities & Conditional Order-2 Hessian Bounds:**
   * `constant_drift_hessian_flatness_and_isometry_symbol` (`Theorem 1.3(a)`): Unconditional proof
     of linear-drift Hessian vanishing `∇²(2⟪v, x⟫) = 0`, Euclidean ground-state conjugation to
     `-Δ + ‖v‖²`, exact Hilbert-Schmidt symbol `(‖ξ‖² + ‖v‖²)²`, and 1D Blaschke unimodularity
     `‖-1 + 2v / (v + iξ)‖ = 1`.
   * `constant_drift_order2_real_and_complex_weak_bounds` (`Theorem 1.3(b)`): Under explicit
     `L²(μ_v)` contractivity `hL2` and signed partial-balayage / exterior locality hypotheses
     `hbal_r`, `hbal_re`, `hbal_im` on `(ℝⁿ, exp(2⟪v, x⟫) dx)`, proves weak-type `(1, 1)` bounds
     `≤ 2` (real) and `≤ 8 / π` (complex).

4. **Theorem 1.4 — Unconditional Exact Optimal `1 / log 2` Constant for the 1D Drift Hessian:**
   * `drift_bellman_pointwise_and_sqrt_two_lt_inv_log_two` (`Theorem 1.4(a)`): Unconditional proof
     of `√2 < 10 / 7 < 1 / log 2`, tight decimal bracket `1.44269504 < 1 / log 2 < 1.44269505`,
     global `C¹` regularity of the closed-form radial Bellman function `ψ`, derivative bounds
     `0 ≤ ψ' ≤ 1 / log 2`, and the global 2D/complex pointwise Bellman inequality.
   * `drift_bellman_integral_real_and_complex_upper_bound` (`Theorem 1.4(b)`): Unconditional
     integral Bellman upper bound `≤ 1 / log 2` along `C¹` real and complex profiles `m` on
     `[a, b]` with `m(a) = 0`.
   * `hardy_minus_id_and_drift_hessian_weak_upper_bound_inv_log_two` (`Theorem 1.4(c)`):
     Unconditional operator-level weak-type `(1, 1)` upper bound `≤ 1 / log 2` for `T_H` on
     `L¹((0, ∞); ℝ)` and `L¹((0, ∞); ℂ)` and for `H_v^{(1)}` on `L¹(μ_v; ℝ)` and `L¹(μ_v; ℂ)` for
     every nonzero drift `v ≠ 0` (handling `v < 0` via `x ↦ -x` reflection).
   * `hardy_minus_id_and_drift_hessian_weak_lower_bound_inv_log_two` (`Theorem 1.4(d)`):
     Unconditional matching extremal lower bound `1 / log 2 ≤ C` over both `ℝ` and `ℂ` for `T_H`
     on `(0, ∞)` and for `H_v^{(1)}` on `(ℝ, exp(2vx) dx)` for every `v ≠ 0` (`C > √2`).

5. **Theorem 1.5 — Conditional Dunkl-Schrödinger Obstacle Halving:**
   * `dunkl_schrodinger_real_and_complex_halving` (`Theorem 1.5`): Under `L²(ν_k)` contractivity
     `hL2`, reflected-orbit signed balayage and locality `hbal_r` (`ν_k(Ω_sharp) ≤ (M_k + 1) ν_k(Ω)`),
     and the four-quadrant reflected bound `hquad_c` at prefactor `M_k + 2`, proves weak-type
     `(1, 1)` bounds `≤ M_k + 2` (real) and `≤ (4 / π)(M_k + 2)` (complex).

6. **Theorem 1.6 — Spherical-to-OU Scalar Limits, Abstract Chaos Approximation, & Mehler `L¹` Blowup:**
   * `poincare_spherical_mehler_and_ou_chaos_bridge` (`Theorem 1.6`): Scalar convergence of the
     rescaled spherical heat multiplier `exp(-t k(n - 2 + k)/n)` to the OU heat/Mehler multiplier
     `exp(-tk)` (matching the classical radial harmonic factor `r^k` at `r = e^{-t}`), abstract
     normed-space finite-chaos approximation under exact eigenmode hypothesis `heig`,
     Gauss-Weingarten normal-component decay `((n - 1)/n²) ⟪x, ∇g⟫² → 0`, elementary arithmetic
     comparison `2√2 + 1 < √(n - 1)` (`n ≥ 16`) for Arcozzi's degree-`1` multiplier (1998,
     eq. (36), p. 214), Epperson's `p = 1` holomorphy angle collapse (`arccos |2/1 - 1| = 0`), and
     the Gaussian completion-of-squares algebraic identity and super-Gaussian divergence of the
     integrated `L¹(γ_n)` norm of the complex-time Mehler kernel.

7. **Theorem 1.7 — Subordinated Poisson Variation Constant `C_{1/2} ∈ (1.141831, 1.141832)`:**
   * `subordinated_poisson_variation_and_weak_one_one` (`Theorem 1.7`): Exact derivative and unit
     mass of the Lévy `1/2`-stable density `ψ_{1/2}`, closed-form complementary-error identity for
     `C_{1/2} = ∫_{s > 0} s |ψ_{1/2}'(s)| ds`, certified six-decimal rational bracket
     `1141831 / 1000000 < C_{1/2} < 1141832 / 1000000`, improper integration by parts along bounded
     continuous trajectories, and weak-type `(1, 1)` bound `≤ C_{1/2} < 1141832 / 1000000` for the
     Cesàro-subordinated maximal integral under `hM_weak` (formalizing the `∫ s |ψ'|` transfer of
     Stein 1970, Ch. III, and Junge and Xu 2007, Corollary 4.6 & Remark 4.7, p. 408).
-/

noncomputable section

open Set Filter MeasureTheory Real intervalIntegral
open scoped ENNReal BigOperators InnerProductSpace Gradient Topology

namespace RieszHessianStatements

/-- **Theorem 1.1(a) (Abstract Real Partial-Balayage Weak-`(1, 1)` Bound `≤ 2` & Fatou Limit):**
On any measure space `(X, μ)` (`σ`-finite or not), under explicit signed partial-balayage clamping
(`0 ≤ μp, μm ≤ lam`), mass non-expansion, active-set Chebyshev control, exterior locality `hloc`,
and `L²(μ)` contractivity `hT_L2`, proves
`ENNReal.ofReal lam * μ {x | lam < ‖T f x‖} ≤ ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ`,
and proves via Fatou's lemma that `μ`-a.e. norm convergence `‖F_k k x‖ → ‖F x‖` preserves the
weak-type `(1, 1)` constant `≤ 2` across all `a > 0`. -/
theorem real_tikhonov_riesz_weak_one_one_le_two {X H : Type*} [MeasurableSpace X]
    (μ : Measure X) [SeminormedAddCommGroup H]
    (T : (X → ℝ) → X → H) {f up um μp μm : X → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : Integrable f μ)
    (hμp_int : Integrable μp μ) (hμm_int : Integrable μm μ)
    (hμp : ∀ᵐ x ∂μ, 0 ≤ μp x ∧ μp x ≤ lam)
    (hμm : ∀ᵐ x ∂μ, 0 ≤ μm x ∧ μm x ≤ lam)
    (hmass_p : ∫ x, μp x ∂μ ≤ ∫ x, max (f x) 0 ∂μ)
    (hmass_m : ∫ x, μm x ∂μ ≤ ∫ x, max (-f x) 0 ∂μ)
    (hact_p : ENNReal.ofReal lam * μ {x | 0 < up x} ≤
      ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ)
    (hact_m : ENNReal.ofReal lam * μ {x | 0 < um x} ≤
      ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ)
    (hloc : ∀ᵐ x ∂μ, x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
      ‖T f x‖ = ‖T (fun y => μp y - μm y) x‖)
    (hT_int : Integrable (fun x => ‖T (fun y => μp y - μm y) x‖ ^ 2) μ)
    (hT_L2 : ∫ x, ‖T (fun y => μp y - μm y) x‖ ^ 2 ∂μ ≤
      ∫ x, (μp x - μm x) ^ 2 ∂μ)
    (F : X → H) (F_k : ℕ → X → H)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => ‖F_k k x‖) atTop (𝓝 ‖F x‖))
    (hbound_k : ∀ (a : ℝ), 0 < a → ∀ k : ℕ,
      ENNReal.ofReal a * μ {x | a < ‖F_k k x‖} ≤
        ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ) :
    ENNReal.ofReal lam * μ {x | lam < ‖T f x‖} ≤
        ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ ∧
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * μ {x | a < ‖F x‖} ≤
          ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  refine ⟨RieszHessianBounds.signed_partial_balayage_weakOneOne_le_two μ T hlam hf
      hμp_int hμm_int hμp hμm hmass_p hmass_m hact_p hact_m hloc hT_int hT_L2, ?_⟩
  have hw := RieszHessianBounds.weakOneOne_le_two_of_ae_tendsto μ (f := f) F F_k hlim hbound_k
  intro a ha
  have h1 := (RieszHessianBounds.weakL1_le_iff_hasWeakOneOneBound μ
    (fun x => ‖F x‖ₑ) (∫⁻ x, ‖f x‖ₑ ∂μ) 2).mp hw a ha
  have hset : {x : X | a < ‖F x‖} = {x : X | ENNReal.ofReal a < ‖F x‖ₑ} := by
    ext x
    simp only [mem_setOf_eq, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).symm
  rwa [hset]

/-- **Theorem 1.1(b) (Abstract Order-2 Bochner Joint Hessian-Gradient Real Bound `≤ 2`):**
Under explicit signed partial-balayage clamping, exterior locality `hloc`, integrated Bochner
inequality `hbochner` at parameter `c ≥ 0`, and resolvent `L²` contraction `hres`, both the pure
Hessian `‖Hess_op (Res f) x‖` and the joint Hessian-gradient transform
`√(‖Hess_op (Res f) x‖² + c ‖Grad_op (Res f) x‖²)` satisfy weak-type `(1, 1)` constant `≤ 2`. -/
theorem bochner_hessian_grad_real_weak_one_one_le_two {M G₂ G₁ : Type*}
    [MeasurableSpace M] (μ_ϕ : Measure M)
    [SeminormedAddCommGroup G₂] [SeminormedAddCommGroup G₁]
    (L_ϕ Res : (M → ℝ) → M → ℝ) (Hess_op : (M → ℝ) → M → G₂) (Grad_op : (M → ℝ) → M → G₁)
    {f up um μp μm : M → ℝ} {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (hf : Integrable f μ_ϕ)
    (hμp_int : Integrable μp μ_ϕ) (hμm_int : Integrable μm μ_ϕ)
    (hμp : ∀ᵐ x ∂μ_ϕ, 0 ≤ μp x ∧ μp x ≤ lam)
    (hμm : ∀ᵐ x ∂μ_ϕ, 0 ≤ μm x ∧ μm x ≤ lam)
    (hmass_p : ∫ x, μp x ∂μ_ϕ ≤ ∫ x, max (f x) 0 ∂μ_ϕ)
    (hmass_m : ∫ x, μm x ∂μ_ϕ ≤ ∫ x, max (-f x) 0 ∂μ_ϕ)
    (hact_p : ENNReal.ofReal lam * μ_ϕ {x | 0 < up x} ≤
      ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ_ϕ)
    (hact_m : ENNReal.ofReal lam * μ_ϕ {x | 0 < um x} ≤
      ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ_ϕ)
    (hloc : ∀ᵐ x ∂μ_ϕ, x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
      Hess_op (Res f) x = Hess_op (Res (fun y => μp y - μm y)) x ∧
      Grad_op (Res f) x = Grad_op (Res (fun y => μp y - μm y)) x)
    (hbochner_int : Integrable
      (fun x => ‖Hess_op (Res (fun y => μp y - μm y)) x‖ ^ 2 +
        c * ‖Grad_op (Res (fun y => μp y - μm y)) x‖ ^ 2) μ_ϕ)
    (hbochner : ∫ x, (‖Hess_op (Res (fun y => μp y - μm y)) x‖ ^ 2 +
        c * ‖Grad_op (Res (fun y => μp y - μm y)) x‖ ^ 2) ∂μ_ϕ ≤
      ∫ x, (L_ϕ (Res (fun y => μp y - μm y)) x) ^ 2 ∂μ_ϕ)
    (hres : ∫ x, (L_ϕ (Res (fun y => μp y - μm y)) x) ^ 2 ∂μ_ϕ ≤
      ∫ x, (μp x - μm x) ^ 2 ∂μ_ϕ) :
    ENNReal.ofReal lam * μ_ϕ {x | lam < ‖Hess_op (Res f) x‖} ≤
        ENNReal.ofReal lam * μ_ϕ {x | lam < √(‖Hess_op (Res f) x‖ ^ 2 +
          c * ‖Grad_op (Res f) x‖ ^ 2)} ∧
      ENNReal.ofReal lam * μ_ϕ {x | lam < √(‖Hess_op (Res f) x‖ ^ 2 +
          c * ‖Grad_op (Res f) x‖ ^ 2)} ≤
        ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ_ϕ :=
  RieszHessianBounds.bochner_integrated_joint_hessian_grad_weakOneOne_le_two μ_ϕ L_ϕ Res Hess_op
    Grad_op hc hlam hf hμp_int hμm_int hμp hμm hmass_p hmass_m hact_p hact_m hloc hbochner_int
    hbochner hres

/-- **Theorem 1.2(a) (`U(1)` Phase Integral & Benchmark Constant Hierarchy):**
Exact phase integral `∫_{0..2π} (|cos θ| + |sin θ|) dθ = 8`, complex `U(1)` expectation
`2 * ((1 / (2π)) * ∫_{0..2π} (|Re(e^{iθ} ζ)| + |Im(e^{iθ} ζ)|) dθ) = (8 / π) ‖ζ‖`, and strict
ordering `2 / √π < √(π / 2) < 8 / π < 2 √2 < 4` (where `2 / √π` and `√(π / 2)` are respectively
the complex and real Gaussian linear-test lower-bound benchmarks of Gutiérrez and Manfredi,
`arXiv:2610.26478v2`, Corollary 5.4 and eq. (5.17)). -/
theorem u1_phase_integral_eight_over_pi_identities (ζ : ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| + |Real.sin θ|)) = 8 ∧
      2 * ((1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (|(Complex.exp (θ * Complex.I) * ζ).re| +
           |(Complex.exp (θ * Complex.I) * ζ).im|)) = (8 / Real.pi) * ‖ζ‖ ∧
      2 / Real.sqrt Real.pi < Real.sqrt (Real.pi / 2) ∧
      Real.sqrt (Real.pi / 2) < 8 / Real.pi ∧
      8 / Real.pi < 2 * Real.sqrt 2 ∧
      2 * Real.sqrt 2 < 4 :=
  ⟨RieszHessianBounds.integral_abs_cos_add_abs_sin_zero_two_pi,
   RieszHessianBounds.two_mul_phase_average_complex_l1_eq_eight_div_pi_mul_norm ζ,
   RieszHessianBounds.complex_rayleigh_benchmark_ordering.1,
   RieszHessianBounds.complex_rayleigh_benchmark_ordering.2,
   RieszHessianBounds.eight_div_pi_lt_two_mul_sqrt_two,
   RieszHessianBounds.two_mul_sqrt_two_lt_four⟩

/-- **Theorem 1.2(b) (Abstract `8 / π` Complex Weak-`(1, 1)` Phase-Averaging Upgrade):**
On any (finite or infinite) measure space `(X, μ)`, under `U(1)` phase invariance `hphase` and the
explicit four-quadrant distribution bound `hquad` across `θ ∈ ℝ`, Fubini-Tonelli phase averaging
upgrades the complex weak-type `(1, 1)` constant to `8 / π` (cf. Gutiérrez and Manfredi,
`arXiv:2610.26478v2`, Remark 5.2). -/
theorem universal_complex_eight_over_pi_weak_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N_T : (X → ℂ) → X → ℝ) {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ} (hlam : 0 < lam)
    (hphase : ∀ (θ : ℝ) (x : X),
      N_T (fun y => Complex.exp (θ * Complex.I) * f y) x = N_T f x)
    (hquad : ∀ θ : ℝ,
      ENNReal.ofReal lam *
          μ {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x} ≤
        ENNReal.ofReal (2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ)) :
    ENNReal.ofReal lam * μ {x | lam < N_T f x} ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂μ :=
  RieszHessianBounds.complex_eight_over_pi_upgrade μ N_T hf hlam hphase hquad

/-- **Theorem 1.2(c) (Conditional Joint Hessian-Gradient Complex `8 / π` Bound):**
For real-linear operators `H_phi`, `G_phi` valued in real inner product spaces `H₁`, `H₂` with
`c ≥ 0`, under the explicit four-quadrant distribution hypothesis `hquad` across all phase angles
`θ ∈ ℝ`, inner-product cross-term cancellation yields automatic `U(1)` phase invariance and proves
weak-type `(1, 1)` constant `≤ 8 / π` for both the pure complex Hessian modulus and the joint
complex Hessian-gradient modulus. -/
theorem bochner_hessian_grad_complex_eight_over_pi {X : Type*} [MeasurableSpace X]
    (μ : Measure X)
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (H_phi : (X → ℝ) → X → H₁) (G_phi : (X → ℝ) → X → H₂)
    {c : ℝ} (hc : 0 ≤ c)
    (hH_sub : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      H_phi (fun y => a * g₁ y - b * g₂ y) x = a • H_phi g₁ x - b • H_phi g₂ x)
    (hH_add : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      H_phi (fun y => a * g₁ y + b * g₂ y) x = a • H_phi g₁ x + b • H_phi g₂ x)
    (hG_sub : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      G_phi (fun y => a * g₁ y - b * g₂ y) x = a • G_phi g₁ x - b • G_phi g₂ x)
    (hG_add : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      G_phi (fun y => a * g₁ y + b * g₂ y) x = a • G_phi g₁ x + b • G_phi g₂ x)
    {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ} (hlam : 0 < lam)
    (hquad : ∀ θ : ℝ,
      ENNReal.ofReal lam *
          μ {x | lam < Real.sqrt
            (‖H_phi (fun y => (Complex.exp (θ * Complex.I) * f y).re) x‖ ^ 2 +
             ‖H_phi (fun y => (Complex.exp (θ * Complex.I) * f y).im) x‖ ^ 2 +
             c * ‖G_phi (fun y => (Complex.exp (θ * Complex.I) * f y).re) x‖ ^ 2 +
             c * ‖G_phi (fun y => (Complex.exp (θ * Complex.I) * f y).im) x‖ ^ 2)} ≤
        ENNReal.ofReal (2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ)) :
    ENNReal.ofReal lam *
        μ {x | lam < Real.sqrt (‖H_phi (fun y => (f y).re) x‖ ^ 2 +
          ‖H_phi (fun y => (f y).im) x‖ ^ 2)} ≤
      ENNReal.ofReal lam *
        μ {x | lam < Real.sqrt (‖H_phi (fun y => (f y).re) x‖ ^ 2 +
          ‖H_phi (fun y => (f y).im) x‖ ^ 2 +
          c * ‖G_phi (fun y => (f y).re) x‖ ^ 2 +
          c * ‖G_phi (fun y => (f y).im) x‖ ^ 2)} ∧
    ENNReal.ofReal lam *
        μ {x | lam < Real.sqrt (‖H_phi (fun y => (f y).re) x‖ ^ 2 +
          ‖H_phi (fun y => (f y).im) x‖ ^ 2 +
          c * ‖G_phi (fun y => (f y).re) x‖ ^ 2 +
          c * ‖G_phi (fun y => (f y).im) x‖ ^ 2)} ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂μ :=
  RieszHessianBounds.joint_hessian_grad_order2_complex_eight_over_pi μ H_phi G_phi hc
    hH_sub hH_add hG_sub hG_add hf hlam hquad

/-- **Theorem 1.2(d) (Conditional Mean-Sensitive Probability-Space Weak-`(1, 1)` Refinement):**
On any probability space `(X, μ)`, under explicit balayage clamping `0 ≤ μ_pos, μ_neg ≤ lam`, mass
conservation, active-set bound `lam * μ Ω ≤ ∫ |f| ∂μ`, exterior locality `houtside`, and variance
contraction `∫ ‖T(μ_pos - μ_neg)‖² ≤ Var_μ(μ_pos - μ_neg)` at height `lam > ∫ |f| ∂μ`, proves
`lam * (μ {lam < ‖T f‖}).toReal ≤ 2 * ∫ |f| ∂μ - (∫ f ∂μ)² / lam` (cf. Gutiérrez and Manfredi,
`arXiv:2610.26478v2`, Corollary 5.5). -/
theorem mean_sensitive_probability_weak_one_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {H : Type*} [SeminormedAddCommGroup H]
    (T : (X → ℝ) → X → H)
    {f μ_pos μ_neg : X → ℝ} (hf : Integrable f μ)
    (hμ_pos_int : Integrable μ_pos μ) (hμ_neg_int : Integrable μ_neg μ)
    {lam : ℝ} (hlam_gt : (∫ x, |f x| ∂μ) < lam)
    (hμ_pos : ∀ x, 0 ≤ μ_pos x ∧ μ_pos x ≤ lam)
    (hμ_neg : ∀ x, 0 ≤ μ_neg x ∧ μ_neg x ≤ lam)
    (hmass_pos : ∫ x, μ_pos x ∂μ = ∫ x, max (f x) 0 ∂μ)
    (hmass_neg : ∫ x, μ_neg x ∂μ = ∫ x, max (-f x) 0 ∂μ)
    {Ω : Set X}
    (hΩ : ENNReal.ofReal lam * μ Ω ≤ ENNReal.ofReal (∫ x, |f x| ∂μ))
    (houtside : ∀ᵐ x ∂μ, x ∉ Ω → ‖T f x‖ ≤ ‖T (fun y => μ_pos y - μ_neg y) x‖)
    (hT_int : Integrable (fun x => ‖T (fun y => μ_pos y - μ_neg y) x‖ ^ 2) μ)
    (hT_proj : ∫ x, ‖T (fun y => μ_pos y - μ_neg y) x‖ ^ 2 ∂μ ≤
      ∫ x, ((μ_pos x - μ_neg x) - ∫ y, (μ_pos y - μ_neg y) ∂μ) ^ 2 ∂μ) :
    lam * (μ {x | lam < ‖T f x‖}).toReal ≤
      2 * (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 / lam :=
  RieszHessianBounds.mean_sensitive_probability_weak_bound μ T hf hμ_pos_int hμ_neg_int hlam_gt
    hμ_pos hμ_neg hmass_pos hmass_neg hΩ houtside hT_int hT_proj

/-- **Theorem 1.3(a) (Constant-Drift Bakry-Émery Flatness, Ground-State Conjugation, & Blaschke Symbol):**
For every linear drift potential `ϕ(x) = -2⟪v, x⟫` on `ℝⁿ`:
1. `∇²(2⟪v, x⟫) = 0` (`CD(0, ∞)` Ricci flatness),
2. Unweighted Fourier symbol contraction `‖ξ‖⁴ / (‖ξ‖⁴ + 4⟪v, ξ⟫²) ≤ 1`,
3. Ground-state conjugation `-e^{⟪v, x⟫} L_v(e^{-⟪v, ·⟫} h)(x) = (-Δ + ‖v‖²) h(x)` and exact
   Hilbert-Schmidt symbol `∑_{i, j} ‖(I ξ_i - v_i)(I ξ_j - v_j)‖² = (‖ξ‖² + ‖v‖²)²`,
4. 1D Blaschke unimodular multiplier identity `‖-1 + 2v / (v + iξ)‖ = 1` (`v₁ ≠ 0`). -/
theorem constant_drift_hessian_flatness_and_isometry_symbol {n : ℕ}
    (v x ξ : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Differentiable ℝ h) (hh₂ : DifferentiableAt ℝ (fderiv ℝ h) x)
    {v₁ : ℝ} (hv₁ : v₁ ≠ 0) (ξ₁ : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => 2 * ⟪v, y⟫_ℝ)) x = 0 ∧
      ‖ξ‖ ^ 4 / (‖ξ‖ ^ 4 + 4 * ⟪v, ξ⟫_ℝ ^ 2) ≤ 1 ∧
      (-Real.exp ⟪v, x⟫_ℝ *
          ((∑ i : Fin n,
              fderiv ℝ (fun y =>
                fderiv ℝ (fun z => Real.exp (-⟪v, z⟫_ℝ) * h z) y (EuclideanSpace.single i 1))
                x (EuclideanSpace.single i 1)) +
            2 * ⟪v, gradient (fun z => Real.exp (-⟪v, z⟫_ℝ) * h z) x⟫_ℝ) =
        -(∑ i : Fin n,
            fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1))
              x (EuclideanSpace.single i 1)) +
          ‖v‖ ^ 2 * h x) ∧
      (∑ i : Fin n, ∑ j : Fin n,
        ‖(Complex.I * (ξ i : ℂ) - (v i : ℂ)) * (Complex.I * (ξ j : ℂ) - (v j : ℂ))‖ ^ 2) =
        (‖ξ‖ ^ 2 + ‖v‖ ^ 2) ^ 2 ∧
      (-1 + (2 * (v₁ : ℂ)) / ((v₁ : ℂ) + Complex.I * (ξ₁ : ℂ)) =
          ((v₁ : ℂ) - Complex.I * (ξ₁ : ℂ)) / ((v₁ : ℂ) + Complex.I * (ξ₁ : ℂ)) ∧
        ‖-1 + (2 * (v₁ : ℂ)) / ((v₁ : ℂ) + Complex.I * (ξ₁ : ℂ))‖ = 1) :=
  ⟨RieszHessianBounds.fderiv_fderiv_two_mul_inner_eq_zero v x,
   RieszHessianBounds.unweighted_drift_hessian_symbol_le_one v ξ,
   RieszHessianBounds.groundState_conj_drift_laplacian_euclidean v x hh hh₂,
   RieszHessianBounds.conjugated_drift_hessian_hs_symbol_sq_eq v ξ,
   RieszHessianBounds.blaschke_drift_multiplier_eq_and_norm hv₁ ξ₁⟩

/-- **Theorem 1.3(b) (Conditional Dimension- and Drift-Free Constant-Drift Order-2 Bounds):**
Across every dimension `n` and every drift vector `v ∈ ℝⁿ`, under explicit `L²(μ_v)` contractivity
`hL2` on measurable square-integrable functions and explicit signed partial-balayage / exterior
locality hypotheses `hbal_r`, `hbal_re`, `hbal_im` on `(ℝⁿ, exp(2⟪v, x⟫) dx)` (realizing raw-function
linearity from an `L¹ + L²` operator via representative selection and Hamel-basis extension), the
operator `H_v` satisfies weak-type `(1, 1)` constant `≤ 2` on `L¹(μ_v; ℝ)` and `≤ 8 / π` on
`L¹(μ_v; ℂ)`. -/
theorem constant_drift_order2_real_and_complex_weak_bounds {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : EuclideanSpace ℝ (Fin n))
    (H_v : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → H)
    (hlin_sub : ∀ (a b : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      H_v (fun y => a * g₁ y - b * g₂ y) x = a • H_v g₁ x - b • H_v g₂ x)
    (hlin_add : ∀ (a b : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      H_v (fun y => a * g₁ y + b * g₂ y) x = a • H_v g₁ x + b • H_v g₂ x)
    {f_real : EuclideanSpace ℝ (Fin n) → ℝ} {f_cplx : EuclideanSpace ℝ (Fin n) → ℂ}
    {lam : ℝ} (hlam : 0 < lam)
    (hf_r : Integrable f_real
      (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))))
    (hf_c : Integrable f_cplx
      (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))))
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable h
        (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))) →
      Integrable (fun x => (h x) ^ 2)
        (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))) →
        Integrable (fun x => ‖H_v h x‖ ^ 2)
          (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))) ∧
          ∫ x, ‖H_v h x‖ ^ 2
              ∂(volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))) ≤
            ∫ x, (h x) ^ 2
              ∂(volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))))
    (hbal_r : ∃ up um μp μm : EuclideanSpace ℝ (Fin n) → ℝ,
      let μ_v := volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))
      Integrable μp μ_v ∧ Integrable μm μ_v ∧
      (∀ᵐ x ∂μ_v, 0 ≤ μp x ∧ μp x ≤ lam) ∧
      (∀ᵐ x ∂μ_v, 0 ≤ μm x ∧ μm x ≤ lam) ∧
      (∫ x, μp x ∂μ_v ≤ ∫ x, max (f_real x) 0 ∂μ_v) ∧
      (∫ x, μm x ∂μ_v ≤ ∫ x, max (-f_real x) 0 ∂μ_v) ∧
      (ENNReal.ofReal lam * μ_v {x | 0 < up x} ≤
        ∫⁻ x, ENNReal.ofReal (max (f_real x) 0) ∂μ_v) ∧
      (ENNReal.ofReal lam * μ_v {x | 0 < um x} ≤
        ∫⁻ x, ENNReal.ofReal (max (-f_real x) 0) ∂μ_v) ∧
      (∀ᵐ x ∂μ_v, x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
        ‖H_v f_real x‖ = ‖H_v (fun y => μp y - μm y) x‖))
    (hbal_re : ∀ θ : ℝ, ∃ up um μp μm : EuclideanSpace ℝ (Fin n) → ℝ,
      let μ_v := volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))
      let g := fun y : EuclideanSpace ℝ (Fin n) => (Complex.exp (θ * Complex.I) * f_cplx y).re
      Integrable μp μ_v ∧ Integrable μm μ_v ∧
      (∀ᵐ x ∂μ_v, 0 ≤ μp x ∧ μp x ≤ lam) ∧
      (∀ᵐ x ∂μ_v, 0 ≤ μm x ∧ μm x ≤ lam) ∧
      (∫ x, μp x ∂μ_v ≤ ∫ x, max (g x) 0 ∂μ_v) ∧
      (∫ x, μm x ∂μ_v ≤ ∫ x, max (-g x) 0 ∂μ_v) ∧
      (ENNReal.ofReal lam * μ_v {x | 0 < up x} ≤
        ∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂μ_v) ∧
      (ENNReal.ofReal lam * μ_v {x | 0 < um x} ≤
        ∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂μ_v) ∧
      (∀ᵐ x ∂μ_v, x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
        ‖H_v g x‖ = ‖H_v (fun y => μp y - μm y) x‖))
    (hbal_im : ∀ θ : ℝ, ∃ up um μp μm : EuclideanSpace ℝ (Fin n) → ℝ,
      let μ_v := volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))
      let g := fun y : EuclideanSpace ℝ (Fin n) => (Complex.exp (θ * Complex.I) * f_cplx y).im
      Integrable μp μ_v ∧ Integrable μm μ_v ∧
      (∀ᵐ x ∂μ_v, 0 ≤ μp x ∧ μp x ≤ lam) ∧
      (∀ᵐ x ∂μ_v, 0 ≤ μm x ∧ μm x ≤ lam) ∧
      (∫ x, μp x ∂μ_v ≤ ∫ x, max (g x) 0 ∂μ_v) ∧
      (∫ x, μm x ∂μ_v ≤ ∫ x, max (-g x) 0 ∂μ_v) ∧
      (ENNReal.ofReal lam * μ_v {x | 0 < up x} ≤
        ∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂μ_v) ∧
      (ENNReal.ofReal lam * μ_v {x | 0 < um x} ≤
        ∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂μ_v) ∧
      (∀ᵐ x ∂μ_v, x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
        ‖H_v g x‖ = ‖H_v (fun y => μp y - μm y) x‖)) :
    let μ_v := volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))
    ENNReal.ofReal lam * μ_v {x | lam < ‖H_v f_real x‖} ≤
        ENNReal.ofReal 2 * ∫⁻ x, ‖f_real x‖ₑ ∂μ_v ∧
      ENNReal.ofReal lam * μ_v {x | lam <
          Real.sqrt (‖H_v (fun y => (f_cplx y).re) x‖ ^ 2 +
                     ‖H_v (fun y => (f_cplx y).im) x‖ ^ 2)} ≤
        ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f_cplx x‖ₑ ∂μ_v :=
  ⟨RieszHessianBounds.constant_drift_order2_hessian_weakOneOne_le_two v H_v hlam hf_r hL2 hbal_r,
   RieszHessianBounds.constant_drift_realLinear_complex_weakOneOne_le_eight_div_pi v H_v
     hlin_sub hlin_add hlam hf_c hL2 hbal_re hbal_im⟩

/-- **Theorem 1.4(a) (Exact `1 / log 2` Radial Bellman Function & Strict Jump Above `√2`):**
1. Strict separation `√2 < 10 / 7 < 1 / log 2` and tight decimal bracket
   `1.44269504 < 1 / log 2 < 1.44269505`,
2. Global `C¹` regularity (`ContDiff ℝ 1`), nonnegativity `0 ≤ ψ(r)`, and derivative sandwich
   `0 ≤ ψ'(r) ≤ 1 / log 2` of the closed-form radial Bellman function `ψ : ℝ → ℝ`,
3. Global 2D/complex pointwise Bellman inequality
   `(if 1 ≤ s_par² + s_perp² then 1 else 0) + ψ(r) + ψ'(r) s_par ≤ (1 / log 2) √((r + s_par)² + s_perp²)`
   for every `r ≥ 0` and all `s_par, s_perp ∈ ℝ`. -/
theorem drift_bellman_pointwise_and_sqrt_two_lt_inv_log_two :
    let psi : ℝ → ℝ := fun r =>
      if r ≤ 1 - Real.log 2 then 0
      else if r < 1 then (2 * Real.exp (r - 1) - r) / Real.log 2 - 1
      else r / Real.log 2 - 1
    let psi' : ℝ → ℝ := fun r =>
      if r ≤ 1 - Real.log 2 then 0
      else if r < 1 then (2 * Real.exp (r - 1) - 1) / Real.log 2
      else 1 / Real.log 2
    Real.sqrt 2 < (10 : ℝ) / 7 ∧
      (10 : ℝ) / 7 < 1 / Real.log 2 ∧
      Real.sqrt 2 < 1 / Real.log 2 ∧
      (1.44269504 : ℝ) < 1 / Real.log 2 ∧
      1 / Real.log 2 < (1.44269505 : ℝ) ∧
      ContDiff ℝ 1 psi ∧
      (∀ r : ℝ, HasDerivAt psi (psi' r) r ∧ 0 ≤ psi r ∧
        0 ≤ psi' r ∧ psi' r ≤ 1 / Real.log 2) ∧
      (∀ {r : ℝ}, 0 ≤ r → ∀ (s_par s_perp : ℝ),
        (if 1 ≤ s_par ^ 2 + s_perp ^ 2 then (1 : ℝ) else 0) + psi r + psi' r * s_par ≤
          (1 / Real.log 2) * Real.sqrt ((r + s_par) ^ 2 + s_perp ^ 2)) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5⟩ := RieszHessianBounds.sqrt_two_lt_inv_log_two
  exact ⟨h1, h2, h3, h4, h5, RieszHessianBounds.contDiff_driftBellmanPsi,
    fun r => ⟨RieszHessianBounds.hasDerivAt_driftBellmanPsi r,
              RieszHessianBounds.driftBellmanPsi_nonneg r,
              (RieszHessianBounds.driftBellmanPsiDeriv_bounds r).1,
              (RieszHessianBounds.driftBellmanPsiDeriv_bounds r).2⟩,
    fun hr s_par s_perp => RieszHessianBounds.driftBellmanPsi_pointwise_ineq hr s_par s_perp⟩

/-- **Theorem 1.4(b) (Integral Bellman Upper Bound `≤ 1 / log 2` Over Both `ℝ` and `ℂ`):**
Along any `C¹` real profile `m_r : ℝ → ℝ` and any `C¹` complex profile `m_c : ℝ → ℂ` on `[a, b]`
(`a ≤ b`) with `m_r a = 0` and `m_c a = 0`, the level-`1` derivative exceedance measure weighted
by `exp t` is bounded by `(1 / log 2)` times the `exp t`-weighted `L¹` norm of `m + m'` —
demonstrating zero complexification penalty (`1 / log 2` over both `ℝ` and `ℂ`). -/
theorem drift_bellman_integral_real_and_complex_upper_bound
    {m_r : ℝ → ℝ} (hm_r : ContDiff ℝ 1 m_r)
    {m_c : ℝ → ℂ} (hm_c : ContDiff ℝ 1 m_c)
    {a b : ℝ} (hab : a ≤ b) (hma_r : m_r a = 0) (hma_c : m_c a = 0) :
    (∫ t in a..b, (if 1 ≤ |deriv m_r t| then Real.exp t else 0) ≤
        (1 / Real.log 2) * ∫ t in a..b, |m_r t + deriv m_r t| * Real.exp t) ∧
      (∫ t in a..b, (if 1 ≤ ‖deriv m_c t‖ then Real.exp t else 0) ≤
        (1 / Real.log 2) * ∫ t in a..b, ‖m_c t + deriv m_c t‖ * Real.exp t) :=
  ⟨RieszHessianBounds.driftBellman_integral_real hm_r hab hma_r,
   RieszHessianBounds.driftBellman_integral_complex hm_c hab hma_c⟩

/-- **Theorem 1.4(c) (Unconditional Operator-Level `1 / log 2` Weak-`(1, 1)` Upper Bounds):**
For every `v ≠ 0` and every `lam > 0`, both the Hardy-minus-identity operator `T_H` on
`L¹((0, ∞); ℝ)` and `L¹((0, ∞); ℂ)` and the 1D constant-drift Hessian `H_v^{(1)}` on
`L¹(μ_v; ℝ)` and `L¹(μ_v; ℂ)` (`dμ_v = exp(2vx) dx`, integrating over `(-∞, x)` when `v > 0` and
`(x, ∞)` when `v < 0`) satisfy the unconditional weak-type `(1, 1)` upper bound `≤ 1 / log 2`. -/
theorem hardy_minus_id_and_drift_hessian_weak_upper_bound_inv_log_two
    {v : ℝ} (hv : v ≠ 0)
    {h_r : ℝ → ℝ} (hh_r : IntegrableOn h_r (Ioi 0) volume)
    {h_c : ℝ → ℂ} (hh_c : IntegrableOn h_c (Ioi 0) volume)
    {f_r : ℝ → ℝ}
    (hf_r : Integrable f_r (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))))
    {f_c : ℝ → ℂ}
    (hf_c : Integrable f_c (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))))
    {lam : ℝ} (hlam : 0 < lam) :
    let μ_v := volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))
    ENNReal.ofReal lam * volume {u : ℝ | 0 < u ∧
        lam < |-h_r u + (1 / u) * ∫ s in Ioo 0 u, h_r s|} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ u in Ioi 0, ‖h_r u‖ₑ ∧
    ENNReal.ofReal lam * volume {u : ℝ | 0 < u ∧
        lam < ‖-h_c u + (1 / u) • ∫ s in Ioo 0 u, h_c s‖} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ u in Ioi 0, ‖h_c u‖ₑ ∧
    ENNReal.ofReal lam * μ_v {x : ℝ | lam <
        |-f_r x + (2 * |v| * Real.exp (-2 * v * x)) *
          (if 0 < v then ∫ y in Iio x, f_r y * Real.exp (2 * v * y)
           else ∫ y in Ioi x, f_r y * Real.exp (2 * v * y))|} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ x, ‖f_r x‖ₑ ∂μ_v ∧
    ENNReal.ofReal lam * μ_v {x : ℝ | lam <
        ‖-f_c x + (2 * |v| * Real.exp (-2 * v * x)) •
          (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • f_c y
           else ∫ y in Ioi x, Real.exp (2 * v * y) • f_c y)‖} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ x, ‖f_c x‖ₑ ∂μ_v :=
  ⟨RieszHessianBounds.hardy_minus_id_real_weak_one_one_le_inv_log_two hh_r hlam,
   RieszHessianBounds.hardy_minus_id_complex_weak_one_one_le_inv_log_two hh_c hlam,
   RieszHessianBounds.drift_hessian_nonzero_real_weak_one_one_le_inv_log_two hv hf_r hlam,
   RieszHessianBounds.drift_hessian_nonzero_complex_weak_one_one_le_inv_log_two hv hf_c hlam⟩

/-- **Theorem 1.4(d) (Sharp `1 / log 2` Lower Bounds Over `ℝ` and `ℂ` for All `v ≠ 0`):**
Every universal weak-type `(1, 1)` constant (`C_Hr` over `ℝ`, `C_Hc` over `ℂ`) for `T_H` on `(0, ∞)`
satisfies `1 / log 2 ≤ C_Hr` and `1 / log 2 ≤ C_Hc`, and for every `v ≠ 0`, every universal
weak-type `(1, 1)` constant (`C_vr` over `ℝ`, `C_vc` over `ℂ`) for `H_v^{(1)}` on
`(ℝ, exp(2vx) dx)` satisfies `1 / log 2 ≤ C_vr` and `1 / log 2 ≤ C_vc` (hence both strictly `> √2`). -/
theorem hardy_minus_id_and_drift_hessian_weak_lower_bound_inv_log_two
    {v : ℝ} (hv : v ≠ 0) (C_Hr C_Hc C_vr C_vc : ℝ)
    (hCHr : ∀ (h : ℝ → ℝ), IntegrableOn h (Ioi 0) volume →
      ∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam * volume {u : ℝ | 0 < u ∧
            lam < |-h u + (1 / u) * ∫ s in Ioo 0 u, h s|} ≤
          ENNReal.ofReal C_Hr * ∫⁻ u in Ioi 0, ‖h u‖ₑ)
    (hCHc : ∀ (h : ℝ → ℂ), IntegrableOn h (Ioi 0) volume →
      ∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam * volume {u : ℝ | 0 < u ∧
            lam < ‖-h u + (1 / u) • ∫ s in Ioo 0 u, h s‖} ≤
          ENNReal.ofReal C_Hc * ∫⁻ u in Ioi 0, ‖h u‖ₑ)
    (hCvr : ∀ (f : ℝ → ℝ),
      Integrable f (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))) →
      ∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam *
          (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))
            {x : ℝ | lam < |-f x + (2 * |v| * Real.exp (-2 * v * x)) *
              (if 0 < v then ∫ y in Iio x, f y * Real.exp (2 * v * y)
               else ∫ y in Ioi x, f y * Real.exp (2 * v * y))|} ≤
          ENNReal.ofReal C_vr *
            ∫⁻ x, ‖f x‖ₑ ∂(volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))))
    (hCvc : ∀ (f : ℝ → ℂ),
      Integrable f (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))) →
      ∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam *
          (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))
            {x : ℝ | lam < ‖-f x + (2 * |v| * Real.exp (-2 * v * x)) •
              (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • f y
               else ∫ y in Ioi x, Real.exp (2 * v * y) • f y)‖} ≤
          ENNReal.ofReal C_vc *
            ∫⁻ x, ‖f x‖ₑ ∂(volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))) :
    1 / Real.log 2 ≤ C_Hr ∧ 1 / Real.log 2 ≤ C_Hc ∧
      1 / Real.log 2 ≤ C_vr ∧ 1 / Real.log 2 ≤ C_vc ∧
      Real.sqrt 2 < C_vr ∧ Real.sqrt 2 < C_vc := by
  have h1 := RieszHessianBounds.one_div_log_two_le_hardy_minus_id_weak_const C_Hr hCHr
  have h2 := RieszHessianBounds.one_div_log_two_le_hardy_minus_id_complex_weak_const C_Hc hCHc
  obtain ⟨h3, h4⟩ :=
    RieszHessianBounds.one_div_log_two_le_drift_hessian_nonzero_real_and_complex_weak_const
      hv C_vr C_vc hCvr hCvc
  have hsqrt := RieszHessianBounds.sqrt_two_lt_inv_log_two.2.2.1
  exact ⟨h1, h2, h3, h4, lt_of_lt_of_le hsqrt h3, lt_of_lt_of_le hsqrt h4⟩

/-- **Theorem 1.5 (Conditional Dunkl-Schrödinger Obstacle Halving `M_k + 2` & `(4 / π)(M_k + 2)`):**
Under explicit `L²(ν_k)` contractivity `hL2` on measurable square-integrable functions, explicit
reflected-orbit signed balayage and exterior locality `hbal_r` (`ν_k(Ω_sharp) ≤ (M_k + 1) ν_k(Ω)`),
and the explicit four-quadrant reflected bound `hquad_c` at prefactor `M_k + 2` (with raw-function
linearity realized via Hamel-basis extension from `L¹ + L²` classes), proves weak-type `(1, 1)`
bounds `≤ M_k + 2` over `ℝ` and `≤ (4 / π)(M_k + 2)` over `ℂ` (specializing at `M_k = 0` to `2`
and `8 / π`). -/
theorem dunkl_schrodinger_real_and_complex_halving {X H : Type*} [MeasurableSpace X]
    (ν_k : Measure X) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : (X → ℝ) → X → H)
    (hlin_sub : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      T (fun y => a * g₁ y - b * g₂ y) x = a • T g₁ x - b • T g₂ x)
    (hlin_add : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      T (fun y => a * g₁ y + b * g₂ y) x = a • T g₁ x + b • T g₂ x)
    {M_k : ℝ} (hM_k : 0 ≤ M_k)
    (hL2 : ∀ h : X → ℝ, AEStronglyMeasurable h ν_k → Integrable (fun x => (h x) ^ 2) ν_k →
      Integrable (fun x => ‖T h x‖ ^ 2) ν_k ∧ ∫ x, ‖T h x‖ ^ 2 ∂ν_k ≤ ∫ x, (h x) ^ 2 ∂ν_k)
    {f_r : X → ℝ} (hf_r : Integrable f_r ν_k)
    (hbal_r : ∀ lam : ℝ, 0 < lam →
      ∃ (up um μp μm : X → ℝ) (Ω_sharp : Set X),
        Integrable μp ν_k ∧ Integrable μm ν_k ∧
        (∀ᵐ x ∂ν_k, 0 ≤ μp x ∧ μp x ≤ lam) ∧
        (∀ᵐ x ∂ν_k, 0 ≤ μm x ∧ μm x ≤ lam) ∧
        (∫ x, μp x ∂ν_k ≤ ∫ x, max (f_r x) 0 ∂ν_k) ∧
        (∫ x, μm x ∂ν_k ≤ ∫ x, max (-f_r x) 0 ∂ν_k) ∧
        (ENNReal.ofReal lam * ν_k {x | 0 < up x} ≤ ∫⁻ x, ENNReal.ofReal (max (f_r x) 0) ∂ν_k) ∧
        (ENNReal.ofReal lam * ν_k {x | 0 < um x} ≤ ∫⁻ x, ENNReal.ofReal (max (-f_r x) 0) ∂ν_k) ∧
        (ν_k Ω_sharp ≤ ENNReal.ofReal (M_k + 1) * ν_k ({x | 0 < up x} ∪ {x | 0 < um x})) ∧
        (∀ᵐ x ∂ν_k, x ∉ Ω_sharp → T f_r x = T (fun y => μp y - μm y) x))
    {f_c : X → ℂ} (hf_c : Integrable f_c ν_k)
    (hquad_c : ∀ (lam : ℝ), 0 < lam → ∀ θ : ℝ,
      ENNReal.ofReal lam *
          ν_k {x | lam < Real.sqrt
            (‖T (fun y => (Complex.exp (θ * Complex.I) * f_c y).re) x‖ ^ 2 +
             ‖T (fun y => (Complex.exp (θ * Complex.I) * f_c y).im) x‖ ^ 2)} ≤
        ENNReal.ofReal ((M_k + 2) * ∫ x, (|(Complex.exp (θ * Complex.I) * f_c x).re| +
          |(Complex.exp (θ * Complex.I) * f_c x).im|) ∂ν_k)) :
    (M_k + 2 < 2 * (M_k + 2)) ∧
      (∀ lam : ℝ, 0 < lam →
        ENNReal.ofReal lam * ν_k {x | ENNReal.ofReal lam < ‖T f_r x‖ₑ} ≤
          ENNReal.ofReal (M_k + 2) * ∫⁻ x, ‖f_r x‖ₑ ∂ν_k) ∧
      (∀ lam : ℝ, 0 < lam →
        ENNReal.ofReal lam * ν_k {x | ENNReal.ofReal lam <
            ENNReal.ofReal (Real.sqrt
              (‖T (fun y => (f_c y).re) x‖ ^ 2 + ‖T (fun y => (f_c y).im) x‖ ^ 2))} ≤
          ENNReal.ofReal ((4 / Real.pi) * (M_k + 2)) * ∫⁻ x, ‖f_c x‖ₑ ∂ν_k) :=
  ⟨(RieszHessianBounds.dunkl_schrodinger_constant_halving hM_k).2,
   RieszHessianBounds.dunkl_schrodinger_real_hasWeakOneOneBound ν_k T hf_r hM_k hL2 hbal_r,
   RieszHessianBounds.dunkl_schrodinger_complex_hasWeakOneOneBound ν_k T hlin_sub hlin_add hf_c
     hM_k hquad_c⟩

/-- **Theorem 1.6 (Spherical-to-OU Scalar Limits, Abstract Chaos Approximation, & Mehler `L¹` Blowup):**
Unites:
1. Scalar convergence of the rescaled spherical heat multiplier `exp(-t k(n - 2 + k)/n)` to the
   Ornstein-Uhlenbeck heat/Mehler multiplier `exp(-tk)` as `n → ∞` (coinciding at `r = e^{-t}` with
   the classical radial harmonic extension multiplier `r^k` on `S^{n-1}`),
2. Abstract normed-space finite-chaos approximation `‖P_n (∑_{j ≤ K} f_j) - ∑_{j ≤ K} e^{-tj} f_j‖ → 0`
   for linear contractions `P_n` under the exact eigenmode hypothesis `heig` (`P_n Q_j = e^{-tj} Q_j`),
3. Gauss-Weingarten normal-component remainder decay `((n - 1)/n²) ⟪x, ∇g⟫² → 0`,
4. Elementary arithmetic comparison `2√2 + 1 < √(n - 1)` for all `n ≥ 16` for Arcozzi's degree-`1`
   multiplier `((n - 2 + k)/k)^{1/2}` (Arcozzi 1998, eq. (36), p. 214), and
5. Epperson's `p = 1` holomorphy sector angle collapse (`arccos |2/1 - 1| = 0`), the Gaussian
   completion-of-squares algebraic numerator identity, strict positivity of the quadratic `|y|²`
   exponent `c_{σ, τ} = (e^{-2σ} sin² τ) / (2(1 - e^{-2σ} cos(2τ)))`, and super-Gaussian blowup as
   `y → +∞` of the integrated `L¹(γ_n)` norm of the off-real Mehler kernel (`σ > 0`, `sin τ ≠ 0`). -/
theorem poincare_spherical_mehler_and_ou_chaos_bridge
    {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (P_n : ∀ n, E n →ₗ[ℝ] E n) (f_k Q_k : ℕ → ∀ n, E n) (err : ℕ → ℕ → ℝ)
    (K k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hcontr : ∀ n (v : E n), ‖P_n n v‖ ≤ ‖v‖)
    (heig : ∀ j ∈ Finset.range (K + 1), ∀ n,
      P_n n (Q_k j n) = Real.exp (-t * (j : ℝ)) • Q_k j n)
    (herr_le : ∀ j ∈ Finset.range (K + 1), ∀ n, ‖f_k j n - Q_k j n‖ ≤ err j n)
    (herr_lim : ∀ j ∈ Finset.range (K + 1), Tendsto (err j) atTop (𝓝 0))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x grad_g : V)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : Real.sin τ ≠ 0) :
    Tendsto (fun n : ℕ =>
        Real.exp (-t * ((k : ℝ) * ((n : ℝ) - 2 + (k : ℝ)) / (n : ℝ))) -
          Real.exp (-t * (k : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖P_n n (∑ j ∈ Finset.range (K + 1), f_k j n) -
          ∑ j ∈ Finset.range (K + 1), Real.exp (-t * (j : ℝ)) • f_k j n‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (((n : ℝ) - 1) / (n : ℝ) ^ 2) * (⟪x, grad_g⟫_ℝ) ^ 2) atTop (𝓝 0) ∧
      (∀ n : ℕ, 16 ≤ n → 2 * Real.sqrt 2 + 1 < Real.sqrt ((n : ℝ) - 1)) ∧
      Real.arccos |(2 : ℝ) / 1 - 1| = 0 ∧
      (Real.exp (-2 * σ) * Real.cos τ ^ 2 * (1 - Real.exp (-2 * σ)) ^ 2 -
          (Real.exp (-2 * σ) * Real.cos (2 * τ) - Real.exp (-4 * σ)) *
            (1 - Real.exp (-2 * σ) * Real.cos (2 * τ)) =
        Real.exp (-2 * σ) * Real.sin τ ^ 2 *
          (1 - 2 * Real.exp (-2 * σ) * Real.cos (2 * τ) + Real.exp (-4 * σ))) ∧
      0 < (Real.exp (-2 * σ) * Real.sin τ ^ 2) /
            (2 * (1 - Real.exp (-2 * σ) * Real.cos (2 * τ))) ∧
      Tendsto (fun y : ℝ =>
        Real.exp (((Real.exp (-2 * σ) * Real.sin τ ^ 2) /
          (2 * (1 - Real.exp (-2 * σ) * Real.cos (2 * τ)))) * y ^ 2)) atTop atTop :=
  ⟨(RieszHessianBounds.spherical_eigenvalue_and_poisson_multiplier_tendsto k t).2.2,
   (RieszHessianBounds.poisson_harmonic_lift_chaos_sum_tendsto P_n f_k Q_k err K ht
     hcontr heig herr_le herr_lim).2,
   (RieszHessianBounds.gauss_weingarten_shape_operator_hs_sq_eq_and_tendsto x grad_g).2,
   RieszHessianBounds.arcozzi_ball_riesz_degree_one_spectral_check.2.1,
   RieszHessianBounds.epperson_holomorphy_sector_collapse_at_p_eq_one.1,
   (RieszHessianBounds.complex_mehler_exponent_pos_and_superGaussian_blowup hσ hτ).2.2.1,
   (RieszHessianBounds.complex_mehler_exponent_pos_and_superGaussian_blowup hσ hτ).2.1,
   (RieszHessianBounds.complex_mehler_exponent_pos_and_superGaussian_blowup hσ hτ).2.2.2.2⟩

/-- **Theorem 1.7 (Subordinated Poisson Semigroup Variation Constant `C_{1/2} ∈ (1.141831, 1.141832)`
and Conditional Cesàro-Subordinated Maximal Bound):**
For the Lévy `1/2`-stable subordinator density `ψ(s) = (1 / (2 √π)) s^{-3/2} exp(-1 / (4s))`:
1. `ψ` has derivative `((1 - 6s) / (4s²)) ψ(s)` on `(0, ∞)` (sign change at `s_* = 1 / 6`) and
   unit total mass `∫_{s > 0} ψ(s) ds = 1`,
2. The ergodic-subordination variation weight `C_{1/2} = ∫_{s > 0} s |ψ'(s)| ds` (the transfer
   mechanism of Stein 1970, Ch. III, and Junge and Xu 2007, Corollary 4.6 and
   Remark 4.7, p. 408) satisfies the exact closed-form identity
   `C_{1/2} = 1 - (4 / √π) ∫_{u > √(3/2)} exp(-u²) du + √(6 / π) exp(-3 / 2)` and the certified
   six-decimal rational bracket `1141831 / 1000000 < C_{1/2} < 1141832 / 1000000`,
3. For every bounded continuous trajectory `g` on `[0, ∞)` and `t₀ > 0`, improper integration by
   parts gives `∫_{s > 0} ψ(s) g(t₀² s) ds = ∫_{s > 0} (-s ψ'(s)) ((1 / (t₀² s)) ∫_{0..t₀² s} g(u) du) ds`,
4. Under the explicit maximal weak-type `(1, 1)` hypothesis `hM_weak` with constant `1` on `(X, μ)`
   (`Hopf-Dunford-Schwartz`), the Cesàro-subordinated maximal operator
   `sup_{t > 0} |∫_{s > 0} (-s ψ'(s)) M(t² s) f(x) ds|` satisfies weak-type `(1, 1)` constant
   `≤ C_{1/2} < 1141832 / 1000000`. -/
theorem subordinated_poisson_variation_and_weak_one_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (M : ℝ → (X → ℝ) → X → ℝ) {f : X → ℝ}
    (hM_weak : ∀ (a : ℝ), 0 < a →
      ENNReal.ofReal a * μ {x : X | ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : 0 < r, ‖M r f x‖ₑ} ≤
        ∫⁻ x, ‖f x‖ₑ ∂μ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {B : ℝ} (hB_bound : ∀ u : ℝ, 0 ≤ u → |g u| ≤ B)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    let psi : ℝ → ℝ := fun s =>
      (1 / (2 * Real.sqrt Real.pi)) * s ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * s))
    let C_half : ℝ := ∫ s in Ioi (0 : ℝ), s * |deriv psi s|
    (∀ {s : ℝ}, 0 < s → HasDerivAt psi (((1 - 6 * s) / (4 * s ^ 2)) * psi s) s) ∧
      (∫ s in Ioi (0 : ℝ), psi s = 1) ∧
      (C_half = 1 - (4 / Real.sqrt Real.pi) * (∫ u in Ioi (Real.sqrt (3 / 2)), Real.exp (-u ^ 2)) +
          Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2)) ∧
      ((1141831 : ℝ) / 1000000 < C_half ∧ C_half < (1141832 : ℝ) / 1000000) ∧
      (∫ s in Ioi (0 : ℝ), psi s * g (t₀ ^ 2 * s) =
        ∫ s in Ioi (0 : ℝ),
          (-s * deriv psi s) * ((1 / (t₀ ^ 2 * s)) * ∫ u in (0 : ℝ)..(t₀ ^ 2 * s), g u)) ∧
      (∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam *
            μ {x : X | ENNReal.ofReal lam <
              ⨆ t : ℝ, ⨆ _ : 0 < t,
                ‖∫ s in Ioi (0 : ℝ), (-s * deriv psi s) * M (t ^ 2 * s) f x‖ₑ} ≤
          ENNReal.ofReal C_half * ∫⁻ x, ‖f x‖ₑ ∂μ ∧
        ENNReal.ofReal lam *
            μ {x : X | ENNReal.ofReal lam <
              ⨆ t : ℝ, ⨆ _ : 0 < t,
                ‖∫ s in Ioi (0 : ℝ), (-s * deriv psi s) * M (t ^ 2 * s) f x‖ₑ} ≤
          ENNReal.ofReal ((1141832 : ℝ) / 1000000) * ∫⁻ x, ‖f x‖ₑ ∂μ) := by
  dsimp only
  have hpsi_eq : (fun s : ℝ =>
      (1 / (2 * Real.sqrt Real.pi)) * s ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * s))) =
      RieszHessianBounds.levyHalfDensity := rfl
  simp only [hpsi_eq]
  exact ⟨fun hs => RieszHessianBounds.hasDerivAt_levyHalfDensity hs,
         RieszHessianBounds.integral_levyHalfDensity_eq_one,
         RieszHessianBounds.subordinated_poisson_variation_closed_form.2,
         RieszHessianBounds.subordinated_poisson_variation_bounds,
         RieszHessianBounds.subordinated_poisson_ergodic_ibp hg_cont hB_bound ht₀,
         RieszHessianBounds.subordinated_poisson_maximal_weak_one_one μ M hM_weak⟩

end RieszHessianStatements
end
