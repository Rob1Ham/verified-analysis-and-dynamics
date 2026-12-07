import EuclideanMaximal.Defs
import EuclideanMaximal.SpectorStockdaleBridge
import EuclideanMaximal.HeatWindowedTauberian
import EuclideanMaximal.HeatCollarQuarticAbsorption
import EuclideanMaximal.CurlFreeHessianAndSpatialSquare
import EuclideanMaximal.StoppingTimeMinimaxAndStarFocal
import EuclideanMaximal.DeterministicBlossomLocalization
import EuclideanMaximal.LaguerreFlagNerveAndStarCones
import EuclideanMaximal.LaguerreBallSurfaceDichotomy
import EuclideanMaximal.LaguerreMomentBarycenterNonGrazing
import EuclideanMaximal.LaguerreWindowedTreeLemma
import EuclideanMaximal.SpherePolarAndBellman
import EuclideanMaximal.EllipsoidComparisons
import EuclideanMaximal.HighDimStructuralObstructions
import EuclideanMaximal.IsotropicCodeAndPiercingObstruction
import EuclideanMaximal.ThueMorseAndParallelDiskObstructions

/-!
# Headline Statements: Euclidean Maximal Reductions, Restricted Weak-Type `(1, 1)` Regimes, and High-Dimensional Structural Barriers

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper or local `def` appears in any theorem signature below.

## Scope & Hypothesis Transparency

* **Open global conjecture:** Whether the centered Euclidean Hardy–Littlewood maximal weak-type
  `(1, 1)` constant `c_n` on `ℝⁿ` (Stein–Strömberg, *Ark. Mat.* **21**, 1983, 259–269) or the
  centered Euclidean heat maximal weak-type `(1, 1)` constant `h_n` is bounded independently of
  the ambient dimension `n` (`c_n = O(1)` and `h_n = O(1)`) **remains open**.
* **Unconditional theorems formalized here (`21` of `28` headline theorems):**
  - *Pointwise ball-to-heat bridge & sharpness (`Theorem 1.1`):* exact `A_n = Γ(n/2+1)(2e/n)^{n/2}`
    and `√(π e / 2) √n` kernel and maximal comparisons across all `n ≥ 1` and arbitrary `f : ℝⁿ → ℝ`
    (with bounded-input non-vacuity `|f| ≤ M ⇒ ℋ_* |f|(x) ≤ M`), optimality of `A_n` across all
    `t > 0`, and optimality of `√(π e / 2)` at `n = 1`.
  - *Parabolic Tauberian, Rellich calculus, curl-free Hessian null Lagrangian, Miranda–Nirenberg
    constant `9`, & Sz.-Nagy `9/π²` (`Theorems 2.1, 2.3, 2.6, 2.7` clauses (a)–(c) and obstacle
    trace in (d)):* `(1+1/n)^n < e < 5` ball microdoubling, cubic Tauberian optimization constants
    `< 3.967` and `< 4.998`, pointwise `C²` Rellich mixed-derivative cancellation, pointwise `C³`
    curl-free Hessian null-Lagrangian identity `(Δψ)² - |D²ψ|_{HS}² = div((Δψ)∇ψ - (D²ψ)∇ψ)`,
    rank-1 Hessian bracket vanishing, compactly supported `C³` `L²` isometry and all-dimension
    Miranda–Nirenberg inequality with constant `9`, 1D single-lobe sharp constant
    `9 / π² ∈ (0.91189, 0.91190)` with soliton saturation, and `C^{1,1}` Stampacchia primitive
    envelope.
  - *`t = 0` stopping-time minimax duality, star-shaped `< e/(e - 1)` & radial `≤ 4` bounds
    (`Theorems 3.1–3.3`), and deterministic blossom residue geometry & `[1, n]` / `[1, √n]` /
    `[1, 2]` window factors (`Theorem 3.4` clauses (a) & (c)):* Tonelli stopping-time lower bound
    and dual weak-`(1,1)` certification, finite-set LP minimax equality, supercritical Bessel `z = 0`
    bound `≤ 1`, `A_n ≥ A_2 = e`, forward/backward paraboloid outer micro-shell bound
    `< 2 / (e - 1) < e / (e - 1)`, annular/star-shaped focal bound `≤ e / (e - 1)`, tangent-ball
    sector enclosure `≤ 2 vol(B(0, ρ))`, and 1D two-chain interval covering yielding radial `≤ 4`.
  - *Laguerre arrangement geometry, `< 4 max(1, S/r_min)` exposed surface area, sign-immune
    reverse-Markov non-grazing, fixed-`k` thin-shell vanishing, & `1785600` octave-separated
    windowed trees (`Theorems 4.1–4.3, 4.5, 4.6` clause (a)).*
  - *Ambient sphere `< 5.35` & polar `L log L(S^{n-1})` factorization via the centered spherical-cap
    maximal operator on `S^{n-1}`, solid-ellipsoid `GL(ℝⁿ)` invariance vs. `‖A‖ · ‖A⁻¹‖` surface Jacobian
    oscillation, & oblate-ellipsoid trough/amplification (`Theorems 5.1, 5.3, 5.4`).*
  - *High-dimensional structural barriers (`Theorems 6.1` clauses (a)–(b) and shell window bound,
    `6.2–6.5`):* `3^d = 3^{n/2}` simultaneously strictly exposed orthogonal-triangle ultra-collapsed
    Laguerre cells in `ℝ^{2d}`, `3^{n/2}` Rota Brownian-bridge endpoint concentration ratio,
    `(3√3 / 4)^n / n^{3/2}` spherical sagitta crowding blowup, `4(n-1)`-atom two-latitude
    isotropic-covariance spherical code and multi-scale star-cone avoidance, Cesàro cubic
    `A³/(16κ)` square-function bound, Thue–Morse parabolic Cantor `> 0.0545 · 2^{k+1}` bound, and
    parallel `(n-1)`-disk wake blowup `> n - 1`.
* **Conditional reductions and explicit-interface theorems (`Theorems 1.2, 2.2, 2.4, 2.5, 2.7`
  clause (d), `3.4` clause (b), `4.4, 4.6` clause (b), `5.2, 6.1` clause (c)):**
  Every external analytic hypothesis or single-window / PDE dissipation interface is stated
  explicitly in the theorem signature: `HeatMaximalWeakBound → SpectorStockdaleMainTheorem` and
  explicit constant transfer `C ↦ √(π e / 2) C` (`Spector & Stockdale 2026`, `arXiv:2609.05377v2`,
  whose heat bound is kept as an unassumed `Prop`), `NaorTaoScaleLocalization` (`Theorem 2.2`),
  integrated collar / Rellich–Poon / Stampacchia dissipation interfaces (`Theorems 2.4, 2.5, 2.7`
  clause (d), `6.1` clause (c)), single-window minimax hypothesis `hWin` in the `[1, W] ⇒ global`
  blossom transfer (`Theorem 3.4` clause (b)), `HasRayTransversalityBound` (`Theorem 4.4`),
  `MovingBallChainFluxHypothesis` (`Theorem 4.6` clause (b) with explicit constant `57536000`), and
  1D factor tail hypotheses in product/torus Bellman cascades (`Theorem 5.2`).
-/

open Set MeasureTheory Real Filter Topology
open scoped ENNReal BigOperators InnerProductSpace Gradient Interval

namespace EuclideanMaximalStatements

/-! ## Part I — Pointwise Ball-to-Heat Bridge, Optimality, & Weak-Type `(1, 1)` Transfer -/

/-- **Theorem 1.1 — Pointwise Ball-to-Heat Comparison & Sharpness Across All Dimensions (`n ≥ 1`):**
1. Exact kernel comparison at `t = r² / (2n)` with `A_n = Γ(n/2 + 1)(2e / n)^{n/2}` and universal
   `√(π e / 2) √n` envelope;
2. Optimality of `A_n` across every dimension `n ≥ 1` and every time `t > 0`;
3. Optimality of `√(π e / 2)` at `n = 1` across every `t > 0`;
4. Pointwise maximal inequalities `ℳ f(x) ≤ A_n ℋ_* |f|(x)` and
   `ℳ f(x) ≤ √(π e / 2) √n ℋ_* |f|(x)` for every arbitrary `f : ℝⁿ → ℝ` and `x ∈ ℝⁿ`, together with
   bounded-input non-vacuity `(|f| ≤ M) → ℋ_* |f|(x) ≤ M`. -/
theorem spector_stockdale_pointwise_comparison_and_optimality
    {n : ℕ} (hn : 0 < n) {r t c M : ℝ} (hr : 0 < r) (ht : 0 < t)
    (y x : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    let t_opt : ℝ := r ^ 2 / (2 * (n : ℝ))
    let A_n : ℝ := Real.Gamma ((n : ℝ) / 2 + 1) * (2 * rexp 1 / (n : ℝ)) ^ ((n : ℝ) / 2)
    let h_kern (d : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
      (4 * π * s) ^ (-((d : ℝ) / 2)) * rexp (-‖z‖ ^ 2 / (4 * s))
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
        (fun _ => (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹) y ≤
      A_n * h_kern n t_opt y ∧
     (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
        (fun _ => (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹) y ≤
      √(π * rexp 1 / 2) * √(n : ℝ) * h_kern n t_opt y) ∧
    ((∀ z : EuclideanSpace ℝ (Fin n),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
          (fun _ => (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹) z ≤
        c * h_kern n t z) → A_n ≤ c) ∧
    ((∀ z : EuclideanSpace ℝ (Fin 1),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r).indicator
          (fun _ => (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r))⁻¹) z ≤
        c * h_kern 1 t z) → √(π * rexp 1 / 2) ≤ c) ∧
    ((⨆ rad : ℝ, ⨆ _ : 0 < rad, (volume (Metric.ball x rad))⁻¹ *
        ∫⁻ z in Metric.ball x rad, ‖f z‖ₑ) ≤
      ENNReal.ofReal A_n *
        (⨆ s : ℝ, ⨆ _ : 0 < s, ∫⁻ z, ENNReal.ofReal (h_kern n s (x - z)) * ‖f z‖ₑ) ∧
     (⨆ rad : ℝ, ⨆ _ : 0 < rad, (volume (Metric.ball x rad))⁻¹ *
        ∫⁻ z in Metric.ball x rad, ‖f z‖ₑ) ≤
      ENNReal.ofReal (√(π * rexp 1 / 2) * √(n : ℝ)) *
        (⨆ s : ℝ, ⨆ _ : 0 < s, ∫⁻ z, ENNReal.ofReal (h_kern n s (x - z)) * ‖f z‖ₑ) ∧
     ((∀ z, |f z| ≤ M) →
      (⨆ s : ℝ, ⨆ _ : 0 < s, ∫⁻ z, ENNReal.ofReal (h_kern n s (x - z)) * ‖f z‖ₑ) ≤
        ENNReal.ofReal M)) :=
  ⟨⟨EuclideanMaximal.ball_kernel_le_heatKernel_exact n hn hr y,
    EuclideanMaximal.ball_kernel_le_heatKernel n hn hr y⟩,
   EuclideanMaximal.kernel_constant_ge n hn hr ht,
   EuclideanMaximal.kernel_constant_ge_dim_one hr ht,
   ⟨EuclideanMaximal.hlMaximal_le_exact_heatMaximalAbs n hn f x,
    EuclideanMaximal.hlMaximal_le_heatMaximalAbs n hn f x,
    fun hM => EuclideanMaximal.heatMaximalAbs_le_of_abs_le n f hM x⟩⟩

/-- **Theorem 1.2 — Conditional Weak-Type `(1, 1)` Transfer (`HeatMaximalWeakBound → SpectorStockdaleMainTheorem`):**
If the centered Euclidean heat maximal operator obeys weak-type `(1, 1)` bound `C log(1 + n)` across
all `n ≥ 1` (`Spector & Stockdale 2026`, `arXiv:2609.05377v2`, Theorem 1.2, kept here as an
explicit unassumed `Prop`), then the centered Euclidean Hardy–Littlewood maximal operator obeys
weak-type `(1, 1)` bound `C' √n log(1 + n)` across all `n ≥ 1` with explicit constant
`C' = √(π e / 2) C`. -/
theorem heat_maximal_weak_bound_implies_ball_weak_bound :
    let HeatMaximalWeakBound : Prop :=
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
        (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a *
          volume {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal a <
            ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, ((4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * t))) * f y‖ₑ})
          ≤ ENNReal.ofReal (C * Real.log (1 + n)) * ∫⁻ x, ‖f x‖ₑ
    let SpectorStockdaleMainTheorem : Prop :=
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
        (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a *
          volume {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal a <
            ⨆ r : ℝ, ⨆ _ : 0 < r, (volume (Metric.ball x r))⁻¹ *
              ∫⁻ y in Metric.ball x r, ‖f y‖ₑ})
          ≤ ENNReal.ofReal (C * √(n : ℝ) * Real.log (1 + n)) * ∫⁻ x, ‖f x‖ₑ
    (HeatMaximalWeakBound → SpectorStockdaleMainTheorem) ∧
    (∀ C : ℝ,
      (∀ n : ℕ, 0 < n → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
        (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a *
          volume {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal a <
            ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, ((4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * t))) * f y‖ₑ})
          ≤ ENNReal.ofReal (C * Real.log (1 + n)) * ∫⁻ x, ‖f x‖ₑ) →
      ∀ n : ℕ, 0 < n → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
        (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a *
          volume {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal a <
            ⨆ r : ℝ, ⨆ _ : 0 < r, (volume (Metric.ball x r))⁻¹ *
              ∫⁻ y in Metric.ball x r, ‖f y‖ₑ})
          ≤ ENNReal.ofReal (√(π * rexp 1 / 2) * C * √(n : ℝ) * Real.log (1 + n)) *
              ∫⁻ x, ‖f x‖ₑ) :=
  ⟨EuclideanMaximal.spectorStockdaleMainTheorem_of_heatMaximalWeakBound,
   fun _ hH n hn f hf => EuclideanMaximal.weak_bound_transfer hH n hn f hf⟩

/-! ## Part II — Parabolic Tauberian, Collar Quartic Absorption, & Curl-Free Hessian / Spatial Square Function -/

/-- **Theorem 2.1 — Euclidean Ball Microdoubling & Cubic Tauberian Optimization Bounds:**
For every `n ≥ 1` and `r > 0`, `(1 + 1 / n)^n < e < 5` and
`vol(B(x, (1 + 1/n) r)) < e · vol(B(x, r))`; moreover, global padded and single-octave cubic
Tauberian optimization give `h_n ≤ 16 + 3.967 Q_global^{1/3} ≤ 16 + 4 Q_global^{1/3}` and
`H_oct ≤ 16 + 4.998 Q_oct^{1/3} ≤ 16 + 5 Q_oct^{1/3}`. -/
theorem euclidean_ball_microdoubling_and_cubic_tauberian {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {r h_n Q_global H_oct Q_oct : ℝ} (hr : 0 < r) :
    ((1 + 1 / (n : ℝ)) ^ n < rexp 1 ∧
      rexp 1 < 5 ∧
      volume.real (Metric.ball x ((1 + 1 / (n : ℝ)) * r)) <
        rexp 1 * volume.real (Metric.ball x r)) ∧
    ((0 ≤ Q_global →
        h_n ≤ 16 + 2 * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) * Q_global ^ (1 / 3 : ℝ) →
        h_n ≤ 16 + 3.967 * Q_global ^ (1 / 3 : ℝ) ∧ h_n ≤ 16 + 4 * Q_global ^ (1 / 3 : ℝ)) ∧
     (0 ≤ Q_oct →
        H_oct ≤ 16 +
          (2 : ℝ) ^ (4 / 3 : ℝ) * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) * Q_oct ^ (1 / 3 : ℝ) →
        H_oct ≤ 16 + 4.998 * Q_oct ^ (1 / 3 : ℝ) ∧ H_oct ≤ 16 + 5 * Q_oct ^ (1 / 3 : ℝ))) :=
  ⟨⟨EuclideanMaximal.one_add_inv_pow_lt_exp_one hn,
    EuclideanMaximal.exp_one_lt_five,
    EuclideanMaximal.volume_real_ball_microdoubling hn x hr⟩,
   ⟨fun hQg hg => EuclideanMaximal.global_padded_cubic_tauberian_norm_bounds hQg hg,
    fun hQo ho => EuclideanMaximal.single_octave_unpadded_cubic_tauberian_norm_bounds hQo ho⟩⟩

/-- **Theorem 2.2 — Conditional `(log n)^{1/3}` Windowed Heat Synthesis (`n ≥ 3`):**
Under explicit `[t_min, n² t_min]` scale localization (`hNT`), padded cubic Tauberian optimization
(`hTaub`), and dyadic octave additivity `≤ (3 log n + 2) Q_oct` (`hOct`), one obtains
`h_n ≤ (17 C_NT)(1 + (log n)^{1/3} Q_oct^{1/3})`. -/
theorem windowed_heat_log_one_third_synthesis {n : ℕ} (hn : 3 ≤ n)
    {C_NT h_n Q_oct : ℝ} (hQ : 0 ≤ Q_oct) (H_win Q_win : ℝ → ℝ → ℝ)
    (hNT : 0 ≤ C_NT ∧ ∀ M : ℝ,
      (∀ t_min : ℝ, 0 < t_min → H_win t_min ((n : ℝ) ^ 2 * t_min) ≤ M) → h_n ≤ C_NT * (1 + M))
    (hTaub : ∀ t_a t_b : ℝ, 0 < t_a → t_a ≤ t_b →
      0 ≤ Q_win (rexp (-1 / 4) * t_a) (rexp (1 / 4) * t_b) ∧
      H_win t_a t_b ≤ 16 + 2 * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) *
        (Q_win (rexp (-1 / 4) * t_a) (rexp (1 / 4) * t_b)) ^ (1 / 3 : ℝ))
    (hOct : ∀ t_min : ℝ, 0 < t_min →
      Q_win (rexp (-1 / 4) * t_min) (rexp (1 / 4) * (n : ℝ) ^ 2 * t_min) ≤
        (3 * Real.log (n : ℝ) + 2) * Q_oct) :
    h_n ≤ C_NT * (17 + 3.967 * (3 * Real.log (n : ℝ) + 2) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ)) ∧
      h_n ≤ (17 * C_NT) * (1 + (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ)) :=
  EuclideanMaximal.conditional_heat_maximal_log_one_third_bound hn hQ H_win Q_win hNT hTaub hOct

/-- **Theorem 2.3 — Pointwise `C²` Rellich Spatiotemporal Divergence Cancellation:**
Coordinate-derivative and Hilbert-gradient identity cancelling all mixed `∂²_{y_i t} Φ` cross-terms
for every `C²` field `Φ : ℝⁿ → ℝ → ℝ` and differentiable ramp `ψ : ℝ → ℝ`. -/
theorem rellich_spatiotemporal_divergence_cancellation {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ψ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hψ : DifferentiableAt ℝ ψ (Φ y t)) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i (1 : ℝ)
    let dyPhi : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ :=
      fun x τ i => deriv (fun s : ℝ => Φ (x + s • e i) τ) 0
    let dyyPhi : Fin n → ℝ :=
      fun i => deriv (fun s : ℝ => dyPhi (y + s • e i) t i) 0
    (∑ i : Fin n,
        deriv (fun s : ℝ =>
          ψ (Φ (y + s • e i) t) * t * deriv (Φ (y + s • e i)) t * dyPhi (y + s • e i) t i) 0)
      + deriv (fun τ : ℝ =>
          -(1 / 2 : ℝ) * ψ (Φ y τ) * τ * ‖∇ (fun x => Φ x τ) y‖ ^ 2) t
      = -ψ (Φ y t) * t * (deriv (Φ y) t - ∑ i : Fin n, dyyPhi i) * deriv (Φ y) t
        + ψ (Φ y t) * t * (deriv (Φ y) t) ^ 2
        - (1 / 2 : ℝ) * deriv ψ (Φ y t) * t * (-deriv (Φ y) t) * ‖∇ (fun x => Φ x t) y‖ ^ 2
        - (1 / 2 : ℝ) * ψ (Φ y t) * ‖∇ (fun x => Φ x t) y‖ ^ 2 :=
  EuclideanMaximal.rellich_divergence_deriv_gradient_norm_identity Φ ψ y t hΦ hψ

/-- **Theorem 2.4 — Coupled Order-0 / Order-1 Collar Quartic Absorption & Volume-Radius Encroachment:**
Completing the Hilbert–Schmidt Hessian square on `{κ < Φ < 2κ}` yields
`κ m Q_{>2κ} ≤ min(2 I_src^{(2)}, I_src^{(0)}) + I_quart ≤ min(2 I_src^{(2)}, I_src^{(0)}) + 4 Λ_grad κ m`,
while any encroachment ball `B(x_c, 2 √(t(Λ - log C_D))) ⊆ Ω` with `vol(Ω) ≤ m / κ` forces
`Λ ≤ log C_D + R_vol² / (4 t)` (`and < (1/2) log n + R_vol² / (4 t)` when `C_D < √n`). -/
theorem coupled_collar_quartic_absorption_and_volume_encroachment
    {α : Type*} [MeasurableSpace α] {n : ℕ} (hn : 0 < n)
    (μ : Measure α) (Omega_st : Set α)
    (Φ t dtPhi w : α → ℝ)
    (gradPhi : α → Fin n → ℝ) (hessPhi : α → Fin n → Fin n → ℝ)
    {kappa m Q_gt_2kappa I_src_0 I_src_2 Lambda_grad C_D t_enc Lambda : ℝ}
    (hk : 0 < kappa) (hm : 0 < m) (hCD : 0 < C_D) (ht_enc : 0 < t_enc)
    (ht_nonneg : ∀ᵐ p ∂μ, 0 ≤ t p)
    (hw_nonneg : ∀ᵐ p ∂μ.restrict Omega_st, 0 ≤ w p)
    (hLam_nonneg : 0 ≤ Lambda_grad)
    (hcollar_meas : MeasurableSet {p | kappa < Φ p ∧ Φ p < 2 * kappa})
    (hL2_int : Integrable (fun p =>
      (min 1 (max ((Φ p - kappa) / kappa) 0)) ^ 2 * t p * (dtPhi p) ^ 2) μ)
    (hhess_int : Integrable (fun p =>
      (min 1 (max ((Φ p - kappa) / kappa) 0)) ^ 2 * t p *
        ∑ i : Fin n, ∑ j : Fin n, (hessPhi p i j) ^ 2) μ)
    (hcordes_int : Integrable (fun p =>
      (if kappa < Φ p ∧ Φ p < 2 * kappa then 2 * (Φ p - kappa) / kappa ^ 2 else 0) * t p *
        ∑ i : Fin n, ∑ j : Fin n, gradPhi p i * hessPhi p i j * gradPhi p j) μ)
    (hw_grad_int : IntegrableOn (fun p =>
      t p * (if kappa < Φ p ∧ Φ p < 2 * kappa then 2 * (Φ p - kappa) / kappa ^ 2 else 0) * w p *
        ∑ i : Fin n, (gradPhi p i) ^ 2) Omega_st μ)
    (hcol_int : IntegrableOn
      (fun p => ((Φ p - kappa) / kappa ^ 2) * t p * (-dtPhi p) * ∑ i : Fin n, (gradPhi p i) ^ 2)
      {p | kappa < Φ p ∧ Φ p < 2 * kappa} μ)
    (hquart_int : IntegrableOn
      (fun p => t p * (∑ i : Fin n, (gradPhi p i) ^ 2) ^ 2)
      {p | kappa < Φ p ∧ Φ p < 2 * kappa} μ)
    (hdir_int : IntegrableOn (fun p => ∑ i : Fin n, (gradPhi p i) ^ 2)
      {p | kappa < Φ p ∧ Φ p < 2 * kappa} μ)
    (hQ_le_L2 : kappa * m * Q_gt_2kappa ≤
      ∫ p, (min 1 (max ((Φ p - kappa) / kappa) 0)) ^ 2 * t p * (dtPhi p) ^ 2 ∂μ)
    (hBochner_0 :
      (∫ p, (min 1 (max ((Φ p - kappa) / kappa) 0)) ^ 2 * t p * (dtPhi p) ^ 2 ∂μ)
        + (∫ p, (min 1 (max ((Φ p - kappa) / kappa) 0)) ^ 2 * t p *
            ∑ i : Fin n, ∑ j : Fin n, (hessPhi p i j) ^ 2 ∂μ)
        + (∫ p, (if kappa < Φ p ∧ Φ p < 2 * kappa then 2 * (Φ p - kappa) / kappa ^ 2 else 0) *
            t p * ∑ i : Fin n, ∑ j : Fin n, gradPhi p i * hessPhi p i j * gradPhi p j ∂μ)
        + (∫ p in Omega_st,
            t p * (if kappa < Φ p ∧ Φ p < 2 * kappa then 2 * (Φ p - kappa) / kappa ^ 2 else 0) *
              w p * ∑ i : Fin n, (gradPhi p i) ^ 2 ∂μ)
        = I_src_0)
    (hRellich_1 :
      (∫ p, (min 1 (max ((Φ p - kappa) / kappa) 0)) ^ 2 * t p * (dtPhi p) ^ 2 ∂μ) ≤
      I_src_2 + ∫ p in {p | kappa < Φ p ∧ Φ p < 2 * kappa},
        ((Φ p - kappa) / kappa ^ 2) * t p * (-dtPhi p) * ∑ i : Fin n, (gradPhi p i) ^ 2 ∂μ)
    (hDirichlet :
      (∫ p in {p | kappa < Φ p ∧ Φ p < 2 * kappa}, ∑ i : Fin n, (gradPhi p i) ^ 2 ∂μ) ≤
        kappa * m)
    (hLambda : ∀ p ∈ {p | kappa < Φ p ∧ Φ p < 2 * kappa},
      (t p * ∑ i : Fin n, (gradPhi p i) ^ 2) / (Φ p) ^ 2 ≤ Lambda_grad)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ_fin : volume Ω ≠ ⊤)
    (hΩ_vol : volume.real Ω ≤ m / kappa)
    (henc : Real.log C_D < Lambda →
      ∃ x_c : EuclideanSpace ℝ (Fin n),
        Metric.ball x_c (2 * Real.sqrt (t_enc * (Lambda - Real.log C_D))) ⊆ Ω) :
    let collar := {p | kappa < Φ p ∧ Φ p < 2 * kappa}
    let I_quart := (1 / kappa ^ 2) * ∫ p in collar, t p * (∑ i : Fin n, (gradPhi p i) ^ 2) ^ 2 ∂μ
    let omega_val := √π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
    let R_vol := (m / (kappa * omega_val)) ^ (1 / (n : ℝ))
    (kappa * m * Q_gt_2kappa ≤ min (2 * I_src_2) I_src_0 + I_quart ∧
      kappa * m * Q_gt_2kappa ≤ min (2 * I_src_2) I_src_0 + 4 * Lambda_grad * kappa * m) ∧
    (Lambda ≤ Real.log C_D + R_vol ^ 2 / (4 * t_enc) ∧
      (C_D < Real.sqrt (n : ℝ) →
        Lambda < (1 / 2 : ℝ) * Real.log (n : ℝ) + R_vol ^ 2 / (4 * t_enc))) := by
  have hc := EuclideanMaximal.coupled_order_zero_and_one_collar_bound μ Omega_st Φ t dtPhi w
    gradPhi hessPhi hk ht_nonneg hw_nonneg hLam_nonneg hcollar_meas hL2_int hhess_int hcordes_int
    hw_grad_int hcol_int hquart_int hdir_int hQ_le_L2 hBochner_0 hRellich_1 hDirichlet hLambda
  have hv := EuclideanMaximal.volume_radius_encroachment_collar_bound hn Ω hm hk hCD ht_enc hΩ_fin
    hΩ_vol henc
  exact ⟨⟨hc.2.1, hc.2.2⟩, hv⟩

/-- **Theorem 2.5 — Cutoff-Free Inhomogeneous Rellich–Poon Identity & Early-Gradient Bound:**
Exact backward-Gaussian square completion `2 τ A(A - F) = 2 τ(A - F/2)² - (τ/2) F²` yielding
`E_Phi(τ_*) ≤ ∫_{τ_*}^{t_0} (τ/2) ∫ F² dγ_τ` and `τ_* ‖∫ G dγ_{τ_*}‖² ≤ ∫_{τ_*}^{t_0} (τ/2) ∫ F² dγ_τ`
with zero spatial cutoff. -/
theorem cutoff_free_rellich_poon_inhomogeneous_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → Measure α)
    (E_Phi : ℝ → ℝ) (A F : ℝ → α → ℝ) (G : α → E)
    {τ_star t₀ : ℝ} (hτ_pos : 0 < τ_star) (hτ_le : τ_star ≤ t₀)
    [IsProbabilityMeasure (γ τ_star)]
    (hE_t0 : E_Phi t₀ = 0)
    (hA_int : ∀ τ ∈ Icc τ_star t₀, Integrable (fun y => A τ y * (A τ y - F τ y)) (γ τ))
    (hsq_int : ∀ τ ∈ Icc τ_star t₀, Integrable (fun y => (A τ y - F τ y / 2) ^ 2) (γ τ))
    (hF_int : ∀ τ ∈ Icc τ_star t₀, Integrable (fun y => (F τ y) ^ 2) (γ τ))
    (hderiv : ∀ τ ∈ uIcc τ_star t₀,
      HasDerivAt E_Phi (2 * τ * ∫ y, A τ y * (A τ y - F τ y) ∂(γ τ)) τ)
    (hint_sq : IntervalIntegrable
      (fun τ => 2 * τ * ∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) volume τ_star t₀)
    (hint_F : IntervalIntegrable
      (fun τ => (τ / 2) * ∫ y, (F τ y) ^ 2 ∂(γ τ)) volume τ_star t₀)
    (hG_int : Integrable G (γ τ_star))
    (hG2_int : Integrable (fun y => ‖G y‖ ^ 2) (γ τ_star))
    (hE_def : E_Phi τ_star = τ_star * ∫ y, ‖G y‖ ^ 2 ∂(γ τ_star)) :
    (E_Phi τ_star +
        ∫ τ in τ_star..t₀, 2 * τ * (∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) =
      ∫ τ in τ_star..t₀, (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ))) ∧
    E_Phi τ_star ≤ ∫ τ in τ_star..t₀, (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ)) ∧
    τ_star * ‖∫ y, G y ∂(γ τ_star)‖ ^ 2 ≤
      ∫ τ in τ_star..t₀, (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ)) :=
  EuclideanMaximal.rellich_poon_inhomogeneous_energy_identity_and_bound γ E_Phi A F G hτ_pos hτ_le
    hE_t0 hA_int hsq_int hF_int hderiv hint_sq hint_F hG_int hG2_int hE_def

/-- **Theorem 2.6 — Curl-Free Spatial Hessian Null Lagrangian & All-Dimension Miranda–Nirenberg Constant `9`:**
1. Pointwise `C³` null-Lagrangian divergence identity `(Δψ)² - |D²ψ|_{HS}² = div((Δψ)∇ψ - (D²ψ)∇ψ)`;
2. Identical vanishing of all three weighted null-Lagrangian brackets on rank-1 Hessians `τ v ⊗ v`;
3. For every compactly supported `C³` scalar field `ψ : ℝⁿ → ℝ` with `|ψ| ≤ B`, exact `L²` Hessian-to-Laplacian
   isometry `∫ |D²ψ|_{HS}² = ∫ (Δψ)²` and dimension-free Miranda–Nirenberg bound
   `∫ |∇ψ|⁴ ≤ 9 B² ∫ (Δψ)²`. -/
theorem curl_free_hessian_null_lagrangian_and_miranda_nirenberg_nine {n : ℕ}
    (ψ₀ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ₀ : ContDiff ℝ 3 ψ₀)
    (y : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) (τ : ℝ)
    (hψ_cd : ContDiff ℝ 3 ψ) (hψ_supp : HasCompactSupport ψ)
    {B : ℝ} (hB : 0 ≤ B) (hψ_bd : ∀ x, |ψ x| ≤ B) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i (1 : ℝ)
    let g₀ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun j x => fderiv ℝ ψ₀ x (e j)
    let H₀ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x => fderiv ℝ (g₀ j) x (e i)
    let lap₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ k : Fin n, H₀ k k x
    let hsSq₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i : Fin n, ∑ j : Fin n, (H₀ i j x) ^ 2
    let V₀ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun i x => lap₀ x * g₀ i x - ∑ j : Fin n, H₀ i j x * g₀ j x
    let M : Fin n → Fin n → ℝ := fun i j => τ * v i * v j
    let G : ℝ := ∑ i : Fin n, (v i) ^ 2
    let T : ℝ := ∑ i : Fin n, M i i
    let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun j x => fderiv ℝ ψ x (e j)
    let H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x => fderiv ℝ (g j) x (e i)
    let gradSq : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i : Fin n, (g i x) ^ 2
    let lap : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ k : Fin n, H k k x
    let hsSq : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i : Fin n, ∑ j : Fin n, (H i j x) ^ 2
    ((∑ i : Fin n, fderiv ℝ (V₀ i) y (e i)) = (lap₀ y) ^ 2 - hsSq₀ y) ∧
    ((T ^ 2 - ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 = 0) ∧
      (T * G - ∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j = 0) ∧
      (T * (∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j) -
        ∑ i : Fin n, (∑ j : Fin n, M i j * v j) ^ 2 = 0)) ∧
    ((∫ x, hsSq x = ∫ x, (lap x) ^ 2) ∧
      (∫ x, (gradSq x) ^ 2 ≤ 9 * B ^ 2 * ∫ x, (lap x) ^ 2)) :=
  ⟨EuclideanMaximal.curl_free_hessian_null_lagrangian_pointwise ψ₀ hψ₀ y,
   EuclideanMaximal.rank_one_hessian_null_lagrangian_vanishing v τ,
   EuclideanMaximal.miranda_nirenberg_compact_support_le_nine ψ hψ_cd hψ_supp hB hψ_bd⟩

/-- **Theorem 2.7 — Sharp 1D Sz.-Nagy Constant `9 / π²` & Sub-`Λ` Vertical Spatial Square Function:**
1. Decimal bracket `0.91189 < 9 / π² < 0.91190 < 1`;
2. Exact 1D single-lobe inequality `∫_a^b (f')⁴ ≤ (9 / π²) B² ∫_a^b (f'')²` for every `C²` function
   `f` with `|f| ≤ B`, `f'(a) = f'(b) = 0`, and sign-definite `f'` on `[a, b]`, plus exact algebraic
   soliton saturation;
3. `C^{1,1}` Stampacchia primitive `Θ_Λ(s)` envelope and everywhere derivative `min(max s 0, Λ)`;
4. Obstacle trace bound `(1/2) ∫ μ_obs² ≤ (1/2) κ m` and sub-`Λ` spatial square-function bound
   `G_spat_sub_Λ ≤ Λ m` under explicit Stampacchia dissipation inequality `hdissip`. -/
theorem sz_nagy_sharp_1d_constant_and_sub_lambda_spatial_square
    {Y : Type*} [MeasurableSpace Y] (m_Y : Measure Y)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    {a b B κ Λ m G_spat_sub_Λ : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hf_bd : ∀ x ∈ Set.Icc a b, |f x| ≤ B)
    (hfa : deriv f a = 0) (hfb : deriv f b = 0)
    (hsign : (∀ x ∈ Set.Icc a b, 0 ≤ deriv f x) ∨ (∀ x ∈ Set.Icc a b, deriv f x ≤ 0))
    (hκ : 0 ≤ κ) (hΛ : 0 < Λ)
    (μ_obs u₀ : Y → ℝ)
    (hμ_nn : ∀ y, 0 ≤ μ_obs y) (hμ_hi : ∀ y, μ_obs y ≤ κ)
    (hμ_int : Integrable μ_obs m_Y) (hμ_sq_int : Integrable (fun y => (μ_obs y) ^ 2) m_Y)
    (hμ_mass : ∫ y, μ_obs y ∂m_Y ≤ m)
    (hu₀_nn : ∀ y, 0 ≤ u₀ y) (hu₀_int : Integrable u₀ m_Y)
    (hΘ_int : Integrable (fun y =>
      if u₀ y ≤ 0 then 0 else if u₀ y ≤ Λ then (u₀ y) ^ 2 / 2 else Λ * u₀ y - Λ ^ 2 / 2) m_Y)
    (hu₀_mass : ∫ y, u₀ y ∂m_Y ≤ m) :
    let Θ : ℝ → ℝ := fun s => if s ≤ 0 then 0 else if s ≤ Λ then s ^ 2 / 2 else Λ * s - Λ ^ 2 / 2
    ((0.91189 : ℝ) < 9 / Real.pi ^ 2 ∧ 9 / Real.pi ^ 2 < (0.91190 : ℝ) ∧ 9 / Real.pi ^ 2 < 1) ∧
    ((∫ x in a..b, (deriv f x) ^ 4 ≤
        (9 / Real.pi ^ 2) * B ^ 2 * ∫ x in a..b, (deriv (deriv f) x) ^ 2) ∧
      ((Real.pi / 3) = (9 / Real.pi ^ 2) * ((2 * Real.pi / 3) / 2) ^ 2 * (Real.pi / 3))) ∧
    ((∀ s : ℝ, 0 ≤ s → 0 ≤ Θ s ∧ Θ s ≤ Λ * s ∧ Θ s ≤ s ^ 2 / 2) ∧
      (∀ s : ℝ, HasDerivAt Θ (min (max s 0) Λ) s)) ∧
    (((1 / 2 : ℝ) * ∫ y, (μ_obs y) ^ 2 ∂m_Y ≤ (1 / 2 : ℝ) * κ * m) ∧
      ((G_spat_sub_Λ ≤ ∫ y, Θ (u₀ y) ∂m_Y) → G_spat_sub_Λ ≤ Λ * m)) :=
  ⟨EuclideanMaximal.sz_nagy_sharp_1d_constant_bounds,
   ⟨EuclideanMaximal.sz_nagy_1d_single_lobe_sharp_bound f hf hab hB hf_bd hfa hfb hsign,
    EuclideanMaximal.sz_nagy_soliton_algebraic_saturation⟩,
   EuclideanMaximal.stampacchia_primitive_properties hΛ,
   ⟨(EuclideanMaximal.sub_lambda_spatial_square_function_and_trace_bounds m_Y hκ hΛ μ_obs u₀ hμ_nn
      hμ_hi hμ_int hμ_sq_int hμ_mass hu₀_nn hu₀_int hΘ_int hu₀_mass le_rfl).1,
    fun hdissip =>
      (EuclideanMaximal.sub_lambda_spatial_square_function_and_trace_bounds m_Y hκ hΛ μ_obs u₀ hμ_nn
        hμ_hi hμ_int hμ_sq_int hμ_mass hu₀_nn hu₀_int hΘ_int hu₀_mass hdissip).2⟩⟩

/-! ## Part III — Stopping-Time `T_τ*` Minimax Duality, Star-Shaped `< e/(e - 1)` & Radial `≤ 4` Bounds, and Deterministic `[1, W]` Blossom Localization -/

/-- **Theorem 3.1 — `t = 0` Stopping-Time `T_τ*` Dual Certification & Exact Finite-Set LP Minimax:**
1. Tonelli stopping-time lower bound `α m_X(E) ≤ (sup_z m_X(E) ∫_E K(y,z) dμ(y)) ν(Z)` for every
   probability measure `μ` supported on `E`;
2. Dual weak-type `(1, 1)` certification `α m_X(E) ≤ C ‖f‖_{L¹(m_Z)}` whenever
   `m_X(E) (T_τ* μ)(z) ≤ C` `m_Z`-a.e.;
3. Exact finite-set LP minimax / Farkas identity `min_{w ∈ Δ_M} max_j (wᵀ A)_j = max_{p ∈ Δ_N} min_i (A p)_i`. -/
theorem stopping_time_minimax_duality_and_finite_lp_farkas
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (m_X : Measure X) (ν m_Z : Measure Z) [SFinite ν] [SFinite m_Z]
    (E : Set X) (hE_meas : MeasurableSet E)
    (K : X → Z → ENNReal) (hK_meas : Measurable (Function.uncurry K))
    (f : Z → ℝ) (hf_meas : AEMeasurable (fun z => ‖f z‖ₑ) m_Z)
    {α α' C : ℝ}
    (hα_ν : ∀ y ∈ E, ENNReal.ofReal α ≤ ∫⁻ z, K y z ∂ν)
    (hα_f : ∀ y ∈ E, ENNReal.ofReal α' ≤ ∫⁻ z, K y z * ‖f z‖ₑ ∂m_Z)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ_supp : μ Eᶜ = 0)
    (hdual : ∀ᵐ z ∂m_Z, m_X E * (∫⁻ y in E, K y z ∂μ) ≤ ENNReal.ofReal C)
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (A : Fin M → Fin N → ℝ) :
    let Δ (k : ℕ) : Set (Fin k → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin k, w i = 1}
    let hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    let hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (ENNReal.ofReal α * m_X E ≤ (⨆ z : Z, m_X E * ∫⁻ y in E, K y z ∂μ) * ν univ) ∧
    (ENNReal.ofReal α' * m_X E ≤ ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂m_Z) ∧
    (∃ w_star ∈ Δ M, ∃ p_star ∈ Δ N,
      (∀ w ∈ Δ M,
        Finset.univ.sup' hN_ne (fun j => ∑ i : Fin M, w_star i * A i j) ≤
          Finset.univ.sup' hN_ne (fun j => ∑ i : Fin M, w i * A i j)) ∧
      (∀ p ∈ Δ N,
        Finset.univ.inf' hM_ne (fun i => ∑ j : Fin N, A i j * p j) ≤
          Finset.univ.inf' hM_ne (fun i => ∑ j : Fin N, A i j * p_star j)) ∧
      Finset.univ.sup' hN_ne (fun j => ∑ i : Fin M, w_star i * A i j) =
        Finset.univ.inf' hM_ne (fun i => ∑ j : Fin N, A i j * p_star j)) :=
  ⟨EuclideanMaximal.stopping_time_minimax_lower_bound m_X ν E hE_meas K hK_meas hα_ν μ hμ_supp,
   EuclideanMaximal.stopping_time_dual_weak_one_one_certification m_X m_Z E hE_meas K hK_meas f
    hf_meas hα_f μ hμ_supp hdual,
   EuclideanMaximal.finite_lp_minimax_duality hM hN A⟩

/-- **Theorem 3.2 — Supercritical Bessel `z = 0` Maximum, Paraboloid `< 2/(e - 1)`, & Star-Shaped Focal `≤ e/(e - 1)` Bounds:**
1. Gamma rising-factorial domination proving the spherically averaged heat power series is `≤ 1`
   whenever `s ≥ r² / (2n)` (`attained at z = 0`);
2. Monotonicity `A_2 = e ≤ A_n` for all `n ≥ 2`;
3. Forward/backward paraboloid outer micro-shell bound `< 2 / (e - 1) < e / (e - 1)` (`n ≥ 2`);
4. Direct sharp-ball star-shaped / annular focal bound `volume E * (T_r* μ_exp)(x) ≤ e / (e - 1)`
   everywhere on `ℝⁿ` across all `n ≥ 1`. -/
theorem supercritical_heat_paraboloid_and_star_focal_bounds
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {r s u r₀ R₀ T R_star : ℝ}
    (hr : 0 < r) (hs : r ^ 2 / (2 * (n₁ : ℝ)) ≤ s) (hu : 0 ≤ u)
    (hr₀ : 0 < r₀) (hrR : r₀ ≤ R₀ / 2) (hT : R₀ ^ 2 / (n₂ : ℝ) ≤ T)
    (hR_star : 0 < R_star)
    (E : Set (EuclideanSpace ℝ (Fin n₁))) (hE_sub : E ⊆ Metric.closedBall 0 R_star)
    (hA_sub : {y : EuclideanSpace ℝ (Fin n₁) |
      rexp (-1 / (n₁ : ℝ)) * R_star < ‖y‖ ∧ ‖y‖ ≤ R_star} ⊆ E)
    (rad : EuclideanSpace ℝ (Fin n₁) → ℝ)
    (hrad_ge : ∀ y, rexp (-1 / (n₁ : ℝ)) * R_star < ‖y‖ → ‖y‖ ≤ R_star → ‖y‖ ≤ rad y) :
    let β := r ^ 2 / (4 * s)
    let A_val (d : ℕ) : ℝ := Real.Gamma ((d : ℝ) / 2 + 1) * (2 * rexp 1 / (d : ℝ)) ^ ((d : ℝ) / 2)
    let A_exp := {y : EuclideanSpace ℝ (Fin n₁) |
      rexp (-1 / (n₁ : ℝ)) * R_star < ‖y‖ ∧ ‖y‖ ≤ R_star}
    let μ_exp : Measure (EuclideanSpace ℝ (Fin n₁)) := (volume A_exp)⁻¹ • volume.restrict A_exp
    (β ≤ (n₁ : ℝ) / 2 ∧
      rexp (-u) * (∑' k : ℕ, (Real.Gamma ((n₁ : ℝ) / 2) / Real.Gamma ((k : ℝ) + (n₁ : ℝ) / 2)) *
        β ^ k * (u ^ k / (k.factorial : ℝ))) ≤ 1) ∧
    (A_val 2 = rexp 1 ∧ rexp 1 ≤ A_val n₂) ∧
    ((((1 - (r₀ / R₀) ^ n₂) / (1 - (1 - 1 / (n₂ : ℝ)) ^ n₂)) *
        ((n₂ : ℝ) / A_val n₂) * Real.log (1 / (1 - 1 / (n₂ : ℝ))) <
      (rexp 1 / (rexp 1 - 1)) * ((n₂ : ℝ) / (((n₂ : ℝ) - 1) * A_val n₂))) ∧
     ((rexp 1 / (rexp 1 - 1)) * ((n₂ : ℝ) / (((n₂ : ℝ) - 1) * A_val n₂)) ≤ 2 / (rexp 1 - 1)) ∧
     (2 / (rexp 1 - 1) < rexp 1 / (rexp 1 - 1))) ∧
    (IsProbabilityMeasure μ_exp ∧ μ_exp Eᶜ = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin n₁),
        volume E * (∫⁻ y in E,
            (volume (Metric.ball y (rad y)))⁻¹ * (Metric.ball y (rad y)).indicator 1 x ∂μ_exp) ≤
          ENNReal.ofReal (rexp 1 / (rexp 1 - 1))) := by
  have hp := EuclideanMaximal.paraboloid_outer_microshell_lt_two_div_exp_sub_one hn₂ hr₀ hrR hT
  exact ⟨EuclideanMaximal.supercritical_heat_bessel_series_le_one hn₁ hr hs hu,
         EuclideanMaximal.exp_one_le_A_n hn₂,
         ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩,
         EuclideanMaximal.sharp_ball_focal_bound_le_exp_div_exp_sub_one hn₁ hR_star E hE_sub
          hA_sub rad hrad_ge⟩

/-- **Theorem 3.3 — Euclidean Tangent-Ball Sector Enclosure `≤ 2 ω_n ρ^n` & Radial `≤ 4` Bound:**
1. For every `n ≥ 1`, unit vector `e₁ ∈ ℝⁿ`, `t > 0`, and `ρ > 0`, `B(t e₁, ρ)` is enclosed in its
   radially star-convex hull `D_{t, ρ}` around `‖z‖ = t` with `volume D_{t, ρ} ≤ 2 volume(B(0, ρ))`;
2. Every finite family of closed intervals in `ℝ` decomposes into two pairwise-disjoint subfamilies,
   giving 1D weak-type `(1, 1)` constant `≤ 2` on arbitrary Borel measures `m, ν` on `ℝ`, and
   combining with the factor-`2` sector enclosure to give the dimension-free radial bound `≤ 4`. -/
theorem tangent_ball_sector_enclosure_and_radial_le_four
    {n : ℕ} (hn : 1 ≤ n)
    (e₁ : EuclideanSpace ℝ (Fin n)) (he₁ : ‖e₁‖ = 1) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ I, a i ≤ b i)
    (m ν m_rad ν_rad : Measure ℝ) {α₀ α : ℝ} (hα₀ : 0 ≤ α₀) (hα : 0 < α)
    (hdens : ∀ i ∈ I, ENNReal.ofReal α₀ * m (Set.Icc (a i) (b i)) ≤ ν (Set.Icc (a i) (b i)))
    (hsector_transfer : ∀ i ∈ I,
      ENNReal.ofReal (α / 2) * m_rad (Set.Icc (a i) (b i)) ≤ ν_rad (Set.Icc (a i) (b i))) :
    let D_sec : Set (EuclideanSpace ℝ (Fin n)) :=
      {z | ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
        ∃ s : ℝ, 0 ≤ s ∧ z = s • u ∧
        ∃ τ : ℝ, 0 ≤ τ ∧ ‖τ • u - t • e₁‖ < ρ ∧ min t τ ≤ s ∧ s ≤ max t τ}
    (Metric.ball (t • e₁) ρ ⊆ D_sec ∧
      volume D_sec ≤ 2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ)) ∧
    (ENNReal.ofReal α₀ * m (⋃ i ∈ I, Set.Icc (a i) (b i)) ≤ 2 * ν Set.univ) ∧
    (ENNReal.ofReal α * m_rad (⋃ i ∈ I, Set.Icc (a i) (b i)) ≤ 4 * ν_rad Set.univ) :=
  ⟨EuclideanMaximal.tangent_ball_sector_enclosure hn e₁ he₁ ht hρ,
   EuclideanMaximal.finite_closed_interval_two_chain_weak_bound I a b hab m ν hα₀ hdens,
   EuclideanMaximal.radial_maximal_weak_bound_le_four I a b hab m_rad ν_rad hα hsector_transfer⟩

/-- **Theorem 3.4 — Deterministic Multi-Window `(1 + τ)`-Blossom Localization (`[1, W] ⇒ Global` & `[1, 2] ⇒ O(log n)`):**
1. Residue-class scale separation modulo `q = ⌈log(1/τ)/log W⌉ + 1` forcing `B(y, r_y) ∩ B(z, r_z) ≠ ∅ → y ∈ B(z, (1 + τ) r_z)`;
2. Top-down recursive blossom construction on `ℝⁿ` transferring any single-window `[1, W]` minimax
   bound `C_W` to the global dual bound `(⌈log(1/τ)/log W⌉ + 1)(√C_W + (1 + τ)^{n/2})² + ε`;
3. Specialization at `τ = 1 / n` (`n ≥ 2`) yielding residue counts `2` on `[1, n]`, `3` on `[1, √n]`,
   and `⌈log₂ n⌉ + 1` on `[1, 2]` (`so C_{[1, 2]} = O(1) ⇒ c_n = O(log n)`). -/
theorem deterministic_multiwindow_blossom_localization
    {n n₂ : ℕ} (hn : 1 ≤ n) (hn₂ : 2 ≤ n₂)
    {W τ C_W C_n1 C_nsqrt C_n2 ε r_y r_z : ℝ}
    (hW : 1 < W) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hCW : 0 ≤ C_W)
    (h1 : 0 ≤ C_n1) (h2 : 0 ≤ C_nsqrt) (h3 : 0 ≤ C_n2) (hε : 0 < ε)
    {k m : ℤ} (hkm : k < m)
    (hmod : k % ((Nat.ceil (Real.log (1 / τ) / Real.log W) + 1 : ℕ) : ℤ) =
            m % ((Nat.ceil (Real.log (1 / τ) / Real.log W) + 1 : ℕ) : ℤ))
    (hry_hi : r_y < W ^ (k + 1)) (hrz_lo : W ^ m ≤ r_z)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE_meas : MeasurableSet E)
    (hE_ne0 : volume E ≠ 0) (hE_fin : volume E ≠ ⊤)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (hr_meas : Measurable r) (hr_pos : ∀ y ∈ E, 0 < r y) :
    let q_fn (W' τ' : ℝ) : ℕ := Nat.ceil (Real.log (1 / τ') / Real.log W') + 1
    let q : ℕ := q_fn W τ
    let τ_n : ℝ := 1 / (n₂ : ℝ)
    (r_y < τ * r_z ∧
      ∀ x y z : EuclideanSpace ℝ (Fin n),
        y ∈ Metric.ball x r_y → z ∈ Metric.ball x r_z →
        y ∈ Metric.ball z ((1 + τ) * r_z)) ∧
    ((∀ (F : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet F → volume F ≠ 0 → volume F ≠ ⊤ →
        ∀ (r₀ : ℝ), 0 < r₀ →
        ∀ (rad : EuclideanSpace ℝ (Fin n) → ℝ), Measurable rad →
          (∀ y ∈ F, r₀ ≤ rad y ∧ rad y < W * r₀) →
        ∀ (δ : ℝ), 0 < δ →
          ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure μ ∧ μ Fᶜ = 0 ∧
            ∀ x : EuclideanSpace ℝ (Fin n),
              volume F * (∫⁻ y in F,
                (volume (Metric.ball y (rad y)))⁻¹ * (Metric.ball y (rad y)).indicator 1 x ∂μ) ≤
                  ENNReal.ofReal (C_W + δ)) →
      ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          volume E * (∫⁻ y in E,
            (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂μ) ≤
              ENNReal.ofReal ((q : ℝ) * (Real.sqrt C_W + (1 + τ) ^ ((n : ℝ) / 2)) ^ 2 + ε)) ∧
    (q_fn (n₂ : ℝ) τ_n = 2 ∧
     q_fn (Real.sqrt (n₂ : ℝ)) τ_n = 3 ∧
     q_fn 2 τ_n = Nat.ceil (Real.log (n₂ : ℝ) / Real.log 2) + 1 ∧
     ((q_fn (n₂ : ℝ) τ_n : ℝ) * (Real.sqrt C_n1 + (1 + τ_n) ^ ((n₂ : ℝ) / 2)) ^ 2 <
        2 * (Real.sqrt C_n1 + Real.sqrt (rexp 1)) ^ 2) ∧
     ((q_fn (Real.sqrt (n₂ : ℝ)) τ_n : ℝ) *
        (Real.sqrt C_nsqrt + (1 + τ_n) ^ ((n₂ : ℝ) / 2)) ^ 2 <
        3 * (Real.sqrt C_nsqrt + Real.sqrt (rexp 1)) ^ 2) ∧
     ((q_fn 2 τ_n : ℝ) * (Real.sqrt C_n2 + (1 + τ_n) ^ ((n₂ : ℝ) / 2)) ^ 2 <
        ((Nat.ceil (Real.log (n₂ : ℝ) / Real.log 2) + 1 : ℕ) : ℝ) *
          (Real.sqrt C_n2 + Real.sqrt (rexp 1)) ^ 2)) :=
  ⟨EuclideanMaximal.blossom_residue_scale_and_ball_inclusion hW hτ0 hτ1 hkm hmod hry_hi hrz_lo,
   fun hWin => EuclideanMaximal.deterministic_multiwindow_blossom_minimax_transfer hn hW hτ0 hτ1 hCW
    hWin E hE_meas hE_ne0 hE_fin r hr_meas hr_pos hε,
   EuclideanMaximal.blossom_window_specializations_at_inv_dim hn₂ h1 h2 h3⟩

/-! ## Part IV — Laguerre Arrangement Geometry, `< 4 max(1, S / r_min)` Surface Area, Non-Grazing, & Windowed Trees -/

/-- **Theorem 4.1 — Aurenhammer Flag-Complex Nerve, `[0, 2]` Ray Contraction, & Outer-Cap Star-Cones:**
1. Incomparable subsets `S₁, S₂ ⊆ P` have strictly disjoint Laguerre moment-ball power cells in `ℝⁿ`;
2. Every convex combination of active ball centers contracts `x` inside `⋃_{i ∈ σ} B(c_i, r_i)` for
   all `θ ∈ [0, 2]`;
3. For every finite family of open Euclidean balls in `ℝⁿ` (regardless of radius asymmetry), the
   radial sector star-cones `K_i` over exposed outer spherical caps are pairwise disjoint. -/
theorem laguerre_flag_nerve_ray_inclusion_and_star_cones
    {n : ℕ} (hn : 0 < n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (c_lam : ℝ) (hc : 0 < c_lam)
    (S₁ S₂ : Finset (EuclideanSpace ℝ (Fin n)))
    (hS₁P : S₁ ⊆ P) (hS₂P : S₂ ⊆ P) (hinc : ¬(S₁ ⊆ S₂) ∧ ¬(S₂ ⊆ S₁))
    {ι : Type*} [DecidableEq ι]
    (σ I : Finset ι) (c_ray c : ι → EuclideanSpace ℝ (Fin n))
    (r_ray α r : ι → ℝ)
    (hα_nonneg : ∀ i ∈ σ, 0 ≤ α i) (hα_sum : ∑ i ∈ σ, α i = 1)
    {x_ray : EuclideanSpace ℝ (Fin n)} (hx_ray : ∀ i ∈ σ, x_ray ∈ Metric.ball (c_ray i) (r_ray i))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 2)
    (hr : ∀ i ∈ I, 0 < r i) :
    let m (T : Finset (EuclideanSpace ℝ (Fin n))) : ℝ := ∑ p ∈ T, w p
    let c_T (T : Finset (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
      (1 / m T) • ∑ p ∈ T, w p • p
    let σSq (T : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
      (1 / m T) * ∑ p ∈ T, w p * ‖p - c_T T‖ ^ 2
    let laguerrePower (T : Finset (EuclideanSpace ℝ (Fin n)))
        (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
      ‖x - c_T T‖ ^ 2 - (c_lam * m T ^ (2 / (n : ℝ)) - σSq T)
    let C (S : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | ∀ T : Finset (EuclideanSpace ℝ (Fin n)), T.Nonempty → T ⊆ P →
        laguerrePower S x ≤ laguerrePower T x}
    let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i ∈ I, Metric.ball (c i) (r i)
    let F (i : ι) : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.sphere (c i) (r i) \ ⋃ j ∈ I.erase i, Metric.closedBall (c j) (r j)
    let K (i : ι) : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | ∃ x ∈ F i, ∃ s ∈ Ioo (0 : ℝ) 1, y = (1 - s) • c i + s • x}
    (C S₁ ∩ C S₂ = ∅) ∧
    ((1 - θ) • x_ray + θ • (∑ i ∈ σ, α i • c_ray i) ∈ ⋃ i ∈ σ, Metric.ball (c_ray i) (r_ray i)) ∧
    ((∀ i ∈ I, K i ⊆ Metric.ball (c i) (r i)) ∧
      (⋃ i ∈ I, K i) ⊆ U ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j) ∧ K i ∩ K j = ∅)) :=
  ⟨EuclideanMaximal.incomparable_laguerre_power_cells_empty_inter hn P w hw c_lam hc S₁ S₂ hS₁P
    hS₂P hinc,
   EuclideanMaximal.subdiff_rayContraction_mem_biUnion_ball σ c_ray r_ray α hα_nonneg hα_sum hx_ray hθ,
   EuclideanMaximal.finset_outer_cap_star_cones_disjoint_and_subset I c r hr⟩

/-- **Theorem 4.2 — Sharp Dimension-Free Ball-Union Exposed Surface-Area Dichotomy (`< 4 max(1, S / r_min)`):**
For every `n ≥ 1` and every finite family of open Euclidean balls in `ℝⁿ` (`r_α ≥ r_min > 0` on
`J ⊆ I`), the exposed boundary surface area inside `B(p, S)` is strictly below
`4 max(1, S / r_min) · (n ω_n S^{n-1})`, sharpening to `< 2 (S / r_min) · (n ω_n S^{n-1})` when
`r_min ≤ ((log 2) / n) S`. -/
theorem ball_union_surface_area_dichotomy {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [DecidableEq ι] {I J : Finset ι} (hJI : J ⊆ I)
    (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) {S r_min : ℝ} (hS : 0 < S) (hr_min : 0 < r_min)
    (hr : ∀ α ∈ J, r_min ≤ r α) :
    let omega_val := √π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
    let σ_sph (pt : EuclideanSpace ℝ (Fin n)) (rad : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
      ENNReal.ofReal (rad ^ (n - 1)) • Measure.map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          pt + rad • (u : EuclideanSpace ℝ (Fin n)))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let F := fun α => Metric.sphere (c α) (r α) \ ⋃ β ∈ I.erase α, Metric.closedBall (c β) (r β)
    ∑ α ∈ J, (σ_sph (c α) (r α)).real (F α ∩ Metric.ball p S) <
        4 * max 1 (S / r_min) * ((n : ℝ) * omega_val * S ^ (n - 1)) ∧
      (r_min ≤ (Real.log 2 / (n : ℝ)) * S →
        ∑ α ∈ J, (σ_sph (c α) (r α)).real (F α ∩ Metric.ball p S) <
          2 * (S / r_min) * ((n : ℝ) * omega_val * S ^ (n - 1))) := by
  have h := EuclideanMaximal.ball_union_surface_area_le_four_max hn hJI c r p hS hr_min hr
  exact ⟨h.2.1, h.2.2.2⟩

open Classical in
/-- **Theorem 4.3 — Sign-Immune Reverse-Markov Non-Grazing & Planar 3-Atom Pre-Division Counterexample:**
1. At every exposed moment-ball boundary point `x` (`r_i = ‖c_i - x‖ > 0`, `ρ_i = r_i / s_i ∈ (0, 1)`),
   `𝔼[⟪p - x, n_in⟫] = r_i` and `ν_i(A_{ρ_i / 2}(x)) / m_i ≥ ρ_i / (2 - ρ_i) > ρ_i / 2`;
2. Explicit strictly exposed 3-atom configuration in `ℝ²` where the pre-divided unit-chord expectation
   satisfies `𝔼[⟪p, n_in⟫ / ‖p‖] < 0` strictly while the un-divided reverse-Markov bound holds intact. -/
theorem moment_barycenter_undivided_nongrazing_and_predivision_counterexample {n : ℕ}
    (ν_i : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν_i]
    (hint : Integrable (fun p => p) ν_i)
    (x : EuclideanSpace ℝ (Fin n))
    {m_i s_i ρ_i : ℝ} (hm_i : m_i = (ν_i univ).toReal) (hm_pos : 0 < m_i)
    {c_i : EuclideanSpace ℝ (Fin n)} (hc_i : c_i = (1 / m_i) • ∫ p, p ∂ν_i)
    {r_i : ℝ} (hr_i : r_i = ‖c_i - x‖) (hr_pos : 0 < r_i) (hrs : r_i < s_i)
    {n_in : EuclideanSpace ℝ (Fin n)} (hn_in : n_in = (1 / r_i) • (c_i - x))
    (hρ_i : ρ_i = r_i / s_i)
    (hsupp : ∀ᵐ p ∂ν_i, 0 < ‖p - x‖ ∧ ‖p - x‖ < s_i) :
    let p_atom : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun a =>
      if a = 0 then !₂[(-3 / 5 : ℝ), Real.sqrt (8 / 25)]
      else if a = 1 then !₂[(-3 / 5 : ℝ), -Real.sqrt (8 / 25)]
      else !₂[Real.sqrt (41 / 25), (0 : ℝ)]
    let c_S : EuclideanSpace ℝ (Fin 2) := (1 / (1 : ℝ)) • ∑ a : Fin 3, (1 / 3 : ℝ) • p_atom a
    let r_S : ℝ := ‖c_S - 0‖
    let n_S : EuclideanSpace ℝ (Fin 2) := (1 / r_S) • (c_S - 0)
    let s_S : ℝ := Real.sqrt 2
    let ρ_S : ℝ := r_S / s_S
    (((1 / m_i) * ∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i = r_i) ∧
      ρ_i / (2 - ρ_i) ≤
        (ν_i {p | ρ_i / 2 ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ}).toReal / m_i ∧
      (1 / 2 : ℝ) * ρ_i < ρ_i / (2 - ρ_i)) ∧
    ((∀ a : Fin 3, 0 < ‖p_atom a - 0‖ ∧ ‖p_atom a - 0‖ < s_S) ∧
      ((1 / 3 : ℝ) * (∑ a : Fin 3, ‖p_atom a - 0‖ ^ 2) - 1 = 0) ∧
      (∀ T : Finset (Fin 3), T.Nonempty → T ⊂ Finset.univ →
        (1 / 75 : ℝ) ≤ (1 / (T.card : ℝ)) * (∑ a ∈ T, ‖p_atom a - 0‖ ^ 2) - (T.card : ℝ) / 3) ∧
      (∑ a : Fin 3, (1 / 3 : ℝ) * (⟪p_atom a - 0, n_S⟫_ℝ / ‖p_atom a - 0‖) < 0) ∧
      (ρ_S / (2 - ρ_S) ≤ 1 / 3)) := by
  intro p_atom c_S r_S n_S s_S ρ_S
  have hs_pos : 0 < s_i := hr_pos.trans hrs
  have hρ_pos : 0 < ρ_i := by rw [hρ_i]; exact div_pos hr_pos hs_pos
  have hρ_lt1 : ρ_i < 1 := by rw [hρ_i, div_lt_one hs_pos]; exact hrs
  have h1 := EuclideanMaximal.moment_barycenter_nongrazing_measure ν_i hint x hm_i hm_pos hc_i
    hr_i hr_pos hrs hn_in hρ_i (η := ρ_i / 2) (by linarith) (by linarith) hsupp
  have hn_norm : ‖n_in‖ ≤ 1 :=
    (EuclideanMaximal.norm_inwardNormal_eq_one c_i x hr_i hr_pos hn_in).le
  have hsupp_le : ∀ᵐ p ∂ν_i, 0 < ‖p - x‖ ∧ ‖p - x‖ ≤ s_i :=
    hsupp.mono fun _ hp => ⟨hp.1, hp.2.le⟩
  have h2 := EuclideanMaximal.undivided_reverse_markov_nongrazing_measure_half ν_i x n_in hn_norm
    hm_i hm_pos hr_pos hrs hρ_i h1.1 hsupp_le
  have hp_eq : p_atom = EuclideanMaximal.planarThreeAtom := by
    ext a k; fin_cases a <;> rfl
  have h3 := EuclideanMaximal.planar_three_atom_predivision_counterexample
  dsimp only at h3
  simp only [hp_eq, c_S, r_S, n_S, s_S, ρ_S]
  exact ⟨⟨h1.1, h2.1, h2.2⟩, ⟨h3.1, h3.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1.2, h3.2.2.2.2.2.2.2⟩⟩

/-- **Theorem 4.4 — Conditional Dyadic Layer-Cake Non-Grazing Shell Sharpening (`δ_*^{-2} log(2W)`):**
Under explicit ray-transversality hypothesis `hray_pred`, dyadic level-set integration cancels
`2^{-k} · (4 / 2^{-k}) = 4` and bounds `Ψ_δ < (64 e / log(3/2)) (1 + 2/n)^{3/2} δ_*^{-2} log(2W)`. -/
theorem dyadic_layercake_nongrazing_shell_sharpening {α ι : Type*} [DecidableEq ι] {n : ℕ}
    (hn : 1 ≤ n)
    (σ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ P, 0 ≤ w a)
    {M : ℝ} (hM : M = ∑ a ∈ P, w a) (hM_pos : 0 < M)
    (I_full : Finset ι) (S : ι → Finset α)
    (m R z r s : ι → ℝ) (c : ι → EuclideanSpace ℝ (Fin n))
    (hS_sub : ∀ i ∈ I_full, S i ⊆ P)
    (hm_def : ∀ i ∈ I_full, m i = ∑ a ∈ S i, w a)
    (hm_pos : ∀ i ∈ I_full, 0 < m i)
    (hc_def : ∀ i ∈ I_full, c i = (1 / m i) • ∑ a ∈ S i, w a • p a)
    (hR_pos : ∀ i ∈ I_full, 0 < R i)
    (hz_mem : ∀ i ∈ I_full, z i ∈ Ico (0 : ℝ) 1)
    (hr_def : ∀ i ∈ I_full, r i = R i * Real.sqrt (1 - z i))
    (hs_def : ∀ i ∈ I_full, s i = Real.sqrt (1 + 2 / (n : ℝ)) * R i)
    (hball_cut : ∀ i ∈ I_full, ∀ x ∈
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j)),
      ∀ a ∈ S i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ < s i)
    (hσ_fin : ∀ i ∈ I_full, σ (Metric.sphere (c i) (r i)) ≠ ⊤)
    {R_min W δ_star : ℝ} (hR_min : 0 < R_min) (hW : 1 ≤ W)
    (hδ : δ_star ∈ Ioc (0 : ℝ) 1)
    {J_δ : Finset ι}
    (hJ_δ : J_δ = I_full.filter
      (fun i => R i ∈ Icc R_min (W * R_min) ∧ δ_star ≤ 1 - z i))
    (hray_pred : ∀ (q : EuclideanSpace ℝ (Fin n)) (s_min W' c_ratio η : ℝ),
      0 < s_min → 1 ≤ W' → c_ratio ∈ Set.Ioc (0 : ℝ) 1 → η ∈ Set.Ioc (0 : ℝ) 1 →
      (∀ i ∈ J_δ, s i ∈ Set.Icc s_min (W' * s_min)) →
      (∀ i ∈ J_δ, c_ratio * s i ≤ r i) →
      ∑ i ∈ J_δ,
        (σ {x ∈ (Metric.sphere (c i) (r i) \ (⋃ j ∈ J_δ.erase i, Metric.closedBall (c j) (r j))) ∩
              (Metric.ball q (s i) \ {q}) |
            η ≤ |⟪(1 / ‖x - q‖) • (x - q), (1 / r i) • (c i - x)⟫_ℝ|}).toReal /
          ((n : ℝ) * (√π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) * s i ^ (n - 1)) ≤
        (4 / η) * (1 + Real.log (2 * W') / Real.log (1 + η * c_ratio))) :
    let omega_val := √π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
    let F_i := fun i =>
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j))
    let Psi_δ := (1 / M) * ∑ i ∈ J_δ,
      m i * (σ (F_i i)).toReal /
        ((n : ℝ) * omega_val * R i ^ (n - 1) * Real.sqrt (1 - z i))
    Psi_δ <
      (64 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
        (1 + 2 / (n : ℝ)) ^ (3 / 2 : ℝ) * δ_star ^ (-2 : ℝ) * Real.log (2 * W) :=
  EuclideanMaximal.dyadic_nongrazing_psi_bound_eq_1_3 hn σ P w p hw_nonneg hM hM_pos I_full S m R z
    r s c hS_sub hm_def hm_pos hc_def hR_pos hz_mem hr_def hs_def hball_cut hσ_fin hR_min hW hδ
    hJ_δ hray_pred

/-- **Theorem 4.5 — Moment-Radius Concavity, Exposed Ball-Cut Equality, & Fixed-`k` Thin-Shell Vanishing:**
For `n ≥ 2` and `k ≥ 1`, moment radii satisfy `(k - 1)(R_k² - R_{k-1}²) ≤ (2/n) R_{k-1}² < (2/n) R_k²`
(`k ≥ 2`), exposed boundary witnesses satisfy `S_0 ⊆ P ∩ B(y_0, s_k)` (with equality when
`#(P ∩ B(y_0, s_k)) ≤ k`), `3^n k`-localized `k`-cells satisfy `#I_k · k ≤ N · C(3^n k - 1, k - 1)`,
and the thin-shell flux `{1 - z_i ≤ δ}` is bounded by `C(3^n k - 1, k - 1) δ^{(n - 2)/2} → 0` (`n ≥ 3`). -/
theorem concavity_ball_cut_and_fixed_k_thin_shell_vanishing
    {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {n k N : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hN : 0 < N)
    (P S_0 : Finset α) (p : α → EuclideanSpace ℝ (Fin n))
    (y_0 : EuclideanSpace ℝ (Fin n))
    {R₁ δ : ℝ} (hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hS0_sub : S_0 ⊆ P) (hS0_card : S_0.card = k)
    (hbdry_eq : (∑ b ∈ S_0, ‖y_0 - p b‖ ^ 2) = (k : ℝ) * (R₁ * (k : ℝ) ^ (1 / (n : ℝ))) ^ 2)
    (hsub_opt : 2 ≤ k → ∀ a ∈ S_0,
      ((k - 1 : ℕ) : ℝ) * (R₁ * ((k - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ 2 ≤
        ∑ b ∈ S_0.erase a, ‖y_0 - p b‖ ^ 2)
    (I_k : Finset ι) (S : ι → Finset α) (A : α → Finset α)
    (hP_card : P.card = N)
    (hinj : ∀ i ∈ I_k, ∀ j ∈ I_k, S i = S j → i = j)
    (hS_sub : ∀ i ∈ I_k, S i ⊆ P)
    (hS_card : ∀ i ∈ I_k, (S i).card = k)
    (hS_loc : ∀ i ∈ I_k, ∀ a₀ ∈ S i, S i ⊆ A a₀)
    (hA_card : ∀ i ∈ I_k, ∀ a₀ ∈ S i, (A a₀).card ≤ 3 ^ n * k)
    (z r area_Fi : ι → ℝ)
    (hz_mem : ∀ i ∈ I_k, z i ∈ Ico (0 : ℝ) 1)
    (hr_def : ∀ i ∈ I_k, r i = (R₁ * (k : ℝ) ^ (1 / (n : ℝ))) * Real.sqrt (1 - z i))
    (harea_nonneg : ∀ i ∈ I_k, 0 ≤ area_Fi i)
    (harea_le : ∀ i ∈ I_k,
      area_Fi i ≤ (n : ℝ) * (√π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) * r i ^ (n - 1)) :
    let omega_val := √π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
    let R_k : ℝ := R₁ * (k : ℝ) ^ (1 / (n : ℝ))
    let R_km1 : ℝ := R₁ * ((k - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))
    let s_k : ℝ := Real.sqrt (1 + 2 / (n : ℝ)) * R_k
    (2 ≤ k →
      ((k - 1 : ℕ) : ℝ) * (R_k ^ 2 - R_km1 ^ 2) ≤ (2 / (n : ℝ)) * R_km1 ^ 2 ∧
        (2 / (n : ℝ)) * R_km1 ^ 2 < (2 / (n : ℝ)) * R_k ^ 2) ∧
    (S_0 ⊆ P.filter (fun b => ‖p b - y_0‖ < s_k) ∧
      ((P.filter (fun b => ‖p b - y_0‖ < s_k)).card ≤ k →
        S_0 = P.filter (fun b => ‖p b - y_0‖ < s_k))) ∧
    I_k.card * k ≤ N * Nat.choose (3 ^ n * k - 1) (k - 1) ∧
    (∑ i ∈ I_k.filter (fun i => 1 - z i ≤ δ),
        (k : ℝ) * area_Fi i /
          ((N : ℝ) * (n : ℝ) * omega_val * R_k ^ (n - 1) * Real.sqrt (1 - z i)) ≤
      (Nat.choose (3 ^ n * k - 1) (k - 1) : ℝ) * δ ^ (((n : ℝ) - 2) / 2)) ∧
    (3 ≤ n →
      Tendsto
        (fun d : ℝ => (Nat.choose (3 ^ n * k - 1) (k - 1) : ℝ) * d ^ (((n : ℝ) - 2) / 2))
        (nhds 0) (nhds 0)) := by
  intro omega_val R_k R_km1 s_k
  have hconc : 2 ≤ k →
      ((k - 1 : ℕ) : ℝ) * (R_k ^ 2 - R_km1 ^ 2) ≤ (2 / (n : ℝ)) * R_km1 ^ 2 ∧
        (2 / (n : ℝ)) * R_km1 ^ 2 < (2 / (n : ℝ)) * R_k ^ 2 :=
    fun hk2 => EuclideanMaximal.concavity_moment_radius_sq_diff hn hk2 hR₁
  have hball := EuclideanMaximal.laguerre_exposed_cell_ball_cut_inclusion_and_eq hn hk P S_0 p y_0
    hR₁ hS0_sub hS0_card hbdry_eq hsub_opt
  have hcnt : I_k.card * k ≤ N * Nat.choose (3 ^ n * k - 1) (k - 1) := by
    rw [← hP_card]
    exact EuclideanMaximal.exposed_k_cell_local_binomial_count hk P I_k S A hinj hS_sub hS_card
      hS_loc hA_card
  have hRk_pos : 0 < R_k :=
    mul_pos hR₁ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < k)) _)
  have hflux := EuclideanMaximal.fixed_k_thin_shell_flux_bound_and_tendsto hn hk hN I_k z r area_Fi
    hRk_pos hδ hz_mem hr_def harea_nonneg harea_le hcnt
  exact ⟨hconc, ⟨hball.2.1, hball.2.2⟩, hcnt, hflux.2.1, hflux.2.2⟩

open Classical in
/-- **Theorem 4.6 — Unconditional `1785600` Octave-Separated Windowed Trees & Conditional Moving-Ball Reduction:**
1. *Unconditional octave-separated laminar windowed tree bound:* with zero external hypotheses,
   across all `n ≥ 1`, finite Borel measures `μ` on `ℝⁿ`, and `W ∈ [1, max(n, exp(exp(n/128)/n))]`,
   every octave-separated laminar family `𝒯` of submeasures `ν ≤ μ` satisfies
   `vol(⋃_{ν ∈ 𝒯_win} MB(ν)) ≤ 1785600 · vol(B(0, 1)) · μ(ℝⁿ)`;
2. *Conditional full-tree reduction:* the explicit moving-ball segment-flux hypothesis
   `MovingBallChainFluxHypothesis` implies the full unseparated windowed tree bound with explicit
   dimension-free constant `57536000` (and hence `∃ C_win > 0`). -/
theorem unconditional_octave_separated_and_conditional_windowed_trees :
    let momentBall (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n)) :=
      let m : ℝ := (ν univ).toReal
      let c : EuclideanSpace ℝ (Fin n) := m⁻¹ • ∫ y, y ∂ν
      let V : ℝ := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
      Metric.ball c (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V)))
    let interp {n : ℕ} (ν₀ ν₁ : Measure (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
        Measure (EuclideanSpace ℝ (Fin n)) :=
      let m₀ := (ν₀ univ).toReal
      let m₁ := (ν₁ univ).toReal
      let θ := (s - m₀) / (m₁ - m₀)
      ENNReal.ofReal (1 - θ) • ν₀ + ENNReal.ofReal θ • ν₁
    let F_env (n : ℕ) (z : ℝ) : ℝ :=
      (1 - z) ^ (((n : ℝ) - 2) / 2) * (3 / 2 + ((n : ℝ) - 1) / 2 * z)
    let capEnv (n : ℕ) (z t : ℝ) : ℝ :=
      (1 - z) ^ (((n : ℝ) - 2) / 2) *
        (2 * (1 + (n : ℝ) / 2 * z) * Real.exp (-((n : ℝ) / 4) * t ^ 2) +
          Real.sqrt (3 / 2 : ℝ) * Real.exp (-((n : ℝ) / 8) * t ^ 2))
    let MovingBallChainFluxHypothesis : Prop :=
      (∀ (n : ℕ), 2 ≤ n →
        ∀ (ν₀ ν₁ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁],
          ν₀ ≠ 0 → ν₁ ≠ 0 → ν₀ ≤ ν₁ →
          Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₀ →
          Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₁ →
          (ν₀ univ).toReal < (ν₁ univ).toReal →
        ∀ (B : ℝ), 0 ≤ B →
          (∀ s ∈ Set.Icc (ν₀ univ).toReal (ν₁ univ).toReal,
            let ν_s := interp ν₀ ν₁ s
            let c_s := s⁻¹ • ∫ y, y ∂ν_s
            let V_s := s⁻¹ * ∫ y, ‖y - c_s‖ ^ 2 ∂ν_s
            V_s < s ^ (2 / (n : ℝ)) → F_env n (V_s / s ^ (2 / (n : ℝ))) ≤ B) →
          volume (momentBall n ν₁ \ momentBall n ν₀) ≤
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
              ENNReal.ofReal (B * ((ν₁ univ).toReal - (ν₀ univ).toReal))) ∧
      (∀ (n : ℕ), 6 ≤ n →
        ∀ (ν₀ ν₁ ν_a : Measure (EuclideanSpace ℝ (Fin n)))
          [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν_a],
          ν₀ ≠ 0 → ν₁ ≠ 0 → ν_a ≠ 0 → ν₀ ≤ ν₁ → ν₁ ≤ ν_a →
          Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₀ →
          Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₁ →
          Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν_a →
          1 ≤ (ν₀ univ).toReal → (ν₀ univ).toReal < (ν₁ univ).toReal →
        ∀ (B : ℝ), 0 ≤ B →
          (∀ s ∈ Set.Icc (ν₀ univ).toReal (ν₁ univ).toReal,
            let ν_s := interp ν₀ ν₁ s
            let c_s := s⁻¹ • ∫ y, y ∂ν_s
            let V_s := s⁻¹ * ∫ y, ‖y - c_s‖ ^ 2 ∂ν_s
            let m_a := (ν_a univ).toReal
            let c_a := m_a⁻¹ • ∫ y, y ∂ν_a
            let V_a := m_a⁻¹ * ∫ y, ‖y - c_a‖ ^ 2 ∂ν_a
            let r_s := Real.sqrt (s ^ (2 / (n : ℝ)) - V_s)
            let r_a := Real.sqrt (max 0 (m_a ^ (2 / (n : ℝ)) - V_a))
            let D_s := ‖c_s - c_a‖
            V_s < s ^ (2 / (n : ℝ)) →
              0 < m_a ^ (2 / (n : ℝ)) - V_a ∧
              0 < r_a ^ 2 - D_s ^ 2 - r_s ^ 2 ∧
              (0 < D_s →
                capEnv n (V_s / s ^ (2 / (n : ℝ)))
                  ((r_a ^ 2 - D_s ^ 2 - r_s ^ 2) / (2 * D_s * r_s)) ≤ B)) →
          volume (momentBall n ν₁ \ (momentBall n ν₀ ∪ momentBall n ν_a)) ≤
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
              ENNReal.ofReal (B * ((ν₁ univ).toReal - (ν₀ univ).toReal)))
    (∀ (n : ℕ), 0 < n →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ],
      ∀ (R_min W : ℝ), 0 < R_min →
        1 ≤ W → W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))) →
      ∀ (𝒯 : Set (Measure (EuclideanSpace ℝ (Fin n)))),
        (∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ν₁ ≠ ν₂ → ν₁ ≤ ν₂ → 2 * (ν₁ univ).toReal ≤ (ν₂ univ).toReal) →
        (∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ) →
        (∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) →
        volume (⋃ (ν ∈ 𝒯)
          (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
               (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
          (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
          momentBall n ν)
        ≤ ENNReal.ofReal 1785600 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μ univ) ∧
    (MovingBallChainFluxHypothesis →
      (∀ (n : ℕ), 0 < n →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ],
        ∀ (R_min W : ℝ), 0 < R_min →
          1 ≤ W → W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))) →
        ∀ (𝒯 : Set (Measure (EuclideanSpace ℝ (Fin n)))),
          (∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ) →
          (∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) →
          volume (⋃ (ν ∈ 𝒯)
            (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
                 (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
            (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
            momentBall n ν)
          ≤ ENNReal.ofReal 57536000 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
              μ univ) ∧
      (∃ C_win : ℝ, 0 < C_win ∧
        ∀ (n : ℕ), 0 < n →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ],
        ∀ (R_min W : ℝ), 0 < R_min →
          1 ≤ W → W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))) →
        ∀ (𝒯 : Set (Measure (EuclideanSpace ℝ (Fin n)))),
          (∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ) →
          (∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) →
          volume (⋃ (ν ∈ 𝒯)
            (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
                 (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
            (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
            momentBall n ν)
          ≤ ENNReal.ofReal C_win * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μ univ)) :=
  ⟨EuclideanMaximal.octaveSeparated_windowed_tree_lemma,
   fun hFlux =>
     ⟨EuclideanMaximal.movingBallChainFlux_windowed_tree_bound_57536000 hFlux,
      EuclideanMaximal.movingBallChainFlux_implies_unconditionalWindowedTreeLemma hFlux⟩⟩

/-! ## Part V — Spherical Caps, Product/Torus Bellman Cascades, & Ellipsoid Invariance vs. Amplification -/

/-- **Theorem 5.1 — Ambient Sphere Weak-`(1, 1)` Bound `< 5.35` & Spherical-Cap Polar Factorization:**
For every `n ≥ 3`, the surface measure `σ` on `S^{n-1} ⊂ ℝⁿ` obeys the dimension-free ambient
Euclidean-ball weak-type `(1, 1)` bound `≤ 5.35`, and every measurable density `f : S^{n-1} → ℝ≥0∞`
satisfies the polar factorization `a · vol{ℳ^{(n)}(f σ) > a} ≤ 5.35 · ∫_{S^{n-1}} (ℳ_{S^{n-1}} f) dσ`
in terms of the centered spherical-cap maximal operator on `S^{n-1}` (`Stein–Strömberg 1983`). -/
theorem ambient_sphere_lt_535_and_spherical_polar_factorization
    {n : ℕ} (hn : 3 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ENNReal) (hf : Measurable f)
    {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let M_amb (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
      ⨆ r : ℝ, ⨆ _ : 0 < r, (volume (Metric.ball x r))⁻¹ *
        ∫⁻ y in {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}, f y ∂σ
    let M_cap (θ : S) : ENNReal :=
      ⨆ h₀ : ℝ, ⨆ _ : h₀ < 1,
        (σ {η : S | h₀ < ⟪(η : EuclideanSpace ℝ (Fin n)), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ})⁻¹ *
          ∫⁻ η in {η : S | h₀ < ⟪(η : EuclideanSpace ℝ (Fin n)), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ},
            f η ∂σ
    (ENNReal.ofReal b * volume {x : EuclideanSpace ℝ (Fin n) |
        ENNReal.ofReal b < ⨆ r : ℝ, ⨆ _ : 0 < r,
          (volume (Metric.ball x r))⁻¹ *
            σ {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}}
      ≤ ENNReal.ofReal (535 / 100 : ℝ) * σ Set.univ) ∧
    (ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal a < M_amb x}
      ≤ ENNReal.ofReal (535 / 100 : ℝ) * ∫⁻ θ : S, M_cap θ ∂σ) :=
  ⟨EuclideanMaximal.sphere_surface_ambient_weak_bound n hn b hb,
   EuclideanMaximal.polar_llogl_weak_factorization_direct n hn f hf a ha⟩

/-- **Theorem 5.2 — Product & Clifford-Torus Bellman Cascade Weak-Type `(1, 1)` Bounds (`≤ 2h + 2c` & `≤ 8 + 2 e^{-39}`):**
1. General `B`-fold Bellman product cascade on arbitrary product probability spaces `∏_{b < B} Ω_b`
   giving weak-type `(1, 1)` constant `≤ 2h + 2c` independently of the number of factors `B ≥ 1`;
2. Jacobi-theta constant specialization `c_𝕋 = 1 + 2 ∑_{ℓ ≥ 0} exp(-4π²(ℓ + 1)²)` with 1D Besicovitch
   constant `h ≤ 2`, giving the dimension-free Clifford-torus cascade bound `≤ 8 + 2 e^{-39}`. -/
theorem unconditional_product_and_torus_bellman_cascades
    {B : ℕ} (hB : 0 < B)
    {Ω : Fin B → Type*} [∀ b, MeasurableSpace (Ω b)]
    (m : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (m b)]
    (W Z W_tor Z_tor : ∀ b, Ω b → ENNReal)
    (hW_meas : ∀ b, Measurable (W b)) (hZ_meas : ∀ b, Measurable (Z b))
    (hWZ : ∀ b, W b ≤ᵐ[m b] Z b) (hW_int : ∀ b, ∫⁻ u, W b u ∂(m b) ≤ 1)
    {c h h_tor α : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ h) (hh_tor0 : 0 ≤ h_tor) (hh_tor2 : h_tor ≤ 2)
    (hα : 0 < α)
    (htail : ∀ b : Fin B, ∀ θ : ℝ, 1 ≤ θ →
      ENNReal.ofReal (2 * c * θ) * m b {u | ENNReal.ofReal (2 * c * θ) < Z b u} ≤
        ENNReal.ofReal (2 * h) *
          (1 - ∫⁻ u in {u | W b u ≤ ENNReal.ofReal θ}, W b u ∂(m b)))
    (hW_tor_meas : ∀ b, Measurable (W_tor b)) (hZ_tor_meas : ∀ b, Measurable (Z_tor b))
    (hWZ_tor : ∀ b, W_tor b ≤ᵐ[m b] Z_tor b) (hW_tor_int : ∀ b, ∫⁻ u, W_tor b u ∂(m b) ≤ 1)
    (htail_tor : ∀ b : Fin B, ∀ θ : ℝ, 1 ≤ θ →
      let c_theta := 1 + 2 * ∑' ℓ : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2)
      ENNReal.ofReal (2 * c_theta * θ) *
          m b {u | ENNReal.ofReal (2 * c_theta * θ) < Z_tor b u} ≤
        ENNReal.ofReal (2 * h_tor) *
          (1 - ∫⁻ u in {u | W_tor b u ≤ ENNReal.ofReal θ}, W_tor b u ∂(m b))) :
    (ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α <
        ⨆ b₀ : Fin B, Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)} ≤
      ENNReal.ofReal (2 * h + 2 * c)) ∧
    (ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α <
        ⨆ b₀ : Fin B, Z_tor b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W_tor b (u b)} ≤
      ENNReal.ofReal (8 + 2 * Real.exp (-39))) :=
  ⟨EuclideanMaximal.bellman_product_cascade_bound hB m W Z hW_meas hZ_meas hWZ hW_int hc hh htail α hα,
   EuclideanMaximal.torus_bellman_cascade_1d_besicovitch hB m W_tor Z_tor hW_tor_meas hZ_tor_meas
    hWZ_tor hW_tor_int hh_tor0 hh_tor2 htail_tor α hα⟩

/-- **Theorem 5.3 — Solid-Ellipsoid `GL(ℝⁿ)` Invariance vs. Surface Jacobian Condition Number:**
For every `n ≥ 1` and every invertible linear map `A : ℝⁿ ≃L[ℝ] ℝⁿ`, the solid-ellipsoid maximal
operator has the exact same weak-type `(1, 1)` constant `C` as the Euclidean ball maximal operator,
whereas the surface-ellipsoid normal-Jacobian weight on `S^{n-1}` oscillates by the exact condition
number `‖A‖ · ‖A⁻¹‖`. -/
theorem solid_ellipsoid_invariance_vs_surface_condition_number {n : ℕ} (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (C : ℝ) :
    let M_ell (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
      ⨆ r : ℝ, ⨆ _ : 0 < r, (volume ((fun w => x + A w) '' Metric.ball 0 r))⁻¹ *
        ∫⁻ y in (fun w => x + A w) '' Metric.ball 0 r, ‖f y‖ₑ
    let M_ball (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
      ⨆ r : ℝ, ⨆ _ : 0 < r, (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ
    let w_norm (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
      ‖ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u‖
    ((∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f volume →
        ∀ lam : ℝ, 0 < lam →
          ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < M_ell f x} ≤
            ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) ↔
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f volume →
        ∀ lam : ℝ, 0 < lam →
          ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < M_ball f x} ≤
            ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ)) ∧
    (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w_norm u) /
      (⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w_norm u) =
      ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
        ‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ :=
  ⟨EuclideanMaximal.solidEllipsoidMaximal_integrable_hasWeakOneOneBound_iff n A C,
   EuclideanMaximal.oscillation_ratio_ellipsoidNormalWeight hn A⟩

/-- **Theorem 5.4 — Oblate-Ellipsoid Two-Sheet Interior Trough `< 2` vs. Amplification Over Round Spheres:**
For every `n ≥ 2`, the degenerate oblate two-sheet profile `M_slab n` dips strictly below `2` inside
`(-1, 1)`, yet its weak-`L¹` level-set supremum amplifies the round-sphere benchmark `2 κ_n β_n` by
at least `(√7 + 3) / 4 > 1.4114` for all `n ≥ 2` and strictly past `1.48` for all `n ≥ 8`. -/
theorem oblate_ellipsoid_trough_and_amplification {n : ℕ} (hn : 2 ≤ n) :
    let omega_val (d : ℕ) : ℝ := √π ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
    let kappa_val : ℝ := (1 + 2 / (n : ℝ)) ^ ((n : ℝ) / 2)
    let beta_val : ℝ :=
      (omega_val (n - 1) / omega_val n) * ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) /
        ((n : ℝ) + 2) ^ ((n : ℝ) / 2)
    let M_slab (x : ℝ) : ℝ :=
      ⨆ s ∈ Set.Ioi (0 : ℝ),
        (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) *
          s ^ (-((n : ℝ) + 2)) *
          ((max (s ^ 2 - (1 - x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2) +
            (max (s ^ 2 - (1 + x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2))
    (∃ x_star ∈ Ioo (0 : ℝ) 1, M_slab x_star < 2) ∧
      (14114 / 10000 : ℝ) < (Real.sqrt 7 + 3) / 4 ∧
      ((Real.sqrt 7 + 3) / 4) * (2 * kappa_val * beta_val) ≤
        ⨆ τ ∈ Ioi (0 : ℝ), (1 / 2) * kappa_val * beta_val * τ *
          (volume {x : ℝ | τ < M_slab x}).toReal ∧
      (8 ≤ n →
        (148 / 100 : ℝ) * (2 * kappa_val * beta_val) <
          ⨆ τ ∈ Ioi (0 : ℝ), (1 / 2) * kappa_val * beta_val * τ *
            (volume {x : ℝ | τ < M_slab x}).toReal) :=
  ⟨EuclideanMaximal.exists_interior_trough_M_slab_lt_two hn,
   EuclideanMaximal.sqrt_seven_add_three_div_four_gt,
   EuclideanMaximal.all_n_oblate_slab_amplification hn,
   fun hn8 => EuclideanMaximal.oblate_slab_amplification_gt_148_of_ge_eight hn8⟩

/-! ## Part VI — High-Dimensional Structural Obstructions -/

/-- **Theorem 6.1 — Pedestal + Strip-Cloud `Ω(√n)` Temporal Square-Function & Collar-Source Obstruction:**
1. Active-core exterior survival `(1 - c_frac) μ(C_core) ≤ μ(C_core ∩ Ωᶜ)` whenever `C_core ∩ Ω₁ = ∅`
   and `μ(Ω \ Ω₁) ≤ c_frac μ(C_core)`;
2. Log-time Cauchy–Schwarz jump inequality `(Φ(t₂) - Φ(t₁))² ≤ log(t₂ / t₁) ∫_{t₁}^{t₂} t (Φ'(t))² dt`;
3. Across the `O(n^{-3/2})` spherical-shell transition window `[t₁, t₂]` (`n ≥ max(2 k₀, k₀ + 36)`),
   `log(t₂ / t₁) ≤ 12√2 / √n`, forcing `Q_time ≥ c₀ √n` and
   `min(2 I_src^{(2)}, I_src^{(0)}) + I_quart ≥ c₀ √n κ m` (`with c₀ = γ_core Δ₀² / (12√2)`). -/
theorem pedestal_cloud_sqrt_dim_temporal_and_collar_obstruction
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (C_core Ω₁ Ω : Set Y) (hC_meas : MeasurableSet C_core) (hΩ_meas : MeasurableSet Ω)
    (hC_fin : μ C_core ≠ ⊤) (hsub : Ω₁ ⊆ Ω) (hdisj : Disjoint C_core Ω₁)
    {c_frac : ℝ} (hc0 : 0 ≤ c_frac) (hc1 : c_frac ≤ 1)
    (hexc_bd : μ (Ω \ Ω₁) ≤ ENNReal.ofReal (c_frac * (μ C_core).toReal))
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    {k₀ n : ℕ} (hk₀ : 1 ≤ k₀) (hn : max (2 * k₀) (k₀ + 36) ≤ n)
    {κ m γ_core Δ₀ vol_ext Q_time I_src2 I_src0 I_quart : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (hγ : 0 < γ_core) (hΔ : 0 < Δ₀) :
    let d : ℝ := ((n - k₀ : ℕ) : ℝ)
    let t₁ : ℝ := (1 - 3 / Real.sqrt d) / (2 * d)
    let t₂ : ℝ := (1 + 3 / Real.sqrt d) / (2 * d)
    let c₀ : ℝ := (γ_core * Δ₀ ^ 2) / (12 * Real.sqrt 2)
    ((1 - c_frac) * (μ C_core).toReal ≤ (μ (C_core ∩ Ωᶜ)).toReal) ∧
    ((Φ s₂ - Φ s₁) ^ 2 ≤ Real.log (s₂ / s₁) * ∫ t in s₁..s₂, t * (deriv Φ t) ^ 2) ∧
    ((0 < t₁ ∧ t₁ < t₂) ∧
      (Real.log (t₂ / t₁) ≤ (12 * Real.sqrt 2) / Real.sqrt (n : ℝ)) ∧
      (γ_core * (m / κ) ≤ vol_ext →
        (1 / (κ * m)) * vol_ext * ((Δ₀ * κ) ^ 2 / Real.log (t₂ / t₁)) ≤ Q_time →
        c₀ * Real.sqrt (n : ℝ) ≤ Q_time) ∧
      (γ_core * (m / κ) ≤ vol_ext →
        (1 / (κ * m)) * vol_ext * ((Δ₀ * κ) ^ 2 / Real.log (t₂ / t₁)) ≤ Q_time →
        κ * m * Q_time ≤ min (2 * I_src2) I_src0 + I_quart →
        c₀ * Real.sqrt (n : ℝ) * κ * m ≤ min (2 * I_src2) I_src0 + I_quart)) := by
  intro d t₁ t₂ c₀
  have hbase := EuclideanMaximal.pedestal_cloud_sqrt_dim_obstruction hk₀ hn hκ hm hγ hΔ
    (vol_ext := γ_core * (m / κ))
    (Q_time := (1 / (κ * m)) * (γ_core * (m / κ)) * ((Δ₀ * κ) ^ 2 / Real.log (t₂ / t₁)))
    (I_src2 := 0) (I_src0 := 0)
    (I_quart := κ * m * ((1 / (κ * m)) * (γ_core * (m / κ)) * ((Δ₀ * κ) ^ 2 / Real.log (t₂ / t₁))))
    le_rfl le_rfl (by norm_num)
  refine ⟨EuclideanMaximal.pedestal_cloud_core_exterior_mass_lb μ C_core Ω₁ Ω hC_meas hΩ_meas hC_fin
      hsub hdisj hc0 hc1 hexc_bd,
    EuclideanMaximal.log_time_cauchy_schwarz_jump_bound Φ hΦ hs₁ hs,
    ⟨hbase.1, hbase.2.1, ?_, ?_⟩⟩
  · intro hvol hQ_jump
    exact (EuclideanMaximal.pedestal_cloud_sqrt_dim_obstruction hk₀ hn hκ hm hγ hΔ
      (I_src2 := 0) (I_src0 := 0) (I_quart := κ * m * Q_time)
      hvol hQ_jump (by norm_num)).2.2.1
  · intro hvol hQ_jump hcollar_abs
    exact (EuclideanMaximal.pedestal_cloud_sqrt_dim_obstruction hk₀ hn hκ hm hγ hΔ
      hvol hQ_jump hcollar_abs).2.2.2

/-- **Theorem 6.2 — Unified `3^{n/2}` Orthogonal-Triangle Laguerre & Rota Brownian-Bridge Obstructions:**
1. *`3^d = 3^{n/2}` simultaneously strictly exposed ultra-collapsed Laguerre cells in `ℝ^{2d}`:*
   for `d ≥ 2` and any collapse parameter `δ_* ∈ (0, 1/2]`, `N = 3d` unit atoms arranged as
   orthogonal-plane equilateral triangles generate `3^d` transversal `d`-cells `S_J`, every one of
   which has zero radial atom-to-barycenter variance, exact collapse `1 - σ² / R_d² = δ_*`, and
   strict Laguerre exposure over all `2^{3d} - 2` competing nonempty subsets `T ≠ S_J`;
2. *`3^{n/2}` Rota Brownian-bridge endpoint concentration ratio:* exact cancellation of `π^n` in
   `Q_Rota(n)`, universal central-binomial lower bound `Q_Rota(n) ≥ (2 / (3(n + 1))) · 3^{n/2}`
   across all `n ≥ 1`, and exponential divergence `Q_Rota(n) → +∞`. -/
theorem unified_three_pow_half_dim_laguerre_and_rota_bridge_obstructions
    {d : ℕ} (hd : 2 ≤ d) {δ_star : ℝ} (hδ0 : 0 < δ_star) (hδ_half : δ_star ≤ 1 / 2) :
    let atom : Fin d × Fin 3 → EuclideanSpace ℝ (Fin (2 * d)) := fun p =>
      let c1 : ℝ := if p.2.1 = 0 then 1 else -1 / 2
      let c2 : ℝ := if p.2.1 = 0 then 0 else if p.2.1 = 1 then Real.sqrt 3 / 2 else -Real.sqrt 3 / 2
      c1 • EuclideanSpace.single ⟨2 * p.1.1,
            Nat.mul_lt_mul_of_pos_left p.1.isLt Nat.zero_lt_two⟩ (1 : ℝ) +
        c2 • EuclideanSpace.single ⟨2 * p.1.1 + 1,
            Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * p.1.1 + 1))
              (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt p.1.isLt))⟩ (1 : ℝ)
    let transSub : (Fin d → Fin 3) → Finset (Fin d × Fin 3) :=
      fun J => Finset.univ.image (fun i : Fin d => (i, J i))
    let bary : Finset (Fin d × Fin 3) → EuclideanSpace ℝ (Fin (2 * d)) :=
      fun T => ((T.card : ℝ)⁻¹) • ∑ p ∈ T, atom p
    let R_d_sq : ℝ := (1 - 1 / (d : ℝ)) / (1 - δ_star)
    let R_sq : ℕ → ℝ := fun m => ((m : ℝ) / (d : ℝ)) ^ (1 / (d : ℝ)) * R_d_sq
    let Q_Rota : ℕ → ℝ := fun n =>
      ((2 * Real.Gamma ((n : ℝ) + 1)) /
        (3 * (2 : ℝ) ^ n * (Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2)) * (3 : ℝ) ^ ((n : ℝ) / 2)
    (Fintype.card (Fin d → Fin 3) = 3 ^ d ∧
      Function.Injective transSub ∧
      ∀ J : Fin d → Fin 3,
        let S_J := transSub J
        let c_J := bary S_J
        let r_J := Real.sqrt (δ_star * R_d_sq)
        let x_J := (1 + Real.sqrt (d : ℝ) * r_J) • c_J
        S_J.card = d ∧
        ‖c_J‖ ^ 2 = 1 / (d : ℝ) ∧
        (∀ p ∈ S_J, ‖atom p - c_J‖ ^ 2 = 1 - 1 / (d : ℝ)) ∧
        (1 - (1 - 1 / (d : ℝ)) / R_d_sq = δ_star) ∧
        (‖x_J - c_J‖ ^ 2 = R_sq d - (1 - ‖c_J‖ ^ 2)) ∧
        (∀ T : Finset (Fin d × Fin 3), T.Nonempty → T ≠ S_J →
          R_sq T.card - (1 - ‖bary T‖ ^ 2) < ‖x_J - bary T‖ ^ 2)) ∧
    ((∀ n : ℕ, 1 ≤ n →
        ((2 * Real.Gamma ((n : ℝ) + 1) / 3) * (3 / (4 * Real.pi ^ 2)) ^ ((n : ℝ) / 2)) *
            (√π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2 = Q_Rota n) ∧
      (∀ n : ℕ, 1 ≤ n →
        (2 / (3 * ((n : ℝ) + 1))) * (3 : ℝ) ^ ((n : ℝ) / 2) ≤ Q_Rota n) ∧
      Tendsto Q_Rota atTop atTop) := by
  intro atom transSub bary R_d_sq R_sq Q_Rota
  have hatom : atom = EuclideanMaximal.orthoTriangleAtom d := by
    ext ⟨i, j⟩ k
    fin_cases j <;> rfl
  have hbary : bary = @EuclideanMaximal.subsetAtomBarycenter d := by
    ext T k
    simp only [bary, hatom, EuclideanMaximal.subsetAtomBarycenter]
  have h1 := EuclideanMaximal.orthogonal_triangle_three_pow_half_dim_obstruction hd hδ0 hδ_half
  dsimp only at h1
  simp only [hatom, hbary]
  exact ⟨h1, EuclideanMaximal.rota_brownian_bridge_three_pow_half_dim_obstruction⟩

/-- **Theorem 6.3 — `(3√3 / 4)^n` Spherical-Sagitta Symmetric Crowding Blowup:**
1. Parallelogram unit-ball intersection bound `vol(B(y, 1) ∩ B(z, 1)) ≤ (1 - ‖y - z‖² / 4)^{n/2} vol(B(0, 1))`
   across all `n ≥ 1` and `‖y - z‖ < 2`;
2. Exact cubic maximum `(1/2)(1 - z₁)(1 + z₁)² ≤ 16 / 27 = (4 / (3√3))²` on `[-1, 1]` attained at
   `z₁ = 1 / 3`, strict inequality `3√3 / 4 > 1.299`, and exponential divergence
   `((3√3 / 4)^n) / n^{3/2} → +∞` as `n → ∞`. -/
theorem spherical_sagitta_three_sqrt_three_div_four_crowding_obstruction
    {n : ℕ} (hn : 1 ≤ n)
    (y z : EuclideanSpace ℝ (Fin n)) (hyz : ‖y - z‖ < 2) :
    let m_pt := (1 / 2 : ℝ) • (y + z)
    let ρ := Real.sqrt (1 - ‖y - z‖ ^ 2 / 4)
    (Metric.ball y 1 ∩ Metric.ball z 1 ⊆ Metric.ball m_pt ρ ∧
      volume (Metric.ball y 1 ∩ Metric.ball z 1) ≤
        ENNReal.ofReal ((1 - ‖y - z‖ ^ 2 / 4) ^ ((n : ℝ) / 2)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
    ((∀ z₁ ∈ Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) * (1 - z₁) * (1 + z₁) ^ 2 ≤ 16 / 27) ∧
      ((1 / 2 : ℝ) * (1 - (1 / 3 : ℝ)) * (1 + (1 / 3 : ℝ)) ^ 2 = 16 / 27) ∧
      ((4 / (3 * Real.sqrt 3)) ^ 2 = (16 / 27 : ℝ)) ∧
      ((1.299 : ℝ) < 3 * Real.sqrt 3 / 4) ∧
      Tendsto (fun d : ℕ => ((3 * Real.sqrt 3 / 4) ^ d) / ((d : ℝ) ^ (3 / 2 : ℝ))) atTop atTop) :=
  ⟨EuclideanMaximal.unit_ball_inter_volume_parallelogram_bound hn y z hyz,
   EuclideanMaximal.spherical_sagitta_three_sqrt_three_div_four_obstruction⟩

/-- **Theorem 6.4 — `4(n - 1)`-Atom Two-Latitude Isotropic Spherical Code & Multi-Scale Star-Cone Avoidance:**
1. For every `n ≥ 2` and `z ∈ (4n / (n + 1)², 1)`, the two-latitude spherical code places `4(n - 1)`
   distinct unit-sphere atoms with barycenter `√(1 - z) e_n` and exact isotropic covariance
   `(z / n) ⟪u, v⟫` across all `u, v ∈ ℝⁿ`;
2. Across `L` well-separated scales (`‖x_{j₁} - x_{j₂}‖ ≥ 8 max(ρ_{j₁}, ρ_{j₂})`), every exposed
   shell star-cone `K_k` stays at positive distance `> (3/8) z ρ_k` from the entire multi-scale support. -/
theorem two_latitude_isotropic_code_and_star_cone_avoidance
    {n L : ℕ} (hn : 2 ≤ n) {z c₀ : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1) (hc₀ : 0 < c₀)
    (u v : EuclideanSpace ℝ (Fin n))
    {x : Fin L → EuclideanSpace ℝ (Fin n)} {ρ : Fin L → ℝ}
    (hρ_pos : ∀ j : Fin L, 0 < ρ j)
    (hx_sep : ∀ j₁ j₂ : Fin L, j₁ ≠ j₂ → 8 * max (ρ j₁) (ρ j₂) ≤ ‖x j₁ - x j₂‖)
    (k : Fin L) (F_k : Set (EuclideanSpace ℝ (Fin n)))
    (hF_k : F_k ⊆ {pt |
      let e_last : EuclideanSpace ℝ (Fin n) :=
        EuclideanSpace.single ⟨n - 1,
          Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one⟩ (1 : ℝ)
      let codePt : Fin (n - 1) × Bool × Bool → EuclideanSpace ℝ (Fin n) := fun idx =>
        let a := if idx.2.1 then Real.sqrt (1 - z) + Real.sqrt (z / (n : ℝ))
                 else Real.sqrt (1 - z) - Real.sqrt (z / (n : ℝ))
        let s : ℝ := if idx.2.2 then 1 else -1
        EuclideanSpace.single ⟨idx.1.1, Nat.lt_of_lt_of_le idx.1.isLt (Nat.sub_le n 1)⟩
          (s * Real.sqrt (1 - a ^ 2)) +
          EuclideanSpace.single ⟨n - 1,
            Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one⟩ a
      let w_q : Fin L × (Fin (n - 1) × Bool × Bool) → ℝ :=
        fun q => c₀ * (ρ q.1) ^ n / (4 * ((n : ℝ) - 1))
      ‖pt - (x k + (Real.sqrt (1 - z) * ρ k) • e_last)‖ = Real.sqrt (1 - z) * ρ k ∧
      ∀ T : Finset (Fin L × (Fin (n - 1) × Bool × Bool)), T.Nonempty →
        let mT := ∑ q ∈ T, w_q q
        0 ≤ mT⁻¹ * (∑ q ∈ T, w_q q * ‖pt - (x q.1 + ρ q.1 • codePt q.2)‖ ^ 2) -
          (mT / c₀) ^ (2 / (n : ℝ))}) :
    let e_last : EuclideanSpace ℝ (Fin n) :=
      EuclideanSpace.single ⟨n - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one⟩ (1 : ℝ)
    let codePt : Fin (n - 1) × Bool × Bool → EuclideanSpace ℝ (Fin n) := fun idx =>
      let a := if idx.2.1 then Real.sqrt (1 - z) + Real.sqrt (z / (n : ℝ))
               else Real.sqrt (1 - z) - Real.sqrt (z / (n : ℝ))
      let s : ℝ := if idx.2.2 then 1 else -1
      EuclideanSpace.single ⟨idx.1.1, Nat.lt_of_lt_of_le idx.1.isLt (Nat.sub_le n 1)⟩
        (s * Real.sqrt (1 - a ^ 2)) +
        EuclideanSpace.single ⟨n - 1,
          Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_one⟩ a
    let multiPt : Fin L × (Fin (n - 1) × Bool × Bool) → EuclideanSpace ℝ (Fin n) :=
      fun q => x q.1 + ρ q.1 • codePt q.2
    let barycenter : EuclideanSpace ℝ (Fin n) := Real.sqrt (1 - z) • e_last
    let c_k : EuclideanSpace ℝ (Fin n) := x k + (Real.sqrt (1 - z) * ρ k) • e_last
    ((Finset.univ.image codePt).card = 4 * (n - 1) ∧
      (∀ idx, ‖codePt idx‖ = 1) ∧
      (4 * ((n : ℝ) - 1))⁻¹ • ∑ idx, codePt idx = barycenter ∧
      (4 * ((n : ℝ) - 1))⁻¹ *
        (∑ idx, ⟪codePt idx - barycenter, u⟫_ℝ * ⟪codePt idx - barycenter, v⟫_ℝ) =
        (z / (n : ℝ)) * ⟪u, v⟫_ℝ) ∧
    (0 < (3 / 8 : ℝ) * z * ρ k ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x_pt ∈ closure F_k,
        ∀ q : Fin L × (Fin (n - 1) × Bool × Bool),
          (3 / 8 : ℝ) * z * ρ k < ‖(1 - s) • c_k + s • x_pt - multiPt q‖) ∧
      ((⋃ s ∈ Icc (0 : ℝ) 1, (fun pt => (1 - s) • c_k + s • pt) '' closure F_k) ∩
        Set.range multiPt = ∅)) :=
  ⟨⟨EuclideanMaximal.card_codeSite_image hn hz_lo hz_hi,
    EuclideanMaximal.norm_codeSite_eq_one hn hz_lo hz_hi,
    EuclideanMaximal.codeSite_barycenter hn z,
    EuclideanMaximal.codeSite_isotropic_covariance hn hz_lo hz_hi u v⟩,
   EuclideanMaximal.multiscale_full_star_cone_avoidance hn hz_lo hz_hi hc₀ hρ_pos hx_sep k F_k hF_k⟩

/-- **Theorem 6.5 — Cesàro Cubic Square-Function, Thue–Morse Parabolic Cantor, & Parallel `(n - 1)`-Disk Obstructions:**
1. *Cesàro cubic lower bound:* any nonnegative `C¹` profile obeying `(1/T) ∫_0^T f ≤ κ` with
   supremum `≥ A > 4κ` satisfies `A³ / (16κ) ≤ ∫⁻_{t > 0} t (f'(t))² 1_{f(t) > 2κ} dt`;
2. *Thue–Morse product & parabolic Cantor octave bound:* exact polynomial product identity and
   1D heat-kernel octave lower bound `> 0.0545 · 2^{k + 1}`;
3. *Parallel `(n - 1)`-disk wake blowup:* as `R₀ → ∞`, the parallel-disk wake ratio converges to
   `(n - 1) + c_n / x_out > n - 1` (`n ≥ 2`). -/
theorem cesaro_cubic_thue_morse_and_parallel_disk_obstructions
    {κ A : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hA : 4 * κ < A) (hf : ContDiff ℝ 1 f)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hf_cesaro : ∀ T : ℝ, 0 < T → (1 / T) * (∫ t in (0 : ℝ)..T, f t) ≤ κ)
    (hf_sup : ∀ ε : ℝ, 0 < ε → ∃ t_star : ℝ, 0 < t_star ∧ A - ε ≤ f t_star)
    (J_prod : ℕ) (z_tm : ℝ)
    {J k n : ℕ} (hJ : 2 ≤ J) (hk_lt : k < J - 1) (hk : k < J)
    {q r : Fin J → Bool} (hqk : q ⟨k, hk⟩ = true)
    (hr : r ∈ Finset.univ.filter (fun b : Fin J → Bool =>
      decide ((∑ j : Fin J, if b j then 1 else 0) % 2 = 1) = false ∧
      (∀ j : Fin J, (j : ℕ) < k → b j = q j) ∧ b ⟨k, hk⟩ = false))
    {x_1 y_1 u x_out c_n : ℝ}
    (hy1 : y_1 ∈ Set.Ico (∑ j : Fin J, if r j then (2 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0)
      ((∑ j : Fin J, if r j then (2 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0) + (2 : ℝ) ^ (-(J : ℤ))))
    (hx1 : x_1 ∈ Set.Ico (∑ j : Fin J, if q j then (2 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0)
      ((∑ j : Fin J, if q j then (2 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0) + (2 : ℝ) ^ (-(J : ℤ))))
    (hu : |u| ≤ (1 / 24 : ℝ) * (4 : ℝ) ^ (-(J : ℤ)))
    (hn : 2 ≤ n) (hx_out : 0 < x_out) (hc_n : 0 < c_n) (s_max : ℝ) :
    let s4 (b : Fin J → Bool) : ℝ :=
      ∑ j : Fin J, if b j then (4 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0
    let τ := s4 q + (1 / 6 : ℝ) * (4 : ℝ) ^ (-(J : ℤ)) - (s4 r + u)
    let omega_nm1 : ℝ := √π ^ (n - 1) / Real.Gamma (((n - 1 : ℕ) : ℝ) / 2 + 1)
    (ENNReal.ofReal (A ^ 3 / (16 * κ)) ≤ ENNReal.ofReal (A ^ 2 * (A - 2 * κ) / (8 * κ)) ∧
      ENNReal.ofReal (A ^ 2 * (A - 2 * κ) / (8 * κ)) ≤
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0))) ∧
    (∏ j ∈ Finset.range J_prod, (1 - z_tm ^ (2 ^ j)) =
      ∑ m ∈ Finset.range (2 ^ J_prod), (-1 : ℝ) ^ (Nat.digits 2 m).sum * z_tm ^ m) ∧
    ((0 < x_1 - y_1 ∧ x_1 - y_1 ≤ 2 * (2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) ∧
      ((2 / 3 : ℝ) * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) < τ ∧
        τ < (4 / 3 : ℝ) * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) ∧
      (545 / 10000 : ℝ) * (2 : ℝ) ^ (k + 1) <
        (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x_1 - y_1) ^ 2 / (4 * τ))) ∧
    (Tendsto
      (fun R_0 : ℝ =>
        (omega_nm1 * (R_0 - s_max) ^ (n - 1) * (((n : ℝ) - 1) * 2 * x_out + 2 * c_n)) /
          (omega_nm1 * R_0 ^ (n - 1) * 2 * x_out))
      atTop (𝓝 (((n : ℝ) - 1) + c_n / x_out)) ∧
      ((n : ℝ) - 1) < ((n : ℝ) - 1) + c_n / x_out) :=
  ⟨EuclideanMaximal.lemma_2_2A_cesaro_cubic_lintegral hκ hA hf hf_nonneg hf_cesaro hf_sup,
   EuclideanMaximal.thueMorse_prod_eq_sum_digits J_prod z_tm,
   EuclideanMaximal.thueMorse_spatial_and_parabolic_sandwich hJ hk_lt hk hqk hr hy1 hx1 hu,
   EuclideanMaximal.tendsto_parallel_disk_wake_ratio hn hx_out hc_n s_max⟩

end EuclideanMaximalStatements
