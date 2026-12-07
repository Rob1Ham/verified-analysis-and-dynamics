import SzegoFixedPoleSmooth.DomainGeometry
import SzegoFixedPoleSmooth.HardyKernelPerturbation
import SzegoFixedPoleSmooth.MobiusStripBlowup
import SzegoFixedPoleSmooth.PositiveCompanions

/-!
# Headline Statements: Unbounded Fixed-Pole Szegő Kernel on a Smooth Domain in `ℂ³` and Positive Companions

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Summary of Main Theorems (Aligned with White-Paper Numbering)

1. **Theorem 1.1 — Smooth Bump Convolution, `C^∞` Two-Torus Domain Geometry in `ℂ³`, and Compact `K ⋐ G` Localization:**
   * `smooth_abs_smoothing_exists` (`Theorem 1.1(a)`): Unconditional existence of a `C^∞` convex
     even smoothing `χ : ℝ → ℝ` of `|·|` at scale `η > 0` satisfying `|t| ≤ χ(t) ≤ |t| + η`,
     `|deriv χ t| ≤ 1`, and `χ(t) = |t|` for `|t| ≥ η`.
   * `smooth_two_torus_domain_geometry` (`Theorem 1.1(b)`): Unconditional center distance
     `d² = 83/25 < 4`, positive fiber bounds `u₁, u₂ ∈ (3/2, 5)`, nonvanishing gradient `∇m ≠ 0`
     on `{m ≥ 0}`, orthogonal axial profile `m = ‖Y‖² - H(v)` with `H ≥ 17/100 > 0` on `[-d/2, d/2]`,
     and full `C^∞` smooth bounded path-connected domain regularity of `D ⊂ EuclideanSpace ℂ (Fin 3)`
     (`IsOpen D`, `IsPathConnected D`, `IsConnected D`, `Bornology.IsBounded D`, `frontier D = {M = 0}`,
     and `fderiv ℝ M p ≠ 0` everywhere on `frontier D`).
   * `planar_projection_and_perturbation_localization` (`Theorem 1.1(c)`): Unconditional exact
     planar projection `{Z 0 | Z ∈ D} = G = U₁ ∪ U₂`, compact localization of the perturbation
     locus inside `K ⋐ G`, witness disk separation (`closedBall ζ (1/200) ⊆ G \ K` on `frontier V`),
     and axial surface-area and total-variation margins (`≤ 16π√22`, `1000√22/51 < 200`, `< 1000`).

2. **Theorem 1.2 — Torus-Invariant Projection, Holomorphic Disk Evaluation, and Reproducing-Kernel Perturbation Identity:**
   * `invariant_subspace_projection_and_torus_sup` (`Theorem 1.2(a)`): Unconditional Hilbert-space
     orthogonal projection pairing `inner ℂ (f : E) (H.starProjection p) = inner ℂ (f : E) p` and
     compact `[0, 2π]²` torus-fiber maximum attainment dominating the `(2π)⁻²` `𝕋²` average.
   * `holomorphic_disk_mean_value_and_compact_eval_bound` (`Theorem 1.2(b)`): Unconditional
     holomorphic disk `L²` mean-value inequality `‖g(z₀)‖² ≤ (1 / (π ρ²)) ∫_{ball z₀ ρ} ‖g‖²` and
     Maximum-Modulus compact evaluation bound `∀ z ∈ K, ‖g(z)‖ ≤ 200 * √(∫ ‖g‖² ∂ν)`.
   * `reproducing_kernel_perturbation_identity` (`Theorem 1.2(c)`): Unconditional Hermitian
     symmetry and exact reproducing-kernel perturbation identity
     `K_ν(z, w) = K_μ(z, w) - (∫_K K_μ(z, ξ) K_ν(ξ, w) dμ_pos - ∫_K K_μ(z, ξ) K_ν(ξ, w) dμ_neg)`.

3. **Theorem 1.3 — Möbius Lens-to-Strip Cusp Map and Laplace Strip Weight Simple Pole at `-3i/4`:**
   * `mobius_cusp_and_lens_strip_ray` (`Theorem 1.3(a)`): Unconditional Möbius cusp identities
     `T(z_h) = h`, `‖deriv T z_h / T z_h‖ = (1 + h)² / h` (`h > 0`), and `T(1 + √3/2) = e^{5π i / 6}`.
   * `strip_laplace_weight_and_simple_pole` (`Theorem 1.3(b)`): Unconditional interval Laplace
     transform `M(ξ) = 2 sinh(πξ) cosh(2πξ/3) / ξ` (`ξ ≠ 0`), simple zero `M(-3i/4) = 0`,
     nonzero complex derivative `deriv M (-3i/4) = -8√2 i π / 9 ≠ 0`, and positive residue constant
     `c = -i / deriv M (-3i/4) = 9 / (8√2 π) > 0`.

4. **Theorem 1.4 — Certified Fixed-Pole Non-Cancellation at `r = 10^{-20}` and `h^{-1/4}` Szegő Blow-Up in `ℂ³`:**
   * `fixed_pole_noncancellation_at_ten_neg_twenty` (`Theorem 1.4(a)`): Unconditional corner gap
     `≥ 3/100` on `K`, `sup_{ξ ∈ K} ‖L(ξ)‖ < 10⁵`, disk margin `1 - ‖w - c_j‖ ≥ r/8 > r/10` with
     `closedBall w (r/10) ⊆ (U₁ ∩ U₂) \ K`, holomorphic kernel bound `sup_K ‖K_ν(·, w)‖ ≤ 2000 / r`,
     perturbation bound `≤ 2 · 10¹¹ / r < 10¹⁵ / r < ‖L(w)‖`, and `‖A(w)‖ ≥ 4 · 10¹⁴ / r > 0`.
   * `fixed_pole_szego_blowup_in_dim_three` (`Theorem 1.4(b)`): Under explicit pure-Mathlib
     pushforward/reproducing, conformal pullback, strip contour-shift (`K_W(x, t) = c e^{(3/4)(x - t̄)} + O(e^{7x/8})`),
     `(K, μ_±)` integrability/perturbation, and `[0, 2π]²` torus-continuity / Szegő-trace interface
     hypotheses, proves `h^{-1/4}` blow-up of `K_ν(z_h, w)` and existence of an interior sequence
     `Z_seq n ∈ D` (`W₀ ∈ D`, with `D ⊂ EuclideanSpace ℂ (Fin 3)` proven smooth, open, bounded, and
     connected) along which `‖S_D (Z_seq n) W₀‖ → +∞`.

5. **Theorem 1.5 — Positive Companion Results (Ball Cavity Removal, Circular-Domain Mode Convergence, and Bidisc Contrast):**
   * `ball_cavity_szego_uniform_bound` (`Theorem 1.5(a)`): For `2 ≤ n`, sharp ball Szegő kernel
     upper/lower bounds plus cavity reproducing identity (`‖z‖ < 1`), automatic `L²(∂K)` evaluation
     bound, and explicit uniform bound `1 / (A (1 - ‖w‖)ⁿ) + √A_K / (A (1 - R)ⁿ √(A (1 - ‖w‖²)ⁿ))`
     across `‖z‖ < 1`.
   * `circular_domain_mode_summability_and_bound` (`Theorem 1.5(b)`): Unconditional polynomial-geometric
     summability `∑_{j=0}^∞ (1 + j)ⁿ / t^j < ∞` (`t > 1`) and Weierstrass M-test continuity/boundedness
     up to `closure D` under homogeneous mode scaling, Markov–Bernstein polynomial bounds, mode
     continuity on `closure D`, and interior series convergence on `D`.
   * `bidisc_topological_boundary_fixed_pole_bound` (`Theorem 1.5(c)`): Unconditional compact reduction
     of the four-term topological-boundary bidisc Szegő integrand and uniform fixed-pole bound
     `1 / (4 π² (1 - ‖w₁‖)² (1 - ‖w₂‖)²)` across the closed bidisc `‖z₁‖ ≤ 1, ‖z₂‖ ≤ 1`.
-/

noncomputable section

open Set MeasureTheory Filter Real intervalIntegral Metric
open scoped ComplexConjugate Topology InnerProductSpace ContDiff

namespace SzegoFixedPoleStatements

/-! ## Theorem 1.1: Smooth Bump Convolution & `C^∞` Two-Torus Domain Geometry in `ℂ³` -/

/-- **Theorem 1.1(a) (Unconditional Existence of `C^∞` Convex Even Smoothing of `|·|`):**
For every `η > 0`, there exists a `C^∞` convex even function `χ : ℝ → ℝ` satisfying
`|t| ≤ χ(t) ≤ |t| + η`, `|deriv χ t| ≤ 1` everywhere on `ℝ`, and `χ(t) = |t|` for `|t| ≥ η`. -/
theorem smooth_abs_smoothing_exists {η : ℝ} (hη : 0 < η) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧
      ConvexOn ℝ Set.univ χ ∧
      (∀ t : ℝ, χ (-t) = χ t) ∧
      (∀ t : ℝ, |t| ≤ χ t ∧ χ t ≤ |t| + η) ∧
      (∀ t : ℝ, |deriv χ t| ≤ 1) ∧
      (∀ t : ℝ, η ≤ |t| → χ t = |t|) :=
  SzegoFixedPoleSmooth.smooth_abs_smoothing_exists hη

/-- **Theorem 1.1(b) (Unconditional `C^∞` Smooth Two-Torus Domain Geometry in `ℂ³`):**
For any `C^∞` convex even smoothing `χ : ℝ → ℝ` at `η = 1 / 10000` (constructed in Theorem 1.1(a)):
1. Center distance squared `d² = 83/25 < 4` (`d/2 < 1` and `d/2 + √(1 + η) < 2`);
2. On `{m ≤ 0}`, `3/2 < u₁ < 5` and `3/2 < u₂ < 5`;
3. Gradient `∇m(X) ≠ 0` everywhere on `{m(X) ≥ 0}` (in particular everywhere on `{m(X) = 0}`);
4. Axial profile `H(v) = 1 - d²/4 - v² + χ(2 d v) / 2` satisfies `m(C_mid + v e + Y) = ‖Y‖² - H(v)`,
   `17/100 ≤ H(v)` on `[-d/2, d/2]`, and star-shaped positivity `0 < H(v) → 0 < H(s v)` (`s ∈ [0, 1]`);
5. The lifted domain `D = {Z ∈ EuclideanSpace ℂ (Fin 3) : M(Z) < 0}` is open, bounded, path-connected,
   connected, and has smooth `C^∞` boundary `frontier D = {Z : M(Z) = 0}` inside the open collar
   `U = {Z : 1 < ‖Z₁‖ ∧ 1 < ‖Z₂‖}` with `fderiv ℝ M p ≠ 0` at every `p ∈ frontier D`. -/
theorem smooth_two_torus_domain_geometry {χ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_convex : ConvexOn ℝ Set.univ χ)
    (hχ_even : ∀ t : ℝ, χ (-t) = χ t)
    (hχ_bounds : ∀ t : ℝ, |t| ≤ χ t ∧ χ t ≤ |t| + 1 / 10000)
    (hχ_deriv : ∀ t : ℝ, |deriv χ t| ≤ 1)
    (hχ_out : ∀ t : ℝ, 1 / 10000 ≤ |t| → χ t = |t|) :
    let d_sq : ℝ := 83 / 25
    let d : ℝ := Real.sqrt d_sq
    let f₁ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₁ u₂ =>
      (x₁ - Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 + (u₁ - 3) ^ 2 + (u₂ - 17 / 5) ^ 2 - 1
    let f₂ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₁ u₂ =>
      (x₁ + Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 + (u₁ - 17 / 5) ^ 2 + (u₂ - 3) ^ 2 - 1
    let m : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₁ u₂ =>
      (f₁ x₁ x₂ u₁ u₂ + f₂ x₁ x₂ u₁ u₂ - χ (f₁ x₁ x₂ u₁ u₂ - f₂ x₁ x₂ u₁ u₂)) / 2
    let H : ℝ → ℝ := fun v => 1 - d_sq / 4 - v ^ 2 + χ (2 * d * v) / 2
    let M : EuclideanSpace ℂ (Fin 3) → ℝ := fun Z => m (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖
    let D : Set (EuclideanSpace ℂ (Fin 3)) := {Z | M Z < 0}
    let U : Set (EuclideanSpace ℂ (Fin 3)) := {Z | 1 < ‖Z 1‖ ∧ 1 < ‖Z 2‖}
    ((Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)) ^ 2 + (0 - 0 : ℝ) ^ 2 +
        (3 - 17 / 5 : ℝ) ^ 2 + (17 / 5 - 3 : ℝ) ^ 2 = d_sq ∧
      d_sq < 4 ∧ d / 2 < 1 ∧ d / 2 + Real.sqrt (1 + 1 / 10000) < 2) ∧
    (∀ x₁ x₂ u₁ u₂ : ℝ, m x₁ x₂ u₁ u₂ ≤ 0 →
      3 / 2 < u₁ ∧ u₁ < 5 ∧ 3 / 2 < u₂ ∧ u₂ < 5) ∧
    (∀ x₁ x₂ u₁ u₂ : ℝ, 0 ≤ m x₁ x₂ u₁ u₂ →
      let s := deriv χ (f₁ x₁ x₂ u₁ u₂ - f₂ x₁ x₂ u₁ u₂)
      let α := (1 - s) / 2
      let β := (1 + s) / 2
      0 < (2 * (α * (x₁ - Real.sqrt 3 / 2) + β * (x₁ + Real.sqrt 3 / 2))) ^ 2 +
          (2 * x₂) ^ 2 +
          (2 * (α * (u₁ - 3) + β * (u₁ - 17 / 5))) ^ 2 +
          (2 * (α * (u₂ - 17 / 5) + β * (u₂ - 3))) ^ 2) ∧
    ((∀ v y₁ y₂ y₃ y₄ : ℝ, Real.sqrt 3 * y₁ - (2 / 5) * y₃ + (2 / 5) * y₄ = 0 →
        m ((Real.sqrt 3 / d) * v + y₁) y₂
          (16 / 5 - (2 / (5 * d)) * v + y₃) (16 / 5 + (2 / (5 * d)) * v + y₄) =
        (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) - H v) ∧
      (∀ v : ℝ, |v| ≤ d / 2 → 17 / 100 ≤ H v) ∧
      (∀ v s : ℝ, 0 < H v → 0 ≤ s → s ≤ 1 → 0 < H (s * v))) ∧
    (IsOpen D ∧ IsPathConnected D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
      IsOpen U ∧ ContDiffOn ℝ ∞ M U ∧
      frontier D = {Z | M Z = 0} ∧
      (∀ p ∈ frontier D, p ∈ U ∧ M p = 0 ∧ fderiv ℝ M p ≠ 0 ∧ ∀ x ∈ U, (x ∈ D ↔ M x < 0))) := by
  dsimp only
  have hχ : SzegoFixedPoleSmooth.AdmissibleSmoothing SzegoFixedPoleSmooth.etaSmooth χ :=
    ⟨hχ_smooth, hχ_convex, hχ_even, fun t => (hχ_bounds t).1, fun t => (hχ_bounds t).2,
     hχ_deriv, hχ_out⟩
  obtain ⟨hc1, _, hc3, hc4, hc5⟩ := SzegoFixedPoleSmooth.center_distance_margins
  obtain ⟨hfr_eq, hfr_reg⟩ := SzegoFixedPoleSmooth.frontier_domainD_and_fderiv_ne_zero hχ
  refine ⟨⟨hc1, hc3, hc4, hc5⟩,
    fun x₁ x₂ u₁ u₂ hm =>
      let ⟨h1, h2, h3, h4, _⟩ := SzegoFixedPoleSmooth.fiber_positive_and_bounded_on_sublevel hχ hm
      ⟨h1, h2, h3, h4⟩,
    fun x₁ x₂ u₁ u₂ hm => SzegoFixedPoleSmooth.gradSmoothed_ne_zero_of_nonneg hχ hm,
    ⟨SzegoFixedPoleSmooth.axial_decomposition hχ_even,
     fun v hv => SzegoFixedPoleSmooth.axialProfile_pos_on_segment hχ hv,
     fun v s hv hs0 hs1 => SzegoFixedPoleSmooth.axialProfile_starShaped hχ hv hs0 hs1⟩,
    ⟨SzegoFixedPoleSmooth.isOpen_domainD hχ,
     SzegoFixedPoleSmooth.isPathConnected_domainD hχ,
     SzegoFixedPoleSmooth.isConnected_domainD hχ,
     SzegoFixedPoleSmooth.isBounded_domainD hχ,
     SzegoFixedPoleSmooth.isOpen_smoothCollarU,
     SzegoFixedPoleSmooth.contDiffOn_liftedDefFunc hχ,
     hfr_eq,
     fun p hp => let ⟨hpU, hp0, hfne⟩ := hfr_reg p hp; ⟨hpU, hp0, hfne, fun _ _ => Iff.rfl⟩⟩⟩

/-- **Theorem 1.1(c) (Unconditional Planar Projection `π_z(D) = G`, Compact `K ⋐ G` Localization, and Area Margins):**
For any admissible `C^∞` smoothing `χ` at `η = 1 / 10000`:
1. The planar projection `{Z 0 | Z ∈ D}` equals `G = U₁ ∪ U₂` (`U_j = {|z - c_j| < 1}`);
2. `K = {z : min |z - c₁| |z - c₂| ≤ 97/100 ∧ max |z - c₁| |z - c₂| ≤ 101/100}` is compact, lies
   inside `V = {z : min |z - c₁| |z - c₂| < 985/1000} ⊆ G`, and contains the entire perturbation
   locus (`{f₁ ≤ 0 ∧ f₂ ≤ 0}` and `{m ≤ 0 ∧ |f₁ - f₂| ≤ η}`), so outside `K` the zero set `{m = 0}`
   coincides with the disjoint union `{f₁ = 0} ⊔ {f₂ = 0}`;
3. Witness disk separation `97/100 < 985/1000 - 1/200` and `985/1000 + 1/200 < 1` places
   `closedBall ζ (1/200) ⊆ U_j \ K` at every `ζ ∈ frontier V`;
4. The axial 3-area integral is `≤ 16π√22`, with `16π√22 · 125 / (102π) = 1000√22 / 51 < 200` and
   `16π√22 · 125 / (102π) + 2π < 1000`. -/
theorem planar_projection_and_perturbation_localization {χ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_convex : ConvexOn ℝ Set.univ χ)
    (hχ_even : ∀ t : ℝ, χ (-t) = χ t)
    (hχ_bounds : ∀ t : ℝ, |t| ≤ χ t ∧ χ t ≤ |t| + 1 / 10000)
    (hχ_deriv : ∀ t : ℝ, |deriv χ t| ≤ 1)
    (hχ_out : ∀ t : ℝ, 1 / 10000 ≤ |t| → χ t = |t|) :
    let c₁ : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    let c₂ : ℂ := ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)
    let U₁ : Set ℂ := Metric.ball c₁ 1
    let U₂ : Set ℂ := Metric.ball c₂ 1
    let G : Set ℂ := U₁ ∪ U₂
    let K : Set ℂ := {z : ℂ | min ‖z - c₁‖ ‖z - c₂‖ ≤ 97 / 100 ∧ max ‖z - c₁‖ ‖z - c₂‖ ≤ 101 / 100}
    let V : Set ℂ := {z : ℂ | min ‖z - c₁‖ ‖z - c₂‖ < 985 / 1000}
    let f₁ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₁ u₂ =>
      (x₁ - Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 + (u₁ - 3) ^ 2 + (u₂ - 17 / 5) ^ 2 - 1
    let f₂ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₁ u₂ =>
      (x₁ + Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 + (u₁ - 17 / 5) ^ 2 + (u₂ - 3) ^ 2 - 1
    let m : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₁ u₂ =>
      (f₁ x₁ x₂ u₁ u₂ + f₂ x₁ x₂ u₁ u₂ - χ (f₁ x₁ x₂ u₁ u₂ - f₂ x₁ x₂ u₁ u₂)) / 2
    let D : Set (EuclideanSpace ℂ (Fin 3)) := {Z | m (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ < 0}
    let H : ℝ → ℝ := fun v =>
      1 - (83 / 25 : ℝ) / 4 - v ^ 2 + χ (2 * Real.sqrt (83 / 25) * v) / 2
    (fun Z : EuclideanSpace ℂ (Fin 3) => Z 0) '' D = G ∧
    IsCompact K ∧ K ⊆ V ∧ V ⊆ G ∧
    (∀ z : ℂ, ∀ u₁ u₂ : ℝ,
      ((f₁ z.re z.im u₁ u₂ ≤ 0 ∧ f₂ z.re z.im u₁ u₂ ≤ 0) → z ∈ K) ∧
      ((m z.re z.im u₁ u₂ ≤ 0 ∧ |f₁ z.re z.im u₁ u₂ - f₂ z.re z.im u₁ u₂| ≤ 1 / 10000) → z ∈ K) ∧
      (z ∉ K →
        (m z.re z.im u₁ u₂ = 0 ↔ (f₁ z.re z.im u₁ u₂ = 0 ∨ f₂ z.re z.im u₁ u₂ = 0)) ∧
        ¬(f₁ z.re z.im u₁ u₂ ≤ 0 ∧ f₂ z.re z.im u₁ u₂ ≤ 0))) ∧
    ((97 / 100 : ℝ) < 985 / 1000 - 1 / 200 ∧
      (985 / 1000 + 1 / 200 : ℝ) < 1 ∧
      ∀ ζ ∈ frontier V,
        (Metric.closedBall ζ (1 / 200) ⊆ U₁ \ K) ∨
        (Metric.closedBall ζ (1 / 200) ⊆ U₂ \ K)) ∧
    (4 * Real.pi *
        (∫ v in (-2 : ℝ)..2,
          Real.sqrt (max 0 (H v)) * Real.sqrt (max 0 (H v) + (deriv H v) ^ 2 / 4)) ≤
        16 * Real.pi * Real.sqrt 22 ∧
      16 * Real.pi * Real.sqrt 22 * 125 / (102 * Real.pi) = 1000 * Real.sqrt 22 / 51 ∧
      16 * Real.pi * Real.sqrt 22 * 125 / (102 * Real.pi) < 200 ∧
      16 * Real.pi * Real.sqrt 22 * 125 / (102 * Real.pi) + 2 * Real.pi < 1000) := by
  dsimp only
  have hχ : SzegoFixedPoleSmooth.AdmissibleSmoothing SzegoFixedPoleSmooth.etaSmooth χ :=
    ⟨hχ_smooth, hχ_convex, hχ_even, fun t => (hχ_bounds t).1, fun t => (hχ_bounds t).2,
     hχ_deriv, hχ_out⟩
  obtain ⟨hK_comp, hKV, hVG, _, _, hm1, hm2, hfr⟩ :=
    SzegoFixedPoleSmooth.isCompact_perturbationK_and_subset_V
  obtain ⟨_, harea, hcancel, h200, h1000⟩ := SzegoFixedPoleSmooth.axial_area_and_tv_margins hχ
  exact ⟨SzegoFixedPoleSmooth.planar_projection_eq_lensUnionG hχ,
    hK_comp, hKV, hVG,
    SzegoFixedPoleSmooth.perturbation_localization hχ,
    ⟨hm1, hm2, hfr⟩,
    ⟨harea, hcancel, h200, h1000⟩⟩

/-! ## Theorem 1.2: Torus Projection, Holomorphic Disk Evaluation, & Perturbation Identity -/

/-- **Theorem 1.2(a) (Unconditional Orthogonal Projection Pairing & Compact Torus-Fiber Supremum):**
1. For any closed subspace `H` of a complex inner product space `E`, orthogonal projection preserves
   all inner-product pairings with `H` and contracts norms.
2. Any continuous `F : ℝ × ℝ → ℂ` on `[0, 2π] × [0, 2π]` attains its maximum modulus at an explicit
   point `p ∈ [0, 2π] × [0, 2π]`, dominating the `(2π)⁻²`-normalized `𝕋²` average. -/
theorem invariant_subspace_projection_and_torus_sup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : Submodule ℂ E) [H.HasOrthogonalProjection] (v : E) (f : H)
    {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :
    (inner ℂ (f : E) (H.starProjection v) = inner ℂ (f : E) v ∧
      inner ℂ (H.starProjection v : E) (f : E) = inner ℂ v (f : E) ∧
      ‖(H.starProjection v : E)‖ ≤ ‖v‖) ∧
    (∃ p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      (∀ q ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi), ‖F q‖ ≤ ‖F p‖) ∧
      ‖(((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) *
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F (θ₁, θ₂)‖ ≤
        ‖F p‖ ∧
      ‖(((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) *
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F (θ₁, θ₂)‖ ≤
        sSup ((fun q => ‖F q‖) '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)))) :=
  ⟨SzegoFixedPoleSmooth.projected_pairing H v f, SzegoFixedPoleSmooth.torus_average_le_max hF⟩

/-- **Theorem 1.2(b) (Unconditional Holomorphic Disk `L²` Mean-Value Inequality & Compact `K` Bound):**
1. If `g₀ : ℂ → ℂ` is complex differentiable on `closedBall z₀ ρ` (`ρ > 0`), then
   `‖g₀ z₀‖² ≤ (1 / (π ρ²)) ∫_{ball z₀ ρ} ‖g₀ z‖² dA(z)`.
2. If `g : ℂ → ℂ` is complex differentiable on `G = U₁ ∪ U₂` and `ν` dominates Lebesgue area on
   `G \ K`, then `∀ z ∈ K, ‖g z‖ ≤ 200 * √(∫ ξ, ‖g ξ‖² ∂ν)`. -/
theorem holomorphic_disk_mean_value_and_compact_eval_bound
    {g₀ : ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg₀ : DifferentiableOn ℂ g₀ (Metric.closedBall z₀ ρ))
    {g : ℂ → ℂ} {ν : Measure ℂ}
    (hg : DifferentiableOn ℂ g
      (Metric.ball ((Real.sqrt 3 / 2 : ℝ) : ℂ) 1 ∪
       Metric.ball ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) 1))
    (hdom : ∀ B : Set ℂ,
      B ⊆ (Metric.ball ((Real.sqrt 3 / 2 : ℝ) : ℂ) 1 ∪
            Metric.ball ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) 1) \
          {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                   max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100} →
      MeasurableSet B → (∫ z in B, ‖g z‖ ^ 2) ≤ ∫ ξ, ‖g ξ‖ ^ 2 ∂ν) :
    ‖g₀ z₀‖ ^ 2 ≤ (1 / (Real.pi * ρ ^ 2)) * (∫ z in Metric.ball z₀ ρ, ‖g₀ z‖ ^ 2) ∧
    ∀ z ∈ {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                   max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100},
      ‖g z‖ ≤ 200 * Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2 ∂ν) :=
  ⟨SzegoFixedPoleSmooth.holomorphic_disk_l2_mean_value hρ hg₀,
   SzegoFixedPoleSmooth.compact_evaluation_sup_bound hg hdom⟩

/-- **Theorem 1.2(c) (Unconditional Reproducing-Kernel Perturbation Identity):**
For reproducing kernels `K_μ, K_ν` on `(α, μ)` and `(α, ν)` whose inner products differ by a signed
measure `(μ_pos, μ_neg)` on `K`:
1. Self-reproducing of `K_μ` implies Hermitian symmetry `conj (K_μ a b) = K_μ b a`;
2. `K_ν z w = K_μ z w - ((∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_pos) - (∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_neg))`. -/
theorem reproducing_kernel_perturbation_identity {α : Type*} [MeasurableSpace α]
    {μ ν μ_pos μ_neg : Measure α} {K : Set α} {K_μ K_ν : α → α → ℂ} (z w : α)
    (hself_μ : ∀ a b : α, (∫ ξ, K_μ ξ a * conj (K_μ ξ b) ∂μ) = K_μ b a)
    (hrep_μ : (∫ ξ, K_ν ξ w * conj (K_μ ξ z) ∂μ) = K_ν z w)
    (hrep_ν : (∫ ξ, K_μ ξ z * conj (K_ν ξ w) ∂ν) = K_μ w z)
    (hsplit : (∫ ξ, K_ν ξ w * conj (K_μ ξ z) ∂ν) =
      (∫ ξ, K_ν ξ w * conj (K_μ ξ z) ∂μ) +
        ((∫ ξ in K, K_ν ξ w * conj (K_μ ξ z) ∂μ_pos) -
         (∫ ξ in K, K_ν ξ w * conj (K_μ ξ z) ∂μ_neg))) :
    conj (K_μ w z) = K_μ z w ∧
    K_ν z w = K_μ z w -
      ((∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_pos) -
       (∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_neg)) := by
  have hHerm : ∀ a b : α, conj (K_μ a b) = K_μ b a :=
    fun a b => SzegoFixedPoleSmooth.reproducing_hermitian_symm hself_μ b a
  exact ⟨hHerm w z,
    SzegoFixedPoleSmooth.reproducing_kernel_perturbation z w
      (fun ξ => hHerm ξ z) hrep_μ hrep_ν (hHerm w z) hsplit⟩

/-! ## Theorem 1.3: Möbius Cusp Map & Strip Laplace Weight Simple Pole at `-3i/4` -/

/-- **Theorem 1.3(a) (Unconditional Möbius Lens-to-Strip Cusp Map & Boundary Ray):**
For `T(z) = (i/2 - z)/(z + i/2)` and `z_h = (i/2)(1 - h)/(1 + h)`:
1. For every `h > 0`, `T(z_h) = h` and `‖deriv T z_h / T z_h‖ = (1 + h)² / h`;
2. At the right boundary endpoint `1 + √3/2`, `T(1 + √3/2) = exp(5π i / 6)`. -/
theorem mobius_cusp_and_lens_strip_ray :
    let T : ℂ → ℂ := fun z => (Complex.I / 2 - z) / (z + Complex.I / 2)
    let z_h : ℝ → ℂ := fun h => (Complex.I / 2) * ((1 - (h : ℂ)) / (1 + (h : ℂ)))
    (∀ h : ℝ, 0 < h →
      T (z_h h) = (h : ℂ) ∧
      deriv T (z_h h) / T (z_h h) = Complex.I * (((1 + h) ^ 2 / h : ℝ) : ℂ) ∧
      ‖deriv T (z_h h) / T (z_h h)‖ = (1 + h) ^ 2 / h) ∧
    T ((1 + Real.sqrt 3 / 2 : ℝ) : ℂ) =
      Complex.exp (5 * (Real.pi : ℂ) * Complex.I / 6) :=
  SzegoFixedPoleSmooth.mobius_cusp_and_ray

/-- **Theorem 1.3(b) (Unconditional Laplace Strip Weight Formula & Simple Pole at `-3i/4`):**
For `M(ξ) = 2 sinh(πξ) cosh(2πξ/3) / ξ` and `ξ₀ = -3i/4`:
1. For every `ξ ∈ ℂ` with `ξ ≠ 0`,
   `∫_{-π/3-π/2..-π/3+π/2} e^{-2yξ} dy + ∫_{π/3-π/2..π/3+π/2} e^{-2yξ} dy = M(ξ)`;
2. `M(-3i/4) = 0` and `deriv M (-3i/4) = -8√2 i π / 9 ≠ 0`;
3. The contour-shift residue prefactor `c = -i / deriv M (-3i/4)` equals `9 / (8√2 π) > 0`. -/
theorem strip_laplace_weight_and_simple_pole :
    let M : ℂ → ℂ := fun ξ =>
      2 * Complex.sinh ((Real.pi : ℂ) * ξ) * Complex.cosh (2 * (Real.pi : ℂ) * ξ / 3) / ξ
    let ξ₀ : ℂ := -3 * Complex.I / 4
    let c : ℝ := 9 / (8 * Real.sqrt 2 * Real.pi)
    (∀ ξ : ℂ, ξ ≠ 0 →
      (∫ y in (-Real.pi / 3 - Real.pi / 2)..(-Real.pi / 3 + Real.pi / 2),
          Complex.exp (-2 * (y : ℂ) * ξ)) +
        (∫ y in (Real.pi / 3 - Real.pi / 2)..(Real.pi / 3 + Real.pi / 2),
          Complex.exp (-2 * (y : ℂ) * ξ)) =
      M ξ) ∧
    M ξ₀ = 0 ∧
    deriv M ξ₀ = -8 * (Real.sqrt 2 : ℂ) * Complex.I * (Real.pi : ℂ) / 9 ∧
    deriv M ξ₀ ≠ 0 ∧
    -Complex.I / deriv M ξ₀ = (c : ℂ) ∧
    0 < c :=
  SzegoFixedPoleSmooth.strip_laplace_weight_and_simple_pole

/-! ## Theorem 1.4: Certified Fixed-Pole Non-Cancellation at `r = 10^{-20}` & `h^{-1/4}` Blow-Up -/

/-- **Theorem 1.4(a) (Unconditional Fixed-Pole Non-Cancellation at `r = 10^{-20}`):**
At `r = 1 / 10^{20}` and `w = z_r = (i/2)(1 - r)/(1 + r)`:
1. Every `ξ ∈ K` has distance `≥ 3/100` (and `< 3`) to `±i/2`, and `‖L(ξ)‖ < 10⁵`;
2. `1 - ‖w - c_j‖ ≥ r / 8 > r / 10`, and `closedBall w (r / 10) ⊆ (U₁ ∩ U₂) \ K`;
3. For any holomorphic reproducing kernel `K_ν` on `G` with `(μ_pos K).toReal + (μ_neg K).toReal < 1000`,
   `∀ ξ ∈ K, ‖K_ν(ξ, w)‖ ≤ 2000 / r`, the perturbation integral has norm `≤ 2 · 10¹¹ / r < 10¹⁵ / r < ‖L(w)‖`,
   and `4 · 10¹⁴ / r ≤ ‖A(w)‖` (`A(w) ≠ 0`). -/
theorem fixed_pole_noncancellation_at_ten_neg_twenty
    {K_ν : ℂ → ℂ → ℂ} {ν μ_pos μ_neg : Measure ℂ}
    (hdiff : DifferentiableOn ℂ
      (fun ξ => K_ν ξ ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
        (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)))))
      (Metric.ball ((Real.sqrt 3 / 2 : ℝ) : ℂ) 1 ∪
       Metric.ball ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) 1))
    (hdom : ∀ B : Set ℂ,
      B ⊆ (Metric.ball ((Real.sqrt 3 / 2 : ℝ) : ℂ) 1 ∪
            Metric.ball ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) 1) \
          {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                   max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100} →
      MeasurableSet B →
      (∫ z in B,
        ‖K_ν z ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))‖ ^ 2) ≤
      ∫ ξ,
        ‖K_ν ξ ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))‖ ^ 2 ∂ν)
    (hself : (∫ ξ,
        ‖K_ν ξ ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))‖ ^ 2 ∂ν) =
      ‖K_ν ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))
        ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))‖)
    (hfin_pos : μ_pos {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                               max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100} ≠ ⊤)
    (hfin_neg : μ_neg {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                               max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100} ≠ ⊤)
    (htv : (μ_pos {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                           max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100}).toReal +
           (μ_neg {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                           max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100}).toReal < 1000) :
    let c₁ : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    let c₂ : ℂ := ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)
    let K : Set ℂ := {z : ℂ | min ‖z - c₁‖ ‖z - c₂‖ ≤ 97 / 100 ∧ max ‖z - c₁‖ ‖z - c₂‖ ≤ 101 / 100}
    let T : ℂ → ℂ := fun z => (Complex.I / 2 - z) / (z + Complex.I / 2)
    let L : ℂ → ℂ := fun ξ =>
      conj ((deriv T ξ / T ξ) * Complex.exp (-(3 / 4 : ℂ) * Complex.log (T ξ)))
    let r : ℝ := 1 / (10 : ℝ) ^ 20
    let w : ℂ := (Complex.I / 2) * ((1 - (r : ℂ)) / (1 + (r : ℂ)))
    let corr : ℂ := (∫ ξ in K, L ξ * K_ν ξ w ∂μ_pos) - (∫ ξ in K, L ξ * K_ν ξ w ∂μ_neg)
    let A_w : ℂ := L w - corr
    (∀ ξ ∈ K, 3 / 100 ≤ ‖ξ - Complex.I / 2‖ ∧ 3 / 100 ≤ ‖ξ + Complex.I / 2‖ ∧ ‖L ξ‖ < (10 : ℝ) ^ 5) ∧
    (r / 8 ≤ 1 - ‖w - c₁‖ ∧ r / 8 ≤ 1 - ‖w - c₂‖ ∧ r / 10 < r / 8 ∧
      Metric.closedBall w (r / 10) ⊆ (Metric.ball c₁ 1 ∩ Metric.ball c₂ 1) \ K) ∧
    (∀ ξ ∈ K, ‖K_ν ξ w‖ ≤ 2000 / r) ∧
    ‖L w‖ = (1 + r) ^ 2 * r ^ (-(7 / 4 : ℝ)) ∧
    ‖corr‖ ≤ 2 * (10 : ℝ) ^ 11 / r ∧
    2 * (10 : ℝ) ^ 11 / r < (10 : ℝ) ^ 15 / r ∧
    (10 : ℝ) ^ 15 / r < ‖L w‖ ∧
    4 * (10 : ℝ) ^ 14 / r ≤ ‖A_w‖ ∧
    A_w ≠ 0 := by
  dsimp only
  have hr0 : (0 : ℝ) < 1 / (10 : ℝ) ^ 20 := by positivity
  have hr1 : (1 / (10 : ℝ) ^ 20 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hm1, hm2, hm3⟩ := SzegoFixedPoleSmooth.approach_disk_margins hr0 hr1
  obtain ⟨hball_sub, hKν_fn⟩ := SzegoFixedPoleSmooth.wPole_closedBall_subset_and_kernel_bound
  obtain ⟨_, hK_bd⟩ := hKν_fn hdiff hdom hself
  obtain ⟨hcorr_le, hcmp, hLw_gt, hAw_ge, hAw_ne⟩ :=
    SzegoFixedPoleSmooth.fixed_pole_noncancellation_theorem hdiff hdom hself hfin_pos hfin_neg htv
  refine ⟨fun ξ hξ =>
      let ⟨h1, h2, _, _, h5⟩ := SzegoFixedPoleSmooth.perturbationK_corner_dist_and_L_bound ξ hξ
      ⟨h1, h2, h5⟩,
    ⟨hm1, hm2, hm3, hball_sub⟩,
    hK_bd,
    SzegoFixedPoleSmooth.poleFactorL_norm_at_wPole.2.2.2,
    hcorr_le, hcmp, hLw_gt, hAw_ge, hAw_ne⟩

/-- **Theorem 1.4(b) (`h^{-1/4}` Blow-Up and Fixed-Pole Szegő Divergence on a Smooth Domain in `ℂ³`):**
For any admissible `C^∞` smoothing `χ` at `η = 1 / 10000` (which exists unconditionally by
Theorem 1.1(a)), let `D = {Z ∈ EuclideanSpace ℂ (Fin 3) : M(Z) < 0}` and `W₀ = (w, 3, 17/5) ∈ D`
(`r = 10^{-20}`, `w = z_r`). Assuming the strip contour-shift asymptotic (`hKW_asymp`), conformal
pullback (`hKW_pull`), reproducing perturbation identity (`hpert_id`), and torus-average Szegő
trace relation (`hSzego_avg`), `‖K_ν(z_h, w)‖ ≥ c * (2 · 10¹⁴ / r) * h^{-1/4}` as `h ↓ 0⁺`, and
there exists an interior sequence `Z_seq n ∈ D` along which `‖S_D (Z_seq n) W₀‖ → +∞`, refuting
global boundedness `∃ M_bd, ∀ Z ∈ D, ‖S_D Z W₀‖ ≤ M_bd`. -/
theorem fixed_pole_szego_blowup_in_dim_three
    {χ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_convex : ConvexOn ℝ Set.univ χ)
    (hχ_even : ∀ t : ℝ, χ (-t) = χ t)
    (hχ_bounds : ∀ t : ℝ, |t| ≤ χ t ∧ χ t ≤ |t| + 1 / 10000)
    (hχ_deriv : ∀ t : ℝ, |deriv χ t| ≤ 1)
    (hχ_out : ∀ t : ℝ, 1 / 10000 ≤ |t| → χ t = |t|)
    {K_W K_μ K_ν : ℂ → ℂ → ℂ} {ν μ_pos μ_neg : Measure ℂ}
    {S_D : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) → ℂ}
    {C_rem : ℝ} (hC_rem : 0 ≤ C_rem)
    (hdiff : DifferentiableOn ℂ
      (fun ξ => K_ν ξ ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
        (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)))))
      (Metric.ball ((Real.sqrt 3 / 2 : ℝ) : ℂ) 1 ∪
       Metric.ball ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) 1))
    (hdom : ∀ B : Set ℂ,
      B ⊆ (Metric.ball ((Real.sqrt 3 / 2 : ℝ) : ℂ) 1 ∪
            Metric.ball ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) 1) \
          {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                   max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100} →
      MeasurableSet B →
      (∫ z in B,
        ‖K_ν z ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))‖ ^ 2) ≤
      ∫ ξ,
        ‖K_ν ξ ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))‖ ^ 2 ∂ν)
    (hself : (∫ ξ,
        ‖K_ν ξ ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))‖ ^ 2 ∂ν) =
      ‖K_ν ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))
        ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
          (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))‖)
    (hfin_pos : μ_pos {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                               max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100} ≠ ⊤)
    (hfin_neg : μ_neg {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                               max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100} ≠ ⊤)
    (htv : (μ_pos {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                           max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100}).toReal +
           (μ_neg {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                           max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100}).toReal < 1000)
    (hKW_pull : ∀ {h : ℝ}, 0 < h → h < 1 →
      ∀ ξ ∈ {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                     max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100} ∪
            ({(Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
              (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)))} : Set ℂ),
        let T : ℂ → ℂ := fun z => (Complex.I / 2 - z) / (z + Complex.I / 2)
        let z_h : ℂ := (Complex.I / 2) * ((1 - (h : ℂ)) / (1 + (h : ℂ)))
        K_μ z_h ξ =
          (deriv T z_h / T z_h) * conj (deriv T ξ / T ξ) *
            K_W ((Real.log h : ℝ) : ℂ) (Complex.log (T ξ)))
    (hKW_asymp : ∀ {x : ℝ}, x < 0 →
      ∀ ξ ∈ {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                     max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100} ∪
            ({(Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
              (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)))} : Set ℂ),
        let T : ℂ → ℂ := fun z => (Complex.I / 2 - z) / (z + Complex.I / 2)
        let c : ℝ := 9 / (8 * Real.sqrt 2 * Real.pi)
        ‖K_W (x : ℂ) (Complex.log (T ξ)) -
            (c : ℂ) * Complex.exp ((3 / 4 : ℂ) * ((x : ℂ) - conj (Complex.log (T ξ))))‖ ≤
          C_rem * Real.exp ((7 / 8 : ℝ) * x))
    (hpert_id : ∀ {h : ℝ}, 0 < h → h < 1 →
      let K : Set ℂ := {z : ℂ | min ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 97 / 100 ∧
                                max ‖z - ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ‖z - ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)‖ ≤ 101 / 100}
      let T : ℂ → ℂ := fun z => (Complex.I / 2 - z) / (z + Complex.I / 2)
      let L : ℂ → ℂ := fun ξ =>
        conj ((deriv T ξ / T ξ) * Complex.exp (-(3 / 4 : ℂ) * Complex.log (T ξ)))
      let z_h : ℂ := (Complex.I / 2) * ((1 - (h : ℂ)) / (1 + (h : ℂ)))
      let w : ℂ := (Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
        (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)))
      IntegrableOn (fun ξ => K_μ z_h ξ * K_ν ξ w) K μ_pos ∧
      IntegrableOn (fun ξ => K_μ z_h ξ * K_ν ξ w) K μ_neg ∧
      IntegrableOn (fun ξ => L ξ * K_ν ξ w) K μ_pos ∧
      IntegrableOn (fun ξ => L ξ * K_ν ξ w) K μ_neg ∧
      K_ν z_h w = K_μ z_h w -
        ((∫ ξ in K, K_μ z_h ξ * K_ν ξ w ∂μ_pos) - (∫ ξ in K, K_μ z_h ξ * K_ν ξ w ∂μ_neg)))
    (hSzego_cont : ∀ {h : ℝ}, 0 < h → h < 1 →
      let pt : ℝ → ℝ → ℝ → EuclideanSpace ℂ (Fin 3) := fun s θ₁ θ₂ =>
        (WithLp.equiv 2 (Fin 3 → ℂ)).symm
          ![(Complex.I / 2) * ((1 - (s : ℂ)) / (1 + (s : ℂ))),
            (3 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I),
            (17 / 5 : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)]
      ContinuousOn (fun p : ℝ × ℝ => S_D (pt h p.1 p.2) (pt (1 / (10 : ℝ) ^ 20) 0 0))
        (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hSzego_avg : ∀ {h : ℝ}, 0 < h → h < 1 →
      let pt : ℝ → ℝ → ℝ → EuclideanSpace ℂ (Fin 3) := fun s θ₁ θ₂ =>
        (WithLp.equiv 2 (Fin 3 → ℂ)).symm
          ![(Complex.I / 2) * ((1 - (s : ℂ)) / (1 + (s : ℂ))),
            (3 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I),
            (17 / 5 : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)]
      (((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) *
        (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
          S_D (pt h θ₁ θ₂) (pt (1 / (10 : ℝ) ^ 20) 0 0)) =
      ((((2 * Real.pi) ^ 3 * 3 * (17 / 5) : ℝ)⁻¹ : ℝ) : ℂ) *
        K_ν ((Complex.I / 2) * ((1 - (h : ℂ)) / (1 + (h : ℂ))))
          ((Complex.I / 2) * ((1 - ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ)) /
            (1 + ((1 / (10 : ℝ) ^ 20 : ℝ) : ℂ))))) :
    let f₁ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₁ u₂ =>
      (x₁ - Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 + (u₁ - 3) ^ 2 + (u₂ - 17 / 5) ^ 2 - 1
    let f₂ : ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₁ u₂ =>
      (x₁ + Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 + (u₁ - 17 / 5) ^ 2 + (u₂ - 3) ^ 2 - 1
    let M : EuclideanSpace ℂ (Fin 3) → ℝ := fun Z =>
      (f₁ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ + f₂ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ -
        χ (f₁ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ - f₂ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖)) / 2
    let D : Set (EuclideanSpace ℂ (Fin 3)) := {Z | M Z < 0}
    let r : ℝ := 1 / (10 : ℝ) ^ 20
    let w : ℂ := (Complex.I / 2) * ((1 - (r : ℂ)) / (1 + (r : ℂ)))
    let W₀ : EuclideanSpace ℂ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm
        ![w, (3 : ℂ) * Complex.exp ((0 : ℂ) * Complex.I),
          (17 / 5 : ℂ) * Complex.exp ((0 : ℂ) * Complex.I)]
    let c : ℝ := 9 / (8 * Real.sqrt 2 * Real.pi)
    let z_h : ℝ → ℂ := fun h => (Complex.I / 2) * ((1 - (h : ℂ)) / (1 + (h : ℂ)))
    IsOpen D ∧ IsPathConnected D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ W₀ ∈ D ∧
    (∀ p ∈ frontier D, ∃ U : Set (EuclideanSpace ℂ (Fin 3)), IsOpen U ∧ p ∈ U ∧
      ∃ ρ : EuclideanSpace ℂ (Fin 3) → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ρ p = 0 ∧ fderiv ℝ ρ p ≠ 0 ∧
        ∀ x ∈ U, (x ∈ D ↔ ρ x < 0)) ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0,
      c * (2 * (10 : ℝ) ^ 14 / r) * h ^ (-(1 / 4 : ℝ)) ≤ ‖K_ν (z_h h) w‖) ∧
    (∃ Z_seq : ℕ → EuclideanSpace ℂ (Fin 3),
      (∀ n : ℕ, Z_seq n ∈ D) ∧
      Tendsto (fun n : ℕ => ‖S_D (Z_seq n) W₀‖) atTop atTop) ∧
    ¬(∃ M_bd : ℝ, ∀ Z ∈ D, ‖S_D Z W₀‖ ≤ M_bd) := by
  dsimp only
  have hχ : SzegoFixedPoleSmooth.AdmissibleSmoothing SzegoFixedPoleSmooth.etaSmooth χ :=
    ⟨hχ_smooth, hχ_convex, hχ_even, fun t => (hχ_bounds t).1, fun t => (hχ_bounds t).2,
     hχ_deriv, hχ_out⟩
  obtain ⟨ho, hpc, hc, hb, hw0, _, hblow, hseq, hno⟩ :=
    SzegoFixedPoleSmooth.fixed_pole_szego_blowup_synthesis hχ hC_rem hdiff hdom hself
      hfin_pos hfin_neg htv hKW_pull hKW_asymp hpert_id hSzego_cont hSzego_avg
  obtain ⟨_, hfr_reg⟩ := SzegoFixedPoleSmooth.frontier_domainD_and_fderiv_ne_zero hχ
  refine ⟨ho, hpc, hc, hb, hw0, ?_, hblow, hseq, hno⟩
  intro p hp
  obtain ⟨hpU, hp0, hfne⟩ := hfr_reg p hp
  exact ⟨SzegoFixedPoleSmooth.smoothCollarU, SzegoFixedPoleSmooth.isOpen_smoothCollarU, hpU,
    SzegoFixedPoleSmooth.liftedDefFunc χ, SzegoFixedPoleSmooth.contDiffOn_liftedDefFunc hχ,
    hp0, hfne, fun _ _ => Iff.rfl⟩

/-! ## Theorem 1.5: Positive Companion Results -/

/-- **Theorem 1.5(a) (Smooth Interior Cavity Removal Bound in the Complex Unit Ball `B ⊂ ℂⁿ`, `2 ≤ n`):**
For `2 ≤ n`, `A > 0`, `R < 1`, and `‖w‖ < 1`:
1. Unconditional ball Szegő kernel upper bound `‖S_B(z, η)‖ ≤ 1 / (A (1 - R)ⁿ)` (`‖z‖ ≤ 1, ‖η‖ ≤ R`)
   and sharp fixed-pole supremum `1 / (A (1 - ‖w‖)ⁿ)` on `‖z‖ < 1`;
2. Under the Hartogs reproducing hypotheses for `g = S_{B \ K}(·, w)`, proves the exact cavity
   identity `g(z) = S_B(z, w) - ∫_{∂K} S_B(z, η) g(η) dσ_K` (`‖z‖ < 1`), the automatic `L²(∂K)` bound
   `∫_{∂K} ‖g‖² dσ_K ≤ 1 / (A (1 - ‖w‖²)ⁿ)`, and the explicit uniform fixed-pole bound
   `‖g(z)‖ ≤ 1 / (A (1 - ‖w‖)ⁿ) + √A_K / (A (1 - R)ⁿ √(A (1 - ‖w‖²)ⁿ))` for all `‖z‖ < 1`. -/
theorem ball_cavity_szego_uniform_bound {n : ℕ} (hn : 2 ≤ n) {A R : ℝ}
    (hA : 0 < A) (hR : R < 1)
    {σ_B σ_K : Measure (EuclideanSpace ℂ (Fin n))}
    {dK : Set (EuclideanSpace ℂ (Fin n))}
    (hdK_meas : MeasurableSet dK) (hdK_fin : σ_K dK ≠ ⊤)
    (hdK_sub : ∀ η ∈ dK, ‖η‖ ≤ R)
    {w : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ < 1)
    {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg_int_B : Integrable (fun η => ‖g η‖ ^ 2) σ_B)
    (hSB_int_B : Integrable (fun η => ‖((A : ℂ)⁻¹) * ((1 - inner ℂ w η)⁻¹ ^ n)‖ ^ 2) σ_B)
    (hpair_int_B : Integrable (fun η => g η * conj (((A : ℂ)⁻¹) * ((1 - inner ℂ w η)⁻¹ ^ n))) σ_B)
    (hg_int_K1 : IntegrableOn (fun η => ‖g η‖) dK σ_K)
    (hg_int_K2 : IntegrableOn (fun η => ‖g η‖ ^ 2) dK σ_K)
    (hprod_int_K : ∀ z, ‖z‖ < 1 →
      IntegrableOn (fun η => (((A : ℂ)⁻¹) * ((1 - inner ℂ η z)⁻¹ ^ n)) * g η) dK σ_K)
    (hrep_B : ∀ z, ‖z‖ < 1 →
      (∫ η, g η * conj (((A : ℂ)⁻¹) * ((1 - inner ℂ z η)⁻¹ ^ n)) ∂σ_B) = g z)
    (hSB_self : (∫ η, ‖((A : ℂ)⁻¹) * ((1 - inner ℂ w η)⁻¹ ^ n)‖ ^ 2 ∂σ_B) =
      (((A : ℂ)⁻¹) * ((1 - inner ℂ w w)⁻¹ ^ n)).re)
    (hrep_cav : ∀ z, ‖z‖ < 1 →
      (∫ η, (((A : ℂ)⁻¹) * ((1 - inner ℂ z η)⁻¹ ^ n)) * conj (g η) ∂σ_B) +
        (∫ η in dK, (((A : ℂ)⁻¹) * ((1 - inner ℂ z η)⁻¹ ^ n)) * conj (g η) ∂σ_K) =
      ((A : ℂ)⁻¹) * ((1 - inner ℂ z w)⁻¹ ^ n))
    (hg_self : (∫ η, ‖g η‖ ^ 2 ∂σ_B) + (∫ η in dK, ‖g η‖ ^ 2 ∂σ_K) = (g w).re) :
    let S_B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℂ :=
      fun z η => ((A : ℂ)⁻¹) * ((1 - inner ℂ η z)⁻¹ ^ n)
    (∀ z η : EuclideanSpace ℂ (Fin n), ‖z‖ ≤ 1 → ‖η‖ ≤ R →
      ‖S_B z η‖ ≤ 1 / (A * (1 - R) ^ n)) ∧
    (∀ C : ℝ, (∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ < 1 → ‖S_B z w‖ ≤ C) →
      1 / (A * (1 - ‖w‖) ^ n) ≤ C) ∧
    (∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ < 1 →
      g z = S_B z w - ∫ η in dK, S_B z η * g η ∂σ_K) ∧
    (∫ η in dK, ‖g η‖ ^ 2 ∂σ_K) ≤ 1 / (A * (1 - ‖w‖ ^ 2) ^ n) ∧
    (∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ < 1 →
      ‖g z‖ ≤ 1 / (A * (1 - ‖w‖) ^ n) +
        Real.sqrt ((σ_K dK).toReal) /
          (A * (1 - R) ^ n * Real.sqrt (A * (1 - ‖w‖ ^ 2) ^ n))) := by
  dsimp only
  obtain ⟨hid, hL2, hub⟩ := SzegoFixedPoleSmooth.ball_cavity_szego_bound hn hA hR
    hdK_meas hdK_fin hdK_sub hw hg_int_B hSB_int_B hpair_int_B hg_int_K1 hg_int_K2
    hprod_int_K hrep_B hSB_self hrep_cav hg_self
  exact ⟨fun z η hz hη => SzegoFixedPoleSmooth.ballSzegoKernel_upper_bound hA hz hη hR,
    fun C hC => SzegoFixedPoleSmooth.ballSzegoKernel_sharp_on_open_ball hA w hw hC,
    hid, hL2, hub⟩

/-- **Theorem 1.5(b) (Circular-Domain Polynomial-Geometric Summability & Uniform Fixed-Pole Mode Bound):**
For every `n : ℕ` and `t > 1`:
1. `∑_{j=0}^∞ (1 + j)ⁿ / t^j` is unconditionally summable;
2. Under homogeneous mode scaling and the Markov–Bernstein polynomial bound
   `‖K_mode j z w_scaled‖ ≤ C_D (1 + j)ⁿ M_{tw}`, the mode series converges uniformly to a
   continuous function on `closure D` bounded by `C_D M_{tw} ∑' j, (1 + j)ⁿ / t^j`. -/
theorem circular_domain_mode_summability_and_bound
    {α : Type*} [TopologicalSpace α] {D : Set α}
    (n : ℕ) {t C_D M_tw : ℝ} (ht : 1 < t) (hCD : 0 ≤ C_D) (hM : 0 ≤ M_tw)
    {w w_scaled : α} {K_mode : ℕ → α → α → ℂ} {S_D : α → α → ℂ}
    (hscale : ∀ (j : ℕ), ∀ z ∈ closure D,
      K_mode j z w = (((t : ℂ) ^ j)⁻¹) * K_mode j z w_scaled)
    (hpoly : ∀ (j : ℕ), ∀ z ∈ closure D,
      ‖K_mode j z w_scaled‖ ≤ C_D * ((1 + (j : ℝ)) ^ n) * M_tw)
    (hcont : ∀ j : ℕ, ContinuousOn (fun z => K_mode j z w) (closure D))
    (hsum : ∀ z ∈ D, HasSum (fun j : ℕ => K_mode j z w) (S_D z w)) :
    Summable (fun j : ℕ => ((1 + (j : ℝ)) ^ n) / t ^ j) ∧
    ContinuousOn (fun z => ∑' j : ℕ, K_mode j z w) (closure D) ∧
    (∀ z ∈ D, (∑' j : ℕ, K_mode j z w) = S_D z w) ∧
    (∀ z ∈ D, ‖S_D z w‖ ≤ C_D * M_tw * ∑' j : ℕ, ((1 + (j : ℝ)) ^ n) / t ^ j) := by
  obtain ⟨hc, heq, _, hbd⟩ := SzegoFixedPoleSmooth.circular_domain_mode_bound n ht hCD hM
    hscale hpoly hcont hsum
  exact ⟨SzegoFixedPoleSmooth.summable_one_add_pow_div_pow n ht, hc, heq, hbd⟩

/-- **Theorem 1.5(c) (Topological-Boundary Bidisc Fixed-Pole Bound):**
The four-term topological-boundary bidisc Szegő integrand collapses identically to
`s / ((1 - x s)² (1 - y s)²)`, and for every fixed interior pole `(w₁, w₂)` (`‖w₁‖ < 1, ‖w₂‖ < 1`)
and every `(z₁, z₂)` in the closed bidisc (`‖z₁‖ ≤ 1, ‖z₂‖ ≤ 1`),
`‖S_{∂D²}((z₁, z₂), (w₁, w₂))‖ ≤ 1 / (4 π² (1 - ‖w₁‖)² (1 - ‖w₂‖)²)`. -/
theorem bidisc_topological_boundary_fixed_pole_bound :
    let K₄ : ℂ → ℂ → ℝ → ℂ := fun x y s =>
      let sc : ℂ := (s : ℂ)
      (x * y * sc ^ 3) / ((1 - x * sc) ^ 2 * (1 - y * sc) ^ 2) +
      (x * sc ^ 2) / ((1 - x * sc) ^ 2 * (1 - y * sc)) +
      (y * sc ^ 2) / ((1 - x * sc) * (1 - y * sc) ^ 2) +
      sc / ((1 - x * sc) * (1 - y * sc))
    let S_bidisc : ℂ → ℂ → ℂ := fun x y =>
      (1 / (2 * (Real.pi : ℂ) ^ 2)) * ∫ s in (0 : ℝ)..1, K₄ x y s
    (∀ x y : ℂ, ∀ s : ℝ, 1 - x * (s : ℂ) ≠ 0 → 1 - y * (s : ℂ) ≠ 0 →
      K₄ x y s = (s : ℂ) / ((1 - x * (s : ℂ)) ^ 2 * (1 - y * (s : ℂ)) ^ 2)) ∧
    (∀ z₁ z₂ w₁ w₂ : ℂ, ‖z₁‖ ≤ 1 → ‖z₂‖ ≤ 1 → ‖w₁‖ < 1 → ‖w₂‖ < 1 →
      ‖S_bidisc (z₁ * conj w₁) (z₂ * conj w₂)‖ ≤
        1 / (4 * Real.pi ^ 2 * (1 - ‖w₁‖) ^ 2 * (1 - ‖w₂‖) ^ 2)) :=
  ⟨fun _ _ _ hx hy => SzegoFixedPoleSmooth.bidisc_topological_integrand_compact hx hy,
   fun _ _ _ _ hz1 hz2 hw1 hw2 =>
     SzegoFixedPoleSmooth.bidisc_topological_fixed_pole_bound hz1 hz2 hw1 hw2⟩

end SzegoFixedPoleStatements
