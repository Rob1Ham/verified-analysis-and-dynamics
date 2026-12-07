/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Headline Theorems for the Centered Spherical-Cap Maximal Operator on `S^{n-1}`

Every theorem in Parts A–C is stated directly in terms of Mathlib4 types (`EuclideanSpace ℝ (Fin n)`,
`Metric.sphere`, `Measure.toSphere`, `ENNReal`, `Real.Gamma`, `Complex.Gamma`) together with the
verified zonal spherical heat kernel `SphereZonal.density` (`UniformHeat.lean`, `KernelDensity.lean`),
so each statement can be compared directly against P. M. Knopf,
*Maximal functions on the unit n-sphere*, Pacific J. Math. 129 (1987), 77–84.

## Summary of Unconditional vs. Conditional Results

* **Part A — Gamma & Poisson-Weight Bounds (`Lemma 2.0(a), (b), (c)`, Unconditional):**
  `gamma_half_upper`, `gamma_lower_elementary`, `poisson_weight_mode_le_inv_sqrt_two_pi`,
  `poisson_weight_le_inv_sqrt`.
* **Part B — Ambient-Gaussian Projection Kernel `q_τ`, `Lemma 2.2`, Cap Area Bounds, &
  `Lemma 5.1` Global Supersolution (Unconditional):**
  `q_tau_integral_eq_one`, `acute_cap_q_tau_lower`, `acute_cap_area_lower`, `obtuse_cap_area_lower`,
  `global_heat_supersolution_pde`, `W_d_short_time_bound`.
* **Part C — Ambient-Gaussian Subordination (`Lemma 2.1`), Pointwise Cap-to-Heat Comparison
  (`Theorem 2`), Equivalence/Non-Vacuity, and `Lemma 2.3` (`S¹` & `S²`, Unconditional):**
  `ambient_gaussian_subordination`, `spherical_pointwise_comparison`,
  `spherical_pointwise_comparison_exact`, `sphericalPointwiseHeatComparison`,
  `chordalCapMaximal_eq_printed`, `spherical_heat_maximal_forms_agree`,
  `spherical_heat_maximal_le_of_bounded`, `density_zonal_monotone`,
  `sphericalHeatMaximal_le_chordalCapMaximal`, `circle_maximal_weak_bound`,
  `sphere2_maximal_weak_bound`, `circle_heat_maximal_weak_bound`,
  `sphere2_heat_maximal_weak_bound`.
* **Part D — Unconditional Corollary 4 Transfer, `Theorem 4.3` Schur Bounds, `Lemma 5.3`
  Complex Gamma Multiplier, and Stage-2 Conditional Synthesis:**
  * Unconditional: `sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound` (Corollary 4),
    `abelLayerPoly_le_one`, `abelLayerPoly_low_le_two`, `schurKernel_zero_mode`,
    `schurKernel_col_bound`, `schurKernel_row_bound`, `mellinGammaMultiplier_norm_sq_ge`.
  * Conditional on `SphericalMaximal.SphericalStage2Estimates` (which is a plain `Prop`, **not** proved
    and never asserted as an axiom): `sphericalHeatMaximalWeakBound_of_stage2` and
    `sphericalCapMaximalImproved_of_stage2`.
* **Part E — Unfolded Proposition Equivalences:**
  `sphericalCapMaximalImproved_iff`, `sphericalHeatMaximalWeakBound_iff`,
  `sphericalPointwiseHeatComparison_iff`.
-/
import SphereOperators
import GammaAndFactorial
import AcuteCapKernel
import GlobalSupersolution
import AmbientSubordination
import PointwiseComparison
import AbelAndMellinSynthesis

open Set MeasureTheory Metric Real InnerProductSpace
open scoped ENNReal Nat RealInnerProductSpace

/-! ## Part A. Elementary Gamma and Factorial Bounds (`Lemma 2.0(a), (b), (c)`) -/

/-- **Lemma 2.0(a):** For every integer `m ≥ 1`,
`Γ(m/2 + 1) ≤ √(π e / 2) · √m · (m / (2e))^(m/2)`. -/
theorem gamma_half_upper (m : ℕ) (hm : 0 < m) :
    Real.Gamma ((m : ℝ) / 2 + 1)
      ≤ √(π * rexp 1 / 2) * (√(m : ℝ) * ((m : ℝ) / (2 * rexp 1)) ^ ((m : ℝ) / 2)) :=
  SphericalMaximal.gamma_half_upper m hm

/-- **Lemma 2.0(b):** For every real `y ≥ 2`, `e⁻¹ · ((y - 1) / e)^(y - 1) ≤ Γ(y)`. -/
theorem gamma_lower_elementary {y : ℝ} (hy : 2 ≤ y) :
    (rexp 1)⁻¹ * ((y - 1) / rexp 1) ^ (y - 1) ≤ Real.Gamma y :=
  SphericalMaximal.gamma_lower_elementary hy

/-- **Lemma 2.0(c) (sharp Stirling mode bound):** For every integer `j ≥ 1`,
`e^{-j} j^j / j! ≤ 1 / √(2 π j)`. -/
theorem poisson_weight_mode_le_inv_sqrt_two_pi {j : ℕ} (hj : 0 < j) :
    rexp (-(j : ℝ)) * (j : ℝ) ^ j / (j ! : ℝ) ≤ 1 / √(2 * π * (j : ℝ)) :=
  SphericalMaximal.poissonWeight_mode_le_inv_sqrt_two_pi hj

/-- **Lemma 2.0(c) (uniform Poisson-weight bound):** For every `j : ℕ` and `r ≥ 0`,
`e^{-r} r^j / j! ≤ 1 / √(j + 1)`. -/
theorem poisson_weight_le_inv_sqrt (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    rexp (-r) * r ^ j / (j ! : ℝ) ≤ 1 / √((j : ℝ) + 1) :=
  SphericalMaximal.poisson_weight_le_inv_sqrt j hr

/-! ## Part B. Ambient-Gaussian Kernel `q_τ`, `Lemma 2.2`, Cap Areas, and `Lemma 5.1` -/

/-- **Unit Mass of `q_τ`:**
For every `d : ℕ`, `τ > 0`, and `ξ ∈ S^d ⊂ ℝ^{d+1}`, the ambient-Gaussian radial-projection kernel
has total surface integral `1`. -/
theorem q_tau_integral_eq_one (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (∫ r in Ioi (0 : ℝ),
        (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
          rexp (-‖r • (η : EuclideanSpace ℝ (Fin (d + 1))) -
            (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * τ)) * r ^ d)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) = 1 :=
  SphericalMaximal.q_tau_integral_eq_one d hτ ξ

/-- **Lemma 2.2:**
For every `d ≥ 1` (in particular `d ≥ 2`), `θ ∈ (0, π / 2)`, `τ_θ = tan² θ / (2 d)`, and
`η` in the closed cap of geodesic radius `θ` (chordal radius `2 sin(θ / 2)`) around `ξ ∈ S^d`,
`q_{τ_θ}(ξ, η) ≥ (1 / (2 √(1 + sin² θ))) · (d / (2 π e))^{d/2} · (sin θ)^{-d}`. -/
theorem acute_cap_q_tau_lower {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi2 : θ < π / 2)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (hη : ‖(η : EuclideanSpace ℝ (Fin (d + 1))) - (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
      2 * Real.sin (θ / 2)) :
    let τ_θ := Real.tan θ ^ 2 / (2 * (d : ℝ))
    (1 / (2 * √(1 + Real.sin θ ^ 2))) *
        ((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2) * (Real.sin θ) ^ (-(d : ℝ))
      ≤ ∫ r in Ioi (0 : ℝ),
          (4 * π * τ_θ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
            rexp (-‖r • (η : EuclideanSpace ℝ (Fin (d + 1))) -
              (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * τ_θ)) * r ^ d :=
  SphericalMaximal.acute_cap_q_tau_lower hd hθ0 hθpi2 ξ η hη

/-- **Acute Cap Surface-Area Lower Bound:**
For `d ≥ 1` and `θ ∈ (0, π / 2]`, `σ(C(ξ, θ)) ≥ (σ(S^{d-1}) / d) · (sin θ)^d`. -/
theorem acute_cap_area_lower {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi2 : θ ≤ π / 2)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let σ_d := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
    (σ_d.real univ / (d : ℝ)) * (Real.sin θ) ^ d ≤
      σ.real {y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        ‖(y : EuclideanSpace ℝ (Fin (d + 1))) - (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
          2 * Real.sin (θ / 2)} :=
  (SphericalMaximal.acute_cap_area_lower hd hθ0 hθpi2 ξ).2

/-- **Obtuse & Hemispherical Cap Surface-Area Lower Bound:**
For `n ≥ 2` and chordal radius `√2 ≤ r ≤ 2` (`π/2 ≤ θ ≤ π`), `σ(S(ξ, r)) ≥ (1 / 2) · σ(S^{n-1})`. -/
theorem obtuse_cap_area_lower {n : ℕ} (hn : 2 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {r : ℝ} (hr_lo : √2 ≤ r) (hr_hi : r ≤ 2) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    (1 / 2 : ℝ) * σ.real univ ≤
      σ.real {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ‖(y : EuclideanSpace ℝ (Fin n)) - (ξ : EuclideanSpace ℝ (Fin n))‖ ≤ r} :=
  SphericalMaximal.obtuse_cap_area_lower hn ξ hr_lo hr_hi

/-- **Lemma 5.1 (Global Real-Time Spherical Heat Supersolution PDE Identity):**
For every `d ≥ 1`, `t > 0`, and `ξ, η ∈ S^d`,
`(∂_t - Δ_{S^d}) W_d(⟪ξ, η⟫, t) = β_d(t)² (1 - ⟪ξ, η⟫)² W_d(⟪ξ, η⟫, t) ≥ 0`. -/
theorem global_heat_supersolution_pde {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    deriv (fun s => SphericalMaximal.W_d d
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ s) t -
      (∑ j : Fin d, deriv (deriv (fun u : ℝ =>
          SphericalMaximal.W_d d
            ⟪SphereDimension.circle (ξ : EuclideanSpace ℝ (Fin (d + 1)))
              (SphericalHarmonics.radialFrame ξ j.succ) u,
              (η : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ t)) 0) =
      (SphericalMaximal.beta_d d t) ^ 2 *
        (1 - ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ) ^ 2 *
        SphericalMaximal.W_d d
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ t ∧
    0 ≤ deriv (fun s => SphericalMaximal.W_d d
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ s) t -
      (∑ j : Fin d, deriv (deriv (fun u : ℝ =>
          SphericalMaximal.W_d d
            ⟪SphereDimension.circle (ξ : EuclideanSpace ℝ (Fin (d + 1)))
              (SphericalHarmonics.radialFrame ξ j.succ) u,
              (η : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ t)) 0) :=
  SphericalMaximal.global_heat_supersolution_pde hd ht ξ η

/-- **Lemma 5.1 (Short-Time Off-Diagonal Gaussian Bound for `W_d`):**
For `d ≥ 1` and `0 < t ≤ 1 / d`,
`W_d(⟪ξ, η⟫, t) ≤ (2 π t)^{-d/2} exp(-d_{S^d}(ξ, η)² / (2 π² t))`. -/
theorem W_d_short_time_bound {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (ht_le : t ≤ 1 / (d : ℝ))
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    SphericalMaximal.W_d d
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ t ≤
      (2 * π * t) ^ (-((d : ℝ) / 2)) *
        rexp (-(InnerProductGeometry.angle
          (ξ : EuclideanSpace ℝ (Fin (d + 1))) (η : EuclideanSpace ℝ (Fin (d + 1)))) ^ 2 /
          (2 * π ^ 2 * t)) :=
  SphericalMaximal.W_d_short_time_bound hd ht ht_le ξ η

/-! ## Part C. Unconditional `Lemma 2.1`, `Theorem 2`, Non-Vacuity, and `Lemma 2.3` -/

/-- **Lemma 2.1 (Unconditional):**
For every integer `d ≥ 2` (`n = d + 1 ≥ 3`), every `τ > 0`, every `f ∈ L¹(S^d, σ)`, and
every `ξ₀ ∈ S^d`,
`∫⁻ η, q_τ(ξ₀, η) ‖f(η)‖ dσ(η) ≤ sup_{t > 0} ∫⁻ η, p_t^{S^d}(ξ₀, η) ‖f(η)‖ dσ(η)`. -/
theorem ambient_gaussian_subordination {d : ℕ} (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
    (ξ₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
    (∫⁻ η, ENNReal.ofReal
        (∫ r in Ioi (0 : ℝ),
          (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
            rexp (-‖r • (η : EuclideanSpace ℝ (Fin (d + 1))) -
              (ξ₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * τ)) * r ^ d) *
        ‖f η‖ₑ ∂σ) ≤
      ⨆ t : ℝ, ⨆ _ : 0 < t,
        ∫⁻ η, ENNReal.ofReal (SphereZonal.density (by omega : 2 ≤ d + 1) t (ξ₀, η)) *
          ‖f η‖ₑ ∂σ :=
  SphericalMaximal.ambient_gaussian_subordination hd hτ f hf ξ₀

/-- **Theorem 2 (Unconditional, Plain Mathlib4 Form):**
For every ambient dimension `n ≥ 3` (`d = n - 1 ≥ 2`), every `f ∈ L¹(S^{n-1}, σ)`, and
every `x ∈ S^{n-1}`,
`ℳ_{S^{n-1}} f(x) ≤ 2 √(π e) √(n - 1) · sup_{t > 0} ∫⁻ y, p_t^{S^{n-1}}(x, y) ‖f(y)‖ dσ(y)`. -/
theorem spherical_pointwise_comparison {n : ℕ} (hn : 3 ≤ n)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    (⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
      (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
        ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r},
          ‖f y‖ₑ ∂σ)
      ≤ ENNReal.ofReal (2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ)) *
          ⨆ t : ℝ, ⨆ _ : 0 < t,
            ∫⁻ y, ENNReal.ofReal (SphereZonal.density (by omega : 2 ≤ n) t (x, y)) *
              ‖f y‖ₑ ∂σ :=
  SphericalMaximal.spherical_pointwise_comparison hn f hf x

/-- **Theorem 2 with Exact Dimension Constant `C₁(d) = 2 √2 Γ(d/2 + 1) / (d / (2e))^{d/2}`:** -/
theorem spherical_pointwise_comparison_exact {d : ℕ} (hd : 2 ≤ d)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
    (⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
      (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin (d + 1))) -
          (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ r})⁻¹ *
        ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin (d + 1))) -
            (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ r},
          ‖f y‖ₑ ∂σ)
      ≤ ENNReal.ofReal
          (2 * √2 * Real.Gamma ((d : ℝ) / 2 + 1) / ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2)) *
          ⨆ t : ℝ, ⨆ _ : 0 < t,
            ∫⁻ y, ENNReal.ofReal (SphereZonal.density (by omega : 2 ≤ d + 1) t (ξ, y)) *
              ‖f y‖ₑ ∂σ :=
  SphericalMaximal.spherical_pointwise_comparison_exact hd f hf ξ

/-- **Theorem 2 as the `Prop` `SphericalPointwiseHeatComparison` of `Statement.lean`:** -/
theorem sphericalPointwiseHeatComparison : SphericalMaximal.SphericalPointwiseHeatComparison :=
  SphericalMaximal.sphericalPointwiseHeatComparison

/-- **Equivalence with Knopf (1987), eq. (2), p. 78 (`PrintedWeak.lean`):**
For `n ≥ 2` and `f ∈ L¹(S^{n-1}, σ)`, `chordalCapMaximal n f x` equals the Bochner-quotient
`SpherePoisson.chordalMaximal f x`. -/
theorem chordalCapMaximal_eq_printed {n : ℕ} (hn : 2 ≤ n)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SphericalMaximal.chordalCapMaximal n f x = SpherePoisson.chordalMaximal f x :=
  SphericalMaximal.chordalCapMaximal_eq_printed hn f hf x

/-- **Agreement of Printed and Lebesgue Heat Maximal Forms on `‖f‖`:**
For `n ≥ 2` and `f ∈ L¹(S^{n-1}, σ)`, `sphericalHeatMaximal hn (fun y => (‖f y‖ : ℂ)) x =
sphericalHeatMaximalAbs hn f x`. -/
theorem spherical_heat_maximal_forms_agree {n : ℕ} (hn : 2 ≤ n)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SphericalMaximal.sphericalHeatMaximal hn (fun y => (‖f y‖ : ℂ)) x =
      SphericalMaximal.sphericalHeatMaximalAbs hn f x :=
  SphericalMaximal.spherical_heat_maximal_forms_agree hn f hf x

/-- **Non-Vacuity Check (`L^∞` Contractivity):**
If `‖f y‖ ≤ B` everywhere (`0 ≤ B`), then both `sphericalHeatMaximalAbs hn f x ≤ ENNReal.ofReal B`
and `sphericalHeatMaximal hn f x ≤ ENNReal.ofReal B`. -/
theorem spherical_heat_maximal_le_of_bounded {n : ℕ} (hn : 2 ≤ n)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖f y‖ ≤ B)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SphericalMaximal.sphericalHeatMaximalAbs hn f x ≤ ENNReal.ofReal B ∧
    SphericalMaximal.sphericalHeatMaximal hn f x ≤ ENNReal.ofReal B :=
  SphericalMaximal.spherical_heat_maximal_le_of_bounded hn f hB0 hB x

/-- **Lemma 2.3 (Zonal Monotonicity of `p_t^{S^{n-1}}`):**
Whenever `⟪x₀, y₂⟫ ≤ ⟪x₀, y₁⟫` (`n ≥ 2`, `t > 0`),
`SphereZonal.density hn t (x₀, y₂) ≤ SphereZonal.density hn t (x₀, y₁)`. -/
theorem density_zonal_monotone {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x₀ y₁ y₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hinner : ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (y₂ : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
      ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (y₁ : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    SphereZonal.density hn t (x₀, y₂) ≤ SphereZonal.density hn t (x₀, y₁) :=
  SphericalMaximal.density_zonal_monotone hn ht x₀ y₁ y₂ hinner

/-- **Lemma 2.3 (Pointwise Reverse Domination `ℋ*_{S^{n-1}} f(x) ≤ ℳ_{S^{n-1}} f(x)`):** -/
theorem sphericalHeatMaximal_le_chordalCapMaximal {n : ℕ} (hn : 2 ≤ n)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SphericalMaximal.sphericalHeatMaximal hn f x ≤ SphericalMaximal.chordalCapMaximal n f x :=
  SphericalMaximal.sphericalHeatMaximal_le_chordalCapMaximal hn f hf x

/-- **Lemma 2.3 (`S¹` Unconditional Vitali Weak `(1, 1)` Bound for `ℳ_{S¹}`):** -/
theorem circle_maximal_weak_bound
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    SphericalMaximal.weakL1 σ (SphericalMaximal.chordalCapMaximal 2 f) ≤
      ENNReal.ofReal (3 * π / 2) * (∫⁻ y, ‖f y‖ₑ ∂σ) ∧
    SphericalMaximal.weakL1 σ (SphericalMaximal.chordalCapMaximal 2 f) ≤
      ENNReal.ofReal 5 * (∫⁻ y, ‖f y‖ₑ ∂σ) :=
  SphericalMaximal.circle_maximal_weak_bound f hf

/-- **Lemma 2.3 (`S²` Unconditional Vitali Weak `(1, 1)` Bound for `ℳ_{S²}`):** -/
theorem sphere2_maximal_weak_bound
    (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    SphericalMaximal.weakL1 σ (SphericalMaximal.chordalCapMaximal 3 f) ≤
      ENNReal.ofReal 9 * ∫⁻ y, ‖f y‖ₑ ∂σ :=
  SphericalMaximal.sphere2_maximal_weak_bound f hf

/-- **Lemma 2.3 (`S¹` Unconditional Weak `(1, 1)` Bound for `ℋ*_{S¹}`):** -/
theorem circle_heat_maximal_weak_bound
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    SphericalMaximal.weakL1 σ (SphericalMaximal.sphericalHeatMaximal (by norm_num : 2 ≤ 2) f) ≤
      ENNReal.ofReal 5 * ∫⁻ y, ‖f y‖ₑ ∂σ :=
  SphericalMaximal.circle_heat_maximal_weak_bound f hf

/-- **Lemma 2.3 (`S²` Unconditional Weak `(1, 1)` Bound for `ℋ*_{S²}`):** -/
theorem sphere2_heat_maximal_weak_bound
    (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    SphericalMaximal.weakL1 σ (SphericalMaximal.sphericalHeatMaximal (by norm_num : 2 ≤ 3) f) ≤
      ENNReal.ofReal 9 * ∫⁻ y, ‖f y‖ₑ ∂σ :=
  SphericalMaximal.sphere2_heat_maximal_weak_bound f hf

/-! ## Part D. Unconditional Corollary 4, Stage-2 Schur/Gamma Bounds, & Conditional Synthesis -/

/-- **Corollary 4:**
If the spherical heat maximal operator satisfies `SphericalHeatMaximalWeakBound` (Theorem 3),
then the centered spherical-cap maximal operator satisfies `SphericalCapMaximalImproved` (Theorem 1)
across **all** ambient dimensions `n ≥ 2`. -/
theorem sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound :
    SphericalMaximal.SphericalHeatMaximalWeakBound → SphericalMaximal.SphericalCapMaximalImproved :=
  SphericalMaximal.sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound

/-- **Theorem 4.3 (Zero-Layer Polynomial Bound `0 ≤ N a^N (1 - a) ≤ 1`):** -/
theorem abelLayerPoly_le_one {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 ≤ SphericalMaximal.abelLayerPoly N N a ∧ SphericalMaximal.abelLayerPoly N N a ≤ 1 ∧
      (SphericalMaximal.abelLayerPoly N N a) ^ 2 ≤ SphericalMaximal.abelLayerPoly N N a :=
  SphericalMaximal.abelLayerPoly_le_one hN ha

/-- **Theorem 4.3 (Low-Layer Polynomial Bound `0 ≤ N a^{N - j} (1 - a) ≤ 2`):** -/
theorem abelLayerPoly_low_le_two {N j : ℕ} (hj1 : 1 ≤ j) (hjJ : j < (N + 1) / 2)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 ≤ SphericalMaximal.abelLayerPoly N (N - j) a ∧ SphericalMaximal.abelLayerPoly N (N - j) a ≤ 2 :=
  SphericalMaximal.abelLayerPoly_low_le_two hj1 hjJ ha

/-- **Theorem 4.3 (Zero-Mode Vanishing `K_{N, 0}(s, t) = 0`):** -/
theorem schurKernel_zero_mode (N : ℕ) (s t : ℝ) :
    SphericalMaximal.schurKernel N 0 s t = 0 :=
  SphericalMaximal.schurKernel_zero_mode N s t

/-- **Theorem 4.3 (Schur Column Bound `∫_0^t K_{N, λ}(s, t) (ds / s) ≤ 1`):** -/
theorem schurKernel_col_bound {N : ℕ} (hN : 1 ≤ N) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    (∫ s in Ioo 0 t, SphericalMaximal.schurKernel N lam s t / s) ≤ 1 :=
  SphericalMaximal.schurKernel_col_bound hN hlam ht

/-- **Theorem 4.3 (Schur Row Bound `∫_s^∞ K_{N, λ}(s, t) (dt / t) ≤ 2`):** -/
theorem schurKernel_row_bound {N : ℕ} (hN : 1 ≤ N) {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    (∫ t in Ioi s, SphericalMaximal.schurKernel N lam s t / t) ≤ 2 :=
  SphericalMaximal.schurKernel_row_bound hN hlam hs

/-- **Lemma 5.3 (Complex Gamma Mellin Multiplier Lower Bound):**
For every `N ≥ 1` and `ξ : ℝ` with `(2 π ξ)² ≤ N / 4`,
`e^{-1/2} ≤ ‖Γ(N + 2 π i ξ) / Γ(N)‖²`. -/
theorem mellinGammaMultiplier_norm_sq_ge {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ}
    (hξ : (2 * π * ξ) ^ 2 ≤ (N : ℝ) / 4) :
    rexp (-(1 / 2 : ℝ)) ≤
      ‖Complex.Gamma ((N : ℂ) + (2 * π * ξ : ℝ) * Complex.I) /
        Complex.Gamma (N : ℂ)‖ ^ 2 :=
  SphericalMaximal.mellinGammaMultiplier_norm_sq_ge hN hξ

/-- **Conditional Stage-2 Synthesis of Theorem 3:**
Under `SphericalStage2Estimates` (which is a plain `Prop`, **not** proved here),
`SphericalHeatMaximalWeakBound` holds across all ambient dimensions `n ≥ 2`. -/
theorem sphericalHeatMaximalWeakBound_of_stage2 :
    SphericalMaximal.SphericalStage2Estimates → SphericalMaximal.SphericalHeatMaximalWeakBound :=
  SphericalMaximal.sphericalHeatMaximalWeakBound_of_stage2

/-- **Conditional Stage-2 Synthesis of Theorem 1:**
Under `SphericalStage2Estimates` (which is a plain `Prop`, **not** proved here),
`SphericalCapMaximalImproved` holds across all ambient dimensions `n ≥ 2`. -/
theorem sphericalCapMaximalImproved_of_stage2 :
    SphericalMaximal.SphericalStage2Estimates → SphericalMaximal.SphericalCapMaximalImproved :=
  SphericalMaximal.sphericalCapMaximalImproved_of_stage2

/-! ## Part E. The Three Headline Propositions Unfolded -/

/-- `SphericalCapMaximalImproved` with all definitions unfolded to Mathlib4 primitives. -/
theorem sphericalCapMaximalImproved_iff :
    SphericalMaximal.SphericalCapMaximalImproved ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
        let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
        let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
        ∀ (f : S → ℂ), Integrable f σ → ∀ a : ℝ, 0 < a →
          ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a <
              ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
                (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                    (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
                  ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                      (x : EuclideanSpace ℝ (Fin n))‖ ≤ r}, ‖f y‖ₑ ∂σ}
            ≤ ENNReal.ofReal (C * √((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) *
                ∫⁻ y, ‖f y‖ₑ ∂σ := by
  simp only [SphericalMaximal.SphericalCapMaximalImproved, SphericalMaximal.weakL1,
    SphericalMaximal.chordalCapMaximal, iSup₂_le_iff]

/-- `SphericalHeatMaximalWeakBound` with all definitions unfolded to Mathlib4 + `SphereZonal.density`. -/
theorem sphericalHeatMaximalWeakBound_iff :
    SphericalMaximal.SphericalHeatMaximalWeakBound ↔
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
        let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
        let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
        ∀ (f : S → ℂ), Integrable f σ → ∀ a : ℝ, 0 < a →
          ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a <
              ⨆ t : ℝ, ⨆ _ : 0 < t,
                ‖∫ y, (SphereZonal.density hn t (x, y) : ℂ) * f y ∂σ‖ₑ}
            ≤ ENNReal.ofReal (C₀ * Real.log (n : ℝ)) * ∫⁻ y, ‖f y‖ₑ ∂σ := by
  simp only [SphericalMaximal.SphericalHeatMaximalWeakBound, SphericalMaximal.weakL1,
    SphericalMaximal.sphericalHeatMaximal, SphericalMaximal.sphericalHeatSemigroup, iSup₂_le_iff]

/-- `SphericalPointwiseHeatComparison` with all definitions unfolded to Mathlib4 + `SphereZonal.density`. -/
theorem sphericalPointwiseHeatComparison_iff :
    SphericalMaximal.SphericalPointwiseHeatComparison ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 3 ≤ n),
        let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
        let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
        ∀ (f : S → ℂ), Integrable f σ → ∀ (x : S),
          (⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
            (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
              ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                  (x : EuclideanSpace ℝ (Fin n))‖ ≤ r}, ‖f y‖ₑ ∂σ)
            ≤ ENNReal.ofReal (C * √((n - 1 : ℕ) : ℝ)) *
                ⨆ t : ℝ, ⨆ _ : 0 < t,
                  ∫⁻ y, ENNReal.ofReal (SphereZonal.density (by omega : 2 ≤ n) t (x, y)) *
                    ‖f y‖ₑ ∂σ := by
  simp only [SphericalMaximal.SphericalPointwiseHeatComparison, SphericalMaximal.chordalCapMaximal,
    SphericalMaximal.sphericalHeatMaximalAbs]
