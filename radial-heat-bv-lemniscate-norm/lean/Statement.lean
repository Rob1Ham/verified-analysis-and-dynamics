import RadialHeatBV.Main

/-!
# Headline Statements: Radial Heat Maximal Variation and the Gauss-Lemniscate Norm

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Summary of Main Theorems (Aligned with White-Paper Numbering)

1. **Theorem 1.1 — Exact Gauss-Lemniscate Improper Integral and Euler Reflection Identity:**
   * `euler_reflection_one_quarter` (`Theorem 1.1(a)`): `Γ(1/4) Γ(3/4) = π √2`.
   * `lemniscate_improper_integral` (`Theorem 1.1(b)`): Integrability of `(r^4 - 1)^{-1/2}` on
     `(1, ∞)` and exact evaluation `(1 / √π) ∫_{r > 1} (r^4 - 1)^{-1/2} dr = Γ(1/4)² / (4 π √2)`.

2. **Theorem 1.2 — Radial Coarea Layer-Cake and Improper Integration-by-Parts Identities:**
   * `radial_coarea_layer_cake_identity` (`Theorem 1.2(a)`): Both `ℝ≥0∞` Tonelli and real Bochner
     Fubini layer-cake identities on `(1, ∞) × (0, 1/2)` for `d ≥ 2`.
   * `radial_improper_ibp_identity` (`Theorem 1.2(b)`): Exact improper radial integration-by-parts
     reduction `1 + (d - 1) ∫_{r > 1} r^{d-2} g(r) dr = 1/2 + ∫_{r > 1} r^{d-1} (-g'(r)) dr`
     capturing the boundary jump `g(1⁺) = 1/2`.

3. **Theorem 1.3 — Amos Modified-Bessel Ratio Sandwich and Unconditional Funk-Hecke Critical Time:**
   * `amos_bessel_riccati_and_time_sandwich` (`Theorem 1.3(a)`): General Riccati + three-term
     recurrence derivation of Amos's Bessel-ratio sandwich and sharp maximizer-time bounds
     `(r² - 1) / (2d) < t_* < (r² - 1) / (2(d - 1))`.
   * `funk_hecke_spherical_bessel_ratio_sandwich` (`Theorem 1.3(b)`): Unconditional strict
     monotonicity, positivity, and two-sided Amos bounds on `(0, ∞)` for the compact `[0, π]`
     Funk-Hecke Bessel ratio `m_d(β) = I_{d/2}(β) / I_{d/2 - 1}(β)` (`d ≥ 2`).
   * `funk_hecke_critical_time_exists_unique` (`Theorem 1.3(c)`): Unconditional existence,
     uniqueness, and sharp two-sided critical-time sandwich `(r² - 1) / (2d) < t_*(r) <
     (r² - 1) / (2(d - 1))` solving `m_d(β_*(r)) = 1 / r` for every `d ≥ 2` and `r > 1`.

4. **Theorem 1.4 — Exact Olver Saddle Phase Cancellation and Two-Term Lemniscate Asymptotics:**
   * `olver_saddle_phase_cancellation_and_prefactor` (`Theorem 1.4(a)`): Identical vanishing of
     both `Φ_r(z₀(r)) = 0` and `∂_z Φ_r(z₀(r)) = 0` at `z₀(r) = 2r / (r² - 1)` (eliminating the
     `log d` factor across all `r > 1`) together with the exact `(r^4 - 1)^{-1/2}` saddle amplitude.
   * `olver_saddle_exponent_amos_bracket_bound` (`Theorem 1.4(b)`): Unconditional uniform Taylor
     enclosure `-(1 / (2 ν)) < ν Φ_r(z) ≤ 0` across Amos's entire bracket `[z₀(r), (1 + 1/ν) z₀(r)]`.
   * `radial_heat_bv_lemniscate_asymptotic` (`Theorem 1.4(c)`): Synthesis of the two-term
     asymptotic `|V_d - (c_* √d + 1/2)| ≤ C₁ / √d`, limit `(V_d - 1/2) / √d → c_*`, and high-`d`
     super-`2` regime `max 2 V_d = V_d` from the uniform Olver envelope remainder bound on `g_d`.

5. **Theorem 1.5 — Upward Radial Variation Contractivity and Signed `BV_rad(ℝ^d)` Norm Bound:**
   * `radial_upward_variation_contractivity` (`Theorem 1.5(a)`): 1D radial integration-by-parts
     upward-variation comparison `∫_{c_k..b_k} r^{d-1} g'(r) dr ≤ ∫_{c_k..b_k} r^{d-1} M_k'(r) dr`.
   * `signed_radial_bv_max_two_norm_bound` (`Theorem 1.5(b)`): Signed radial bounded-variation
     bound `∫_{r > 0} r^{d-1} |g'(r)| dr ≤ max 2 V_d * ∫_{r > 0} r^{d-1} |h'(r)| dr` (`= V_d * ...`
     whenever `2 ≤ V_d`).
-/

noncomputable section

open Set MeasureTheory Filter Real intervalIntegral
open scoped ENNReal Topology

namespace RadialHeatBVStatements

/-- **Theorem 1.1(a) (Euler's Reflection Identity at `1 / 4`):**
`Γ(1/4) · Γ(3/4) = π √2`. -/
theorem euler_reflection_one_quarter :
    Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ) = Real.pi * Real.sqrt 2 :=
  RadialHeatBV.gamma_one_quarter_mul_gamma_three_quarters

/-- **Theorem 1.1(b) (Exact Gauss-Lemniscate Improper Integral on `(1, ∞)`):**
The lemniscate kernel `r ↦ 1 / √(r^4 - 1)` is Lebesgue integrable on `(1, ∞)`, satisfies
`∫_{r > 1} 1 / √(r^4 - 1) dr = Γ(1/4)² / (4 √(2π))`, and gives the exact asymptotic constant
`(1 / √π) · ∫_{r > 1} 1 / √(r^4 - 1) dr = Γ(1/4)² / (4 π √2)`. -/
theorem lemniscate_improper_integral :
    IntegrableOn (fun r : ℝ => 1 / Real.sqrt (r ^ 4 - 1)) (Ioi (1 : ℝ)) ∧
      (∫ r in Ioi (1 : ℝ), 1 / Real.sqrt (r ^ 4 - 1)) =
        Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * Real.sqrt (2 * Real.pi)) ∧
      (1 / Real.sqrt Real.pi) * (∫ r in Ioi (1 : ℝ), 1 / Real.sqrt (r ^ 4 - 1)) =
        Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * Real.pi * Real.sqrt 2) := by
  refine ⟨RadialHeatBV.integrableOn_inv_sqrt_pow_four_sub_one,
    RadialHeatBV.integral_inv_sqrt_pow_four_sub_one, ?_⟩
  simpa only [RadialHeatBV.gaussLemniscateConst] using
    RadialHeatBV.inv_sqrt_pi_mul_lemniscate_integral

/-- **Theorem 1.2(a) (Radial Coarea Layer-Cake Identity on `(1, ∞) × (0, 1/2)`):**
For every integer `d ≥ 2` and measurable radial profile `g : ℝ → ℝ` satisfying
`0 ≤ g(r) ≤ 1 / 2` on `(1, ∞)` with `r ↦ r^{d-2} g(r)` integrable on `(1, ∞)`, both the `ℝ≥0∞`
Tonelli identity and the real Bochner Fubini layer-cake identity hold. -/
theorem radial_coarea_layer_cake_identity {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bounds : ∀ r > (1 : ℝ), 0 ≤ g r ∧ g r ≤ 1 / 2)
    (hg_int : IntegrableOn (fun r : ℝ => r ^ (d - 2) * g r) (Ioi (1 : ℝ))) :
    (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2) * g r)) =
        (∫⁻ lam in Ioo (0 : ℝ) (1 / 2),
          ∫⁻ r in {r : ℝ | 1 < r ∧ lam < g r}, ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2))) ∧
      ((d : ℝ) - 1) * (∫ r in Ioi (1 : ℝ), r ^ (d - 2) * g r) =
        ∫ lam in Ioo (0 : ℝ) (1 / 2),
          ∫ r in {r : ℝ | 1 < r ∧ lam < g r}, ((d : ℝ) - 1) * r ^ (d - 2) :=
  ⟨RadialHeatBV.radial_layer_cake_lintegral_Ioi hd hg_meas hg_bounds,
   RadialHeatBV.radial_layer_cake_integral_Ioi hd hg_meas hg_bounds hg_int⟩

/-- **Theorem 1.2(b) (Exact Improper Radial Integration-by-Parts Identity on `(1, ∞)`):**
For every integer `d ≥ 2` and radial profile `g : ℝ → ℝ` differentiable on `(1, ∞)` with boundary
jump limit `g(1 + ε) → 1 / 2` as `ε ↓ 0` and decay `M^{d-1} g(M) → 0` as `M → ∞`,
`1 + (d - 1) ∫_{r > 1} r^{d-2} g(r) dr = 1 / 2 + ∫_{r > 1} r^{d-1} (-g'(r)) dr`. -/
theorem radial_improper_ibp_identity {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg_diff : ∀ r ∈ Ioi (1 : ℝ), DifferentiableAt ℝ g r)
    (hg_int1 : IntegrableOn (fun r : ℝ => r ^ (d - 2) * g r) (Ioi (1 : ℝ)))
    (hg_int2 : IntegrableOn (fun r : ℝ => r ^ (d - 1) * (-deriv g r)) (Ioi (1 : ℝ)))
    (hg_one : Tendsto (fun ε : ℝ => g (1 + ε)) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)))
    (hg_inf : Tendsto (fun M : ℝ => M ^ (d - 1) * g M) atTop (𝓝 (0 : ℝ))) :
    1 + ((d : ℝ) - 1) * (∫ r in Ioi (1 : ℝ), r ^ (d - 2) * g r) =
      (1 / 2 : ℝ) + ∫ r in Ioi (1 : ℝ), r ^ (d - 1) * (-deriv g r) :=
  RadialHeatBV.radial_total_variation_improper_eq hd hg_diff hg_int1 hg_int2 hg_one hg_inf

/-- **Theorem 1.3(a) (Amos Bessel-Ratio Riccati Sandwich & Maximizer-Time Bounds):**
For `d ≥ 2` (`ν = d/2 - 1 ≥ 0`), `β > 0`, and positive consecutive ratios `R_ν, R_{ν+1}`
satisfying the Bessel Riccati inequalities and three-term recurrence, Amos's two-sided ratio
sandwich holds, and for any `r > 1` and `t_*` with `R_ν = 1 / r` and `t_* = r / (2β)`, one has
`(r² - 1) / (2d) < t_* < (r² - 1) / (2(d - 1))`. -/
theorem amos_bessel_riccati_and_time_sandwich {d : ℕ} (hd : 2 ≤ d)
    {β R_ν R_ν1 : ℝ}
    (hβ : 0 < β) (hRν : 0 < R_ν) (hRν1 : 0 < R_ν1)
    (hricc_ν : R_ν ^ 2 + ((2 * ((d : ℝ) / 2 - 1) + 1) / β) * R_ν - 1 < 0)
    (hricc_ν1 : R_ν1 ^ 2 + ((2 * (((d : ℝ) / 2 - 1) + 1) + 1) / β) * R_ν1 - 1 < 0)
    (hrec : R_ν = β / (2 * (((d : ℝ) / 2 - 1) + 1) + β * R_ν1)) :
    (β / ((d : ℝ) / 2 + Real.sqrt (((d : ℝ) / 2) ^ 2 + β ^ 2)) < R_ν ∧
      R_ν < β / (((d : ℝ) - 1) / 2 + Real.sqrt ((((d : ℝ) - 1) / 2) ^ 2 + β ^ 2))) ∧
    (∀ {r t_star : ℝ}, 1 < r → R_ν = 1 / r → t_star = r / (2 * β) →
      (r ^ 2 - 1) / (2 * (d : ℝ)) < t_star ∧
        t_star < (r ^ 2 - 1) / (2 * ((d : ℝ) - 1))) := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hν_nn : 0 ≤ (d : ℝ) / 2 - 1 := by linarith
  obtain ⟨hlo, hhi⟩ := RadialHeatBV.amos_bessel_ratio_sandwich
    hν_nn hβ hRν hRν1 hricc_ν hricc_ν1 hrec
  have hA1 : (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 := by ring
  have hA2 : (d : ℝ) / 2 - 1 + 1 / 2 = ((d : ℝ) - 1) / 2 := by ring
  rw [hA1] at hlo
  rw [hA2] at hhi
  exact ⟨⟨hlo, hhi⟩, fun hr hRν_eq ht_eq =>
    RadialHeatBV.amos_time_sandwich hd hr hβ hRν1 hRν_eq ht_eq hricc_ν hricc_ν1 hrec⟩

/-- **Theorem 1.3(b) (Unconditional Funk-Hecke Spherical Bessel-Ratio Monotonicity & Sandwich):**
For every integer `d ≥ 2`, the spherical Funk-Hecke ratio
`m_d(β) = (∫_{0..π} cos θ exp(β cos θ) (sin θ)^{d-2} dθ) / (∫_{0..π} exp(β cos θ) (sin θ)^{d-2} dθ)`
is continuous and strictly increasing on `ℝ`, and satisfies Amos's two-sided Bessel-ratio sandwich
for every `β > 0` with zero external hypotheses. -/
theorem funk_hecke_spherical_bessel_ratio_sandwich {d : ℕ} (hd : 2 ≤ d) :
    let m_d : ℝ → ℝ := fun β =>
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (d - 2)) /
        (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (d - 2))
    Continuous m_d ∧
      StrictMono m_d ∧
      ∀ β : ℝ, 0 < β →
        0 < m_d β ∧
        β / ((d : ℝ) / 2 + Real.sqrt (((d : ℝ) / 2) ^ 2 + β ^ 2)) < m_d β ∧
        m_d β < β / (((d : ℝ) - 1) / 2 + Real.sqrt ((((d : ℝ) - 1) / 2) ^ 2 + β ^ 2)) := by
  dsimp only
  have hm_eq : (fun β : ℝ =>
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (d - 2)) /
        (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (d - 2))) =
      RadialHeatBV.funkHeckeRatio (d - 2) := rfl
  rw [hm_eq]
  refine ⟨RadialHeatBV.continuous_funkHeckeRatio (d - 2),
    RadialHeatBV.funkHeckeRatio_strictMono (d - 2), fun β hβ => ?_⟩
  obtain ⟨hlo, hhi⟩ := RadialHeatBV.funkHeckeRatio_amos_sandwich hd hβ
  exact ⟨RadialHeatBV.funkHeckeRatio_pos (d - 2) hβ, hlo, hhi⟩

/-- **Theorem 1.3(c) (Unconditional Existence, Global Uniqueness on `ℝ`, & Sharp Maximizer-Time Sandwich):**
For every integer `d ≥ 2` and radius `r > 1`, there exists a unique `β_* : ℝ` solving the spherical
Funk-Hecke critical equation `m_d(β_*) = 1 / r` on all of `ℝ`, and `t_* = r / (2 β_*)` satisfies
`(r² - 1) / (2d) < t_* < (r² - 1) / (2(d - 1))`. -/
theorem funk_hecke_critical_time_exists_unique {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 1 < r) :
    let m_d : ℝ → ℝ := fun β =>
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (d - 2)) /
        (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (d - 2))
    ∃! β_star : ℝ,
      m_d β_star = 1 / r ∧
      (∀ β : ℝ, m_d β = 1 / r → β = β_star) ∧
      0 < β_star ∧
      (((d : ℝ) - 1) * r) / (r ^ 2 - 1) < β_star ∧
      β_star < ((d : ℝ) * r) / (r ^ 2 - 1) ∧
      (r ^ 2 - 1) / (2 * (d : ℝ)) < r / (2 * β_star) ∧
      r / (2 * β_star) < (r ^ 2 - 1) / (2 * ((d : ℝ) - 1)) := by
  dsimp only
  simpa only [RadialHeatBV.funkHeckeRatio, RadialHeatBV.funkHeckeNumer,
    RadialHeatBV.funkHeckeDenom] using
    RadialHeatBV.existsUnique_funkHecke_critical_beta_and_time_sandwich hd hr

/-- **Theorem 1.4(a) (Exact Olver Saddle Phase Cancellation & Lemniscate Prefactor Identity):**
For every `d ≥ 2` and `r > 1`, at `z₀ = 2r / (r² - 1)`, the radial heat-envelope saddle phase
`Φ_r(z) = √(1 + z²) - log((1 + √(1 + z²)) / z) - ((r² + 1) / (2r)) z + log r` satisfies BOTH
`Φ_r(z₀) = 0` and `deriv Φ_r z₀ = 0` identically (eliminating the `log d` factor), and the saddle
amplitude prefactor equals `√((d - 2) / π) / √(r⁴ - 1)`. -/
theorem olver_saddle_phase_cancellation_and_prefactor {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 1 < r) :
    let z0 : ℝ := 2 * r / (r ^ 2 - 1)
    let phi_r : ℝ → ℝ := fun z =>
      (Real.sqrt (1 + z ^ 2) - Real.log ((1 + Real.sqrt (1 + z ^ 2)) / z)) -
        ((r ^ 2 + 1) / (2 * r)) * z + Real.log r
    phi_r z0 = 0 ∧
      deriv phi_r z0 = 0 ∧
      (Real.sqrt ((d : ℝ) / 2 - 1) * z0) /
          (Real.sqrt (2 * Real.pi) * r * (1 + z0 ^ 2) ^ (1 / 4 : ℝ)) =
        Real.sqrt (((d : ℝ) - 2) / Real.pi) / Real.sqrt (r ^ 4 - 1) := by
  dsimp only
  have h1 : RadialHeatBV.olverPhase r (RadialHeatBV.z₀ r) = 0 :=
    RadialHeatBV.olverPhase_at_z₀ hr
  have h2 : deriv (RadialHeatBV.olverPhase r) (RadialHeatBV.z₀ r) = 0 :=
    RadialHeatBV.deriv_olverPhase_at_z₀ hr
  have h3 := RadialHeatBV.olverPrefactor_at_z₀ hd hr
  simpa only [RadialHeatBV.olverPhase, RadialHeatBV.olverEta, RadialHeatBV.z₀] using ⟨h1, h2, h3⟩

/-- **Theorem 1.4(b) (Uniform `O(1/ν)` Saddle-Exponent Enclosure Across Amos's Bracket):**
For every `r > 1`, `ν > 0`, and `z ∈ [z₀(r), (1 + 1 / ν) z₀(r)]` (`z₀(r) = 2r / (r² - 1)`),
`-(1 / (2 ν √(1 + z₀(r)²))) ≤ ν Φ_r(z) ≤ 0` and `-(1 / (2 ν)) < ν Φ_r(z)`. -/
theorem olver_saddle_exponent_amos_bracket_bound {r ν z : ℝ}
    (hr : 1 < r) (hν : 0 < ν)
    (hz : z ∈ Icc (2 * r / (r ^ 2 - 1)) ((1 + 1 / ν) * (2 * r / (r ^ 2 - 1)))) :
    let z0 : ℝ := 2 * r / (r ^ 2 - 1)
    let phi_r : ℝ :=
      (Real.sqrt (1 + z ^ 2) - Real.log ((1 + Real.sqrt (1 + z ^ 2)) / z)) -
        ((r ^ 2 + 1) / (2 * r)) * z + Real.log r;
    -(1 / (2 * ν * Real.sqrt (1 + z0 ^ 2))) ≤ ν * phi_r ∧
      ν * phi_r ≤ 0 ∧
      -(1 / (2 * ν)) < ν * phi_r := by
  dsimp only
  have hz' : z ∈ Icc (RadialHeatBV.z₀ r) ((1 + 1 / ν) * RadialHeatBV.z₀ r) := hz
  simpa only [RadialHeatBV.olverPhase, RadialHeatBV.olverEta, RadialHeatBV.z₀] using
    RadialHeatBV.olverPhase_taylor_bound_on_amos_bracket hr hν hz'

/-- **Theorem 1.4(c) (Two-Term Gauss-Lemniscate Asymptotic for Sphere-Indicator Variation):**
For any family of radial profiles `g_d : ℕ → ℝ → ℝ` and radial variation ratios `V_d : ℕ → ℝ`
satisfying `V_d(d) = 1 / 2 + ∫_{r > 1} r^{d-1} (-deriv (g_d d) r) dr` and the uniform Olver
envelope remainder bound
`|r^{d-1} (-deriv (g_d d) r) - √((d - 2) / π) / √(r^4 - 1)| ≤ (C₀ / √d) / √(r^4 - 1)` on `r > 1`
for all `d ≥ 4`, letting `c_* = Γ(1/4)² / (4 π √2)`:
1. `∃ C₁ > 0, ∀ d ≥ 4, |V_d(d) - (c_* √d + 1 / 2)| ≤ C₁ / √d`,
2. `(V_d(d) - 1 / 2) / √d → c_*` as `d → ∞`, and
3. `∃ D₀ : ℕ, ∀ d ≥ D₀, 2 < V_d(d) ∧ max 2 (V_d(d)) = V_d(d)`. -/
theorem radial_heat_bv_lemniscate_asymptotic
    (g_d : ℕ → ℝ → ℝ)
    (V_d : ℕ → ℝ)
    (hV_def : ∀ d : ℕ, V_d d = (1 / 2 : ℝ) + ∫ r in Ioi (1 : ℝ), r ^ (d - 1) * (-deriv (g_d d) r))
    (C₀ : ℝ)
    (holver : ∀ d ≥ 4, ∀ r > (1 : ℝ),
      |r ^ (d - 1) * (-deriv (g_d d) r) -
          Real.sqrt (((d : ℝ) - 2) / Real.pi) / Real.sqrt (r ^ 4 - 1)| ≤
        (C₀ / Real.sqrt (d : ℝ)) / Real.sqrt (r ^ 4 - 1)) :
    let c_star : ℝ := Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * Real.pi * Real.sqrt 2)
    (∃ C₁ > (0 : ℝ), ∀ d ≥ 4,
      |V_d d - (c_star * Real.sqrt (d : ℝ) + 1 / 2)| ≤ C₁ / Real.sqrt (d : ℝ)) ∧
      Tendsto (fun d : ℕ => (V_d d - 1 / 2) / Real.sqrt (d : ℝ)) atTop (𝓝 c_star) ∧
      (∃ D₀ : ℕ, ∀ d ≥ D₀, 2 < V_d d ∧ max 2 (V_d d) = V_d d) := by
  dsimp only
  simpa only [RadialHeatBV.gaussLemniscateConst] using
    RadialHeatBV.two_term_lemniscate_asymptotic_synthesis g_d V_d hV_def C₀ holver

/-- **Theorem 1.5(a) (Upward Radial Variation Contractivity via 1D Integration by Parts):**
For `d ≥ 2`, `0 ≤ c_k ≤ b_k`, and `C¹` profiles `g, M_k : ℝ → ℝ` with `M_k(c_k) ≤ g(c_k)`,
`g(b_k) ≤ M_k(b_k)`, and `M_k(r) ≤ g(r)` across `[c_k, b_k]`,
`∫_{c_k..b_k} r^{d-1} g'(r) dr ≤ ∫_{c_k..b_k} r^{d-1} M_k'(r) dr`. -/
theorem radial_upward_variation_contractivity {d : ℕ} (hd : 2 ≤ d) {c_k b_k : ℝ}
    (hc : 0 ≤ c_k) (hcb : c_k ≤ b_k) {g M_k : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hM : ContDiff ℝ 1 M_k)
    (h_left : M_k c_k ≤ g c_k) (h_right : g b_k ≤ M_k b_k)
    (h_dom : ∀ r ∈ Icc c_k b_k, M_k r ≤ g r) :
    (∫ r in c_k..b_k, r ^ (d - 1) * deriv g r) ≤
      ∫ r in c_k..b_k, r ^ (d - 1) * deriv M_k r :=
  RadialHeatBV.radial_upward_variation_ibp_le hd hc hcb hg hM h_left h_right h_dom

/-- **Theorem 1.5(b) (Sharp Signed `BV_rad(ℝ^d)` `max 2 V_d` Total-Variation Bound):**
For `d ≥ 1`, whenever upward radial variation contracts (`∫_{r > 0} r^{d-1} max (g' r) 0 ≤ ∫_{r > 0}
r^{d-1} max (h' r) 0`) and net downward radial variation obeys `-∫_{r > 0} r^{d-1} g' r ≤ V_d ·
∫_{r > 0} r^{d-1} max (-h' r) 0`, total radial variation satisfies
`∫_{r > 0} r^{d-1} |g' r| ≤ max 2 V_d · ∫_{r > 0} r^{d-1} |h' r|` (and `≤ V_d · ∫_{r > 0}
r^{d-1} |h' r|` whenever `2 ≤ V_d`). -/
theorem signed_radial_bv_max_two_norm_bound {d : ℕ} (hd : 1 ≤ d) {g' h' : ℝ → ℝ} {V_d : ℝ}
    (hg_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * |g' r|) (Ioi (0 : ℝ)))
    (hh_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * |h' r|) (Ioi (0 : ℝ)))
    (hg_meas : Measurable g') (hh_meas : Measurable h')
    (h_up : (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (g' r) 0) ≤
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (h' r) 0)
    (h_down_net : -(∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g' r) ≤
      V_d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (-h' r) 0) :
    (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * |g' r|) ≤
        max 2 V_d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * |h' r| ∧
      (2 ≤ V_d →
        (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * |g' r|) ≤
          V_d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * |h' r|) := by
  have hmain := RadialHeatBV.radial_bv_integral_max_two_bound
    hd hg_int hh_int hg_meas hh_meas h_up h_down_net
  refine ⟨hmain, fun hV2 => ?_⟩
  simpa only [max_eq_right hV2] using hmain

end RadialHeatBVStatements
