/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Three Flagship High-Dimensional Structural Obstructions (`Ω(√n)` Pedestal-Cloud, `3^{n/2}` Orthogonal-Triangle & Brownian-Bridge, and `(3√3 / 4)^n` Symmetric Crowding)

This file formalizes the three flagship high-dimensional structural barriers explaining why:
- global collar/above-`2κ` temporal square functions and inhomogeneous Rellich–Poon sources grow at
  least as `Ω(√n)` (`even on pure finite positive atomic measures`),
- cell-by-cell moderate-`k` Laguerre thinning AND unstopped common-endpoint Brownian-bridge
  (`Q_Rota`) square functions both blow up exponentially at base `3^{n/2}`, and
- unclamped symmetric two-ball `T_r T_r*` inverse-crowding co-potentials blow up exponentially at
  exact base `(3√3 / 4)^n ≈ 1.299038^n`:

1. **Pedestal + Strip-Cloud `Ω(√n)` Temporal Square-Function & Collar-Source Obstruction:**
   Active-core exterior survival `|C_core ∩ Ωᶜ| ≥ (1 - c_frac) |C_core|`, 1D log-time Cauchy–Schwarz
   jump lower bound `(Φ(t₂) - Φ(t₁))² ≤ log(t₂ / t₁) ∫_{t₁}^{t₂} t (Φ'(t))² dt`, strip-window width
   `log((1 + 3/√d)/(1 - 3/√d)) ≤ 12 / √d` (`d = n - k₀ ≥ 36`), and unconditional coupling with
   `coupled_order_zero_one_collar_absorption` proving `Q_time ≥ c₀ √n` and
   `min(2 I_src^{(2)}, I_src^{(0)}) + I_quart ≥ c₀ √n κ m`.
2. **Unified `3^{n/2}` High-Dimensional Obstructions:**
   - *`3^{n/2}` Orthogonal-Plane Equilateral-Triangle Laguerre Arrangement (`ℝ^{2d}`, `N = 3d` atoms):*
     For every `d ≥ 2` and every `δ_* ∈ (0, 1/2]`, placing equilateral triangles in `d` orthogonal
     `2`-planes of `EuclideanSpace ℝ (Fin (2 * d))` produces `3^d = 3^{n/2}` transversal cells of
     moderate multiplicity `k = d = n / 2` with zero radial atom-to-barycenter variance, exact
     collapse `1 - z_J = δ_*`, and **simultaneous strict exposure** (`‖x_J - c_T‖² > R_{|T|}² - σ_T²`
     for every nonempty `T ≠ S_J` among all `2^{3d} - 1` nonempty subsets!).
   - *`3^{n/2}` Reversible Brownian-Bridge (`Q_Rota`) Exterior Blowup:*
     Exact cancellation of `π^n` in `((2 Γ(n+1)/3) (3/(4π²))^{n/2}) ω_n² = (2 Γ(n+1)/(3 · 2^n Γ(n/2+1)²)) 3^{n/2}`,
     exact two-step Gamma lower bound `Γ(n+1) / (2^n Γ(n/2+1)²) ≥ 1 / (n + 1)` across all `n ≥ 1`,
     and exponential divergence `→ +∞` as `n → ∞`.
3. **`(3√3 / 4)^n` Two-Ball Curvature-vs.-Flatness Symmetric Crowding Blowup:**
   Parallelogram unit-ball intersection enclosure `ball y 1 ∩ ball z 1 ⊆ ball ((y+z)/2) √(1 - ‖y-z‖²/4)`
   giving `volume (ball y 1 ∩ ball z 1) ≤ (1 - ‖y - z‖² / 4)^{n/2} volume (ball 0 1)`, exact sagitta
   cubic maximum `(1/2)(1 - z₁)(1 + z₁)² ≤ 16/27 = (4 / (3√3))²` on `[-1, 1]` (unique maximizer
   `z₁ = 1/3`, `3√3 / 4 > 1.299`), and exponential divergence `(3√3 / 4)^n / n^{3/2} → +∞`.
-/
import EuclideanMaximal.Defs
import EuclideanMaximal.HeatCollarQuarticAbsorption
import EuclideanMaximal.CurlFreeHessianAndSpatialSquare
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set MeasureTheory Real Filter
open scoped ENNReal BigOperators Topology InnerProductSpace Interval

namespace EuclideanMaximal

/-! ## 1. Pedestal + Strip-Cloud `Ω(√n)` Temporal Square-Function & Collar-Source Obstruction -/

/-- **Active-Core Exterior Mass Conservation Under Strip-Cloud Addition:**
If `Ω₁ ⊆ Ω` (`pedestal ball union inside combined ball union`), `Disjoint C_core Ω₁` (`inner cavity
core disjoint from pedestal union`), and the newly excised volume satisfies
`μ (Ω \ Ω₁) ≤ ENNReal.ofReal (c_frac * (μ C_core).toReal)` (`0 ≤ c_frac ≤ 1`), then
`(1 - c_frac) * (μ C_core).toReal ≤ (μ (C_core ∩ Ωᶜ)).toReal`. -/
theorem pedestal_cloud_core_exterior_mass_lb {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (C_core Ω₁ Ω : Set Y) (hC_meas : MeasurableSet C_core) (hΩ_meas : MeasurableSet Ω)
    (hC_fin : μ C_core ≠ ⊤)
    (hsub : Ω₁ ⊆ Ω) (hdisj : Disjoint C_core Ω₁)
    {c_frac : ℝ} (hc0 : 0 ≤ c_frac) (hc1 : c_frac ≤ 1)
    (hexc_bd : μ (Ω \ Ω₁) ≤ ENNReal.ofReal (c_frac * (μ C_core).toReal)) :
    (1 - c_frac) * (μ C_core).toReal ≤ (μ (C_core ∩ Ωᶜ)).toReal := by
  have hcover : C_core ⊆ (C_core ∩ Ωᶜ) ∪ (Ω \ Ω₁) := by
    intro y hyC
    by_cases hyΩ : y ∈ Ω
    · exact Or.inr ⟨hyΩ, Set.disjoint_left.1 hdisj hyC⟩
    · exact Or.inl ⟨hyC, hyΩ⟩
  have hfin_rem : μ (C_core ∩ Ωᶜ) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt hC_fin.lt_top).ne
  have hfin_exc : μ (Ω \ Ω₁) ≠ ⊤ :=
    (hexc_bd.trans_lt ENNReal.ofReal_lt_top).ne
  have hle_enn : μ C_core ≤ μ (C_core ∩ Ωᶜ) + ENNReal.ofReal (c_frac * (μ C_core).toReal) :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl hexc_bd))
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin_rem, ENNReal.ofReal_ne_top⟩) hle_enn
  rw [ENNReal.toReal_add hfin_rem ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hc0 ENNReal.toReal_nonneg)] at htoReal
  linarith

/-- **1D Log-Time Cauchy–Schwarz Jump Lower Bound:**
For any `C¹` profile `Φ: ℝ → ℝ` on `[t₁, t₂]` with `0 < t₁ < t₂`,
`(Φ t₂ - Φ t₁) ^ 2 ≤ Real.log (t₂ / t₁) * ∫ t in t₁..t₂, t * (deriv Φ t) ^ 2`. -/
theorem log_time_cauchy_schwarz_jump_bound (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂) :
    (Φ t₂ - Φ t₁) ^ 2 ≤ Real.log (t₂ / t₁) * ∫ t in t₁..t₂, t * (deriv Φ t) ^ 2 := by
  have ht₂ : 0 < t₂ := ht₁.trans ht
  have hd_cont : Continuous (deriv Φ) := (hΦ.iterate_deriv' 0 1).continuous
  let μ_I := volume.restrict (Set.Ioc t₁ t₂)
  let f : ℝ → ℝ := fun t => 1 / Real.sqrt (max t₁ t)
  let g : ℝ → ℝ := fun t => Real.sqrt (max t₁ t) * deriv Φ t
  have hf_cont : Continuous f := by
    dsimp [f]
    exact continuous_const.div (Real.continuous_sqrt.comp (continuous_const.max continuous_id))
      fun x => (Real.sqrt_pos.2 (ht₁.trans_le (le_max_left t₁ x))).ne'
  have hg_cont : Continuous g :=
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).mul hd_cont
  have hcs := integral_mul_sq_le μ_I (hf_cont.pow 2).integrableOn_Ioc
    (hg_cont.pow 2).integrableOn_Ioc (hf_cont.mul hg_cont).integrableOn_Ioc
  -- Identify `∫ f * g ∂μ_I = Φ t₂ - Φ t₁`
  have hfg_eq : ∫ t, f t * g t ∂μ_I = Φ t₂ - Φ t₁ := by
    have hcongr : ∫ t in Set.Ioc t₁ t₂, f t * g t = ∫ t in Set.Ioc t₁ t₂, deriv Φ t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht_mem => ?_
      dsimp [f, g]
      have hpos : 0 < Real.sqrt (max t₁ t) := Real.sqrt_pos.2 (ht₁.trans_le (le_max_left t₁ t))
      field_simp [hpos.ne']
    dsimp [μ_I]
    rw [hcongr, ← intervalIntegral.integral_of_le ht.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hΦ.contDiffAt.differentiableAt one_ne_zero).hasDerivAt)
      (hd_cont.intervalIntegrable t₁ t₂)
  -- Identify `∫ f² ∂μ_I = log(t₂ / t₁)`
  have hf2_eq : ∫ t, (f t) ^ 2 ∂μ_I = Real.log (t₂ / t₁) := by
    have hcongr : ∫ t in Set.Ioc t₁ t₂, (f t) ^ 2 = ∫ t in Set.Ioc t₁ t₂, t⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht_mem => ?_
      dsimp [f]
      rw [max_eq_right ht_mem.1.le, div_pow, one_pow, Real.sq_sqrt (ht₁.trans ht_mem.1).le, one_div]
    dsimp [μ_I]
    rw [hcongr, ← intervalIntegral.integral_of_le ht.le]
    have hd_log : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt Real.log t⁻¹ t := by
      intro t ht_mem
      rw [Set.uIcc_of_le ht.le] at ht_mem
      exact Real.hasDerivAt_log (ht₁.trans_le ht_mem.1).ne'
    have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc t₁ t₂) := by
      rw [Set.uIcc_of_le ht.le]
      exact continuousOn_inv₀.mono fun t ht_m => (ht₁.trans_le ht_m.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log
      (hinv_cont.intervalIntegrable), Real.log_div ht₂.ne' ht₁.ne']
  -- Identify `∫ g² ∂μ_I = ∫_{t₁}^{t₂} t * (deriv Φ t)²`
  have hg2_eq : ∫ t, (g t) ^ 2 ∂μ_I = ∫ t in t₁..t₂, t * (deriv Φ t) ^ 2 := by
    have hcongr : ∫ t in Set.Ioc t₁ t₂, (g t) ^ 2 =
        ∫ t in Set.Ioc t₁ t₂, t * (deriv Φ t) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht_mem => ?_
      dsimp [g]
      rw [max_eq_right ht_mem.1.le, mul_pow, Real.sq_sqrt (ht₁.trans ht_mem.1).le]
    dsimp [μ_I]
    rw [hcongr, ← intervalIntegral.integral_of_le ht.le]
  rwa [hfg_eq, hf2_eq, hg2_eq] at hcs

/-- **Pedestal + Strip-Cloud `Ω(√n)` Temporal Square-Function & Collar-Source Lower Bound:**
For `k₀ ≥ 1` and every dimension `n ≥ max (2 * k₀) (k₀ + 36)` (`setting d = n - k₀ ≥ max (n/2) 36`
and transition window `[t₁, t₂] = [(1 - 3/√d)/(2d), (1 + 3/√d)/(2d)]`):
1. `Real.log (t₂ / t₁) ≤ 12 / √d ≤ 12 * √2 / √n`;
2. Whenever an active exterior core has mass `vol_ext ≥ γ_core * (m / κ)` (`γ_core > 0`) on which
   the temporal jump satisfies `|Φ(y, t₂) - Φ(y, t₁)| ≥ Δ₀ * κ` (`Δ₀ > 0`, `κ > 0`, `m > 0`) and
   `(1 / (κ * m)) * vol_ext * ((Δ₀ * κ)² / Real.log (t₂ / t₁)) ≤ Q_time`, we have
   `Q_time ≥ ((γ_core * Δ₀²) / (12 * √2)) * √n`;
3. When `Q_time = Q_{time, n}^{(>2κ)}` satisfies the inhomogeneous Rellich–Poon collar absorption
   bound (`coupled_order_zero_one_collar_absorption`), we simultaneously have
   `min (2 * I_src2) I_src0 + I_quart ≥ ((γ_core * Δ₀²) / (12 * √2)) * √n * κ * m`. -/
theorem pedestal_cloud_sqrt_dim_obstruction
    {k₀ n : ℕ} (hk₀ : 1 ≤ k₀) (hn : max (2 * k₀) (k₀ + 36) ≤ n)
    {κ m γ_core Δ₀ vol_ext Q_time I_src2 I_src0 I_quart : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (hγ : 0 < γ_core) (hΔ : 0 < Δ₀)
    (hvol : γ_core * (m / κ) ≤ vol_ext)
    (hQ_jump :
      (1 / (κ * m)) * vol_ext *
        ((Δ₀ * κ) ^ 2 /
          Real.log (((1 + 3 / Real.sqrt ((n - k₀ : ℕ) : ℝ)) / (2 * ((n - k₀ : ℕ) : ℝ))) /
            ((1 - 3 / Real.sqrt ((n - k₀ : ℕ) : ℝ)) / (2 * ((n - k₀ : ℕ) : ℝ))))) ≤ Q_time)
    (hcollar_abs : κ * m * Q_time ≤ min (2 * I_src2) I_src0 + I_quart) :
    let d : ℝ := ((n - k₀ : ℕ) : ℝ)
    let t₁ : ℝ := (1 - 3 / Real.sqrt d) / (2 * d)
    let t₂ : ℝ := (1 + 3 / Real.sqrt d) / (2 * d)
    let c₀ : ℝ := (γ_core * Δ₀ ^ 2) / (12 * Real.sqrt 2)
    (0 < t₁ ∧ t₁ < t₂) ∧
    (Real.log (t₂ / t₁) ≤ (12 * Real.sqrt 2) / Real.sqrt (n : ℝ)) ∧
    (c₀ * Real.sqrt (n : ℝ) ≤ Q_time) ∧
    (c₀ * Real.sqrt (n : ℝ) * κ * m ≤ min (2 * I_src2) I_src0 + I_quart) := by
  intro d t₁ t₂ c₀
  have hd_nat : 36 ≤ n - k₀ := by omega
  have hd_ge_half : (n : ℝ) / 2 ≤ d := by
    dsimp [d]
    have hnk : k₀ ≤ n := by omega
    rw [Nat.cast_sub hnk]
    have h2k : (2 * k₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_max_le_left hn)
    linarith
  have hd36 : (36 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd_nat
  have hd_pos : 0 < d := by linarith
  have hsqd_ge6 : 6 ≤ Real.sqrt d := by
    have h6 : (6 : ℝ) = Real.sqrt 36 := by
      rw [show (36 : ℝ) = (6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h6]
    exact Real.sqrt_le_sqrt hd36
  have hsqd_pos : 0 < Real.sqrt d := by linarith
  have hu_pos : 0 < 3 / Real.sqrt d := by positivity
  have hu_le : 3 / Real.sqrt d ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hsqd_pos (by norm_num)]
    linarith
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; exact div_pos (by linarith) (by positivity)
  have ht_lt : t₁ < t₂ := by
    dsimp [t₁, t₂]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hratio_eq : t₂ / t₁ = (1 + 3 / Real.sqrt d) / (1 - 3 / Real.sqrt d) := by
    dsimp [t₁, t₂]
    have h2d : 2 * d ≠ 0 := by positivity
    have h1mu : 1 - 3 / Real.sqrt d ≠ 0 := by linarith
    field_simp [h2d, h1mu]
  have hlog_pos : 0 < Real.log (t₂ / t₁) :=
    Real.log_pos ((one_lt_div ht₁_pos).2 ht_lt)
  -- `log((1 + u)/(1 - u)) ≤ (1 + u)/(1 - u) - 1 = 2u/(1 - u) ≤ 4u = 12 / √d`
  have hlog_le_d : Real.log (t₂ / t₁) ≤ 12 / Real.sqrt d := by
    rw [hratio_eq]
    set u := 3 / Real.sqrt d
    have h1mu_pos : 0 < 1 - u := by linarith
    have hdiv_pos : 0 < (1 + u) / (1 - u) := by positivity
    calc Real.log ((1 + u) / (1 - u))
        ≤ (1 + u) / (1 - u) - 1 := Real.log_le_sub_one_of_pos hdiv_pos
      _ = (2 * u) / (1 - u) := by field_simp [h1mu_pos.ne']; ring
      _ ≤ (2 * u) / (1 / 2) := by
          rw [div_le_div_iff₀ h1mu_pos (by norm_num)]
          nlinarith
      _ = 4 * u := by ring
      _ = 12 / Real.sqrt d := by dsimp [u]; ring
  have hsq_half : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt d := Real.sqrt_le_sqrt hd_ge_half
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have h12_le : 12 / Real.sqrt d ≤ (12 * Real.sqrt 2) / Real.sqrt (n : ℝ) := by
    have hrew : Real.sqrt ((n : ℝ) / 2) = Real.sqrt (n : ℝ) / Real.sqrt 2 :=
      Real.sqrt_div hn_pos.le 2
    rw [hrew] at hsq_half
    have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt 2 * Real.sqrt d := by
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have := (div_le_iff₀ hsq2).1 hsq_half
      linarith
    rw [div_le_div_iff₀ hsqd_pos hsqn_pos]
    linarith
  have hlog_le : Real.log (t₂ / t₁) ≤ (12 * Real.sqrt 2) / Real.sqrt (n : ℝ) :=
    hlog_le_d.trans h12_le
  have hQ_lb : c₀ * Real.sqrt (n : ℝ) ≤ Q_time := by
    have hrec : Real.sqrt (n : ℝ) / (12 * Real.sqrt 2) ≤ 1 / Real.log (t₂ / t₁) := by
      have hpos_r : 0 < (12 * Real.sqrt 2) / Real.sqrt (n : ℝ) := by positivity
      have := one_div_le_one_div_of_le hlog_pos hlog_le
      simpa [one_div_div] using this
    have hvol_pos : 0 < vol_ext := lt_of_lt_of_le (by positivity) hvol
    calc c₀ * Real.sqrt (n : ℝ)
        = (1 / (κ * m)) * (γ_core * (m / κ)) *
            ((Δ₀ * κ) ^ 2 * (Real.sqrt (n : ℝ) / (12 * Real.sqrt 2))) := by
          dsimp [c₀]
          field_simp [hκ.ne', hm.ne', (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
      _ ≤ (1 / (κ * m)) * vol_ext * ((Δ₀ * κ) ^ 2 * (1 / Real.log (t₂ / t₁))) := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact mul_le_mul_of_nonneg_left hvol (by positivity)
          · exact mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = (1 / (κ * m)) * vol_ext * ((Δ₀ * κ) ^ 2 / Real.log (t₂ / t₁)) := by ring
      _ ≤ Q_time := hQ_jump
  refine ⟨⟨ht₁_pos, ht_lt⟩, hlog_le, hQ_lb, ?_⟩
  calc c₀ * Real.sqrt (n : ℝ) * κ * m
      = κ * m * (c₀ * Real.sqrt (n : ℝ)) := by ring
    _ ≤ κ * m * Q_time := mul_le_mul_of_nonneg_left hQ_lb (by positivity)
    _ ≤ min (2 * I_src2) I_src0 + I_quart := hcollar_abs

/-! ## 2A. `3^{n/2}` Orthogonal-Plane Equilateral-Triangle Laguerre Arrangement (`ℝ^{2d}`) -/

/-- Exact equilateral-triangle 2D coordinate pair `(1, 0)`, `(-1/2, √3/2)`, `(-1/2, -√3/2)`. -/
noncomputable def equilTriangleCoord (j : Fin 3) : ℝ × ℝ :=
  match j.1 with
  | 0 => (1, 0)
  | 1 => (-1 / 2, Real.sqrt 3 / 2)
  | _ => (-1 / 2, -Real.sqrt 3 / 2)

/-- Unit atom `p(i, j)` in `EuclideanSpace ℝ (Fin (2 * d))` placing `equilTriangleCoord j` in the
`i`-th orthogonal 2-plane `(2 * i, 2 * i + 1)`. -/
noncomputable def orthoTriangleAtom (d : ℕ) (p : Fin d × Fin 3) :
    EuclideanSpace ℝ (Fin (2 * d)) :=
  (equilTriangleCoord p.2).1 • EuclideanSpace.single ⟨2 * p.1.1, by omega⟩ (1 : ℝ) +
  (equilTriangleCoord p.2).2 • EuclideanSpace.single ⟨2 * p.1.1 + 1, by omega⟩ (1 : ℝ)

/-- Exact inner-product table for `orthoTriangleAtom d`:
`⟪p, q⟫ = 0` on distinct 2-planes, `1` if `p = q`, and `-1 / 2` on distinct vertices in the same plane. -/
theorem inner_orthoTriangleAtom {d : ℕ} (p q : Fin d × Fin 3) :
    ⟪orthoTriangleAtom d p, orthoTriangleAtom d q⟫_ℝ =
      if p.1 = q.1 then (if p.2 = q.2 then 1 else -1 / 2) else 0 := by
  unfold orthoTriangleAtom
  have hsingle_inner : ∀ (a b : Fin (2 * d)),
      ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
        if a = b then 1 else 0 := by
    intro a b
    rw [EuclideanSpace.inner_single_left]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hsingle_inner]
  by_cases hpq1 : p.1 = q.1
  · rcases p with ⟨i, j₁⟩
    rcases q with ⟨i', j₂⟩
    dsimp at hpq1
    subst hpq1
    have hne01 : (⟨2 * i.1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
      intro h; have h' : 2 * i.1 = 2 * i.1 + 1 := Fin.ext_iff.1 h; omega
    have hne10 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * i.1, by omega⟩ := hne01.symm
    simp only [↓reduceIte, hne01, hne10, mul_zero, mul_one, add_zero, zero_add]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [equilTriangleCoord] <;> nlinarith [hsq3]
  · have hneq_i : p.1.1 ≠ q.1.1 := fun h => hpq1 (Fin.ext h)
    have h00 : (⟨2 * p.1.1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * q.1.1, by omega⟩ := by
      intro h; have h' : 2 * p.1.1 = 2 * q.1.1 := Fin.ext_iff.1 h; omega
    have h01 : (⟨2 * p.1.1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * q.1.1 + 1, by omega⟩ := by
      intro h; have h' : 2 * p.1.1 = 2 * q.1.1 + 1 := Fin.ext_iff.1 h; omega
    have h10 : (⟨2 * p.1.1 + 1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * q.1.1, by omega⟩ := by
      intro h; have h' : 2 * p.1.1 + 1 = 2 * q.1.1 := Fin.ext_iff.1 h; omega
    have h11 : (⟨2 * p.1.1 + 1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * q.1.1 + 1, by omega⟩ := by
      intro h; have h' : 2 * p.1.1 + 1 = 2 * q.1.1 + 1 := Fin.ext_iff.1 h; omega
    simp [hpq1, h00, h01, h10, h11]

theorem norm_sq_orthoTriangleAtom {d : ℕ} (p : Fin d × Fin 3) :
    ‖orthoTriangleAtom d p‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_orthoTriangleAtom]
  simp

/-- Transversal `d`-atom subset `S_J ⊆ Fin d × Fin 3` associated to `J: Fin d → Fin 3`. -/
def transversalSubset {d : ℕ} (J : Fin d → Fin 3) : Finset (Fin d × Fin 3) :=
  Finset.univ.image (fun i : Fin d => (i, J i))

/-- Empirical barycenter `(1 / |T|) • ∑_{p ∈ T} orthoTriangleAtom d p` of a subset `T`. -/
noncomputable def subsetAtomBarycenter {d : ℕ} (T : Finset (Fin d × Fin 3)) :
    EuclideanSpace ℝ (Fin (2 * d)) :=
  ((T.card : ℝ)⁻¹) • ∑ p ∈ T, orthoTriangleAtom d p

/-- **`3^{n/2}` Simultaneously Strictly Exposed Ultra-Collapsed Laguerre Cells (`ℝ^{2d}`, `N = 3d`):**
For every `d ≥ 2` (`ambient dimension n = 2 * d ≥ 4`) and every collapse parameter `δ_* ∈ (0, 1/2]`,
set `R_sq m:= ((m / d) ^ (1 / d)) * ((1 - 1 / d) / (1 - δ_*))` (`so R_d² = (1 - 1/d)/(1 - δ_*)`).
Then:
1. The transversal index set `Fin d → Fin 3` has cardinality `3 ^ d` (`and J ↦ transversalSubset J`
   is injective, giving `3 ^ d = 3^{n/2}` distinct cells of moderate size `|S_J| = d = n / 2` from
   only `3 * d = (3/2) * n` unit atoms);
2. For every `J: Fin d → Fin 3`, `S_J = transversalSubset J` has `‖c_{S_J}‖² = 1 / d`, variance
   `σ_{S_J}² = 1 - 1 / d`, **identically zero radial atom-to-barycenter variance**
   (`∀ p ∈ S_J, ‖p - c_{S_J}‖² = 1 - 1 / d`), and **exact collapse** `1 - (1 - 1/d) / R_sq d = δ_*`;
3. Every single one of the `3 ^ d` cells is **simultaneously strictly exposed**: setting
   `r_J = √(δ_* * R_sq d)` and `x_J = (1 + √d * r_J) • c_{S_J}`, we have
   `‖x_J - c_{S_J}‖² = R_sq d - (1 - ‖c_{S_J}‖²)` AND for **every** nonempty subset
   `T ⊆ Fin d × Fin 3` with `T ≠ S_J`,
   `R_sq T.card - (1 - ‖c_T‖²) < ‖x_J - c_T‖²` **strictly**! -/
theorem orthogonal_triangle_three_pow_half_dim_obstruction
    {d : ℕ} (hd : 2 ≤ d) {δ_star : ℝ} (hδ0 : 0 < δ_star) (hδ_half : δ_star ≤ 1 / 2) :
    let R_d_sq : ℝ := (1 - 1 / (d : ℝ)) / (1 - δ_star)
    let R_sq : ℕ → ℝ := fun m => ((m : ℝ) / (d : ℝ)) ^ (1 / (d : ℝ)) * R_d_sq
    Fintype.card (Fin d → Fin 3) = 3 ^ d ∧
    Function.Injective (@transversalSubset d) ∧
    ∀ J : Fin d → Fin 3,
      let S_J := transversalSubset J
      let c_J := subsetAtomBarycenter S_J
      let r_J := Real.sqrt (δ_star * R_d_sq)
      let x_J := (1 + Real.sqrt (d : ℝ) * r_J) • c_J
      S_J.card = d ∧
      ‖c_J‖ ^ 2 = 1 / (d : ℝ) ∧
      (∀ p ∈ S_J, ‖orthoTriangleAtom d p - c_J‖ ^ 2 = 1 - 1 / (d : ℝ)) ∧
      (1 - (1 - 1 / (d : ℝ)) / R_d_sq = δ_star) ∧
      (‖x_J - c_J‖ ^ 2 = R_sq d - (1 - ‖c_J‖ ^ 2)) ∧
      (∀ T : Finset (Fin d × Fin 3), T.Nonempty → T ≠ S_J →
        R_sq T.card - (1 - ‖subsetAtomBarycenter T‖ ^ 2) <
          ‖x_J - subsetAtomBarycenter T‖ ^ 2) := by
  intro R_d_sq R_sq
  have hd_pos_nat : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have h1md_pos : 0 < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_r
    linarith
  have h1mδ_pos : 0 < 1 - δ_star := by linarith
  have hRd_pos : 0 < R_d_sq := div_pos h1md_pos h1mδ_pos
  have hcard_3d : Fintype.card (Fin d → Fin 3) = 3 ^ d := by simp
  have hinj_emb : ∀ J : Fin d → Fin 3, Function.Injective (fun i : Fin d => (i, J i)) :=
    fun _ i₁ i₂ h => (Prod.mk.inj h).1
  have hinj_trans : Function.Injective (@transversalSubset d) := by
    intro J₁ J₂ heq
    funext i
    have hmem : (i, J₁ i) ∈ transversalSubset J₂ := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.1 hmem with ⟨i', _, hi'⟩
    have hii : i' = i := (Prod.mk.inj hi').1
    subst hii
    exact (Prod.mk.inj hi').2.symm
  refine ⟨hcard_3d, hinj_trans, fun J => ?_⟩
  intro S_J c_J r_J x_J
  have hSJ_card : S_J.card = d := by
    dsimp [S_J, transversalSubset]
    rw [Finset.card_image_of_injective _ (hinj_emb J), Finset.card_univ, Fintype.card_fin]
  -- Inner product of `c_J` with any atom `orthoTriangleAtom d q`:
  -- `1 / d` if `q ∈ S_J` (`q.2 = J q.1`), and `-1 / (2 * d)` if `q ∉ S_J` (`q.2 ≠ J q.1`)!
  have hmem_SJ_iff : ∀ q : Fin d × Fin 3, q ∈ S_J ↔ q.2 = J q.1 := by
    intro ⟨i, j⟩
    simp only [S_J, transversalSubset, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨i', hi', hj'⟩ => by subst hi'; exact hj'.symm, fun h => ⟨i, rfl, h.symm⟩⟩
  have hinner_cJ_atom : ∀ q : Fin d × Fin 3,
      ⟪c_J, orthoTriangleAtom d q⟫_ℝ =
        if q ∈ S_J then 1 / (d : ℝ) else -1 / (2 * (d : ℝ)) := by
    intro q
    have hcJ_def : c_J = ((d : ℝ)⁻¹) • ∑ p ∈ S_J, orthoTriangleAtom d p := by
      dsimp [c_J, subsetAtomBarycenter]; rw [hSJ_card]
    rw [hcJ_def, real_inner_smul_left]
    have hsum_SJ : (∑ p ∈ S_J, orthoTriangleAtom d p) =
        ∑ i : Fin d, orthoTriangleAtom d (i, J i) :=
      Finset.sum_image (fun i₁ _ i₂ _ h => hinj_emb J h)
    rw [hsum_SJ, sum_inner]
    have hsum : (∑ i : Fin d, ⟪orthoTriangleAtom d (i, J i), orthoTriangleAtom d q⟫_ℝ) =
        if q.2 = J q.1 then 1 else -1 / 2 := by
      simp_rw [inner_orthoTriangleAtom]
      rw [Finset.sum_ite_eq' Finset.univ q.1]
      simp only [Finset.mem_univ, ↓reduceIte]
      by_cases h : J q.1 = q.2
      · simp [h]
      · have hne : q.2 ≠ J q.1 := fun he => h he.symm
        simp [h, hne]
    rw [hsum]
    by_cases hq : q ∈ S_J
    · rw [if_pos hq, if_pos ((hmem_SJ_iff q).1 hq)]; ring
    · rw [if_neg hq, if_neg (mt (hmem_SJ_iff q).2 hq)]; ring
  -- Deduce `‖c_J‖² = 1 / d`
  have hcJ_norm_sq : ‖c_J‖ ^ 2 = 1 / (d : ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    have hexp : ⟪c_J, c_J⟫_ℝ = ((d : ℝ)⁻¹) * ∑ p ∈ S_J, ⟪c_J, orthoTriangleAtom d p⟫_ℝ := by
      have h1 : ⟪c_J, ((S_J.card : ℝ)⁻¹) • ∑ p ∈ S_J, orthoTriangleAtom d p⟫_ℝ =
          ((S_J.card : ℝ)⁻¹) * ⟪c_J, ∑ p ∈ S_J, orthoTriangleAtom d p⟫_ℝ :=
        real_inner_smul_right _ _ _
      exact h1.trans (by rw [hSJ_card, inner_sum])
    rw [hexp]
    have hcongr : (∑ p ∈ S_J, ⟪c_J, orthoTriangleAtom d p⟫_ℝ) = ∑ _p ∈ S_J, (1 / (d : ℝ)) :=
      Finset.sum_congr rfl fun p hp => by rw [hinner_cJ_atom p, if_pos hp]
    rw [hcongr, Finset.sum_const, hSJ_card, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  -- Zero radial variance: `∀ p ∈ S_J, ‖p - c_J‖² = 1 - 1 / d`
  have hzero_var : ∀ p ∈ S_J, ‖orthoTriangleAtom d p - c_J‖ ^ 2 = 1 - 1 / (d : ℝ) := by
    intro p hp
    rw [norm_sub_sq_real, norm_sq_orthoTriangleAtom p, hcJ_norm_sq, real_inner_comm,
      hinner_cJ_atom p, if_pos hp]
    ring
  -- Exact collapse `1 - (1 - 1/d) / R_d_sq = δ_*`
  have hcollapse : 1 - (1 - 1 / (d : ℝ)) / R_d_sq = δ_star := by
    dsimp [R_d_sq]
    rw [div_div_eq_mul_div, mul_div_right_comm, div_self h1md_pos.ne', one_mul]
    ring
  -- Check `R_sq d = R_d_sq` and `r_J² = R_d_sq - (1 - 1/d)`
  have hRsq_d : R_sq d = R_d_sq := by
    dsimp [R_sq]
    rw [div_self hd_pos.ne', Real.one_rpow, one_mul]
  have hrJ_pos : 0 < r_J := Real.sqrt_pos.2 (mul_pos hδ0 hRd_pos)
  have hrJ_sq : r_J ^ 2 = R_d_sq - (1 - 1 / (d : ℝ)) := by
    dsimp [r_J]
    rw [Real.sq_sqrt (mul_pos hδ0 hRd_pos).le]
    dsimp [R_d_sq]
    field_simp [h1mδ_pos.ne']
    ring
  -- Tip equality `‖x_J - c_J‖² = r_J² = R_sq d - (1 - ‖c_J‖²)`
  have hxJ_eq : ‖x_J - c_J‖ ^ 2 = R_sq d - (1 - ‖c_J‖ ^ 2) := by
    have hdiff : x_J - c_J = (Real.sqrt (d : ℝ) * r_J) • c_J := by
      dsimp [x_J]; rw [add_smul, one_smul, add_sub_cancel_left]
    rw [hdiff, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), mul_pow,
      Real.sq_sqrt hd_pos.le, hcJ_norm_sq, hRsq_d, ← hrJ_sq]
    field_simp [hd_pos.ne']
  refine ⟨hSJ_card, hcJ_norm_sq, hzero_var, hcollapse, hxJ_eq, ?_⟩
  -- Strict exposure against EVERY nonempty `T ≠ S_J`!
  intro T hT_ne hT_ne_SJ
  set m : ℕ := T.card
  have hm_pos_nat : 1 ≤ m := Finset.one_le_card.2 hT_ne
  have hm_le_3d : m ≤ 3 * d := by
    calc m ≤ (Finset.univ : Finset (Fin d × Fin 3)).card := Finset.card_le_univ T
      _ = 3 * d := by simp [mul_comm]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set c_T := subsetAtomBarycenter T
  set s : ℕ := (T ∩ S_J).card
  -- Key identity for any subset `A` of unit vectors:
  -- `‖x_J - c_A‖² - (R_sq |A| - (1 - ‖c_A‖²)) = ‖x_J‖² + 1 - R_sq |A| - 2 ⟪x_J, c_A⟫`!
  -- Wait: check `‖x - c_A‖² + 1 - ‖c_A‖² = ‖x‖² - 2 ⟪x, c_A⟫ + ‖c_A‖² + 1 - ‖c_A‖² = ‖x‖² + 1 - 2 ⟪x, c_A⟫`!!
  -- YES!! `‖c_A‖²` CANCELS IDENTICALLY!!
  have hlag_id : ∀ (A : Finset (Fin d × Fin 3)),
      ‖x_J - subsetAtomBarycenter A‖ ^ 2 - (R_sq A.card - (1 - ‖subsetAtomBarycenter A‖ ^ 2)) =
        ‖x_J‖ ^ 2 + 1 - R_sq A.card - 2 * ⟪x_J, subsetAtomBarycenter A⟫_ℝ := by
    intro A
    rw [norm_sub_sq_real]
    ring
  -- Since `‖x_J - c_J‖² - (R_sq d - (1 - ‖c_J‖²)) = 0`, subtracting at `A = S_J` gives:
  -- `gap(T) = 2 * ⟪x_J, c_J - c_T⟫_ℝ + (R_sq d - R_sq m)`!!
  have hgap_eq :
      ‖x_J - c_T‖ ^ 2 - (R_sq m - (1 - ‖c_T‖ ^ 2)) =
        2 * (⟪x_J, c_J⟫_ℝ - ⟪x_J, c_T⟫_ℝ) + (R_sq d - R_sq m) := by
    have hT_id := hlag_id T
    have hSJ_id := hlag_id S_J
    have hSJ_zero : ‖x_J - c_J‖ ^ 2 - (R_sq d - (1 - ‖c_J‖ ^ 2)) = 0 :=
      sub_eq_zero.2 hxJ_eq
    dsimp [c_T, m] at hT_id ⊢
    rw [hSJ_card] at hSJ_id
    dsimp [c_J] at hSJ_zero ⊢
    linarith
  -- Compute `⟪c_J, c_T⟫_ℝ` in terms of `s = (T ∩ S_J).card` and `m = T.card`:
  have hinner_cJ_cT : ⟪c_J, c_T⟫_ℝ =
      (1 / (d : ℝ)) * ((3 * (s : ℝ)) / (2 * (m : ℝ)) - 1 / 2) := by
    dsimp [c_T, subsetAtomBarycenter]
    rw [real_inner_smul_right, inner_sum]
    have hsplit : (∑ q ∈ T, ⟪c_J, orthoTriangleAtom d q⟫_ℝ) =
        (∑ q ∈ T ∩ S_J, ⟪c_J, orthoTriangleAtom d q⟫_ℝ) +
        (∑ q ∈ T \ S_J, ⟪c_J, orthoTriangleAtom d q⟫_ℝ) := by
      have hunion : (T ∩ S_J) ∪ (T \ S_J) = T := by
        ext q
        by_cases hq : q ∈ S_J <;> simp
      have hdisj : Disjoint (T ∩ S_J) (T \ S_J) :=
        Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
      conv_lhs => rw [← hunion]
      exact Finset.sum_union hdisj
    rw [hsplit]
    have h1 : (∑ q ∈ T ∩ S_J, ⟪c_J, orthoTriangleAtom d q⟫_ℝ) = (s : ℝ) * (1 / (d : ℝ)) := by
      have hc : (∑ q ∈ T ∩ S_J, ⟪c_J, orthoTriangleAtom d q⟫_ℝ) =
          ∑ _q ∈ T ∩ S_J, (1 / (d : ℝ)) :=
        Finset.sum_congr rfl fun q hq => by rw [hinner_cJ_atom q, if_pos (Finset.mem_inter.1 hq).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ q ∈ T \ S_J, ⟪c_J, orthoTriangleAtom d q⟫_ℝ) =
        ((m : ℝ) - (s : ℝ)) * (-1 / (2 * (d : ℝ))) := by
      have hc : (∑ q ∈ T \ S_J, ⟪c_J, orthoTriangleAtom d q⟫_ℝ) =
          ∑ _q ∈ T \ S_J, (-1 / (2 * (d : ℝ))) :=
        Finset.sum_congr rfl fun q hq => by rw [hinner_cJ_atom q, if_neg (Finset.mem_sdiff.1 hq).2]
      have hcard_diff : ((T \ S_J).card : ℝ) = (m : ℝ) - (s : ℝ) := by
        have hadd := Finset.card_inter_add_card_sdiff T S_J
        dsimp [s, m] at hadd ⊢
        have hadd_r : ((T ∩ S_J).card : ℝ) + ((T \ S_J).card : ℝ) = (T.card : ℝ) := by
          exact_mod_cast hadd
        linarith
      rw [hc, Finset.sum_const, nsmul_eq_mul, hcard_diff]
    rw [h1, h2]
    dsimp [m]
    field_simp [hm_pos.ne', hd_pos.ne']
    ring
  set β : ℝ := 1 + Real.sqrt (d : ℝ) * r_J
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have h2inner_diff : 2 * (⟪x_J, c_J⟫_ℝ - ⟪x_J, c_T⟫_ℝ) =
      (3 * β / (d : ℝ)) * (1 - (s : ℝ) / (m : ℝ)) := by
    dsimp [x_J]
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hcJ_norm_sq, hinner_cJ_cT]
    field_simp [hd_pos.ne', hm_pos.ne']
    ring
  suffices hpos_gap : 0 < ‖x_J - c_T‖ ^ 2 - (R_sq m - (1 - ‖c_T‖ ^ 2)) by linarith
  rw [hgap_eq, h2inner_diff, hRsq_d]
  have hs_le_m : s ≤ m := Finset.card_le_card Finset.inter_subset_left
  have hs_le_d : s ≤ d := hSJ_card ▸ Finset.card_le_card Finset.inter_subset_right
  by_cases hmd : m ≤ d
  · -- `1 ≤ m ≤ d`: note `(m / d) ^ (1 / d) ≤ 1`, so `R_d_sq - R_sq m ≥ 0`
    have hrat_le1 : ((m : ℝ) / (d : ℝ)) ^ (1 / (d : ℝ)) ≤ 1 :=
      Real.rpow_le_one (by positivity)
        ((div_le_one hd_pos).2 (by exact_mod_cast hmd)) (by positivity)
    have hR_diff_nn : 0 ≤ R_d_sq - R_sq m := by
      dsimp [R_sq]; nlinarith
    by_cases hsm : s = m
    · -- `s = m`: `T ⊆ S_J`, and since `T ≠ S_J`, `m < d` strictly!
      have hm_lt_d : m < d := by
        by_contra hge
        have hmeqd : m = d := by omega
        have hinter_eq : T ∩ S_J = T :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hT_sub_SJ : T ⊆ S_J := hinter_eq ▸ Finset.inter_subset_right
        have hT_eq_SJ : T = S_J :=
          Finset.eq_of_subset_of_card_le hT_sub_SJ (by rw [hSJ_card]; omega)
        exact hT_ne_SJ hT_eq_SJ
      have hrat_lt1 : ((m : ℝ) / (d : ℝ)) ^ (1 / (d : ℝ)) < 1 :=
        Real.rpow_lt_one (by positivity)
          ((div_lt_one hd_pos).2 (by exact_mod_cast hm_lt_d)) (by positivity)
      have hR_diff_pos : 0 < R_d_sq - R_sq m := by dsimp [R_sq]; nlinarith
      have h1_nn : 0 ≤ (3 * β / (d : ℝ)) * (1 - (s : ℝ) / (m : ℝ)) := by
        rw [hsm, div_self hm_pos.ne', sub_self, mul_zero]
      linarith
    · -- `s < m`: `1 - s / m > 0`
      have hslt : (s : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : s < m)
      have h1ms_pos : 0 < 1 - (s : ℝ) / (m : ℝ) := sub_pos.2 ((div_lt_one hm_pos).2 hslt)
      have hterm1_pos : 0 < (3 * β / (d : ℝ)) * (1 - (s : ℝ) / (m : ℝ)) := by positivity
      linarith
  · -- `d < m ≤ 3 * d`: set `t = m / d ∈ (1, 3]`, use Bernoulli `(1 + (t - 1)/d)^d ≥ t` -> `t^{1/d} - 1 ≤ (t - 1)/d`!
    push_neg at hmd
    set t : ℝ := (m : ℝ) / (d : ℝ)
    have ht_gt1 : 1 < t := (one_lt_div hd_pos).2 (by exact_mod_cast hmd)
    have ht_pos : 0 < t := by linarith
    have ht_le3 : t ≤ 3 := by
      dsimp [t]; rw [div_le_iff₀ hd_pos]
      exact_mod_cast hm_le_3d
    -- Concavity / Bernoulli bound: `t ^ (1 / d) ≤ 1 + (t - 1) / d`
    have hrpow_le_lin : t ^ (1 / (d : ℝ)) ≤ 1 + (t - 1) / (d : ℝ) := by
      have hbern : t ≤ (1 + (t - 1) / (d : ℝ)) ^ d := by
        have hstep := one_add_mul_le_pow (show -2 ≤ (t - 1) / (d : ℝ) by
          have : 0 ≤ (t - 1) / (d : ℝ) := by positivity
          linarith) d
        have hmul : (d : ℝ) * ((t - 1) / (d : ℝ)) = t - 1 := by field_simp [hd_pos.ne']
        linarith
      calc t ^ (1 / (d : ℝ))
          ≤ ((1 + (t - 1) / (d : ℝ)) ^ d) ^ (1 / (d : ℝ)) :=
            Real.rpow_le_rpow ht_pos.le hbern (by positivity)
        _ = 1 + (t - 1) / (d : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    -- Also `s ≤ d` implies `1 - s / m ≥ 1 - d / m = (t - 1) / t`, and since `t ≤ 3`, `(3 / t) ≥ 1`!
    have h1ms_lb : (t - 1) / t ≤ 1 - (s : ℝ) / (m : ℝ) := by
      have hsd : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs_le_d
      have h1 : (s : ℝ) / (m : ℝ) ≤ (d : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hsd hm_pos.le
      have h2 : 1 - (d : ℝ) / (m : ℝ) = (t - 1) / t := by
        dsimp [t]; field_simp [hd_pos.ne', hm_pos.ne']
      linarith
    have hterm1_lb : ((t - 1) / (d : ℝ)) * β ≤
        (3 * β / (d : ℝ)) * (1 - (s : ℝ) / (m : ℝ)) := by
      have h3t : 1 ≤ 3 / t := (one_le_div ht_pos).2 ht_le3
      calc ((t - 1) / (d : ℝ)) * β
          ≤ ((t - 1) / (d : ℝ)) * β * (3 / t) :=
            le_mul_of_one_le_right (by positivity) h3t
        _ = (3 * β / (d : ℝ)) * ((t - 1) / t) := by field_simp [hd_pos.ne', ht_pos.ne']
        _ ≤ (3 * β / (d : ℝ)) * (1 - (s : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1ms_lb (by positivity)
    have hR_ub : R_sq m - R_d_sq ≤ ((t - 1) / (d : ℝ)) * R_d_sq := by
      dsimp [R_sq]
      have h1 : t ^ (1 / (d : ℝ)) - 1 ≤ (t - 1) / (d : ℝ) := by linarith
      calc t ^ (1 / (d : ℝ)) * R_d_sq - R_d_sq
          = (t ^ (1 / (d : ℝ)) - 1) * R_d_sq := by ring
        _ ≤ ((t - 1) / (d : ℝ)) * R_d_sq := mul_le_mul_of_nonneg_right h1 hRd_pos.le
    -- It remains only to check `R_d_sq < β = 1 + √d * √(δ_* * R_d_sq)`!
    have hRd_lt_β : R_d_sq < β := by
      dsimp [β, r_J]
      by_cases hδ_small : δ_star ≤ 1 / (d : ℝ)
      · have hRd_le1 : R_d_sq ≤ 1 := by
          dsimp [R_d_sq]; rw [div_le_one h1mδ_pos]; linarith
        have hpos_rad : 0 < Real.sqrt (d : ℝ) * Real.sqrt (δ_star * R_d_sq) := by positivity
        linarith
      · push_neg at hδ_small
        have hdδ_gt1 : 1 < (d : ℝ) * δ_star := by
          have hmul := mul_lt_mul_of_pos_left hδ_small hd_pos
          rwa [mul_one_div_cancel hd_pos.ne'] at hmul
        have hprod_sqrt : Real.sqrt (d : ℝ) * Real.sqrt (δ_star * R_d_sq) =
            Real.sqrt (((d : ℝ) * δ_star) * R_d_sq) := by
          rw [← Real.sqrt_mul hd_pos.le, mul_assoc]
        rw [hprod_sqrt]
        have hRd_lt2 : R_d_sq < 2 := by
          dsimp [R_d_sq]
          rw [div_lt_iff₀ h1mδ_pos]
          have : 0 < 1 / (d : ℝ) := by positivity
          linarith
        have hgt_Rd : Real.sqrt R_d_sq < Real.sqrt (((d : ℝ) * δ_star) * R_d_sq) :=
          Real.sqrt_lt_sqrt hRd_pos.le (lt_mul_of_one_lt_left hRd_pos hdδ_gt1)
        -- Since `R_d_sq < 2`, `(R_d_sq - 1) ≤ |R_d_sq - 1|`: if `R_d_sq ≤ 1` trivial, if `1 < R_d_sq < 2` then `R_d_sq - 1 < 1 < √R_d_sq`!
        by_cases h1 : R_d_sq ≤ 1
        · have : 0 < Real.sqrt R_d_sq := Real.sqrt_pos.2 hRd_pos
          linarith
        · push_neg at h1
          have hsq_gt1 : 1 < Real.sqrt R_d_sq := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h1
          linarith
    have ht1_pos : 0 < (t - 1) / (d : ℝ) := by positivity
    have hstrict_prod : 0 < ((t - 1) / (d : ℝ)) * (β - R_d_sq) :=
      mul_pos ht1_pos (sub_pos.2 hRd_lt_β)
    linarith

/-! ## 2B. `3^{n/2}` Reversible Brownian-Bridge (`Q_Rota`) Exterior Concentration Ratio -/

/-- Exact normalized exterior `L²(B(0, R_κ)ᶜ)` energy of the common-endpoint reversible Brownian
bridge (`Q_Rota`) on a single atom `ν = m δ₀`:
`rotaBridgeRatio n = (2 * Γ(n + 1) / (3 * 2 ^ n * Γ(n / 2 + 1) ^ 2)) * 3 ^ (n / 2)`. -/
noncomputable def rotaBridgeRatio (n : ℕ) : ℝ :=
  ((2 * Real.Gamma ((n : ℝ) + 1)) / (3 * (2 : ℝ) ^ n * (Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2)) *
    (3 : ℝ) ^ ((n : ℝ) / 2)

/-- **Exact `π^n` Cancellation, `1 / (n + 1)` Gamma Ratio Bound, & `3^{n/2}` Divergence (`Q_Rota`):**
1. (*Exact radial-integral × `ω_n²` simplification:*) For every `n ≥ 1`,
   `((2 * Γ(n + 1) / 3) * (3 / (4 * π²)) ^ (n / 2)) * (omega_n n) ^ 2 = rotaBridgeRatio n`;
2. (*Universal Gamma central-binomial lower bound across all `n ≥ 1`:*)
   `1 / ((n: ℝ) + 1) ≤ Γ(n + 1) / (2 ^ n * Γ(n / 2 + 1) ^ 2)`, and hence
   `(2 / (3 * ((n: ℝ) + 1))) * 3 ^ ((n: ℝ) / 2) ≤ rotaBridgeRatio n`;
3. (*Exponential divergence as `n → ∞`:*) `Tendsto rotaBridgeRatio atTop atTop`. -/
theorem rota_brownian_bridge_three_pow_half_dim_obstruction :
    (∀ n : ℕ, 1 ≤ n →
      ((2 * Real.Gamma ((n : ℝ) + 1) / 3) * (3 / (4 * Real.pi ^ 2)) ^ ((n : ℝ) / 2)) *
          (omega_n n) ^ 2 =
        rotaBridgeRatio n) ∧
    (∀ n : ℕ, 1 ≤ n →
      (2 / (3 * ((n : ℝ) + 1))) * (3 : ℝ) ^ ((n : ℝ) / 2) ≤ rotaBridgeRatio n) ∧
    Tendsto rotaBridgeRatio atTop atTop := by
  -- Part 1: Exact `π^n` cancellation with `(omega_n n) ^ 2 = π^n / Γ(n/2 + 1)²`
  have hpart1 : ∀ n : ℕ, 1 ≤ n →
      ((2 * Real.Gamma ((n : ℝ) + 1) / 3) * (3 / (4 * Real.pi ^ 2)) ^ ((n : ℝ) / 2)) *
          (omega_n n) ^ 2 =
        rotaBridgeRatio n := by
    intro n _
    unfold omega_n rotaBridgeRatio
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hpow_omega : (√π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2 =
        Real.pi ^ n / (Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2 := by
      rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hpi_pos.le]
    have hpow_34 : (3 / (4 * Real.pi ^ 2)) ^ ((n : ℝ) / 2) =
        (3 : ℝ) ^ ((n : ℝ) / 2) / ((2 : ℝ) ^ n * Real.pi ^ n) := by
      rw [Real.div_rpow (by norm_num) (by positivity)]
      congr 1
      have h4pi : (4 * Real.pi ^ 2) ^ ((n : ℝ) / 2) =
          ((2 * Real.pi) ^ 2) ^ ((n : ℝ) / 2) := by congr 1; ring
      have hexp_n : ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by push_cast; ring
      rw [h4pi, ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity),
        hexp_n, Real.rpow_natCast, mul_pow]
    rw [hpow_omega, hpow_34]
    have hp_ne : Real.pi ^ n ≠ 0 := (pow_pos hpi_pos n).ne'
    have h2_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hp_ne, h2_ne, hG_pos.ne']
  -- Part 2: Two-step induction for `1 / (n + 1) ≤ Γ(n + 1) / (2 ^ n * Γ(n/2 + 1)²)`
  have hGamma_two : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hGamma_lb : ∀ m : ℕ, 1 ≤ m →
      1 / ((m : ℝ) + 1) ≤
        Real.Gamma ((m : ℝ) + 1) / ((2 : ℝ) ^ m * (Real.Gamma ((m : ℝ) / 2 + 1)) ^ 2) := by
    let R_gam : ℕ → ℝ := fun m =>
      Real.Gamma ((m : ℝ) + 1) / ((2 : ℝ) ^ m * (Real.Gamma ((m : ℝ) / 2 + 1)) ^ 2)
    have hR1 : 1 / ((1 : ℝ) + 1) ≤ R_gam 1 := by
      dsimp [R_gam]
      push_cast
      rw [show (1 : ℝ) + 1 = 2 by norm_num, hGamma_two,
        show (1 : ℝ) / 2 + 1 = 1 / 2 + 1 by rfl, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      have hsq_pi : (1 / 2 * Real.sqrt Real.pi) ^ 2 = Real.pi / 4 := by
        rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
      rw [hsq_pi]
      have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hR2 : 1 / ((2 : ℝ) + 1) ≤ R_gam 2 := by
      dsimp [R_gam]
      push_cast
      rw [show (2 : ℝ) + 1 = 2 + 1 by rfl, Real.Gamma_add_one (by norm_num), hGamma_two,
        show (2 : ℝ) / 2 + 1 = 2 by norm_num, hGamma_two]
      norm_num
    have hR_step : ∀ m : ℕ, 1 ≤ m →
        R_gam (m + 2) = R_gam m * (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
      intro m _
      dsimp [R_gam]
      have hg_top : Real.Gamma (((m + 2 : ℕ) : ℝ) + 1) =
          (((m : ℝ) + 1) + 1) * (((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1)) := by
        have hm1 : ((m + 2 : ℕ) : ℝ) + 1 = (((m : ℝ) + 1) + 1) + 1 := by push_cast; ring
        rw [hm1, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
      have hg_bot : Real.Gamma (((m + 2 : ℕ) : ℝ) / 2 + 1) =
          ((m : ℝ) / 2 + 1) * Real.Gamma ((m : ℝ) / 2 + 1) := by
        have hm2 : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
        rw [hm2, Real.Gamma_add_one (by positivity)]
      rw [hg_top, hg_bot, pow_add]
      have hG : Real.Gamma ((m : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hG, h2m, hm2_ne]
      ring
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    clear hm
    change 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ R_gam (k + 1)
    induction k using Nat.twoStepInduction with
    | zero => simpa using hR1
    | one => simpa using hR2
    | more k ih _ =>
      have hstep := hR_step (k + 1) (by omega)
      rw [show k + 1 + 2 = k + 2 + 1 by omega] at hstep
      rw [hstep]
      calc 1 / (((k + 2 + 1 : ℕ) : ℝ) + 1)
          ≤ 1 / (((k + 1 : ℕ) : ℝ) + 2) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            push_cast; linarith
        _ = (1 / (((k + 1 : ℕ) : ℝ) + 1)) * ((((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 2)) := by
            field_simp [show ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 by positivity]
        _ ≤ R_gam (k + 1) * ((((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
  have hpart2 : ∀ n : ℕ, 1 ≤ n →
      (2 / (3 * ((n : ℝ) + 1))) * (3 : ℝ) ^ ((n : ℝ) / 2) ≤ rotaBridgeRatio n := by
    intro n hn
    unfold rotaBridgeRatio
    have hlb := hGamma_lb n hn
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    calc (2 / (3 * ((n : ℝ) + 1))) * (3 : ℝ) ^ ((n : ℝ) / 2)
        = (2 / 3 : ℝ) * (1 / ((n : ℝ) + 1)) * (3 : ℝ) ^ ((n : ℝ) / 2) := by
            field_simp [hn1_ne]
      _ ≤ (2 / 3 : ℝ) *
            (Real.Gamma ((n : ℝ) + 1) / ((2 : ℝ) ^ n * (Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2)) *
            (3 : ℝ) ^ ((n : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlb (by norm_num)) (by positivity)
      _ = ((2 * Real.Gamma ((n : ℝ) + 1)) /
            (3 * (2 : ℝ) ^ n * (Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2)) *
            (3 : ℝ) ^ ((n : ℝ) / 2) := by
          have hG2 : (Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (Real.Gamma_pos_of_pos (by positivity)).ne'
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [hG2, h2n]
  refine ⟨hpart1, hpart2, ?_⟩
  -- Part 3: Exponential divergence `(2 / (3 * (n + 1))) * (√3)^n → +∞` via `tendsto_pow_const_div_const_pow_of_one_lt`!
  -- Even simpler & completely elementary: `(√3 - 1) > 0.7`, and by `one_add_mul_le_pow`,
  -- `(√3)^n = (1 + δ)^(2 * ⌊n/2⌋)...`: actually `3 ^ (n / 2) = (√3) ^ n`, and for `n ≥ 2`,
  -- `(√3) ^ n = (1 + (√3 - 1)) ^ n ≥ 1 + n * (n - 1) / 2 * (√3 - 1)^2` (`quadratic > linear`)!!
  -- Look how elementary `(1 + a) ^ n ≥ (n - 1)`? Just prove `∀ k: ℕ, 1 + (k: ℝ) * (k - 1) / 2 * a ^ 2 ≤ (1 + a) ^ k` by 6-line induction on `k`!!
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set a : ℝ := Real.sqrt 3 - 1
  have ha_pos : 0 < a := by
    dsimp [a]
    have : (1 : ℝ) < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hbinom2 : ∀ k : ℕ,
      1 + (k : ℝ) * a + ((k : ℝ) * ((k : ℝ) - 1) / 2) * a ^ 2 ≤ (1 + a) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_prod_nn : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        rcases k with _ | k'
        · simp
        · push_cast
          have hk' : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
          nlinarith
      have hextra : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * a ^ 3 :=
        mul_nonneg (div_nonneg hk_prod_nn (by norm_num)) (pow_pos ha_pos 3).le
      rw [pow_succ (1 + a) k]
      push_cast
      have hmul := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + a)
      have hexpand :
          (1 + (k : ℝ) * a + ((k : ℝ) * ((k : ℝ) - 1) / 2) * a ^ 2) * (1 + a) =
            (1 + ((k : ℝ) + 1) * a + (((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) / 2) * a ^ 2) +
              ((k : ℝ) * ((k : ℝ) - 1) / 2) * a ^ 3 := by ring
      linarith
  -- Choose `N` large enough so `(2 / 3) * ((N - 1) / 4) * a^2 ≥ max 1 M`
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 4 ((6 * max 1 M) / a ^ 2 + 2))
  refine ⟨N, fun n hn => ?_⟩
  have hn4 : (4 : ℝ) ≤ n := by
    have : (4 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow3 : (1 + a) ^ n = (3 : ℝ) ^ ((n : ℝ) / 2) := by
    have h1a : 1 + a = Real.sqrt 3 := by dsimp [a]; ring
    rw [h1a, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hquad_lb : (((n : ℝ) + 1) * (((n : ℝ) - 2) / 4)) * a ^ 2 ≤ (3 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← hpow3]
    have hb := hbinom2 n
    -- Check `(n + 1) * (n - 2) / 4 ≤ n * (n - 1) / 2` for `n ≥ 4`: `2 n^2 - 2 n - (n^2 - n - 2) = n^2 - n + 2 ≥ 0`!
    have hpoly : ((n : ℝ) + 1) * (((n : ℝ) - 2) / 4) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
    have h1 : (((n : ℝ) + 1) * (((n : ℝ) - 2) / 4)) * a ^ 2 ≤
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 2 :=
      mul_le_mul_of_nonneg_right hpoly (sq_nonneg a)
    have hna : 0 ≤ (n : ℝ) * a := by positivity
    linarith
  have hN_bound : (6 * max 1 M) / a ^ 2 + 2 < (n : ℝ) := by
    have : (6 * max 1 M) / a ^ 2 + 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hM_le : M ≤ (2 / (3 * ((n : ℝ) + 1))) * (3 : ℝ) ^ ((n : ℝ) / 2) := by
    calc M ≤ max 1 M := le_max_right 1 M
      _ ≤ (1 / 6 : ℝ) * ((n : ℝ) - 2) * a ^ 2 := by
          have := (div_lt_iff₀ (sq_pos_of_pos ha_pos)).1 (by linarith : (6 * max 1 M) / a ^ 2 < (n : ℝ) - 2)
          linarith
      _ = (2 / (3 * ((n : ℝ) + 1))) * ((((n : ℝ) + 1) * (((n : ℝ) - 2) / 4)) * a ^ 2) := by
          field_simp [show (n : ℝ) + 1 ≠ 0 by linarith]
          ring
      _ ≤ (2 / (3 * ((n : ℝ) + 1))) * (3 : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hquad_lb (by positivity)
  have hn1_nat : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  exact hM_le.trans (hpart2 n hn1_nat)

/-! ## 3. `(3√3 / 4)^n` Two-Ball Curvature-vs.-Flatness Symmetric Crowding Blowup -/

/-- **Parallelogram Unit-Ball Intersection Volume Bound (`All n ≥ 1`):**
For every `n ≥ 1` and all `y, z: EuclideanSpace ℝ (Fin n)` with `‖y - z‖ < 2`,
1. `Metric.ball y 1 ∩ Metric.ball z 1 ⊆ Metric.ball ((1 / 2: ℝ) • (y + z)) (Real.sqrt (1 - ‖y - z‖ ^ 2 / 4))`,
2. `volume (Metric.ball y 1 ∩ Metric.ball z 1) ≤ ENNReal.ofReal ((1 - ‖y - z‖ ^ 2 / 4) ^ ((n: ℝ) / 2)) * volume (Metric.ball (0: EuclideanSpace ℝ (Fin n)) 1)`. -/
theorem unit_ball_inter_volume_parallelogram_bound {n : ℕ} (hn : 1 ≤ n)
    (y z : EuclideanSpace ℝ (Fin n)) (hyz : ‖y - z‖ < 2) :
    let m_pt := (1 / 2 : ℝ) • (y + z)
    let ρ := Real.sqrt (1 - ‖y - z‖ ^ 2 / 4)
    Metric.ball y 1 ∩ Metric.ball z 1 ⊆ Metric.ball m_pt ρ ∧
      volume (Metric.ball y 1 ∩ Metric.ball z 1) ≤
        ENNReal.ofReal ((1 - ‖y - z‖ ^ 2 / 4) ^ ((n : ℝ) / 2)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  intro m_pt ρ
  have hn0 : 0 < n := by omega
  have h1m_pos : 0 < 1 - ‖y - z‖ ^ 2 / 4 := by
    have hsq : ‖y - z‖ ^ 2 < 4 := by
      calc ‖y - z‖ ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hyz (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    linarith
  have hρ_pos : 0 < ρ := Real.sqrt_pos.2 h1m_pos
  have hsub : Metric.ball y 1 ∩ Metric.ball z 1 ⊆ Metric.ball m_pt ρ := by
    intro w ⟨hwy, hwz⟩
    rw [Metric.mem_ball, dist_eq_norm] at hwy hwz ⊢
    -- Parallelogram identity on `(w - y)` and `(w - z)`:
    -- `‖(w - y) + (w - z)‖² + ‖(w - y) - (w - z)‖² = 2 ‖w - y‖² + 2 ‖w - z‖² < 4`!
    have hsum_vec : (w - y) + (w - z) = (2 : ℝ) • (w - m_pt) := by
      dsimp [m_pt]
      rw [smul_sub, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, two_smul]
      abel
    have hdiff_vec : (w - y) - (w - z) = z - y := by abel
    have hpar := parallelogram_law_with_norm ℝ (w - y) (w - z)
    -- `parallelogram_law_with_norm`: `‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖)`
    have hwy2 : ‖w - y‖ * ‖w - y‖ < 1 := by nlinarith [norm_nonneg (w - y)]
    have hwz2 : ‖w - z‖ * ‖w - z‖ < 1 := by nlinarith [norm_nonneg (w - z)]
    have hsum_norm : ‖(w - y) + (w - z)‖ = 2 * ‖w - m_pt‖ := by
      rw [hsum_vec, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hdiff_norm : ‖(w - y) - (w - z)‖ = ‖y - z‖ := by
      rw [hdiff_vec, norm_sub_rev]
    rw [hsum_norm, hdiff_norm] at hpar
    have hwm_sq : ‖w - m_pt‖ ^ 2 < ρ ^ 2 := by
      dsimp [ρ]; rw [Real.sq_sqrt h1m_pos.le]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hρ_pos.le hwm_sq
  refine ⟨hsub, ?_⟩
  have hvol_ρ : volume (Metric.ball m_pt ρ) =
      ENNReal.ofReal ((1 - ‖y - z‖ ^ 2 / 4) ^ ((n : ℝ) / 2)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have hv1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
        ENNReal.ofReal (omega_n n) := by
      rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
        show (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal =
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) from rfl,
        volume_real_ball_eq_omega_n hn0 0 one_pos, one_pow, mul_one]
    have hvρ : volume (Metric.ball m_pt ρ) = ENNReal.ofReal (omega_n n * ρ ^ n) := by
      rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
        show (volume (Metric.ball m_pt ρ)).toReal = volume.real (Metric.ball m_pt ρ) from rfl,
        volume_real_ball_eq_omega_n hn0 m_pt hρ_pos]
    rw [hvρ, hv1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow_ρ : ρ ^ n = (1 - ‖y - z‖ ^ 2 / 4) ^ ((n : ℝ) / 2) := by
      dsimp [ρ]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1m_pos.le]
      congr 1; ring
    rw [hpow_ρ, mul_comm]
  exact (measure_mono hsub).trans_eq hvol_ρ

/-- **Exact Spherical Sagitta Cubic Bound & `(3√3 / 4)^n` Symmetric Crowding Blowup:**
1. (*Exact cubic maximum on `[-1, 1]`:*) For all `z₁ ∈ [-1, 1]`,
   `(1 / 2: ℝ) * (1 - z₁) * (1 + z₁) ^ 2 ≤ 16 / 27` (`with equality iff z₁ = 1 / 3`), where
   `16 / 27 = (4 / (3 * √3)) ^ 2` and `1.299 < 3 * √3 / 4`;
2. (*Exponential divergence `(3√3 / 4)^n / n^{3/2} → +∞`:*)
   `Tendsto (fun n: ℕ => ((3 * Real.sqrt 3 / 4) ^ n) / ((n: ℝ) ^ (3 / 2: ℝ))) atTop atTop`,
   so for every constant `C₀ > 0`, the inverse-crowding two-ball `T_r T_r*` lower bound
   `C₀ * ((3 * √3 / 4) ^ n / n ^ (3 / 2))` diverges to `+∞` as `n → ∞`. -/
theorem spherical_sagitta_three_sqrt_three_div_four_obstruction :
    (∀ z₁ ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 2 : ℝ) * (1 - z₁) * (1 + z₁) ^ 2 ≤ 16 / 27) ∧
    ((1 / 2 : ℝ) * (1 - (1 / 3 : ℝ)) * (1 + (1 / 3 : ℝ)) ^ 2 = 16 / 27) ∧
    ((4 / (3 * Real.sqrt 3)) ^ 2 = (16 / 27 : ℝ)) ∧
    ((1.299 : ℝ) < 3 * Real.sqrt 3 / 4) ∧
    Tendsto (fun n : ℕ => ((3 * Real.sqrt 3 / 4) ^ n) / ((n : ℝ) ^ (3 / 2 : ℝ))) atTop atTop := by
  have hcubic : ∀ z₁ ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 2 : ℝ) * (1 - z₁) * (1 + z₁) ^ 2 ≤ 16 / 27 := by
    intro z₁ hz₁
    -- Exact factorization: `16/27 - (1/2)*(1 - z₁)*(1 + z₁)² = (3 z₁ - 1)² * (3 z₁ + 5) / 54 ≥ 0`!
    have hident : (16 / 27 : ℝ) - (1 / 2 : ℝ) * (1 - z₁) * (1 + z₁) ^ 2 =
        (3 * z₁ - 1) ^ 2 * (3 * z₁ + 5) / 54 := by ring
    have hnn : 0 ≤ (3 * z₁ - 1) ^ 2 * (3 * z₁ + 5) / 54 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hz₁.1])) (by norm_num)
    linarith
  have hsat : (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ)) * (1 + (1 / 3 : ℝ)) ^ 2 = 16 / 27 := by norm_num
  have hbase_sq : (4 / (3 * Real.sqrt 3)) ^ 2 = (16 / 27 : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hbase_gt : (1.299 : ℝ) < 3 * Real.sqrt 3 / 4 := by
    rw [lt_div_iff₀ (by norm_num)]
    have h1 : (4 * 1.299 / 3 : ℝ) ^ 2 < 3 := by norm_num
    have h2 : (4 * 1.299 / 3 : ℝ) < Real.sqrt 3 :=
      (Real.lt_sqrt (by norm_num)).2 h1
    linarith
  refine ⟨hcubic, hsat, hbase_sq, hbase_gt, ?_⟩
  -- Cubic binomial lower bound `(1 + b)^n ≥ (n * (n - 1) * (n - 2) / 6) * b^3` (`b = 3√3/4 - 1 > 0.299`)
  -- dominates `n^(3/2) ≤ n^2` (`with ratio ~ n * b^3 / 6 → +∞`)!
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set b : ℝ := 3 * Real.sqrt 3 / 4 - 1
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hbinom3 : ∀ k : ℕ,
      1 + (k : ℝ) * b + ((k : ℝ) * ((k : ℝ) - 1) / 2) * b ^ 2 +
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6) * b ^ 3 ≤ (1 + b) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_prod_nn : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
        rcases k with _ | k₁
        · simp
        · rcases k₁ with _ | k₂
          · simp
          · push_cast
            have hk₂ : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
            have hfac : ((k₂ : ℝ) + 1 + 1) * (((k₂ : ℝ) + 1 + 1) - 1) *
                (((k₂ : ℝ) + 1 + 1) - 2) =
                ((k₂ : ℝ) + 2) * ((k₂ : ℝ) + 1) * (k₂ : ℝ) := by ring
            rw [hfac]
            positivity
      have hextra : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6) * b ^ 4 :=
        mul_nonneg (div_nonneg hk_prod_nn (by norm_num)) (pow_pos hb_pos 4).le
      rw [pow_succ (1 + b) k]
      push_cast
      have hmul := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + b)
      have hexpand :
          (1 + (k : ℝ) * b + ((k : ℝ) * ((k : ℝ) - 1) / 2) * b ^ 2 +
              ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6) * b ^ 3) * (1 + b) =
            (1 + ((k : ℝ) + 1) * b + (((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) / 2) * b ^ 2 +
              (((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) * (((k : ℝ) + 1) - 2) / 6) * b ^ 3) +
              ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6) * b ^ 4 := by ring
      linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 6 ((48 * max 1 M) / b ^ 3))
  refine ⟨N, fun n hn => ?_⟩
  have hn6 : (6 : ℝ) ≤ n := by
    have : (6 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1b : 1 + b = 3 * Real.sqrt 3 / 4 := by dsimp [b]; ring
  -- For `n ≥ 6`: `n - 1 ≥ n / 2` and `n - 2 ≥ n / 2`, so `n(n-1)(n-2)/6 ≥ n^3 / 24`,
  -- and `n ^ (3 / 2) ≤ n ^ 2`, so `(1 + b)^n / n^(3/2) ≥ (n^3 / 24 * b^3) / n^2 = (n / 24) * b^3`!
  have hpow_lb : ((n : ℝ) ^ 3 / 24) * b ^ 3 ≤ (3 * Real.sqrt 3 / 4) ^ n := by
    rw [← h1b]
    have hb3 := hbinom3 n
    have hn1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
    have hn2 : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by linarith
    have hprod_n : (n : ℝ) ^ 3 / 24 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
      have hp1 : ((n : ℝ) / 2) * ((n : ℝ) / 2) ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
        mul_le_mul hn1 hn2 (by positivity) (by linarith)
      have hp2 : (n : ℝ) * (((n : ℝ) / 2) * ((n : ℝ) / 2)) ≤
          (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left hp1 hn_pos.le
      linarith
    have hterm_le : ((n : ℝ) ^ 3 / 24) * b ^ 3 ≤
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) * b ^ 3 :=
      mul_le_mul_of_nonneg_right hprod_n (by positivity)
    have hnn1 : 0 ≤ (n : ℝ) * b := by positivity
    have hnn2 : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * b ^ 2 := by
      exact mul_nonneg (div_nonneg (mul_nonneg hn_pos.le (by linarith)) (by norm_num)) (sq_nonneg b)
    linarith
  have hrpow_le_sq : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hN_M : (48 * max 1 M) / b ^ 3 < (n : ℝ) := by
    have : (48 * max 1 M) / b ^ 3 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc M ≤ max 1 M := le_max_right 1 M
    _ ≤ ((n : ℝ) / 24) * b ^ 3 := by
        have hm1 : (1 : ℝ) ≤ max 1 M := le_max_left 1 M
        have hnb : 48 * max 1 M < (n : ℝ) * b ^ 3 := (div_lt_iff₀ (pow_pos hb_pos 3)).1 hN_M
        have hrew : ((n : ℝ) / 24) * b ^ 3 = ((n : ℝ) * b ^ 3) / 24 := by ring
        rw [hrew]
        linarith
    _ = (((n : ℝ) ^ 3 / 24) * b ^ 3) / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']
    _ ≤ ((3 * Real.sqrt 3 / 4) ^ n) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hpow_lb (by positivity)
    _ ≤ ((3 * Real.sqrt 3 / 4) ^ n) / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
        have hpos_rpow : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
        have hpos_num : 0 ≤ (3 * Real.sqrt 3 / 4) ^ n := by positivity
        exact div_le_div_of_nonneg_left hpos_num hpos_rpow hrpow_le_sq

end EuclideanMaximal
