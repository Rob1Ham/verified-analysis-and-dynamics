/-
# High-Dimensional Radial Total Variation Asymptotics of the Euclidean Heat Maximal Operator

This module proves the core special-function, coarea/layer-cake, modified-Bessel ratio, Olver
saddle-phase, and signed radial bounded-variation theorems governing the Euclidean Gaussian heat
maximal operator `ℋ_* f(x) = sup_{t > 0} |(e^{tΔ} f)(x)|`:

1. **Exact Gauss-Lemniscate Constant and Improper Integral on `(1, ∞)`:**
   Unconditional evaluation of `∫ r in Ioi 1, 1 / √(r^4 - 1) = Γ(1/4)² / (4 √(2π))` and
   `(1 / √π) * ∫ r in Ioi 1, 1 / √(r^4 - 1) = gaussLemniscateConst`
   (`= Γ(1/4)² / (4 π √2)`), via the antitone substitution `w = r^{-4}`, Euler's Beta integral at
   `(1/4, 1/2)`, `Γ(1/2) = √π`, and Euler's reflection formula `Γ(1/4) Γ(3/4) = π √2`.
2. **Radial Coarea Layer-Cake and Improper Integration-by-Parts Identities:**
   Unconditional radial integration-by-parts identity on `[a, b]` and `[1 + ε, M]`, passage
   `ε ↓ 0` (`g(1 + ε) → 1/2`) and `M → ∞` (`M^{d-1} g(M) → 0`) to
   `1 + (d - 1) ∫_{(1,∞)} r^{d-2} g(r) dr = 1/2 + ∫_{(1,∞)} r^{d-1} (-g'(r)) dr`, and both
   `ENNReal` Tonelli and Bochner Fubini layer-cake identities on `(1, ∞) × (0, 1/2)`.
3. **Amos Modified-Bessel Ratio Sandwich and Unconditional Spherical Funk-Hecke Analysis:**
   Unconditional Riccati + three-term recurrence proof of Amos's two-sided Bessel-ratio sandwich
   and maximizer-time bounds `(r^2 - 1) / (2d) < t_* < (r^2 - 1) / (2(d - 1))`, discharged without
   external hypotheses for the spherical Funk-Hecke tilt ratio `m_{d-2}(β)` (`d ≥ 2`), including
   strict monotonicity, continuity, existence, uniqueness, and two-sided critical brackets.
4. **Exact Olver Saddle Phase Cancellation, Uniform `O(1/d)` Exponent Bound, and Two-Term
   Gauss-Lemniscate Asymptotic Synthesis:**
   Exact vanishing of both `deriv (olverPhase r) (z₀ r) = 0` and `olverPhase r (z₀ r) = 0` at
   `z₀(r) = 2r / (r^2 - 1)` eliminating the `log d` factor; unconditional Taylor bound
   `-(1 / (2 ν)) < ν * olverPhase r z ≤ 0` across Amos's bracket `[z₀(r), (1 + 1/ν) z₀(r)]`;
   exact saddle prefactor identity; and synthesis of the two-term asymptotic
   `V_d = gaussLemniscateConst * √d + 1/2 + O(d^{-1/2})`.
5. **Upward Radial Variation Contractivity and Signed `BV_rad(ℝ^d)` `max 2 V_d` Norm Bound:**
   Unconditional 1D radial integration-by-parts upward-variation comparison on `[c_k, b_k]` and
   signed-variation decomposition proving total radial variation `≤ max 2 V_d` (`= V_d` when
   `2 ≤ V_d`).

## Literature References
* E. Carneiro and B. F. Svaiter, *J. Funct. Anal.* **265** (2013), no. 5, 837-865
  (`doi:10.1016/j.jfa.2013.05.012`).
* E. Carneiro and J. Weigt, `arXiv:2610.18544v1` (2026).
* D. E. Amos, *Math. Comp.* **28** (1974), no. 125, 239-251.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 10, §7.3.
-/

import RadialHeatBV.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.IntermediateValue

open Set MeasureTheory Filter Real intervalIntegral
open scoped ENNReal Topology

namespace RadialHeatBV

/-! ## 1. Exact Gauss-Lemniscate Constant and Improper Integral on `(1, ∞)` -/

/-- Positivity of the Gauss-lemniscate constant `c_* > 0`. -/
theorem gaussLemniscateConst_pos : 0 < gaussLemniscateConst := by
  unfold gaussLemniscateConst
  have hG : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

/-- Euler's reflection formula specialized at `s = 1 / 4`: `Γ(1/4) Γ(3/4) = π √2`. -/
theorem gamma_one_quarter_mul_gamma_three_quarters :
    Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ) = Real.pi * Real.sqrt 2 := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  have hsub : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have harg : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
  rw [hsub, harg, Real.sin_pi_div_four] at hrefl
  rw [hrefl]
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    Real.pi / (Real.sqrt 2 / 2) = 2 * Real.pi / Real.sqrt 2 := by ring
    _ = (Real.sqrt 2 * Real.sqrt 2) * Real.pi / Real.sqrt 2 := by rw [hsq2_sq]
    _ = Real.pi * Real.sqrt 2 := by field_simp [hsq2]

/-- Auxiliary real Euler Beta integral evaluation on `(0, 1)` at `(1/4, 1/2)`:
both `IntegrableOn` and the exact `Γ(1/4) √π / Γ(3/4)` value follow from
`Complex.betaIntegral_convergent` and `Complex.betaIntegral_eq_Gamma_mul_div`. -/
private theorem beta_one_quarter_one_half :
    IntegrableOn (fun w : ℝ => w ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) 1) ∧
      (∫ w in Ioo (0 : ℝ) 1, w ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ)) =
        Real.Gamma (1 / 4 : ℝ) * Real.sqrt Real.pi / Real.Gamma (3 / 4 : ℝ) := by
  let u : ℂ := (1 / 4 : ℝ)
  let v : ℂ := (1 / 2 : ℝ)
  have hu : 0 < u.re := by simp [u]
  have hv : 0 < v.re := by simp [v]
  have hconv : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) (Ioo (0 : ℝ) 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Complex.betaIntegral_convergent hu hv
  have hpt : ∀ w ∈ Ioo (0 : ℝ) 1,
      ((w : ℂ) ^ (u - 1) * (1 - (w : ℂ)) ^ (v - 1)) =
        ((w ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    intro w hw
    have hw0 : 0 ≤ w := hw.1.le
    have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2.le
    have hu1 : u - 1 = ((-3 / 4 : ℝ) : ℂ) := by
      simp only [u]
      norm_num
    have hv1 : v - 1 = ((-1 / 2 : ℝ) : ℂ) := by
      simp only [v]
      norm_num
    have hsub : (1 : ℂ) - (w : ℂ) = ((1 - w : ℝ) : ℂ) := by push_cast; ring
    rw [hu1, hv1, hsub, ← Complex.ofReal_cpow hw0, ← Complex.ofReal_cpow hw1, Complex.ofReal_mul]
  have hint_real : IntegrableOn
      (fun w : ℝ => w ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) 1) := by
    have hre : IntegrableOn
        (fun w : ℝ => ((w : ℂ) ^ (u - 1) * (1 - (w : ℂ)) ^ (v - 1)).re) (Ioo (0 : ℝ) 1) :=
      Complex.reCLM.integrable_comp hconv
    refine hre.congr_fun (fun w hw => ?_) measurableSet_Ioo
    dsimp only
    rw [hpt w hw, Complex.ofReal_re]
  refine ⟨hint_real, ?_⟩
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div u v hu hv
  have huv : u + v = ((3 / 4 : ℝ) : ℂ) := by
    simp only [u, v]
    norm_num
  rw [huv, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hbeta
  have hbeta_int : Complex.betaIntegral u v =
      ((∫ w in Ioo (0 : ℝ) 1, w ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt]
    exact integral_ofReal
  rw [hbeta_int, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj,
    Real.Gamma_one_half_eq] at hbeta
  exact hbeta

/-- Image of `(1, ∞)` under the antitone map `r ↦ r ^ (-4 : ℝ)` is `(0, 1)`. -/
private theorem image_rpow_neg_four_Ioi_one :
    (fun r : ℝ => r ^ (-4 : ℝ)) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext w
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr0 : 0 < r := zero_lt_one.trans hr
    refine ⟨Real.rpow_pos_of_pos hr0 _, ?_⟩
    exact Real.rpow_lt_one_of_one_lt_of_neg hr (by norm_num)
  · rintro ⟨hw0, hw1⟩
    refine ⟨w ^ (-1 / 4 : ℝ), ?_, ?_⟩
    · have hneg : (-1 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
      rw [hneg, Real.rpow_neg hw0.le, one_lt_inv_iff₀]
      exact ⟨Real.rpow_pos_of_pos hw0 _, Real.rpow_lt_one hw0.le hw1 (by norm_num)⟩
    · rw [← Real.rpow_mul hw0.le]
      norm_num

/-- Antitonicity of `r ↦ r ^ (-4 : ℝ)` on `(1, ∞)`. -/
private theorem antitoneOn_rpow_neg_four_Ioi_one :
    AntitoneOn (fun r : ℝ => r ^ (-4 : ℝ)) (Ioi (1 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hx_eq : x ^ (-4 : ℝ) = (x ^ 4)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  have hy_eq : y ^ (-4 : ℝ) = (y ^ 4)⁻¹ := by
    rw [Real.rpow_neg hy0.le]
    norm_cast
  dsimp only
  rw [hx_eq, hy_eq]
  exact inv_anti₀ (pow_pos hx0 4) (pow_le_pow_left₀ hx0.le hxy 4)

/-- Pointwise Jacobian identity for `w = r ^ (-4 : ℝ)` on `r > 1`:
`4 * r ^ (-5) * (1 / 4 * (w ^ (-3 / 4) * (1 - w) ^ (-1 / 2))) = 1 / √(r ^ 4 - 1)`. -/
private theorem lemniscate_jacobian_pointwise {r : ℝ} (hr : 1 < r) :
    -((-4 : ℝ) * r ^ (-5 : ℝ)) *
      ((1 / 4 : ℝ) * ((r ^ (-4 : ℝ)) ^ (-3 / 4 : ℝ) * (1 - r ^ (-4 : ℝ)) ^ (-1 / 2 : ℝ))) =
      1 / Real.sqrt (r ^ 4 - 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr4_gt : 1 < r ^ 4 := one_lt_pow₀ hr (by norm_num)
  have hr4_pos : 0 < r ^ 4 := zero_lt_one.trans hr4_gt
  have hr_neg4 : r ^ (-4 : ℝ) = (r ^ 4)⁻¹ := by
    rw [Real.rpow_neg hr0.le]
    norm_cast
  have h1mw_pos : 0 < 1 - r ^ (-4 : ℝ) := by
    rw [hr_neg4]
    have : (r ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr4_gt
    linarith
  have hw34 : (r ^ (-4 : ℝ)) ^ (-3 / 4 : ℝ) = r ^ (3 : ℝ) := by
    rw [← Real.rpow_mul hr0.le]
    norm_num
  have hr53 : r ^ (-5 : ℝ) * r ^ (3 : ℝ) = (r ^ 2)⁻¹ := by
    rw [← Real.rpow_add hr0]
    have hneg2 : (-5 : ℝ) + 3 = -2 := by norm_num
    rw [hneg2, Real.rpow_neg hr0.le]
    norm_cast
  have h1mw_rpow : (1 - r ^ (-4 : ℝ)) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 - r ^ (-4 : ℝ)))⁻¹ := by
    have heq : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [heq, Real.rpow_neg h1mw_pos.le, Real.sqrt_eq_rpow]
  have hsqrt_rel : Real.sqrt (r ^ 4 - 1) = r ^ 2 * Real.sqrt (1 - r ^ (-4 : ℝ)) := by
    have hfactor : r ^ 4 - 1 = (r ^ 2) ^ 2 * (1 - r ^ (-4 : ℝ)) := by
      rw [hr_neg4]
      field_simp [hr4_pos.ne']
    rw [hfactor, Real.sqrt_mul (sq_nonneg (r ^ 2)), Real.sqrt_sq hr2_pos.le]
  calc
    -((-4 : ℝ) * r ^ (-5 : ℝ)) *
        ((1 / 4 : ℝ) * ((r ^ (-4 : ℝ)) ^ (-3 / 4 : ℝ) * (1 - r ^ (-4 : ℝ)) ^ (-1 / 2 : ℝ)))
      = (r ^ (-5 : ℝ) * (r ^ (-4 : ℝ)) ^ (-3 / 4 : ℝ)) * (1 - r ^ (-4 : ℝ)) ^ (-1 / 2 : ℝ) := by
        ring
    _ = (r ^ 2)⁻¹ * (Real.sqrt (1 - r ^ (-4 : ℝ)))⁻¹ := by rw [hw34, hr53, h1mw_rpow]
    _ = 1 / (r ^ 2 * Real.sqrt (1 - r ^ (-4 : ℝ))) := by field_simp
    _ = 1 / Real.sqrt (r ^ 4 - 1) := by rw [hsqrt_rel]

/-- Integrability of the lemniscate integrand `r ↦ 1 / √(r^4 - 1)` on `(1, ∞)`. -/
theorem integrableOn_inv_sqrt_pow_four_sub_one :
    IntegrableOn (fun r : ℝ => 1 / Real.sqrt (r ^ 4 - 1)) (Ioi (1 : ℝ)) := by
  let f : ℝ → ℝ := fun r => r ^ (-4 : ℝ)
  let f' : ℝ → ℝ := fun r => (-4 : ℝ) * r ^ (-5 : ℝ)
  let g : ℝ → ℝ := fun w => (1 / 4 : ℝ) * (w ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ))
  have hf' : ∀ r ∈ Ioi (1 : ℝ), HasDerivWithinAt f (f' r) (Ioi 1) r := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hd := Real.hasDerivAt_rpow_const (x := r) (p := (-4 : ℝ)) (Or.inl hr0.ne')
    have hsub : (-4 : ℝ) - 1 = -5 := by norm_num
    rw [hsub] at hd
    exact hd.hasDerivWithinAt
  have hanti : AntitoneOn f (Ioi (1 : ℝ)) := antitoneOn_rpow_neg_four_Ioi_one
  have hg_int : IntegrableOn g (f '' Ioi (1 : ℝ)) := by
    rw [image_rpow_neg_four_Ioi_one]
    exact beta_one_quarter_one_half.1.const_mul (1 / 4 : ℝ)
  have hsub_int := (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Ioi hf' hanti g).mp hg_int
  refine hsub_int.congr_fun (fun r hr => ?_) measurableSet_Ioi
  simpa only [f, f', g, smul_eq_mul] using lemniscate_jacobian_pointwise hr

/-- Exact evaluation of the improper lemniscate integral on `(1, ∞)`:
`∫ r in Ioi 1, 1 / √(r^4 - 1) = Γ(1/4)² / (4 √(2π))`. -/
theorem integral_inv_sqrt_pow_four_sub_one :
    (∫ r in Ioi (1 : ℝ), 1 / Real.sqrt (r ^ 4 - 1)) =
      Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * Real.sqrt (2 * Real.pi)) := by
  let f : ℝ → ℝ := fun r => r ^ (-4 : ℝ)
  let f' : ℝ → ℝ := fun r => (-4 : ℝ) * r ^ (-5 : ℝ)
  let g : ℝ → ℝ := fun w => (1 / 4 : ℝ) * (w ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ))
  have hf' : ∀ r ∈ Ioi (1 : ℝ), HasDerivWithinAt f (f' r) (Ioi 1) r := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hd := Real.hasDerivAt_rpow_const (x := r) (p := (-4 : ℝ)) (Or.inl hr0.ne')
    have hsub : (-4 : ℝ) - 1 = -5 := by norm_num
    rw [hsub] at hd
    exact hd.hasDerivWithinAt
  have hanti : AntitoneOn f (Ioi (1 : ℝ)) := antitoneOn_rpow_neg_four_Ioi_one
  have hchg := integral_image_eq_integral_deriv_smul_of_antitoneOn
    measurableSet_Ioi hf' hanti g
  have hrhs : (∫ r in Ioi (1 : ℝ), (-f' r) • g (f r)) =
      ∫ r in Ioi (1 : ℝ), 1 / Real.sqrt (r ^ 4 - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    simpa only [f, f', g, smul_eq_mul] using lemniscate_jacobian_pointwise hr
  rw [← hrhs, ← hchg, image_rpow_neg_four_Ioi_one]
  simp only [g, MeasureTheory.integral_const_mul]
  rw [beta_one_quarter_one_half.2]
  have hG14_pos : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34_pos : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hrefl := gamma_one_quarter_mul_gamma_three_quarters
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  calc
    (1 / 4 : ℝ) * (Real.Gamma (1 / 4 : ℝ) * Real.sqrt Real.pi / Real.Gamma (3 / 4 : ℝ))
      = Real.Gamma (1 / 4 : ℝ) ^ 2 * Real.sqrt Real.pi /
          (4 * (Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ))) := by
        field_simp [hG14_pos.ne', hG34_pos.ne']
    _ = Real.Gamma (1 / 4 : ℝ) ^ 2 * Real.sqrt Real.pi / (4 * (Real.pi * Real.sqrt 2)) := by
        rw [hrefl]
    _ = Real.Gamma (1 / 4 : ℝ) ^ 2 * Real.sqrt Real.pi /
          (4 * ((Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt 2)) := by
        rw [hpi_sq]
    _ = Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * (Real.sqrt 2 * Real.sqrt Real.pi)) := by
        field_simp [hsq2_ne, hsqpi_ne]
    _ = Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * Real.sqrt (2 * Real.pi)) := by
        rw [hsqrt_2pi]

/-- Exact prefactor-lemniscate constant identity:
`(1 / √π) * ∫ r in Ioi 1, 1 / √(r^4 - 1) = gaussLemniscateConst` (`= Γ(1/4)² / (4 π √2)`). -/
theorem inv_sqrt_pi_mul_lemniscate_integral :
    (1 / Real.sqrt Real.pi) * (∫ r in Ioi (1 : ℝ), 1 / Real.sqrt (r ^ 4 - 1)) =
      gaussLemniscateConst := by
  rw [integral_inv_sqrt_pow_four_sub_one]
  unfold gaussLemniscateConst
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [hsqrt_2pi]
  calc
    (1 / Real.sqrt Real.pi) *
        (Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * (Real.sqrt 2 * Real.sqrt Real.pi)))
      = Real.Gamma (1 / 4 : ℝ) ^ 2 /
          (4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt 2) := by
        field_simp [hsq2_ne, hsqpi_ne]
    _ = Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * Real.pi * Real.sqrt 2) := by
        rw [hpi_sq]

/-! ## 2. Radial Coarea Layer-Cake and Improper Integration-by-Parts Identities -/

/-- General 1D radial integration-by-parts identity on `[a, b]` for `d ≥ 2` and `C¹` profile `g`:
`(d - 1) ∫_{a..b} r^{d-2} g(r) dr = b^{d-1} g(b) - a^{d-1} g(a) + ∫_{a..b} r^{d-1} (-g'(r)) dr`. -/
theorem radial_ibp_interval {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ((d : ℝ) - 1) * (∫ r in a..b, r ^ (d - 2) * g r) =
      b ^ (d - 1) * g b - a ^ (d - 1) * g a + ∫ r in a..b, r ^ (d - 1) * (-deriv g r) := by
  let u : ℝ → ℝ := fun r => r ^ (d - 1)
  let u' : ℝ → ℝ := fun r => ((d : ℝ) - 1) * r ^ (d - 2)
  have hu : ∀ r ∈ uIcc a b, HasDerivAt u (u' r) r := by
    intro r _
    have hp := hasDerivAt_pow (d - 1) r
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hexp : d - 1 - 1 = d - 2 := by omega
    rw [hcast, hexp] at hp
    exact hp
  have hv : ∀ r ∈ uIcc a b, HasDerivAt g (deriv g r) r :=
    fun r _ => (hg.differentiable one_ne_zero r).hasDerivAt
  have hu'_cont : Continuous u' := by fun_prop
  have hv'_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hu'_int : IntervalIntegrable u' volume a b := hu'_cont.intervalIntegrable a b
  have hv'_int : IntervalIntegrable (deriv g) volume a b := hv'_cont.intervalIntegrable a b
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu hv hu'_int hv'_int
  have h1 : IntervalIntegrable (fun r => u' r * g r) volume a b :=
    (hu'_cont.mul hg.continuous).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun r => u r * deriv g r) volume a b :=
    ((continuous_pow (d - 1)).mul hv'_cont).intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2] at hibp
  have hpull : (∫ r in a..b, u' r * g r) = ((d : ℝ) - 1) * ∫ r in a..b, r ^ (d - 2) * g r := by
    simp only [u', mul_assoc, intervalIntegral.integral_const_mul]
  have hneg : (∫ r in a..b, r ^ (d - 1) * (-deriv g r)) = -∫ r in a..b, u r * deriv g r := by
    simp only [u, mul_neg, intervalIntegral.integral_neg]
  linarith [hibp, hpull, hneg]

/-- Finite-interval radial integration-by-parts identity on `[1 + ε, M]` (`0 < ε`, `1 + ε ≤ M`,
`d ≥ 2`) for continuously differentiable `g : ℝ → ℝ`. -/
theorem radial_total_variation_ibp_finite {d : ℕ} (hd : 2 ≤ d) {ε M : ℝ}
    (_hε : 0 < ε) (_hM : 1 + ε ≤ M) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ((d : ℝ) - 1) * (∫ r in (1 + ε)..M, r ^ (d - 2) * g r) =
      M ^ (d - 1) * g M - (1 + ε) ^ (d - 1) * g (1 + ε) +
        ∫ r in (1 + ε)..M, r ^ (d - 1) * (-deriv g r) :=
  radial_ibp_interval hd (1 + ε) M hg

/-- Exact improper-integral radial total-variation identity on `(1, ∞)`:
passing `ε ↓ 0` (`g(1 + ε) → 1/2`) and `M → ∞` (`M^{d-1} g(M) → 0`) yields
`1 + (d - 1) ∫_{r > 1} r^{d-2} g(r) dr = 1/2 + ∫_{r > 1} r^{d-1} (-g'(r)) dr`. -/
theorem radial_total_variation_improper_eq {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg_diff : ∀ r ∈ Ioi (1 : ℝ), DifferentiableAt ℝ g r)
    (hg_int1 : IntegrableOn (fun r : ℝ => r ^ (d - 2) * g r) (Ioi (1 : ℝ)))
    (hg_int2 : IntegrableOn (fun r : ℝ => r ^ (d - 1) * (-deriv g r)) (Ioi (1 : ℝ)))
    (hg_one : Tendsto (fun ε : ℝ => g (1 + ε)) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)))
    (hg_inf : Tendsto (fun M : ℝ => M ^ (d - 1) * g M) atTop (𝓝 (0 : ℝ))) :
    1 + ((d : ℝ) - 1) * (∫ r in Ioi (1 : ℝ), r ^ (d - 2) * g r) =
      (1 / 2 : ℝ) + ∫ r in Ioi (1 : ℝ), r ^ (d - 1) * (-deriv g r) := by
  let u : ℝ → ℝ := fun r => r ^ (d - 1)
  let u' : ℝ → ℝ := fun r => ((d : ℝ) - 1) * r ^ (d - 2)
  have hu : ∀ r ∈ Ioi (1 : ℝ), HasDerivAt u (u' r) r := by
    intro r _
    have hp := hasDerivAt_pow (d - 1) r
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hexp : d - 1 - 1 = d - 2 := by omega
    rw [hcast, hexp] at hp
    exact hp
  have hv : ∀ r ∈ Ioi (1 : ℝ), HasDerivAt g (deriv g r) r :=
    fun r hr => (hg_diff r hr).hasDerivAt
  have huv' : IntegrableOn (u * deriv g) (Ioi (1 : ℝ)) := by
    have hneg : IntegrableOn (fun r : ℝ => -(r ^ (d - 1) * (-deriv g r))) (Ioi (1 : ℝ)) :=
      hg_int2.neg
    exact hneg.congr_fun (fun r _ => by simp [u]) measurableSet_Ioi
  have hu'v : IntegrableOn (u' * g) (Ioi (1 : ℝ)) := by
    have hcm : IntegrableOn (fun r : ℝ => ((d : ℝ) - 1) * (r ^ (d - 2) * g r)) (Ioi (1 : ℝ)) :=
      hg_int1.const_mul ((d : ℝ) - 1)
    exact hcm.congr_fun (fun r _ => by simp [u', mul_assoc]) measurableSet_Ioi
  have hg_nhds1 : Tendsto g (𝓝[>] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hshift : Tendsto (fun r : ℝ => r - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun r : ℝ => r - 1) := continuous_id.sub continuous_const
        simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_pos.mpr (mem_Ioi.mp hr)
    have hcomp := hg_one.comp hshift
    refine hcomp.congr (fun r => ?_)
    simp [Function.comp]
  have h_zero : Tendsto (u * g) (𝓝[>] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hu1 : Tendsto u (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hc : Continuous u := continuous_pow (d - 1)
      simpa [u] using hc.tendsto (1 : ℝ) |>.mono_left nhdsWithin_le_nhds
    simpa [Pi.mul_def] using hu1.mul hg_nhds1
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    hu hv huv' hu'v h_zero hg_inf
  have hpull : (∫ x in Ioi (1 : ℝ), u' x * g x) =
      ((d : ℝ) - 1) * ∫ r in Ioi (1 : ℝ), r ^ (d - 2) * g r := by
    simp only [u', mul_assoc, MeasureTheory.integral_const_mul]
  have hneg : (∫ r in Ioi (1 : ℝ), r ^ (d - 1) * (-deriv g r)) =
      -∫ x in Ioi (1 : ℝ), u x * deriv g x := by
    simp only [u, mul_neg, MeasureTheory.integral_neg]
  linarith [hibp, hpull, hneg]

/-- Tonelli `ENNReal` layer-cake identity on `(1, ∞) × (0, 1/2)`:
for measurable `g : ℝ → ℝ` with `0 ≤ g r ≤ 1 / 2` on `r > 1` (`d ≥ 2`). -/
theorem radial_layer_cake_lintegral_Ioi {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bounds : ∀ r > (1 : ℝ), 0 ≤ g r ∧ g r ≤ 1 / 2) :
    (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2) * g r)) =
      ∫⁻ lam in Ioo (0 : ℝ) (1 / 2),
        ∫⁻ r in {r : ℝ | 1 < r ∧ lam < g r}, ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2)) := by
  let μr := volume.restrict (Ioi (1 : ℝ))
  let μl := volume.restrict (Ioo (0 : ℝ) (1 / 2))
  let K : ℝ → ℝ → ℝ≥0∞ := fun r lam =>
    if lam < g r then ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2)) else 0
  have hK_meas : AEMeasurable (Function.uncurry K) (μr.prod μl) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < g p.1} :=
      measurableSet_lt measurable_snd (hg_meas.comp measurable_fst)
    have hval : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (((d : ℝ) - 1) * p.1 ^ (d - 2))) := by
      fun_prop
    have heq : Function.uncurry K =
        {p : ℝ × ℝ | p.2 < g p.1}.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal (((d : ℝ) - 1) * p.1 ^ (d - 2))) := by
      ext ⟨r, lam⟩
      simp [Function.uncurry, K, Set.indicator]
    rw [heq]
    exact (hval.indicator hset).aemeasurable
  have hlhs : (∫⁻ r, ∫⁻ lam, K r lam ∂μl ∂μr) =
      ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2) * g r) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hrb := hg_bounds r hr
    have hw_nn : 0 ≤ ((d : ℝ) - 1) * r ^ (d - 2) := by
      have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hr0 : 0 ≤ r := (zero_lt_one.trans hr).le
      positivity
    have hinner : (∫⁻ lam in Ioo (0 : ℝ) (1 / 2), K r lam) =
        ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2)) * ENNReal.ofReal (g r) := by
      have hind : (fun lam : ℝ => K r lam) =
          (Iio (g r)).indicator (fun _ => ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2))) := by
        ext lam
        simp [K, Set.indicator, mem_Iio]
      rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      have hinter : Iio (g r) ∩ Ioo (0 : ℝ) (1 / 2) = Ioo (0 : ℝ) (g r) := by
        ext lam
        simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨h1, h2, _⟩
          exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h2, h1, h2.trans_le hrb.2⟩
      rw [hinter, Real.volume_Ioo, sub_zero]
    rw [hinner, ← ENNReal.ofReal_mul hw_nn, mul_assoc]
  have hrhs : (∫⁻ lam, ∫⁻ r, K r lam ∂μr ∂μl) =
      ∫⁻ lam in Ioo (0 : ℝ) (1 / 2),
        ∫⁻ r in {r : ℝ | 1 < r ∧ lam < g r}, ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun lam _ => ?_)
    have hind : (fun r : ℝ => K r lam) =
        {r : ℝ | lam < g r}.indicator (fun r => ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2))) := by
      ext r
      simp [K, Set.indicator]
    have hm_set : MeasurableSet {r : ℝ | lam < g r} := measurableSet_lt measurable_const hg_meas
    rw [hind, lintegral_indicator hm_set, Measure.restrict_restrict hm_set]
    have hset_eq : {r : ℝ | lam < g r} ∩ Ioi (1 : ℝ) = {r : ℝ | 1 < r ∧ lam < g r} := by
      ext r
      simp [and_comm]
    rw [hset_eq]
  rw [← hlhs, ← hrhs]
  exact lintegral_lintegral_swap hK_meas

/-- Bochner Fubini/Tonelli layer-cake identity on `(1, ∞) × (0, 1/2)`:
for measurable `g : ℝ → ℝ` with `0 ≤ g r ≤ 1 / 2` on `r > 1` (`d ≥ 2`) and
`IntegrableOn (fun r => r ^ (d - 2) * g r) (Ioi 1)`,
`((d : ℝ) - 1) * ∫ r in Ioi 1, r ^ (d - 2) * g r =
  ∫ lam in Ioo 0 (1 / 2), ∫ r in {r | 1 < r ∧ lam < g r}, ((d : ℝ) - 1) * r ^ (d - 2)`. -/
theorem radial_layer_cake_integral_Ioi {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bounds : ∀ r > (1 : ℝ), 0 ≤ g r ∧ g r ≤ 1 / 2)
    (hg_int : IntegrableOn (fun r : ℝ => r ^ (d - 2) * g r) (Ioi (1 : ℝ))) :
    ((d : ℝ) - 1) * (∫ r in Ioi (1 : ℝ), r ^ (d - 2) * g r) =
      ∫ lam in Ioo (0 : ℝ) (1 / 2),
        ∫ r in {r : ℝ | 1 < r ∧ lam < g r}, ((d : ℝ) - 1) * r ^ (d - 2) := by
  have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hton := radial_layer_cake_lintegral_Ioi hd hg_meas hg_bounds
  have hlhs_int : IntegrableOn (fun r : ℝ => ((d : ℝ) - 1) * r ^ (d - 2) * g r) (Ioi (1 : ℝ)) := by
    have hcm : IntegrableOn (fun r : ℝ => ((d : ℝ) - 1) * (r ^ (d - 2) * g r)) (Ioi (1 : ℝ)) :=
      hg_int.const_mul ((d : ℝ) - 1)
    exact hcm.congr_fun (fun r _ => by ring) measurableSet_Ioi
  have hlhs_nn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))]
      (fun r : ℝ => ((d : ℝ) - 1) * r ^ (d - 2) * g r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := (zero_lt_one.trans hr).le
    have hgr : 0 ≤ g r := (hg_bounds r hr).1
    exact mul_nonneg (mul_nonneg hd1_nn (pow_nonneg hr0 _)) hgr
  have hlhs_eq : ENNReal.ofReal (((d : ℝ) - 1) * ∫ r in Ioi (1 : ℝ), r ^ (d - 2) * g r) =
      ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2) * g r) := by
    rw [← MeasureTheory.integral_const_mul]
    simp_rw [← mul_assoc]
    exact ofReal_integral_eq_lintegral_ofReal hlhs_int hlhs_nn
  have hlhs_lt_top :
      (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2) * g r)) < ∞ := by
    rw [← hlhs_eq]
    exact ENNReal.ofReal_lt_top
  let J : ℝ → ℝ≥0∞ := fun lam =>
    ∫⁻ r in {r : ℝ | 1 < r ∧ lam < g r}, ENNReal.ofReal (((d : ℝ) - 1) * r ^ (d - 2))
  have hJ_anti : Antitone J := by
    intro a b hab
    refine lintegral_mono_set (fun r hr => ?_)
    exact ⟨hr.1, hab.trans_lt hr.2⟩
  have hJ_meas : Measurable J := hJ_anti.measurable
  have hJ_lt_top_int : (∫⁻ lam in Ioo (0 : ℝ) (1 / 2), J lam) < ∞ := by
    simpa only [J, ← hton] using hlhs_lt_top
  have hJ_ae_lt_top : ∀ᵐ lam ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)), J lam < ∞ :=
    ae_lt_top hJ_meas hJ_lt_top_int.ne
  let jReal : ℝ → ℝ := fun lam =>
    ∫ r in {r : ℝ | 1 < r ∧ lam < g r}, ((d : ℝ) - 1) * r ^ (d - 2)
  have hj_ae_eq : ∀ᵐ lam ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      jReal lam = (J lam).toReal := by
    filter_upwards [hJ_ae_lt_top] with lam _
    let S := {r : ℝ | 1 < r ∧ lam < g r}
    have hS_meas : MeasurableSet S := by
      change MeasurableSet (Ioi (1 : ℝ) ∩ {r : ℝ | lam < g r})
      exact measurableSet_Ioi.inter (measurableSet_lt measurable_const hg_meas)
    have hw_meas : AEStronglyMeasurable (fun r : ℝ => ((d : ℝ) - 1) * r ^ (d - 2))
        (volume.restrict S) := by fun_prop
    have hw_nn : 0 ≤ᵐ[volume.restrict S] (fun r : ℝ => ((d : ℝ) - 1) * r ^ (d - 2)) := by
      filter_upwards [ae_restrict_mem hS_meas] with r hr
      have hr0 : 0 ≤ r := (zero_lt_one.trans hr.1).le
      exact mul_nonneg hd1_nn (pow_nonneg hr0 _)
    dsimp only [jReal, J]
    exact integral_eq_lintegral_of_nonneg_ae hw_nn hw_meas
  have hrhs_eq : ∫ lam in Ioo (0 : ℝ) (1 / 2), jReal lam =
      (∫⁻ lam in Ioo (0 : ℝ) (1 / 2), J lam).toReal := by
    rw [integral_congr_ae hj_ae_eq]
    have htoReal_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] (fun lam => (J lam).toReal) :=
      Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
    have htoReal_meas : AEStronglyMeasurable (fun lam => (J lam).toReal)
        (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
      hJ_meas.ennreal_toReal.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae htoReal_nn htoReal_meas]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hJ_ae_lt_top] with lam hfin
    exact ENNReal.ofReal_toReal hfin.ne
  have hlhs_nn_val : 0 ≤ ((d : ℝ) - 1) * ∫ r in Ioi (1 : ℝ), r ^ (d - 2) * g r := by
    rw [← MeasureTheory.integral_const_mul]
    simp_rw [← mul_assoc]
    exact integral_nonneg_of_ae hlhs_nn
  calc
    ((d : ℝ) - 1) * ∫ r in Ioi (1 : ℝ), r ^ (d - 2) * g r
      = (ENNReal.ofReal (((d : ℝ) - 1) * ∫ r in Ioi (1 : ℝ), r ^ (d - 2) * g r)).toReal :=
        (ENNReal.toReal_ofReal hlhs_nn_val).symm
    _ = (∫⁻ lam in Ioo (0 : ℝ) (1 / 2), J lam).toReal := by rw [hlhs_eq, hton]
    _ = ∫ lam in Ioo (0 : ℝ) (1 / 2), jReal lam := hrhs_eq.symm

/-! ## 3. Amos Modified-Bessel Ratio Sandwich & Unconditional Funk-Hecke Tilt Analysis -/

/-- Upper Riccati inequality for modified Bessel ratios:
for `μ ≥ 0`, `β > 0`, `R > 0`, if `R² + ((2μ + 1) / β) R - 1 < 0`, then
`R < β / (μ + 1/2 + √((μ + 1/2)² + β²))`. -/
theorem amos_riccati_upper_bound {μ β R : ℝ} (hμ : 0 ≤ μ) (hβ : 0 < β) (_hR : 0 < R)
    (hricc : R ^ 2 + ((2 * μ + 1) / β) * R - 1 < 0) :
    R < β / (μ + 1 / 2 + Real.sqrt ((μ + 1 / 2) ^ 2 + β ^ 2)) := by
  let a : ℝ := μ + 1 / 2
  have ha : 0 < a := by positivity
  have hsq_arg : 0 < a ^ 2 + β ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (a ^ 2 + β ^ 2) := Real.sqrt_pos.mpr hsq_arg
  have hden_pos : 0 < a + Real.sqrt (a ^ 2 + β ^ 2) := by positivity
  have hcomp_sq : (β * R + a) ^ 2 < (Real.sqrt (a ^ 2 + β ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hsq_arg.le]
    have hmul : β ^ 2 * (R ^ 2 + ((2 * μ + 1) / β) * R - 1) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hβ) hricc
    have hid : (β * R + a) ^ 2 - (a ^ 2 + β ^ 2) =
        β ^ 2 * (R ^ 2 + ((2 * μ + 1) / β) * R - 1) := by
      simp only [a]
      field_simp [hβ.ne']
      ring
    linarith
  have hlt_sqrt : β * R + a < Real.sqrt (a ^ 2 + β ^ 2) := by
    nlinarith [Real.sqrt_nonneg (a ^ 2 + β ^ 2)]
  have hβR : β * R < Real.sqrt (a ^ 2 + β ^ 2) - a := by linarith
  have hconj : (Real.sqrt (a ^ 2 + β ^ 2) - a) * (a + Real.sqrt (a ^ 2 + β ^ 2)) = β ^ 2 := by
    have hss : Real.sqrt (a ^ 2 + β ^ 2) * Real.sqrt (a ^ 2 + β ^ 2) = a ^ 2 + β ^ 2 :=
      Real.mul_self_sqrt hsq_arg.le
    nlinarith
  rw [lt_div_iff₀ hden_pos]
  have hmul2 : (β * R) * (a + Real.sqrt (a ^ 2 + β ^ 2)) < β ^ 2 := by
    calc
      (β * R) * (a + Real.sqrt (a ^ 2 + β ^ 2))
        < (Real.sqrt (a ^ 2 + β ^ 2) - a) * (a + Real.sqrt (a ^ 2 + β ^ 2)) :=
          mul_lt_mul_of_pos_right hβR hden_pos
      _ = β ^ 2 := hconj
  nlinarith

/-- Amos's two-sided Bessel-ratio sandwich:
from the Riccati bounds at `μ = ν` and `μ = ν + 1` together with the three-term recurrence
`R_ν = β / (2(ν + 1) + β R_{ν+1})`, one obtains both upper and lower bounds on `R_ν`. -/
theorem amos_bessel_ratio_sandwich {ν β R_ν R_ν1 : ℝ} (hν : 0 ≤ ν) (hβ : 0 < β)
    (hRν : 0 < R_ν) (hRν1 : 0 < R_ν1)
    (hricc_ν : R_ν ^ 2 + ((2 * ν + 1) / β) * R_ν - 1 < 0)
    (hricc_ν1 : R_ν1 ^ 2 + ((2 * (ν + 1) + 1) / β) * R_ν1 - 1 < 0)
    (hrec : R_ν = β / (2 * (ν + 1) + β * R_ν1)) :
    β / (ν + 1 + Real.sqrt ((ν + 1) ^ 2 + β ^ 2)) < R_ν ∧
      R_ν < β / (ν + 1 / 2 + Real.sqrt ((ν + 1 / 2) ^ 2 + β ^ 2)) := by
  refine ⟨?_, amos_riccati_upper_bound hν hβ hRν hricc_ν⟩
  have hupper1 := amos_riccati_upper_bound (by linarith : 0 ≤ ν + 1) hβ hRν1 hricc_ν1
  let b : ℝ := ν + 1 + 1 / 2
  have hb_pos : 0 < b := by positivity
  have hsqb_pos : 0 < b ^ 2 + β ^ 2 := by positivity
  have hden1_pos : 0 < b + Real.sqrt (b ^ 2 + β ^ 2) := by positivity
  have hconj1 : (Real.sqrt (b ^ 2 + β ^ 2) - b) * (b + Real.sqrt (b ^ 2 + β ^ 2)) = β ^ 2 := by
    have hss := Real.mul_self_sqrt hsqb_pos.le
    nlinarith
  have hβR1 : β * R_ν1 < Real.sqrt (b ^ 2 + β ^ 2) - b := by
    have hmul : R_ν1 * (b + Real.sqrt (b ^ 2 + β ^ 2)) < β := (lt_div_iff₀ hden1_pos).mp hupper1
    have hmulβ : (β * R_ν1) * (b + Real.sqrt (b ^ 2 + β ^ 2)) <
        (Real.sqrt (b ^ 2 + β ^ 2) - b) * (b + Real.sqrt (b ^ 2 + β ^ 2)) := by
      rw [hconj1]
      nlinarith
    exact lt_of_mul_lt_mul_right hmulβ hden1_pos.le
  let A : ℝ := ν + 1
  have hA_pos : 0 < A := by positivity
  have hsqA_pos : 0 < A ^ 2 + β ^ 2 := by positivity
  have hA_lt_sq : A < Real.sqrt (A ^ 2 + β ^ 2) := by
    have hsq : A ^ 2 < (Real.sqrt (A ^ 2 + β ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hsqA_pos.le]
      have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
      linarith
    nlinarith [Real.sqrt_nonneg (A ^ 2 + β ^ 2)]
  have hsqrt_cmp : Real.sqrt (b ^ 2 + β ^ 2) < 1 / 2 + Real.sqrt (A ^ 2 + β ^ 2) := by
    have hbA : b = A + 1 / 2 := rfl
    have hlhs_sq : (Real.sqrt (b ^ 2 + β ^ 2)) ^ 2 = A ^ 2 + A + 1 / 4 + β ^ 2 := by
      rw [Real.sq_sqrt hsqb_pos.le, hbA]
      ring
    have hrhs_sq : (1 / 2 + Real.sqrt (A ^ 2 + β ^ 2)) ^ 2 =
        A ^ 2 + Real.sqrt (A ^ 2 + β ^ 2) + 1 / 4 + β ^ 2 := by
      have hss := Real.sq_sqrt hsqA_pos.le
      nlinarith
    have hsq_lt : (Real.sqrt (b ^ 2 + β ^ 2)) ^ 2 < (1 / 2 + Real.sqrt (A ^ 2 + β ^ 2)) ^ 2 := by
      linarith
    nlinarith [Real.sqrt_nonneg (b ^ 2 + β ^ 2)]
  have hdenom_lt : 2 * (ν + 1) + β * R_ν1 < ν + 1 + Real.sqrt ((ν + 1) ^ 2 + β ^ 2) := by
    have : 2 * A - b = ν + 1 / 2 := by simp [A, b]; ring
    linarith
  have hdenom_pos : 0 < 2 * (ν + 1) + β * R_ν1 := by positivity
  rw [hrec]
  exact div_lt_div_of_pos_left hβ hdenom_pos hdenom_lt

/-- All-`r` sharp maximizer-time sandwich:
at `ν = d/2 - 1` (`d ≥ 2`), `r > 1`, `R_ν = 1 / r`, and `t_* = r / (2β)`, Amos's sandwich implies
`(r² - 1) / (2d) < t_* < (r² - 1) / (2(d - 1))`. -/
theorem amos_time_sandwich {d : ℕ} (hd : 2 ≤ d) {r β R_ν R_ν1 t_star : ℝ}
    (hr : 1 < r) (hβ : 0 < β) (hRν1 : 0 < R_ν1)
    (hRν_eq : R_ν = 1 / r) (ht_eq : t_star = r / (2 * β))
    (hricc_ν : R_ν ^ 2 + ((2 * ((d : ℝ) / 2 - 1) + 1) / β) * R_ν - 1 < 0)
    (hricc_ν1 : R_ν1 ^ 2 + ((2 * (((d : ℝ) / 2 - 1) + 1) + 1) / β) * R_ν1 - 1 < 0)
    (hrec : R_ν = β / (2 * (((d : ℝ) / 2 - 1) + 1) + β * R_ν1)) :
    (r ^ 2 - 1) / (2 * (d : ℝ)) < t_star ∧ t_star < (r ^ 2 - 1) / (2 * ((d : ℝ) - 1)) := by
  let ν : ℝ := (d : ℝ) / 2 - 1
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hν : 0 ≤ ν := by simp only [ν]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hRν_pos : 0 < R_ν := by rw [hRν_eq]; positivity
  obtain ⟨hlow, hhigh⟩ :=
    amos_bessel_ratio_sandwich hν hβ hRν_pos hRν1 hricc_ν hricc_ν1 hrec
  rw [hRν_eq] at hlow hhigh
  let A₁ : ℝ := (d : ℝ) / 2
  have hA₁_eq : ν + 1 = A₁ := by simp [ν, A₁]
  rw [hA₁_eq] at hlow
  have hA₁_pos : 0 < A₁ := by simp only [A₁]; linarith
  have hden₁_pos : 0 < A₁ + Real.sqrt (A₁ ^ 2 + β ^ 2) := by positivity
  have hcross₁ : β * r < A₁ + Real.sqrt (A₁ ^ 2 + β ^ 2) := by
    have := (div_lt_div_iff₀ hden₁_pos hr_pos).mp hlow
    linarith
  have hβ_upper : β * (r ^ 2 - 1) < 2 * A₁ * r := by
    by_cases hsign : β * r - A₁ ≤ 0
    · have h1 : β * (r ^ 2 - 1) < β * r ^ 2 := by nlinarith
      have h2 : β * r ^ 2 ≤ A₁ * r := by nlinarith
      have h3 : 0 < A₁ * r := mul_pos hA₁_pos hr_pos
      linarith
    · push Not at hsign
      have hsq_lt : (β * r - A₁) ^ 2 < (Real.sqrt (A₁ ^ 2 + β ^ 2)) ^ 2 := by
        have hlt : β * r - A₁ < Real.sqrt (A₁ ^ 2 + β ^ 2) := by linarith
        nlinarith
      rw [Real.sq_sqrt (by positivity)] at hsq_lt
      have hmulβ : β * (β * (r ^ 2 - 1)) < β * (2 * A₁ * r) := by nlinarith
      exact lt_of_mul_lt_mul_left hmulβ hβ.le
  let A₂ : ℝ := ((d : ℝ) - 1) / 2
  have hA₂_eq : ν + 1 / 2 = A₂ := by simp [ν, A₂]; ring
  rw [hA₂_eq] at hhigh
  have hA₂_pos : 0 < A₂ := by simp only [A₂]; linarith
  have hden₂_pos : 0 < A₂ + Real.sqrt (A₂ ^ 2 + β ^ 2) := by positivity
  have hcross₂ : A₂ + Real.sqrt (A₂ ^ 2 + β ^ 2) < β * r := by
    have := (div_lt_div_iff₀ hr_pos hden₂_pos).mp hhigh
    linarith
  have hβ_lower : 2 * A₂ * r < β * (r ^ 2 - 1) := by
    have hlt : Real.sqrt (A₂ ^ 2 + β ^ 2) < β * r - A₂ := by linarith
    have hsq_pos : 0 ≤ Real.sqrt (A₂ ^ 2 + β ^ 2) := Real.sqrt_nonneg _
    have hsq_lt : (Real.sqrt (A₂ ^ 2 + β ^ 2)) ^ 2 < (β * r - A₂) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by positivity)] at hsq_lt
    have hmulβ : β * (2 * A₂ * r) < β * (β * (r ^ 2 - 1)) := by nlinarith
    exact lt_of_mul_lt_mul_left hmulβ hβ.le
  rw [ht_eq]
  constructor
  · rw [div_lt_div_iff₀ (by linarith : 0 < 2 * (d : ℝ)) (by positivity : 0 < 2 * β)]
    have h2A₁ : 2 * A₁ = (d : ℝ) := by simp only [A₁]; ring
    linarith [hβ_upper, congrArg (· * r) h2A₁]
  · rw [div_lt_div_iff₀ (by positivity : 0 < 2 * β) (by linarith : 0 < 2 * ((d : ℝ) - 1))]
    have h2A₂ : 2 * A₂ = (d : ℝ) - 1 := by simp only [A₂]; ring
    linarith [hβ_lower, congrArg (· * r) h2A₂]

/-- Strict positivity of `∫_{0..π} f θ dθ` for continuous nonnegative `f` strictly positive at an
interior point `θ₀ ∈ (0, π)`. -/
private theorem integral_zero_pi_pos_of_pos_at {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 ≤ f θ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) Real.pi) (hf_pos : 0 < f θ₀) :
    0 < ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  have hhalf : 0 < f θ₀ / 2 := half_pos hf_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f θ₀ / 2) hhalf
  let c : ℝ := max (θ₀ / 2) (θ₀ - δ / 2)
  let d : ℝ := min ((θ₀ + Real.pi) / 2) (θ₀ + δ / 2)
  have hc0 : 0 ≤ c := le_trans (by linarith [hθ₀.1]) (le_max_left _ _)
  have hcθ : c < θ₀ := max_lt (by linarith [hθ₀.1]) (by linarith)
  have hθd : θ₀ < d := lt_min (by linarith [hθ₀.2]) (by linarith)
  have hdpi : d ≤ Real.pi := le_trans (min_le_left _ _) (by linarith [hθ₀.2])
  have hcd : c < d := hcθ.trans hθd
  have hsub_mid : ∀ θ ∈ Icc c d, f θ₀ / 2 ≤ f θ := by
    intro θ hθ
    have h1 : θ₀ - δ / 2 ≤ θ := le_trans (le_max_right _ _) hθ.1
    have h2 : θ ≤ θ₀ + δ / 2 := le_trans hθ.2 (min_le_right _ _)
    have hdist : dist θ θ₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hd_lt := hδ hdist
    rw [Real.dist_eq] at hd_lt
    linarith [abs_lt.mp hd_lt]
  have hint0c : IntervalIntegrable f volume 0 c := hf_cont.intervalIntegrable 0 c
  have hintcd : IntervalIntegrable f volume c d := hf_cont.intervalIntegrable c d
  have hintdpi : IntervalIntegrable f volume d Real.pi := hf_cont.intervalIntegrable d Real.pi
  have hint0d : IntervalIntegrable f volume 0 d := hf_cont.intervalIntegrable 0 d
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint0d hintdpi
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint0c hintcd
  have hnn1 : 0 ≤ ∫ θ in (0 : ℝ)..c, f θ :=
    intervalIntegral.integral_nonneg hc0
      (fun θ hθ => hf_nn θ ⟨hθ.1, hθ.2.trans (hcd.le.trans hdpi)⟩)
  have hnn3 : 0 ≤ ∫ θ in d..Real.pi, f θ :=
    intervalIntegral.integral_nonneg hdpi
      (fun θ hθ => hf_nn θ ⟨hc0.trans (hcd.le.trans hθ.1), hθ.2⟩)
  have hmid : (d - c) * (f θ₀ / 2) ≤ ∫ θ in c..d, f θ := by
    have hcst : (∫ _θ in c..d, f θ₀ / 2) = (d - c) * (f θ₀ / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hcst]
    exact intervalIntegral.integral_mono_on hcd.le
      (continuous_const.intervalIntegrable c d) hintcd hsub_mid
  have hpos_mid : 0 < (d - c) * (f θ₀ / 2) := mul_pos (sub_pos.mpr hcd) hhalf
  linarith

/-- Positivity of `funkHeckeDenom p β` for every `p : ℕ` and `β : ℝ`. -/
theorem funkHeckeDenom_pos (p : ℕ) (β : ℝ) : 0 < funkHeckeDenom p β := by
  unfold funkHeckeDenom
  refine integral_zero_pi_pos_of_pos_at (by fun_prop) (fun θ hθ => ?_)
    (θ₀ := Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ?_
  · have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    positivity
  · rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

/-- Integration-by-parts identity `((p : ℝ) + 1) * N_p(β) = β * Z_{p+2}(β)`. -/
theorem funkHeckeNumer_eq_beta_mul (p : ℕ) (β : ℝ) :
    ((p : ℝ) + 1) * funkHeckeNumer p β = β * funkHeckeDenom (p + 2) β := by
  let u : ℝ → ℝ := fun θ => (Real.sin θ) ^ (p + 1)
  let u' : ℝ → ℝ := fun θ => ((p : ℝ) + 1) * (Real.sin θ) ^ p * Real.cos θ
  let v : ℝ → ℝ := fun θ => Real.exp (β * Real.cos θ)
  let v' : ℝ → ℝ := fun θ => -β * Real.sin θ * Real.exp (β * Real.cos θ)
  have hu : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ := by
    intro θ _
    convert (Real.hasDerivAt_sin θ).pow (p + 1) using 1
    simp only [u']
    push_cast
    ring
  have hv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' θ) θ := by
    intro θ _
    have hc := ((Real.hasDerivAt_cos θ).const_mul β).exp
    convert hc using 1
    simp only [v']
    ring
  have hu'_cont : Continuous u' := by fun_prop
  have hv'_cont : Continuous v' := by fun_prop
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu hv
    (hu'_cont.intervalIntegrable 0 Real.pi) (hv'_cont.intervalIntegrable 0 Real.pi)
  have h1 : IntervalIntegrable (fun θ => u' θ * v θ) volume 0 Real.pi :=
    (hu'_cont.mul (by fun_prop)).intervalIntegrable 0 Real.pi
  have h2 : IntervalIntegrable (fun θ => u θ * v' θ) volume 0 Real.pi :=
    ((by fun_prop : Continuous u).mul hv'_cont).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_add h1 h2] at hibp
  have hu0 : u 0 = 0 := by simp [u, zero_pow (Nat.succ_ne_zero p)]
  have hupi : u Real.pi = 0 := by simp [u, zero_pow (Nat.succ_ne_zero p)]
  rw [hu0, hupi, zero_mul, zero_mul, sub_zero] at hibp
  have h_left : (∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ) = ((p : ℝ) + 1) * funkHeckeNumer p β := by
    unfold funkHeckeNumer
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [u', v]
    ring
  have h_right : (∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ) = -β * funkHeckeDenom (p + 2) β := by
    unfold funkHeckeDenom
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [u, v']
    ring
  linarith [hibp, h_left, h_right]

/-- Strict positivity of `funkHeckeRatio p β` for `0 < β`. -/
theorem funkHeckeRatio_pos (p : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < funkHeckeRatio p β := by
  unfold funkHeckeRatio
  have hd_pos := funkHeckeDenom_pos p β
  have hd2_pos := funkHeckeDenom_pos (p + 2) β
  have hnum_pos : 0 < funkHeckeNumer p β := by
    have heq := funkHeckeNumer_eq_beta_mul p β
    have hmul : 0 < β * funkHeckeDenom (p + 2) β := mul_pos hβ hd2_pos
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    nlinarith
  exact div_pos hnum_pos hd_pos

/-- Second integration-by-parts identity on `[0, π]`:
`((p : ℝ) + 1) * Z_p(β) - ((p : ℝ) + 2) * Z_{p+2}(β) = β * N_{p+2}(β)`. -/
private theorem funkHeckeDenom_recurrence_linear (p : ℕ) (β : ℝ) :
    ((p : ℝ) + 1) * funkHeckeDenom p β - ((p : ℝ) + 2) * funkHeckeDenom (p + 2) β =
      β * funkHeckeNumer (p + 2) β := by
  let w : ℝ → ℝ := fun θ => (Real.sin θ) ^ (p + 1) * Real.cos θ
  let w' : ℝ → ℝ :=
    fun θ => ((p : ℝ) + 1) * (Real.sin θ) ^ p - ((p : ℝ) + 2) * (Real.sin θ) ^ (p + 2)
  let v : ℝ → ℝ := fun θ => Real.exp (β * Real.cos θ)
  let v' : ℝ → ℝ := fun θ => -β * Real.sin θ * Real.exp (β * Real.cos θ)
  have hw : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt w (w' θ) θ := by
    intro θ _
    have hs := (Real.hasDerivAt_sin θ).pow (p + 1)
    have hp := hs.mul (Real.hasDerivAt_cos θ)
    convert hp using 1
    simp only [w']
    have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := Real.cos_sq' θ
    push_cast
    calc
      ((p : ℝ) + 1) * Real.sin θ ^ p - ((p : ℝ) + 2) * Real.sin θ ^ (p + 2)
        = ((p : ℝ) + 1) * Real.sin θ ^ p * (1 - Real.sin θ ^ 2) -
            Real.sin θ ^ (p + 1) * Real.sin θ := by ring
      _ = ((p : ℝ) + 1) * Real.sin θ ^ p * Real.cos θ ^ 2 -
            Real.sin θ ^ (p + 1) * Real.sin θ := by rw [hcs]
      _ = ((p : ℝ) + 1) * Real.sin θ ^ p * Real.cos θ * Real.cos θ +
            Real.sin θ ^ (p + 1) * -Real.sin θ := by ring
  have hv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' θ) θ := by
    intro θ _
    convert ((Real.hasDerivAt_cos θ).const_mul β).exp using 1
    simp only [v']
    ring
  have hw'_cont : Continuous w' := by fun_prop
  have hv'_cont : Continuous v' := by fun_prop
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hw hv
    (hw'_cont.intervalIntegrable 0 Real.pi) (hv'_cont.intervalIntegrable 0 Real.pi)
  have h1 : IntervalIntegrable (fun θ => w' θ * v θ) volume 0 Real.pi :=
    (hw'_cont.mul (by fun_prop)).intervalIntegrable 0 Real.pi
  have h2 : IntervalIntegrable (fun θ => w θ * v' θ) volume 0 Real.pi :=
    ((by fun_prop : Continuous w).mul hv'_cont).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_add h1 h2] at hibp
  have hw0 : w 0 = 0 := by simp [w, zero_pow (Nat.succ_ne_zero p)]
  have hwpi : w Real.pi = 0 := by simp [w, zero_pow (Nat.succ_ne_zero p)]
  rw [hw0, hwpi, zero_mul, zero_mul, sub_zero] at hibp
  have h_left : (∫ θ in (0 : ℝ)..Real.pi, w' θ * v θ) =
      ((p : ℝ) + 1) * funkHeckeDenom p β - ((p : ℝ) + 2) * funkHeckeDenom (p + 2) β := by
    have ha : IntervalIntegrable
        (fun θ => ((p : ℝ) + 1) * (Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have hb : IntervalIntegrable
        (fun θ => ((p : ℝ) + 2) * (Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (p + 2)))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi, w' θ * v θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (((p : ℝ) + 1) * (Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p) -
            ((p : ℝ) + 2) * (Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (p + 2))) := by
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      simp only [w', v]
      ring
    rw [hcongr, intervalIntegral.integral_sub ha hb,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have h_right : (∫ θ in (0 : ℝ)..Real.pi, w θ * v' θ) = -β * funkHeckeNumer (p + 2) β := by
    unfold funkHeckeNumer
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [w, v']
    ring
  linarith [hibp, h_left, h_right]

/-- Unconditional three-term Bessel recurrence for the spherical Funk-Hecke ratio:
`m_p(β) = β / ((p + 2) + β * m_{p+2}(β))`. -/
theorem funkHecke_three_term_recurrence (p : ℕ) (β : ℝ) :
    funkHeckeRatio p β = β / (((p : ℝ) + 2) + β * funkHeckeRatio (p + 2) β) := by
  unfold funkHeckeRatio
  have hd0 := (funkHeckeDenom_pos p β).ne'
  have hd2 := (funkHeckeDenom_pos (p + 2) β).ne'
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have h1 := funkHeckeNumer_eq_beta_mul p β
  have h2 := funkHeckeDenom_recurrence_linear p β
  have hdenom_pos : (((p : ℝ) + 2) * funkHeckeDenom (p + 2) β + β * funkHeckeNumer (p + 2) β) =
      ((p : ℝ) + 1) * funkHeckeDenom p β := by linarith
  have hdenom_ne : (((p : ℝ) + 2) + β * (funkHeckeNumer (p + 2) β / funkHeckeDenom (p + 2) β)) ≠ 0 := by
    intro hzero
    have hmul : (((p : ℝ) + 2) + β * (funkHeckeNumer (p + 2) β / funkHeckeDenom (p + 2) β)) *
        funkHeckeDenom (p + 2) β = 0 := by rw [hzero, zero_mul]
    have hexp : (((p : ℝ) + 2) + β * (funkHeckeNumer (p + 2) β / funkHeckeDenom (p + 2) β)) *
        funkHeckeDenom (p + 2) β =
        ((p : ℝ) + 2) * funkHeckeDenom (p + 2) β + β * funkHeckeNumer (p + 2) β := by
      field_simp [hd2]
    rw [hexp, hdenom_pos] at hmul
    exact mul_ne_zero hp1 hd0 hmul
  refine eq_div_of_mul_eq hdenom_ne ?_
  field_simp [hd0, hd2]
  rw [hdenom_pos]
  calc
    funkHeckeNumer p β * (((p : ℝ) + 1) * funkHeckeDenom p β)
      = (((p : ℝ) + 1) * funkHeckeNumer p β) * funkHeckeDenom p β := by ring
    _ = (β * funkHeckeDenom (p + 2) β) * funkHeckeDenom p β := by rw [h1]
    _ = funkHeckeDenom p β * β * funkHeckeDenom (p + 2) β := by ring

/-- Unconditional Riccati strict negativity for the spherical Funk-Hecke ratio (`β > 0`):
`m_p(β)² + ((p + 1) / β) m_p(β) - 1 < 0`. -/
theorem funkHecke_riccati_strict_neg (p : ℕ) {β : ℝ} (hβ : 0 < β) :
    (funkHeckeRatio p β) ^ 2 + (((p : ℝ) + 1) / β) * funkHeckeRatio p β - 1 < 0 := by
  let m : ℝ := funkHeckeRatio p β
  have hm_pos : 0 < m := funkHeckeRatio_pos p hβ
  have hd_pos : 0 < funkHeckeDenom p β := funkHeckeDenom_pos p β
  let g : ℝ → ℝ := fun θ =>
    (Real.cos θ - m) ^ 2 * Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p
  have hg_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    refine integral_zero_pi_pos_of_pos_at (by fun_prop) (fun θ hθ => ?_)
      (θ₀ := Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ?_
    · have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      positivity
    · simp only [g, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_sub, mul_zero,
        Real.exp_zero, one_pow, mul_one]
      nlinarith [hm_pos]
  have hg_eval : (∫ θ in (0 : ℝ)..Real.pi, g θ) =
      funkHeckeDenom p β - funkHeckeDenom (p + 2) β -
        2 * m * funkHeckeNumer p β + m ^ 2 * funkHeckeDenom p β := by
    have hpt : ∀ θ : ℝ, g θ =
        (Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p -
          Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (p + 2)) -
          2 * m * (Real.cos θ * Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p) +
          m ^ 2 * (Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p) := by
      intro θ
      simp only [g]
      have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := Real.cos_sq' θ
      calc
        (Real.cos θ - m) ^ 2 * Real.exp (β * Real.cos θ) * Real.sin θ ^ p
          = (Real.cos θ) ^ 2 * Real.exp (β * Real.cos θ) * Real.sin θ ^ p -
              2 * m * (Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ p) +
              m ^ 2 * (Real.exp (β * Real.cos θ) * Real.sin θ ^ p) := by ring
        _ = (1 - Real.sin θ ^ 2) * Real.exp (β * Real.cos θ) * Real.sin θ ^ p -
              2 * m * (Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ p) +
              m ^ 2 * (Real.exp (β * Real.cos θ) * Real.sin θ ^ p) := by rw [hcs]
        _ = (Real.exp (β * Real.cos θ) * Real.sin θ ^ p -
              Real.exp (β * Real.cos θ) * Real.sin θ ^ (p + 2)) -
              2 * m * (Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ p) +
              m ^ 2 * (Real.exp (β * Real.cos θ) * Real.sin θ ^ p) := by ring
    have hi1 : IntervalIntegrable (fun θ => Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p)
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have hi2 : IntervalIntegrable (fun θ => Real.exp (β * Real.cos θ) * (Real.sin θ) ^ (p + 2))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have hi3 : IntervalIntegrable
        (fun θ => 2 * m * (Real.cos θ * Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have hi4 : IntervalIntegrable
        (fun θ => m ^ 2 * (Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    simp_rw [hpt]
    rw [intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hm_num : funkHeckeNumer p β = m * funkHeckeDenom p β := by
    simp only [m, funkHeckeRatio]
    exact (div_mul_cancel₀ _ hd_pos.ne').symm
  have hd2_eq : funkHeckeDenom (p + 2) β = (((p : ℝ) + 1) / β) * (m * funkHeckeDenom p β) := by
    have h1 := funkHeckeNumer_eq_beta_mul p β
    rw [hm_num] at h1
    field_simp [hβ.ne']
    linarith
  rw [hg_eval, hm_num, hd2_eq] at hg_pos
  have hfac : funkHeckeDenom p β - (((p : ℝ) + 1) / β) * (m * funkHeckeDenom p β) -
      2 * m * (m * funkHeckeDenom p β) + m ^ 2 * funkHeckeDenom p β =
      funkHeckeDenom p β * (1 - (((p : ℝ) + 1) / β) * m - m ^ 2) := by ring
  rw [hfac] at hg_pos
  have hpos_fac : 0 < 1 - (((p : ℝ) + 1) / β) * m - m ^ 2 :=
    pos_of_mul_pos_right hg_pos hd_pos.le
  change m ^ 2 + (((p : ℝ) + 1) / β) * m - 1 < 0
  linarith

/-- Unconditional Amos Bessel-ratio sandwich for `funkHeckeRatio (d - 2) β` across all `d ≥ 2`
and `β > 0`. -/
theorem funkHeckeRatio_amos_sandwich {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    β / ((d : ℝ) / 2 + Real.sqrt (((d : ℝ) / 2) ^ 2 + β ^ 2)) < funkHeckeRatio (d - 2) β ∧
      funkHeckeRatio (d - 2) β <
        β / (((d : ℝ) - 1) / 2 + Real.sqrt ((((d : ℝ) - 1) / 2) ^ 2 + β ^ 2)) := by
  let ν : ℝ := (d : ℝ) / 2 - 1
  have hd_cast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub hd]
    norm_num
  have h2ν1 : 2 * ν + 1 = ((d - 2 : ℕ) : ℝ) + 1 := by
    rw [hd_cast]
    simp only [ν]
    ring
  have h2ν3 : 2 * (ν + 1) + 1 = (((d - 2) + 2 : ℕ) : ℝ) + 1 := by
    push_cast
    rw [hd_cast]
    simp only [ν]
    ring
  have h2ν2 : 2 * (ν + 1) = ((d - 2 : ℕ) : ℝ) + 2 := by
    rw [hd_cast]
    simp only [ν]
    ring
  have hν_nn : 0 ≤ ν := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    simp only [ν]
    linarith
  have hricc0 := funkHecke_riccati_strict_neg (d - 2) hβ
  rw [← h2ν1] at hricc0
  have hricc1 := funkHecke_riccati_strict_neg ((d - 2) + 2) hβ
  rw [← h2ν3] at hricc1
  have hrec := funkHecke_three_term_recurrence (d - 2) β
  rw [← h2ν2] at hrec
  obtain ⟨hlo, hhi⟩ := amos_bessel_ratio_sandwich hν_nn hβ
    (funkHeckeRatio_pos (d - 2) hβ) (funkHeckeRatio_pos ((d - 2) + 2) hβ)
    hricc0 hricc1 hrec
  have hA1 : ν + 1 = (d : ℝ) / 2 := by simp [ν]
  have hA2 : ν + 1 / 2 = ((d : ℝ) - 1) / 2 := by simp [ν]; ring
  rw [hA1] at hlo
  rw [hA2] at hhi
  exact ⟨hlo, hhi⟩

/-- Strict monotonicity of `funkHeckeRatio p` on all of `ℝ` via pointwise tilt covariance
`(cos θ - m)(exp((β₂ - β₁) cos θ) - exp((β₂ - β₁) m)) ≥ 0`. -/
theorem funkHeckeRatio_strictMono (p : ℕ) : StrictMono (funkHeckeRatio p) := by
  intro β₁ β₂ hβ
  let δ : ℝ := β₂ - β₁
  have hδ : 0 < δ := sub_pos.mpr hβ
  let m : ℝ := funkHeckeRatio p β₁
  have hd₁ : 0 < funkHeckeDenom p β₁ := funkHeckeDenom_pos p β₁
  have hd₂ : 0 < funkHeckeDenom p β₂ := funkHeckeDenom_pos p β₂
  let g : ℝ → ℝ := fun θ =>
    (Real.cos θ - m) * (Real.exp (δ * Real.cos θ) - Real.exp (δ * m)) *
      Real.exp (β₁ * Real.cos θ) * (Real.sin θ) ^ p
  have hg_nn : ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 ≤ g θ := by
    intro θ hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsign : 0 ≤ (Real.cos θ - m) * (Real.exp (δ * Real.cos θ) - Real.exp (δ * m)) := by
      rcases le_or_gt m (Real.cos θ) with hm | hm
      · have hexp : Real.exp (δ * m) ≤ Real.exp (δ * Real.cos θ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hδ.le)
        exact mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hexp)
      · have hexp : Real.exp (δ * Real.cos θ) ≤ Real.exp (δ * m) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm.le hδ.le)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm.le) (sub_nonpos.mpr hexp)
    exact mul_nonneg (mul_nonneg hsign (Real.exp_pos _).le) (pow_nonneg hsin p)
  have hg_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    by_cases hm0 : m = 0
    · refine integral_zero_pi_pos_of_pos_at (by fun_prop) hg_nn
        (θ₀ := Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ?_
      simp only [g, hm0, sub_zero, mul_zero, Real.exp_zero, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      have hsq2 : 0 < Real.sqrt 2 / 2 := by positivity
      have hexp : 1 < Real.exp (δ * (Real.sqrt 2 / 2)) :=
        Real.one_lt_exp_iff.mpr (mul_pos hδ hsq2)
      have h1 : 0 < (Real.sqrt 2 / 2) * (Real.exp (δ * (Real.sqrt 2 / 2)) - 1) :=
        mul_pos hsq2 (sub_pos.mpr hexp)
      positivity
    · refine integral_zero_pi_pos_of_pos_at (by fun_prop) hg_nn
        (θ₀ := Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ?_
      simp only [g, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_sub, mul_zero,
        Real.exp_zero, one_pow, mul_one]
      rcases lt_or_gt_of_ne hm0 with hlt | hgt
      · have hexp : Real.exp (δ * m) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hδ hlt)
        nlinarith
      · have hexp : 1 < Real.exp (δ * m) := Real.one_lt_exp_iff.mpr (mul_pos hδ hgt)
        nlinarith
  have hg_eval : (∫ θ in (0 : ℝ)..Real.pi, g θ) =
      (funkHeckeNumer p β₂ - m * funkHeckeDenom p β₂) -
        Real.exp (δ * m) * (funkHeckeNumer p β₁ - m * funkHeckeDenom p β₁) := by
    have hpt : ∀ θ : ℝ, g θ =
        (Real.cos θ * Real.exp (β₂ * Real.cos θ) * (Real.sin θ) ^ p -
          m * (Real.exp (β₂ * Real.cos θ) * (Real.sin θ) ^ p)) -
          Real.exp (δ * m) *
            (Real.cos θ * Real.exp (β₁ * Real.cos θ) * (Real.sin θ) ^ p -
              m * (Real.exp (β₁ * Real.cos θ) * (Real.sin θ) ^ p)) := by
      intro θ
      simp only [g]
      have hexp_add : Real.exp (δ * Real.cos θ) * Real.exp (β₁ * Real.cos θ) =
          Real.exp (β₂ * Real.cos θ) := by
        rw [← Real.exp_add]
        congr 1
        simp only [δ]
        ring
      calc
        (Real.cos θ - m) * (Real.exp (δ * Real.cos θ) - Real.exp (δ * m)) *
            Real.exp (β₁ * Real.cos θ) * Real.sin θ ^ p
          = (Real.cos θ - m) * (Real.exp (δ * Real.cos θ) * Real.exp (β₁ * Real.cos θ)) *
              Real.sin θ ^ p -
              Real.exp (δ * m) * ((Real.cos θ - m) * Real.exp (β₁ * Real.cos θ) *
                Real.sin θ ^ p) := by ring
        _ = (Real.cos θ - m) * Real.exp (β₂ * Real.cos θ) * Real.sin θ ^ p -
              Real.exp (δ * m) * ((Real.cos θ - m) * Real.exp (β₁ * Real.cos θ) *
                Real.sin θ ^ p) := by rw [hexp_add]
        _ = (Real.cos θ * Real.exp (β₂ * Real.cos θ) * Real.sin θ ^ p -
              m * (Real.exp (β₂ * Real.cos θ) * Real.sin θ ^ p)) -
              Real.exp (δ * m) *
                (Real.cos θ * Real.exp (β₁ * Real.cos θ) * Real.sin θ ^ p -
                  m * (Real.exp (β₁ * Real.cos θ) * Real.sin θ ^ p)) := by ring
    have ha2 : IntervalIntegrable
        (fun θ => Real.cos θ * Real.exp (β₂ * Real.cos θ) * (Real.sin θ) ^ p)
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have hb2 : IntervalIntegrable
        (fun θ => m * (Real.exp (β₂ * Real.cos θ) * (Real.sin θ) ^ p))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have ha1 : IntervalIntegrable
        (fun θ => Real.cos θ * Real.exp (β₁ * Real.cos θ) * (Real.sin θ) ^ p)
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have hb1 : IntervalIntegrable
        (fun θ => m * (Real.exp (β₁ * Real.cos θ) * (Real.sin θ) ^ p))
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (ha2.sub hb2) ((ha1.sub hb1).const_mul _),
      intervalIntegral.integral_sub ha2 hb2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ha1 hb1,
      intervalIntegral.integral_const_mul]
    rfl
  have hm₁_cancel : funkHeckeNumer p β₁ - m * funkHeckeDenom p β₁ = 0 := by
    simp only [m, funkHeckeRatio]
    rw [div_mul_cancel₀ _ hd₁.ne', sub_self]
  rw [hg_eval, hm₁_cancel, mul_zero, sub_zero] at hg_pos
  change m < funkHeckeNumer p β₂ / funkHeckeDenom p β₂
  rw [lt_div_iff₀ hd₂]
  linarith

/-- Elementary mean-value bound `|exp x - exp y| ≤ exp (max x y) * |x - y|`. -/
private theorem abs_exp_sub_exp_le_max (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ Real.exp (max x y) * |x - y| := by
  rcases le_total x y with hxy | hyx
  · have hexp_le : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hexp_le),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), max_eq_right hxy]
    have hftc : ∫ t in x..y, Real.exp t = Real.exp y - Real.exp x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => Real.hasDerivAt_exp t) (Real.continuous_exp.intervalIntegrable x y)
    rw [← hftc]
    have hconst : (∫ _t in x..y, Real.exp y) = Real.exp y * (y - x) := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hxy
      (Real.continuous_exp.intervalIntegrable x y)
      (continuous_const.intervalIntegrable x y)
      (fun t ht => Real.exp_le_exp.mpr ht.2)
  · have hexp_le : Real.exp y ≤ Real.exp x := Real.exp_le_exp.mpr hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le),
      abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left hyx]
    have hftc : ∫ t in y..x, Real.exp t = Real.exp x - Real.exp y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => Real.hasDerivAt_exp t) (Real.continuous_exp.intervalIntegrable y x)
    rw [← hftc]
    have hconst : (∫ _t in y..x, Real.exp x) = Real.exp x * (x - y) := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hyx
      (Real.continuous_exp.intervalIntegrable y x)
      (continuous_const.intervalIntegrable y x)
      (fun t ht => Real.exp_le_exp.mpr ht.2)

/-- Continuity of `funkHeckeDenom p` on `ℝ`. -/
theorem continuous_funkHeckeDenom (p : ℕ) : Continuous (funkHeckeDenom p) := by
  rw [continuous_iff_continuousAt]
  intro β₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := Real.pi * Real.exp (|β₀| + 1) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun β hβ => ?_⟩
  have hdist1 : |β - β₀| < 1 := by
    have := lt_of_lt_of_le hβ (min_le_left _ _)
    rwa [Real.dist_eq] at this
  have hdistM : |β - β₀| < ε / M := by
    have := lt_of_lt_of_le hβ (min_le_right _ _)
    rwa [Real.dist_eq] at this
  have hβ_abs : |β| ≤ |β₀| + 1 := by
    have := abs_sub_abs_le_abs_sub β β₀
    linarith [abs_lt.mp hdist1]
  rw [Real.dist_eq]
  unfold funkHeckeDenom
  have hi1 : IntervalIntegrable (fun θ => Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p)
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hi0 : IntervalIntegrable (fun θ => Real.exp (β₀ * Real.cos θ) * (Real.sin θ) ^ p)
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  rw [← intervalIntegral.integral_sub hi1 hi0]
  have hbound_pt : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p -
        Real.exp (β₀ * Real.cos θ) * (Real.sin θ) ^ p‖ ≤
        Real.exp (|β₀| + 1) * |β - β₀| := by
    intro θ hθ
    rw [Real.norm_eq_abs]
    have hfac : Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p -
        Real.exp (β₀ * Real.cos θ) * (Real.sin θ) ^ p =
        (Real.exp (β * Real.cos θ) - Real.exp (β₀ * Real.cos θ)) * (Real.sin θ) ^ p := by ring
    rw [hfac, abs_mul]
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsin_le : |(Real.sin θ) ^ p| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hsin_nn p)]
      exact pow_le_one₀ hsin_nn (Real.sin_le_one θ)
    have hcos_abs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hmax_le : max (β * Real.cos θ) (β₀ * Real.cos θ) ≤ |β₀| + 1 := by
      refine max_le ?_ ?_
      · calc
          β * Real.cos θ ≤ |β * Real.cos θ| := le_abs_self _
          _ = |β| * |Real.cos θ| := abs_mul _ _
          _ ≤ (|β₀| + 1) * 1 := mul_le_mul hβ_abs hcos_abs (abs_nonneg _) (by positivity)
          _ = |β₀| + 1 := mul_one _
      · calc
          β₀ * Real.cos θ ≤ |β₀ * Real.cos θ| := le_abs_self _
          _ = |β₀| * |Real.cos θ| := abs_mul _ _
          _ ≤ |β₀| * 1 := mul_le_mul_of_nonneg_left hcos_abs (abs_nonneg _)
          _ ≤ |β₀| + 1 := by linarith
    have hexp_diff : |Real.exp (β * Real.cos θ) - Real.exp (β₀ * Real.cos θ)| ≤
        Real.exp (|β₀| + 1) * |β - β₀| := by
      calc
        |Real.exp (β * Real.cos θ) - Real.exp (β₀ * Real.cos θ)|
          ≤ Real.exp (max (β * Real.cos θ) (β₀ * Real.cos θ)) *
              |β * Real.cos θ - β₀ * Real.cos θ| := abs_exp_sub_exp_le_max _ _
        _ ≤ Real.exp (|β₀| + 1) * (|β - β₀| * |Real.cos θ|) := by
          have hsub_cos : |β * Real.cos θ - β₀ * Real.cos θ| = |β - β₀| * |Real.cos θ| := by
            rw [← sub_mul, abs_mul]
          rw [hsub_cos]
          exact mul_le_mul (Real.exp_le_exp.mpr hmax_le) le_rfl (by positivity) (by positivity)
        _ ≤ Real.exp (|β₀| + 1) * (|β - β₀| * 1) := by
          gcongr
        _ = Real.exp (|β₀| + 1) * |β - β₀| := by ring
    calc
      |Real.exp (β * Real.cos θ) - Real.exp (β₀ * Real.cos θ)| * |(Real.sin θ) ^ p|
        ≤ (Real.exp (|β₀| + 1) * |β - β₀|) * 1 :=
          mul_le_mul hexp_diff hsin_le (abs_nonneg _) (by positivity)
      _ = Real.exp (|β₀| + 1) * |β - β₀| := mul_one _
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := Real.pi) (C := Real.exp (|β₀| + 1) * |β - β₀|)
    (fun θ hθ => hbound_pt θ (by rwa [uIoc_of_le Real.pi_pos.le] at hθ |> Ioc_subset_Icc_self))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hint_norm
  have hprod_lt : (Real.exp (|β₀| + 1) * |β - β₀|) * Real.pi < ε := by
    have hmul := (lt_div_iff₀ hM_pos).mp hdistM
    have hle : (Real.exp (|β₀| + 1) * |β - β₀|) * Real.pi ≤ |β - β₀| * M := by
      simp only [M]
      nlinarith [abs_nonneg (β - β₀)]
    linarith
  exact lt_of_le_of_lt hint_norm hprod_lt

/-- Continuity of `funkHeckeNumer p` on `ℝ` via `((p : ℝ) + 1) * N_p(β) = β * Z_{p+2}(β)`. -/
theorem continuous_funkHeckeNumer (p : ℕ) : Continuous (funkHeckeNumer p) := by
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have heq : funkHeckeNumer p = fun β => (β * funkHeckeDenom (p + 2) β) / ((p : ℝ) + 1) := by
    ext β
    have h := funkHeckeNumer_eq_beta_mul p β
    field_simp [hp1]
    linarith
  rw [heq]
  exact (continuous_id.mul (continuous_funkHeckeDenom (p + 2))).div_const _

/-- Continuity of `funkHeckeRatio p` on `ℝ`. -/
theorem continuous_funkHeckeRatio (p : ℕ) : Continuous (funkHeckeRatio p) :=
  (continuous_funkHeckeNumer p).div (continuous_funkHeckeDenom p)
    (fun β => (funkHeckeDenom_pos p β).ne')

/-- Exact evaluation of `β / (A + √(A² + β²)) = 1 / r` at `β = 2 A r / (r² - 1)` for `A > 0`, `r > 1`. -/
private theorem amos_algebraic_root {A r : ℝ} (hA : 0 < A) (hr : 1 < r) :
    let β : ℝ := 2 * A * r / (r ^ 2 - 1)
    β / (A + Real.sqrt (A ^ 2 + β ^ 2)) = 1 / r := by
  intro β
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr2m : 0 < r ^ 2 - 1 := by nlinarith
  have hsq_id : A ^ 2 + β ^ 2 = (A * (r ^ 2 + 1) / (r ^ 2 - 1)) ^ 2 := by
    simp only [β]
    field_simp [hr2m.ne']
    ring
  have hq_pos : 0 < A * (r ^ 2 + 1) / (r ^ 2 - 1) := by positivity
  rw [hsq_id, Real.sqrt_sq hq_pos.le]
  simp only [β]
  field_simp [hA.ne', hr0.ne', hr2m.ne']
  ring

/-- **Unconditional Existence, Uniqueness, and Sharp Maximizer-Time Sandwich for the Spherical
Funk-Hecke Bessel Ratio (`d ≥ 2`, `r > 1`):**
there exists a unique `β_* : ℝ` solving `funkHeckeRatio (d - 2) β_* = 1 / r`, and `β_*` satisfies
`0 < β_*`, `((d - 1) * r) / (r² - 1) < β_* < (d * r) / (r² - 1)`, and
`(r² - 1) / (2d) < r / (2 β_*) < (r² - 1) / (2(d - 1))`. -/
theorem existsUnique_funkHecke_critical_beta_and_time_sandwich
    {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 1 < r) :
    ∃! β_star : ℝ,
      funkHeckeRatio (d - 2) β_star = 1 / r ∧
      (∀ β : ℝ, funkHeckeRatio (d - 2) β = 1 / r → β = β_star) ∧
      0 < β_star ∧
      (((d : ℝ) - 1) * r) / (r ^ 2 - 1) < β_star ∧
      β_star < ((d : ℝ) * r) / (r ^ 2 - 1) ∧
      (r ^ 2 - 1) / (2 * (d : ℝ)) < r / (2 * β_star) ∧
      r / (2 * β_star) < (r ^ 2 - 1) / (2 * ((d : ℝ) - 1)) := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr2m : 0 < r ^ 2 - 1 := by nlinarith
  let A_lo : ℝ := ((d : ℝ) - 1) / 2
  let A_hi : ℝ := (d : ℝ) / 2
  have hAlo_pos : 0 < A_lo := by simp only [A_lo]; linarith
  have hAhi_pos : 0 < A_hi := by simp only [A_hi]; linarith
  let β_lo : ℝ := 2 * A_lo * r / (r ^ 2 - 1)
  let β_hi : ℝ := 2 * A_hi * r / (r ^ 2 - 1)
  have hβlo_eq : β_lo = (((d : ℝ) - 1) * r) / (r ^ 2 - 1) := by simp only [β_lo, A_lo]; ring
  have hβhi_eq : β_hi = ((d : ℝ) * r) / (r ^ 2 - 1) := by simp only [β_hi, A_hi]; ring
  have hβlo_pos : 0 < β_lo := by positivity
  have hβhi_pos : 0 < β_hi := by positivity
  have hβ_lt : β_lo < β_hi := by
    rw [hβlo_eq, hβhi_eq]
    refine div_lt_div_of_pos_right ?_ hr2m
    nlinarith
  have hval_lo : funkHeckeRatio (d - 2) β_lo < 1 / r := by
    have hhi_bound := (funkHeckeRatio_amos_sandwich hd hβlo_pos).2
    have hroot := amos_algebraic_root hAlo_pos hr
    simpa only [A_lo, β_lo] using hhi_bound.trans_eq hroot
  have hval_hi : 1 / r < funkHeckeRatio (d - 2) β_hi := by
    have hlo_bound := (funkHeckeRatio_amos_sandwich hd hβhi_pos).1
    have hroot := amos_algebraic_root hAhi_pos hr
    simpa only [A_hi, β_hi] using hroot.symm.trans_lt hlo_bound
  have hivt : (1 / r : ℝ) ∈ funkHeckeRatio (d - 2) '' Icc β_lo β_hi := by
    refine intermediate_value_Icc hβ_lt.le
      (continuous_funkHeckeRatio (d - 2)).continuousOn ⟨hval_lo.le, hval_hi.le⟩
  rcases hivt with ⟨β_star, hmem, hfeq⟩
  have hgt_lo : β_lo < β_star := by
    rcases eq_or_lt_of_le hmem.1 with rfl | hlt
    · exfalso; linarith
    · exact hlt
  have hlt_hi : β_star < β_hi := by
    rcases eq_or_lt_of_le hmem.2 with rfl | hlt
    · exfalso; linarith
    · exact hlt
  have hβs_pos : 0 < β_star := hβlo_pos.trans hgt_lo
  have ht_lo : (r ^ 2 - 1) / (2 * (d : ℝ)) < r / (2 * β_star) := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    have hmul := (lt_div_iff₀ hr2m).mp (hβhi_eq ▸ hlt_hi)
    nlinarith
  have ht_hi : r / (2 * β_star) < (r ^ 2 - 1) / (2 * ((d : ℝ) - 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    have hmul := (div_lt_iff₀ hr2m).mp (hβlo_eq ▸ hgt_lo)
    nlinarith
  have huniq : ∀ β : ℝ, funkHeckeRatio (d - 2) β = 1 / r → β = β_star := fun β hβ =>
    (funkHeckeRatio_strictMono (d - 2)).injective (hβ.trans hfeq.symm)
  refine ⟨β_star, ⟨hfeq, huniq, hβs_pos, hβlo_eq ▸ hgt_lo, hβhi_eq ▸ hlt_hi, ht_lo, ht_hi⟩, ?_⟩
  rintro β' hβ'
  exact huniq β' hβ'.1

/-! ## 4. Exact Olver Saddle Phase Cancellation, Uniform `O(1/d)` Exponent Bound, & Asymptotics -/

/-- Positivity of `z₀(r)` for `r > 1`. -/
theorem z₀_pos {r : ℝ} (hr : 1 < r) : 0 < z₀ r := by
  unfold z₀
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  positivity

/-- Exact derivative of Olver's `η(z)` on `(0, ∞)`: `η'(z) = √(1 + z²) / z`. -/
theorem hasDerivAt_olverEta {z : ℝ} (hz : 0 < z) :
    HasDerivAt olverEta (Real.sqrt (1 + z ^ 2) / z) z := by
  unfold olverEta
  let S : ℝ := Real.sqrt (1 + z ^ 2)
  have h1z2_pos : 0 < 1 + z ^ 2 := by positivity
  have hS_pos : 0 < S := Real.sqrt_pos.mpr h1z2_pos
  have h1S_pos : 0 < 1 + S := by positivity
  have hS_sq : S ^ 2 = 1 + z ^ 2 := Real.sq_sqrt h1z2_pos.le
  have hd_poly : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add 1
  have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (z / S) z := by
    convert hd_poly.sqrt h1z2_pos.ne' using 1
    simp only [S]
    field_simp [hS_pos.ne']
  have hd_num : HasDerivAt (fun x : ℝ => 1 + Real.sqrt (1 + x ^ 2)) (z / S) z := by
    simpa using hd_sqrt.const_add 1
  have hd_quot : HasDerivAt (fun x : ℝ => (1 + Real.sqrt (1 + x ^ 2)) / x)
      (((z / S) * z - (1 + S) * 1) / z ^ 2) z :=
    hd_num.div (hasDerivAt_id z) hz.ne'
  have hquot_pos : (1 + S) / z ≠ 0 := (div_pos h1S_pos hz).ne'
  have hd_log : HasDerivAt (fun x : ℝ => Real.log ((1 + Real.sqrt (1 + x ^ 2)) / x))
      ((((z / S) * z - (1 + S) * 1) / z ^ 2) / ((1 + S) / z)) z :=
    hd_quot.log hquot_pos
  convert hd_sqrt.sub hd_log using 1
  simp only [S] at hS_pos h1S_pos hS_sq ⊢
  field_simp [hz.ne', hS_pos.ne', h1S_pos.ne']
  nlinarith [hS_sq]

/-- Exact `z`-derivative of `olverPhase r` on `(0, ∞)`. -/
theorem hasDerivAt_olverPhase (r : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (olverPhase r) (Real.sqrt (1 + z ^ 2) / z - (r ^ 2 + 1) / (2 * r)) z := by
  unfold olverPhase
  have hlin : HasDerivAt (fun x : ℝ => ((r ^ 2 + 1) / (2 * r)) * x) ((r ^ 2 + 1) / (2 * r)) z := by
    simpa using (hasDerivAt_id z).const_mul ((r ^ 2 + 1) / (2 * r))
  simpa using ((hasDerivAt_olverEta hz).sub hlin).add_const (Real.log r)

/-- Algebraic identity `√(1 + z₀(r)²) = (r² + 1) / (r² - 1)` for `r > 1`. -/
theorem sqrt_one_add_z₀_sq {r : ℝ} (hr : 1 < r) :
    Real.sqrt (1 + (z₀ r) ^ 2) = (r ^ 2 + 1) / (r ^ 2 - 1) := by
  have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hq_pos : 0 < (r ^ 2 + 1) / (r ^ 2 - 1) := by positivity
  have hsq : 1 + (z₀ r) ^ 2 = ((r ^ 2 + 1) / (r ^ 2 - 1)) ^ 2 := by
    unfold z₀
    field_simp [hr2_pos.ne']
    ring
  rw [hsq, Real.sqrt_sq hq_pos.le]

/-- Stationarity of `olverPhase r` at `z₀(r)` for all `r > 1`: `deriv (olverPhase r) (z₀ r) = 0`. -/
theorem deriv_olverPhase_at_z₀ {r : ℝ} (hr : 1 < r) :
    deriv (olverPhase r) (z₀ r) = 0 := by
  rw [(hasDerivAt_olverPhase r (z₀_pos hr)).deriv, sqrt_one_add_z₀_sq hr]
  unfold z₀
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
  field_simp [hr0.ne', hr2_pos.ne']
  ring

/-- Exact vanishing of the Olver saddle phase `olverPhase r (z₀ r) = 0` identically for ALL `r > 1`,
eliminating the `log d` factor. -/
theorem olverPhase_at_z₀ {r : ℝ} (hr : 1 < r) :
    olverPhase r (z₀ r) = 0 := by
  unfold olverPhase olverEta
  rw [sqrt_one_add_z₀_sq hr]
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hlog_arg : (1 + (r ^ 2 + 1) / (r ^ 2 - 1)) / z₀ r = r := by
    unfold z₀
    field_simp [hr0.ne', hr2_pos.ne']
    ring
  rw [hlog_arg]
  unfold z₀
  field_simp [hr0.ne', hr2_pos.ne']
  ring

/-- Exact derivative `-1 / (u² √(1 + u²))` of `u ↦ √(1 + u²) / u` on `(0, ∞)`. -/
private theorem hasDerivAt_sqrt_one_add_sq_div {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2) / x)
      (-1 / (u ^ 2 * Real.sqrt (1 + u ^ 2))) u := by
  let S : ℝ := Real.sqrt (1 + u ^ 2)
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  have hS_pos : 0 < S := Real.sqrt_pos.mpr h1u2
  have hS_sq : S ^ 2 = 1 + u ^ 2 := Real.sq_sqrt h1u2.le
  have hd_poly : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add 1
  have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (u / S) u := by
    convert hd_poly.sqrt h1u2.ne' using 1
    simp only [S]
    field_simp [hS_pos.ne']
  have hd_div : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2) / x)
      (((u / S) * u - S * 1) / u ^ 2) u :=
    hd_sqrt.div (hasDerivAt_id' u) hu.ne'
  refine hd_div.congr_deriv ?_
  simp only [S] at hS_pos hS_sq ⊢
  field_simp [hu.ne', hS_pos.ne']
  nlinarith [hS_sq]

/-- **Unconditional Uniform `O(1/ν)` Saddle-Exponent Taylor Bound Across Amos's Bracket:**
for every `r > 1`, `ν > 0`, and `z ∈ [z₀(r), (1 + 1 / ν) * z₀(r)]`,
`-(1 / (2 * ν * √(1 + z₀(r)²))) ≤ ν * olverPhase r z`, `ν * olverPhase r z ≤ 0`, and
`-(1 / (2 * ν)) < ν * olverPhase r z`. -/
theorem olverPhase_taylor_bound_on_amos_bracket {r ν z : ℝ}
    (hr : 1 < r) (hν : 0 < ν) (hz : z ∈ Icc (z₀ r) ((1 + 1 / ν) * z₀ r)) :
    -(1 / (2 * ν * Real.sqrt (1 + (z₀ r) ^ 2))) ≤ ν * olverPhase r z ∧
      ν * olverPhase r z ≤ 0 ∧
      -(1 / (2 * ν)) < ν * olverPhase r z := by
  have hz0_pos : 0 < z₀ r := z₀_pos hr
  have hz_pos : 0 < z := hz0_pos.trans_le hz.1
  let M : ℝ := (z₀ r) ^ 2 * Real.sqrt (1 + (z₀ r) ^ 2)
  have hM_pos : 0 < M := by positivity
  let q : ℝ → ℝ := fun x => Real.sqrt (1 + x ^ 2) / x
  let q' : ℝ → ℝ := fun x => -1 / (x ^ 2 * Real.sqrt (1 + x ^ 2))
  have hq0_eq : q (z₀ r) = (r ^ 2 + 1) / (2 * r) := by
    have h0 := deriv_olverPhase_at_z₀ hr
    rw [(hasDerivAt_olverPhase r hz0_pos).deriv] at h0
    dsimp only [q]
    linarith
  have hderiv_bounds : ∀ u ∈ Icc (z₀ r) z,
      -(u - z₀ r) / M ≤ deriv (olverPhase r) u ∧ deriv (olverPhase r) u ≤ 0 := by
    intro u hu
    have hu_pos : 0 < u := hz0_pos.trans_le hu.1
    have hphi' : deriv (olverPhase r) u = q u - q (z₀ r) := by
      rw [(hasDerivAt_olverPhase r hu_pos).deriv, hq0_eq]
    have hq'_int : IntervalIntegrable q' volume (z₀ r) u := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hu.1]
      refine continuousOn_const.div
        ((continuousOn_pow 2).mul ((continuousOn_const.add (continuousOn_pow 2)).sqrt)) ?_
      intro t ht
      have ht_pos : 0 < t := hz0_pos.trans_le ht.1
      exact mul_ne_zero (pow_ne_zero 2 ht_pos.ne') (Real.sqrt_pos.mpr (by positivity)).ne'
    have hftc : ∫ t in z₀ r..u, q' t = q u - q (z₀ r) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) hq'_int
      rw [uIcc_of_le hu.1] at ht
      exact hasDerivAt_sqrt_one_add_sq_div (hz0_pos.trans_le ht.1)
    rw [hphi', ← hftc]
    constructor
    · have hconst_int : (∫ _t in z₀ r..u, (-1 / M : ℝ)) = -(u - z₀ r) / M := by
        simp [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
        ring
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on hu.1
        (continuous_const.intervalIntegrable _ _) hq'_int (fun t ht => ?_)
      have ht_pos : 0 < t := hz0_pos.trans_le ht.1
      have hM_le : M ≤ t ^ 2 * Real.sqrt (1 + t ^ 2) := by
        simp only [M]
        refine mul_le_mul (pow_le_pow_left₀ hz0_pos.le ht.1 2)
          (Real.sqrt_le_sqrt (by nlinarith [ht.1, hz0_pos]))
          (by positivity) (by positivity)
      simp only [q', neg_div, one_div, neg_le_neg_iff]
      exact inv_anti₀ hM_pos hM_le
    · have hzero_int : (∫ _t in z₀ r..u, (0 : ℝ)) = 0 := by simp
      rw [← hzero_int]
      refine intervalIntegral.integral_mono_on hu.1 hq'_int
        (continuous_const.intervalIntegrable _ _) (fun t ht => ?_)
      have ht_pos : 0 < t := hz0_pos.trans_le ht.1
      simp only [q']
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hphi_ftc : ∫ u in z₀ r..z, deriv (olverPhase r) u = olverPhase r z := by
    have hsub : ∫ u in z₀ r..z, deriv (olverPhase r) u = olverPhase r z - olverPhase r (z₀ r) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) ?_
      · rw [uIcc_of_le hz.1] at hu
        have hu_pos : 0 < u := hz0_pos.trans_le hu.1
        exact (hasDerivAt_olverPhase r hu_pos).deriv ▸ hasDerivAt_olverPhase r hu_pos
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hz.1]
        have hcongr : EqOn (deriv (olverPhase r))
            (fun u => Real.sqrt (1 + u ^ 2) / u - (r ^ 2 + 1) / (2 * r)) (Icc (z₀ r) z) := by
          intro u hu
          exact (hasDerivAt_olverPhase r (hz0_pos.trans_le hu.1)).deriv
        refine ContinuousOn.congr ?_ hcongr
        intro u hu
        have hu_pos : 0 < u := hz0_pos.trans_le hu.1
        exact ((((continuous_const.add (continuous_pow 2)).sqrt.continuousAt).div
          continuousAt_id hu_pos.ne').sub continuousAt_const).continuousWithinAt
    rw [hsub, olverPhase_at_z₀ hr, sub_zero]
  have hphi'_int : IntervalIntegrable (deriv (olverPhase r)) volume (z₀ r) z := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hz.1]
    have hcongr : EqOn (deriv (olverPhase r))
        (fun u => Real.sqrt (1 + u ^ 2) / u - (r ^ 2 + 1) / (2 * r)) (Icc (z₀ r) z) := by
      intro u hu
      exact (hasDerivAt_olverPhase r (hz0_pos.trans_le hu.1)).deriv
    refine ContinuousOn.congr ?_ hcongr
    intro u hu
    have hu_pos : 0 < u := hz0_pos.trans_le hu.1
    exact ((((continuous_const.add (continuous_pow 2)).sqrt.continuousAt).div
      continuousAt_id hu_pos.ne').sub continuousAt_const).continuousWithinAt
  have hphi_nonpos : olverPhase r z ≤ 0 := by
    rw [← hphi_ftc]
    have hzero : (∫ _u in z₀ r..z, (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    exact intervalIntegral.integral_mono_on hz.1 hphi'_int
      (continuous_const.intervalIntegrable _ _) (fun u hu => (hderiv_bounds u hu).2)
  have hphi_lower : -(z - z₀ r) ^ 2 / (2 * M) ≤ olverPhase r z := by
    rw [← hphi_ftc]
    let lin : ℝ → ℝ := fun u => -(u - z₀ r) / M
    let prim : ℝ → ℝ := fun u => -(u - z₀ r) ^ 2 / (2 * M)
    have hprim : ∫ u in z₀ r..z, lin u = prim z - prim (z₀ r) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ?_)
        ((by fun_prop : Continuous lin).intervalIntegrable _ _)
      have hd_sub : HasDerivAt (fun x : ℝ => x - z₀ r) 1 u := by
        simpa using (hasDerivAt_id' u).sub_const (z₀ r)
      have hd1 : HasDerivAt (fun x : ℝ => (x - z₀ r) ^ 2) (2 * (u - z₀ r)) u := by
        have hsq_eq : (fun x : ℝ => (x - z₀ r) ^ 2) = fun x => (x - z₀ r) * (x - z₀ r) := by
          ext x; ring
        rw [hsq_eq]
        exact (hd_sub.mul hd_sub).congr_deriv (by ring)
      convert (hd1.neg).div_const (2 * M) using 1
      simp only [lin]
      field_simp [hM_pos.ne']
    have hp0 : prim (z₀ r) = 0 := by simp [prim]
    rw [hp0, sub_zero] at hprim
    change prim z ≤ _
    rw [← hprim]
    exact intervalIntegral.integral_mono_on hz.1
      ((by fun_prop : Continuous lin).intervalIntegrable _ _) hphi'_int
      (fun u hu => (hderiv_bounds u hu).1)
  have hdiff_le : z - z₀ r ≤ z₀ r / ν := by
    have := hz.2
    have hexp : (1 + 1 / ν) * z₀ r - z₀ r = z₀ r / ν := by ring
    linarith
  have hdiff_nn : 0 ≤ z - z₀ r := sub_nonneg.mpr hz.1
  have hsq_le : (z - z₀ r) ^ 2 ≤ (z₀ r / ν) ^ 2 :=
    pow_le_pow_left₀ hdiff_nn hdiff_le 2
  have hphi_nu_lo : -(1 / (2 * ν * Real.sqrt (1 + (z₀ r) ^ 2))) ≤ ν * olverPhase r z := by
    have h1 : -(z₀ r / ν) ^ 2 / (2 * M) ≤ -(z - z₀ r) ^ 2 / (2 * M) := by
      simp only [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hsq_le (by positivity : 0 ≤ 2 * M)
    have h2 : ν * (-(z₀ r / ν) ^ 2 / (2 * M)) =
        -(1 / (2 * ν * Real.sqrt (1 + (z₀ r) ^ 2))) := by
      simp only [M]
      have hsq_pos : 0 < Real.sqrt (1 + (z₀ r) ^ 2) := by positivity
      field_simp [hν.ne', hz0_pos.ne', hsq_pos.ne']
    nlinarith [hphi_lower, h1, h2]
  have hsqrt_gt_one : 1 < Real.sqrt (1 + (z₀ r) ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]
    have : 0 < (z₀ r) ^ 2 := sq_pos_of_pos hz0_pos
    linarith
  have hstrict_lo : -(1 / (2 * ν)) < -(1 / (2 * ν * Real.sqrt (1 + (z₀ r) ^ 2))) := by
    rw [neg_lt_neg_iff]
    exact div_lt_div_of_pos_left zero_lt_one (by positivity)
      (by nlinarith [hsqrt_gt_one])
  exact ⟨hphi_nu_lo, mul_nonpos_of_nonneg_of_nonpos hν.le hphi_nonpos,
    hstrict_lo.trans_le hphi_nu_lo⟩

/-- Exact Olver saddle amplitude prefactor identity at `z₀(r)`:
for `r > 1` and `d ≥ 2` (`ν = d/2 - 1`),
`(√ν * z₀(r)) / (√(2π) * r * (1 + z₀(r)²)^{1/4}) = √((d - 2) / π) / √(r⁴ - 1)`. -/
theorem olverPrefactor_at_z₀ {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 1 < r) :
    let ν : ℝ := (d : ℝ) / 2 - 1
    (Real.sqrt ν * z₀ r) / (Real.sqrt (2 * Real.pi) * r * (1 + (z₀ r) ^ 2) ^ (1 / 4 : ℝ)) =
      Real.sqrt (((d : ℝ) - 2) / Real.pi) / Real.sqrt (r ^ 4 - 1) := by
  intro ν
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2_nn : 0 ≤ (d : ℝ) - 2 := by linarith
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr2m_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hr2p_pos : 0 < r ^ 2 + 1 := by positivity
  have h1z2 : 1 + (z₀ r) ^ 2 = ((r ^ 2 + 1) / (r ^ 2 - 1)) ^ 2 := by
    unfold z₀
    field_simp [hr2m_pos.ne']
    ring
  have hq_pos : 0 < (r ^ 2 + 1) / (r ^ 2 - 1) := by positivity
  have h14 : (1 + (z₀ r) ^ 2) ^ (1 / 4 : ℝ) =
      Real.sqrt (r ^ 2 + 1) / Real.sqrt (r ^ 2 - 1) := by
    rw [h1z2, ← Real.rpow_natCast ((r ^ 2 + 1) / (r ^ 2 - 1)) 2, ← Real.rpow_mul hq_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow, Real.sqrt_div hr2p_pos.le]
  have hsqrt_ν : Real.sqrt ν = Real.sqrt ((d : ℝ) - 2) / Real.sqrt 2 := by
    have hν_eq : ν = ((d : ℝ) - 2) / 2 := by simp [ν]; ring
    rw [hν_eq, Real.sqrt_div hd2_nn]
  have hsqrt_dpi : Real.sqrt (((d : ℝ) - 2) / Real.pi) =
      Real.sqrt ((d : ℝ) - 2) / Real.sqrt Real.pi :=
    Real.sqrt_div hd2_nn Real.pi
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hsqrt_r4 : Real.sqrt (r ^ 4 - 1) = Real.sqrt (r ^ 2 - 1) * Real.sqrt (r ^ 2 + 1) := by
    have hf : r ^ 4 - 1 = (r ^ 2 - 1) * (r ^ 2 + 1) := by ring
    rw [hf, Real.sqrt_mul hr2m_pos.le]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsqr2m_ne : Real.sqrt (r ^ 2 - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hr2m_pos
  have hsqr2p_ne : Real.sqrt (r ^ 2 + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hr2p_pos
  rw [h14, hsqrt_ν, hsqrt_dpi, hsqrt_2pi, hsqrt_r4]
  unfold z₀
  field_simp [hr0.ne', hr2m_pos.ne', hsq2_ne, hsqpi_ne, hsqr2m_ne, hsqr2p_ne]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hr2m_pos.le]
  ring

/-- **Two-Term Lemniscate Asymptotic Synthesis:**
for any sequence of radial envelopes `g_d : ℕ → ℝ → ℝ` with
`V_d d = 1/2 + ∫_{r > 1} r^{d-1} (-deriv (g_d d) r)` satisfying the uniform Olver envelope bound
`|r^{d-1} (-deriv (g_d d) r) - √((d - 2) / π) / √(r⁴ - 1)| ≤ (C₀ / √d) / √(r⁴ - 1)` on `r > 1`
for `d ≥ 4`, one has unconditionally:
1. `∃ C₁ > 0, ∀ d ≥ 4, |V_d d - (gaussLemniscateConst * √d + 1 / 2)| ≤ C₁ / √d`,
2. `Tendsto (fun d : ℕ => (V_d d - 1 / 2) / √d) atTop (𝓝 gaussLemniscateConst)`, and
3. `∃ D₀ : ℕ, ∀ d ≥ D₀, 2 < V_d d ∧ max 2 (V_d d) = V_d d`. -/
theorem two_term_lemniscate_asymptotic_synthesis
    (g_d : ℕ → ℝ → ℝ)
    (V_d : ℕ → ℝ)
    (hV_def : ∀ d : ℕ, V_d d = (1 / 2 : ℝ) + ∫ r in Ioi (1 : ℝ), r ^ (d - 1) * (-deriv (g_d d) r))
    (C₀ : ℝ)
    (holver : ∀ d ≥ 4, ∀ r > (1 : ℝ),
      |r ^ (d - 1) * (-deriv (g_d d) r) -
          Real.sqrt (((d : ℝ) - 2) / Real.pi) / Real.sqrt (r ^ 4 - 1)| ≤
        (C₀ / Real.sqrt (d : ℝ)) / Real.sqrt (r ^ 4 - 1)) :
    (∃ C₁ > (0 : ℝ), ∀ d ≥ 4,
      |V_d d - (gaussLemniscateConst * Real.sqrt (d : ℝ) + 1 / 2)| ≤ C₁ / Real.sqrt (d : ℝ)) ∧
      Tendsto (fun d : ℕ => (V_d d - 1 / 2) / Real.sqrt (d : ℝ))
        atTop (𝓝 gaussLemniscateConst) ∧
      (∃ D₀ : ℕ, ∀ d ≥ D₀, 2 < V_d d ∧ max 2 (V_d d) = V_d d) := by
  let L : ℝ := ∫ r in Ioi (1 : ℝ), 1 / Real.sqrt (r ^ 4 - 1)
  have hL_int : IntegrableOn (fun r : ℝ => 1 / Real.sqrt (r ^ 4 - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_inv_sqrt_pow_four_sub_one
  have hL_nn : 0 ≤ L := by
    refine setIntegral_nonneg measurableSet_Ioi (fun r _ => ?_)
    positivity
  have hL_const : (1 / Real.sqrt Real.pi) * L = gaussLemniscateConst :=
    inv_sqrt_pi_mul_lemniscate_integral
  let C₁ : ℝ := max C₀ 0 * L + 2 * gaussLemniscateConst + 1
  have hc_pos := gaussLemniscateConst_pos
  have hC₁_pos : 0 < C₁ := by
    have hmax_nn : 0 ≤ max C₀ 0 := le_max_right C₀ 0
    have hprod_nn : 0 ≤ max C₀ 0 * L := mul_nonneg hmax_nn hL_nn
    linarith
  have hmain_bound : ∀ d ≥ 4,
      |V_d d - (gaussLemniscateConst * Real.sqrt (d : ℝ) + 1 / 2)| ≤ C₁ / Real.sqrt (d : ℝ) := by
    intro d hd
    have hd_real : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < d := by linarith
    have hd2_nn : 0 ≤ (d : ℝ) - 2 := by linarith
    have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    let f_d : ℝ → ℝ := fun r => r ^ (d - 1) * (-deriv (g_d d) r)
    let m_d : ℝ → ℝ := fun r => Real.sqrt (((d : ℝ) - 2) / Real.pi) / Real.sqrt (r ^ 4 - 1)
    have hm_eq : m_d = fun r => Real.sqrt (((d : ℝ) - 2) / Real.pi) * (1 / Real.sqrt (r ^ 4 - 1)) := by
      ext r; ring
    have hm_int : IntegrableOn m_d (Ioi (1 : ℝ)) := by
      rw [hm_eq]
      exact hL_int.const_mul _
    have hf_meas : Measurable f_d :=
      (measurable_id.pow_const (d - 1)).mul (measurable_deriv (g_d d)).neg
    have hdiff_int : IntegrableOn (fun r => f_d r - m_d r) (Ioi (1 : ℝ)) := by
      refine (hL_int.const_mul (max C₀ 0 / Real.sqrt (d : ℝ))).mono'
        (hf_meas.sub (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs]
      have hr_gt : 1 < r := mem_Ioi.mp hr
      calc
        |f_d r - m_d r| ≤ (C₀ / Real.sqrt (d : ℝ)) / Real.sqrt (r ^ 4 - 1) := holver d hd r hr_gt
        _ ≤ (max C₀ 0 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (r ^ 4 - 1)) := by
          have hr4_gt : 1 < r ^ 4 := one_lt_pow₀ hr_gt (by norm_num)
          have hr4_pos : 0 < Real.sqrt (r ^ 4 - 1) := Real.sqrt_pos.mpr (by linarith)
          rw [div_eq_mul_one_div _ (Real.sqrt (r ^ 4 - 1))]
          gcongr
          exact le_max_left C₀ 0
    have hf_int : IntegrableOn f_d (Ioi (1 : ℝ)) := by
      have hadd : IntegrableOn (fun r => (f_d r - m_d r) + m_d r) (Ioi (1 : ℝ)) :=
        hdiff_int.add hm_int
      exact hadd.congr_fun (fun r _ => by ring) measurableSet_Ioi
    have hm_val : ∫ r in Ioi (1 : ℝ), m_d r = gaussLemniscateConst * Real.sqrt ((d : ℝ) - 2) := by
      rw [hm_eq, MeasureTheory.integral_const_mul]
      change Real.sqrt (((d : ℝ) - 2) / Real.pi) * L = _
      rw [Real.sqrt_div hd2_nn Real.pi, div_eq_mul_one_div, mul_assoc, hL_const, mul_comm]
    have h_int_err : |∫ r in Ioi (1 : ℝ), (f_d r - m_d r)| ≤
        (max C₀ 0 * L) / Real.sqrt (d : ℝ) := by
      calc
        |∫ r in Ioi (1 : ℝ), (f_d r - m_d r)|
          ≤ ∫ r in Ioi (1 : ℝ), |f_d r - m_d r| :=
            MeasureTheory.norm_integral_le_integral_norm (fun r => f_d r - m_d r)
        _ ≤ ∫ r in Ioi (1 : ℝ), (max C₀ 0 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (r ^ 4 - 1)) := by
          refine setIntegral_mono_on hdiff_int.norm
            (hL_int.const_mul (max C₀ 0 / Real.sqrt (d : ℝ))) measurableSet_Ioi (fun r hr => ?_)
          have hr_gt : 1 < r := mem_Ioi.mp hr
          have hr4_gt : 1 < r ^ 4 := one_lt_pow₀ hr_gt (by norm_num)
          have hr4_pos : 0 < Real.sqrt (r ^ 4 - 1) := Real.sqrt_pos.mpr (by linarith)
          calc
            |f_d r - m_d r| ≤ (C₀ / Real.sqrt (d : ℝ)) / Real.sqrt (r ^ 4 - 1) :=
              holver d hd r hr_gt
            _ = (C₀ / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (r ^ 4 - 1)) :=
              div_eq_mul_one_div _ _
            _ ≤ (max C₀ 0 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (r ^ 4 - 1)) := by
              gcongr
              exact le_max_left C₀ 0
        _ = (max C₀ 0 / Real.sqrt (d : ℝ)) * L := MeasureTheory.integral_const_mul _ _
        _ = (max C₀ 0 * L) / Real.sqrt (d : ℝ) := by ring
    have hsqrt_gap : 0 ≤ Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2) ∧
        Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2) ≤ 2 / Real.sqrt (d : ℝ) := by
      constructor
      · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      · have hconj : (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2)) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 2)) = 2 := by
          have hs1 := Real.mul_self_sqrt hd_pos.le
          have hs2 := Real.mul_self_sqrt hd2_nn
          nlinarith
        have hle_sum : Real.sqrt (d : ℝ) ≤ Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 2) := by
          linarith [Real.sqrt_nonneg ((d : ℝ) - 2)]
        rw [le_div_iff₀ hsqd_pos]
        calc
          (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2)) * Real.sqrt (d : ℝ)
            ≤ (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2)) *
                (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 2)) :=
              mul_le_mul_of_nonneg_left hle_sum (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
          _ = 2 := hconj
    have hsplit : V_d d - (gaussLemniscateConst * Real.sqrt (d : ℝ) + 1 / 2) =
        (∫ r in Ioi (1 : ℝ), (f_d r - m_d r)) -
          gaussLemniscateConst * (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2)) := by
      rw [hV_def d, MeasureTheory.integral_sub hf_int hm_int, hm_val]
      ring
    rw [hsplit]
    have htri : |(∫ r in Ioi (1 : ℝ), (f_d r - m_d r)) -
          gaussLemniscateConst * (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2))| ≤
        |∫ r in Ioi (1 : ℝ), (f_d r - m_d r)| +
          gaussLemniscateConst * (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2)) := by
      calc
        |(∫ r in Ioi (1 : ℝ), (f_d r - m_d r)) -
            gaussLemniscateConst * (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2))|
          ≤ |∫ r in Ioi (1 : ℝ), (f_d r - m_d r)| +
              |gaussLemniscateConst * (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2))| :=
            abs_sub _ _
        _ = |∫ r in Ioi (1 : ℝ), (f_d r - m_d r)| +
              gaussLemniscateConst * (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2)) := by
            rw [abs_of_nonneg (mul_nonneg hc_pos.le hsqrt_gap.1)]
    calc
      |(∫ r in Ioi (1 : ℝ), (f_d r - m_d r)) -
          gaussLemniscateConst * (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 2))|
        ≤ (max C₀ 0 * L) / Real.sqrt (d : ℝ) +
            gaussLemniscateConst * (2 / Real.sqrt (d : ℝ)) := by
          linarith [htri, h_int_err, mul_le_mul_of_nonneg_left hsqrt_gap.2 hc_pos.le]
      _ = (max C₀ 0 * L + 2 * gaussLemniscateConst) / Real.sqrt (d : ℝ) := by ring
      _ ≤ C₁ / Real.sqrt (d : ℝ) :=
          div_le_div_of_nonneg_right (by simp only [C₁]; linarith) hsqd_pos.le
  have htend : Tendsto (fun d : ℕ => (V_d d - 1 / 2) / Real.sqrt (d : ℝ))
      atTop (𝓝 gaussLemniscateConst) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_inv_tendsto : Tendsto (fun d : ℕ => C₁ / (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 4, (Metric.tendsto_nhds.mp h_inv_tendsto) ε hε] with d hd hsmall
    rw [Real.dist_eq, sub_zero] at hsmall
    rw [Real.dist_eq]
    have hd_pos : (0 : ℝ) < d := by
      have : (4 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hquot : |(V_d d - 1 / 2) / Real.sqrt (d : ℝ) - gaussLemniscateConst| =
        |V_d d - (gaussLemniscateConst * Real.sqrt (d : ℝ) + 1 / 2)| / Real.sqrt (d : ℝ) := by
      have halg : (V_d d - 1 / 2) / Real.sqrt (d : ℝ) - gaussLemniscateConst =
          (V_d d - (gaussLemniscateConst * Real.sqrt (d : ℝ) + 1 / 2)) / Real.sqrt (d : ℝ) := by
        field_simp [hsqd_pos.ne']
        ring
      rw [halg, abs_div, abs_of_pos hsqd_pos]
    rw [hquot]
    have hstep : |V_d d - (gaussLemniscateConst * Real.sqrt (d : ℝ) + 1 / 2)| / Real.sqrt (d : ℝ) ≤
        C₁ / (d : ℝ) := by
      calc
        |V_d d - (gaussLemniscateConst * Real.sqrt (d : ℝ) + 1 / 2)| / Real.sqrt (d : ℝ)
          ≤ (C₁ / Real.sqrt (d : ℝ)) / Real.sqrt (d : ℝ) :=
            div_le_div_of_nonneg_right (hmain_bound d hd) hsqd_pos.le
        _ = C₁ / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := div_div _ _ _
        _ = C₁ / (d : ℝ) := by rw [Real.mul_self_sqrt hd_pos.le]
    have hC₁d_nn : 0 ≤ C₁ / (d : ℝ) := div_nonneg hC₁_pos.le hd_pos.le
    rw [abs_of_nonneg hC₁d_nn] at hsmall
    exact lt_of_le_of_lt hstep hsmall
  have hevent_gt_two : ∃ D₀ : ℕ, ∀ d ≥ D₀, 2 < V_d d ∧ max 2 (V_d d) = V_d d := by
    have hhalf_c : 0 < gaussLemniscateConst / 2 := half_pos hc_pos
    have hev1 := (Metric.tendsto_nhds.mp htend) (gaussLemniscateConst / 2) hhalf_c
    let B : ℕ := Nat.ceil ((4 / gaussLemniscateConst) ^ 2) + 4
    have hev : ∀ᶠ d : ℕ in atTop, B ≤ d ∧
        dist ((V_d d - 1 / 2) / Real.sqrt (d : ℝ)) gaussLemniscateConst <
          gaussLemniscateConst / 2 :=
      (eventually_ge_atTop B).and hev1
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨D₀, hD₀⟩
    refine ⟨D₀, fun d hd => ?_⟩
    obtain ⟨hdB, hdist⟩ := hD₀ d hd
    rw [Real.dist_eq, abs_lt] at hdist
    have h_ratio_gt : gaussLemniscateConst / 2 < (V_d d - 1 / 2) / Real.sqrt (d : ℝ) := by
      linarith [hdist.1]
    have hd_ge_sq : (4 / gaussLemniscateConst) ^ 2 < (d : ℝ) := by
      have hceil : (4 / gaussLemniscateConst) ^ 2 ≤ (Nat.ceil ((4 / gaussLemniscateConst) ^ 2) : ℝ) :=
        Nat.le_ceil _
      have hcast : (B : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdB
      have hB_def : (Nat.ceil ((4 / gaussLemniscateConst) ^ 2) : ℝ) + 4 = (B : ℝ) := by
        simp only [B]
        push_cast
        rfl
      linarith
    have hd_pos : (0 : ℝ) < d := lt_of_le_of_lt (by positivity) hd_ge_sq
    have hsqd_gt : 4 / gaussLemniscateConst < Real.sqrt (d : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      exact hd_ge_sq
    have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hmul1 : (gaussLemniscateConst / 2) * Real.sqrt (d : ℝ) < V_d d - 1 / 2 :=
      (lt_div_iff₀ hsqd_pos).mp h_ratio_gt
    have hmul2 : 2 < (gaussLemniscateConst / 2) * Real.sqrt (d : ℝ) := by
      have h := mul_lt_mul_of_pos_left hsqd_gt hhalf_c
      have hc_cancel : (gaussLemniscateConst / 2) * (4 / gaussLemniscateConst) = 2 := by
        field_simp [hc_pos.ne']
        ring
      linarith
    have hgt2 : 2 < V_d d := by linarith
    exact ⟨hgt2, max_eq_right hgt2.le⟩
  exact ⟨⟨C₁, hC₁_pos, hmain_bound⟩, htend, hevent_gt_two⟩

/-! ## 5. Upward Radial Variation Contractivity & Sharp Signed `BV_rad` `max 2 V_d` Bound -/

/-- 1D radial integration-by-parts upward-variation comparison:
on `0 ≤ c_k ≤ b_k` (`d ≥ 2`), for `C¹` profiles `g, M_k : ℝ → ℝ` satisfying
`M_k c_k ≤ g c_k`, `g b_k ≤ M_k b_k`, and `∀ r ∈ Icc c_k b_k, M_k r ≤ g r`, one has
`∫ r in c_k..b_k, r ^ (d - 1) * deriv g r ≤ ∫ r in c_k..b_k, r ^ (d - 1) * deriv M_k r`. -/
theorem radial_upward_variation_ibp_le {d : ℕ} (hd : 2 ≤ d) {c_k b_k : ℝ}
    (hc : 0 ≤ c_k) (hcb : c_k ≤ b_k) {g M_k : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hM : ContDiff ℝ 1 M_k)
    (h_left : M_k c_k ≤ g c_k) (h_right : g b_k ≤ M_k b_k)
    (h_dom : ∀ r ∈ Icc c_k b_k, M_k r ≤ g r) :
    (∫ r in c_k..b_k, r ^ (d - 1) * deriv g r) ≤
      ∫ r in c_k..b_k, r ^ (d - 1) * deriv M_k r := by
  have hibp_g := radial_ibp_interval hd c_k b_k hg
  have hibp_M := radial_ibp_interval hd c_k b_k hM
  have hneg_g : (∫ r in c_k..b_k, r ^ (d - 1) * (-deriv g r)) =
      -∫ r in c_k..b_k, r ^ (d - 1) * deriv g r := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  have hneg_M : (∫ r in c_k..b_k, r ^ (d - 1) * (-deriv M_k r)) =
      -∫ r in c_k..b_k, r ^ (d - 1) * deriv M_k r := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  have hb_nn : 0 ≤ b_k ^ (d - 1) := pow_nonneg (hc.trans hcb) _
  have hc_nn : 0 ≤ c_k ^ (d - 1) := pow_nonneg hc _
  have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h_end_b : b_k ^ (d - 1) * g b_k ≤ b_k ^ (d - 1) * M_k b_k :=
    mul_le_mul_of_nonneg_left h_right hb_nn
  have h_end_c : c_k ^ (d - 1) * M_k c_k ≤ c_k ^ (d - 1) * g c_k :=
    mul_le_mul_of_nonneg_left h_left hc_nn
  have hM_int : IntervalIntegrable (fun r => r ^ (d - 2) * M_k r) volume c_k b_k :=
    ((continuous_pow (d - 2)).mul hM.continuous).intervalIntegrable c_k b_k
  have hg_int : IntervalIntegrable (fun r => r ^ (d - 2) * g r) volume c_k b_k :=
    ((continuous_pow (d - 2)).mul hg.continuous).intervalIntegrable c_k b_k
  have h_int_mono : (∫ r in c_k..b_k, r ^ (d - 2) * M_k r) ≤
      ∫ r in c_k..b_k, r ^ (d - 2) * g r := by
    refine intervalIntegral.integral_mono_on hcb hM_int hg_int (fun r hr => ?_)
    have hr_nn : 0 ≤ r ^ (d - 2) := pow_nonneg (hc.trans hr.1) _
    exact mul_le_mul_of_nonneg_left (h_dom r hr) hr_nn
  have h_int_scaled : ((d : ℝ) - 1) * (∫ r in c_k..b_k, r ^ (d - 2) * M_k r) ≤
      ((d : ℝ) - 1) * (∫ r in c_k..b_k, r ^ (d - 2) * g r) :=
    mul_le_mul_of_nonneg_left h_int_mono hd1_nn
  linarith [hibp_g, hibp_M, hneg_g, hneg_M, h_end_b, h_end_c, h_int_scaled]

/-- Exact algebraic signed-variation synthesis:
when upward radial variation contracts (`I_up_g ≤ I_up_h`) and net downward radial variation
satisfies `I_down_g - I_up_g ≤ V_d * I_down_h` (`0 ≤ I_up_h`, `0 ≤ I_down_h`), total radial
variation obeys `I_up_g + I_down_g ≤ max 2 V_d * (I_up_h + I_down_h)`, and equals
`V_d * (I_up_h + I_down_h)` on the right-hand side whenever `2 ≤ V_d`. -/
theorem signed_radial_variation_max_two_synthesis
    {I_up_g I_down_g I_up_h I_down_h V_d : ℝ}
    (h_up_nn : 0 ≤ I_up_h) (h_down_nn : 0 ≤ I_down_h)
    (h_up_contract : I_up_g ≤ I_up_h)
    (h_excess : I_down_g - I_up_g ≤ V_d * I_down_h) :
    I_up_g + I_down_g ≤ max 2 V_d * (I_up_h + I_down_h) ∧
      (2 ≤ V_d →
        max 2 V_d * (I_up_h + I_down_h) = V_d * (I_up_h + I_down_h) ∧
          I_up_g + I_down_g ≤ V_d * (I_up_h + I_down_h)) := by
  have hsplit : I_up_g + I_down_g ≤ 2 * I_up_h + V_d * I_down_h := by linarith
  have h2_le : 2 * I_up_h ≤ max 2 V_d * I_up_h :=
    mul_le_mul_of_nonneg_right (le_max_left 2 V_d) h_up_nn
  have hV_le : V_d * I_down_h ≤ max 2 V_d * I_down_h :=
    mul_le_mul_of_nonneg_right (le_max_right 2 V_d) h_down_nn
  have hmain : I_up_g + I_down_g ≤ max 2 V_d * (I_up_h + I_down_h) := by
    linarith
  refine ⟨hmain, fun hV2 => ?_⟩
  have hmax : max 2 V_d = V_d := max_eq_right hV2
  exact ⟨by rw [hmax], by simpa only [hmax] using hmain⟩

/-- Pointwise identity `|x| = 2 * max x 0 - x` decomposing total variation into twice upward
variation plus net downward variation. -/
theorem abs_eq_two_mul_posPart_sub (x : ℝ) : |x| = 2 * max x 0 - x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx]
    ring
  · rw [abs_of_neg hx, max_eq_right hx.le]
    ring

/-- Weighted integral `BV_rad` synthesis on `(0, ∞)`:
combining upward radial variation contractivity
`∫_{r > 0} r^{d-1} (g')_+ ≤ ∫_{r > 0} r^{d-1} (h')_+` with the radially decreasing majorant bound
`-∫_{r > 0} r^{d-1} g' ≤ V_d * ∫_{r > 0} r^{d-1} (h')_-` yields
`∫_{r > 0} r^{d-1} |g'| ≤ max 2 V_d * ∫_{r > 0} r^{d-1} |h'|`. -/
theorem radial_bv_integral_max_two_bound {d : ℕ} (hd : 1 ≤ d) {g' h' : ℝ → ℝ} {V_d : ℝ}
    (hg_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * |g' r|) (Ioi (0 : ℝ)))
    (hh_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * |h' r|) (Ioi (0 : ℝ)))
    (hg_meas : Measurable g') (hh_meas : Measurable h')
    (h_up : (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (g' r) 0) ≤
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (h' r) 0)
    (h_down_net : -(∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g' r) ≤
      V_d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (-h' r) 0) :
    (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * |g' r|) ≤
      max 2 V_d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * |h' r| := by
  have _ := hd
  have hg_pos_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * max (g' r) 0) (Ioi (0 : ℝ)) := by
    refine hg_int.mono' ((measurable_id.pow_const (d - 1)).mul
      (hg_meas.max measurable_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_nn : 0 ≤ r ^ (d - 1) := pow_nonneg hr.le _
    have hm_nn : 0 ≤ max (g' r) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_nn hm_nn)]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hr_nn
  have hg_signed_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * g' r) (Ioi (0 : ℝ)) := by
    refine hg_int.mono' ((measurable_id.pow_const (d - 1)).mul hg_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.le _)]
  have hh_pos_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * max (h' r) 0) (Ioi (0 : ℝ)) := by
    refine hh_int.mono' ((measurable_id.pow_const (d - 1)).mul
      (hh_meas.max measurable_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_nn : 0 ≤ r ^ (d - 1) := pow_nonneg hr.le _
    have hm_nn : 0 ≤ max (h' r) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_nn hm_nn)]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hr_nn
  have hh_neg_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * max (-h' r) 0) (Ioi (0 : ℝ)) := by
    refine hh_int.mono' ((measurable_id.pow_const (d - 1)).mul
      (hh_meas.neg.max measurable_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_nn : 0 ≤ r ^ (d - 1) := pow_nonneg hr.le _
    have hm_nn : 0 ≤ max (-h' r) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_nn hm_nn)]
    exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) hr_nn
  have hg_decomp : (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * |g' r|) =
      2 * (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (g' r) 0) -
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g' r := by
    have hpt : (fun r : ℝ => r ^ (d - 1) * |g' r|) =
        fun r : ℝ => 2 * (r ^ (d - 1) * max (g' r) 0) - r ^ (d - 1) * g' r := by
      ext r
      rw [abs_eq_two_mul_posPart_sub]
      ring
    rw [hpt, MeasureTheory.integral_sub (hg_pos_int.const_mul 2) hg_signed_int,
      MeasureTheory.integral_const_mul]
  have hh_decomp : (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * |h' r|) =
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (h' r) 0) +
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (-h' r) 0 := by
    have hpt : (fun r : ℝ => r ^ (d - 1) * |h' r|) =
        fun r : ℝ => r ^ (d - 1) * max (h' r) 0 + r ^ (d - 1) * max (-h' r) 0 := by
      ext r
      rcases le_or_gt 0 (h' r) with hx | hx
      · have hnx : -h' r ≤ 0 := by linarith
        rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right hnx]
        ring
      · have hnx : 0 ≤ -h' r := by linarith
        rw [abs_of_neg hx, max_eq_right hx.le, max_eq_left hnx]
        ring
    rw [hpt, MeasureTheory.integral_add hh_pos_int hh_neg_int]
  have hh_pos_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (h' r) 0 := by
    refine setIntegral_nonneg measurableSet_Ioi (fun r hr => ?_)
    exact mul_nonneg (pow_nonneg hr.le _) (le_max_right _ _)
  have hh_neg_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (-h' r) 0 := by
    refine setIntegral_nonneg measurableSet_Ioi (fun r hr => ?_)
    exact mul_nonneg (pow_nonneg hr.le _) (le_max_right _ _)
  have h2_le : 2 * (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (h' r) 0) ≤
      max 2 V_d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (h' r) 0 :=
    mul_le_mul_of_nonneg_right (le_max_left 2 V_d) hh_pos_nn
  have hV_le : V_d * (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (-h' r) 0) ≤
      max 2 V_d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * max (-h' r) 0 :=
    mul_le_mul_of_nonneg_right (le_max_right 2 V_d) hh_neg_nn
  rw [hg_decomp, hh_decomp]
  linarith

end RadialHeatBV
