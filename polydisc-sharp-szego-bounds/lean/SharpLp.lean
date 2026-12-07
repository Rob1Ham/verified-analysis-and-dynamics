import SharpL1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Step (iv): the lower bound `‖S‖_{L^p→L^p} ≥ (p-1)⁻²/(18432 e³)` for `1 < p ≤ 1.06`

Hölder on the finite measure space and the interpolation bound `‖f‖_p ≤ ‖f‖_∞^{1-1/p}‖f‖_1^{1/p}`
for the test density turn the `L¹` bound for the kernel into a lower bound for the `L^p` norm of
`S f_w` relative to that of `f_w`, with `δ = 1 - r = e^{-1/(p-1)}`.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped ENNReal ComplexConjugate
namespace BidiscSharp
open ProductCauchy HardyDensity PolydiscMoments SzegoSection HardyFaces

/-- Interpolation between `L¹` and `L^∞` for a function of `L¹` norm at most one. -/
theorem lp_of_bounded_unit {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α→ℂ} {M p:ℝ}
    (hf:AEStronglyMeasurable f μ) (hp:1<p) (hM:0≤M) (bd:∀ᵐ z ∂μ,‖f z‖≤M)
    (one:∫⁻ z,‖f z‖ₑ ∂μ ≤ 1) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (M^(1-1/p)) := by
  have p0 : 0<p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [p0]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal p0.le]
  have key : ∫⁻ z,‖f z‖ₑ^p ∂μ ≤ ENNReal.ofReal (M^(p-1)) := by
    calc ∫⁻ z,‖f z‖ₑ^p ∂μ ≤ ∫⁻ z,ENNReal.ofReal (M^(p-1))*‖f z‖ₑ ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [bd] with z hz
          rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p0.le,
            ←ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have e : ‖f z‖^p = ‖f z‖^(p-1)*‖f z‖ := by
            conv_lhs => rw [show p = (p-1)+1 by ring]
            rw [Real.rpow_add_one' (norm_nonneg _) (by linarith)]
          rw [e]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hz (by linarith))
            (norm_nonneg _)
      _ = ENNReal.ofReal (M^(p-1))*∫⁻ z,‖f z‖ₑ ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M^(p-1)) := by
          calc ENNReal.ofReal (M^(p-1))*∫⁻ z,‖f z‖ₑ ∂μ ≤ ENNReal.ofReal (M^(p-1))*1 := by gcongr
            _ = ENNReal.ofReal (M^(p-1)) := mul_one _
  calc (∫⁻ z,‖f z‖ₑ^p ∂μ)^(1/p) ≤ (ENNReal.ofReal (M^(p-1)))^(1/p) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = ENNReal.ofReal (M^(1-1/p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),←Real.rpow_mul hM]
        congr 2
        field_simp

/-- The area of the disc carrying the test density. -/
theorem mass_eq (r:ℝ) (hr1:r<1) : PositiveDensity.mass r = Real.pi^2*(1-r)^2/2 := by
  unfold PositiveDensity.mass PositiveDensity.region
  rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith)]
  simp
  ring

/-- The sup bound `‖f_w‖_∞ ≤ 4/(π²δ³)`. -/
theorem test_bound {r:ℝ} (hr:0≤r) (hr1:r<1) :
    ∀ᵐ z ∂surface 2,‖testDensity r z‖ ≤ 4/(Real.pi^2*(1-r)^3) := by
  have h := two_surface.quasiMeasurePreserving.ae (PositiveDensity.raw_bounds hr hr1)
  filter_upwards [h] with z hz
  have δp : 0<1-r := by linarith
  have mp := PositiveDensity.mass_pos hr1
  unfold testDensity PositiveDensity.density
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hz.1 mp.le)]
  calc PositiveDensity.raw r (coords z)/PositiveDensity.mass r
      ≤ ((1-r^2)/(1-r)^2)/PositiveDensity.mass r := div_le_div_of_nonneg_right hz.2 mp.le
    _ = 2*(1+r)/(Real.pi^2*(1-r)^3) := by
        rw [mass_eq r hr1]
        field_simp
        ring
    _ ≤ 4/(Real.pi^2*(1-r)^3) := by
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- `‖f_w‖_{L¹(σ)} = 1`. -/
theorem test_unit {r:ℝ} (hr:0≤r) (hr1:r<1) : ∫⁻ z,‖testDensity r z‖ₑ ∂surface 2 = 1 := by
  have h := PositiveDensity.normalized hr hr1
  rw [←two_surface.integral_comp' (fun w=>‖PositiveDensity.density r w‖)] at h
  have int : Integrable (testDensity r) (surface 2) :=
    (test_mem hr hr1).integrable (by norm_num)
  rw [←ofReal_integral_norm_eq_lintegral_eNorm int]
  change ENNReal.ofReal (∫ z,‖PositiveDensity.density r (coords z)‖ ∂surface 2) = 1
  rw [h,ENNReal.ofReal_one]

/-- The total surface measure is `4π²`. -/
theorem surface_univ : (surface 2) univ = ENNReal.ofReal (4*Real.pi^2) := by
  have h := two_surface.measure_preimage (s:=univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  rw [h,←BidiscNormalization.real_surface_area,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The constants of Step 5: `(16 δ⁻³)^{1-1/p} ≤ 4e³` for `δ = e^{-1/(p-1)}`, `1 < p ≤ 2`. -/
theorem exponent_bound {p:ℝ} (hp:1<p) (hp2:p≤2) :
    (16/(Real.exp (-(1/(p-1))))^3)^(1-1/p) ≤ 4*Real.exp 3 := by
  have p0 : 0<p := by linarith
  have pm : 0<p-1 := by linarith
  have q0 : 0≤1-1/p := by
    rw [sub_nonneg,div_le_one p0]
    linarith
  have qh : 1-1/p≤1/2 := by
    have : 1/2≤1/p := one_div_le_one_div_of_le p0 hp2
    linarith
  have e1 : (16:ℝ)/(Real.exp (-(1/(p-1))))^3 = 16*Real.exp (3/(p-1)) := by
    rw [←Real.exp_nat_mul,div_eq_mul_inv,←Real.exp_neg]
    congr 2
    push_cast
    ring
  rw [e1,Real.mul_rpow (by norm_num) (Real.exp_pos _).le,←Real.exp_mul]
  have a1 : (16:ℝ)^(1-1/p) ≤ 4 := by
    calc (16:ℝ)^(1-1/p) ≤ (16:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) qh
      _ = 4 := by
        rw [show (16:ℝ) = 4^(2:ℝ) by norm_num,←Real.rpow_mul (by norm_num)]
        norm_num
  have a2 : Real.exp (3/(p-1)*(1-1/p)) ≤ Real.exp 3 := by
    apply Real.exp_le_exp.mpr
    have : 3/(p-1)*(1-1/p) = 3/p := by
      field_simp
    rw [this,div_le_iff₀ p0]
    linarith
  exact mul_le_mul a1 a2 (Real.exp_pos _).le (by norm_num)

/-- The radius `r = 1 - δ` with `δ = e^{-1/(p-1)}`. -/
def radius (p:ℝ) : ℝ := 1 - Real.exp (-(1/(p-1)))

theorem radius_nonneg {p:ℝ} (hp:1<p) : 0 ≤ radius p := by
  unfold radius
  have h0 : 0 < 1/(p-1) := one_div_pos.mpr (by linarith)
  have : Real.exp (-(1/(p-1))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem radius_lt_one (p:ℝ) : radius p < 1 := by
  unfold radius
  linarith [Real.exp_pos (-(1/(p-1)))]

theorem exp_fourteen : (640000:ℝ) ≤ Real.exp 14 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 14 = Real.exp 1 ^ 14 := by
    rw [←Real.exp_nat_mul]
    norm_num
  rw [e]
  calc (640000:ℝ) ≤ 2.7^14 := by norm_num
    _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) (by linarith) 14

theorem exp_neg_small {t:ℝ} (ht:14≤t) : Real.exp (-t) ≤ 1/640000 := by
  calc Real.exp (-t) ≤ Real.exp (-14) := Real.exp_le_exp.mpr (by linarith)
    _ = 1/Real.exp 14 := by rw [Real.exp_neg,one_div]
    _ ≤ 1/640000 := one_div_le_one_div_of_le (by norm_num) exp_fourteen

theorem radius_small {p:ℝ} (hp:1<p) (hp':p≤1.06) : 1 - radius p ≤ 1/640000 := by
  unfold radius
  rw [sub_sub_cancel]
  apply exp_neg_small
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem log_radius (p:ℝ) : Real.log (1/(1-radius p)) = 1/(p-1) := by
  unfold radius
  rw [sub_sub_cancel,one_div (Real.exp _),←Real.exp_neg,neg_neg,Real.log_exp]

/-- The constant `c₀ = 1/(18432 e³)`. -/
def sharpConst : ℝ := 1/(18432*Real.exp 3)

theorem sharpConst_pos : 0<sharpConst := by
  unfold sharpConst
  positivity

/-- **Step 5 of the proof**, in terms of `L^p` norms of explicit functions.  For `1 < p ≤ 1.06` the
test density `f = f_w` with `w=(r,r)`, `r = 1 - e^{-1/(p-1)}`, satisfies
`‖S f‖_p ≥ (p-1)⁻²/(18432 e³) · ‖f‖_p`. -/
theorem projection_Lp_lower {p:ℝ} (hp:1<p) (hp':p≤1.06) :
    ENNReal.ofReal (sharpConst/(p-1)^2)*
        eLpNorm (testDensity (radius p)) (ENNReal.ofReal p) (surface 2) ≤
      eLpNorm ((hardy 2).starProjection (datum (radius p) (radius_nonneg hp) (radius_lt_one p)))
        (ENNReal.ofReal p) (surface 2) := by
  have hr := radius_nonneg hp
  have hr1 := radius_lt_one p
  have δp : 0<1-radius p := by linarith
  have p0 : 0<p := by linarith
  have pm : 0<p-1 := by linarith
  have q0 : 0≤1-1/p := by
    rw [sub_nonneg,div_le_one p0]
    linarith
  have L1 := kernel_L1_lower hr hr1 (radius_small hp hp')
  rw [log_radius] at L1
  rw [projection_eq_kernel hr hr1]
  have one_le : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le
    (Lp.aestronglyMeasurable (kernelSection (radius p) hr hr1)) (μ:=surface 2)
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),surface_univ,ENNReal.toReal_one,ENNReal.toReal_ofReal p0.le,
    div_one,ENNReal.ofReal_rpow_of_nonneg (by positivity) q0] at H
  have F := lp_of_bounded_unit (M:=4/(Real.pi^2*(1-radius p)^3))
    (test_mem hr hr1).aestronglyMeasurable hp (by positivity)
    (test_bound hr hr1) (test_unit hr hr1).le
  have pw : 0<(4*Real.pi^2)^(1-1/p) := Real.rpow_pos_of_pos (by positivity) _
  have real : sharpConst/(p-1)^2*(4/(Real.pi^2*(1-radius p)^3))^(1-1/p) ≤
      (1/(p-1))^2/4608/(4*Real.pi^2)^(1-1/p) := by
    rw [le_div_iff₀ pw,mul_assoc,←Real.mul_rpow (by positivity) (by positivity)]
    have e : 4/(Real.pi^2*(1-radius p)^3)*(4*Real.pi^2) =
        16/(Real.exp (-(1/(p-1))))^3 := by
      unfold radius
      rw [sub_sub_cancel]
      field_simp
      ring
    rw [e]
    have eb := exponent_bound hp (by linarith : p≤2)
    have c0 : 0≤sharpConst/(p-1)^2 := by
      have := sharpConst_pos
      positivity
    calc sharpConst/(p-1)^2*(16/(Real.exp (-(1/(p-1))))^3)^(1-1/p)
        ≤ sharpConst/(p-1)^2*(4*Real.exp 3) := mul_le_mul_of_nonneg_left eb c0
      _ = (1/(p-1))^2/4608 := by
        unfold sharpConst
        field_simp
        ring
  calc ENNReal.ofReal (sharpConst/(p-1)^2)*
        eLpNorm (testDensity (radius p)) (ENNReal.ofReal p) (surface 2)
      ≤ ENNReal.ofReal (sharpConst/(p-1)^2)*
        ENNReal.ofReal ((4/(Real.pi^2*(1-radius p)^3))^(1-1/p)) := by gcongr
    _ = ENNReal.ofReal (sharpConst/(p-1)^2*(4/(Real.pi^2*(1-radius p)^3))^(1-1/p)) :=
        (ENNReal.ofReal_mul (by have := sharpConst_pos; positivity)).symm
    _ ≤ ENNReal.ofReal ((1/(p-1))^2/4608/(4*Real.pi^2)^(1-1/p)) := ENNReal.ofReal_le_ofReal real
    _ = ENNReal.ofReal ((1/(p-1))^2/4608)/ENNReal.ofReal ((4*Real.pi^2)^(1-1/p)) :=
        ENNReal.ofReal_div_of_pos pw
    _ ≤ eLpNorm (kernelSection (radius p) hr hr1) (ENNReal.ofReal p) (surface 2) :=
        ENNReal.div_le_of_le_mul (L1.trans H)

/-- The test density has finite `L^p` norm. -/
theorem test_Lp_finite {p:ℝ} (hp:1<p) :
    eLpNorm (testDensity (radius p)) (ENNReal.ofReal p) (surface 2) < ⊤ := by
  have hr := radius_nonneg hp
  have hr1 := radius_lt_one p
  have δp : 0<1-radius p := by linarith
  exact (lp_of_bounded_unit (M:=4/(Real.pi^2*(1-radius p)^3))
    (test_mem hr hr1).aestronglyMeasurable hp (by positivity)
    (test_bound hr hr1) (test_unit hr hr1).le).trans_lt ENNReal.ofReal_lt_top

/-- The test density has positive `L^p` norm. -/
theorem test_Lp_pos {p:ℝ} (hp:1<p) :
    0 < eLpNorm (testDensity (radius p)) (ENNReal.ofReal p) (surface 2) := by
  have hr := radius_nonneg hp
  have hr1 := radius_lt_one p
  have p0 : 0<p := by linarith
  rw [pos_iff_ne_zero]
  intro h
  rw [eLpNorm_eq_zero_iff (by simp [p0])] at h
  have z : ∫⁻ z,‖testDensity (radius p) z‖ₑ ∂surface 2 = 0 := by
    rw [lintegral_eq_zero_iff' (test_mem hr hr1).aestronglyMeasurable.eNorm]
    filter_upwards [h] with z hz
    simp [hz]
  rw [test_unit hr hr1] at z
  exact one_ne_zero z

end BidiscSharp
