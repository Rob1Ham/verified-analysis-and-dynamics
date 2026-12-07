import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The two logarithmic integrals of Step 4

`∫_{1/2}^{1-400θ} dx/(576θ(1-x)) = log(1/(800θ))/(576θ)` and
`∫_δ^{1/800} log(1/(800θ))/(576θ) dθ = log²(1/(800δ))/1152`, together with the comparison
`log²(1/(800δ))/1152 ≥ log²(1/δ)/4608` for `δ ≤ 800⁻²`.
-/

noncomputable section
open MeasureTheory Set
open scoped Interval
namespace BidiscSharp

/-- The lower-bound density after the `v`-integration, as a function of the first angle. -/
def angleDensity (θ:ℝ) : ℝ := (1/(576*θ))*Real.log (1/(800*θ))

theorem inner_log {θ:ℝ} (hθ:0<θ) :
    ∫ x in (1/2:ℝ)..(1-400*θ), (1/(576*θ))/(1-x) = angleDensity θ := by
  have e : ∀ x:ℝ, (1/(576*θ))/(1-x) = (1/(576*θ))*(1-x)⁻¹ := fun x=>by rw [div_eq_mul_inv]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left (fun x=>x⁻¹) 1,
    integral_inv_of_pos (by linarith) (by norm_num)]
  unfold angleDensity
  congr 2
  field_simp
  ring

theorem outer_log {δ:ℝ} (hδ:0<δ) (h:δ≤1/800) :
    ∫ θ in δ..(1/800:ℝ), angleDensity θ = Real.log (1/(800*δ))^2/1152 := by
  have hd : ∀ θ∈uIcc δ (1/800:ℝ),
      HasDerivAt (fun t:ℝ=> -(Real.log (800*t))^2/1152) (angleDensity θ) θ := by
    intro θ hθ
    rw [uIcc_of_le h] at hθ
    have θp : 0<θ := lt_of_lt_of_le hδ hθ.1
    have h1 : HasDerivAt (fun t:ℝ=>800*t) 800 θ := by
      simpa using (hasDerivAt_id θ).const_mul (800:ℝ)
    have h2 := h1.log (by positivity)
    have h3 := ((h2.pow 2).neg).div_const 1152
    refine h3.congr_deriv ?_
    unfold angleDensity
    rw [show (1:ℝ)/(800*θ) = (800*θ)⁻¹ from one_div _,Real.log_inv]
    norm_num
    field_simp
    ring
  have hi : IntervalIntegrable angleDensity volume δ (1/800) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h]
    intro θ hθ
    have θp : 0<θ := lt_of_lt_of_le hδ hθ.1
    have c1 : ContinuousAt (fun t:ℝ=>1/(576*t)) θ :=
      continuousAt_const.div (continuous_const.mul continuous_id).continuousAt
        (show (576:ℝ)*θ≠0 by positivity)
    have c2 : ContinuousAt (fun t:ℝ=>1/(800*t)) θ :=
      continuousAt_const.div (continuous_const.mul continuous_id).continuousAt
        (show (800:ℝ)*θ≠0 by positivity)
    exact (c1.mul (c2.log (by positivity))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have e1 : (800:ℝ)*(1/800) = 1 := by norm_num
  simp only [e1,Real.log_one]
  rw [show (1:ℝ)/(800*δ) = (800*δ)⁻¹ from one_div _,Real.log_inv]
  ring

theorem angleDensity_nonneg {θ:ℝ} (hθ:0<θ) (h:θ≤1/800) : 0≤angleDensity θ := by
  unfold angleDensity
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem angleDensity_continuousOn {δ:ℝ} (hδ:0<δ) : ContinuousOn angleDensity (Icc δ (1/800)) := by
  intro θ hθ
  have θp : 0<θ := lt_of_lt_of_le hδ hθ.1
  have c1 : ContinuousAt (fun t:ℝ=>1/(576*t)) θ :=
    continuousAt_const.div (continuous_const.mul continuous_id).continuousAt
      (show (576:ℝ)*θ≠0 by positivity)
  have c2 : ContinuousAt (fun t:ℝ=>1/(800*t)) θ :=
    continuousAt_const.div (continuous_const.mul continuous_id).continuousAt
      (show (800:ℝ)*θ≠0 by positivity)
  exact (c1.mul (c2.log (by positivity))).continuousWithinAt

/-- For `δ ≤ 800⁻²` half of `log(1/δ)` survives the loss of the factor `800`. -/
theorem log_half {δ:ℝ} (hδ:0<δ) (h:δ≤1/640000) :
    Real.log (1/δ)^2/4608 ≤ Real.log (1/(800*δ))^2/1152 := by
  have l800 : Real.log 800 ≤ Real.log (1/δ)/2 := by
    have h1 : (640000:ℝ) ≤ 1/δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have h2 : Real.log 640000 ≤ Real.log (1/δ) := Real.log_le_log (by norm_num) h1
    have h3 : Real.log 640000 = 2*Real.log 800 := by
      rw [show (640000:ℝ) = 800^2 by norm_num,Real.log_pow]
      norm_num
    linarith
  have e : Real.log (1/(800*δ)) = Real.log (1/δ) - Real.log 800 := by
    rw [show (1:ℝ)/(800*δ) = 800⁻¹*(1/δ) by field_simp,
      Real.log_mul (by norm_num) (by positivity),Real.log_inv]
    ring
  have l0 : 0 ≤ Real.log 800 := Real.log_nonneg (by norm_num)
  have hpos : 0 ≤ Real.log (1/δ)/2 := by linarith
  have hle : Real.log (1/δ)/2 ≤ Real.log (1/δ) - Real.log 800 := by linarith
  have := pow_le_pow_left₀ hpos hle 2
  rw [e]
  nlinarith

/-- Lebesgue integral of a nonnegative continuous function over a compact interval. -/
theorem lintegral_Icc_ofReal {f:ℝ→ℝ} {a b:ℝ} (hab:a≤b) (hc:ContinuousOn f (Icc a b))
    (hn:∀x∈Icc a b,0≤f x) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hn))]

end BidiscSharp
