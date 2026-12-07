import AnalyticPowerMean
import CircleConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate
namespace CauchyLp
set_option maxHeartbeats 1200000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def character (v:Angle):ℂ:=fourier (-1) v
def poleKernel (z:ℂ)(v:Angle):ℂ:=(1-z*character v)⁻¹
def integralAt (f:Angle→ℂ)(z:ℂ):ℂ:=∫v,poleKernel z v*f v ∂circleHaar

theorem character_norm (v:Angle):‖character v‖=1:=Circle.norm_coe _
theorem lower_pole {z:ℂ}(v:Angle):1-‖z‖≤‖1-z*character v‖:=by
  have e:=norm_sub_norm_le (1:ℂ) (z*character v)
  simpa only [norm_one,norm_mul,character_norm,mul_one] using e

theorem kernel_measurable (z:ℂ):Measurable (poleKernel z):=by
  unfold poleKernel character;exact (measurable_const.sub (measurable_const.mul (fourier (-1)).continuous.measurable)).inv

theorem pole_integrable {f:Angle→ℂ}(fi:Integrable f circleHaar){z:ℂ}(hu:‖z‖<1):
    Integrable (fun v=>poleKernel z v*f v) circleHaar:=by
  apply Integrable.bdd_mul fi (kernel_measurable z).aestronglyMeasurable (c:=(1-‖z‖)⁻¹)
  filter_upwards with v;unfold poleKernel;rw [norm_inv];gcongr;exact lower_pole v

def poleDerivative (f:Angle→ℂ)(x:ℂ)(v:Angle):ℂ:=character v*f v/(1-x*character v)^2

theorem pole_point (f:Angle→ℂ){x:ℂ}(hx:‖x‖<1)(v:Angle):
    HasDerivAt (fun w=>poleKernel w v*f v) (poleDerivative f x v) x:=by
  have den:1-x*character v≠0:=norm_pos_iff.mp ((sub_pos.mpr hx).trans_le (lower_pole v))
  have dv:HasDerivAt (fun w:ℂ=>1-w*character v) (-(character v)) x:=by
    simpa using ((hasDerivAt_id x).mul_const (character v)).const_sub (1:ℂ)
  have ker:=(dv.inv den).mul_const (f v)
  convert ker using 1
  · rfl
  · unfold poleDerivative;ring

theorem derivative_measurable {f:Angle→ℂ}(fi:Integrable f circleHaar)(z:ℂ):
    AEStronglyMeasurable (poleDerivative f z) circleHaar:=by
  have m:Measurable character:=(fourier (-1)).continuous.measurable
  have dm:Measurable (fun v=>1-z*character v):=measurable_const.sub (measurable_const.mul m)
  change AEStronglyMeasurable (fun v=>character v*f v/(1-z*character v)^2) circleHaar
  apply AEMeasurable.aestronglyMeasurable
  exact (m.aemeasurable.mul fi.aemeasurable).div (dm.pow_const 2).aemeasurable

theorem derivative_bound {f:Angle→ℂ}{R:ℝ}(Ru:R<1){x:ℂ}(hx:‖x‖<R)(v:Angle):
    ‖poleDerivative f x v‖≤(1-R)⁻¹^2*‖f v‖:=by
  have den:1-R≤‖1-x*character v‖:=(sub_le_sub_left hx.le 1).trans (lower_pole v)
  have invb:=((inv_le_inv₀ ((sub_pos.mpr Ru).trans_le den) (sub_pos.mpr Ru)).mpr den)
  unfold poleDerivative
  rw [norm_div,norm_mul,character_norm,norm_pow,one_mul,div_eq_inv_mul,←inv_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) invb 2) (norm_nonneg _)

theorem pole_analytic {f:Angle→ℂ}(fi:Integrable f circleHaar){z:ℂ}(hu:‖z‖<1):
    DifferentiableAt ℂ (integralAt f) z:=by
  let R:ℝ:=(1+‖z‖)/2
  have zR:‖z‖<R:=by dsimp [R];linarith
  have Ru:R<1:=by dsimp [R];linarith
  let F(x:ℂ)(v:Angle):=poleKernel x v*f v
  have mb(x:ℂ):AEStronglyMeasurable (F x) circleHaar:=(kernel_measurable x).aestronglyMeasurable.mul fi.aestronglyMeasurable
  have der:∀ᵐ v ∂circleHaar,∀x∈ball (0:ℂ) R,HasDerivAt (fun w=>F w v) (poleDerivative f x v) x:=by
    filter_upwards with v;intro x hx;exact pole_point f ((mem_ball_zero_iff.mp hx).trans Ru) v
  have bd:∀ᵐ v ∂circleHaar,∀x∈ball (0:ℂ) R,‖poleDerivative f x v‖≤(1-R)⁻¹^2*‖f v‖:=by
    filter_upwards with v;intro x hx;exact derivative_bound Ru (mem_ball_zero_iff.mp hx) v
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=circleHaar)
    (F:=F) (F':=poleDerivative f) (x₀:=z) (s:=ball (0:ℂ) R) (bound:=fun v=>(1-R)⁻¹^2*‖f v‖)
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr zR))
    (Eventually.of_forall mb) (pole_integrable fi hu) (derivative_measurable fi z) bd
    (fi.norm.const_mul _) der
  exact h.2.differentiableAt

theorem real_kernel {z:ℂ}(hu:‖z‖<1)(v:Angle):
    2*(poleKernel z v).re=1+(1-‖z‖^2)/‖1-z*character v‖^2:=by
  let a:=z*character v
  have norm:‖a‖=‖z‖:=by simp [a,norm_mul,character_norm]
  have den:1-a≠0:=norm_pos_iff.mp ((sub_pos.mpr hu).trans_le (lower_pole v))
  change 2*((1-a)⁻¹).re=_
  rw [←norm]
  change _=1+(1-‖a‖^2)/‖1-a‖^2
  rw [Complex.inv_re,Complex.sq_norm,Complex.sq_norm]
  field_simp [(Complex.normSq_pos.mpr den).ne']
  simp [Complex.normSq_apply];ring

theorem pole_zero {f:Angle→ℝ}:(integralAt (fun v=>(f v:ℂ)) 0)=(∫v,f v ∂circleHaar:ℝ):=by
  simpa only [integralAt,poleKernel,zero_mul,sub_zero,inv_one,one_mul] using (integral_complex_ofReal (μ:=circleHaar) (f:=f))

end CauchyLp
