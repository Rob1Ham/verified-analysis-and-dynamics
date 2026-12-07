import AngularCoefficients
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
noncomputable section
open Set Complex Real MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
open PositiveBidisc
set_option maxHeartbeats 1200000

def kernelWeight (y:ℂ)(s:ℂ):ℂ:=s/(1-y*s)^2
def kernelSlope (y:ℂ)(s:ℂ):ℂ:=(1-y*s)⁻¹^2+(2*y*s)/(1-y*s)^3
def primitiveFactor (x:ℂ)(s:ℂ):ℂ:=s/(1-x*s)
def kernelRemainder (y:ℂ)(s:ℝ):ℂ:=(s:ℂ)*kernelSlope y s

theorem safe_parameter {y:ℂ}(hy:‖y‖<1){s:ℝ}(hs:s∈Icc 0 1):
    1-y*(s:ℂ)≠0:=norm_pos_iff.mp ((sub_pos.mpr hy).trans_le (denominator_lower hy.le hs.1 hs.2))
theorem weight_deriv {y z:ℂ}(den:1-y*z≠0):
    HasDerivAt (kernelWeight y) (kernelSlope y z) z:=by
  have dv:=((hasDerivAt_id z).const_mul y).const_sub (1:ℂ)
  have di:=(hasDerivAt_id z).div (dv.pow 2) (pow_ne_zero _ den)
  convert di using 1
  · rfl
  · unfold kernelSlope;dsimp;field_simp [den];ring
theorem factor_deriv {x z:ℂ}(den:1-x*z≠0):
    HasDerivAt (primitiveFactor x) ((1-x*z)⁻¹^2) z:=by
  have dv:=((hasDerivAt_id z).const_mul x).const_sub (1:ℂ)
  have di:=(hasDerivAt_id z).div dv den
  convert di using 1
  · rfl
  · dsimp;field_simp [den];ring

theorem kernel_reduction {x y:ℂ}(hx:‖x‖<1)(hy:‖y‖<1):
    BidiscKernel.kernel x y=(1/(2*(Real.pi:ℂ)^2))*(
      (1-y)⁻¹^2*(1-x)⁻¹-∫s in (0:ℝ)..1,kernelRemainder y s*(1-x*(s:ℂ))⁻¹):=by
  let U(s:ℝ):=kernelWeight y (s:ℂ)
  let V(s:ℝ):=primitiveFactor x (s:ℂ)
  let U'(s:ℝ):=kernelSlope y (s:ℂ)
  let V'(s:ℝ):=(1-x*(s:ℂ))⁻¹^2
  have u(s:ℝ)(hs:s∈uIcc 0 1):HasDerivAt U (U' s) s:=by
    rw [uIcc_of_le zero_le_one] at hs;exact (weight_deriv (safe_parameter hy hs)).comp_ofReal
  have v(s:ℝ)(hs:s∈uIcc 0 1):HasDerivAt V (V' s) s:=by
    rw [uIcc_of_le zero_le_one] at hs;exact (factor_deriv (safe_parameter hx hs)).comp_ofReal
  have d (a:ℂ):Continuous (fun s:ℝ=>1-a*(s:ℂ)):=continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have ic(a:ℂ)(ha:‖a‖<1):ContinuousOn (fun s:ℝ=>(1-a*(s:ℂ))⁻¹) (uIcc 0 1):=by
    apply (d a).continuousOn.inv₀;rw [uIcc_of_le zero_le_one];exact fun _ h=>safe_parameter ha h
  have cU:ContinuousOn U' (uIcc 0 1):=by
    unfold U' kernelSlope
    apply ((ic y hy).pow 2).add
    exact (continuous_const.mul Complex.continuous_ofReal).continuousOn.div ((d y).pow 3).continuousOn
      (fun s hs=>pow_ne_zero _ (safe_parameter hy ((uIcc_of_le (zero_le_one : (0:ℝ)≤1)) ▸ hs)))
  have ibp:=intervalIntegral.integral_mul_deriv_eq_deriv_mul u v cU.intervalIntegrable ((ic x hx).pow 2).intervalIntegrable
  rw [BidiscKernel.compact_form hx hy]
  congr 1
  calc (∫s in (0:ℝ)..1,BidiscKernel.compact x y s)=∫s in (0:ℝ)..1,U s*V' s:=by
         apply intervalIntegral.integral_congr;intro s hs;rw [uIcc_of_le zero_le_one] at hs
         dsimp [U,V',BidiscKernel.compact,kernelWeight];field_simp [safe_parameter hx hs,safe_parameter hy hs]
       _ = U 1*V 1-U 0*V 0-∫s in (0:ℝ)..1,U' s*V s:=ibp
       _ = _:=by
         have edge:U 1*V 1-U 0*V 0=(1-y)⁻¹^2*(1-x)⁻¹:=by simp [U,V,kernelWeight,primitiveFactor,inv_pow]
         rw [edge];apply congrArg (fun v:ℂ=>(1-y)⁻¹^2*(1-x)⁻¹-v)
         apply intervalIntegral.integral_congr;intro s _;unfold U' V primitiveFactor kernelRemainder;ring

end CauchyLp
