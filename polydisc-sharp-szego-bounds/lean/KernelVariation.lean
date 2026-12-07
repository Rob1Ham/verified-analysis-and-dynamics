import CompactCauchyKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open Set Complex Real MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
open PositiveBidisc
set_option maxHeartbeats 1200000

theorem chord_control {y:ℂ}(hy:‖y‖≤1){s:ℝ}(hs:s∈Icc 0 1):
    1-s≤‖1-y*(s:ℂ)‖ ∧ ‖1-y‖≤2*‖1-y*(s:ℂ)‖:=by
  have zn:=norm_sub_norm_le (1:ℂ) (y*(s:ℂ))
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1] at zn
  have first:1-s≤‖1-y*(s:ℂ)‖:=by linarith [mul_le_mul_of_nonneg_right hy hs.1]
  have eq:1-y=(1-y*(s:ℂ))-(1-(s:ℂ))*y:=by ring
  have tri:=norm_sub_le (1-y*(s:ℂ)) ((1-(s:ℂ))*y)
  rw [←eq,norm_mul,←ofReal_one,←ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hs.2)] at tri
  simp only [ofReal_one] at tri
  exact ⟨first,by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hs.2) hy]⟩

theorem slope_majorant {y:ℂ}(hy:‖y‖<1){s:ℝ}(hs:s∈Icc 0 1):
    ‖kernelRemainder y s‖≤4/‖1-y‖^2+54/(‖1-y‖+1-s)^3:=by
  let B:=‖1-y‖;let D:=‖1-y*(s:ℂ)‖
  have bp:0<B:=norm_pos_iff.mpr (by intro h;rw [←sub_eq_zero.mp h,norm_one] at hy;exact lt_irrefl _ hy)
  have dp:0<D:=norm_pos_iff.mpr (safe_parameter hy hs)
  have c:=chord_control hy.le hs
  have bD:B≤2*D:=c.2
  have bT:B+1-s≤3*D:=by linarith [c.1]
  have tpos:0<B+1-s:=by linarith [hs.2]
  have ta:(1:ℝ)/D^2≤4/B^2:=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ bp.le bD 2]
  have tb:(2:ℝ)/D^3≤54/(B+1-s)^3:=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ tpos.le bT 3]
  have next:‖kernelSlope y (s:ℂ)‖≤1/D^2+2/D^3:=by
    unfold kernelSlope
    apply (norm_add_le ..).trans (add_le_add _ _)
    · simp only [norm_pow,norm_inv,inv_pow,one_div];exact le_rfl
    · rw [norm_div,norm_pow,norm_mul,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg hs.1]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_of_le_one_right (by positivity :0≤2*‖y‖) hs.2]
  unfold kernelRemainder;rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1]
  exact ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans next).trans (add_le_add ta tb)

theorem cube_integral {B:ℝ}(bp:0<B):
    (∫s in (0:ℝ)..1,1/(B+1-s)^3)≤1/(2*B^2):=by
  let F(s:ℝ):=1/(2*(B+1-s)^2)
  have h(s:ℝ)(hs:s∈uIcc 0 1):HasDerivAt F (1/(B+1-s)^3) s:=by
    rw [uIcc_of_le zero_le_one] at hs
    have d:HasDerivAt (fun t:ℝ=>B+1-t) (-1) s:=by simpa using (hasDerivAt_id s).const_sub (B+1)
    have pp:0<B+1-s:=by linarith [hs.2]
    convert (hasDerivAt_const s (1:ℝ)).div ((d.pow 2).const_mul 2) (by change 2*(B+1-s)^2≠0;positivity) using 1
    dsimp;field_simp [pp.ne'];ring
  have cont:ContinuousOn (fun s:ℝ=>1/(B+1-s)^3) (uIcc 0 1):=by
    apply continuousOn_const.div ((continuous_const.sub continuous_id).pow 3).continuousOn
    intro s hs;rw [uIcc_of_le zero_le_one] at hs
    exact pow_ne_zero _ (by linarith [hs.2] : B+1-s≠0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h cont.intervalIntegrable]
  simp only [F,add_sub_cancel_right,sub_zero];exact sub_le_self _ (by positivity)

theorem kernel_total_variation {y:ℂ}(hy:‖y‖<1):
    ‖(1-y)⁻¹^2‖+(∫s in (0:ℝ)..1,‖kernelRemainder y s‖)≤32/‖1-y‖^2:=by
  let B:=‖1-y‖
  have bp:0<B:=norm_pos_iff.mpr (by intro h;rw [←sub_eq_zero.mp h,norm_one] at hy;exact lt_irrefl _ hy)
  have c(s:ℝ)(hs:s∈uIcc 0 1):1-y*(s:ℂ)≠0:=by rw [uIcc_of_le zero_le_one] at hs;exact safe_parameter hy hs
  have den:Continuous (fun s:ℝ=>1-y*(s:ℂ)):=continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have ir:ContinuousOn (kernelRemainder y) (uIcc 0 1):=by
    unfold kernelRemainder kernelSlope;apply Complex.continuous_ofReal.continuousOn.mul
    exact ((den.continuousOn.inv₀ c).pow 2).add ((continuous_const.mul Complex.continuous_ofReal).continuousOn.div (den.pow 3).continuousOn (fun s hs=>pow_ne_zero _ (c s hs)))
  have m:ContinuousOn (fun s:ℝ=>1/(B+1-s)^3) (uIcc 0 1):=by
    apply continuousOn_const.div ((continuous_const.sub continuous_id).pow 3).continuousOn
    intro s hs;rw [uIcc_of_le zero_le_one] at hs;exact pow_ne_zero _ (by linarith [hs.2]:B+1-s≠0)
  have h:=intervalIntegral.integral_mono_on (μ:=volume) zero_le_one ir.norm.intervalIntegrable
    (intervalIntegrable_const.add (m.intervalIntegrable.const_mul 54))
    (g:=fun s=>4/B^2+54*(1/(B+1-s)^3)) (by intro s hs;simpa [B,div_eq_mul_inv] using slope_majorant hy hs)
  rw [intervalIntegral.integral_add intervalIntegrable_const (m.intervalIntegrable.const_mul 54),intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at h
  rw [norm_pow,norm_inv,inv_pow];change (B^2)⁻¹+_≤32/B^2
  have cb:=cube_integral bp
  simp only [sub_zero,one_smul] at h
  calc _ ≤ (B^2)⁻¹+(4/B^2+54*(1/(2*B^2))):=add_le_add_right (h.trans (add_le_add_right (mul_le_mul_of_nonneg_left cb (by norm_num : (0:ℝ)≤54)) _)) _
       _ = _:=by ring

end CauchyLp
