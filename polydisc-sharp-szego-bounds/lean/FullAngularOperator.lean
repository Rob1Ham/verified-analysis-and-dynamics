import ContinuousMixtures
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1200000

def angularOperator (r:ℝ)(y:ℂ)(f:Angle→ℂ)(u:Angle):ℂ:=
  ∫v,BidiscKernel.kernel ((r:ℂ)*fourier 1 (u-v)) y*f v ∂circleHaar

theorem interchange {r:ℝ}(hr:r∈Ico 0 1){y:ℂ}(hy:‖y‖<1){f:Angle→ℂ}(fi:Integrable f circleHaar)(u:Angle):
    (∫v,(∫s in (0:ℝ)..1,kernelRemainder y s*poleKernel (((r*s:ℝ):ℂ)*fourier 1 u) v)*f v ∂circleHaar)=
      ∫s in (0:ℝ)..1,kernelRemainder y s*smoothed (r*s) f u:=by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  letI:IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (by simp)
  let A(k:ℝ × Angle):=kernelRemainder y k.1*poleKernel (((r*k.1:ℝ):ℂ)*fourier 1 u) k.2*f k.2
  have km:Measurable (fun k:ℝ × Angle=>kernelRemainder y k.1*poleKernel (((r*k.1:ℝ):ℂ)*fourier 1 u) k.2):=by
    unfold poleKernel character kernelRemainder kernelSlope;fun_prop
  have co:ContinuousOn (kernelRemainder y) (Icc 0 1):=by simpa [uIcc_of_le zero_le_one] using weighted_continuous hy
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn co
  have on:∀ᵐ z:ℝ × Angle ∂μ.prod circleHaar,z.1∈Ioc (0:ℝ) 1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have ai:Integrable A (μ.prod circleHaar):=by
    apply (fi.comp_snd μ).bdd_mul km.aestronglyMeasurable (c:=(abs C)*(1-r)⁻¹)
    filter_upwards [on] with k hk
    have hs:k.1∈Icc (0:ℝ) 1:=⟨hk.1.le,hk.2⟩
    have zn:‖(((r*k.1:ℝ):ℂ)*fourier 1 u)‖=r*k.1:=by simp [norm_mul,Circle.norm_coe,Real.norm_of_nonneg (mul_nonneg hr.1 hs.1),Real.norm_of_nonneg hr.1,Real.norm_of_nonneg hs.1]
    have zbound:=lower_pole (z:=((r*k.1:ℝ):ℂ)*fourier 1 u) k.2
    rw [zn] at zbound
    have den:1-r≤‖1-(((r*k.1:ℝ):ℂ)*fourier 1 u)*character k.2‖:=(sub_le_sub_left (mul_le_of_le_one_right hr.1 hs.2) 1).trans zbound
    rw [norm_mul,poleKernel,norm_inv]
    exact mul_le_mul ((hC k.1 hs).trans (le_abs_self _))
      ((inv_le_inv₀ ((sub_pos.mpr hr.2).trans_le den) (sub_pos.mpr hr.2)).mpr den) (by positivity) (abs_nonneg _)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  calc _ = ∫v,∫s,A (s,v) ∂μ ∂circleHaar:=by
         apply integral_congr_ae;filter_upwards with v
         rw [←integral_mul_const]
       _ = ∫s,∫v,A (s,v) ∂circleHaar ∂μ:=(integral_integral_swap ai).symm
       _ = _:=by
         apply integral_congr_ae;filter_upwards with s
         rw [smoothed,integralAt,←integral_const_mul];apply integral_congr_ae;filter_upwards with v;unfold A;ring

theorem actual_kernel {r:ℝ}(hr:r∈Ico 0 1){y:ℂ}(hy:‖y‖<1){f:Angle→ℂ}(fi:Integrable f circleHaar)(u:Angle):
    angularOperator r y f u=(1/(2*(Real.pi:ℂ)^2))*seriesMixture hr fi y u:=by
  let x(v:Angle):=(r:ℂ)*fourier 1 (u-v)
  have xu(v:Angle):‖x v‖<1:=by simpa [x,norm_mul,Circle.norm_coe,Real.norm_of_nonneg hr.1] using hr.2
  have eq(s:ℝ)(v:Angle):(1-x v*(s:ℂ))⁻¹=poleKernel (((r*s:ℝ):ℂ)*fourier 1 u) v:=by
    unfold x poleKernel character;rw [mode_character];push_cast;ring
  let B(v:Angle):=(∫s in (0:ℝ)..1,kernelRemainder y s*poleKernel (((r*s:ℝ):ℂ)*fourier 1 u) v)*f v
  have integrableB:Integrable B circleHaar:=by
    have bound(v:Angle):‖∫s in (0:ℝ)..1,kernelRemainder y s*poleKernel (((r*s:ℝ):ℂ)*fourier 1 u) v‖≤
        (∫s in (0:ℝ)..1,‖kernelRemainder y s‖)*(1-r)⁻¹:=by
      have c:ContinuousOn (fun s:ℝ=>poleKernel (((r*s:ℝ):ℂ)*fourier 1 u) v) (uIcc 0 1):=by
        simp_rw [←eq];apply ContinuousOn.inv₀ (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        intro s hs;rw [uIcc_of_le zero_le_one] at hs;exact safe_parameter (xu v) hs
      rw [←intervalIntegral.integral_mul_const]
      apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      apply intervalIntegral.integral_mono_on zero_le_one ((weighted_continuous hy).mul c).norm.intervalIntegrable ((weighted_continuous hy).norm.intervalIntegrable.mul_const _)
      intro s hs;change ‖kernelRemainder y s*poleKernel (((r*s:ℝ):ℂ)*fourier 1 u) v‖≤_;rw [norm_mul,←eq,norm_inv]
      have den:1-r≤‖1-x v*(s:ℂ)‖:=by
        have a:=denominator_lower (xu v).le hs.1 hs.2
        simpa [x,norm_mul,Circle.norm_coe,Real.norm_of_nonneg hr.1] using a
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ ((sub_pos.mpr hr.2).trans_le den) (sub_pos.mpr hr.2)).mpr den) (norm_nonneg _)
    apply fi.bdd_mul _ (Eventually.of_forall bound)
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right' (f:=fun k:Angle × ℝ=>kernelRemainder y k.2*poleKernel (((r*k.2:ℝ):ℂ)*fourier 1 u) k.1)
    apply Measurable.stronglyMeasurable
    unfold kernelRemainder kernelSlope poleKernel character;fun_prop
  have zu:‖(r:ℂ)*fourier 1 u‖<1:=by simpa [norm_mul,Circle.norm_coe,Real.norm_of_nonneg hr.1] using hr.2
  have A:=pole_integrable fi zu
  have A':Integrable (fun v=>(1-y)⁻¹^2*poleKernel ((r:ℂ)*fourier 1 u) v*f v) circleHaar:=by
    simpa only [mul_assoc] using A.const_mul ((1-y)⁻¹^2)
  rw [series_value hr fi hy u,angularOperator]
  have identity(v:Angle):BidiscKernel.kernel (x v) y*f v=(1/(2*(Real.pi:ℂ)^2))*
      ((1-y)⁻¹^2*poleKernel ((r:ℂ)*fourier 1 u) v*f v-B v):=by
    rw [kernel_reduction (xu v) hy];unfold B;simp_rw [eq]
    have edge:=eq 1 v;simp only [ofReal_one,mul_one] at edge;rw [edge];ring
  change (∫v,BidiscKernel.kernel (x v) y*f v ∂circleHaar)=_
  simp_rw [identity];rw [integral_const_mul,integral_sub A' integrableB]
  simp only [mul_assoc,integral_const_mul,B,interchange hr hy fi u,smoothed,integralAt]

end CauchyLp
