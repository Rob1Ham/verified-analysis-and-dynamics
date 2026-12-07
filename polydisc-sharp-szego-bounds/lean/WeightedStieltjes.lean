import StieltjesBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
noncomputable section
open Set Real Complex MeasureTheory Filter Function Topology
open scoped ENNReal
namespace PositiveBidisc

def radialArea:Measure ℝ:=unitRadial.withDensity (fun u=>ENNReal.ofReal (1-u))
theorem area_le:radialArea≤unitRadial:=by
  have le:(fun u:ℝ=>ENNReal.ofReal (1-u))≤ᵐ[unitRadial]1:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with u hu
    change ENNReal.ofReal (1-u)≤1;rw [←ENNReal.ofReal_one];apply ENNReal.ofReal_le_ofReal;linarith [hu.1]
  exact (withDensity_mono le).trans_eq withDensity_one
instance : IsFiniteMeasure radialArea:=isFiniteMeasure_of_le unitRadial area_le

theorem area_test {p q:ℝ}(pq:p.HolderConjugate q):∀ᵐ t∂radialArea,
    (∫⁻u,radialK t u*radialW p q u^q ∂radialArea)≤ENNReal.ofReal (p+q)*radialW p q t^q:=by
  filter_upwards [ae_mono area_le (radial_row pq)] with t ht
  exact (lintegral_mono' area_le le_rfl).trans ht

theorem area_power {p q:ℝ}(pq:p.HolderConjugate q)(f:ℝ→ℝ≥0∞)(mf:Measurable f):
    (∫⁻t,(∫⁻u,radialK t u*f u ∂radialArea)^p ∂radialArea)≤ENNReal.ofReal (p+q)^p*(∫⁻u,f u^p ∂radialArea):=by
  have mk:Measurable (uncurry radialK):=by unfold uncurry radialK;fun_prop
  have mw:Measurable (radialW p q):=by
    have ii:Measurable (fun t:ℝ=>if 0<t then t else 1):=measurable_id.ite measurableSet_Ioi measurable_const
    exact ENNReal.measurable_ofReal.comp (ii.pow_const _)
  apply schur_power radialArea radialK mk _ f mw mf (fun x=>(radialW_pos p q x).ne') (fun x=>ENNReal.ofReal_ne_top) pq _ (area_test pq)
  filter_upwards [area_test pq.symm] with t ht
  simpa only [radialW_symm q p,radialK,add_comm t,add_comm q p] using ht

def hilbertRadial (f:ℝ→ℂ)(t:ℝ):ℂ:=∫u,((1/(t+u):ℝ):ℂ)*f u ∂radialArea

theorem hilbert_meas {f:ℝ→ℂ}(hf:Measurable f):Measurable (hilbertRadial f):=by
  have k:Measurable (fun u:ℝ × ℝ=>((1/(u.1+u.2):ℝ):ℂ)*f u.2):=by fun_prop
  exact k.stronglyMeasurable.integral_prod_right'.measurable

theorem hilbert_integrable {f:ℝ→ℂ}{p:ℝ}(hp:1<p)(hf:MemLp f (ENNReal.ofReal p) radialArea){t:ℝ}(tp:0<t):
    Integrable (fun u=>((1/(t+u):ℝ):ℂ)*f u) radialArea:=by
  have one:(1:ℝ≥0∞)≤ENNReal.ofReal p:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hp.le
  apply (hf.integrable one).bdd_mul
  · exact (show Measurable (fun u:ℝ=>((1/(t+u):ℝ):ℂ)) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_mono area_le (ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)))] with u hu
  change ‖((1/(t+u):ℝ):ℂ)‖≤1/t
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity [hu.1])]
  exact one_div_le_one_div_of_le tp (by linarith [hu.1])

theorem weighted_hilbert_meas {p q:ℝ}(pq:p.HolderConjugate q){f:ℝ→ℂ}(meas:Measurable f):
    eLpNorm (hilbertRadial f) (ENNReal.ofReal p) radialArea≤ENNReal.ofReal (p+q)*eLpNorm f (ENNReal.ofReal p) radialArea:=by
  let F(u:ℝ):=‖f u‖ₑ
  have nn:Measurable F:=meas.enorm
  have support:∀ᵐ u∂radialArea,u∈Ioc (0:ℝ) 1:=ae_mono area_le (ae_restrict_mem measurableSet_Ioc)
  have major:∀ᵐ t∂radialArea,‖hilbertRadial f t‖ₑ≤∫⁻u,radialK t u*F u ∂radialArea:=by
    filter_upwards [support] with t ht
    apply (eNorm_integral_le_lintegral_eNorm _).trans_eq
    apply lintegral_congr_ae;filter_upwards [support] with u hu
    have pos:0≤1/(t+u):=by positivity [ht.1,hu.1]
    change ‖((1/(t+u):ℝ):ℂ)*f u‖ₑ=ENNReal.ofReal (1/(t+u))*‖f u‖ₑ
    simp only [←ofReal_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,ENNReal.ofReal_mul pos]
  have hple:=lintegral_mono_ae (major.mono fun t h=>ENNReal.rpow_le_rpow h pq.nonneg)
  have bound:=hple.trans (area_power pq F nn)
  have pow:=ENNReal.rpow_le_rpow bound (one_div_nonneg.mpr pq.nonneg)
  have ep:ENNReal.ofReal p≠0:=(ENNReal.ofReal_pos.mpr pq.pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ep ENNReal.ofReal_ne_top (hilbert_meas meas).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal ep ENNReal.ofReal_ne_top meas.aestronglyMeasurable,ENNReal.toReal_ofReal pq.nonneg]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr pq.nonneg),←ENNReal.rpow_mul,mul_one_div_cancel pq.ne_zero,ENNReal.rpow_one] at pow
  exact pow

theorem weighted_hilbert {p:ℝ}(hp:1<p){f:ℝ→ℂ}(hf:MemLp f (ENNReal.ofReal p) radialArea):
    eLpNorm (hilbertRadial f) (ENNReal.ofReal p) radialArea≤ENNReal.ofReal (p+p/(p-1))*eLpNorm f (ENNReal.ofReal p) radialArea:=by
  let g:=hf.aestronglyMeasurable.mk f
  have eq:f=ᵐ[radialArea]g:=hf.aestronglyMeasurable.ae_eq_mk
  have same:hilbertRadial f=hilbertRadial g:=by
    funext t;apply integral_congr_ae;filter_upwards [eq] with u hu;simp only [hu]
  rw [same,eLpNorm_congr_ae eq]
  exact weighted_hilbert_meas ((Real.holderConjugate_iff_eq_conjExponent hp).2 rfl) hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable

theorem radial_near_one {p:ℝ}(hp:1<p)(pu:p≤2){f:ℝ→ℂ}(hf:MemLp f (ENNReal.ofReal p) radialArea):
    eLpNorm (hilbertRadial f) (ENNReal.ofReal p) radialArea≤ENNReal.ofReal (4/(p-1))*eLpNorm f (ENNReal.ofReal p) radialArea:=by
  have pos:0<p-1:=by linarith
  have k:p+p/(p-1)≤4/(p-1):=by
    apply (le_div_iff₀ pos).2
    rw [add_mul,div_mul_cancel₀ _ pos.ne']
    nlinarith [mul_le_mul pu pu (by linarith) (by norm_num)]
  exact (weighted_hilbert hp hf).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal k) zero_le)

end PositiveBidisc
