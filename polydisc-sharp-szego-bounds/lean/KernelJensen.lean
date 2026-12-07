import CauchyMass
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal
namespace CauchyLp
set_option maxHeartbeats 1200000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem weighted_jensen {X:Type*}[MeasurableSpace X]{μ:Measure X}[IsFiniteMeasure μ]{k f:X→ℝ}{p B:ℝ}(hp:1<p)
    (km:Measurable k)(kn:∀v,0≤k v)(kb:∀v,k v≤B)(mass:(∫v,k v ∂μ)=1)
    (fn:∀ᵐ v ∂μ,0≤f v)(fi:Integrable f μ)(fp:Integrable (fun v=>f v^p) μ):
    (∫v,k v*f v ∂μ)^p≤∫v,k v*f v^p ∂μ:=by
  let h(v:X):ℝ≥0:=⟨k v,kn v⟩
  have hm:Measurable h:=km.subtype_mk
  let ν:=μ.withDensity (fun v=>(h v:ℝ≥0∞))
  have mk(v:X):(h v:ℝ≥0∞)=ENNReal.ofReal (k v):=by
    rw [ENNReal.ofReal_eq_coe_nnreal (kn v)];rfl
  have bounded:∀ᵐ v ∂μ,‖k v‖≤B:=Eventually.of_forall (fun v=>by rw [Real.norm_of_nonneg (kn v)];exact kb v)
  have ki:Integrable k μ:=Integrable.of_bound km.aestronglyMeasurable B bounded
  letI : IsProbabilityMeasure ν:=⟨by
    unfold ν;rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ];simp_rw [mk]
    rw [←ofReal_integral_eq_lintegral_ofReal ki (Eventually.of_forall kn),mass,ENNReal.ofReal_one]⟩
  have shift(G:X→ℝ)(gi:Integrable G μ):Integrable G ν:=by
    apply (integrable_withDensity_iff_integrable_smul hm).mpr
    exact gi.bdd_mul km.aestronglyMeasurable bounded
  have atν:∀ᵐ v ∂ν,f v∈Ici (0:ℝ):=(withDensity_absolutelyContinuous ..).ae_le fn
  have j:=(convexOn_rpow hp.le).map_integral_le (μ:=ν)
      (continuousOn_id.rpow_const (fun _ _=>Or.inr (by linarith))) isClosed_Ici atν (shift _ fi) (shift _ fp)
  have eq(G:X→ℝ):(∫v,G v ∂ν)=∫v,k v*G v ∂μ:=
    integral_withDensity_eq_integral_smul hm G
  change (∫v,f v ∂ν)^p≤∫v,f v^p ∂ν at j
  rwa [eq,eq] at j

theorem kernel_bound {z:ℂ}(hu:‖z‖<1)(v:Angle):
    (poleKernel z v).re≤(1-‖z‖)⁻¹:=by
  apply (Complex.re_le_norm _).trans;rw [poleKernel,norm_inv]
  have b:=lower_pole (z:=z) v
  exact (inv_le_inv₀ ((sub_pos.mpr hu).trans_le b) (sub_pos.mpr hu)).mpr b

theorem real_integral {f:Angle→ℝ}(fi:Integrable f circleHaar){z:ℂ}(zu:‖z‖<1):
    (integralAt (fun v=>(f v:ℂ)) z).re=∫v,(poleKernel z v).re*f v ∂circleHaar:=by
  have cx:Integrable (fun v=>(f v:ℂ)) circleHaar:=Complex.ofRealCLM.integrable_comp fi
  calc _ = (∫v,(poleKernel z v*(f v:ℂ)).re ∂circleHaar):=(integral_re (pole_integrable cx zu)).symm
       _ = _:=by apply integral_congr_ae;filter_upwards with v;simp

theorem positive_at {f:Angle→ℝ}(fi:Integrable f circleHaar)(fn:∀ᵐ v ∂circleHaar,0≤f v)
    {z:ℂ}(zu:‖z‖<1):
    (1/2)*(∫v,f v ∂circleHaar)≤(integralAt (fun v=>(f v:ℂ)) z).re:=by
  rw [real_integral fi zu,←integral_const_mul]
  apply integral_mono_ae (fi.const_mul _)
  · apply fi.bdd_mul (Complex.continuous_re.measurable.comp (kernel_measurable _)).aestronglyMeasurable
    exact Eventually.of_forall (fun v=>by change ‖(poleKernel z v).re‖≤_;rw [Real.norm_of_nonneg (by linarith [positive_kernel zu v])];exact kernel_bound zu v)
  · filter_upwards [fn] with v hv;exact mul_le_mul_of_nonneg_right (positive_kernel zu v) hv

end CauchyLp
