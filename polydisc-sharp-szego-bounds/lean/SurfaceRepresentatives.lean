import FaceRegularSums
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal Interval ComplexConjugate
namespace CauchyLp
open PositiveBidisc PolydiscMoments HardyFaces
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000

def normalIntegral (ε:ℝ)(f:ℂ × ℂ→ℂ)(z:ℂ × ℂ):ℂ:=
  ∫w,pointKernel ε z w*f w ∂BidiscNormalization.surface

theorem normal_integral_meas (ε:ℝ){f:ℂ × ℂ→ℂ}(fm:Measurable f):Measurable (normalIntegral ε f):=by
  have h:=(joint_source_meas ε fm).stronglyMeasurable.integral_prod_right' (ν:=BidiscNormalization.surface)
  exact h.measurable

theorem sum_eq_normal {ε:ℝ}(he:ε∈Ioc 0 1){F:ℂ × ℂ→ℂ}(cf:Continuous F):
    regularSum ε F=ᵐ[inputFace true]normalIntegral ε F:=by
  have setm:MeasurableSet {z|regularSum ε F z=normalIntegral ε F z}:=
    measurableSet_eq_fun (regular_sum_meas ε cf.measurable) (normal_integral_meas ε cf.measurable)
  rw [physical_input_measure true]
  refine Measure.ae_smul_measure ?_ _
  change ∀ᵐ z∂polarMeasure.map (inputChart true),regularSum ε F z=normalIntegral ε F z
  apply (ae_map_iff (input_chart_cont true).measurable.aemeasurable setm).mpr
  have on:∀ᵐ z∂polarMeasure,z.1∈Ioc (0:ℝ) 1:=Measure.quasiMeasurePreserving_fst.ae depth_support
  filter_upwards [on] with z hz;exact combine_at_chart he hz cf z.2

theorem fin_face_coords (i:Fin 2):MeasurePreserving coords (face i) (inputFace (decide (i=0))):=by
  have m:=measurePreserving_piFinTwo (axis i)
  fin_cases i <;> simpa [coords,face,axis,inputFace] using m

def orientedIntegral (i:Fin 2)(ε:ℝ)(F:ℂ × ℂ→ℂ)(z:ℂ × ℂ):ℂ:=
  if i=0 then normalIntegral ε F z else normalIntegral ε (F ∘Prod.swap) z.swap

theorem oriented_integral_meas (i:Fin 2)(ε:ℝ){F:ℂ × ℂ→ℂ}(m:Measurable F):Measurable (orientedIntegral i ε F):=by
  fin_cases i
  · exact normal_integral_meas ε m
  · exact (normal_integral_meas ε (m.comp measurable_swap)).comp measurable_swap

theorem normal_surface_estimate (i:Fin 2){ε p:ℝ}(he:ε∈Ioc 0 1)(hp:1<p){F:ℂ × ℂ→ℂ}(cf:Continuous F):
    eLpNorm (orientedIntegral i ε F ∘coords) (ENNReal.ofReal p) (face i)≤
      ENNReal.ofReal (8192*exponentLoss p*(p+p/(p-1)))*eLpNorm F (ENNReal.ofReal p) BidiscNormalization.surface:=by
  rw [eLpNorm_comp_measurePreserving (oriented_integral_meas i ε cf.measurable).aestronglyMeasurable (fin_face_coords i)]
  fin_cases i
  · change eLpNorm (normalIntegral ε F) _ (inputFace true)≤_
    rw [←eLpNorm_congr_ae (sum_eq_normal he cf)]
    exact physical_sum_bound hp he cf
  · change eLpNorm (normalIntegral ε (F ∘Prod.swap) ∘Prod.swap) _ (inputFace false)≤_
    rw [eLpNorm_comp_measurePreserving (normal_integral_meas ε (cf.comp continuous_swap).measurable).aestronglyMeasurable (swap_input_measure false),Bool.not_false,
      ←eLpNorm_congr_ae (sum_eq_normal he (cf.comp continuous_swap))]
    have h:=physical_sum_bound hp he (cf.comp continuous_swap)
    rwa [eLpNorm_comp_measurePreserving cf.measurable.aestronglyMeasurable swap_surface_measure] at h

theorem all_kernel_swap (x y:ℂ):BidiscKernel.kernel x y=BidiscKernel.kernel y x:=by
  unfold BidiscKernel.kernel
  apply congrArg (fun b:ℂ=>(1/(2*(Real.pi:ℂ)^2))*b)
  apply intervalIntegral.integral_congr;intro s _
  dsimp only [BidiscKernel.fourTerms];simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem oriented_as_integral (i:Fin 2)(ε:ℝ)(F:ℂ × ℂ→ℂ)(z:Fin 2→ℂ):
    orientedIntegral i ε F (coords z)=
      ∫w,BidiscKernel.kernel (NormalFace.point i (1-ε) z 0*conj w.1) (NormalFace.point i (1-ε) z 1*conj w.2)*F w ∂BidiscNormalization.surface:=by
  fin_cases i
  · simp [orientedIntegral,normalIntegral,pointKernel,NormalFace.point,coords]
  · change (∫v,BidiscKernel.kernel (((1-ε:ℝ):ℂ)*z 1*conj v.1) (z 0*conj v.2)*F v.swap ∂BidiscNormalization.surface)=_
    have trans:=swap_surface_measure.integral_comp (MeasurableEquiv.prodComm : (ℂ × ℂ) ≃ᵐ (ℂ × ℂ)).measurableEmbedding
      (fun v:ℂ × ℂ=>BidiscKernel.kernel (((1-ε:ℝ):ℂ)*z 1*conj v.1) (z 0*conj v.2)*F v.swap)
    rw [←trans];apply integral_congr_ae;filter_upwards with v
    change BidiscKernel.kernel (((1-ε:ℝ):ℂ)*z 1*conj v.2) (z 0*conj v.1)*F v=BidiscKernel.kernel (z 0*conj v.1) (((1-ε:ℝ):ℂ)*z 1*conj v.2)*F v
    rw [all_kernel_swap]

end CauchyLp
