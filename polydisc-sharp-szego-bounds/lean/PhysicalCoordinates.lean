import DepthEstimate
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal Interval ComplexConjugate
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000

def inputChart (same:Bool)(q:ℝ × AnglePair):ℂ × ℂ:=
  if same then physicalFacePoint q else (physicalFacePoint (q.1,q.2.swap)).swap

def inputFace (same:Bool):Measure (ℂ × ℂ):=
  if same then PolydiscMoments.circle.prod PolydiscMoments.disk else PolydiscMoments.disk.prod PolydiscMoments.circle

theorem input_chart_cont (same:Bool):Continuous (inputChart same):=by
  cases same <;> unfold inputChart physicalFacePoint coordinate <;> simp only [if_true,if_false,Bool.false_eq_true] <;> fun_prop

theorem angle_reversal :MeasurePreserving (fun z:ℝ × AnglePair=>(z.1,z.2.swap)) polarMeasure polarMeasure:=
  (MeasurePreserving.id radialArea).prod Measure.measurePreserving_swap

theorem physical_input_measure(same:Bool):
    inputFace same=arcScale^2 • polarMeasure.map (inputChart same):=by
  cases same
  · change PolydiscMoments.disk.prod PolydiscMoments.circle=_
    rw [←Measure.prod_swap,physical_face_measure,Measure.map_smul _ measurable_swap.aemeasurable]
    apply congrArg (fun μ:Measure (ℂ × ℂ)=>arcScale^2 • μ)
    change (polarMeasure.map (inputChart true)).map Prod.swap=polarMeasure.map (inputChart false)
    rw [Measure.map_map measurable_swap (input_chart_cont true).measurable]
    conv_lhs=>rw [←angle_reversal.map_eq]
    rw [Measure.map_map (measurable_swap.comp (input_chart_cont true).measurable) angle_reversal.measurable]
    rfl
  · exact physical_face_measure

theorem coordinate_multiply (b c:ℝ)(u v:Angle):
    coordinate b u*conj (coordinate c v)=coordinate (b*c) (u-v):=by
  unfold coordinate;rw [map_mul,Complex.conj_ofReal,mode_character,fourier_neg];push_cast;ring

def pointKernel (ε:ℝ)(z w:ℂ × ℂ):ℂ:=
  BidiscKernel.kernel (((1-ε:ℝ):ℂ)*z.1*conj w.1) (z.2*conj w.2)

theorem point_on_levels (same:Bool)(ε t:ℝ){τ:ℝ}(hu:τ∈Icc 0 1)(u v:AnglePair):
    pointKernel ε (physicalFacePoint (t,u)) (inputChart same (τ,v))=sourcePolarKernel same ε t τ u v:=by
  have e(b:ℝ)(z:Angle):((1-ε:ℝ):ℂ)*coordinate b z=coordinate ((1-ε)*b) z:=by unfold coordinate;push_cast;ring
  cases same <;> simp only [pointKernel,inputChart,physicalFacePoint,sourcePolarKernel,radii,ite_true,ite_false,Bool.false_eq_true,Prod.fst_swap,Prod.snd_swap,Prod.fst,Prod.snd,clamp_eq hu]
  · rw [e,coordinate_multiply,coordinate_multiply];simp
  · rw [e,coordinate_multiply,coordinate_multiply];simp

def faceRegular (same:Bool)(ε:ℝ)(f:ℂ × ℂ→ℂ)(z:ℂ × ℂ):ℂ:=
  ∫w,pointKernel ε z w*f w ∂inputFace same

instance (same:Bool):IsFiniteMeasure (inputFace same):=by
  cases same <;> unfold inputFace <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> infer_instance

def pointArguments (ε:ℝ)(z:(ℂ × ℂ) × (ℂ × ℂ)):ℂ × ℂ:=
  (((1-ε:ℝ):ℂ)*z.1.1*conj z.2.1,z.1.2*conj z.2.2)

theorem point_arguments_meas (ε:ℝ):Measurable (pointArguments ε):=by unfold pointArguments;fun_prop

theorem joint_source_meas (ε:ℝ){F:ℂ × ℂ→ℂ}(m:Measurable F):
    Measurable (fun z:(ℂ × ℂ) × (ℂ × ℂ)=>pointKernel ε z.1 z.2*F z.2):=by
  let K(q:ℂ × ℂ):=BidiscKernel.kernel q.1 q.2
  have kk:Measurable K:=source_kernel_meas
  change Measurable ((K ∘pointArguments ε)*(F ∘Prod.snd))
  exact (kk.comp (point_arguments_meas ε)).mul (m.comp measurable_snd)

theorem physical_fixed_meas (ε:ℝ)(z:ℂ × ℂ){F:ℂ × ℂ→ℂ}(m:Measurable F):
    Measurable (fun w=>pointKernel ε z w*F w):=by
  let J(q:(ℂ × ℂ) × (ℂ × ℂ)):=pointKernel ε q.1 q.2*F q.2
  have hj:Measurable J:=joint_source_meas ε m
  change Measurable (J ∘ fun w=>(z,w))
  exact hj.comp (measurable_const.prodMk measurable_id)

theorem regular_meas (same:Bool)(ε:ℝ){f:ℂ × ℂ→ℂ}(fm:Measurable f):Measurable (faceRegular same ε f):=by
  have h:=(joint_source_meas ε fm).stronglyMeasurable.integral_prod_right' (ν:=inputFace same)
  exact h.measurable

def physicalChartIntegrand(same:Bool)(ε t:ℝ)(F:ℂ × ℂ→ℂ)(u:AnglePair)(q:ℝ × AnglePair):ℂ:=
  sourcePolarKernel same ε t q.1 u q.2*F (inputChart same q)

theorem physical_chart_cont(same:Bool){ε t:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1){F:ℂ × ℂ→ℂ}(cf:Continuous F)(u:AnglePair):
    Continuous (physicalChartIntegrand same ε t F u):=by
  let Φ(q:ℝ × AnglePair): (ℝ × AnglePair) × AnglePair:=((q.1,u),q.2)
  have cp:Continuous Φ:=by unfold Φ;fun_prop
  let K(z:(ℝ × AnglePair) × AnglePair):=sourcePolarKernel same ε t z.1.1 z.1.2 z.2
  have ck:Continuous K:=polar_kernel_cont same he ht
  change Continuous ((K ∘ Φ)*(F ∘ inputChart same))
  exact (ck.comp cp).mul (cf.comp (input_chart_cont same))

theorem point_chart_ae (same:Bool)(ε t:ℝ)(F:ℂ × ℂ→ℂ)(u:AnglePair):
    (fun z=>pointKernel ε (physicalFacePoint (t,u)) (inputChart same z)*F (inputChart same z))=ᵐ[polarMeasure] physicalChartIntegrand same ε t F u:=by
  have on:∀ᵐ z∂polarMeasure,z.1∈Ioc (0:ℝ) 1:=Measure.quasiMeasurePreserving_fst.ae depth_support
  filter_upwards [on] with z hz
  change pointKernel ε (physicalFacePoint (t,u)) (inputChart same (z.1,z.2))*_ = _
  rw [point_on_levels same ε t ⟨hz.1.le,hz.2⟩]
  rfl

theorem physical_regular_value (same:Bool){ε t:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)
    {F:ℂ × ℂ→ℂ}(cf:Continuous F)(u:AnglePair):
    faceRegular same ε F (physicalFacePoint (t,u))=(2*Real.pi)^2 • depthOutput same ε (F ∘inputChart same) (t,u):=by
  let k(w:ℂ × ℂ):=pointKernel ε (physicalFacePoint (t,u)) w*F w
  have km:Measurable k:=physical_fixed_meas ε _ cf.measurable
  change (∫w,k w ∂inputFace same)=_
  rw [physical_input_measure,integral_smul_nnreal_measure,integral_map_of_stronglyMeasurable (f:=k) (input_chart_cont same).measurable km.stronglyMeasurable]
  let G:=physicalChartIntegrand same ε t F u
  have cg:Continuous G:=physical_chart_cont same he ht cf u
  have ae:(fun z=>k (inputChart same z))=ᵐ[polarMeasure] G:=point_chart_ae same ε t F u
  rw [integral_congr_ae ae,integral_prod _ (memLp_one_iff_integrable.mp (depth_compact_mem cg 1))]
  change ((2*Real.pi)^2:ℝ) • (∫τ,∫v,G (τ,v) ∂torusHaar ∂radialArea)=_
  rfl

end CauchyLp
