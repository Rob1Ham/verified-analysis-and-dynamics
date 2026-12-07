import PhysicalOperator
import PairIntegral
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal Interval ComplexConjugate
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem pair_surface_decomposition :BidiscNormalization.surface=inputFace true+inputFace false:=by
  change _=PolydiscMoments.circle.prod PolydiscMoments.disk+PolydiscMoments.disk.prod PolydiscMoments.circle
  rw [HardyFaces.arc_disk,HardyFaces.disk_arc];rfl

theorem swap_input_measure (same:Bool):
    MeasurePreserving Prod.swap (inputFace same) (inputFace (!same)):=by
  cases same <;> exact Measure.measurePreserving_swap

theorem swap_surface_measure :MeasurePreserving Prod.swap BidiscNormalization.surface BidiscNormalization.surface:=by
  refine ⟨measurable_swap,?_⟩
  rw [pair_surface_decomposition,Measure.map_add _ _ measurable_swap,(swap_input_measure true).map_eq,(swap_input_measure false).map_eq]
  exact add_comm ..

def regularSum(ε:ℝ)(f:ℂ × ℂ→ℂ):ℂ × ℂ→ℂ:=faceRegular true ε f+faceRegular false ε f

theorem regular_sum_meas (ε:ℝ){f:ℂ × ℂ→ℂ}(fm:Measurable f):Measurable (regularSum ε f):=
  (regular_meas true ε fm).add (regular_meas false ε fm)

theorem physical_sum_bound {p ε:ℝ}(hp:1<p)(he:ε∈Ioc 0 1){f:ℂ × ℂ→ℂ}(cf:Continuous f):
    eLpNorm (regularSum ε f) (ENNReal.ofReal p) (inputFace true)≤
      ENNReal.ofReal (8192*exponentLoss p*(p+p/(p-1)))*eLpNorm f (ENNReal.ofReal p) BidiscNormalization.surface:=by
  let C:=4096*exponentLoss p*(p+p/(p-1))
  let P:=ENNReal.ofReal p
  have loss:=loss_pos hp
  have cn:0≤C:=by unfold C;positivity
  have pi:1≤P:=by dsimp [P];exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have b(same:Bool):eLpNorm (faceRegular same ε f) P (inputFace true)≤ENNReal.ofReal C*eLpNorm f P BidiscNormalization.surface:=by
    apply (physical_regular_estimate same hp he cf).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pair_surface_decomposition]
    cases same
    · exact eLpNorm_le_add_measure_left f _ _
    · exact eLpNorm_le_add_measure_right f _ _
  apply (eLpNorm_add_le pi).trans
  calc _≤ENNReal.ofReal C*eLpNorm f P BidiscNormalization.surface+ENNReal.ofReal C*eLpNorm f P BidiscNormalization.surface:=add_le_add (b true) (b false)
       _=_:=by rw [←add_mul,←ENNReal.ofReal_add cn cn];congr 2;unfold C;ring

theorem integrable_point_on_face (same:Bool){ε t:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)
    {F:ℂ × ℂ→ℂ}(cf:Continuous F)(u:AnglePair):
    Integrable (fun w=>pointKernel ε (physicalFacePoint (t,u)) w*F w) (inputFace same):=by
  let k(w:ℂ × ℂ):=pointKernel ε (physicalFacePoint (t,u)) w*F w
  have km:Measurable k:=physical_fixed_meas ε _ cf.measurable
  let G:=physicalChartIntegrand same ε t F u
  have cg:Continuous G:=physical_chart_cont same he ht cf u
  have ae:(fun z=>k (inputChart same z))=ᵐ[polarMeasure] G:=point_chart_ae same ε t F u
  rw [physical_input_measure]
  apply Integrable.smul_measure_nnreal
  apply (integrable_map_measure km.aestronglyMeasurable (input_chart_cont same).measurable.aemeasurable).mpr
  exact (memLp_one_iff_integrable.mp (depth_compact_mem cg 1)).congr ae.symm

theorem combine_at_chart {ε t:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1){F:ℂ × ℂ→ℂ}(cf:Continuous F)(u:AnglePair):
    regularSum ε F (physicalFacePoint (t,u))=∫w,pointKernel ε (physicalFacePoint (t,u)) w*F w ∂BidiscNormalization.surface:=by
  rw [pair_surface_decomposition,integral_add_measure (integrable_point_on_face true he ht cf u) (integrable_point_on_face false he ht cf u)];rfl

end CauchyLp
