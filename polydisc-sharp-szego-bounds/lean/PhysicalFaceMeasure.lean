import PhysicalPolarArea
import TorusJournal
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem physical_circle_measure :PolydiscMoments.circle=arcScale • circleHaar.map (coordinate 1):=by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  rw [integral_smul_nnreal_measure,integral_map_of_stronglyMeasurable (f:=fun z=>g z) (coordinate_cont 1).measurable g.continuous.stronglyMeasurable]
  unfold PolydiscMoments.circle
  rw [integral_map_of_stronglyMeasurable (f:=fun z=>g z) (by fun_prop) g.continuous.stronglyMeasurable]
  change (∫x,g (Complex.exp ((x:ℂ)*I)) ∂SurfacePower.ang)=(2*Real.pi)*(∫u,g (coordinate 1 u) ∂circleHaar)
  simpa [SurfacePower.circle] using real_angle_integral (fun z=>g z) 1

def physicalFacePoint (z:ℝ × AnglePair):ℂ × ℂ:=(coordinate 1 z.2.2,coordinate (1-z.1) z.2.1)

theorem face_reorder:MeasurePreserving (fun z:ℝ × AnglePair=>(z.2.2,(z.1,z.2.1)))
    (radialArea.prod torusHaar) (circleHaar.prod (radialArea.prod circleHaar)):=by
  let E:(ℝ × Angle) × Angle ≃ᵐ ℝ × AnglePair:=MeasurableEquiv.prodAssoc
  have cot:MeasurePreserving E ((radialArea.prod circleHaar).prod circleHaar) (radialArea.prod torusHaar):=
    measurePreserving_prodAssoc radialArea circleHaar circleHaar
  have inv:=MeasurePreserving.symm E cot
  exact Measure.measurePreserving_swap.comp inv

theorem physical_face_measure :(PolydiscMoments.circle.prod PolydiscMoments.disk)=
    arcScale^2 • (radialArea.prod torusHaar).map physicalFacePoint:=by
  rw [physical_circle_measure,physical_disk_measure,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,←sq,
    Measure.map_prod_map _ _ (coordinate_cont 1).measurable disk_polar_cont.measurable]
  apply congrArg (fun μ:Measure (ℂ × ℂ)=>arcScale^2 • μ)
  rw [←face_reorder.map_eq,Measure.map_map ((coordinate_cont 1).measurable.prodMap disk_polar_cont.measurable) face_reorder.measurable]
  rfl

end CauchyLp
