import MixedFaces
import SurfacePower
noncomputable section
open MeasureTheory Set Topology Metric
namespace HardyFaces
open PolydiscMoments

def coords := MeasurableEquiv.piFinTwo (fun _ : Fin 2=>ℂ)

theorem arc_disk : circle.prod disk=BidiscNormalization.faceMeasure.map BidiscNormalization.chart := by
  change (SurfacePower.ang.map SurfacePower.circle).prod disk=
    (SurfacePower.ang.prod disk).map (Prod.map SurfacePower.circle id)
  have m:Measurable SurfacePower.circle:=by unfold SurfacePower.circle;fun_prop
  simpa only [Measure.map_id] using
    Measure.map_prod_map SurfacePower.ang disk m (measurable_id (α:=ℂ))

theorem disk_arc : disk.prod circle=BidiscNormalization.faceMeasure.map (Prod.swap ∘ BidiscNormalization.chart) := by
  rw [←Measure.prod_swap,arc_disk,Measure.map_map measurable_swap BidiscNormalization.chart_continuous.measurable]

theorem two_circle : circle.prod circle=SurfacePower.torus := by
  change (SurfacePower.ang.map SurfacePower.circle).prod (SurfacePower.ang.map SurfacePower.circle)=
    (SurfacePower.ang.prod SurfacePower.ang).map (Prod.map SurfacePower.circle SurfacePower.circle)
  exact Measure.map_prod_map SurfacePower.ang SurfacePower.ang
    (by unfold SurfacePower.circle;fun_prop) (by unfold SurfacePower.circle;fun_prop)

theorem two_surface : MeasurePreserving coords (surface 2) BidiscNormalization.surface := by
  refine ⟨coords.measurable,?_⟩
  rw [surface,Fin.sum_univ_two,Measure.map_add _ _ coords.measurable]
  have e (h:Fin 2) : (face h).map coords=(axis h 0).prod (axis h 1):=(measurePreserving_piFinTwo (axis h)).map_eq
  rw [e,e]
  simpa [axis,BidiscNormalization.surface] using congrArg₂ (·+·) arc_disk disk_arc

theorem two_torus : MeasurePreserving coords (mixed (∅:Finset (Fin 2))) SurfacePower.torus := by
  rw [←two_circle]
  simpa [mixed,choice,coords] using measurePreserving_piFinTwo (choice (∅:Finset (Fin 2)))

end HardyFaces
