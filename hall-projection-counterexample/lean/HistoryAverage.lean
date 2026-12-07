import JointIncrement
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace HallBrownian
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- An error bounded at every fixed history stays bounded after averaging with
the actual joint law of old observations and their independent fresh increment. -/
theorem history_average {H : Ω → X} {Z : Ω → Y}
    (hm : Measurable H) (zm : Measurable Z) (ind : IndepFun H Z P)
    (F : X × Y → ℝ) (fm : Measurable F) {M η : ℝ} (bounded : ∀ p,|F p|≤M)
    (localError : ∀ h,|∫ ω,F (h,Z ω) ∂P|≤η) :
    Integrable (fun ω => F (H ω,Z ω)) P ∧ |∫ ω,F (H ω,Z ω) ∂P|≤η := by
  let μ := P.map H
  let ν := P.map Z
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff zm.aemeasurable).2 inferInstance
  have pair := hm.prodMk zm
  have split : P.map (fun ω => (H ω,Z ω))=μ.prod ν := ind.map_prod_eq_prod_map_map hm.aemeasurable zm.aemeasurable
  have fi : Integrable F (μ.prod ν) := (integrable_const M).mono' fm.aestronglyMeasurable
    (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using bounded p))
  have eq : (∫ ω,F (H ω,Z ω) ∂P)=∫ h,∫ z,F (h,z) ∂ν ∂μ := by
    rw [←integral_map pair.aemeasurable fm.aestronglyMeasurable,split,integral_prod F fi]
  have ints : Integrable (fun ω => F (H ω,Z ω)) P := (integrable_const M).mono'
    (fm.comp pair).aestronglyMeasurable (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using bounded (H ω,Z ω)))
  refine ⟨ints,?_⟩
  rw [eq]
  calc _ ≤ ∫ h,|∫ z,F (h,z) ∂ν| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun h => ∫ z,F (h,z) ∂ν)
       _ ≤ ∫ _,η ∂μ := by
          apply integral_mono_ae fi.integral_prod_left.abs (integrable_const _)
          apply ae_of_all
          intro h
          change |∫ z,F (h,z) ∂ν|≤η
          have fmh : Measurable (fun z => F (h,z)) := fm.comp (measurable_const.prodMk measurable_id)
          rw [show (∫ z,F (h,z) ∂ν)=(∫ ω,F (h,Z ω) ∂P) from integral_map zm.aemeasurable fmh.aestronglyMeasurable]
          exact localError h
       _ = _ := by simp

end HallBrownian
