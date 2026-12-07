import CircleBoundary
import FaceCoordinates
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace NormalFace
set_option maxHeartbeats 1200000
open PolydiscMoments PoissonAverages

def diskPoisson (g:ℂ→ℂ) (w:ℂ) : ℂ := Real.circleAverage (poissonKernel 0 w • g) 0 1

theorem disk_reproduces {g:ℂ→ℂ} (hg:DiffContOnCl ℂ g (ball 0 1)) {w:ℂ} (hw:‖w‖<1) :
    diskPoisson g w=g w := hg.circleAverage_poissonKernel_smul (by simpa [mem_ball,dist_zero_right] using hw)

theorem angle_identity (g:ℂ→ℂ) (r a:ℝ) :
    diskPoisson g (circleMap 0 r a) = centered (fun t=>g (circleMap 0 1 t)) r a := by
  let G (t:ℝ):=weight r (t-a) • g (circleMap 0 1 t)
  have per:Function.Periodic G (2*Real.pi) := by
    intro t
    dsimp [G]
    rw [show t+2*Real.pi-a=t-a+2*Real.pi by ring,weight_periodic r (t-a),periodic_circleMap 0 1 t]
  apply congrArg (fun x:ℂ=>(2*Real.pi)⁻¹ • x)
  calc (∫ t in 0..2*Real.pi,poissonKernel 0 (circleMap 0 r a) (circleMap 0 1 t) • g (circleMap 0 1 t)) =
          ∫ t in 0..2*Real.pi,G t := by
         apply intervalIntegral.integral_congr
         intro t _
         exact congrArg (fun x:ℝ=>x • g (circleMap 0 1 t)) (poisson_angle r a t)
       _ = ∫ t in a-Real.pi..a+Real.pi,G t := by
         simpa only [zero_add,show a-Real.pi+2*Real.pi=a+Real.pi by ring] using per.intervalIntegral_add_eq 0 (a-Real.pi)
       _ = ∫ t in -Real.pi..Real.pi,G (a+t) := by
         simpa only [sub_eq_add_neg] using (intervalIntegral.integral_comp_add_left G a (a:=-Real.pi) (b:=Real.pi)).symm
       _ = ∫ t in -Real.pi..Real.pi,weight r t • g (circleMap 0 1 (a+t)) := by
         apply intervalIntegral.integral_congr
         intro t _
         change weight r (a+t-a) • _=_
         rw [show a+t-a=t by ring]

theorem arc_chart : MeasurePreserving (circleMap 0 1)
    (volume.restrict (Ioc 0 (2*Real.pi))) circle := by
  refine ⟨(continuous_circleMap ..).measurable,?_⟩
  unfold circle
  congr 1
  funext t
  simp [circleMap_zero]

theorem angle_locally {g:ℂ→ℂ} (hg:Integrable g circle) :
    LocallyIntegrable (fun t=>g (circleMap 0 1 t)) volume := by
  have int:IntervalIntegrable (fun t=>g (circleMap 0 1 t)) volume 0 (2*Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr (arc_chart.integrable_comp hg.aestronglyMeasurable |>.mpr hg)
  have per:Function.Periodic (fun t=>g (circleMap 0 1 t)) (2*Real.pi):=fun t=>congrArg g (periodic_circleMap 0 1 t)
  intro a
  refine ⟨Ioc (a-1) (a+1),mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Ioc_self,?_⟩
  exact (per.intervalIntegrable₀ (by positivity) int ..).1

theorem angular_boundary {g:ℂ→ℂ} (hg:Integrable g circle) :
    ∀ᵐ a:ℝ,Tendsto (fun r=>diskPoisson g (circleMap 0 r a)) (𝓝[<] 1) (𝓝 (g (circleMap 0 1 a))) := by
  simpa only [angle_identity] using ae_centered_limit (angle_locally hg)

theorem arc_ae (P:ℂ→Prop) :
    (∀ᵐ v ∂circle,P v) ↔ ∀ᵐ t ∂volume.restrict (Ioc 0 (2*Real.pi)), P (circleMap 0 1 t) := by
  let s:=Ioc (0:ℝ) (2*Real.pi)
  let g:s→ℂ:=fun t=>circleMap 0 1 t
  have em:MeasurableEmbedding g := by
    apply ContinuousOn.measurableEmbedding (s:=s) measurableSet_Ioc (continuous_circleMap 0 1).continuousOn
    have inj:=injOn_circleMap_of_abs_sub_le (c:=0) (a:=0) (b:=2*Real.pi) one_ne_zero
      (by rw [zero_sub,abs_neg,abs_of_pos (by positivity)])
    rw [uIoc_of_le (by positivity)] at inj
    exact inj
  have eq:(Measure.comap ((↑):s→ℝ) volume).map g=circle := by
    calc _=(volume.restrict s).map (circleMap 0 1) := by
           rw [←map_comap_subtype_coe (s:=s) measurableSet_Ioc volume,
             Measure.map_map (continuous_circleMap 0 1).measurable measurable_subtype_coe]
           rfl
         _=circle := arc_chart.map_eq
  rw [←eq,em.ae_map_iff,ae_restrict_iff_subtype measurableSet_Ioc]

theorem disk_boundary {g:ℂ→ℂ} (hg:Integrable g circle) :
    ∀ᵐ v ∂circle,Tendsto (fun r:ℝ=>diskPoisson g ((r:ℂ)*v)) (𝓝[<] 1) (𝓝 (g v)) := by
  apply (arc_ae _).mpr
  filter_upwards [ae_restrict_of_ae (μ:=volume) (angular_boundary hg)] with t ht
  simpa only [circleMap_zero,Complex.ofReal_one,one_mul] using ht

end NormalFace
