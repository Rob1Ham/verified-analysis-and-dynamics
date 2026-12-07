import AllHardyTraces
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace NormalFace
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection HardySeries HardyDilation

def transverse (n:ℕ) : Measure (Fin n→ℂ) := Measure.pi (fun _=>disk)
instance (n:ℕ) : IsFiniteMeasure (transverse n) := by unfold transverse;infer_instance

def insert {n:ℕ} (h:Fin (n+1)) (a:Fin n→ℂ) (w:ℂ) : Fin (n+1)→ℂ := h.insertNth w a

theorem face_coordinates {n:ℕ} (h:Fin (n+1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℂ) h)
      (face h) (circle.prod (transverse n)) := by
  simpa [transverse,axis,face,Fin.succAbove_ne] using (measurePreserving_piFinSuccAbove (axis h) h)

theorem chart_coordinates {n:ℕ} (h:Fin (n+1)) :
    MeasurePreserving (fun (p : Prod (Fin n → ℂ) ℂ) =>insert h p.1 p.2)
      ((transverse n).prod circle) (face h) := by
  have swap:=Measure.measurePreserving_swap (μ:=transverse n) (ν:=circle)
  exact (face_coordinates h).symm.comp swap

theorem transverse_inside (n:ℕ) : ∀ᵐ a ∂transverse n,∀j,‖a j‖<1 := by
  rw [ae_all_iff]
  intro j
  have d:∀ᵐ w:ℂ ∂disk,‖w‖<1 := by
    simpa [disk,Metric.mem_ball,dist_zero_right] using
      (ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:ℂ)) (ε:=(1:ℝ))))
  exact (Measure.quasiMeasurePreserving_eval (μ:=fun _ : Fin n=>disk) j).ae d

theorem insert_inside {n:ℕ} (h:Fin (n+1)) {a:Fin n→ℂ} (ha:∀j,‖a j‖<1)
    {w:ℂ} (hw:‖w‖<1) : ∀i,‖insert h a w i‖<1 := by
  intro i
  exact h.succAboveCases (α:=fun i=>‖insert h a w i‖<1)
    (by simpa [insert] using hw) (fun j=>by simpa [insert] using ha j) i

theorem extension_pointwise {n:ℕ} (hn:0<n) {f:L2 n} {u:ℕ→L2 n} (hu:Tendsto u atTop (𝓝 f))
    {z:V n} (hz:∀i,‖z i‖<1) :
    Tendsto (fun m=>extension (u m) z) atTop (𝓝 (extension f z)) := by
  simpa only [extension_pairing hn _ hz] using (tendsto_const_nhds (x:=reprKernel hn hz)).inner hu

end NormalFace
