import KernelBounds
import AnalyticDisc

noncomputable section
open MeasureTheory Set Filter Topology Metric
open PolydiscMoments
namespace HardyFaces
set_option maxHeartbeats 700000

def choice {n:ℕ} (d:Finset (Fin n)) (i:Fin n) : Measure ℂ := if i∈d then disk else circle
def mixed {n:ℕ} (d:Finset (Fin n)) : Measure (Fin n→ℂ) := Measure.pi (choice d)
instance {n:ℕ} (d:Finset (Fin n)) (i:Fin n) : IsFiniteMeasure (choice d i) := by unfold choice;split <;> infer_instance
instance {n:ℕ} (d:Finset (Fin n)) : IsFiniteMeasure (mixed d) := by unfold mixed;infer_instance

theorem supported {n:ℕ} (d:Finset (Fin n)) : ∀ᵐ z ∂mixed d,∀i,‖z i‖≤1 := by
  rw [ae_all_iff]
  intro i
  have circ : ∀ᵐ w:ℂ ∂circle,‖w‖≤1 := by
    rw [circle,ae_map_iff (by fun_prop) (isClosed_le continuous_norm continuous_const).measurableSet]
    exact Eventually.of_forall (fun t=>(Complex.norm_exp_ofReal_mul_I t).le)
  have di:∀ᵐ w:ℂ ∂disk,‖w‖≤1:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:ℂ)) (ε:=1))] with w hw
    exact (mem_ball_zero_iff.1 hw).le
  have q:∀ᵐ w ∂choice d i,‖w‖≤1 := by unfold choice;split <;> assumption
  exact (Measure.quasiMeasurePreserving_eval (choice d) i).ae q

theorem coordinate_step {n:ℕ} {d:Finset (Fin (n+1))} {h:Fin (n+1)} (hh:h∉d)
    {G:(Fin (n+1)→ℂ)→ℝ} (mg:Measurable G) {B:ℝ} (bd:∀ z,‖G z‖≤B)
    (slice:∀a:Fin n→ℂ,(∀j,‖a j‖≤1)→(∫ w,G (h.insertNth w a) ∂disk)≤(∫ w,G (h.insertNth w a) ∂circle)/2) :
    (∫z,G z ∂mixed (Insert.insert h d))≤(∫z,G z ∂mixed d)/2 := by
  let rem:Measure (Fin n→ℂ):=Measure.pi (fun i=>choice d (h.succAbove i))
  have fst : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℂ) h)
      (mixed (Insert.insert h d)) (disk.prod rem) := by
    simpa [mixed,rem,choice,Fin.succAbove_ne] using measurePreserving_piFinSuccAbove (choice (Insert.insert h d)) h
  have snd : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℂ) h)
      (mixed d) (circle.prod rem) := by
    simpa [mixed,rem,choice,hh] using measurePreserving_piFinSuccAbove (choice d) h
  let H (p:Prod (Fin n→ℂ) ℂ):=G (h.insertNth p.2 p.1)
  have c1:MeasurePreserving (fun p:Prod (Fin n→ℂ) ℂ=>h.insertNth p.2 p.1) (rem.prod disk) (mixed (Insert.insert h d)) :=
    fst.symm.comp Measure.measurePreserving_swap
  have c2:MeasurePreserving (fun p:Prod (Fin n→ℂ) ℂ=>h.insertNth p.2 p.1) (rem.prod circle) (mixed d) :=
    snd.symm.comp Measure.measurePreserving_swap
  have ig (s:Finset (Fin (n+1))):Integrable G (mixed s):=
    (MemLp.of_bound (p:=1) mg.aestronglyMeasurable B (Eventually.of_forall bd)).integrable le_rfl
  have int1:Integrable H (rem.prod disk):=c1.integrable_comp_of_integrable (ig _)
  have int2:Integrable H (rem.prod circle):=c2.integrable_comp_of_integrable (ig _)
  have eq1:=integral_map c1.aemeasurable mg.aestronglyMeasurable
  have eq2:=integral_map c2.aemeasurable mg.aestronglyMeasurable
  rw [c1.map_eq] at eq1
  rw [c2.map_eq] at eq2
  have support:∀ᵐ a ∂rem,∀j,‖a j‖≤1 := by
    let ds:=Finset.univ.filter (fun i:Fin n=>h.succAbove i∈d)
    have eq:rem=mixed ds:=by
      unfold rem mixed
      congr 1
      funext i
      simp [choice,ds]
    rw [eq]
    exact supported ds
  change (∫ z,G z ∂mixed (Insert.insert h d))≤(∫ z,G z ∂mixed d)/2
  calc _ = ∫ p,H p ∂rem.prod disk := by simpa [H] using eq1
       _ = ∫ a,∫ w,H (a,w) ∂disk ∂rem := integral_prod H int1
       _ ≤ ∫ a,(∫ w,H (a,w) ∂circle)/2 ∂rem := by
         apply integral_mono_ae int1.integral_prod_left (int2.integral_prod_left.div_const 2)
         exact support.mono (fun a ha=>slice a ha)
       _ = _ := by rw [integral_div,←integral_prod H int2];congr 1;exact eq2.symm

end HardyFaces
