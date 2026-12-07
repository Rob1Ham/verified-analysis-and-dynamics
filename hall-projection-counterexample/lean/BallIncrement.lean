import FreshTaylor
import JointIncrement
import Mathlib.Probability.IdentDistrib
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace HallBrownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def assemble (w : Fin d → ℝ) : V := (Real.sqrt d)⁻¹ • WithLp.toLp 2 w

theorem assemble_measurable : Measurable (assemble (d:=d)) :=
  (WithLp.measurable_toLp 2 (Fin d → ℝ)).const_smul ((Real.sqrt d)⁻¹)

theorem assemble_increment (B : Fin d → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    assemble (fun i => B i t ω-B i s ω)=ballPath B t ω-ballPath B s ω := by
  ext i;change (Real.sqrt d)⁻¹*(B i t ω-B i s ω)=_;change _=(Real.sqrt d)⁻¹*B i t ω-(Real.sqrt d)⁻¹*B i s ω
  ring

theorem assemble_eval (B : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
   assemble (fun i => B i t ω)=ballPath B t ω := rfl

theorem normalized_increment_law {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i,IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) {s t : ℝ≥0} (st : s≤t) :
    IdentDistrib (fun ω => ballPath B t ω-ballPath B s ω) (ballPath B (t-s)) P P := by
  obtain ⟨a,b⟩ := vector_increment_law hB hI st
  simpa only [Function.comp_def,assemble_increment,assemble_eval] using (a.identDistrib b).comp (assemble_measurable (d:=d))

theorem grid_past_independence {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i,IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) (τ : ℕ → ℝ≥0) (order : Monotone τ) (k : ℕ) :
    IndepFun (fun ω (i : Fin (k+1)) => ballPath B (τ i.val) ω)
      (fun ω => ballPath B (τ (k+1)) ω-ballPath B (τ k) ω) P := by
  let obs := fun (w : Fin d × Iic (τ k) → ℝ) (j : Fin (k+1)) =>
    assemble (fun i => w (i,⟨τ j.val,order (by omega)⟩))
  have m : Measurable obs := Measurable.of_eval (fun j => assemble_measurable.comp
    (Measurable.of_eval (fun i => measurable_pi_apply (i,(⟨τ j.val,order (by omega)⟩ : Iic (τ k))))))
  have sep := (vector_increment_past hB hI (order (Nat.le_succ k))).symm.comp m (assemble_measurable (d:=d))
  simpa only [Function.comp_def,obs,assemble_increment,assemble_eval] using sep

end HallBrownian
