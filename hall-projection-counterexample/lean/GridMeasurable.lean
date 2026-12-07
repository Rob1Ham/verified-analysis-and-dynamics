import GridStop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
noncomputable section
open Set MeasureTheory
namespace HallBrownian
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

theorem frozen_index (Y : ℕ → Ω → E) (K : Set E) (ω : Ω) (n : ℕ) :
    stopIndex (fun j (_ : Unit) => Y j ω) K () n=stopIndex Y K ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    classical
    simp only [stopIndex,ih]

theorem measurable_stopped_sample (Y : ℕ → Ω → E) (ym : ∀ j,Measurable (Y j)) (K : Set E)
    (km : MeasurableSet K) (n : ℕ) : Measurable (fun ω => Y (stopIndex Y K ω n) ω) := by
  classical
  induction n with
  | zero => exact ym 0
  | succ n ih =>
    let A := {ω | ∀ j≤n,Y j ω∈K}
    have m : MeasurableSet A := by
      change MeasurableSet {ω | ∀ j≤n,Y j ω∈K}
      simp_rw [setOf_forall]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => km.preimage (ym j)))
    have eq : (fun ω => Y (stopIndex Y K ω (n+1)) ω)=A.piecewise (Y (n+1)) (fun ω => Y (stopIndex Y K ω n) ω) := by
      funext ω;by_cases a : ω∈A
      · rw [A.piecewise_eq_of_mem _ _ a,stopIndex,if_pos (show ∀ j≤n,Y j ω∈K from a)]
      · rw [A.piecewise_eq_of_notMem _ _ a,stopIndex,if_neg (show ¬∀ j≤n,Y j ω∈K from a)]
    rw [eq];exact Measurable.piecewise m (ym _) ih

end HallBrownian
