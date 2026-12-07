import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic
noncomputable section
open Set Metric
open scoped NNReal
namespace HallExit
variable {E : Type*} [NormedAddCommGroup E]

def exitTimes (Y : ℝ≥0 → E) (K : Set E) : Set ℝ≥0 := {t | Y t∈K ∨ 1≤‖Y t‖}
def firstExit (Y : ℝ≥0 → E) (K : Set E) : ℝ≥0 := sInf (exitTimes Y K)

/-- For the original open punctured ball the stopped coordinate path
lands on the obstacle or on the outer sphere. A hit anywhere before
outer exit is equivalent to the first landing point belonging to K. -/
theorem first_exit_geometry {Y : ℝ≥0 → E} (yc : Continuous Y) (start : ‖Y 0‖<1)
    {K : Set E} (kc : IsClosed K) (interior : ∀ x∈K,‖x‖<1)
    (finite : ∃ t,1≤‖Y t‖) :
    let τ := firstExit Y K
    (Y τ∈K ∨ ‖Y τ‖=1) ∧ (∀ s<τ,Y s∉K ∧ ‖Y s‖<1) ∧
    (Y τ∈K ↔ ∃ t,Y t∈K ∧ ∀ s≤t,‖Y s‖<1) := by
  let A := exitTimes Y K
  let τ := firstExit Y K
  have closed : IsClosed A := (kc.preimage yc).union (isClosed_le continuous_const yc.norm)
  obtain ⟨t0,ht0⟩ := finite
  have nonempty : A.Nonempty := ⟨t0,Or.inr ht0⟩
  have bounded : BddBelow A := ⟨0,fun _ _ => zero_le⟩
  have attained : τ∈A := by
    change sInf A∈A
    simpa only [closed.closure_eq] using csInf_mem_closure nonempty bounded
  have before (s : ℝ≥0) (hs : s<τ) : Y s∉K ∧ ‖Y s‖<1 := by
    have h : s∉A := fun m => hs.not_ge (csInf_le bounded m)
    change ¬(Y s∈K ∨ 1≤‖Y s‖) at h
    exact ⟨fun k => h (Or.inl k),lt_of_not_ge (fun k => h (Or.inr k))⟩
  have endnorm : ‖Y τ‖≤1 := by
    by_contra! high
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc (show (0:ℝ≥0)≤τ from zero_le) yc.norm.continuousOn
      (show (1:ℝ)∈Icc ‖Y 0‖ ‖Y τ‖ from ⟨start.le,high.le⟩)
    have ne : s≠τ := by rintro rfl;exact high.ne' eq
    exact (before s (lt_of_le_of_ne hs.2 ne)).2.ne eq
  refine ⟨attained.imp_right (fun h => le_antisymm endnorm h),before,?_⟩
  constructor
  · intro hit
    refine ⟨τ,hit,?_⟩
    intro s hs
    rcases lt_or_eq_of_le hs with h|rfl
    · exact (before s h).2
    · exact interior _ hit
  · rintro ⟨t,hit,inside⟩
    have le : τ≤t := csInf_le bounded (show t∈A from Or.inl hit)
    exact attained.resolve_right (inside τ le).not_ge

end HallExit
