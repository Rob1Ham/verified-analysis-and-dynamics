import StoppedSteps
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace HallBrownian
variable {E : Type*} [MetricSpace E]

/-- Stop on the uniform real grid up to the indicated final time T. -/
def gridTime (T : ℝ) (N k : ℕ) : ℝ := (k:ℝ)*(T/(N+1:ℕ))
def gridStop (T : ℝ) (Y : ℝ → E) (K : Set E) (N : ℕ) : ℝ :=
  gridTime T N (stopIndex (fun k (_ : Unit) => Y (gridTime T N k)) K () (N+1))
def compactExit (T : ℝ) (Y : ℝ → E) (K : Set E) := sInf (insert T {s : ℝ | s∈Icc 0 T ∧ Y s∉K})

theorem index_safe_or_out {α β : Type*} (Y : ℕ → α → β) (K : Set β) (ω : α) (N : ℕ) :
    stopIndex Y K ω N=N ∨ Y (stopIndex Y K ω N) ω∉K := by
  induction N with
  | zero => exact Or.inl rfl
  | succ n ih =>
    classical
    rw [stopIndex];split
    · exact Or.inl rfl
    · rename_i h
      right
      rcases ih with e|out
      · rw [e]
        by_contra inside
        push_neg at h
        obtain ⟨k,lk,ko⟩ := h
        have kn : k<n := lt_of_le_of_ne lk (by rintro rfl;exact ko inside)
        let k' := Nat.find (show ∃ j,Y j ω∉K from ⟨k,ko⟩)
        have early : k'≤k := Nat.find_min' _ ko
        have found := Nat.find_spec (show ∃ j,Y j ω∉K from ⟨k,ko⟩)
        have first := stop_first Y K ω (early.trans lk) found (fun j hj => by simpa using Nat.find_min _ hj)
        omega
      · exact out

theorem stop_le_out {α β : Type*} (Y : ℕ → α → β) (K : Set β) (ω : α) {k N : ℕ}
    (le : k≤N) (out : Y k ω∉K) : stopIndex Y K ω N≤k := by
  classical
  let k' := Nat.find (show ∃ j,Y j ω∉K from ⟨k,out⟩)
  have early : k'≤k := Nat.find_min' _ out
  have found := Nat.find_spec (show ∃ j,Y j ω∉K from ⟨k,out⟩)
  have first := stop_first Y K ω (early.trans le) found (fun j hj => by simpa using Nat.find_min _ hj)
  exact first.le.trans early

theorem grid_bounds {T : ℝ} (tp : 0≤T) (Y : ℝ → E) (K : Set E) (N : ℕ) :
    compactExit T Y K≤gridStop T Y K N ∧ gridStop T Y K N≤T := by
  let f := fun k (_ : Unit) => Y (gridTime T N k)
  let j := stopIndex f K () (N+1)
  have le : j≤N+1 := index_le .. 
  have endt : gridTime T N (N+1)=T := by unfold gridTime;push_cast;field_simp
  have mono : Monotone (gridTime T N) := fun a b ab => mul_le_mul_of_nonneg_right
    (by exact_mod_cast ab) (div_nonneg tp (by positivity))
  have upper : gridTime T N j≤T := (mono le).trans_eq endt
  refine ⟨?_,upper⟩
  have bdd : BddBelow (insert T {s | s∈Icc 0 T ∧ Y s∉K}) := ⟨0,by
    rintro s (rfl|⟨h,_⟩);exact tp;exact h.1⟩
  apply csInf_le bdd
  rcases index_safe_or_out f K () (N+1) with eq|outside
  · left;change gridTime T N (stopIndex f K () (N+1))=T;rw [eq,endt]
  · right
    exact ⟨⟨mul_nonneg (by positivity) (div_nonneg tp (by positivity)),upper⟩,outside⟩

end HallBrownian
