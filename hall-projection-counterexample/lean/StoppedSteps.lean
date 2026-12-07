import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset
namespace HallBrownian
variable {Ω E : Type*}

/-- Observe at consecutive grid indices, stopping at the first index
outside K or at the last index, whichever occurs first. -/
def stopIndex (Y : ℕ → Ω → E) (K : Set E) (ω : Ω) : ℕ → ℕ
  | 0 => 0
  | n+1 => by
    classical
    exact if ∀ j≤n,Y j ω∈K then n+1 else stopIndex Y K ω n

theorem index_le (Y : ℕ → Ω → E) (K : Set E) (ω : Ω) (n : ℕ) :
    stopIndex Y K ω n≤n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    classical
    rw [stopIndex];split <;> omega

theorem stop_eq_last (Y : ℕ → Ω → E) (K : Set E) (ω : Ω) (n : ℕ)
    (ok : ∀ j<n,Y j ω∈K) : stopIndex Y K ω n=n := by
  cases n with
  | zero => rfl
  | succ n =>
    classical
    rw [stopIndex,if_pos (fun j hj => ok j (by omega))]

theorem stop_first (Y : ℕ → Ω → E) (K : Set E) (ω : Ω) {k N : ℕ} (le : k≤N)
    (out : Y k ω∉K) (earlier : ∀ j<k,Y j ω∈K) : stopIndex Y K ω N=k := by
  induction N,le using Nat.le_induction with
  | base => exact stop_eq_last _ _ _ _ earlier
  | succ n h ih =>
    classical
    rw [stopIndex,if_neg (fun all => out (all k h)),ih]

theorem telescoping_stop (Y : ℕ → Ω → E) (K : Set E) (v : E → ℝ) (ω : Ω) (N : ℕ) :
    v (Y (stopIndex Y K ω N) ω)-v (Y 0 ω)=
    ∑ k∈range N, {ω | ∀ j≤k,Y j ω∈K}.indicator (fun ω => v (Y (k+1) ω)-v (Y k ω)) ω := by
  classical
  induction N with
  | zero => simp [stopIndex]
  | succ n ih =>
    rw [sum_range_succ,←ih,stopIndex]
    by_cases all : ∀ j≤n,Y j ω∈K
    · rw [if_pos all,indicator_of_mem all,stop_eq_last _ _ _ n (fun j hj => all j hj.le)];ring
    · rw [if_neg all,indicator_of_notMem all,add_zero]

/-- Summing unconditional signed errors restricted to the event that
the entire earlier path remains in K introduces at most N times the
one-step error. The stopped sample may overshoot K at its final step. -/
theorem stopped_expectation_error [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → E)
    (K : Set E) (v : E → ℝ) (N : ℕ) (η : ℝ)
    (integrable : ∀ k<N,Integrable ({ω | ∀ j≤k,Y j ω∈K}.indicator
      (fun ω => v (Y (k+1) ω)-v (Y k ω))) P)
    (bound : ∀ k<N,|∫ ω,{ω | ∀ j≤k,Y j ω∈K}.indicator
      (fun ω => v (Y (k+1) ω)-v (Y k ω)) ω ∂P|≤η) :
    |∫ ω,v (Y (stopIndex Y K ω N) ω)-v (Y 0 ω) ∂P|≤(N:ℝ)*η := by
  classical
  simp_rw [telescoping_stop]
  rw [integral_finsetSum _ (fun k hk => integrable k (mem_range.mp hk))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s:=range N) (fun k hk => bound k (mem_range.mp hk))

end HallBrownian
