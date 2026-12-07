/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory
namespace DiffusionMaximal
variable {X : Type*} [TopologicalSpace X]
/-- Sums of successive iterates of a positive linear operator. -/
def partialSum (T : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (h : C(X,ℝ)) : ℕ → C(X,ℝ)
  | 0 => 0
  | k+1 => h + T (partialSum T h k)

/-- Positive part of the largest among the first N partial sums. -/
def runningMax (T : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (h : C(X,ℝ)) : ℕ → C(X,ℝ)
  | 0 => 0
  | k+1 => runningMax T h k ⊔ partialSum T h (k+1)

private theorem envelope_nonneg (T : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (h : C(X,ℝ)) (N : ℕ) :
    0 ≤ runningMax T h N := by
  induction N with
  | zero => exact le_refl _
  | succ k ih => exact ih.trans (le_sup_left : runningMax T h k ≤ _)

private theorem sum_le_max (T : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (h : C(X,ℝ)) {j N : ℕ} (le : j≤N) :
    partialSum T h j ≤ runningMax T h N := by
  induction N with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; exact le_refl _
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le le with early | rfl
    · exact (ih (by omega)).trans le_sup_left
    · exact le_sup_right

private theorem maximizer (T : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (h : C(X,ℝ)) (N : ℕ) (x : X)
    (positive : 0<runningMax T h N x) :
    ∃ j : ℕ, j<N ∧ runningMax T h N x=partialSum T h (j+1) x := by
  induction N with
  | zero => simp [runningMax] at positive
  | succ k ih =>
    change 0<max (runningMax T h k x) (partialSum T h (k+1) x) at positive
    change ∃ _, _ ∧ max _ _ = _
    rcases le_total (runningMax T h k x) (partialSum T h (k+1) x) with le | le
    · exact ⟨k,by omega,max_eq_right le⟩
    · obtain ⟨j,hj,eq⟩ := ih ((max_eq_left le) ▸ positive)
      exact ⟨j,by omega,(max_eq_left le).trans eq⟩

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- Finite Hopf maximal inequality for a positive linear operator preserving
the integral of continuous data. The positivity set is the true running maximum. -/
theorem hopf_integral (T : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (order : Monotone T)
    (mass : ∀ g:C(X,ℝ), (∫ x,T g x ∂μ)=∫ x,g x ∂μ) (h:C(X,ℝ)) (N:ℕ) :
    0 ≤ ∫ x in {x | 0 < runningMax T h N x}, h x ∂μ := by
  classical
  let M := runningMax T h N
  let E := {x:X | 0<M x}
  have positive : 0≤M := envelope_nonneg T h N
  have tpos : 0≤T M := (T.map_zero ▸ order positive)
  have meas : MeasurableSet E := (isOpen_lt continuous_const M.continuous).measurableSet
  have cmp (x:X) : M x - T M x ≤ E.indicator (fun z => h z) x := by
    by_cases member : x∈E
    · obtain ⟨j,hj,eq⟩ := maximizer T h N x member
      have below := order (sum_le_max T h (show j≤N by omega))
      have atx : T (partialSum T h j) x ≤ T M x := below x
      rw [indicator_of_mem member]
      change M x = h x + T (partialSum T h j) x at eq
      linarith
    · have nil : M x=0 := le_antisymm (not_lt.mp member) (positive x)
      rw [indicator_of_notMem member,nil,zero_sub]; exact neg_nonpos.mpr (show 0≤T M x from tpos x)
  have integr (g:C(X,ℝ)) : Integrable (fun x => g x) μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bound := integral_mono ((integr M).sub (integr (T M))) ((integr h).indicator meas) cmp
  change (∫ x,M x-T M x ∂μ) ≤ ∫ x,E.indicator (fun z => h z) x ∂μ at bound
  rw [integral_sub (integr M) (integr (T M)),mass,sub_self,integral_indicator meas] at bound
  exact bound

/-- Subtracting a constant from each summand gives the exact test for a
strict superlevel of the ordinary arithmetic means. -/
theorem centered_sum (T : C(X,ℝ) →ₗ[ℝ] C(X,ℝ))
    (constants : ∀ c:ℝ, T (ContinuousMap.const X c)=ContinuousMap.const X c)
    (f:C(X,ℝ)) (level:ℝ) (j:ℕ) :
    partialSum T (f-ContinuousMap.const X level) j =
      partialSum T f j - ContinuousMap.const X ((j:ℝ)*level) := by
  induction j with
  | zero => ext x; simp [partialSum]
  | succ j ih =>
    rw [partialSum,ih,map_sub,constants,partialSum]
    ext x
    change (f x-level) + (T (partialSum T f j) x - (j:ℝ)*level) =
      f x+T (partialSum T f j) x - (↑(j+1):ℝ)*level
    push_cast
    ring

/-- The discrete maximal inequality for a nonnegative continuous datum and
every finite set of initial averaging lengths, with the Hopf constant one. -/
theorem discrete_weak (T : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (order : Monotone T)
    (mass : ∀ g:C(X,ℝ), (∫ x,T g x ∂μ)=∫ x,g x ∂μ)
    (constants : ∀ c:ℝ, T (ContinuousMap.const X c)=ContinuousMap.const X c)
    (f:C(X,ℝ)) (pos:∀ x,0≤f x) {level:ℝ} (lp : 0<level) (N:ℕ) :
    level*μ.real {x | ∃ j:ℕ, 0<j ∧ j≤N ∧ level < partialSum T f j x / j}
        ≤ ∫ x,f x ∂μ := by
  let h := f-ContinuousMap.const X level
  let E := {x:X | 0<runningMax T h N x}
  have centered (j:ℕ) (x:X) : partialSum T h j x = partialSum T f j x-(j:ℝ)*level := by
    exact congrArg (fun g:C(X,ℝ) => g x) (centered_sum T constants f level j)
  have setEq : {x | ∃ j:ℕ, 0<j ∧ j≤N ∧ level < partialSum T f j x / j} = E := by
    ext x
    constructor
    · rintro ⟨j,hj,len,test⟩
      have jp : (0:ℝ)<j := by exact_mod_cast hj
      have high := (lt_div_iff₀ jp).mp test
      have low : partialSum T h j x ≤ runningMax T h N x := sum_le_max T h len x
      rw [centered] at low
      change 0<runningMax T h N x
      linarith only [high,low]
    · intro mem
      obtain ⟨k,lt,att⟩ := maximizer T h N x mem
      refine ⟨k+1,by omega,by omega,(lt_div_iff₀ (by positivity)).mpr ?_⟩
      change 0<runningMax T h N x at mem
      rw [att,centered] at mem
      linarith only [mem]
  rw [setEq]
  have fi : Integrable (fun x => f x) μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hopf := hopf_integral μ T order mass h N
  change 0≤∫ x in E, f x-level ∂μ at hopf
  rw [integral_sub fi.integrableOn (integrable_const level),setIntegral_const,smul_eq_mul] at hopf
  have includes := setIntegral_le_integral (s:=E) fi (Filter.Eventually.of_forall pos)
  linarith only [hopf,includes]

end DiffusionMaximal
