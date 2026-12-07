import BallIncrement
import HistoryAverage
import StoppedSteps
noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Laplacian
namespace HallBrownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem guarded_step (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) (hm : ∀ i t,Measurable (B i t))
    (v : V → ℝ) (vc : Continuous v) (compact : HasCompactSupport v) (K : Set V) (km : MeasurableSet K)
    (τ : ℕ → ℝ≥0) (mono : Monotone τ) (k : ℕ) {η : ℝ} (ep : 0≤η)
    (bound : ∀ x∈K,|∫ ω,v (x+ballPath B (τ (k+1)-τ k) ω)-v x ∂P|≤η) :
    let f := {ω | ∀ j≤k,ballPath B (τ j) ω∈K}.indicator
      (fun ω => v (ballPath B (τ (k+1)) ω)-v (ballPath B (τ k) ω))
    Integrable f P ∧ |∫ ω,f ω ∂P|≤η := by
  classical
  let X := Fin (k+1) → V
  let H := fun ω (j : Fin (k+1)) => ballPath B (τ j.val) ω
  let Z := fun ω => ballPath B (τ (k+1)) ω-ballPath B (τ k) ω
  let A : Set (X × V) := {p | ∀ j,p.1 j∈K}
  let F := A.indicator (fun p : X × V => v (p.1 (Fin.last k)+p.2)-v (p.1 (Fin.last k)))
  have ma : MeasurableSet A := by
    change MeasurableSet {p : X × V | ∀ j,p.1 j∈K}
    simp_rw [setOf_forall]
    exact MeasurableSet.iInter (fun j => km.preimage ((measurable_pi_apply j).comp measurable_fst))
  have fm : Measurable F := by apply Measurable.indicator _ ma;fun_prop
  obtain ⟨M,Mb⟩ := vc.bounded_above_of_compact_support compact
  have fb (p : X × V) : |F p|≤2*M := by
    by_cases yes : p∈A
    · simp only [F,indicator_of_mem yes]
      apply (abs_sub _ _).trans
      have a := Mb (p.1 (Fin.last k)+p.2)
      have b := Mb (p.1 (Fin.last k))
      simp only [Real.norm_eq_abs] at a b
      linarith
    · simp only [F,indicator_of_notMem yes,abs_zero]
      linarith [norm_nonneg (v 0),Mb 0]
  have hz : Measurable Z := (measurable_ball_eval B hm _).sub (measurable_ball_eval B hm _)
  have hh : Measurable H := Measurable.of_eval (fun j => measurable_ball_eval B hm _)
  have ident := normalized_increment_law hB hI (mono (Nat.le_succ k))
  have fixed (h : X) : |∫ ω,F (h,Z ω) ∂P|≤η := by
    by_cases good : ∀ j,h j∈K
    · let x := h (Fin.last k)
      have eq (z : V) : F (h,z)=v (x+z)-v x := indicator_of_mem good _
      simp_rw [eq]
      have m : Measurable (fun z : V => v (x+z)-v x) := by fun_prop
      have law := (ident.comp m).integral_eq
      change (∫ ω,v (x+Z ω)-v x ∂P)=(∫ ω,v (x+ballPath B (τ (k+1)-τ k) ω)-v x ∂P) at law
      rw [law];exact bound x (good _)
    · have eq (z : V) : F (h,z)=0 := indicator_of_notMem good _
      simp [eq,ep]
  have I := history_average hh hz (grid_past_independence hB hI τ mono k) F fm fb fixed
  have eq : (fun ω => F (H ω,Z ω)) = {ω | ∀ j≤k,ballPath B (τ j) ω∈K}.indicator
      (fun ω => v (ballPath B (τ (k+1)) ω)-v (ballPath B (τ k) ω)) := by
    funext ω
    have same : (H ω,Z ω)∈A ↔ ∀ j≤k,ballPath B (τ j) ω∈K :=
      ⟨fun h j e => h ⟨j,by omega⟩,fun h j => h j.val (by omega)⟩
    let kept := {w | ∀ j≤k,ballPath B (τ j) w∈K}
    change F (H ω,Z ω)=kept.indicator (fun ω => v (ballPath B (τ (k+1)) ω)-v (ballPath B (τ k) ω)) ω
    have criterion : (H ω,Z ω)∈A ↔ ω∈kept := same
    by_cases ok : (H ω,Z ω)∈A
    · simp only [F,indicator_of_mem ok,indicator_of_mem (criterion.mp ok)];simp [H,Z]
    · simp only [F,indicator_of_notMem ok,indicator_of_notMem (criterion.not.mp ok)]
  rwa [eq] at I

end HallBrownian
