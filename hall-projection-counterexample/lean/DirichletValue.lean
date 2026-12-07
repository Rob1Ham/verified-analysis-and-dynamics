import DomainExpectation
import CappedExit
import WienerHit
noncomputable section
open Real MeasureTheory ProbabilityTheory InnerProductSpace Set Filter HallGrid HallExit Metric HallTree
open scoped Topology Laplacian NNReal
namespace HallBrownian
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

def gridDomain (n : ℕ) : Set (Vec (dimension n)) := ball 0 1 \ gridObstacle n

def gridSolution (n : ℕ) (u : Vec (dimension n) → ℝ) :=
  ContinuousOn u (closure (gridDomain n)) ∧ HarmonicOnNhd u (gridDomain n) ∧
    (∀ x∈gridObstacle n,u x=1) ∧ ∀ x,‖x‖=1 → u x=0

private theorem domain_facts (n : ℕ) : IsOpen (gridDomain n) ∧ IsCompact (closure (gridDomain n)) ∧
    (0 : Vec (dimension n))∈gridDomain n := by
  have cl := (obstacle_isCompact (mesh n) (capChord n) (shellRadius n)).isClosed
  have sub : closure (gridDomain n)⊆closedBall 0 1 :=
    closure_minimal (diff_subset.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨isOpen_ball.sdiff cl,(isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure sub,
    mem_ball_self (by norm_num),?_⟩
  rintro ⟨k,hk,θ,hθ,_,eq⟩
  have rp : 0<shellRadius n k := by linarith [(radius_bounds hk).1]
  have same := congrArg norm eq
  simp [norm_smul,abs_of_pos rp,hθ,rp.ne'] at same
  linarith

/-- Any solution satisfying the perforated-ball Dirichlet specification has the actual
concrete Wiener hitting probability as its value at the origin. -/
theorem dirichlet_value (n : ℕ) (u : Vec (dimension n) → ℝ) (solution : gridSolution n u) :
    u 0=wienerHit n := by
  let d := dimension n
  let P := wienerProduct d
  let B := wienerCoord d
  let Y := curveReal B
  let D := gridDomain n
  let E := gridObstacle n
  let H := beforeExitHit B
  let f := fun ω => H.indicator (fun _ => (1:ℝ)) ω-u 0
  let τ := fun ω => firstExit (wienerCurve d ω) E
  let g := fun (j : ℕ) => stoppedDiff (j+1:ℝ) D u
  obtain ⟨op,cm,origin⟩ := domain_facts n
  obtain ⟨uc,harm,onCap,onSphere⟩ := solution
  have facts (j : ℕ) := bounded_harmonic_expectation (d:=d) (dimension_pos n)
    D op cm origin u harm uc (T:=(j:ℝ)+1) (by positivity)
  have ycont (ω) : Continuous (Y ω) := (continuous_wienerPath d ω).comp continuous_real_toNNReal
  obtain ⟨M,Mb⟩ := (cm.image_of_continuousOn uc.norm).bddAbove
  have bounded (x) (hx : x∈closure D) : ‖u x‖≤M := Mb ⟨x,hx,rfl⟩
  have lim : ∀ᵐ ω ∂P,Tendsto (fun j => g j ω) atTop (𝓝 (f ω)) := by
    filter_upwards [wiener_first_exit n] with ω land
    have evaluate : Y ω (τ ω:ℝ)=wienerCurve d ω (τ ω) := by simp [Y,curveReal,τ,B,wienerCurve]
    have before (s : ℝ) (sp : 0≤s) (early : s<(τ ω:ℝ)) : Y ω s∈D := by
      have h : s.toNNReal<τ ω := by exact_mod_cast (show (s.toNNReal:ℝ)<(τ ω:ℝ) by simpa [Real.coe_toNNReal _ sp] using early)
      obtain ⟨no,inside⟩ := land.2.1 _ h
      exact ⟨by simpa [Y,curveReal,B,wienerCurve,mem_ball] using inside,no⟩
    have out : Y ω (τ ω:ℝ)∉D := by
      rw [evaluate]
      rintro ⟨bd,no⟩
      rcases land.1 with hit|outer
      · exact no hit
      · have strict : ‖wienerCurve d ω (τ ω)‖<1 := by simpa [mem_ball] using bd
        exact strict.ne outer
    have matchV : u (Y ω (τ ω:ℝ))=H.indicator (fun _ => (1:ℝ)) ω := by
      rw [evaluate]
      by_cases h : wienerCurve d ω (τ ω)∈E
      · have member : ω∈H := land.2.2.mp h
        rw [indicator_of_mem member,onCap _ h]
      · have no : ω∉H := fun mem => h (land.2.2.mpr mem)
        rw [indicator_of_notMem no,onSphere _ (land.1.resolve_left h)]
    apply tendsto_const_nhds.congr'
    obtain ⟨N,lb⟩ := exists_nat_ge (τ ω:ℝ)
    filter_upwards [eventually_ge_atTop N] with j ge
    have after : (τ ω:ℝ)≤j+1 := by exact lb.trans (by exact_mod_cast (show N≤j+1 by omega))
    change H.indicator _ ω-u 0=u (Y ω (compactExit (j+1) (Y ω) D))-u 0
    rw [capped_exit_first (by positivity) (τ ω).coe_nonneg before out,min_eq_right after,matchV]
  have dct := tendsto_integral_of_dominated_convergence (fun _ => 2*M) (fun j => (facts j).1) (integrable_const _)
    (fun j => by
      filter_upwards [wiener_start_zero d] with ω st
      have at0 : Y ω 0=0 := by simpa [Y,curveReal,B,wienerCurve] using st
      have land := domain_landing_closure (T:=(j:ℝ)+1) (by positivity) (ycont ω) (at0 ▸ origin)
      exact (norm_sub_le _ _).trans (by linarith [bounded _ land,bounded _ (subset_closure origin)])) lim
  have zero : (∫ ω,f ω ∂P)=0 := tendsto_nhds_unique dct (by
    convert! (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ))) using 1
    exact funext (fun j => (facts j).2))
  have mH : MeasurableSet H := measurable_wiener_cap_hit n
  have ind : Integrable (H.indicator (fun _ => (1:ℝ))) P := (integrable_const _).indicator mH
  change (∫ ω,H.indicator (fun _ => (1:ℝ)) ω-u 0 ∂P)=0 at zero
  rw [integral_sub ind (integrable_const _),integral_indicator mH,integral_const] at zero
  have relation : wienerHit n-u 0=0 := by simpa [P,H,wienerHit,B,d] using zero
  linarith only [relation]

end HallBrownian
