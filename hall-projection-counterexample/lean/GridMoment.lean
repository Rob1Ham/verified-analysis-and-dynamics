import GridMeasurable
import GuardedStep
import GridLimit
noncomputable section
open Real MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Laplacian Topology
namespace HallBrownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def curveReal (B : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) := ballPath B t.toNNReal ω
def gridMoment (T : ℝ) (B : Fin d → ℝ≥0 → Ω → ℝ) (K : Set V) (v : V → ℝ) (N : ℕ) (ω : Ω) :=
  let Y := curveReal B ω
  v (Y (gridStop T Y K N))-v (Y 0)

theorem grid_moment_error (hd : 0<d) (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) (hm : ∀ i t,Measurable (B i t))
    (v : V → ℝ) (vc : ContDiff ℝ 2 v) (compact : HasCompactSupport v) (K : Set V) (km : MeasurableSet K)
    (zero : ∀ x∈K,Δ v x=0) {T : ℝ} (tp : 0<T) {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ N,|∫ ω,gridMoment T B K v N ω ∂P|≤ ε*T+C*T^2/(N+1:ℕ) := by
  obtain ⟨C,cp,step⟩ := fresh_taylor hd B hB hI hm v vc compact ep
  refine ⟨C,cp,?_⟩;intro N
  let h : ℝ≥0 := ⟨T/(N+1:ℕ),by positivity⟩
  let τ := fun j : ℕ => (j:ℝ≥0)*h
  let Y := fun j => ballPath B (τ j)
  have mon : Monotone τ := fun _ _ le => mul_le_mul_of_nonneg_right (by exact_mod_cast le) zero_le
  have diff (j) : τ (j+1)-τ j=h := by dsimp [τ];push_cast;rw [add_mul,one_mul,add_tsub_cancel_left]
  have one (j : ℕ) := guarded_step B hB hI hm v vc.continuous compact K km τ mon j
    (η:=ε*(h:ℝ)+C*(h:ℝ)^2) (by positivity) (fun x hx => by
      rw [diff]
      simpa [zero x hx] using step x h)
  have all := stopped_expectation_error P Y K v (N+1) _ (fun j _ => (one j).1) (fun j _ => (one j).2)
  have time (j) : (gridTime T N j).toNNReal=τ j := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by dsimp [gridTime];positivity)]
    change (j:ℝ)*(T/(N+1:ℕ))=((j:ℝ≥0)*h:ℝ≥0)
    rw [NNReal.coe_mul,NNReal.coe_natCast];rfl
  have eval (ω) (j) : curveReal B ω (gridTime T N j)=Y j ω := by rw [curveReal,time]
  have eq (ω) : gridMoment T B K v N ω=v (Y (stopIndex Y K ω (N+1)) ω)-v (Y 0 ω) := by
    dsimp only [gridMoment,gridStop]
    simp_rw [eval]
    rw [frozen_index]
    simp [curveReal,Y,τ]
  simp_rw [eq]
  apply all.trans_eq
  rw [show (h:ℝ)=T/(N+1:ℕ) from rfl]
  push_cast;field_simp <;> ring

end HallBrownian
