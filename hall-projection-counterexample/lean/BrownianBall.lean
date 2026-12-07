import BrownianRadial
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace HallBrownian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {d : ℕ} (B : Fin d → ℝ≥0 → Ω → ℝ)

def ballPath (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt d)⁻¹ • WithLp.toLp 2 (fun i => B i t ω)

theorem norm_ballPath (t : ℝ≥0) (ω : Ω) :
    ‖ballPath B t ω‖^2 - (t:ℝ) = radialError B t ω := by
  dsimp only [ballPath,radialError]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,inv_pow,
    Real.sq_sqrt (by positivity),PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

/-- A uniform radial estimate for the actual Euclidean ball path. -/
theorem ball_radial_maximal (hd : 0<d) (hB : ∀ i, IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) (hM : ∀ i t, StronglyMeasurable (B i t))
    (T b : ℝ≥0) :
    ((b^2:ℝ≥0):ℝ≥0∞) * P {ω | ∃ t≤T, (b:ℝ) < |‖ballPath B t ω‖^2-(t:ℝ)|} ≤
      ENNReal.ofReal (2*(T:ℝ)^2/d) := by
  refine le_trans ?_ (radial_continuous_bound B hB hI hM hd T (b^2))
  apply mul_le_mul_right _ _
  apply measure_mono
  rintro ω ⟨s,hs,he⟩
  refine ⟨s,hs,?_⟩
  rw [norm_ballPath] at he
  push_cast
  simpa only [sq_abs] using pow_lt_pow_left₀ he b.coe_nonneg (by decide : 2≠0)

/-- Every time before exit lies in the time horizon once the good radial
event forces the endpoint outside the ball. -/
theorem before_exit_time_bound (ω : Ω) {u : ℝ} (hu : u<1)
    (good : |‖ballPath B 2 ω‖^2 - 2|≤u) {s : ℝ≥0}
    (inside : ∀ t≤s, ‖ballPath B t ω‖<1) : s<2 := by
  by_contra! e
  have h := inside 2 e
  have g := (abs_le.mp good).1
  nlinarith [sq_lt_sq' (by linarith [norm_nonneg (ballPath B 2 ω)] : -(1:ℝ)<‖ballPath B 2 ω‖) h]

end HallBrownian
