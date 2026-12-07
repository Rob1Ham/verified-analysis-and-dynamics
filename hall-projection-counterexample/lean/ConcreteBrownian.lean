import BrownianMotion.Gaussian.BrownianMotion
import CanonicalLaw
import BrownianBall
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace HallBrownian

abbrev WienerSamples (d : ℕ) := Fin d → (ℝ≥0 → ℝ)
def wienerProduct (d : ℕ) : Measure (WienerSamples d) := Measure.pi (fun _ => gaussianLimit)
instance (d : ℕ) : IsProbabilityMeasure (wienerProduct d) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin d => gaussianLimit)))
def wienerCoord (d : ℕ) (j : Fin d) (t : ℝ≥0) (ω : WienerSamples d) := brownian t (ω j)

theorem wiener_coordinates (d : ℕ) :
    (∀ j,IsBrownianReal (wienerCoord d j) (wienerProduct d)) ∧
    iIndepFun (fun j (ω : WienerSamples d) t => wienerCoord d j t ω) (wienerProduct d) :=
  product_brownian isBrownianReal_brownian measurable_brownian d

theorem measurable_wienerCoord (d : ℕ) (j : Fin d) (t : ℝ≥0) :
    Measurable (wienerCoord d j t) := (measurable_brownian t).comp (measurable_pi_apply j)
theorem continuous_wienerCoord (d : ℕ) (j : Fin d) (ω : WienerSamples d) :
    Continuous (fun t => wienerCoord d j t ω) := continuous_brownian (ω j)

end HallBrownian
