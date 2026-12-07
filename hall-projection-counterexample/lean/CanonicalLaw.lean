import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory MeasureTheory.Measure ProbabilityTheory.BrownianReal
open scoped ENNReal NNReal
namespace HallBrownian

/-- Kolmogorov extension supplies a probability law on scalar paths
with precisely the prescribed finite-dimensional Gaussian marginals. -/
def canonicalGaussian : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit projectiveFamily isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure canonicalGaussian :=
  isProbabilityMeasure_projectiveLimit isProjectiveMeasureFamily_projectiveFamily

theorem canonical_preBrownian : IsPreBrownianReal (fun t (x : ℝ≥0 → ℝ) => x t) canonicalGaussian where
  hasLaw I := ⟨(measurable_pi_lambda (fun _ => measurable_pi_apply _)).aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Taking the finite product of a scalar Brownian law constructs d
independent coordinate Brownian motions on a common probability space. -/
theorem product_brownian {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hM : ∀ t, Measurable (B t)) (d : ℕ) :
    (∀ i : Fin d, IsBrownianReal (fun t (ω : Fin d → Ω) => B t (ω i)) (Measure.pi (fun _ => P))) ∧
    iIndepFun (fun (i : Fin d) (ω : Fin d → Ω) t => B t (ω i)) (Measure.pi (fun _ => P)) := by
  constructor
  · intro i
    let mp := measurePreserving_eval (fun _ : Fin d => P) i
    refine ⟨⟨fun I => ?_⟩,?_⟩
    · exact (hB.hasLaw I).comp mp.hasLaw
    · exact mp.quasiMeasurePreserving.tendsto_ae hB.cont
  · exact iIndepFun_pi (fun _ : Fin d => (measurable_pi_lambda hM).aemeasurable)

end HallBrownian
