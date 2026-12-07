import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace BidiscNormalization

/-- The two open faces use polar arc length and planar Lebesgue area.
Their common edge has zero surface area. -/
def faceMeasure : Measure (ℝ × ℂ) :=
  (volume.restrict (Ioc 0 (2*Real.pi) : Set ℝ)).prod
    (volume.restrict (Metric.ball 0 1 : Set ℂ))

def chart (p : ℝ × ℂ) : ℂ × ℂ := (Complex.exp ((p.1:ℂ)*Complex.I),p.2)
def surface : Measure (ℂ × ℂ) := (faceMeasure.map chart) + faceMeasure.map (Prod.swap ∘ chart)

theorem chart_continuous : Continuous chart := by unfold chart; fun_prop

theorem surface_mass : surface univ = ENNReal.ofReal (2*Real.pi)*NNReal.pi +
    ENNReal.ofReal (2*Real.pi)*NNReal.pi := by
  have hc := chart_continuous.measurable
  have hs := continuous_swap.comp chart_continuous
  simp [surface,Measure.map_apply hc,Measure.map_apply hs.measurable,faceMeasure,
    Measure.prod_apply,Real.volume_Ioc,mul_comm]

instance : IsFiniteMeasure surface := ⟨by rw [surface_mass]; finiteness⟩
theorem mass_positive : 0<surface univ := by
  have hp : (0:ℝ≥0∞)<(NNReal.pi:ℝ≥0∞) := ENNReal.coe_pos.mpr NNReal.pi_pos
  rw [surface_mass]; positivity

/-- Monomial weight factor on the bidisc boundary. -/
def weight (j k : ℕ) : ℝ := ((j:ℝ)+1)*((k:ℝ)+1)/(2*Real.pi^2*((j:ℝ)+k+2))

theorem weight_positive (j k : ℕ) : 0 < weight j k := by unfold weight; positivity

theorem real_surface_area : (surface univ).toReal = 4 * Real.pi^2 := by
  rw [surface_mass,ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_mul,Real.pi_pos.le]; ring

theorem constant_squared_norm (c : ℝ) :
    (∫ _ : ℂ × ℂ, ‖(c:ℂ)‖^2 ∂surface) = 4 * Real.pi^2*c^2 := by
  rw [integral_const,smul_eq_mul,Measure.real,real_surface_area]
  simp [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem kernel_weight (j k : ℕ) : (Real.sqrt (weight j k))^2 = weight j k :=
  Real.sq_sqrt (weight_positive _ _).le

end BidiscNormalization
