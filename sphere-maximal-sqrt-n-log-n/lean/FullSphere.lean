/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
noncomputable section
open Real Metric Set MeasureTheory
open scoped ENNReal
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The normalized unit-sphere Poisson integral on a subset `A ⊆ S^{n-1}`. -/
def projectedValue (A : Set (sphere (0:E) 1)) (x : E) : ℝ :=
  (∫ θ in A,(1-‖x‖^2)/‖x-(θ:E)‖^(Module.finrank ℝ E) ∂(volume : Measure E).toSphere)
    / (volume : Measure E).toSphere.real univ

theorem projected_at_origin (A : Set (sphere (0:E) 1)) :
    projectedValue A 0 = (volume : Measure E).toSphere.real A/(volume : Measure E).toSphere.real univ := by
  have kernel (θ : sphere (0:E) 1) :
      (1-‖(0:E)‖^2)/‖(0:E)-(θ:E)‖^(Module.finrank ℝ E)=1 := by
    simp [mem_sphere_zero_iff_norm.mp θ.2]
  simp [projectedValue,kernel,Measure.real]

theorem projected_full_sphere :
    projectedValue (Set.univ : Set (sphere (0:E) 1)) 0=1 := by
  rw [projected_at_origin]
  apply div_self
  apply ENNReal.toReal_ne_zero.mpr
  constructor
  · exact (Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero (volume : Measure E))).ne'
  · exact measure_ne_top _ _

end HallPoisson
