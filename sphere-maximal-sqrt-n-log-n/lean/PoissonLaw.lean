/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonOrder
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def poissonLaw (x : E) : Measure (Dir E) := (surface E).withDensity
  (fun θ : Dir E => ENNReal.ofReal (unitKernel x (θ:E)/(surface E).real univ))

theorem law_integral {x : E} (inside : x∈ball 0 1) (g : Dir E → ℝ) :
    (∫ θ,g θ ∂poissonLaw x)=extension g x := by
  let A := (surface E).real univ
  have pos : 0<A := area_pos
  have c := (continuous_spherical_kernel inside).div_const A
  have H := integral_withDensity_eq_integral_toReal_smul (μ:=surface E) c.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g
  change (∫ θ,g θ ∂(surface E).withDensity (fun θ : Dir E => ENNReal.ofReal (unitKernel x θ/A)))=_
  rw [H]
  simp only [ENNReal.toReal_ofReal (div_nonneg (kernel_nonneg inside _) pos.le),smul_eq_mul]
  change _=(∫ θ : Dir E,unitKernel x (θ:E)*g θ ∂surface E)/A
  rw [←integral_div]
  apply integral_congr_ae
  exact .of_forall (fun θ => by ring)

theorem law_probability {x : E} (inside : x∈ball 0 1) : IsProbabilityMeasure (poissonLaw x) := by
  have c := (continuous_spherical_kernel inside).div_const ((surface E).real univ)
  have integrable := c.integrable_of_hasCompactSupport (μ:=surface E) (HasCompactSupport.of_compactSpace _)
  letI : IsFiniteMeasure (poissonLaw x) := isFiniteMeasure_withDensity_ofReal integrable.2
  have H := law_integral inside (fun _ => (1:ℝ))
  have mass : (poissonLaw x).real univ=1 := by
    rw [integral_const,smul_eq_mul,mul_one] at H
    rw [H]
    change (∫ θ : Dir E,unitKernel x (θ:E)*1 ∂surface E)/_=1
    simp only [mul_one]
    rw [kernel_unit_mass x inside]
    exact div_self (area_pos (E:=E)).ne'
  refine ⟨?_⟩
  exact (ENNReal.toReal_eq_one_iff _).mp mass

end HallPoisson
