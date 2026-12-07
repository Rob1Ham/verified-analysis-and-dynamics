/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import SurfaceMassOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open Set MeasureTheory
open scoped NNReal Topology CompactlySupported ProbabilityTheory
namespace SphereExtension

/-- Evaluation of the genuine spherical heat semigroup at a fixed pole. -/
def heatFunctional {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) (x : Surface m) :
    C_c(Surface m, ℝ) →ₚ[ℝ] ℝ where
  toFun g := heatC hm t g.toContinuousMap x
  map_add' f g := by
    change heatC hm t (f.toContinuousMap + g.toContinuousMap) x = _
    rw [map_add]; rfl
  map_smul' c g := by
    change heatC hm t (c • g.toContinuousMap) x = _
    rw [map_smul]; rfl
  monotone' _ _ h := heatC_monotone hm t h x

/-- The Borel measure representing the fixed-pole heat functional. -/
def heatLaw {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) (x : Surface m) : Measure (Surface m) :=
  RealRMK.rieszMeasure (heatFunctional hm t x)

theorem heatLaw_integral {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) (x : Surface m) (f : SpaceC m) :
    (∫ y, f y ∂heatLaw hm t x) = heatC hm t f x :=
  RealRMK.integral_rieszMeasure (heatFunctional hm t x)
    (CompactlySupportedContinuousMap.continuousMapEquiv f)

instance heatLaw_probability {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) (x : Surface m) :
    IsProbabilityMeasure (heatLaw hm t x) := by
  apply isProbabilityMeasure_iff_real.mpr
  have mass := heatLaw_integral hm t x (1 : SpaceC m)
  simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, heatC_fix_one] using mass

def heatProbability {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) (x : Surface m) : ProbabilityMeasure (Surface m) :=
  ⟨heatLaw hm t x, inferInstance⟩

/-- Weak continuity holds jointly in time and the starting point, including time zero. -/
theorem heatProbability_continuous {m : ℕ} (hm : 1 ≤ m) :
    Continuous (fun p : ℝ≥0 × Surface m => heatProbability hm p.1 p.2) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  change Continuous (fun p : ℝ≥0 × Surface m => ∫ y, f y ∂heatLaw hm p.1 p.2)
  simp only [heatLaw_integral]
  exact continuous_eval.comp
    (((heatC_strongly_continuous hm f).comp continuous_fst).prodMk continuous_snd)

theorem heatLaw_composition_integral {m : ℕ} (hm : 1 ≤ m) (s t : ℝ≥0)
    (x : Surface m) (f : SpaceC m) :
    (∫ y, (∫ z, f z ∂heatLaw hm t y) ∂heatLaw hm s x) =
      ∫ z, f z ∂heatLaw hm (s+t) x := by
  simp only [heatLaw_integral, heatC_semigroup, add_comm t s]

theorem heatLaw_surface_invariance {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) (f : SpaceC m) :
    (∫ x, (∫ y, f y ∂heatLaw hm t x) ∂SpherePoisson.μ (m+1)) =
      ∫ y, f y ∂SpherePoisson.μ (m+1) := by
  simp only [heatLaw_integral, heatC_mass]

/-- Evaluation on Borel sets is measurable jointly in time and the pole. -/
theorem heatLaw_measurable {m : ℕ} (hm : 1 ≤ m) :
    Measurable (fun p : ℝ≥0 × Surface m => heatLaw hm p.1 p.2) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro p
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (μs := fun q : ℝ≥0 × Surface m => heatProbability hm q.1 q.2)
    ((heatProbability_continuous hm).continuousAt (x := p)) hs

private theorem heatLaw_fixed_measurable {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) :
    Measurable (heatLaw hm t) := Measurable.of_uncurry_left (f := heatLaw hm) (heatLaw_measurable hm)

def heatKernel {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) : ProbabilityTheory.Kernel (Surface m) (Surface m) where
  toFun := heatLaw hm t
  measurable' := heatLaw_fixed_measurable hm t

instance heatKernel_markov {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) :
    ProbabilityTheory.IsMarkovKernel (heatKernel hm t) where
  isProbabilityMeasure x := heatLaw_probability hm t x

theorem heatKernel_comp {m : ℕ} (hm : 1 ≤ m) (s t : ℝ≥0) :
    (heatKernel hm t) ∘ₖ (heatKernel hm s) = heatKernel hm (s+t) := by
  apply ProbabilityTheory.Kernel.ext
  intro x
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change (∫ z, f.toContinuousMap z ∂((heatKernel hm t) ∘ₖ (heatKernel hm s)) x) = _
  rw [ProbabilityTheory.Kernel.integral_comp (κ:=heatKernel hm s) (η:=heatKernel hm t) (a:=x)
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)]
  exact heatLaw_composition_integral hm s t x f.toContinuousMap

theorem heatLaw_zero {m : ℕ} (hm : 1 ≤ m) (x : Surface m) :
    heatLaw hm 0 x = Measure.dirac x := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change (∫ y, f.toContinuousMap y ∂heatLaw hm 0 x) = _
  rw [heatLaw_integral,heatC_initial,integral_dirac]
  rfl

end SphereExtension
