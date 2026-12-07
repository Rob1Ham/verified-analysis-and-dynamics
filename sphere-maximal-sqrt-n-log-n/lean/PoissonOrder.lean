/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonMass
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
abbrev surface (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] := (volume : Measure E).toSphere

def extension (g : Dir E → ℝ) (x : E) : ℝ :=
  (∫ θ : Dir E,unitKernel x (θ:E)*g θ ∂surface E)/(surface E).real univ

theorem area_pos : 0<(surface E).real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)).ne' (measure_ne_top _ _)

theorem kernel_nonneg {x : E} (h : x∈ball 0 1) (θ : Dir E) : 0≤unitKernel x (θ:E) := by
  have hx := mem_ball_zero_iff.mp h
  simp only [unitKernel,kernel,one_pow,sub_zero]
  exact mul_nonneg (by nlinarith [norm_nonneg x]) (Real.rpow_nonneg (sq_nonneg _) _)

theorem continuous_spherical_kernel {x : E} (h : x∈ball 0 1) :
    Continuous (fun θ : Dir E => unitKernel x (θ:E)) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  have ne : x≠(θ:E) := by rintro rfl;exact (mem_ball_zero_iff.mp h).ne (mem_sphere_zero_iff_norm.mp θ.2)
  exact continuousAt_const.mul (((continuousAt_const.sub continuous_subtype_val.continuousAt).norm.pow 2).rpow_const
    (Or.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)))))

theorem integrable_kernel_mul {x : E} (h : x∈ball 0 1) {g : Dir E → ℝ} (hg : Integrable g (surface E)) :
    Integrable (fun θ : Dir E => unitKernel x (θ:E)*g θ) (surface E) := by
  have c := continuous_spherical_kernel h
  obtain ⟨B,bound⟩ := isCompact_univ.bddAbove_image (f:=fun θ : Dir E => ‖unitKernel x (θ:E)‖) c.norm.continuousOn
  exact hg.bdd_mul c.aestronglyMeasurable (Filter.Eventually.of_forall (fun θ => bound ⟨θ,mem_univ _,rfl⟩))

theorem harmonic_extension_nonnegative {g : Dir E → ℝ} (hg : Integrable g (surface E)) (positive : 0≤g) :
    HarmonicOnNhd (extension g) (ball 0 1) := by
  let ν := (surface E).withDensity (fun θ => ENNReal.ofReal (g θ))
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hg.2
  have H := kernel_sphere_integral ν
  have eq (x : E) : (∫ θ : Dir E,unitKernel x θ ∂ν)=∫ θ : Dir E,unitKernel x θ*g θ ∂surface E := by
    have h := integral_withDensity_eq_integral_toReal_smul₀ (μ:=surface E)
      hg.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall (fun θ => ENNReal.ofReal_lt_top))
      (fun θ : Dir E => unitKernel x θ)
    simpa only [ν,ENNReal.toReal_ofReal (positive _),smul_eq_mul,mul_comm] using h
  have step := H.const_smul (c:=((surface E).real univ)⁻¹)
  have same : extension g=((surface E).real univ)⁻¹ • (fun x : E => ∫ θ : Dir E,unitKernel x (θ:E) ∂ν) := by
    funext x
    change (∫ θ : Dir E,unitKernel x θ*g θ ∂surface E)/_= _*(∫ θ : Dir E,unitKernel x θ ∂ν)
    rw [eq];ring
  rw [same];exact step

end HallPoisson
