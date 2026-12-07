/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonOrder
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory
open scoped Topology
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem harmonic_extension (g : Dir E → ℝ) (hg : Integrable g (surface E)) :
    HarmonicOnNhd (extension g) (ball 0 1) := by
  let a := fun θ => max (g θ) 0
  let b := fun θ => max (-g θ) 0
  have ai : Integrable a (surface E) := hg.pos_part
  have bi : Integrable b (surface E) := hg.neg_part
  have ha := harmonic_extension_nonnegative ai (fun θ => le_max_right ..)
  have hb := harmonic_extension_nonnegative bi (fun θ => le_max_right ..)
  have decomp (θ) : g θ=a θ-b θ := by dsimp [a,b];cases le_total 0 (g θ) <;> grind
  intro x hx
  apply (harmonicAt_congr_nhds (f₁:=extension a-extension b) ?_).mp ((ha.sub hb) x hx)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  change (∫ θ : Dir E,unitKernel y θ*a θ ∂surface E)/_-(∫ θ : Dir E,unitKernel y θ*b θ ∂surface E)/_=
    (∫ θ : Dir E,unitKernel y θ*g θ ∂surface E)/_
  rw [←sub_div,←integral_sub (integrable_kernel_mul hy ai) (integrable_kernel_mul hy bi)]
  congr 1
  exact integral_congr_ae (.of_forall (fun θ => by change _-_=unitKernel y (θ:E)*g θ;rw [decomp θ,mul_sub]))

theorem unit_kernel_formula (x z : E) :
    unitKernel x z=(1-‖x‖^2)/‖x-z‖^(Module.finrank ℝ E) := by
  let d := Module.finrank ℝ E
  have power : (‖x-z‖^2)^(-(d:ℝ)/2)=(‖x-z‖^d)⁻¹ := by
    calc _ = ‖x-z‖^((2:ℝ)*(-(d:ℝ)/2)) := by rw [Real.rpow_mul (norm_nonneg _)];norm_num
         _ = ‖x-z‖^(-(d:ℝ)) := by congr 1;ring
         _ = _ := by rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  change (1^2-‖x-(0:E)‖^2)*(‖x-z‖^2)^(-(d:ℝ)/2)=_
  rw [one_pow,sub_zero,power]
  exact (div_eq_mul_inv _ _).symm

/-- Knopf (1986), p. 105, equation (1), for every integrable real boundary datum. -/
theorem harmonic_published_integral (g : Dir E → ℝ) (hg : Integrable g (surface E)) :
    HarmonicOnNhd (fun x => (∫ θ : Dir E,
      ((1-‖x‖^2)/‖x-(θ:E)‖^(Module.finrank ℝ E))*g θ ∂surface E)/(surface E).real univ)
      (ball 0 1) := by
  have eq (x : E) : extension g x=(∫ θ : Dir E,
      ((1-‖x‖^2)/‖x-(θ:E)‖^Module.finrank ℝ E)*g θ ∂surface E)/(surface E).real univ := by
    simp only [extension,unit_kernel_formula]
  rw [←funext eq]
  exact harmonic_extension g hg
end HallPoisson
