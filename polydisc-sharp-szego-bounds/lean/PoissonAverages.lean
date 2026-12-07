import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set Filter Topology
namespace PoissonAverages

/-- Domination of every centered primitive transfers to any decreasing differentiable positive weight. -/
theorem decreasing_weight {W g:ℝ→ℝ} {δ:ℝ} (d:0≤δ)
    (hW:AbsolutelyContinuousOnInterval W 0 δ) (endpos:0≤W δ)
    (dec:∀x∈Icc 0 δ,deriv W x≤0) (hg:IntervalIntegrable g volume 0 δ)
    (integral_bound:∀s∈Icc 0 δ,(∫ x in 0..s,g x)≤0) : (∫ x in 0..δ,W x*g x)≤0 := by
  let A (s:ℝ):=∫ x in 0..s,g x
  have ac:AbsolutelyContinuousOnInterval A 0 δ:=hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have e:(∫ x in 0..δ,W x*g x)=∫ x in 0..δ,W x*deriv A x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_hasDerivAt_integral] with x h hx
    have deriv_eq : deriv A x = g x := (h (uIoc_subset_uIcc hx) 0 left_mem_uIcc).deriv
    rw [deriv_eq]
  rw [e,hW.integral_mul_deriv_eq_deriv_mul ac]
  have at0:A 0=0:=by simp [A]
  rw [at0,mul_zero,sub_zero]
  have first:W δ*A δ≤0:=mul_nonpos_of_nonneg_of_nonpos endpos (integral_bound δ ⟨d,le_rfl⟩)
  have last:0≤∫ x in 0..δ,deriv W x*A x := intervalIntegral.integral_nonneg d (fun x hx=>mul_nonneg_of_nonpos_of_nonpos (dec x hx) (integral_bound x hx))
  linarith

end PoissonAverages
