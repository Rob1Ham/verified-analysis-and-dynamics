/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

noncomputable section
open Real Set MeasureTheory Filter Topology
namespace SphericalLaplace

def gauss (x:ℝ):=Real.exp (-x^2)
def primitive (x:ℝ):=∫v in (0:ℝ)..x,gauss v
def half:=Real.sqrt Real.pi/2

theorem derivative (x:ℝ) : HasDerivAt primitive (gauss x) x := by
  have c:Continuous gauss:=by unfold gauss;fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem limits : Tendsto primitive atTop (𝓝 half) ∧ Tendsto primitive atBot (𝓝 (-half)) := by
  have int:Integrable gauss:=by unfold gauss;simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have right:(∫x in Ioi 0,gauss x)=half:=by simpa [gauss,half] using integral_gaussian_Ioi (1:ℝ)
  have left:(∫x in Iic 0,gauss x)=half:=by
    have e:=integral_comp_neg_Ioi (0:ℝ) gauss
    simpa [gauss] using e.symm.trans (by simpa [gauss] using right)
  constructor
  · rw [←right]
    exact intervalIntegral_tendsto_integral_Ioi _ int.integrableOn tendsto_id
  · have h:=intervalIntegral_tendsto_integral_Iic (0:ℝ) int.integrableOn (tendsto_id (α:=ℝ) (x:=atBot))
    rw [left] at h
    exact h.neg.congr (fun x=>(intervalIntegral.integral_symm x 0).symm)

def antiderivative (q L u:ℝ):=primitive (q*u-L/u)-Real.exp (4*q*L)*primitive (q*u+L/u)
def pulledDensity (q L u:ℝ):=(2*L/u^2)*gauss (q*u-L/u)

theorem pull_deriv (q L:ℝ) {u:ℝ} (hu:0<u) :
    HasDerivAt (antiderivative q L) (pulledDensity q L u) u := by
  have lin:HasDerivAt (fun y:ℝ=>q*y) q u:=by simpa using (hasDerivAt_id u).const_mul q
  have recipD:HasDerivAt (fun y:ℝ=>L/y) (-L/u^2) u:=by
    simpa [Pi.div_def,id] using (hasDerivAt_const u L).div (hasDerivAt_id u) hu.ne'
  have minus:=(derivative (q*u-L/u)).comp u (lin.sub recipD)
  have plus:=(derivative (q*u+L/u)).comp u (lin.add recipD)
  have weight:Real.exp (4*q*L)*gauss (q*u+L/u)=gauss (q*u-L/u):=by
    unfold gauss;rw [←Real.exp_add];congr 1;field_simp;ring
  convert minus.sub (plus.const_mul (Real.exp (4*q*L))) using 1
  · funext z;rfl
  · unfold pulledDensity
    linear_combination (q - L/u^2)*weight

theorem pull_limits {q L:ℝ} (hq:0<q) (hL:0<L) :
    Tendsto (antiderivative q L) atTop (𝓝 (half-Real.exp (4*q*L)*half)) ∧
    Tendsto (antiderivative q L) (𝓝[>] 0) (𝓝 (-half-Real.exp (4*q*L)*half)) := by
  have grow:Tendsto (fun u:ℝ=>q*u) atTop atTop:=tendsto_id.const_mul_atTop hq
  have decay:Tendsto (fun u:ℝ=>L/u) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul L
  have linear:Tendsto (fun u:ℝ=>q*u) (𝓝[>] 0) (𝓝 0):=by
    simpa using (continuousAt_id (x:=(0:ℝ))).continuousWithinAt.tendsto.const_mul q
  have blow:Tendsto (fun u:ℝ=>L/u) (𝓝[>] 0) atTop:=by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).const_mul_atTop hL
  have amin:Tendsto (fun u:ℝ=>q*u-L/u) atTop atTop:=by simpa [sub_eq_add_neg] using grow.atTop_add decay.neg
  have bmin:Tendsto (fun u:ℝ=>q*u-L/u) (𝓝[>] 0) atBot:=by simpa [sub_eq_add_neg] using linear.add_atBot (tendsto_neg_atTop_atBot.comp blow)
  exact ⟨(limits.1.comp amin).sub ((limits.1.comp (grow.atTop_add decay)).const_mul _),
         (limits.2.comp bmin).sub ((limits.1.comp (linear.add_atTop blow)).const_mul _)⟩

end SphericalLaplace
