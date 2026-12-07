/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Real
noncomputable section
namespace KernelHeight

def height (a l u : ℝ) := (l / Real.sqrt u) *
  Real.exp (a*l-a^2*u-l^2/(4*u)) / (2*Real.sqrt Real.pi)

def shape (A x : ℝ) := Real.sqrt A / Real.sqrt x *
  Real.exp (-(Real.sqrt A / Real.sqrt x * (x-1/2))^2)

/-- A=x when μ=λ². Keeping the normalising factor recovers `μ φ`. -/
theorem change_variables {a l u : ℝ} (ha : 0<a) (hl : 0<l) (hu : 0<u) :
    height a l u = shape (a*l) (a*u/l) / (2*Real.sqrt Real.pi) := by
  let x := a*u/l
  have hx : 0<x := by dsimp [x]; positivity
  have hratio : Real.sqrt (a*l)/Real.sqrt x=l/Real.sqrt u := by
    rw [← Real.sqrt_div (by positivity),show a*l/x=l^2/u by dsimp [x];field_simp,
      Real.sqrt_div (by positivity),Real.sqrt_sq hl.le]
  unfold height shape
  change _ = Real.sqrt (a*l)/Real.sqrt x * _ / _
  rw [hratio]
  congr 2
  rw [mul_pow,div_pow,Real.sq_sqrt hu.le]
  apply congrArg Real.exp
  field_simp
  <;> ring

theorem gaussian_bound {v : ℝ} (hv : 0≤v) : v * Real.exp (-(v^2)) ≤ 1 := by
  rw [Real.exp_neg,←div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (v^2),sq_nonneg (v-1/2)]

/-- Uniform bound across both parameter ranges. -/
theorem shape_bound {A x : ℝ} (hA : 0<A) (hx : 0<x) : shape A x ≤ 4+2*Real.sqrt A := by
  let y := Real.sqrt A / Real.sqrt x
  have hy : 0≤y := by dsimp [y];positivity
  change y * Real.exp (-(y*(x-1/2))^2) ≤ _
  by_cases hx4 : x≤1/4
  · have hyz : y/4≤ y*(1/2-x) := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hx4)]
    have hs : (y/4)^2≤(y*(x-1/2))^2 := by
      have h := sq_le_sq' (by nlinarith [mul_nonneg hy (show 0≤1/2-x by linarith)] : -(y*(1/2-x))≤y/4) hyz
      nlinarith only [h]
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hs)) hy
    nlinarith only [h,gaussian_bound (show 0≤y/4 by positivity),Real.sqrt_nonneg A]
  · have hr : 1/2≤Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx.le];linarith
    have hys : y≤2*Real.sqrt A := by
      apply (div_le_iff₀ (Real.sqrt_pos.mpr hx)).2
      nlinarith [mul_nonneg (Real.sqrt_nonneg A) (show 0≤Real.sqrt x-1/2 by linarith)]
    have hz := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (y*(x-1/2))))
    nlinarith [mul_le_mul_of_nonneg_left hz hy]

theorem uniform_height_bound {a l u : ℝ} (ha : 0<a) (hl : 0<l) (hu : 0<u) :
    height a l u ≤ (4+2*Real.sqrt (a*l))/(2*Real.sqrt Real.pi) := by
  rw [change_variables ha hl hu]
  exact div_le_div_of_nonneg_right (shape_bound (by positivity) (by positivity)) (by positivity)

end KernelHeight
