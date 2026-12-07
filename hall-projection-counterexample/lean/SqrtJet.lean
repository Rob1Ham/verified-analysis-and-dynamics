import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
noncomputable section
open Real Filter
open scoped Topology
namespace HallRim

theorem sqrt_second {f : ℝ → ℝ} {x : ℝ} (cf : ContDiffAt ℝ 2 f x) (pos : 0<f x) :
    4*f x*√(f x)*deriv (deriv (fun y => √(f y))) x =
    2*f x*deriv (deriv f) x-(deriv f x)^2 := by
  have df := (cf.differentiableAt (by norm_num)).hasDerivAt
  have df' := (cf.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have root := df.sqrt pos.ne'
  have eq : deriv (fun y => √(f y)) =ᶠ[𝓝 x] fun y => deriv f y/(2*√(f y)) := by
    filter_upwards [cf.eventually (by norm_num),cf.continuousAt.eventually_ne pos.ne'] with y cy ny
    exact ((cy.differentiableAt (by norm_num)).hasDerivAt.sqrt ny).deriv
  have den := root.const_mul 2
  have sp := Real.sqrt_pos.mpr pos
  have dv := df'.hasDerivAt.div den (show 2*√(f x)≠0 by positivity)
  have val := dv.deriv
  change deriv (fun y => deriv f y/(2*√(f y))) x=_ at val
  rw [eq.deriv_eq,val]
  field_simp
  nlinarith [Real.sq_sqrt pos.le]

end HallRim
