/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import QuadraticLaplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
noncomputable section
open Real Filter InnerProductSpace
open scoped Topology RealInnerProductSpace Laplacian
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def kernel (R k : ℝ) (a ξ x : E) : ℝ :=
  (R^2-‖x-a‖^2)*(‖x-ξ‖^2)^k

theorem kernel_smooth (R k : ℝ) (a ξ x : E) (different : x≠ξ) :
    ContDiffAt ℝ ⊤ (kernel R k a ξ) x := by
  have sqs (p : E) : ContDiff ℝ ⊤ (fun y : E => ‖y-p‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact (contDiffAt_const.sub (sqs a).contDiffAt).mul
    ((sqs ξ).contDiffAt.rpow_const_of_ne (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr different))))

private theorem norm_line (z v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ‖z+r • v‖^2) (2*inner ℝ (z+t • v) v) t := by
  have p : HasDerivAt (fun r : ℝ => z+r • v) v t := by simpa using ((hasDerivAt_id t).smul_const v).const_add z
  simpa [Function.comp_def,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mul_add] using! (hasStrictFDerivAt_norm_sq (z+t • v)).hasFDerivAt.comp_hasDerivAt t p

private theorem dot_line (z v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => inner ℝ (z+r • v) v) (‖v‖^2) t := by
  simp_rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  simpa using ((hasDerivAt_id t).mul_const (‖v‖^2)).const_add (inner ℝ z v)

/-- The second derivative in one direction, with all occurrences of the radius differentiated. -/
theorem kernel_line (R k : ℝ) (a ξ x v : E) (different : x≠ξ) :
    deriv (deriv (fun t : ℝ => kernel R k a ξ (x+t • v))) 0 =
      (-2*(‖x-ξ‖^2)^k+2*k*(R^2-‖x-a‖^2)*(‖x-ξ‖^2)^(k-1))*‖v‖^2
      -8*k*(‖x-ξ‖^2)^(k-1)*(inner ℝ (x-a) v*inner ℝ (x-ξ) v)
      +4*k*(k-1)*(R^2-‖x-a‖^2)*(‖x-ξ‖^2)^(k-2)*(inner ℝ (x-ξ) v*inner ℝ (x-ξ) v) := by
  let X := x-a
  let V := x-ξ
  let U := fun t : ℝ => R^2-‖X+t • v‖^2
  let Q := fun t : ℝ => ‖V+t • v‖^2
  let A := fun t : ℝ => inner ℝ (X+t • v) v
  let B := fun t : ℝ => inner ℝ (V+t • v) v
  have U' (r) : HasDerivAt U (-(2*A r)) r := (norm_line X v r).const_sub _
  have Q' (r) : HasDerivAt Q (2*B r) r := norm_line V v r
  have Qpos : Q 0 ≠ 0 := by simpa [Q,V] using pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr different))
  have formula : (fun t : ℝ => kernel R k a ξ (x+t • v)) = fun t => U t*(Q t)^k := by
    funext t
    simp only [U,Q,X,V,kernel]
    congr 2 <;> abel_nf
  have near : deriv (fun t => U t*(Q t)^k) =ᶠ[𝓝 0]
      fun t => (-(2*A t))*(Q t)^k+U t*(2*B t*k*(Q t)^(k-1)) := by
    filter_upwards [(Q' 0).continuousAt.eventually_ne Qpos] with t h
    exact ((U' t).mul ((Q' t).rpow_const (Or.inl h))).deriv
  have hd := (((dot_line X v 0).const_mul 2).neg.mul ((Q' 0).rpow_const (p:=k) (Or.inl Qpos))).add
    ((U' 0).mul ((((dot_line V v 0).const_mul 2).mul_const k).mul ((Q' 0).rpow_const (p:=k-1) (Or.inl Qpos))))
  rw [formula,near.deriv_eq]
  convert! hd.deriv using 1
  simp [U,Q,A,B,X,V,show k-1-1=k-2 by ring]
  ring
end HallPoisson
