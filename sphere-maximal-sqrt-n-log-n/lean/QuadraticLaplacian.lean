/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import StrictComparison
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
open Real InnerProductSpace
open scoped RealInnerProductSpace Laplacian
namespace HallRim
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem squared_laplacian (p x : E) (e : OrthonormalBasis ι ℝ E) :
    Δ (fun y : E => ‖y-p‖^2) x=2*(Fintype.card ι:ℝ) := by
  have smooth : ContDiff ℝ 2 (fun y : E => ‖y-p‖^2) := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hh (v : E) : deriv (deriv (fun t : ℝ => ‖x+t • v-p‖^2)) 0=2*‖v‖^2 := by
    let path := fun t : ℝ => x+t • v-p
    have dp (r : ℝ) : HasDerivAt path v r := by
      simpa [path] using (((hasDerivAt_id r).smul_const v).const_add x).sub_const p
    have val (t : ℝ) : deriv (fun r : ℝ => ‖path r‖^2) t=2*inner ℝ (path t) v := by
      have d := ((hasStrictFDerivAt_norm_sq (path t)).hasFDerivAt.comp_hasDerivAt t (dp t)).deriv
      simpa [Function.comp_def] using d
    have eq : (fun t : ℝ => 2*inner ℝ (path t) v)=fun t : ℝ => 2*((inner ℝ x v-inner ℝ p v)+t*‖v‖^2) := by
      funext t;dsimp [path];rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq];ring
    change deriv (deriv (fun t : ℝ => ‖path t‖^2)) 0=_
    rw [funext val,eq]
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (‖v‖^2)).const_add (inner ℝ x v-inner ℝ p v)).const_mul 2).deriv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  calc _ = ∑ i : ι, (2:ℝ) := by
           apply Finset.sum_congr rfl;intro i _;rw [←line_second smooth.contDiffAt]
           simpa [e.norm_eq_one i] using hh (e i)
       _ = _ := by simp;ring

end HallRim
