import BrownianMoments
import Mathlib.Probability.Independence.Integration
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace HallBrownian

/-- The second-order Taylor term of an isotropic Brownian increment
contracts an arbitrary deterministic Hessian matrix to its trace. -/
theorem quadratic_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) P) (hI : iIndepFun (fun j ω t => B j t ω) P)
    (t : ℝ≥0) (A : Fin d → Fin d → ℝ) :
    (∫ ω,∑ i,∑ j,A i j*(B i t ω*B j t ω) ∂P)=(t:ℝ)*∑ i,A i i := by
  have indep {i j : Fin d} (ne : i≠j) : IndepFun (B i t) (B j t) P :=
    (hI.indepFun ne).comp (measurable_pi_apply t) (measurable_pi_apply t)
  have integ (i j : Fin d) : Integrable (fun ω => B i t ω*B j t ω) P := by
    by_cases e : i=j
    · subst j;simpa [sq] using ((hB i).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable_sq
    · exact (indep e).integrable_mul ((hB i).toIsPreBrownianReal.integrable_eval t)
        ((hB j).toIsPreBrownianReal.integrable_eval t)
  have entry (i j : Fin d) : (∫ ω,B i t ω*B j t ω ∂P)=if i=j then (t:ℝ) else 0 := by
    by_cases e : i=j
    · subst j;simpa [sq] using brownian_second (hB i) t
    · rw [if_neg e,(indep e).integral_fun_mul_eq_mul_integral ((hB i).toIsPreBrownianReal.integrable_eval t).aestronglyMeasurable
        ((hB j).toIsPreBrownianReal.integrable_eval t).aestronglyMeasurable,(hB i).toIsPreBrownianReal.integral_eval,zero_mul]
  have summand (i j) := (integ i j).const_mul (A i j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => summand i j),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i hi
  rw [integral_finsetSum _ (fun j _ => summand i j)]
  simp_rw [integral_const_mul,entry]
  simp [mul_ite,eq_comm,mul_comm]

end HallBrownian
