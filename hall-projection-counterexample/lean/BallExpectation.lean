import IncrementEstimate
import TaylorCentre
import Mathlib.Analysis.InnerProductSpace.Laplacian
noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped NNReal Laplacian
namespace HallBrownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem ball_expansion (B : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ballPath B t ω=∑ i,((Real.sqrt d)⁻¹*B i t ω) • EuclideanSpace.basisFun (Fin d) ℝ i := by
  exact ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (ballPath B t ω)).symm

theorem linear_expectation (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (t : ℝ≥0) (L : V →L[ℝ] ℝ) :
    Integrable (fun ω => L (ballPath B t ω)) P ∧ (∫ ω,L (ballPath B t ω) ∂P)=0 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let a := (Real.sqrt d)⁻¹
  have point (ω) : L (ballPath B t ω)=∑ i,(a*L (e i))*B i t ω := by
    rw [ball_expansion,map_sum];apply Finset.sum_congr rfl;intro i _
    rw [map_smul];dsimp [a,e];ring
  have ints (i) := ((hB i).toIsPreBrownianReal.integrable_eval t).const_mul (a*L (e i))
  simp_rw [point]
  refine ⟨integrable_finsetSum _ (fun i _ => ints i),?_⟩
  rw [integral_finsetSum _ (fun i _ => ints i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul,(hB i).toIsPreBrownianReal.integral_eval,mul_zero]

theorem hessian_expectation (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) (t : ℝ≥0) (f : V → ℝ) (x : V) :
    Integrable (fun ω => iteratedFDeriv ℝ 2 f x ![ballPath B t ω,ballPath B t ω]) P ∧
    (∫ ω,iteratedFDeriv ℝ 2 f x ![ballPath B t ω,ballPath B t ω] ∂P)=
      (t:ℝ)/(d:ℝ)*(Δ f x) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let H := fderiv ℝ (fderiv ℝ f) x
  let a := (Real.sqrt d)⁻¹
  let A := fun i j => a^2*(H (e i)) (e j)
  have point (ω) : iteratedFDeriv ℝ 2 f x ![ballPath B t ω,ballPath B t ω]=
      ∑ i,∑ j,A i j*(B i t ω*B j t ω) := by
    rw [iteratedFDeriv_two_apply]
    change (H (ballPath B t ω)) (ballPath B t ω)=_
    rw [ball_expansion,map_sum H,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl;intro i _
    rw [map_smul];simp only [ContinuousLinearMap.coe_smul',Pi.smul_apply,map_sum,map_smul,
      smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;dsimp [A,e,a];ring
  have ints (i j) : Integrable (fun ω => A i j*(B i t ω*B j t ω)) P := by
    apply Integrable.const_mul
    exact (((hB i).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable_mul
      ((hB j).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two)
  simp_rw [point]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ints i j)),?_⟩
  rw [quadratic_expectation B hB hI t A,laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  have diag (i) : A i i=a^2*iteratedFDeriv ℝ 2 f x ![e i,e i] := by rw [iteratedFDeriv_two_apply];rfl
  simp_rw [diag];rw [←Finset.mul_sum]
  have inv : a^2=(d:ℝ)⁻¹ := by dsimp [a];rw [inv_pow,Real.sq_sqrt (by positivity)]
  rw [inv];ring

end HallBrownian
