import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic
noncomputable section
open Real MeasureTheory Set
namespace HallBrownian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def taylorR (f : E → ℝ) (x y : E) :=
  f (x+y)-f x-(fderiv ℝ f x) y-iteratedFDeriv ℝ 2 f x ![y,y]/2

/-- Taylor's theorem applied on the actual line segment joining x and
x+y gives a Hessian difference at one of its interior points. -/
theorem remainder_hessian (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x y : E) :
    ∃ s∈Ioo (0:ℝ) 1,taylorR f x y =
      (iteratedFDeriv ℝ 2 f (x+s • y)-iteratedFDeriv ℝ 2 f x) ![y,y]/2 := by
  let p := fun r : ℝ => x+r • y
  let g := fun r : ℝ => f (p r)
  have pd (r : ℝ) : HasDerivAt p y r := by simpa [p] using ((hasDerivAt_id r).smul_const y).const_add x
  have df (r : ℝ) := ((hf.differentiable (by norm_num) (p r)).hasFDerivAt).comp_hasDerivAt r (pd r)
  have g' : deriv g = fun r => (fderiv ℝ f (p r)) y := funext (fun r => (df r).deriv)
  have hj : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have g'' (r : ℝ) : iteratedDeriv 2 g r=iteratedFDeriv ℝ 2 f (p r) ![y,y] := by
    have d := ((hj.differentiable (by norm_num) (p r)).hasFDerivAt).comp_hasDerivAt r (pd r)
    have he := d.clm_apply (hasDerivAt_const r y)
    have val : deriv (fun r => (fderiv ℝ f (p r)) y) r= ((fderiv ℝ (fderiv ℝ f) (p r)) y) y := by
      simpa only [Function.comp_apply,map_zero,add_zero] using he.deriv
    rw [iteratedDeriv_succ,iteratedDeriv_one,g',val,iteratedFDeriv_two_apply]
    simp
  have smooth : ContDiff ℝ 2 g := hf.comp (by dsimp [p];fun_prop)
  obtain ⟨s,hs,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) (show (0:ℝ)≠1 by norm_num) smooth.contDiffOn
  have uniq := (uniqueDiffOn_uIcc (show (0:ℝ)≠1 by norm_num)) 0 left_mem_uIcc
  have d0 := (df 0).hasDerivWithinAt.derivWithin uniq
  have eval : taylorWithinEval g 1 (uIcc 0 1) 0 1=g 0+(fderiv ℝ f x) y := by
    rw [show 1=0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one]
    simpa [g,p,Function.comp_def] using d0
  rw [eval,g''] at eq
  refine ⟨s,by simpa using hs,?_⟩
  simp only [ContinuousMultilinearMap.sub_apply]
  norm_num [g,p,Nat.factorial] at eq
  dsimp only [taylorR,p] at *
  linarith

theorem remainder_modulus (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x y : E) {M : ℝ}
    (bound : ∀ s∈Ioo (0:ℝ) 1,‖iteratedFDeriv ℝ 2 f (x+s • y)-iteratedFDeriv ℝ 2 f x‖≤M) :
    |taylorR f x y|≤M*‖y‖^2/2 := by
  obtain ⟨s,hs,eq⟩ := remainder_hessian f hf x y
  rw [eq,abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
  gcongr
  let A := iteratedFDeriv ℝ 2 f (x+s • y)-iteratedFDeriv ℝ 2 f x
  have e := A.le_opNorm ![y,y]
  have h : |A ![y,y]|≤‖A‖*‖y‖^2 := by simpa [Real.norm_eq_abs,Fin.prod_univ_two,sq] using e
  exact h.trans (mul_le_mul_of_nonneg_right (bound s hs) (sq_nonneg _))

end HallBrownian
