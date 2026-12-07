import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
noncomputable section
open Real Complex
open scoped RealInnerProductSpace
namespace HallRim
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem pair_sum (e : OrthonormalBasis ι ℝ E) (X Y : E) :
    ∑ i,inner ℝ X (e i)*inner ℝ Y (e i)=inner ℝ X Y := by
  rw [←e.sum_inner_mul_inner X Y]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm Y (e i)]

def normalPair (S T v : E) : ℂ := (inner ℝ S v:ℂ)+(inner ℝ T v:ℂ)*I

theorem gradient_trace (e : OrthonormalBasis ι ℝ E) (S T : E) (w : ℂ) :
    (∑ i,(w*normalPair S T (e i)).re^2)=
    w.re^2*inner ℝ S S-2*w.re*w.im*inner ℝ S T+w.im^2*inner ℝ T T := by
  have point (i) : (w*normalPair S T (e i)).re^2 =
      w.re^2*(inner ℝ S (e i)*inner ℝ S (e i))-
      2*w.re*w.im*(inner ℝ S (e i)*inner ℝ T (e i))+
      w.im^2*(inner ℝ T (e i)*inner ℝ T (e i)) := by
    simp [normalPair,Complex.mul_re,Complex.add_re,Complex.mul_im];ring
  simp_rw [point]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    pair_sum,pair_sum,pair_sum]

theorem hessian_trace (e : OrthonormalBasis ι ℝ E) (S T : E) (u w c : ℂ) :
    (∑ i,(u*normalPair S T (e i)^2+w*c).re)=
    u.re*(inner ℝ S S-inner ℝ T T)-2*u.im*inner ℝ S T+(Fintype.card ι:ℝ)*(w*c).re := by
  have point (i) : (u*normalPair S T (e i)^2+w*c).re =
      u.re*(inner ℝ S (e i)*inner ℝ S (e i))-u.re*(inner ℝ T (e i)*inner ℝ T (e i))-
      2*u.im*(inner ℝ S (e i)*inner ℝ T (e i))+(w*c).re := by
    simp [normalPair,sq,Complex.mul_re,Complex.add_re,Complex.mul_im];ring
  simp_rw [point]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    pair_sum,pair_sum,pair_sum]
  simp;ring

end HallRim
