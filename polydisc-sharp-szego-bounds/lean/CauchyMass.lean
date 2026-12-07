import CauchyPole
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Interval
namespace CauchyLp
set_option maxHeartbeats 1200000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem haar_circle {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](G:ℂ→E)(r:ℝ):
    (∫u:Angle,G ((r:ℂ)*fourier 1 u) ∂circleHaar)=Real.circleAverage G 0 r:=by
  rw [AddCircle.integral_haarAddCircle,Real.circleAverage_def]
  congr 1
  have h:=AddCircle.intervalIntegral_preimage (2*Real.pi) 0 (fun u:Angle=>G ((r:ℂ)*fourier 1 u))
  simp only [zero_add] at h
  rw [←h]
  apply intervalIntegral.integral_congr;intro t _
  change G ((r:ℂ)*fourier 1 (t:Angle))=_
  rw [PositiveBidisc.real_mode 1 t];simp [circleMap]

theorem simple_mean {a:ℂ}(an:‖a‖<1):
    (∫u:Angle,(1-a*fourier 1 u)⁻¹ ∂circleHaar)=1:=by
  let G(w:ℂ):=(1-a*w)⁻¹
  have d:DifferentiableOn ℂ G (closedBall (0:ℂ) 1):=by
    have dd:Differentiable ℂ (fun w:ℂ=>1-a*w):=by fun_prop
    apply dd.differentiableOn.inv
    intro w hw;apply sub_ne_zero.mpr;intro e
    have uw:‖w‖≤1:=by simpa [mem_closedBall] using hw
    have lt:‖a*w‖<1:=by rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) uw).trans_lt an
    rw [←e,norm_one] at lt;exact lt_irrefl _ lt
  have e:=haar_circle G 1
  simp only [Complex.ofReal_one,one_mul] at e
  rw [e];have prop:DiffContOnCl ℂ G (ball (0:ℂ) |(1:ℝ)|):=by simpa using d.diffContOnCl_ball (Subset.rfl)
  rw [prop.circleAverage];simp [G]

theorem pole_mass {z:ℂ}(hu:‖z‖<1):(∫v,poleKernel z v ∂circleHaar)=1:=by
  rw [←integral_neg_eq_self (fun v=>poleKernel z v) circleHaar]
  have e(v:Angle):character (-v)=fourier 1 v:=by simp [character,fourier_apply]
  unfold poleKernel;simp_rw [e];exact simple_mean hu

theorem positive_kernel {z:ℂ}(hu:‖z‖<1)(v:Angle):1/2≤(poleKernel z v).re:=by
  have h:=real_kernel hu v
  have n:0≤1-‖z‖^2:=by nlinarith [sq_nonneg ‖z‖,norm_nonneg z]
  linarith [div_nonneg n (sq_nonneg ‖1-z*character v‖)]

theorem real_mass {z:ℂ}(hu:‖z‖<1):(∫v,(poleKernel z v).re ∂circleHaar)=1:=by
  have i:=pole_integrable (f:=fun _:Angle=>(1:ℂ)) (integrable_const _) hu
  simp only [mul_one] at i
  calc _ = (∫v,poleKernel z v ∂circleHaar).re:=integral_re i
       _ = _:=by rw [pole_mass hu];rfl

theorem output_mass {r:ℝ}(hr:r∈Ico 0 1)(v:Angle):
    (∫u:Angle,(poleKernel ((r:ℂ)*fourier 1 u) v).re ∂circleHaar)=1:=by
  let a:ℂ:=(r:ℂ)*character v
  have an:‖a‖<1:=by simpa [a,norm_mul,character_norm,Real.norm_of_nonneg hr.1] using hr.2
  have eq(u:Angle):poleKernel ((r:ℂ)*fourier 1 u) v=(1-a*fourier 1 u)⁻¹:=by unfold poleKernel a;ring
  have i:Integrable (fun u:Angle=>(1-a*fourier 1 u)⁻¹) circleHaar:=by
    apply Integrable.of_bound (by fun_prop) (1-‖a‖)⁻¹
    filter_upwards with u;rw [norm_inv]
    apply (inv_le_inv₀ _ (sub_pos.mpr an)).mpr
    · simpa only [norm_one,norm_mul,show ‖fourier 1 u‖=1 from Circle.norm_coe _,mul_one] using norm_sub_norm_le (1:ℂ) (a*fourier 1 u)
    · have e:=norm_sub_norm_le (1:ℂ) (a*fourier 1 u)
      simp only [norm_one,norm_mul,show ‖fourier 1 u‖=1 from Circle.norm_coe _,mul_one] at e
      exact (sub_pos.mpr an).trans_le e
  simp_rw [eq]
  calc _ = (∫u:Angle,(1-a*fourier 1 u)⁻¹ ∂circleHaar).re:=integral_re i
       _ = _:=by rw [simple_mean an];rfl

end CauchyLp
