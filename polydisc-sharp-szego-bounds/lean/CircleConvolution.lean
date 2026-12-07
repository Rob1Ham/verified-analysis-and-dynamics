import JournalFourier
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Group.FunctionSeries
noncomputable section
open Set Complex Real MeasureTheory Filter Topology
open scoped ENNReal Interval
namespace PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
abbrev circleHaar:Measure Angle:=AddCircle.haarAddCircle
abbrev CircleL2:=Lp ℂ 2 circleHaar

def convolution (ε:ℝ)(y:ℂ)(f:CircleL2)(u:Angle):ℂ:=
  ∫v,circleKernel ε y v*f (u-v) ∂circleHaar

theorem mode_character (i:ℤ)(u v:Angle):fourier i (u-v)=fourier i u*fourier (-i) v:=by
  simp only [fourier_apply,sub_eq_add_neg,smul_add,smul_neg,AddCircle.toCircle_add,neg_smul,Circle.coe_mul]

theorem mode_coefficient_bound (f:CircleL2)(i:ℤ):‖fourierCoeff f i‖≤∫v,‖f v‖ ∂circleHaar:=by
  unfold fourierCoeff
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae;filter_upwards with v
  rw [norm_smul,show ‖fourier (-i) v‖=1 from Circle.norm_coe _,one_mul]

theorem convolved_mode (f:CircleL2)(u:Angle)(i:ℤ):
    (∫v,fourier i v*f (u-v) ∂circleHaar)=fourier i u*fourierCoeff f i:=by
  rw [←integral_sub_left_eq_self (fun v=>fourier i v*f (u-v)) circleHaar u]
  simp_rw [sub_sub_cancel,mode_character,mul_assoc]
  rw [integral_const_mul];rfl

theorem convolution_series {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1)(f:CircleL2)(u:Angle):
    HasSum (fun n:ℤ=>fourier n u*(allCoefficients ε y n*fourierCoeff f n)) (convolution ε y f u):=by
  let c:=allCoefficients ε y
  let A(i:ℤ)(v:Angle):=c i*(fourier i v*f (u-v))
  have fi:Integrable (fun v:Angle=>f v) circleHaar:=((Lp.memLp f).mono_exponent (by norm_num : (1:ℝ≥0∞)≤2)).integrable (by norm_num)
  have shifted:Integrable (fun v:Angle=>f (u-v)) circleHaar:=(integrable_comp_sub_left (μ:=circleHaar) (fun v=>f v) u).mpr fi
  have ai(i:ℤ):Integrable (A i) circleHaar:=by
    apply Integrable.const_mul
    apply Integrable.bdd_mul shifted (fourier i).continuous.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x=>show ‖fourier i x‖≤(1:ℝ) by rw [show ‖fourier i x‖=1 from Circle.norm_coe _])
  have ni(i:ℤ):(∫v,‖A i v‖ ∂circleHaar)=‖c i‖*(∫v,‖f v‖ ∂circleHaar):=by
    unfold A;simp_rw [norm_mul,show ∀v:Angle,‖fourier i v‖=1 from fun _=>Circle.norm_coe _,one_mul,
      integral_const_mul,integral_sub_left_eq_self (fun v=>‖f v‖) circleHaar u]
  have sm:Summable (fun i:ℤ=>∫v,‖A i v‖ ∂circleHaar):=by
    simp_rw [ni];exact (coefficient_summable ep eu hy).mul_right _
  have h:=hasSum_integral_of_summable_integral_norm ai sm
  have each(i:ℤ):(∫v,A i v ∂circleHaar)=fourier i u*(c i*fourierCoeff f i):=by
    unfold A;rw [integral_const_mul,convolved_mode];ring
  simp_rw [each] at h
  convert h using 1
  unfold convolution
  apply integral_congr_ae;filter_upwards with v
  unfold circleKernel
  rw [←tsum_mul_right]
  apply tsum_congr;intro n;unfold A c;ring

theorem spectrum_summable {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1)(f:CircleL2):
    Summable (fun n:ℤ=>‖allCoefficients ε y n*fourierCoeff f n‖):=by
  apply ((coefficient_summable ep eu hy).mul_right (∫v,‖f v‖ ∂circleHaar)).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro i;rw [norm_mul];exact mul_le_mul_of_nonneg_left (mode_coefficient_bound f i) (norm_nonneg _)

theorem convolution_continuous {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1)(f:CircleL2):
    Continuous (convolution ε y f):=by
  have eq:convolution ε y f=fun u=>∑'n:ℤ,fourier n u*(allCoefficients ε y n*fourierCoeff f n):=by
    funext u;exact (convolution_series ep eu hy f u).tsum_eq.symm
  rw [eq];apply continuous_tsum (fun i=>(fourier i).continuous.mul continuous_const) (spectrum_summable ep eu hy f)
  intro i u;change ‖fourier i u * (allCoefficients ε y i*fourierCoeff f i)‖≤_
  rw [norm_mul,show ‖fourier i u‖=1 from Circle.norm_coe _,one_mul]

theorem convolution_fourier {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1)(f:CircleL2):
    fourierCoeff (convolution ε y f)=fun n=>allCoefficients ε y n*fourierCoeff f n:=
  fourierCoeff_eq_of_hasSum (convolution_series ep eu hy f)

end PositiveBidisc
