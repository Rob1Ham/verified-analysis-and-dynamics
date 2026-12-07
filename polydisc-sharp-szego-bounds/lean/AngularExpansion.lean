import AngularCoefficients
noncomputable section
open Set Real Complex MeasureTheory Filter Topology
open scoped Interval
namespace PositiveBidisc
set_option maxHeartbeats 400000

theorem K11_series {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1)(a:ℝ):
    HasSum (fun n:ℕ=>Complex.exp ((a:ℂ)*I)^n*coefficient ε y n) (K11 ε y a):=by
  let E:=Complex.exp ((a:ℂ)*I)
  have en:‖E‖=1:=Complex.norm_exp_ofReal_mul_I a
  let A(n:ℕ)(s:ℝ):=E^n*coefficientIntegrand ε y n s
  have reg(n:ℕ):ContinuousOn (A n) (uIcc 0 1):=continuousOn_const.mul (coefficient_regular hy ε n)
  let c:=1/‖1-y‖^2
  have cn:0≤c:=by unfold c;positivity
  have v(n:ℕ):0≤((n:ℝ)+1)*(1-ε)^n:=by positivity [sub_nonneg.mpr eu]
  have bound (n:ℕ)(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
      ‖A n s‖≤((n:ℝ)+1)*(1-ε)^n*c:=by
    dsimp [A];rw [norm_mul,norm_pow,en,one_pow,one_mul]
    apply (coefficient_pointwise ep.le eu hy hs.1 hs.2 n).trans
    unfold c;rw [←div_eq_mul_one_div];exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (v n) (pow_le_one₀ hs.1 hs.2)) (sq_nonneg _)
  have sm:Summable (fun n:ℕ=>((n:ℝ)+1)*(1-ε)^n*c):=by
    have r:‖1-ε‖<1:=by rw [Real.norm_of_nonneg (sub_nonneg.mpr eu)];linarith
    have e:=hasSum_choose_mul_geometric_of_norm_lt_one 1 r
    apply Summable.mul_right _;simpa using e.summable
  have m(n:ℕ):∫s in (0:ℝ)..1,‖A n s‖≤((n:ℝ)+1)*(1-ε)^n*c:=by
    have l:=intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (reg n).norm.intervalIntegrable
      (intervalIntegrable_const (c:=((n:ℝ)+1)*(1-ε)^n*c)) (bound n)
    simpa using l
  have ri(n:ℕ):IntegrableOn (A n) (Ioc (0:ℝ) 1):=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (reg n).intervalIntegrable
  have si:Summable (fun n:ℕ=>∫s in Ioc (0:ℝ) 1,‖A n s‖):=by
    apply sm.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _))
    simpa only [←intervalIntegral.integral_of_le zero_le_one] using m
  have all:=hasSum_integral_of_summable_integral_norm ri si
  simp_rw [←intervalIntegral.integral_of_le zero_le_one] at all
  have each(n:ℕ):(∫s in (0:ℝ)..1,A n s)=E^n*coefficient ε y n:=by
    unfold A coefficient;rw [intervalIntegral.integral_const_mul]
  simp_rw [each] at all
  convert all using 1
  unfold K11
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  let z:=firstArgument ε 0 a*(s:ℂ)
  have zn:‖z‖<1:=by
    dsimp [z];rw [norm_mul,first_arg_norm eu,Complex.norm_real,Real.norm_of_nonneg hs.1]
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr eu) hs.2]
  let b:=y*(s:ℂ)^3/(1-y*(s:ℂ))^2
  have e(n:ℕ):A n s=b*BidiscSeries.weighted z n:=by
    dsimp [A,coefficientIntegrand,b,BidiscSeries.weighted,z,firstArgument,E]
    rw [sub_zero,mul_one];simp only [mul_pow,pow_add];ring
  simp_rw [e]
  rw [tsum_mul_left,(BidiscSeries.sum_weighted zn).tsum_eq]
  dsimp [b,z];simp [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]

end PositiveBidisc
