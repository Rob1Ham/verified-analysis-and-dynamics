import OppositeKernel
noncomputable section
open Set Complex Real MeasureTheory Filter Topology
open scoped Interval
namespace PositiveBidisc
set_option maxHeartbeats 800000

def firstArgument(a b s:ℝ):ℂ:=(((1-a)*(1-b):ℝ):ℂ)*Complex.exp ((s:ℂ)*I)

def K12(x y:ℂ):ℂ:=∫s in (0:ℝ)..1, (x-1)*y*(s:ℂ)^3/((1-x*(s:ℂ))^2*(1-y*(s:ℂ))^2)

theorem disc_denominator {x:ℂ}(hx:‖x‖≤1){s:ℝ}(sn:0≤s)(su:s≤1):
    (1-s)+‖1-x‖≤3*‖1-x*(s:ℂ)‖:=by
  have a:=norm_sub_norm_le (1:ℂ) (x*(s:ℂ))
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg sn] at a
  have rad:1-s≤‖1-x*(s:ℂ)‖:=by linarith [mul_le_of_le_one_left sn hx]
  have b:=norm_add_le (1-x*(s:ℂ)) (x*((s:ℂ)-1))
  have eq:1-x*(s:ℂ)+x*((s:ℂ)-1)=1-x:=by ring
  rw [eq,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith :s-1≤0)] at b
  have small:=mul_le_of_le_one_left (show 0≤ -(s-1) by linarith) hx
  simp only [Complex.ofReal_one] at b
  linarith only [rad,b,small]

theorem regular_integrand {x y:ℂ}(hx:‖x‖<1)(hy:‖y‖<1):
    ContinuousOn (fun s:ℝ=>(x-1)*y*(s:ℂ)^3/((1-x*(s:ℂ))^2*(1-y*(s:ℂ))^2)) (uIcc 0 1):=by
  rw [uIcc_of_le zero_le_one]
  have safe(z:ℂ)(hz:‖z‖<1)(s:ℝ)(hs:s∈Icc (0:ℝ) 1):1-z*(s:ℂ)≠0:=by
    apply sub_ne_zero.mpr
    intro e;have n:=congrArg norm e;rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1] at n
    linarith [mul_le_of_le_one_right (norm_nonneg z) hs.2]
  have cn:Continuous (fun s:ℝ=>(x-1)*y*(s:ℂ)^3):=continuous_const.mul (Complex.continuous_ofReal.pow 3)
  have cd(z:ℂ):Continuous (fun s:ℝ=>1-z*(s:ℂ)):=continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  exact cn.continuousOn.div (((cd x).pow 2).mul ((cd y).pow 2)).continuousOn
    (fun s hs=>mul_ne_zero (pow_ne_zero 2 (safe x hx s hs)) (pow_ne_zero 2 (safe y hy s hs)))

theorem K12_uniform {x y:ℂ}(hx:‖x‖<1)(hy:‖y‖<1):‖K12 x y‖≤81/‖1-y‖^2:=by
  let B:=‖1-y‖
  let D:=‖1-x‖
  have x1:x≠1:=fun h=>by simp [h] at hx
  have y1:y≠1:=fun h=>by simp [h] at hy
  have dp:0<D:=norm_pos_iff.2 (sub_ne_zero.mpr x1.symm)
  have bp:0<B:=norm_pos_iff.2 (sub_ne_zero.mpr y1.symm)
  let M:=81*D/B^2
  have mp:0<M:=by unfold M;positivity
  let F(s:ℝ):=(x-1)*y*(s:ℂ)^3/((1-x*(s:ℂ))^2*(1-y*(s:ℂ))^2)
  have c:=regular_integrand hx hy
  have d:=OppositeHolder.continuousFactor dp
  have e:=intervalIntegral.integral_mono_on (μ:=volume) zero_le_one c.norm.intervalIntegrable
    (continuousOn_const.mul d).intervalIntegrable (g:=fun s:ℝ=>M*(1/(1-s+D)^2)) (f:=fun s=>‖F s‖) (by
    intro s hs
    let U:=‖1-x*(s:ℂ)‖;let V:=‖1-y*(s:ℂ)‖
    have xx:(1-s)+D≤3*U:=disc_denominator hx.le hs.1 hs.2
    have yy:(1-s)+B≤3*V:=disc_denominator hy.le hs.1 hs.2
    have pre:0<1-s+D:=by linarith [hs.2]
    have uu:0<U:=by linarith only [xx,pre]
    have vv:0<V:=by linarith only [yy,bp,hs.2]
    have a:=(pow_le_pow_left₀ pre.le xx 2)
    have b:=(pow_le_pow_left₀ bp.le (show B≤3*V by linarith [hs.2]) 2)
    have den:=mul_le_mul a b (sq_nonneg B) (sq_nonneg _)
    have s3:s^3≤1:=by simpa using pow_le_one₀ hs.1 hs.2 (n:=3)
    have num:(D*‖y‖)*s^3≤D:=((mul_le_of_le_one_right (mul_nonneg dp.le (norm_nonneg _)) s3).trans (mul_le_of_le_one_right dp.le hy.le))
    dsimp only [F];rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,norm_mul,norm_sub_rev x 1,norm_mul,norm_pow,norm_pow]
    change (D*‖y‖)*s^3/(U^2*V^2)≤M*(1/(1-s+D)^2)
    rw [show M*(1/(1-s+D)^2)=81*D/((1-s+D)^2*B^2) by dsimp [M];field_simp [pre.ne',bp.ne'] <;> ring,div_le_div_iff₀ (by positivity) (by positivity)]
    have c':=mul_le_mul num den (mul_nonneg (sq_nonneg _) (sq_nonneg _)) dp.le
    nlinarith only [c'])
  change ‖∫s in (0:ℝ)..1,F s‖≤_
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (e.trans ?_)
  rw [intervalIntegral.integral_const_mul,OppositeHolder.squared_integral dp]
  have up:1/D-1/(1+D)≤1/D:=by linarith [show 0≤1/(1+D) by positivity]
  apply (mul_le_mul_of_nonneg_left up mp.le).trans_eq
  dsimp [M,B];field_simp [dp.ne']

end PositiveBidisc
