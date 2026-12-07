import KernelWitnesses
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
noncomputable section
open Set Complex Real MeasureTheory Filter Topology
open scoped Interval
namespace PositiveBidisc
set_option maxHeartbeats 800000

def k11Integrand(ε:ℝ)(y:ℂ)(a s:ℝ):ℂ:=y*(s:ℂ)^3/((1-firstArgument ε 0 a*(s:ℂ))^2*(1-y*(s:ℂ))^2)
def d11Core(ε:ℝ)(y:ℂ)(a s:ℝ):ℂ:=2*firstArgument ε 0 a*(s:ℂ)^4/((1-firstArgument ε 0 a*(s:ℂ))^3*(1-y*(s:ℂ))^2)

theorem first_arg_norm {ε:ℝ}(eu:ε≤1)(a:ℝ):‖firstArgument ε 0 a‖=1-ε:=by
  unfold firstArgument
  rw [sub_zero,mul_one,norm_mul,norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr eu)]

theorem denominator_lower {x:ℂ}(xu:‖x‖≤1){s:ℝ}(sn:0≤s)(su:s≤1):1-‖x‖≤‖1-x*(s:ℂ)‖:=by
  have a:=norm_sub_norm_le (1:ℂ) (x*(s:ℂ));rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg sn] at a
  linarith [mul_le_of_le_one_right (norm_nonneg x) su]

theorem k11_point_deriv {ε a s:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(yu:‖y‖<1)(sn:0≤s)(su:s≤1):
    HasDerivAt (fun a=>k11Integrand ε y a s) (I*y*d11Core ε y a s) a:=by
  let X(z:ℂ):=(((1-ε:ℝ):ℂ))*Complex.exp (z*I)
  have e:X (a:ℂ)=firstArgument ε 0 a:=by simp [X,firstArgument]
  have nx:‖firstArgument ε 0 a‖<1:=by rw [first_arg_norm eu];linarith
  have nz(z:ℂ)(p:‖z‖<1):1-z*(s:ℂ)≠0:=norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr p) (denominator_lower p.le sn su))
  let Q(z:ℂ):=1-X z*(s:ℂ)
  have q0:Q (a:ℂ)≠0:=by dsimp [Q];rw [e];exact nz _ nx
  have w:HasDerivAt (fun z:ℂ=>z*I) I (a:ℂ):=by simpa using (hasDerivAt_id (a:ℂ)).mul_const I
  have dx:HasDerivAt X (X a * I) (a:ℂ):=by
    convert (((Complex.hasDerivAt_exp _).comp (a:ℂ) w).const_mul (((1-ε:ℝ):ℂ))) using 1
    dsimp [X];ring
  have dq:HasDerivAt Q (-(X a*I*(s:ℂ))) (a:ℂ):=((dx.mul_const (s:ℂ)).const_sub (1:ℂ))
  let V:=1-y*(s:ℂ)
  have v0:V≠0:=nz y yu
  have d:=((hasDerivAt_const (a:ℂ) (y*(s:ℂ)^3)).div ((dq.pow 2).mul_const (V^2))
    (mul_ne_zero (pow_ne_zero 2 q0) (pow_ne_zero 2 v0))).comp_ofReal
  convert d using 1
  · funext b;simp [k11Integrand,firstArgument,Q,X,V]
  · dsimp only [d11Core];rw [←e]
    change I*y*(2*X a*(s:ℂ)^4/(Q a^3*V^2))=
      (0*(Q a^2*V^2)-y*(s:ℂ)^3*((2:ℂ)*Q a^(2-1:ℕ)*(-(X a*I*(s:ℂ)))*V^2))/(Q a^2*V^2)^2
    field_simp [q0,v0];ring

theorem k11_derivative {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(yu:‖y‖<1)(a:ℝ):
    HasDerivAt (K11 ε y) (I*y*(∫s in (0:ℝ)..1,d11Core ε y a s)) a:=by
  let F:=k11Integrand ε y
  let G(a s:ℝ):=I*y*d11Core ε y a s
  let C:=2/(ε^3*(1-‖y‖)^2)
  have fm(b:ℝ):Measurable (F b):=by unfold F k11Integrand;fun_prop
  have gm(b:ℝ):Measurable (G b):=by unfold G d11Core;fun_prop
  have nx(b:ℝ):‖firstArgument ε 0 b‖<1:=by rw [first_arg_norm eu];linarith
  have safe(z:ℂ)(p:‖z‖<1)(s:ℝ)(hs:s∈Icc (0:ℝ) 1):1-z*(s:ℂ)≠0:=
    norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr p) (denominator_lower p.le hs.1 hs.2))
  have fi:IntervalIntegrable (F a) volume 0 1:=by
    apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le zero_le_one];unfold F k11Integrand
    have cd(z:ℂ):Continuous (fun s:ℝ=>1-z*(s:ℂ)):=continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    exact (continuous_const.mul (Complex.continuous_ofReal.pow 3)).continuousOn.div
      (((cd _).pow 2).mul ((cd _).pow 2)).continuousOn
      (fun s hs=>mul_ne_zero (pow_ne_zero 2 (safe _ (nx a) _ hs)) (pow_ne_zero 2 (safe _ yu _ hs)))
  have uniform(b s:ℝ)(hs:s∈Icc (0:ℝ) 1):‖G b s‖≤C:=by
    let x:=firstArgument ε 0 b
    let u:=‖1-x*(s:ℂ)‖;let v:=‖1-y*(s:ℂ)‖
    have xu:‖x‖<1:=nx b
    have pre:=denominator_lower xu.le hs.1 hs.2
    have pre':ε≤u:=by dsimp [x] at pre;rw [first_arg_norm eu] at pre;dsimp [u,x];linarith only [pre]
    have pre'':1-‖y‖≤v:=denominator_lower yu.le hs.1 hs.2
    have up:0<u:=ep.trans_le pre';have vp:0<v:=(sub_pos.mpr yu).trans_le pre''
    have den:=mul_le_mul (pow_le_pow_left₀ ep.le pre' 3) (pow_le_pow_left₀ (sub_nonneg.mpr yu.le) pre'' 2) (sq_nonneg _) (by positivity)
    have power:s^4≤1:=pow_le_one₀ hs.1 hs.2
    have num:2*‖x‖*s^4≤2:= (mul_le_of_le_one_right (by positivity) power).trans (by linarith)
    have yn:‖y‖*(2*‖x‖*s^4)≤2:=(mul_le_of_le_one_left (by positivity) yu.le).trans num
    unfold G d11Core;simp only [norm_mul,norm_div,norm_pow,Complex.norm_I,one_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    change ‖y‖*((2*‖x‖*s^4)/(u^3*v^2))≤2/(ε^3*(1-‖y‖)^2)
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity [sub_pos.mpr yu])]
    exact mul_le_mul yn den (by positivity [sub_pos.mpr yu]) (by norm_num)
  have ic {z:ℝ}(hz:z∈uIoc (0:ℝ) 1):z∈Icc (0:ℝ) 1:=by
    rw [uIoc_of_le zero_le_one] at hz;exact ⟨hz.1.le,hz.2⟩
  have res:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (bound:=fun _=>C)
    (μ:=volume) (a:=(0:ℝ)) (b:=1) (x₀:=a) (s:=univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun b=>(fm b).aestronglyMeasurable) fi (gm a).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s hs b _=>uniform b s (ic hs))) intervalIntegrable_const
    (Filter.Eventually.of_forall (fun s hs b _=>k11_point_deriv ep eu yu (ic hs).1 (ic hs).2))
  have d:=res.2;dsimp only [G] at d;rw [intervalIntegral.integral_const_mul] at d;exact d

end PositiveBidisc
