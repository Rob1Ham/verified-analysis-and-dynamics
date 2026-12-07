import AngularDifferentiation
import SeriesKernel
noncomputable section
open Set Real Complex MeasureTheory Filter Topology
open scoped Interval
namespace PositiveBidisc
set_option maxHeartbeats 400000

/-- Retaining the factor s is essential when y lies near the negative real axis. -/
theorem scaled_chord {y:ℂ}(hy:‖y‖≤1){s:ℝ}(sn:0≤s)(su:s≤1):
    s*‖1-y‖≤‖1-y*(s:ℂ)‖:=by
  have r:y.re≤1:=(Complex.re_le_norm _).trans hy
  have n:0≤(1-s)*((1-s)+2*s*(1-y.re)):=by
    apply mul_nonneg (sub_nonneg.mpr su);positivity [sub_nonneg.mpr r,sub_nonneg.mpr su]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_sub,zero_mul,zero_add,add_zero]
  nlinarith only [n]

def coefficientIntegrand (ε:ℝ)(y:ℂ)(n:ℕ)(s:ℝ):ℂ:=
  ((n:ℂ)+1)*(((1-ε:ℝ):ℂ))^n*y*(s:ℂ)^(n+3)/(1-y*(s:ℂ))^2

def coefficient (ε:ℝ)(y:ℂ)(n:ℕ):ℂ:=∫s in (0:ℝ)..1,coefficientIntegrand ε y n s

theorem coefficient_regular {y:ℂ}(hy:‖y‖<1)(ε:ℝ)(n:ℕ):
    ContinuousOn (coefficientIntegrand ε y n) (uIcc 0 1):=by
  rw [uIcc_of_le zero_le_one]
  have cd:Continuous (fun s:ℝ=>1-y*(s:ℂ)):=continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  unfold coefficientIntegrand
  apply (continuous_const.mul (Complex.continuous_ofReal.pow (n+3))).continuousOn.div (cd.pow 2).continuousOn
  intro s hs;exact pow_ne_zero _ (norm_pos_iff.mp ((sub_pos.mpr hy).trans_le (denominator_lower hy.le hs.1 hs.2)))

theorem coefficient_pointwise {y:ℂ}{ε s:ℝ}(ep:0≤ε)(eu:ε≤1)(hy:‖y‖<1)(sn:0≤s)(su:s≤1)(n:ℕ):
    ‖coefficientIntegrand ε y n s‖≤((n:ℝ)+1)*(1-ε)^n*s^n/‖1-y‖^2:=by
  let B:=‖1-y‖;let V:=‖1-y*(s:ℂ)‖
  have bp:0<B:=norm_pos_iff.mpr (by intro h;rw [←sub_eq_zero.mp h,norm_one] at hy;exact lt_irrefl _ hy)
  have vp:0<V:=(sub_pos.mpr hy).trans_le (denominator_lower hy.le sn su)
  have h:s*B≤V:=scaled_chord hy.le sn su
  have h2: (s*B)^2≤V^2:=pow_le_pow_left₀ (by positivity) h 2
  have rem:‖y‖*s≤1:=(mul_le_of_le_one_right (norm_nonneg _) su).trans hy.le
  have prod:=mul_le_mul rem h2 (sq_nonneg _) zero_le_one
  let A:=((n:ℝ)+1)*(1-ε)^n*s^n
  have ap:0≤A:=by dsimp [A];positivity [sub_nonneg.mpr eu]
  have nn:‖(n:ℂ)+1‖=(n:ℝ)+1:=by rw [←Nat.cast_one (R:=ℂ),←Nat.cast_add,Complex.norm_natCast];push_cast;rfl
  unfold coefficientIntegrand
  rw [norm_div,norm_pow,norm_mul,norm_mul,norm_mul,nn,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr eu),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg sn,pow_add]
  change (((n:ℝ)+1)*(1-ε)^n*‖y‖)*(s^n*s^3)/V^2≤A/B^2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have t:=mul_le_mul_of_nonneg_left prod ap
  dsimp only [A] at t ⊢
  nlinarith only [t]

theorem coefficient_norm {y:ℂ}{ε:ℝ}(ep:0≤ε)(eu:ε≤1)(hy:‖y‖<1)(n:ℕ):
    ‖coefficient ε y n‖≤(1-ε)^n/‖1-y‖^2:=by
  let C:=((n:ℝ)+1)*(1-ε)^n/‖1-y‖^2
  have c:=coefficient_regular hy ε n
  unfold coefficient
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  refine (intervalIntegral.integral_mono_on zero_le_one c.norm.intervalIntegrable
    ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 1) (g:=fun s:ℝ=>C*s^n) ?_).trans_eq ?_
  · intro s hs
    exact (coefficient_pointwise ep eu hy hs.1 hs.2 n).trans_eq (by dsimp only [C];ring)
  · rw [intervalIntegral.integral_const_mul,integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n),one_pow,sub_zero]
    dsimp [C];field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring

end PositiveBidisc
