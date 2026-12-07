import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory Complex
open scoped Interval
namespace BidiscKernel
set_option maxHeartbeats 1200000

def fourTerms (x y s : ℂ) : ℂ :=
  x*y*s^3/((1-x*s)^2*(1-y*s)^2) + x*s^2/((1-x*s)^2*(1-y*s)) +
    y*s^2/((1-x*s)*(1-y*s)^2) + s/((1-x*s)*(1-y*s))

def compact (x y s : ℂ) : ℂ := s/((1-x*s)^2*(1-y*s)^2)
def kernel (x y : ℂ) : ℂ := (1/(2*(Real.pi:ℂ)^2))* ∫ s in (0:ℝ)..1, fourTerms x y s

theorem positive_real_part {x : ℂ} (hx : ‖x‖<1) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    0 < (1-x*(s:ℂ)).re := by
  have h : ‖x*(s:ℂ)‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hs.2).trans_lt hx
  simp only [sub_re,one_re]
  linarith [(x*(s:ℂ)).re_le_norm]

private theorem nz {x : ℂ} (hx : ‖x‖<1) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    1-x*(s:ℂ) ≠ 0 := by
  intro h
  have H := positive_real_part hx hs
  simpa [h] using H

theorem compact_form {x y : ℂ} (hx : ‖x‖<1) (hy : ‖y‖<1) :
    kernel x y=(1/(2*(Real.pi:ℂ)^2))* ∫ s in (0:ℝ)..1, compact x y s := by
  unfold kernel
  apply congrArg (fun u : ℂ => (1/(2*(Real.pi:ℂ)^2))*u)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  unfold fourTerms compact
  field_simp [nz hx hs,nz hy hs]; ring

private theorem integrable_compact {x y : ℂ} (hx : ‖x‖<1) (hy : ‖y‖<1) :
    IntervalIntegrable (fun s : ℝ => compact x y s) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  unfold compact
  apply ContinuousOn.div (f := fun s : ℝ => (s:ℂ)) (g := fun s : ℝ => (1-x*(s:ℂ))^2*(1-y*(s:ℂ))^2)
    Complex.continuous_ofReal.continuousOn
    (((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow 2).mul
      ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow 2)).continuousOn
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  exact mul_ne_zero (pow_ne_zero _ (nz hx hs)) (pow_ne_zero _ (nz hy hs))

def primitive (x y s : ℂ) : ℂ := (1/(x-y)^2)*(x*s/(1-x*s)+y*s/(1-y*s)+
    (x+y)/(x-y)*(log (1-x*s)-log (1-y*s)))

private theorem d_primitive {x y : ℂ} (hx : ‖x‖<1) (hy : ‖y‖<1) (hxy : x≠y)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    HasDerivAt (fun t : ℝ => primitive x y t) (compact x y s) s := by
  let w : ℂ := s
  have lin (a : ℂ) : HasDerivAt (fun t : ℂ => 1-a*t) (-a) w :=
    (((hasDerivAt_id w).const_mul a).const_sub 1).congr_deriv (by ring)
  have lx := (hasDerivAt_log (mem_slitPlane_iff.2 (Or.inl (positive_real_part hx hs)))).comp w (lin x)
  have ly := (hasDerivAt_log (mem_slitPlane_iff.2 (Or.inl (positive_real_part hy hs)))).comp w (lin y)
  have rx := ((hasDerivAt_id w).const_mul x).div (lin x) (nz hx hs)
  have ry := ((hasDerivAt_id w).const_mul y).div (lin y) (nz hy hs)
  apply HasDerivAt.comp_ofReal
  apply (((rx.add ry).add ((lx.sub ly).const_mul ((x+y)/(x-y)))).const_mul (1/(x-y)^2)).congr_deriv
  dsimp [compact,w];field_simp [sub_ne_zero.mpr hxy,nz hx hs,nz hy hs];ring

theorem log_quotient {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) : log (a/b)=log a-log b := by
  have an : a≠0 := by intro h;simpa [h] using ha
  have bn : b≠0 := by intro h;simpa [h] using hb
  obtain ⟨a1,a2⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
  obtain ⟨b1,b2⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.2 (Or.inl hb))
  have hexp : exp (log a-log b)=a/b := by rw [exp_sub,exp_log an,exp_log bn]
  rw [←hexp, log_exp] <;> simp only [sub_im,log_im] <;> linarith

theorem published_off_diagonal {x y : ℂ} (hx : ‖x‖<1) (hy : ‖y‖<1) (hxy : x≠y) :
    kernel x y=(1/(2*(Real.pi:ℂ)^2))*(x/((1-x)*(x-y)^2)+y/((1-y)*(x-y)^2)+
      (x+y)/(x-y)^3*log ((1-x)/(1-y))) := by
  rw [compact_form hx hy]
  have hd (s : ℝ) (hs : s∈uIcc (0:ℝ) 1) := d_primitive hx hy hxy s (by simpa using hs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (integrable_compact hx hy)]
  have h1 (a : ℂ) (ha : ‖a‖<1) : 0<(1-a).re := by simp; linarith [a.re_le_norm]
  rw [log_quotient (h1 x hx) (h1 y hy)]
  simp only [primitive,Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,sub_zero,log_one,zero_div,add_zero]
  have nx : 1-x≠0 := by have := nz hx (show (1:ℝ)∈Icc 0 1 by norm_num);simpa using this
  have ny : 1-y≠0 := by have := nz hy (show (1:ℝ)∈Icc 0 1 by norm_num);simpa using this
  apply congrArg (fun u : ℂ => (1/(2*(Real.pi:ℂ)^2))*u)
  field_simp [sub_ne_zero.mpr hxy,nx,ny] <;> ring

theorem diagonal (x : ℂ) (hx : ‖x‖<1) : kernel x x = (3-x)/(12*(Real.pi:ℂ)^2*(1-x)^3) := by
  rw [compact_form hx hx]
  let F := fun w : ℂ => w^2*(3-x*w)/(6*(1-x*w)^3)
  have hd (s : ℝ) (hs : s∈uIcc (0:ℝ) 1) : HasDerivAt (fun t : ℝ => F t) (compact x x s) s := by
    have hxn := nz hx (show s∈Icc 0 1 by simpa using hs)
    have lin := (hasDerivAt_id (s:ℂ)).const_mul x
    have d := ((hasDerivAt_pow 2 (s:ℂ)).mul (lin.const_sub 3)).div (((lin.const_sub 1).pow 3).const_mul 6)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hxn))
    apply HasDerivAt.comp_ofReal
    apply d.congr_deriv
    dsimp [compact];field_simp [hxn];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (integrable_compact hx hx)]
  have nx : 1-x≠0 := by have := nz hx (show (1:ℝ)∈Icc 0 1 by norm_num);simpa using this
  have pp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [F];field_simp [nx,pp];ring

end BidiscKernel
