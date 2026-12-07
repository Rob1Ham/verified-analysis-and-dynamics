import ComplexKernel

noncomputable section
open Set MeasureTheory Complex Filter Topology Metric
open scoped ENNReal Interval ComplexConjugate
namespace FaceIntegral
set_option maxHeartbeats 1200000
open BidiscKernel

private theorem right_half {x : ℂ} (hx : x.re<1) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    0 < (1-x*(s:ℂ)).re := by
  simp only [sub_re,one_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  by_cases h : 0≤x.re
  · linarith [mul_le_of_le_one_right h hs.2]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hs.1]

private theorem nz {x : ℂ} (hx : x.re<1) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    1-x*(s:ℂ) ≠ 0 := by
  intro h
  have H := right_half hx hs
  simpa [h] using H

theorem compact_form {x y : ℂ} (hx : x.re<1) (hy : y.re<1) :
    kernel x y=(1/(2*(Real.pi:ℂ)^2))* ∫ s in (0:ℝ)..1, compact x y s := by
  unfold kernel
  apply congrArg (fun u : ℂ => (1/(2*(Real.pi:ℂ)^2))*u)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  unfold fourTerms compact
  field_simp [nz hx hs,nz hy hs]; ring

private theorem integrable_compact {x y : ℂ} (hx : x.re<1) (hy : y.re<1) :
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

private theorem d_primitive {x y : ℂ} (hx : x.re<1) (hy : y.re<1) (hxy : x≠y)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    HasDerivAt (fun t : ℝ => primitive x y t) (compact x y s) s := by
  let w : ℂ := s
  have lin (a : ℂ) : HasDerivAt (fun t : ℂ => 1-a*t) (-a) w :=
    (((hasDerivAt_id w).const_mul a).const_sub 1).congr_deriv (by ring)
  have lx := (hasDerivAt_log (mem_slitPlane_iff.2 (Or.inl (right_half hx hs)))).comp w (lin x)
  have ly := (hasDerivAt_log (mem_slitPlane_iff.2 (Or.inl (right_half hy hs)))).comp w (lin y)
  have rx := ((hasDerivAt_id w).const_mul x).div (lin x) (nz hx hs)
  have ry := ((hasDerivAt_id w).const_mul y).div (lin y) (nz hy hs)
  apply HasDerivAt.comp_ofReal
  apply (((rx.add ry).add ((lx.sub ly).const_mul ((x+y)/(x-y)))).const_mul (1/(x-y)^2)).congr_deriv
  dsimp [compact,w];field_simp [sub_ne_zero.mpr hxy,nz hx hs,nz hy hs];ring

theorem off_diagonal {x y : ℂ} (hx : x.re<1) (hy : y.re<1) (hxy : x≠y) :
    kernel x y=(1/(2*(Real.pi:ℂ)^2))*(x/((1-x)*(x-y)^2)+y/((1-y)*(x-y)^2)+
      (x+y)/(x-y)^3*log ((1-x)/(1-y))) := by
  rw [compact_form hx hy]
  have hd (s : ℝ) (hs : s∈uIcc (0:ℝ) 1) := d_primitive hx hy hxy s (by simpa using hs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (integrable_compact hx hy)]
  have h1 (a : ℂ) (ha : a.re<1) : 0<(1-a).re := by simp; linarith
  rw [log_quotient (h1 x hx) (h1 y hy)]
  simp only [primitive,Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,sub_zero,log_one,zero_div,add_zero]
  have nx : 1-x≠0 := by have := nz hx (show (1:ℝ)∈Icc 0 1 by norm_num);simpa using this
  have ny : 1-y≠0 := by have := nz hy (show (1:ℝ)∈Icc 0 1 by norm_num);simpa using this
  apply congrArg (fun u : ℂ => (1/(2*(Real.pi:ℂ)^2))*u)
  field_simp [sub_ne_zero.mpr hxy,nx,ny] <;> ring

end FaceIntegral
