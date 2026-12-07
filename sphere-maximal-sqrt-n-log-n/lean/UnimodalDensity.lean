/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import ZeroMass
open Set Real Filter Topology MeasureTheory
noncomputable section
namespace SphericalLaplace

def slope (a l u:ℝ):=l^2-6*u-4*a^2*u^2

theorem positive_density {l u:ℝ} (lp:0<l) (up:0<u) (a:ℝ):0<density a l u := by
  unfold density KernelHeight.height;positivity

theorem density_derivative (a l:ℝ) {u:ℝ} (up:0<u):
    HasDerivAt (density a l) (density a l u*slope a l u/(4*u^2)) u := by
  have root:=Real.hasDerivAt_sqrt up.ne'
  have hI:=hasDerivAt_id u
  have invDerivative:HasDerivAt (fun v:ℝ=>l^2/(4*v)) (-(l^2)/(4*u^2)) u:=by
    convert (hasDerivAt_const u (l^2)).div (hI.const_mul 4) (by dsimp;positivity) using 1 <;>
      first | rfl | (dsimp;field_simp;ring)
  have g:=(((hI.const_mul (a^2)).const_sub (a*l)).sub invDerivative).exp
  have h:=((((hasDerivAt_const u l).div root (Real.sqrt_pos.mpr up).ne').mul g).div_const
    (2*Real.sqrt Real.pi)).div hI up.ne'
  convert h using 1
  · funext v;rfl
  · unfold density KernelHeight.height slope
    dsimp
    field_simp [(Real.sqrt_pos.mpr up).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring_nf
    rw [Real.sq_sqrt up.le]
    ring

theorem peak {l:ℝ} (lp:0<l) (a:ℝ):
    ∃m>0,slope a l m=0 ∧ MonotoneOn (density a l) (Ioc 0 m) ∧
      AntitoneOn (density a l) (Ici m) := by
  let z:=l^2+1
  have zp:0<z:=by unfold z;positivity
  have hv0:0<slope a l 0:=by simp [slope,sq_pos_of_pos lp]
  have hvz:slope a l z≤0:=by unfold slope z;nlinarith [sq_nonneg (a*(l^2+1)),sq_nonneg l]
  have cont:Continuous (slope a l):=by unfold slope;fun_prop
  obtain ⟨m,hm,he⟩:=intermediate_value_Icc' zp.le cont.continuousOn (show 0∈Icc (slope a l z) (slope a l 0) from ⟨hvz,hv0.le⟩)
  have mp:0<m:=lt_of_le_of_ne hm.1 (by rintro rfl;exact hv0.ne' he)
  have order {u v:ℝ} (nn:0≤u)(uv:u≤v):slope a l v≤slope a l u:=by
    have sq:u^2≤v^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr uv) (show 0≤v+u by linarith)]
    unfold slope;nlinarith [mul_le_mul_of_nonneg_left sq (sq_nonneg a)]
  refine ⟨m,mp,he,?_,?_⟩
  · apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 m)
    · intro x hx;exact (density_derivative a l hx.1).continuousAt.continuousWithinAt
    · intro x hx;exact (density_derivative a l (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have h:=interior_subset hx
      rw [(density_derivative a l h.1).deriv]
      exact div_nonneg (mul_nonneg (positive_density lp h.1 a).le (he ▸ order h.1.le h.2)) (by positivity)
  · apply antitoneOn_of_deriv_nonpos (convex_Ici m)
    · intro x hx;exact (density_derivative a l (mp.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx;exact (density_derivative a l (mp.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have h:=interior_subset hx
      have xp:=mp.trans_le h
      rw [(density_derivative a l xp).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (positive_density lp xp a).le
        (he ▸ order mp.le h)) (by positivity)

theorem height_any {a l u:ℝ} (an:0≤a) (lp:0<l) (up:0<u):
    u*density a l u≤(4+2*sqrt (a*l))/(2*sqrt Real.pi) := by
  have id:u*density a l u=KernelHeight.height a l u:=by unfold density;field_simp
  rw [id]
  rcases an.eq_or_lt with z|p
  · subst a
    let v:=l/(2*sqrt u)
    have vp:0≤v:=by unfold v;positivity
    have h:=KernelHeight.gaussian_bound vp
    have eq:KernelHeight.height 0 l u=(2*v*exp (-v^2))/(2*sqrt Real.pi):=by
      unfold KernelHeight.height v
      rw [show (0:ℝ)*l-0^2*u-l^2/(4*u)=-(l/(2*sqrt u))^2 by
        rw [div_pow,mul_pow,Real.sq_sqrt up.le];ring]
      ring
    rw [eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp;linarith
  · exact KernelHeight.uniform_height_bound p lp up

end SphericalLaplace
