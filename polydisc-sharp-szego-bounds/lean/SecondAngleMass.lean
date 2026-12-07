import JournalAngularLp
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem second_angle_mass {a:ℝ}(ha:a∈Ico 0 1)(u:Angle):
    (∫v:Angle,1/‖1-(a:ℂ)*fourier 1 (u-v)‖^2 ∂circleHaar)=1/(1-a^2):=by
  let z:ℂ:=(a:ℂ)*fourier 1 u
  have zn:‖z‖=a:=by simp [z,norm_mul,Circle.norm_coe,Real.norm_of_nonneg ha.1]
  have zu:‖z‖<1:=zn.trans_lt ha.2
  have pos:0<1-a^2:=by nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0<1+a by linarith [ha.1])]
  have eqn(v:Angle):1/‖1-(a:ℂ)*fourier 1 (u-v)‖^2=(2*(poleKernel z v).re-1)/(1-a^2):=by
    have input:=real_kernel zu v
    rw [zn] at input
    rw [mode_character]
    have B:(a:ℂ)*(fourier 1 u*fourier (-1) v)=z*character v:=by unfold z character;ring
    rw [B]
    rw [input,add_sub_cancel_left]
    field_simp [pos.ne']
  let K(v:Angle):=(poleKernel z v).re
  have i:Integrable (poleKernel z) circleHaar:=by simpa using (pole_integrable (f:=fun _:Angle=>(1:ℂ)) (integrable_const _) zu)
  have ki:Integrable K circleHaar:=Complex.reCLM.integrable_comp i
  have mass:(∫v,K v ∂circleHaar)=1:=real_mass zu
  simp_rw [eqn];rw [integral_div]
  change (∫v,2*K v-1 ∂circleHaar)/(1-a^2)=_
  rw [integral_sub (ki.const_mul _) (integrable_const _),integral_const_mul,mass];simp;ring

theorem same_face_mass {t τ:ℝ}(ht:t∈Icc 0 1)(hτ:τ∈Icc 0 1)(pos:0<t+τ)(u:Angle):
    (∫v:Angle,1/‖1-(((1-t)*(1-τ):ℝ):ℂ)*fourier 1 (u-v)‖^2 ∂circleHaar)≤2/(t+τ):=by
  let a:=(1-t)*(1-τ)
  have an:0≤a:=mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hτ.2)
  have tlo:t≤1-a:=by unfold a;nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hτ.1]
  have τlo:τ≤1-a:=by unfold a;nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) ht.1]
  have au:a<1:=by linarith
  have d:0<1-a^2:=by nlinarith [mul_pos (sub_pos.mpr au) (show 0<1+a by linarith)]
  rw [second_angle_mass (a:=a) ⟨an,au⟩ u]
  apply (div_le_div_iff₀ d pos).mpr
  nlinarith [mul_nonneg an (sub_nonneg.mpr au.le)]

theorem cross_face_mass {t τ:ℝ}(ht:t∈Icc 0 1)(hτ:τ∈Icc 0 1)(pos:0<t+τ)(u:Angle):
    (∫v:Angle,1/‖1-((1-max t τ:ℝ):ℂ)*fourier 1 (u-v)‖^2 ∂circleHaar)≤2/(t+τ):=by
  let a:=1-max t τ
  have mt:t≤max t τ:=le_max_left ..;have mτ:τ≤max t τ:=le_max_right ..
  have lo:0≤a:=sub_nonneg.mpr (max_le ht.2 hτ.2)
  have mp:0<max t τ:=by linarith
  have hi:a<1:=by dsimp [a];linarith
  have d:0<1-a^2:=by nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+a by linarith)]
  rw [second_angle_mass (a:=a) ⟨lo,hi⟩ u]
  apply (div_le_div_iff₀ d pos).mpr
  have g:=mul_nonneg lo (sub_nonneg.mpr hi.le)
  have e:1-a=max t τ:=by dsimp [a];ring
  linarith [show a*a=a^2 by ring]

theorem smaller_radius_mass {t τ a:ℝ}(ht:t∈Icc 0 1)(hτ:τ∈Icc 0 1)(pos:0<t+τ)
    (an:0≤a)(upper:a≤1-max t τ)(u:Angle):
    (∫v:Angle,1/‖1-(a:ℂ)*fourier 1 (u-v)‖^2 ∂circleHaar)≤2/(t+τ):=by
  have mp:0<max t τ:=by have h:=le_max_left t τ;have g:=le_max_right t τ;linarith
  have ru:1-max t τ<1:=by linarith
  have rn:0≤1-max t τ:=an.trans upper
  have d:0<1-(1-max t τ)^2:=by nlinarith [mul_pos (sub_pos.mpr ru) (show 0<1+(1-max t τ) by linarith)]
  have ref:=cross_face_mass ht hτ pos u
  rw [second_angle_mass (a:=1-max t τ) ⟨rn,ru⟩ u] at ref
  rw [second_angle_mass (a:=a) ⟨an,upper.trans_lt ru⟩ u]
  apply le_trans _ ref
  exact one_div_le_one_div_of_le d (sub_le_sub_left (sq_le_sq₀ an rn |>.mpr upper) 1)

end CauchyLp
