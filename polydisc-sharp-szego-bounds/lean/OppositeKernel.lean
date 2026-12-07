import BoundaryDistance
import FaceAlgebra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set Real Complex MeasureTheory Filter Topology
open scoped Interval
noncomputable section
namespace OppositeHolder
set_option maxHeartbeats 450000

def atRadius (h α:ℝ):ℂ:=((1-h:ℝ):ℂ)*Complex.exp ((α:ℂ)*I)

theorem chord_denominator {s h α:ℝ}(s0:0≤s)(s1:s≤1)(h0:0≤h)(h1:h≤1)(angle:|α|≤Real.pi):
    1-s+h+|α|≤2*(1+Real.pi)*‖1-atRadius h α*(s:ℂ)‖:=by
  let u:=1-s*(1-h)
  have u0:0≤u:=by unfold u;nlinarith [mul_nonneg s0 h0]
  have u1:u≤1:=by unfold u;linarith [mul_nonneg s0 (sub_nonneg.mpr h1)]
  have us:1-s≤u:=by unfold u;nlinarith [mul_nonneg s0 h0]
  have uh:h≤u:=by unfold u;nlinarith [mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr h1)]
  have d:=BidiscDistance.lemma_3_3 u0 u1 angle
  have v:atRadius h α*(s:ℂ)=((1-u:ℝ):ℂ)*Complex.exp ((α:ℂ)*I):=by unfold atRadius u;push_cast;ring
  rw [v]
  have b:=(div_le_iff₀ (show 0<1+Real.pi by positivity)).mp d.2.1
  change u+|α|≤‖1-(((1-u:ℝ):ℂ)*Complex.exp ((α:ℂ)*I))‖*(1+Real.pi) at b
  nlinarith only [b,us,uh,abs_nonneg α]

theorem continuousFactor {k:ℝ}(kp:0<k):ContinuousOn (fun s:ℝ=>1/(1-s+k)^2) (uIcc 0 1):=by
  rw [uIcc_of_le zero_le_one]
  let f(s:ℝ):=1-s+k
  have c:Continuous f:=by unfold f;fun_prop
  apply ContinuousOn.div (f:=fun _:ℝ=>1) (g:=fun s=>f s^2) continuousOn_const (c.pow 2).continuousOn
  intro s hs
  have z:0<f s:=by unfold f;linarith [hs.2]
  exact pow_ne_zero 2 z.ne'

theorem squared_integral {k:ℝ}(kp:0<k):
    (∫s in (0:ℝ)..1,1/(1-s+k)^2)=1/k-1/(1+k):=by
  let F(s:ℝ):=1/(1-s+k)
  have c:=continuousFactor kp
  have D(s:ℝ)(hs:s∈uIcc (0:ℝ) 1):HasDerivAt F (1/(1-s+k)^2) s:=by
    rw [uIcc_of_le zero_le_one] at hs
    have nz:1-s+k≠0:=by linarith [hs.2]
    have h:=(hasDerivAt_const s (1:ℝ)).div (((hasDerivAt_id s).const_sub 1).add_const k) nz
    convert h using 1
    · funext t;rfl
    · dsimp;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D c.intervalIntegrable]
  simp [F]

/-- Opposite-face integral kernel estimate. -/
theorem kernel_bound {h τ α β:ℝ}(hp:0<h)(h1:h≤1)(rp:0<τ)(r1:τ≤1)
    (aa:|α|≤Real.pi)(bb:|β|≤Real.pi):
    ‖BidiscKernel.kernel (atRadius τ α) (atRadius h β)‖ ≤
      (2*(1+Real.pi))^4/(2*Real.pi^2*((τ+|α|)*(h+|β|)^2)) := by
  let x:=atRadius τ α
  let y:=atRadius h β
  let k:=τ+|α|
  let H:=h+|β|
  let C:=2*(1+Real.pi)
  have cp:0<C:=by unfold C;positivity
  have kp:0<k:=by unfold k;positivity
  have Hp:0<H:=by unfold H;positivity
  have xr:x.re<1:=by
    have n:‖x‖=1-τ:=by rw [show ‖x‖=‖((1-τ:ℝ):ℂ)‖*‖Complex.exp ((α:ℂ)*I)‖ from norm_mul ..,norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr r1)]
    linarith [Complex.re_le_norm x]
  have yr:y.re<1:=by
    have n:‖y‖=1-h:=by rw [show ‖y‖=‖((1-h:ℝ):ℂ)‖*‖Complex.exp ((β:ℂ)*I)‖ from norm_mul ..,norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith [Complex.re_le_norm y]
  have bound(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
      ‖BidiscKernel.compact x y s‖≤(C^4/H^2)*(1/(1-s+k)^2):=by
    let a:=‖1-x*(s:ℂ)‖
    let b:=‖1-y*(s:ℂ)‖
    have A:1-s+k≤C*a:=by simpa [k,C,a,x,add_assoc] using chord_denominator hs.1 hs.2 rp.le r1 aa
    have B:H≤C*b:=by
      have p:=chord_denominator hs.1 hs.2 hp.le h1 bb
      change 1-s+h+|β|≤C*b at p;dsimp only [H];linarith [hs.2]
    have D:0<1-s+k:=by linarith [hs.2]
    have a0:0<a:=by by_contra! bad;linarith [mul_nonpos_of_nonneg_of_nonpos cp.le bad]
    have b0:0<b:=by by_contra! bad;linarith [mul_nonpos_of_nonneg_of_nonpos cp.le bad]
    have prod:=mul_le_mul (pow_le_pow_left₀ D.le A 2) (pow_le_pow_left₀ Hp.le B 2) (sq_nonneg H) (sq_nonneg (C*a))
    unfold BidiscKernel.compact
    rw [norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    change s/(a^2*b^2)≤_
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [prod,mul_le_mul_of_nonneg_right hs.2 (show 0≤H^2*(1-s+k)^2 by positivity)]
  have C0:0≤C^4/H^2:=by positivity
  have uc:ContinuousOn (fun s:ℝ=>(C^4/H^2)*(1/(1-s+k)^2)) (uIcc 0 1):=continuousOn_const.mul (continuousFactor kp)
  have est:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) zero_le_one
    (Eventually.of_forall (fun s (hs:s∈Ioc (0:ℝ) 1)=>bound s ⟨hs.1.le,hs.2⟩)) uc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul,squared_integral kp] at est
  have pos:0≤1/(1+k):=by positivity
  have simple:=est.trans (mul_le_mul_of_nonneg_left (sub_le_self _ pos) C0)
  change ‖BidiscKernel.kernel x y‖≤_
  rw [FaceIntegral.compact_form xr yr,norm_mul,show 1/(2*(Real.pi:ℂ)^2)=((1/(2*Real.pi^2):ℝ):ℂ) by push_cast;rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left simple (by positivity)).trans_eq
  change (1/(2*Real.pi^2))*(C^4/H^2*(1/k))=C^4/(2*Real.pi^2*(k*H^2))
  ring

end OppositeHolder
