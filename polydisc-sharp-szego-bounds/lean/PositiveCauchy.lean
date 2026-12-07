import KernelJensen
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal
namespace CauchyLp
set_option maxHeartbeats 1200000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem positive_circle {f:Angle→ℝ}{p r:ℝ}(hp:1<p)(pu:p≤2)(hr:r∈Ico 0 1)
    (fi:Integrable f circleHaar)(fp:Integrable (fun v=>f v^p) circleHaar)
    (fn:∀ᵐ v ∂circleHaar,0≤f v):
    (∫u:Angle,‖integralAt (fun v=>(f v:ℂ)) ((r:ℂ)*fourier 1 u)‖^p ∂circleHaar)≤
      (8/(p-1))^p*(∫v,f v^p ∂circleHaar):=by
  let F:=integralAt (fun v=>(f v:ℂ))
  let Z (u:Angle):=(r:ℂ)*fourier 1 u
  let K (u v:Angle):=(poleKernel (Z u) v).re
  have zu(u:Angle):‖Z u‖=r:=by simp [Z,norm_mul,Circle.norm_coe,Real.norm_of_nonneg hr.1]
  have ins(u:Angle):‖Z u‖<1:=(zu u).trans_lt hr.2
  have kb(u v:Angle):K u v≤(1-r)⁻¹:=(kernel_bound (ins u) v).trans_eq (by rw [zu])
  have kn(u v:Angle):0≤K u v:=by dsimp [K];linarith [positive_kernel (ins u) v]
  have km:Measurable (fun a:Angle × Angle=>K a.1 a.2):=by
    unfold K poleKernel Z character;fun_prop
  have fm:Integrable (fun v=>(f v:ℂ)) circleHaar:=Complex.ofRealCLM.integrable_comp fi
  rcases eq_or_lt_of_le (integral_nonneg_of_ae fn) with zero|positive
  · have zf:f=ᵐ[circleHaar] 0:=(integral_eq_zero_iff_of_nonneg_ae fn fi).mp zero.symm
    have pzero:∀u,F (Z u)=0:=by
      intro u;unfold F integralAt;apply integral_eq_zero_of_ae
      filter_upwards [zf] with v hv;simp [show f v=0 from hv]
    change (∫u,‖F (Z u)‖^p ∂circleHaar)≤_
    simp_rw [pzero];simp only [norm_zero,Real.zero_rpow (by linarith :p≠0),integral_zero]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (integral_nonneg_of_ae (fn.mono (fun v h=>Real.rpow_nonneg h _)))
  have dr:DifferentiableOn ℂ F (closedBall (0:ℂ) r):=fun z hz=>(pole_analytic fm ((mem_closedBall_zero_iff.mp hz).trans_lt hr.2)).differentiableWithinAt
  have pr(z:ℂ)(hz:z∈closedBall (0:ℂ) r):0<(F z).re:=
    (mul_pos (by norm_num :0<(1/2:ℝ)) positive).trans_le (positive_at fi fn ((mem_closedBall_zero_iff.mp hz).trans_lt hr.2))
  have at0:(F 0).im=0:=by dsimp only [F];rw [pole_zero];rfl
  have means:=analytic_power_mean hp pu hr.1 dr pr at0
  rw [←haar_circle,←haar_circle] at means
  apply means.trans;apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  let W (v:Angle × Angle):=K v.1 v.2*f v.2^p
  have Fp:Integrable W (circleHaar.prod circleHaar):=by
    apply (fp.comp_snd circleHaar).bdd_mul km.aestronglyMeasurable (c:=(1-r)⁻¹)
    exact Eventually.of_forall (fun v=>by rw [Real.norm_of_nonneg (kn v.1 v.2)];exact kb v.1 v.2)
  have fre:Continuous (fun u=>(F (Z u)).re):=by
    apply Complex.continuous_re.comp
    apply dr.continuousOn.comp_continuous
    · exact continuous_const.mul (fourier 1).continuous
    · intro u;exact mem_closedBall_zero_iff.mpr (zu u).le
  have left:Integrable (fun u=>(F (Z u)).re^p) circleHaar:=by
    exact (fre.rpow_const (fun _=>Or.inr (by linarith))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc (∫u,(F (Z u)).re^p ∂circleHaar)≤∫u,∫v,W (u,v) ∂circleHaar ∂circleHaar:=by
         apply integral_mono_ae left Fp.integral_prod_left
         filter_upwards with u;unfold F;rw [real_integral fi (ins u)]
         change (∫v,K u v*f v ∂circleHaar)^p≤∫v,K u v*f v^p ∂circleHaar
         have ku:Measurable (K u):=Complex.continuous_re.measurable.comp (kernel_measurable (Z u))
         have kfull:(∫v,K u v ∂circleHaar)=1:=real_mass (ins u)
         exact weighted_jensen (μ:=circleHaar) (k:=K u) (f:=f) (B:=(1-r)⁻¹) hp ku (kn u) (kb u) kfull fn fi fp
       _ = ∫v,∫u,W (u,v) ∂circleHaar ∂circleHaar:=integral_integral_swap Fp
       _ = ∫v,f v^p ∂circleHaar:=by
         apply integral_congr_ae;filter_upwards with v
         dsimp only [W];rw [integral_mul_const];change (∫u,(poleKernel ((r:ℂ)*fourier 1 u) v).re ∂circleHaar)*_=_
         rw [output_mass hr,one_mul]

end CauchyLp
