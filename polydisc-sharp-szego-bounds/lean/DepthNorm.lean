import DepthSlices
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000

def depthProfile(p:ℝ)(F:ℝ × AnglePair→ℂ)(t:ℝ):ℂ:=(torusSize p (fun u=>F (t,u)):ℂ)

theorem size_formula {p:ℝ}(hp:1<p){F:ℝ × AnglePair→ℂ}(m:Measurable F)(t:ℝ):
    eLpNorm (fun u=>F (t,u)) (ENNReal.ofReal p) torusHaar=(∫⁻u,‖F (t,u)‖ₑ^p ∂torusHaar)^p⁻¹:=by
  have pp:0<p:=by linarith
  have meas:Measurable (fun u=>F (t,u)):=m.comp (measurable_const.prodMk measurable_id)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr pp) ENNReal.ofReal_ne_top meas.aestronglyMeasurable,ENNReal.toReal_ofReal pp.le,one_div]

theorem depth_profile_meas {p:ℝ}(hp:1<p){F:ℝ × AnglePair→ℂ}(m:Measurable F):Measurable (depthProfile p F):=by
  have mi:Measurable (fun t:ℝ=>∫⁻u,‖F (t,u)‖ₑ^p ∂torusHaar):=(m.enorm.pow_const p).lintegral_prod_right'
  unfold depthProfile torusSize;simp_rw [size_formula hp m]
  exact Complex.measurable_ofReal.comp (mi.pow_const p⁻¹).ennreal_toReal

theorem product_profile_norm {p:ℝ}(hp:1<p){F:ℝ × AnglePair→ℂ}(m:Measurable F)
    (fi:∀ᵐ t∂radialArea,MemLp (fun u=>F (t,u)) (ENNReal.ofReal p) torusHaar):
    eLpNorm F (ENNReal.ofReal p) (radialArea.prod torusHaar)=eLpNorm (depthProfile p F) (ENNReal.ofReal p) radialArea:=by
  have pp:0<p:=by linarith
  have pos:=ENNReal.ofReal_ne_zero_iff.mpr pp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal pos ENNReal.ofReal_ne_top m.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal pos ENNReal.ofReal_ne_top (depth_profile_meas hp m).aestronglyMeasurable,ENNReal.toReal_ofReal pp.le]
  apply congrArg (fun v:ℝ≥0∞=>v^(1/p))
  rw [lintegral_prod _ (m.enorm.pow_const p).aemeasurable]
  apply lintegral_congr_ae;filter_upwards [fi] with t ht
  unfold depthProfile;rw [←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (torus_size_nonneg ..)]
  unfold torusSize;rw [ENNReal.ofReal_toReal ht.ne,size_formula hp m t,ENNReal.rpow_inv_rpow pp.ne']

abbrev DepthArguments:=((ℝ × AnglePair) × ℝ) × AnglePair

def depthArgumentMap (same:Bool)(ε:ℝ)(z:DepthArguments):ℂ × ℂ:=
  (coordinate (radii same ε z.1.1.1 z.1.2).1 (z.1.1.2.2-z.2.2),
   coordinate (radii same ε z.1.1.1 z.1.2).2 (z.1.1.2.1-z.2.1))

theorem depth_argument_cont (same:Bool)(ε:ℝ):Continuous (depthArgumentMap same ε):=by
  have cc:Continuous clamp:=by unfold clamp;fun_prop
  cases same <;> unfold depthArgumentMap radii coordinate <;> simp only [ite_true,ite_false,Bool.false_eq_true,Prod.fst,Prod.snd] <;> fun_prop

theorem depth_argument_meas (same:Bool)(ε:ℝ):Measurable (depthArgumentMap same ε):=by
  have cc:Measurable clamp:=by unfold clamp;fun_prop
  cases same <;> unfold depthArgumentMap radii coordinate <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop

theorem raw_integrand_meas (same:Bool)(ε:ℝ){F:ℝ × AnglePair→ℂ}(m:Measurable F):
    Measurable (fun z:DepthArguments=>sourcePolarKernel same ε z.1.1.1 z.1.2 z.1.1.2 z.2*F (z.1.2,z.2)):=by
  let k(q:ℂ × ℂ):=BidiscKernel.kernel q.1 q.2
  let Φ(z:DepthArguments):ℝ × AnglePair:=(z.1.2,z.2)
  have mm:Measurable Φ:=by unfold Φ;fun_prop
  have kk:Measurable k:=source_kernel_meas
  change Measurable ((k ∘ depthArgumentMap same ε)*(F ∘ Φ))
  exact (kk.comp (depth_argument_meas same ε)).mul (m.comp mm)

theorem raw_polar_meas (same:Bool)(ε:ℝ){F:ℝ × AnglePair→ℂ}(m:Measurable F):
    Measurable (depthOutput same ε F):=by
  have h:=raw_integrand_meas same ε m
  have ii:=h.stronglyMeasurable.integral_prod_right' (ν:=torusHaar)
  exact (ii.integral_prod_right' (ν:=radialArea)).measurable

theorem depth_profile_bound (same:Bool){p ε t:ℝ}(hp:1<p)(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)
    {F:ℝ × AnglePair→ℂ}(cf:Continuous F)(fi:MemLp (depthProfile p F) (ENNReal.ofReal p) radialArea):
    ‖depthProfile p (depthOutput same ε F) t‖ ≤
      (1024*exponentLoss p/Real.pi^2)*‖hilbertRadial (depthProfile p F) t‖:=by
  let N(τ:ℝ):=torusSize p (fun q=>F (τ,q))
  let g(z:ℝ × AnglePair):=angularDepth same ε t z.1 F z.2
  let C:=1024*exponentLoss p/Real.pi^2
  have cg:Continuous g:=angular_depth_cont same he ht cf
  have first:=depth_minkowski hp cg
  have scalar:Integrable (fun τ:ℝ=>(1/(t+τ))*N τ) radialArea:=by
    have ii:=hilbert_integrable hp fi ht.1
    have e(τ:ℝ):(((1/(t+τ):ℝ):ℂ)*depthProfile p F τ).re=(1/(t+τ))*N τ:=by
      change (((1/(t+τ):ℝ):ℂ)*((N τ:ℝ):ℂ)).re=(1/(t+τ))*N τ
      rw [←Complex.ofReal_mul,Complex.ofReal_re]
    have integr:Integrable (fun τ=>(((1/(t+τ):ℝ):ℂ)*depthProfile p F τ).re) radialArea:=Complex.reCLM.integrable_comp ii
    simpa only [e] using integr
  have eq:‖hilbertRadial (depthProfile p F) t‖=∫τ,(1/(t+τ))*N τ ∂radialArea:=by
    have pos:0≤∫τ,(1/(t+τ))*N τ ∂radialArea:=integral_nonneg_of_ae (depth_support.mono (fun τ hτ=>mul_nonneg (by positivity [ht.1,hτ.1]) (torus_size_nonneg ..)))
    unfold hilbertRadial
    have e(τ:ℝ):((1/(t+τ):ℝ):ℂ)*depthProfile p F τ=(((1/(t+τ))*N τ:ℝ):ℂ):=by unfold depthProfile N;push_cast;rfl
    simp_rw [e];rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg pos]
  rw [eq]
  change ‖((torusSize p (fun u=>∫τ,g (τ,u) ∂radialArea):ℝ):ℂ)‖≤_
  rw [Complex.norm_real,Real.norm_of_nonneg (torus_size_nonneg ..),←integral_const_mul]
  apply first.trans
  apply integral_mono_ae (depth_cont_integrable (torus_profile_cont hp cg)) (scalar.const_mul C)
  filter_upwards [depth_support] with τ hτ
  have b:=angular_depth_gain same he ht ⟨hτ.1.le,hτ.2⟩ hp cf
  apply b.trans_eq
  change (C/(t+τ))*N τ=C*((1/(t+τ))*N τ);ring

end CauchyLp
