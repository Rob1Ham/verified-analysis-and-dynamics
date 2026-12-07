import DepthKernel
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem depth_cont_integrable {E:Type*}[NormedAddCommGroup E]{g:ℝ→E}(c:Continuous g):Integrable g radialArea:=by
  have i:IntegrableOn g (Icc (0:ℝ) 1):=c.continuousOn.integrableOn_compact isCompact_Icc
  have j:Integrable g unitRadial:=i.mono_set Ioc_subset_Icc_self
  exact j.mono_measure area_le

theorem depth_support:∀ᵐ t∂radialArea,t∈Ioc (0:ℝ) 1:=ae_mono area_le (ae_restrict_mem measurableSet_Ioc)

def torusSize(p:ℝ)(g:AnglePair→ℂ):ℝ:=(eLpNorm g (ENNReal.ofReal p) torusHaar).toReal
theorem torus_size_nonneg (p:ℝ)(g:AnglePair→ℂ):0≤torusSize p g:=ENNReal.toReal_nonneg

theorem into_torus_norm {p:ℝ}(hp:1<p)(g:TorusFunctions):
    let i:Fact (1≤ENNReal.ofReal p):=⟨by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le⟩
    ‖ContinuousMap.toLp (E:=ℂ) (ENNReal.ofReal p) torusHaar ℂ g‖=torusSize p g:=by
  intro i;rw [Lp.norm_def,eLpNorm_congr_ae (ContinuousMap.coeFn_toLp torusHaar g)];rfl

theorem torus_profile_cont {p:ℝ}(hp:1<p){F:ℝ × AnglePair→ℂ}(c:Continuous F):
    Continuous (fun t:ℝ=>torusSize p (fun q=>F (t,q))):=by
  let P:=ENNReal.ofReal p
  letI:Fact (1≤P):=⟨by dsimp [P];exact_mod_cast ENNReal.ofReal_le_ofReal hp.le⟩
  let Q:=ContinuousMap.toLp (E:=ℂ) P torusHaar ℂ
  let W: C(ℝ,TorusFunctions):=(⟨F,c⟩:C(ℝ × AnglePair,ℂ)).curry
  exact ((Q.continuous.comp W.continuous).norm.congr (fun t=>into_torus_norm hp (W t)))

theorem torus_parameter_integral {X:Type*}[TopologicalSpace X][FirstCountableTopology X][LocallyCompactSpace X]
    {g:X→AnglePair→ℂ}(hc:Continuous g.uncurry):
    Continuous (fun x=>∫v,g x v ∂torusHaar):=by
  simpa using continuous_parametric_integral_of_continuous (μ:=torusHaar) hc (isCompact_univ (X:=AnglePair))

def angularDepth (same:Bool)(ε t τ:ℝ)(f:ℝ × AnglePair→ℂ)(u:AnglePair):ℂ:=
  ∫v,sourcePolarKernel same ε t τ u v*f (τ,v) ∂torusHaar

theorem angular_depth_cont (same:Bool){ε t:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)
    {f:ℝ × AnglePair→ℂ}(cf:Continuous f):
    Continuous (fun z:ℝ × AnglePair=>angularDepth same ε t z.1 f z.2):=by
  let K(q:(ℝ × AnglePair) × AnglePair):=sourcePolarKernel same ε t q.1.1 q.1.2 q.2
  let Φ(q:(ℝ × AnglePair) × AnglePair):ℝ × AnglePair:=(q.1.1,q.2)
  have k:Continuous K:=polar_kernel_cont same he ht
  have y:Continuous Φ:=by unfold Φ;fun_prop
  apply torus_parameter_integral
  exact k.mul (cf.comp y)

def depthOutput (same:Bool)(ε:ℝ)(f:ℝ × AnglePair→ℂ)(z:ℝ × AnglePair):ℂ:=
  ∫τ,angularDepth same ε z.1 τ f z.2 ∂radialArea

theorem depth_minkowski {p:ℝ}(hp:1<p){g:ℝ × AnglePair→ℂ}(cg:Continuous g):
    torusSize p (fun u=>∫τ,g (τ,u) ∂radialArea)≤∫τ,torusSize p (fun u=>g (τ,u)) ∂radialArea:=by
  let P:=ENNReal.ofReal p
  letI:Fact (1≤P):=⟨by dsimp [P];exact_mod_cast ENNReal.ofReal_le_ofReal hp.le⟩
  let Q:=ContinuousMap.toLp (E:=ℂ) P torusHaar ℂ
  let W:C(ℝ,TorusFunctions):=(⟨g,cg⟩:C(ℝ × AnglePair,ℂ)).curry
  have wi:Integrable W radialArea:=depth_cont_integrable W.continuous
  let J:=∫τ,W τ ∂radialArea
  have eval(u:AnglePair):J u=∫τ,g (τ,u) ∂radialArea:=ContinuousMap.integral_apply wi u
  have re:torusSize p (fun u=>∫τ,g (τ,u) ∂radialArea)=‖Q J‖:=by
    rw [into_torus_norm hp J];exact congrArg (torusSize p) (funext (fun u=>(eval u).symm))
  rw [re,show Q J=∫τ,Q (W τ) ∂radialArea from (Q.integral_comp_comm wi).symm]
  exact (norm_integral_le_integral_norm (μ:=radialArea) (fun τ=>Q (W τ))).trans_eq
    (integral_congr_ae (Eventually.of_forall (fun τ=>into_torus_norm hp (W τ))))

theorem angular_depth_gain (same:Bool){ε t τ p:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)(hτ:τ∈Icc 0 1)(hp:1<p)
    {f:ℝ × AnglePair→ℂ}(cf:Continuous f):
    torusSize p (angularDepth same ε t τ f)≤((1024*exponentLoss p/Real.pi^2)/(t+τ))*torusSize p (fun u=>f (τ,u)):=by
  let g(q:AnglePair):=f (τ,q)
  have c:Continuous g:=cf.comp (continuous_const.prodMk continuous_id)
  let r:=(radii same ε t τ).1
  let a:=(radii same ε t τ).2
  have hr:r∈Ico 0 1:=(radii_regular same he ht _).1
  have ha:a∈Ico 0 1:=(radii_regular same he ht _).2
  have raw:angularDepth same ε t τ f=fixedTorus r a g:=funext (fun u=>(torus_formula hr ha c u).symm)
  have b:eLpNorm (fixedTorus r a g) (ENNReal.ofReal p) torusHaar≤ENNReal.ofReal ((1024*exponentLoss p/Real.pi^2)/(t+τ))*eLpNorm g (ENNReal.ofReal p) torusHaar:=by
    cases same
    · simpa [r,a,radii,clamp_eq hτ] using regular_opposite_face he ht hτ hp c
    · simpa [r,a,radii,clamp_eq hτ] using regular_same_face he ht hτ hp c
  have finite:eLpNorm g (ENNReal.ofReal p) torusHaar≠∞:=(c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).ne
  have real:=ENNReal.toReal_mono (by finiteness) b
  have loss:=loss_pos hp;have td:0<t+τ:=by linarith [ht.1,hτ.1]
  rw [raw]
  simpa only [torusSize,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity :0≤(1024*exponentLoss p/Real.pi^2)/(t+τ))] using real

end CauchyLp
