import SecondAngleMass
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
set_option maxHeartbeats 1000000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
abbrev AnglePair:=Angle × Angle

def coordinate (r:ℝ)(u:Angle):ℂ:=(r:ℂ)*fourier 1 u
theorem coordinate_norm {r:ℝ}(hn:0≤r)(u:Angle):‖coordinate r u‖=r:=by simp [coordinate,Circle.norm_coe,Real.norm_of_nonneg hn]
theorem coordinate_cont (r:ℝ):Continuous (coordinate r):=continuous_const.mul (fourier 1).continuous

def compactIntegrand (r a:ℝ)(q:AnglePair)(s:ℝ):ℂ:=
  BidiscKernel.compact (coordinate r q.1) (coordinate a q.2) (clamp s:ℂ)

theorem prepared_clamp : Continuous (fun z:AnglePair × ℝ=>(clamp z.2:ℂ)):=by
  have c:Continuous clamp:=by unfold clamp;fun_prop
  exact Complex.continuous_ofReal.comp (c.comp continuous_snd)

theorem angular_denominator_avoids {b:ℝ}(hb:b∈Ico 0 1)(v:Angle)(t:ℝ):1-coordinate b v*(clamp t:ℂ)≠0:=
  safe_parameter ((coordinate_norm hb.1 v).trans_lt hb.2) (clamp_range t)

theorem integrand_cont {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1):
    Continuous (compactIntegrand r a).uncurry:=by
  let g(z:AnglePair × ℝ):ℂ:=(clamp z.2:ℂ)
  let X(z:AnglePair × ℝ):ℂ:=coordinate r z.1.1
  let Y(z:AnglePair × ℝ):ℂ:=coordinate a z.1.2
  have cg:Continuous g:=prepared_clamp
  have cx:Continuous X:=(coordinate_cont r).comp (continuous_fst.comp continuous_fst)
  have cy:Continuous Y:=(coordinate_cont a).comp (continuous_snd.comp continuous_fst)
  have C:Continuous (fun z:AnglePair × ℝ=>(1-X z*g z)^2*(1-Y z*g z)^2):=
    ((continuous_const.sub (cx.mul cg)).pow 2).mul ((continuous_const.sub (cy.mul cg)).pow 2)
  have nz(z:AnglePair × ℝ):(1-X z*g z)^2*(1-Y z*g z)^2≠0:=mul_ne_zero
    (pow_ne_zero 2 (angular_denominator_avoids hr z.1.1 z.2)) (pow_ne_zero 2 (angular_denominator_avoids ha z.1.2 z.2))
  exact cg.div C nz

theorem compact_angle_value {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(q:AnglePair):
    BidiscKernel.kernel (coordinate r q.1) (coordinate a q.2)=
      (1/(2*(Real.pi:ℂ)^2))*(∫s in (0:ℝ)..1,compactIntegrand r a q s):=by
  rw [BidiscKernel.compact_form ((coordinate_norm hr.1 _).trans_lt hr.2) ((coordinate_norm ha.1 _).trans_lt ha.2)]
  apply congrArg (fun b:ℂ=>(1/(2*(Real.pi:ℂ)^2))*b)
  apply intervalIntegral.integral_congr
  intro s hs;rw [uIcc_of_le zero_le_one] at hs;unfold compactIntegrand;rw [clamp_eq hs]

theorem compact_angle_kernel {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1):
    Continuous (fun q:AnglePair=>BidiscKernel.kernel (coordinate r q.1) (coordinate a q.2)):=by
  have ci:Continuous (fun q:AnglePair=>∫s in (0:ℝ)..1,compactIntegrand r a q s):=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (integrand_cont hr ha) 0 1
  exact (continuous_const.mul ci).congr (fun q=>(compact_angle_value hr ha q).symm)

theorem circle_parameter_integral {X:Type*}[TopologicalSpace X][FirstCountableTopology X][LocallyCompactSpace X]
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][SecondCountableTopology E]
    {g:X→Angle→E}(c:Continuous g.uncurry):
    Continuous (fun x=>∫v,g x v ∂circleHaar):=by
  simpa using continuous_parametric_integral_of_continuous (μ:=circleHaar) c (isCompact_univ (X:=Angle))

def fixedSlice(r a:ℝ)(f:AnglePair→ℂ)(u v w:Angle):ℂ:=
  angularOperator r (coordinate a (u-v)) (fun t=>f (v,t)) w

theorem fixed_slice_cont {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1){f:AnglePair→ℂ}(cf:Continuous f):
    Continuous (fun q:AnglePair × Angle=>fixedSlice r a f q.1.1 q.1.2 q.2):=by
  unfold fixedSlice angularOperator
  apply circle_parameter_integral
  change Continuous (fun q:(AnglePair × Angle) × Angle=>
    BidiscKernel.kernel (coordinate r (q.1.2-q.2)) (coordinate a (q.1.1.1-q.1.1.2))* f (q.1.1.2,q.2))
  exact ((compact_angle_kernel hr ha).comp (show Continuous (fun q:(AnglePair × Angle) × Angle=>(q.1.2-q.2,q.1.1.1-q.1.1.2)) by fun_prop)).mul (cf.comp (show Continuous (fun q:(AnglePair × Angle) × Angle=>(q.1.1.2,q.2)) by fun_prop))

def fixedTorus (r a:ℝ)(f:AnglePair→ℂ)(q:AnglePair):ℂ:=
  ∫v,fixedSlice r a f q.1 v q.2 ∂circleHaar

theorem fixed_torus_cont {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1){f:AnglePair→ℂ}(cf:Continuous f):
    Continuous (fixedTorus r a f):=by
  unfold fixedTorus;apply circle_parameter_integral (g:=fun q:AnglePair=>fun v=>fixedSlice r a f q.1 v q.2)
  let G(x:AnglePair × Angle):=fixedSlice r a f x.1.1 x.1.2 x.2
  let Φ(q:AnglePair × Angle):AnglePair × Angle:=((q.1.1,q.2),q.1.2)
  have cc:Continuous G:=fixed_slice_cont hr ha cf
  have dd:Continuous Φ:=by unfold Φ;fun_prop
  change Continuous (G ∘ Φ)
  exact cc.comp dd

end CauchyLp
