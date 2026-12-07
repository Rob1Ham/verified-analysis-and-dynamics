import PhysicalFaceMeasure
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem source_kernel_meas :Measurable (fun q:ℂ × ℂ=>BidiscKernel.kernel q.1 q.2):=by
  unfold BidiscKernel.kernel;simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f:=fun z:(ℂ × ℂ) × ℝ=>BidiscKernel.fourTerms z.1.1 z.1.2 z.2)
  apply Measurable.stronglyMeasurable;unfold BidiscKernel.fourTerms;fun_prop

section ContinuousParameters
variable {X:Type*}[TopologicalSpace X][FirstCountableTopology X][LocallyCompactSpace X]
variable {x y:X→ℂ}(xc:Continuous x)(yc:Continuous y)(xi:∀u,‖x u‖<1)(yi:∀u,‖y u‖<1)

include xc yc xi yi

theorem prepared_integrand :Continuous (fun z:X × ℝ=>BidiscKernel.compact (x z.1) (y z.1) (clamp z.2:ℂ)):=by
  let f(z:X × ℝ):ℂ:=clamp z.2
  have hc:Continuous clamp:=by unfold clamp;fun_prop
  have fc:Continuous f:=Complex.continuous_ofReal.comp (hc.comp continuous_snd)
  let a(z:X × ℝ):=x z.1
  let b(z:X × ℝ):=y z.1
  have ac:Continuous a:=xc.comp continuous_fst
  have bc:Continuous b:=yc.comp continuous_fst
  have c:Continuous (fun z:X × ℝ=>(1-a z*f z)^2*(1-b z*f z)^2):=
    ((continuous_const.sub (ac.mul fc)).pow 2).mul ((continuous_const.sub (bc.mul fc)).pow 2)
  have nz(z:X × ℝ):(1-a z*f z)^2*(1-b z*f z)^2≠0:=mul_ne_zero
    (pow_ne_zero 2 (safe_parameter (xi z.1) (clamp_range z.2))) (pow_ne_zero 2 (safe_parameter (yi z.1) (clamp_range z.2)))
  exact fc.div c nz

theorem source_kernel_continuous :Continuous (fun u=>BidiscKernel.kernel (x u) (y u)):=by
  let F(u:X)(s:ℝ):=BidiscKernel.compact (x u) (y u) (clamp s:ℂ)
  have fc:Continuous F.uncurry:=prepared_integrand xc yc xi yi
  have ci:Continuous (fun u:X=>∫s in (0:ℝ)..1,F u s):=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) fc 0 1
  apply ((continuous_const (y:=(1/(2*(Real.pi:ℂ)^2)))).mul ci).congr
  intro u;rw [BidiscKernel.compact_form (xi u) (yi u)]
  change (1/(2*(Real.pi:ℂ)^2))*(∫s in (0:ℝ)..1,F u s)=_
  apply congrArg (fun b:ℂ=>(1/(2*(Real.pi:ℂ)^2))*b)
  apply intervalIntegral.integral_congr;intro s hs;rw [uIcc_of_le zero_le_one] at hs;unfold F;rw [clamp_eq hs]
end ContinuousParameters

def radii (same:Bool)(ε t τ:ℝ):ℝ × ℝ:=
  if same then (1-ε,(1-t)*(1-clamp τ)) else ((1-ε)*(1-clamp τ),1-t)

theorem radii_regular (same:Bool){ε t:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)(τ:ℝ):
    (radii same ε t τ).1∈Ico 0 1 ∧ (radii same ε t τ).2∈Ico 0 1:=by
  have radialPiece{d:ℝ}(hd:d∈Ioc 0 1):1-d∈Ico (0:ℝ) 1:=⟨sub_nonneg.mpr hd.2,by linarith [hd.1]⟩
  have combined {d:ℝ}(hd:d∈Ioc 0 1):(1-d)*(1-clamp τ)∈Ico (0:ℝ) 1:=
    ⟨mul_nonneg (radialPiece hd).1 (sub_nonneg.mpr (clamp_range τ).2),(mul_le_of_le_one_right (radialPiece hd).1 (by linarith [(clamp_range τ).1])).trans_lt (radialPiece hd).2⟩
  cases same
  · exact ⟨combined he,radialPiece ht⟩
  · exact ⟨radialPiece he,combined ht⟩

theorem radii_cont (same:Bool)(ε t:ℝ):Continuous (radii same ε t):=by
  have hc:Continuous clamp:=by unfold clamp;fun_prop
  cases same <;> unfold radii <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

def sourcePolarKernel (same:Bool)(ε t τ:ℝ)(u v:AnglePair):ℂ:=
  BidiscKernel.kernel (coordinate (radii same ε t τ).1 (u.2-v.2)) (coordinate (radii same ε t τ).2 (u.1-v.1))

theorem polar_kernel_cont (same:Bool){ε t:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1):
    Continuous (fun z:(ℝ × AnglePair) × AnglePair=>sourcePolarKernel same ε t z.1.1 z.1.2 z.2):=by
  let x(z:(ℝ × AnglePair) × AnglePair):=coordinate (radii same ε t z.1.1).1 (z.1.2.2-z.2.2)
  let y(z:(ℝ × AnglePair) × AnglePair):=coordinate (radii same ε t z.1.1).2 (z.1.2.1-z.2.1)
  have r:=radii_cont same ε t
  have xx:Continuous x:=by unfold x coordinate;fun_prop (disch:=assumption)
  have yy:Continuous y:=by unfold y coordinate;fun_prop (disch:=assumption)
  apply source_kernel_continuous (x:=x) (y:=y) xx yy
  · intro z;rw [show ‖x z‖=(radii same ε t z.1.1).1 from coordinate_norm (radii_regular same he ht _).1.1 _];exact (radii_regular same he ht _).1.2
  · intro z;rw [show ‖y z‖=(radii same ε t z.1.1).2 from coordinate_norm (radii_regular same he ht _).2.1 _];exact (radii_regular same he ht _).2.2

end CauchyLp
