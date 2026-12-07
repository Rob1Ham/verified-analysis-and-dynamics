import DepthNorm
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000
abbrev polarMeasure:=radialArea.prod torusHaar

theorem depth_compact_mem {E:Type*}[NormedAddCommGroup E]{g:ℝ × AnglePair→E}(cg:Continuous g)(P:ℝ≥0∞):
    MemLp g P polarMeasure:=by
  let S: Set (ℝ × AnglePair):=Icc (0:ℝ) 1 ×ˢ univ
  have sc:IsCompact S:=isCompact_Icc.prod isCompact_univ
  obtain ⟨B,b⟩:=sc.exists_bound_of_continuousOn cg.continuousOn
  apply MemLp.of_bound cg.aestronglyMeasurable B
  have on:∀ᵐ z∂polarMeasure,z.1∈Ioc (0:ℝ) 1:=Measure.quasiMeasurePreserving_fst.ae depth_support
  filter_upwards [on] with z hz;exact b z ⟨⟨hz.1.le,hz.2⟩,mem_univ _⟩

theorem depth_output_slice (same:Bool){ε t:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)
    {F:ℝ × AnglePair→ℂ}(cf:Continuous F):
    Continuous (fun u=>depthOutput same ε F (t,u)):=by
  let g(z:ℝ × AnglePair):=angularDepth same ε t z.1 F z.2
  have cg:Continuous g:=angular_depth_cont same he ht cf
  let W:C(ℝ,TorusFunctions):=(⟨g,cg⟩:C(ℝ × AnglePair,ℂ)).curry
  have wi:=depth_cont_integrable W.continuous
  let J:=∫τ,W τ ∂radialArea
  exact J.continuous.congr (fun u=>ContinuousMap.integral_apply wi u)

theorem regularized_depth_estimate (same:Bool){p ε:ℝ}(hp:1<p)(he:ε∈Ioc 0 1)
    {F:ℝ × AnglePair→ℂ}(cf:Continuous F):
    eLpNorm (depthOutput same ε F) (ENNReal.ofReal p) polarMeasure≤
      ENNReal.ofReal ((1024*exponentLoss p/Real.pi^2)*(p+p/(p-1)))*eLpNorm F (ENNReal.ofReal p) polarMeasure:=by
  let G:=depthOutput same ε F
  let P:=ENNReal.ofReal p
  let C:=1024*exponentLoss p/Real.pi^2
  have loss:=loss_pos hp
  have cn:0≤C:=by dsimp [C];positivity
  have mi:Measurable G:=raw_polar_meas same ε cf.measurable
  have gm:Measurable (depthProfile p G):=depth_profile_meas hp mi
  have fmem:∀ᵐ t∂radialArea,MemLp (fun u=>F (t,u)) P torusHaar:=Eventually.of_forall (fun t=>by
    have c:Continuous (fun u=>F (t,u)):=cf.comp (continuous_const.prodMk continuous_id)
    exact c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have gmem:∀ᵐ t∂radialArea,MemLp (fun u=>G (t,u)) P torusHaar:=depth_support.mono
    (fun t ht=>(depth_output_slice same he ht cf).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have eqin:=product_profile_norm hp cf.measurable fmem
  have fi:MemLp (depthProfile p F) P radialArea:=by
    change eLpNorm (depthProfile p F) P radialArea<∞
    rw [←eqin];exact depth_compact_mem cf P
  have b:∀ᵐ t∂radialArea,‖depthProfile p G t‖≤C*‖hilbertRadial (depthProfile p F) t‖:=
    depth_support.mono (fun t ht=>depth_profile_bound same hp he ht cf fi)
  have l:=eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p:=P) gm.aestronglyMeasurable b
  rw [product_profile_norm hp mi gmem,eqin]
  apply l.trans
  calc _ ≤ ENNReal.ofReal C*(ENNReal.ofReal (p+p/(p-1))*eLpNorm (depthProfile p F) P radialArea):=
         mul_le_mul_of_nonneg_left (weighted_hilbert hp fi) (by positivity)
       _ = _:=by rw [←mul_assoc,←ENNReal.ofReal_mul cn]

end CauchyLp
