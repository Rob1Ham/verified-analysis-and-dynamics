import TorusPairing
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem actual_by_density {r a p C:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(hp:1<p)(cn:0≤C)
    (onContinuous:∀g:AnglePair→ℂ,Continuous g→eLpNorm (fixedTorus r a g) (ENNReal.ofReal p) torusHaar≤
      ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) torusHaar)
    {f:AnglePair→ℂ}(fi:MemLp f (ENNReal.ofReal p) torusHaar):
    eLpNorm (torusActual r a f) (ENNReal.ofReal p) torusHaar≤ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) torusHaar:=by
  let q:=p/(p-1)
  have conj:p.HolderConjugate q:=.conjExponent hp
  let P:=ENNReal.ofReal p
  let Q:=ENNReal.ofReal q
  letI:Fact (1≤P):=⟨by dsimp [P];exact_mod_cast ENNReal.ofReal_le_ofReal hp.le⟩
  letI:Fact (1≤Q):=⟨by dsimp [Q];exact_mod_cast ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp conj.symm).1.le⟩
  letI:ENNReal.HolderConjugate P Q:=ENNReal.holderConjugate_iff.mpr conj.inv_add_inv_ennreal
  let J:=ContinuousMap.toLp (E:=ℂ) P torusHaar ℂ
  let L:=kernelLift (P:=P) (Q:=Q) (kernelSections hr ha)
  have neF(g:TorusFunctions):eLpNorm g P torusHaar≠∞:=
    (g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)).ne
  have normJ(g:TorusFunctions):‖J g‖=(eLpNorm g P torusHaar).toReal:=by
    rw [Lp.norm_def,eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p:=P) (𝕜:=ℂ) torusHaar g)]
  have repr(g:TorusFunctions):(L (J g):AnglePair→ℂ)=fixedTorus r a g:=by
    funext u;rw [torus_formula hr ha g.continuous u]
    rw [show L (J g) u=∫v,J g v *kernelSections hr ha v u ∂torusHaar from kernel_lift_value _ _ _]
    apply integral_congr_ae;filter_upwards [ContinuousMap.coeFn_toLp (p:=P) (𝕜:=ℂ) torusHaar g] with v hv
    rw [show J g v=g v from hv];change g v*BidiscKernel.kernel _ _=BidiscKernel.kernel _ _*g v;ring
  have controls(g:TorusFunctions):‖J (L (J g))‖≤C*‖J g‖:=by
    rw [normJ,normJ,repr]
    have b:=ENNReal.toReal_mono (by finiteness [neF g]) (onContinuous g g.continuous)
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal cn] using b
  have h:‖J (L (fi.toLp f))‖≤C*‖fi.toLp f‖:=
    (ContinuousMap.toLp_denseRange ℂ torusHaar ℂ (p:=P) ENNReal.ofReal_ne_top).induction_on
      (p:=fun x:Lp ℂ P torusHaar=>‖J (L x)‖≤C*‖x‖) (fi.toLp f)
      (isClosed_le ((J.continuous.comp L.continuous).norm) (continuous_const.mul continuous_norm)) controls
  have out:(L (fi.toLp f):AnglePair→ℂ)=torusActual r a f:=actual_lift (Q:=Q) hr ha fi
  have fin:=neF (L (fi.toLp f))
  rw [out] at fin
  rw [normJ,out,Lp.norm_toLp] at h
  exact (ENNReal.toReal_le_toReal fin (by finiteness)).mp (by simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal cn] using h)

theorem torus_depth_bound {r a t τ p:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(pos:0<t+τ)(hp:1<p)
    (gain:(t≤1-a ∧ τ≤1-a) ∨ (t≤1-r ∧ τ≤1-r)) {f:AnglePair→ℂ}(fi:MemLp f (ENNReal.ofReal p) torusHaar):
    eLpNorm (torusActual r a f) (ENNReal.ofReal p) torusHaar≤
      ENNReal.ofReal ((1024*exponentLoss p/Real.pi^2)/(t+τ))*eLpNorm f (ENNReal.ofReal p) torusHaar:=by
  have loss:=loss_pos hp
  exact actual_by_density hr ha hp (by positivity) (fun _ cg=>torus_level_estimate hr ha pos hp gain cg) fi

end CauchyLp
