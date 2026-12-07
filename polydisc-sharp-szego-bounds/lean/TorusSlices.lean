import TorusWeight
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace CauchyLp
set_option maxHeartbeats 1000000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def sliceSize (p:ℝ)(f:AnglePair→ℂ)(v:Angle):ℝ:=size p (fun t=>f (v,t))

theorem norm_continuous_lp {p:ℝ}(hp:1<p)(g:C(Angle,ℂ)):
    let pi:Fact (1≤ENNReal.ofReal p):=⟨by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le⟩
    ‖ContinuousMap.toLp (E:=ℂ) (ENNReal.ofReal p) circleHaar ℂ g‖=size p g:=by
  intro pi
  rw [Lp.norm_def,eLpNorm_congr_ae (ContinuousMap.coeFn_toLp circleHaar g),size_eq (by linarith) (g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),ENNReal.toReal_ofReal (size_nonneg ..)]

theorem slice_size_cont {p:ℝ}(hp:1<p){f:AnglePair→ℂ}(cf:Continuous f):
    Continuous (sliceSize p f):=by
  let P:=ENNReal.ofReal p
  letI:Fact (1≤P):=⟨by dsimp [P];exact_mod_cast ENNReal.ofReal_le_ofReal hp.le⟩
  let Q:=ContinuousMap.toLp (E:=ℂ) P circleHaar ℂ
  let F:C(Angle,C(Angle,ℂ)):=(⟨f,cf⟩:C(AnglePair,ℂ)).curry
  exact ((Q.continuous.comp F.continuous).norm.congr (fun v=>norm_continuous_lp hp (F v)))

theorem one_torus_section {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1){f:AnglePair→ℂ}(cf:Continuous f)(u:Angle):
    Continuous (fun q:AnglePair=>fixedSlice r a f u q.1 q.2):=by
  let G(x:AnglePair × Angle):=fixedSlice r a f x.1.1 x.1.2 x.2
  let Φ(q:AnglePair):AnglePair × Angle:=((u,q.1),q.2)
  have cc:Continuous G:=fixed_slice_cont hr ha cf
  have dd:Continuous Φ:=by unfold Φ;fun_prop
  change Continuous (G ∘ Φ)
  exact cc.comp dd

theorem fixed_slice_size {r a p:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(hp:1<p)
    {f:AnglePair→ℂ}(cf:Continuous f)(u:Angle):
    sliceSize p (fixedTorus r a f) u ≤
      (512*exponentLoss p/(Real.pi^2*(1-a^2)))*weightMean a (sliceSize p f) u:=by
  let P:=ENNReal.ofReal p
  letI:Fact (1≤P):=⟨by dsimp [P];exact_mod_cast ENNReal.ofReal_le_ofReal hp.le⟩
  let Q:=ContinuousMap.toLp (E:=ℂ) P circleHaar ℂ
  let W:C(AnglePair,ℂ):=⟨fun q=>fixedSlice r a f u q.1 q.2,
    one_torus_section hr ha cf u⟩
  let H:=W.curry
  let J:=∫v,H v ∂circleHaar
  let C:=512*exponentLoss p/(Real.pi^2*(1-a^2))
  have Hi:Integrable H circleHaar:=compact_circle_integrable H.continuous
  have eqt(w:Angle):J w=fixedTorus r a f (u,w):=ContinuousMap.integral_apply Hi w
  have slice:sliceSize p (fixedTorus r a f) u=‖Q J‖:=by
    rw [norm_continuous_lp hp J];unfold sliceSize
    exact congrArg (size p) (funext (fun w=>(eqt w).symm))
  have one(v:Angle):‖Q (H v)‖≤C*angularWeight a u v*sliceSize p f v:=by
    let fv(w:Angle):=f (v,w)
    have c:Continuous fv:=cf.comp (continuous_const.prodMk continuous_id)
    have fi:MemLp fv (ENNReal.ofReal p) circleHaar:=c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ys:‖coordinate a (u-v)‖<1:=(coordinate_norm ha.1 _).trans_lt ha.2
    have estimate:=full_angular_norm hp hr ys fi
    have sm:MemLp (angularOperator r (coordinate a (u-v)) fv) (ENNReal.ofReal p) circleHaar:=(H v).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have pp:0<p:=by linarith
    rw [size_eq pp sm,size_eq pp fi] at estimate
    have cp:0≤512*exponentLoss p/(Real.pi^2*‖1-coordinate a (u-v)‖^2):=div_nonneg (mul_nonneg (by norm_num) (loss_pos hp).le) (by positivity)
    have b:=ENNReal.toReal_mono (by finiteness) estimate
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (size_nonneg ..),ENNReal.toReal_ofReal cp] at b
    rw [norm_continuous_lp hp (H v)]
    apply b.trans_eq
    change _=C*angularWeight a u v*size p fv
    congr 1
    unfold C angularWeight
    have nz:‖1-coordinate a (u-v)‖≠0:=by apply norm_ne_zero_iff.mpr;intro e;rw [←sub_eq_zero.mp e,norm_one] at ys;linarith
    field_simp [Real.pi_ne_zero,(radial_gap ha).ne',nz]
  rw [slice]
  change ‖Q (∫v,H v ∂circleHaar)‖≤_
  rw [←Q.integral_comp_comm Hi]
  apply (norm_integral_le_integral_norm ..).trans
  calc _ ≤ ∫v,C*angularWeight a u v*sliceSize p f v ∂circleHaar:=by
         apply integral_mono (compact_circle_integrable ((Q.continuous.comp H.continuous).norm))
         · apply compact_circle_integrable
           exact (continuous_const.mul ((angular_weight_cont ha).comp (continuous_const.prodMk continuous_id))).mul (slice_size_cont hp cf)
         · exact one
       _ = _:=by unfold weightMean; simp only [mul_assoc,integral_const_mul];rfl

end CauchyLp
