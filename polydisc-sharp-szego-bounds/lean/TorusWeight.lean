import TorusContinuity
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate
namespace CauchyLp
set_option maxHeartbeats 1000000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def angularWeight (a:ℝ)(u v:Angle):ℝ:=(1-a^2)/‖1-coordinate a (u-v)‖^2
theorem radial_gap {a:ℝ}(ha:a∈Ico 0 1):0<1-a^2:=by
  nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0<1+a by linarith [ha.1])]
theorem angular_weight_pos {a:ℝ}(ha:a∈Ico 0 1)(u v:Angle):0<angularWeight a u v:=by
  have z:=coordinate_norm ha.1 (u-v)
  have nz:1-coordinate a (u-v)≠0:=by intro e;rw [←sub_eq_zero.mp e,norm_one] at z;linarith [ha.2]
  exact div_pos (radial_gap ha) (sq_pos_of_pos (norm_pos_iff.mpr nz))
theorem angular_weight_cont {a:ℝ}(ha:a∈Ico 0 1):
    Continuous (fun q:AnglePair=>angularWeight a q.1 q.2):=by
  unfold angularWeight
  apply continuous_const.div ((continuous_const.sub ((coordinate_cont a).comp (continuous_fst.sub continuous_snd))).norm.pow 2)
  intro q;apply pow_ne_zero;apply norm_ne_zero_iff.mpr
  intro e;change 1-coordinate a (q.1-q.2)=0 at e;have z:=coordinate_norm ha.1 (q.1-q.2);rw [←sub_eq_zero.mp e,norm_one] at z;linarith [ha.2]

theorem angular_weight_mass {a:ℝ}(ha:a∈Ico 0 1)(u:Angle):(∫v,angularWeight a u v ∂circleHaar)=1:=by
  have e(v:Angle):angularWeight a u v=(1-a^2)*(1/‖1-(a:ℂ)*fourier 1 (u-v)‖^2):=by unfold angularWeight coordinate;ring
  simp_rw [e];rw [integral_const_mul,second_angle_mass ha,←div_eq_mul_one_div,div_self (radial_gap ha).ne']

theorem angular_weight_symm (a:ℝ)(u v:Angle):angularWeight a u v=angularWeight a v u:=by
  have star:coordinate a (v-u)=conj (coordinate a (u-v)):=by
    unfold coordinate
    rw [mode_character,mode_character,fourier_neg,fourier_neg]
    simp only [map_mul,Complex.conj_ofReal,RingHomCompTriple.comp_apply,RingHom.id_apply,RCLike.conj_conj];ring
  unfold angularWeight;rw [star,←map_one (starRingEnd ℂ),←map_sub,RCLike.norm_conj]
  simp

theorem compact_circle_integrable {F:Type*}[NormedAddCommGroup F]{g:Angle→F}(cg:Continuous g):
    Integrable g circleHaar:=cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def weightMean (a:ℝ)(h:Angle→ℝ)(u:Angle):ℝ:=∫v,angularWeight a u v*h v ∂circleHaar

theorem mean_cont {a:ℝ}(ha:a∈Ico 0 1){h:Angle→ℝ}(hc:Continuous h):
    Continuous (weightMean a h):=circle_parameter_integral ((angular_weight_cont ha).mul (hc.comp continuous_snd))

theorem fixed_weight_cont {a:ℝ}(ha:a∈Ico 0 1)(u:Angle):Continuous (angularWeight a u):=by
  let H:AnglePair→ℝ:=fun q=>angularWeight a q.1 q.2
  have cm:Continuous H:=angular_weight_cont ha
  have cs:Continuous (fun v:Angle=>(u,v)):=continuous_const.prodMk continuous_id
  change Continuous (H ∘ (fun v:Angle=>(u,v)))
  exact cm.comp cs

theorem positive_jensen {a p:ℝ}(ha:a∈Ico 0 1)(hp:1<p){h:Angle→ℝ}(hc:Continuous h)(hn:∀v,0≤h v)(u:Angle):
    (weightMean a h u)^p≤∫v,angularWeight a u v*(h v)^p ∂circleHaar:=by
  have cw:=fixed_weight_cont ha u
  have pn:0≤p:=by linarith
  have cp:Continuous (fun v=>(h v)^p):=hc.rpow_const (fun _=>Or.inr pn)
  obtain ⟨B,b⟩:=isCompact_univ.exists_bound_of_continuousOn cw.continuousOn
  have bound(v:Angle):angularWeight a u v≤B:=(le_abs_self _).trans (b v (mem_univ _))
  exact weighted_jensen (μ:=circleHaar) (p:=p) (B:=B) (k:=angularWeight a u) (f:=h) hp cw.measurable
    (fun v=>(angular_weight_pos ha u v).le) bound (angular_weight_mass ha u) (Eventually.of_forall hn)
    (compact_circle_integrable hc) (compact_circle_integrable cp)

theorem mean_moment {a p:ℝ}(ha:a∈Ico 0 1)(hp:1<p){h:Angle→ℝ}(hc:Continuous h)(hn:∀v,0≤h v):
    (∫u,(weightMean a h u)^p ∂circleHaar)≤∫v,(h v)^p ∂circleHaar:=by
  have pn:0≤p:=by linarith
  let K(z:AnglePair):=angularWeight a z.1 z.2*(h z.2)^p
  have cp:Continuous (fun v=>(h v)^p):=hc.rpow_const (fun _=>Or.inr pn)
  have joint:Continuous K:=(angular_weight_cont ha).mul (cp.comp continuous_snd)
  have ji:Integrable K (circleHaar.prod circleHaar):=joint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have left:Integrable (fun u=>(weightMean a h u)^p) circleHaar:=compact_circle_integrable ((mean_cont ha hc).rpow_const (fun _=>Or.inr pn))
  have first:(∫u,(weightMean a h u)^p ∂circleHaar)≤∫u,∫v,K (u,v) ∂circleHaar ∂circleHaar:=
    integral_mono left ji.integral_prod_left (positive_jensen ha hp hc hn)
  apply first.trans_eq
  rw [integral_integral_swap ji]
  apply integral_congr_ae;filter_upwards with v
  change (∫u,angularWeight a u v*(h v)^p ∂circleHaar)=_
  rw [integral_mul_const]
  have s:(fun u=>angularWeight a u v)=angularWeight a v:=funext (fun u=>angular_weight_symm a u v)
  rw [s,angular_weight_mass ha,one_mul]

end CauchyLp
