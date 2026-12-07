import TorusSlices
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace CauchyLp
set_option maxHeartbeats 1000000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem product_moment {p:ℝ}(hp:1<p){f:AnglePair→ℂ}(cf:Continuous f):
    (∫u,(sliceSize p f u)^p ∂circleHaar)=∫q,‖f q‖^p ∂(circleHaar.prod circleHaar):=by
  have pp:0<p:=by linarith
  have ic:Continuous (fun q=>‖f q‖^p):=cf.norm.rpow_const (fun _=>Or.inr pp.le)
  rw [integral_prod _ (ic.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae;filter_upwards with u
  exact Real.rpow_inv_rpow (integral_nonneg (fun v=>Real.rpow_nonneg (norm_nonneg (f (u,v))) p)) pp.ne'

theorem fixed_torus_moment {r a p:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(hp:1<p)
    {f:AnglePair→ℂ}(cf:Continuous f):
    let C:=512*exponentLoss p/(Real.pi^2*(1-a^2))
    (∫q,‖fixedTorus r a f q‖^p ∂(circleHaar.prod circleHaar))≤
      C^p*(∫q,‖f q‖^p ∂(circleHaar.prod circleHaar)):=by
  intro C
  have pp:0<p:=by linarith
  have cn:0≤C:=div_nonneg (mul_nonneg (by norm_num) (loss_pos hp).le) (mul_nonneg (sq_nonneg _) (radial_gap ha).le)
  have hc:=slice_size_cont hp cf
  have M:=mean_moment ha hp hc (fun _=>size_nonneg ..)
  have nn(u:Angle):0≤weightMean a (sliceSize p f) u:=integral_nonneg (fun v=>mul_nonneg (angular_weight_pos ha _ _).le (size_nonneg ..))
  rw [←product_moment hp (fixed_torus_cont hr ha cf),←product_moment hp cf]
  calc _ ≤ ∫u,C^p*(weightMean a (sliceSize p f) u)^p ∂circleHaar:=by
         apply integral_mono (compact_circle_integrable ((slice_size_cont hp (fixed_torus_cont hr ha cf)).rpow_const (fun _=>Or.inr pp.le)))
         · exact compact_circle_integrable (continuous_const.mul ((mean_cont ha hc).rpow_const (fun _=>Or.inr pp.le)))
         · intro u;change (sliceSize p (fixedTorus r a f) u)^p≤C^p*(weightMean a (sliceSize p f) u)^p;rw [←Real.mul_rpow cn (nn u)]
           exact Real.rpow_le_rpow (size_nonneg ..) (fixed_slice_size hr ha hp cf u) pp.le
       _ ≤ _:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left M (Real.rpow_nonneg cn p)

theorem fixed_torus_norm {r a p:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(hp:1<p)
    {f:AnglePair→ℂ}(cf:Continuous f):
    eLpNorm (fixedTorus r a f) (ENNReal.ofReal p) (circleHaar.prod circleHaar)≤
      ENNReal.ofReal (512*exponentLoss p/(Real.pi^2*(1-a^2)))*
        eLpNorm f (ENNReal.ofReal p) (circleHaar.prod circleHaar):=by
  let C:=512*exponentLoss p/(Real.pi^2*(1-a^2))
  have pp:0<p:=by linarith
  have cn:0≤C:=div_nonneg (mul_nonneg (by norm_num) (loss_pos hp).le) (mul_nonneg (sq_nonneg _) (radial_gap ha).le)
  have mf:MemLp f (ENNReal.ofReal p) (circleHaar.prod circleHaar):=cf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mg:MemLp (fixedTorus r a f) (ENNReal.ofReal p) (circleHaar.prod circleHaar):=(fixed_torus_cont hr ha cf).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr pp) ENNReal.ofReal_ne_top mg,
      MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr pp) ENNReal.ofReal_ne_top mf,ENNReal.toReal_ofReal pp.le,←ENNReal.ofReal_mul cn]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.rpow_le_rpow (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) (fixed_torus_moment hr ha hp cf) (inv_nonneg.mpr pp.le)).trans_eq
  rw [Real.mul_rpow (Real.rpow_nonneg cn p) (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)),←Real.rpow_mul cn,mul_inv_cancel₀ pp.ne',Real.rpow_one]

end CauchyLp
