import TorusIntegral
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
set_option maxHeartbeats 1000000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem source_kernel_swap {x y:ℂ}(hx:‖x‖<1)(hy:‖y‖<1):BidiscKernel.kernel x y=BidiscKernel.kernel y x:=by
  rw [BidiscKernel.compact_form hx hy,BidiscKernel.compact_form hy hx]
  apply congrArg (fun b:ℂ=>(1/(2*(Real.pi:ℂ)^2))*b);apply intervalIntegral.integral_congr;intro s hs;dsimp only [BidiscKernel.compact];rw [mul_comm ((1-x*(s:ℂ))^2)]

theorem torus_formula {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1){f:AnglePair→ℂ}(cf:Continuous f)(q:AnglePair):
    fixedTorus r a f q=∫v,BidiscKernel.kernel (coordinate r (q.2-v.2)) (coordinate a (q.1-v.1))*f v ∂circleHaar.prod circleHaar:=by
  let K(x:AnglePair):=BidiscKernel.kernel (coordinate r x.1) (coordinate a x.2)
  let Φ(v:AnglePair):AnglePair:=(q.2-v.2,q.1-v.1)
  have k:Continuous K:=compact_angle_kernel hr ha
  have x:Continuous Φ:=by unfold Φ;fun_prop
  have c:Continuous (fun v:AnglePair=>K (Φ v)*f v):=(k.comp x).mul cf
  exact (integral_prod _ (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

theorem swap_fixed_torus {r a:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1){f:AnglePair→ℂ}(cf:Continuous f):
    (fixedTorus a r (f ∘ Prod.swap))=(fixedTorus r a f) ∘ Prod.swap:=by
  funext q
  rw [Function.comp_apply,torus_formula hr ha cf,torus_formula ha hr (cf.comp continuous_swap)]
  rw [←integral_prod_swap (f:=fun v:AnglePair=>BidiscKernel.kernel (coordinate r ((Prod.swap q).2-v.2)) (coordinate a ((Prod.swap q).1-v.1))*f v)]
  apply integral_congr_ae;filter_upwards with v
  change BidiscKernel.kernel (coordinate a (q.2-v.2)) (coordinate r (q.1-v.1))*f v.swap=_
  rw [source_kernel_swap ((coordinate_norm ha.1 _).trans_lt ha.2) ((coordinate_norm hr.1 _).trans_lt hr.2)]
  rfl

theorem swapped_torus_norm {r a p:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(hp:1<p)
    {f:AnglePair→ℂ}(cf:Continuous f):
    eLpNorm (fixedTorus r a f) (ENNReal.ofReal p) (circleHaar.prod circleHaar)≤
      ENNReal.ofReal (512*exponentLoss p/(Real.pi^2*(1-r^2)))*
        eLpNorm f (ENNReal.ofReal p) (circleHaar.prod circleHaar):=by
  have h:=fixed_torus_norm ha hr hp (cf.comp continuous_swap)
  rw [swap_fixed_torus hr ha cf,eLpNorm_comp_measurePreserving (fixed_torus_cont hr ha cf).aestronglyMeasurable Measure.measurePreserving_swap,
      eLpNorm_comp_measurePreserving cf.aestronglyMeasurable Measure.measurePreserving_swap] at h
  exact h

end CauchyLp
