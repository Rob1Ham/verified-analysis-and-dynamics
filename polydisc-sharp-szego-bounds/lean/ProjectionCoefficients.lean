import SurfaceSumEstimate
import SurfaceMixedDensity
import Mathlib.Analysis.Normed.Operator.Extend
set_option maxHeartbeats 850000
noncomputable section
open Set MeasureTheory Filter Function Topology
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments PolydiscKernel HardyDensity CauchyLp
variable {n d:ℕ}

def coefficientRaw (f:Coeffs n):=rawMixed f.support (fun v=>f v) Prod.fst Prod.snd

theorem poly_value (f:Coeffs n)(z:K n):
    Finsupp.linearCombination ℂ (mixedC (n:=n)) f z = coefficientRaw f z.val := by
  rw [Finsupp.linearCombination_apply]
  simp only [Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rfl

theorem mixed_class_rep (P:ℝ≥0∞)[Fact (1≤P)](f:Coeffs n):
    ((mixedPolyMap P f):(Fin n→ℂ)→ℂ)=ᵐ[surface n] coefficientRaw f := by
  let g:C(K n,ℂ):=Finsupp.linearCombination ℂ mixedC f
  have h:(compactRep g)=ᵐ[surface n] coefficientRaw f:=by
    filter_upwards [surface_in_compact n] with z hz
    change g (retractK z)=coefficientRaw f z
    exact (congrArg g (retract_point (⟨z,hz⟩:K n))).trans (poly_value f ⟨z,hz⟩)
  exact (compact_mem P g).coeFn_toLp.trans h

def projectedCoefficient (n:ℕ):Coeffs n→ₗ[ℂ]L2 n :=
  (SzegoSection.hardy n).starProjection.toLinearMap.comp (mixedPolyMap 2)

theorem projected_coefficient_rep (f:Coeffs n):
    (projectedCoefficient n f:(Fin n→ℂ)→ℂ)=ᵐ[surface n]
      sumProjected f.support (fun v=>f v) Prod.fst Prod.snd := by
  have input:mixedPolyMap 2 f=sumInput f.support (fun v=>f v) Prod.fst Prod.snd:=
    Lp.ext ((mixed_class_rep 2 f).trans (combined_input_rep _ _ _ _).symm)
  change ((SzegoSection.hardy n).starProjection (mixedPolyMap 2 f):_)=ᵐ[_]_
  rw [input]
  exact combined_projection_rep _ _ _ _

theorem global_finite (d:ℕ)(p:ℝ):globalCost d p≠∞ := by
  unfold globalCost pairCost
  have a:(((2+(d+1):ℕ):ℝ≥0∞)^(1/p))≠∞:=ENNReal.rpow_ne_top_of_ne_zero (by positivity) (by finiteness)
  finiteness

theorem coeff_bound {p:ℝ}(hp:1<p)[Fact (1≤ENNReal.ofReal p)](f:Coeffs (2+(d+1))):
    eLpNorm (projectedCoefficient _ f) (ENNReal.ofReal p) (surface (2+(d+1))) ≤
      globalCost d p*eLpNorm (mixedPolyMap (ENNReal.ofReal p) f) (ENNReal.ofReal p) (surface (2+(d+1))) := by
  rw [eLpNorm_congr_ae (projected_coefficient_rep f),eLpNorm_congr_ae (mixed_class_rep (ENNReal.ofReal p) f)]
  exact surface_polynomial_bound hp _ _ _ _

end PolydiscSurface
