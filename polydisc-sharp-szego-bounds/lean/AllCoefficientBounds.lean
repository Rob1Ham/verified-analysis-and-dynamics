import ProjectionCoefficients
import OnePhysicalFace
noncomputable section
open Set MeasureTheory Filter Topology Function
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments PolydiscKernel HardyDensity CauchyLp

def dimensionCost (n:ℕ)(p:ℝ):ℝ≥0∞:=
  if n=1 then ENNReal.ofReal (32*exponentLoss p) else
  if n=2 then ENNReal.ofReal (16384*(max p (p/(p-1)))^2) else globalCost (n-3) p

theorem dimension_cost_finite (n:ℕ)(p:ℝ):dimensionCost n p≠∞ := by
  unfold dimensionCost
  split_ifs <;> first | exact ENNReal.ofReal_ne_top | exact global_finite _ _

theorem actual_two_bound {p:ℝ}(hp:1<p)[Fact (1≤ENNReal.ofReal p)](f:Coeffs 2):
    eLpNorm (projectedCoefficient 2 f) (ENNReal.ofReal p) (surface 2) ≤
      ENNReal.ofReal (16384*(max p (p/(p-1)))^2)*eLpNorm (mixedPolyMap (ENNReal.ofReal p) f) (ENNReal.ofReal p) (surface 2) := by
  let P:=ENNReal.ofReal p
  let x:=mixedPolyMap P f
  let y:=mixedPolyMap 2 f
  have agree:(x:(Fin 2→ℂ)→ℂ)=ᵐ[surface 2] y:=(mixed_class_rep P f).trans (mixed_class_rep 2 f).symm
  have projected:(boundedSzego p hp x:(Fin 2→ℂ)→ℂ)=ᵐ[surface 2]projectedCoefficient 2 f:=agrees_with_orthogonal p hp x y agree
  have b:=ENNReal.ofReal_le_ofReal (bounded_szego_norm p hp x)
  rw [cost_as_max hp,ENNReal.ofReal_mul (by positivity),ofReal_norm,ofReal_norm,Lp.eNorm_def,Lp.eNorm_def,eLpNorm_congr_ae projected] at b
  exact b

theorem all_coefficient_bounds {n:ℕ}(hn:0<n){p:ℝ}(hp:1<p)[Fact (1≤ENNReal.ofReal p)](f:Coeffs n):
    eLpNorm (projectedCoefficient n f) (ENNReal.ofReal p) (surface n) ≤
      dimensionCost n p*eLpNorm (mixedPolyMap (ENNReal.ofReal p) f) (ENNReal.ofReal p) (surface n) := by
  by_cases h1:n=1
  · subst n
    rw [eLpNorm_congr_ae (projected_coefficient_rep f),eLpNorm_congr_ae (mixed_class_rep (ENNReal.ofReal p) f)]
    exact one_polynomial_bound hp _ _ _ _
  by_cases h2:n=2
  · subst n
    exact actual_two_bound hp f
  obtain ⟨d,rfl⟩:∃d,n=2+(d+1):=⟨n-3,by omega⟩
  simpa only [dimensionCost,ite_eq_right h1,ite_eq_right h2,show 2+(d+1)-3=d by omega] using coeff_bound hp f
end PolydiscSurface
