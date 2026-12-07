import AllCoefficientBounds
import Mathlib.Analysis.Normed.Operator.Extend
noncomputable section
open Set MeasureTheory Filter Function Topology
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments PolydiscKernel HardyDensity CauchyLp
variable {d:ℕ}

theorem coeff_mem {p:ℝ}(hp:1<p)[Fact (1≤ENNReal.ofReal p)](f:Coeffs (d+1)):
    MemLp (projectedCoefficient _ f) (ENNReal.ofReal p) (surface (d+1)) := by
  apply (all_coefficient_bounds (Nat.succ_pos d) hp f).trans_lt
  exact ENNReal.mul_lt_top (dimension_cost_finite (d+1) p).lt_top (Lp.eLpNorm_ne_top _).lt_top

section Fixed
variable (d:ℕ)(p:ℝ)(hp:1<p)[Fact (1≤ENNReal.ofReal p)]

def onCoefficient : Coeffs (d+1)→ₗ[ℂ] SpaceN (d+1) (ENNReal.ofReal p) where
  toFun f:=(coeff_mem hp f).toLp _
  map_add' f g:=by
    apply Lp.ext
    apply (coeff_mem hp (f+g)).coeFn_toLp.trans
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (((coeff_mem hp f).coeFn_toLp.add (coeff_mem hp g).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c f:=by
    apply Lp.ext
    apply (coeff_mem hp (c • f)).coeFn_toLp.trans
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (((coeff_mem hp f).coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)

theorem coeff_norm (f:Coeffs (d+1)):
    ‖onCoefficient d p hp f‖≤(dimensionCost (d+1) p).toReal*‖mixedPolyMap (ENNReal.ofReal p) f‖ := by
  have b:=ENNReal.toReal_mono (ENNReal.mul_ne_top (dimension_cost_finite (d+1) p) (Lp.eLpNorm_ne_top _)) (all_coefficient_bounds (Nat.succ_pos d) hp f)
  rw [ENNReal.toReal_mul] at b
  change ‖(coeff_mem hp f).toLp _‖≤_
  rw [Lp.norm_toLp,Lp.norm_def]
  exact b

def surfaceSzego :SpaceN (d+1) (ENNReal.ofReal p)→L[ℂ]SpaceN (d+1) (ENNReal.ofReal p):=
  (onCoefficient d p hp).extendOfNorm (mixedPolyMap (ENNReal.ofReal p))

theorem szego_on_polynomials (f:Coeffs (d+1)):
    surfaceSzego d p hp (mixedPolyMap (ENNReal.ofReal p) f)=onCoefficient d p hp f :=
  LinearMap.extendOfNorm_eq (f:=onCoefficient d p hp) (e:=mixedPolyMap (ENNReal.ofReal p)) (mixed_lp_dense _ ENNReal.ofReal_ne_top) ⟨_,coeff_norm d p hp⟩ f

theorem szego_norm (f:SpaceN (d+1) (ENNReal.ofReal p)):
    ‖surfaceSzego d p hp f‖≤(dimensionCost (d+1) p).toReal*‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (f:=onCoefficient d p hp) (e:=mixedPolyMap (ENNReal.ofReal p))
    (mixed_lp_dense _ ENNReal.ofReal_ne_top) _ (coeff_norm d p hp) f
end Fixed
end PolydiscSurface
