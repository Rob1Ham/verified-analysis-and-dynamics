import ProjectionFatou
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
noncomputable section
open Set Complex MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CauchyLp
open PositiveBidisc HardyFaces PolydiscMoments
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

abbrev BidiscPoint:=Fin 2→ℂ
abbrev BoundaryData:=BidiscPoint →ᵇ ℂ
abbrev SurfaceLp(P:ℝ≥0∞):=Lp ℂ P (surface 2)

def classOf(P:ℝ≥0∞)[Fact (1≤P)]:BoundaryData→L[ℂ]SurfaceLp P:=BoundedContinuousFunction.toLp P (surface 2) ℂ

theorem class_rep (P:ℝ≥0∞)[Fact (1≤P)](f:BoundaryData):(classOf P f:BidiscPoint→ℂ)=ᵐ[surface 2] f:=
  BoundedContinuousFunction.coeFn_toLp P (surface 2) ℂ f

theorem datum_mem (P:ℝ≥0∞)(f:BoundaryData):MemLp f P (surface 2):=(BoundedContinuousFunction.memLp_top (μ:=surface 2) f).mono_exponent le_top

def projectedDatum(f:BoundaryData):HardyDensity.L2 2:=(SzegoSection.hardy 2).starProjection (classOf 2 f)

def projectionCost(p:ℝ):ℝ:=16384*exponentLoss p*(p+p/(p-1))

theorem projection_cost_nonneg {p:ℝ}(hp:1<p):0≤projectionCost p:=by
  have := loss_pos hp
  have :0<p-1:=sub_pos.mpr hp
  have :0<p:=by linarith
  unfold projectionCost;positivity

theorem datum_bound {p:ℝ}(hp:1<p)(f:BoundaryData):
    eLpNorm (projectedDatum f) (ENNReal.ofReal p) (surface 2)≤
      ENNReal.ofReal (projectionCost p)*eLpNorm f (ENNReal.ofReal p) (surface 2):=by
  let H:=Homeomorph.piFinTwo (fun _:Fin 2=>ℂ)
  let F(w:ℂ × ℂ):=f (H.symm w)
  have cf:Continuous F:=f.continuous.comp H.symm.continuous
  have rep:(F ∘coords)=ᵐ[surface 2] classOf 2 f:=by
    have hr:∀z:BidiscPoint,F (coords z)=f z:=fun z=>congrArg f (H.symm_apply_apply z)
    filter_upwards [class_rep 2 f] with z hz;exact (hr z).trans hz.symm
  have b:=continuous_datum_projection_bound hp (classOf 2 f) cf rep
  rwa [eLpNorm_congr_ae (class_rep 2 f)] at b

theorem projected_datum_mem {p:ℝ}(hp:1<p)(f:BoundaryData):MemLp (projectedDatum f) (ENNReal.ofReal p) (surface 2):=by
  refine (datum_bound hp f).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (datum_mem _ f).eLpNorm_lt_top

section FixedP
variable (p:ℝ) [Fact (1≤ENNReal.ofReal p)] (hp:1<p)

def onContinuous:BoundaryData→ₗ[ℂ]SurfaceLp (ENNReal.ofReal p) where
  toFun f:=(projected_datum_mem hp f).toLp _
  map_add' f g:=by
    apply Lp.ext
    have at2:projectedDatum (f+g)=projectedDatum f+projectedDatum g:=by simp [projectedDatum]
    refine (projected_datum_mem hp (f+g)).coeFn_toLp.trans ?_
    rw [at2]
    exact (Lp.coeFn_add _ _).trans (((projected_datum_mem hp f).coeFn_toLp.add (projected_datum_mem hp g).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c f:=by
    apply Lp.ext
    have at2:projectedDatum (c • f)=c • projectedDatum f:=by simp [projectedDatum]
    refine (projected_datum_mem hp (c • f)).coeFn_toLp.trans ?_
    rw [at2]
    exact (Lp.coeFn_smul _ _).trans (((projected_datum_mem hp f).coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)

theorem on_continuous_bound (f:BoundaryData):
    ‖onContinuous p hp f‖≤projectionCost p*‖classOf (ENNReal.ofReal p) f‖:=by
  rw [show ‖onContinuous p hp f‖=(eLpNorm (projectedDatum f) (ENNReal.ofReal p) (surface 2)).toReal from Lp.norm_toLp _ (projected_datum_mem hp f),
    Lp.norm_def,eLpNorm_congr_ae (class_rep (ENNReal.ofReal p) f)]
  have b:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (datum_mem _ f).ne) (datum_bound hp f)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (projection_cost_nonneg hp)] at b

theorem continuous_dense :DenseRange (classOf (ENNReal.ofReal p)):=
  BoundedContinuousFunction.toLp_denseRange ℂ (surface 2) ℂ ENNReal.ofReal_ne_top

def boundedSzego :SurfaceLp (ENNReal.ofReal p)→L[ℂ]SurfaceLp (ENNReal.ofReal p):=
  (onContinuous p hp).extendOfNorm (classOf (ENNReal.ofReal p)).toLinearMap

theorem bounded_szego_apply (f:BoundaryData):boundedSzego p hp (classOf (ENNReal.ofReal p) f)=onContinuous p hp f:=
  LinearMap.extendOfNorm_eq (f:=onContinuous p hp) (e:=(classOf (ENNReal.ofReal p)).toLinearMap) (continuous_dense p) ⟨_,on_continuous_bound p hp⟩ f

theorem bounded_szego_norm (f:SurfaceLp (ENNReal.ofReal p)):‖boundedSzego p hp f‖≤projectionCost p*‖f‖:=
  LinearMap.norm_extendOfNorm_apply_le (f:=onContinuous p hp) (e:=(classOf (ENNReal.ofReal p)).toLinearMap) (continuous_dense p) (projectionCost p) (on_continuous_bound p hp) f

end FixedP
end CauchyLp
