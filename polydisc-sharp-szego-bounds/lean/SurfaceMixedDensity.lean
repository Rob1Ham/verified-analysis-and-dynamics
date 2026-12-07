import CompactMixedDensity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
noncomputable section
open Set MeasureTheory Filter Function Metric Topology Submodule Algebra
open scoped ENNReal BoundedContinuousFunction
namespace PolydiscSurface
open PolydiscMoments
variable {n:ℕ}
abbrev SpaceN (n:ℕ)(P:ℝ≥0∞):=Lp ℂ P (surface n)
abbrev Coeffs (n:ℕ):=Pair n→₀ℂ

def retractK (z:Fin n→ℂ):K n := by
  classical
  exact ⟨if z∈(K n:Set (Fin n→ℂ)) then z else 0,by
    split_ifs with hz
    · exact hz
    · exact mem_closedBall_self zero_le_one⟩

theorem measurable_retractK : Measurable (retractK (n:=n)) := by
  classical
  apply Measurable.subtype_mk
  exact Measurable.ite isClosed_closedBall.measurableSet measurable_id measurable_const

theorem retract_point (z:K n):retractK z.val=z := by
  apply Subtype.ext
  simp [retractK,z.property]

def compactRep (g:C(K n,ℂ)) (z:Fin n→ℂ):=g (retractK z)

theorem compact_mem (P:ℝ≥0∞)(g:C(K n,ℂ)):MemLp (compactRep g) P (surface n) :=
  MemLp.of_bound (g.continuous.measurable.comp measurable_retractK).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun z=>g.norm_coe_le_norm _)

def compactToLp (P:ℝ≥0∞)[Fact (1≤P)]:C(K n,ℂ)→ₗ[ℂ] SpaceN n P where
  toFun g:=(compact_mem P g).toLp _
  map_add' f g:=by
    apply Lp.ext
    apply (compact_mem P (f+g)).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    exact ((compact_mem P f).coeFn_toLp.add (compact_mem P g).coeFn_toLp).symm
  map_smul' c f:=by
    apply Lp.ext
    apply (compact_mem P (c • f)).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul _ _).symm
    exact ((compact_mem P f).coeFn_toLp.const_smul c).symm

theorem compact_norm_bound (P:ℝ≥0∞)[Fact (1≤P)](g:C(K n,ℂ)):
    ‖compactToLp P g‖≤((surface n) univ^(1/P.toReal)).toReal*‖g‖ := by
  have nle:= eLpNorm_le_of_ae_bound (μ:=surface n) (p:=P) (C:=‖g‖) (compact_mem P g).aestronglyMeasurable
    (Eventually.of_forall (fun z=>g.norm_coe_le_norm (retractK z)))
  change ‖(compact_mem P g).toLp _‖≤_
  rw [Lp.norm_toLp]
  have fin:((surface n) univ)^(1/P.toReal)≠∞:=(ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top _ _)).ne
  rw [←one_div] at nle
  have b:=ENNReal.toReal_mono (ENNReal.mul_ne_top fin ENNReal.ofReal_ne_top) nle
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)] at b

def compactMap (P:ℝ≥0∞)[Fact (1≤P)]:C(K n,ℂ)→L[ℂ]SpaceN n P :=
  (compactToLp P).mkContinuous _ (compact_norm_bound P)

def mixedPolyMap (P:ℝ≥0∞)[Fact (1≤P)]:Coeffs n→ₗ[ℂ] SpaceN n P :=
  (compactMap P).toLinearMap.comp (Finsupp.linearCombination ℂ mixedC)

theorem compact_full_dense (P:ℝ≥0∞)[Fact (1≤P)](pf:P≠∞):DenseRange (compactMap (n:=n) P) := by
  apply (BoundedContinuousFunction.toLp_denseRange ℂ (surface n) ℂ pf).mono
  rintro _ ⟨f,rfl⟩
  let g:C(K n,ℂ):=⟨fun z=>f z.val,f.continuous.comp continuous_subtype_val⟩
  refine ⟨g,Lp.ext ((compact_mem P g).coeFn_toLp.trans (EventuallyEq.trans ?_ (BoundedContinuousFunction.coeFn_toLp P (surface n) ℂ f).symm))⟩
  filter_upwards [surface_in_compact n] with z hz
  exact congrArg g (retract_point (⟨z,hz⟩:K n))

theorem mixed_lp_dense (P:ℝ≥0∞)[Fact (1≤P)](pf:P≠∞):DenseRange (mixedPolyMap (n:=n) P) := by
  have poly:DenseRange (Finsupp.linearCombination ℂ (mixedC (n:=n))) := by
    intro g
    rw [←LinearMap.coe_range,Finsupp.range_linearCombination,←Submodule.topologicalClosure_coe,compact_mixed_density]
    trivial
  exact (compact_full_dense P pf).comp poly (compactMap P).continuous

end PolydiscSurface
