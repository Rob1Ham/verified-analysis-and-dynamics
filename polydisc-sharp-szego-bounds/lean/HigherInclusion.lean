import SurfaceMixedDensity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
noncomputable section
open Set Complex MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace PolydiscSurface
open PolydiscMoments
set_option maxHeartbeats 1000000

variable {n:ℕ}
section Exponents
variable {P Q:ℝ≥0∞}[Fact (1≤P)][Fact (1≤Q)]

def lowerLinear(pq:P≤Q):SpaceN n Q→ₗ[ℂ]SpaceN n P where
  toFun f:=⟨f.1,Lp.antitone (μ:=surface n) (E:=ℂ) pq f.2⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem inclusion_factor_finite (n:ℕ)(pq:P≤Q)(qf:Q≠∞):
    (surface n) univ^(1/P.toReal-1/Q.toReal)≠∞:=by
  have pp:0<P:=zero_lt_one.trans_le (Fact.out :1≤P)
  have pf:P≠∞:=(pq.trans_lt qf.lt_top).ne
  have bp:=ENNReal.toReal_pos pp.ne' pf
  have bq:=ENNReal.toReal_mono qf pq
  exact (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le bp bq)) (measure_ne_top _ _)).ne

def lowerMap (pq:P≤Q)(qf:Q≠∞):SpaceN n Q→L[ℂ]SpaceN n P:=
  (lowerLinear pq).mkContinuous ((surface n) univ^(1/P.toReal-1/Q.toReal)).toReal (by
    intro f
    change (eLpNorm f P (surface n)).toReal≤_* (eLpNorm f Q (surface n)).toReal
    have e:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ pq (Lp.aestronglyMeasurable f)
    have b:=ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (inclusion_factor_finite n pq qf)) e
    simpa only [ENNReal.toReal_mul,mul_comm] using b)

theorem inclusion_on_datum (pq:P≤Q)(qf:Q≠∞)(f:Coeffs n):lowerMap pq qf (mixedPolyMap Q f)=mixedPolyMap P f:=by
  apply Lp.ext
  exact ((compact_mem Q (Finsupp.linearCombination ℂ mixedC f)).coeFn_toLp).trans ((compact_mem P (Finsupp.linearCombination ℂ mixedC f)).coeFn_toLp).symm

end Exponents

theorem common_exponent_approximation {P:ℝ≥0∞}[Fact (1≤P)](pf:P≠∞)(x:SpaceN n P)(y:SpaceN n 2)
    (xy:(x:(Fin n→ℂ)→ℂ)=ᵐ[surface n] y):
    ∃g:ℕ→Coeffs n,Tendsto (fun n=>mixedPolyMap P (g n)) atTop (𝓝 x) ∧ Tendsto (fun n=>mixedPolyMap 2 (g n)) atTop (𝓝 y):=by
  let Q:=max P 2
  letI:Fact (1≤Q):=⟨(Fact.out : 1≤P).trans (le_max_left ..)⟩
  have pf':Q≠∞:=max_lt pf.lt_top (by simp) |>.ne
  have m:MemLp (x:(Fin n→ℂ)→ℂ) Q (surface n):=by
    rcases le_total P 2 with le|ge
    · rw [show Q=2 from max_eq_right le]
      exact (memLp_congr_ae xy).mpr (Lp.memLp y)
    · rw [show Q=P from max_eq_left ge]
      exact Lp.memLp x
  let z:=m.toLp (x:(Fin n→ℂ)→ℂ)
  have dense:DenseRange (mixedPolyMap (n:=n) Q):=mixed_lp_dense Q pf'
  obtain ⟨w,wi,wz⟩:=mem_closure_iff_seq_limit.mp (dense z)
  choose g hg using wi
  have seq:Tendsto (fun n=>mixedPolyMap Q (g n)) atTop (𝓝 z):=by simpa only [hg] using wz
  have xp:lowerMap (le_max_left P 2) pf' z=x:=Lp.ext m.coeFn_toLp
  have yp:lowerMap (le_max_right P 2) pf' z=y:=Lp.ext (m.coeFn_toLp.trans xy)
  refine ⟨g,?_,?_⟩
  · rw [←xp];apply (((lowerMap (le_max_left P 2) pf').continuous.tendsto z).comp seq).congr'
    exact Eventually.of_forall fun n=>inclusion_on_datum (le_max_left P 2) pf' (g n)
  · rw [←yp];apply (((lowerMap (le_max_right P 2) pf').continuous.tendsto z).comp seq).congr'
    exact Eventually.of_forall fun n=>inclusion_on_datum (le_max_right P 2) pf' (g n)

end PolydiscSurface
