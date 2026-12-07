import FaceCoordinates
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace NormalFace
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection HardySeries HardyDilation

theorem ae_integrals_to_zero {A B:Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ:Measure A} {ν:Measure B} [SFinite ν] {q:ℕ → (Prod A B) → ℝ≥0∞}
    (hm:∀m,AEMeasurable (q m) (μ.prod ν))
    (hs:(∑' m,∫⁻ p,q m p ∂(μ.prod ν))≠∞) :
    ∀ᵐ a ∂μ,Tendsto (fun m=>∫⁻ b,q m (a,b) ∂ν) atTop (𝓝 0) := by
  let Q (m:ℕ) (a:A):=∫⁻ b,q m (a,b) ∂ν
  have me (m:ℕ) : AEMeasurable (Q m) μ := (hm m).lintegral_prod_right'
  have finite:(∫⁻ a,∑' m,Q m a ∂μ)≠∞ := by
    rw [lintegral_tsum me]
    simpa [Q,←lintegral_prod _ (hm _)] using hs
  filter_upwards [ae_lt_top' (AEMeasurable.tsum me) finite] with a h
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne

theorem small_L1 {n:ℕ} (v:L2 n) :
    (∫⁻ x,‖v x‖ₑ ∂surface n)≤‖v‖ₑ*((surface n) univ)^(1/2:ℝ) := by
  rw [←eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v),Lp.eNorm_def]
  convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (show (1:ℝ≥0∞)≤2 by norm_num)
    (Lp.aestronglyMeasurable v) using 1
  norm_num

theorem polynomial_sequence {n:ℕ} {f:L2 n} (hf:f∈hardy n) :
    ∃ p:ℕ→L2 n,(∀m,p m∈polynomials n) ∧ (∀m,‖p m-f‖<(1/2:ℝ)^m) ∧ Tendsto p atTop (𝓝 f) := by
  have hc:f∈closure (polynomials n):=by
    have eq:=(closed_trace_space (n:=n)).trans closure_trace_eq
    exact eq ▸ hf
  choose p mem dist using fun m:ℕ=>Metric.mem_closure_iff.mp hc ((1/2:ℝ)^m) (by positivity)
  have bd (m:ℕ):‖p m-f‖<(1/2:ℝ)^m := by simpa [←dist_eq_norm,dist_comm f] using dist m
  refine ⟨p,mem,bd,Metric.tendsto_nhds.mpr ?_⟩
  intro e ep
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)<1 by norm_num)).eventually_lt_const ep] with m hm
  rw [dist_eq_norm]
  exact (bd m).trans hm

theorem summable_errors {n:ℕ} (f:L2 n) (p:ℕ→L2 n) (hb:∀m,‖p m-f‖<(1/2:ℝ)^m) :
    (∑' m,∫⁻ z,‖p m z-f z‖ₑ ∂surface n)≠∞ := by
  let C:ℝ≥0∞:=((surface n) univ)^(1/2:ℝ)
  have cfin:C≠∞:=ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top (surface n) univ)
  have b (m:ℕ):(∫⁻ z,‖p m z-f z‖ₑ ∂surface n)≤(2⁻¹:ℝ≥0∞)^m*C := by
    have rep:(∫⁻ z,‖p m z-f z‖ₑ ∂surface n)=(∫⁻ z,‖(p m-f) z‖ₑ ∂surface n) := by
      have point:∀ᵐ z ∂surface n,((p m-f):L2 n) z=p m z-f z := Lp.coeFn_sub (p m) f
      exact lintegral_congr_ae (point.mono (fun z h=>congrArg (fun x:ℂ=>‖x‖ₑ) h.symm))
    rw [rep]
    apply (small_L1 _).trans
    apply mul_le_mul_left
    have en:=ENNReal.ofReal_le_ofReal (hb m).le
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2),ofReal_norm] at en
    simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)] using en
  apply ne_top_of_le_ne_top _ (tsum_le_tsum b)
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  exact ENNReal.mul_ne_top (by norm_num) cfin
end NormalFace
