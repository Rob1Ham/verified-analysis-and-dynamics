import DiscMeans
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Set MeasureTheory Complex Metric Filter Topology
open scoped ENNReal NNReal
namespace AnalyticDisc
open PolynomialMeans SurfacePower

theorem approximation {g:ℂ→ℂ} {R:ℝ≥0} (R1:1<R) (diff:DifferentiableOn ℂ g (closedBall (0:ℂ) R)) :
    ∃ c:ℕ→ℂ,Summable (fun n=>‖c n‖) ∧ ∀ z:ℂ,‖z‖≤1→
      Tendsto (fun N=>poly (Finset.range N) c id z) atTop (𝓝 (g z)) := by
  let P := cauchyPowerSeries g 0 R
  have series := diff.hasFPowerSeriesOnBall (zero_lt_one.trans R1)
  have sum := P.summable_norm_mul_pow (r:=1) ((show (1:ℝ≥0∞)<(R:ℝ≥0∞) by exact_mod_cast R1).trans_le series.r_le)
  refine ⟨P.coeff,by simpa using sum,?_⟩
  intro z hz
  have indisc : z∈eball (0:ℂ) (R:ℝ≥0∞) := by
    rw [mem_eball_zero_iff,eNorm_lt_coe];exact_mod_cast (hz.trans_lt (show (1:ℝ)<(R:ℝ) from R1))
  have T := (series.hasSum indisc).tendsto_sum_nat
  simpa [P,poly,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm] using T

theorem tests {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ] (h:X→ℂ) (mh:Measurable h)
    (inball:∀ᵐ t ∂μ,‖h t‖≤1) (g:ℂ→ℂ) (p:ℝ) (hp:0<p) (c:ℕ→ℂ) (sc:Summable fun n=>‖c n‖)
    (point:∀ z:ℂ,‖z‖≤1→Tendsto (fun N=>poly (Finset.range N) c id z) atTop (𝓝 (g z))) :
    Tendsto (fun N=>∫ t,‖poly (Finset.range N) c id (h t)‖^p ∂μ) atTop (𝓝 (∫ t,‖g (h t)‖^p ∂μ)) := by
  let K := ∑' i,‖c i‖
  apply tendsto_integral_of_dominated_convergence (fun _=>K^p)
  · intro N;apply Measurable.aestronglyMeasurable
    unfold poly;fun_prop
  · exact integrable_const _
  · intro N
    filter_upwards [inball] with t ht
    have major : ‖poly (Finset.range N) c id (h t)‖≤K := by
      unfold poly
      apply (norm_sum_le _ _).trans
      apply le_trans ?_ (sc.sum_le_tsum (Finset.range N) (fun i _=>norm_nonneg _))
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) major hp.le
  · filter_upwards [inball] with t ht
    exact (point _ ht).norm.rpow_const (Or.inr hp.le)

theorem disc {g:ℂ→ℂ} {R:ℝ≥0} (R1:1<R) (diff:DifferentiableOn ℂ g (closedBall (0:ℂ) R)) {p:ℝ} (hp:1<p) :
    (∫ z in ball (0:ℂ) 1,‖g z‖^p)≤(∫ t,‖g (circle t)‖^p ∂ang)/2 := by
  obtain ⟨c,sc,point⟩ := approximation R1 diff
  have pp : 0<p := by linarith
  have ia : ∀ᵐ t ∂ang,‖circle t‖≤1 := Eventually.of_forall fun t=>by simp [circle]
  have ib : ∀ᵐ z ∂(volume.restrict (ball (0:ℂ) 1)),‖z‖≤1 := (ae_restrict_mem measurableSet_ball).mono (fun z hz=>(show ‖z‖<1 by simpa only [mem_ball,dist_zero_right] using hz).le)
  have circ := tests ang circle (by unfold circle;fun_prop) ia g p pp c sc point
  letI : IsFiniteMeasure (volume.restrict (ball (0:ℂ) 1)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have area := tests (volume.restrict (ball (0:ℂ) 1)) id measurable_id ib g p pp c sc point
  exact le_of_tendsto_of_tendsto' area (circ.div_const 2) (fun N=>DiscMeans.polynomial hp (Finset.range N) c id)

end AnalyticDisc
