import PoissonConvergence
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace PoissonAverages

def deviation (f:ℝ→ℂ) (a t:ℝ) := ‖f t-f a‖
def pairedDeviation (f:ℝ→ℂ) (a t:ℝ) := deviation f a (a+t)+deviation f a (a-t)

theorem deviation_integrable {f:ℝ→ℂ} (hf:LocallyIntegrable f volume) (a b c:ℝ) :
    IntervalIntegrable (deviation f a) volume b c := by
  have h:IntervalIntegrable f volume b c:=intervalIntegrable_iff.mpr
    ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  exact (h.sub (intervalIntegrable_const (c:=f a))).norm

theorem pair_integrable {f:ℝ→ℂ} (hf:LocallyIntegrable f volume) (a s:ℝ) :
    IntervalIntegrable (fun t=>deviation f a (a+t)) volume 0 s ∧
    IntervalIntegrable (fun t=>deviation f a (a-t)) volume 0 s := by
  exact ⟨by simpa using (deviation_integrable hf a a (a+s)).comp_add_left a,
    by simpa using (deviation_integrable hf a a (a-s)).comp_sub_left a⟩

theorem pair_integral {f:ℝ→ℂ} (hf:LocallyIntegrable f volume) (a:ℝ) {s:ℝ} (sp:0≤s) :
    (∫ t in 0..s,pairedDeviation f a t)=∫ t in closedBall a s,deviation f a t := by
  obtain ⟨pos,neg⟩:=pair_integrable hf a s
  simp only [pairedDeviation,intervalIntegral.integral_add pos neg,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left,add_zero,sub_zero]
  rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (deviation_integrable hf ..) (deviation_integrable hf ..),
    intervalIntegral.integral_of_le (by linarith),Real.closedBall_eq_Icc,integral_Icc_eq_integral_Ioc]

theorem ae_paired_convergence {f:ℝ→ℂ} (hf:LocallyIntegrable f volume) :
    ∀ᵐ a, Tendsto (fun r=>∫ t in 0..Real.pi,weight r t*pairedDeviation f a t)
      (𝓝[<] 1) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 0] with a h
  have lim:=h (fun _ :ℝ=>a) id (l:=𝓝[>] (0:ℝ)) tendsto_id (by simp)
  apply angular_limit
  · exact (pair_integrable hf a Real.pi).1.add (pair_integrable hf a Real.pi).2
  · intro t ht
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  intro e ep
  have event:=lim.eventually_lt_const (half_pos ep)
  obtain ⟨u,up,all⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp event
  refine ⟨min u Real.pi,⟨lt_min up Real.pi_pos,min_le_right ..⟩,?_⟩
  intro s hs
  rcases hs.1.eq_or_lt with h0 | sp
  · simp [←h0]
  have loc:=all ⟨sp,hs.2.trans (min_le_left ..)⟩
  change (⨍ y in closedBall a s, deviation f a y)<e/2 at loc
  rw [average_eq,measureReal_restrict_apply_univ,Real.volume_real_closedBall sp.le,smul_eq_mul] at loc
  rw [pair_integral hf a sp.le]
  have pos:0<2*s:=by positivity
  have le:=mul_le_mul_of_nonneg_left loc.le pos.le
  field_simp [sp.ne',mul_comm] at le
  linarith
end PoissonAverages
