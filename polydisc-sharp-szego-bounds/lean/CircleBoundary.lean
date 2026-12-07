import LebesgueAngles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace PoissonAverages

theorem weight_even (r t:ℝ) : weight r (-t)=weight r t := by simp [weight,denominator]
theorem weight_periodic (r:ℝ) : Function.Periodic (weight r) (2*Real.pi) := by
  intro t
  simp [weight,denominator,Real.cos_add_two_pi]

theorem centered_mass {r:ℝ} (hr:r∈Ico 0 1) :
    (∫ t in -Real.pi..Real.pi,weight r t)=2*Real.pi := by
  simpa [show -Real.pi+2*Real.pi=Real.pi by ring,full_mass hr] using
    (weight_periodic r).intervalIntegral_add_eq (-Real.pi) 0

def centered (f:ℝ→ℂ) (r a:ℝ) : ℂ :=
  (2*Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi, weight r t • f (a+t)

theorem norm_difference {f:ℝ→ℂ} (hf:LocallyIntegrable f volume) (a:ℝ) {r:ℝ} (hr:r∈Ico 0 1) :
    ‖centered f r a-f a‖≤(2*Real.pi)⁻¹*(∫ t in 0..Real.pi,weight r t*pairedDeviation f a t) := by
  let L:=Real.pi
  have lf (u v:ℝ):IntervalIntegrable f volume u v := intervalIntegrable_iff.mpr
    ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have shifted (u v:ℝ) : IntervalIntegrable (fun t=>f (a+t)) volume u v := by
    simpa using (lf (u+a) (v+a)).comp_add_left a
  have ci : (2*L)⁻¹ • (∫ t in -L..L,weight r t • f a)=f a := by
    rw [intervalIntegral.integral_smul_const,centered_mass hr,smul_smul,inv_mul_cancel₀ (by positivity : 2*Real.pi≠0),one_smul]
  change ‖(2*L)⁻¹ • (∫ t in -L..L,weight r t • f (a+t))-f a‖ ≤ _
  rw [←ci,←smul_sub,←intervalIntegral.integral_sub ((shifted ..).continuousOn_smul (smooth_weight hr).continuousOn)
    (intervalIntegrable_const.continuousOn_smul (smooth_weight hr).continuousOn),norm_smul,Real.norm_of_nonneg (by positivity [Real.pi_pos]:0≤(2*L)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity [Real.pi_pos])
  refine (intervalIntegral.norm_integral_le_integral_norm (by dsimp [L];linarith [Real.pi_pos])).trans ?_
  simp_rw [←smul_sub,norm_smul,Real.norm_of_nonneg (weight_nonneg hr _)]
  let G (t:ℝ):=weight r t*deviation f a (a+t)
  have ig (u v:ℝ):IntervalIntegrable G volume u v :=
    ((shifted u v).sub intervalIntegrable_const).norm.continuousOn_mul (smooth_weight hr).continuousOn
  change (∫ t in -L..L,G t)≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals (ig (-L) 0) (ig 0 L)]
  have switch:(∫ t in -L..0,G t)=∫ t in 0..L,weight r t*deviation f a (a-t) := by
    simpa [G,weight_even,sub_eq_add_neg] using (intervalIntegral.integral_comp_neg G (a:=0) (b:=L)).symm
  rw [switch,←intervalIntegral.integral_add (((pair_integrable hf a L).2).continuousOn_mul (smooth_weight hr).continuousOn) (ig 0 L)]
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp [G,pairedDeviation]
  ring

theorem ae_centered_limit {f:ℝ→ℂ} (hf:LocallyIntegrable f volume) :
    ∀ᵐ a,Tendsto (fun r=>centered f r a) (𝓝[<] 1) (𝓝 (f a)) := by
  filter_upwards [ae_paired_convergence hf] with a h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _
    (by simpa only [mul_zero] using h.const_mul (2*Real.pi)⁻¹)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
  exact norm_difference hf a ⟨hr.1.le,hr.2⟩

end PoissonAverages
