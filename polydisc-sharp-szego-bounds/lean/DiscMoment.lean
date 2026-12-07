import BoundaryNormalization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory Metric
open scoped Interval
namespace BidiscMoments
open BidiscNormalization

theorem disc_moment (k : ℕ) :
    (∫ z : ℂ in ball 0 1, ‖z‖^(2*k))=Real.pi/((k:ℝ)+1) := by
  let cut := (Iio (1:ℝ)).indicator (fun r:ℝ=>r^(2*k))
  have change_cut (z : ℂ) : (ball (0:ℂ) 1).indicator (fun z:ℂ=>‖z‖^(2*k)) z = cut ‖z‖ := by
    simp [cut,Set.indicator,dist_eq_norm]
  rw [←integral_indicator measurableSet_ball]
  simp_rw [change_cut]
  rw [integral_fun_norm_addHaar volume cut]
  have integrand (r : ℝ) : r^(Module.finrank ℝ ℂ-1) • cut r = (Iio (1:ℝ)).indicator (fun r:ℝ=>r^(2*k+1)) r := by
    by_cases hr : r<1 <;> simp [cut,hr,Set.indicator,pow_succ,mul_comm]
  simp_rw [integrand]
  rw [setIntegral_indicator measurableSet_Iio]
  rw [show Ioi (0:ℝ) ∩ Iio 1 = Ioo 0 1 by ext x; rfl]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp [Measure.real,Complex.volume_ball];push_cast;field_simp;ring

def squared (j k : ℕ) (z : ℂ × ℂ) : ℝ := ‖z.1^j*z.2^k‖^2

private theorem chart_value (j k : ℕ) (p : ℝ × ℂ) : squared j k (chart p)=‖p.2‖^(2*k) := by
  simp [squared,chart,norm_mul,norm_pow,Complex.norm_exp,←pow_mul,Nat.mul_comm]

private theorem swap_value (j k : ℕ) (p : ℝ × ℂ) : squared j k (Prod.swap (chart p))=‖p.2‖^(2*j) := by
  simpa [squared,mul_comm] using chart_value k j p

private theorem moment_integrable (k : ℕ) : Integrable (fun p : ℝ × ℂ => ‖p.2‖^(2*k)) faceMeasure := by
  have hb : IntegrableOn (fun z:ℂ => ‖z‖^(2*k)) (closedBall 0 1) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_closedBall _ _)
  exact (hb.mono_set ball_subset_closedBall).comp_snd _

private theorem face_moment (k : ℕ) :
    (∫ p : ℝ × ℂ, ‖p.2‖^(2*k) ∂faceMeasure) = 2*Real.pi^2/((k:ℝ)+1) := by
  unfold faceMeasure
  rw [integral_fun_snd (fun z : ℂ => ‖z‖^(2*k)),disc_moment]
  simp [Measure.real,Real.volume_Ioc,Real.pi_pos.le];ring

theorem monomial_squared_norm (j k : ℕ) :
    (∫ z, squared j k z ∂surface)=2*Real.pi^2/((j:ℝ)+1)+2*Real.pi^2/((k:ℝ)+1) := by
  have hf : Continuous (squared j k) := by unfold squared;fun_prop
  have i1 : Integrable (squared j k) (faceMeasure.map chart) := by
    apply (integrable_map_measure hf.aestronglyMeasurable chart_continuous.aemeasurable).2
    simpa [Function.comp_def,chart_value] using moment_integrable k
  have sw : Continuous (Prod.swap ∘ chart) := continuous_swap.comp chart_continuous
  have i2 : Integrable (squared j k) (faceMeasure.map (Prod.swap ∘ chart)) := by
    apply (integrable_map_measure hf.aestronglyMeasurable sw.aemeasurable).2
    simpa [Function.comp_def,swap_value] using moment_integrable j
  rw [surface,integral_add_measure i1 i2,integral_map chart_continuous.aemeasurable hf.aestronglyMeasurable,
    integral_map sw.aemeasurable hf.aestronglyMeasurable]
  simp only [Function.comp_apply,chart_value,swap_value,face_moment,add_comm]

theorem corrected_monomial (j k : ℕ) :
    (∫ z : ℂ × ℂ, ‖((Real.sqrt (weight j k):ℝ):ℂ)*(z.1^j*z.2^k)‖^2 ∂surface)=1 := by
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (weight_positive j k).le]
  have identity (z : ℂ × ℂ) : ‖z.1^j‖^2 * ‖z.2^k‖^2 = squared j k z := by
    simp [squared,norm_mul,mul_pow]
  simp_rw [identity]
  rw [integral_const_mul,monomial_squared_norm]
  have hp := Real.pi_pos.ne'
  unfold weight
  field_simp [hp];ring

end BidiscMoments
