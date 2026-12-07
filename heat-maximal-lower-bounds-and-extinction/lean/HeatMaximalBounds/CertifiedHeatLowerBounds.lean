/-
# Certified Multi-Scale Euclidean Heat and Hardy-Littlewood Maximal Lower Bounds

Formalizes:
1. Pointwise and weak-`(1,1)` radial subordination `heatMaximal n f x ≤ hlMaximal n f x` (`h_n ≤ c_n`).
2. Unit lower bound `1 ≤ h_n` (`n ≥ 1`) and dimension monotonicity `h_m ≤ h_n` (`1 ≤ m ≤ n`).
3. Pure-`ℚ` positive-series degree-22 Horner enclosures (`expNegHiQ`, `expNegLoQ`, `erfLoPosQ`,
   `erfHiPosQ`, `cellLowerBoundQ`) proved sound over `ℝ` via reciprocal Taylor bounds and the
   telescoping Kummer-Dawson derivative identity.
4. Lacunary multi-scale periodic-to-`L¹(ℝⁿ)` lower-bound transfer.
5. Certified lower bounds `((12200 : ℝ) / 12109) ^ 2 ≤ C` (`n ≥ 2`) across a 40-cell partition
   and `((2100 : ℝ) / 2089) ^ 3 ≤ C` (`n ≥ 3`) across a 37-cell partition.
-/

import HeatMaximalBounds.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

open Set MeasureTheory Real Filter
open scoped ENNReal Topology

namespace HeatMaximalBounds

/-! ## 1. Pointwise & Weak-`(1,1)` Radial Subordination (`Lemma 1.1(a)`) -/

private theorem heatKernel_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heatKernel n t y := by
  unfold heatKernel
  positivity

private theorem heatKernel_pos (n : ℕ) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    0 < heatKernel n t y := by
  unfold heatKernel
  positivity

theorem heatKernel_le (n : ℕ) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t y ≤ (4 * π * t) ^ (-((n : ℝ) / 2)) := by
  unfold heatKernel
  have h1 : rexp (-‖y‖ ^ 2 / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    have : 0 ≤ ‖y‖ ^ 2 / (4 * t) := by positivity
    linarith
  calc (4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-‖y‖ ^ 2 / (4 * t))
      ≤ (4 * π * t) ^ (-((n : ℝ) / 2)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

theorem continuous_heatKernel_sub (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) => heatKernel n t (x - y) := by
  unfold heatKernel
  fun_prop

theorem continuous_heatKernel_sub_left (n : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) => heatKernel n t (x - y) := by
  unfold heatKernel
  fun_prop

theorem integral_heatKernel (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n t y = 1 := by
  unfold heatKernel
  rw [integral_const_mul]
  have hb : (0 : ℝ) < 1 / (4 * t) := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) hb
  have e : (fun y : EuclideanSpace ℝ (Fin n) => rexp (-‖y‖ ^ 2 / (4 * t)))
      = fun y => rexp (-(1 / (4 * t)) * ‖y‖ ^ 2) := by
    funext y
    congr 1
    field_simp
  rw [e, h, finrank_euclideanSpace_fin]
  have e2 : π / (1 / (4 * t)) = 4 * π * t := by field_simp
  rw [e2, ← Real.rpow_add (by positivity)]
  simp

theorem lintegral_heatKernel_sub (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (heatKernel n t (x - y)) = 1 := by
  have h1 : ∫ y, heatKernel n t (x - y) = 1 := by
    rw [integral_sub_left_eq_self (fun y => heatKernel n t y) volume x]
    exact integral_heatKernel n ht
  have hi : Integrable fun y => heatKernel n t (x - y) :=
    Integrable.of_integral_ne_zero (by rw [h1]; norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => heatKernel_nonneg n ht.le _), h1, ENNReal.ofReal_one]

/-- Pointwise triangle inequality `heatMaximal n f x ≤ heatMaximalAbs n f x` (`Lemma 1.1(a)`,
part 1). Holds unconditionally for every `f` and `x`. -/
theorem heatMaximal_le_heatMaximalAbs (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatMaximal n f x ≤ heatMaximalAbs n f x := by
  unfold heatMaximal heatMaximalAbs heatSemigroup
  refine iSup₂_le fun t ht => ?_
  refine le_trans (eNorm_integral_le_lintegral_eNorm _) ?_
  refine le_trans (lintegral_mono fun y => ?_)
    (le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) =>
      ∫⁻ y, ENNReal.ofReal (heatKernel n s (x - y)) * ‖f y‖ₑ) t ht)
  rw [eNorm_mul, Real.eNorm_eq_ofReal (heatKernel_nonneg n ht.le (x - y))]

/-- Radial derivative profile `-ψ_t'(r) = (4πt)^{-n/2} (r / (2t)) exp(-r² / (4t))` (`Lemma 1.1(a)`). -/
noncomputable def radialHeatDeriv (n : ℕ) (t r : ℝ) : ℝ :=
  (4 * π * t) ^ (-((n : ℝ) / 2)) * (r / (2 * t)) * rexp (-r ^ 2 / (4 * t))

theorem radialHeatDeriv_nonneg (n : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    0 ≤ radialHeatDeriv n t r := by
  unfold radialHeatDeriv
  positivity

theorem continuous_radialHeatDeriv (n : ℕ) (t : ℝ) :
    Continuous (radialHeatDeriv n t) := by
  unfold radialHeatDeriv
  fun_prop

theorem integral_Ioi_radialHeatDeriv (n : ℕ) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    ∫ r in Ioi a, radialHeatDeriv n t r =
      (4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-a ^ 2 / (4 * t)) := by
  let g : ℝ → ℝ := fun r => -((4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-r ^ 2 / (4 * t)))
  have hcont : Continuous g := by
    unfold g
    fun_prop
  have hderiv : ∀ r ∈ Ioi a, HasDerivAt g (radialHeatDeriv n t r) r := by
    intro r _
    unfold g radialHeatDeriv
    have hd1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (4 * t)) (-r / (2 * t)) r := by
      have := (hasDerivAt_pow 2 r).neg.div_const (4 * t)
      convert this using 1
      field_simp
      norm_num
      ring
    have hd2 := ((hd1.exp).const_mul ((4 * π * t) ^ (-((n : ℝ) / 2)))).neg
    convert hd2 using 1
    field_simp
  have htend : Tendsto g atTop (𝓝 0) := by
    unfold g
    rw [show (0 : ℝ) = -((4 * π * t) ^ (-((n : ℝ) / 2)) * 0) by simp]
    refine Tendsto.neg (Tendsto.const_mul _ ?_)
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have hdiv : Tendsto (fun r : ℝ => r ^ 2 / (4 * t)) atTop atTop :=
      Tendsto.atTop_div_const (by positivity) hsq
    have hneg : (fun r : ℝ => -r ^ 2 / (4 * t)) = (fun u : ℝ => -u) ∘ (fun r => r ^ 2 / (4 * t)) := by
      funext r
      dsimp
      ring
    rw [hneg]
    exact Filter.tendsto_neg_atTop_atBot.comp hdiv
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt hderiv
    (fun r hr => radialHeatDeriv_nonneg n ht (ha.trans (le_of_lt hr))) htend
  simpa [g] using hint

theorem ofReal_heatKernel_eq_lintegral_Ioi (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (heatKernel n t (x - y)) =
      ∫⁻ r in Ioi (0 : ℝ),
        (Metric.ball x r).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t r)) y := by
  have hind : (fun r : ℝ =>
      (Metric.ball x r).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t r)) y) =
      (Ioi ‖x - y‖).indicator (fun r => ENNReal.ofReal (radialHeatDeriv n t r)) := by
    funext r
    have hmem : y ∈ Metric.ball x r ↔ r ∈ Ioi ‖x - y‖ := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, mem_Ioi]
    by_cases h : y ∈ Metric.ball x r
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mpr h)]
  rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hinter : Ioi ‖x - y‖ ∩ Ioi (0 : ℝ) = Ioi ‖x - y‖ := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, and_iff_left_iff_imp]
    exact fun hr => (norm_nonneg _).trans_lt hr
  rw [hinter]
  have hval := integral_Ioi_radialHeatDeriv n ht (norm_nonneg (x - y))
  have hk_eq : (4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * t)) =
      heatKernel n t (x - y) := rfl
  rw [hk_eq] at hval
  have hint : IntegrableOn (radialHeatDeriv n t) (Ioi ‖x - y‖) volume :=
    Integrable.of_integral_ne_zero (by rw [hval]; exact (heatKernel_pos n ht (x - y)).ne')
  have hnn : ∀ᵐ r ∂volume.restrict (Ioi ‖x - y‖), 0 ≤ radialHeatDeriv n t r :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      radialHeatDeriv_nonneg n ht ((norm_nonneg _).trans (mem_Ioi.mp hr).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]

/-- Radial weight normalization `∫_0^∞ (-ψ_t'(r)) · vol(B(x, r)) dr = 1` (`Lemma 1.1(a)`). -/
theorem lintegral_radialHeatDeriv_mul_volume_ball (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (radialHeatDeriv n t r) * volume (Metric.ball x r) = 1 := by
  have h1 := lintegral_heatKernel_sub n ht x
  have hmeas_ind : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      (Metric.ball x p.2).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t p.2)) p.1 := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        (Metric.ball x p.2).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t p.2)) p.1) =
        {p : EuclideanSpace ℝ (Fin n) × ℝ | dist p.1 x < p.2}.indicator
          (fun p => ENNReal.ofReal (radialHeatDeriv n t p.2)) := by
      funext p
      by_cases hp : dist p.1 x < p.2
      · rw [indicator_of_mem (Metric.mem_ball.mpr hp), indicator_of_mem hp]
      · rw [indicator_of_notMem (mt Metric.mem_ball.mp hp), indicator_of_notMem hp]
    rw [heq]
    exact Measurable.indicator
      (((continuous_radialHeatDeriv n t).comp continuous_snd).measurable.ennreal_ofReal)
      (isOpen_lt (continuous_fst.dist continuous_const) continuous_snd).measurableSet
  calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (radialHeatDeriv n t r) * volume (Metric.ball x r)
      = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y,
          (Metric.ball x r).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t r)) y := by
        refine lintegral_congr_ae (ae_of_all _ fun r => ?_)
        dsimp only
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    _ = ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
          (Metric.ball x r).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t r)) y := by
        exact (lintegral_lintegral_swap hmeas_ind.aemeasurable).symm
    _ = ∫⁻ y, ENNReal.ofReal (heatKernel n t (x - y)) := by
        refine lintegral_congr fun y => (ofReal_heatKernel_eq_lintegral_Ioi n ht x y).symm
    _ = 1 := h1

private theorem lintegral_heatKernel_mul_eq_radial (n : ℕ) {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (heatKernel n t (x - y)) * ‖g y‖ₑ =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (radialHeatDeriv n t r) * ∫⁻ y in Metric.ball x r, ‖g y‖ₑ := by
  have hmeas_ind : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      (Metric.ball x p.2).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t p.2)) p.1 := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        (Metric.ball x p.2).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t p.2)) p.1) =
        {p : EuclideanSpace ℝ (Fin n) × ℝ | dist p.1 x < p.2}.indicator
          (fun p => ENNReal.ofReal (radialHeatDeriv n t p.2)) := by
      funext p
      by_cases hp : dist p.1 x < p.2
      · rw [indicator_of_mem (Metric.mem_ball.mpr hp), indicator_of_mem hp]
      · rw [indicator_of_notMem (mt Metric.mem_ball.mp hp), indicator_of_notMem hp]
    rw [heq]
    have hdist_meas : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ => dist p.1 x :=
      ((continuous_id.dist continuous_const).measurable).comp measurable_fst
    exact Measurable.indicator
      (((continuous_radialHeatDeriv n t).measurable.ennreal_ofReal).comp measurable_snd)
      (measurableSet_lt hdist_meas measurable_snd)
  have hg_enorm : Measurable fun y : EuclideanSpace ℝ (Fin n) => ‖g y‖ₑ := by
    have heq : (fun y => ‖g y‖ₑ) = fun y => ENNReal.ofReal |g y| :=
      funext fun y => Real.eNorm_eq_ofReal_abs (g y)
    rw [heq]
    exact (continuous_abs.measurable.comp hg).ennreal_ofReal
  have hprod_meas : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      (Metric.ball x p.2).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t p.2)) p.1 *
        ‖g p.1‖ₑ :=
    hmeas_ind.mul (hg_enorm.comp measurable_fst)
  have hmeas_r_ind : ∀ y, Measurable fun r : ℝ =>
      (Metric.ball x r).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t r)) y := by
    intro y
    have hind : (fun r : ℝ =>
        (Metric.ball x r).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t r)) y) =
        (Ioi ‖x - y‖).indicator (fun r => ENNReal.ofReal (radialHeatDeriv n t r)) := by
      funext r
      have hmem : y ∈ Metric.ball x r ↔ r ∈ Ioi ‖x - y‖ := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm, mem_Ioi]
      by_cases h : y ∈ Metric.ball x r
      · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mpr h)]
    rw [hind]
    exact ((continuous_radialHeatDeriv n t).measurable.ennreal_ofReal).indicator measurableSet_Ioi
  calc ∫⁻ y, ENNReal.ofReal (heatKernel n t (x - y)) * ‖g y‖ₑ
      = ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
          (Metric.ball x r).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t r)) y *
            ‖g y‖ₑ := by
        refine lintegral_congr fun y => ?_
        rw [ofReal_heatKernel_eq_lintegral_Ioi n ht x y, ← lintegral_mul_const _ (hmeas_r_ind y)]
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y,
          (Metric.ball x r).indicator (fun _ => ENNReal.ofReal (radialHeatDeriv n t r)) y *
            ‖g y‖ₑ := lintegral_lintegral_swap hprod_meas.aemeasurable
    _ = ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (radialHeatDeriv n t r) * ∫⁻ y in Metric.ball x r, ‖g y‖ₑ := by
        refine lintegral_congr_ae (ae_of_all _ fun r => ?_)
        dsimp only
        have heq : (fun y => (Metric.ball x r).indicator
            (fun _ => ENNReal.ofReal (radialHeatDeriv n t r)) y * ‖g y‖ₑ) =
            (Metric.ball x r).indicator
              (fun y => ENNReal.ofReal (radialHeatDeriv n t r) * ‖g y‖ₑ) := by
          funext y
          by_cases hy : y ∈ Metric.ball x r <;> simp [hy]
        rw [heq, lintegral_indicator measurableSet_ball, lintegral_const_mul _ hg_enorm]

private theorem heatMaximalAbs_le_of_measurable_bound (n : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) (x : EuclideanSpace ℝ (Fin n))
    (M : ENNReal)
    (hM : ∀ r : ℝ, 0 < r → (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖g y‖ₑ ≤ M) :
    heatMaximalAbs n g x ≤ M := by
  unfold heatMaximalAbs
  refine iSup₂_le fun t ht => ?_
  rw [lintegral_heatKernel_mul_eq_radial n ht hg x]
  have hle : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (radialHeatDeriv n t r) * ∫⁻ y in Metric.ball x r, ‖g y‖ₑ ≤
      ∫⁻ r in Ioi (0 : ℝ),
        (ENNReal.ofReal (radialHeatDeriv n t r) * volume (Metric.ball x r)) * M := by
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hr' : 0 < r := mem_Ioi.mp hr
    have hv0 : volume (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos volume x hr').ne'
    have hvT : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    calc ∫⁻ y in Metric.ball x r, ‖g y‖ₑ
        = volume (Metric.ball x r) *
            ((volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖g y‖ₑ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hv0 hvT, one_mul]
      _ ≤ volume (Metric.ball x r) * M :=
          mul_le_mul_of_nonneg_left (hM r hr') zero_le
  refine hle.trans_eq ?_
  have hvol_meas : Measurable fun r : ℝ => volume (Metric.ball x r) :=
    Monotone.measurable fun a b hab => measure_mono (Metric.ball_subset_ball hab)
  have hw_meas : Measurable fun r : ℝ =>
      ENNReal.ofReal (radialHeatDeriv n t r) * volume (Metric.ball x r) :=
    (continuous_radialHeatDeriv n t).measurable.ennreal_ofReal.mul hvol_meas
  rw [lintegral_mul_const _ hw_meas, lintegral_radialHeatDeriv_mul_volume_ball n ht x, one_mul]

/-- Pointwise radial subordination `heatMaximalAbs n f x ≤ hlMaximal n f x` (`Lemma 1.1(a)`,
part 2) via the layer-cake / radial mixture identity. -/
theorem heatMaximalAbs_le_hlMaximal (n : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f volume) (x : EuclideanSpace ℝ (Fin n)) :
    heatMaximalAbs n f x ≤ hlMaximal n f x := by
  let g := hf.mk f
  have hg_meas : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[volume] g := hf.ae_eq_mk
  have heq1 : heatMaximalAbs n f x = heatMaximalAbs n g x := by
    unfold heatMaximalAbs
    refine iSup_congr fun t => iSup_congr fun _ => lintegral_congr_ae ?_
    exact hfg.mono fun y hy => by dsimp only; rw [hy]
  have heq2 : hlMaximal n f x = hlMaximal n g x := by
    unfold hlMaximal
    refine iSup_congr fun r => iSup_congr fun _ => congrArg _ (lintegral_congr_ae ?_)
    exact (ae_restrict_of_ae hfg).mono fun y hy => by dsimp only; rw [hy]
  rw [heq1, heq2]
  exact heatMaximalAbs_le_of_measurable_bound n hg_meas x (hlMaximal n g x) fun r hr =>
    le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) =>
      (volume (Metric.ball x s))⁻¹ * ∫⁻ y in Metric.ball x s, ‖g y‖ₑ) r hr

/-- Pointwise subordination `heatMaximal n f x ≤ hlMaximal n f x` (`Lemma 1.1(a)`). -/
theorem heatMaximal_le_hlMaximal (n : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f volume) (x : EuclideanSpace ℝ (Fin n)) :
    heatMaximal n f x ≤ hlMaximal n f x :=
  (heatMaximal_le_heatMaximalAbs n f x).trans (heatMaximalAbs_le_hlMaximal n hf x)

/-- Weak-`(1,1)` domination (`h_n ≤ c_n`, `Lemma 1.1(a)`): any universal weak-`(1,1)` constant `C`
for `hlMaximal n` is also a universal weak-`(1,1)` constant for `heatMaximalAbs n`. -/
theorem hlMaximal_weak_implies_heatMaximalAbs (n : ℕ) (C : ℝ)
    (hC : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
      weakL1 volume (hlMaximal n f) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
      weakL1 volume (heatMaximalAbs n f) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ := by
  intro f hf
  refine le_trans ?_ (hC f hf)
  unfold weakL1
  refine iSup₂_le fun a ha => ?_
  refine le_trans ?_ (le_iSup₂ (f := fun (b : ℝ) (_ : 0 < b) =>
    ENNReal.ofReal b * volume {x | ENNReal.ofReal b < hlMaximal n f x}) a ha)
  exact mul_le_mul_of_nonneg_left
    (measure_mono fun x hx => lt_of_lt_of_le hx (heatMaximalAbs_le_hlMaximal n hf.aestronglyMeasurable x))
    zero_le

/-- Weak-`(1,1)` domination (`h_n ≤ c_n`, `Lemma 1.1(a)`): any universal weak-`(1,1)` constant `C`
for `hlMaximal n` is also a universal weak-`(1,1)` constant for `heatMaximal n`. -/
theorem hlMaximal_weak_implies_heatMaximal (n : ℕ) (C : ℝ)
    (hC : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
      weakL1 volume (hlMaximal n f) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
      weakL1 volume (heatMaximal n f) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ := by
  intro f hf
  refine le_trans ?_ (hlMaximal_weak_implies_heatMaximalAbs n C hC f hf)
  unfold weakL1
  refine iSup₂_le fun a ha => ?_
  refine le_trans ?_ (le_iSup₂ (f := fun (b : ℝ) (_ : 0 < b) =>
    ENNReal.ofReal b * volume {x | ENNReal.ofReal b < heatMaximalAbs n f x}) a ha)
  exact mul_le_mul_of_nonneg_left
    (measure_mono fun x hx => lt_of_lt_of_le hx (heatMaximal_le_heatMaximalAbs n f x))
    zero_le

/-! ## 2. Unit Lower Bound & Dimension Monotonicity (`1 ≤ h_m ≤ h_n`, `Lemma 1.2(b)`) -/

theorem integrable_heatKernel_mul (n : ℕ) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable fun y => heatKernel n t (x - y) * f y := by
  refine Integrable.mono' (hf.norm.const_mul ((4 * π * t) ^ (-((n : ℝ) / 2)))) ?_ ?_
  · exact (continuous_heatKernel_sub n t x).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · refine ae_of_all _ fun y => ?_
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg n ht.le _)]
    exact mul_le_mul_of_nonneg_right (heatKernel_le n ht _) (norm_nonneg _)

theorem continuous_heatSemigroup (n : ℕ) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f) :
    Continuous (heatSemigroup n t f) := by
  unfold heatSemigroup
  refine continuous_of_dominated
    (fun x => (continuous_heatKernel_sub n t x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (fun x => ae_of_all _ fun y => ?_)
    (hf.norm.const_mul ((4 * π * t) ^ (-((n : ℝ) / 2))))
    (ae_of_all _ fun y => (continuous_heatKernel_sub_left n t y).mul continuous_const)
  rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg n ht.le _)]
  exact mul_le_mul_of_nonneg_right (heatKernel_le n ht _) (norm_nonneg _)

/-- Trivial unit lower bound (`1 ≤ h_n`, `Lemma 1.2(b)`): for `1 ≤ n`, every universal weak-`(1,1)`
constant `C` for `heatMaximal n` on `Integrable` functions satisfies `1 ≤ C`. -/
theorem one_le_heat_weak_constant (n : ℕ) (_hn : 1 ≤ n) (C : ℝ)
    (hC : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
      ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < heatMaximal n f x} ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    1 ≤ C := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  let f : EuclideanSpace ℝ (Fin n) → ℝ := B.indicator fun _ => 1
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume 0 zero_lt_one
  have hB_top : volume B < ⊤ := measure_ball_lt_top
  have hf_int : Integrable f := (integrableOn_const hB_top.ne).integrable_indicator measurableSet_ball
  have hf_norm : ∫⁻ x, ‖f x‖ₑ = volume B := by
    have heq : (fun x => ‖f x‖ₑ) = B.indicator fun _ => (1 : ENNReal) := by
      funext x
      by_cases hx : x ∈ B <;> simp [f, hx]
    rw [heq, lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul]
  have hsub : ∀ a : ℝ, 0 < a → a < 1 →
      B ⊆ {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal a < heatMaximal n f x} := by
    intro a ha0 ha1 x hx
    have hxr : ‖x‖ < 1 := by simpa [B] using hx
    set r : ℝ := 1 - ‖x‖
    have hr : 0 < r := sub_pos.mpr hxr
    set K : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2)
    have hK : 0 < K := by positivity
    set t : ℝ := r ^ 2 * (1 - a) / (16 * K)
    have ht : 0 < t := by
      have : 0 < 1 - a := sub_pos.mpr ha1
      positivity
    have hpt : ∀ y ∈ Bᶜ,
        heatKernel n t (x - y) ≤ K * rexp (-r ^ 2 / (8 * t)) * heatKernel n (2 * t) (x - y) := by
      intro y hy
      have hy1 : 1 ≤ ‖y‖ := by
        rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
        exact hy
      have hxy : r ≤ ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith
      have hxy2 : r ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hr.le hxy 2
      unfold heatKernel
      have hpow : (4 * π * t) ^ (-((n : ℝ) / 2)) =
          K * (4 * π * (2 * t)) ^ (-((n : ℝ) / 2)) := by
        have e2 : K * (2 : ℝ) ^ (-((n : ℝ) / 2)) = 1 := by
          dsimp [K]
          rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
        have e3 : (4 * π * (2 * t)) ^ (-((n : ℝ) / 2)) =
            (4 * π * t) ^ (-((n : ℝ) / 2)) * (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
          rw [show 4 * π * (2 * t) = (4 * π * t) * 2 by ring,
            Real.mul_rpow (by positivity) (by positivity)]
        rw [e3]
        calc (4 * π * t) ^ (-((n : ℝ) / 2))
            = (K * (2 : ℝ) ^ (-((n : ℝ) / 2))) * (4 * π * t) ^ (-((n : ℝ) / 2)) := by
              rw [e2, one_mul]
          _ = K * ((4 * π * t) ^ (-((n : ℝ) / 2)) * (2 : ℝ) ^ (-((n : ℝ) / 2))) := by ring
      have hexp : rexp (-‖x - y‖ ^ 2 / (4 * t)) ≤
          rexp (-r ^ 2 / (8 * t)) * rexp (-‖x - y‖ ^ 2 / (8 * t)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hden : 0 < 8 * t := by positivity
        have hle := div_le_div_of_nonneg_right hxy2 hden.le
        have hneg_le : -(‖x - y‖ ^ 2) / (8 * t) ≤ -(r ^ 2) / (8 * t) := by
          rw [neg_div, neg_div]
          exact neg_le_neg hle
        have hsplit : -(‖x - y‖ ^ 2) / (4 * t) =
            -(‖x - y‖ ^ 2) / (8 * t) + (-(‖x - y‖ ^ 2) / (8 * t)) := by
          field_simp [ht.ne']
          ring
        linarith
      calc (4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * t))
          = K * (4 * π * (2 * t)) ^ (-((n : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * t)) := by
            rw [hpow]
        _ ≤ K * (4 * π * (2 * t)) ^ (-((n : ℝ) / 2)) *
              (rexp (-r ^ 2 / (8 * t)) * rexp (-‖x - y‖ ^ 2 / (8 * t))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = K * rexp (-r ^ 2 / (8 * t)) *
              ((4 * π * (2 * t)) ^ (-((n : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * (2 * t)))) := by
            ring_nf
    have hk_int1 : Integrable fun y => heatKernel n t (x - y) :=
      Integrable.of_integral_ne_zero (by
        rw [integral_sub_left_eq_self (fun y => heatKernel n t y) volume x, integral_heatKernel n ht]
        norm_num)
    have hk_int2 : Integrable fun y => heatKernel n (2 * t) (x - y) :=
      Integrable.of_integral_ne_zero (by
        rw [integral_sub_left_eq_self (fun y => heatKernel n (2 * t) y) volume x,
          integral_heatKernel n (by positivity)]
        norm_num)
    have hsem_eq : heatSemigroup n t f x = 1 - ∫ y in Bᶜ, heatKernel n t (x - y) := by
      unfold heatSemigroup
      have hf_mul : (fun y => heatKernel n t (x - y) * f y) =
          B.indicator (fun y => heatKernel n t (x - y)) := by
        funext y
        by_cases hy : y ∈ B <;> simp [f, hy]
      rw [hf_mul, integral_indicator (measurableSet_ball (x := 0) (ε := 1))]
      have htot := integral_add_compl (s := B) (measurableSet_ball (x := 0) (ε := 1)) hk_int1
      have h1 : ∫ y, heatKernel n t (x - y) = 1 := by
        rw [integral_sub_left_eq_self (fun y => heatKernel n t y) volume x]
        exact integral_heatKernel n ht
      linarith
    have hcompl_le : ∫ y in Bᶜ, heatKernel n t (x - y) ≤ K * rexp (-r ^ 2 / (8 * t)) := by
      calc ∫ y in Bᶜ, heatKernel n t (x - y)
          ≤ ∫ y in Bᶜ, K * rexp (-r ^ 2 / (8 * t)) * heatKernel n (2 * t) (x - y) :=
            setIntegral_mono_on hk_int1.integrableOn
              (hk_int2.const_mul _).integrableOn measurableSet_ball.compl hpt
        _ ≤ ∫ y, K * rexp (-r ^ 2 / (8 * t)) * heatKernel n (2 * t) (x - y) := by
            refine setIntegral_le_integral (hk_int2.const_mul _) (ae_of_all _ fun y => ?_)
            have := heatKernel_nonneg n (by positivity : (0 : ℝ) ≤ 2 * t) (x - y)
            positivity
        _ = K * rexp (-r ^ 2 / (8 * t)) := by
            rw [integral_const_mul,
              integral_sub_left_eq_self (fun y => heatKernel n (2 * t) y) volume x,
              integral_heatKernel n (by positivity), mul_one]
    have htail_lt : K * rexp (-r ^ 2 / (8 * t)) < 1 - a := by
      have hu : r ^ 2 / (8 * t) = 2 * K / (1 - a) := by
        dsimp [t]
        have : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
        have : r ≠ 0 := hr.ne'
        field_simp
        ring
      have hexp_inv : rexp (-r ^ 2 / (8 * t)) < (1 - a) / (2 * K) := by
        rw [neg_div, hu, Real.exp_neg]
        have hpos : 0 < 2 * K / (1 - a) := by
          have : 0 < 1 - a := sub_pos.mpr ha1
          positivity
        have hlt : 2 * K / (1 - a) < rexp (2 * K / (1 - a)) := by
          linarith [Real.add_one_lt_exp hpos.ne']
        have := inv_strictAnti₀ hpos hlt
        simpa [inv_div] using this
      calc K * rexp (-r ^ 2 / (8 * t))
          < K * ((1 - a) / (2 * K)) := mul_lt_mul_of_pos_left hexp_inv hK
        _ = (1 - a) / 2 := by field_simp
        _ < 1 - a := half_lt_self (sub_pos.mpr ha1)
    have ha_lt_sem : a < heatSemigroup n t f x := by linarith
    simp only [Set.mem_ofPred_eq, heatMaximal]
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) =>
      ‖heatSemigroup n s f x‖ₑ) t ht)
    rw [Real.eNorm_eq_ofReal (by linarith)]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr ha_lt_sem
  have ha_le_C : ∀ a : ℝ, 0 < a → a < 1 → a ≤ C := by
    intro a ha0 ha1
    have h1 := hC f hf_int a ha0
    rw [hf_norm] at h1
    have h2 : ENNReal.ofReal a * volume B ≤ ENNReal.ofReal C * volume B :=
      le_trans (mul_le_mul_of_nonneg_left (measure_mono (hsub a ha0 ha1)) zero_le) h1
    have h3 : ENNReal.ofReal a ≤ ENNReal.ofReal C :=
      (ENNReal.mul_le_mul_iff_left hB_pos.ne' hB_top.ne).mp h2
    have hC_pos : 0 < ENNReal.ofReal C := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ha0) h3
    exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.ofReal_pos.mp hC_pos).le).mp h3
  by_contra hlt
  have hlt' : C < 1 := not_le.mp hlt
  by_cases hC0 : C ≤ 0
  · linarith [ha_le_C (1 / 2) (by norm_num) (by norm_num)]
  · have hC0' : 0 < C := not_le.mp hC0
    have hmid0 : 0 < (C + 1) / 2 := by linarith
    have hmid1 : (C + 1) / 2 < 1 := by linarith
    linarith [ha_le_C ((C + 1) / 2) hmid0 hmid1]

/-- One-dimensional Euclidean heat kernel `(4πt)^{-1/2} exp(-z² / (4t))`. -/
noncomputable def heatKernel1D (t z : ℝ) : ℝ :=
  (4 * π * t) ^ (-(1 / 2 : ℝ)) * rexp (-z ^ 2 / (4 * t))

theorem heatKernel1D_nonneg {t : ℝ} (ht : 0 ≤ t) (z : ℝ) : 0 ≤ heatKernel1D t z := by
  unfold heatKernel1D
  positivity

theorem heatKernel1D_pos {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 < heatKernel1D t z := by
  unfold heatKernel1D
  positivity

theorem integral_heatKernel1D {t : ℝ} (ht : 0 < t) : ∫ z : ℝ, heatKernel1D t z = 1 := by
  unfold heatKernel1D
  rw [integral_const_mul]
  have hb : (0 : ℝ) < 1 / (4 * t) := by positivity
  have e : (fun z : ℝ => rexp (-z ^ 2 / (4 * t))) = fun z => rexp (-(1 / (4 * t)) * z ^ 2) := by
    funext z; congr 1; field_simp
  rw [e, integral_gaussian (1 / (4 * t))]
  have e2 : π / (1 / (4 * t)) = 4 * π * t := by field_simp
  rw [e2, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  norm_num

/-- Coordinatewise tensorization of the `n`-dimensional Euclidean heat kernel. -/
theorem heatKernel_toLp_eq_prod (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    heatKernel n t (WithLp.toLp 2 x - WithLp.toLp 2 y) =
      ∏ i : Fin n, heatKernel1D t (x i - y i) := by
  unfold heatKernel heatKernel1D
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast ((4 * π * t) ^ (-(1 / 2 : ℝ))) n,
    ← Real.rpow_mul (by positivity), ← Real.exp_sum]
  congr 2
  · ring
  · have hnorm : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 := by
      rw [← WithLp.toLp_sub, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    simp_rw [neg_div]

/-- Dimension monotonicity (`h_m ≤ h_n` for `1 ≤ m ≤ n`, `Lemma 1.2(b)`): any universal weak-`(1,1)`
constant `C` for `heatMaximal n` on `Integrable` functions is also a universal weak-`(1,1)`
constant for `heatMaximal m` on `Integrable` functions. -/
theorem heat_weak_constant_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (C : ℝ)
    (hC : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ, Integrable F →
      ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * volume {q : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < heatMaximal n F q} ≤ ENNReal.ofReal C * ∫⁻ q, ‖F q‖ₑ) :
    ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, Integrable f →
      ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin m) |
            ENNReal.ofReal a < heatMaximal m f x} ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ := by
  have hC1 : 1 ≤ C := one_le_heat_weak_constant n (hm.trans hmn) C hC
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  intro f hf a ha
  let e1 : EuclideanSpace ℝ (Fin m) × (Fin d → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.prodCongr (MeasurableEquiv.refl (Fin d → ℝ))
  let e2 : (Fin m → ℝ) × (Fin d → ℝ) ≃ᵐ (Fin m ⊕ Fin d → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d => ℝ)).symm
  let e3 : (Fin m ⊕ Fin d → ℝ) ≃ᵐ (Fin (m + d) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + d) => ℝ) finSumFinEquiv
  let e4 : (Fin (m + d) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + d)) :=
    MeasurableEquiv.toLp 2 (Fin (m + d) → ℝ)
  let E : EuclideanSpace ℝ (Fin m) × (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + d)) :=
    ((e1.trans e2).trans e3).trans e4
  have hmp1 : MeasurePreserving e1 volume volume :=
    (PiLp.volume_preserving_toLp (Fin m)).symm.prod (MeasurePreserving.id volume)
  have hmp2 : MeasurePreserving e2 volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin d => ℝ)
  have hmp3 : MeasurePreserving e3 volume volume :=
    measurePreserving_piCongrLeft (fun _ : Fin (m + d) => (volume : Measure ℝ)) finSumFinEquiv
  have hmp4 : MeasurePreserving e4 volume volume :=
    PiLp.volume_preserving_toLp (Fin (m + d))
  have hmpE : MeasurePreserving E volume volume :=
    hmp4.comp (hmp3.comp (hmp2.comp hmp1))
  have hnormE : ∀ (p q : EuclideanSpace ℝ (Fin m) × (Fin d → ℝ)),
      ‖E p - E q‖ ^ 2 = ‖p.1 - q.1‖ ^ 2 + ∑ j : Fin d, (p.2 j - q.2 j) ^ 2 := by
    intro p q
    have hLHS : ‖E p - E q‖ ^ 2 = ∑ k : Fin (m + d), ((E p).ofLp k - (E q).ofLp k) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hLHS, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hL1 : (∑ i : Fin m,
        ((E p).ofLp (finSumFinEquiv (Sum.inl i)) -
          (E q).ofLp (finSumFinEquiv (Sum.inl i))) ^ 2) = ‖p.1 - q.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp_i : (E p).ofLp (finSumFinEquiv (Sum.inl i)) = p.1.ofLp i := by
        change e3.symm (e3 (e2 (e1 p))) (Sum.inl i) = p.1.ofLp i
        rw [MeasurableEquiv.symm_apply_apply]
        rfl
      have hq_i : (E q).ofLp (finSumFinEquiv (Sum.inl i)) = q.1.ofLp i := by
        change e3.symm (e3 (e2 (e1 q))) (Sum.inl i) = q.1.ofLp i
        rw [MeasurableEquiv.symm_apply_apply]
        rfl
      rw [hp_i, hq_i]
      simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hL2 : (∑ j : Fin d,
        ((E p).ofLp (finSumFinEquiv (Sum.inr j)) -
          (E q).ofLp (finSumFinEquiv (Sum.inr j))) ^ 2) = ∑ j : Fin d, (p.2 j - q.2 j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp_j : (E p).ofLp (finSumFinEquiv (Sum.inr j)) = p.2 j := by
        change e3.symm (e3 (e2 (e1 p))) (Sum.inr j) = p.2 j
        rw [MeasurableEquiv.symm_apply_apply]
        rfl
      have hq_j : (E q).ofLp (finSumFinEquiv (Sum.inr j)) = q.2 j := by
        change e3.symm (e3 (e2 (e1 q))) (Sum.inr j) = q.2 j
        rw [MeasurableEquiv.symm_apply_apply]
        rfl
      rw [hp_j, hq_j]
    rw [hL1, hL2]
  have hkerE : ∀ {t : ℝ} (_ht : 0 < t) (p q : EuclideanSpace ℝ (Fin m) × (Fin d → ℝ)),
      heatKernel (m + d) t (E p - E q) =
        heatKernel m t (p.1 - q.1) * ∏ j : Fin d, heatKernel1D t (p.2 j - q.2 j) := by
    intro t ht p q
    unfold heatKernel heatKernel1D
    rw [hnormE p q, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast ((4 * π * t) ^ (-(1 / 2 : ℝ))) d,
      ← Real.rpow_mul (by positivity), ← Real.exp_sum]
    have hexp_eq : rexp (-(‖p.1 - q.1‖ ^ 2 + ∑ j : Fin d, (p.2 j - q.2 j) ^ 2) / (4 * t)) =
        rexp (-‖p.1 - q.1‖ ^ 2 / (4 * t)) *
          rexp (∑ j : Fin d, -(p.2 j - q.2 j) ^ 2 / (4 * t)) := by
      rw [← Real.exp_add]
      congr 1
      have hsum : ∑ j : Fin d, -(p.2 j - q.2 j) ^ 2 / (4 * t) =
          -(∑ j : Fin d, (p.2 j - q.2 j) ^ 2) / (4 * t) := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        simp_rw [neg_div]
      rw [hsum]
      ring
    have hrpow_eq : (4 * π * t) ^ (-(((m + d : ℕ) : ℝ) / 2)) =
        (4 * π * t) ^ (-((m : ℝ) / 2)) * (4 * π * t) ^ (-(1 / 2 : ℝ) * (d : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      push_cast
      ring
    rw [hrpow_eq, hexp_eq]
    ring
  let ET : ℝ → Set (EuclideanSpace ℝ (Fin m)) := fun T =>
    ⋃ (t : ℝ) (_ : t ∈ Ioc 0 T), {x | ENNReal.ofReal a < ‖heatSemigroup m t f x‖ₑ}
  have hET_open : ∀ T : ℝ, IsOpen (ET T) := fun T =>
    isOpen_biUnion fun t ht =>
      isOpen_lt continuous_const (continuous_heatSemigroup m ht.1 hf).eNorm
  have hbound_T : ∀ T : ℝ, 0 < T →
      ENNReal.ofReal a * volume (ET T) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ := by
    intro T hT
    have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
        ENNReal.ofReal ((1 - ε) * a) * volume (ET T) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ := by
      intro ε hε0 hε1
      set η : ℝ := ε / ((d : ℝ) + 1)
      have hη0 : 0 < η := by positivity
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hη1 : η < 1 := by
        calc ε / ((d : ℝ) + 1) ≤ ε / 1 := div_le_div_of_nonneg_left hε0.le zero_lt_one hd1
          _ = ε := div_one ε
          _ < 1 := hε1
      have hbern : 1 - ε ≤ (1 - η) ^ d := by
        have h1 : 1 + (d : ℝ) * (-η) ≤ (1 + (-η)) ^ d :=
          one_add_mul_le_pow (by linarith : -2 ≤ -η) d
        have h2 : (d : ℝ) * η ≤ ε := by
          dsimp [η]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith
        have h3 : (1 + (-η)) ^ d = (1 - η) ^ d := by ring
        linarith
      set R : ℝ := √(8 * T * (2 / η))
      have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
      have h1D_box : ∀ {t : ℝ}, t ∈ Ioc 0 T → ∀ L : ℝ, R < L →
          ∀ z ∈ Icc (-(L - R)) (L - R),
            1 - η ≤ ∫ w in Icc (-L) L, heatKernel1D t (z - w) := by
        intro t ht L _hLR z hz
        have ht0 : 0 < t := ht.1
        have htT : t ≤ T := ht.2
        have hk1_int : Integrable fun w : ℝ => heatKernel1D t (z - w) :=
          Integrable.of_integral_ne_zero (by
            rw [integral_sub_left_eq_self (heatKernel1D t) volume z, integral_heatKernel1D ht0]
            norm_num)
        have hk2_int : Integrable fun w : ℝ => heatKernel1D (2 * t) (z - w) :=
          Integrable.of_integral_ne_zero (by
            rw [integral_sub_left_eq_self (heatKernel1D (2 * t)) volume z,
              integral_heatKernel1D (by positivity)]
            norm_num)
        have hsplit := integral_add_compl (s := Icc (-L) L) measurableSet_Icc hk1_int
        have htot : ∫ w : ℝ, heatKernel1D t (z - w) = 1 := by
          rw [integral_sub_left_eq_self (heatKernel1D t) volume z, integral_heatKernel1D ht0]
        have hpt : ∀ w ∈ (Icc (-L) L)ᶜ,
            heatKernel1D t (z - w) ≤
              √2 * rexp (-R ^ 2 / (8 * T)) * heatKernel1D (2 * t) (z - w) := by
          intro w hw
          have hzw : R ≤ |z - w| := by
            rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hw
            rcases hw with hw | hw
            · rw [abs_of_nonneg (by linarith [hz.1])]; linarith [hz.1]
            · rw [abs_of_nonpos (by linarith [hz.2])]; linarith [hz.2]
          have hzw2 : R ^ 2 ≤ (z - w) ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ hR.le hzw 2
          unfold heatKernel1D
          have hrpow : (4 * π * t) ^ (-(1 / 2 : ℝ)) =
              √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) := by
            have e2 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
              rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
            have e3 : (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) =
                (4 * π * t) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [show 4 * π * (2 * t) = (4 * π * t) * 2 by ring,
                Real.mul_rpow (by positivity) (by positivity)]
            rw [e3, Real.sqrt_eq_rpow]
            calc (4 * π * t) ^ (-(1 / 2 : ℝ))
                = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
                    (4 * π * t) ^ (-(1 / 2 : ℝ)) := by rw [e2, one_mul]
              _ = (2 : ℝ) ^ (1 / 2 : ℝ) *
                    ((4 * π * t) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          have hexp : rexp (-(z - w) ^ 2 / (4 * t)) ≤
              rexp (-R ^ 2 / (8 * T)) * rexp (-(z - w) ^ 2 / (8 * t)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h2 : R ^ 2 / (8 * T) ≤ (z - w) ^ 2 / (8 * t) := by
              calc R ^ 2 / (8 * T) ≤ R ^ 2 / (8 * t) :=
                    div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by linarith)
                _ ≤ (z - w) ^ 2 / (8 * t) :=
                    div_le_div_of_nonneg_right hzw2 (by positivity)
            have hneg_le : -((z - w) ^ 2) / (8 * t) ≤ -(R ^ 2) / (8 * T) := by
              rw [neg_div, neg_div]
              exact neg_le_neg h2
            have hsplit_zw : -((z - w) ^ 2) / (4 * t) =
                -((z - w) ^ 2) / (8 * t) + (-((z - w) ^ 2) / (8 * t)) := by ring
            linarith
          calc (4 * π * t) ^ (-(1 / 2 : ℝ)) * rexp (-(z - w) ^ 2 / (4 * t))
              = √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * rexp (-(z - w) ^ 2 / (4 * t)) := by
                rw [hrpow]
            _ ≤ √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) *
                  (rexp (-R ^ 2 / (8 * T)) * rexp (-(z - w) ^ 2 / (8 * t))) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = √2 * rexp (-R ^ 2 / (8 * T)) *
                  ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * rexp (-(z - w) ^ 2 / (4 * (2 * t)))) := by
                ring_nf
        have hcompl_le : ∫ w in (Icc (-L) L)ᶜ, heatKernel1D t (z - w) ≤
            √2 * rexp (-R ^ 2 / (8 * T)) := by
          calc ∫ w in (Icc (-L) L)ᶜ, heatKernel1D t (z - w)
              ≤ ∫ w in (Icc (-L) L)ᶜ,
                  √2 * rexp (-R ^ 2 / (8 * T)) * heatKernel1D (2 * t) (z - w) :=
                setIntegral_mono_on hk1_int.integrableOn (hk2_int.const_mul _).integrableOn
                  measurableSet_Icc.compl hpt
            _ ≤ ∫ w, √2 * rexp (-R ^ 2 / (8 * T)) * heatKernel1D (2 * t) (z - w) :=
                setIntegral_le_integral (hk2_int.const_mul _) (ae_of_all _ fun w => by
                  have := heatKernel1D_nonneg (by positivity : (0 : ℝ) ≤ 2 * t) (z - w)
                  positivity)
            _ = √2 * rexp (-R ^ 2 / (8 * T)) := by
                rw [integral_const_mul,
                  integral_sub_left_eq_self (heatKernel1D (2 * t)) volume z,
                  integral_heatKernel1D (by positivity), mul_one]
        have htail_le : √2 * rexp (-R ^ 2 / (8 * T)) ≤ η := by
          have hR2 : R ^ 2 / (8 * T) = 2 / η := by
            dsimp [R]
            rw [Real.sq_sqrt (by positivity)]
            field_simp
          rw [neg_div, hR2, Real.exp_neg]
          have hexp_gt : 2 / η < rexp (2 / η) := by
            have hpos : 0 < 2 / η := by positivity
            linarith [Real.add_one_lt_exp hpos.ne']
          have hinv : (rexp (2 / η))⁻¹ ≤ η / 2 := by
            have := inv_strictAnti₀ (by positivity : 0 < 2 / η) hexp_gt
            simpa [inv_div] using this.le
          have hs2 : √2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          calc √2 * (rexp (2 / η))⁻¹ ≤ 2 * (η / 2) :=
                mul_le_mul hs2 hinv (by positivity) (by norm_num)
            _ = η := by ring
        linarith
      have hbox_L : ∀ L : ℝ, R < L →
          ENNReal.ofReal ((1 - ε) * a) * volume (ET T) * (ENNReal.ofReal (2 * (L - R))) ^ d ≤
            ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ) * (ENNReal.ofReal (2 * L)) ^ d := by
        intro L hLR
        let g1D : ℝ → ℝ := (Icc (-L) L).indicator fun _ => 1
        have hg1D_meas : Measurable g1D := measurable_const.indicator measurableSet_Icc
        have hg1D_int : Integrable g1D :=
          (integrableOn_const (by simp : volume (Icc (-L) L) ≠ ⊤)).integrable_indicator
            measurableSet_Icc
        let G0 : EuclideanSpace ℝ (Fin m) × (Fin d → ℝ) → ℝ :=
          fun p => |f p.1| * ∏ j : Fin d, g1D (p.2 j)
        have hG0_int : Integrable G0 (volume.prod volume) :=
          hf.abs.mul_prod (Integrable.fintype_prod fun _ => hg1D_int)
        let FL : EuclideanSpace ℝ (Fin (m + d)) → ℝ := G0 ∘ E.symm
        have hFL_int : Integrable FL :=
          (hmpE.symm.integrable_comp_emb E.symm.measurableEmbedding).mpr hG0_int
        have hFL_norm : ∫⁻ q, ‖FL q‖ₑ = (∫⁻ x, ‖f x‖ₑ) * (ENNReal.ofReal (2 * L)) ^ d := by
          rw [← hmpE.lintegral_comp_emb E.measurableEmbedding (fun q => ‖FL q‖ₑ)]
          have hcomp : (fun p => ‖FL (E p)‖ₑ) =
              fun p : EuclideanSpace ℝ (Fin m) × (Fin d → ℝ) =>
                ‖f p.1‖ₑ * ∏ j : Fin d, ENNReal.ofReal (g1D (p.2 j)) := by
            funext p
            have hEp : FL (E p) = G0 p := by simp [FL]
            rw [hEp]
            dsimp [G0]
            have hnn : 0 ≤ ∏ j : Fin d, g1D (p.2 j) :=
              Finset.prod_nonneg fun j _ => by by_cases h : p.2 j ∈ Icc (-L) L <;> simp [g1D, h]
            rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_abs, ← Real.eNorm_eq_ofReal_abs,
              Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_prod_of_nonneg
                (fun j _ => by by_cases h : p.2 j ∈ Icc (-L) L <;> simp [g1D, h])]
          change ∫⁻ p, ‖FL (E p)‖ₑ ∂(volume.prod volume) = _
          have hmeas_prod : Measurable fun z : Fin d → ℝ =>
              ∏ j : Fin d, ENNReal.ofReal (g1D (z j)) :=
            Finset.measurable_prod _ fun j _ =>
              hg1D_meas.ennreal_ofReal.comp (measurable_pi_apply j)
          rw [hcomp, lintegral_prod_mul hf.aestronglyMeasurable.eNorm hmeas_prod.aemeasurable]
          congr 1
          have hprod_ind : (fun z : Fin d → ℝ => ∏ j : Fin d, ENNReal.ofReal (g1D (z j))) =
              (Set.univ.pi fun _ : Fin d => Icc (-L) L).indicator fun _ => 1 := by
            funext z
            by_cases hz : ∀ j : Fin d, z j ∈ Icc (-L) L
            · rw [indicator_of_mem (Set.mem_univ_pi.mpr hz)]
              exact Finset.prod_eq_one fun j _ => by simp [g1D, hz j]
            · rw [indicator_of_notMem (mt Set.mem_univ_pi.mp hz)]
              have hz' : ∃ j : Fin d, z j ∉ Icc (-L) L := not_forall.mp hz
              rcases hz' with ⟨j0, hj0⟩
              exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [g1D, hj0])
          rw [hprod_ind, lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
            setLIntegral_const, one_mul]
          erw [Measure.pi_pi]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
          ring_nf
        have hFL_sem : ∀ {t : ℝ} (_ht : 0 < t) (x : EuclideanSpace ℝ (Fin m)) (z : Fin d → ℝ),
            heatSemigroup (m + d) t FL (E (x, z)) =
              heatSemigroup m t (fun y => |f y|) x *
                ∏ j : Fin d, ∫ w in Icc (-L) L, heatKernel1D t (z j - w) := by
          intro t ht x z
          unfold heatSemigroup
          rw [← hmpE.integral_comp' (f := E)
            (g := fun q => heatKernel (m + d) t (E (x, z) - q) * FL q)]
          have heq : (fun q : EuclideanSpace ℝ (Fin m) × (Fin d → ℝ) =>
              heatKernel (m + d) t (E (x, z) - E q) * FL (E q)) =
              fun q => (fun y => heatKernel m t (x - y) * |f y|) q.1 *
                (fun w : Fin d → ℝ => ∏ j : Fin d, (heatKernel1D t (z j - w j) * g1D (w j))) q.2 := by
            funext q
            have hEq : FL (E q) = G0 q := by simp [FL]
            rw [hEq, hkerE ht (x, z) q]
            dsimp [G0]
            calc (heatKernel m t (x - q.1) * ∏ j, heatKernel1D t (z j - q.2 j)) *
                  (|f q.1| * ∏ j, g1D (q.2 j))
                = (heatKernel m t (x - q.1) * |f q.1|) *
                    ((∏ j, heatKernel1D t (z j - q.2 j)) * ∏ j, g1D (q.2 j)) := by ring
              _ = (heatKernel m t (x - q.1) * |f q.1|) *
                    ∏ j, (heatKernel1D t (z j - q.2 j) * g1D (q.2 j)) := by
                  rw [← Finset.prod_mul_distrib]
          change ∫ q, (heatKernel (m + d) t (E (x, z) - E q) * FL (E q)) ∂(volume.prod volume) = _
          rw [heq]
          have hprod_split := MeasureTheory.integral_prod_mul
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
            (ν := (volume : Measure (Fin d → ℝ)))
            (fun y : EuclideanSpace ℝ (Fin m) => heatKernel m t (x - y) * |f y|)
            (fun w : Fin d → ℝ => ∏ j : Fin d, (heatKernel1D t (z j - w j) * g1D (w j)))
          rw [hprod_split,
            integral_fintype_prod_volume_eq_prod (fun j w => heatKernel1D t (z j - w) * g1D w)]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          have hg_eq : (fun w => heatKernel1D t (z j - w) * g1D w) =
              (Icc (-L) L).indicator (fun w => heatKernel1D t (z j - w)) := by
            funext w
            by_cases hw : w ∈ Icc (-L) L <;> simp [g1D, hw]
          rw [hg_eq, integral_indicator measurableSet_Icc]
        let boxR : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Icc (-(L - R)) (L - R)
        have hinc : E '' (ET T ×ˢ boxR) ⊆
            {q : EuclideanSpace ℝ (Fin (m + d)) |
              ENNReal.ofReal ((1 - ε) * a) < heatMaximal (m + d) FL q} := by
          rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
          simp only [ET, mem_iUnion] at hx
          rcases hx with ⟨t, ht, hxt⟩
          have hxt_abs : a < heatSemigroup m t (fun y => |f y|) x := by
            have habs_le : ‖heatSemigroup m t f x‖ₑ ≤
                ENNReal.ofReal (heatSemigroup m t (fun y => |f y|) x) := by
              unfold heatSemigroup
              have h1 : ‖∫ y, heatKernel m t (x - y) * f y‖ ≤
                  ∫ y, ‖heatKernel m t (x - y) * f y‖ := norm_integral_le_integral_norm _
              have h2 : (fun y => ‖heatKernel m t (x - y) * f y‖) =
                  fun y => heatKernel m t (x - y) * |f y| := by
                funext y
                rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg m ht.1.le _),
                  Real.norm_eq_abs]
              rw [h2] at h1
              rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
              exact ENNReal.ofReal_le_ofReal h1
            have hlt := lt_of_lt_of_le hxt habs_le
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).mp hlt
          have hprod_ge : 1 - ε ≤ ∏ j : Fin d, ∫ w in Icc (-L) L, heatKernel1D t (z j - w) := by
            refine le_trans hbern ?_
            calc (1 - η) ^ d = ∏ _j : Fin d, (1 - η : ℝ) := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              _ ≤ ∏ j : Fin d, ∫ w in Icc (-L) L, heatKernel1D t (z j - w) := by
                  gcongr with j _
                  exact h1D_box ht L hLR (z j) (Set.mem_univ_pi.mp hz j)
          have hsem_gt : (1 - ε) * a < heatSemigroup (m + d) t FL (E (x, z)) := by
            rw [hFL_sem ht.1 x z]
            calc (1 - ε) * a ≤
                (∏ j : Fin d, ∫ w in Icc (-L) L, heatKernel1D t (z j - w)) * a :=
                  mul_le_mul_of_nonneg_right hprod_ge ha.le
              _ < (∏ j : Fin d, ∫ w in Icc (-L) L, heatKernel1D t (z j - w)) *
                    heatSemigroup m t (fun y => |f y|) x :=
                  mul_lt_mul_of_pos_left hxt_abs (by linarith)
              _ = heatSemigroup m t (fun y => |f y|) x *
                    ∏ j : Fin d, ∫ w in Icc (-L) L, heatKernel1D t (z j - w) := mul_comm _ _
          simp only [Set.mem_ofPred_eq, heatMaximal]
          refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) =>
            ‖heatSemigroup (m + d) s FL (E (x, z))‖ₑ) t ht.1)
          have hpos_ae : 0 < (1 - ε) * a := mul_pos (sub_pos.mpr hε1) ha
          rw [Real.eNorm_eq_ofReal (hpos_ae.trans hsem_gt).le]
          exact (ENNReal.ofReal_lt_ofReal_iff (hpos_ae.trans hsem_gt)).mpr hsem_gt
        have hvol_eq : volume (E '' (ET T ×ˢ boxR)) =
            volume (ET T) * (ENNReal.ofReal (2 * (L - R))) ^ d := by
          have himg : E '' (ET T ×ˢ boxR) = E.symm ⁻¹' (ET T ×ˢ boxR) :=
            E.toEquiv.image_eq_preimage_symm _
          rw [himg, hmpE.symm.measure_preimage
            ((hET_open T).measurableSet.prod
              (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).nullMeasurableSet]
          erw [Measure.prod_prod, Measure.pi_pi]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
          congr 2
          ring_nf
        have hweak := hC FL hFL_int ((1 - ε) * a) (mul_pos (sub_pos.mpr hε1) ha)
        rw [hFL_norm] at hweak
        calc ENNReal.ofReal ((1 - ε) * a) * volume (ET T) * (ENNReal.ofReal (2 * (L - R))) ^ d
            = ENNReal.ofReal ((1 - ε) * a) * volume (E '' (ET T ×ˢ boxR)) := by
              rw [hvol_eq, mul_assoc]
          _ ≤ ENNReal.ofReal ((1 - ε) * a) *
                volume {q | ENNReal.ofReal ((1 - ε) * a) < heatMaximal (m + d) FL q} :=
              mul_le_mul_of_nonneg_left (measure_mono hinc) zero_le
          _ ≤ ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ) * (ENNReal.ofReal (2 * L)) ^ d := by
              simpa [mul_assoc] using hweak
      by_cases hf_zero : ∫⁻ x, ‖f x‖ₑ = 0
      · have h1 := hbox_L (R + 1) (by linarith)
        rw [hf_zero, mul_zero, zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at h1
        have hpow_ne : (ENNReal.ofReal (2 * (R + 1 - R))) ^ d ≠ 0 :=
          pow_ne_zero d (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        rcases h1 with h1 | h1
        · rw [h1, hf_zero, mul_zero]
        · exact absurd h1 hpow_ne
      · have hf_top : ∫⁻ x, ‖f x‖ₑ ≠ ⊤ := hf.2.ne
        have hET_top : volume (ET T) ≠ ⊤ := by
          have h1 := hbox_L (R + 1) (by linarith)
          intro htop
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hε1) ha)).ne',
            ENNReal.top_mul (pow_ne_zero d (ENNReal.ofReal_pos.mpr (by norm_num)).ne'),
            top_le_iff] at h1
          have hRHS_ne : ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ) *
              (ENNReal.ofReal (2 * (R + 1))) ^ d ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_top)
              (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          exact hRHS_ne h1
        have hreal_L : ∀ L : ℝ, R < L →
            ((1 - ε) * a) * (volume (ET T)).toReal * ((L - R) / L) ^ d ≤
              C * (∫⁻ x, ‖f x‖ₑ).toReal := by
          intro L hLR
          have hL0 : 0 < L := hR.trans hLR
          have hLR0 : 0 < L - R := sub_pos.mpr hLR
          have h1 := hbox_L L hLR
          have hLHS_top : ENNReal.ofReal ((1 - ε) * a) * volume (ET T) *
              (ENNReal.ofReal (2 * (L - R))) ^ d ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hET_top)
              (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          have hRHS_top : ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ) *
              (ENNReal.ofReal (2 * L)) ^ d ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_top)
              (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          have h2 := (ENNReal.toReal_le_toReal hLHS_top hRHS_top).mpr h1
          simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (mul_pos (sub_pos.mpr hε1) ha).le,
            ENNReal.toReal_ofReal hC0.le,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (L - R)),
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * L)] at h2
          have hpow_div : ((L - R) / L) ^ d * (2 * L) ^ d = (2 * (L - R)) ^ d := by
            rw [← mul_pow]
            congr 1
            field_simp
          have hpos2L : 0 < (2 * L) ^ d := by positivity
          calc ((1 - ε) * a) * (volume (ET T)).toReal * ((L - R) / L) ^ d
              = (((1 - ε) * a) * (volume (ET T)).toReal * (2 * (L - R)) ^ d) / (2 * L) ^ d := by
                rw [← hpow_div]; field_simp
            _ ≤ (C * (∫⁻ x, ‖f x‖ₑ).toReal * (2 * L) ^ d) / (2 * L) ^ d :=
                div_le_div_of_nonneg_right h2 hpos2L.le
            _ = C * (∫⁻ x, ‖f x‖ₑ).toReal := by field_simp
        have htend_L : Tendsto (fun k : ℕ => ((1 - ε) * a) * (volume (ET T)).toReal *
            (((R + (k : ℝ) + 1) - R) / (R + (k : ℝ) + 1)) ^ d) atTop
            (𝓝 (((1 - ε) * a) * (volume (ET T)).toReal * 1 ^ d)) := by
          refine Tendsto.const_mul _ (Tendsto.pow ?_ d)
          have hrew : (fun k : ℕ => ((R + (k : ℝ) + 1) - R) / (R + (k : ℝ) + 1)) =
              fun k : ℕ => 1 - R / (R + (k : ℝ) + 1) := by
            funext k
            have hden : R + (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp
          rw [hrew]
          have h0 : Tendsto (fun k : ℕ => R / (R + (k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right atTop 1
                (tendsto_atTop_add_const_left atTop R tendsto_natCast_atTop_atTop))
          simpa using tendsto_const_nhds.sub h0
        have hlim_real : ((1 - ε) * a) * (volume (ET T)).toReal ≤
            C * (∫⁻ x, ‖f x‖ₑ).toReal := by
          have := le_of_tendsto htend_L (Eventually.of_forall fun k =>
            hreal_L (R + (k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          simpa using this
        rw [← ENNReal.ofReal_toReal hET_top, ← ENNReal.ofReal_toReal hf_top,
          ← ENNReal.ofReal_mul (mul_pos (sub_pos.mpr hε1) ha).le,
          ← ENNReal.ofReal_mul hC0.le]
        exact ENNReal.ofReal_le_ofReal hlim_real
    by_cases hET0 : volume (ET T) = 0
    · simp [hET0]
    · have hf_top : ∫⁻ x, ‖f x‖ₑ ≠ ⊤ := hf.2.ne
      have hET_top : volume (ET T) ≠ ⊤ := by
        have h1 := hbound_eps (1 / 2) (by norm_num) (by norm_num)
        intro htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_le_iff] at h1
        exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_top) h1
      have hreal_eps : ∀ k : ℕ,
          ((1 - 1 / ((k : ℝ) + 2)) * a) * (volume (ET T)).toReal ≤
            C * (∫⁻ x, ‖f x‖ₑ).toReal := by
        intro k
        have h1 := hbound_eps (1 / ((k : ℝ) + 2)) (by positivity)
          (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])
        have hpos_k : 0 < (1 - 1 / ((k : ℝ) + 2)) * a := by
          have : 1 / ((k : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
          exact mul_pos (sub_pos.mpr this) ha
        have h2 := (ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hET_top)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_top)).mpr h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos_k.le,
          ENNReal.toReal_ofReal hC0.le] at h2
        exact h2
      have htend_eps : Tendsto (fun k : ℕ =>
          ((1 - 1 / ((k : ℝ) + 2)) * a) * (volume (ET T)).toReal) atTop
          (𝓝 (a * (volume (ET T)).toReal)) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        simpa using (h1.mul_const a).mul_const (volume (ET T)).toReal
      have hlim_eps : a * (volume (ET T)).toReal ≤ C * (∫⁻ x, ‖f x‖ₑ).toReal :=
        le_of_tendsto htend_eps (Eventually.of_forall hreal_eps)
      rw [← ENNReal.ofReal_toReal hET_top, ← ENNReal.ofReal_toReal hf_top,
        ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hC0.le]
      exact ENNReal.ofReal_le_ofReal hlim_eps
  have hmono : Monotone fun k : ℕ => ET ((k : ℝ) + 1) := by
    intro i j hij x hx
    simp only [ET, mem_iUnion] at hx ⊢
    rcases hx with ⟨t, ⟨ht0, ht1⟩, hxt⟩
    refine ⟨t, ⟨ht0, ht1.trans ?_⟩, hxt⟩
    exact_mod_cast Nat.add_le_add_right hij 1
  have hunion : (⋃ k : ℕ, ET ((k : ℝ) + 1)) =
      {x : EuclideanSpace ℝ (Fin m) | ENNReal.ofReal a < heatMaximal m f x} := by
    ext x
    simp only [ET, mem_iUnion, Set.mem_ofPred_eq, heatMaximal, lt_iSup_iff]
    constructor
    · rintro ⟨_, t, ⟨ht0, _⟩, hxt⟩
      exact ⟨t, ht0, hxt⟩
    · rintro ⟨t, ht0, hxt⟩
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact ⟨k, t, ⟨ht0, by linarith⟩, hxt⟩
  rw [← hunion, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun k => hbound_T ((k : ℝ) + 1) (by positivity)

/-! ## 3. Pure-`ℚ` Positive-Series Enclosures & Symbolic Bridge (`Lemmas 2.1 & 2.2`, `§6.3`) -/

/-- 10-digit rational lower bracket for `√2` (`(2.8)`). -/
def qSqrt2Lo : ℚ := 14142135623 / 10000000000

/-- 10-digit rational upper bracket for `√2` (`(2.8)`). -/
def qSqrt2Hi : ℚ := 14142135624 / 10000000000

/-- 10-digit rational lower bracket for `√π` (`(2.8)`). -/
def qSqrtPiLo : ℚ := 17724538509 / 10000000000

/-- 10-digit rational upper bracket for `√π` (`(2.8)`). -/
def qSqrtPiHi : ℚ := 17724538510 / 10000000000

theorem qSqrt2_bounds : (qSqrt2Lo : ℝ) < √2 ∧ √2 < (qSqrt2Hi : ℝ) := by
  unfold qSqrt2Lo qSqrt2Hi
  push_cast
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem qSqrtPi_bounds : (qSqrtPiLo : ℝ) < √π ∧ √π < (qSqrtPiHi : ℝ) := by
  unfold qSqrtPiLo qSqrtPiHi
  push_cast
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    exact lt_trans (by norm_num) Real.pi_gt_d20
  · rw [Real.sqrt_lt' (by norm_num)]
    exact lt_trans Real.pi_lt_d20 (by norm_num)

/-- Unrolled degree-22 Horner evaluation of `P_22(y) = ∑_{j=0}^{22} y^j / j!` over `ℚ`. -/
def expPoly22Q (y : ℚ) : ℚ :=
  1 + y / 1 * (1 + y / 2 * (1 + y / 3 * (1 + y / 4 * (1 + y / 5 *
  (1 + y / 6 * (1 + y / 7 * (1 + y / 8 * (1 + y / 9 * (1 + y / 10 *
  (1 + y / 11 * (1 + y / 12 * (1 + y / 13 * (1 + y / 14 * (1 + y / 15 *
  (1 + y / 16 * (1 + y / 17 * (1 + y / 18 * (1 + y / 19 * (1 + y / 20 *
  (1 + y / 21 * (1 + y / 22 * 1)))))))))))))))))))))

/-- Unrolled degree-23 Horner evaluation of `P_22^+(y) = P_22(y) + 2 y^23 / 23!` over `ℚ`. -/
def expPoly22PlusQ (y : ℚ) : ℚ :=
  1 + y / 1 * (1 + y / 2 * (1 + y / 3 * (1 + y / 4 * (1 + y / 5 *
  (1 + y / 6 * (1 + y / 7 * (1 + y / 8 * (1 + y / 9 * (1 + y / 10 *
  (1 + y / 11 * (1 + y / 12 * (1 + y / 13 * (1 + y / 14 * (1 + y / 15 *
  (1 + y / 16 * (1 + y / 17 * (1 + y / 18 * (1 + y / 19 * (1 + y / 20 *
  (1 + y / 21 * (1 + y / 22 * (1 + y / 23 * 2))))))))))))))))))))))

/-- Rational upper bound `1 / P_22(y)` for `exp(-y)` (`y ≥ 0`, `Lemma 2.2(1)`). -/
def expNegHiQ (y : ℚ) : ℚ := (expPoly22Q y)⁻¹

/-- Rational lower bound `1 / P_22^+(y)` for `exp(-y)` when `2y ≤ 23`, else `0` (`Lemma 2.2(1)`). -/
def expNegLoQ (y : ℚ) : ℚ := if 2 * y ≤ 23 then (expPoly22PlusQ y)⁻¹ else 0

/-- Unrolled 22-step Horner evaluation of `Q_22(w) / w = ∑_{k=0}^{22} u^k / (2k+1)!!` (`u = 2w²`). -/
def dawsonPoly22Q (u : ℚ) : ℚ :=
  1 + u / 3 * (1 + u / 5 * (1 + u / 7 * (1 + u / 9 * (1 + u / 11 *
  (1 + u / 13 * (1 + u / 15 * (1 + u / 17 * (1 + u / 19 * (1 + u / 21 *
  (1 + u / 23 * (1 + u / 25 * (1 + u / 27 * (1 + u / 29 * (1 + u / 31 *
  (1 + u / 33 * (1 + u / 35 * (1 + u / 37 * (1 + u / 39 * (1 + u / 41 *
  (1 + u / 43 * (1 + u / 45 * 1)))))))))))))))))))))

/-- Unrolled 23-step Horner evaluation of `Q_22^+(w) / w` (`u = 2w²`). -/
def dawsonPoly22PlusQ (u : ℚ) : ℚ :=
  1 + u / 3 * (1 + u / 5 * (1 + u / 7 * (1 + u / 9 * (1 + u / 11 *
  (1 + u / 13 * (1 + u / 15 * (1 + u / 17 * (1 + u / 19 * (1 + u / 21 *
  (1 + u / 23 * (1 + u / 25 * (1 + u / 27 * (1 + u / 29 * (1 + u / 31 *
  (1 + u / 33 * (1 + u / 35 * (1 + u / 37 * (1 + u / 39 * (1 + u / 41 *
  (1 + u / 43 * (1 + u / 45 * (1 + u / 47 * 2))))))))))))))))))))))

/-- Rational lower enclosure for `erf(w)` on `w ≥ 0` (`Lemma 2.2(2)`, `§6.3`). -/
def erfLoPosQ (w : ℚ) : ℚ :=
  if w ≤ 0 then 0
  else if w < 3 then
    max 0 (min 1 ((2 / qSqrtPiHi) * expNegLoQ (w * w) * (w * dawsonPoly22Q (2 * (w * w)))))
  else
    max 0 (1 - expNegHiQ (w * w) / (w * qSqrtPiLo))

/-- Rational upper enclosure for `erf(w)` on `w ≥ 0` (`Lemma 2.2(2)`, `§6.3`). -/
def erfHiPosQ (w : ℚ) : ℚ :=
  if w ≤ 0 then 0
  else if w < 3 then
    min 1 ((2 / qSqrtPiLo) * expNegHiQ (w * w) * (w * dawsonPoly22PlusQ (2 * (w * w))))
  else 1

def erfLoQ (w : ℚ) : ℚ := if 0 ≤ w then erfLoPosQ w else -erfHiPosQ (-w)

def erfHiQ (w : ℚ) : ℚ := if 0 ≤ w then erfHiPosQ w else -erfLoPosQ (-w)

def phiLoQ (z : ℚ) : ℚ :=
  (1 / 2) * (1 + erfLoQ (if 0 ≤ z then z / qSqrt2Hi else z / qSqrt2Lo))

def phiHiQ (z : ℚ) : ℚ :=
  (1 / 2) * (1 + erfHiQ (if 0 ≤ z then z / qSqrt2Lo else z / qSqrt2Hi))

def phiSLoQ (distAbs s : ℚ) : ℚ :=
  expNegLoQ ((1 / 2) * (distAbs / s) * (distAbs / s)) / (s * qSqrt2Hi * qSqrtPiHi)

/-- Pure-`ℚ` lower enclosure for `inf_{x ∈ [x0, x1]} G_raw(x, s)` (`Lemma 2.1`, `K_0 = 2`,
`K_atom = 1`, `§2.3` & `§6.3`). -/
def cellLowerBoundQ (x0 x1 s P m : ℚ) : ℚ :=
  let d0Hi := phiHiQ ((1 - x0) / s) - phiLoQ ((-1 - x0) / s)
  let d1Hi := phiHiQ ((P + 1 - x1) / s) - phiLoQ ((P - 1 - x1) / s)
  let dm1Hi := phiHiQ ((-P + 1 - x0) / s) - phiLoQ ((-P - 1 - x0) / s)
  let z2 := (2 * P - 2) / s
  let tailHi := 2 * expNegHiQ ((1 / 2) * z2 * z2) /
    (z2 * qSqrt2Lo * qSqrtPiLo * (1 - expNegHiQ ((P / s) * z2)))
  let atomLo :=
    m * phiSLoQ (max |x0 + P| |x1 + P|) s +
    m * phiSLoQ (max |x0| |x1|) s +
    m * phiSLoQ (max |x0 - P| |x1 - P|) s
  1 - d0Hi - d1Hi - dm1Hi - tailHi + atomLo

/-! ### 3.1. Soundness of `expNegHiQ` and `expNegLoQ` (`Lemma 2.2(1)`) -/

theorem expPoly22Q_cast_eq (y : ℚ) :
    (expPoly22Q y : ℝ) = ∑ j ∈ Finset.range 23, (y : ℝ) ^ j / (j.factorial : ℝ) := by
  have h : (expPoly22Q y : ℝ) = Real.expNear 22 (y : ℝ) 1 := by
    unfold expPoly22Q
    iterate 22 rw [Real.expNear_succ]
    rw [Real.expNear_zero]
    push_cast
    ring
  rw [h, Real.expNear, mul_one, ← Finset.sum_range_succ]

theorem expPoly22PlusQ_cast_eq (y : ℚ) :
    (expPoly22PlusQ y : ℝ) =
      (∑ j ∈ Finset.range 23, (y : ℝ) ^ j / (j.factorial : ℝ)) +
        2 * (y : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ) := by
  have h : (expPoly22PlusQ y : ℝ) = Real.expNear 23 (y : ℝ) 2 := by
    unfold expPoly22PlusQ
    iterate 23 rw [Real.expNear_succ]
    rw [Real.expNear_zero]
    push_cast
    ring
  rw [h, Real.expNear]
  ring

theorem expNegHiQ_sound {y : ℚ} (hy : 0 ≤ y) :
    rexp (-(y : ℝ)) ≤ (expNegHiQ y : ℝ) := by
  have hyR : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  unfold expNegHiQ
  push_cast
  rw [expPoly22Q_cast_eq, Real.exp_neg]
  have hpos : 0 < ∑ j ∈ Finset.range 23, (y : ℝ) ^ j / (j.factorial : ℝ) := by
    rw [Finset.sum_range_succ' _ 22]
    have hnn : 0 ≤ ∑ k ∈ Finset.range 22, (y : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun k _ => by positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith
  exact inv_anti₀ hpos (Real.sum_le_exp_of_nonneg hyR 23)

theorem expNegHiQ_pos {y : ℚ} (hy : 0 ≤ y) : 0 < (expNegHiQ y : ℝ) :=
  lt_of_lt_of_le (Real.exp_pos _) (expNegHiQ_sound hy)

theorem expNegHiQ_lt_one {y : ℚ} (hy : 0 < y) : (expNegHiQ y : ℝ) < 1 := by
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  unfold expNegHiQ
  push_cast
  rw [expPoly22Q_cast_eq, inv_lt_one_iff₀]
  right
  rw [Finset.sum_range_succ' _ 22, Finset.sum_range_succ' _ 21]
  have hnn : 0 ≤ ∑ k ∈ Finset.range 21, (y : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) :=
    Finset.sum_nonneg fun k _ => by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

theorem expNegLoQ_nonneg {y : ℚ} (hy : 0 ≤ y) : 0 ≤ (expNegLoQ y : ℝ) := by
  have hyR : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  unfold expNegLoQ
  split_ifs
  · push_cast
    rw [expPoly22PlusQ_cast_eq]
    refine inv_nonneg.mpr (add_nonneg ?_ (by positivity))
    exact Finset.sum_nonneg fun j _ => by positivity
  · simp

theorem expNegLoQ_sound {y : ℚ} (hy : 0 ≤ y) :
    (expNegLoQ y : ℝ) ≤ rexp (-(y : ℝ)) := by
  have hyR : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  unfold expNegLoQ
  split_ifs with h23
  · have h23R : 2 * (y : ℝ) ≤ 23 := by exact_mod_cast h23
    push_cast
    rw [expPoly22PlusQ_cast_eq, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have hnorm : ‖((y : ℝ) : ℂ)‖ / (Nat.succ 23 : ℝ) ≤ 1 / 2 := by
      rw [Complex.norm_of_nonneg hyR]
      push_cast
      linarith
    have hb := Complex.exp_bound' (n := 23) hnorm
    have hreal : |rexp (y : ℝ) - ∑ m ∈ Finset.range 23, (y : ℝ) ^ m / (m.factorial : ℝ)| ≤
        (y : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ) * 2 := by
      have hc : (Complex.exp (y : ℝ) -
          ∑ m ∈ Finset.range 23, ((y : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) =
          ((rexp (y : ℝ) - ∑ m ∈ Finset.range 23, (y : ℝ) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg hyR] at hb
      exact hb
    have hle := (abs_sub_le_iff.mp hreal).1
    linarith
  · simp [(Real.exp_pos _).le]

/-! ### 3.2. Soundness of `erfLoPosQ` and `erfHiPosQ` via Telescoping Kummer–Dawson (`Lemma 2.2(2)`) -/

/-- Real error function `erf(w) = (2 / √π) ∫_0^w exp(-t²) dt`. -/
noncomputable def erfReal (w : ℝ) : ℝ :=
  (2 / √π) * ∫ t in (0 : ℝ)..w, rexp (-t ^ 2)

theorem erfReal_zero : erfReal 0 = 0 := by simp [erfReal]

theorem erfReal_neg (w : ℝ) : erfReal (-w) = -erfReal w := by
  unfold erfReal
  have h := intervalIntegral.integral_comp_neg (fun t : ℝ => rexp (-t ^ 2)) (a := (0 : ℝ)) (b := w)
  simp only [neg_zero, even_two.neg_pow] at h
  rw [h, intervalIntegral.integral_symm]
  ring

theorem hasDerivAt_erfReal (w : ℝ) :
    HasDerivAt erfReal ((2 / √π) * rexp (-w ^ 2)) w := by
  unfold erfReal
  have hcont : Continuous fun t : ℝ => rexp (-t ^ 2) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 w) (hcont.stronglyMeasurableAtFilter volume (𝓝 w))
    hcont.continuousAt).const_mul (2 / √π)

theorem erfReal_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ erfReal w := by
  unfold erfReal
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..w, rexp (-t ^ 2) :=
    intervalIntegral.integral_nonneg hw fun t _ => (Real.exp_pos _).le
  positivity

theorem erfReal_le_one {w : ℝ} (hw : 0 ≤ w) : erfReal w ≤ 1 := by
  unfold erfReal
  have hint_Ioi : IntegrableOn (fun t : ℝ => rexp (-t ^ 2)) (Ioi (0 : ℝ)) volume := by
    have h := integrable_exp_neg_mul_sq zero_lt_one
    simpa using h.integrableOn
  have hle : ∫ t in (0 : ℝ)..w, rexp (-t ^ 2) ≤ √π / 2 := by
    rw [intervalIntegral.integral_of_le hw]
    calc ∫ t in Ioc (0 : ℝ) w, rexp (-t ^ 2)
        ≤ ∫ t in Ioi (0 : ℝ), rexp (-t ^ 2) :=
          setIntegral_mono_set hint_Ioi (ae_of_all _ fun _ => (Real.exp_pos _).le)
            (Eventually.of_forall fun t ht => ht.1)
      _ = √π / 2 := by
          have hg := integral_gaussian_Ioi 1
          simpa using hg
  calc (2 / √π) * ∫ t in (0 : ℝ)..w, rexp (-t ^ 2)
      ≤ (2 / √π) * (√π / 2) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp [(Real.sqrt_pos.mpr pi_pos).ne']

theorem one_sub_erfReal_le {w : ℝ} (hw : 0 < w) :
    1 - erfReal w ≤ rexp (-w ^ 2) / (w * √π) := by
  have hint_Ioi : IntegrableOn (fun t : ℝ => rexp (-t ^ 2)) (Ioi (0 : ℝ)) volume := by
    have h := integrable_exp_neg_mul_sq zero_lt_one
    simpa using h.integrableOn
  have hsplit : ∫ t in Ioi (0 : ℝ), rexp (-t ^ 2) =
      (∫ t in (0 : ℝ)..w, rexp (-t ^ 2)) + ∫ t in Ioi w, rexp (-t ^ 2) := by
    rw [intervalIntegral.integral_of_le hw.le]
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) w ∪ Ioi w := (Ioc_union_Ioi_eq_Ioi hw.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) w) (Ioi w) := Ioc_disjoint_Ioi le_rfl
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hint_Ioi.mono_set Ioc_subset_Ioi_self)
      (hint_Ioi.mono_set (Ioi_subset_Ioi hw.le))
  have htot : ∫ t in Ioi (0 : ℝ), rexp (-t ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  have htail_eq : 1 - erfReal w = (2 / √π) * ∫ t in Ioi w, rexp (-t ^ 2) := by
    unfold erfReal
    have hsp : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have h1 : ∫ t in Ioi w, rexp (-t ^ 2) = √π / 2 - ∫ t in (0 : ℝ)..w, rexp (-t ^ 2) := by
      linarith
    rw [h1]
    field_simp
  -- Evaluate `∫_{Ioi w} (t / w) exp(-t^2) = exp(-w^2) / (2 * w)`
  let g : ℝ → ℝ := fun t => -rexp (-t ^ 2) / (2 * w)
  have hcont_g : Continuous g := by unfold g; fun_prop
  have hderiv_g : ∀ t ∈ Ioi w, HasDerivAt g ((t / w) * rexp (-t ^ 2)) t := by
    intro t _
    unfold g
    have hd1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * t)) t := by
      have h2 := ((hasDerivAt_id t).pow 2).const_mul (-1 : ℝ)
      convert h2 using 1
      · funext x; simp
      · simp
    have hd2 := hd1.exp.neg.div_const (2 * w)
    convert hd2 using 1
    field_simp [hw.ne']
  have htend_g : Tendsto g atTop (𝓝 0) := by
    unfold g
    rw [show (0 : ℝ) = -0 / (2 * w) by simp]
    refine (Tendsto.neg ?_).div_const (2 * w)
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))
  have hmills_val : ∫ t in Ioi w, (t / w) * rexp (-t ^ 2) = rexp (-w ^ 2) / (2 * w) := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont_g.continuousWithinAt hderiv_g
      (fun t ht => by have : 0 < t := hw.trans ht; positivity) htend_g
    simpa [g, neg_div] using h
  have hmills_int : IntegrableOn (fun t : ℝ => (t / w) * rexp (-t ^ 2)) (Ioi w) volume :=
    Integrable.of_integral_ne_zero (by rw [hmills_val]; positivity)
  have htail_le : ∫ t in Ioi w, rexp (-t ^ 2) ≤ rexp (-w ^ 2) / (2 * w) := by
    rw [← hmills_val]
    refine setIntegral_mono_on (hint_Ioi.mono_set (Ioi_subset_Ioi hw.le)) hmills_int
      measurableSet_Ioi fun t ht => ?_
    have htw : 1 ≤ t / w := (one_le_div hw).mpr (mem_Ioi.mp ht).le
    calc rexp (-t ^ 2) = 1 * rexp (-t ^ 2) := (one_mul _).symm
      _ ≤ (t / w) * rexp (-t ^ 2) := mul_le_mul_of_nonneg_right htw (Real.exp_pos _).le
  rw [htail_eq]
  calc (2 / √π) * ∫ t in Ioi w, rexp (-t ^ 2)
      ≤ (2 / √π) * (rexp (-w ^ 2) / (2 * w)) :=
        mul_le_mul_of_nonneg_left htail_le (by positivity)
    _ = rexp (-w ^ 2) / (w * √π) := by field_simp [hw.ne', (Real.sqrt_pos.mpr pi_pos).ne']

/-- Odd double factorial `(2k + 1)!! = ∏_{j=0}^k (2j + 1)` over `ℝ`. -/
def oddDoubleFact (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k + 1), (2 * (j : ℝ) + 1)

theorem oddDoubleFact_zero : oddDoubleFact 0 = 1 := by simp [oddDoubleFact]

theorem oddDoubleFact_succ (k : ℕ) :
    oddDoubleFact (k + 1) = oddDoubleFact k * (2 * (k : ℝ) + 3) := by
  unfold oddDoubleFact
  rw [Finset.prod_range_succ]
  push_cast
  ring

theorem oddDoubleFact_pos (k : ℕ) : 0 < oddDoubleFact k := by
  unfold oddDoubleFact
  exact Finset.prod_pos fun j _ => by positivity

/-- Kummer–Dawson polynomial `Q_K(w) = ∑_{k=0}^K 2^k w^{2k+1} / (2k+1)!!` (`Lemma 2.2`). -/
noncomputable def dawsonPolyReal (K : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k * w ^ (2 * k + 1) / oddDoubleFact k

/-- Horner accumulator for `∑_{k=0}^{n-1} u^k / (2k+1)!! + (u^n / (2n+1)!!) * r`. -/
noncomputable def dawsonNear (n : ℕ) (u r : ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, u ^ k / oddDoubleFact k) + (u ^ n / oddDoubleFact n) * r

theorem dawsonNear_zero (u r : ℝ) : dawsonNear 0 u r = r := by
  simp [dawsonNear, oddDoubleFact_zero]

theorem dawsonNear_succ (n : ℕ) (u r : ℝ) :
    dawsonNear (n + 1) u r = dawsonNear n u (1 + u / (2 * (n : ℝ) + 3) * r) := by
  unfold dawsonNear
  rw [Finset.sum_range_succ, oddDoubleFact_succ, pow_succ]
  have h1 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h2 : oddDoubleFact n ≠ 0 := (oddDoubleFact_pos n).ne'
  field_simp
  ring

theorem dawsonPoly22Q_cast_eq (w : ℚ) :
    (w : ℝ) * (dawsonPoly22Q (2 * (w * w)) : ℝ) = dawsonPolyReal 22 (w : ℝ) := by
  have h : (dawsonPoly22Q (2 * (w * w)) : ℝ) = dawsonNear 22 (2 * (w : ℝ) ^ 2) 1 := by
    unfold dawsonPoly22Q
    iterate 22 rw [dawsonNear_succ]
    rw [dawsonNear_zero]
    push_cast
    ring
  rw [h, dawsonNear, mul_one, ← Finset.sum_range_succ, dawsonPolyReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← pow_mul, pow_succ']
  ring

theorem dawsonPoly22PlusQ_eq_near (u : ℚ) :
    (dawsonPoly22PlusQ u : ℝ) = dawsonNear 23 (u : ℝ) 2 := by
  unfold dawsonPoly22PlusQ
  iterate 23 rw [dawsonNear_succ]
  rw [dawsonNear_zero]
  push_cast
  ring

theorem dawsonPoly22PlusQ_cast_eq (w : ℚ) :
    (w : ℝ) * (dawsonPoly22PlusQ (2 * (w * w)) : ℝ) =
      dawsonPolyReal 22 (w : ℝ) +
        (2 : ℝ) ^ 24 * (w : ℝ) ^ 47 / oddDoubleFact 23 := by
  have h : (dawsonPoly22PlusQ (2 * (w * w)) : ℝ) = dawsonNear 23 (2 * (w : ℝ) ^ 2) 2 := by
    rw [dawsonPoly22PlusQ_eq_near]
    congr 1
    push_cast
    ring
  rw [h, dawsonNear, dawsonPolyReal, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, pow_succ']
    ring
  · rw [mul_pow, ← pow_mul]
    have hpow2 : (2 : ℝ) ^ 23 * 2 = (2 : ℝ) ^ 24 := by norm_num
    have hpoww : (w : ℝ) * ((w : ℝ) ^ (2 * 23)) = (w : ℝ) ^ 47 := by ring
    calc (w : ℝ) * ((2 : ℝ) ^ 23 * (w : ℝ) ^ (2 * 23) / oddDoubleFact 23 * 2)
        = ((2 : ℝ) ^ 23 * 2) * ((w : ℝ) * (w : ℝ) ^ (2 * 23)) / oddDoubleFact 23 := by ring
      _ = (2 : ℝ) ^ 24 * (w : ℝ) ^ 47 / oddDoubleFact 23 := by rw [hpow2, hpoww]

theorem hasDerivAt_neg_sq (t : ℝ) : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * t)) t := by
  have h2 := ((hasDerivAt_id t).pow 2).const_mul (-1 : ℝ)
  convert h2 using 1
  · funext x; simp
  · simp

/-- Exact telescoping derivative `(2.4)` of `F_K(x) = exp(-x²) Q_K(x)` (`Lemma 2.2(2)`). -/
theorem hasDerivAt_exp_neg_sq_mul_dawsonPolyReal (K : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => rexp (-x ^ 2) * dawsonPolyReal K x)
      (rexp (-t ^ 2) * (1 - (2 : ℝ) ^ (K + 1) * t ^ (2 * K + 2) / oddDoubleFact K)) t := by
  induction K generalizing t with
  | zero =>
    have heq : (fun x : ℝ => rexp (-x ^ 2) * dawsonPolyReal 0 x) =
        fun x : ℝ => rexp (-x ^ 2) * x := by
      funext x
      simp [dawsonPolyReal, oddDoubleFact_zero]
    rw [heq]
    have hd2 := (hasDerivAt_neg_sq t).exp.mul (hasDerivAt_id t)
    convert hd2 using 1
    · rfl
    · rw [oddDoubleFact_zero]
      simp
      ring
  | succ K ih =>
    have heq : (fun x : ℝ => rexp (-x ^ 2) * dawsonPolyReal (K + 1) x) =
        fun x : ℝ => rexp (-x ^ 2) * dawsonPolyReal K x +
          rexp (-x ^ 2) * ((2 : ℝ) ^ (K + 1) * x ^ (2 * K + 3) / oddDoubleFact (K + 1)) := by
      funext x
      unfold dawsonPolyReal
      rw [Finset.sum_range_succ, mul_add]
      have hk : 2 * (K + 1) + 1 = 2 * K + 3 := by omega
      rw [hk]
    rw [heq]
    have hd_exp : HasDerivAt (fun x : ℝ => rexp (-x ^ 2)) (-(2 * t) * rexp (-t ^ 2)) t := by
      simpa [mul_comm] using (hasDerivAt_neg_sq t).exp
    have hd_pow : HasDerivAt
        (fun x : ℝ => (2 : ℝ) ^ (K + 1) * x ^ (2 * K + 3) / oddDoubleFact (K + 1))
        ((2 : ℝ) ^ (K + 1) * ((2 * (K : ℝ) + 3) * t ^ (2 * K + 2)) / oddDoubleFact (K + 1)) t := by
      have hp := ((hasDerivAt_pow (2 * K + 3) t).const_mul ((2 : ℝ) ^ (K + 1))).div_const
        (oddDoubleFact (K + 1))
      convert hp using 1
      push_cast
      ring
    have hd_sum := (ih t).add (hd_exp.mul hd_pow)
    convert hd_sum using 1
    rw [oddDoubleFact_succ]
    have h1 : oddDoubleFact K ≠ 0 := (oddDoubleFact_pos K).ne'
    have h2 : 2 * (K : ℝ) + 3 ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ (K + 1 + 1) = 2 * (2 : ℝ) ^ (K + 1) := by rw [pow_succ']
    have hpowt : t ^ (2 * (K + 1) + 2) = t ^ (2 * K + 3) * t := by
      have : 2 * (K + 1) + 2 = (2 * K + 3) + 1 := by omega
      rw [this, pow_succ]
    rw [hpow2, hpowt]
    field_simp
    ring

/-- Kummer–Dawson lower bound `exp(-w²) Q_K(w) ≤ ∫_0^w exp(-t²) dt` (`(2.3)`, `Lemma 2.2(2)`). -/
theorem exp_neg_sq_mul_dawsonPolyReal_le_integral (K : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    rexp (-w ^ 2) * dawsonPolyReal K w ≤ ∫ t in (0 : ℝ)..w, rexp (-t ^ 2) := by
  have hcont : Continuous fun t : ℝ =>
      rexp (-t ^ 2) * (1 - (2 : ℝ) ^ (K + 1) * t ^ (2 * K + 2) / oddDoubleFact K) := by
    unfold oddDoubleFact
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_exp_neg_sq_mul_dawsonPolyReal K t)
    (hcont.intervalIntegrable 0 w)
  have hzero : dawsonPolyReal K 0 = 0 := by
    unfold dawsonPolyReal
    exact Finset.sum_eq_zero fun k _ => by simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]
  rw [hzero, mul_zero, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hw (hcont.intervalIntegrable 0 w)
    ((Continuous.intervalIntegrable (by fun_prop) 0 w)) fun t _ => ?_
  have hnn : 0 ≤ (2 : ℝ) ^ (K + 1) * t ^ (2 * K + 2) / oddDoubleFact K := by
    have heven : Even (2 * K + 2) := ⟨K + 1, by ring⟩
    have ht2 : 0 ≤ t ^ (2 * K + 2) := heven.pow_nonneg t
    have hod : 0 < oddDoubleFact K := oddDoubleFact_pos K
    positivity
  calc rexp (-t ^ 2) * (1 - (2 : ℝ) ^ (K + 1) * t ^ (2 * K + 2) / oddDoubleFact K)
      ≤ rexp (-t ^ 2) * 1 := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = rexp (-t ^ 2) := mul_one _

/-- Kummer–Dawson upper bound `∫_0^w exp(-t²) dt ≤ exp(-w²) Q_22^+(w)` when `0 ≤ w ≤ 3`
(`Lemma 2.2(2)`). -/
theorem integral_le_exp_neg_sq_mul_dawsonPolyPlus22 {w : ℝ} (hw0 : 0 ≤ w) (hw3 : w ≤ 3) :
    (∫ t in (0 : ℝ)..w, rexp (-t ^ 2)) ≤
      rexp (-w ^ 2) * (dawsonPolyReal 22 w + (2 : ℝ) ^ 24 * w ^ 47 / oddDoubleFact 23) := by
  let G : ℝ → ℝ := fun x =>
    rexp (-x ^ 2) * (dawsonPolyReal 22 x + (2 : ℝ) ^ 24 * x ^ 47 / oddDoubleFact 23)
  let G' : ℝ → ℝ := fun t =>
    rexp (-t ^ 2) * (1 + ((2 : ℝ) ^ 23 * t ^ 46 / oddDoubleFact 22) * (1 - 4 * t ^ 2 / 47))
  have hderiv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
    intro t
    have heq : G = fun x => rexp (-x ^ 2) * dawsonPolyReal 22 x +
        rexp (-x ^ 2) * ((2 : ℝ) ^ 24 * x ^ 47 / oddDoubleFact 23) := by
      funext x; dsimp [G]; ring
    rw [heq]
    have hd_exp : HasDerivAt (fun x : ℝ => rexp (-x ^ 2)) (-(2 * t) * rexp (-t ^ 2)) t := by
      simpa [mul_comm] using (hasDerivAt_neg_sq t).exp
    have hd_pow : HasDerivAt
        (fun x : ℝ => (2 : ℝ) ^ 24 * x ^ 47 / oddDoubleFact 23)
        ((2 : ℝ) ^ 24 * (47 * t ^ 46) / oddDoubleFact 23) t := by
      have hp := ((hasDerivAt_pow 47 t).const_mul ((2 : ℝ) ^ 24)).div_const (oddDoubleFact 23)
      convert hp using 1
    have hd_sum := (hasDerivAt_exp_neg_sq_mul_dawsonPolyReal 22 t).add (hd_exp.mul hd_pow)
    convert hd_sum using 1
    dsimp [G']
    have hod23 : oddDoubleFact 23 = oddDoubleFact 22 * 47 := by
      rw [oddDoubleFact_succ]
      norm_num
    rw [hod23]
    have h1 : oddDoubleFact 22 ≠ 0 := (oddDoubleFact_pos 22).ne'
    have hpowt : t ^ 47 = t ^ 46 * t := by rw [pow_succ]
    rw [hpowt]
    field_simp
    ring
  have hcont_G' : Continuous G' := by
    unfold G' oddDoubleFact
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hcont_G'.intervalIntegrable 0 w)
  have hG0 : G 0 = 0 := by
    dsimp [G]
    have hzero : dawsonPolyReal 22 0 = 0 := by
      unfold dawsonPolyReal
      exact Finset.sum_eq_zero fun k _ => by simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]
    simp [hzero]
  rw [hG0, sub_zero] at hftc
  change (∫ t in (0 : ℝ)..w, rexp (-t ^ 2)) ≤ G w
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hw0
    (Continuous.intervalIntegrable (by fun_prop) 0 w)
    (hcont_G'.intervalIntegrable 0 w) fun t ht => ?_
  dsimp [G']
  have ht3 : t ≤ 3 := ht.2.trans hw3
  have ht0 : 0 ≤ t := ht.1
  have ht2 : 4 * t ^ 2 / 47 ≤ 1 := by
    have : t ^ 2 ≤ 9 := by nlinarith
    linarith
  have hnn1 : 0 ≤ (2 : ℝ) ^ 23 * t ^ 46 / oddDoubleFact 22 := by
    have hod : 0 < oddDoubleFact 22 := oddDoubleFact_pos 22
    positivity
  have hnn2 : 0 ≤ ((2 : ℝ) ^ 23 * t ^ 46 / oddDoubleFact 22) * (1 - 4 * t ^ 2 / 47) :=
    mul_nonneg hnn1 (by linarith)
  calc rexp (-t ^ 2) = rexp (-t ^ 2) * 1 := (mul_one _).symm
    _ ≤ rexp (-t ^ 2) * (1 + ((2 : ℝ) ^ 23 * t ^ 46 / oddDoubleFact 22) * (1 - 4 * t ^ 2 / 47)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

theorem erfLoPosQ_sound {w : ℚ} (hw : 0 ≤ w) :
    (erfLoPosQ w : ℝ) ≤ erfReal (w : ℝ) := by
  have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  unfold erfLoPosQ
  split_ifs with hw0 hw3
  · have hw_eq : w = 0 := le_antisymm hw0 hw
    subst hw_eq
    simp [erfReal_zero]
  · have hw_pos : 0 < w := not_le.mp hw0
    have hwR_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
    push_cast
    refine max_le (erfReal_nonneg hwR) (min_le_of_right_le ?_)
    have hcast : (w : ℝ) * (dawsonPoly22Q (2 * (w * w)) : ℝ) = dawsonPolyReal 22 (w : ℝ) := by
      simpa using dawsonPoly22Q_cast_eq w
    rw [hcast]
    have hpi_hi := qSqrtPi_bounds.2
    have h2pi : (2 : ℝ) / (qSqrtPiHi : ℝ) ≤ 2 / √π :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr pi_pos) hpi_hi.le
    have hexp_lo := expNegLoQ_sound (mul_self_nonneg w)
    have hexp_nn := expNegLoQ_nonneg (mul_self_nonneg w)
    have hdaw_nn : 0 ≤ dawsonPolyReal 22 (w : ℝ) := by
      unfold dawsonPolyReal
      refine Finset.sum_nonneg fun k _ => ?_
      have hod := oddDoubleFact_pos k
      positivity
    have hkummer := exp_neg_sq_mul_dawsonPolyReal_le_integral 22 hwR
    have hexp_eq : rexp (-((w * w : ℚ) : ℝ)) = rexp (-(w : ℝ) ^ 2) := by
      congr 1; push_cast; ring
    calc (2 / (qSqrtPiHi : ℝ)) * (expNegLoQ (w * w) : ℝ) * dawsonPolyReal 22 (w : ℝ)
        ≤ (2 / √π) * rexp (-((w * w : ℚ) : ℝ)) * dawsonPolyReal 22 (w : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hdaw_nn
          exact mul_le_mul h2pi hexp_lo hexp_nn (by positivity)
      _ = (2 / √π) * (rexp (-(w : ℝ) ^ 2) * dawsonPolyReal 22 (w : ℝ)) := by
          rw [hexp_eq]; ring
      _ ≤ (2 / √π) * ∫ t in (0 : ℝ)..(w : ℝ), rexp (-t ^ 2) :=
          mul_le_mul_of_nonneg_left hkummer (by positivity)
      _ = erfReal (w : ℝ) := rfl
  · have hw_pos : 0 < w := not_le.mp hw0
    have hwR_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
    push_cast
    refine max_le (erfReal_nonneg hwR) ?_
    have hmills := one_sub_erfReal_le hwR_pos
    have hpi_lo := qSqrtPi_bounds.1
    have hpi_lo_pos : (0 : ℝ) < (qSqrtPiLo : ℝ) := by unfold qSqrtPiLo; norm_num
    have hexp_hi := expNegHiQ_sound (mul_self_nonneg w)
    have hfrac : rexp (-(w : ℝ) ^ 2) / ((w : ℝ) * √π) ≤
        (expNegHiQ (w * w) : ℝ) / ((w : ℝ) * (qSqrtPiLo : ℝ)) := by
      have heq : rexp (-(w : ℝ) ^ 2) = rexp (-((w * w : ℚ) : ℝ)) := by
        congr 1; push_cast; ring
      rw [heq]
      exact div_le_div₀ (expNegHiQ_pos (mul_self_nonneg w)).le hexp_hi
        (mul_pos hwR_pos hpi_lo_pos) (mul_le_mul_of_nonneg_left hpi_lo.le hwR)
    linarith

theorem erfHiPosQ_sound {w : ℚ} (hw : 0 ≤ w) :
    erfReal (w : ℝ) ≤ (erfHiPosQ w : ℝ) := by
  have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  unfold erfHiPosQ
  split_ifs with hw0 hw3
  · have hw_eq : w = 0 := le_antisymm hw0 hw
    subst hw_eq
    simp [erfReal_zero]
  · have hw3R : (w : ℝ) ≤ 3 := by exact_mod_cast hw3.le
    push_cast
    refine le_min (erfReal_le_one hwR) ?_
    have hcast : (w : ℝ) * (dawsonPoly22PlusQ (2 * (w * w)) : ℝ) =
        dawsonPolyReal 22 (w : ℝ) + (2 : ℝ) ^ 24 * (w : ℝ) ^ 47 / oddDoubleFact 23 := by
      simpa using dawsonPoly22PlusQ_cast_eq w
    rw [hcast]
    have hpi_lo := qSqrtPi_bounds.1
    have hpi_lo_pos : (0 : ℝ) < (qSqrtPiLo : ℝ) := by unfold qSqrtPiLo; norm_num
    have h2pi : 2 / √π ≤ (2 : ℝ) / (qSqrtPiLo : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hpi_lo_pos hpi_lo.le
    have hexp_hi := expNegHiQ_sound (mul_self_nonneg w)
    have hdaw_nn : 0 ≤ dawsonPolyReal 22 (w : ℝ) +
        (2 : ℝ) ^ 24 * (w : ℝ) ^ 47 / oddDoubleFact 23 := by
      refine add_nonneg ?_ ?_
      · unfold dawsonPolyReal
        refine Finset.sum_nonneg fun k _ => ?_
        have hod := oddDoubleFact_pos k
        positivity
      · have hod := oddDoubleFact_pos 23
        positivity
    have hkummer := integral_le_exp_neg_sq_mul_dawsonPolyPlus22 hwR hw3R
    have hexp_eq : rexp (-(w : ℝ) ^ 2) = rexp (-((w * w : ℚ) : ℝ)) := by
      congr 1; push_cast; ring
    calc erfReal (w : ℝ)
        = (2 / √π) * ∫ t in (0 : ℝ)..(w : ℝ), rexp (-t ^ 2) := rfl
      _ ≤ (2 / √π) * (rexp (-(w : ℝ) ^ 2) *
            (dawsonPolyReal 22 (w : ℝ) + (2 : ℝ) ^ 24 * (w : ℝ) ^ 47 / oddDoubleFact 23)) :=
          mul_le_mul_of_nonneg_left hkummer (by positivity)
      _ = ((2 / √π) * rexp (-((w * w : ℚ) : ℝ))) *
            (dawsonPolyReal 22 (w : ℝ) + (2 : ℝ) ^ 24 * (w : ℝ) ^ 47 / oddDoubleFact 23) := by
          rw [hexp_eq]; ring
      _ ≤ ((2 / (qSqrtPiLo : ℝ)) * (expNegHiQ (w * w) : ℝ)) *
            (dawsonPolyReal 22 (w : ℝ) + (2 : ℝ) ^ 24 * (w : ℝ) ^ 47 / oddDoubleFact 23) := by
          refine mul_le_mul_of_nonneg_right ?_ hdaw_nn
          exact mul_le_mul h2pi hexp_hi (Real.exp_pos _).le (by positivity)
  · push_cast
    exact erfReal_le_one hwR

theorem erfLoQ_sound (w : ℚ) : (erfLoQ w : ℝ) ≤ erfReal (w : ℝ) := by
  unfold erfLoQ
  split_ifs with hw
  · exact erfLoPosQ_sound hw
  · have hnw : 0 ≤ -w := by linarith
    push_cast
    have h := erfHiPosQ_sound hnw
    have hneg : ((-w : ℚ) : ℝ) = -(w : ℝ) := by push_cast; ring
    rw [hneg, erfReal_neg] at h
    linarith

theorem erfHiQ_sound (w : ℚ) : erfReal (w : ℝ) ≤ (erfHiQ w : ℝ) := by
  unfold erfHiQ
  split_ifs with hw
  · exact erfHiPosQ_sound hw
  · have hnw : 0 ≤ -w := by linarith
    push_cast
    have h := erfLoPosQ_sound hnw
    have hneg : ((-w : ℚ) : ℝ) = -(w : ℝ) := by push_cast; ring
    rw [hneg, erfReal_neg] at h
    linarith

theorem monotone_erfReal : Monotone erfReal := by
  refine monotone_of_deriv_nonneg (fun w => (hasDerivAt_erfReal w).differentiableAt) fun w => ?_
  rw [(hasDerivAt_erfReal w).deriv]
  positivity

/-! ### 3.3. `G_raw`, Cell Monotonicity, and Mills Geometric Tail (`Lemma 2.1`, `(2.1)–(2.2)`) -/

/-- Centered 1D Gaussian density `φ_s(u) = (s √(2π))⁻¹ exp(-u² / (2s²))` (`(1.3)`). -/
noncomputable def gaussianPDF (s u : ℝ) : ℝ :=
  (s * √(2 * π))⁻¹ * rexp (-u ^ 2 / (2 * s ^ 2))

theorem gaussianPDF_eq_heatKernel1D {s : ℝ} (hs : 0 < s) (u : ℝ) :
    gaussianPDF s u = heatKernel1D (s ^ 2 / 2) u := by
  unfold gaussianPDF heatKernel1D
  have e1 : 4 * π * (s ^ 2 / 2) = (s * √(2 * π)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have e2 : ((s * √(2 * π)) ^ 2) ^ (-(1 / 2 : ℝ)) = (s * √(2 * π))⁻¹ := by
    have hexp : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
    rw [← Real.rpow_natCast (s * √(2 * π)) 2, ← Real.rpow_mul (by positivity),
      hexp, Real.rpow_neg_one]
  rw [e1, e2]
  congr 1
  congr 1
  ring

theorem gaussianPDF_pos {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 < gaussianPDF s u := by
  rw [gaussianPDF_eq_heatKernel1D hs]
  exact heatKernel1D_pos (by positivity) u

theorem gaussianPDF_nonneg {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 ≤ gaussianPDF s u :=
  (gaussianPDF_pos hs u).le

theorem gaussianPDF_neg (s u : ℝ) : gaussianPDF s (-u) = gaussianPDF s u := by
  unfold gaussianPDF
  simp [even_two.neg_pow]

theorem integral_gaussianPDF {s : ℝ} (hs : 0 < s) : ∫ u : ℝ, gaussianPDF s u = 1 := by
  simp_rw [gaussianPDF_eq_heatKernel1D hs]
  exact integral_heatKernel1D (by positivity)

/-- Standard normal cumulative distribution `Φ(z) = (1 + erf(z / √2)) / 2` (`§1.1`). -/
noncomputable def gaussianCDF (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + erfReal (z / √2))

theorem gaussianCDF_neg (z : ℝ) : gaussianCDF (-z) = 1 - gaussianCDF z := by
  unfold gaussianCDF
  rw [neg_div, erfReal_neg]
  ring

theorem gaussianCDF_le_one (z : ℝ) : gaussianCDF z ≤ 1 := by
  unfold gaussianCDF
  by_cases hz : 0 ≤ z
  · have h := erfReal_le_one (div_nonneg hz (Real.sqrt_nonneg 2))
    linarith
  · have h := erfReal_nonneg (div_nonneg (by linarith : 0 ≤ -z) (Real.sqrt_nonneg 2))
    rw [neg_div, erfReal_neg] at h
    linarith

theorem hasDerivAt_gaussianCDF (z : ℝ) :
    HasDerivAt gaussianCDF (gaussianPDF 1 z) z := by
  have hg : HasDerivAt (fun x : ℝ => x / √2) (1 / √2) z := by
    simpa [one_div] using (hasDerivAt_id z).div_const √2
  have hd : HasDerivAt (fun x : ℝ => erfReal (x / √2))
      ((2 / √π) * rexp (-(z / √2) ^ 2) * (1 / √2)) z := by
    change HasDerivAt (erfReal ∘ fun x : ℝ => x / √2) _ z
    exact (hasDerivAt_erfReal (z / √2)).comp z hg
  unfold gaussianCDF gaussianPDF
  have hd2 := (hd.const_add 1).const_mul (1 / 2 : ℝ)
  convert hd2 using 1
  have hs2 : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two π
  have hsq2 : (z / √2) ^ 2 = z ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  rw [hs2, hsq2]
  have h1 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h2 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  field_simp

theorem phiLoQ_sound (z : ℚ) : (phiLoQ z : ℝ) ≤ gaussianCDF (z : ℝ) := by
  unfold phiLoQ gaussianCDF
  have hs2_lo := qSqrt2_bounds.1
  have hs2_hi := qSqrt2_bounds.2
  have hs2_lo_pos : (0 : ℝ) < (qSqrt2Lo : ℝ) := by unfold qSqrt2Lo; norm_num
  split_ifs with hz
  · have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    push_cast
    have hw_le : (z : ℝ) / (qSqrt2Hi : ℝ) ≤ (z : ℝ) / √2 :=
      div_le_div_of_nonneg_left hzR (Real.sqrt_pos.mpr zero_lt_two) hs2_hi.le
    have herf : (erfLoQ (z / qSqrt2Hi) : ℝ) ≤ erfReal (z / √2) := by
      refine le_trans (erfLoQ_sound _) ?_
      push_cast
      exact monotone_erfReal hw_le
    linarith
  · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hz).le
    push_cast
    have hw_le : (z : ℝ) / (qSqrt2Lo : ℝ) ≤ (z : ℝ) / √2 := by
      have hpos : (-(z : ℝ)) / √2 ≤ (-(z : ℝ)) / (qSqrt2Lo : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hs2_lo_pos hs2_lo.le
      rw [neg_div, neg_div] at hpos
      linarith
    have herf : (erfLoQ (z / qSqrt2Lo) : ℝ) ≤ erfReal (z / √2) := by
      refine le_trans (erfLoQ_sound _) ?_
      push_cast
      exact monotone_erfReal hw_le
    linarith

theorem phiHiQ_sound (z : ℚ) : gaussianCDF (z : ℝ) ≤ (phiHiQ z : ℝ) := by
  unfold phiHiQ gaussianCDF
  have hs2_lo := qSqrt2_bounds.1
  have hs2_hi := qSqrt2_bounds.2
  have hs2_lo_pos : (0 : ℝ) < (qSqrt2Lo : ℝ) := by unfold qSqrt2Lo; norm_num
  split_ifs with hz
  · have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    push_cast
    have hw_le : (z : ℝ) / √2 ≤ (z : ℝ) / (qSqrt2Lo : ℝ) :=
      div_le_div_of_nonneg_left hzR hs2_lo_pos hs2_lo.le
    have herf : erfReal (z / √2) ≤ (erfHiQ (z / qSqrt2Lo) : ℝ) := by
      refine le_trans ?_ (erfHiQ_sound _)
      push_cast
      exact monotone_erfReal hw_le
    linarith
  · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hz).le
    push_cast
    have hw_le : (z : ℝ) / √2 ≤ (z : ℝ) / (qSqrt2Hi : ℝ) := by
      have hpos : (-(z : ℝ)) / (qSqrt2Hi : ℝ) ≤ (-(z : ℝ)) / √2 :=
        div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr zero_lt_two) hs2_hi.le
      rw [neg_div, neg_div] at hpos
      linarith
    have herf : erfReal (z / √2) ≤ (erfHiQ (z / qSqrt2Hi) : ℝ) := by
      refine le_trans ?_ (erfHiQ_sound _)
      push_cast
      exact monotone_erfReal hw_le
    linarith

theorem phiSLoQ_sound {d s : ℚ} (hd : 0 ≤ d) (hs : 0 < s) {u : ℝ} (hu : |u| ≤ (d : ℝ)) :
    (phiSLoQ d s : ℝ) ≤ gaussianPDF (s : ℝ) u := by
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold phiSLoQ gaussianPDF
  push_cast
  have hy_nn : (0 : ℚ) ≤ (1 / 2) * (d / s) * (d / s) := by positivity
  have hexp_lo := expNegLoQ_sound hy_nn
  have hexp_nn := expNegLoQ_nonneg hy_nn
  have hexp_u : rexp (-(((1 / 2) * (d / s) * (d / s) : ℚ) : ℝ)) ≤
      rexp (-u ^ 2 / (2 * (s : ℝ) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have hu2 : u ^ 2 ≤ (d : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu 2
    have hdiv := div_le_div_of_nonneg_right hu2 (by positivity : 0 ≤ 2 * (s : ℝ) ^ 2)
    have hrew : -(1 / 2 : ℝ) * ((d : ℝ) / (s : ℝ)) * ((d : ℝ) / (s : ℝ)) =
        -(d : ℝ) ^ 2 / (2 * (s : ℝ) ^ 2) := by
      field_simp [hsR.ne']
    rw [show -((1 / 2 : ℝ) * ((d : ℝ) / (s : ℝ)) * ((d : ℝ) / (s : ℝ))) =
        -(1 / 2 : ℝ) * ((d : ℝ) / (s : ℝ)) * ((d : ℝ) / (s : ℝ)) by ring, hrew]
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv
  have hs2_hi := qSqrt2_bounds.2
  have hpi_hi := qSqrtPi_bounds.2
  have hden : (s : ℝ) * √(2 * π) ≤ (s : ℝ) * (qSqrt2Hi : ℝ) * (qSqrtPiHi : ℝ) := by
    rw [Real.sqrt_mul zero_le_two π, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hsR.le
    exact mul_le_mul hs2_hi.le hpi_hi.le (Real.sqrt_nonneg π) (by linarith [Real.sqrt_nonneg 2])
  rw [← div_eq_inv_mul]
  exact div_le_div₀ (Real.exp_pos _).le (hexp_lo.trans hexp_u)
    (mul_pos hsR (Real.sqrt_pos.mpr (by positivity))) hden

/-- Periodic gap union `⋃_{k ∈ ℤ} (kP - 1, kP + 1)` (`(1.11)`). -/
def periodicGapSet (P : ℝ) : Set ℝ :=
  ⋃ k : ℤ, Ioo ((k : ℝ) * P - 1) ((k : ℝ) * P + 1)

/-- Complement indicator `1_{ℝ \ ⋃_{k ∈ ℤ} (kP - 1, kP + 1)}` (`(1.11)`). -/
noncomputable def gapCompIndicator (P y : ℝ) : ℝ :=
  (periodicGapSet P)ᶜ.indicator (fun _ => 1) y

/-- Raw gap-plus-atom Gaussian convolution `G_raw(x, s) = (g_{raw, P, m} * φ_s)(x)` (`(1.12)`). -/
noncomputable def G_raw (P m x s : ℝ) : ℝ :=
  (∫ y : ℝ, gapCompIndicator P y * gaussianPDF s (x - y)) +
    m * ∑' k : ℤ, gaussianPDF s (x - (k : ℝ) * P)

/-- Single-gap Gaussian integral `D_k(x; s) = Φ((kP + 1 - x)/s) - Φ((kP - 1 - x)/s)` (`(2.1)`). -/
noncomputable def gapBlockIntegral (P s : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  gaussianCDF (((k : ℝ) * P + 1 - x) / s) - gaussianCDF (((k : ℝ) * P - 1 - x) / s)

theorem hasDerivAt_gaussianCDF_affine (a s x : ℝ) :
    HasDerivAt (fun u : ℝ => gaussianCDF ((a - u) / s))
      (gaussianPDF 1 ((a - x) / s) * (-1 / s)) x := by
  have h1 : HasDerivAt (fun u : ℝ => (a - u) / s) (-1 / s) x :=
    ((hasDerivAt_id' x).const_sub a).div_const s
  change HasDerivAt (gaussianCDF ∘ fun u : ℝ => (a - u) / s) _ x
  exact (hasDerivAt_gaussianCDF ((a - x) / s)).comp x h1

theorem integral_Ioo_gaussianPDF_eq_gapBlockIntegral {P s : ℝ} (hs : 0 < s) (k : ℤ) (x : ℝ) :
    (∫ y in Ioo ((k : ℝ) * P - 1) ((k : ℝ) * P + 1), gaussianPDF s (x - y)) =
      gapBlockIntegral P s k x := by
  have hab : (k : ℝ) * P - 1 ≤ (k : ℝ) * P + 1 := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun y => -gaussianCDF ((x - y) / s)
  have hderiv : ∀ y : ℝ, HasDerivAt F (gaussianPDF s (x - y)) y := by
    intro y
    have hd2 := (hasDerivAt_gaussianCDF_affine x s y).neg
    convert hd2 using 1
    unfold gaussianPDF
    have hrt : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne'
    field_simp [hs.ne', hrt]
  have hcont : Continuous fun y : ℝ => gaussianPDF s (x - y) := by
    unfold gaussianPDF
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (k : ℝ) * P - 1) (b := (k : ℝ) * P + 1)
    (fun y _ => hderiv y) (hcont.intervalIntegrable _ _)
  rw [hftc]
  dsimp [F]
  unfold gapBlockIntegral
  have e1 : (x - ((k : ℝ) * P + 1)) / s = -(((k : ℝ) * P + 1 - x) / s) := by ring
  have e2 : (x - ((k : ℝ) * P - 1)) / s = -(((k : ℝ) * P - 1 - x) / s) := by ring
  rw [e1, e2, gaussianCDF_neg, gaussianCDF_neg]
  ring

theorem gapBlockIntegral_nonneg {P s : ℝ} (hs : 0 < s) (k : ℤ) (x : ℝ) :
    0 ≤ gapBlockIntegral P s k x := by
  rw [← integral_Ioo_gaussianPDF_eq_gapBlockIntegral hs k x]
  exact setIntegral_nonneg measurableSet_Ioo fun y _ => gaussianPDF_nonneg hs (x - y)

theorem hasDerivAt_gapBlockIntegral (P s : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (gapBlockIntegral P s k)
      ((1 / s) * (gaussianPDF 1 (((k : ℝ) * P - 1 - x) / s) -
        gaussianPDF 1 (((k : ℝ) * P + 1 - x) / s))) x := by
  unfold gapBlockIntegral
  have hd1 := hasDerivAt_gaussianCDF_affine ((k : ℝ) * P + 1) s x
  have hd2 := hasDerivAt_gaussianCDF_affine ((k : ℝ) * P - 1) s x
  convert hd1.sub hd2 using 1
  ring

theorem gapBlockIntegral_zero_antitoneOn {P s : ℝ} (hs : 0 < s) :
    AntitoneOn (gapBlockIntegral P s 0) (Icc (0 : ℝ) 1) := by
  have hdf := hasDerivAt_gapBlockIntegral P s 0
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun x => (hdf x).continuousAt).continuousOn
    (fun x _ => (hdf x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hdf x).deriv]
  simp only [Int.cast_zero, zero_mul, zero_add, zero_sub]
  have hx0 : 0 ≤ x := (interior_subset hx).1
  have hpdf_le : gaussianPDF 1 ((-1 - x) / s) ≤ gaussianPDF 1 ((1 - x) / s) := by
    unfold gaussianPDF
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : ((1 - x) / s) ^ 2 ≤ ((-1 - x) / s) ^ 2 := by
      rw [div_pow, div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2 * 1 ^ 2)
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hpdf_le)

theorem gapBlockIntegral_pos_monotoneOn {P s : ℝ} (hP : 2 < P) (hs : 0 < s) {k : ℤ} (hk : 1 ≤ k) :
    MonotoneOn (gapBlockIntegral P s k) (Icc (0 : ℝ) 1) := by
  have hdf := hasDerivAt_gapBlockIntegral P s k
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun x => (hdf x).continuousAt).continuousOn
    (fun x _ => (hdf x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hdf x).deriv]
  have hx1 : x ≤ 1 := (interior_subset hx).2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPx : 0 ≤ (k : ℝ) * P - x := by nlinarith
  have hpdf_le : gaussianPDF 1 (((k : ℝ) * P + 1 - x) / s) ≤
      gaussianPDF 1 (((k : ℝ) * P - 1 - x) / s) := by
    unfold gaussianPDF
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : (((k : ℝ) * P - 1 - x) / s) ^ 2 ≤ (((k : ℝ) * P + 1 - x) / s) ^ 2 := by
      rw [div_pow, div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2 * 1 ^ 2)
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hpdf_le)

theorem gapBlockIntegral_neg_antitoneOn {P s : ℝ} (hP : 2 < P) (hs : 0 < s) {k : ℤ} (hk : 1 ≤ k) :
    AntitoneOn (gapBlockIntegral P s (-k)) (Icc (0 : ℝ) 1) := by
  have hdf := hasDerivAt_gapBlockIntegral P s (-k)
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun x => (hdf x).continuousAt).continuousOn
    (fun x _ => (hdf x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hdf x).deriv]
  have hx0 : 0 ≤ x := (interior_subset hx).1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPx : ((-k : ℤ) : ℝ) * P - x ≤ 0 := by
    push_cast
    nlinarith
  have hpdf_le : gaussianPDF 1 ((((-k : ℤ) : ℝ) * P - 1 - x) / s) ≤
      gaussianPDF 1 ((((-k : ℤ) : ℝ) * P + 1 - x) / s) := by
    unfold gaussianPDF
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : ((((-k : ℤ) : ℝ) * P + 1 - x) / s) ^ 2 ≤
        ((((-k : ℤ) : ℝ) * P - 1 - x) / s) ^ 2 := by
      rw [div_pow, div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2 * 1 ^ 2)
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hpdf_le)

theorem one_sub_gaussianCDF_le_mills {z : ℝ} (hz : 0 < z) :
    1 - gaussianCDF z ≤ rexp (-z ^ 2 / 2) / (z * √(2 * π)) := by
  unfold gaussianCDF
  have hw : 0 < z / √2 := div_pos hz (Real.sqrt_pos.mpr zero_lt_two)
  have hm := one_sub_erfReal_le hw
  have hrew : (1 / 2 : ℝ) * (rexp (-(z / √2) ^ 2) / ((z / √2) * √π)) =
      rexp (-z ^ 2 / 2) / (z * √(2 * π)) := by
    have hsq : -(z / √2) ^ 2 = -z ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two, neg_div]
    rw [hsq, Real.sqrt_mul zero_le_two π]
    have h1 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    field_simp [hz.ne']
    exact Real.sq_sqrt zero_le_two
  linarith

/-- **Lemma 2.1 (`cellLowerBoundQ_le_G_raw`):** On any rational subinterval `[x0, x1] ⊆ [0, 1]`
with `P > 2`, `m ≥ 0`, `s > 0`, the pure-`ℚ` enclosure `cellLowerBoundQ x0 x1 s P m` is a rigorous
lower bound for `G_raw P m x s` for every `x ∈ [x0, x1]`. -/
theorem cellLowerBoundQ_le_G_raw {x0 x1 s P m : ℚ}
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx1 : x1 ≤ 1)
    (hs : 0 < s) (hP : 2 < P) (hm : 0 ≤ m)
    {x : ℝ} (hx : x ∈ Icc (x0 : ℝ) (x1 : ℝ)) :
    (cellLowerBoundQ x0 x1 s P m : ℝ) ≤ G_raw (P : ℝ) (m : ℝ) x (s : ℝ) := by
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hPR : (2 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx0R : (0 : ℝ) ≤ (x0 : ℝ) := by exact_mod_cast hx0
  have hx01R : (x0 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hx01
  have hx1R : (x1 : ℝ) ≤ 1 := by exact_mod_cast hx1
  have hx_I01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx0R.trans hx.1, hx.2.trans hx1R⟩
  have hx0_I01 : (x0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hx0R, hx01R.trans hx1R⟩
  have hx1_I01 : (x1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hx0R.trans hx01R, hx1R⟩
  -- Part A: Gap integral lower bound `1 - d0Hi - d1Hi - dm1Hi - tailHi ≤ ∫ gapCompIndicator * φ_s`
  have hpdf_int : Integrable fun y : ℝ => gaussianPDF (s : ℝ) (x - y) :=
    Integrable.of_integral_ne_zero (by
      rw [integral_sub_left_eq_self (gaussianPDF (s : ℝ)) volume x, integral_gaussianPDF hsR]
      norm_num)
  have hgap_meas : MeasurableSet (periodicGapSet (P : ℝ)) :=
    MeasurableSet.iUnion fun _ => measurableSet_Ioo
  have hgap_split : (∫ y : ℝ, gapCompIndicator (P : ℝ) y * gaussianPDF (s : ℝ) (x - y)) =
      1 - ∫ y in periodicGapSet (P : ℝ), gaussianPDF (s : ℝ) (x - y) := by
    have hind : (fun y : ℝ => gapCompIndicator (P : ℝ) y * gaussianPDF (s : ℝ) (x - y)) =
        (periodicGapSet (P : ℝ))ᶜ.indicator (fun y => gaussianPDF (s : ℝ) (x - y)) := by
      funext y
      by_cases hy : y ∈ (periodicGapSet (P : ℝ))ᶜ <;> simp [gapCompIndicator, hy]
    rw [hind, integral_indicator hgap_meas.compl]
    have htot := integral_add_compl hgap_meas hpdf_int
    have h1 : ∫ y : ℝ, gaussianPDF (s : ℝ) (x - y) = 1 := by
      rw [integral_sub_left_eq_self (gaussianPDF (s : ℝ)) volume x, integral_gaussianPDF hsR]
    linarith
  -- Upper bound on `∫_{periodicGapSet P} φ_s(x - y)` via countable subadditivity over `k ∈ {-1, 0, 1}` and `j : ℕ` (`k = ±(j + 2)`)
  set z2Q : ℚ := (2 * P - 2) / s
  have hz2Q_pos : 0 < z2Q := div_pos (by linarith) hs
  have hz2R_pos : (0 : ℝ) < (z2Q : ℝ) := by exact_mod_cast hz2Q_pos
  set rExp : ℝ := rexp (-((P : ℝ) / (s : ℝ)) * (z2Q : ℝ))
  have hrExp_pos : 0 < rExp := Real.exp_pos _
  have hrExp_lt1 : rExp < 1 := by
    dsimp [rExp]
    rw [Real.exp_lt_one_iff]
    have : 0 < ((P : ℝ) / (s : ℝ)) * (z2Q : ℝ) := by positivity
    linarith
  have htail_pair : ∀ j : ℕ,
      gapBlockIntegral (P : ℝ) (s : ℝ) ((j : ℤ) + 2) x +
        gapBlockIntegral (P : ℝ) (s : ℝ) (-((j : ℤ) + 2)) x ≤
        (2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π))) * rExp ^ j := by
    intro j
    set zj : ℝ := (((j : ℝ) + 2) * (P : ℝ) - 2) / (s : ℝ)
    have hzj_eq : zj = (z2Q : ℝ) + (j : ℝ) * ((P : ℝ) / (s : ℝ)) := by
      dsimp [zj, z2Q]
      push_cast
      field_simp [hsR.ne']
      ring
    have hzj_ge : (z2Q : ℝ) ≤ zj := by
      rw [hzj_eq]
      have : 0 ≤ (j : ℝ) * ((P : ℝ) / (s : ℝ)) := by positivity
      linarith
    have hzj_pos : 0 < zj := hz2R_pos.trans_le hzj_ge
    -- Bound `D_{j+2}(x) ≤ 1 - Φ(zj)` and `D_{-(j+2)}(x) ≤ 1 - Φ(zj)`
    have hmon_cdf : Monotone gaussianCDF :=
      monotone_of_deriv_nonneg (fun w => (hasDerivAt_gaussianCDF w).differentiableAt) fun w => by
        rw [(hasDerivAt_gaussianCDF w).deriv]
        exact gaussianPDF_nonneg zero_lt_one w
    have hD_pos : gapBlockIntegral (P : ℝ) (s : ℝ) ((j : ℤ) + 2) x ≤ 1 - gaussianCDF zj := by
      unfold gapBlockIntegral
      have h1 := gaussianCDF_le_one (((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) + 1 - x) / (s : ℝ))
      have h2 : zj ≤ (((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) - 1 - x) / (s : ℝ)) := by
        dsimp [zj]
        refine div_le_div_of_nonneg_right ?_ hsR.le
        push_cast
        linarith [hx_I01.2]
      have h3 := hmon_cdf h2
      linarith
    have hD_neg : gapBlockIntegral (P : ℝ) (s : ℝ) (-((j : ℤ) + 2)) x ≤ 1 - gaussianCDF zj := by
      unfold gapBlockIntegral
      have e1 : (((-((j : ℤ) + 2) : ℤ) : ℝ) * (P : ℝ) + 1 - x) / (s : ℝ) =
          -(((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) - 1 + x) / (s : ℝ)) := by push_cast; ring
      have e2 : (((-((j : ℤ) + 2) : ℤ) : ℝ) * (P : ℝ) - 1 - x) / (s : ℝ) =
          -(((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) + 1 + x) / (s : ℝ)) := by push_cast; ring
      rw [e1, e2, gaussianCDF_neg, gaussianCDF_neg]
      have h1 := gaussianCDF_le_one (((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) + 1 + x) / (s : ℝ))
      have h2 : zj ≤ (((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) - 1 + x) / (s : ℝ)) := by
        dsimp [zj]
        refine div_le_div_of_nonneg_right ?_ hsR.le
        push_cast
        linarith [hx_I01.1]
      have h3 := hmon_cdf h2
      linarith
    have hmills_j := one_sub_gaussianCDF_le_mills hzj_pos
    have hexp_j : rexp (-zj ^ 2 / 2) ≤ rexp (-(z2Q : ℝ) ^ 2 / 2) * rExp ^ j := by
      dsimp [rExp]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hzj_eq]
      have hnn : 0 ≤ ((j : ℝ) * ((P : ℝ) / (s : ℝ))) ^ 2 / 2 := by positivity
      linarith [show -((z2Q : ℝ) + (j : ℝ) * ((P : ℝ) / (s : ℝ))) ^ 2 / 2 =
        -(z2Q : ℝ) ^ 2 / 2 + (-(j : ℝ) * (((P : ℝ) / (s : ℝ)) * (z2Q : ℝ))) -
          ((j : ℝ) * ((P : ℝ) / (s : ℝ))) ^ 2 / 2 by ring]
    have hden_j : (z2Q : ℝ) * √(2 * π) ≤ zj * √(2 * π) :=
      mul_le_mul_of_nonneg_right hzj_ge (by positivity)
    calc gapBlockIntegral (P : ℝ) (s : ℝ) ((j : ℤ) + 2) x +
          gapBlockIntegral (P : ℝ) (s : ℝ) (-((j : ℤ) + 2)) x
        ≤ 2 * (1 - gaussianCDF zj) := by linarith
      _ ≤ 2 * (rexp (-zj ^ 2 / 2) / (zj * √(2 * π))) :=
          mul_le_mul_of_nonneg_left hmills_j zero_le_two
      _ ≤ 2 * ((rexp (-(z2Q : ℝ) ^ 2 / 2) * rExp ^ j) / ((z2Q : ℝ) * √(2 * π))) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact div_le_div₀ (by positivity) hexp_j (by positivity) hden_j
      _ = (2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π))) * rExp ^ j := by ring
  -- Cover `periodicGapSet P` by `I_0 ∪ I_1 ∪ I_{-1} ∪ ⋃ j : ℕ, (I_{j+2} ∪ I_{-(j+2)})`
  have hcover_gap : periodicGapSet (P : ℝ) ⊆
      Ioo (-1 : ℝ) 1 ∪ Ioo ((P : ℝ) - 1) ((P : ℝ) + 1) ∪ Ioo (-(P : ℝ) - 1) (-(P : ℝ) + 1) ∪
        ⋃ j : ℕ, (Ioo ((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) - 1)
            ((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) + 1) ∪
          Ioo (((-((j : ℤ) + 2) : ℤ) : ℝ) * (P : ℝ) - 1)
            (((-((j : ℤ) + 2) : ℤ) : ℝ) * (P : ℝ) + 1)) := by
    intro y hy
    simp only [periodicGapSet, mem_iUnion] at hy
    rcases hy with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; left; left; left; simpa using hk
    · by_cases hk1 : k = 1
      · subst hk1; left; left; right; simpa using hk
      · by_cases hkm1 : k = -1
        · subst hkm1; left; right; simpa using hk
        · right
          rw [mem_iUnion]
          by_cases hk2 : 2 ≤ k
          · refine ⟨(k - 2).toNat, Or.inl ?_⟩
            have hkeq : (((((k - 2).toNat : ℤ) + 2 : ℤ) : ℝ)) = (k : ℝ) := by
              exact_mod_cast (by omega : ((k - 2).toNat : ℤ) + 2 = k)
            rwa [hkeq]
          · refine ⟨(-k - 2).toNat, Or.inr ?_⟩
            have hkeq : (((-(((-k - 2).toNat : ℤ) + 2) : ℤ) : ℝ)) = (k : ℝ) := by
              exact_mod_cast (by omega : -(((-k - 2).toNat : ℤ) + 2) = k)
            rwa [hkeq]
  -- Use `ENNReal` countable subadditivity (`setLIntegral_mono_set` + `lintegral_union_le` + `lintegral_iUnion_le`) to bound `∫_{periodicGapSet P} φ_s(x - y)`
  have hgap_int_le : (∫ y in periodicGapSet (P : ℝ), gaussianPDF (s : ℝ) (x - y)) ≤
      gapBlockIntegral (P : ℝ) (s : ℝ) 0 x +
      gapBlockIntegral (P : ℝ) (s : ℝ) 1 x +
      gapBlockIntegral (P : ℝ) (s : ℝ) (-1) x +
      (2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π) * (1 - rExp))) := by
    have hblock_lint : ∀ k : ℤ,
        ∫⁻ y in Ioo ((k : ℝ) * (P : ℝ) - 1) ((k : ℝ) * (P : ℝ) + 1),
          ENNReal.ofReal (gaussianPDF (s : ℝ) (x - y)) =
        ENNReal.ofReal (gapBlockIntegral (P : ℝ) (s : ℝ) k x) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal hpdf_int.integrableOn
        (ae_of_all _ fun y => gaussianPDF_nonneg hsR (x - y)),
        integral_Ioo_gaussianPDF_eq_gapBlockIntegral hsR k x]
    have hlint_gap : ∫⁻ y in periodicGapSet (P : ℝ),
        ENNReal.ofReal (gaussianPDF (s : ℝ) (x - y)) ≤
        ENNReal.ofReal (gapBlockIntegral (P : ℝ) (s : ℝ) 0 x +
          gapBlockIntegral (P : ℝ) (s : ℝ) 1 x +
          gapBlockIntegral (P : ℝ) (s : ℝ) (-1) x +
          (2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π) * (1 - rExp)))) := by
      calc ∫⁻ y in periodicGapSet (P : ℝ), ENNReal.ofReal (gaussianPDF (s : ℝ) (x - y))
          ≤ ∫⁻ y in (Ioo (-1 : ℝ) 1 ∪ Ioo ((P : ℝ) - 1) ((P : ℝ) + 1) ∪
              Ioo (-(P : ℝ) - 1) (-(P : ℝ) + 1) ∪
              ⋃ j : ℕ, (Ioo ((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) - 1)
                  ((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) + 1) ∪
                Ioo (((-((j : ℤ) + 2) : ℤ) : ℝ) * (P : ℝ) - 1)
                  (((-((j : ℤ) + 2) : ℤ) : ℝ) * (P : ℝ) + 1))),
              ENNReal.ofReal (gaussianPDF (s : ℝ) (x - y)) :=
            lintegral_mono_set hcover_gap
        _ ≤ (∫⁻ y in Ioo (-1 : ℝ) 1, ENNReal.ofReal (gaussianPDF (s : ℝ) (x - y))) +
            (∫⁻ y in Ioo ((P : ℝ) - 1) ((P : ℝ) + 1),
              ENNReal.ofReal (gaussianPDF (s : ℝ) (x - y))) +
            (∫⁻ y in Ioo (-(P : ℝ) - 1) (-(P : ℝ) + 1),
              ENNReal.ofReal (gaussianPDF (s : ℝ) (x - y))) +
            ∑' j : ℕ, ((∫⁻ y in Ioo ((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) - 1)
                ((((j : ℤ) + 2 : ℤ) : ℝ) * (P : ℝ) + 1),
                ENNReal.ofReal (gaussianPDF (s : ℝ) (x - y))) +
              (∫⁻ y in Ioo (((-((j : ℤ) + 2) : ℤ) : ℝ) * (P : ℝ) - 1)
                (((-((j : ℤ) + 2) : ℤ) : ℝ) * (P : ℝ) + 1),
                ENNReal.ofReal (gaussianPDF (s : ℝ) (x - y)))) := by
            refine le_trans (lintegral_union_le _ _ _) (add_le_add ?_ ?_)
            · refine le_trans (lintegral_union_le _ _ _) (add_le_add ?_ le_rfl)
              exact lintegral_union_le _ _ _
            · refine le_trans (lintegral_iUnion_le _ _) ?_
              gcongr with j
              exact lintegral_union_le _ _ _
        _ = ENNReal.ofReal (gapBlockIntegral (P : ℝ) (s : ℝ) 0 x) +
            ENNReal.ofReal (gapBlockIntegral (P : ℝ) (s : ℝ) 1 x) +
            ENNReal.ofReal (gapBlockIntegral (P : ℝ) (s : ℝ) (-1) x) +
            ∑' j : ℕ, ENNReal.ofReal
              (gapBlockIntegral (P : ℝ) (s : ℝ) ((j : ℤ) + 2) x +
                gapBlockIntegral (P : ℝ) (s : ℝ) (-((j : ℤ) + 2)) x) := by
            have h0 := hblock_lint 0
            simp only [Int.cast_zero, zero_mul, zero_add, zero_sub] at h0
            have h1 := hblock_lint 1
            simp only [Int.cast_one, one_mul] at h1
            have hm1 := hblock_lint (-1)
            simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hm1
            rw [h0, h1, hm1]
            congr 1
            refine tsum_congr fun j => ?_
            rw [hblock_lint ((j : ℤ) + 2), hblock_lint (-((j : ℤ) + 2)),
              ENNReal.ofReal_add (gapBlockIntegral_nonneg hsR _ x)
                (gapBlockIntegral_nonneg hsR _ x)]
        _ ≤ ENNReal.ofReal (gapBlockIntegral (P : ℝ) (s : ℝ) 0 x) +
            ENNReal.ofReal (gapBlockIntegral (P : ℝ) (s : ℝ) 1 x) +
            ENNReal.ofReal (gapBlockIntegral (P : ℝ) (s : ℝ) (-1) x) +
            ∑' j : ℕ, ENNReal.ofReal
              ((2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π))) * rExp ^ j) := by
            gcongr with j
            exact htail_pair j
        _ = ENNReal.ofReal (gapBlockIntegral (P : ℝ) (s : ℝ) 0 x +
            gapBlockIntegral (P : ℝ) (s : ℝ) 1 x +
            gapBlockIntegral (P : ℝ) (s : ℝ) (-1) x +
            (2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π) * (1 - rExp)))) := by
            have hsum_geom : Summable fun j : ℕ =>
                (2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π))) * rExp ^ j :=
              (summable_geometric_of_lt_one hrExp_pos.le hrExp_lt1).mul_left _
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum_geom,
              tsum_mul_left, tsum_geometric_of_lt_one hrExp_pos.le hrExp_lt1]
            have htail_nn : 0 ≤ (2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π))) *
                (1 - rExp)⁻¹ := by
              have : 0 < 1 - rExp := sub_pos.mpr hrExp_lt1
              positivity
            rw [← ENNReal.ofReal_add (gapBlockIntegral_nonneg hsR 0 x)
                (gapBlockIntegral_nonneg hsR 1 x),
              ← ENNReal.ofReal_add (add_nonneg (gapBlockIntegral_nonneg hsR 0 x)
                (gapBlockIntegral_nonneg hsR 1 x)) (gapBlockIntegral_nonneg hsR (-1) x),
              ← ENNReal.ofReal_add (add_nonneg (add_nonneg (gapBlockIntegral_nonneg hsR 0 x)
                (gapBlockIntegral_nonneg hsR 1 x)) (gapBlockIntegral_nonneg hsR (-1) x)) htail_nn]
            congr 2
            field_simp [(sub_pos.mpr hrExp_lt1).ne']
    rw [← ofReal_integral_eq_lintegral_ofReal hpdf_int.integrableOn
      (ae_of_all _ fun y => gaussianPDF_nonneg hsR (x - y))] at hlint_gap
    have hRHS_nn : 0 ≤ gapBlockIntegral (P : ℝ) (s : ℝ) 0 x +
        gapBlockIntegral (P : ℝ) (s : ℝ) 1 x +
        gapBlockIntegral (P : ℝ) (s : ℝ) (-1) x +
        (2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π) * (1 - rExp))) := by
      have : 0 < 1 - rExp := sub_pos.mpr hrExp_lt1
      have h0 := gapBlockIntegral_nonneg (P := (P : ℝ)) hsR 0 x
      have h1 := gapBlockIntegral_nonneg (P := (P : ℝ)) hsR 1 x
      have hm1 := gapBlockIntegral_nonneg (P := (P : ℝ)) hsR (-1) x
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp hlint_gap
  -- Endpoint monotonicities & rational enclosures on `D_0`, `D_1`, `D_{-1}`, and `tailHi`
  have hd0_le : gapBlockIntegral (P : ℝ) (s : ℝ) 0 x ≤
      (phiHiQ ((1 - x0) / s) - phiLoQ ((-1 - x0) / s) : ℚ) := by
    refine le_trans (gapBlockIntegral_zero_antitoneOn hsR hx0_I01 hx_I01 hx.1) ?_
    unfold gapBlockIntegral
    simp only [Int.cast_zero, zero_mul, zero_add, zero_sub]
    push_cast
    have h1 := phiHiQ_sound ((1 - x0) / s)
    have h2 := phiLoQ_sound ((-1 - x0) / s)
    push_cast at h1 h2
    linarith
  have hd1_le : gapBlockIntegral (P : ℝ) (s : ℝ) 1 x ≤
      (phiHiQ ((P + 1 - x1) / s) - phiLoQ ((P - 1 - x1) / s) : ℚ) := by
    refine le_trans (gapBlockIntegral_pos_monotoneOn hPR hsR le_rfl hx_I01 hx1_I01 hx.2) ?_
    unfold gapBlockIntegral
    simp only [Int.cast_one, one_mul]
    push_cast
    have h1 := phiHiQ_sound ((P + 1 - x1) / s)
    have h2 := phiLoQ_sound ((P - 1 - x1) / s)
    push_cast at h1 h2
    linarith
  have hdm1_le : gapBlockIntegral (P : ℝ) (s : ℝ) (-1) x ≤
      (phiHiQ ((-P + 1 - x0) / s) - phiLoQ ((-P - 1 - x0) / s) : ℚ) := by
    refine le_trans (gapBlockIntegral_neg_antitoneOn hPR hsR le_rfl hx0_I01 hx_I01 hx.1) ?_
    unfold gapBlockIntegral
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    push_cast
    have h1 := phiHiQ_sound ((-P + 1 - x0) / s)
    have h2 := phiLoQ_sound ((-P - 1 - x0) / s)
    push_cast at h1 h2
    linarith
  have htail_le : 2 * rexp (-(z2Q : ℝ) ^ 2 / 2) / ((z2Q : ℝ) * √(2 * π) * (1 - rExp)) ≤
      ((2 * expNegHiQ ((1 / 2) * z2Q * z2Q) /
        (z2Q * qSqrt2Lo * qSqrtPiLo * (1 - expNegHiQ ((P / s) * z2Q))) : ℚ) : ℝ) := by
    push_cast
    have hy1 : (0 : ℚ) ≤ (1 / 2) * z2Q * z2Q := by positivity
    have hy2 : (0 : ℚ) < (P / s) * z2Q := by positivity
    have hexp1 : rexp (-(z2Q : ℝ) ^ 2 / 2) ≤ (expNegHiQ ((1 / 2) * z2Q * z2Q) : ℝ) := by
      have heq : -(z2Q : ℝ) ^ 2 / 2 = -(((1 / 2) * z2Q * z2Q : ℚ) : ℝ) := by push_cast; ring
      rw [heq]
      exact expNegHiQ_sound hy1
    have hexp2 : rExp ≤ (expNegHiQ ((P / s) * z2Q) : ℝ) := by
      dsimp [rExp]
      have heq : -((P : ℝ) / (s : ℝ)) * (z2Q : ℝ) = -(((P / s) * z2Q : ℚ) : ℝ) := by
        push_cast; ring
      rw [heq]
      exact expNegHiQ_sound hy2.le
    have hlt1 : (expNegHiQ ((P / s) * z2Q) : ℝ) < 1 := expNegHiQ_lt_one hy2
    have h1sub_pos : 0 < 1 - (expNegHiQ ((P / s) * z2Q) : ℝ) := sub_pos.mpr hlt1
    have hs2_lo := qSqrt2_bounds.1
    have hpi_lo := qSqrtPi_bounds.1
    have hs2_lo_pos : (0 : ℝ) < (qSqrt2Lo : ℝ) := by unfold qSqrt2Lo; norm_num
    have hpi_lo_pos : (0 : ℝ) < (qSqrtPiLo : ℝ) := by unfold qSqrtPiLo; norm_num
    have hden_le : (z2Q : ℝ) * (qSqrt2Lo : ℝ) * (qSqrtPiLo : ℝ) *
        (1 - (expNegHiQ ((P / s) * z2Q) : ℝ)) ≤
        (z2Q : ℝ) * √(2 * π) * (1 - rExp) := by
      rw [Real.sqrt_mul zero_le_two π, ← mul_assoc ((z2Q : ℝ)) √2 √π]
      refine mul_le_mul ?_ (by linarith) h1sub_pos.le (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs2_lo.le hz2R_pos.le) hpi_lo.le
        hpi_lo_pos.le (by positivity)
    exact div_le_div₀ (mul_nonneg zero_le_two ((Real.exp_pos _).le.trans hexp1))
      (mul_le_mul_of_nonneg_left hexp1 zero_le_two)
      (mul_pos (mul_pos (mul_pos hz2R_pos hs2_lo_pos) hpi_lo_pos) h1sub_pos) hden_le
  -- Part B: Summability & 3-atom lower bound on `m * ∑' k : ℤ, gaussianPDF s (x - k * P)`
  have hsum_atoms : Summable fun k : ℤ => gaussianPDF (s : ℝ) (x - (k : ℝ) * (P : ℝ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hbound : ∀ k : ℤ, 1 ≤ |k| →
        gaussianPDF (s : ℝ) (x - (k : ℝ) * (P : ℝ)) ≤
          (1 / ((s : ℝ) * √(2 * π))) * (rexp (-(1 / (2 * (s : ℝ) ^ 2)))) ^ (k.natAbs - 1) := by
      intro k hk
      unfold gaussianPDF
      rw [← one_div, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hk_abs : ((k.natAbs : ℝ) - 1) ≤ |x - (k : ℝ) * (P : ℝ)| := by
        have hk_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
        have htri : |(k : ℝ) * (P : ℝ)| - |x| ≤ |x - (k : ℝ) * (P : ℝ)| := by
          have := abs_sub_abs_le_abs_sub ((k : ℝ) * (P : ℝ)) x
          rwa [abs_sub_comm] at this
        have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx_I01.1], hx_I01.2⟩
        rw [abs_mul, abs_of_pos (lt_trans zero_lt_two hPR)] at htri
        have hk_nat : (k.natAbs : ℝ) = |(k : ℝ)| := by simp
        rw [hk_nat]
        nlinarith
      have hnat1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr (by intro h0; subst h0; norm_num at hk)
      have hsq : ((k.natAbs - 1 : ℕ) : ℝ) ≤ (x - (k : ℝ) * (P : ℝ)) ^ 2 := by
        rcases Nat.eq_or_lt_of_le hnat1 with h1 | h2
        · rw [← h1]
          norm_num
          exact sq_nonneg _
        · rw [Nat.cast_sub hnat1, Nat.cast_one]
          have hgt1 : 1 ≤ (k.natAbs : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast h2
            linarith
          calc (k.natAbs : ℝ) - 1 ≤ ((k.natAbs : ℝ) - 1) ^ 2 := by nlinarith
            _ ≤ |x - (k : ℝ) * (P : ℝ)| ^ 2 := pow_le_pow_left₀ (by linarith) hk_abs 2
            _ = (x - (k : ℝ) * (P : ℝ)) ^ 2 := sq_abs _
      have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * (s : ℝ) ^ 2)
      have hrew : ((k.natAbs - 1 : ℕ) : ℝ) * -(1 / (2 * (s : ℝ) ^ 2)) =
          -((k.natAbs - 1 : ℕ) : ℝ) / (2 * (s : ℝ) ^ 2) := by ring
      rw [hrew, neg_div, neg_div]
      exact neg_le_neg hdiv
    have hr0 : 0 ≤ rexp (-(1 / (2 * (s : ℝ) ^ 2))) := (Real.exp_pos _).le
    have hr1 : rexp (-(1 / (2 * (s : ℝ) ^ 2))) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < 1 / (2 * (s : ℝ) ^ 2) := by positivity
      linarith
    constructor
    · rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun n => gaussianPDF_nonneg hsR _) (fun n => ?_)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left (1 / ((s : ℝ) * √(2 * π))))
      have h := hbound ((n + 1 : ℕ) : ℤ) (by rw [abs_of_nonneg (by omega)]; omega)
      have hna : (((n + 1 : ℕ) : ℤ).natAbs - 1) = n := by omega
      rw [hna] at h
      simpa using h
    · rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun n => gaussianPDF_nonneg hsR _) (fun n => ?_)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left (1 / ((s : ℝ) * √(2 * π))))
      have h := hbound (-((n + 1 : ℕ) : ℤ)) (by rw [abs_of_nonpos (by omega)]; omega)
      have hna : ((-((n + 1 : ℕ) : ℤ)).natAbs - 1) = n := by omega
      rw [hna] at h
      simpa using h
  have hatom_le : ((m * phiSLoQ (max |x0 + P| |x1 + P|) s +
      m * phiSLoQ (max |x0| |x1|) s +
      m * phiSLoQ (max |x0 - P| |x1 - P|) s : ℚ) : ℝ) ≤
      (m : ℝ) * ∑' k : ℤ, gaussianPDF (s : ℝ) (x - (k : ℝ) * (P : ℝ)) := by
    have hsub3 : ∑ k ∈ ({-1, 0, 1} : Finset ℤ), gaussianPDF (s : ℝ) (x - (k : ℝ) * (P : ℝ)) ≤
        ∑' k : ℤ, gaussianPDF (s : ℝ) (x - (k : ℝ) * (P : ℝ)) :=
      hsum_atoms.sum_le_tsum ({-1, 0, 1} : Finset ℤ) fun k _ => gaussianPDF_nonneg hsR _
    have hcard3 : ∑ k ∈ ({-1, 0, 1} : Finset ℤ), gaussianPDF (s : ℝ) (x - (k : ℝ) * (P : ℝ)) =
        gaussianPDF (s : ℝ) (x + (P : ℝ)) + gaussianPDF (s : ℝ) x +
          gaussianPDF (s : ℝ) (x - (P : ℝ)) := by
      simp [Finset.sum_insert, sub_neg_eq_add, add_assoc]
    have habs_seg : ∀ c : ℚ, |x - (c : ℝ)| ≤ ((max |x0 - c| |x1 - c| : ℚ) : ℝ) := by
      intro c
      push_cast
      rw [abs_le]
      have hL : -max |(x0 : ℝ) - (c : ℝ)| |(x1 : ℝ) - (c : ℝ)| ≤ (x0 : ℝ) - (c : ℝ) := by
        linarith [neg_le_abs ((x0 : ℝ) - (c : ℝ)),
          le_max_left |(x0 : ℝ) - (c : ℝ)| |(x1 : ℝ) - (c : ℝ)|]
      have hR : (x1 : ℝ) - (c : ℝ) ≤ max |(x0 : ℝ) - (c : ℝ)| |(x1 : ℝ) - (c : ℝ)| :=
        (le_abs_self _).trans (le_max_right _ _)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hp_m1 : (phiSLoQ (max |x0 + P| |x1 + P|) s : ℝ) ≤ gaussianPDF (s : ℝ) (x + (P : ℝ)) := by
      have h := habs_seg (-P)
      have heqQ : max |x0 - -P| |x1 - -P| = max |x0 + P| |x1 + P| := by ring_nf
      rw [heqQ] at h
      have heqR : x - ((-P : ℚ) : ℝ) = x + (P : ℝ) := by push_cast; ring
      rw [heqR] at h
      exact phiSLoQ_sound (by positivity) hs h
    have hp_0 : (phiSLoQ (max |x0| |x1|) s : ℝ) ≤ gaussianPDF (s : ℝ) x := by
      have h := habs_seg 0
      simp only [sub_zero, Rat.cast_zero] at h
      exact phiSLoQ_sound (by positivity) hs h
    have hp_1 : (phiSLoQ (max |x0 - P| |x1 - P|) s : ℝ) ≤ gaussianPDF (s : ℝ) (x - (P : ℝ)) :=
      phiSLoQ_sound (by positivity) hs (habs_seg P)
    push_cast
    calc (m : ℝ) * (phiSLoQ (max |x0 + P| |x1 + P|) s : ℝ) +
          (m : ℝ) * (phiSLoQ (max |x0| |x1|) s : ℝ) +
          (m : ℝ) * (phiSLoQ (max |x0 - P| |x1 - P|) s : ℝ)
        ≤ (m : ℝ) * (gaussianPDF (s : ℝ) (x + (P : ℝ)) + gaussianPDF (s : ℝ) x +
            gaussianPDF (s : ℝ) (x - (P : ℝ))) := by
          rw [← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (by linarith) hmR
      _ = (m : ℝ) * ∑ k ∈ ({-1, 0, 1} : Finset ℤ), gaussianPDF (s : ℝ) (x - (k : ℝ) * (P : ℝ)) := by
          rw [hcard3]
      _ ≤ (m : ℝ) * ∑' k : ℤ, gaussianPDF (s : ℝ) (x - (k : ℝ) * (P : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub3 hmR
  -- Combine Part A and Part B
  unfold cellLowerBoundQ G_raw
  dsimp only at htail_le ⊢
  dsimp only [z2Q] at hgap_int_le htail_le
  push_cast at hgap_int_le hd0_le hd1_le hdm1_le htail_le hatom_le ⊢
  rw [hgap_split]
  linarith

/-! ## 4. General Lacunary Multi-Scale Lower-Bound Transfer (`Proposition 2.3`) -/

theorem periodicGapSet_add_period (P y : ℝ) :
    y + P ∈ periodicGapSet P ↔ y ∈ periodicGapSet P := by
  simp only [periodicGapSet, mem_iUnion, mem_Ioo]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨k - 1, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨k + 1, ?_, ?_⟩ <;> push_cast <;> linarith

theorem periodicGapSet_neg (P y : ℝ) :
    -y ∈ periodicGapSet P ↔ y ∈ periodicGapSet P := by
  simp only [periodicGapSet, mem_iUnion, mem_Ioo]
  constructor <;> (
    rintro ⟨k, hk1, hk2⟩
    refine ⟨-k, ?_, ?_⟩ <;> push_cast <;> linarith)

theorem gapCompIndicator_periodic (P : ℝ) :
    Function.Periodic (gapCompIndicator P) P := by
  intro y
  unfold gapCompIndicator
  by_cases hy : y ∈ periodicGapSet P
  · have hyP : y + P ∈ periodicGapSet P := (periodicGapSet_add_period P y).mpr hy
    simp [hy, hyP]
  · have hyP : y + P ∉ periodicGapSet P := mt (periodicGapSet_add_period P y).mp hy
    simp [hy, hyP]

theorem gapCompIndicator_neg (P y : ℝ) :
    gapCompIndicator P (-y) = gapCompIndicator P y := by
  unfold gapCompIndicator
  by_cases hy : y ∈ periodicGapSet P
  · have hny : -y ∈ periodicGapSet P := (periodicGapSet_neg P y).mpr hy
    simp [hy, hny]
  · have hny : -y ∉ periodicGapSet P := mt (periodicGapSet_neg P y).mp hy
    simp [hy, hny]

theorem gapCompIndicator_nonneg (P y : ℝ) : 0 ≤ gapCompIndicator P y := by
  unfold gapCompIndicator
  by_cases hy : y ∈ (periodicGapSet P)ᶜ <;> simp [hy]

theorem gapCompIndicator_le_one (P y : ℝ) : gapCompIndicator P y ≤ 1 := by
  unfold gapCompIndicator
  by_cases hy : y ∈ (periodicGapSet P)ᶜ <;> simp [hy]

theorem measurable_gapCompIndicator (P : ℝ) : Measurable (gapCompIndicator P) :=
  measurable_const.indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioo).compl

private theorem measurable_ennreal_tsum_int {α : Type*} [MeasurableSpace α]
    {F : ℤ → α → ENNReal} (hF : ∀ k : ℤ, Measurable (F k)) :
    Measurable fun x => ∑' k : ℤ, F k x := by
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s => s.measurable_sum fun k _ => hF k

theorem integrable_gaussianPDF_sub {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Integrable (fun y : ℝ => gaussianPDF s (u - y)) volume :=
  Integrable.of_integral_ne_zero (by
    rw [integral_sub_left_eq_self (gaussianPDF s) volume u, integral_gaussianPDF hs]
    norm_num)

theorem G_raw_periodic (P m s : ℝ) :
    Function.Periodic (fun u => G_raw P m u s) P := by
  intro u
  dsimp only
  unfold G_raw
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← integral_add_right_eq_self (fun y => gapCompIndicator P y * gaussianPDF s (u + P - y)) P]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [gapCompIndicator_periodic P y]
    congr 2
    ring
  · refine congrArg (m * ·) ?_
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    congr 1
    ring

theorem G_raw_neg (P m u s : ℝ) :
    G_raw P m (-u) s = G_raw P m u s := by
  unfold G_raw
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← integral_neg_eq_self (fun y => gapCompIndicator P y * gaussianPDF s (-u - y))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [gapCompIndicator_neg P y, show -u - -y = -(u - y) by ring, gaussianPDF_neg]
  · refine congrArg (m * ·) ?_
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    dsimp [Equiv.neg]
    push_cast
    rw [show -u - -(k : ℝ) * P = -(u - (k : ℝ) * P) by ring, gaussianPDF_neg]

theorem G_raw_nonneg {P m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) (u : ℝ) :
    0 ≤ G_raw P m u s := by
  unfold G_raw
  refine add_nonneg (integral_nonneg fun y => mul_nonneg (gapCompIndicator_nonneg P y)
    (gaussianPDF_nonneg hs _)) (mul_nonneg hm (tsum_nonneg fun k => gaussianPDF_nonneg hs _))

theorem gaussianPDF_le_of_abs_sub_le_one {δ : ℝ} (hδ : 0 < δ) {u u₀ w : ℝ}
    (hu : |u - u₀| ≤ 1) :
    gaussianPDF δ (u - w) ≤ √2 * rexp (1 / (2 * δ ^ 2)) * gaussianPDF (√2 * δ) (u₀ - w) := by
  unfold gaussianPDF
  have hu2 : (u - u₀) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hsq : (u₀ - w) ^ 2 ≤ 2 + 2 * (u - w) ^ 2 := by
    have : (u₀ - w) ^ 2 ≤ 2 * (u - u₀) ^ 2 + 2 * (u - w) ^ 2 := by
      have : 0 ≤ ((u - u₀) + (u - w)) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith
  have hexp_le : rexp (-(u - w) ^ 2 / (2 * δ ^ 2)) ≤
      rexp (1 / (2 * δ ^ 2)) * rexp (-(u₀ - w) ^ 2 / (2 * (√2 * δ) ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq2 : 2 * (√2 * δ) ^ 2 = 4 * δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [hsq2]
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 4 * δ ^ 2)
    have hrew : (2 + 2 * (u - w) ^ 2) / (4 * δ ^ 2) =
        1 / (2 * δ ^ 2) + (u - w) ^ 2 / (2 * δ ^ 2) := by
      field_simp [hδ.ne']
      ring
    rw [hrew] at hdiv
    rw [neg_div, neg_div]
    linarith
  have hpre : (δ * √(2 * π))⁻¹ = √2 * ((√2 * δ) * √(2 * π))⁻¹ := by
    have h1 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2 : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hδ.ne']
  calc (δ * √(2 * π))⁻¹ * rexp (-(u - w) ^ 2 / (2 * δ ^ 2))
      ≤ (δ * √(2 * π))⁻¹ *
          (rexp (1 / (2 * δ ^ 2)) * rexp (-(u₀ - w) ^ 2 / (2 * (√2 * δ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = √2 * rexp (1 / (2 * δ ^ 2)) *
          ((√2 * δ * √(2 * π))⁻¹ * rexp (-(u₀ - w) ^ 2 / (2 * (√2 * δ) ^ 2))) := by
        rw [hpre]
        ring

theorem summable_gaussianPDF_periodic {P s : ℝ} (hP : 0 < P) (hs : 0 < s) (u : ℝ) :
    Summable fun k : ℤ => gaussianPDF s (u - (k : ℝ) * P) := by
  rw [summable_int_iff_summable_nat_and_neg]
  let K₀ : ℕ := ⌈|u| / P⌉₊ + 1
  have hK₀ : |u| ≤ (K₀ : ℝ) * P := by
    dsimp [K₀]
    push_cast
    have h1 : |u| / P ≤ (⌈|u| / P⌉₊ : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 hP.le
    rw [div_mul_cancel₀ _ hP.ne'] at h2
    linarith
  have htail : ∀ (k : ℤ) (n : ℕ), (K₀ + n : ℕ) ≤ k.natAbs →
      gaussianPDF s (u - (k : ℝ) * P) ≤
        (s * √(2 * π))⁻¹ * (rexp (-(P ^ 2 / (2 * s ^ 2)))) ^ n := by
    intro k n hkn
    unfold gaussianPDF
    rw [← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hk_abs : (K₀ : ℝ) + (n : ℝ) ≤ |(k : ℝ)| := by
      have hk_nat : (k.natAbs : ℝ) = |(k : ℝ)| := by simp
      rw [← hk_nat]
      exact_mod_cast hkn
    have htri : |(k : ℝ) * P| - |u| ≤ |u - (k : ℝ) * P| := by
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * P) u
      rwa [abs_sub_comm] at this
    rw [abs_mul, abs_of_pos hP] at htri
    have hnP : (n : ℝ) * P ≤ |u - (k : ℝ) * P| := by
      have := mul_le_mul_of_nonneg_right hk_abs hP.le
      nlinarith
    have hsq : (n : ℝ) * P ^ 2 ≤ (u - (k : ℝ) * P) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [sq_nonneg]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        calc (n : ℝ) * P ^ 2 ≤ ((n : ℝ) * P) ^ 2 := by nlinarith
          _ ≤ |u - (k : ℝ) * P| ^ 2 := pow_le_pow_left₀ (by positivity) hnP 2
          _ = (u - (k : ℝ) * P) ^ 2 := sq_abs _
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * s ^ 2)
    have hrew : (n : ℝ) * -(P ^ 2 / (2 * s ^ 2)) = -((n : ℝ) * P ^ 2) / (2 * s ^ 2) := by ring
    rw [hrew, neg_div, neg_div]
    exact neg_le_neg hdiv
  have hr0 : 0 ≤ rexp (-(P ^ 2 / (2 * s ^ 2))) := (Real.exp_pos _).le
  have hr1 : rexp (-(P ^ 2 / (2 * s ^ 2))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < P ^ 2 / (2 * s ^ 2) := by positivity
    linarith
  constructor
  · rw [← summable_nat_add_iff K₀]
    refine Summable.of_nonneg_of_le (fun n => gaussianPDF_nonneg hs _)
      (fun n => htail ((n + K₀ : ℕ) : ℤ) n (by omega))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (s * √(2 * π))⁻¹)
  · rw [← summable_nat_add_iff K₀]
    refine Summable.of_nonneg_of_le (fun n => gaussianPDF_nonneg hs _)
      (fun n => htail (-((n + K₀ : ℕ) : ℤ)) n (by omega))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (s * √(2 * π))⁻¹)

theorem continuous_G_raw {P m δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    Continuous fun u : ℝ => G_raw P m u δ := by
  rw [continuous_iff_continuousAt]
  intro u₀
  unfold G_raw
  have hδ2 : 0 < √2 * δ := by positivity
  -- Continuity of gap convolution at `u₀` via dominated convergence on `Icc (u₀ - 1) (u₀ + 1)`
  have hcont_gap : ContinuousAt
      (fun u : ℝ => ∫ y : ℝ, gapCompIndicator P y * gaussianPDF δ (u - y)) u₀ := by
    rw [ContinuousAt]
    have hbound_int : Integrable
        (fun y : ℝ => (√2 * rexp (1 / (2 * δ ^ 2))) * gaussianPDF (√2 * δ) (u₀ - y)) volume :=
      (integrable_gaussianPDF_sub hδ2 u₀).const_mul (√2 * rexp (1 / (2 * δ ^ 2)))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ => (√2 * rexp (1 / (2 * δ ^ 2))) * gaussianPDF (√2 * δ) (u₀ - y))
      (Eventually.of_forall fun u => ?_) ?_ hbound_int (ae_of_all _ fun y => ?_)
    · refine ((measurable_gapCompIndicator P).mul ?_).aestronglyMeasurable
      have hcont_y : Continuous fun y : ℝ => gaussianPDF δ (u - y) := by
        unfold gaussianPDF; fun_prop
      exact hcont_y.measurable
    · filter_upwards [Icc_mem_nhds (by linarith : u₀ - 1 < u₀) (by linarith : u₀ < u₀ + 1)] with u hu
      refine ae_of_all _ fun y => ?_
      have hu_abs : |u - u₀| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Real.norm_of_nonneg (mul_nonneg (gapCompIndicator_nonneg P y)
        (gaussianPDF_nonneg hδ _))]
      calc gapCompIndicator P y * gaussianPDF δ (u - y)
          ≤ 1 * gaussianPDF δ (u - y) :=
            mul_le_mul_of_nonneg_right (gapCompIndicator_le_one P y) (gaussianPDF_nonneg hδ _)
        _ = gaussianPDF δ (u - y) := one_mul _
        _ ≤ (√2 * rexp (1 / (2 * δ ^ 2))) * gaussianPDF (√2 * δ) (u₀ - y) :=
            gaussianPDF_le_of_abs_sub_le_one hδ hu_abs
    · refine tendsto_const_nhds.mul ?_
      have hc : Continuous fun u : ℝ => gaussianPDF δ (u - y) := by
        unfold gaussianPDF; fun_prop
      exact hc.continuousAt
  -- Continuity of periodic atom sum at `u₀` via `continuousOn_tsum` on `Icc (u₀ - 1) (u₀ + 1)`
  have hcont_atom : ContinuousAt
      (fun u : ℝ => ∑' k : ℤ, gaussianPDF δ (u - (k : ℝ) * P)) u₀ := by
    have hsum_dom : Summable fun k : ℤ =>
        (√2 * rexp (1 / (2 * δ ^ 2))) * gaussianPDF (√2 * δ) (u₀ - (k : ℝ) * P) :=
      (summable_gaussianPDF_periodic hP hδ2 u₀).mul_left (√2 * rexp (1 / (2 * δ ^ 2)))
    have hcont_on : ContinuousOn (fun u : ℝ => ∑' k : ℤ, gaussianPDF δ (u - (k : ℝ) * P))
        (Icc (u₀ - 1) (u₀ + 1)) := by
      refine continuousOn_tsum (fun k => ?_) hsum_dom fun k u hu => ?_
      · have hc : Continuous fun u : ℝ => gaussianPDF δ (u - (k : ℝ) * P) := by
          unfold gaussianPDF; fun_prop
        exact hc.continuousOn
      · have hu_abs : |u - u₀| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [Real.norm_of_nonneg (gaussianPDF_nonneg hδ _)]
        exact gaussianPDF_le_of_abs_sub_le_one hδ hu_abs
    exact hcont_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  exact hcont_gap.add (continuousAt_const.mul hcont_atom)

theorem periodic_add_int_mul {g : ℝ → ℝ} {P : ℝ} (hg : Function.Periodic g P) (u : ℝ) (k : ℤ) :
    g (u + (k : ℝ) * P) = g u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have heq : u + ((n : ℝ) + 1) * P = (u + (n : ℝ) * P) + P := by ring
    rw [heq, hg, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have heq : u + (-(n : ℝ) - 1) * P + P = u + -(n : ℝ) * P := by ring
    rw [← hg (u + (-(n : ℝ) - 1) * P), heq, ih]

theorem periodic_sub_int_mul {g : ℝ → ℝ} {P : ℝ} (hg : Function.Periodic g P) (u : ℝ) (k : ℤ) :
    g (u - (k : ℝ) * P) = g u := by
  have heq : u - (k : ℝ) * P = u + ((-k : ℤ) : ℝ) * P := by push_cast; ring
  rw [heq, periodic_add_int_mul hg u (-k)]

theorem sub_floor_div_mul_mem_Ico {P : ℝ} (hP : 0 < P) (u : ℝ) :
    u - (⌊u / P⌋ : ℝ) * P ∈ Ico (0 : ℝ) P := by
  constructor
  · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (u / P)) hP.le
    rw [div_mul_cancel₀ _ hP.ne'] at h1
    linarith
  · have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (u / P)) hP
    rw [div_mul_cancel₀ _ hP.ne'] at h2
    linarith

theorem periodic_exists_bound {g : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hcont : Continuous g)
    (hg : Function.Periodic g P) :
    ∃ M_g : ℝ, 1 ≤ M_g ∧ ∀ u : ℝ, |g u| ≤ M_g := by
  obtain ⟨u_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hP.le) hcont.norm.continuousOn
  refine ⟨max 1 ‖g u_max‖, le_max_left _ _, fun u => ?_⟩
  have hmem : u - (⌊u / P⌋ : ℝ) * P ∈ Icc (0 : ℝ) P :=
    Ico_subset_Icc_self (sub_floor_div_mul_mem_Ico hP u)
  have hle : ‖g (u - (⌊u / P⌋ : ℝ) * P)‖ ≤ ‖g u_max‖ := isMaxOn_iff.mp hmax _ hmem
  rw [periodic_sub_int_mul hg u ⌊u / P⌋, Real.norm_eq_abs] at hle
  exact hle.trans (le_max_right _ _)

theorem periodic_uniformContinuous {g : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hcont : Continuous g)
    (hg : Function.Periodic g P) : UniformContinuous g := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (-P) (2 * P)) hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := huc ε hε
  refine ⟨min (P / 2) δ₀, lt_min (by positivity) hδ₀, fun u v huv => ?_⟩
  let k := ⌊u / P⌋
  let u' := u - (k : ℝ) * P
  let v' := v - (k : ℝ) * P
  have hu'_Ico : u' ∈ Ico (0 : ℝ) P := sub_floor_div_mul_mem_Ico hP u
  have hu'_mem : u' ∈ Icc (-P) (2 * P) := ⟨by linarith [hu'_Ico.1], by linarith [hu'_Ico.2]⟩
  have hdist_eq : dist u' v' = dist u v := by
    simp only [u', v', Real.dist_eq]
    congr 1
    ring
  have hv'_mem : v' ∈ Icc (-P) (2 * P) := by
    have hlt : |u' - v'| < P / 2 := by
      rw [← Real.dist_eq, hdist_eq]
      exact huv.trans_le (min_le_left _ _)
    rw [abs_lt] at hlt
    exact ⟨by linarith [hu'_Ico.1], by linarith [hu'_Ico.2]⟩
  have hlt_δ₀ : dist u' v' < δ₀ := by
    rw [hdist_eq]
    exact huv.trans_le (min_le_right _ _)
  have hres := hδ₀_prop u' hu'_mem v' hv'_mem hlt_δ₀
  rwa [periodic_sub_int_mul hg u k, periodic_sub_int_mul hg v k] at hres

theorem lintegral_Ico_tsum_periodic_shift {P : ℝ} (hP : 0 < P) {f : ℝ → ENNReal}
    (hf : Measurable f) (z : ℝ) :
    ∫⁻ u in Ico (0 : ℝ) P, ∑' k : ℤ, f ((u - z) - (k : ℝ) * P) = ∫⁻ w : ℝ, f w := by
  have hmeas_k : ∀ k : ℤ, AEMeasurable (fun u : ℝ => f ((u - z) - (k : ℝ) * P))
      (volume.restrict (Ico (0 : ℝ) P)) := by
    intro k
    exact (hf.comp ((measurable_id.sub measurable_const).sub measurable_const)).aemeasurable
  rw [lintegral_tsum hmeas_k, ← (Equiv.neg ℤ).tsum_eq]
  let S : ℤ → Set ℝ := fun k => Ico ((k : ℝ) * P - z) (((k + 1 : ℤ) : ℝ) * P - z)
  have hshift : ∀ k : ℤ,
      ∫⁻ u in Ico (0 : ℝ) P, f ((u - z) - (((Equiv.neg ℤ) k : ℤ) : ℝ) * P) =
        ∫⁻ w in S k, f w := by
    intro k
    let c : ℝ := (k : ℝ) * P - z
    have hind : (fun u : ℝ => (S k).indicator f (u + c)) =
        (Ico (0 : ℝ) P).indicator (fun u => f ((u - z) - (((Equiv.neg ℤ) k : ℤ) : ℝ) * P)) := by
      funext u
      have hmem : u + c ∈ S k ↔ u ∈ Ico (0 : ℝ) P := by
        simp only [S, c, mem_Ico]
        push_cast
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hval : u + c = (u - z) - (((Equiv.neg ℤ) k : ℤ) : ℝ) * P := by
        dsimp [c, Equiv.neg]; push_cast; ring
      by_cases hu : u ∈ Ico (0 : ℝ) P
      · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu, hval]
      · rw [indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu]
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self ((S k).indicator f) c, hind]
  simp_rw [hshift]
  have hdisj : Pairwise fun k j => Disjoint (S k) (S j) := by
    intro k j hkj
    rw [Set.disjoint_left]
    intro w hwk hwj
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hk1 : ((k + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right hk1 hP.le
      linarith [hwk.2, hwj.1]
    · have hj1 : ((j + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      have := mul_le_mul_of_nonneg_right hj1 hP.le
      linarith [hwj.2, hwk.1]
  have hunion : (⋃ k : ℤ, S k) = univ := by
    ext w
    simp only [mem_iUnion, mem_univ, iff_true, S, mem_Ico]
    refine ⟨⌊(w + z) / P⌋, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((w + z) / P)) hP.le
      rw [div_mul_cancel₀ _ hP.ne'] at h1
      linarith
    · have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((w + z) / P)) hP
      rw [div_mul_cancel₀ _ hP.ne'] at h2
      push_cast
      linarith
  rw [← lintegral_iUnion (fun _ => measurableSet_Ico) hdisj, hunion, Measure.restrict_univ]

theorem periodicGapSet_compl_eq_iUnion_Icc {P : ℝ} (hP : 2 < P) :
    (periodicGapSet P)ᶜ = ⋃ k : ℤ, Icc ((k : ℝ) * P + 1) (((k + 1 : ℤ) : ℝ) * P - 1) := by
  have hP0 : 0 < P := lt_trans zero_lt_two hP
  ext y
  simp only [mem_compl_iff, periodicGapSet, mem_iUnion, mem_Ioo, mem_Icc, not_exists, not_and_or,
    not_lt]
  constructor
  · intro hy
    let k := ⌊(y + 1) / P⌋
    have hkL : (k : ℝ) * P - 1 ≤ y := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((y + 1) / P)) hP0.le
      rw [div_mul_cancel₀ _ hP0.ne'] at h1
      linarith
    have hkR : y < ((k + 1 : ℤ) : ℝ) * P - 1 := by
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((y + 1) / P)) hP0
      rw [div_mul_cancel₀ _ hP0.ne'] at h2
      push_cast
      linarith
    rcases eq_or_lt_of_le hkL with heq | hlt
    · refine ⟨k - 1, ?_, ?_⟩
      · push_cast; nlinarith
      · have : (((k - 1 : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
        rw [this]
        linarith
    · rcases hy k with hbad | hgood
      · linarith
      · exact ⟨k, hgood, hkR.le⟩
  · rintro ⟨k, hk1, hk2⟩ j
    by_cases hjk : j ≤ k
    · right
      have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have := mul_le_mul_of_nonneg_right this hP0.le
      linarith
    · left
      have : ((k + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j)
      have := mul_le_mul_of_nonneg_right this hP0.le
      linarith

theorem integral_Ico_G_raw {P m δ : ℝ} (hP : 2 < P) (hm : 0 ≤ m) (hδ : 0 < δ) :
    ∫ u in Ico (0 : ℝ) P, G_raw P m u δ = P - 2 + m := by
  have hP0 : 0 < P := lt_trans zero_lt_two hP
  have hcont := continuous_G_raw (m := m) hP0 hδ
  have hint : IntegrableOn (fun u => G_raw P m u δ) (Ico (0 : ℝ) P) volume :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hnn : ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) P), 0 ≤ G_raw P m u δ :=
    ae_of_all _ fun u => G_raw_nonneg hm hδ u
  suffices hlint : ∫⁻ u in Ico (0 : ℝ) P, ENNReal.ofReal (G_raw P m u δ) =
      ENNReal.ofReal (P - 2 + m) by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hlint
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun u => G_raw_nonneg hm hδ u)
      (by linarith)).mp hlint
  have hpdf_meas : Measurable fun w : ℝ => ENNReal.ofReal (gaussianPDF δ w) := by
    have hc : Continuous (gaussianPDF δ) := by unfold gaussianPDF; fun_prop
    exact hc.measurable.ennreal_ofReal
  have hpdf_lint1 : ∫⁻ w : ℝ, ENNReal.ofReal (gaussianPDF δ w) = 1 := by
    have hpdf_int : Integrable (gaussianPDF δ) volume :=
      Integrable.of_integral_ne_zero (by rw [integral_gaussianPDF hδ]; norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hpdf_int
      (ae_of_all _ fun w => gaussianPDF_nonneg hδ w), integral_gaussianPDF hδ, ENNReal.ofReal_one]
  -- Decompose `ENNReal.ofReal (G_raw P m u δ)` into gap part + atom part
  have hsplit_u : ∀ u : ℝ, ENNReal.ofReal (G_raw P m u δ) =
      (∫⁻ y : ℝ, ENNReal.ofReal (gapCompIndicator P y * gaussianPDF δ (u - y))) +
        ENNReal.ofReal m * ∑' k : ℤ, ENNReal.ofReal (gaussianPDF δ (u - (k : ℝ) * P)) := by
    intro u
    unfold G_raw
    have hg_nn : 0 ≤ ∫ y : ℝ, gapCompIndicator P y * gaussianPDF δ (u - y) :=
      integral_nonneg fun y => mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _)
    have ha_nn : 0 ≤ m * ∑' k : ℤ, gaussianPDF δ (u - (k : ℝ) * P) :=
      mul_nonneg hm (tsum_nonneg fun k => gaussianPDF_nonneg hδ _)
    rw [ENNReal.ofReal_add hg_nn ha_nn]
    congr 1
    · have hg_int : Integrable (fun y => gapCompIndicator P y * gaussianPDF δ (u - y)) volume := by
        have hpdf_u : Integrable (fun y => gaussianPDF δ (u - y)) volume :=
          Integrable.of_integral_ne_zero (by
            rw [integral_sub_left_eq_self (gaussianPDF δ) volume u, integral_gaussianPDF hδ]
            norm_num)
        refine hpdf_u.mono' ((measurable_gapCompIndicator P).mul
          (by have hc : Continuous fun y => gaussianPDF δ (u - y) := by unfold gaussianPDF; fun_prop
              exact hc.measurable)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _))]
        calc gapCompIndicator P y * gaussianPDF δ (u - y)
            ≤ 1 * gaussianPDF δ (u - y) :=
              mul_le_mul_of_nonneg_right (gapCompIndicator_le_one P y) (gaussianPDF_nonneg hδ _)
          _ = gaussianPDF δ (u - y) := one_mul _
      exact ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_of_all _ fun y => mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _))
    · rw [ENNReal.ofReal_mul hm,
        ENNReal.ofReal_tsum_of_nonneg (fun k => gaussianPDF_nonneg hδ _)
          (summable_gaussianPDF_periodic hP0 hδ u)]
  simp_rw [hsplit_u]
  have hmeas_atom_sum : Measurable fun u : ℝ =>
      ENNReal.ofReal m * ∑' k : ℤ, ENNReal.ofReal (gaussianPDF δ (u - (k : ℝ) * P)) := by
    refine measurable_const.mul (measurable_ennreal_tsum_int fun k => ?_)
    exact hpdf_meas.comp (measurable_id.sub measurable_const)
  have hmeas_gap_int : Measurable fun u : ℝ =>
      ∫⁻ y : ℝ, ENNReal.ofReal (gapCompIndicator P y * gaussianPDF δ (u - y)) := by
    have hc : Continuous fun u : ℝ => ∫ y : ℝ, gapCompIndicator P y * gaussianPDF δ (u - y) := by
      -- Notice `G_raw P 0 u δ = ∫ y, gapCompIndicator P y * gaussianPDF δ (u - y)`!
      simpa [G_raw] using continuous_G_raw (m := 0) hP0 hδ
    have heq : (fun u : ℝ =>
        ∫⁻ y : ℝ, ENNReal.ofReal (gapCompIndicator P y * gaussianPDF δ (u - y))) =
        fun u : ℝ => ENNReal.ofReal (∫ y : ℝ, gapCompIndicator P y * gaussianPDF δ (u - y)) := by
      funext u
      have := hsplit_u u
      -- Wait: directly use `G_raw P 0 u δ`
      have h0 : G_raw P 0 u δ = ∫ y : ℝ, gapCompIndicator P y * gaussianPDF δ (u - y) := by
        simp [G_raw]
      have hg_int : Integrable (fun y => gapCompIndicator P y * gaussianPDF δ (u - y)) volume := by
        have hpdf_u : Integrable (fun y => gaussianPDF δ (u - y)) volume :=
          Integrable.of_integral_ne_zero (by
            rw [integral_sub_left_eq_self (gaussianPDF δ) volume u, integral_gaussianPDF hδ]
            norm_num)
        refine hpdf_u.mono' ((measurable_gapCompIndicator P).mul
          (by have hc' : Continuous fun y => gaussianPDF δ (u - y) := by unfold gaussianPDF; fun_prop
              exact hc'.measurable)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _))]
        calc gapCompIndicator P y * gaussianPDF δ (u - y)
            ≤ 1 * gaussianPDF δ (u - y) :=
              mul_le_mul_of_nonneg_right (gapCompIndicator_le_one P y) (gaussianPDF_nonneg hδ _)
          _ = gaussianPDF δ (u - y) := one_mul _
      exact (ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_of_all _ fun y =>
          mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _))).symm
    rw [heq]
    exact hc.measurable.ennreal_ofReal
  rw [lintegral_add_left hmeas_gap_int]
  -- Atom integral over `[0, P)` equals `m`
  have hatom_part : ∫⁻ u in Ico (0 : ℝ) P,
      ENNReal.ofReal m * ∑' k : ℤ, ENNReal.ofReal (gaussianPDF δ (u - (k : ℝ) * P)) =
      ENNReal.ofReal m := by
    have htsum_meas : Measurable fun u : ℝ =>
        ∑' k : ℤ, ENNReal.ofReal (gaussianPDF δ (u - (k : ℝ) * P)) :=
      measurable_ennreal_tsum_int fun k => hpdf_meas.comp (measurable_id.sub measurable_const)
    rw [lintegral_const_mul _ htsum_meas]
    have hshift0 := lintegral_Ico_tsum_periodic_shift hP0 hpdf_meas 0
    simp only [sub_zero] at hshift0
    rw [hshift0, hpdf_lint1, mul_one]
  -- Gap integral over `[0, P)` equals `P - 2`
  have hgap_part : ∫⁻ u in Ico (0 : ℝ) P,
      ∫⁻ y : ℝ, ENNReal.ofReal (gapCompIndicator P y * gaussianPDF δ (u - y)) =
      ENNReal.ofReal (P - 2) := by
    let B_k : ℤ → Set ℝ := fun k => Icc ((k : ℝ) * P + 1) (((k + 1 : ℤ) : ℝ) * P - 1)
    have hdisjB : Pairwise fun k j => Disjoint (B_k k) (B_k j) := by
      intro k j hkj
      rw [Set.disjoint_left]
      intro y hyk hyj
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have hk1 : ((k + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
        have := mul_le_mul_of_nonneg_right hk1 hP0.le
        linarith [hyk.2, hyj.1]
      · have hj1 : ((j + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        have := mul_le_mul_of_nonneg_right hj1 hP0.le
        linarith [hyj.2, hyk.1]
    have hgap_u : ∀ u : ℝ,
        ∫⁻ y : ℝ, ENNReal.ofReal (gapCompIndicator P y * gaussianPDF δ (u - y)) =
        ∫⁻ z in Icc (1 : ℝ) (P - 1),
          ∑' k : ℤ, ENNReal.ofReal (gaussianPDF δ ((u - z) - (k : ℝ) * P)) := by
      intro u
      have hind_u : (fun y : ℝ => ENNReal.ofReal (gapCompIndicator P y * gaussianPDF δ (u - y))) =
          (periodicGapSet P)ᶜ.indicator (fun y => ENNReal.ofReal (gaussianPDF δ (u - y))) := by
        funext y
        by_cases hy : y ∈ (periodicGapSet P)ᶜ <;> simp [gapCompIndicator, hy]
      have hgap_m : MeasurableSet (periodicGapSet P) :=
        MeasurableSet.iUnion fun _ => measurableSet_Ioo
      rw [hind_u, lintegral_indicator hgap_m.compl,
        periodicGapSet_compl_eq_iUnion_Icc hP,
        lintegral_iUnion (fun _ => measurableSet_Icc) hdisjB]
      have hblock : ∀ k : ℤ,
          ∫⁻ y in B_k k, ENNReal.ofReal (gaussianPDF δ (u - y)) =
            ∫⁻ z in Icc (1 : ℝ) (P - 1),
              ENNReal.ofReal (gaussianPDF δ ((u - z) - (k : ℝ) * P)) := by
        intro k
        have hind_k : (fun z : ℝ => (B_k k).indicator
            (fun y => ENNReal.ofReal (gaussianPDF δ (u - y))) (z + (k : ℝ) * P)) =
            (Icc (1 : ℝ) (P - 1)).indicator
              (fun z => ENNReal.ofReal (gaussianPDF δ ((u - z) - (k : ℝ) * P))) := by
          funext z
          have hmem : z + (k : ℝ) * P ∈ B_k k ↔ z ∈ Icc (1 : ℝ) (P - 1) := by
            simp only [B_k, mem_Icc]
            push_cast
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          have hval : u - (z + (k : ℝ) * P) = (u - z) - (k : ℝ) * P := by ring
          by_cases hz : z ∈ Icc (1 : ℝ) (P - 1)
          · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz, hval]
          · rw [indicator_of_notMem (mt hmem.mp hz), indicator_of_notMem hz]
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
          ← lintegral_add_right_eq_self
            ((B_k k).indicator (fun y => ENNReal.ofReal (gaussianPDF δ (u - y)))) ((k : ℝ) * P),
          hind_k]
      rw [tsum_congr hblock]
      exact (lintegral_tsum fun k =>
        (hpdf_meas.comp ((measurable_const.sub measurable_id).sub measurable_const)).aemeasurable).symm
    simp_rw [hgap_u]
    have hprod_meas : Measurable fun p : ℝ × ℝ =>
        ∑' k : ℤ, ENNReal.ofReal (gaussianPDF δ ((p.1 - p.2) - (k : ℝ) * P)) :=
      measurable_ennreal_tsum_int fun k =>
        hpdf_meas.comp ((measurable_fst.sub measurable_snd).sub measurable_const)
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    have hinner : ∀ z : ℝ,
        ∫⁻ u in Ico (0 : ℝ) P,
          ∑' k : ℤ, ENNReal.ofReal (gaussianPDF δ ((u - z) - (k : ℝ) * P)) = 1 := by
      intro z
      rw [lintegral_Ico_tsum_periodic_shift hP0 hpdf_meas z, hpdf_lint1]
    simp_rw [hinner, setLIntegral_one, Real.volume_Icc]
    congr 1
    ring
  rw [hgap_part, hatom_part, ← ENNReal.ofReal_add (by linarith) hm]

theorem integral_gaussianPDF_conv {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hab : a ^ 2 + b ^ 2 = s ^ 2) (u w : ℝ) :
    ∫ v : ℝ, gaussianPDF a (u - v) * gaussianPDF b (v - w) = gaussianPDF s (u - w) := by
  let z := u - w
  have hshift_eq : (fun v : ℝ => gaussianPDF a (u - (v + w)) * gaussianPDF b ((v + w) - w)) =
      fun v : ℝ => gaussianPDF a (z - v) * gaussianPDF b v := by
    funext v
    dsimp [z]
    have e1 : u - (v + w) = u - w - v := by ring
    have e2 : v + w - w = v := by ring
    rw [e1, e2]
  rw [← integral_add_right_eq_self (fun v => gaussianPDF a (u - v) * gaussianPDF b (v - w)) w,
    hshift_eq]
  unfold gaussianPDF
  let c : ℝ := (s / (a * b)) ^ 2 / 2
  let m0 : ℝ := (b ^ 2 / s ^ 2) * z
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have halg : ∀ v : ℝ,
      -(z - v) ^ 2 / (2 * a ^ 2) + (-v ^ 2 / (2 * b ^ 2)) =
        -z ^ 2 / (2 * s ^ 2) + (-c * (v - m0) ^ 2) := by
    intro v
    dsimp [c, m0]
    have hs2 : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
    have ha2 : a ^ 2 ≠ 0 := (pow_pos ha 2).ne'
    have hb2 : b ^ 2 ≠ 0 := (pow_pos hb 2).ne'
    field_simp [ha.ne', hb.ne', hs.ne']
    rw [← hab]
    ring
  have hfun : (fun v : ℝ =>
      (a * √(2 * π))⁻¹ * rexp (-(z - v) ^ 2 / (2 * a ^ 2)) *
        ((b * √(2 * π))⁻¹ * rexp (-v ^ 2 / (2 * b ^ 2)))) =
      fun v : ℝ =>
        ((a * √(2 * π))⁻¹ * (b * √(2 * π))⁻¹ * rexp (-z ^ 2 / (2 * s ^ 2))) *
          rexp (-c * (v - m0) ^ 2) := by
    funext v
    have hexp : rexp (-(z - v) ^ 2 / (2 * a ^ 2)) * rexp (-v ^ 2 / (2 * b ^ 2)) =
        rexp (-z ^ 2 / (2 * s ^ 2)) * rexp (-c * (v - m0) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, halg v]
    calc (a * √(2 * π))⁻¹ * rexp (-(z - v) ^ 2 / (2 * a ^ 2)) *
          ((b * √(2 * π))⁻¹ * rexp (-v ^ 2 / (2 * b ^ 2)))
        = (a * √(2 * π))⁻¹ * (b * √(2 * π))⁻¹ *
            (rexp (-(z - v) ^ 2 / (2 * a ^ 2)) * rexp (-v ^ 2 / (2 * b ^ 2))) := by ring
      _ = ((a * √(2 * π))⁻¹ * (b * √(2 * π))⁻¹ * rexp (-z ^ 2 / (2 * s ^ 2))) *
            rexp (-c * (v - m0) ^ 2) := by rw [hexp]; ring
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun v : ℝ => rexp (-c * v ^ 2)) m0, integral_gaussian c]
  have hsqrt : √(π / c) = (a * b / s) * √(2 * π) := by
    have heq_div : π / c = ((a * b / s) * √(2 * π)) ^ 2 := by
      dsimp [c]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ha.ne', hb.ne', hs.ne']
    rw [heq_div, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  dsimp [z]
  have hrt : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [ha.ne', hb.ne', hs.ne', hrt]

theorem heatKernel1D_conv_G_raw {P m δ s' s : ℝ} (hP : 0 < P) (hm : 0 ≤ m)
    (hδ : 0 < δ) (hs' : 0 < s') (hs : 0 < s) (hsq : δ ^ 2 + s' ^ 2 = s ^ 2) (u : ℝ) :
    ∫ v : ℝ, heatKernel1D (s' ^ 2 / 2) (u - v) * G_raw P m v δ = G_raw P m u s := by
  simp_rw [← gaussianPDF_eq_heatKernel1D hs']
  obtain ⟨M_g, _, hM_g⟩ := periodic_exists_bound hP (continuous_G_raw hP hδ)
    (G_raw_periodic P m δ)
  have hpdf_s'_int : Integrable (fun v => gaussianPDF s' (u - v)) volume :=
    Integrable.of_integral_ne_zero (by
      rw [integral_sub_left_eq_self (gaussianPDF s') volume u, integral_gaussianPDF hs']
      norm_num)
  have hint_conv : Integrable (fun v => gaussianPDF s' (u - v) * G_raw P m v δ) volume := by
    refine (hpdf_s'_int.const_mul M_g).mono' ?_ (ae_of_all _ fun v => ?_)
    · have hc1 : Continuous fun v => gaussianPDF s' (u - v) := by unfold gaussianPDF; fun_prop
      exact (hc1.mul (continuous_G_raw hP hδ)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDF_nonneg hs' _) (G_raw_nonneg hm hδ v))]
      have hle : G_raw P m v δ ≤ M_g := (le_abs_self _).trans (hM_g v)
      calc gaussianPDF s' (u - v) * G_raw P m v δ
          ≤ gaussianPDF s' (u - v) * M_g :=
            mul_le_mul_of_nonneg_left hle (gaussianPDF_nonneg hs' _)
        _ = M_g * gaussianPDF s' (u - v) := mul_comm _ _
  suffices hlint : ∫⁻ v : ℝ, ENNReal.ofReal (gaussianPDF s' (u - v) * G_raw P m v δ) =
      ENNReal.ofReal (G_raw P m u s) by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_conv
      (ae_of_all _ fun v => mul_nonneg (gaussianPDF_nonneg hs' _) (G_raw_nonneg hm hδ v))] at hlint
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun v => mul_nonneg (gaussianPDF_nonneg hs' _) (G_raw_nonneg hm hδ v))
      (G_raw_nonneg hm hs u)).mp hlint
  have hconv_lint : ∀ w : ℝ,
      ∫⁻ v : ℝ, ENNReal.ofReal (gaussianPDF s' (u - v)) * ENNReal.ofReal (gaussianPDF δ (v - w)) =
        ENNReal.ofReal (gaussianPDF s (u - w)) := by
    intro w
    have hprod_int : Integrable (fun v => gaussianPDF s' (u - v) * gaussianPDF δ (v - w)) volume :=
      Integrable.of_integral_ne_zero (by
        rw [integral_gaussianPDF_conv hs' hδ hs (by linarith) u w]
        exact (gaussianPDF_pos hs (u - w)).ne')
    simp_rw [← ENNReal.ofReal_mul (gaussianPDF_nonneg hs' _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun v => mul_nonneg (gaussianPDF_nonneg hs' _) (gaussianPDF_nonneg hδ _)),
      integral_gaussianPDF_conv hs' hδ hs (by linarith) u w]
  have hsplit_v : ∀ v : ℝ,
      ENNReal.ofReal (gaussianPDF s' (u - v) * G_raw P m v δ) =
        (∫⁻ y : ℝ, ENNReal.ofReal (gapCompIndicator P y) *
          (ENNReal.ofReal (gaussianPDF s' (u - v)) * ENNReal.ofReal (gaussianPDF δ (v - y)))) +
        ENNReal.ofReal m * ∑' k : ℤ,
          (ENNReal.ofReal (gaussianPDF s' (u - v)) *
            ENNReal.ofReal (gaussianPDF δ (v - (k : ℝ) * P))) := by
    intro v
    rw [ENNReal.ofReal_mul (gaussianPDF_nonneg hs' _)]
    unfold G_raw
    have hg_nn : 0 ≤ ∫ y : ℝ, gapCompIndicator P y * gaussianPDF δ (v - y) :=
      integral_nonneg fun y => mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _)
    have ha_nn : 0 ≤ m * ∑' k : ℤ, gaussianPDF δ (v - (k : ℝ) * P) :=
      mul_nonneg hm (tsum_nonneg fun k => gaussianPDF_nonneg hδ _)
    rw [ENNReal.ofReal_add hg_nn ha_nn, mul_add]
    congr 1
    · have hg_int : Integrable (fun y => gapCompIndicator P y * gaussianPDF δ (v - y)) volume := by
        have hpdf_v : Integrable (fun y => gaussianPDF δ (v - y)) volume :=
          Integrable.of_integral_ne_zero (by
            rw [integral_sub_left_eq_self (gaussianPDF δ) volume v, integral_gaussianPDF hδ]
            norm_num)
        refine hpdf_v.mono' ((measurable_gapCompIndicator P).mul
          (by have hc' : Continuous fun y => gaussianPDF δ (v - y) := by unfold gaussianPDF; fun_prop
              exact hc'.measurable)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _))]
        calc gapCompIndicator P y * gaussianPDF δ (v - y)
            ≤ 1 * gaussianPDF δ (v - y) :=
              mul_le_mul_of_nonneg_right (gapCompIndicator_le_one P y) (gaussianPDF_nonneg hδ _)
          _ = gaussianPDF δ (v - y) := one_mul _
      rw [ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_of_all _ fun y => mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _))]
      have hmeas_y : Measurable fun y : ℝ =>
          ENNReal.ofReal (gapCompIndicator P y * gaussianPDF δ (v - y)) := by
        have hc' : Continuous fun y => gaussianPDF δ (v - y) := by unfold gaussianPDF; fun_prop
        exact ((measurable_gapCompIndicator P).mul hc'.measurable).ennreal_ofReal
      rw [← lintegral_const_mul _ hmeas_y]
      refine lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_mul (gapCompIndicator_nonneg P y), mul_left_comm]
    · rw [ENNReal.ofReal_mul hm,
        ENNReal.ofReal_tsum_of_nonneg (fun k => gaussianPDF_nonneg hδ _)
          (summable_gaussianPDF_periodic hP hδ v),
        ← mul_assoc, mul_comm (ENNReal.ofReal (gaussianPDF s' (u - v))), mul_assoc,
        ENNReal.tsum_mul_left]
  simp_rw [hsplit_v]
  have hpdf_s'_meas : Measurable fun v : ℝ => ENNReal.ofReal (gaussianPDF s' (u - v)) := by
    have hc : Continuous fun v => gaussianPDF s' (u - v) := by unfold gaussianPDF; fun_prop
    exact hc.measurable.ennreal_ofReal
  have hpdf_δ_meas : Measurable fun x : ℝ => ENNReal.ofReal (gaussianPDF δ x) := by
    have hc : Continuous (gaussianPDF δ) := by unfold gaussianPDF; fun_prop
    exact hc.measurable.ennreal_ofReal
  have hmeas_part1 : Measurable fun v : ℝ =>
      ∫⁻ y : ℝ, ENNReal.ofReal (gapCompIndicator P y) *
        (ENNReal.ofReal (gaussianPDF s' (u - v)) * ENNReal.ofReal (gaussianPDF δ (v - y))) := by
    have hc : Continuous fun v : ℝ =>
        gaussianPDF s' (u - v) * G_raw P 0 v δ := by
      have hc1 : Continuous fun v => gaussianPDF s' (u - v) := by unfold gaussianPDF; fun_prop
      exact hc1.mul (continuous_G_raw hP hδ)
    have heq0 : (fun v : ℝ =>
        ∫⁻ y : ℝ, ENNReal.ofReal (gapCompIndicator P y) *
          (ENNReal.ofReal (gaussianPDF s' (u - v)) * ENNReal.ofReal (gaussianPDF δ (v - y)))) =
        fun v : ℝ => ENNReal.ofReal (gaussianPDF s' (u - v) * G_raw P 0 v δ) := by
      funext v
      -- Specialized from `hsplit_v` with `m = 0`:
      have hv0 : ENNReal.ofReal (gaussianPDF s' (u - v) * G_raw P 0 v δ) =
          ENNReal.ofReal (gaussianPDF s' (u - v)) *
            ENNReal.ofReal (∫ y : ℝ, gapCompIndicator P y * gaussianPDF δ (v - y)) := by
        rw [ENNReal.ofReal_mul (gaussianPDF_nonneg hs' _)]
        simp [G_raw]
      rw [hv0]
      have hg_int : Integrable (fun y => gapCompIndicator P y * gaussianPDF δ (v - y)) volume := by
        have hpdf_v : Integrable (fun y => gaussianPDF δ (v - y)) volume :=
          Integrable.of_integral_ne_zero (by
            rw [integral_sub_left_eq_self (gaussianPDF δ) volume v, integral_gaussianPDF hδ]
            norm_num)
        refine hpdf_v.mono' ((measurable_gapCompIndicator P).mul
          (by have hc' : Continuous fun y => gaussianPDF δ (v - y) := by unfold gaussianPDF; fun_prop
              exact hc'.measurable)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _))]
        calc gapCompIndicator P y * gaussianPDF δ (v - y)
            ≤ 1 * gaussianPDF δ (v - y) :=
              mul_le_mul_of_nonneg_right (gapCompIndicator_le_one P y) (gaussianPDF_nonneg hδ _)
          _ = gaussianPDF δ (v - y) := one_mul _
      rw [ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_of_all _ fun y => mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hδ _))]
      have hmeas_y : Measurable fun y : ℝ =>
          ENNReal.ofReal (gapCompIndicator P y * gaussianPDF δ (v - y)) := by
        have hc' : Continuous fun y => gaussianPDF δ (v - y) := by unfold gaussianPDF; fun_prop
        exact ((measurable_gapCompIndicator P).mul hc'.measurable).ennreal_ofReal
      rw [← lintegral_const_mul _ hmeas_y]
      refine lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_mul (gapCompIndicator_nonneg P y), mul_left_comm]
    rw [heq0]
    exact hc.measurable.ennreal_ofReal
  rw [lintegral_add_left hmeas_part1]
  -- Swap `v` and `y` in part 1, and `v` and `k` in part 2
  have hp1 : ∫⁻ v : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (gapCompIndicator P y) *
        (ENNReal.ofReal (gaussianPDF s' (u - v)) * ENNReal.ofReal (gaussianPDF δ (v - y))) =
      ENNReal.ofReal (∫ y : ℝ, gapCompIndicator P y * gaussianPDF s (u - y)) := by
    have hprod_meas : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal (gapCompIndicator P p.2) *
          (ENNReal.ofReal (gaussianPDF s' (u - p.1)) *
            ENNReal.ofReal (gaussianPDF δ (p.1 - p.2))) :=
      (((measurable_gapCompIndicator P).ennreal_ofReal).comp measurable_snd).mul
        ((hpdf_s'_meas.comp measurable_fst).mul
          (hpdf_δ_meas.comp (measurable_fst.sub measurable_snd)))
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    have hinner : ∀ y : ℝ,
        ∫⁻ v : ℝ, ENNReal.ofReal (gapCompIndicator P y) *
          (ENNReal.ofReal (gaussianPDF s' (u - v)) * ENNReal.ofReal (gaussianPDF δ (v - y))) =
        ENNReal.ofReal (gapCompIndicator P y * gaussianPDF s (u - y)) := by
      intro y
      have hm_in : Measurable fun v : ℝ =>
          ENNReal.ofReal (gaussianPDF s' (u - v)) * ENNReal.ofReal (gaussianPDF δ (v - y)) :=
        hpdf_s'_meas.mul (hpdf_δ_meas.comp (measurable_id.sub measurable_const))
      rw [lintegral_const_mul _ hm_in, hconv_lint y,
        ← ENNReal.ofReal_mul (gapCompIndicator_nonneg P y)]
    simp_rw [hinner]
    have hg_int_s : Integrable (fun y => gapCompIndicator P y * gaussianPDF s (u - y)) volume := by
      have hpdf_u : Integrable (fun y => gaussianPDF s (u - y)) volume :=
        integrable_gaussianPDF_sub hs u
      refine hpdf_u.mono' ((measurable_gapCompIndicator P).mul
        (by have hc' : Continuous fun y => gaussianPDF s (u - y) := by unfold gaussianPDF; fun_prop
            exact hc'.measurable)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hs _))]
      calc gapCompIndicator P y * gaussianPDF s (u - y)
          ≤ 1 * gaussianPDF s (u - y) :=
            mul_le_mul_of_nonneg_right (gapCompIndicator_le_one P y) (gaussianPDF_nonneg hs _)
        _ = gaussianPDF s (u - y) := one_mul _
    exact (ofReal_integral_eq_lintegral_ofReal hg_int_s
      (ae_of_all _ fun y => mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hs _))).symm
  have hp2 : ∫⁻ v : ℝ, ENNReal.ofReal m * ∑' k : ℤ,
        (ENNReal.ofReal (gaussianPDF s' (u - v)) *
          ENNReal.ofReal (gaussianPDF δ (v - (k : ℝ) * P))) =
      ENNReal.ofReal (m * ∑' k : ℤ, gaussianPDF s (u - (k : ℝ) * P)) := by
    have hm_k : ∀ k : ℤ, Measurable fun v : ℝ =>
        ENNReal.ofReal (gaussianPDF s' (u - v)) *
          ENNReal.ofReal (gaussianPDF δ (v - (k : ℝ) * P)) :=
      fun k => hpdf_s'_meas.mul (hpdf_δ_meas.comp (measurable_id.sub measurable_const))
    have htsum_meas : Measurable fun v : ℝ => ∑' k : ℤ,
        (ENNReal.ofReal (gaussianPDF s' (u - v)) *
          ENNReal.ofReal (gaussianPDF δ (v - (k : ℝ) * P))) :=
      measurable_ennreal_tsum_int hm_k
    rw [lintegral_const_mul _ htsum_meas, lintegral_tsum fun k => (hm_k k).aemeasurable]
    simp_rw [hconv_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => gaussianPDF_nonneg hs _)
      (summable_gaussianPDF_periodic hP hs u), ← ENNReal.ofReal_mul hm]
  rw [hp1, hp2, ← ENNReal.ofReal_add
    (integral_nonneg fun y => mul_nonneg (gapCompIndicator_nonneg P y) (gaussianPDF_nonneg hs _))
    (mul_nonneg hm (tsum_nonneg fun k => gaussianPDF_nonneg hs _))]
  rfl

theorem integral_compl_Icc_heatKernel1D_le {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (u : ℝ) :
    ∫ v in (Icc (u - R) (u + R))ᶜ, heatKernel1D t (u - v) ≤ √2 * rexp (-R ^ 2 / (8 * t)) := by
  have hk1_int : Integrable (fun v : ℝ => heatKernel1D t (u - v)) volume :=
    Integrable.of_integral_ne_zero (by
      rw [integral_sub_left_eq_self (heatKernel1D t) volume u, integral_heatKernel1D ht]
      norm_num)
  have hk2_int : Integrable (fun v : ℝ => heatKernel1D (2 * t) (u - v)) volume :=
    Integrable.of_integral_ne_zero (by
      rw [integral_sub_left_eq_self (heatKernel1D (2 * t)) volume u,
        integral_heatKernel1D (by positivity)]
      norm_num)
  have hpt : ∀ v ∈ (Icc (u - R) (u + R))ᶜ,
      heatKernel1D t (u - v) ≤ √2 * rexp (-R ^ 2 / (8 * t)) * heatKernel1D (2 * t) (u - v) := by
    intro v hv
    have huv : R ≤ |u - v| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hv
      rcases hv with hv | hv
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    have huv2 : R ^ 2 ≤ (u - v) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hR huv 2
    unfold heatKernel1D
    have hpow : (4 * π * t) ^ (-(1 / 2 : ℝ)) = √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) := by
      have hmul : 4 * π * (2 * t) = (4 * π * t) * 2 := by ring
      rw [hmul, Real.mul_rpow (by positivity) zero_le_two]
      have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (√2)⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg zero_le_two, one_div]
      rw [h2]
      have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp
    have hexp : rexp (-(u - v) ^ 2 / (4 * t)) ≤
        rexp (-R ^ 2 / (8 * t)) * rexp (-(u - v) ^ 2 / (4 * (2 * t))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hle := div_le_div_of_nonneg_right huv2 (by positivity : 0 ≤ 8 * t)
      have hneg : -(u - v) ^ 2 / (8 * t) ≤ -R ^ 2 / (8 * t) := by
        rw [neg_div, neg_div]
        exact neg_le_neg hle
      have hsplit : -(u - v) ^ 2 / (4 * t) =
          -(u - v) ^ 2 / (8 * t) + (-(u - v) ^ 2 / (4 * (2 * t))) := by
        field_simp [ht.ne']
        ring
      linarith
    calc (4 * π * t) ^ (-(1 / 2 : ℝ)) * rexp (-(u - v) ^ 2 / (4 * t))
        = √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * rexp (-(u - v) ^ 2 / (4 * t)) := by rw [hpow]
      _ ≤ √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) *
            (rexp (-R ^ 2 / (8 * t)) * rexp (-(u - v) ^ 2 / (4 * (2 * t)))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = √2 * rexp (-R ^ 2 / (8 * t)) *
            ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * rexp (-(u - v) ^ 2 / (4 * (2 * t)))) := by ring
  calc ∫ v in (Icc (u - R) (u + R))ᶜ, heatKernel1D t (u - v)
      ≤ ∫ v in (Icc (u - R) (u + R))ᶜ,
          √2 * rexp (-R ^ 2 / (8 * t)) * heatKernel1D (2 * t) (u - v) :=
        setIntegral_mono_on hk1_int.integrableOn (hk2_int.const_mul _).integrableOn
          measurableSet_Icc.compl hpt
    _ ≤ ∫ v : ℝ, √2 * rexp (-R ^ 2 / (8 * t)) * heatKernel1D (2 * t) (u - v) :=
        setIntegral_le_integral (hk2_int.const_mul _)
          (ae_of_all _ fun v => mul_nonneg (by positivity) (heatKernel1D_pos (by positivity) _).le)
    _ = √2 * rexp (-R ^ 2 / (8 * t)) := by
        rw [integral_const_mul, integral_sub_left_eq_self (heatKernel1D (2 * t)) volume u,
          integral_heatKernel1D (by positivity), mul_one]

theorem G_raw_ge_of_mem_bridge {P m δ η u : ℝ} (hP : 2 < P) (hm : 0 ≤ m) (hδ : 0 < δ)
    (hη : 0 < η) (_hηP : 1 + η < P - 1 - η)
    (hu : u - (⌊u / P⌋ : ℝ) * P ∈ Icc (1 + η) (P - 1 - η)) :
    1 - √2 * rexp (-η ^ 2 / (4 * δ ^ 2)) ≤ G_raw P m u δ := by
  let u₀ := u - (⌊u / P⌋ : ℝ) * P
  rw [← periodic_sub_int_mul (G_raw_periodic P m δ) u ⌊u / P⌋]
  change 1 - √2 * rexp (-η ^ 2 / (4 * δ ^ 2)) ≤ G_raw P m u₀ δ
  unfold G_raw
  have hatom_nn : 0 ≤ m * ∑' k : ℤ, gaussianPDF δ (u₀ - (k : ℝ) * P) :=
    mul_nonneg hm (tsum_nonneg fun k => gaussianPDF_nonneg hδ _)
  have hpdf_int : Integrable (fun y : ℝ => heatKernel1D (δ ^ 2 / 2) (u₀ - y)) volume :=
    Integrable.of_integral_ne_zero (by
      rw [integral_sub_left_eq_self (heatKernel1D (δ ^ 2 / 2)) volume u₀,
        integral_heatKernel1D (by positivity)]
      norm_num)
  have hg_int : Integrable (fun y : ℝ => gapCompIndicator P y * gaussianPDF δ (u₀ - y)) volume := by
    simp_rw [gaussianPDF_eq_heatKernel1D hδ]
    refine hpdf_int.mono' ((measurable_gapCompIndicator P).mul
      (by have hc' : Continuous fun y => heatKernel1D (δ ^ 2 / 2) (u₀ - y) := by
            unfold heatKernel1D; fun_prop
          exact hc'.measurable)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gapCompIndicator_nonneg P y)
      (heatKernel1D_pos (by positivity) _).le)]
    calc gapCompIndicator P y * heatKernel1D (δ ^ 2 / 2) (u₀ - y)
        ≤ 1 * heatKernel1D (δ ^ 2 / 2) (u₀ - y) :=
          mul_le_mul_of_nonneg_right (gapCompIndicator_le_one P y)
            (heatKernel1D_pos (by positivity) _).le
      _ = heatKernel1D (δ ^ 2 / 2) (u₀ - y) := one_mul _
  have hsub_compl : Icc (u₀ - η) (u₀ + η) ⊆ (periodicGapSet P)ᶜ := by
    rw [periodicGapSet_compl_eq_iUnion_Icc hP]
    intro y hy
    rw [mem_iUnion]
    refine ⟨0, ?_⟩
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_one, one_mul, mem_Icc]
    exact ⟨by linarith [hu.1, hy.1], by linarith [hu.2, hy.2]⟩
  have hgap_ge : ∫ y in Icc (u₀ - η) (u₀ + η), heatKernel1D (δ ^ 2 / 2) (u₀ - y) ≤
      ∫ y : ℝ, gapCompIndicator P y * gaussianPDF δ (u₀ - y) := by
    calc ∫ y in Icc (u₀ - η) (u₀ + η), heatKernel1D (δ ^ 2 / 2) (u₀ - y)
        = ∫ y in Icc (u₀ - η) (u₀ + η), gapCompIndicator P y * gaussianPDF δ (u₀ - y) := by
          refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
          rw [gaussianPDF_eq_heatKernel1D hδ]
          unfold gapCompIndicator
          rw [indicator_of_mem (hsub_compl hy), one_mul]
      _ ≤ ∫ y : ℝ, gapCompIndicator P y * gaussianPDF δ (u₀ - y) :=
          setIntegral_le_integral hg_int
            (ae_of_all _ fun y => mul_nonneg (gapCompIndicator_nonneg P y)
              (gaussianPDF_nonneg hδ _))
  have hsplit := integral_add_compl (s := Icc (u₀ - η) (u₀ + η)) measurableSet_Icc hpdf_int
  have htot : ∫ y : ℝ, heatKernel1D (δ ^ 2 / 2) (u₀ - y) = 1 := by
    rw [integral_sub_left_eq_self (heatKernel1D (δ ^ 2 / 2)) volume u₀,
      integral_heatKernel1D (by positivity)]
  have htail := integral_compl_Icc_heatKernel1D_le (t := δ ^ 2 / 2) (by positivity) hη.le u₀
  have hrew : -η ^ 2 / (8 * (δ ^ 2 / 2)) = -η ^ 2 / (4 * δ ^ 2) := by
    field_simp [hδ.ne']
    ring
  rw [hrew] at htail
  linarith

theorem small_time_persistence_1D {g : ℝ → ℝ} {P M_g : ℝ} (hP : 0 < P)
    (hcont : Continuous g) (hg : Function.Periodic g P) (hM1 : 1 ≤ M_g) (hM : ∀ v, |g v| ≤ M_g)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ τ_min : ℝ, 0 < τ_min ∧ ∀ τ ∈ Ioc (0 : ℝ) τ_min, ∀ u : ℝ,
      |(∫ v : ℝ, heatKernel1D τ (u - v) * g v) - g u| ≤ ε' := by
  have huc := periodic_uniformContinuous hP hcont hg
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := huc (ε' / 2) (by positivity)
  let η_uc : ℝ := δ₀ / 2
  have hη_uc : 0 < η_uc := by dsimp [η_uc]; positivity
  let B_log : ℝ := max 1 (Real.log (8 * M_g / ε'))
  have hB_pos : 0 < B_log := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let τ_min : ℝ := η_uc ^ 2 / (8 * B_log)
  refine ⟨τ_min, by dsimp [τ_min]; positivity, fun τ hτ u => ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hk_int : Integrable (fun v : ℝ => heatKernel1D τ (u - v)) volume :=
    Integrable.of_integral_ne_zero (by
      rw [integral_sub_left_eq_self (heatKernel1D τ) volume u, integral_heatKernel1D hτ0]
      norm_num)
  have hg_int : Integrable (fun v : ℝ => heatKernel1D τ (u - v) * g v) volume := by
    refine (hk_int.const_mul M_g).mono' ?_ (ae_of_all _ fun v => ?_)
    · have hc1 : Continuous fun v => heatKernel1D τ (u - v) := by unfold heatKernel1D; fun_prop
      exact (hc1.mul hcont).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (heatKernel1D_pos hτ0 _).le, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM v) (heatKernel1D_pos hτ0 _).le
  have hdiff_int : Integrable (fun v : ℝ => heatKernel1D τ (u - v) * |g v - g u|) volume := by
    refine (hk_int.const_mul (2 * M_g)).mono' ?_ (ae_of_all _ fun v => ?_)
    · have hc1 : Continuous fun v => heatKernel1D τ (u - v) * |g v - g u| := by
        unfold heatKernel1D; fun_prop
      exact hc1.aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (heatKernel1D_pos hτ0 _).le, Real.norm_of_nonneg (abs_nonneg _),
        mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (heatKernel1D_pos hτ0 _).le
      linarith [abs_sub (g v) (g u), hM v, hM u]
  have htot : ∫ v : ℝ, heatKernel1D τ (u - v) = 1 := by
    rw [integral_sub_left_eq_self (heatKernel1D τ) volume u, integral_heatKernel1D hτ0]
  have hsub_eq : (∫ v : ℝ, heatKernel1D τ (u - v) * g v) - g u =
      ∫ v : ℝ, heatKernel1D τ (u - v) * (g v - g u) := by
    have hc_int : Integrable (fun v : ℝ => heatKernel1D τ (u - v) * g u) volume :=
      hk_int.mul_const (g u)
    have h1 := integral_sub hg_int hc_int
    have h2 : ∫ v : ℝ, heatKernel1D τ (u - v) * g u = g u := by
      rw [integral_mul_const, htot, one_mul]
    rw [h2] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    ring
  rw [hsub_eq]
  have habs_le : |(∫ v : ℝ, heatKernel1D τ (u - v) * (g v - g u))| ≤
      ∫ v : ℝ, heatKernel1D τ (u - v) * |g v - g u| := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun v => ?_))
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (heatKernel1D_pos hτ0 _).le, Real.norm_eq_abs]
  have hsplit := integral_add_compl (s := Icc (u - η_uc) (u + η_uc)) measurableSet_Icc hdiff_int
  have hnear : ∫ v in Icc (u - η_uc) (u + η_uc), heatKernel1D τ (u - v) * |g v - g u| ≤ ε' / 2 := by
    calc ∫ v in Icc (u - η_uc) (u + η_uc), heatKernel1D τ (u - v) * |g v - g u|
        ≤ ∫ v in Icc (u - η_uc) (u + η_uc), heatKernel1D τ (u - v) * (ε' / 2) := by
          refine setIntegral_mono_on hdiff_int.integrableOn (hk_int.mul_const _).integrableOn
            measurableSet_Icc fun v hv => mul_le_mul_of_nonneg_left ?_ (heatKernel1D_pos hτ0 _).le
          have hdist : dist v u < δ₀ := by
            rw [Real.dist_eq]
            have : |v - u| ≤ η_uc := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
            dsimp [η_uc] at this
            linarith
          exact (Real.dist_eq (g v) (g u) ▸ hδ₀_prop hdist).le
      _ ≤ ∫ v : ℝ, heatKernel1D τ (u - v) * (ε' / 2) :=
          setIntegral_le_integral (hk_int.mul_const _)
            (ae_of_all _ fun v => mul_nonneg (heatKernel1D_pos hτ0 _).le (by positivity))
      _ = ε' / 2 := by rw [integral_mul_const, htot, one_mul]
  have hfar : ∫ v in (Icc (u - η_uc) (u + η_uc))ᶜ, heatKernel1D τ (u - v) * |g v - g u| ≤ ε' / 2 := by
    calc ∫ v in (Icc (u - η_uc) (u + η_uc))ᶜ, heatKernel1D τ (u - v) * |g v - g u|
        ≤ ∫ v in (Icc (u - η_uc) (u + η_uc))ᶜ, (2 * M_g) * heatKernel1D τ (u - v) := by
          refine setIntegral_mono_on hdiff_int.integrableOn (hk_int.const_mul _).integrableOn
            measurableSet_Icc.compl fun v _ => ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (heatKernel1D_pos hτ0 _).le
          linarith [abs_sub (g v) (g u), hM v, hM u]
      _ = (2 * M_g) * ∫ v in (Icc (u - η_uc) (u + η_uc))ᶜ, heatKernel1D τ (u - v) :=
          integral_const_mul _ _
      _ ≤ (2 * M_g) * (√2 * rexp (-η_uc ^ 2 / (8 * τ))) :=
          mul_le_mul_of_nonneg_left (integral_compl_Icc_heatKernel1D_le hτ0 hη_uc.le u)
            (by linarith)
      _ ≤ ε' / 2 := by
          have hquo : B_log ≤ η_uc ^ 2 / (8 * τ) := by
            have h1 : η_uc ^ 2 / (8 * τ_min) ≤ η_uc ^ 2 / (8 * τ) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hτ.2])
            have h2 : η_uc ^ 2 / (8 * τ_min) = B_log := by
              dsimp [τ_min]
              field_simp [hη_uc.ne', hB_pos.ne']
            linarith
          have hexp_le : rexp (-η_uc ^ 2 / (8 * τ)) ≤ ε' / (8 * M_g) := by
            have hlog : Real.log (8 * M_g / ε') ≤ η_uc ^ 2 / (8 * τ) :=
              (le_max_right 1 _).trans hquo
            have hneg : -η_uc ^ 2 / (8 * τ) ≤ -Real.log (8 * M_g / ε') := by
              rw [neg_div]; linarith
            calc rexp (-η_uc ^ 2 / (8 * τ)) ≤ rexp (-Real.log (8 * M_g / ε')) :=
                  Real.exp_le_exp.mpr hneg
              _ = (8 * M_g / ε')⁻¹ := by
                  rw [Real.exp_neg, Real.exp_log (by positivity)]
              _ = ε' / (8 * M_g) := inv_div _ _
          have hs2_lt2 : √2 < 2 := by
            have := qSqrt2_bounds.2
            unfold qSqrt2Hi at this
            linarith
          have hprod : (2 * M_g) * (√2 * rexp (-η_uc ^ 2 / (8 * τ))) ≤
              (2 * M_g) * (2 * (ε' / (8 * M_g))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact mul_le_mul hs2_lt2.le hexp_le (Real.exp_pos _).le zero_le_two
          have hsimp : (2 * M_g) * (2 * (ε' / (8 * M_g))) = ε' / 2 := by
            field_simp [(by linarith : M_g ≠ 0)]
            ring
          linarith
  linarith

theorem heatKernel1D_neg (τ z : ℝ) : heatKernel1D τ (-z) = heatKernel1D τ z := by
  unfold heatKernel1D
  simp [even_two.neg_pow]

/-- **Integration-by-parts homogenization (`Equation (2.6)`):** For a continuous `P`-periodic
function `g` of period mean `1` (`∫_0^P (g - 1) = 0`) with `|g v - 1| ≤ M_h`, its 1D heat
evolution satisfies `|(H_τ^{(1)} g)(u) - 1| ≤ (P * M_h) / √(π * τ)` for all `τ > 0` and `u ∈ ℝ`. -/
theorem large_time_homogenization_1D {g : ℝ → ℝ} {P M_h : ℝ} (hP : 0 < P)
    (hcont : Continuous g) (hg : Function.Periodic g P)
    (hmean : ∫ w in (0 : ℝ)..P, (g w - 1) = 0) (hM : ∀ v, |g v - 1| ≤ M_h)
    {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    |(∫ y : ℝ, heatKernel1D τ (u - y) * g y) - 1| ≤ (P * M_h) / √(π * τ) := by
  have hMh_nn : 0 ≤ M_h := (abs_nonneg (g 0 - 1)).trans (hM 0)
  let h : ℝ → ℝ := fun w => g w - 1
  have h_cont : Continuous h := hcont.sub continuous_const
  have h_per : Function.Periodic h P := fun w => by dsimp [h]; rw [hg w]
  let H : ℝ → ℝ := fun y => ∫ w in (0 : ℝ)..y, h w
  have H_deriv : ∀ y : ℝ, HasDerivAt H (h y) y :=
    fun y => (h_cont.integral_hasStrictDerivAt 0 y).hasDerivAt
  have H_cont : Continuous H :=
    continuous_iff_continuousAt.mpr fun y => (H_deriv y).continuousAt
  have H_per : Function.Periodic H P := by
    intro y
    dsimp [H]
    rw [← intervalIntegral.integral_add_adjacent_intervals (h_cont.intervalIntegrable 0 P)
      (h_cont.intervalIntegrable P (y + P)), hmean, zero_add]
    have hcomp := intervalIntegral.integral_comp_add_right h P (a := 0) (b := y)
    simp only [zero_add, h_per _] at hcomp
    exact hcomp.symm
  have H_bound : ∀ y : ℝ, |H y| ≤ P * M_h := by
    have H_Icc : ∀ y ∈ Icc (0 : ℝ) P, |H y| ≤ P * M_h := by
      intro y hy
      dsimp [H]
      rw [← Real.norm_eq_abs]
      have h1 : ‖∫ w in (0 : ℝ)..y, h w‖ ≤ M_h * |y - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun w _ => by
          rw [Real.norm_eq_abs]; exact hM w
      rw [sub_zero, abs_of_nonneg hy.1] at h1
      nlinarith [hy.2]
    intro y
    rw [← periodic_sub_int_mul H_per y ⌊y / P⌋]
    exact H_Icc _ (Ico_subset_Icc_self (sub_floor_div_mul_mem_Ico hP y))
  -- Derivative of `y ↦ heatKernel1D τ (u - y)` is `((u - y) / (2 * τ)) * heatKernel1D τ (u - y)`
  have hp_deriv : ∀ y : ℝ, HasDerivAt (fun w : ℝ => heatKernel1D τ (u - w))
      (((u - y) / (2 * τ)) * heatKernel1D τ (u - y)) y := by
    intro y
    unfold heatKernel1D
    have hd_arg : HasDerivAt (fun w : ℝ => -(u - w) ^ 2 / (4 * τ)) ((u - y) / (2 * τ)) y := by
      have hd1 : HasDerivAt (fun w : ℝ => u - w) (-1) y := (hasDerivAt_id' y).const_sub u
      have hd2 := ((hd1.pow 2).neg).div_const (4 * τ)
      convert hd2 using 1
      push_cast
      field_simp [hτ.ne']
      ring
    have hd3 := hd_arg.exp.const_mul ((4 * π * τ) ^ (-(1 / 2 : ℝ)))
    convert hd3 using 1
    ring
  -- Integrability of `z ↦ (|z| / (2 * τ)) * heatKernel1D τ z` and exact evaluation `1 / √(π * τ)`
  have hgrad_pos_val : ∫ z in Ioi (0 : ℝ), (z / (2 * τ)) * heatKernel1D τ z =
      (4 * π * τ) ^ (-(1 / 2 : ℝ)) := by
    let G_k : ℝ → ℝ := fun z => -heatKernel1D τ z
    have hGk_cont : Continuous G_k := by unfold G_k heatKernel1D; fun_prop
    have hGk_deriv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt G_k ((z / (2 * τ)) * heatKernel1D τ z) z := by
      intro z _
      unfold G_k heatKernel1D
      have hd_z : HasDerivAt (fun w : ℝ => -w ^ 2 / (4 * τ)) (-(z / (2 * τ))) z := by
        have hd2 := (hasDerivAt_neg_sq z).div_const (4 * τ)
        convert hd2 using 1
        field_simp [hτ.ne']
        ring
      have hd3 := (hd_z.exp.const_mul ((4 * π * τ) ^ (-(1 / 2 : ℝ)))).neg
      convert hd3 using 1
      ring
    have hGk_tend : Tendsto G_k atTop (𝓝 0) := by
      unfold G_k heatKernel1D
      rw [show (0 : ℝ) = -((4 * π * τ) ^ (-(1 / 2 : ℝ)) * 0) by simp]
      refine Tendsto.neg (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_))
      have hdiv : (fun z : ℝ => -z ^ 2 / (4 * τ)) = fun z : ℝ => -((1 / (4 * τ)) * z ^ 2) := by
        funext z; ring
      rw [hdiv]
      exact Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num)).const_mul_atTop (by positivity : 0 < 1 / (4 * τ)))
    have hval := integral_Ioi_of_hasDerivAt_of_nonneg hGk_cont.continuousWithinAt hGk_deriv
      (fun z hz => mul_nonneg (by have : 0 < z := hz; positivity) (heatKernel1D_pos hτ z).le)
      hGk_tend
    simpa [G_k, heatKernel1D] using hval
  have hgrad_pos_int : IntegrableOn (fun z : ℝ => (z / (2 * τ)) * heatKernel1D τ z)
      (Ioi (0 : ℝ)) volume :=
    Integrable.of_integral_ne_zero (by rw [hgrad_pos_val]; positivity)
  have hgrad_abs_int : Integrable (fun z : ℝ => (|z| / (2 * τ)) * heatKernel1D τ z) volume := by
    have heven : ∀ z : ℝ, (|-z| / (2 * τ)) * heatKernel1D τ (-z) =
        (|z| / (2 * τ)) * heatKernel1D τ z := fun z => by rw [abs_neg, heatKernel1D_neg]
    have hIoi : IntegrableOn (fun z : ℝ => (|z| / (2 * τ)) * heatKernel1D τ z)
        (Ioi (0 : ℝ)) volume := by
      refine hgrad_pos_int.congr_fun (fun z hz => ?_) measurableSet_Ioi
      rw [abs_of_pos (mem_Ioi.mp hz)]
    have hIic : IntegrableOn (fun z : ℝ => (|z| / (2 * τ)) * heatKernel1D τ z)
        (Iic (0 : ℝ)) volume := by
      have hIio : IntegrableOn (fun z : ℝ => (|z| / (2 * τ)) * heatKernel1D τ z)
          (Iio (0 : ℝ)) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioi] at hIoi
        have hneg_ind := hIoi.comp_neg
        have heq_ind : (fun z : ℝ => (Ioi (0 : ℝ)).indicator
            (fun w => (|w| / (2 * τ)) * heatKernel1D τ w) (-z)) =
            (Iio (0 : ℝ)).indicator (fun z => (|z| / (2 * τ)) * heatKernel1D τ z) := by
          funext z
          have hm : -z ∈ Ioi (0 : ℝ) ↔ z ∈ Iio (0 : ℝ) := by simp
          by_cases hz : z ∈ Iio (0 : ℝ)
          · rw [indicator_of_mem (hm.mpr hz), indicator_of_mem hz, heven z]
          · rw [indicator_of_notMem (mt hm.mp hz), indicator_of_notMem hz]
        rw [heq_ind, integrable_indicator_iff measurableSet_Iio] at hneg_ind
        exact hneg_ind
      exact (integrableOn_Iic_iff_integrableOn_Iio' (by simp)).mpr hIio
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  have hgrad_abs_val : ∫ z : ℝ, (|z| / (2 * τ)) * heatKernel1D τ z = 1 / √(π * τ) := by
    have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hgrad_abs_int
    have hcompl_eq : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := compl_Ioi
    rw [hcompl_eq] at hsplit
    have hpos_eq : ∫ z in Ioi (0 : ℝ), (|z| / (2 * τ)) * heatKernel1D τ z =
        (4 * π * τ) ^ (-(1 / 2 : ℝ)) := by
      rw [← hgrad_pos_val]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [abs_of_pos (mem_Ioi.mp hz)]
    have hneg_eq : ∫ z in Iic (0 : ℝ), (|z| / (2 * τ)) * heatKernel1D τ z =
        (4 * π * τ) ^ (-(1 / 2 : ℝ)) := by
      rw [MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio]
      have heq_ind : (Iio (0 : ℝ)).indicator (fun z => (|z| / (2 * τ)) * heatKernel1D τ z) =
          fun z : ℝ => (Ioi (0 : ℝ)).indicator
            (fun w => (|w| / (2 * τ)) * heatKernel1D τ w) (-z) := by
        funext z
        have hm : -z ∈ Ioi (0 : ℝ) ↔ z ∈ Iio (0 : ℝ) := by simp
        by_cases hz : z ∈ Iio (0 : ℝ)
        · rw [indicator_of_mem hz, indicator_of_mem (hm.mpr hz), abs_neg, heatKernel1D_neg]
        · rw [indicator_of_notMem hz, indicator_of_notMem (mt hm.mp hz)]
      rw [heq_ind, integral_neg_eq_self, integral_indicator measurableSet_Ioi, hpos_eq]
    rw [← hsplit, hpos_eq, hneg_eq]
    have halg : 2 * (4 * π * τ) ^ (-(1 / 2 : ℝ)) = 1 / √(π * τ) := by
      have h4 : 4 * π * τ = 4 * (π * τ) := by ring
      rw [h4, Real.mul_rpow (by norm_num) (by positivity),
        show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two]
          norm_num,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      ring
    linarith
  -- Integrability of `h y * heatKernel1D τ (u - y)` and `H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y))`
  have hk_int : Integrable (fun y : ℝ => heatKernel1D τ (u - y)) volume :=
    Integrable.of_integral_ne_zero (by
      rw [integral_sub_left_eq_self (heatKernel1D τ) volume u, integral_heatKernel1D hτ]
      norm_num)
  have hh_int : Integrable (fun y : ℝ => h y * heatKernel1D τ (u - y)) volume := by
    refine (hk_int.const_mul M_h).mono' ?_ (ae_of_all _ fun y => ?_)
    · have hc1 : Continuous fun y => h y * heatKernel1D τ (u - y) := by
        unfold heatKernel1D; fun_prop
      exact hc1.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (heatKernel1D_pos hτ _).le]
      exact mul_le_mul_of_nonneg_right (hM y) (heatKernel1D_pos hτ _).le
  have hH_grad_dom_int : Integrable
      (fun y : ℝ => (P * M_h) * ((|u - y| / (2 * τ)) * heatKernel1D τ (u - y))) volume := by
    have hsub_int : Integrable (fun y : ℝ => (|u - y| / (2 * τ)) * heatKernel1D τ (u - y)) volume :=
      Integrable.of_integral_ne_zero (by
        rw [integral_sub_left_eq_self (fun z => (|z| / (2 * τ)) * heatKernel1D τ z) volume u,
          hgrad_abs_val]
        positivity)
    exact hsub_int.const_mul _
  have hH_grad_int : Integrable
      (fun y : ℝ => H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y))) volume := by
    refine hH_grad_dom_int.mono' ?_ (ae_of_all _ fun y => ?_)
    · have hc1 : Continuous fun y => H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y)) := by
        unfold heatKernel1D; fun_prop
      exact hc1.aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs (u - y),
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 * τ),
        Real.norm_of_nonneg (heatKernel1D_pos hτ _).le]
      exact mul_le_mul_of_nonneg_right (H_bound y)
        (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel1D_pos hτ _).le)
  -- Integration by parts on `(-K)..K` and limit `K → ∞`
  have hibp_eq : ∫ y : ℝ, h y * heatKernel1D τ (u - y) =
      -∫ y : ℝ, H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y)) := by
    have hsum_tend := intervalIntegral_tendsto_integral (hh_int.add hH_grad_int)
      tendsto_neg_atTop_atBot tendsto_id
    have hbnd_top : Tendsto (fun K : ℝ => H K * heatKernel1D τ (u - K)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun K => (P * M_h) * heatKernel1D τ (u - K)) (fun K => ?_) ?_
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (heatKernel1D_pos hτ _).le]
        exact mul_le_mul_of_nonneg_right (H_bound K) (heatKernel1D_pos hτ _).le
      · rw [show (0 : ℝ) = (P * M_h) * ((4 * π * τ) ^ (-(1 / 2 : ℝ)) * 0) by simp]
        unfold heatKernel1D
        refine tendsto_const_nhds.mul (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_))
        have hdiv : (fun K : ℝ => -(u - K) ^ 2 / (4 * τ)) =
            fun K : ℝ => -((1 / (4 * τ)) * (K - u) ^ 2) := by funext K; ring
        rw [hdiv]
        exact Filter.tendsto_neg_atTop_atBot.comp
          (((tendsto_pow_atTop (by norm_num)).comp
            (tendsto_atTop_add_const_right atTop (-u) tendsto_id)).const_mul_atTop
            (by positivity : 0 < 1 / (4 * τ)))
    have hbnd_bot : Tendsto (fun K : ℝ => H (-K) * heatKernel1D τ (u - -K)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun K => (P * M_h) * heatKernel1D τ (u - -K)) (fun K => ?_) ?_
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (heatKernel1D_pos hτ _).le]
        exact mul_le_mul_of_nonneg_right (H_bound (-K)) (heatKernel1D_pos hτ _).le
      · rw [show (0 : ℝ) = (P * M_h) * ((4 * π * τ) ^ (-(1 / 2 : ℝ)) * 0) by simp]
        unfold heatKernel1D
        refine tendsto_const_nhds.mul (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_))
        have hdiv : (fun K : ℝ => -(u - -K) ^ 2 / (4 * τ)) =
            fun K : ℝ => -((1 / (4 * τ)) * (K + u) ^ 2) := by funext K; ring
        rw [hdiv]
        exact Filter.tendsto_neg_atTop_atBot.comp
          (((tendsto_pow_atTop (by norm_num)).comp
            (tendsto_atTop_add_const_right atTop u tendsto_id)).const_mul_atTop
            (by positivity : 0 < 1 / (4 * τ)))
    have hftc_K : ∀ K : ℝ,
        ∫ y in (-K)..K, (h y * heatKernel1D τ (u - y) +
          H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y))) =
        H K * heatKernel1D τ (u - K) - H (-K) * heatKernel1D τ (u - -K) := by
      intro K
      have hc_sum : Continuous fun y : ℝ =>
          h y * heatKernel1D τ (u - y) + H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y)) := by
        unfold heatKernel1D; fun_prop
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => H y * heatKernel1D τ (u - y))
        (fun y _ => (H_deriv y).mul (hp_deriv y)) (hc_sum.intervalIntegrable (-K) K)
    have hsum_tend' : Tendsto
        (fun K : ℝ => H K * heatKernel1D τ (u - K) - H (-K) * heatKernel1D τ (u - -K))
        atTop (𝓝 (∫ y : ℝ, (h y * heatKernel1D τ (u - y) +
          H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y))))) :=
      hsum_tend.congr fun K => hftc_K K
    have hzero_tend : Tendsto
        (fun K : ℝ => H K * heatKernel1D τ (u - K) - H (-K) * heatKernel1D τ (u - -K))
        atTop (𝓝 0) := by
      simpa using hbnd_top.sub hbnd_bot
    have htot_zero : ∫ y : ℝ, (h y * heatKernel1D τ (u - y) +
        H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y))) = 0 :=
      tendsto_nhds_unique hsum_tend' hzero_tend
    rw [integral_add hh_int hH_grad_int] at htot_zero
    linarith
  -- Connect `(∫ heatKernel1D * g) - 1` to `∫ h * heatKernel1D` and apply `hibp_eq`
  have h_re_eq : (∫ y : ℝ, heatKernel1D τ (u - y) * g y) - 1 =
      ∫ y : ℝ, h y * heatKernel1D τ (u - y) := by
    have hg_int : Integrable (fun y : ℝ => heatKernel1D τ (u - y) * g y) volume := by
      have heq : (fun y : ℝ => heatKernel1D τ (u - y) * g y) =
          fun y : ℝ => h y * heatKernel1D τ (u - y) + heatKernel1D τ (u - y) := by
        funext y; dsimp [h]; ring
      rw [heq]
      exact hh_int.add hk_int
    have htot1 : ∫ y : ℝ, heatKernel1D τ (u - y) = 1 := by
      rw [integral_sub_left_eq_self (heatKernel1D τ) volume u, integral_heatKernel1D hτ]
    rw [← htot1, ← integral_sub hg_int hk_int]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp [h]
    ring
  rw [h_re_eq, hibp_eq, abs_neg, ← Real.norm_eq_abs]
  calc ‖∫ y : ℝ, H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y))‖
      ≤ ∫ y : ℝ, ‖H y * (((u - y) / (2 * τ)) * heatKernel1D τ (u - y))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, (P * M_h) * ((|u - y| / (2 * τ)) * heatKernel1D τ (u - y)) := by
        refine integral_mono hH_grad_int.norm hH_grad_dom_int fun y => ?_
        dsimp only
        rw [norm_mul, norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs (u - y),
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * τ),
          Real.norm_of_nonneg (heatKernel1D_pos hτ _).le]
        exact mul_le_mul_of_nonneg_right (H_bound y)
          (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel1D_pos hτ _).le)
    _ = (P * M_h) / √(π * τ) := by
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun z => (|z| / (2 * τ)) * heatKernel1D τ z) volume u,
          hgrad_abs_val]
        ring

theorem heatKernel1D_dilation {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) {g : ℝ → ℝ} (x : ℝ) :
    ∫ y : ℝ, heatKernel1D t (x - y) * g (y / lam) =
      ∫ v : ℝ, heatKernel1D (t / lam ^ 2) (x / lam - v) * g v := by
  let φ : ℝ → ℝ := fun v => heatKernel1D t (x - lam * v) * g v
  have h1 : (fun y : ℝ => heatKernel1D t (x - y) * g (y / lam)) = fun y : ℝ => φ (y / lam) := by
    funext y
    dsimp [φ]
    rw [mul_div_cancel₀ _ hlam.ne']
  rw [h1, Measure.integral_comp_div φ lam, abs_of_pos hlam, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp [φ]
  unfold heatKernel1D
  have hpre : lam * (4 * π * t) ^ (-(1 / 2 : ℝ)) =
      (4 * π * (t / lam ^ 2)) ^ (-(1 / 2 : ℝ)) := by
    have h4 : 4 * π * (t / lam ^ 2) = (4 * π * t) / (lam ^ 2) := by ring
    rw [h4, Real.div_rpow (by positivity) (sq_nonneg lam),
      ← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le]
    have hexp : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  have hexp_eq : -(x - lam * v) ^ 2 / (4 * t) = -(x / lam - v) ^ 2 / (4 * (t / lam ^ 2)) := by
    field_simp [ht.ne', hlam.ne']
  rw [hexp_eq, ← mul_assoc, ← mul_assoc, hpre]

/-- Periodic 1D good-residue set `[-1, 1] ∪ [1 + η, P - 1 - η] mod Pℤ`, represented via
fundamental-domain residues in `[0, 1] ∪ [1 + η, P - 1 - η] ∪ [P - 1, P)` (`Proposition 2.3`). -/
def goodResidueSet (P η : ℝ) : Set ℝ :=
  {u : ℝ | u - (⌊u / P⌋ : ℝ) * P ∈
    Icc (0 : ℝ) 1 ∪ Icc (1 + η) (P - 1 - η) ∪ Ico (P - 1) P}

theorem measurableSet_goodResidueSet (P η : ℝ) : MeasurableSet (goodResidueSet P η) := by
  have hfl : Measurable (Int.floor : ℝ → ℤ) := by
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun k _ => ?_
    have heq : Int.floor ⁻¹' ({k} : Set ℤ) = Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext v
      simp
    rw [heq]
    exact measurableSet_Ico
  have hfl_meas : Measurable fun u : ℝ => (⌊u / P⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (hfl.comp (measurable_id.div_const P))
  have hres_meas : Measurable fun u : ℝ => u - (⌊u / P⌋ : ℝ) * P :=
    measurable_id.sub (hfl_meas.mul measurable_const)
  exact ((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Ico).preimage hres_meas

theorem residue_add_period {P : ℝ} (hP : 0 < P) (u : ℝ) :
    (u + P) - (⌊(u + P) / P⌋ : ℝ) * P = u - (⌊u / P⌋ : ℝ) * P := by
  have hdiv : (u + P) / P = u / P + 1 := by field_simp [hP.ne']
  rw [hdiv, Int.floor_add_one]
  push_cast
  ring

theorem residue_add_int_mul {P : ℝ} (hP : 0 < P) (u : ℝ) (k : ℤ) :
    (u + (k : ℝ) * P) - (⌊(u + (k : ℝ) * P) / P⌋ : ℝ) * P = u - (⌊u / P⌋ : ℝ) * P := by
  exact periodic_add_int_mul (g := fun x => x - (⌊x / P⌋ : ℝ) * P)
    (fun x => residue_add_period hP x) u k

theorem integral_Icc_symm_periodic_scaled {g : ℝ → ℝ} {P lam : ℝ} (hP : 0 < P) (hlam : 0 < lam)
    (hcont : Continuous g) (hg : Function.Periodic g P)
    (hperiod : ∫ u in Ico (0 : ℝ) P, g u = P) (N : ℕ) :
    ∫ y in Icc (-(N : ℝ) * lam * P) ((N : ℝ) * lam * P), g (y / lam) =
      2 * (N : ℝ) * lam * P := by
  -- Step 1: Unscaled integral over `Ico (-N * P) (N * P)` equals `2 * N * P`
  have hunscaled : ∫ u in Ico (-(N : ℝ) * P) ((N : ℝ) * P), g u = 2 * (N : ℝ) * P := by
    let T : ℤ → Set ℝ := fun k => Ico ((k : ℝ) * P) (((k + 1 : ℤ) : ℝ) * P)
    have hunion_N : (⋃ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), T k) =
        Ico (-(N : ℝ) * P) ((N : ℝ) * P) := by
      ext u
      simp only [mem_iUnion, Finset.mem_Ico, T, mem_Ico]
      constructor
      · rintro ⟨k, ⟨hk1, hk2⟩, hu1, hu2⟩
        have h1 : (-(N : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h2 : ((k + 1 : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk2
        exact ⟨by nlinarith [mul_le_mul_of_nonneg_right h1 hP.le],
          by nlinarith [mul_le_mul_of_nonneg_right h2 hP.le]⟩
      · rintro ⟨hu1, hu2⟩
        let k := ⌊u / P⌋
        refine ⟨k, ⟨?_, ?_⟩, ?_, ?_⟩
        · apply Int.le_floor.mpr
          rw [le_div_iff₀ hP]
          push_cast
          linarith
        · apply (Int.floor_lt).mpr
          rw [div_lt_iff₀ hP]
          exact_mod_cast hu2
        · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (u / P)) hP.le
          rwa [div_mul_cancel₀ _ hP.ne'] at h1
        · have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (u / P)) hP
          rw [div_mul_cancel₀ _ hP.ne'] at h2
          push_cast
          exact h2
    have hdisj_N : Set.PairwiseDisjoint (↑(Finset.Ico (-(N : ℤ)) (N : ℤ)) : Set ℤ) T := by
      intro k _ j _ hkj
      change Disjoint (T k) (T j)
      rw [Set.disjoint_left]
      intro u huk huj
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have hk1 : ((k + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
        have := mul_le_mul_of_nonneg_right hk1 hP.le
        linarith [huk.2, huj.1]
      · have hj1 : ((j + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        have := mul_le_mul_of_nonneg_right hj1 hP.le
        linarith [huj.2, huk.1]
    rw [← hunion_N, integral_biUnion_finset (Finset.Ico (-(N : ℤ)) (N : ℤ))
      (fun _ _ => measurableSet_Ico) hdisj_N
      (fun k _ => (hcont.continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self)]
    have hblock : ∀ k : ℤ, ∫ u in T k, g u = P := by
      intro k
      rw [← integral_indicator measurableSet_Ico]
      have hind_eq : (T k).indicator g =
          fun u : ℝ => (Ico (0 : ℝ) P).indicator g (u - (k : ℝ) * P) := by
        funext u
        have hmem : u ∈ T k ↔ u - (k : ℝ) * P ∈ Ico (0 : ℝ) P := by
          simp only [T, mem_Ico]
          push_cast
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hu : u ∈ T k
        · rw [indicator_of_mem hu, indicator_of_mem (hmem.mp hu), periodic_sub_int_mul hg u k]
        · rw [indicator_of_notMem hu, indicator_of_notMem (mt hmem.mpr hu)]
      rw [hind_eq, integral_sub_right_eq_self, integral_indicator measurableSet_Ico, hperiod]
    have hcard_eq : (Finset.Ico (-(N : ℤ)) (N : ℤ)).card = 2 * N := by
      rw [Int.card_Ico]
      omega
    have hsum_eq : (∑ x ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ∫ u in T x, g u) =
        ∑ _x ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), P :=
      Finset.sum_congr rfl fun k _ => hblock k
    rw [hsum_eq, Finset.sum_const, hcard_eq, nsmul_eq_mul]
    push_cast
    ring
  -- Step 2: Rescale by `lam > 0` and switch `Icc` to `Ico`
  rw [MeasureTheory.setIntegral_congr_set Ico_ae_eq_Icc.symm, ← integral_indicator measurableSet_Ico]
  let φ : ℝ → ℝ := (Ico (-(N : ℝ) * P) ((N : ℝ) * P)).indicator g
  have hφ_eq : (Ico (-(N : ℝ) * lam * P) ((N : ℝ) * lam * P)).indicator
      (fun y => g (y / lam)) = fun y => φ (y / lam) := by
    funext y
    dsimp [φ]
    have hmem : y ∈ Ico (-(N : ℝ) * lam * P) ((N : ℝ) * lam * P) ↔
        y / lam ∈ Ico (-(N : ℝ) * P) ((N : ℝ) * P) := by
      simp only [mem_Ico, le_div_iff₀ hlam, div_lt_iff₀ hlam]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith [show -(N : ℝ) * P * lam = -(N : ℝ) * lam * P by ring],
        by linarith [show (N : ℝ) * P * lam = (N : ℝ) * lam * P by ring]⟩
    by_cases hy : y ∈ Ico (-(N : ℝ) * lam * P) ((N : ℝ) * lam * P)
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mpr hy)]
  rw [hφ_eq, Measure.integral_comp_div φ lam, abs_of_pos hlam, smul_eq_mul]
  dsimp [φ]
  rw [integral_indicator measurableSet_Ico, hunscaled]
  ring

theorem volume_goodResidueSet_scaled {P η lam : ℝ} (hP : 2 < P) (hη0 : 0 < η)
    (hηP : 1 + η < P - 1 - η) (hlam : 0 < lam) (K : ℕ) :
    volume {w : ℝ | w ∈ Ico (-(K : ℝ) * lam * P) ((K : ℝ) * lam * P) ∧
      w / lam ∈ goodResidueSet P η} =
      ENNReal.ofReal (2 * (K : ℝ) * lam * (P - 2 * η)) := by
  have hP0 : 0 < P := lt_trans zero_lt_two hP
  -- Step 1: `volume (goodResidueSet P η ∩ Ico 0 P) = ENNReal.ofReal (P - 2 * η)`
  have hfund : goodResidueSet P η ∩ Ico (0 : ℝ) P =
      Icc (0 : ℝ) 1 ∪ Icc (1 + η) (P - 1 - η) ∪ Ico (P - 1) P := by
    ext u
    simp only [mem_inter_iff, goodResidueSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hres, hu⟩
      have hfl : ⌊u / P⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; exact div_nonneg hu.1 hP0.le,
          by push_cast; linarith [(div_lt_one hP0).mpr hu.2]⟩
      simpa [hfl] using hres
    · intro hu
      have hu_Ico : u ∈ Ico (0 : ℝ) P := by
        rcases hu with (h1 | h2) | h3
        · exact ⟨h1.1, by linarith [h1.2]⟩
        · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
        · exact ⟨by linarith [h3.1], h3.2⟩
      have hfl : ⌊u / P⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; exact div_nonneg hu_Ico.1 hP0.le,
          by push_cast; linarith [(div_lt_one hP0).mpr hu_Ico.2]⟩
      exact ⟨by simpa [hfl] using hu, hu_Ico⟩
  have hvol_0P : volume (goodResidueSet P η ∩ Ico (0 : ℝ) P) = ENNReal.ofReal (P - 2 * η) := by
    rw [hfund]
    have hd12 : Disjoint (Icc (0 : ℝ) 1) (Icc (1 + η) (P - 1 - η)) := by
      rw [Set.disjoint_left]; intro u hu1 hu2; linarith [hu1.2, hu2.1]
    have hd12_3 : Disjoint (Icc (0 : ℝ) 1 ∪ Icc (1 + η) (P - 1 - η)) (Ico (P - 1) P) := by
      rw [Set.disjoint_left]
      rintro u (hu1 | hu2) hu3
      · linarith [hu1.2, hu3.1]
      · linarith [hu2.2, hu3.1]
    rw [measure_union hd12_3 measurableSet_Ico, measure_union hd12 measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc, Real.volume_Ico,
      ← ENNReal.ofReal_add (by norm_num) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  -- Step 2: `volume (goodResidueSet P η ∩ Ico (-K * P) (K * P)) = ENNReal.ofReal (2 * K * (P - 2 * η))`
  have hvol_KP : volume (goodResidueSet P η ∩ Ico (-(K : ℝ) * P) ((K : ℝ) * P)) =
      ENNReal.ofReal (2 * (K : ℝ) * (P - 2 * η)) := by
    let S_k : ℤ → Set ℝ := fun k => goodResidueSet P η ∩ Ico ((k : ℝ) * P) (((k + 1 : ℤ) : ℝ) * P)
    have hunion_K : (⋃ k ∈ Finset.Ico (-(K : ℤ)) (K : ℤ), S_k k) =
        goodResidueSet P η ∩ Ico (-(K : ℝ) * P) ((K : ℝ) * P) := by
      ext u
      simp only [mem_iUnion, Finset.mem_Ico, S_k, mem_inter_iff, mem_Ico]
      constructor
      · rintro ⟨k, ⟨hk1, hk2⟩, hg, hu1, hu2⟩
        have h1 : (-(K : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h2 : ((k + 1 : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk2
        exact ⟨hg, by nlinarith [mul_le_mul_of_nonneg_right h1 hP0.le],
          by nlinarith [mul_le_mul_of_nonneg_right h2 hP0.le]⟩
      · rintro ⟨hg, hu1, hu2⟩
        let k := ⌊u / P⌋
        refine ⟨k, ⟨?_, ?_⟩, hg, ?_, ?_⟩
        · apply Int.le_floor.mpr; rw [le_div_iff₀ hP0]; push_cast; linarith
        · apply (Int.floor_lt).mpr; rw [div_lt_iff₀ hP0]; exact_mod_cast hu2
        · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (u / P)) hP0.le
          rwa [div_mul_cancel₀ _ hP0.ne'] at h1
        · have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (u / P)) hP0
          rw [div_mul_cancel₀ _ hP0.ne'] at h2; push_cast; exact h2
    have hdisj_K : Set.PairwiseDisjoint (↑(Finset.Ico (-(K : ℤ)) (K : ℤ)) : Set ℤ) S_k := by
      intro k _ j _ hkj
      change Disjoint (S_k k) (S_k j)
      rw [Set.disjoint_left]
      intro u huk huj
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have hk1 : ((k + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
        have := mul_le_mul_of_nonneg_right hk1 hP0.le
        linarith [huk.2.2, huj.2.1]
      · have hj1 : ((j + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        have := mul_le_mul_of_nonneg_right hj1 hP0.le
        linarith [huj.2.2, huk.2.1]
    rw [← hunion_K, measure_biUnion_finset hdisj_K
      (fun _ _ => (measurableSet_goodResidueSet P η).inter measurableSet_Ico)]
    have hblock_vol : ∀ k : ℤ, volume (S_k k) = ENNReal.ofReal (P - 2 * η) := by
      intro k
      have hpre : (fun u : ℝ => u + (-(k : ℝ) * P)) ⁻¹'
          (goodResidueSet P η ∩ Ico (0 : ℝ) P) = S_k k := by
        ext u
        simp only [mem_preimage, mem_inter_iff, S_k, goodResidueSet, Set.mem_ofPred_eq, mem_Ico]
        have hres : (u + (-(k : ℝ) * P)) - (⌊(u + (-(k : ℝ) * P)) / P⌋ : ℝ) * P =
            u - (⌊u / P⌋ : ℝ) * P := by
          have heq : u + (-(k : ℝ) * P) = u + ((-k : ℤ) : ℝ) * P := by push_cast; ring
          rw [heq, residue_add_int_mul hP0 u (-k)]
        rw [hres]
        push_cast
        constructor <;> rintro ⟨hg, h1, h2⟩ <;> exact ⟨hg, by linarith, by linarith⟩
      rw [← hpre, measure_preimage_add_right, hvol_0P]
    have hcard_eq : (Finset.Ico (-(K : ℤ)) (K : ℤ)).card = 2 * K := by
      rw [Int.card_Ico]
      omega
    simp only [hblock_vol, Finset.sum_const, hcard_eq, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * K : ℕ))]
    push_cast
    rfl
  -- Step 3: Rescale by `lam > 0` via `Real.volume_preimage_mul_right`
  have hpre_lam : {w : ℝ | w ∈ Ico (-(K : ℝ) * lam * P) ((K : ℝ) * lam * P) ∧
      w / lam ∈ goodResidueSet P η} =
      (fun w : ℝ => w * lam⁻¹) ⁻¹'
        (goodResidueSet P η ∩ Ico (-(K : ℝ) * P) ((K : ℝ) * P)) := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_inter_iff, ← div_eq_mul_inv, mem_Ico,
      le_div_iff₀ hlam, div_lt_iff₀ hlam]
    constructor
    · rintro ⟨⟨h1, h2⟩, hg⟩
      exact ⟨hg, by linarith [show -(K : ℝ) * P * lam = -(K : ℝ) * lam * P by ring],
        by linarith [show (K : ℝ) * P * lam = (K : ℝ) * lam * P by ring]⟩
    · rintro ⟨hg, h1, h2⟩
      exact ⟨⟨by linarith [show -(K : ℝ) * P * lam = -(K : ℝ) * lam * P by ring],
        by linarith [show (K : ℝ) * P * lam = (K : ℝ) * lam * P by ring]⟩, hg⟩
  rw [hpre_lam, Real.volume_preimage_mul_right (inv_ne_zero hlam.ne'), inv_inv, abs_of_pos hlam,
    hvol_KP, ← ENNReal.ofReal_mul hlam.le]
  congr 1
  ring

private theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hps (hfa.trans hfga)

private theorem lacunary_witness_time_exists
    {B M : ℕ} {P η r1 ε s_max s'_min τ_min τ_max Λ T_star : ℝ}
    (hr1_gt1 : 1 < r1) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hs_max_pos : 0 < s_max) (hs'_min_pos : 0 < s'_min)
    (hτ_min_pos : 0 < τ_min) (hτ_max_pos : 0 < τ_max)
    (hΛ_gt1 : 1 < Λ) (hΛ_large : √(2 * τ_max) / s'_min < Λ)
    (hΛ_small : s_max / √(2 * τ_min) < Λ)
    (hT_min_le : τ_min ≤ T_star) (hT_max_le : Λ ^ (2 * B) * s_max ^ 2 ≤ T_star)
    {s' : Fin M → ℝ} (hs'_ge_min : ∀ c, s'_min ≤ s' c)
    (hs'_pos : ∀ c, 0 < s' c) (hs'_le_max : ∀ c, s' c ≤ s_max)
    {g_tilde : ℝ → ℝ}
    (hgap_peak : ∀ u : ℝ, u - (⌊u / P⌋ : ℝ) * P ∈ Icc (0 : ℝ) 1 ∪ Ico (P - 1) P →
      ∃ c : Fin M, r1 ^ B ≤ ∫ v : ℝ, heatKernel1D ((s' c) ^ 2 / 2) (u - v) * g_tilde v)
    (hbridge_persist : ∀ τ ∈ Ioc (0 : ℝ) τ_min, ∀ u : ℝ,
      u - (⌊u / P⌋ : ℝ) * P ∈ Icc (1 + η) (P - 1 - η) →
      r1 * (1 - 2 * ε) ≤ ∫ v : ℝ, heatKernel1D τ (u - v) * g_tilde v)
    (hlarge_homog : ∀ τ : ℝ, τ_max ≤ τ → ∀ u : ℝ,
      1 - ε ≤ ∫ y : ℝ, heatKernel1D τ (u - y) * g_tilde y)
    (x : Fin B → ℝ) (hx : ∀ b : Fin B, x b / Λ ^ b.val ∈ goodResidueSet P η) :
    ∃ t ∈ Ioc (0 : ℝ) T_star,
      (∀ b : Fin B, 1 / 2 ≤ ∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) ∧
      r1 ^ B * (1 - 2 * ε) ^ B ≤
        ∏ b : Fin B, (∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) := by
  have hr1_pos : 0 < r1 := lt_trans zero_lt_one hr1_gt1
  have hΛ_pos : 0 < Λ := lt_trans zero_lt_one hΛ_gt1
  let isGap : Fin B → Prop := fun b =>
    let u := x b / Λ ^ b.val
    u - (⌊u / P⌋ : ℝ) * P ∈ Icc (0 : ℝ) 1 ∪ Ico (P - 1) P
  classical
  let S_gap : Finset (Fin B) := Finset.univ.filter isGap
  by_cases hS : S_gap.Nonempty
  · let b0 : Fin B := S_gap.max' hS
    have hb0_gap : isGap b0 := (Finset.mem_filter.mp (Finset.max'_mem S_gap hS)).2
    obtain ⟨c, hc_peak⟩ := hgap_peak (x b0 / Λ ^ b0.val) hb0_gap
    have hs'c_pos : 0 < s' c := hs'_pos c
    let t : ℝ := Λ ^ (2 * b0.val) * ((s' c) ^ 2 / 2)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_le_T : t ≤ T_star := by
      refine le_trans ?_ hT_max_le
      dsimp [t]
      have hpow_le : Λ ^ (2 * b0.val) ≤ Λ ^ (2 * B) :=
        pow_le_pow_right₀ hΛ_gt1.le (by omega)
      have hs'_sq_le : (s' c) ^ 2 / 2 ≤ s_max ^ 2 := by
        have h1 := pow_le_pow_left₀ hs'c_pos.le (hs'_le_max c) 2
        have h2 : 0 ≤ s_max ^ 2 := sq_nonneg s_max
        linarith
      exact mul_le_mul hpow_le hs'_sq_le (by positivity) (by positivity)
    have hτ_gt_of_lt : ∀ {b : Fin B}, b < b0 → τ_max ≤ t / (Λ ^ b.val) ^ 2 := by
      intro b hlt
      have hexp_ge : 2 * b.val + 2 ≤ 2 * b0.val := by
        have : b.val < b0.val := hlt; omega
      have hquo_ge : Λ ^ 2 ≤ Λ ^ (2 * b0.val) / Λ ^ (2 * b.val) := by
        rw [le_div_iff₀ (pow_pos hΛ_pos _), ← pow_add, add_comm]
        exact pow_le_pow_right₀ hΛ_gt1.le hexp_ge
      have hs'_ge := pow_le_pow_left₀ hs'_min_pos.le (hs'_ge_min c) 2
      have h1 : Λ ^ 2 * (s'_min ^ 2 / 2) ≤ t / (Λ ^ b.val) ^ 2 := by
        dsimp [t]
        rw [← pow_mul, mul_comm b.val 2, mul_div_right_comm]
        exact mul_le_mul hquo_ge (by linarith) (by positivity) (by positivity)
      have h2 : τ_max < Λ ^ 2 * (s'_min ^ 2 / 2) := by
        have hsq := pow_lt_pow_left₀ hΛ_large (by positivity) (by norm_num : 2 ≠ 0)
        rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
        have := (div_lt_iff₀ (pow_pos hs'_min_pos 2)).mp hsq
        linarith
      exact h2.le.trans h1
    have hbridge_of_gt : ∀ {b : Fin B}, b0 < b →
        (x b / Λ ^ b.val) - (⌊(x b / Λ ^ b.val) / P⌋ : ℝ) * P ∈ Icc (1 + η) (P - 1 - η) := by
      intro b hgt
      have hnot_gap : ¬ isGap b := fun hgb =>
        not_le.mpr hgt (Finset.le_max' S_gap b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩))
      have hmem := hx b
      simp only [goodResidueSet, Set.mem_ofPred_eq] at hmem
      rcases hmem with (h01 | hbr) | hP1
      · exact False.elim (hnot_gap (Or.inl h01))
      · exact hbr
      · exact False.elim (hnot_gap (Or.inr hP1))
    have hτ_le_of_gt : ∀ {b : Fin B}, b0 < b → t / (Λ ^ b.val) ^ 2 ≤ τ_min := by
      intro b hgt
      have hexp_ge : 2 * b0.val + 2 ≤ 2 * b.val := by
        have : b0.val < b.val := hgt; omega
      have hquo_le : Λ ^ (2 * b0.val) / Λ ^ (2 * b.val) ≤ 1 / Λ ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hΛ_pos _) (pow_pos hΛ_pos _), one_mul, ← pow_add]
        exact pow_le_pow_right₀ hΛ_gt1.le hexp_ge
      have hs'_le := pow_le_pow_left₀ hs'c_pos.le (hs'_le_max c) 2
      have h1 : t / (Λ ^ b.val) ^ 2 ≤ (1 / Λ ^ 2) * (s_max ^ 2 / 2) := by
        dsimp [t]
        rw [← pow_mul, mul_comm b.val 2, mul_div_right_comm]
        exact mul_le_mul hquo_le (by linarith) (by positivity) (by positivity)
      have h2 : (1 / Λ ^ 2) * (s_max ^ 2 / 2) < τ_min := by
        have hsq := pow_lt_pow_left₀ hΛ_small (by positivity) (by norm_num : 2 ≠ 0)
        rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
        have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * τ_min)).mp hsq
        rw [one_div_mul_eq_div, div_lt_iff₀ (pow_pos hΛ_pos 2)]
        linarith
      exact h1.trans h2.le
    refine ⟨t, ⟨ht_pos, ht_le_T⟩, ?_, ?_⟩
    · intro b
      rw [heatKernel1D_dilation ht_pos (pow_pos hΛ_pos b.val) (x b)]
      rcases lt_trichotomy b b0 with hlt | rfl | hgt
      · have hge := hlarge_homog _ (hτ_gt_of_lt hlt) (x b / Λ ^ b.val)
        linarith
      · have heq_t : t / (Λ ^ b0.val) ^ 2 = (s' c) ^ 2 / 2 := by
          dsimp [t]
          rw [← pow_mul, mul_comm b0.val 2, mul_div_cancel_left₀ _ (pow_pos hΛ_pos _).ne']
        rw [heq_t]
        have h1 : 1 ≤ r1 ^ B := one_le_pow₀ hr1_gt1.le
        linarith [hc_peak]
      · have hge := hbridge_persist (t / (Λ ^ b.val) ^ 2) ⟨by positivity, hτ_le_of_gt hgt⟩
          (x b / Λ ^ b.val) (hbridge_of_gt hgt)
        have : 1 * (1 / 2) ≤ r1 * (1 - 2 * ε) :=
          mul_le_mul hr1_gt1.le (by linarith) (by norm_num) hr1_pos.le
        linarith
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b0)]
      have hb0_ge : r1 ^ B * (1 - 2 * ε) ≤
          ∫ y : ℝ, heatKernel1D t (x b0 - y) * g_tilde (y / Λ ^ b0.val) := by
        rw [heatKernel1D_dilation ht_pos (pow_pos hΛ_pos b0.val) (x b0)]
        have heq_t : t / (Λ ^ b0.val) ^ 2 = (s' c) ^ 2 / 2 := by
          dsimp [t]
          rw [← pow_mul, mul_comm b0.val 2, mul_div_cancel_left₀ _ (pow_pos hΛ_pos _).ne']
        rw [heq_t]
        have h1 : r1 ^ B * (1 - 2 * ε) ≤ r1 ^ B * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr1_pos.le B)
        linarith [hc_peak]
      have herase_ge : (1 - 2 * ε) ^ (B - 1) ≤
          ∏ b ∈ Finset.univ.erase b0,
            (∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) := by
        have hcard : (Finset.univ.erase b0).card = B - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ b0), Finset.card_univ, Fintype.card_fin]
        rw [← hcard, ← Finset.prod_const]
        refine finset_prod_le_prod _ _ _ (fun _ _ => by linarith) fun b hb => ?_
        rw [heatKernel1D_dilation ht_pos (pow_pos hΛ_pos b.val) (x b)]
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hb) with hlt | hgt
        · have hge := hlarge_homog _ (hτ_gt_of_lt hlt) (x b / Λ ^ b.val)
          linarith
        · have hge := hbridge_persist (t / (Λ ^ b.val) ^ 2) ⟨by positivity, hτ_le_of_gt hgt⟩
            (x b / Λ ^ b.val) (hbridge_of_gt hgt)
          have : 1 * (1 - 2 * ε) ≤ r1 * (1 - 2 * ε) :=
            mul_le_mul_of_nonneg_right hr1_gt1.le (by linarith)
          linarith
      have hpow_split : r1 ^ B * (1 - 2 * ε) ^ B =
          (r1 ^ B * (1 - 2 * ε)) * (1 - 2 * ε) ^ (B - 1) := by
        have hB1 : 1 ≤ B := Nat.pos_of_ne_zero (Fin.pos b0).ne'
        rw [mul_assoc, ← pow_succ', show (B - 1) + 1 = B by omega]
      rw [hpow_split]
      exact mul_le_mul hb0_ge herase_ge (pow_nonneg (by linarith) _)
        (le_trans (mul_nonneg (pow_nonneg hr1_pos.le B) (by linarith)) hb0_ge)
  · refine ⟨τ_min, ⟨hτ_min_pos, hT_min_le⟩, ?_, ?_⟩
    · intro b
      rw [heatKernel1D_dilation hτ_min_pos (pow_pos hΛ_pos b.val) (x b)]
      have hnot_gap : ¬ isGap b := fun hgb =>
        hS ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩⟩
      have hbridge_b : (x b / Λ ^ b.val) - (⌊(x b / Λ ^ b.val) / P⌋ : ℝ) * P ∈
          Icc (1 + η) (P - 1 - η) := by
        have hmem := hx b
        simp only [goodResidueSet, Set.mem_ofPred_eq] at hmem
        rcases hmem with (h01 | hbr) | hP1
        · exact False.elim (hnot_gap (Or.inl h01))
        · exact hbr
        · exact False.elim (hnot_gap (Or.inr hP1))
      have hτ_le : τ_min / (Λ ^ b.val) ^ 2 ≤ τ_min :=
        div_le_self hτ_min_pos.le (one_le_pow₀ (one_le_pow₀ hΛ_gt1.le))
      have hge := hbridge_persist _ ⟨by positivity, hτ_le⟩ (x b / Λ ^ b.val) hbridge_b
      have : 1 * (1 / 2) ≤ r1 * (1 - 2 * ε) :=
        mul_le_mul hr1_gt1.le (by linarith) (by norm_num) hr1_pos.le
      linarith
    · rw [← mul_pow]
      have hconst : (r1 * (1 - 2 * ε)) ^ B = ∏ _b : Fin B, (r1 * (1 - 2 * ε)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst]
      refine finset_prod_le_prod _ _ _ (fun _ _ => mul_nonneg hr1_pos.le (by linarith)) fun b _ => ?_
      rw [heatKernel1D_dilation hτ_min_pos (pow_pos hΛ_pos b.val) (x b)]
      have hnot_gap : ¬ isGap b := fun hgb =>
        hS ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩⟩
      have hbridge_b : (x b / Λ ^ b.val) - (⌊(x b / Λ ^ b.val) / P⌋ : ℝ) * P ∈
          Icc (1 + η) (P - 1 - η) := by
        have hmem := hx b
        simp only [goodResidueSet, Set.mem_ofPred_eq] at hmem
        rcases hmem with (h01 | hbr) | hP1
        · exact False.elim (hnot_gap (Or.inl h01))
        · exact hbr
        · exact False.elim (hnot_gap (Or.inr hP1))
      have hτ_le : τ_min / (Λ ^ b.val) ^ 2 ≤ τ_min :=
        div_le_self hτ_min_pos.le (one_le_pow₀ (one_le_pow₀ hΛ_gt1.le))
      exact hbridge_persist _ ⟨by positivity, hτ_le⟩ (x b / Λ ^ b.val) hbridge_b

private theorem lacunary_truncated_box_bound
    {B : ℕ} {P η r1 ε a_eps M_g Λ T_star R C : ℝ} {K_R N : ℕ}
    (hP : 2 < P) (hη0 : 0 < η) (hηP : 1 + η < P - 1 - η)
    (hr1_pos : 0 < r1) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (ha_eps_def : a_eps = r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ (B + 1))
    (hΛ_gt1 : 1 < Λ) (hC0 : 0 < C)
    {g_tilde : ℝ → ℝ} (hg_cont : Continuous g_tilde) (hg_per : Function.Periodic g_tilde P)
    (hg_nn : ∀ u, 0 ≤ g_tilde u) (hg_period : ∫ u in Ico (0 : ℝ) P, g_tilde u = P)
    (hMg_bound : ∀ u, |g_tilde u| ≤ M_g)
    (hwit : ∀ x : Fin B → ℝ, (∀ b : Fin B, x b / Λ ^ b.val ∈ goodResidueSet P η) →
      ∃ t ∈ Ioc (0 : ℝ) T_star,
        (∀ b : Fin B, 1 / 2 ≤ ∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) ∧
        r1 ^ B * (1 - 2 * ε) ^ B ≤
          ∏ b : Fin B, (∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)))
    (hR_tail : ∀ t ∈ Ioc (0 : ℝ) T_star, ∀ w : ℝ,
      M_g * ∫ y in (Icc (w - R) (w + R))ᶜ, heatKernel1D t (w - y) ≤ ε / 2)
    (hKR_P : R ≤ (K_R : ℝ) * P)
    (hCB : ∀ (f : EuclideanSpace ℝ (Fin B) → ℝ), Integrable f volume →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin B) |
          ENNReal.ofReal a < heatMaximal B f x} ≤
        ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ)
    (hN : K_R < N) :
    a_eps * (((N - K_R : ℕ) : ℝ) / (N : ℝ)) ^ B * (1 - 2 * η / P) ^ B ≤ C := by
  have hP0 : 0 < P := lt_trans zero_lt_two hP
  have hΛ_pos : 0 < Λ := lt_trans zero_lt_one hΛ_gt1
  have ha_eps_pos : 0 < a_eps := by
    rw [ha_eps_def]
    have : 0 < 1 - 2 * ε := by linarith
    have : 0 < 1 - ε := by linarith
    positivity
  let eB : (Fin B → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin B) := MeasurableEquiv.toLp 2 (Fin B → ℝ)
  have hmpB : MeasurePreserving eB volume volume := PiLp.volume_preserving_toLp (Fin B)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let K_N : ℕ := N - K_R
  let f1D : Fin B → ℝ → ℝ := fun b w =>
    (Icc (-(N : ℝ) * Λ ^ b.val * P) ((N : ℝ) * Λ ^ b.val * P)).indicator
      (fun y => g_tilde (y / Λ ^ b.val)) w
  have hf1D_nn : ∀ (b : Fin B) (w : ℝ), 0 ≤ f1D b w := fun b w =>
    indicator_nonneg (fun y _ => hg_nn _) w
  have hf1D_int : ∀ b : Fin B, Integrable (f1D b) volume := fun b => by
    dsimp [f1D]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact ((hg_cont.comp (continuous_id.div_const _)).continuousOn).integrableOn_Icc
  have hf1D_val : ∀ b : Fin B, ∫ w : ℝ, f1D b w = 2 * (N : ℝ) * Λ ^ b.val * P := fun b => by
    dsimp [f1D]
    rw [integral_indicator measurableSet_Icc,
      integral_Icc_symm_periodic_scaled hP0 (pow_pos hΛ_pos b.val) hg_cont hg_per hg_period N]
  let f0 : (Fin B → ℝ) → ℝ := fun w => ∏ b : Fin B, f1D b (w b)
  have hf0_nn : ∀ w : Fin B → ℝ, 0 ≤ f0 w := fun w =>
    Finset.prod_nonneg fun b _ => hf1D_nn b (w b)
  have hf0_int : Integrable f0 volume := Integrable.fintype_prod hf1D_int
  let fN : EuclideanSpace ℝ (Fin B) → ℝ := f0 ∘ eB.symm
  have hfN_int : Integrable fN volume :=
    (hmpB.symm.integrable_comp_emb eB.symm.measurableEmbedding).mpr hf0_int
  have hfN_norm : ∫⁻ q : EuclideanSpace ℝ (Fin B), ‖fN q‖ₑ =
      ENNReal.ofReal (∏ b : Fin B, (2 * (N : ℝ) * Λ ^ b.val * P)) := by
    have h1 := hmpB.lintegral_comp_emb eB.measurableEmbedding (fun q => ‖fN q‖ₑ)
    rw [← h1]
    have heq : (fun w : Fin B → ℝ => ‖fN (eB w)‖ₑ) =
        fun w : Fin B → ℝ => ENNReal.ofReal (f0 w) := by
      funext w
      have hfw : fN (eB w) = f0 w := by simp [fN]
      rw [hfw, Real.eNorm_eq_ofReal (hf0_nn w)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf0_int (ae_of_all _ hf0_nn)]
    dsimp [f0]
    rw [integral_fintype_prod_volume_eq_prod f1D]
    congr 1
    exact Finset.prod_congr rfl fun b _ => hf1D_val b
  let G_1 : Fin B → Set ℝ := fun b =>
    {w : ℝ | w ∈ Ico (-(K_N : ℝ) * Λ ^ b.val * P) ((K_N : ℝ) * Λ ^ b.val * P) ∧
      w / Λ ^ b.val ∈ goodResidueSet P η}
  let G_box : Set (Fin B → ℝ) := Set.univ.pi G_1
  have hG_inc : eB '' G_box ⊆
      {q : EuclideanSpace ℝ (Fin B) | ENNReal.ofReal a_eps < heatMaximal B fN q} := by
    rintro _ ⟨x, hx_box, rfl⟩
    have hx_good : ∀ b : Fin B, x b / Λ ^ b.val ∈ goodResidueSet P η :=
      fun b => (Set.mem_univ_pi.mp hx_box b).2
    obtain ⟨t, ht, hhalf, hprod_wit⟩ := hwit x hx_good
    have hsem_eq : heatSemigroup B t fN (eB x) =
        ∏ b : Fin B, (∫ y : ℝ, heatKernel1D t (x b - y) * f1D b y) := by
      unfold heatSemigroup
      have hcomp := hmpB.integral_comp eB.measurableEmbedding
        (fun q => heatKernel B t (eB x - q) * fN q)
      rw [← hcomp, ← integral_fintype_prod_volume_eq_prod
        (fun b y => heatKernel1D t (x b - y) * f1D b y)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have hfy : fN (eB y) = ∏ b : Fin B, f1D b (y b) := by simp [fN, f0]
      change heatKernel B t (WithLp.toLp 2 x - WithLp.toLp 2 y) * fN (eB y) = _
      rw [hfy, heatKernel_toLp_eq_prod B ht.1 x y, ← Finset.prod_mul_distrib]
    have hcoord_ge : ∀ b : Fin B,
        (1 - ε) * (∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) ≤
          ∫ y : ℝ, heatKernel1D t (x b - y) * f1D b y := by
      intro b
      have hxb := (Set.mem_univ_pi.mp hx_box b).1
      have hR_sub : Icc (x b - R) (x b + R) ⊆
          Icc (-(N : ℝ) * Λ ^ b.val * P) ((N : ℝ) * Λ ^ b.val * P) := by
        have hgap_R : R ≤ ((N : ℝ) - (K_N : ℝ)) * Λ ^ b.val * P := by
          have hsub_N : (N : ℝ) - (K_N : ℝ) = (K_R : ℝ) := by
            dsimp [K_N]; rw [Nat.cast_sub hN.le]; ring
          rw [hsub_N]
          calc R ≤ (K_R : ℝ) * P := hKR_P
            _ = (K_R : ℝ) * 1 * P := by ring
            _ ≤ (K_R : ℝ) * Λ ^ b.val * P :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (one_le_pow₀ hΛ_gt1.le) (Nat.cast_nonneg K_R)) hP0.le
        intro y hy
        exact ⟨by linarith [hxb.1, hy.1], by linarith [hxb.2, hy.2]⟩
      have hk_int : Integrable (fun y : ℝ => heatKernel1D t (x b - y)) volume :=
        Integrable.of_integral_ne_zero (by
          rw [integral_sub_left_eq_self (heatKernel1D t) volume (x b), integral_heatKernel1D ht.1]
          norm_num)
      have hfull_int : Integrable
          (fun y : ℝ => heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) volume := by
        refine (hk_int.const_mul M_g).mono' ?_ (ae_of_all _ fun y => ?_)
        · have hc1 : Continuous fun y => heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val) := by
            unfold heatKernel1D; fun_prop
          exact hc1.aestronglyMeasurable
        · rw [norm_mul, Real.norm_of_nonneg (heatKernel1D_pos ht.1 _).le, Real.norm_eq_abs,
            mul_comm]
          exact mul_le_mul_of_nonneg_right (hMg_bound _) (heatKernel1D_pos ht.1 _).le
      have htrunc_int : Integrable (fun y : ℝ => heatKernel1D t (x b - y) * f1D b y) volume := by
        refine hfull_int.mono' ?_ (ae_of_all _ fun y => ?_)
        · have hc1 : Continuous fun y => heatKernel1D t (x b - y) := by
            unfold heatKernel1D; fun_prop
          exact hc1.aestronglyMeasurable.mul (hf1D_int b).aestronglyMeasurable
        · rw [norm_mul, Real.norm_of_nonneg (heatKernel1D_pos ht.1 _).le,
            Real.norm_of_nonneg (hf1D_nn b y)]
          refine mul_le_mul_of_nonneg_left ?_ (heatKernel1D_pos ht.1 _).le
          dsimp [f1D]
          by_cases hy : y ∈ Icc (-(N : ℝ) * Λ ^ b.val * P) ((N : ℝ) * Λ ^ b.val * P)
          · rw [indicator_of_mem hy]
          · rw [indicator_of_notMem hy]
            exact hg_nn _
      have hnear_le : ∫ y in Icc (x b - R) (x b + R),
          heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val) ≤
          ∫ y : ℝ, heatKernel1D t (x b - y) * f1D b y := by
        calc ∫ y in Icc (x b - R) (x b + R),
              heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)
            = ∫ y in Icc (x b - R) (x b + R), heatKernel1D t (x b - y) * f1D b y := by
              refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
              dsimp [f1D]
              rw [indicator_of_mem (hR_sub hy)]
          _ ≤ ∫ y : ℝ, heatKernel1D t (x b - y) * f1D b y :=
              setIntegral_le_integral htrunc_int
                (ae_of_all _ fun y => mul_nonneg (heatKernel1D_pos ht.1 _).le (hf1D_nn b y))
      have hsplit := integral_add_compl (s := Icc (x b - R) (x b + R)) measurableSet_Icc hfull_int
      have hfar_le : ∫ y in (Icc (x b - R) (x b + R))ᶜ,
          heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val) ≤ ε / 2 := by
        calc ∫ y in (Icc (x b - R) (x b + R))ᶜ,
              heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)
            ≤ ∫ y in (Icc (x b - R) (x b + R))ᶜ, M_g * heatKernel1D t (x b - y) := by
              refine setIntegral_mono_on hfull_int.integrableOn (hk_int.const_mul _).integrableOn
                measurableSet_Icc.compl fun y _ => ?_
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hMg_bound _))
                (heatKernel1D_pos ht.1 _).le
          _ = M_g * ∫ y in (Icc (x b - R) (x b + R))ᶜ, heatKernel1D t (x b - y) :=
              integral_const_mul _ _
          _ ≤ ε / 2 := hR_tail t ht (x b)
      have hIb_half := hhalf b
      have herr_le : ε / 2 ≤ ε * ∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val) := by
        calc ε / 2 = ε * (1 / 2) := by ring
          _ ≤ ε * ∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val) :=
              mul_le_mul_of_nonneg_left hIb_half hε0.le
      linarith
    have hsem_gt : a_eps < heatSemigroup B t fN (eB x) := by
      rw [hsem_eq]
      have hprod_trunc : (1 - ε) ^ B *
          (∏ b : Fin B, ∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) ≤
          ∏ b : Fin B, ∫ y : ℝ, heatKernel1D t (x b - y) * f1D b y := by
        have hcB : (1 - ε) ^ B = ∏ _b : Fin B, (1 - ε) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hcB, ← Finset.prod_mul_distrib]
        refine finset_prod_le_prod _ _ _ (fun b _ => mul_nonneg (by linarith) ?_) fun b _ =>
          hcoord_ge b
        linarith [hhalf b]
      have hstrict : a_eps < r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ B := by
        have hrew : a_eps = (r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ B) * (1 - ε) := by
          rw [ha_eps_def]; ring
        rw [hrew]
        have hpos_base : 0 < r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ B := by
          have : 0 < 1 - 2 * ε := by linarith
          have : 0 < 1 - ε := by linarith
          positivity
        calc (r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ B) * (1 - ε)
            < (r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ B) * 1 :=
              mul_lt_mul_of_pos_left (by linarith) hpos_base
          _ = r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ B := mul_one _
      calc a_eps < r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ B := hstrict
        _ = (1 - ε) ^ B * (r1 ^ B * (1 - 2 * ε) ^ B) := mul_comm _ _
        _ ≤ (1 - ε) ^ B *
              (∏ b : Fin B, ∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) :=
            mul_le_mul_of_nonneg_left hprod_wit (pow_nonneg (by linarith) B)
        _ ≤ ∏ b : Fin B, ∫ y : ℝ, heatKernel1D t (x b - y) * f1D b y := hprod_trunc
    simp only [Set.mem_ofPred_eq, heatMaximal]
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun t _ => ‖heatSemigroup B t fN (eB x)‖ₑ) t ht.1)
    rw [Real.eNorm_eq_ofReal (le_trans ha_eps_pos.le hsem_gt.le)]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha_eps_pos.le |>.mpr hsem_gt
  have hvol_G : volume (eB '' G_box) =
      ENNReal.ofReal (∏ b : Fin B, (2 * (K_N : ℝ) * Λ ^ b.val * (P - 2 * η))) := by
    have himg : eB '' G_box = eB.symm ⁻¹' G_box := eB.toEquiv.image_eq_preimage_symm G_box
    have hmeas_G : MeasurableSet G_box := by
      refine MeasurableSet.univ_pi fun b => ?_
      have heq_b : G_1 b = Ico (-(K_N : ℝ) * Λ ^ b.val * P) ((K_N : ℝ) * Λ ^ b.val * P) ∩
          ((fun w : ℝ => w / Λ ^ b.val) ⁻¹' goodResidueSet P η) := rfl
      rw [heq_b]
      have hc : Continuous fun w : ℝ => w / Λ ^ b.val := continuous_id.div_const (Λ ^ b.val)
      exact measurableSet_Ico.inter ((measurableSet_goodResidueSet P η).preimage hc.measurable)
    rw [himg, hmpB.symm.measure_preimage hmeas_G.nullMeasurableSet]
    erw [Measure.pi_pi]
    have hcoord_vol : (∏ b : Fin B, volume (G_1 b)) =
        ∏ b : Fin B, ENNReal.ofReal (2 * (K_N : ℝ) * Λ ^ b.val * (P - 2 * η)) :=
      Finset.prod_congr rfl fun b _ =>
        volume_goodResidueSet_scaled hP hη0 hηP (pow_pos hΛ_pos b.val) K_N
    rw [hcoord_vol, ← ENNReal.ofReal_prod_of_nonneg fun b _ => by
      have : 0 < P - 2 * η := by linarith
      positivity]
  have hweak := hCB fN hfN_int a_eps ha_eps_pos
  have hle_enn : ENNReal.ofReal (a_eps * ∏ b : Fin B, (2 * (K_N : ℝ) * Λ ^ b.val * (P - 2 * η))) ≤
      ENNReal.ofReal (C * ∏ b : Fin B, (2 * (N : ℝ) * Λ ^ b.val * P)) := by
    rw [ENNReal.ofReal_mul ha_eps_pos.le, ENNReal.ofReal_mul hC0.le, ← hvol_G, ← hfN_norm]
    exact (mul_le_mul_of_nonneg_left (measure_mono hG_inc) zero_le).trans hweak
  have hle_real := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC0.le (Finset.prod_nonneg fun b _ => by positivity))).mp hle_enn
  let Q_fac : ℝ := ∏ b : Fin B, (2 * (N : ℝ) * Λ ^ b.val * P)
  have hQ_pos : 0 < Q_fac := Finset.prod_pos fun b _ => by positivity
  have hratio_prod : (∏ b : Fin B, (2 * (K_N : ℝ) * Λ ^ b.val * (P - 2 * η))) =
      (((K_N : ℝ) / (N : ℝ)) ^ B * (1 - 2 * η / P) ^ B) * Q_fac := by
    dsimp [Q_fac]
    have hc1 : ((K_N : ℝ) / (N : ℝ)) ^ B = ∏ _b : Fin B, ((K_N : ℝ) / (N : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hc2 : (1 - 2 * η / P) ^ B = ∏ _b : Fin B, (1 - 2 * η / P) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc1, hc2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    field_simp [hN_pos.ne', hP0.ne']
  have hle_Q : (a_eps * (((N - K_R : ℕ) : ℝ) / (N : ℝ)) ^ B * (1 - 2 * η / P) ^ B) * Q_fac ≤
      C * Q_fac := by
    calc (a_eps * (((N - K_R : ℕ) : ℝ) / (N : ℝ)) ^ B * (1 - 2 * η / P) ^ B) * Q_fac
        = a_eps * ((((K_N : ℝ) / (N : ℝ)) ^ B * (1 - 2 * η / P) ^ B) * Q_fac) := by
          dsimp [K_N]; ring
      _ = a_eps * ∏ b : Fin B, (2 * (K_N : ℝ) * Λ ^ b.val * (P - 2 * η)) := by
          rw [hratio_prod]
      _ ≤ C * Q_fac := hle_real
  exact le_of_mul_le_mul_right hle_Q hQ_pos

/-- **Proposition 2.3 (`lacunary_cell_cover_implies_heat_lower_bound`):**
Given `B ≥ 2`, `P > 2`, `m ∈ (0, 2)` (`r1 = P / (P - 2 + m) > 1`), and a finite cell cover
`[0, 1] ⊆ ⋃_{c < M} [x0 c, x1 c]` with widths `s c > 0` certifying `r1 ^ (B - 1) < γmin ≤ G_raw P m x (s c)`
on every cell, every universal weak-`(1,1)` constant `C` for `heatMaximal n` (`n ≥ B`) satisfies
`r1 ^ B ≤ C`. -/
theorem lacunary_cell_cover_implies_heat_lower_bound
    {B : ℕ} (hB : 2 ≤ B) {P m : ℝ} (hP : 2 < P) (hm0 : 0 < m) (hm2 : m < 2)
    {M : ℕ} (hM : 0 < M) (x0 x1 s : Fin M → ℝ) (hs_pos : ∀ c : Fin M, 0 < s c)
    (hcover : Icc (0 : ℝ) 1 ⊆ ⋃ c : Fin M, Icc (x0 c) (x1 c))
    {γmin : ℝ} (hγ : (P / (P - 2 + m)) ^ (B - 1) < γmin)
    (hcell : ∀ c : Fin M, ∀ x ∈ Icc (x0 c) (x1 c), γmin ≤ G_raw P m x (s c))
    {n : ℕ} (hn : B ≤ n) {C : ℝ}
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f volume →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal a < heatMaximal n f x} ≤
        ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    (P / (P - 2 + m)) ^ B ≤ C := by
  have hB1 : 1 ≤ B := by omega
  have hP0 : 0 < P := lt_trans zero_lt_two hP
  have hCB : ∀ (f : EuclideanSpace ℝ (Fin B) → ℝ), Integrable f volume →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin B) |
          ENNReal.ofReal a < heatMaximal B f x} ≤
        ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ :=
    heat_weak_constant_mono hB1 hn C hC
  have hC1 : 1 ≤ C := one_le_heat_weak_constant B hB1 C hCB
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  obtain ⟨r1, hr1_def, hr1_gt1, hr1_pos⟩ :
      ∃ r1 : ℝ, r1 = P / (P - 2 + m) ∧ 1 < r1 ∧ 0 < r1 := by
    have hden : 0 < P - 2 + m := by linarith
    have hgt : 1 < P / (P - 2 + m) := (one_lt_div hden).mpr (by linarith)
    exact ⟨P / (P - 2 + m), rfl, hgt, lt_trans zero_lt_one hgt⟩
  rw [← hr1_def] at hγ ⊢
  have hden_pos : 0 < P - 2 + m := by linarith
  -- Opaque bounds `s_min ≤ s c ≤ s_max` across `c : Fin M`
  obtain ⟨s_min, s_max, hs_min_pos, hs_min_le, hs_le_max, hs_max_pos⟩ :
      ∃ s_min s_max : ℝ, 0 < s_min ∧ (∀ c : Fin M, s_min ≤ s c) ∧
        (∀ c : Fin M, s c ≤ s_max) ∧ 0 < s_max := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let smin := Finset.univ.inf' Finset.univ_nonempty s
    let smax := Finset.univ.sup' Finset.univ_nonempty s
    have hmin_pos : 0 < smin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun c _ => hs_pos c
    have hmin_le : ∀ c : Fin M, smin ≤ s c := fun c => Finset.inf'_le s (Finset.mem_univ c)
    have hle_max : ∀ c : Fin M, s c ≤ smax := fun c => Finset.le_sup' s (Finset.mem_univ c)
    exact ⟨smin, smax, hmin_pos, hmin_le, hle_max,
      lt_of_lt_of_le hmin_pos ((hmin_le ⟨0, hM⟩).trans (hle_max ⟨0, hM⟩))⟩
  -- Suffices to show `r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ (B + 1) ≤ C` for all `ε ∈ (0, 1 / 4)`
  suffices h_all_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
      r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ (B + 1) ≤ C by
    have htend : Tendsto (fun ε : ℝ => r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ (B + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (r1 ^ B)) := by
      have hc : Continuous fun ε : ℝ => r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ (B + 1) := by fun_prop
      have hval : r1 ^ B * (1 - 2 * (0 : ℝ)) ^ B * (1 - (0 : ℝ)) ^ (B + 1) = r1 ^ B := by ring
      have hc0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hval] at hc0
    exact le_of_tendsto htend
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
        fun ε hε4 hε0 => h_all_eps ε ⟨hε0, hε4⟩))
  intro ε hε
  have hε0 : 0 < ε := hε.1
  have hε4 : ε < 1 / 4 := hε.2
  obtain ⟨a_eps, ha_eps_def, ha_eps_pos⟩ :
      ∃ a_eps : ℝ, a_eps = r1 ^ B * (1 - 2 * ε) ^ B * (1 - ε) ^ (B + 1) ∧ 0 < a_eps := by
    have : 0 < 1 - 2 * ε := by linarith
    have : 0 < 1 - ε := by linarith
    exact ⟨_, rfl, by positivity⟩
  rw [← ha_eps_def]
  -- Suffices to show `a_eps * (1 - 2 * η / P) ^ B ≤ C` for all `η ∈ (0, min (1 / 4) ((P - 2) / 4))`
  obtain ⟨η_top, hη_top_pos, hη_top_le⟩ :
      ∃ η_top : ℝ, 0 < η_top ∧ η_top ≤ (P - 2) / 4 :=
    ⟨min (1 / 4) ((P - 2) / 4), lt_min (by norm_num) (by linarith), min_le_right _ _⟩
  suffices h_all_eta : ∀ η ∈ Ioo (0 : ℝ) η_top, a_eps * (1 - 2 * η / P) ^ B ≤ C by
    have htend : Tendsto (fun η : ℝ => a_eps * (1 - 2 * η / P) ^ B)
        (𝓝[>] (0 : ℝ)) (𝓝 a_eps) := by
      have hc : Continuous fun η : ℝ => a_eps * (1 - 2 * η / P) ^ B := by fun_prop
      have hval : a_eps * (1 - 2 * (0 : ℝ) / P) ^ B = a_eps := by ring
      have hc0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hval] at hc0
    exact le_of_tendsto htend
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (gt_mem_nhds hη_top_pos)
        fun η hη_lt hη_gt => h_all_eta η ⟨hη_gt, hη_lt⟩))
  intro η hη
  have hη0 : 0 < η := hη.1
  have hηP : 1 + η < P - 1 - η := by linarith [hη.2, hη_top_le]
  -- Opaque `δ ∈ (0, s_min / 2)` so `√2 * rexp (-η ^ 2 / (4 * δ ^ 2)) ≤ ε`
  obtain ⟨δ, hδ_pos, hδ_lt_smin2, hδ_tail⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < s_min / 2 ∧ √2 * rexp (-η ^ 2 / (4 * δ ^ 2)) ≤ ε := by
    let B_δ : ℝ := max 1 (Real.log (2 / ε))
    have hB_δ_pos : 0 < B_δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let d0 : ℝ := min (s_min / 3) (η / (2 * √B_δ))
    have hd0_pos : 0 < d0 := lt_min (by positivity) (by positivity)
    refine ⟨d0, hd0_pos, (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have hd0_le : d0 ≤ η / (2 * √B_δ) := min_le_right _ _
    have h4δ2 : 4 * d0 ^ 2 ≤ η ^ 2 / B_δ := by
      have hsq : d0 ^ 2 ≤ (η / (2 * √B_δ)) ^ 2 := pow_le_pow_left₀ hd0_pos.le hd0_le 2
      have hrew : 4 * (η / (2 * √B_δ)) ^ 2 = η ^ 2 / B_δ := by
        rw [div_pow, mul_pow, Real.sq_sqrt hB_δ_pos.le]
        field_simp [hB_δ_pos.ne']
        ring
      linarith
    have hquo : B_δ ≤ η ^ 2 / (4 * d0 ^ 2) := by
      have h1 := div_le_div_of_nonneg_left (sq_nonneg η) (by positivity : 0 < 4 * d0 ^ 2) h4δ2
      have h2 : η ^ 2 / (η ^ 2 / B_δ) = B_δ := by field_simp [hη0.ne', hB_δ_pos.ne']
      linarith
    have hlog : Real.log (2 / ε) ≤ η ^ 2 / (4 * d0 ^ 2) := (le_max_right 1 _).trans hquo
    have hexp_le : rexp (-η ^ 2 / (4 * d0 ^ 2)) ≤ ε / 2 := by
      calc rexp (-η ^ 2 / (4 * d0 ^ 2)) ≤ rexp (-Real.log (2 / ε)) := by
            apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
        _ = (2 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / 2 := inv_div _ _
    have hs2_lt2 : √2 < 2 := by have := qSqrt2_bounds.2; unfold qSqrt2Hi at this; linarith
    calc √2 * rexp (-η ^ 2 / (4 * d0 ^ 2)) ≤ 2 * (ε / 2) :=
          mul_le_mul hs2_lt2.le hexp_le (Real.exp_pos _).le zero_le_two
      _ = ε := by ring
  -- Opaque `g_tilde u = r1 * G_raw P m u δ`
  obtain ⟨g_tilde, hg_def, hg_cont, hg_per, hg_nn, hg_period, hg_mean_zero⟩ :
      ∃ g_tilde : ℝ → ℝ, (∀ u, g_tilde u = r1 * G_raw P m u δ) ∧ Continuous g_tilde ∧
        Function.Periodic g_tilde P ∧ (∀ u, 0 ≤ g_tilde u) ∧
        (∫ u in Ico (0 : ℝ) P, g_tilde u = P) ∧
        (∫ w in (0 : ℝ)..P, (g_tilde w - 1) = 0) := by
    let gt : ℝ → ℝ := fun u => r1 * G_raw P m u δ
    have hgt_cont : Continuous gt := continuous_const.mul (continuous_G_raw hP0 hδ_pos)
    have hgt_per : Function.Periodic gt P := fun u => by
      have hp := G_raw_periodic P m δ u
      dsimp only at hp
      dsimp [gt]
      rw [hp]
    have hgt_nn : ∀ u, 0 ≤ gt u := fun u => mul_nonneg hr1_pos.le (G_raw_nonneg hm0.le hδ_pos u)
    have hgt_period : ∫ u in Ico (0 : ℝ) P, gt u = P := by
      dsimp [gt]
      rw [integral_const_mul, integral_Ico_G_raw hP hm0.le hδ_pos, hr1_def]
      field_simp [hden_pos.ne']
    have hgt_mean : ∫ w in (0 : ℝ)..P, (gt w - 1) = 0 := by
      rw [intervalIntegral.integral_sub (hgt_cont.intervalIntegrable 0 P)
        (continuous_const.intervalIntegrable 0 P),
        intervalIntegral.integral_of_le hP0.le,
        MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc.symm, hgt_period,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, sub_self]
    exact ⟨gt, fun _ => rfl, hgt_cont, hgt_per, hgt_nn, hgt_period, hgt_mean⟩
  obtain ⟨M_g, hMg1, hMg_bound⟩ := periodic_exists_bound hP0 hg_cont hg_per
  -- Step 1: Opaque `s' : Fin M → ℝ` and `s'_min > 0` for the gap peak
  obtain ⟨s', s'_min, hs'_min_pos, hs'_ge_min, hs'_pos, hs'_le_max, hs'_sq⟩ :
      ∃ (s' : Fin M → ℝ) (s'_min : ℝ), 0 < s'_min ∧ (∀ c, s'_min ≤ s' c) ∧
        (∀ c, 0 < s' c) ∧ (∀ c, s' c ≤ s_max) ∧ (∀ c, δ ^ 2 + (s' c) ^ 2 = (s c) ^ 2) := by
    let sp : Fin M → ℝ := fun c => √((s c) ^ 2 - δ ^ 2)
    let sp_min : ℝ := (1 / 2) * s_min
    have hsp_min_pos : 0 < sp_min := by dsimp [sp_min]; positivity
    have hsp_ge : ∀ c : Fin M, sp_min ≤ sp c := by
      intro c
      dsimp [sp_min, sp]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2) * s_min)]
      apply Real.sqrt_le_sqrt
      have h1 := hs_min_le c
      nlinarith [hδ_lt_smin2]
    have hsp_pos : ∀ c : Fin M, 0 < sp c := fun c => lt_of_lt_of_le hsp_min_pos (hsp_ge c)
    have hsp_le : ∀ c : Fin M, sp c ≤ s_max := by
      intro c
      dsimp [sp]
      rw [← Real.sqrt_sq hs_max_pos.le]
      apply Real.sqrt_le_sqrt
      have h1 := hs_le_max c
      have h2 := hs_pos c
      have : 0 ≤ (s c + s_max) * (s_max - s c) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg δ]
    have hsp_sq : ∀ c : Fin M, δ ^ 2 + (sp c) ^ 2 = (s c) ^ 2 := by
      intro c
      dsimp [sp]
      have : 0 ≤ (s c) ^ 2 - δ ^ 2 := by
        have h1 := hs_min_le c
        nlinarith [hδ_lt_smin2, hδ_pos]
      rw [Real.sq_sqrt this]
      ring
    exact ⟨sp, sp_min, hsp_min_pos, hsp_ge, hsp_pos, hsp_le, hsp_sq⟩
  have hgap_peak : ∀ u : ℝ,
      u - (⌊u / P⌋ : ℝ) * P ∈ Icc (0 : ℝ) 1 ∪ Ico (P - 1) P →
      ∃ c : Fin M, r1 ^ B ≤ ∫ v : ℝ, heatKernel1D ((s' c) ^ 2 / 2) (u - v) * g_tilde v := by
    intro u hu
    have hconv_c : ∀ c : Fin M,
        ∫ v : ℝ, heatKernel1D ((s' c) ^ 2 / 2) (u - v) * g_tilde v =
          r1 * G_raw P m u (s c) := by
      intro c
      have heq : (fun v : ℝ => heatKernel1D ((s' c) ^ 2 / 2) (u - v) * g_tilde v) =
          fun v : ℝ => r1 * (heatKernel1D ((s' c) ^ 2 / 2) (u - v) * G_raw P m v δ) := by
        funext v; rw [hg_def v]; ring
      rw [heq, integral_const_mul,
        heatKernel1D_conv_G_raw hP0 hm0.le hδ_pos (hs'_pos c) (hs_pos c) (hs'_sq c) u]
    have hpow_B : r1 ^ B = r1 * r1 ^ (B - 1) := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ']
    rcases hu with hu01 | huP
    · obtain ⟨c, hc⟩ := mem_iUnion.mp (hcover hu01)
      refine ⟨c, ?_⟩
      rw [hconv_c c, ← periodic_sub_int_mul (G_raw_periodic P m (s c)) u ⌊u / P⌋, hpow_B]
      exact mul_le_mul_of_nonneg_left (hγ.le.trans (hcell c _ hc)) hr1_pos.le
    · have hP_sub : P - (u - (⌊u / P⌋ : ℝ) * P) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [huP.2], by linarith [huP.1]⟩
      obtain ⟨c, hc⟩ := mem_iUnion.mp (hcover hP_sub)
      refine ⟨c, ?_⟩
      rw [hconv_c c, ← periodic_sub_int_mul (G_raw_periodic P m (s c)) u ⌊u / P⌋, hpow_B]
      have hsym : G_raw P m (u - (⌊u / P⌋ : ℝ) * P) (s c) =
          G_raw P m (P - (u - (⌊u / P⌋ : ℝ) * P)) (s c) := by
        let w := u - (⌊u / P⌋ : ℝ) * P
        change G_raw P m w (s c) = G_raw P m (P - w) (s c)
        rw [← G_raw_neg P m (P - w) (s c), show -(P - w) = w - P by ring]
        have hp := G_raw_periodic P m (s c) (w - P)
        dsimp only at hp
        rw [sub_add_cancel] at hp
        exact hp
      rw [hsym]
      exact mul_le_mul_of_nonneg_left (hγ.le.trans (hcell c _ hc)) hr1_pos.le
  -- Step 2: Small-time persistence on `[1 + η, P - 1 - η] mod Pℤ`
  obtain ⟨τ_min, hτ_min_pos, hτ_min_prop⟩ :=
    small_time_persistence_1D hP0 hg_cont hg_per hMg1 hMg_bound (ε' := r1 * ε) (by positivity)
  have hbridge_persist : ∀ τ ∈ Ioc (0 : ℝ) τ_min, ∀ u : ℝ,
      u - (⌊u / P⌋ : ℝ) * P ∈ Icc (1 + η) (P - 1 - η) →
      r1 * (1 - 2 * ε) ≤ ∫ v : ℝ, heatKernel1D τ (u - v) * g_tilde v := by
    intro τ hτ u hu
    have h1 := G_raw_ge_of_mem_bridge hP hm0.le hδ_pos hη0 hηP hu
    have h2 : r1 * (1 - ε) ≤ g_tilde u := by
      rw [hg_def u]
      exact mul_le_mul_of_nonneg_left (by linarith [hδ_tail]) hr1_pos.le
    have h3 := (abs_le.mp (hτ_min_prop τ hτ u)).1
    linarith
  -- Step 3: Opaque `τ_max > 0` for large-time homogenization (`Equation (2.6)`)
  obtain ⟨τ_max, hτ_max_pos, hlarge_homog⟩ :
      ∃ τ_max : ℝ, 0 < τ_max ∧ ∀ τ : ℝ, τ_max ≤ τ → ∀ u : ℝ,
        1 - ε ≤ ∫ y : ℝ, heatKernel1D τ (u - y) * g_tilde y := by
    let M_h : ℝ := M_g + 1
    have hMh_bound : ∀ v : ℝ, |g_tilde v - 1| ≤ M_h := fun v => by
      dsimp [M_h]
      linarith [abs_sub (g_tilde v) 1, hMg_bound v, show |(1 : ℝ)| = 1 by norm_num]
    let tmax : ℝ := max (s_max ^ 2) (((P * M_h) / ε) ^ 2 / π + 1)
    have htmax_pos : 0 < tmax := lt_of_lt_of_le (pow_pos hs_max_pos 2) (le_max_left _ _)
    refine ⟨tmax, htmax_pos, fun τ hτ u => ?_⟩
    have hτ0 : 0 < τ := lt_of_lt_of_le htmax_pos hτ
    have hibp := large_time_homogenization_1D hP0 hg_cont hg_per hg_mean_zero hMh_bound hτ0 u
    have hle_eps : (P * M_h) / √(π * τ) ≤ ε := by
      have hτ_ge : ((P * M_h) / ε) ^ 2 / π < τ := by
        have := le_max_right (s_max ^ 2) (((P * M_h) / ε) ^ 2 / π + 1)
        linarith
      have hπτ : ((P * M_h) / ε) ^ 2 < π * τ := by
        have := mul_lt_mul_of_pos_left hτ_ge pi_pos
        rwa [mul_div_cancel₀ _ pi_pos.ne'] at this
      have hsqrt_gt : (P * M_h) / ε < √(π * τ) := by
        rw [← Real.sqrt_sq (by dsimp [M_h]; positivity : 0 ≤ (P * M_h) / ε)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hπτ
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have := (div_lt_iff₀ hε0).mp hsqrt_gt
      linarith
    linarith [(abs_le.mp hibp).1]
  -- Step 4: Opaque scale factor `Λ > 1` and time cap `T_star > 0`
  obtain ⟨Λ, hΛ_gt1, hΛ_pos, hΛ_large, hΛ_small⟩ :
      ∃ Λ : ℝ, 1 < Λ ∧ 0 < Λ ∧ √(2 * τ_max) / s'_min < Λ ∧ s_max / √(2 * τ_min) < Λ := by
    let lam0 : ℝ := max 2 (√(2 * τ_max) / s'_min + s_max / √(2 * τ_min) + 1)
    have hgt1 : 1 < lam0 := lt_of_lt_of_le one_lt_two (le_max_left _ _)
    have h2 := le_max_right 2 (√(2 * τ_max) / s'_min + s_max / √(2 * τ_min) + 1)
    have hp1 : 0 < s_max / √(2 * τ_min) := by positivity
    have hp2 : 0 < √(2 * τ_max) / s'_min := by positivity
    exact ⟨lam0, hgt1, lt_trans zero_lt_one hgt1, by linarith, by linarith⟩
  obtain ⟨T_star, hT_star_pos, hT_min_le, hT_max_le⟩ :
      ∃ T_star : ℝ, 0 < T_star ∧ τ_min ≤ T_star ∧ Λ ^ (2 * B) * s_max ^ 2 ≤ T_star :=
    ⟨max τ_min (Λ ^ (2 * B) * s_max ^ 2), lt_of_lt_of_le hτ_min_pos (le_max_left _ _),
      le_max_left _ _, le_max_right _ _⟩
  -- Witnessing time existence for any `x : Fin B → ℝ` with `∀ b, x b / Λ ^ b.val ∈ goodResidueSet P η`
  have hwit : ∀ x : Fin B → ℝ, (∀ b : Fin B, x b / Λ ^ b.val ∈ goodResidueSet P η) →
      ∃ t ∈ Ioc (0 : ℝ) T_star,
        (∀ b : Fin B, 1 / 2 ≤ ∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) ∧
        r1 ^ B * (1 - 2 * ε) ^ B ≤
          ∏ b : Fin B, (∫ y : ℝ, heatKernel1D t (x b - y) * g_tilde (y / Λ ^ b.val)) :=
    lacunary_witness_time_exists hr1_gt1 hε0 hε4 hs_max_pos hs'_min_pos hτ_min_pos hτ_max_pos
      hΛ_gt1 hΛ_large hΛ_small hT_min_le hT_max_le hs'_ge_min hs'_pos hs'_le_max
      hgap_peak hbridge_persist hlarge_homog
  -- Step 5: Opaque truncation radius `R > 0` and integer `K_R : ℕ`
  obtain ⟨R, hR_pos, hR_tail⟩ :
      ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Ioc (0 : ℝ) T_star, ∀ w : ℝ,
        M_g * ∫ y in (Icc (w - R) (w + R))ᶜ, heatKernel1D t (w - y) ≤ ε / 2 := by
    have hMg_pos : 0 < M_g := lt_of_lt_of_le zero_lt_one hMg1
    let B_R : ℝ := max 1 (Real.log (4 * M_g / ε))
    have hB_R_pos : 0 < B_R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let R0 : ℝ := √(8 * T_star * B_R)
    have hR0_pos : 0 < R0 := by dsimp [R0]; positivity
    refine ⟨R0, hR0_pos, fun t ht w => ?_⟩
    have ht0 : 0 < t := ht.1
    have h1 := integral_compl_Icc_heatKernel1D_le ht0 hR0_pos.le w
    have hR2 : R0 ^ 2 = 8 * T_star * B_R := Real.sq_sqrt (by positivity)
    have hquo : B_R ≤ R0 ^ 2 / (8 * t) := by
      rw [hR2]
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * T_star * B_R)
        (by positivity : 0 < 8 * t) (by linarith [ht.2] : 8 * t ≤ 8 * T_star)
      have hsimp : (8 * T_star * B_R) / (8 * T_star) = B_R := by
        field_simp [hT_star_pos.ne']
      linarith
    have hlog : Real.log (4 * M_g / ε) ≤ R0 ^ 2 / (8 * t) := (le_max_right 1 _).trans hquo
    have hexp_le : rexp (-R0 ^ 2 / (8 * t)) ≤ ε / (4 * M_g) := by
      calc rexp (-R0 ^ 2 / (8 * t)) ≤ rexp (-Real.log (4 * M_g / ε)) := by
            apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
        _ = (4 * M_g / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / (4 * M_g) := inv_div _ _
    have hs2_lt2 : √2 < 2 := by have := qSqrt2_bounds.2; unfold qSqrt2Hi at this; linarith
    calc M_g * ∫ y in (Icc (w - R0) (w + R0))ᶜ, heatKernel1D t (w - y)
        ≤ M_g * (√2 * rexp (-R0 ^ 2 / (8 * t))) :=
          mul_le_mul_of_nonneg_left h1 hMg_pos.le
      _ ≤ M_g * (2 * (ε / (4 * M_g))) := by
          refine mul_le_mul_of_nonneg_left ?_ hMg_pos.le
          exact mul_le_mul hs2_lt2.le hexp_le (Real.exp_pos _).le zero_le_two
      _ = ε / 2 := by field_simp [hMg_pos.ne']; ring
  obtain ⟨K_R, hKR_P⟩ : ∃ K_R : ℕ, R ≤ (K_R : ℝ) * P := by
    refine ⟨⌈R / P⌉₊ + 1, ?_⟩
    push_cast
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (R / P)) hP0.le
    rw [div_mul_cancel₀ _ hP0.ne'] at h1
    linarith
  have h_for_N : ∀ N : ℕ, K_R < N →
      a_eps * (((N - K_R : ℕ) : ℝ) / (N : ℝ)) ^ B * (1 - 2 * η / P) ^ B ≤ C :=
    fun _ hN => lacunary_truncated_box_bound hP hη0 hηP hr1_pos hε0 hε4 ha_eps_def
      hΛ_gt1 hC0 hg_cont hg_per hg_nn hg_period hMg_bound hwit hR_tail hKR_P hCB hN
  -- Pass `N → ∞`: `(N - K_R) / N = 1 - K_R / N → 1`
  have htend_N : Tendsto
      (fun N : ℕ => a_eps * ((1 - (K_R : ℝ) / (N : ℝ)) ^ B) * (1 - 2 * η / P) ^ B)
      atTop (𝓝 (a_eps * (1 - 2 * η / P) ^ B)) := by
    have hinv : Tendsto (fun N : ℕ => (K_R : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (K_R : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hpow : Tendsto (fun N : ℕ => (1 - (K_R : ℝ) / (N : ℝ)) ^ B) atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow B)
    simpa using ((tendsto_const_nhds (x := a_eps)).mul hpow).mul
      (tendsto_const_nhds (x := (1 - 2 * η / P) ^ B))
  refine le_of_tendsto htend_N ?_
  filter_upwards [Filter.Ioi_mem_atTop K_R] with N hN
  have hN' : K_R < N := mem_Ioi.mp hN
  have hsub_eq : (1 - (K_R : ℝ) / (N : ℝ)) = ((N - K_R : ℕ) : ℝ) / (N : ℝ) := by
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [Nat.cast_sub hN'.le]
    field_simp [hN0]
  rw [hsub_eq]
  exact h_for_N N hN'

/-! ## 5. Certified `n ≥ 2` and `n ≥ 3` Headline Lower Bounds (`Theorem 1.2(1)–(2)`, `§6.1`) -/

/-- Elementary interval-chain cover: any sequence `q : ℕ → ℝ` covers `[q 0, q N]` by
`⋃ c : Fin N, [q c, q (c + 1)]` whenever `0 < N`. -/
theorem icc_subset_iUnion_fin_chain {N : ℕ} (hN : 0 < N) (q : ℕ → ℝ) :
    Icc (q 0) (q N) ⊆ ⋃ c : Fin N, Icc (q c.val) (q (c.val + 1)) := by
  induction N with
  | zero => exact absurd hN (Nat.lt_irrefl 0)
  | succ n ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact mem_iUnion.mpr ⟨⟨0, Nat.zero_lt_one⟩, hx⟩
    · rcases le_total x (q n) with hxL | hxR
      · obtain ⟨c, hc⟩ := mem_iUnion.mp (ih hn ⟨hx.1, hxL⟩)
        exact mem_iUnion.mpr ⟨⟨c.val, by omega⟩, hc⟩
      · exact mem_iUnion.mpr ⟨⟨n, by omega⟩, ⟨hxR, hx.2⟩⟩

/-! ### 5.1. Table 2.1: 40-Cell Pure-`ℚ` Certificate for `B = 2` (`P_2 = 61/10`, `m_2 = 3909/2000`) -/

def b2KnotQ : ℕ → ℚ
  | 0 => (0 : ℚ)
  | 1 => (1 / 8 : ℚ)
  | 2 => (1 / 4 : ℚ)
  | 3 => (3 / 8 : ℚ)
  | 4 => (1 / 2 : ℚ)
  | 5 => (9 / 16 : ℚ)
  | 6 => (5 / 8 : ℚ)
  | 7 => (11 / 16 : ℚ)
  | 8 => (3 / 4 : ℚ)
  | 9 => (25 / 32 : ℚ)
  | 10 => (13 / 16 : ℚ)
  | 11 => (27 / 32 : ℚ)
  | 12 => (7 / 8 : ℚ)
  | 13 => (57 / 64 : ℚ)
  | 14 => (29 / 32 : ℚ)
  | 15 => (59 / 64 : ℚ)
  | 16 => (15 / 16 : ℚ)
  | 17 => (121 / 128 : ℚ)
  | 18 => (61 / 64 : ℚ)
  | 19 => (123 / 128 : ℚ)
  | 20 => (31 / 32 : ℚ)
  | 21 => (249 / 256 : ℚ)
  | 22 => (125 / 128 : ℚ)
  | 23 => (251 / 256 : ℚ)
  | 24 => (63 / 64 : ℚ)
  | 25 => (505 / 512 : ℚ)
  | 26 => (253 / 256 : ℚ)
  | 27 => (507 / 512 : ℚ)
  | 28 => (127 / 128 : ℚ)
  | 29 => (1017 / 1024 : ℚ)
  | 30 => (509 / 512 : ℚ)
  | 31 => (1019 / 1024 : ℚ)
  | 32 => (255 / 256 : ℚ)
  | 33 => (1021 / 1024 : ℚ)
  | 34 => (2043 / 2048 : ℚ)
  | 35 => (511 / 512 : ℚ)
  | 36 => (2045 / 2048 : ℚ)
  | 37 => (1023 / 1024 : ℚ)
  | 38 => (2047 / 2048 : ℚ)
  | 39 => (4095 / 4096 : ℚ)
  | _ => (1 : ℚ)

def b2WidthQ : Fin 40 → ℚ := fun c =>
  match c.val with
  | 0 => (313 / 5000 : ℚ)
  | 1 => (939 / 5000 : ℚ)
  | 2 => (323 / 1000 : ℚ)
  | 3 => (63 / 125 : ℚ)
  | 4 => (6473 / 10000 : ℚ)
  | 5 => (3719 / 5000 : ℚ)
  | 6 => (8313 / 10000 : ℚ)
  | 7 => (9291 / 10000 : ℚ)
  | 8 => (249 / 250 : ℚ)
  | 9 => (649 / 625 : ℚ)
  | 10 => (10827 / 10000 : ℚ)
  | 11 => (1411 / 1250 : ℚ)
  | 12 => (5803 / 5000 : ℚ)
  | 13 => (1471 / 1250 : ℚ)
  | 14 => (121 / 100 : ℚ)
  | 15 => (1227 / 1000 : ℚ)
  | 16 => (12441 / 10000 : ℚ)
  | 17 => (12441 / 10000 : ℚ)
  | 18 => (1577 / 1250 : ℚ)
  | 19 => (1577 / 1250 : ℚ)
  | 20 => (1599 / 1250 : ℚ)
  | 21 => (1599 / 1250 : ℚ)
  | 22 => (1599 / 1250 : ℚ)
  | 23 => (1599 / 1250 : ℚ)
  | 24 => (12971 / 10000 : ℚ)
  | 25 => (12971 / 10000 : ℚ)
  | 26 => (12971 / 10000 : ℚ)
  | 27 => (12971 / 10000 : ℚ)
  | 28 => (12971 / 10000 : ℚ)
  | 29 => (12971 / 10000 : ℚ)
  | 30 => (12971 / 10000 : ℚ)
  | 31 => (12971 / 10000 : ℚ)
  | 32 => (12971 / 10000 : ℚ)
  | 33 => (12971 / 10000 : ℚ)
  | 34 => (12971 / 10000 : ℚ)
  | 35 => (12971 / 10000 : ℚ)
  | 36 => (12971 / 10000 : ℚ)
  | 37 => (12971 / 10000 : ℚ)
  | 38 => (12971 / 10000 : ℚ)
  | _ => (12971 / 10000 : ℚ)

private theorem b2_cell_cert_0 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (0 : ℚ) (1 / 8 : ℚ) (313 / 5000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_1 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (1 / 8 : ℚ) (1 / 4 : ℚ) (939 / 5000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_2 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (1 / 4 : ℚ) (3 / 8 : ℚ) (323 / 1000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_3 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (3 / 8 : ℚ) (1 / 2 : ℚ) (63 / 125 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_4 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (1 / 2 : ℚ) (9 / 16 : ℚ) (6473 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_5 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (9 / 16 : ℚ) (5 / 8 : ℚ) (3719 / 5000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_6 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (5 / 8 : ℚ) (11 / 16 : ℚ) (8313 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_7 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (11 / 16 : ℚ) (3 / 4 : ℚ) (9291 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_8 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (3 / 4 : ℚ) (25 / 32 : ℚ) (249 / 250 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_9 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (25 / 32 : ℚ) (13 / 16 : ℚ) (649 / 625 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_10 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (13 / 16 : ℚ) (27 / 32 : ℚ) (10827 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_11 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (27 / 32 : ℚ) (7 / 8 : ℚ) (1411 / 1250 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_12 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (7 / 8 : ℚ) (57 / 64 : ℚ) (5803 / 5000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_13 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (57 / 64 : ℚ) (29 / 32 : ℚ) (1471 / 1250 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_14 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (29 / 32 : ℚ) (59 / 64 : ℚ) (121 / 100 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_15 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (59 / 64 : ℚ) (15 / 16 : ℚ) (1227 / 1000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_16 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (15 / 16 : ℚ) (121 / 128 : ℚ) (12441 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_17 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (121 / 128 : ℚ) (61 / 64 : ℚ) (12441 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_18 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (61 / 64 : ℚ) (123 / 128 : ℚ) (1577 / 1250 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_19 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (123 / 128 : ℚ) (31 / 32 : ℚ) (1577 / 1250 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_20 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (31 / 32 : ℚ) (249 / 256 : ℚ) (1599 / 1250 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_21 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (249 / 256 : ℚ) (125 / 128 : ℚ) (1599 / 1250 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_22 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (125 / 128 : ℚ) (251 / 256 : ℚ) (1599 / 1250 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_23 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (251 / 256 : ℚ) (63 / 64 : ℚ) (1599 / 1250 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_24 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (63 / 64 : ℚ) (505 / 512 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_25 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (505 / 512 : ℚ) (253 / 256 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_26 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (253 / 256 : ℚ) (507 / 512 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_27 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (507 / 512 : ℚ) (127 / 128 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_28 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (127 / 128 : ℚ) (1017 / 1024 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_29 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (1017 / 1024 : ℚ) (509 / 512 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_30 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (509 / 512 : ℚ) (1019 / 1024 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_31 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (1019 / 1024 : ℚ) (255 / 256 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_32 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (255 / 256 : ℚ) (1021 / 1024 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_33 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (1021 / 1024 : ℚ) (2043 / 2048 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_34 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (2043 / 2048 : ℚ) (511 / 512 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_35 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (511 / 512 : ℚ) (2045 / 2048 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_36 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (2045 / 2048 : ℚ) (1023 / 1024 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_37 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (1023 / 1024 : ℚ) (2047 / 2048 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_38 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (2047 / 2048 : ℚ) (4095 / 4096 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b2_cell_cert_39 :
    (100753 / 100000 : ℚ) ≤ cellLowerBoundQ (4095 / 4096 : ℚ) (1 : ℚ) (12971 / 10000 : ℚ) (61 / 10) (3909 / 2000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

theorem b2_all_cells_certified (c : Fin 40) :
    (100753 / 100000 : ℚ) ≤
      cellLowerBoundQ (b2KnotQ c.val) (b2KnotQ (c.val + 1)) (b2WidthQ c) (61 / 10) (3909 / 2000) := by
  fin_cases c
  · exact b2_cell_cert_0
  · exact b2_cell_cert_1
  · exact b2_cell_cert_2
  · exact b2_cell_cert_3
  · exact b2_cell_cert_4
  · exact b2_cell_cert_5
  · exact b2_cell_cert_6
  · exact b2_cell_cert_7
  · exact b2_cell_cert_8
  · exact b2_cell_cert_9
  · exact b2_cell_cert_10
  · exact b2_cell_cert_11
  · exact b2_cell_cert_12
  · exact b2_cell_cert_13
  · exact b2_cell_cert_14
  · exact b2_cell_cert_15
  · exact b2_cell_cert_16
  · exact b2_cell_cert_17
  · exact b2_cell_cert_18
  · exact b2_cell_cert_19
  · exact b2_cell_cert_20
  · exact b2_cell_cert_21
  · exact b2_cell_cert_22
  · exact b2_cell_cert_23
  · exact b2_cell_cert_24
  · exact b2_cell_cert_25
  · exact b2_cell_cert_26
  · exact b2_cell_cert_27
  · exact b2_cell_cert_28
  · exact b2_cell_cert_29
  · exact b2_cell_cert_30
  · exact b2_cell_cert_31
  · exact b2_cell_cert_32
  · exact b2_cell_cert_33
  · exact b2_cell_cert_34
  · exact b2_cell_cert_35
  · exact b2_cell_cert_36
  · exact b2_cell_cert_37
  · exact b2_cell_cert_38
  · exact b2_cell_cert_39

private theorem b2_knots_valid (c : Fin 40) :
    0 ≤ b2KnotQ c.val ∧ b2KnotQ c.val ≤ b2KnotQ (c.val + 1) ∧
      b2KnotQ (c.val + 1) ≤ 1 ∧ 0 < b2WidthQ c := by
  fin_cases c <;> (dsimp [b2KnotQ, b2WidthQ]; norm_num)

/-! ### 5.2. Table 2.2: 37-Cell Pure-`ℚ` Certificate for `B = 3` (`P_3 = 63/10`, `m_3 = 1967/1000`) -/

def b3KnotQ : ℕ → ℚ
  | 0 => (0 : ℚ)
  | 1 => (1 / 8 : ℚ)
  | 2 => (1 / 4 : ℚ)
  | 3 => (3 / 8 : ℚ)
  | 4 => (1 / 2 : ℚ)
  | 5 => (9 / 16 : ℚ)
  | 6 => (5 / 8 : ℚ)
  | 7 => (11 / 16 : ℚ)
  | 8 => (3 / 4 : ℚ)
  | 9 => (25 / 32 : ℚ)
  | 10 => (13 / 16 : ℚ)
  | 11 => (27 / 32 : ℚ)
  | 12 => (7 / 8 : ℚ)
  | 13 => (57 / 64 : ℚ)
  | 14 => (29 / 32 : ℚ)
  | 15 => (59 / 64 : ℚ)
  | 16 => (15 / 16 : ℚ)
  | 17 => (121 / 128 : ℚ)
  | 18 => (61 / 64 : ℚ)
  | 19 => (123 / 128 : ℚ)
  | 20 => (31 / 32 : ℚ)
  | 21 => (249 / 256 : ℚ)
  | 22 => (125 / 128 : ℚ)
  | 23 => (251 / 256 : ℚ)
  | 24 => (63 / 64 : ℚ)
  | 25 => (505 / 512 : ℚ)
  | 26 => (253 / 256 : ℚ)
  | 27 => (507 / 512 : ℚ)
  | 28 => (127 / 128 : ℚ)
  | 29 => (509 / 512 : ℚ)
  | 30 => (1019 / 1024 : ℚ)
  | 31 => (255 / 256 : ℚ)
  | 32 => (1021 / 1024 : ℚ)
  | 33 => (511 / 512 : ℚ)
  | 34 => (2045 / 2048 : ℚ)
  | 35 => (1023 / 1024 : ℚ)
  | 36 => (2047 / 2048 : ℚ)
  | _ => (1 : ℚ)

def b3WidthQ : Fin 37 → ℚ := fun c =>
  match c.val with
  | 0 => (313 / 5000 : ℚ)
  | 1 => (939 / 5000 : ℚ)
  | 2 => (323 / 1000 : ℚ)
  | 3 => (63 / 125 : ℚ)
  | 4 => (6473 / 10000 : ℚ)
  | 5 => (3719 / 5000 : ℚ)
  | 6 => (8313 / 10000 : ℚ)
  | 7 => (9291 / 10000 : ℚ)
  | 8 => (249 / 250 : ℚ)
  | 9 => (649 / 625 : ℚ)
  | 10 => (10827 / 10000 : ℚ)
  | 11 => (1411 / 1250 : ℚ)
  | 12 => (5803 / 5000 : ℚ)
  | 13 => (1471 / 1250 : ℚ)
  | 14 => (11933 / 10000 : ℚ)
  | 15 => (1227 / 1000 : ℚ)
  | 16 => (12441 / 10000 : ℚ)
  | 17 => (12441 / 10000 : ℚ)
  | 18 => (1577 / 1250 : ℚ)
  | 19 => (1577 / 1250 : ℚ)
  | 20 => (1599 / 1250 : ℚ)
  | 21 => (1599 / 1250 : ℚ)
  | 22 => (1599 / 1250 : ℚ)
  | 23 => (1599 / 1250 : ℚ)
  | 24 => (12971 / 10000 : ℚ)
  | 25 => (12971 / 10000 : ℚ)
  | 26 => (12971 / 10000 : ℚ)
  | 27 => (12971 / 10000 : ℚ)
  | 28 => (12971 / 10000 : ℚ)
  | 29 => (12971 / 10000 : ℚ)
  | 30 => (12971 / 10000 : ℚ)
  | 31 => (12971 / 10000 : ℚ)
  | 32 => (12971 / 10000 : ℚ)
  | 33 => (13153 / 10000 : ℚ)
  | 34 => (13153 / 10000 : ℚ)
  | 35 => (13153 / 10000 : ℚ)
  | _ => (13153 / 10000 : ℚ)

private theorem b3_cell_cert_0 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (0 : ℚ) (1 / 8 : ℚ) (313 / 5000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_1 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (1 / 8 : ℚ) (1 / 4 : ℚ) (939 / 5000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_2 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (1 / 4 : ℚ) (3 / 8 : ℚ) (323 / 1000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_3 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (3 / 8 : ℚ) (1 / 2 : ℚ) (63 / 125 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_4 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (1 / 2 : ℚ) (9 / 16 : ℚ) (6473 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_5 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (9 / 16 : ℚ) (5 / 8 : ℚ) (3719 / 5000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_6 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (5 / 8 : ℚ) (11 / 16 : ℚ) (8313 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_7 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (11 / 16 : ℚ) (3 / 4 : ℚ) (9291 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_8 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (3 / 4 : ℚ) (25 / 32 : ℚ) (249 / 250 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_9 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (25 / 32 : ℚ) (13 / 16 : ℚ) (649 / 625 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_10 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (13 / 16 : ℚ) (27 / 32 : ℚ) (10827 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_11 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (27 / 32 : ℚ) (7 / 8 : ℚ) (1411 / 1250 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_12 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (7 / 8 : ℚ) (57 / 64 : ℚ) (5803 / 5000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_13 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (57 / 64 : ℚ) (29 / 32 : ℚ) (1471 / 1250 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_14 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (29 / 32 : ℚ) (59 / 64 : ℚ) (11933 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_15 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (59 / 64 : ℚ) (15 / 16 : ℚ) (1227 / 1000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_16 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (15 / 16 : ℚ) (121 / 128 : ℚ) (12441 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_17 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (121 / 128 : ℚ) (61 / 64 : ℚ) (12441 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_18 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (61 / 64 : ℚ) (123 / 128 : ℚ) (1577 / 1250 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_19 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (123 / 128 : ℚ) (31 / 32 : ℚ) (1577 / 1250 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_20 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (31 / 32 : ℚ) (249 / 256 : ℚ) (1599 / 1250 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_21 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (249 / 256 : ℚ) (125 / 128 : ℚ) (1599 / 1250 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_22 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (125 / 128 : ℚ) (251 / 256 : ℚ) (1599 / 1250 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_23 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (251 / 256 : ℚ) (63 / 64 : ℚ) (1599 / 1250 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_24 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (63 / 64 : ℚ) (505 / 512 : ℚ) (12971 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_25 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (505 / 512 : ℚ) (253 / 256 : ℚ) (12971 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_26 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (253 / 256 : ℚ) (507 / 512 : ℚ) (12971 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_27 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (507 / 512 : ℚ) (127 / 128 : ℚ) (12971 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_28 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (127 / 128 : ℚ) (509 / 512 : ℚ) (12971 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_29 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (509 / 512 : ℚ) (1019 / 1024 : ℚ) (12971 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_30 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (1019 / 1024 : ℚ) (255 / 256 : ℚ) (12971 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_31 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (255 / 256 : ℚ) (1021 / 1024 : ℚ) (12971 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_32 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (1021 / 1024 : ℚ) (511 / 512 : ℚ) (12971 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_33 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (511 / 512 : ℚ) (2045 / 2048 : ℚ) (13153 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_34 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (2045 / 2048 : ℚ) (1023 / 1024 : ℚ) (13153 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_35 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (1023 / 1024 : ℚ) (2047 / 2048 : ℚ) (13153 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

private theorem b3_cell_cert_36 :
    (101057 / 100000 : ℚ) ≤ cellLowerBoundQ (2047 / 2048 : ℚ) (1 : ℚ) (13153 / 10000 : ℚ) (63 / 10) (1967 / 1000) := by
  norm_num [cellLowerBoundQ, phiHiQ, phiLoQ, phiSLoQ, erfHiQ, erfLoQ, erfHiPosQ, erfLoPosQ,
    expNegHiQ, expNegLoQ, expPoly22Q, expPoly22PlusQ, dawsonPoly22Q, dawsonPoly22PlusQ,
    qSqrt2Lo, qSqrt2Hi, qSqrtPiLo, qSqrtPiHi]

theorem b3_all_cells_certified (c : Fin 37) :
    (101057 / 100000 : ℚ) ≤
      cellLowerBoundQ (b3KnotQ c.val) (b3KnotQ (c.val + 1)) (b3WidthQ c) (63 / 10) (1967 / 1000) := by
  fin_cases c
  · exact b3_cell_cert_0
  · exact b3_cell_cert_1
  · exact b3_cell_cert_2
  · exact b3_cell_cert_3
  · exact b3_cell_cert_4
  · exact b3_cell_cert_5
  · exact b3_cell_cert_6
  · exact b3_cell_cert_7
  · exact b3_cell_cert_8
  · exact b3_cell_cert_9
  · exact b3_cell_cert_10
  · exact b3_cell_cert_11
  · exact b3_cell_cert_12
  · exact b3_cell_cert_13
  · exact b3_cell_cert_14
  · exact b3_cell_cert_15
  · exact b3_cell_cert_16
  · exact b3_cell_cert_17
  · exact b3_cell_cert_18
  · exact b3_cell_cert_19
  · exact b3_cell_cert_20
  · exact b3_cell_cert_21
  · exact b3_cell_cert_22
  · exact b3_cell_cert_23
  · exact b3_cell_cert_24
  · exact b3_cell_cert_25
  · exact b3_cell_cert_26
  · exact b3_cell_cert_27
  · exact b3_cell_cert_28
  · exact b3_cell_cert_29
  · exact b3_cell_cert_30
  · exact b3_cell_cert_31
  · exact b3_cell_cert_32
  · exact b3_cell_cert_33
  · exact b3_cell_cert_34
  · exact b3_cell_cert_35
  · exact b3_cell_cert_36

private theorem b3_knots_valid (c : Fin 37) :
    0 ≤ b3KnotQ c.val ∧ b3KnotQ c.val ≤ b3KnotQ (c.val + 1) ∧
      b3KnotQ (c.val + 1) ≤ 1 ∧ 0 < b3WidthQ c := by
  fin_cases c <;> (dsimp [b3KnotQ, b3WidthQ]; norm_num)

/-! ### 5.3. Headline Lower Bounds for `n ≥ 2` and `n ≥ 3` (`Theorem 1.2(1)–(2)`, `§6.1`) -/

/-- **Theorem 1.2(1) (`heatMaximal` formulation):**
For every dimension `n ≥ 2`, any universal weak-type `(1,1)` constant `C` for `heatMaximal n`
on `Integrable` functions satisfies `((12200 : ℝ) / 12109) ^ 2 ≤ C`. -/
theorem heatMaximal_lower_bound_dim_ge_two (n : ℕ) (hn : 2 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < heatMaximal n f x}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((12200 : ℝ) / 12109) ^ 2 ≤ C := by
  let q : ℕ → ℝ := fun k => (b2KnotQ k : ℝ)
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ c : Fin 40, Icc (q c.val) (q (c.val + 1)) := by
    have hq0 : q 0 = 0 := by norm_num [q, b2KnotQ]
    have hq40 : q 40 = 1 := by norm_num [q, b2KnotQ]
    simpa [hq0, hq40] using icc_subset_iUnion_fin_chain (by norm_num : 0 < 40) q
  have hcell : ∀ c : Fin 40, ∀ x ∈ Icc (q c.val) (q (c.val + 1)),
      (100753 / 100000 : ℝ) ≤
        G_raw (61 / 10 : ℝ) (3909 / 2000 : ℝ) x (b2WidthQ c : ℝ) := by
    intro c x hx
    have hk := b2_knots_valid c
    have hcert : ((100753 / 100000 : ℚ) : ℝ) ≤
        (cellLowerBoundQ (b2KnotQ c.val) (b2KnotQ (c.val + 1)) (b2WidthQ c)
          (61 / 10) (3909 / 2000) : ℝ) := by
      exact_mod_cast b2_all_cells_certified c
    have hsound := cellLowerBoundQ_le_G_raw hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
      (by norm_num : (2 : ℚ) < 61 / 10) (by norm_num : (0 : ℚ) ≤ 3909 / 2000) hx
    have hcast : ((100753 / 100000 : ℚ) : ℝ) = (100753 / 100000 : ℝ) := by norm_num
    have hP_cast : ((61 / 10 : ℚ) : ℝ) = (61 / 10 : ℝ) := by norm_num
    have hm_cast : ((3909 / 2000 : ℚ) : ℝ) = (3909 / 2000 : ℝ) := by norm_num
    rw [hcast] at hcert
    rw [hP_cast, hm_cast] at hsound
    exact hcert.trans hsound
  have hmain := lacunary_cell_cover_implies_heat_lower_bound
    (B := 2) le_rfl
    (P := (61 / 10 : ℝ)) (m := (3909 / 2000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (M := 40) (by norm_num)
    (fun c => q c.val) (fun c => q (c.val + 1)) (fun c => (b2WidthQ c : ℝ))
    (fun c => by exact_mod_cast (b2_knots_valid c).2.2.2)
    hcover
    (γmin := (100753 / 100000 : ℝ)) (by norm_num)
    hcell hn hC
  have hr1_eq : ((61 / 10 : ℝ) / ((61 / 10 : ℝ) - 2 + (3909 / 2000 : ℝ))) ^ 2 =
      ((12200 : ℝ) / 12109) ^ 2 := by norm_num
  rwa [hr1_eq] at hmain

/-- **Theorem 1.2(1) (Plain Mathlib4 Statement, `§6.1`):**
For every dimension `n ≥ 2`, any universal weak-type `(1,1)` constant `C` for the
Euclidean heat maximal operator (and hence also for the centered Euclidean-ball maximal
operator) satisfies `((12200 : ℝ) / 12109) ^ 2 ≤ C`. -/
def HeatAndBallLowerBoundDim2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (C : ℝ),
    (∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) →
    ((12200 : ℝ) / 12109) ^ 2 ≤ C

/-- **Theorem 1.2(1) (`heat_lower_bound_dim_ge_two`, Plain Mathlib4 Statement):**
For every dimension `n ≥ 2`, every universal weak-type `(1,1)` constant `C` for the Euclidean
heat maximal operator satisfies `((12200 : ℝ) / 12109) ^ 2 ≤ C`. -/
theorem heat_lower_bound_dim_ge_two (n : ℕ) (hn : 2 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((12200 : ℝ) / 12109) ^ 2 ≤ C := by
  refine heatMaximal_lower_bound_dim_ge_two n hn C fun f hf a ha => ?_
  unfold heatMaximal heatSemigroup heatKernel
  exact hC f hf a ha

theorem heatAndBallLowerBoundDim2_holds : HeatAndBallLowerBoundDim2 :=
  heat_lower_bound_dim_ge_two

/-- **Theorem 1.2(1) (`hlMaximal_lower_bound_dim_ge_two`, Centered Euclidean-Ball Maximal Operator):**
For every dimension `n ≥ 2`, every universal weak-type `(1,1)` constant `C` for the centered
Euclidean-ball Hardy–Littlewood maximal operator (`hlMaximal n`) satisfies
`((12200 : ℝ) / 12109) ^ 2 ≤ C`. -/
theorem hlMaximal_lower_bound_dim_ge_two (n : ℕ) (hn : 2 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : 0 < r,
              (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((12200 : ℝ) / 12109) ^ 2 ≤ C := by
  refine heatMaximal_lower_bound_dim_ge_two n hn C fun f hf a ha => ?_
  have hweak_hl : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable g →
      weakL1 volume (hlMaximal n g) ≤ ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ := by
    intro g hg
    rw [weakL1_le_iff_hasWeakOneOneBound]
    intro b hb
    unfold hlMaximal
    exact hC g hg b hb
  have hweak_heat := hlMaximal_weak_implies_heatMaximal n C hweak_hl f hf
  exact (weakL1_le_iff_hasWeakOneOneBound volume (heatMaximal n f) (∫⁻ x, ‖f x‖ₑ) C).mp
    hweak_heat a ha

/-- Numerical corollary for `Theorem 1.2(1)`: `(1.0150866 : ℝ) < ((12200 : ℝ) / 12109) ^ 2`. -/
theorem heat_lower_bound_dim_ge_two_decimal :
    (1.0150866 : ℝ) < ((12200 : ℝ) / 12109) ^ 2 := by
  norm_num

/-- **Theorem 1.2(2) (`heatMaximal` formulation):**
For every dimension `n ≥ 3`, any universal weak-type `(1,1)` constant `C` for `heatMaximal n`
on `Integrable` functions satisfies `((2100 : ℝ) / 2089) ^ 3 ≤ C`. -/
theorem heatMaximal_lower_bound_dim_ge_three (n : ℕ) (hn : 3 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < heatMaximal n f x}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((2100 : ℝ) / 2089) ^ 3 ≤ C := by
  let q : ℕ → ℝ := fun k => (b3KnotQ k : ℝ)
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ c : Fin 37, Icc (q c.val) (q (c.val + 1)) := by
    have hq0 : q 0 = 0 := by norm_num [q, b3KnotQ]
    have hq37 : q 37 = 1 := by norm_num [q, b3KnotQ]
    simpa [hq0, hq37] using icc_subset_iUnion_fin_chain (by norm_num : 0 < 37) q
  have hcell : ∀ c : Fin 37, ∀ x ∈ Icc (q c.val) (q (c.val + 1)),
      (101057 / 100000 : ℝ) ≤
        G_raw (63 / 10 : ℝ) (1967 / 1000 : ℝ) x (b3WidthQ c : ℝ) := by
    intro c x hx
    have hk := b3_knots_valid c
    have hcert : ((101057 / 100000 : ℚ) : ℝ) ≤
        (cellLowerBoundQ (b3KnotQ c.val) (b3KnotQ (c.val + 1)) (b3WidthQ c)
          (63 / 10) (1967 / 1000) : ℝ) := by
      exact_mod_cast b3_all_cells_certified c
    have hsound := cellLowerBoundQ_le_G_raw hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
      (by norm_num : (2 : ℚ) < 63 / 10) (by norm_num : (0 : ℚ) ≤ 1967 / 1000) hx
    have hcast : ((101057 / 100000 : ℚ) : ℝ) = (101057 / 100000 : ℝ) := by norm_num
    have hP_cast : ((63 / 10 : ℚ) : ℝ) = (63 / 10 : ℝ) := by norm_num
    have hm_cast : ((1967 / 1000 : ℚ) : ℝ) = (1967 / 1000 : ℝ) := by norm_num
    rw [hcast] at hcert
    rw [hP_cast, hm_cast] at hsound
    exact hcert.trans hsound
  have hmain := lacunary_cell_cover_implies_heat_lower_bound
    (B := 3) (by norm_num)
    (P := (63 / 10 : ℝ)) (m := (1967 / 1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (M := 37) (by norm_num)
    (fun c => q c.val) (fun c => q (c.val + 1)) (fun c => (b3WidthQ c : ℝ))
    (fun c => by exact_mod_cast (b3_knots_valid c).2.2.2)
    hcover
    (γmin := (101057 / 100000 : ℝ)) (by norm_num)
    hcell hn hC
  have hr1_eq : ((63 / 10 : ℝ) / ((63 / 10 : ℝ) - 2 + (1967 / 1000 : ℝ))) ^ 3 =
      ((2100 : ℝ) / 2089) ^ 3 := by norm_num
  rwa [hr1_eq] at hmain

/-- **Theorem 1.2(2) (Plain Mathlib4 Statement, `§6.1`):**
For every dimension `n ≥ 3`, any universal weak-type `(1,1)` constant `C` for the
Euclidean heat (or centered ball) maximal operator satisfies `((2100 : ℝ) / 2089) ^ 3 ≤ C`. -/
def HeatAndBallLowerBoundDim3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
  ∀ (C : ℝ),
    (∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) →
    ((2100 : ℝ) / 2089) ^ 3 ≤ C

/-- **Theorem 1.2(2) (`heat_lower_bound_dim_ge_three`, Plain Mathlib4 Statement):**
For every dimension `n ≥ 3`, every universal weak-type `(1,1)` constant `C` for the Euclidean
heat maximal operator satisfies `((2100 : ℝ) / 2089) ^ 3 ≤ C`. -/
theorem heat_lower_bound_dim_ge_three (n : ℕ) (hn : 3 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((2100 : ℝ) / 2089) ^ 3 ≤ C := by
  refine heatMaximal_lower_bound_dim_ge_three n hn C fun f hf a ha => ?_
  unfold heatMaximal heatSemigroup heatKernel
  exact hC f hf a ha

theorem heatAndBallLowerBoundDim3_holds : HeatAndBallLowerBoundDim3 :=
  heat_lower_bound_dim_ge_three

/-- **Theorem 1.2(2) (`hlMaximal_lower_bound_dim_ge_three`, Centered Euclidean-Ball Maximal Operator):**
For every dimension `n ≥ 3`, every universal weak-type `(1,1)` constant `C` for the centered
Euclidean-ball Hardy–Littlewood maximal operator (`hlMaximal n`) satisfies
`((2100 : ℝ) / 2089) ^ 3 ≤ C`. -/
theorem hlMaximal_lower_bound_dim_ge_three (n : ℕ) (hn : 3 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : 0 < r,
              (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((2100 : ℝ) / 2089) ^ 3 ≤ C := by
  refine heatMaximal_lower_bound_dim_ge_three n hn C fun f hf a ha => ?_
  have hweak_hl : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable g →
      weakL1 volume (hlMaximal n g) ≤ ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ := by
    intro g hg
    rw [weakL1_le_iff_hasWeakOneOneBound]
    intro b hb
    unfold hlMaximal
    exact hC g hg b hb
  have hweak_heat := hlMaximal_weak_implies_heatMaximal n C hweak_hl f hf
  exact (weakL1_le_iff_hasWeakOneOneBound volume (heatMaximal n f) (∫⁻ x, ‖f x‖ₑ) C).mp
    hweak_heat a ha

/-- Numerical corollary for `Theorem 1.2(2)`: `(1.01588 : ℝ) < ((2100 : ℝ) / 2089) ^ 3`. -/
theorem heat_lower_bound_dim_ge_three_decimal :
    (1.01588 : ℝ) < ((2100 : ℝ) / 2089) ^ 3 := by
  norm_num

end HeatMaximalBounds
