import SharpLp
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Step (v): the exponent 2 in `L(log⁺L)²` cannot be lowered

For `0 ≤ β < 2` and every constant `C` there is a bounded test density `f` with
`‖S f‖_{L¹(σ)} > C·(1 + ∫ |f| (log⁺|f|)^β dσ)`.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped ENNReal ComplexConjugate
namespace BidiscSharp
open ProductCauchy HardyDensity PolydiscMoments SzegoSection HardyFaces

/-- `∫ f_w (log⁺ f_w)^β dσ ≤ (3 log(1/δ))^β`. -/
theorem modular_bound {r:ℝ} (hr:0≤r) (hr1:r<1) {β:ℝ} (hβ:0≤β) :
    ∫⁻ z,ENNReal.ofReal (‖testDensity r z‖*(Real.posLog ‖testDensity r z‖)^β) ∂surface 2 ≤
      ENNReal.ofReal ((3*Real.log (1/(1-r)))^β) := by
  have δp : 0<1-r := by linarith
  have δ1 : 1-r≤1 := by linarith
  have one_le : 1 ≤ 1/(1-r) := by
    rw [le_div_iff₀ δp]
    linarith
  have L0 : 0 ≤ Real.log (1/(1-r)) := Real.log_nonneg one_le
  have pi3 := Real.pi_gt_three
  calc ∫⁻ z,ENNReal.ofReal (‖testDensity r z‖*(Real.posLog ‖testDensity r z‖)^β) ∂surface 2
      ≤ ∫⁻ z,ENNReal.ofReal ((3*Real.log (1/(1-r)))^β)*‖testDensity r z‖ₑ ∂surface 2 := by
        apply lintegral_mono_ae
        filter_upwards [test_bound hr hr1] with z hz
        rw [←ofReal_norm,←ENNReal.ofReal_mul (by positivity),mul_comm]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply Real.rpow_le_rpow Real.posLog_nonneg _ hβ
        have b1 : 4/(Real.pi^2*(1-r)^3) ≤ (1/(1-r))^3 := by
          rw [one_div,inv_pow,←one_div,div_le_div_iff₀ (by positivity) (by positivity)]
          have p4 : (4:ℝ) ≤ Real.pi^2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right p4 (pow_pos δp 3).le]
        have b2 : (1:ℝ) ≤ |(1/(1-r))^3| := by
          rw [abs_of_nonneg (by positivity)]
          exact one_le_pow₀ one_le
        calc Real.posLog ‖testDensity r z‖ ≤ Real.posLog ((1/(1-r))^3) :=
              Real.posLog_le_posLog (by linarith [norm_nonneg (testDensity r z)]) (hz.trans b1)
          _ = 3*Real.log (1/(1-r)) := by
              rw [Real.posLog_eq_log b2,Real.log_pow]
              norm_num
    _ = ENNReal.ofReal ((3*Real.log (1/(1-r)))^β)*∫⁻ z,‖testDensity r z‖ₑ ∂surface 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((3*Real.log (1/(1-r)))^β) := by rw [test_unit hr hr1,mul_one]

/-- `L²/4608` outgrows `C(1+(3L)^β)` when `β < 2`. -/
theorem real_growth {β C:ℝ} (hβ:0≤β) (hβ2:β<2) (hC:0≤C) :
    ∃ L:ℝ,14≤L ∧ C*(1+(3*L)^β) < L^2/4608 := by
  have e0 : 0<2-β := by linarith
  let A := 46080*C+1
  have A0 : 0<A := by positivity
  let L := max 14 (A^(1/(2-β)))
  have L14 : 14≤L := le_max_left _ _
  have Lp : 0<L := by linarith
  have L1 : 1≤L := by linarith
  have big : A ≤ L^(2-β) := by
    have h1 : A^(1/(2-β)) ≤ L := le_max_right _ _
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg A0.le _) h1 e0.le
    rwa [←Real.rpow_mul A0.le,one_div_mul_cancel e0.ne',Real.rpow_one] at h2
  have three : (3:ℝ)^β ≤ 9 := by
    calc (3:ℝ)^β ≤ (3:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ2.le
      _ = 9 := by
        rw [Real.rpow_two]
        norm_num
  have Lb1 : 1 ≤ L^β := Real.one_le_rpow L1 hβ
  have split : L^2 = L^β*L^(2-β) := by
    rw [←Real.rpow_add Lp,show β+(2-β) = (2:ℝ) by ring,Real.rpow_two]
  refine ⟨L,L14,?_⟩
  rw [Real.mul_rpow (by norm_num) Lp.le,split]
  have Lb0 : 0<L^β := by linarith
  have h3 : 3^β*L^β ≤ 9*L^β := mul_le_mul_of_nonneg_right three Lb0.le
  have h4 : 46080*C*L^β < L^β*L^(2-β) := by
    have : 46080*C < L^(2-β) := by
      have : 46080*C < A := by
        change 46080*C < 46080*C+1
        linarith
      linarith
    nlinarith
  have h5 : C*(1+3^β*L^β) ≤ C*(10*L^β) := mul_le_mul_of_nonneg_left (by linarith) hC
  linarith

/-- **The `L(log⁺L)^β` non-improvability.**  For `0 ≤ β < 2` and every `C ≥ 0` there is a test
density `f = f_w` with `‖S f‖_{L¹(σ)} > C·(1 + ∫ |f|(log⁺|f|)^β dσ)`. -/
theorem orlicz_exponent_sharp {β:ℝ} (hβ:0≤β) (hβ2:β<2) {C:ℝ} (hC:0≤C) :
    ∃ (r:ℝ) (hr:0≤r) (hr1:r<1),
      ENNReal.ofReal C*(1+∫⁻ z,ENNReal.ofReal
          (‖testDensity r z‖*(Real.posLog ‖testDensity r z‖)^β) ∂surface 2) <
        ∫⁻ z,‖((hardy 2).starProjection (datum r hr hr1)) z‖ₑ ∂surface 2 := by
  obtain ⟨L,L14,hL⟩ := real_growth hβ hβ2 hC
  have small := exp_neg_small L14
  have ep := Real.exp_pos (-L)
  let r := 1-Real.exp (-L)
  have hr : 0≤r := by
    change 0 ≤ 1-Real.exp (-L)
    linarith
  have hr1 : r<1 := by
    change 1-Real.exp (-L) < 1
    linarith
  have dr : 1-r = Real.exp (-L) := by
    change 1-(1-Real.exp (-L)) = _
    ring
  have logr : Real.log (1/(1-r)) = L := by
    rw [dr,one_div,←Real.exp_neg,neg_neg,Real.log_exp]
  refine ⟨r,hr,hr1,?_⟩
  have m := modular_bound hr hr1 hβ (r:=r)
  rw [logr] at m
  have k := kernel_L1_lower hr hr1 (by rw [dr];exact small)
  rw [logr] at k
  rw [projection_eq_kernel hr hr1]
  have L0 : 0≤L := by linarith
  calc ENNReal.ofReal C*(1+∫⁻ z,ENNReal.ofReal
          (‖testDensity r z‖*(Real.posLog ‖testDensity r z‖)^β) ∂surface 2)
      ≤ ENNReal.ofReal C*(1+ENNReal.ofReal ((3*L)^β)) := by gcongr
    _ = ENNReal.ofReal (C*(1+(3*L)^β)) := by
        rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
    _ < ENNReal.ofReal (L^2/4608) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hL
    _ ≤ _ := k

end BidiscSharp
