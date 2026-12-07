/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace SphericalCapBounds

/-! ## 1. Unit Sphere Area & Gamma Ratio Lower Bound -/

/-- Surface area `ω_{n-1} = 2 π^(n/2) / Γ(n/2)` of the unit sphere `S^{n-1} ⊂ ℝ^n`. -/
def unitSphereArea (n : ℕ) : ℝ :=
  2 * (Real.pi ^ ((n : ℝ) / 2)) / Real.Gamma ((n : ℝ) / 2)

/-- Elementary inductive proof (via `Γ(x + 1) = x Γ(x)`) that `(Γ(n/2) / Γ((n-1)/2))² ≥ n / (4 π)`
for every `n ≥ 2` — completely avoiding Stirling approximations! -/
theorem gamma_half_ratio_sq_ge (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) / (4 * Real.pi) ≤
      (Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) - 1) / 2)) ^ 2 := by
  induction' n using Nat.strong_induction_on with n ih
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hnum : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have hden : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
    rw [hnum, hden, Real.Gamma_one, Real.Gamma_one_half_eq]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsq : (1 / Real.sqrt Real.pi) ^ 2 = 1 / Real.pi := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpi_pos)]
    rw [hsq]
    have hEq : ((2 : ℕ) : ℝ) / (4 * Real.pi) = 1 / (2 * Real.pi) := by
      push_cast; field_simp [ne_of_gt hpi_pos]; ring
    rw [hEq]
    exact one_div_le_one_div_of_le hpi_pos (by linarith)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
    · have hnum : ((3 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
      have hden : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
      rw [hnum, hden, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_one, div_one]
      have hpi_ge2 : 2 ≤ Real.pi := Real.two_le_pi
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hsq : ((1 / 2 : ℝ) * Real.sqrt Real.pi) ^ 2 = Real.pi / 4 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hpi_pos)]
        ring
      rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    · let m := n - 2
      have hm_ge2 : 2 ≤ m := by omega
      have hn_eq : n = m + 2 := by omega
      have hPrev := ih m (by omega) hm_ge2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hm_ge2)
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        linarith
      have hG1 : Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) =
          ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2) := by
        have harg : ((m + 2 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 := by push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity)]
      have hG2 : Real.Gamma ((((m + 2 : ℕ) : ℝ) - 1) / 2) =
          (((m : ℝ) - 1) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) := by
        have harg : (((m + 2 : ℕ) : ℝ) - 1) / 2 = ((m : ℝ) - 1) / 2 + 1 := by push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity)]
      rw [hn_eq, hG1, hG2]
      have hG_ne2 : Real.Gamma (((m : ℝ) - 1) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
      have hStepRatio : (((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2) /
          ((((m : ℝ) - 1) / 2) * Real.Gamma (((m : ℝ) - 1) / 2))) ^ 2 =
          ((m : ℝ) / ((m : ℝ) - 1)) ^ 2 *
          (Real.Gamma ((m : ℝ) / 2) / Real.Gamma (((m : ℝ) - 1) / 2)) ^ 2 := by
        field_simp [ne_of_gt hm1_pos, hG_ne2]
      rw [hStepRatio]
      have hCubic : ((m + 2 : ℕ) : ℝ) ≤ ((m : ℝ) / ((m : ℝ) - 1)) ^ 2 * (m : ℝ) := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hm1_pos)]
        push_cast
        have hId : (m : ℝ) ^ 3 - ((m : ℝ) + 2) * ((m : ℝ) - 1) ^ 2 = 3 * (m : ℝ) - 2 := by ring
        linarith
      calc
        ((m + 2 : ℕ) : ℝ) / (4 * Real.pi)
          ≤ (((m : ℝ) / ((m : ℝ) - 1)) ^ 2 * (m : ℝ)) / (4 * Real.pi) :=
            div_le_div_of_nonneg_right hCubic (by positivity)
        _ = ((m : ℝ) / ((m : ℝ) - 1)) ^ 2 * ((m : ℝ) / (4 * Real.pi)) := by ring
        _ ≤ ((m : ℝ) / ((m : ℝ) - 1)) ^ 2 *
              (Real.Gamma ((m : ℝ) / 2) / Real.Gamma (((m : ℝ) - 1) / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hPrev (sq_nonneg _)

/-- Corollary: `unitSphereArea (n - 1) ≥ (1 / (2 π)) * √n * unitSphereArea n` for all `n ≥ 2`. -/
theorem unitSphereArea_ratio_lower (n : ℕ) (hn : 2 ≤ n) :
    (1 / (2 * Real.pi)) * Real.sqrt (n : ℝ) * unitSphereArea n ≤ unitSphereArea (n - 1) := by
  unfold unitSphereArea
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
  rw [hn_cast]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hGn : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGn1 : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.Gamma_pos_of_pos (by linarith)
  have hRatSq := gamma_half_ratio_sq_ge n hn
  have hRat : Real.sqrt ((n : ℝ) / (4 * Real.pi)) ≤
      Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) - 1) / 2) := by
    have := Real.sqrt_le_sqrt hRatSq
    rwa [Real.sqrt_sq (by positivity)] at this
  have hSqrtSplit : Real.sqrt ((n : ℝ) / (4 * Real.pi)) =
      Real.sqrt (n : ℝ) / (2 * Real.sqrt Real.pi) := by
    rw [Real.sqrt_div (le_of_lt hn_pos), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hSqrtSplit] at hRat
  have hPiSplit : Real.pi ^ ((n : ℝ) / 2) = Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpi_pos]
    congr 1
    ring
  rw [hPiSplit]
  have hPiPow_pos : 0 < Real.pi ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hpi_pos _
  have hPiSqrt : Real.sqrt Real.pi / Real.pi = 1 / Real.sqrt Real.pi := by
    have hsq := Real.mul_self_sqrt (le_of_lt hpi_pos)
    field_simp [ne_of_gt hpi_pos, ne_of_gt (Real.sqrt_pos.mpr hpi_pos)]
    linarith
  calc
    1 / (2 * Real.pi) * Real.sqrt (n : ℝ) *
        (2 * (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi) / Real.Gamma ((n : ℝ) / 2))
      = (2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
          ((Real.sqrt Real.pi / Real.pi) * (Real.sqrt (n : ℝ) / 2)) := by ring
    _ = (2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
          (Real.sqrt (n : ℝ) / (2 * Real.sqrt Real.pi)) := by rw [hPiSqrt]; ring
    _ ≤ (2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
          (Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) - 1) / 2)) :=
        mul_le_mul_of_nonneg_left hRat (by positivity)
    _ = 2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) - 1) / 2) := by
        field_simp [ne_of_gt hGn, ne_of_gt hGn1]

/-- Spherical cap volume `|S(x, t)| = ω_{n-2} ∫₀^{2 arcsin(t/2)} (sin u)^{n-2} du`
for chordal radius `0 < t ≤ √2`. -/
def sphericalCapMeasure (n : ℕ) (t : ℝ) : ℝ :=
  unitSphereArea (n - 1) * ∫ u in (0 : ℝ)..(2 * Real.arcsin (t / 2)), (Real.sin u) ^ (n - 2)

/-- **Two-Regime Spherical-Cap Volume Lower Bound (Li 2013, Lemma 1.2, Eq. 1-3):**
Uniform lower bound with factor `[n (1 - t √(1 - t²/4)) + t √(1 - t²/4)]^{-1/2}` valid across `0 < t ≤ √2`. -/
theorem explicit_li_cap_bound :
    ∀ (n : ℕ), 2 ≤ n → ∀ (t : ℝ), 0 < t → t ≤ Real.sqrt 2 →
      (1 / (4 * Real.pi * Real.exp 1)) * unitSphereArea n *
        (((n : ℝ) * (1 - t * Real.sqrt (1 - t ^ 2 / 4)) +
          t * Real.sqrt (1 - t ^ 2 / 4)) ^ (- (1 : ℝ) / 2)) *
        ((t ^ 2 * (1 - t ^ 2 / 4)) ^ (((n : ℝ) - 1) / 2)) ≤
        sphericalCapMeasure n t := by
  intro n hn t ht_pos ht_le
  unfold sphericalCapMeasure
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  -- Angle r = 2 * arcsin(t / 2) ∈ (0, π / 2] and s = sin r = t * √(1 - t² / 4) ∈ (0, 1]
  let r : ℝ := 2 * Real.arcsin (t / 2)
  let s : ℝ := t * Real.sqrt (1 - t ^ 2 / 4)
  have ht_sq_le2 : t ^ 2 ≤ 2 := by
    have := mul_self_le_mul_self (le_of_lt ht_pos) ht_le
    rw [← sq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
    exact this
  have h1_sub_pos : 0 < 1 - t ^ 2 / 4 := by linarith
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hr_pos : 0 < r := by
    dsimp [r]
    have : 0 < Real.arcsin (t / 2) := Real.arcsin_pos.mpr (by linarith)
    linarith
  have hr_le_pi2 : r ≤ Real.pi / 2 := by
    dsimp [r]
    have ht2_le : t / 2 ≤ Real.sqrt 2 / 2 := by linarith
    have hArcLe : Real.arcsin (t / 2) ≤ Real.pi / 4 := by
      rw [← Real.sin_pi_div_four] at ht2_le
      exact (Real.arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩).mpr ht2_le
    linarith
  have hsin_r : Real.sin r = s := by
    dsimp [r, s]
    rw [Real.sin_two_mul, Real.sin_arcsin (by linarith) (by nlinarith [Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)]),
        Real.cos_arcsin]
    have harg : 1 - (t / 2) ^ 2 = 1 - t ^ 2 / 4 := by ring
    rw [harg]
    ring
  have hs_le1 : s ≤ 1 := hsin_r ▸ Real.sin_le_one r
  have hcos_r_nn : 0 ≤ Real.cos r :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hr_le_pi2⟩
  have hcos_r_le : Real.cos r ≤ Real.sqrt 2 * Real.sqrt (1 - s) := by
    have hsq : Real.cos r ^ 2 ≤ 2 * (1 - s) := by
      have hid : Real.sin r ^ 2 + Real.cos r ^ 2 = 1 := Real.sin_sq_add_cos_sq r
      rw [hsin_r] at hid
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hcos_r_nn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hsqrt
    exact hsqrt
  -- Subinterval [u₀, r] where s₀ = (1 - 1 / n) * s and u₀ = arcsin s₀
  let s₀ : ℝ := (1 - 1 / (n : ℝ)) * s
  let u₀ : ℝ := Real.arcsin s₀
  have h1_sub_n_pos : 0 < 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  have hs₀_pos : 0 < s₀ := mul_pos h1_sub_n_pos hs_pos
  have hs₀_lt_s : s₀ < s := by
    dsimp [s₀]
    have : 0 < (1 / (n : ℝ)) * s := by positivity
    linarith
  have hu₀_pos : 0 < u₀ := Real.arcsin_pos.mpr hs₀_pos
  have harcsin_s : Real.arcsin s = r := by
    rw [← hsin_r]
    exact Real.arcsin_sin (by linarith) hr_le_pi2
  have hu₀_lt_r : u₀ < r := by
    dsimp [u₀]
    rw [← harcsin_s]
    exact Real.arcsin_lt_arcsin (by linarith) hs₀_lt_s hs_le1
  -- Lower bound on δ := r - u₀ > 0
  let δ : ℝ := r - u₀
  have hδ_pos : 0 < δ := sub_pos.mpr hu₀_lt_r
  let Q : ℝ := (n : ℝ) * (1 - s) + s
  have hQ_pos : 0 < Q := by
    dsimp [Q]
    have : 0 ≤ (n : ℝ) * (1 - s) := mul_nonneg (le_of_lt hn_pos) (by linarith)
    linarith
  have hTrigStep : s / (n : ℝ) ≤ δ ^ 2 / 2 + Real.sqrt 2 * Real.sqrt (1 - s) * δ := by
    have hsin_u₀ : Real.sin (r - δ) = s₀ := by
      have : r - δ = u₀ := by dsimp [δ]; ring
      rw [this]
      exact Real.sin_arcsin (by linarith) (le_of_lt (lt_of_lt_of_le hs₀_lt_s hs_le1))
    have hdiff : s / (n : ℝ) = Real.sin r - Real.sin (r - δ) := by
      rw [hsin_r, hsin_u₀]
      dsimp [s₀]
      ring
    rw [hdiff, Real.sin_sub]
    have h1_cos : 1 - Real.cos δ ≤ δ ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]
    have hsin_δ : Real.sin δ ≤ δ := Real.sin_le (le_of_lt hδ_pos)
    have hsin_δ_nn : 0 ≤ Real.sin δ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hδ_pos) (by dsimp [δ]; linarith)
    have hterm1 : Real.sin r * (1 - Real.cos δ) ≤ δ ^ 2 / 2 := by
      rw [hsin_r]
      calc
        s * (1 - Real.cos δ) ≤ s * (δ ^ 2 / 2) := mul_le_mul_of_nonneg_left h1_cos (le_of_lt hs_pos)
        _ ≤ 1 * (δ ^ 2 / 2) := mul_le_mul_of_nonneg_right hs_le1 (by positivity)
        _ = δ ^ 2 / 2 := one_mul _
    have hterm2 : Real.cos r * Real.sin δ ≤ Real.sqrt 2 * Real.sqrt (1 - s) * δ :=
      mul_le_mul hcos_r_le hsin_δ hsin_δ_nn (by positivity)
    linarith
  have hδ_ge : (1 / 2 : ℝ) * s / Real.sqrt ((n : ℝ) * Q) ≤ δ := by
    by_contra hlt
    rw [not_le] at hlt
    have hnQ_pos : 0 < (n : ℝ) * Q := mul_pos hn_pos hQ_pos
    have hsq_nQ_pos : 0 < Real.sqrt ((n : ℝ) * Q) := Real.sqrt_pos.mpr hnQ_pos
    -- Bound δ² / 2 < (1 / 8) * (s / n)
    have hδ2_lt : δ ^ 2 / 2 < (1 / 8 : ℝ) * (s / (n : ℝ)) := by
      have hsq_lt : δ ^ 2 < ((1 / 2 : ℝ) * s / Real.sqrt ((n : ℝ) * Q)) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hδ_pos, abs_of_pos (by positivity)]; exact hlt)
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hnQ_pos)] at hsq_lt
      have hs_le_Q : s ≤ Q := by
        change s ≤ (n : ℝ) * (1 - s) + s
        have : 0 ≤ (n : ℝ) * (1 - s) := mul_nonneg (le_of_lt hn_pos) (by linarith)
        linarith
      have hnQ_ge_ns : (n : ℝ) * s ≤ (n : ℝ) * Q :=
        mul_le_mul_of_nonneg_left hs_le_Q (le_of_lt hn_pos)
      have hfrac_le : ((1 / 2 : ℝ) ^ 2 * s ^ 2) / ((n : ℝ) * Q) ≤
          ((1 / 2 : ℝ) ^ 2 * s ^ 2) / ((n : ℝ) * s) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hn_pos hs_pos) hnQ_ge_ns
      have hsimp : ((1 / 2 : ℝ) ^ 2 * s ^ 2) / ((n : ℝ) * s) = (1 / 4 : ℝ) * (s / (n : ℝ)) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hs_pos]
        ring
      rw [hsimp] at hfrac_le
      have hlt_trans := lt_of_lt_of_le hsq_lt hfrac_le
      linarith
    -- Bound √2 * √(1 - s) * δ ≤ (3 / 4) * (s / n)
    have hTerm2_le : Real.sqrt 2 * Real.sqrt (1 - s) * δ ≤ (3 / 4 : ℝ) * (s / (n : ℝ)) := by
      have hsq2_lt : Real.sqrt 2 ≤ 3 / 2 := by
        have hlt94 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
        have := Real.sqrt_le_sqrt hlt94
        rwa [Real.sqrt_sq (by norm_num)] at this
      have hn2_1s_le : ((n : ℝ) * Real.sqrt (1 - s)) ^ 2 ≤ (n : ℝ) * Q := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        dsimp [Q]
        nlinarith
      have hn_sqrt_le : (n : ℝ) * Real.sqrt (1 - s) ≤ Real.sqrt ((n : ℝ) * Q) := by
        have := Real.sqrt_le_sqrt hn2_1s_le
        rwa [Real.sqrt_sq (mul_nonneg (le_of_lt hn_pos) (Real.sqrt_nonneg _))] at this
      have hratio_1s : Real.sqrt (1 - s) / Real.sqrt ((n : ℝ) * Q) ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ hsq_nQ_pos hn_pos]
        linarith
      calc
        Real.sqrt 2 * Real.sqrt (1 - s) * δ
          ≤ Real.sqrt 2 * Real.sqrt (1 - s) * ((1 / 2 : ℝ) * s / Real.sqrt ((n : ℝ) * Q)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)
        _ = (Real.sqrt 2 / 2) * s * (Real.sqrt (1 - s) / Real.sqrt ((n : ℝ) * Q)) := by ring
        _ ≤ ((3 / 2) / 2) * s * (1 / (n : ℝ)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hs_pos)
            · exact hratio_1s
            · positivity
            · positivity
        _ = (3 / 4 : ℝ) * (s / (n : ℝ)) := by ring
    linarith [div_pos hs_pos hn_pos]
  -- Lower bound (1 - 1 / n)^(n - 2) ≥ (exp 1)⁻¹
  have hPow_e : (Real.exp 1)⁻¹ ≤ (1 - 1 / (n : ℝ)) ^ (n - 2) := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hInvEq : 1 - 1 / (n : ℝ) = (1 + 1 / ((n : ℝ) - 1))⁻¹ := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
      ring
    rw [hInvEq, inv_pow]
    apply inv_anti₀ (by positivity)
    have h1_le : 1 + 1 / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
    have hpow_le : (1 + 1 / ((n : ℝ) - 1)) ^ (n - 2) ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ (n - 2) :=
      pow_le_pow_left₀ (by positivity) h1_le (n - 2)
    rw [← Real.exp_nat_mul] at hpow_le
    have hexp_arg : ((n - 2 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1)) ≤ 1 := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
      rw [hcast, mul_one_div, div_le_one hn1_pos]
      linarith
    exact le_trans hpow_le (Real.exp_le_exp.mpr hexp_arg)
  -- Lower bound the interval integral ∫ u in 0..r, (sin u)^(n - 2)
  have hContSinPow : Continuous (fun u : ℝ => (Real.sin u) ^ (n - 2)) := by continuity
  have hSplitInt : (∫ u in (0 : ℝ)..r, (Real.sin u) ^ (n - 2)) =
      (∫ u in (0 : ℝ)..u₀, (Real.sin u) ^ (n - 2)) +
      (∫ u in u₀..r, (Real.sin u) ^ (n - 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hContSinPow.intervalIntegrable 0 u₀) (hContSinPow.intervalIntegrable u₀ r)).symm
  have hFirst_nn : 0 ≤ ∫ u in (0 : ℝ)..u₀, (Real.sin u) ^ (n - 2) := by
    apply intervalIntegral.integral_nonneg (le_of_lt hu₀_pos)
    intro u hu
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2])) _
  have hSecond_ge : δ * ((Real.exp 1)⁻¹ * s ^ (n - 2)) ≤
      ∫ u in u₀..r, (Real.sin u) ^ (n - 2) := by
    have hConstInt : ∫ _ in u₀..r, ((Real.exp 1)⁻¹ * s ^ (n - 2)) =
        δ * ((Real.exp 1)⁻¹ * s ^ (n - 2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hConstInt]
    apply intervalIntegral.integral_mono_on (le_of_lt hu₀_lt_r)
      intervalIntegrable_const (hContSinPow.intervalIntegrable u₀ r)
    intro u hu
    have hsin_ge : s₀ ≤ Real.sin u := by
      have hsin_u₀_eq : s₀ = Real.sin u₀ :=
        (Real.sin_arcsin (by linarith) (le_of_lt (lt_of_lt_of_le hs₀_lt_s hs_le1))).symm
      rw [hsin_u₀_eq]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (le_trans hu.2 hr_le_pi2) hu.1
    calc
      (Real.exp 1)⁻¹ * s ^ (n - 2)
        ≤ (1 - 1 / (n : ℝ)) ^ (n - 2) * s ^ (n - 2) :=
          mul_le_mul_of_nonneg_right hPow_e (by positivity)
      _ = ((1 - 1 / (n : ℝ)) * s) ^ (n - 2) := (mul_pow _ _ _).symm
      _ = s₀ ^ (n - 2) := rfl
      _ ≤ (Real.sin u) ^ (n - 2) := pow_le_pow_left₀ (le_of_lt hs₀_pos) hsin_ge (n - 2)
  have hInt_ge : δ * ((Real.exp 1)⁻¹ * s ^ (n - 2)) ≤
      ∫ u in (0 : ℝ)..r, (Real.sin u) ^ (n - 2) := by
    rw [hSplitInt]
    linarith
  -- Combine with unitSphereArea_ratio_lower: √n cancels identically!
  have hArea := unitSphereArea_ratio_lower n hn
  have hArea_n_pos : 0 < unitSphereArea n := by
    unfold unitSphereArea
    have hpi_pow : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hpi_pos _
    have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hArea_n1_nn : 0 ≤ unitSphereArea (n - 1) := by
    have : 0 ≤ (1 / (2 * Real.pi)) * Real.sqrt (n : ℝ) * unitSphereArea n := by positivity
    linarith
  have hQ_rpow : Q ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt Q := by
    have hneg : -(1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
    rw [hneg, Real.rpow_neg (le_of_lt hQ_pos), ← Real.sqrt_eq_rpow, one_div]
  have hs_rpow : (t ^ 2 * (1 - t ^ 2 / 4)) ^ (((n : ℝ) - 1) / 2) = s ^ (n - 1) := by
    have hs2 : t ^ 2 * (1 - t ^ 2 / 4) = s ^ (2 : ℝ) := by
      dsimp [s]
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (le_of_lt h1_sub_pos)]
    rw [hs2, ← Real.rpow_mul (le_of_lt hs_pos)]
    have hexp_eq : (2 : ℝ) * (((n : ℝ) - 1) / 2) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [hexp_eq, Real.rpow_natCast]
  change 1 / (4 * Real.pi * Real.exp 1) * unitSphereArea n * Q ^ (-(1 : ℝ) / 2) *
      (t ^ 2 * (1 - t ^ 2 / 4)) ^ (((n : ℝ) - 1) / 2) ≤
      unitSphereArea (n - 1) * ∫ u in (0 : ℝ)..r, (Real.sin u) ^ (n - 2)
  rw [hQ_rpow, hs_rpow]
  have hSqrtSplit : Real.sqrt ((n : ℝ) * Q) = Real.sqrt (n : ℝ) * Real.sqrt Q :=
    Real.sqrt_mul (le_of_lt hn_pos) Q
  have hs_pow_split : s ^ (n - 1) = s * s ^ (n - 2) := by
    have hn_eq : n - 1 = (n - 2) + 1 := by omega
    rw [hn_eq, pow_succ']
  have hAlgebra : 1 / (4 * Real.pi * Real.exp 1) * unitSphereArea n * (1 / Real.sqrt Q) * s ^ (n - 1) =
      ((1 / (2 * Real.pi)) * Real.sqrt (n : ℝ) * unitSphereArea n) *
      (((1 / 2 : ℝ) * s / Real.sqrt ((n : ℝ) * Q)) * ((Real.exp 1)⁻¹ * s ^ (n - 2))) := by
    rw [hSqrtSplit, hs_pow_split]
    field_simp [ne_of_gt hpi_pos, ne_of_gt (Real.exp_pos 1),
      ne_of_gt (Real.sqrt_pos.mpr hn_pos), ne_of_gt (Real.sqrt_pos.mpr hQ_pos)]
    ring
  rw [hAlgebra]
  calc
    ((1 / (2 * Real.pi)) * Real.sqrt (n : ℝ) * unitSphereArea n) *
        (((1 / 2 : ℝ) * s / Real.sqrt ((n : ℝ) * Q)) * ((Real.exp 1)⁻¹ * s ^ (n - 2)))
      ≤ unitSphereArea (n - 1) *
          (((1 / 2 : ℝ) * s / Real.sqrt ((n : ℝ) * Q)) * ((Real.exp 1)⁻¹ * s ^ (n - 2))) :=
        mul_le_mul_of_nonneg_right hArea (by positivity)
    _ ≤ unitSphereArea (n - 1) * (δ * ((Real.exp 1)⁻¹ * s ^ (n - 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hδ_ge (by positivity)) hArea_n1_nn
    _ ≤ unitSphereArea (n - 1) * ∫ u in (0 : ℝ)..r, (Real.sin u) ^ (n - 2) :=
        mul_le_mul_of_nonneg_left hInt_ge hArea_n1_nn

theorem li2013_sharpened_spherical_cap_lower_bound :
    ∃ c > 0, ∀ (n : ℕ), 2 ≤ n → ∀ (t : ℝ), 0 < t → t ≤ Real.sqrt 2 →
      c * unitSphereArea n *
        (((n : ℝ) * (1 - t * Real.sqrt (1 - t ^ 2 / 4)) +
          t * Real.sqrt (1 - t ^ 2 / 4)) ^ (- (1 : ℝ) / 2)) *
        ((t ^ 2 * (1 - t ^ 2 / 4)) ^ (((n : ℝ) - 1) / 2)) ≤
        sphericalCapMeasure n t :=
  ⟨(1 / (4 * Real.pi * Real.exp 1)),by positivity,explicit_li_cap_bound⟩

/-- Middle-regime amplification factor (Li 2013, Eq. 1-5) with `s = t √(1 - t² / 4)`. -/
def li2013MiddleFactor (n : ℕ) (t : ℝ) : ℝ :=
  let s := t * Real.sqrt (1 - t ^ 2 / 4)
  (Real.sqrt ((n : ℝ) * (1 - s) + s) / t) *
    (1 + Real.sqrt ((n : ℝ) * Real.log (1 / (1 - t ^ 2 / 2))))

/-- **Uniform Linear Upper Bound for the Middle-Regime Factor (Li 2013, Eq. 1-5):**
`li2013MiddleFactor n t ≤ 4 * n` uniformly across all `n ≥ 2` and `t ∈ [1 / √n, √(2 * (1 - 1 / n))]`. -/
theorem li2013_middle_factor_le_linear (n : ℕ) (hn : 2 ≤ n) (t : ℝ)
    (ht_lo : 1 / Real.sqrt (n : ℝ) ≤ t) (ht_hi : t ≤ Real.sqrt (2 * (1 - 1 / (n : ℝ)))) :
    li2013MiddleFactor n t ≤ 4 * (n : ℝ) := by
  unfold li2013MiddleFactor
  dsimp only
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  have ht_sq_le : t ^ 2 ≤ 2 * (1 - 1 / (n : ℝ)) := by
    have := mul_self_le_mul_self (le_of_lt ht_pos) ht_hi
    rw [← sq, Real.mul_self_sqrt (by have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity); linarith)] at this
    exact this
  let u : ℝ := 1 - t ^ 2 / 2
  have hu_ge_inv_n : 1 / (n : ℝ) ≤ u := by dsimp [u]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge_inv_n
  have hu_lt1 : u < 1 := by dsimp [u]; nlinarith
  let s : ℝ := t * Real.sqrt (1 - t ^ 2 / 4)
  have h1_sub_t4_pos : 0 < 1 - t ^ 2 / 4 := by
    have : 1 / (n : ℝ) > 0 := by positivity
    linarith
  have hs_pos : 0 < s := by dsimp [s]; positivity
  -- Key algebraic identity: 1 - s² = (1 - t² / 2)² = u², hence s ≤ 1 and 1 - s ≤ u²!
  have hs_sq_eq : s ^ 2 = 1 - u ^ 2 := by
    dsimp [s, u]
    rw [mul_pow, Real.sq_sqrt (le_of_lt h1_sub_t4_pos)]
    ring
  have hs_le1 : s ≤ 1 := by
    have hsq1 : s ^ 2 ≤ 1 ^ 2 := by rw [hs_sq_eq]; nlinarith [sq_nonneg u]
    exact (sq_le_sq.mp hsq1).trans_eq' (abs_of_pos hs_pos) |>.trans_eq (abs_of_pos zero_lt_one)
  have h1_sub_s_le : 1 - s ≤ u ^ 2 := by
    have : (1 - s) * (1 + s) = u ^ 2 := by linear_combination -hs_sq_eq
    nlinarith
  have hlog_nn : 0 ≤ Real.log (1 / u) := Real.log_nonneg (one_le_div hu_pos |>.mpr (le_of_lt hu_lt1))
  -- Split into small-to-medium caps (t ≤ 1) and near-equator caps (1 < t)
  rcases le_or_gt t 1 with ht1 | ht1
  · -- Case 1: 1 / √n ≤ t ≤ 1
    have hu_ge_half : (1 / 2 : ℝ) ≤ u := by dsimp [u]; nlinarith
    have hlog_le_t2 : Real.log (1 / u) ≤ t ^ 2 := by
      have h1 : Real.log (1 / u) ≤ 1 / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 1 / u - 1 ≤ t ^ 2 := by
        have hu_def : 1 - u = t ^ 2 / 2 := by dsimp [u]; ring
        have hEq : 1 / u - 1 = (t ^ 2 / 2) / u := by
          rw [← hu_def]
          field_simp [ne_of_gt hu_pos]
        rw [hEq, div_le_iff₀ hu_pos]
        nlinarith
      linarith
    have hSqrtLog_le : Real.sqrt ((n : ℝ) * Real.log (1 / u)) ≤ Real.sqrt (n : ℝ) * t := by
      have hle : (n : ℝ) * Real.log (1 / u) ≤ (Real.sqrt (n : ℝ) * t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        exact mul_le_mul_of_nonneg_left hlog_le_t2 (le_of_lt hn_pos)
      have hsq := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have hCapNum_le : Real.sqrt ((n : ℝ) * (1 - s) + s) ≤ Real.sqrt (n : ℝ) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have hinv_t_le : 1 / t ≤ Real.sqrt (n : ℝ) := by
      have := one_div_le_one_div_of_le (by positivity) ht_lo
      rwa [one_div_one_div] at this
    have hdiv_le_n : Real.sqrt (n : ℝ) / t ≤ (n : ℝ) := by
      calc
        Real.sqrt (n : ℝ) / t = Real.sqrt (n : ℝ) * (1 / t) := div_eq_mul_one_div _ _
        _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hinv_t_le (le_of_lt hsqn_pos)
        _ = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
    calc
      (Real.sqrt ((n : ℝ) * (1 - s) + s) / t) * (1 + Real.sqrt ((n : ℝ) * Real.log (1 / u)))
        ≤ (Real.sqrt (n : ℝ) / t) * (1 + Real.sqrt (n : ℝ) * t) := by
          apply mul_le_mul
          · exact div_le_div_of_nonneg_right hCapNum_le (le_of_lt ht_pos)
          · linarith
          · positivity
          · positivity
      _ = Real.sqrt (n : ℝ) / t + (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          field_simp [ne_of_gt ht_pos]
      _ = Real.sqrt (n : ℝ) / t + (n : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hn_pos)]
      _ ≤ 4 * (n : ℝ) := by linarith
  · -- Case 2: 1 < t ≤ √(2(1 - 1/n)) (the critical near-equator regime!)
    have hCapNum_le : Real.sqrt ((n : ℝ) * (1 - s) + s) ≤ Real.sqrt (n : ℝ) * u + 1 := by
      have hle : (n : ℝ) * (1 - s) + s ≤ (Real.sqrt (n : ℝ) * u + 1) ^ 2 := by
        rw [add_sq, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        have : 0 ≤ 2 * (Real.sqrt (n : ℝ) * u) * 1 := by positivity
        nlinarith
      have hsq := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have hDiv_le : Real.sqrt ((n : ℝ) * (1 - s) + s) / t ≤ Real.sqrt (n : ℝ) * u + 1 := by
      calc
        Real.sqrt ((n : ℝ) * (1 - s) + s) / t ≤ Real.sqrt ((n : ℝ) * (1 - s) + s) / 1 :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one (le_of_lt ht1)
        _ = Real.sqrt ((n : ℝ) * (1 - s) + s) := div_one _
        _ ≤ Real.sqrt (n : ℝ) * u + 1 := hCapNum_le
    -- Crucial estimate 1: u * √(log (1 / u)) ≤ 1 since log(1/u) ≤ 1/u - 1 ≤ 1/u²
    have hu_log_le1 : u * Real.sqrt (Real.log (1 / u)) ≤ 1 := by
      have h1 : Real.log (1 / u) ≤ 1 / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 1 / u - 1 ≤ 1 / u ^ 2 := by
        have hinv_ge1 : 1 ≤ 1 / u := (one_le_div hu_pos).mpr (le_of_lt hu_lt1)
        have hsq_ge : 1 / u ≤ (1 / u) ^ 2 := by nlinarith
        rw [one_div_pow] at hsq_ge
        linarith
      have hsq_le : (u * Real.sqrt (Real.log (1 / u))) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt hlog_nn]
        have := mul_le_mul_of_nonneg_left (le_trans h1 h2) (sq_nonneg u)
        have hsimp : u ^ 2 * (1 / u ^ 2) = 1 := mul_one_div_cancel (ne_of_gt (sq_pos_of_pos hu_pos))
        linarith
      have := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_one] at this
    -- Crucial estimate 2: √(n * log (1 / u)) ≤ n since 1 / u ≤ n and log n ≤ n
    have hSqrtLog_le_n : Real.sqrt ((n : ℝ) * Real.log (1 / u)) ≤ (n : ℝ) := by
      have hinv_le_n : 1 / u ≤ (n : ℝ) := by
        have := one_div_le_one_div_of_le (by positivity) hu_ge_inv_n
        rwa [one_div_one_div] at this
      have hlog_le_n : Real.log (1 / u) ≤ (n : ℝ) := by
        calc
          Real.log (1 / u) ≤ 1 / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ ≤ (n : ℝ) := by linarith
      have hsq_le : (n : ℝ) * Real.log (1 / u) ≤ (n : ℝ) ^ 2 := by nlinarith
      have := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (le_of_lt hn_pos)] at this
    have hsqn_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
      have h1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
      nlinarith
    have hTerm_prod : (Real.sqrt (n : ℝ) * u) * Real.sqrt ((n : ℝ) * Real.log (1 / u)) ≤ (n : ℝ) := by
      rw [Real.sqrt_mul (le_of_lt hn_pos)]
      calc
        (Real.sqrt (n : ℝ) * u) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (1 / u)))
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (u * Real.sqrt (Real.log (1 / u))) := by ring
        _ = (n : ℝ) * (u * Real.sqrt (Real.log (1 / u))) := by rw [Real.mul_self_sqrt (le_of_lt hn_pos)]
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hu_log_le1 (le_of_lt hn_pos)
        _ = (n : ℝ) := mul_one _
    calc
      (Real.sqrt ((n : ℝ) * (1 - s) + s) / t) * (1 + Real.sqrt ((n : ℝ) * Real.log (1 / u)))
        ≤ (Real.sqrt (n : ℝ) * u + 1) * (1 + Real.sqrt ((n : ℝ) * Real.log (1 / u))) :=
          mul_le_mul_of_nonneg_right hDiv_le (by positivity)
      _ = Real.sqrt (n : ℝ) * u +
          (Real.sqrt (n : ℝ) * u) * Real.sqrt ((n : ℝ) * Real.log (1 / u)) +
          1 + Real.sqrt ((n : ℝ) * Real.log (1 / u)) := by ring
      _ ≤ 4 * (n : ℝ) := by
          have hu_sqn : Real.sqrt (n : ℝ) * u ≤ Real.sqrt (n : ℝ) := by nlinarith
          linarith


end SphericalCapBounds
