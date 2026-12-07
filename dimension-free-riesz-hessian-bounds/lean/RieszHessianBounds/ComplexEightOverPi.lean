/-
# Universal `8 / π` Complex Phase-Averaging Constant and Mean-Sensitive Probability Refinement

This module formalizes four-quadrant partial-balayage clamping and `U(1)` angular phase averaging
(adapting Gutiérrez and Manfredi, `arXiv:2610.26478v2`, 2026, Remark 5.2 and Corollary 5.5):
1. Exact `U(1)` phase-averaging integral `∫₀^{2π} (|cos θ| + |sin θ|) dθ = 8` and `8 / π < 2√2 < 4`.
2. Hermitian cross-term cancellation and `U(1)` norm invariance for Hilbert-bundle operators.
3. Universal `8 / π` complex weak-`(1, 1)` upgrade via Fubini-Tonelli across arbitrary measure spaces.
4. Mean-sensitive probability-space refinement `λ · μ{‖T f‖ > λ} ≤ 2 ‖f‖₁ - (∫ f dμ)² / λ`.
-/
import RieszHessianBounds.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory Real Filter intervalIntegral
open scoped ENNReal RealInnerProductSpace

namespace RieszHessianBounds

/-! ## 1. Exact `U(1)` Phase-Averaging Integral Identities & Constant Ordering -/

/-- Over a full period `[0, 2π]`, `∫₀^{2π} |sin θ| dθ = 4`. -/
theorem integral_abs_sin_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ| = 4 := by
  have h_int : ∀ a b : ℝ, IntervalIntegrable (fun θ => |Real.sin θ|) volume a b := fun a b =>
    (Real.continuous_sin.abs).intervalIntegrable a b
  rw [← integral_add_adjacent_intervals (h_int 0 Real.pi) (h_int Real.pi (2 * Real.pi))]
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
    have hcongr : EqOn (fun θ => |Real.sin θ|) Real.sin (uIcc (0 : ℝ) Real.pi) := by
      intro θ hθ
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
    rw [integral_congr hcongr, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), |Real.sin θ| = 2 := by
    have hle : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    have hcongr : EqOn (fun θ => |Real.sin θ|) (fun θ => -Real.sin θ)
        (uIcc Real.pi (2 * Real.pi)) := by
      intro θ hθ
      rw [uIcc_of_le hle] at hθ
      have hmem : θ - Real.pi ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hnonpos : Real.sin θ ≤ 0 := by
        have hsub : Real.sin (θ - Real.pi) = -Real.sin θ := Real.sin_sub_pi θ
        linarith [Real.sin_nonneg_of_mem_Icc hmem]
      exact abs_of_nonpos hnonpos
    rw [integral_congr hcongr, intervalIntegral.integral_neg, integral_sin,
        Real.cos_pi, Real.cos_two_pi]
    ring
  linarith

/-- Over a full period `[0, 2π]`, `∫₀^{2π} |cos θ| dθ = 4`. -/
theorem integral_abs_cos_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
  have h_int : ∀ a b : ℝ, IntervalIntegrable (fun θ => |Real.cos θ|) volume a b := fun a b =>
    (Real.continuous_cos.abs).intervalIntegrable a b
  rw [← integral_add_adjacent_intervals (h_int 0 (Real.pi / 2))
        (h_int (Real.pi / 2) (2 * Real.pi)),
      ← integral_add_adjacent_intervals (h_int (Real.pi / 2) (3 * Real.pi / 2))
        (h_int (3 * Real.pi / 2) (2 * Real.pi))]
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    have hcongr : EqOn (fun θ => |Real.cos θ|) Real.cos (uIcc (0 : ℝ) (Real.pi / 2)) := by
      intro θ hθ
      rw [uIcc_of_le hle] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [integral_congr hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero]
    ring
  have h2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| = 2 := by
    have hle : Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
    have hcongr : EqOn (fun θ => |Real.cos θ|) (fun θ => -Real.cos θ)
        (uIcc (Real.pi / 2) (3 * Real.pi / 2)) := by
      intro θ hθ
      rw [uIcc_of_le hle] at hθ
      have hmem : θ - Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hnonpos : Real.cos θ ≤ 0 := by
        have hshift : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
          have := Real.sin_sub_pi_div_two θ
          linarith
        linarith [Real.sin_nonneg_of_mem_Icc hmem]
      exact abs_of_nonpos hnonpos
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [integral_congr hcongr, intervalIntegral.integral_neg, integral_cos,
        hsin3, Real.sin_pi_div_two]
    ring
  have h3 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| = 1 := by
    have hle : 3 * Real.pi / 2 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    have hcongr : EqOn (fun θ => |Real.cos θ|) Real.cos
        (uIcc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro θ hθ
      rw [uIcc_of_le hle] at hθ
      have hmem : θ - 2 * Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
      have hnonneg : 0 ≤ Real.cos θ := by
        have hper : Real.cos (θ - 2 * Real.pi) = Real.cos θ := Real.cos_sub_two_pi θ
        rw [← hper]
        exact Real.cos_nonneg_of_mem_Icc hmem
      exact abs_of_nonneg hnonneg
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [integral_congr hcongr, integral_cos, Real.sin_two_pi, hsin3]
    ring
  linarith

/-- Unnormalized `U(1)` `ℓ¹` phase integral:
`∫ θ in 0..(2 * π), (|cos θ| + |sin θ|) = 8` (`the accompanying exposition` Theorem 1.1, line 73). -/
theorem integral_abs_cos_add_abs_sin_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| + |Real.sin θ|) = 8 := by
  rw [intervalIntegral.integral_add
        ((Real.continuous_cos.abs).intervalIntegrable 0 (2 * Real.pi))
        ((Real.continuous_sin.abs).intervalIntegrable 0 (2 * Real.pi)),
      integral_abs_cos_zero_two_pi, integral_abs_sin_zero_two_pi]
  norm_num

/-- Normalized `U(1)` Haar expectation:
`(1 / (2 * π)) * ∫₀^{2π} (|cos θ| + |sin θ|) dθ = 4 / π` (`the accompanying exposition` line 29 & 73). -/
theorem phase_average_abs_cos_add_abs_sin :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| + |Real.sin θ|) =
      4 / Real.pi := by
  rw [integral_abs_cos_add_abs_sin_zero_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-- Doubled `U(1)` Haar expectation yielding the `8 / π` weak-`(1, 1)` constant:
`2 * ((1 / (2 * π)) * ∫₀^{2π} (|cos θ| + |sin θ|) dθ) = 8 / π`. -/
theorem two_mul_phase_average_abs_cos_add_abs_sin :
    2 * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| + |Real.sin θ|)) =
      8 / Real.pi := by
  rw [phase_average_abs_cos_add_abs_sin]
  ring

/-- Equivalent `(1 / π)`-scaled phase integral identity:
`(1 / π) * ∫₀^{2π} (|cos θ| + |sin θ|) dθ = 8 / π`. -/
theorem inv_pi_mul_integral_abs_cos_add_abs_sin :
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| + |Real.sin θ|) =
      8 / Real.pi := by
  rw [integral_abs_cos_add_abs_sin_zero_two_pi]
  ring

/-- `θ ↦ |cos θ| + |sin θ|` is `2π`-periodic. -/
theorem periodic_abs_cos_add_abs_sin :
    Function.Periodic (fun θ : ℝ => |Real.cos θ| + |Real.sin θ|) (2 * Real.pi) := by
  intro θ
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Pointwise polar representation of `|(e^{iθ} ζ).re| + |(e^{iθ} ζ).im|` for arbitrary `ζ : ℂ`. -/
theorem abs_re_add_abs_im_exp_mul_I (θ : ℝ) (ζ : ℂ) :
    |(Complex.exp (θ * Complex.I) * ζ).re| + |(Complex.exp (θ * Complex.I) * ζ).im| =
      ‖ζ‖ * (|Real.cos (θ + Complex.arg ζ)| + |Real.sin (θ + Complex.arg ζ)|) := by
  by_cases hζ : ζ = 0
  · simp [hζ]
  · have hnorm : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
    have hre_ζ : ζ.re = ‖ζ‖ * Real.cos (Complex.arg ζ) := by
      have := Complex.cos_arg hζ
      field_simp [hnorm] at this ⊢
      linarith
    have him_ζ : ζ.im = ‖ζ‖ * Real.sin (Complex.arg ζ) := by
      have := Complex.sin_arg ζ
      field_simp [hnorm] at this ⊢
      linarith
    have hexp_re : (Complex.exp (θ * Complex.I)).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
    have hexp_im : (Complex.exp (θ * Complex.I)).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
    have hprod_re : (Complex.exp (θ * Complex.I) * ζ).re =
        ‖ζ‖ * Real.cos (θ + Complex.arg ζ) := by
      rw [Complex.mul_re, hexp_re, hexp_im, hre_ζ, him_ζ, Real.cos_add]
      ring
    have hprod_im : (Complex.exp (θ * Complex.I) * ζ).im =
        ‖ζ‖ * Real.sin (θ + Complex.arg ζ) := by
      rw [Complex.mul_im, hexp_re, hexp_im, hre_ζ, him_ζ, Real.sin_add]
      ring
    rw [hprod_re, hprod_im, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg ζ), mul_add]

/-- Unnormalized `U(1)` phase integral for an arbitrary complex scalar `ζ : ℂ`:
`∫₀^{2π} (|Re(e^{iθ} ζ)| + |Im(e^{iθ} ζ)|) dθ = 8 * ‖ζ‖`. -/
theorem integral_abs_re_add_abs_im_exp_mul_I (ζ : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (|(Complex.exp (θ * Complex.I) * ζ).re| + |(Complex.exp (θ * Complex.I) * ζ).im|) =
      8 * ‖ζ‖ := by
  simp_rw [abs_re_add_abs_im_exp_mul_I]
  rw [intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun u => |Real.cos u| + |Real.sin u|
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Complex.arg ζ) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
    rw [intervalIntegral.integral_comp_add_right g (Complex.arg ζ), zero_add,
        add_comm (2 * Real.pi) (Complex.arg ζ)]
    simpa [zero_add] using
      periodic_abs_cos_add_abs_sin.intervalIntegral_add_eq (Complex.arg ζ) 0
  change ‖ζ‖ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Complex.arg ζ) = 8 * ‖ζ‖
  rw [hshift, integral_abs_cos_add_abs_sin_zero_two_pi]
  ring

/-- Normalized `U(1)` phase-averaging identity for every `ζ : ℂ` (`the accompanying exposition` Theorem 1.1, line 73):
`(1 / (2 * π)) * ∫₀^{2π} (|Re(e^{iθ} ζ)| + |Im(e^{iθ} ζ)|) dθ = (4 / π) * ‖ζ‖`. -/
theorem phase_average_complex_l1_eq_four_div_pi_mul_norm (ζ : ℂ) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (|(Complex.exp (θ * Complex.I) * ζ).re| + |(Complex.exp (θ * Complex.I) * ζ).im|) =
      (4 / Real.pi) * ‖ζ‖ := by
  rw [integral_abs_re_add_abs_im_exp_mul_I]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Doubled `U(1)` phase-averaging identity for every `ζ : ℂ` (`the accompanying exposition` Theorem 1.1, line 73):
`2 * ((1 / (2 * π)) * ∫₀^{2π} (|Re(e^{iθ} ζ)| + |Im(e^{iθ} ζ)|) dθ) = (8 / π) * ‖ζ‖`. -/
theorem two_mul_phase_average_complex_l1_eq_eight_div_pi_mul_norm (ζ : ℂ) :
    2 * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (|(Complex.exp (θ * Complex.I) * ζ).re| + |(Complex.exp (θ * Complex.I) * ζ).im|)) =
      (8 / Real.pi) * ‖ζ‖ := by
  rw [phase_average_complex_l1_eq_four_div_pi_mul_norm]
  ring

/-- Strict numerical ordering `8 / π < 2 * √2` (`the accompanying exposition` Theorem 1.1(1), eq. `(1.1)`). -/
theorem eight_div_pi_lt_two_mul_sqrt_two : 8 / Real.pi < 2 * Real.sqrt 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [div_lt_iff₀ hpi_pos]
  have hsq : (8 : ℝ) ^ 2 < (2 * Real.sqrt 2 * Real.pi) ^ 2 := by
    have h1 : (2 * Real.sqrt 2 * Real.pi) ^ 2 = 8 * Real.pi ^ 2 := by
      calc (2 * Real.sqrt 2 * Real.pi) ^ 2
        _ = 4 * Real.sqrt 2 ^ 2 * Real.pi ^ 2 := by ring
        _ = 4 * 2 * Real.pi ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 8 * Real.pi ^ 2 := by ring
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    rw [h1]
    nlinarith
  have hpos : 0 ≤ 2 * Real.sqrt 2 * Real.pi := by positivity
  nlinarith [sq_nonneg (2 * Real.sqrt 2 * Real.pi - 8)]

/-- Strict numerical ordering `2 * √2 < 4` (`the accompanying exposition` Theorem 1.1(1), eq. `(1.1)`). -/
theorem two_mul_sqrt_two_lt_four : 2 * Real.sqrt 2 < 4 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 < (4 : ℝ) ^ 2 := by
    calc (2 * Real.sqrt 2) ^ 2
      _ = 4 * Real.sqrt 2 ^ 2 := by ring
      _ = 8 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ < 16 := by norm_num
      _ = (4 : ℝ) ^ 2 := by norm_num
  have hpos : 0 ≤ 2 * Real.sqrt 2 := by positivity
  nlinarith

/-- Strict numerical ordering `8 / π < 4`, strictly upgrading `4` and `2 * √2`. -/
theorem eight_div_pi_lt_four : 8 / Real.pi < 4 :=
  eight_div_pi_lt_two_mul_sqrt_two.trans two_mul_sqrt_two_lt_four

/-- Complex (`2 / √π`) vs. real (`√(π / 2)`) Gaussian linear-test lower-bound benchmark ordering
(Gutiérrez and Manfredi, `arXiv:2610.26478v2`, Corollary 5.4 and eq. (5.17)):
`2 / √π < √(π / 2) < 8 / π`. -/
theorem complex_rayleigh_benchmark_ordering :
    2 / Real.sqrt Real.pi < Real.sqrt (Real.pi / 2) ∧
      Real.sqrt (Real.pi / 2) < 8 / Real.pi := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  constructor
  · rw [div_lt_iff₀ hsqrt_pi_pos, Real.sqrt_div hpi_pos.le]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hsqrt2_pos, Real.mul_self_sqrt hpi_pos.le]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : (2 * Real.sqrt 2) ^ 2 < Real.pi ^ 2 := by
      have hlhs : (2 * Real.sqrt 2) ^ 2 = 8 := by
        calc (2 * Real.sqrt 2) ^ 2
          _ = 4 * Real.sqrt 2 ^ 2 := by ring
          _ = 8 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      rw [hlhs]
      nlinarith
    nlinarith
  · have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
    have hcube : Real.pi ^ 3 < 64 := by
      calc Real.pi ^ 3 = Real.pi ^ 2 * Real.pi := by ring
        _ < 16 * 4 := by nlinarith
        _ = 64 := by norm_num
    have hsq : Real.sqrt (Real.pi / 2) ^ 2 < (8 / Real.pi) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hpos : 0 ≤ 8 / Real.pi := by positivity
    nlinarith [Real.sqrt_nonneg (Real.pi / 2)]

/-- Planar Cauchy–Schwarz inequality `|ζ.re| + |ζ.im| ≤ √2 * ‖ζ‖` underlying the pre-averaged
`2√2` bound (`the accompanying exposition` line 72). -/
theorem abs_re_add_abs_im_le_sqrt_two_mul_norm (ζ : ℂ) :
    |ζ.re| + |ζ.im| ≤ Real.sqrt 2 * ‖ζ‖ := by
  have hnorm_sq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hsq : (|ζ.re| + |ζ.im|) ^ 2 ≤ (Real.sqrt 2 * ‖ζ‖) ^ 2 := by
    have hdiff : 0 ≤ (|ζ.re| - |ζ.im|) ^ 2 := sq_nonneg _
    have h1 : (|ζ.re| + |ζ.im|) ^ 2 ≤ 2 * (ζ.re ^ 2 + ζ.im ^ 2) := by
      nlinarith [sq_abs ζ.re, sq_abs ζ.im]
    calc (|ζ.re| + |ζ.im|) ^ 2
      _ ≤ 2 * (ζ.re ^ 2 + ζ.im ^ 2) := h1
      _ = 2 * ‖ζ‖ ^ 2 := by rw [hnorm_sq]
      _ = Real.sqrt 2 ^ 2 * ‖ζ‖ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = (Real.sqrt 2 * ‖ζ‖) ^ 2 := by ring
  have hnonneg : 0 ≤ Real.sqrt 2 * ‖ζ‖ := by positivity
  nlinarith [abs_nonneg ζ.re, abs_nonneg ζ.im]

/-! ## 2. Pointwise `U(1)` Phase-Rotation Norm Invariance & Four-Quadrant Clamping -/

/-- **Hermitian Cross-Term Cancellation (`the accompanying exposition` line 73; `verification note accompanying exposition` line 82):**
In any real inner product space `H`, rotating `(v₁, v₂) ∈ H × H` by `e^{iθ}` via
`w₁ = cos θ • v₁ - sin θ • v₂` and `w₂ = sin θ • v₁ + cos θ • v₂` cancels the real inner-product
cross terms `-2 cos θ sin θ ⟪v₁, v₂⟫_ℝ + 2 sin θ cos θ ⟪v₁, v₂⟫_ℝ = 0` identically, preserving
`‖w₁‖² + ‖w₂‖² = ‖v₁‖² + ‖v₂‖²` for every `θ : ℝ`. -/
theorem phase_rotation_norm_sq_add_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v₁ v₂ : H) (θ : ℝ) :
    ‖Real.cos θ • v₁ - Real.sin θ • v₂‖ ^ 2 + ‖Real.sin θ • v₁ + Real.cos θ • v₂‖ ^ 2 =
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
  have h1 :
      ‖Real.cos θ • v₁ - Real.sin θ • v₂‖ ^ 2 + ‖Real.sin θ • v₁ + Real.cos θ • v₂‖ ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  rw [h1, Real.cos_sq_add_sin_sq, one_mul]

/-- Complexified Hilbert-bundle modulus invariance under `U(1)` phase rotation `(v₁, v₂) ↦ e^{iθ}(v₁, v₂)`
(`the accompanying exposition` eq. `(1.1)` & line 73). -/
theorem phase_rotation_sqrt_norm_sq_add_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v₁ v₂ : H) (θ : ℝ) :
    Real.sqrt (‖Real.cos θ • v₁ - Real.sin θ • v₂‖ ^ 2 +
        ‖Real.sin θ • v₁ + Real.cos θ • v₂‖ ^ 2) =
      Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
  rw [phase_rotation_norm_sq_add_eq]

/-- Joint order-2 Bakry–Émery Hessian-gradient complex modulus `J_{ϕ, c}` invariance under `U(1)`
phase rotation (`the accompanying exposition` Theorem 1.1(2), line 64 & eq. `(1.2)`). -/
theorem phase_rotation_joint_hessian_grad_norm_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (h₁ h₂ : H₁) (g₁ g₂ : H₂) (c θ : ℝ) :
    Real.sqrt
      (‖Real.cos θ • h₁ - Real.sin θ • h₂‖ ^ 2 +
        ‖Real.sin θ • h₁ + Real.cos θ • h₂‖ ^ 2 +
        c * ‖Real.cos θ • g₁ - Real.sin θ • g₂‖ ^ 2 +
        c * ‖Real.sin θ • g₁ + Real.cos θ • g₂‖ ^ 2) =
      Real.sqrt (‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 + c * ‖g₁‖ ^ 2 + c * ‖g₂‖ ^ 2) := by
  have hh := phase_rotation_norm_sq_add_eq h₁ h₂ θ
  have hg := congr_arg (c * ·) (phase_rotation_norm_sq_add_eq g₁ g₂ θ)
  congr 1
  linarith

/-- Two-sided real clamping inequality (`Ouyang–Spector–Stockdale 2026, p. 3`; `the accompanying exposition` line 128):
for `0 ≤ a ≤ lam` and `0 ≤ b ≤ lam`, `|a - b|² = (a - b)² ≤ lam * (a + b)`. -/
theorem clamped_diff_sq_le {a b lam : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ lam)
    (hb0 : 0 ≤ b) (hb : b ≤ lam) :
    |a - b| ^ 2 ≤ lam * (a + b) := by
  rw [sq_abs]
  rcases le_total a b with hab | hab
  · have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
    have hle : b - a ≤ lam := by linarith
    have hsum : b - a ≤ a + b := by linarith
    nlinarith
  · have hsub : 0 ≤ a - b := sub_nonneg.mpr hab
    have hle : a - b ≤ lam := by linarith
    have hsum : a - b ≤ a + b := by linarith
    nlinarith

/-- **Pointwise Four-Quadrant Balayage Clamping (`the accompanying exposition` Theorem 1.1, line 71):**
clamping each of the four balayage components to `[0, lam]` bounds the complex `L²` integrand by
`lam * ((a₁ + b₁) + (a₂ + b₂))` with no `√2` loss. -/
theorem four_quadrant_clamping_pointwise {a₁ b₁ a₂ b₂ lam : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ lam) (hb₁0 : 0 ≤ b₁) (hb₁ : b₁ ≤ lam)
    (ha₂0 : 0 ≤ a₂) (ha₂ : a₂ ≤ lam) (hb₂0 : 0 ≤ b₂) (hb₂ : b₂ ≤ lam) :
    |a₁ - b₁| ^ 2 + |a₂ - b₂| ^ 2 ≤ lam * ((a₁ + b₁) + (a₂ + b₂)) := by
  have h1 := clamped_diff_sq_le ha₁0 ha₁ hb₁0 hb₁
  have h2 := clamped_diff_sq_le ha₂0 ha₂ hb₂0 hb₂
  linarith

private lemma max_pos_add_max_neg_eq_abs (r : ℝ) : max r 0 + max (-r) 0 = |r| := by
  rcases le_or_gt 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (by linarith), abs_of_nonneg hr, add_zero]
  · rw [max_eq_right hr.le, max_eq_left (by linarith), abs_of_neg hr, zero_add]

private lemma max_pos_sub_max_neg_eq_self (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right hr.le, max_eq_left (by linarith), zero_sub, neg_neg]

private lemma ofReal_integral_norm_eq_lintegral_eNorm {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) {f : X → E} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall fun _ => norm_nonneg _)]
  simp_rw [ofReal_norm]

/-- **Integrated Four-Quadrant Balayage Clamping (`the accompanying exposition` Theorem 1.1, line 71):**
if `0 ≤ μ₁_pos, μ₁_neg, μ₂_pos, μ₂_neg ≤ lam` with `∫ μ_{r, ±} ≤ ∫ f_{r, ±}` for
`f = f₁ + i f₂ ∈ L¹(X, μ; ℂ)`, then `(μ₁_pos - μ₁_neg)² + (μ₂_pos - μ₂_neg)²` is `μ`-integrable
and its integral is at most `lam * ∫ x, (|(f x).re| + |(f x).im|) ∂μ`. -/
theorem four_quadrant_clamping_integral_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Integrable f μ)
    {μ₁_pos μ₁_neg μ₂_pos μ₂_neg : X → ℝ}
    (hμ₁_pos_int : Integrable μ₁_pos μ) (hμ₁_neg_int : Integrable μ₁_neg μ)
    (hμ₂_pos_int : Integrable μ₂_pos μ) (hμ₂_neg_int : Integrable μ₂_neg μ)
    {lam : ℝ}
    (hμ₁_pos : ∀ x, 0 ≤ μ₁_pos x ∧ μ₁_pos x ≤ lam)
    (hμ₁_neg : ∀ x, 0 ≤ μ₁_neg x ∧ μ₁_neg x ≤ lam)
    (hμ₂_pos : ∀ x, 0 ≤ μ₂_pos x ∧ μ₂_pos x ≤ lam)
    (hμ₂_neg : ∀ x, 0 ≤ μ₂_neg x ∧ μ₂_neg x ≤ lam)
    (hmass₁_pos : ∫ x, μ₁_pos x ∂μ ≤ ∫ x, max ((f x).re) 0 ∂μ)
    (hmass₁_neg : ∫ x, μ₁_neg x ∂μ ≤ ∫ x, max (-(f x).re) 0 ∂μ)
    (hmass₂_pos : ∫ x, μ₂_pos x ∂μ ≤ ∫ x, max ((f x).im) 0 ∂μ)
    (hmass₂_neg : ∫ x, μ₂_neg x ∂μ ≤ ∫ x, max (-(f x).im) 0 ∂μ) :
    Integrable (fun x => (μ₁_pos x - μ₁_neg x) ^ 2 + (μ₂_pos x - μ₂_neg x) ^ 2) μ ∧
      ∫ x, ((μ₁_pos x - μ₁_neg x) ^ 2 + (μ₂_pos x - μ₂_neg x) ^ 2) ∂μ ≤
        lam * ∫ x, (|(f x).re| + |(f x).im|) ∂μ := by
  have hdom_int : Integrable
      (fun x => lam * ((μ₁_pos x + μ₁_neg x) + (μ₂_pos x + μ₂_neg x))) μ :=
    (((hμ₁_pos_int.add hμ₁_neg_int).add (hμ₂_pos_int.add hμ₂_neg_int)).const_mul lam)
  have hmeas : AEStronglyMeasurable
      (fun x => (μ₁_pos x - μ₁_neg x) ^ 2 + (μ₂_pos x - μ₂_neg x) ^ 2) μ := by
    have h1 := (hμ₁_pos_int.aestronglyMeasurable.sub hμ₁_neg_int.aestronglyMeasurable).pow 2
    have h2 := (hμ₂_pos_int.aestronglyMeasurable.sub hμ₂_neg_int.aestronglyMeasurable).pow 2
    exact h1.add h2
  have hpt : ∀ x, (μ₁_pos x - μ₁_neg x) ^ 2 + (μ₂_pos x - μ₂_neg x) ^ 2 ≤
      lam * ((μ₁_pos x + μ₁_neg x) + (μ₂_pos x + μ₂_neg x)) := by
    intro x
    have h := four_quadrant_clamping_pointwise
      (hμ₁_pos x).1 (hμ₁_pos x).2 (hμ₁_neg x).1 (hμ₁_neg x).2
      (hμ₂_pos x).1 (hμ₂_pos x).2 (hμ₂_neg x).1 (hμ₂_neg x).2
    simpa [sq_abs] using h
  have hsq_int : Integrable
      (fun x => (μ₁_pos x - μ₁_neg x) ^ 2 + (μ₂_pos x - μ₂_neg x) ^ 2) μ := by
    refine hdom_int.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  refine ⟨hsq_int, ?_⟩
  have hf_re : Integrable (fun x => (f x).re) μ := Complex.reCLM.integrable_comp hf
  have hf_im : Integrable (fun x => (f x).im) μ := Complex.imCLM.integrable_comp hf
  have hf₁_pos : Integrable (fun x => max ((f x).re) 0) μ := hf_re.pos_part
  have hf₁_neg : Integrable (fun x => max (-(f x).re) 0) μ := hf_re.neg.pos_part
  have hf₂_pos : Integrable (fun x => max ((f x).im) 0) μ := hf_im.pos_part
  have hf₂_neg : Integrable (fun x => max (-(f x).im) 0) μ := hf_im.neg.pos_part
  by_cases hX : IsEmpty X
  · have hμ0 : μ = 0 := by
      ext s
      have hs : s = ∅ := by ext x; exact (hX.false x).elim
      simp [hs]
    simp [hμ0]
  · rw [not_isEmpty_iff] at hX
    obtain ⟨x₀⟩ := hX
    have hlam0 : 0 ≤ lam := (hμ₁_pos x₀).1.trans (hμ₁_pos x₀).2
    have hμ₁_int : Integrable (fun x => μ₁_pos x + μ₁_neg x) μ := hμ₁_pos_int.add hμ₁_neg_int
    have hμ₂_int : Integrable (fun x => μ₂_pos x + μ₂_neg x) μ := hμ₂_pos_int.add hμ₂_neg_int
    have hf₁_int : Integrable (fun x => max ((f x).re) 0 + max (-(f x).re) 0) μ :=
      hf₁_pos.add hf₁_neg
    have hf₂_int : Integrable (fun x => max ((f x).im) 0 + max (-(f x).im) 0) μ :=
      hf₂_pos.add hf₂_neg
    calc
      ∫ x, ((μ₁_pos x - μ₁_neg x) ^ 2 + (μ₂_pos x - μ₂_neg x) ^ 2) ∂μ
        ≤ ∫ x, lam * ((μ₁_pos x + μ₁_neg x) + (μ₂_pos x + μ₂_neg x)) ∂μ :=
          integral_mono hsq_int hdom_int hpt
      _ = lam * ((∫ x, μ₁_pos x ∂μ + ∫ x, μ₁_neg x ∂μ) +
            (∫ x, μ₂_pos x ∂μ + ∫ x, μ₂_neg x ∂μ)) := by
          rw [MeasureTheory.integral_const_mul,
              MeasureTheory.integral_add hμ₁_int hμ₂_int,
              MeasureTheory.integral_add hμ₁_pos_int hμ₁_neg_int,
              MeasureTheory.integral_add hμ₂_pos_int hμ₂_neg_int]
      _ ≤ lam * ((∫ x, max ((f x).re) 0 ∂μ + ∫ x, max (-(f x).re) 0 ∂μ) +
            (∫ x, max ((f x).im) 0 ∂μ + ∫ x, max (-(f x).im) 0 ∂μ)) := by
          gcongr
      _ = lam * ∫ x, (|(f x).re| + |(f x).im|) ∂μ := by
          congr 1
          rw [← MeasureTheory.integral_add hf₁_pos hf₁_neg,
              ← MeasureTheory.integral_add hf₂_pos hf₂_neg,
              ← MeasureTheory.integral_add hf₁_int hf₂_int]
          congr 1 with x
          rw [max_pos_add_max_neg_eq_abs, max_pos_add_max_neg_eq_abs]

/-- Active-set union bound across the four real/imaginary positive/negative balayage quadrants
(`the accompanying exposition` line 70). -/
theorem four_quadrant_active_union_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ}
    {Ω₁_pos Ω₁_neg Ω₂_pos Ω₂_neg : Set X}
    (hΩ₁_pos : ENNReal.ofReal lam * μ Ω₁_pos ≤ ENNReal.ofReal (∫ x, max ((f x).re) 0 ∂μ))
    (hΩ₁_neg : ENNReal.ofReal lam * μ Ω₁_neg ≤ ENNReal.ofReal (∫ x, max (-(f x).re) 0 ∂μ))
    (hΩ₂_pos : ENNReal.ofReal lam * μ Ω₂_pos ≤ ENNReal.ofReal (∫ x, max ((f x).im) 0 ∂μ))
    (hΩ₂_neg : ENNReal.ofReal lam * μ Ω₂_neg ≤ ENNReal.ofReal (∫ x, max (-(f x).im) 0 ∂μ)) :
    ENNReal.ofReal lam * μ (Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos ∪ Ω₂_neg) ≤
      ENNReal.ofReal (∫ x, (|(f x).re| + |(f x).im|) ∂μ) := by
  have hf_re : Integrable (fun x => (f x).re) μ := Complex.reCLM.integrable_comp hf
  have hf_im : Integrable (fun x => (f x).im) μ := Complex.imCLM.integrable_comp hf
  have hf₁_pos : Integrable (fun x => max ((f x).re) 0) μ := hf_re.pos_part
  have hf₁_neg : Integrable (fun x => max (-(f x).re) 0) μ := hf_re.neg.pos_part
  have hf₂_pos : Integrable (fun x => max ((f x).im) 0) μ := hf_im.pos_part
  have hf₂_neg : Integrable (fun x => max (-(f x).im) 0) μ := hf_im.neg.pos_part
  have hnn₁_pos : 0 ≤ ∫ x, max ((f x).re) 0 ∂μ := integral_nonneg fun x => le_max_right _ _
  have hnn₁_neg : 0 ≤ ∫ x, max (-(f x).re) 0 ∂μ := integral_nonneg fun x => le_max_right _ _
  have hnn₂_pos : 0 ≤ ∫ x, max ((f x).im) 0 ∂μ := integral_nonneg fun x => le_max_right _ _
  have hnn₂_neg : 0 ≤ ∫ x, max (-(f x).im) 0 ∂μ := integral_nonneg fun x => le_max_right _ _
  have hunion :
      μ (Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos ∪ Ω₂_neg) ≤
        μ Ω₁_pos + μ Ω₁_neg + μ Ω₂_pos + μ Ω₂_neg := by
    calc μ (Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos ∪ Ω₂_neg)
      _ ≤ μ (Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos) + μ Ω₂_neg := measure_union_le _ _
      _ ≤ (μ (Ω₁_pos ∪ Ω₁_neg) + μ Ω₂_pos) + μ Ω₂_neg := by gcongr; exact measure_union_le _ _
      _ ≤ ((μ Ω₁_pos + μ Ω₁_neg) + μ Ω₂_pos) + μ Ω₂_neg := by gcongr; exact measure_union_le _ _
  calc
    ENNReal.ofReal lam * μ (Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos ∪ Ω₂_neg)
      ≤ ENNReal.ofReal lam * (μ Ω₁_pos + μ Ω₁_neg + μ Ω₂_pos + μ Ω₂_neg) := by gcongr
    _ = ENNReal.ofReal lam * μ Ω₁_pos + ENNReal.ofReal lam * μ Ω₁_neg +
          ENNReal.ofReal lam * μ Ω₂_pos + ENNReal.ofReal lam * μ Ω₂_neg := by
        simp only [mul_add]
    _ ≤ ENNReal.ofReal (∫ x, max ((f x).re) 0 ∂μ) +
          ENNReal.ofReal (∫ x, max (-(f x).re) 0 ∂μ) +
          ENNReal.ofReal (∫ x, max ((f x).im) 0 ∂μ) +
          ENNReal.ofReal (∫ x, max (-(f x).im) 0 ∂μ) := by gcongr
    _ = ENNReal.ofReal
          ((∫ x, max ((f x).re) 0 ∂μ + ∫ x, max (-(f x).re) 0 ∂μ) +
            (∫ x, max ((f x).im) 0 ∂μ + ∫ x, max (-(f x).im) 0 ∂μ)) := by
        rw [add_assoc (_ + _), ← ENNReal.ofReal_add hnn₁_pos hnn₁_neg,
            ← ENNReal.ofReal_add hnn₂_pos hnn₂_neg,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (∫ x, (|(f x).re| + |(f x).im|) ∂μ) := by
        have hf₁_int : Integrable (fun x => max ((f x).re) 0 + max (-(f x).re) 0) μ :=
          hf₁_pos.add hf₁_neg
        have hf₂_int : Integrable (fun x => max ((f x).im) 0 + max (-(f x).im) 0) μ :=
          hf₂_pos.add hf₂_neg
        congr 1
        rw [← MeasureTheory.integral_add hf₁_pos hf₁_neg,
            ← MeasureTheory.integral_add hf₂_pos hf₂_neg,
            ← MeasureTheory.integral_add hf₁_int hf₂_int]
        congr 1 with x
        rw [max_pos_add_max_neg_eq_abs, max_pos_add_max_neg_eq_abs]

/-- **Pre-Averaged Four-Quadrant Complex Distribution Bound (`the accompanying exposition` Theorem 1.1, line 72):**
combining active-set measure control `lam * μ(Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos ∪ Ω₂_neg) ≤ S(f)`,
Stampacchia vanishing outside the active union, and complex `L²` contractivity on
`μ_bal = (μ₁_pos - μ₁_neg) + i(μ₂_pos - μ₂_neg)` yields
`ENNReal.ofReal lam * μ {x | lam < N_T f x} ≤ ENNReal.ofReal (2 * S(f))` unconditionally on
any (finite or infinite) measure space `(X, μ)`. -/
theorem four_quadrant_pre_averaged_weak_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {H : Type*} [SeminormedAddCommGroup H]
    (N_T : (X → ℂ) → X → ℝ) (T : (X → ℝ) → X → H)
    {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ} (hlam : 0 < lam)
    {μ₁_pos μ₁_neg μ₂_pos μ₂_neg : X → ℝ}
    (hμ₁_pos_int : Integrable μ₁_pos μ) (hμ₁_neg_int : Integrable μ₁_neg μ)
    (hμ₂_pos_int : Integrable μ₂_pos μ) (hμ₂_neg_int : Integrable μ₂_neg μ)
    (hμ₁_pos : ∀ x, 0 ≤ μ₁_pos x ∧ μ₁_pos x ≤ lam)
    (hμ₁_neg : ∀ x, 0 ≤ μ₁_neg x ∧ μ₁_neg x ≤ lam)
    (hμ₂_pos : ∀ x, 0 ≤ μ₂_pos x ∧ μ₂_pos x ≤ lam)
    (hμ₂_neg : ∀ x, 0 ≤ μ₂_neg x ∧ μ₂_neg x ≤ lam)
    (hmass₁_pos : ∫ x, μ₁_pos x ∂μ ≤ ∫ x, max ((f x).re) 0 ∂μ)
    (hmass₁_neg : ∫ x, μ₁_neg x ∂μ ≤ ∫ x, max (-(f x).re) 0 ∂μ)
    (hmass₂_pos : ∫ x, μ₂_pos x ∂μ ≤ ∫ x, max ((f x).im) 0 ∂μ)
    (hmass₂_neg : ∫ x, μ₂_neg x ∂μ ≤ ∫ x, max (-(f x).im) 0 ∂μ)
    {Ω₁_pos Ω₁_neg Ω₂_pos Ω₂_neg : Set X}
    (hΩ : ENNReal.ofReal lam * μ (Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos ∪ Ω₂_neg) ≤
      ENNReal.ofReal (∫ x, (|(f x).re| + |(f x).im|) ∂μ))
    (houtside : ∀ᵐ x ∂μ, x ∉ (Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos ∪ Ω₂_neg) →
      N_T f x ≤ Real.sqrt (‖T (fun y => μ₁_pos y - μ₁_neg y) x‖ ^ 2 +
        ‖T (fun y => μ₂_pos y - μ₂_neg y) x‖ ^ 2))
    (hT_int : Integrable (fun x => ‖T (fun y => μ₁_pos y - μ₁_neg y) x‖ ^ 2 +
      ‖T (fun y => μ₂_pos y - μ₂_neg y) x‖ ^ 2) μ)
    (hT_l2 : ∫ x, (‖T (fun y => μ₁_pos y - μ₁_neg y) x‖ ^ 2 +
        ‖T (fun y => μ₂_pos y - μ₂_neg y) x‖ ^ 2) ∂μ ≤
      ∫ x, ((μ₁_pos x - μ₁_neg x) ^ 2 + (μ₂_pos x - μ₂_neg x) ^ 2) ∂μ) :
    ENNReal.ofReal lam * μ {x | lam < N_T f x} ≤
      ENNReal.ofReal (2 * ∫ x, (|(f x).re| + |(f x).im|) ∂μ) := by
  let Ω := Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos ∪ Ω₂_neg
  let G : X → ℝ := fun x =>
    ‖T (fun y => μ₁_pos y - μ₁_neg y) x‖ ^ 2 + ‖T (fun y => μ₂_pos y - μ₂_neg y) x‖ ^ 2
  let S : ℝ := ∫ x, (|(f x).re| + |(f x).im|) ∂μ
  have hS_nn : 0 ≤ S := integral_nonneg fun x => by positivity
  have hclamp := (four_quadrant_clamping_integral_le μ hf hμ₁_pos_int hμ₁_neg_int
    hμ₂_pos_int hμ₂_neg_int hμ₁_pos hμ₁_neg hμ₂_pos hμ₂_neg
    hmass₁_pos hmass₁_neg hmass₂_pos hmass₂_neg).2
  have hG_le : ∫ x, G x ∂μ ≤ lam * S := hT_l2.trans hclamp
  have hG_nn : ∀ x, 0 ≤ G x := fun x => by positivity
  let B : Set X := {x | ENNReal.ofReal (lam ^ 2) ≤ ENNReal.ofReal (G x)}
  have hG_meas : AEMeasurable (fun x => ENNReal.ofReal (G x)) μ :=
    hT_int.aemeasurable.ennreal_ofReal
  have hcheb_sq : ENNReal.ofReal (lam ^ 2) * μ B ≤ ENNReal.ofReal (lam * S) := by
    calc
      ENNReal.ofReal (lam ^ 2) * μ B
        ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂μ := mul_meas_ge_le_lintegral₀ hG_meas _
      _ = ENNReal.ofReal (∫ x, G x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hT_int (Eventually.of_forall hG_nn)).symm
      _ ≤ ENNReal.ofReal (lam * S) := ENNReal.ofReal_le_ofReal hG_le
  have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hlam_netop : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcheb : ENNReal.ofReal lam * μ B ≤ ENNReal.ofReal S := by
    have hmul : ENNReal.ofReal lam * (ENNReal.ofReal lam * μ B) ≤
        ENNReal.ofReal lam * ENNReal.ofReal S := by
      calc
        ENNReal.ofReal lam * (ENNReal.ofReal lam * μ B)
          = ENNReal.ofReal (lam ^ 2) * μ B := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hlam.le, sq]
        _ ≤ ENNReal.ofReal (lam * S) := hcheb_sq
        _ = ENNReal.ofReal lam * ENNReal.ofReal S := ENNReal.ofReal_mul hlam.le
    calc
      ENNReal.ofReal lam * μ B
        = ((ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal lam) * (ENNReal.ofReal lam * μ B) := by
            rw [ENNReal.inv_mul_cancel hlam_ne0 hlam_netop, one_mul]
      _ = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * (ENNReal.ofReal lam * μ B)) :=
            mul_assoc _ _ _
      _ ≤ (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * ENNReal.ofReal S) :=
            mul_le_mul_of_nonneg_left hmul zero_le
      _ = ((ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal lam) * ENNReal.ofReal S :=
            (mul_assoc _ _ _).symm
      _ = ENNReal.ofReal S := by
            rw [ENNReal.inv_mul_cancel hlam_ne0 hlam_netop, one_mul]
  let N₀ : Set X := {x | ¬ (x ∉ Ω → N_T f x ≤ Real.sqrt (G x))}
  have hN₀ : μ N₀ = 0 := by
    rwa [ae_iff] at houtside
  have hsub : {x | lam < N_T f x} ⊆ (Ω ∪ B) ∪ N₀ := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl (Or.inl hxΩ)
    · by_cases hxN : x ∈ N₀
      · exact Or.inr hxN
      · have hxN' : x ∉ Ω → N_T f x ≤ Real.sqrt (G x) := not_not.mp hxN
        have hle_sqrt : N_T f x ≤ Real.sqrt (G x) := hxN' hxΩ
        have hlt_sqrt : lam < Real.sqrt (G x) := lt_of_lt_of_le hx hle_sqrt
        have hsq_lt : lam ^ 2 < G x := by
          have hmul_lt : lam ^ 2 < Real.sqrt (G x) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (G x)]
          rwa [Real.sq_sqrt (hG_nn x)] at hmul_lt
        exact Or.inl (Or.inr (ENNReal.ofReal_le_ofReal hsq_lt.le))
  have hmeas_le : μ {x | lam < N_T f x} ≤ μ Ω + μ B := by
    calc
      μ {x | lam < N_T f x}
        ≤ μ ((Ω ∪ B) ∪ N₀) := measure_mono hsub
      _ ≤ μ (Ω ∪ B) + μ N₀ := measure_union_le _ _
      _ = μ (Ω ∪ B) := by rw [hN₀, add_zero]
      _ ≤ μ Ω + μ B := measure_union_le _ _
  calc
    ENNReal.ofReal lam * μ {x | lam < N_T f x}
      ≤ ENNReal.ofReal lam * (μ Ω + μ B) := by gcongr
    _ = ENNReal.ofReal lam * μ Ω + ENNReal.ofReal lam * μ B := mul_add _ _ _
    _ ≤ ENNReal.ofReal S + ENNReal.ofReal S := add_le_add hΩ hcheb
    _ = ENNReal.ofReal (2 * S) := by
        rw [← ENNReal.ofReal_add hS_nn hS_nn]
        ring_nf

/-- Pre-averaged `2 * √2` weak-`(1, 1)` corollary directly from `2 * S(f) ≤ 2 * √2 * ‖f‖₁`
(`the accompanying exposition` line 72, prior to `U(1)` phase averaging). -/
theorem pre_averaged_two_sqrt_two_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N_T : (X → ℂ) → X → ℝ) {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ}
    (hbound : ENNReal.ofReal lam * μ {x | lam < N_T f x} ≤
      ENNReal.ofReal (2 * ∫ x, (|(f x).re| + |(f x).im|) ∂μ)) :
    ENNReal.ofReal lam * μ {x | lam < N_T f x} ≤
      ENNReal.ofReal (2 * Real.sqrt 2) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hf_re : Integrable (fun x => |(f x).re|) μ := (Complex.reCLM.integrable_comp hf).abs
  have hf_im : Integrable (fun x => |(f x).im|) μ := (Complex.imCLM.integrable_comp hf).abs
  have hS_le : 2 * ∫ x, (|(f x).re| + |(f x).im|) ∂μ ≤
      (2 * Real.sqrt 2) * ∫ x, ‖f x‖ ∂μ := by
    have hint : ∫ x, (|(f x).re| + |(f x).im|) ∂μ ≤
        ∫ x, Real.sqrt 2 * ‖f x‖ ∂μ :=
      integral_mono (hf_re.add hf_im) (hf.norm.const_mul _) fun x =>
        abs_re_add_abs_im_le_sqrt_two_mul_norm (f x)
    rw [MeasureTheory.integral_const_mul] at hint
    linarith
  calc
    ENNReal.ofReal lam * μ {x | lam < N_T f x}
      ≤ ENNReal.ofReal (2 * ∫ x, (|(f x).re| + |(f x).im|) ∂μ) := hbound
    _ ≤ ENNReal.ofReal ((2 * Real.sqrt 2) * ∫ x, ‖f x‖ ∂μ) := ENNReal.ofReal_le_ofReal hS_le
    _ = ENNReal.ofReal (2 * Real.sqrt 2) * ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (2 * Real.sqrt 2) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
        rw [ofReal_integral_norm_eq_lintegral_eNorm μ hf]

/-! ## 3. Universal `8 / π` Complex Weak-`(1, 1)` Upgrade (`the accompanying exposition` Theorem 1.1(1)–(2)) -/

/-- An integrable complex function vanishes `μ`-a.e. outside a measurable `σ`-finite carrier,
allowing Fubini–Tonelli phase averaging on arbitrary (not necessarily `σ`-finite) measure spaces. -/
private lemma exists_sigmaFinite_carrier_of_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Integrable f μ) :
    ∃ (S : Set X), MeasurableSet S ∧ SigmaFinite (μ.restrict S) ∧ (∀ᵐ x ∂μ, x ∉ S → f x = 0) := by
  let f₀ : X → ℂ := hf.1.mk f
  let S : Set X := {x | 0 < ‖f₀ x‖ₑ}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const hf.1.stronglyMeasurable_mk.eNorm
  have h_lint : ∫⁻ x, ‖f₀ x‖ₑ ∂μ < ⊤ := by
    have hae : (fun x => ‖f₀ x‖ₑ) =ᵐ[μ] (fun x => ‖f x‖ₑ) :=
      hf.1.ae_eq_mk.symm.fun_comp (fun z => ‖z‖ₑ)
    rw [lintegral_congr_ae hae]
    exact hf.2
  have hσ : SigmaFinite (μ.restrict S) := by
    refine ⟨⟨{
      set := fun n : ℕ => {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖f₀ x‖ₑ} ∪ Sᶜ
      set_mem := fun _ => trivial
      finite := fun n => by
        rw [Measure.restrict_apply' hS_meas]
        have hsub : ({x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖f₀ x‖ₑ} ∪ Sᶜ) ∩ S ⊆
            {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖f₀ x‖ₑ} := by
          rintro x ⟨hx1 | hx2, hxS⟩
          · exact hx1
          · exact (hx2 hxS).elim
        refine lt_of_le_of_lt (measure_mono hsub) ?_
        let c : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
        have hc0 : c ≠ 0 := by
          simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
          positivity
        have hmul : c * μ {x | c ≤ ‖f₀ x‖ₑ} < ⊤ :=
          lt_of_le_of_lt
            (mul_meas_ge_le_lintegral₀ hf.1.stronglyMeasurable_mk.eNorm.aemeasurable c) h_lint
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top hc0] at hmul
        exact lt_irrefl _ hmul
      spanning := by
        ext x
        simp only [mem_iUnion, mem_union, mem_ofPred, mem_compl_iff, mem_univ, iff_true]
        by_cases hxS : x ∈ S
        · have hxS' : f₀ x ≠ 0 := eNorm_pos.mp hxS
          have hpos : 0 < ‖f₀ x‖ := norm_pos_iff.mpr hxS'
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖f₀ x‖)
          refine ⟨n, Or.inl ?_⟩
          rw [← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          have hn1 : 1 / ‖f₀ x‖ < (n : ℝ) + 1 := by linarith
          rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hpos]
          exact hn1.le
        · exact ⟨0, Or.inr hxS⟩
    }⟩⟩
  refine ⟨S, hS_meas, hσ, ?_⟩
  filter_upwards [hf.1.ae_eq_mk] with x hx hxS
  rw [hx]
  have hxS' : ¬ 0 < ‖f₀ x‖ₑ := hxS
  rw [not_lt, nonpos_iff_eq_zero, eNorm_eq_zero] at hxS'
  exact hxS'

/-- **Fubini–Tonelli `U(1)` Phase-Averaging Identity on `L¹(X, μ; ℂ)` (`the accompanying exposition` line 73):**
for any measure space `(X, μ)` and any `f ∈ L¹(X, μ; ℂ)`,
`θ ↦ ∫ x, (|Re(e^{iθ} f(x))| + |Im(e^{iθ} f(x))|) ∂μ` is interval-integrable on `[0, 2π]` with
`∫₀^{2π} S(e^{iθ} f) dθ = 8 * ∫ x, ‖f x‖ ∂μ`. -/
theorem fubini_integral_phase_l1_eq_eight_mul_integral_norm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Integrable f μ) :
    IntervalIntegrable
      (fun θ : ℝ => ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
        |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ)
      volume (0 : ℝ) (2 * Real.pi) ∧
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
        |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ) =
      8 * ∫ x, ‖f x‖ ∂μ := by
  obtain ⟨S, hS_meas, hS_sigma, hS_zero⟩ := exists_sigmaFinite_carrier_of_integrable μ hf
  have : SigmaFinite (μ.restrict S) := hS_sigma
  let ν : Measure ℝ := volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))
  let op : ℂ → ℂ → ℝ := fun w ζ => |(w * ζ).re| + |(w * ζ).im|
  have hop_cont : Continuous op.uncurry := by
    change Continuous (fun p : ℂ × ℂ => |(p.1 * p.2).re| + |(p.1 * p.2).im|)
    fun_prop
  have hop_norm : ∃ C : ℝ, ∀ w ζ : ℂ, ‖op w ζ‖ ≤ C * ‖w‖ * ‖ζ‖ := by
    refine ⟨2, fun w ζ => ?_⟩
    simp only [op, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    have h1 : |(w * ζ).re| ≤ ‖w * ζ‖ := Complex.abs_re_le_norm (w * ζ)
    have h2 : |(w * ζ).im| ≤ ‖w * ζ‖ := Complex.abs_im_le_norm (w * ζ)
    rw [norm_mul] at h1 h2
    linarith
  have hexp_int : Integrable (fun θ : ℝ => Complex.exp (θ * Complex.I)) ν := by
    have hcont : Continuous (fun θ : ℝ => Complex.exp (θ * Complex.I)) := by fun_prop
    exact hcont.integrableOn_Ioc.mono_set (by rw [uIoc_of_le (by positivity)])
  have hf_S : Integrable f (μ.restrict S) := hf.integrableOn
  have hprod : Integrable
      (Function.uncurry fun (θ : ℝ) (x : X) => op (Complex.exp (θ * Complex.I)) (f x))
      (ν.prod (μ.restrict S)) :=
    hexp_int.op_fst_snd hop_cont hop_norm hf_S
  have hrestrict_eq : ∀ θ : ℝ,
      ∫ x, op (Complex.exp (θ * Complex.I)) (f x) ∂μ =
      ∫ x, op (Complex.exp (θ * Complex.I)) (f x) ∂(μ.restrict S) := by
    intro θ
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hS_zero] with x hx hxS
    simp [op, hx hxS]
  have hnorm_restrict : ∫ x, ‖f x‖ ∂μ = ∫ x, ‖f x‖ ∂(μ.restrict S) := by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hS_zero] with x hx hxS
    simp [hx hxS]
  have hint_θ : IntervalIntegrable
      (fun θ : ℝ => ∫ x, op (Complex.exp (θ * Complex.I)) (f x) ∂μ)
      volume (0 : ℝ) (2 * Real.pi) := by
    rw [intervalIntegrable_iff, IntegrableOn]
    have hcongr : (fun θ : ℝ => ∫ x, op (Complex.exp (θ * Complex.I)) (f x) ∂μ) =
        fun θ : ℝ => ∫ x, op (Complex.exp (θ * Complex.I)) (f x) ∂(μ.restrict S) := by
      ext θ
      exact hrestrict_eq θ
    rw [hcongr]
    exact hprod.integral_prod_left
  refine ⟨hint_θ, ?_⟩
  change ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∫ x, op (Complex.exp (θ * Complex.I)) (f x) ∂μ) = 8 * ∫ x, ‖f x‖ ∂μ
  simp_rw [hrestrict_eq]
  rw [MeasureTheory.intervalIntegral_integral_swap hprod]
  simp_rw [op, integral_abs_re_add_abs_im_exp_mul_I]
  rw [MeasureTheory.integral_const_mul, ← hnorm_restrict]

/-- Normalized `(1 / (2 * π))` Fubini phase-averaging identity on `L¹(X, μ; ℂ)`:
`(1 / (2 * π)) * ∫₀^{2π} S(e^{iθ} f) dθ = (4 / π) * ∫ x, ‖f x‖ ∂μ`. -/
theorem fubini_phase_average_complex_l1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Integrable f μ) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
        |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ) =
      (4 / Real.pi) * ∫ x, ‖f x‖ ∂μ := by
  rw [(fubini_integral_phase_l1_eq_eight_mul_integral_norm μ hf).2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Real-Valued `.toReal` `8 / π` Phase-Averaging Bound (`the accompanying exposition` Theorem 1.1, line 73):**
for any complex modulus `N_T : (X → ℂ) → X → ℝ` that is `μ`-a.e. invariant under `U(1)` phase
rotation `f ↦ e^{iθ} f` and obeys the four-quadrant `.toReal` bound on every `e^{iθ} f`,
`lam * (μ {x | lam < N_T f x}).toReal ≤ (8 / π) * ∫ x, ‖f x‖ ∂μ`. -/
theorem complex_eight_over_pi_toReal_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N_T : (X → ℂ) → X → ℝ) {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ}
    (hphase : ∀ θ : ℝ, ∀ᵐ x ∂μ,
      N_T (fun y => Complex.exp (θ * Complex.I) * f y) x = N_T f x)
    (hquad : ∀ θ : ℝ,
      lam * (μ {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x}).toReal ≤
        2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ) :
    lam * (μ {x | lam < N_T f x}).toReal ≤ (8 / Real.pi) * ∫ x, ‖f x‖ ∂μ := by
  have hmeas_eq : ∀ θ : ℝ,
      μ {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x} =
        μ {x | lam < N_T f x} := by
    intro θ
    refine measure_congr ?_
    filter_upwards [hphase θ] with x hx
    simp [hx]
  have hquad' : ∀ θ : ℝ,
      lam * (μ {x | lam < N_T f x}).toReal ≤
        2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ := by
    intro θ
    simpa only [hmeas_eq θ] using hquad θ
  obtain ⟨hint_S, hval_S⟩ := fubini_integral_phase_l1_eq_eight_mul_integral_norm μ hf
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint_const : IntervalIntegrable
      (fun _ : ℝ => lam * (μ {x | lam < N_T f x}).toReal) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint_rhs : IntervalIntegrable
      (fun θ : ℝ => 2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
        |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ) volume 0 (2 * Real.pi) :=
    hint_S.const_mul 2
  have hint_ineq := intervalIntegral.integral_mono_on hle hint_const hint_rhs
    (fun θ _ => hquad' θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, hval_S] at hint_ineq
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  rw [← le_div_iff₀' hpi_pos] at hint_ineq
  calc
    lam * (μ {x | lam < N_T f x}).toReal
      ≤ (2 * (8 * ∫ x, ‖f x‖ ∂μ)) / (2 * Real.pi) := hint_ineq
    _ = (8 / Real.pi) * ∫ x, ‖f x‖ ∂μ := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp

/-- Pointwise phase-invariance specialization of `complex_eight_over_pi_toReal_ae`. -/
theorem complex_eight_over_pi_toReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N_T : (X → ℂ) → X → ℝ) {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ}
    (hphase : ∀ (θ : ℝ) (x : X),
      N_T (fun y => Complex.exp (θ * Complex.I) * f y) x = N_T f x)
    (hquad : ∀ θ : ℝ,
      lam * (μ {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x}).toReal ≤
        2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ) :
    lam * (μ {x | lam < N_T f x}).toReal ≤ (8 / Real.pi) * ∫ x, ‖f x‖ ∂μ :=
  complex_eight_over_pi_toReal_ae μ N_T hf (fun θ => Eventually.of_forall (hphase θ)) hquad

/-- Upgrading the `.toReal` `8 / π` bound to `ENNReal` whenever `μ {x | lam < N_T f x} ≠ ⊤`
(automatic on all finite/probability spaces AND whenever the `ENNReal` four-quadrant bound holds). -/
theorem complex_eight_over_pi_ennreal_of_ne_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N_T : (X → ℂ) → X → ℝ) {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ} (hlam : 0 < lam)
    (hfin : μ {x | lam < N_T f x} ≠ ⊤)
    (hphase : ∀ (θ : ℝ) (x : X),
      N_T (fun y => Complex.exp (θ * Complex.I) * f y) x = N_T f x)
    (hquad : ∀ θ : ℝ,
      lam * (μ {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x}).toReal ≤
        2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ) :
    ENNReal.ofReal lam * μ {x | lam < N_T f x} ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hreal := complex_eight_over_pi_toReal μ N_T hf hphase hquad
  calc
    ENNReal.ofReal lam * μ {x | lam < N_T f x}
      = ENNReal.ofReal lam * ENNReal.ofReal (μ {x | lam < N_T f x}).toReal := by
          rw [ENNReal.ofReal_toReal hfin]
    _ = ENNReal.ofReal (lam * (μ {x | lam < N_T f x}).toReal) :=
          (ENNReal.ofReal_mul hlam.le).symm
    _ ≤ ENNReal.ofReal ((8 / Real.pi) * ∫ x, ‖f x‖ ∂μ) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (8 / Real.pi) * ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) :=
          ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
          rw [ofReal_integral_norm_eq_lintegral_eNorm μ hf]

/-- Finite-measure specialization of `complex_eight_over_pi_ennreal_of_ne_top` (covering Gaussian
space `(ℝⁿ, γ_n)`, spheres `S^{n-1}`, and infinite-dimensional Wiener space `(ℝ^ℕ, γ_∞)` directly
from the `.toReal` four-quadrant inequality). -/
theorem complex_eight_over_pi_finiteMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (N_T : (X → ℂ) → X → ℝ) {f : X → ℂ} (hf : Integrable f μ)
    {lam : ℝ} (hlam : 0 < lam)
    (hphase : ∀ (θ : ℝ) (x : X),
      N_T (fun y => Complex.exp (θ * Complex.I) * f y) x = N_T f x)
    (hquad : ∀ θ : ℝ,
      lam * (μ {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x}).toReal ≤
        2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ) :
    ENNReal.ofReal lam * μ {x | lam < N_T f x} ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂μ :=
  complex_eight_over_pi_ennreal_of_ne_top μ N_T hf hlam (measure_ne_top μ _) hphase hquad

/-- **Universal `8 / π` Complex Weak-`(1, 1)` Distribution Upgrade (`the accompanying exposition` Theorem 1.1(1)–(2),
eqs. `(1.1)`–`(1.2)`):**
valid on **every** measure space `(X, μ)` (`μ(X) ∈ (0, ∞]`, including infinite-volume weighted
manifolds and constant-drift spaces `(ℝⁿ, e^{2 v · x} dx)`), combining `U(1)` phase invariance with
the `ENNReal` four-quadrant bound `ENNReal.ofReal lam * μ {lam < N_T(e^{iθ} f)} ≤ ENNReal.ofReal (2 * S(e^{iθ} f))`
established in `four_quadrant_pre_averaged_weak_bound`. -/
theorem complex_eight_over_pi_upgrade {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N_T : (X → ℂ) → X → ℝ) {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ} (hlam : 0 < lam)
    (hphase : ∀ (θ : ℝ) (x : X),
      N_T (fun y => Complex.exp (θ * Complex.I) * f y) x = N_T f x)
    (hquad : ∀ θ : ℝ,
      ENNReal.ofReal lam *
          μ {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x} ≤
        ENNReal.ofReal (2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ)) :
    ENNReal.ofReal lam * μ {x | lam < N_T f x} ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hfin : μ {x | lam < N_T f x} ≠ ⊤ := by
    have h0 := hquad 0
    have heq : {x | lam < N_T (fun y => Complex.exp ((0 : ℝ) * Complex.I) * f y) x} =
        {x | lam < N_T f x} := by
      ext x
      simp
    rw [heq] at h0
    have hlt_top : ENNReal.ofReal lam * μ {x | lam < N_T f x} < ⊤ :=
      lt_of_le_of_lt h0 ENNReal.ofReal_lt_top
    have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
    intro htop
    rw [htop, ENNReal.mul_top hlam_ne0] at hlt_top
    exact lt_irrefl _ hlt_top
  refine complex_eight_over_pi_ennreal_of_ne_top μ N_T hf hlam hfin hphase (fun θ => ?_)
  have hθ := hquad θ
  have hS_nn : 0 ≤ 2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
      |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ :=
    mul_nonneg (by norm_num) (integral_nonneg fun x => by positivity)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hθ
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le, ENNReal.toReal_ofReal hS_nn] at htr

/-- **Universal `8 / π` Complex `weakL1` Quasinorm Upgrade (`the accompanying exposition` Theorem 1.1(1)–(2)):**
`weakL1 μ (fun x => ENNReal.ofReal (N_T f x)) ≤ ENNReal.ofReal (8 / π) * ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
theorem complex_eight_over_pi_weakL1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N_T : (X → ℂ) → X → ℝ) {f : X → ℂ} (hf : Integrable f μ)
    (hphase : ∀ (θ : ℝ) (x : X),
      N_T (fun y => Complex.exp (θ * Complex.I) * f y) x = N_T f x)
    (hquad : ∀ (lam : ℝ), 0 < lam → ∀ θ : ℝ,
      ENNReal.ofReal lam *
          μ {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x} ≤
        ENNReal.ofReal (2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ)) :
    weakL1 μ (fun x => ENNReal.ofReal (N_T f x)) ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rw [weakL1_le_iff_hasWeakOneOneBound]
  intro lam hlam
  have hset : {x | ENNReal.ofReal lam < ENNReal.ofReal (N_T f x)} =
      {x | lam < N_T f x} := by
    ext x
    simp [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le]
  rw [hset]
  exact complex_eight_over_pi_upgrade μ N_T hf hlam hphase (hquad lam hlam)

/-- **Order-1 Bakry–Émery Complex Riesz Transform Specialization (`the accompanying exposition` Theorem 1.1(1), eq. `(1.1)`):**
for any real-linear Hilbert-bundle operator `R_ϕ : (X → ℝ) → X → H` extended complex-linearly with
modulus `|R_ϕ f(x)|_{H ⊗ ℂ} = √(‖R_ϕ(Re f)(x)‖² + ‖R_ϕ(Im f)(x)‖²)`, Hermitian cross-term cancellation
automatically enforces `U(1)` phase invariance and upgrades the four-quadrant bound to `8 / π`. -/
theorem riesz_order1_complex_eight_over_pi {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R_phi : (X → ℝ) → X → H)
    (hlin_sub : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      R_phi (fun y => a * g₁ y - b * g₂ y) x = a • R_phi g₁ x - b • R_phi g₂ x)
    (hlin_add : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      R_phi (fun y => a * g₁ y + b * g₂ y) x = a • R_phi g₁ x + b • R_phi g₂ x)
    {f : X → ℂ} (hf : Integrable f μ)
    (hquad : ∀ (lam : ℝ), 0 < lam → ∀ θ : ℝ,
      ENNReal.ofReal lam *
          μ {x | lam < Real.sqrt
            (‖R_phi (fun y => (Complex.exp (θ * Complex.I) * f y).re) x‖ ^ 2 +
             ‖R_phi (fun y => (Complex.exp (θ * Complex.I) * f y).im) x‖ ^ 2)} ≤
        ENNReal.ofReal (2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ)) :
    weakL1 μ (fun x => ENNReal.ofReal (Real.sqrt
        (‖R_phi (fun y => (f y).re) x‖ ^ 2 + ‖R_phi (fun y => (f y).im) x‖ ^ 2))) ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let N_R : (X → ℂ) → X → ℝ := fun g x =>
    Real.sqrt (‖R_phi (fun y => (g y).re) x‖ ^ 2 + ‖R_phi (fun y => (g y).im) x‖ ^ 2)
  refine complex_eight_over_pi_weakL1 μ N_R hf (fun θ x => ?_) hquad
  dsimp only [N_R]
  have hre : (fun y => (Complex.exp (θ * Complex.I) * f y).re) =
      fun y => Real.cos θ * (f y).re - Real.sin θ * (f y).im := by
    ext y
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have him : (fun y => (Complex.exp (θ * Complex.I) * f y).im) =
      fun y => Real.sin θ * (f y).re + Real.cos θ * (f y).im := by
    ext y
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hre, him, hlin_sub, hlin_add]
  exact phase_rotation_sqrt_norm_sq_add_eq _ _ θ

/-- **Order-2 Joint Bakry–Émery Hessian-Gradient Complex Specialization (`the accompanying exposition` Theorem 1.1(2),
eq. `(1.2)`):**
for real-linear Hessian/gradient bundle operators `H_ϕ : (X → ℝ) → X → H₁` and
`G_ϕ : (X → ℝ) → X → H₂` with curvature lower bound `c ≥ 0`, both the pure complex Hessian modulus
`|H_ϕ f(x)|_{HS(ℂ)}` and the joint modulus `J_{ϕ, c} f(x)` satisfy the `8 / π` weak-`(1, 1)` bound:
`μ {|H_ϕ f| > lam} ≤ μ {J_{ϕ, c} f > lam} ≤ (8 / (π lam)) * ‖f‖₁`. -/
theorem joint_hessian_grad_order2_complex_eight_over_pi {X : Type*} [MeasurableSpace X]
    (μ : Measure X)
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (H_phi : (X → ℝ) → X → H₁) (G_phi : (X → ℝ) → X → H₂)
    {c : ℝ} (hc : 0 ≤ c)
    (hH_sub : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      H_phi (fun y => a * g₁ y - b * g₂ y) x = a • H_phi g₁ x - b • H_phi g₂ x)
    (hH_add : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      H_phi (fun y => a * g₁ y + b * g₂ y) x = a • H_phi g₁ x + b • H_phi g₂ x)
    (hG_sub : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      G_phi (fun y => a * g₁ y - b * g₂ y) x = a • G_phi g₁ x - b • G_phi g₂ x)
    (hG_add : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      G_phi (fun y => a * g₁ y + b * g₂ y) x = a • G_phi g₁ x + b • G_phi g₂ x)
    {f : X → ℂ} (hf : Integrable f μ) {lam : ℝ} (hlam : 0 < lam)
    (hquad : ∀ θ : ℝ,
      ENNReal.ofReal lam *
          μ {x | lam < Real.sqrt
            (‖H_phi (fun y => (Complex.exp (θ * Complex.I) * f y).re) x‖ ^ 2 +
             ‖H_phi (fun y => (Complex.exp (θ * Complex.I) * f y).im) x‖ ^ 2 +
             c * ‖G_phi (fun y => (Complex.exp (θ * Complex.I) * f y).re) x‖ ^ 2 +
             c * ‖G_phi (fun y => (Complex.exp (θ * Complex.I) * f y).im) x‖ ^ 2)} ≤
        ENNReal.ofReal (2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂μ)) :
    ENNReal.ofReal lam *
        μ {x | lam < Real.sqrt (‖H_phi (fun y => (f y).re) x‖ ^ 2 +
          ‖H_phi (fun y => (f y).im) x‖ ^ 2)} ≤
      ENNReal.ofReal lam *
        μ {x | lam < Real.sqrt (‖H_phi (fun y => (f y).re) x‖ ^ 2 +
          ‖H_phi (fun y => (f y).im) x‖ ^ 2 +
          c * ‖G_phi (fun y => (f y).re) x‖ ^ 2 +
          c * ‖G_phi (fun y => (f y).im) x‖ ^ 2)} ∧
    ENNReal.ofReal lam *
        μ {x | lam < Real.sqrt (‖H_phi (fun y => (f y).re) x‖ ^ 2 +
          ‖H_phi (fun y => (f y).im) x‖ ^ 2 +
          c * ‖G_phi (fun y => (f y).re) x‖ ^ 2 +
          c * ‖G_phi (fun y => (f y).im) x‖ ^ 2)} ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let J_mod : (X → ℂ) → X → ℝ := fun g x =>
    Real.sqrt
      (‖H_phi (fun y => (g y).re) x‖ ^ 2 + ‖H_phi (fun y => (g y).im) x‖ ^ 2 +
       c * ‖G_phi (fun y => (g y).re) x‖ ^ 2 + c * ‖G_phi (fun y => (g y).im) x‖ ^ 2)
  constructor
  · refine mul_le_mul_of_nonneg_left (measure_mono fun x hx => ?_) zero_le
    refine lt_of_lt_of_le hx (Real.sqrt_le_sqrt ?_)
    have : 0 ≤ c * ‖G_phi (fun y => (f y).re) x‖ ^ 2 +
        c * ‖G_phi (fun y => (f y).im) x‖ ^ 2 := by positivity
    linarith
  · refine complex_eight_over_pi_upgrade μ J_mod hf hlam (fun θ x => ?_) hquad
    dsimp only [J_mod]
    have hre : (fun y => (Complex.exp (θ * Complex.I) * f y).re) =
        fun y => Real.cos θ * (f y).re - Real.sin θ * (f y).im := by
      ext y
      rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have him : (fun y => (Complex.exp (θ * Complex.I) * f y).im) =
        fun y => Real.sin θ * (f y).re + Real.cos θ * (f y).im := by
      ext y
      rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    rw [hre, him, hH_sub, hH_add, hG_sub, hG_add]
    exact phase_rotation_joint_hessian_grad_norm_eq _ _ _ _ c θ

/-! ## 4. Mean-Sensitive Probability-Space Refinement (`the accompanying exposition` Theorem 1.1(3)) -/

/-- When `lam > ∫ x, |f x| ∂μ`, the mean satisfies `|∫ f ∂μ| ≤ ∫ |f| ∂μ < lam` and `0 < lam`
(`the accompanying exposition` line 47 & `the accompanying exposition` Remark C1.2). -/
theorem abs_integral_lt_of_integral_abs_lt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} {lam : ℝ} (hlam : (∫ x, |f x| ∂μ) < lam) :
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ ∧ |∫ x, f x ∂μ| < lam ∧ 0 < lam := by
  have h1 : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have hnn : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun x => abs_nonneg _
  exact ⟨h1, h1.trans_lt hlam, lt_of_le_of_lt hnn hlam⟩

/-- **Mean-Conserving Partial-Balayage Variance Identity & Clamping Bound (`the accompanying exposition` Theorem 1.1(3),
lines 50 & 74):**
on any probability space `(X, μ)`, if `0 ≤ μ_pos, μ_neg ≤ lam` satisfy exact mass conservation
`∫ μ_pos ∂μ = ∫ f⁺ ∂μ` and `∫ μ_neg ∂μ = ∫ f⁻ ∂μ`, then `∫ (μ_pos - μ_neg) ∂μ = ∫ f ∂μ` and
`∫ ((μ_pos - μ_neg) - ∫ (μ_pos - μ_neg))² ∂μ = ∫ (μ_pos - μ_neg)² ∂μ - (∫ f ∂μ)² ≤ lam * ∫ |f| ∂μ - (∫ f ∂μ)²`. -/
theorem mean_sensitive_balayage_variance_eq_and_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    {f μ_pos μ_neg : X → ℝ} (hf : Integrable f μ)
    (hμ_pos_int : Integrable μ_pos μ) (hμ_neg_int : Integrable μ_neg μ)
    {lam : ℝ}
    (hμ_pos : ∀ x, 0 ≤ μ_pos x ∧ μ_pos x ≤ lam)
    (hμ_neg : ∀ x, 0 ≤ μ_neg x ∧ μ_neg x ≤ lam)
    (hmass_pos : ∫ x, μ_pos x ∂μ = ∫ x, max (f x) 0 ∂μ)
    (hmass_neg : ∫ x, μ_neg x ∂μ = ∫ x, max (-f x) 0 ∂μ) :
    ∫ x, (μ_pos x - μ_neg x) ∂μ = ∫ x, f x ∂μ ∧
    ∫ x, ((μ_pos x - μ_neg x) - ∫ y, (μ_pos y - μ_neg y) ∂μ) ^ 2 ∂μ =
      (∫ x, (μ_pos x - μ_neg x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 ∧
    (∫ x, (μ_pos x - μ_neg x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 ≤
      lam * (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu : (univ : Set X) = ∅ := by ext x; exact (h.false x).elim
    have h0 : μ univ = 0 := by simp [hu]
    exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨x₀⟩ := hX
  have hlam0 : 0 ≤ lam := (hμ_pos x₀).1.trans (hμ_pos x₀).2
  have hf_pos : Integrable (fun x => max (f x) 0) μ := hf.pos_part
  have hf_neg : Integrable (fun x => max (-f x) 0) μ := hf.neg.pos_part
  have hmean : ∫ x, (μ_pos x - μ_neg x) ∂μ = ∫ x, f x ∂μ := by
    rw [MeasureTheory.integral_sub hμ_pos_int hμ_neg_int, hmass_pos, hmass_neg,
        ← MeasureTheory.integral_sub hf_pos hf_neg]
    congr 1 with x
    exact max_pos_sub_max_neg_eq_self (f x)
  let g : X → ℝ := fun x => μ_pos x - μ_neg x
  have hg_int : Integrable g μ := hμ_pos_int.sub hμ_neg_int
  have hpt_clamp : ∀ x, g x ^ 2 ≤ lam * (μ_pos x + μ_neg x) := by
    intro x
    simpa [g, sq_abs] using clamped_diff_sq_le (hμ_pos x).1 (hμ_pos x).2 (hμ_neg x).1 (hμ_neg x).2
  have hg_sq_int : Integrable (fun x => g x ^ 2) μ := by
    refine ((hμ_pos_int.add hμ_neg_int).const_mul lam).mono' (hg_int.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_clamp x
  let m : ℝ := ∫ y, g y ∂μ
  have hvar : ∫ x, (g x - m) ^ 2 ∂μ = (∫ x, g x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
    have hexp : (fun x => (g x - m) ^ 2) = fun x => (g x ^ 2 - 2 * m * g x) + m ^ 2 := by
      ext x; ring
    have h2mg_int : Integrable (fun x => 2 * m * g x) μ := hg_int.const_mul (2 * m)
    have hdiff_int : Integrable (fun x => g x ^ 2 - 2 * m * g x) μ := hg_sq_int.sub h2mg_int
    have hm2_int : Integrable (fun _ : X => m ^ 2) μ := integrable_const (m ^ 2)
    rw [hexp, MeasureTheory.integral_add hdiff_int hm2_int,
        MeasureTheory.integral_sub hg_sq_int h2mg_int,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
    simp only [probReal_univ, one_smul]
    have hm_eq : m = ∫ x, f x ∂μ := hmean
    rw [show ∫ x, g x ∂μ = m from rfl, hm_eq]
    ring
  have hg_sq_le : ∫ x, g x ^ 2 ∂μ ≤ lam * ∫ x, |f x| ∂μ := by
    calc
      ∫ x, g x ^ 2 ∂μ
        ≤ ∫ x, lam * (μ_pos x + μ_neg x) ∂μ :=
          integral_mono hg_sq_int ((hμ_pos_int.add hμ_neg_int).const_mul lam) hpt_clamp
      _ = lam * (∫ x, μ_pos x ∂μ + ∫ x, μ_neg x ∂μ) := by
          rw [MeasureTheory.integral_const_mul,
              MeasureTheory.integral_add hμ_pos_int hμ_neg_int]
      _ = lam * (∫ x, max (f x) 0 ∂μ + ∫ x, max (-f x) 0 ∂μ) := by rw [hmass_pos, hmass_neg]
      _ = lam * ∫ x, |f x| ∂μ := by
          rw [← MeasureTheory.integral_add hf_pos hf_neg]
          congr 2 with x
          exact max_pos_add_max_neg_eq_abs (f x)
  exact ⟨hmean, hvar, sub_le_sub_right hg_sq_le _⟩

/-- **Mean-Sensitive Probability-Space Weak-`(1, 1)` Refinement (`the accompanying exposition` Theorem 1.1(3),
lines 50, 67, & 74):**
on any probability space `(X, μ)`, for real-valued `f ∈ L¹(X, μ; ℝ)` and threshold
`lam > ∫ x, |f x| ∂μ`, mass-conserving partial balayage coupled with `L²` contractivity modulo
constants (`∫ ‖T g‖² ≤ ∫ (g - ∫ g)²`) yields
`lam * (μ {x | lam < ‖T f x‖}).toReal ≤ 2 * (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 / lam`. -/
theorem mean_sensitive_probability_weak_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    {H : Type*} [SeminormedAddCommGroup H]
    (T : (X → ℝ) → X → H)
    {f μ_pos μ_neg : X → ℝ} (hf : Integrable f μ)
    (hμ_pos_int : Integrable μ_pos μ) (hμ_neg_int : Integrable μ_neg μ)
    {lam : ℝ} (hlam_gt : (∫ x, |f x| ∂μ) < lam)
    (hμ_pos : ∀ x, 0 ≤ μ_pos x ∧ μ_pos x ≤ lam)
    (hμ_neg : ∀ x, 0 ≤ μ_neg x ∧ μ_neg x ≤ lam)
    (hmass_pos : ∫ x, μ_pos x ∂μ = ∫ x, max (f x) 0 ∂μ)
    (hmass_neg : ∫ x, μ_neg x ∂μ = ∫ x, max (-f x) 0 ∂μ)
    {Ω : Set X}
    (hΩ : ENNReal.ofReal lam * μ Ω ≤ ENNReal.ofReal (∫ x, |f x| ∂μ))
    (houtside : ∀ᵐ x ∂μ, x ∉ Ω → ‖T f x‖ ≤ ‖T (fun y => μ_pos y - μ_neg y) x‖)
    (hT_int : Integrable (fun x => ‖T (fun y => μ_pos y - μ_neg y) x‖ ^ 2) μ)
    (hT_proj : ∫ x, ‖T (fun y => μ_pos y - μ_neg y) x‖ ^ 2 ∂μ ≤
      ∫ x, ((μ_pos x - μ_neg x) - ∫ y, (μ_pos y - μ_neg y) ∂μ) ^ 2 ∂μ) :
    lam * (μ {x | lam < ‖T f x‖}).toReal ≤
      2 * (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 / lam := by
  have hlam : 0 < lam := (abs_integral_lt_of_integral_abs_lt μ hlam_gt).2.2
  have hl1_nn : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun x => abs_nonneg _
  obtain ⟨_, hvar_eq, hvar_le⟩ := mean_sensitive_balayage_variance_eq_and_le μ hf
    hμ_pos_int hμ_neg_int hμ_pos hμ_neg hmass_pos hmass_neg
  have hΩ_real : lam * (μ Ω).toReal ≤ ∫ x, |f x| ∂μ := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΩ
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le, ENNReal.toReal_ofReal hl1_nn] at htr
  let G : X → ℝ := fun x => ‖T (fun y => μ_pos y - μ_neg y) x‖ ^ 2
  let B : Set X := {x | ENNReal.ofReal (lam ^ 2) ≤ ENNReal.ofReal (G x)}
  have hG_meas : AEMeasurable (fun x => ENNReal.ofReal (G x)) μ :=
    hT_int.aemeasurable.ennreal_ofReal
  have hG_int_nn : 0 ≤ ∫ x, G x ∂μ := integral_nonneg fun x => sq_nonneg _
  have hcheb_enn : ENNReal.ofReal (lam ^ 2) * μ B ≤ ENNReal.ofReal (∫ x, G x ∂μ) := by
    calc
      ENNReal.ofReal (lam ^ 2) * μ B
        ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂μ := mul_meas_ge_le_lintegral₀ hG_meas _
      _ = ENNReal.ofReal (∫ x, G x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hT_int
            (Eventually.of_forall fun x => sq_nonneg _)).symm
  have hcheb_sq : lam ^ 2 * (μ B).toReal ≤ lam * (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg lam),
        ENNReal.toReal_ofReal hG_int_nn] at htr
    exact htr.trans (hT_proj.trans (hvar_eq.le.trans hvar_le))
  have hcheb : lam * (μ B).toReal ≤ (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 / lam := by
    have hdiv := (le_div_iff₀' hlam).mpr (by
      calc lam * (lam * (μ B).toReal)
        _ = lam ^ 2 * (μ B).toReal := by ring
        _ ≤ lam * (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 := hcheb_sq)
    calc
      lam * (μ B).toReal
        ≤ (lam * (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2) / lam := hdiv
      _ = (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 / lam := by
          rw [sub_div, mul_div_cancel_left₀ _ hlam.ne']
  let N₀ : Set X := {x | ¬ (x ∉ Ω → ‖T f x‖ ≤ ‖T (fun y => μ_pos y - μ_neg y) x‖)}
  have hN₀ : μ N₀ = 0 := by rwa [ae_iff] at houtside
  have hsub : {x | lam < ‖T f x‖} ⊆ (Ω ∪ B) ∪ N₀ := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl (Or.inl hxΩ)
    · by_cases hxN : x ∈ N₀
      · exact Or.inr hxN
      · have hxN' : x ∉ Ω → ‖T f x‖ ≤ ‖T (fun y => μ_pos y - μ_neg y) x‖ := not_not.mp hxN
        have hlt : lam < ‖T (fun y => μ_pos y - μ_neg y) x‖ := lt_of_lt_of_le hx (hxN' hxΩ)
        have hsq_lt : lam ^ 2 < G x := by
          dsimp only [G]
          exact sq_lt_sq.mpr (by
            rw [abs_of_pos hlam, abs_of_nonneg (norm_nonneg _)]
            exact hlt)
        exact Or.inl (Or.inr (ENNReal.ofReal_le_ofReal hsq_lt.le))
  have hmeas_le : μ {x | lam < ‖T f x‖} ≤ μ Ω + μ B := by
    calc
      μ {x | lam < ‖T f x‖}
        ≤ μ ((Ω ∪ B) ∪ N₀) := measure_mono hsub
      _ ≤ μ (Ω ∪ B) + μ N₀ := measure_union_le _ _
      _ = μ (Ω ∪ B) := by rw [hN₀, add_zero]
      _ ≤ μ Ω + μ B := measure_union_le _ _
  have hreal_le : (μ {x | lam < ‖T f x‖}).toReal ≤ (μ Ω).toReal + (μ B).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top μ Ω) (measure_ne_top μ B)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ Ω, measure_ne_top μ B⟩)
      hmeas_le
  calc
    lam * (μ {x | lam < ‖T f x‖}).toReal
      ≤ lam * ((μ Ω).toReal + (μ B).toReal) :=
        mul_le_mul_of_nonneg_left hreal_le hlam.le
    _ = lam * (μ Ω).toReal + lam * (μ B).toReal := mul_add _ _ _
    _ ≤ (∫ x, |f x| ∂μ) + ((∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 / lam) :=
        add_le_add hΩ_real hcheb
    _ = 2 * (∫ x, |f x| ∂μ) - (∫ x, f x ∂μ) ^ 2 / lam := by ring

/-- Companion low-threshold probability-space bound (`Gutiérrez–Manfredi 2026` Theorem 5.1, line 49
of `the accompanying exposition`): for `0 < lam ≤ ∫ |f| ∂μ` on `[IsProbabilityMeasure μ]`, `μ(E) ≤ 1` directly gives
`lam * (μ {lam < ‖T f‖}).toReal ≤ ∫ |f| ∂μ ≤ 2 * ∫ |f| ∂μ`. -/
theorem probability_space_low_threshold_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    {H : Type*} [SeminormedAddCommGroup H]
    (T : (X → ℝ) → X → H)
    {f : X → ℝ} {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ ∫ x, |f x| ∂μ) :
    lam * (μ {x | lam < ‖T f x‖}).toReal ≤ ∫ x, |f x| ∂μ := by
  have hprob : (μ {x | lam < ‖T f x‖}).toReal ≤ 1 := by
    have hle : μ {x | lam < ‖T f x‖} ≤ μ univ := measure_mono (subset_univ _)
    have htr := ENNReal.toReal_mono (measure_ne_top μ univ) hle
    simpa [measure_univ] using htr
  calc
    lam * (μ {x | lam < ‖T f x‖}).toReal
      ≤ lam * 1 := mul_le_mul_of_nonneg_left hprob hlam0.le
    _ = lam := mul_one lam
    _ ≤ ∫ x, |f x| ∂μ := hlam_le

end RieszHessianBounds
