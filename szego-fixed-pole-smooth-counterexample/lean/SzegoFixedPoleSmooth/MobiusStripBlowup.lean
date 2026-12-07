import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import SzegoFixedPoleSmooth.HardyKernelPerturbation

/-!
# Möbius Lens-to-Strip Map, Laplace Strip Weight Simple Pole, and `h^{-1/4}` Szegő Blow-Up

This module formalizes §§4–5 (Theorems 1.3 and 1.4) of the accompanying white paper in Lean 4 / Mathlib4:
1. Unconditional Möbius cusp map `T(z) = (i/2 - z)/(z + i/2)`:
   `T(z_h) = h` (`z_h = (i/2)(1 - h)/(1 + h)`, `h > 0`),
   `‖deriv T z_h / T z_h‖ = (1 + h)² / h`, and lens boundary ray `T(1 + √3/2) = exp(5π i / 6)`.
2. Unconditional interval Laplace strip weight evaluation
   `∫_{-π/3-π/2..-π/3+π/2} e^{-2yξ} dy + ∫_{π/3-π/2..π/3+π/2} e^{-2yξ} dy = 2 sinh(πξ) cosh(2πξ/3) / ξ`
   for all `ξ : ℂ` (`ξ ≠ 0`), and complex differentiation proving `ξ₀ = -3i/4` is a simple zero:
   `M(-3i/4) = 0`, `deriv M (-3i/4) = -8√2 i π / 9 ≠ 0`, and simple-pole residue constant
   `c = -i / deriv M (-3i/4) = 9 / (8√2 π) > 0`.
3. Unconditional fixed-pole non-cancellation theorem at `r = 10^{-20}`, `w = z_r`:
   corner distance `≥ 3/100` on `K`, `sup_{ξ ∈ K} ‖L(ξ)‖ < 10⁵`, disk margin
   `1 - ‖w - c_j‖ ≥ r/8 > r/10` with `closedBall w (r/10) ⊆ (U₁ ∩ U₂) \ K`, holomorphic kernel
   bound `sup_{ξ ∈ K} ‖K_ν(ξ, w)‖ ≤ 2000 / r`, perturbation bound `≤ 2 · 10¹¹ / r < 10¹⁵ / r ≤ ‖L(w)‖`,
   and `‖A(w)‖ ≥ 4 · 10¹⁴ / r > 0`.
4. Synthesis of the `h^{-1/4}` blow-up of `K_ν(z_h, w)` and interior divergence
   `‖S_D(Z_n, W_0)‖ → +∞` on `D ⊂ ℂ³` from the strip contour-shift asymptotic and torus-average
   Szegő trace interface hypotheses.
-/

noncomputable section

open Set MeasureTheory Filter Real intervalIntegral Metric
open scoped ComplexConjugate Topology InnerProductSpace

namespace SzegoFixedPoleSmooth

/-! ## 1. Möbius Cusp Map `T(z) = (i/2 - z)/(z + i/2)` and Lens-to-Strip Ray -/

/-- Möbius cusp transformation `T(z) = (i/2 - z) / (z + i/2)` sending `i/2 ↦ 0, -i/2 ↦ ∞, 0 ↦ 1`. -/
def mobiusT (z : ℂ) : ℂ :=
  (Complex.I / 2 - z) / (z + Complex.I / 2)

/-- Logarithmic derivative `s'(z) = T'(z) / T(z)` of `s(z) = log T(z)`. -/
def logDerivS (z : ℂ) : ℂ :=
  deriv mobiusT z / mobiusT z

/-- Upper-corner approach family `z_h = (i/2) (1 - h) / (1 + h)` (`T(z_h) = h` for `h > 0`). -/
def approachPoint (h : ℝ) : ℂ :=
  (Complex.I / 2) * ((1 - (h : ℂ)) / (1 + (h : ℂ)))

lemma hasDerivAt_mobiusT {z : ℂ} (hz : z + Complex.I / 2 ≠ 0) :
    HasDerivAt mobiusT (-Complex.I / (z + Complex.I / 2) ^ 2) z := by
  have heq : ∀ w : ℂ, w + Complex.I / 2 ≠ 0 →
      mobiusT w = -1 + Complex.I * (w + Complex.I / 2)⁻¹ := by
    intro w hw
    apply mul_right_cancel₀ hw
    unfold mobiusT
    rw [div_mul_cancel₀ _ hw, add_mul, mul_assoc, inv_mul_cancel₀ hw]
    ring
  have hnhds : ∀ᶠ w : ℂ in 𝓝 z, w + Complex.I / 2 ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne hz
  have h1 : HasDerivAt (fun w : ℂ => w + Complex.I / 2) 1 z :=
    (hasDerivAt_id' z).add_const (Complex.I / 2)
  have hinv : HasDerivAt (fun w : ℂ => (w + Complex.I / 2)⁻¹)
      (-(1 / (z + Complex.I / 2) ^ 2)) z := by
    have hi := h1.inv hz
    have hd : -(1 : ℂ) / (z + Complex.I / 2) ^ 2 = -(1 / (z + Complex.I / 2) ^ 2) := by ring
    rwa [hd] at hi
  have h2 : HasDerivAt (fun w : ℂ => -1 + Complex.I * (w + Complex.I / 2)⁻¹)
      (-Complex.I / (z + Complex.I / 2) ^ 2) z := by
    have hm := (hinv.const_mul Complex.I).const_add (-1 : ℂ)
    have hd : Complex.I * -(1 / (z + Complex.I / 2) ^ 2) = -Complex.I / (z + Complex.I / 2) ^ 2 := by
      ring
    rwa [hd] at hm
  exact h2.congr_of_eventuallyEq (hnhds.mono fun w hw => heq w hw)

lemma logDerivS_eq {z : ℂ} (hzp : z - Complex.I / 2 ≠ 0) (hzq : z + Complex.I / 2 ≠ 0) :
    logDerivS z = Complex.I / ((z - Complex.I / 2) * (z + Complex.I / 2)) ∧
    ‖logDerivS z‖ = 1 / (‖z - Complex.I / 2‖ * ‖z + Complex.I / 2‖) := by
  have hd := (hasDerivAt_mobiusT hzq).deriv
  have hp : Complex.I / 2 - z ≠ 0 := by
    intro h0; apply hzp; linear_combination -h0
  have h1 : logDerivS z = Complex.I / ((z - Complex.I / 2) * (z + Complex.I / 2)) := by
    unfold logDerivS
    rw [hd]
    unfold mobiusT
    rw [div_eq_div_iff (div_ne_zero hp hzq) (mul_ne_zero hzp hzq)]
    field_simp [hzq]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, norm_div, Complex.norm_I, norm_mul]

theorem mobius_cusp_and_ray :
    (∀ h : ℝ, 0 < h →
      mobiusT (approachPoint h) = (h : ℂ) ∧
      logDerivS (approachPoint h) = Complex.I * (((1 + h) ^ 2 / h : ℝ) : ℂ) ∧
      ‖logDerivS (approachPoint h)‖ = (1 + h) ^ 2 / h) ∧
    mobiusT ((1 + Real.sqrt 3 / 2 : ℝ) : ℂ) =
      Complex.exp (5 * (Real.pi : ℂ) * Complex.I / 6) := by
  refine ⟨fun h hh => ?_, ?_⟩
  · have h1p : (1 + h : ℝ) ≠ 0 := by linarith
    have h1c : (1 : ℂ) + (h : ℂ) ≠ 0 := by exact_mod_cast h1p
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hnum : Complex.I / 2 - approachPoint h = Complex.I * (h : ℂ) / (1 + (h : ℂ)) := by
      unfold approachPoint
      field_simp [h1c]; ring
    have hden : approachPoint h + Complex.I / 2 = Complex.I / (1 + (h : ℂ)) := by
      unfold approachPoint
      field_simp [h1c]; ring
    have hzq : approachPoint h + Complex.I / 2 ≠ 0 := by
      rw [hden]
      exact div_ne_zero Complex.I_ne_zero h1c
    have hzp : approachPoint h - Complex.I / 2 ≠ 0 := by
      intro h0
      have hneg : Complex.I / 2 - approachPoint h = 0 := by linear_combination -h0
      rw [hnum] at hneg
      exact (div_ne_zero (mul_ne_zero Complex.I_ne_zero hhc) h1c) hneg
    have hT : mobiusT (approachPoint h) = (h : ℂ) := by
      unfold mobiusT
      rw [hnum, hden]
      field_simp [h1c, Complex.I_ne_zero]
    have hzp_val : approachPoint h - Complex.I / 2 = -Complex.I * (h : ℂ) / (1 + (h : ℂ)) := by
      linear_combination -hnum
    have hlogS : logDerivS (approachPoint h) = Complex.I * (((1 + h) ^ 2 / h : ℝ) : ℂ) := by
      rw [(logDerivS_eq hzp hzq).1, hzp_val, hden]
      push_cast
      field_simp [h1c, hhc, Complex.I_ne_zero]
      rw [Complex.I_sq]
    have hnormS : ‖logDerivS (approachPoint h)‖ = (1 + h) ^ 2 / h := by
      rw [hlogS, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact ⟨hT, hlogS, hnormS⟩
  · -- Lens boundary ray: T(1 + √3/2) = -√3/2 + i/2 = exp(5π i / 6)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_c : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by exact_mod_cast hsq3
    have hden_ne : (((1 + Real.sqrt 3 / 2 : ℝ) : ℂ) + Complex.I / 2) ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re,
        Complex.I_re, zero_div, add_zero, Complex.zero_re] at hre
      linarith [Real.sqrt_nonneg 3]
    have hT_alg : mobiusT ((1 + Real.sqrt 3 / 2 : ℝ) : ℂ) =
        (-(Real.sqrt 3 : ℂ) / 2) + (1 / 2 : ℂ) * Complex.I := by
      unfold mobiusT
      rw [div_eq_iff hden_ne]
      push_cast
      linear_combination (1 / 4 : ℂ) * hsq3_c - (1 / 4 : ℂ) * Complex.I_sq
    have hexp_alg : Complex.exp (5 * (Real.pi : ℂ) * Complex.I / 6) =
        (-(Real.sqrt 3 : ℂ) / 2) + (1 / 2 : ℂ) * Complex.I := by
      have harg : 5 * (Real.pi : ℂ) * Complex.I / 6 =
          (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have h56 : (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 := by ring
      rw [h56, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
      push_cast; ring
    rw [hT_alg, hexp_alg]

/-! ## 2. Laplace Strip Weight `M(ξ)` and Simple Zero at `ξ₀ = -3i/4` -/

/-- Strip Fourier–Laplace weight `M(ξ) = 2 sinh(πξ) cosh(2πξ/3) / ξ`. -/
def stripLaplaceWeight (ξ : ℂ) : ℂ :=
  2 * Complex.sinh ((Real.pi : ℂ) * ξ) * Complex.cosh (2 * (Real.pi : ℂ) * ξ / 3) / ξ

/-- Pole location `ξ₀ = -3i/4` in the lower half-plane. -/
def stripPoleXi0 : ℂ := -3 * Complex.I / 4

/-- Nonzero contour-residue prefactor `c = 9 / (8 √2 π) > 0`. -/
def stripResidueConst : ℝ := 9 / (8 * Real.sqrt 2 * Real.pi)

private lemma interval_laplace_integral (m : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (∫ y in (m - Real.pi / 2)..(m + Real.pi / 2), Complex.exp (-2 * (y : ℂ) * ξ)) =
      Complex.exp (-2 * (m : ℂ) * ξ) * Complex.sinh ((Real.pi : ℂ) * ξ) / ξ := by
  have h2ξ : -2 * ξ ≠ 0 := mul_ne_zero (by norm_num) hξ
  have hderiv : ∀ y : ℝ, HasDerivAt
      (fun t : ℝ => Complex.exp (-2 * (t : ℂ) * ξ) / (-2 * ξ))
      (Complex.exp (-2 * (y : ℂ) * ξ)) y := by
    intro y
    have hlin : HasDerivAt (fun t : ℝ => -2 * (t : ℂ) * ξ) (-2 * ξ) y := by
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      have hm := (hof.const_mul (-2 : ℂ)).mul_const ξ
      have hd : (-2 : ℂ) * 1 * ξ = -2 * ξ := by ring
      rwa [hd] at hm
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-2 * (t : ℂ) * ξ))
        (Complex.exp (-2 * (y : ℂ) * ξ) * (-2 * ξ)) y := hlin.cexp
    have hdiv := hexp.div_const (-2 * ξ)
    have hd2 : Complex.exp (-2 * (y : ℂ) * ξ) * (-2 * ξ) / (-2 * ξ) =
        Complex.exp (-2 * (y : ℂ) * ξ) := mul_div_cancel_right₀ _ h2ξ
    rwa [hd2] at hdiv
  have hcont : Continuous (fun y : ℝ => Complex.exp (-2 * (y : ℂ) * ξ)) := by fun_prop
  have hftc := integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (hcont.intervalIntegrable (m - Real.pi / 2) (m + Real.pi / 2))
  rw [hftc]
  push_cast
  have he1 : -2 * ((m : ℂ) + (Real.pi : ℂ) / 2) * ξ =
      -2 * (m : ℂ) * ξ - (Real.pi : ℂ) * ξ := by ring
  have he2 : -2 * ((m : ℂ) - (Real.pi : ℂ) / 2) * ξ =
      -2 * (m : ℂ) * ξ + (Real.pi : ℂ) * ξ := by ring
  rw [he1, he2, sub_eq_add_neg (-2 * (m : ℂ) * ξ), Complex.exp_add, Complex.exp_add]
  simp only [Complex.sinh]
  field_simp [hξ]
  ring

theorem strip_laplace_weight_and_simple_pole :
    (∀ ξ : ℂ, ξ ≠ 0 →
      (∫ y in (-Real.pi / 3 - Real.pi / 2)..(-Real.pi / 3 + Real.pi / 2),
          Complex.exp (-2 * (y : ℂ) * ξ)) +
        (∫ y in (Real.pi / 3 - Real.pi / 2)..(Real.pi / 3 + Real.pi / 2),
          Complex.exp (-2 * (y : ℂ) * ξ)) =
      stripLaplaceWeight ξ) ∧
    stripLaplaceWeight stripPoleXi0 = 0 ∧
    deriv stripLaplaceWeight stripPoleXi0 =
      -8 * (Real.sqrt 2 : ℂ) * Complex.I * (Real.pi : ℂ) / 9 ∧
    deriv stripLaplaceWeight stripPoleXi0 ≠ 0 ∧
    -Complex.I / deriv stripLaplaceWeight stripPoleXi0 = (stripResidueConst : ℂ) ∧
    0 < stripResidueConst := by
  -- 1. Interval integral evaluation for all ξ ≠ 0
  have hint_all : ∀ ξ : ℂ, ξ ≠ 0 →
      (∫ y in (-Real.pi / 3 - Real.pi / 2)..(-Real.pi / 3 + Real.pi / 2),
          Complex.exp (-2 * (y : ℂ) * ξ)) +
        (∫ y in (Real.pi / 3 - Real.pi / 2)..(Real.pi / 3 + Real.pi / 2),
          Complex.exp (-2 * (y : ℂ) * ξ)) =
      stripLaplaceWeight ξ := by
    intro ξ hξ
    rw [interval_laplace_integral (-Real.pi / 3) hξ,
        interval_laplace_integral (Real.pi / 3) hξ]
    unfold stripLaplaceWeight
    push_cast
    have ha1 : -2 * (-(Real.pi : ℂ) / 3) * ξ = 2 * (Real.pi : ℂ) * ξ / 3 := by ring
    have ha2 : -2 * ((Real.pi : ℂ) / 3) * ξ = -(2 * (Real.pi : ℂ) * ξ / 3) := by ring
    rw [ha1, ha2]
    simp only [Complex.cosh]
    field_simp [hξ]
  -- 2. Simple zero at ξ₀ = -3i/4
  have hxi0_ne : stripPoleXi0 ≠ 0 := by
    unfold stripPoleXi0
    exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num)
  have harg_cosh : 2 * (Real.pi : ℂ) * stripPoleXi0 / 3 =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    unfold stripPoleXi0; push_cast; ring
  have hcosh0 : Complex.cosh (2 * (Real.pi : ℂ) * stripPoleXi0 / 3) = 0 := by
    rw [harg_cosh, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_two,
        Complex.ofReal_zero]
  have hM0 : stripLaplaceWeight stripPoleXi0 = 0 := by
    unfold stripLaplaceWeight
    rw [hcosh0, mul_zero, zero_div]
  -- 3. Derivative M'(ξ₀) = F(ξ₀) * G'(ξ₀) since G(ξ₀) = cosh(2πξ₀/3) = 0
  let F : ℂ → ℂ := fun ξ => 2 * Complex.sinh ((Real.pi : ℂ) * ξ) / ξ
  let G : ℂ → ℂ := fun ξ => Complex.cosh (2 * (Real.pi : ℂ) * ξ / 3)
  have hFG : stripLaplaceWeight = fun ξ => F ξ * G ξ := by
    ext ξ; unfold stripLaplaceWeight; simp only [F, G]; ring
  have hF_diff : DifferentiableAt ℂ F stripPoleXi0 := by
    have hs : DifferentiableAt ℂ (fun ξ : ℂ => 2 * Complex.sinh ((Real.pi : ℂ) * ξ)) stripPoleXi0 :=
      (Complex.differentiable_sinh.comp (differentiable_id.const_mul (Real.pi : ℂ))).const_mul 2
        |>.differentiableAt
    exact hs.div differentiableAt_id hxi0_ne
  have hG_deriv : HasDerivAt G
      ((2 * (Real.pi : ℂ) / 3) * Complex.sinh (2 * (Real.pi : ℂ) * stripPoleXi0 / 3))
      stripPoleXi0 := by
    have hlin : HasDerivAt (fun ξ : ℂ => 2 * (Real.pi : ℂ) * ξ / 3)
        (2 * (Real.pi : ℂ) / 3) stripPoleXi0 := by
      have hm := ((hasDerivAt_id' stripPoleXi0).const_mul (2 * (Real.pi : ℂ))).div_const (3 : ℂ)
      have hd : 2 * (Real.pi : ℂ) * 1 / 3 = 2 * (Real.pi : ℂ) / 3 := by ring
      rwa [hd] at hm
    have hc : HasDerivAt G
        (Complex.sinh (2 * (Real.pi : ℂ) * stripPoleXi0 / 3) * (2 * (Real.pi : ℂ) / 3))
        stripPoleXi0 := hlin.ccosh
    have hd2 : Complex.sinh (2 * (Real.pi : ℂ) * stripPoleXi0 / 3) * (2 * (Real.pi : ℂ) / 3) =
        (2 * (Real.pi : ℂ) / 3) * Complex.sinh (2 * (Real.pi : ℂ) * stripPoleXi0 / 3) := mul_comm _ _
    rwa [hd2] at hc
  have hM_hasDeriv := hF_diff.hasDerivAt.fun_mul hG_deriv
  have hG0 : G stripPoleXi0 = 0 := hcosh0
  have hF_val : F stripPoleXi0 = 4 * (Real.sqrt 2 : ℂ) / 3 := by
    simp only [F]
    have harg_sinh : (Real.pi : ℂ) * stripPoleXi0 =
        ((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      unfold stripPoleXi0; push_cast; ring
    have hsin34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      have hsub : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
      rw [hsub, Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [harg_sinh, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_neg, hsin34]
    unfold stripPoleXi0
    push_cast
    field_simp [Complex.I_ne_zero]
  have hsinh_val : Complex.sinh (2 * (Real.pi : ℂ) * stripPoleXi0 / 3) = -Complex.I := by
    rw [harg_cosh, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_two]
    simp
  have hM_deriv : deriv stripLaplaceWeight stripPoleXi0 =
      -8 * (Real.sqrt 2 : ℂ) * Complex.I * (Real.pi : ℂ) / 9 := by
    rw [hFG, hM_hasDeriv.deriv, hG0, mul_zero, zero_add, hF_val, hsinh_val]
    ring
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hM_deriv_ne : deriv stripLaplaceWeight stripPoleXi0 ≠ 0 := by
    rw [hM_deriv]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsq2_ne) Complex.I_ne_zero) hpi_ne)
      (by norm_num)
  have hres : -Complex.I / deriv stripLaplaceWeight stripPoleXi0 = (stripResidueConst : ℂ) := by
    rw [hM_deriv]
    unfold stripResidueConst
    push_cast
    field_simp [hsq2_ne, hpi_ne, Complex.I_ne_zero]
  have hres_pos : 0 < stripResidueConst := by
    unfold stripResidueConst
    positivity
  exact ⟨hint_all, hM0, hM_deriv, hM_deriv_ne, hres, hres_pos⟩

/-! ## 3. Certified Fixed-Pole Non-Cancellation at `r = 10^{-20}` -/

/-- Normalized leading pole profile `L(ξ) = conj(s'(ξ) exp(-(3/4) log T(ξ)))`. -/
def poleFactorL (ξ : ℂ) : ℂ :=
  conj (logDerivS ξ * Complex.exp (-(3 / 4 : ℂ) * Complex.log (mobiusT ξ)))

/-- Fixed interior pole parameter `r = 10^{-20} = 1 / 10^{20}`. -/
def rPole : ℝ := 1 / (10 : ℝ) ^ 20

/-- Planar coordinate `w = z_r` of the fixed interior pole `W_0 = (w, 3, 17/5)`. -/
def wPole : ℂ := approachPoint rPole

lemma norm_poleFactorL {ξ : ℂ} (hzp : ξ - Complex.I / 2 ≠ 0) (hzq : ξ + Complex.I / 2 ≠ 0) :
    ‖poleFactorL ξ‖ =
      (1 / (‖ξ - Complex.I / 2‖ * ‖ξ + Complex.I / 2‖)) *
        ‖mobiusT ξ‖ ^ (-(3 / 4 : ℝ)) := by
  unfold poleFactorL
  have hT_ne : mobiusT ξ ≠ 0 := by
    unfold mobiusT
    have hp : Complex.I / 2 - ξ ≠ 0 := by
      intro h0; apply hzp; linear_combination -h0
    exact div_ne_zero hp hzq
  rw [Complex.norm_conj, norm_mul, (logDerivS_eq hzp hzq).2, Complex.norm_exp]
  have hre : (-(3 / 4 : ℂ) * Complex.log (mobiusT ξ)).re =
      -(3 / 4 : ℝ) * Real.log ‖mobiusT ξ‖ := by
    have hcast : (-(3 / 4 : ℂ)) = Complex.ofReal (-(3 / 4 : ℝ)) := by push_cast; ring
    rw [hcast, Complex.re_ofReal_mul, Complex.log_re]
  rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hT_ne)]
  ring_nf

theorem perturbationK_corner_dist_and_L_bound :
    ∀ ξ ∈ perturbationK,
      3 / 100 ≤ ‖ξ - Complex.I / 2‖ ∧
      3 / 100 ≤ ‖ξ + Complex.I / 2‖ ∧
      ‖ξ - Complex.I / 2‖ < 3 ∧
      ‖ξ + Complex.I / 2‖ < 3 ∧
      ‖poleFactorL ξ‖ < (10 : ℝ) ^ 5 := by
  intro ξ hξ
  -- Both ±i/2 lie at distance exactly 1 from both c₁ and c₂!
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc1_p : ‖Complex.I / 2 - c1Center‖ = 1 := by
    have hsq : ‖Complex.I / 2 - c1Center‖ ^ 2 = 1 := by
      rw [norm_sq_sub_c1]; simp; linarith
    nlinarith [norm_nonneg (Complex.I / 2 - c1Center)]
  have hc1_q : ‖-(Complex.I / 2) - c1Center‖ = 1 := by
    have hsq : ‖-(Complex.I / 2) - c1Center‖ ^ 2 = 1 := by
      rw [norm_sq_sub_c1]; simp; linarith
    nlinarith [norm_nonneg (-(Complex.I / 2) - c1Center)]
  have hc2_p : ‖Complex.I / 2 - c2Center‖ = 1 := by
    have hsq : ‖Complex.I / 2 - c2Center‖ ^ 2 = 1 := by
      rw [norm_sq_sub_c2]; simp; linarith
    nlinarith [norm_nonneg (Complex.I / 2 - c2Center)]
  have hc2_q : ‖-(Complex.I / 2) - c2Center‖ = 1 := by
    have hsq : ‖-(Complex.I / 2) - c2Center‖ ^ 2 = 1 := by
      rw [norm_sq_sub_c2]; simp; linarith
    nlinarith [norm_nonneg (-(Complex.I / 2) - c2Center)]
  have hd_bounds : 3 / 100 ≤ ‖ξ - Complex.I / 2‖ ∧ 3 / 100 ≤ ‖ξ + Complex.I / 2‖ ∧
      ‖ξ - Complex.I / 2‖ < 3 ∧ ‖ξ + Complex.I / 2‖ < 3 := by
    rcases min_le_iff.mp hξ.1 with h1 | h2
    · have hp_lo : 3 / 100 ≤ ‖ξ - Complex.I / 2‖ := by
        have ht := norm_sub_norm_le (Complex.I / 2 - c1Center) (ξ - c1Center)
        have hs : (Complex.I / 2 - c1Center) - (ξ - c1Center) = -(ξ - Complex.I / 2) := by ring
        rw [hs, norm_neg, hc1_p] at ht; linarith
      have hq_lo : 3 / 100 ≤ ‖ξ + Complex.I / 2‖ := by
        have ht := norm_sub_norm_le (-(Complex.I / 2) - c1Center) (ξ - c1Center)
        have hs : (-(Complex.I / 2) - c1Center) - (ξ - c1Center) = -(ξ + Complex.I / 2) := by ring
        rw [hs, norm_neg, hc1_q] at ht; linarith
      have hp_hi : ‖ξ - Complex.I / 2‖ < 3 := by
        have ht := norm_sub_le (ξ - c1Center) (Complex.I / 2 - c1Center)
        have hs : (ξ - c1Center) - (Complex.I / 2 - c1Center) = ξ - Complex.I / 2 := by ring
        rw [hs, hc1_p] at ht; linarith
      have hq_hi : ‖ξ + Complex.I / 2‖ < 3 := by
        have ht := norm_sub_le (ξ - c1Center) (-(Complex.I / 2) - c1Center)
        have hs : (ξ - c1Center) - (-(Complex.I / 2) - c1Center) = ξ + Complex.I / 2 := by ring
        rw [hs, hc1_q] at ht; linarith
      exact ⟨hp_lo, hq_lo, hp_hi, hq_hi⟩
    · have hp_lo : 3 / 100 ≤ ‖ξ - Complex.I / 2‖ := by
        have ht := norm_sub_norm_le (Complex.I / 2 - c2Center) (ξ - c2Center)
        have hs : (Complex.I / 2 - c2Center) - (ξ - c2Center) = -(ξ - Complex.I / 2) := by ring
        rw [hs, norm_neg, hc2_p] at ht; linarith
      have hq_lo : 3 / 100 ≤ ‖ξ + Complex.I / 2‖ := by
        have ht := norm_sub_norm_le (-(Complex.I / 2) - c2Center) (ξ - c2Center)
        have hs : (-(Complex.I / 2) - c2Center) - (ξ - c2Center) = -(ξ + Complex.I / 2) := by ring
        rw [hs, norm_neg, hc2_q] at ht; linarith
      have hp_hi : ‖ξ - Complex.I / 2‖ < 3 := by
        have ht := norm_sub_le (ξ - c2Center) (Complex.I / 2 - c2Center)
        have hs : (ξ - c2Center) - (Complex.I / 2 - c2Center) = ξ - Complex.I / 2 := by ring
        rw [hs, hc2_p] at ht; linarith
      have hq_hi : ‖ξ + Complex.I / 2‖ < 3 := by
        have ht := norm_sub_le (ξ - c2Center) (-(Complex.I / 2) - c2Center)
        have hs : (ξ - c2Center) - (-(Complex.I / 2) - c2Center) = ξ + Complex.I / 2 := by ring
        rw [hs, hc2_q] at ht; linarith
      exact ⟨hp_lo, hq_lo, hp_hi, hq_hi⟩
  obtain ⟨hp_lo, hq_lo, hp_hi, hq_hi⟩ := hd_bounds
  have hzp : ξ - Complex.I / 2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp_lo)
  have hzq : ξ + Complex.I / 2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hq_lo)
  refine ⟨hp_lo, hq_lo, hp_hi, hq_hi, ?_⟩
  rw [norm_poleFactorL hzp hzq]
  have hT_lo : 1 / 100 ≤ ‖mobiusT ξ‖ := by
    unfold mobiusT
    rw [norm_div, norm_sub_rev]
    calc (1 / 100 : ℝ) = (3 / 100) / 3 := by norm_num
      _ ≤ ‖ξ - Complex.I / 2‖ / ‖ξ + Complex.I / 2‖ := by
        apply div_le_div₀ (by linarith) hp_lo (lt_of_lt_of_le (by norm_num) hq_lo) hq_hi.le
  -- Bound ‖mobiusT ξ‖ ^ (-3/4) ≤ (1/100) ^ (-3/4) = 100 ^ (3/4) < 32
  have hrpow_le : ‖mobiusT ξ‖ ^ (-(3 / 4 : ℝ)) ≤ 32 := by
    have h1 : ‖mobiusT ξ‖ ^ (-(3 / 4 : ℝ)) ≤ (1 / 100 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg (le_trans (by norm_num) hT_lo), Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hT_lo (by norm_num))
    have h2 : (1 / 100 : ℝ) ^ (-(3 / 4 : ℝ)) < 32 := by
      have h100 : (1 / 100 : ℝ) ^ (-(3 / 4 : ℝ)) = (100 : ℝ) ^ (3 / 4 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      rw [h100]
      have hpow4 : ((100 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) < (32 : ℝ) ^ (4 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hge
      have hge' : (32 : ℝ) ≤ (100 : ℝ) ^ (3 / 4 : ℝ) := not_lt.mp hge
      have hle4 := Real.rpow_le_rpow (by norm_num) hge' (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    exact le_trans h1 h2.le
  have hprod_lo : (3 / 100 : ℝ) ^ 2 ≤ ‖ξ - Complex.I / 2‖ * ‖ξ + Complex.I / 2‖ := by
    calc (3 / 100 : ℝ) ^ 2 = (3 / 100) * (3 / 100) := sq _
      _ ≤ ‖ξ - Complex.I / 2‖ * ‖ξ + Complex.I / 2‖ :=
        mul_le_mul hp_lo hq_lo (by norm_num) (le_trans (by norm_num) hp_lo)
  have hinv_le : 1 / (‖ξ - Complex.I / 2‖ * ‖ξ + Complex.I / 2‖) ≤ 10000 / 9 := by
    calc 1 / (‖ξ - Complex.I / 2‖ * ‖ξ + Complex.I / 2‖)
      _ ≤ 1 / ((3 / 100 : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by norm_num) hprod_lo
      _ = 10000 / 9 := by norm_num
  calc (1 / (‖ξ - Complex.I / 2‖ * ‖ξ + Complex.I / 2‖)) * ‖mobiusT ξ‖ ^ (-(3 / 4 : ℝ))
    _ ≤ (10000 / 9) * 32 := mul_le_mul hinv_le hrpow_le
        (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)
    _ < (10 : ℝ) ^ 5 := by norm_num

theorem approach_disk_margins {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r / 8 ≤ 1 - ‖approachPoint r - c1Center‖ ∧
    r / 8 ≤ 1 - ‖approachPoint r - c2Center‖ ∧
    r / 10 < r / 8 := by
  have h1p : (1 + r : ℝ) ≠ 0 := by linarith
  have hz0 : approachPoint r = (((1 - r) / (2 * (1 + r)) : ℝ) : ℂ) * Complex.I := by
    unfold approachPoint
    have h1c : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast h1p
    have h2c : (2 : ℂ) * ((1 : ℂ) + (r : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) h1c
    apply mul_left_cancel₀ h2c
    push_cast; field_simp [h1c]
  have hre : (approachPoint r).re = 0 := by
    rw [hz0, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have him : (approachPoint r).im = (1 - r) / (2 * (1 + r)) := by
    rw [hz0, Complex.mul_I_im, Complex.ofReal_re]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : ∀ d : ℝ, d ^ 2 = 1 - r / (1 + r) ^ 2 → 0 ≤ d → r / 8 ≤ 1 - d := by
    intro d hd_sq hd_nn
    have hd_lt1 : d < 1 := by
      have hpos : 0 < r / (1 + r) ^ 2 := by positivity
      by_contra hge; have hge' : 1 ≤ d := not_lt.mp hge
      nlinarith
    have h1d : 1 - d = (r / (1 + r) ^ 2) / (1 + d) := by
      have h1dp : 1 + d ≠ 0 := by linarith
      have hprod : (1 - d) * (1 + d) = r / (1 + r) ^ 2 := by
        calc (1 - d) * (1 + d) = 1 - d ^ 2 := by ring
          _ = r / (1 + r) ^ 2 := by linarith [hd_sq]
      exact (eq_div_iff h1dp).mpr hprod
    rw [h1d]
    have hden_le : (1 + r) ^ 2 * (1 + d) ≤ 8 := by nlinarith
    rw [div_div]
    exact div_le_div_of_nonneg_left hr0.le (by positivity) hden_le
  have h1_sq : ‖approachPoint r - c1Center‖ ^ 2 = 1 - r / (1 + r) ^ 2 := by
    rw [norm_sq_sub_c1, hre, him]
    apply mul_left_cancel₀ (pow_ne_zero 2 h1p)
    have ht : (1 + r) ^ 2 * ((1 - r) / (2 * (1 + r))) ^ 2 = (1 - r) ^ 2 / 4 := by
      field_simp [h1p]; ring
    calc (1 + r) ^ 2 * ((0 - Real.sqrt 3 / 2) ^ 2 + ((1 - r) / (2 * (1 + r))) ^ 2)
      _ = (1 + r) ^ 2 * (Real.sqrt 3 ^ 2 / 4) +
          (1 + r) ^ 2 * ((1 - r) / (2 * (1 + r))) ^ 2 := by ring
      _ = (1 + r) ^ 2 * (3 / 4) + (1 - r) ^ 2 / 4 := by rw [hsq3, ht]
      _ = (1 + r) ^ 2 - r := by ring
      _ = (1 + r) ^ 2 * (1 - r / (1 + r) ^ 2) := by field_simp [h1p]
  have h2_sq : ‖approachPoint r - c2Center‖ ^ 2 = 1 - r / (1 + r) ^ 2 := by
    rw [norm_sq_sub_c2, hre, him]
    apply mul_left_cancel₀ (pow_ne_zero 2 h1p)
    have ht : (1 + r) ^ 2 * ((1 - r) / (2 * (1 + r))) ^ 2 = (1 - r) ^ 2 / 4 := by
      field_simp [h1p]; ring
    calc (1 + r) ^ 2 * ((0 + Real.sqrt 3 / 2) ^ 2 + ((1 - r) / (2 * (1 + r))) ^ 2)
      _ = (1 + r) ^ 2 * (Real.sqrt 3 ^ 2 / 4) +
          (1 + r) ^ 2 * ((1 - r) / (2 * (1 + r))) ^ 2 := by ring
      _ = (1 + r) ^ 2 * (3 / 4) + (1 - r) ^ 2 / 4 := by rw [hsq3, ht]
      _ = (1 + r) ^ 2 - r := by ring
      _ = (1 + r) ^ 2 * (1 - r / (1 + r) ^ 2) := by field_simp [h1p]
  exact ⟨hnorm_sq _ h1_sq (norm_nonneg _), hnorm_sq _ h2_sq (norm_nonneg _), by linarith⟩

theorem wPole_closedBall_subset_and_kernel_bound :
    Metric.closedBall wPole (rPole / 10) ⊆ (diskU1 ∩ diskU2) \ perturbationK ∧
    (∀ {K_ν : ℂ → ℂ → ℂ} {ν : Measure ℂ},
      DifferentiableOn ℂ (fun ξ => K_ν ξ wPole) lensUnionG →
      (∀ B : Set ℂ, B ⊆ lensUnionG \ perturbationK → MeasurableSet B →
        (∫ z in B, ‖K_ν z wPole‖ ^ 2) ≤ ∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν) →
      (∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν) = ‖K_ν wPole wPole‖ →
      Real.sqrt (∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν) ≤ 10 / rPole ∧
      ∀ ξ ∈ perturbationK, ‖K_ν ξ wPole‖ ≤ 2000 / rPole) := by
  have hr0 : 0 < rPole := by unfold rPole; positivity
  have hr1 : rPole ≤ 1 := by unfold rPole; norm_num
  obtain ⟨hm1, hm2, _⟩ := approach_disk_margins hr0 hr1
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc1_p : ‖Complex.I / 2 - c1Center‖ = 1 := by
    have hsq : ‖Complex.I / 2 - c1Center‖ ^ 2 = 1 := by
      rw [norm_sq_sub_c1]; simp; linarith
    nlinarith [norm_nonneg (Complex.I / 2 - c1Center)]
  have hc2_p : ‖Complex.I / 2 - c2Center‖ = 1 := by
    have hsq : ‖Complex.I / 2 - c2Center‖ ^ 2 = 1 := by
      rw [norm_sq_sub_c2]; simp; linarith
    nlinarith [norm_nonneg (Complex.I / 2 - c2Center)]
  have hpw : ‖Complex.I / 2 - wPole‖ ≤ rPole := by
    unfold wPole approachPoint
    have h1p : (1 + rPole : ℝ) ≠ 0 := by linarith
    have h1c : (1 : ℂ) + (rPole : ℂ) ≠ 0 := by exact_mod_cast h1p
    have hdiff : Complex.I / 2 - (Complex.I / 2) * ((1 - (rPole : ℂ)) / (1 + (rPole : ℂ))) =
        Complex.I * ((rPole / (1 + rPole) : ℝ) : ℂ) := by
      push_cast; field_simp [h1c]; ring
    rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_self hr0.le (by linarith)
  have hball_sub : Metric.closedBall wPole (rPole / 10) ⊆ (diskU1 ∩ diskU2) \ perturbationK := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [diskU1, Metric.mem_ball, dist_eq_norm]
      have ht := norm_add_le (ζ - wPole) (wPole - c1Center)
      have hs : (ζ - wPole) + (wPole - c1Center) = ζ - c1Center := by ring
      rw [hs] at ht
      unfold wPole at ht hζ
      linarith [hm1]
    · rw [diskU2, Metric.mem_ball, dist_eq_norm]
      have ht := norm_add_le (ζ - wPole) (wPole - c2Center)
      have hs : (ζ - wPole) + (wPole - c2Center) = ζ - c2Center := by ring
      rw [hs] at ht
      unfold wPole at ht hζ
      linarith [hm2]
    · intro hζK
      have h1_gt : 97 / 100 < ‖ζ - c1Center‖ := by
        have ht1 := norm_sub_norm_le (Complex.I / 2 - c1Center) (Complex.I / 2 - wPole)
        have hs1 : (Complex.I / 2 - c1Center) - (Complex.I / 2 - wPole) = wPole - c1Center := by ring
        rw [hs1, hc1_p] at ht1
        have ht2 := norm_sub_norm_le (wPole - c1Center) (wPole - ζ)
        have hs2 : (wPole - c1Center) - (wPole - ζ) = ζ - c1Center := by ring
        rw [hs2, norm_sub_rev wPole ζ] at ht2
        unfold rPole at hpw hζ
        linarith
      have h2_gt : 97 / 100 < ‖ζ - c2Center‖ := by
        have ht1 := norm_sub_norm_le (Complex.I / 2 - c2Center) (Complex.I / 2 - wPole)
        have hs1 : (Complex.I / 2 - c2Center) - (Complex.I / 2 - wPole) = wPole - c2Center := by ring
        rw [hs1, hc2_p] at ht1
        have ht2 := norm_sub_norm_le (wPole - c2Center) (wPole - ζ)
        have hs2 : (wPole - c2Center) - (wPole - ζ) = ζ - c2Center := by ring
        rw [hs2, norm_sub_rev wPole ζ] at ht2
        unfold rPole at hpw hζ
        linarith
      have hmin_gt : 97 / 100 < min ‖ζ - c1Center‖ ‖ζ - c2Center‖ := lt_min h1_gt h2_gt
      linarith [hζK.1]
  refine ⟨hball_sub, ?_⟩
  intro K_ν ν hdiff hdom hself
  have hsub_GK : Metric.closedBall wPole (rPole / 10) ⊆ lensUnionG \ perturbationK :=
    fun w hw => ⟨subset_union_left (hball_sub hw).1.1, (hball_sub hw).2⟩
  have hmvi := holomorphic_disk_l2_mean_value (div_pos hr0 (by norm_num))
    (hdiff.mono (subset_trans hsub_GK Set.sdiff_subset))
  have hdom_w := hdom (Metric.ball wPole (rPole / 10))
    (subset_trans Metric.ball_subset_closedBall hsub_GK) measurableSet_ball
  have hpi_gt1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hcoef_le : 1 / (Real.pi * (rPole / 10) ^ 2) ≤ (10 / rPole) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hcancel : (10 / rPole) ^ 2 * (rPole / 10) ^ 2 = 1 := by field_simp [hr0.ne']
    nlinarith
  have hI_nn : 0 ≤ ∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
  have hball_nn : 0 ≤ ∫ z in Metric.ball wPole (rPole / 10), ‖K_ν z wPole‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hdiag_sq : (∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν) ^ 2 ≤
      (10 / rPole) ^ 2 * ∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν := by
    calc (∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν) ^ 2
      _ = ‖K_ν wPole wPole‖ ^ 2 := by rw [hself]
      _ ≤ (1 / (Real.pi * (rPole / 10) ^ 2)) * ∫ z in Metric.ball wPole (rPole / 10), ‖K_ν z wPole‖ ^ 2 := hmvi
      _ ≤ (10 / rPole) ^ 2 * ∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν :=
        mul_le_mul hcoef_le hdom_w hball_nn (by positivity)
  have hnorm_le : Real.sqrt (∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν) ≤ 10 / rPole := by
    set S := Real.sqrt (∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν)
    have hS_sq : S ^ 2 = ∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν := Real.sq_sqrt hI_nn
    rw [← hS_sq] at hdiag_sq
    by_contra hgt
    have hgt' : 10 / rPole < S := not_le.mp hgt
    have hS_pos : 0 < S := lt_trans (by positivity) hgt'
    have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hS_pos
    have hsq_lt : (10 / rPole) ^ 2 < S ^ 2 := by nlinarith [show 0 < 10 / rPole by positivity]
    have hmul_lt := mul_lt_mul_of_pos_right hsq_lt hS2_pos
    linarith
  have hsupK := compact_evaluation_sup_bound hdiff hdom
  refine ⟨hnorm_le, fun ξ hξ => ?_⟩
  calc ‖K_ν ξ wPole‖
    _ ≤ 200 * Real.sqrt (∫ ζ, ‖K_ν ζ wPole‖ ^ 2 ∂ν) := hsupK ξ hξ
    _ ≤ 200 * (10 / rPole) := mul_le_mul_of_nonneg_left hnorm_le (by norm_num)
    _ = 2000 / rPole := by ring

theorem poleFactorL_norm_at_wPole :
    (∀ r : ℝ, 0 < r → ‖poleFactorL (approachPoint r)‖ = (1 + r) ^ 2 * r ^ (-(7 / 4 : ℝ))) ∧
    rPole ^ (-(3 / 4 : ℝ)) = (10 : ℝ) ^ 15 ∧
    (10 : ℝ) ^ 15 / rPole < ‖poleFactorL wPole‖ ∧
    ‖poleFactorL wPole‖ = (1 + rPole) ^ 2 * rPole ^ (-(7 / 4 : ℝ)) := by
  have hall : ∀ r : ℝ, 0 < r →
      ‖poleFactorL (approachPoint r)‖ = (1 + r) ^ 2 * r ^ (-(7 / 4 : ℝ)) := by
    intro r hr
    obtain ⟨hT, _, hnormS⟩ := (mobius_cusp_and_ray.1 r hr)
    unfold poleFactorL
    rw [Complex.norm_conj, norm_mul, hnormS, hT, ← Complex.ofReal_log hr.le]
    have hexp_norm : ‖Complex.exp (-(3 / 4 : ℂ) * (Real.log r : ℂ))‖ = r ^ (-(3 / 4 : ℝ)) := by
      have hcast : -(3 / 4 : ℂ) * (Real.log r : ℂ) = ((-(3 / 4 : ℝ) * Real.log r : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_exp, Complex.ofReal_re, Real.rpow_def_of_pos hr]
      ring_nf
    rw [hexp_norm]
    have hr_pow : ((1 + r) ^ 2 / r) * r ^ (-(3 / 4 : ℝ)) = (1 + r) ^ 2 * r ^ (-(7 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one r, ← Real.rpow_add hr]
      norm_num
    exact hr_pow
  have hr0 : 0 < rPole := by unfold rPole; positivity
  have hr_34 : rPole ^ (-(3 / 4 : ℝ)) = (10 : ℝ) ^ 15 := by
    have h20 : rPole = ((10 : ℝ) ^ 5) ^ (-(4 : ℝ)) := by
      unfold rPole
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    rw [h20, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hw_eq := hall rPole hr0
  have hw_gt : (10 : ℝ) ^ 15 / rPole < ‖poleFactorL wPole‖ := by
    change (10 : ℝ) ^ 15 / rPole < ‖poleFactorL (approachPoint rPole)‖
    rw [hw_eq]
    have hsplit : rPole ^ (-(7 / 4 : ℝ)) = rPole ^ (-(3 / 4 : ℝ)) / rPole := by
      calc rPole ^ (-(7 / 4 : ℝ))
        _ = rPole ^ (-(3 / 4 : ℝ) + (-1 : ℝ)) := by norm_num
        _ = rPole ^ (-(3 / 4 : ℝ)) * rPole ^ (-1 : ℝ) := Real.rpow_add hr0 _ _
        _ = rPole ^ (-(3 / 4 : ℝ)) / rPole := by rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    rw [hsplit, hr_34]
    have hgt1 : 1 < (1 + rPole) ^ 2 := by nlinarith
    have hpos_div : 0 < (10 : ℝ) ^ 15 / rPole := by positivity
    nlinarith
  exact ⟨hall, hr_34, hw_gt, hw_eq⟩

/-- **Unconditional Fixed-Pole Non-Cancellation Theorem at `r = 10^{-20}` (Theorem 1.4(a)):**
At `w = wPole = z_{10^{-20}}`, for any holomorphic reproducing kernel `K_ν` on `G` and perturbation
measures `(μ_pos, μ_neg)` with `(μ_pos K).toReal + (μ_neg K).toReal < 1000`, the perturbation integral
has modulus `≤ 2 · 10¹¹ / rPole`, and `A(w) = L(w) - ∫_K L(ξ) K_ν(ξ, w) dλ(ξ)` satisfies
`4 · 10¹⁴ / rPole ≤ ‖A(w)‖` (in particular `A(w) ≠ 0`). -/
theorem fixed_pole_noncancellation_theorem {K_ν : ℂ → ℂ → ℂ} {ν μ_pos μ_neg : Measure ℂ}
    (hdiff : DifferentiableOn ℂ (fun ξ => K_ν ξ wPole) lensUnionG)
    (hdom : ∀ B : Set ℂ, B ⊆ lensUnionG \ perturbationK → MeasurableSet B →
      (∫ z in B, ‖K_ν z wPole‖ ^ 2) ≤ ∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν)
    (hself : (∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν) = ‖K_ν wPole wPole‖)
    (hfin_pos : μ_pos perturbationK ≠ ⊤) (hfin_neg : μ_neg perturbationK ≠ ⊤)
    (htv : (μ_pos perturbationK).toReal + (μ_neg perturbationK).toReal < 1000) :
    let corr := (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos) -
                (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg)
    let A_w := poleFactorL wPole - corr
    ‖corr‖ ≤ 2 * (10 : ℝ) ^ 11 / rPole ∧
    2 * (10 : ℝ) ^ 11 / rPole < (10 : ℝ) ^ 15 / rPole ∧
    (10 : ℝ) ^ 15 / rPole < ‖poleFactorL wPole‖ ∧
    4 * (10 : ℝ) ^ 14 / rPole ≤ ‖A_w‖ ∧
    A_w ≠ 0 := by
  dsimp only
  have hr0 : 0 < rPole := by unfold rPole; positivity
  obtain ⟨_, hK_bd⟩ := wPole_closedBall_subset_and_kernel_bound.2 hdiff hdom hself
  have hprod_bd : ∀ ξ ∈ perturbationK,
      ‖poleFactorL ξ * K_ν ξ wPole‖ ≤ 2 * (10 : ℝ) ^ 8 / rPole := by
    intro ξ hξ
    rw [norm_mul]
    have hL := (perturbationK_corner_dist_and_L_bound ξ hξ).2.2.2.2
    have hK := hK_bd ξ hξ
    calc ‖poleFactorL ξ‖ * ‖K_ν ξ wPole‖
      _ ≤ (10 : ℝ) ^ 5 * (2000 / rPole) :=
        mul_le_mul hL.le hK (norm_nonneg _) (by norm_num)
      _ = 2 * (10 : ℝ) ^ 8 / rPole := by ring
  have : Fact (μ_pos perturbationK < ⊤) := ⟨hfin_pos.lt_top⟩
  have : Fact (μ_neg perturbationK < ⊤) := ⟨hfin_neg.lt_top⟩
  have hpos_le : ‖∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos‖ ≤
      (2 * (10 : ℝ) ^ 8 / rPole) * (μ_pos perturbationK).toReal := by
    have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin_pos.lt_top hprod_bd
    simpa [Measure.real, mul_comm] using hb
  have hneg_le : ‖∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg‖ ≤
      (2 * (10 : ℝ) ^ 8 / rPole) * (μ_neg perturbationK).toReal := by
    have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin_neg.lt_top hprod_bd
    simpa [Measure.real, mul_comm] using hb
  have hcorr_le : ‖(∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos) -
      (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg)‖ ≤
      2 * (10 : ℝ) ^ 11 / rPole := by
    calc ‖(∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos) -
            (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg)‖
      _ ≤ ‖∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos‖ +
          ‖∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg‖ := norm_sub_le _ _
      _ ≤ (2 * (10 : ℝ) ^ 8 / rPole) *
            ((μ_pos perturbationK).toReal + (μ_neg perturbationK).toReal) := by linarith
      _ ≤ (2 * (10 : ℝ) ^ 8 / rPole) * 1000 :=
        mul_le_mul_of_nonneg_left htv.le (by positivity)
      _ = 2 * (10 : ℝ) ^ 11 / rPole := by ring
  have hLw_gt := poleFactorL_norm_at_wPole.2.2.1
  have hcmp : 2 * (10 : ℝ) ^ 11 / rPole < (10 : ℝ) ^ 15 / rPole :=
    div_lt_div_of_pos_right (by norm_num) hr0
  have hAw_ge : 4 * (10 : ℝ) ^ 14 / rPole ≤
      ‖poleFactorL wPole -
        ((∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos) -
         (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg))‖ := by
    have htri := norm_sub_norm_le (poleFactorL wPole)
      ((∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos) -
       (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg))
    have hgap : 4 * (10 : ℝ) ^ 14 / rPole ≤ (10 : ℝ) ^ 15 / rPole - 2 * (10 : ℝ) ^ 11 / rPole := by
      have hsub_div : (10 : ℝ) ^ 15 / rPole - 2 * (10 : ℝ) ^ 11 / rPole =
          ((10 : ℝ) ^ 15 - 2 * (10 : ℝ) ^ 11) / rPole := by ring
      rw [hsub_div]
      exact div_le_div_of_nonneg_right (by norm_num) hr0.le
    linarith
  have hAw_pos : 0 < 4 * (10 : ℝ) ^ 14 / rPole := by positivity
  refine ⟨hcorr_le, hcmp, hLw_gt, hAw_ge, ?_⟩
  exact norm_pos_iff.mp (lt_of_lt_of_le hAw_pos hAw_ge)

/-! ## 4. Synthesis: Strip Contour Limit, `h^{-1/4}` Blow-Up, and 3D Szegő Divergence -/

/-- **Full `h^{-1/4}` Blow-Up and 3D Smooth-Domain Szegő Divergence (Theorem 1.4(b)):**
On the smooth bounded connected domain `D = domainD χ ⊂ EuclideanSpace ℂ (Fin 3)` with
fixed interior pole `W_0 = torusWitnessPoint rPole 0 0 ∈ D`:
Assuming the strip contour-shift asymptotic `K_W(x, t) = c e^{(3/4)(x - t̄)} + O(e^{7x/8})` (`x < 0`),
conformal pullback `K_μ(z_h, ξ) = s'(z_h) conj(s'(ξ)) K_W(log h, log T(ξ))`, the reproducing-kernel
perturbation identity, and the torus-average Szegő trace relation, we prove:
1. `K_ν(z_h, wPole) / (c * s'(z_h) * h^{3/4}) → A(wPole)` as `h ↓ 0⁺`;
2. `∀ᶠ h in 𝓝[>] 0, stripResidueConst * (2 · 10¹⁴ / rPole) * h^{-1/4} ≤ ‖K_ν(z_h, wPole)‖`;
3. Explicit interior witness sequence `Z_seq : ℕ → EuclideanSpace ℂ (Fin 3)` (`∀ n, Z_seq n ∈ D`)
   along which `‖S_D (Z_seq n) W_0‖ → +∞`, refuting `∃ M_bd, ∀ Z ∈ D, ‖S_D Z W_0‖ ≤ M_bd`. -/
theorem fixed_pole_szego_blowup_synthesis
    {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ)
    {K_W K_μ K_ν : ℂ → ℂ → ℂ} {ν μ_pos μ_neg : Measure ℂ}
    {S_D : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) → ℂ}
    {C_rem : ℝ} (hC_rem : 0 ≤ C_rem)
    (hdiff : DifferentiableOn ℂ (fun ξ => K_ν ξ wPole) lensUnionG)
    (hdom : ∀ B : Set ℂ, B ⊆ lensUnionG \ perturbationK → MeasurableSet B →
      (∫ z in B, ‖K_ν z wPole‖ ^ 2) ≤ ∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν)
    (hself : (∫ ξ, ‖K_ν ξ wPole‖ ^ 2 ∂ν) = ‖K_ν wPole wPole‖)
    (hfin_pos : μ_pos perturbationK ≠ ⊤) (hfin_neg : μ_neg perturbationK ≠ ⊤)
    (htv : (μ_pos perturbationK).toReal + (μ_neg perturbationK).toReal < 1000)
    (hKW_pull : ∀ {h : ℝ}, 0 < h → h < 1 → ∀ ξ ∈ perturbationK ∪ ({wPole} : Set ℂ),
      K_μ (approachPoint h) ξ =
        logDerivS (approachPoint h) * conj (logDerivS ξ) *
          K_W ((Real.log h : ℝ) : ℂ) (Complex.log (mobiusT ξ)))
    (hKW_asymp : ∀ {x : ℝ}, x < 0 → ∀ ξ ∈ perturbationK ∪ ({wPole} : Set ℂ),
      ‖K_W (x : ℂ) (Complex.log (mobiusT ξ)) -
          (stripResidueConst : ℂ) *
            Complex.exp ((3 / 4 : ℂ) * ((x : ℂ) - conj (Complex.log (mobiusT ξ))))‖ ≤
        C_rem * Real.exp ((7 / 8 : ℝ) * x))
    (hpert_id : ∀ {h : ℝ}, 0 < h → h < 1 →
      IntegrableOn (fun ξ => K_μ (approachPoint h) ξ * K_ν ξ wPole) perturbationK μ_pos ∧
      IntegrableOn (fun ξ => K_μ (approachPoint h) ξ * K_ν ξ wPole) perturbationK μ_neg ∧
      IntegrableOn (fun ξ => poleFactorL ξ * K_ν ξ wPole) perturbationK μ_pos ∧
      IntegrableOn (fun ξ => poleFactorL ξ * K_ν ξ wPole) perturbationK μ_neg ∧
      K_ν (approachPoint h) wPole =
        K_μ (approachPoint h) wPole -
          ((∫ ξ in perturbationK, K_μ (approachPoint h) ξ * K_ν ξ wPole ∂μ_pos) -
           (∫ ξ in perturbationK, K_μ (approachPoint h) ξ * K_ν ξ wPole ∂μ_neg)))
    (hSzego_cont : ∀ {h : ℝ}, 0 < h → h < 1 →
      ContinuousOn (fun p : ℝ × ℝ =>
        S_D (torusWitnessPoint h p.1 p.2) (torusWitnessPoint rPole 0 0))
        (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hSzego_avg : ∀ {h : ℝ}, 0 < h → h < 1 →
      (((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) *
        (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
          S_D (torusWitnessPoint h θ₁ θ₂) (torusWitnessPoint rPole 0 0)) =
      ((((2 * Real.pi) ^ 3 * 3 * (17 / 5) : ℝ)⁻¹ : ℝ) : ℂ) * K_ν (approachPoint h) wPole) :
    let D := domainD χ
    let W₀ := torusWitnessPoint rPole 0 0
    let A_w := poleFactorL wPole -
      ((∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos) -
       (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg))
    IsOpen D ∧ IsPathConnected D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ W₀ ∈ D ∧
    Tendsto (fun h : ℝ =>
      K_ν (approachPoint h) wPole /
        ((stripResidueConst : ℂ) * logDerivS (approachPoint h) *
          (((h ^ (3 / 4 : ℝ)) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 A_w) ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0,
      stripResidueConst * (2 * (10 : ℝ) ^ 14 / rPole) * h ^ (-(1 / 4 : ℝ)) ≤
        ‖K_ν (approachPoint h) wPole‖) ∧
    (∃ Z_seq : ℕ → EuclideanSpace ℂ (Fin 3),
      (∀ n : ℕ, Z_seq n ∈ D) ∧
      Tendsto (fun n : ℕ => ‖S_D (Z_seq n) W₀‖) atTop atTop) ∧
    ¬(∃ M_bd : ℝ, ∀ Z ∈ D, ‖S_D Z W₀‖ ≤ M_bd) := by
  dsimp only
  have hr0 : 0 < rPole := by unfold rPole; positivity
  have hc_pos : 0 < stripResidueConst := strip_laplace_weight_and_simple_pole.2.2.2.2.2
  have hc_ne : (stripResidueConst : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  obtain ⟨_, hK_bd⟩ := wPole_closedBall_subset_and_kernel_bound.2 hdiff hdom hself
  obtain ⟨_, _, _, hAw_ge, _⟩ :=
    fixed_pole_noncancellation_theorem hdiff hdom hself hfin_pos hfin_neg htv
  set A_w := poleFactorL wPole -
    ((∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos) -
     (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg))
  -- Step 1: Uniform O(h^{1/8}) convergence of K_μ(z_h, ξ) / D(h) -> poleFactorL ξ on K ∪ {wPole}
  set S_max := max (10000 / 9 : ℝ) ((1 + rPole) ^ 2 / rPole)
  have hS_max_pos : 0 < S_max := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlogS_bd : ∀ ξ ∈ perturbationK ∪ ({wPole} : Set ℂ), ‖logDerivS ξ‖ ≤ S_max := by
    intro ξ hξ
    rcases hξ with hξK | hξw
    · obtain ⟨hp_lo, hq_lo, _, _, _⟩ := perturbationK_corner_dist_and_L_bound ξ hξK
      have hzp : ξ - Complex.I / 2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp_lo)
      have hzq : ξ + Complex.I / 2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hq_lo)
      rw [(logDerivS_eq hzp hzq).2]
      have hprod : (3 / 100 : ℝ) ^ 2 ≤ ‖ξ - Complex.I / 2‖ * ‖ξ + Complex.I / 2‖ := by
        nlinarith [hp_lo, hq_lo]
      have h1 : 1 / (‖ξ - Complex.I / 2‖ * ‖ξ + Complex.I / 2‖) ≤ 10000 / 9 := by
        calc 1 / (‖ξ - Complex.I / 2‖ * ‖ξ + Complex.I / 2‖)
          _ ≤ 1 / ((3 / 100 : ℝ) ^ 2) := one_div_le_one_div_of_le (by norm_num) hprod
          _ = 10000 / 9 := by norm_num
      exact le_trans h1 (le_max_left _ _)
    · rw [Set.mem_singleton_iff] at hξw
      subst hξw
      unfold wPole
      rw [(mobius_cusp_and_ray.1 rPole hr0).2.2]
      exact le_max_right _ _
  let D_norm : ℝ → ℂ := fun h =>
    (stripResidueConst : ℂ) * logDerivS (approachPoint h) * (((h ^ (3 / 4 : ℝ)) : ℝ) : ℂ)
  have hKμ_err : ∀ {h : ℝ}, 0 < h → h < 1 → ∀ ξ ∈ perturbationK ∪ ({wPole} : Set ℂ),
      ‖K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ‖ ≤
        (S_max * C_rem / stripResidueConst) * h ^ (1 / 8 : ℝ) := by
    intro h hh0 hh1 ξ hξ
    have hlog_neg : Real.log h < 0 := Real.log_neg hh0 hh1
    have hs_ne : logDerivS (approachPoint h) ≠ 0 := by
      have hn := (mobius_cusp_and_ray.1 h hh0).2.2
      exact norm_pos_iff.mp (by rw [hn]; positivity)
    have hh34_pos : 0 < h ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hh0 _
    have hh34_ne : (((h ^ (3 / 4 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hh34_pos.ne'
    -- Rewrite Complex.exp ((3/4)*(log h - conj(log T ξ))) = h^{3/4} * conj(exp(-(3/4) log T ξ))
    have hexp_split : Complex.exp ((3 / 4 : ℂ) * (((Real.log h : ℝ) : ℂ) -
          conj (Complex.log (mobiusT ξ)))) =
        (((h ^ (3 / 4 : ℝ)) : ℝ) : ℂ) *
          conj (Complex.exp (-(3 / 4 : ℂ) * Complex.log (mobiusT ξ))) := by
      rw [mul_sub, sub_eq_add_neg, Complex.exp_add]
      have h1 : Complex.exp ((3 / 4 : ℂ) * ((Real.log h : ℝ) : ℂ)) =
          (((h ^ (3 / 4 : ℝ)) : ℝ) : ℂ) := by
        have hc : (3 / 4 : ℂ) * ((Real.log h : ℝ) : ℂ) =
            (((3 / 4 : ℝ) * Real.log h : ℝ) : ℂ) := by push_cast; ring
        rw [hc, ← Complex.ofReal_exp, Real.rpow_def_of_pos hh0]
        ring_nf
      have h2 : Complex.exp (-((3 / 4 : ℂ) * conj (Complex.log (mobiusT ξ)))) =
          conj (Complex.exp (-(3 / 4 : ℂ) * Complex.log (mobiusT ξ))) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_neg, map_div₀, map_ofNat]
        ring
      rw [h1, h2]
    have hquot_id : K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ =
        conj (logDerivS ξ) *
          (K_W ((Real.log h : ℝ) : ℂ) (Complex.log (mobiusT ξ)) -
            (stripResidueConst : ℂ) *
              Complex.exp ((3 / 4 : ℂ) * (((Real.log h : ℝ) : ℂ) -
                conj (Complex.log (mobiusT ξ))))) /
          ((stripResidueConst : ℂ) * (((h ^ (3 / 4 : ℝ)) : ℝ) : ℂ)) := by
      rw [hKW_pull hh0 hh1 ξ hξ]
      unfold poleFactorL
      simp only [D_norm]
      rw [hexp_split, map_mul]
      field_simp [hc_ne, hs_ne, hh34_ne]
    rw [hquot_id, norm_div, norm_mul, Complex.norm_conj, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh34_pos]
    have hasym := hKW_asymp hlog_neg ξ hξ
    have hexp_78 : Real.exp ((7 / 8 : ℝ) * Real.log h) / h ^ (3 / 4 : ℝ) = h ^ (1 / 8 : ℝ) := by
      rw [mul_comm (7 / 8 : ℝ), ← Real.rpow_def_of_pos hh0, div_eq_mul_inv,
          ← Real.rpow_neg hh0.le, ← Real.rpow_add hh0]
      norm_num
    have hnum_le : ‖logDerivS ξ‖ *
        ‖K_W ((Real.log h : ℝ) : ℂ) (Complex.log (mobiusT ξ)) -
            (stripResidueConst : ℂ) *
              Complex.exp ((3 / 4 : ℂ) * (((Real.log h : ℝ) : ℂ) -
                conj (Complex.log (mobiusT ξ))))‖ ≤
        S_max * (C_rem * Real.exp ((7 / 8 : ℝ) * Real.log h)) :=
      mul_le_mul (hlogS_bd ξ hξ) hasym (norm_nonneg _) hS_max_pos.le
    calc ‖logDerivS ξ‖ *
          ‖K_W ((Real.log h : ℝ) : ℂ) (Complex.log (mobiusT ξ)) -
              (stripResidueConst : ℂ) *
                Complex.exp ((3 / 4 : ℂ) * (((Real.log h : ℝ) : ℂ) -
                  conj (Complex.log (mobiusT ξ))))‖ /
          (stripResidueConst * h ^ (3 / 4 : ℝ))
      _ ≤ S_max * (C_rem * Real.exp ((7 / 8 : ℝ) * Real.log h)) /
            (stripResidueConst * h ^ (3 / 4 : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (S_max * C_rem / stripResidueConst) *
            (Real.exp ((7 / 8 : ℝ) * Real.log h) / h ^ (3 / 4 : ℝ)) := by ring
      _ = (S_max * C_rem / stripResidueConst) * h ^ (1 / 8 : ℝ) := by rw [hexp_78]
  -- Step 2: Bound |K_ν(z_h, w) / D(h) - A_w| ≤ E_tot * h^{1/8} for h ∈ (0, 1)
  set E_0 := S_max * C_rem / stripResidueConst
  have hE0_nn : 0 ≤ E_0 := by positivity
  set E_tot := E_0 * (1 + (2000 / rPole) * 1000)
  have hKν_err : ∀ {h : ℝ}, 0 < h → h < 1 →
      ‖K_ν (approachPoint h) wPole / D_norm h - A_w‖ ≤ E_tot * h ^ (1 / 8 : ℝ) := by
    intro h hh0 hh1
    obtain ⟨hi_p1, hi_n1, hi_p2, hi_n2, hpid⟩ := hpert_id hh0 hh1
    have hDh_ne : D_norm h ≠ 0 := by
      simp only [D_norm]
      have hs_ne : logDerivS (approachPoint h) ≠ 0 :=
        norm_pos_iff.mp (by rw [(mobius_cusp_and_ray.1 h hh0).2.2]; positivity)
      have hh34_ne : (((h ^ (3 / 4 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hh0 _).ne'
      exact mul_ne_zero (mul_ne_zero hc_ne hs_ne) hh34_ne
    have hdiff_id : K_ν (approachPoint h) wPole / D_norm h - A_w =
        (K_μ (approachPoint h) wPole / D_norm h - poleFactorL wPole) -
        ((∫ ξ in perturbationK, (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) *
            K_ν ξ wPole ∂μ_pos) -
         (∫ ξ in perturbationK, (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) *
            K_ν ξ wPole ∂μ_neg)) := by
      rw [hpid]
      have hp_int : (∫ ξ in perturbationK, (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) *
            K_ν ξ wPole ∂μ_pos) =
          (∫ ξ in perturbationK, K_μ (approachPoint h) ξ * K_ν ξ wPole ∂μ_pos) / D_norm h -
          (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_pos) := by
        have hfn : (fun ξ => (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole) =
            fun ξ => (K_μ (approachPoint h) ξ * K_ν ξ wPole) / D_norm h -
              poleFactorL ξ * K_ν ξ wPole := by
          ext ξ; ring
        rw [hfn, integral_sub (hi_p1.div_const (D_norm h)) hi_p2, MeasureTheory.integral_div]
      have hn_int : (∫ ξ in perturbationK, (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) *
            K_ν ξ wPole ∂μ_neg) =
          (∫ ξ in perturbationK, K_μ (approachPoint h) ξ * K_ν ξ wPole ∂μ_neg) / D_norm h -
          (∫ ξ in perturbationK, poleFactorL ξ * K_ν ξ wPole ∂μ_neg) := by
        have hfn : (fun ξ => (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole) =
            fun ξ => (K_μ (approachPoint h) ξ * K_ν ξ wPole) / D_norm h -
              poleFactorL ξ * K_ν ξ wPole := by
          ext ξ; ring
        rw [hfn, integral_sub (hi_n1.div_const (D_norm h)) hi_n2, MeasureTheory.integral_div]
      rw [hp_int, hn_int]
      simp only [A_w]
      field_simp [hDh_ne]
      ring
    rw [hdiff_id]
    have herr_w := hKμ_err hh0 hh1 wPole (Set.mem_union_right _ (Set.mem_singleton wPole))
    have hpt_K : ∀ ξ ∈ perturbationK,
        ‖(K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole‖ ≤
          (E_0 * h ^ (1 / 8 : ℝ)) * (2000 / rPole) := by
      intro ξ hξ
      rw [norm_mul]
      exact mul_le_mul (hKμ_err hh0 hh1 ξ (Set.mem_union_left _ hξ))
        (hK_bd ξ hξ) (norm_nonneg _) (mul_nonneg hE0_nn (Real.rpow_nonneg hh0.le _))
    have : Fact (μ_pos perturbationK < ⊤) := ⟨hfin_pos.lt_top⟩
    have : Fact (μ_neg perturbationK < ⊤) := ⟨hfin_neg.lt_top⟩
    have hp_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin_pos.lt_top hpt_K
    have hn_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin_neg.lt_top hpt_K
    simp only [Measure.real] at hp_le hn_le
    have hsub_K_le : ‖(∫ ξ in perturbationK,
          (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_pos) -
        (∫ ξ in perturbationK,
          (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_neg)‖ ≤
        (E_0 * h ^ (1 / 8 : ℝ)) * (2000 / rPole) * 1000 := by
      have hc_nn : 0 ≤ (E_0 * h ^ (1 / 8 : ℝ)) * (2000 / rPole) := by
        exact mul_nonneg (mul_nonneg hE0_nn (Real.rpow_nonneg hh0.le _)) (by positivity)
      calc ‖(∫ ξ in perturbationK,
              (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_pos) -
            (∫ ξ in perturbationK,
              (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_neg)‖
        _ ≤ ‖∫ ξ in perturbationK,
              (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_pos‖ +
            ‖∫ ξ in perturbationK,
              (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_neg‖ :=
          norm_sub_le _ _
        _ ≤ ((μ_pos perturbationK).toReal + (μ_neg perturbationK).toReal) *
              ((E_0 * h ^ (1 / 8 : ℝ)) * (2000 / rPole)) := by linarith
        _ ≤ 1000 * ((E_0 * h ^ (1 / 8 : ℝ)) * (2000 / rPole)) :=
          mul_le_mul_of_nonneg_right htv.le hc_nn
        _ = (E_0 * h ^ (1 / 8 : ℝ)) * (2000 / rPole) * 1000 := by ring
    calc ‖(K_μ (approachPoint h) wPole / D_norm h - poleFactorL wPole) -
          ((∫ ξ in perturbationK,
              (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_pos) -
           (∫ ξ in perturbationK,
              (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_neg))‖
      _ ≤ ‖K_μ (approachPoint h) wPole / D_norm h - poleFactorL wPole‖ +
          ‖(∫ ξ in perturbationK,
              (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_pos) -
            (∫ ξ in perturbationK,
              (K_μ (approachPoint h) ξ / D_norm h - poleFactorL ξ) * K_ν ξ wPole ∂μ_neg)‖ :=
        norm_sub_le _ _
      _ ≤ E_0 * h ^ (1 / 8 : ℝ) + (E_0 * h ^ (1 / 8 : ℝ)) * (2000 / rPole) * 1000 :=
        add_le_add herr_w hsub_K_le
      _ = E_tot * h ^ (1 / 8 : ℝ) := by simp only [E_tot]; ring
  -- Deduce Tendsto to A_w as h -> 0⁺
  have htend_Aw : Tendsto (fun h : ℝ => K_ν (approachPoint h) wPole / D_norm h)
      (𝓝[>] 0) (𝓝 A_w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0_lim : Tendsto (fun h : ℝ => E_tot * h ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hp : Tendsto (fun h : ℝ => h ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun h : ℝ => h ^ (1 / 8 : ℝ)) 0 :=
          Real.continuousAt_rpow_const 0 (1 / 8) (Or.inr (by norm_num))
        simpa [Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0)] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hp.const_mul E_tot
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0_lim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with h hh
    exact hKν_err hh.1 hh.2
  -- Step 3: Explicit h^{-1/4} lower bound for h in 𝓝[>] 0
  have hnorm_Dh : ∀ {h : ℝ}, 0 < h →
      stripResidueConst * h ^ (-(1 / 4 : ℝ)) ≤ ‖D_norm h‖ := by
    intro h hh0
    simp only [D_norm, norm_mul, (mobius_cusp_and_ray.1 h hh0).2.2,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
      abs_of_pos (Real.rpow_pos_of_pos hh0 _)]
    have hpow : ((1 + h) ^ 2 / h) * h ^ (3 / 4 : ℝ) = (1 + h) ^ 2 * h ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one h, ← Real.rpow_add hh0]
      norm_num
    have h1h : 1 ≤ (1 + h) ^ 2 := by nlinarith
    calc stripResidueConst * h ^ (-(1 / 4 : ℝ))
      _ ≤ stripResidueConst * ((1 + h) ^ 2 * h ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (Real.rpow_nonneg hh0.le _) h1h) hc_pos.le
      _ = stripResidueConst * ((1 + h) ^ 2 / h) * h ^ (3 / 4 : ℝ) := by rw [← hpow]; ring
  have hblowup_ev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      stripResidueConst * (2 * (10 : ℝ) ^ 14 / rPole) * h ^ (-(1 / 4 : ℝ)) ≤
        ‖K_ν (approachPoint h) wPole‖ := by
    have hlim_norm := htend_Aw.norm
    have hgt_half : 2 * (10 : ℝ) ^ 14 / rPole < ‖A_w‖ :=
      lt_of_lt_of_le (div_lt_div_of_pos_right (by norm_num) hr0) hAw_ge
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
      hlim_norm.eventually (Ioi_mem_nhds hgt_half)] with h hh hquot_gt
    change 2 * (10 : ℝ) ^ 14 / rPole < ‖K_ν (approachPoint h) wPole / D_norm h‖ at hquot_gt
    rw [norm_div] at hquot_gt
    have hDh_pos : 0 < ‖D_norm h‖ :=
      lt_of_lt_of_le (mul_pos hc_pos (Real.rpow_pos_of_pos hh.1 _)) (hnorm_Dh hh.1)
    have hm1 := (lt_div_iff₀ hDh_pos).mp hquot_gt
    have hm2 := mul_le_mul_of_nonneg_left (hnorm_Dh hh.1) (by positivity : 0 ≤ 2 * (10 : ℝ) ^ 14 / rPole)
    linarith
  -- Step 4: Construct interior witness sequence Z_seq n ∈ D with ‖S_D (Z_seq n) W₀‖ -> +∞
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.mem_nhdsWithin_iff.mp hblowup_ev
  set δ₀ := min (1 / 2 : ℝ) (δ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let h_seq : ℕ → ℝ := fun n => δ₀ * ((1 / 2 : ℝ) ^ (n + 1))
  have hh_pos : ∀ n : ℕ, 0 < h_seq n := fun n => by positivity
  have hh_lt_δ₀ : ∀ n : ℕ, h_seq n ≤ δ₀ / 2 := by
    intro n
    simp only [h_seq, pow_succ']
    have hp_le : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hh_lt1 : ∀ n : ℕ, h_seq n < 1 := fun n =>
    lt_of_le_of_lt (hh_lt_δ₀ n) (by linarith)
  have hh_in_ball : ∀ n : ℕ, h_seq n ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
    intro n
    refine ⟨?_, hh_pos n⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hh_pos n)]
    have hle : δ₀ ≤ δ / 2 := min_le_right _ _
    linarith [hh_lt_δ₀ n]
  -- Choose maximizing angle pair (θ₁_n, θ₂_n) on [0, 2π]² for each n via torus_average_le_max
  have hex_angles : ∀ n : ℕ, ∃ p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      (((2 * Real.pi) ^ 3 * 3 * (17 / 5) : ℝ)⁻¹) *
        (stripResidueConst * (2 * (10 : ℝ) ^ 14 / rPole)) * (h_seq n) ^ (-(1 / 4 : ℝ)) ≤
      ‖S_D (torusWitnessPoint (h_seq n) p.1 p.2) (torusWitnessPoint rPole 0 0)‖ := by
    intro n
    obtain ⟨p, hpS, _, havg_le, _⟩ := torus_average_le_max (hSzego_cont (hh_pos n) (hh_lt1 n))
    rw [hSzego_avg (hh_pos n) (hh_lt1 n), norm_mul, Complex.norm_real,
        Real.norm_eq_abs] at havg_le
    have hC_pos : 0 < ((2 * Real.pi) ^ 3 * 3 * (17 / 5) : ℝ)⁻¹ := by positivity
    rw [abs_of_pos hC_pos] at havg_le
    have hknu := hδ_bound (hh_in_ball n)
    refine ⟨p, hpS, ?_⟩
    calc (((2 * Real.pi) ^ 3 * 3 * (17 / 5) : ℝ)⁻¹) *
            (stripResidueConst * (2 * (10 : ℝ) ^ 14 / rPole)) * (h_seq n) ^ (-(1 / 4 : ℝ))
      _ = (((2 * Real.pi) ^ 3 * 3 * (17 / 5) : ℝ)⁻¹) *
            (stripResidueConst * (2 * (10 : ℝ) ^ 14 / rPole) * (h_seq n) ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ (((2 * Real.pi) ^ 3 * 3 * (17 / 5) : ℝ)⁻¹) * ‖K_ν (approachPoint (h_seq n)) wPole‖ :=
        mul_le_mul_of_nonneg_left hknu hC_pos.le
      _ ≤ ‖S_D (torusWitnessPoint (h_seq n) p.1 p.2) (torusWitnessPoint rPole 0 0)‖ := havg_le
  choose p_seq hp_seq using hex_angles
  let Z_seq : ℕ → EuclideanSpace ℂ (Fin 3) :=
    fun n => torusWitnessPoint (h_seq n) (p_seq n).1 (p_seq n).2
  have hZ_in_D : ∀ n : ℕ, Z_seq n ∈ domainD χ :=
    fun n => torusWitnessPoint_mem_domainD hχ (hh_pos n) (p_seq n).1 (p_seq n).2
  -- Show (h_seq n)^{-1/4} -> +∞, hence ‖S_D (Z_seq n) W₀‖ -> +∞
  have hdiv : Tendsto (fun n : ℕ => ‖S_D (Z_seq n) (torusWitnessPoint rPole 0 0)‖) atTop atTop := by
    set K_pos := (((2 * Real.pi) ^ 3 * 3 * (17 / 5) : ℝ)⁻¹) *
      (stripResidueConst * (2 * (10 : ℝ) ^ 14 / rPole)) * δ₀ ^ (-(1 / 4 : ℝ))
    have hK_pos : 0 < K_pos := by positivity
    -- Note (h_seq n)^{-1/4} = δ₀^{-1/4} * (2^{1/4})^{n+1}
    have hrpow_seq : ∀ n : ℕ,
        (((2 * Real.pi) ^ 3 * 3 * (17 / 5) : ℝ)⁻¹) *
          (stripResidueConst * (2 * (10 : ℝ) ^ 14 / rPole)) * (h_seq n) ^ (-(1 / 4 : ℝ)) =
        K_pos * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (n + 1) := by
      intro n
      simp only [h_seq, K_pos]
      rw [Real.mul_rpow hδ₀_pos.le (by positivity)]
      have h2_pow : ((1 / 2 : ℝ) ^ (n + 1)) ^ (-(1 / 4 : ℝ)) =
          ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (n + 1) := by
        rw [one_div, inv_pow, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_comm ((n + 1 : ℕ) : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [h2_pow]
      ring
    have h2_gt1 : 1 < (2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have hgeom_top : Tendsto (fun n : ℕ => K_pos * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (n + 1))
        atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt h2_gt1).comp (tendsto_add_atTop_nat 1)).const_mul_atTop'
        hK_pos
    refine tendsto_atTop_mono (fun n => ?_) hgeom_top
    rw [← hrpow_seq n]
    exact (hp_seq n).2
  have hno_bd : ¬(∃ M_bd : ℝ, ∀ Z ∈ domainD χ,
      ‖S_D Z (torusWitnessPoint rPole 0 0)‖ ≤ M_bd) := by
    rintro ⟨M_bd, hM⟩
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hdiv (M_bd + 1)).exists
    have hle := hM (Z_seq N) (hZ_in_D N)
    linarith
  exact ⟨isOpen_domainD hχ, isPathConnected_domainD hχ, isConnected_domainD hχ,
    isBounded_domainD hχ, torusWitnessPoint_mem_domainD hχ hr0 0 0,
    htend_Aw, hblowup_ev, ⟨Z_seq, hZ_in_D, hdiv⟩, hno_bd⟩

end SzegoFixedPoleSmooth
