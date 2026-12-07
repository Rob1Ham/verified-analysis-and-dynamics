/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Pointwise Ball-to-Heat Comparison, Optimality, and Weak-Type `(1, 1)` Transfer

This file formalizes the optimal pointwise comparison between centered Euclidean-ball averages
and the heat semigroup across all dimensions `n ≥ 1`, its sharpness, and the conditional transfer
from the heat maximal weak-type `(1, 1)` bound to the centered Hardy–Littlewood maximal weak-type
`(1, 1)` bound (`Spector & Stockdale 2026`, `arXiv:2609.05377v2`, where `HeatMaximalWeakBound`
is kept as an explicit `Prop` hypothesis):

1. Upper bound of Stirling type `Γ(n/2 + 1) ≤ √(π e / 2) √n (n / (2e))^{n/2}` (`n ≥ 1`),
   with equality at `n = 1`, and monotonicity `A_2 = e ≤ A_n` (`n ≥ 2`).
2. Pointwise kernel comparison `1_{B(0,r)} / |B(0,r)| ≤ A_n h_{r²/(2n)} ≤ √(π e / 2) √n h_{r²/(2n)}`
   and optimality of `A_n = Γ(n/2 + 1) (2e / n)^{n/2}` in dimension `n` and `√(π e / 2)` at `n = 1`.
3. Pointwise maximal comparison `ℳ f(x) ≤ A_n ℋ_* |f|(x) ≤ √(π e / 2) √n ℋ_* |f|(x)` for every
   `f: ℝⁿ → ℝ` and `x ∈ ℝⁿ`, agreement with `sup_{t > 0} |H_t |f|(x)|` on `L¹(ℝⁿ)`, and
   non-vacuity `ℋ_* |f|(x) ≤ M` for `|f| ≤ M`.
4. Unconditional transfer `HeatMaximalWeakBound → SpectorStockdaleMainTheorem`.
-/
import EuclideanMaximal.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Real

namespace EuclideanMaximal

/-! ## 1. Transparent `Prop` Statements from Spector–Stockdale (`arXiv:2609.05377v2`) -/

/-- **Theorem 1.1 of Spector–Stockdale (`arXiv:2609.05377v2`, statement as an explicit `Prop`).**
There is an absolute constant `C > 0` such that for every `n ≥ 1` and every `f ∈ L¹(ℝⁿ)`,
`‖ℳ f‖_{L^{1,∞}} ≤ C √n log(1 + n) ‖f‖_{L¹}`. -/
def SpectorStockdaleMainTheorem : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
    weakL1 volume (hlMaximal n f)
      ≤ ENNReal.ofReal (C * √(n : ℝ) * Real.log (1 + n)) * ∫⁻ x, ‖f x‖ₑ

/-- **Theorem 1.2 of Spector–Stockdale (`arXiv:2609.05377v2`, kept as a transparent `Prop`).**
There is an absolute constant `C > 0` such that for every `n ≥ 1` and every `f ∈ L¹(ℝⁿ)`,
`‖ℋ_* f‖_{L^{1,∞}} ≤ C log(1 + n) ‖f‖_{L¹}`. -/
def HeatMaximalWeakBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
    weakL1 volume (heatMaximal n f)
      ≤ ENNReal.ofReal (C * Real.log (1 + n)) * ∫⁻ x, ‖f x‖ₑ

/-- **Inequality (1.4) of Spector–Stockdale (`arXiv:2609.05377v2`).**
There is an absolute constant `C > 0` with `ℳ f(x) ≤ C √n · sup_{t > 0} (h_t ∗ |f|)(x)` for every
`n ≥ 1`, every `f`, and every `x`. -/
def PointwiseHeatComparison : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)),
    hlMaximal n f x ≤ ENNReal.ofReal (C * √(n : ℝ)) * heatMaximalAbs n f x

/-! ## 2. Stirling-Type Upper Bound for `Γ(n/2 + 1)` -/

/-- `2 / (2x + 1) ≤ log (1 + 1/x)` for `x > 0`. -/
theorem two_div_le_log_one_add_inv {x : ℝ} (hx : 0 < x) :
    2 / (2 * x + 1) ≤ Real.log (1 + x⁻¹) := by
  have h := Real.hasSum_log_one_add_inv hx
  have h0 := le_hasSum h 0 (fun k _ => by positivity)
  have e : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * x + 1)) ^ (2 * 0 + 1)
      = 2 / (2 * x + 1) := by
    norm_num
    ring
  rw [e] at h0
  exact h0

/-- `1 ≤ (x + 1/2) (log (x + 1) - log x)` for `x > 0`. -/
theorem one_le_mul_log_sub_log {x : ℝ} (hx : 0 < x) :
    1 ≤ (x + 1 / 2) * (Real.log (x + 1) - Real.log x) := by
  have h := two_div_le_log_one_add_inv hx
  have e : Real.log (1 + x⁻¹) = Real.log (x + 1) - Real.log x := by
    rw [← Real.log_div (by positivity) hx.ne']
    congr 1
    field_simp
  rw [e] at h
  have h2 : (0 : ℝ) < 2 * x + 1 := by positivity
  have h3 : (x + 1 / 2) * (2 / (2 * x + 1)) = 1 := by
    field_simp
  calc (1 : ℝ) = (x + 1 / 2) * (2 / (2 * x + 1)) := h3.symm
    _ ≤ (x + 1 / 2) * (Real.log (x + 1) - Real.log x) :=
        mul_le_mul_of_nonneg_left h (by positivity)

/-- The Stirling majorant `G x = √(2x) (x/e)^x`. -/
noncomputable def stirlingMajorant (x : ℝ) : ℝ := √(2 * x) * (x / rexp 1) ^ x

theorem stirlingMajorant_pos {x : ℝ} (hx : 0 < x) : 0 < stirlingMajorant x := by
  unfold stirlingMajorant
  positivity

/-- `(x + 1) G x ≤ G (x + 1)`. -/
theorem stirlingMajorant_step {x : ℝ} (hx : 0 < x) :
    (x + 1) * stirlingMajorant x ≤ stirlingMajorant (x + 1) := by
  have key := one_le_mul_log_sub_log hx
  have hx1 : 0 < x + 1 := by positivity
  have hL : 0 < (x + 1) * stirlingMajorant x := mul_pos hx1 (stirlingMajorant_pos hx)
  have hR : 0 < stirlingMajorant (x + 1) := stirlingMajorant_pos hx1
  rw [← Real.log_le_log_iff hL hR]
  unfold stirlingMajorant
  have e1 : Real.log ((x + 1) * (√(2 * x) * (x / rexp 1) ^ x))
      = Real.log (x + 1) + ((Real.log 2 + Real.log x) / 2 + x * (Real.log x - 1)) := by
    rw [Real.log_mul hx1.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hx.ne',
      Real.log_rpow (by positivity), Real.log_div hx.ne' (by positivity), Real.log_exp]
  have e2 : Real.log (√(2 * (x + 1)) * ((x + 1) / rexp 1) ^ (x + 1))
      = (Real.log 2 + Real.log (x + 1)) / 2 + (x + 1) * (Real.log (x + 1) - 1) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hx1.ne',
      Real.log_rpow (by positivity), Real.log_div hx1.ne' (by positivity), Real.log_exp]
  rw [e1, e2]
  nlinarith [key]

theorem sqrt_pi_exp_half_pos : 0 < √(π * rexp 1 / 2) := by positivity

/-- One induction step: from `Γ(x+1) ≤ C G(x)` to `Γ(x+2) ≤ C G(x+1)`. -/
theorem Gamma_le_stirlingMajorant_step {x C : ℝ} (hx : 0 < x) (hC : 0 ≤ C)
    (h : Real.Gamma (x + 1) ≤ C * stirlingMajorant x) :
    Real.Gamma (x + 1 + 1) ≤ C * stirlingMajorant (x + 1) := by
  have hx1 : 0 < x + 1 := by positivity
  rw [Real.Gamma_add_one hx1.ne']
  calc (x + 1) * Real.Gamma (x + 1) ≤ (x + 1) * (C * stirlingMajorant x) :=
        mul_le_mul_of_nonneg_left h hx1.le
    _ = C * ((x + 1) * stirlingMajorant x) := by ring
    _ ≤ C * stirlingMajorant (x + 1) := mul_le_mul_of_nonneg_left (stirlingMajorant_step hx) hC

/-- Base case `n = 1`, with equality: `Γ(3/2) = √π / 2 = √(π e / 2) · G(1/2)`. -/
theorem Gamma_base_one :
    Real.Gamma (1 / 2 + 1) = √(π * rexp 1 / 2) * stirlingMajorant (1 / 2) := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  unfold stirlingMajorant
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  have e : π * rexp 1 / 2 * (2 * (1 / 2) * (1 / 2 / rexp 1)) = π / 2 ^ 2 := by
    field_simp
  rw [e, Real.sqrt_div pi_pos.le, Real.sqrt_sq (by norm_num)]
  ring

/-- Base case `n = 2`: `Γ(2) = 1 ≤ √(π e / 2) · G(1) = √(π / e)`. -/
theorem Gamma_base_two :
    Real.Gamma (1 + 1) ≤ √(π * rexp 1 / 2) * stirlingMajorant 1 := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  unfold stirlingMajorant
  rw [Real.rpow_one, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
  have he : rexp 1 ≤ π := by
    have := Real.exp_one_lt_d9
    have := Real.pi_gt_three
    linarith
  have h1 : rexp 1 ≤ √(π * rexp 1 / 2 * (2 * 1)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.exp_pos 1]
  have h2 : (0 : ℝ) < rexp 1 := Real.exp_pos 1
  calc (1 : ℝ) = rexp 1 * (1 / rexp 1) := by field_simp
    _ ≤ √(π * rexp 1 / 2 * (2 * 1)) * (1 / rexp 1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

/-- `Γ(x + 1) ≤ √(π e / 2) · G(x)` at every positive half-integer `x = (m + 1)/2`. -/
theorem Gamma_le_stirlingMajorant (m : ℕ) :
    Real.Gamma (((m : ℝ) + 1) / 2 + 1)
      ≤ √(π * rexp 1 / 2) * stirlingMajorant (((m : ℝ) + 1) / 2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    have := Gamma_base_one
    norm_num at this ⊢
    exact this.le
  | one =>
    have := Gamma_base_two
    norm_num at this ⊢
    exact this
  | more m ih _ =>
    have hx : 0 < ((m : ℝ) + 1) / 2 := by positivity
    have h := Gamma_le_stirlingMajorant_step hx sqrt_pi_exp_half_pos.le ih
    have e : (((m + 2 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 1) / 2 + 1 := by
      push_cast
      ring
    rw [e]
    exact h

/-- **Stirling-type Gamma bound:** for every integer `n ≥ 1`,
`Γ(n/2 + 1) ≤ √(π e / 2) · √n · (n / (2e))^{n/2}`. -/
theorem Gamma_half_add_one_le (n : ℕ) (hn : 0 < n) :
    Real.Gamma ((n : ℝ) / 2 + 1)
      ≤ √(π * rexp 1 / 2) * (√(n : ℝ) * ((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Gamma_le_stirlingMajorant m
  unfold stirlingMajorant at h
  have e1 : (2 : ℝ) * (((m : ℝ) + 1) / 2) = ((m + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  have e2 : ((m : ℝ) + 1) / 2 / rexp 1 = ((m + 1 : ℕ) : ℝ) / (2 * rexp 1) := by
    push_cast
    field_simp
  have e3 : ((m : ℝ) + 1) / 2 = ((m + 1 : ℕ) : ℝ) / 2 := by
    push_cast
    ring
  rw [e1, e2, e3] at h
  exact h

theorem A_n_le_sqrt_pi_exp_half_mul_sqrt (n : ℕ) (hn : 0 < n) :
    A_n n ≤ √(π * rexp 1 / 2) * √(n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold A_n
  have hpow : 0 < ((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2) := by positivity
  have hinv : (2 * rexp 1 / (n : ℝ)) ^ ((n : ℝ) / 2) =
      (((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpow]
  simpa [mul_assoc] using Gamma_half_add_one_le n hn

/-! ## 3. Kernel Inequality and Sharpness -/

private theorem heatKernel_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heatKernel n t y := by
  unfold heatKernel
  positivity

theorem heatKernel_pos (n : ℕ) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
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

/-- Unit mass normalization `∫ h_t = 1` for `t > 0`. -/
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
  have e2 : π / (1 / (4 * t)) = 4 * π * t := by
    field_simp
  rw [e2, ← Real.rpow_add (by positivity)]
  simp

/-- Value of the heat kernel on the sphere `|y| = r` at the optimal time `t = r²/(2n)`. -/
theorem heat_value_at_optimal_time (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (4 * π * (r ^ 2 / (2 * n))) ^ (-((n : ℝ) / 2)) * rexp (-((n : ℝ) / 2))
      = ((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2) / (r ^ n * √π ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e0 : 4 * π * (r ^ 2 / (2 * n)) = 2 * π * r ^ 2 / n := by
    field_simp
    ring
  rw [e0]
  have hL : 0 < (2 * π * r ^ 2 / n) ^ (-((n : ℝ) / 2)) * rexp (-((n : ℝ) / 2)) := by positivity
  have hR : 0 < ((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2) / (r ^ n * √π ^ n) := by positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.2 hL) (Set.mem_Ioi.2 hR)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_rpow (by positivity), Real.log_div (by positivity) hn'.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) pi_pos.ne',
    Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_div hn'.ne' (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_sqrt pi_pos.le]
  push_cast
  ring

theorem volume_real_ball (n : ℕ) (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    volume.real (Metric.ball x r) = r ^ n * (√π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]

theorem heatKernel_ge_on_ball (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :
    ((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2) / (r ^ n * √π ^ n)
      ≤ heatKernel n (r ^ 2 / (2 * n)) y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hyr : ‖y‖ < r := by simpa using hy
  have hexp : rexp (-((n : ℝ) / 2)) ≤ rexp (-‖y‖ ^ 2 / (4 * (r ^ 2 / (2 * n)))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    have e : (n : ℝ) / 2 * (4 * (r ^ 2 / (2 * n))) = r ^ 2 := by
      field_simp
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg y) hyr.le 2
  rw [← heat_value_at_optimal_time n hn hr]
  unfold heatKernel
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Pointwise kernel inequality with universal constant `√(π e / 2) √n`. -/
theorem ball_kernel_le_heatKernel (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin n)) :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
        (fun _ => (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹) y
      ≤ √(π * rexp 1 / 2) * √(n : ℝ) * heatKernel n (r ^ 2 / (2 * n)) y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < r ^ 2 / (2 * (n : ℝ)) := by positivity
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  · rw [Set.indicator_of_mem hy, volume_real_ball n hn 0 hr]
    have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hden : 0 < r ^ n * √π ^ n := by positivity
    have e1 : (r ^ n * (√π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)))⁻¹
        = Real.Gamma ((n : ℝ) / 2 + 1) / (r ^ n * √π ^ n) := by
      field_simp
    rw [e1]
    calc Real.Gamma ((n : ℝ) / 2 + 1) / (r ^ n * √π ^ n)
        ≤ √(π * rexp 1 / 2) * (√(n : ℝ) * ((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2))
            / (r ^ n * √π ^ n) :=
          div_le_div_of_nonneg_right (Gamma_half_add_one_le n hn) hden.le
      _ = √(π * rexp 1 / 2) * √(n : ℝ)
            * (((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2) / (r ^ n * √π ^ n)) := by ring
      _ ≤ √(π * rexp 1 / 2) * √(n : ℝ) * heatKernel n (r ^ 2 / (2 * n)) y :=
          mul_le_mul_of_nonneg_left (heatKernel_ge_on_ball n hn hr hy) (by positivity)
  · rw [Set.indicator_of_notMem hy]
    have := heatKernel_nonneg n ht.le y
    positivity

/-- Pointwise kernel inequality with the exact dimension-`n` constant `A_n`. -/
theorem ball_kernel_le_heatKernel_exact (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin n)) :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
        (fun _ => (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹) y
      ≤ Real.Gamma ((n : ℝ) / 2 + 1) * (2 * rexp 1 / n) ^ ((n : ℝ) / 2)
        * heatKernel n (r ^ 2 / (2 * n)) y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < r ^ 2 / (2 * (n : ℝ)) := by positivity
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  · rw [Set.indicator_of_mem hy, volume_real_ball n hn 0 hr]
    have hden : 0 < r ^ n * √π ^ n := by positivity
    have hpow : 0 < ((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2) := by positivity
    have hinv : (2 * rexp 1 / n) ^ ((n : ℝ) / 2)
        = (((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2))⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have e1 : (r ^ n * (√π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)))⁻¹
        = Real.Gamma ((n : ℝ) / 2 + 1) * (2 * rexp 1 / n) ^ ((n : ℝ) / 2)
          * (((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2) / (r ^ n * √π ^ n)) := by
      rw [hinv]
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (heatKernel_ge_on_ball n hn hr hy) (by positivity)
  · rw [Set.indicator_of_notMem hy]
    have := heatKernel_nonneg n ht.le y
    positivity

/-- For fixed `r`, the function `t ↦ (4πt)^{-n/2} e^{-r²/(4t)}` is maximized at `t = r²/(2n)`. -/
theorem heat_value_le_optimal (n : ℕ) (hn : 0 < n) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-r ^ 2 / (4 * t))
      ≤ (4 * π * (r ^ 2 / (2 * n))) ^ (-((n : ℝ) / 2)) * rexp (-((n : ℝ) / 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < r ^ 2 / (2 * (n : ℝ)) := by positivity
  have h4 : (0 : ℝ) < 4 * π := by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  have e1 : Real.log ((4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-r ^ 2 / (4 * t)))
      = -((n : ℝ) / 2) * (Real.log (4 * π) + Real.log t) + -r ^ 2 / (4 * t) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_rpow (by positivity), Real.log_mul h4.ne' ht.ne']
  have e2 : Real.log ((4 * π * (r ^ 2 / (2 * n))) ^ (-((n : ℝ) / 2)) * rexp (-((n : ℝ) / 2)))
      = -((n : ℝ) / 2) * (Real.log (4 * π) + Real.log (r ^ 2 / (2 * n))) + -((n : ℝ) / 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_rpow (by positivity), Real.log_mul h4.ne' ht0.ne']
  rw [e1, e2]
  have key := Real.log_le_sub_one_of_pos (div_pos ht0 ht)
  rw [Real.log_div ht0.ne' ht.ne'] at key
  have e : -r ^ 2 / (4 * t) = -((n : ℝ) / 2) * (r ^ 2 / (2 * n) / t) := by
    field_simp
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]

theorem continuous_heatKernel (n : ℕ) (t : ℝ) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) => heatKernel n t y := by
  unfold heatKernel
  fun_prop

/-- **Optimality of `A_n`:** if `1_{B(0,r)}/|B(0,r)| ≤ c · h_t` pointwise for some `t > 0`,
then `c ≥ Γ(n/2+1) (2e/n)^{n/2}`. -/
theorem kernel_constant_ge (n : ℕ) (hn : 0 < n) {r t c : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h : ∀ y : EuclideanSpace ℝ (Fin n),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
        (fun _ => (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹) y
      ≤ c * heatKernel n t y) :
    Real.Gamma ((n : ℝ) / 2 + 1) * (2 * rexp 1 / n) ^ ((n : ℝ) / 2) ≤ c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hden : 0 < r ^ n * √π ^ n := by positivity
  set A : ℝ := (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ with hA
  have hAeq : A = Real.Gamma ((n : ℝ) / 2 + 1) / (r ^ n * √π ^ n) := by
    rw [hA, volume_real_ball n hn 0 hr]
    field_simp
  have hApos : 0 < A := by rw [hAeq]; positivity
  have hc : 0 ≤ c := by
    have h0 := h 0
    rw [Set.indicator_of_mem (Metric.mem_ball_self hr)] at h0
    by_contra hneg
    have : c * heatKernel n t 0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (heatKernel_nonneg n ht.le 0)
    linarith
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) | A ≤ c * heatKernel n t y} :=
    isClosed_le continuous_const (continuous_const.mul (continuous_heatKernel n t))
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
      ⊆ {y : EuclideanSpace ℝ (Fin n) | A ≤ c * heatKernel n t y} := by
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin n)) hr.ne']
    refine hclosed.closure_subset_iff.mpr fun y hy => ?_
    have := h y
    rw [Set.indicator_of_mem hy] at this
    exact this
  let y0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ r
  have hy0 : ‖y0‖ = r := by
    simp [y0, abs_of_pos hr]
  have h1 : A ≤ c * heatKernel n t y0 := hsub (by simp [hy0])
  unfold heatKernel at h1
  rw [hy0] at h1
  have h2 : A ≤ c * (((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2) / (r ^ n * √π ^ n)) := by
    rw [← heat_value_at_optimal_time n hn hr]
    exact h1.trans (mul_le_mul_of_nonneg_left (heat_value_le_optimal n hn hr ht) hc)
  rw [hAeq, ← mul_div_assoc, div_le_div_iff_of_pos_right hden] at h2
  have hpow : 0 < ((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2) := by positivity
  have hinv : (2 * rexp 1 / n) ^ ((n : ℝ) / 2) = (((n : ℝ) / (2 * rexp 1)) ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpow]
  exact h2

/-- In dimension `1`, `√(π e / 2)` is the sharp kernel comparison constant for all `t > 0`. -/
theorem kernel_constant_ge_dim_one {r t c : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h : ∀ y : EuclideanSpace ℝ (Fin 1),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r).indicator
        (fun _ => (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r))⁻¹) y
      ≤ c * heatKernel 1 t y) :
    √(π * rexp 1 / 2) ≤ c := by
  have h1 := kernel_constant_ge 1 one_pos hr ht h
  have e : Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1) * (2 * rexp 1 / ((1 : ℕ) : ℝ)) ^ (((1 : ℕ) : ℝ) / 2)
      = √(π * rexp 1 / 2) := by
    rw [Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, div_one,
      ← Real.sqrt_eq_rpow]
    rw [show (1 : ℝ) / 2 * √π * √(2 * rexp 1) = √π * √(2 * rexp 1) / 2 by ring,
      ← Real.sqrt_mul pi_pos.le]
    rw [show π * rexp 1 / 2 = π * (2 * rexp 1) / 2 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  rw [e] at h1
  exact h1

/-! ## 4. Pointwise Maximal Comparison and Weak-`(1, 1)` Transfer -/

theorem ball_average_le_heat_average_exact (n : ℕ) (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ
      ≤ ENNReal.ofReal (A_n n)
        * ∫⁻ y, ENNReal.ofReal (heatKernel n (r ^ 2 / (2 * n)) (x - y)) * ‖f y‖ₑ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hApos := A_n_pos hn
  have hvol0 : volume (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hvolT : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hc : (volume (Metric.ball x r))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hvol0
  have hreal : volume.real (Metric.ball x r)
      = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
    rw [volume_real_ball n hn x hr, volume_real_ball n hn 0 hr]
  have hpos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
    rw [volume_real_ball n hn 0 hr]
    have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hinv : (volume (Metric.ball x r))⁻¹
      = ENNReal.ofReal ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hpos, ← hreal, Measure.real, ENNReal.ofReal_toReal hvolT]
  rw [← lintegral_const_mul' _ _ hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ Metric.ball x r
  · rw [Set.indicator_of_mem hy]
    beta_reduce
    rw [← mul_assoc]
    have hxy : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
      exact hy
    have h := ball_kernel_le_heatKernel_exact n hn hr (x - y)
    rw [Set.indicator_of_mem hxy] at h
    have h' : (volume (Metric.ball x r))⁻¹
        ≤ ENNReal.ofReal (A_n n)
          * ENNReal.ofReal (heatKernel n (r ^ 2 / (2 * n)) (x - y)) := by
      rw [hinv, ← ENNReal.ofReal_mul hApos.le]
      exact ENNReal.ofReal_le_ofReal h
    gcongr
  · rw [Set.indicator_of_notMem hy]
    positivity

theorem hlMaximal_le_exact_heatMaximalAbs (n : ℕ) (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hlMaximal n f x ≤ ENNReal.ofReal (A_n n) * heatMaximalAbs n f x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold hlMaximal heatMaximalAbs
  refine iSup₂_le fun r hr => ?_
  refine (ball_average_le_heat_average_exact n hn f x hr).trans ?_
  have ht : 0 < r ^ 2 / (2 * (n : ℝ)) := by positivity
  have hle := le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) =>
    ∫⁻ y, ENNReal.ofReal (heatKernel n t (x - y)) * ‖f y‖ₑ) (r ^ 2 / (2 * (n : ℝ))) ht
  gcongr

theorem hlMaximal_le_heatMaximalAbs (n : ℕ) (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hlMaximal n f x
      ≤ ENNReal.ofReal (√(π * rexp 1 / 2) * √(n : ℝ)) * heatMaximalAbs n f x := by
  refine (hlMaximal_le_exact_heatMaximalAbs n hn f x).trans ?_
  gcongr
  exact A_n_le_sqrt_pi_exp_half_mul_sqrt n hn

theorem pointwiseHeatComparison : PointwiseHeatComparison :=
  ⟨√(π * rexp 1 / 2), sqrt_pi_exp_half_pos, fun n hn f x => hlMaximal_le_heatMaximalAbs n hn f x⟩

theorem continuous_heatKernel_sub (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) => heatKernel n t (x - y) := by
  unfold heatKernel
  fun_prop

theorem integrable_heatKernel_mul_abs (n : ℕ) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable fun y => heatKernel n t (x - y) * |f y| := by
  refine Integrable.mono' (hf.abs.const_mul ((4 * π * t) ^ (-((n : ℝ) / 2)))) ?_ ?_
  · exact (continuous_heatKernel_sub n t x).aestronglyMeasurable.mul hf.abs.aestronglyMeasurable
  · refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg n ht.le _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (heatKernel_le n ht _) (abs_nonneg _)

theorem heatMaximalAbs_eq_heatMaximal_abs (n : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (x : EuclideanSpace ℝ (Fin n)) :
    heatMaximalAbs n f x = heatMaximal n (fun y => |f y|) x := by
  unfold heatMaximalAbs heatMaximal heatSemigroup
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  have hint := integrable_heatKernel_mul_abs n ht hf x
  have hnn : ∀ y, 0 ≤ heatKernel n t (x - y) * |f y| := fun y =>
    mul_nonneg (heatKernel_nonneg n ht.le _) (abs_nonneg _)
  rw [Real.eNorm_eq_ofReal (integral_nonneg hnn),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (heatKernel_nonneg n ht.le _), Real.eNorm_eq_ofReal_abs]

theorem lintegral_heatKernel_sub (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (heatKernel n t (x - y)) = 1 := by
  have h1 : ∫ y, heatKernel n t (x - y) = 1 := by
    rw [integral_sub_left_eq_self (fun y => heatKernel n t y) volume x]
    exact integral_heatKernel n ht
  have hi : Integrable fun y => heatKernel n t (x - y) :=
    Integrable.of_integral_ne_zero (by rw [h1]; norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => heatKernel_nonneg n ht.le _), h1, ENNReal.ofReal_one]

theorem heatMaximalAbs_le_of_abs_le (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    heatMaximalAbs n f x ≤ ENNReal.ofReal M := by
  unfold heatMaximalAbs
  refine iSup₂_le fun t ht => ?_
  calc ∫⁻ y, ENNReal.ofReal (heatKernel n t (x - y)) * ‖f y‖ₑ
      ≤ ∫⁻ y, ENNReal.ofReal (heatKernel n t (x - y)) * ENNReal.ofReal M := by
        refine lintegral_mono fun y => ?_
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hM y)
    _ = ENNReal.ofReal M := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel_sub n ht x,
          one_mul]

/-- **Unconditional weak-`(1, 1)` transfer:** if the heat maximal operator has weak-type `(1, 1)`
constant at most `C log(1 + n)`, then the centered Hardy–Littlewood maximal operator has weak-type
`(1, 1)` constant at most `√(π e / 2) · C · √n log(1 + n)`. -/
theorem weak_bound_transfer {C : ℝ}
    (hH : ∀ n : ℕ, 0 < n → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f →
      weakL1 volume (heatMaximal n f)
        ≤ ENNReal.ofReal (C * Real.log (1 + n)) * ∫⁻ x, ‖f x‖ₑ)
    (n : ℕ) (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Integrable f) :
    weakL1 volume (hlMaximal n f)
      ≤ ENNReal.ofReal (√(π * rexp 1 / 2) * C * √(n : ℝ) * Real.log (1 + n))
        * ∫⁻ x, ‖f x‖ₑ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : 0 < √(π * rexp 1 / 2) := sqrt_pi_exp_half_pos
  have hKn : 0 < √(π * rexp 1 / 2) * √(n : ℝ) := by positivity
  have hg := hH n hn (fun y => |f y|) hf.abs
  unfold weakL1 at hg ⊢
  refine iSup₂_le fun a ha => ?_
  have hsub : {x | ENNReal.ofReal a < hlMaximal n f x}
      ⊆ {x | ENNReal.ofReal (a / (√(π * rexp 1 / 2) * √(n : ℝ)))
          < heatMaximal n (fun y => |f y|) x} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h1 := hlMaximal_le_heatMaximalAbs n hn f x
    rw [heatMaximalAbs_eq_heatMaximal_abs n hf x] at h1
    rw [ENNReal.ofReal_div_of_pos hKn]
    exact ENNReal.div_lt_of_lt_mul' (hx.trans_le h1)
  have hb := le_iSup₂ (f := fun (b : ℝ) (_ : 0 < b) =>
    ENNReal.ofReal b * volume {x | ENNReal.ofReal b < heatMaximal n (fun y => |f y|) x})
    (a / (√(π * rexp 1 / 2) * √(n : ℝ))) (by positivity)
  have hb' := hb.trans hg
  have hnorm : ∫⁻ x, ‖|f x|‖ₑ = ∫⁻ x, ‖f x‖ₑ := by
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_abs, ← Real.eNorm_eq_ofReal_abs]
  rw [hnorm] at hb'
  calc ENNReal.ofReal a * volume {x | ENNReal.ofReal a < hlMaximal n f x}
      ≤ ENNReal.ofReal a * volume {x | ENNReal.ofReal (a / (√(π * rexp 1 / 2) * √(n : ℝ)))
          < heatMaximal n (fun y => |f y|) x} := by
        have := measure_mono (μ := volume) hsub
        gcongr
    _ = ENNReal.ofReal (√(π * rexp 1 / 2) * √(n : ℝ))
          * (ENNReal.ofReal (a / (√(π * rexp 1 / 2) * √(n : ℝ)))
            * volume {x | ENNReal.ofReal (a / (√(π * rexp 1 / 2) * √(n : ℝ)))
              < heatMaximal n (fun y => |f y|) x}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hKn.le]
        congr 2
        field_simp
    _ ≤ ENNReal.ofReal (√(π * rexp 1 / 2) * √(n : ℝ))
          * (ENNReal.ofReal (C * Real.log (1 + n)) * ∫⁻ x, ‖f x‖ₑ) := by
        gcongr
    _ = ENNReal.ofReal (√(π * rexp 1 / 2) * C * √(n : ℝ) * Real.log (1 + n))
          * ∫⁻ x, ‖f x‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hKn.le]
        congr 2
        ring

theorem spectorStockdaleMainTheorem_of_heatMaximalWeakBound :
    HeatMaximalWeakBound → SpectorStockdaleMainTheorem := by
  rintro ⟨C, hC, hH⟩
  exact ⟨√(π * rexp 1 / 2) * C, mul_pos sqrt_pi_exp_half_pos hC,
    fun n hn f hf => weak_bound_transfer hH n hn f hf⟩

end EuclideanMaximal
