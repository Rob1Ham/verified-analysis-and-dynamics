/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Naor–Tao Flat-Core Kernel Localization & Windowed Cubic Tauberian Bounds

This file formalizes flat-core Gaussian kernel localization and log-time cubic Tauberian
inequalities for the centered Euclidean heat maximal operator:
1. **Dimension-free Euclidean `n`-microdoubling & flat-core Gaussian decomposition**
   (building on Naor–Tao 2010, *J. Funct. Anal.* 259, eq. `(8)` p. 735 & Theorem 1.1 p. 736):
   - `(1 + 1 / n)^n < exp 1 < 5` for every `n ≥ 1`, and Euclidean ball microdoubling
     `volume.real (Metric.ball x ((1 + 1 / n) * r)) < exp 1 * volume.real (Metric.ball x r)`;
   - Pointwise flat-core kernel decomposition
     `0 ≤ kTilde n t z ≤ heatKernel n t z` and
     `heatKernel n t z ≤ kTilde n t z + (exp (1/2) / 3)^n * heatKernel n (t/9) z
       + (√2 / exp 2)^n * heatKernel n (2*t) z`,
     with `(exp (1/2) / 3)^n + (√2 / exp 2)^n < 0.173` for all `n ≥ 3`, and the resulting
     weak-`(1,1)` tail bootstrap `h_n ≤ 6.5 * K_norm`.
2. **1D log-time cubic Tauberian inequality — padded & unpadded single-octave forms:**
   - Derivation of subinterval minimum bounds on `[v₀, v₀ + δ]` and `[v₀ - δ, v₀]` from the
     ergodic exponential Cesàro average `∫_{0}^{∞} exp(-a) F(v - a) da ≤ κ`;
   - Exact pointwise derivative formula for `s ↦ max(F(s) - 2κ, 0)` and 1D Cauchy–Schwarz lower
     bounds on both padded `[v_a - 1/4, v_b + 1/4]` and unpadded `[v_a, v_b]` windows whenever
     `v_b - v_a ≥ 1/2` (in particular `[0, log 2]` for `t ∈ [1, 2]`, with boundary or interior
     maximum `v₀ ∈ [v_a, v_b]`);
   - Exact `κ = λ / (8 + B)` weak-`(1,1)` optimization yielding `16 + 3.967 Q^{1/3} ≤ 16 + 4 Q^{1/3}`
     (global/padded) and `16 + 4.998 Q_oct^{1/3} ≤ 16 + 5 Q_oct^{1/3}` (unpadded single octave);
   - Linear dyadic time-octave additivity across `K_n ≤ 3 log n + 2` octaves and conditional
     `(log n)^{1/3}` synthesis under an explicit `Prop` hypothesis for Naor–Tao scale localization.
-/
import EuclideanMaximal.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory Real Filter
open scoped ENNReal Topology

namespace EuclideanMaximal

/-! ## 1. Dimension-Free Euclidean `n`-Microdoubling (`Naor–Tao 2010`, eq. `(8)`, p. 735) -/

/-- For every `n ≥ 1`, `(1 + 1 / n)^n < exp 1`. -/
theorem one_add_inv_pow_lt_exp_one {n : ℕ} (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < rexp 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have h1 : 1 + 1 / (n : ℝ) < rexp (1 / (n : ℝ)) := by
    rw [add_comm]
    exact Real.add_one_lt_exp (by positivity)
  have hpow : (1 + 1 / (n : ℝ)) ^ n < (rexp (1 / (n : ℝ))) ^ n :=
    pow_lt_pow_left₀ h1 (by positivity) (by omega)
  rwa [← Real.exp_nat_mul, mul_one_div_cancel hn_pos.ne'] at hpow

/-- `exp 1 < 5` (via `exp 1 < 2.7182818286`). -/
theorem exp_one_lt_five : rexp 1 < 5 := by
  linarith [Real.exp_one_lt_d9]

/-- Dimension-free Naor–Tao microdoubling constant bound `(1 + 1 / n)^n < 5` for `n ≥ 1`. -/
theorem one_add_inv_pow_lt_five {n : ℕ} (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < 5 :=
  (one_add_inv_pow_lt_exp_one hn).trans exp_one_lt_five

/-- Euclidean ball volume `n`-microdoubling (`Naor–Tao 2010`, eq. `(8)` p. 735): for `n ≥ 1` and
`r > 0`, expanding the radius by `1 + 1 / n` increases ball volume by strictly less than `exp 1`. -/
theorem volume_real_ball_microdoubling {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x ((1 + 1 / (n : ℝ)) * r)) <
      rexp 1 * volume.real (Metric.ball x r) := by
  have hn0 : 0 < n := by omega
  have hn_real : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr' : 0 < (1 + 1 / (n : ℝ)) * r := by positivity
  rw [volume_real_ball_eq_omega_n hn0 x hr', volume_real_ball_eq_omega_n hn0 x hr, mul_pow]
  have hpos : 0 < omega_n n * r ^ n := mul_pos (omega_n_pos n) (pow_pos hr n)
  calc
    omega_n n * ((1 + 1 / (n : ℝ)) ^ n * r ^ n)
        = (1 + 1 / (n : ℝ)) ^ n * (omega_n n * r ^ n) := by ring
    _ < rexp 1 * (omega_n n * r ^ n) := mul_lt_mul_of_pos_right (one_add_inv_pow_lt_exp_one hn) hpos

/-- Dimension-free microdoubling constant `< 5` for Euclidean balls (`Naor–Tao 2010`, p. 735). -/
theorem volume_real_ball_microdoubling_lt_five {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x ((1 + 1 / (n : ℝ)) * r)) <
      5 * volume.real (Metric.ball x r) := by
  have hn0 : 0 < n := by omega
  have hpos : 0 < volume.real (Metric.ball x r) := by
    rw [volume_real_ball_eq_omega_n hn0 x hr]
    exact mul_pos (omega_n_pos n) (pow_pos hr n)
  exact (volume_real_ball_microdoubling hn x hr).trans (mul_lt_mul_of_pos_right exp_one_lt_five hpos)

/-! ## 2. Flat-Core Gaussian Kernel Decomposition -/

/-- Radially nonincreasing flat-core compactly supported Gaussian kernel:
`k̃_t(z) = (4πt)^{-n/2} exp(-max(‖z‖, (1/2)√(nt))² / (4t)) · 1_{‖z‖ ≤ 4√(nt)}`. -/
noncomputable def kTilde (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖z‖ ≤ 4 * Real.sqrt ((n : ℝ) * t) then
    (4 * π * t) ^ (-((n : ℝ) / 2)) *
      rexp (-(max ‖z‖ ((1 / 2) * Real.sqrt ((n : ℝ) * t))) ^ 2 / (4 * t))
  else 0

/-- Inner tail ratio `α_n = (exp(1/2) / 3)^n` in the flat-core Gaussian decomposition. -/
noncomputable def flatCoreAlpha (n : ℕ) : ℝ :=
  (rexp (1 / 2) / 3) ^ n

/-- Outer tail ratio `β_n = (√2 / exp 2)^n` in the flat-core Gaussian decomposition. -/
noncomputable def flatCoreBeta (n : ℕ) : ℝ :=
  (Real.sqrt 2 / rexp 2) ^ n

theorem kTilde_nonneg (n : ℕ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ kTilde n t z := by
  unfold kTilde
  split_ifs
  · have h4pt : 0 < 4 * π * t := by positivity
    positivity
  · exact le_rfl

theorem heatKernel_nonneg (n : ℕ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heatKernel n t z := by
  unfold heatKernel
  have h4pt : 0 < 4 * π * t := by positivity
  positivity

/-- Pointwise domination `k̃_t(z) ≤ h_t(z)`. -/
theorem kTilde_le_heatKernel (n : ℕ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    kTilde n t z ≤ heatKernel n t z := by
  unfold kTilde heatKernel
  split_ifs with hz
  · have h4pt : 0 ≤ (4 * π * t) ^ (-((n : ℝ) / 2)) :=
      Real.rpow_nonneg (by positivity) _
    apply mul_le_mul_of_nonneg_left _ h4pt
    apply Real.exp_le_exp.mpr
    have hm : ‖z‖ ≤ max ‖z‖ ((1 / 2) * Real.sqrt ((n : ℝ) * t)) := le_max_left _ _
    have hsq : ‖z‖ ^ 2 ≤ (max ‖z‖ ((1 / 2) * Real.sqrt ((n : ℝ) * t))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) hm 2
    have h4t : 0 < 4 * t := by positivity
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hsq h4t.le
  · exact heatKernel_nonneg n ht z

/-- Pointwise flat-core Gaussian decomposition:
`h_t(z) ≤ k̃_t(z) + (exp(1/2)/3)^n h_{t/9}(z) + (√2 / exp 2)^n h_{2t}(z)`. -/
theorem heatKernel_le_kTilde_add_tails (n : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t z ≤
      kTilde n t z +
        (rexp (1 / 2) / 3) ^ n * heatKernel n (t / 9) z +
        (Real.sqrt 2 / rexp 2) ^ n * heatKernel n (2 * t) z := by
  have h_alpha_nonneg : 0 ≤ (rexp (1 / 2) / 3) ^ n * heatKernel n (t / 9) z :=
    mul_nonneg (by positivity) (heatKernel_nonneg n (by positivity) z)
  have h_beta_nonneg : 0 ≤ (Real.sqrt 2 / rexp 2) ^ n * heatKernel n (2 * t) z :=
    mul_nonneg (by positivity) (heatKernel_nonneg n (by positivity) z)
  have h_ktilde_nonneg : 0 ≤ kTilde n t z := kTilde_nonneg n ht z
  by_cases h_in : ‖z‖ < (1 / 2) * Real.sqrt ((n : ℝ) * t)
  · -- Inner core `‖z‖ < (1/2)√(nt)`: dominated by `(exp(1/2)/3)^n * h_{t/9}(z)`
    suffices hcore : heatKernel n t z ≤ (rexp (1 / 2) / 3) ^ n * heatKernel n (t / 9) z by
      linarith
    unfold heatKernel
    have h4pt_pos : 0 < 4 * π * t := by positivity
    have h_rpow : (4 * π * (t / 9)) ^ (-((n : ℝ) / 2)) =
        (3 : ℝ) ^ n * (4 * π * t) ^ (-((n : ℝ) / 2)) := by
      have hdiv : 4 * π * (t / 9) = (4 * π * t) * (9 : ℝ)⁻¹ := by ring
      rw [hdiv, Real.mul_rpow h4pt_pos.le (by positivity)]
      have h9 : ((9 : ℝ)⁻¹) ^ (-((n : ℝ) / 2)) = (3 : ℝ) ^ n := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
        have h93 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h93, ← Real.rpow_mul (by positivity), mul_div_cancel₀ (n : ℝ) two_ne_zero,
          Real.rpow_natCast]
      rw [h9, mul_comm]
    rw [div_pow, h_rpow]
    have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
    have h_alg : rexp (1 / 2) ^ n / 3 ^ n * (3 ^ n * (4 * π * t) ^ (-((n : ℝ) / 2)) *
        rexp (-‖z‖ ^ 2 / (4 * (t / 9)))) =
        (4 * π * t) ^ (-((n : ℝ) / 2)) *
          (rexp (1 / 2) ^ n * rexp (-‖z‖ ^ 2 / (4 * (t / 9)))) := by
      field_simp [h3ne]
    rw [h_alg, ← Real.exp_nat_mul, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h4pt_pos.le _)
    apply Real.exp_le_exp.mpr
    have hsq : ‖z‖ ^ 2 ≤ ((1 / 2) * Real.sqrt ((n : ℝ) * t)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) h_in.le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hdiv_le : 2 * ‖z‖ ^ 2 / t ≤ (n : ℝ) / 2 := by
      rw [div_le_div_iff₀ ht (by norm_num)]
      linarith
    have hexp_eq : (n : ℝ) * (1 / 2) + -‖z‖ ^ 2 / (4 * (t / 9)) =
        (n : ℝ) / 2 - 2 * ‖z‖ ^ 2 / t + (-‖z‖ ^ 2 / (4 * t)) := by
      field_simp [ht.ne']
      ring
    rw [hexp_eq]
    linarith
  · rw [not_lt] at h_in
    by_cases h_out : ‖z‖ ≤ 4 * Real.sqrt ((n : ℝ) * t)
    · -- Annular shell `(1/2)√(nt) ≤ ‖z‖ ≤ 4√(nt)`: `k̃_t(z) = h_t(z)` identically
      have heq : kTilde n t z = heatKernel n t z := by
        unfold kTilde heatKernel
        split_ifs with h
        · rw [max_eq_left h_in]
        · exact absurd h_out h
      linarith
    · -- Outer tail `‖z‖ > 4√(nt)`: dominated by `(√2 / exp 2)^n * h_{2t}(z)`
      rw [not_le] at h_out
      suffices htail : heatKernel n t z ≤ (Real.sqrt 2 / rexp 2) ^ n * heatKernel n (2 * t) z by
        linarith
      unfold heatKernel
      have h4pt_pos : 0 < 4 * π * t := by positivity
      have h_rpow : (4 * π * (2 * t)) ^ (-((n : ℝ) / 2)) =
          (Real.sqrt 2 ^ n)⁻¹ * (4 * π * t) ^ (-((n : ℝ) / 2)) := by
        have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
        rw [hmul, Real.mul_rpow (by positivity) h4pt_pos.le]
        congr 1
        rw [Real.rpow_neg (by positivity)]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        ring_nf
      rw [div_pow, h_rpow]
      have hsqrt_ne : Real.sqrt 2 ^ n ≠ 0 := by positivity
      have hexp2_ne : rexp 2 ^ n ≠ 0 := by positivity
      have h_alg : Real.sqrt 2 ^ n / rexp 2 ^ n *
          ((Real.sqrt 2 ^ n)⁻¹ * (4 * π * t) ^ (-((n : ℝ) / 2)) *
            rexp (-‖z‖ ^ 2 / (4 * (2 * t)))) =
          (4 * π * t) ^ (-((n : ℝ) / 2)) *
            ((rexp 2 ^ n)⁻¹ * rexp (-‖z‖ ^ 2 / (4 * (2 * t)))) := by
        field_simp [hsqrt_ne, hexp2_ne]
      rw [h_alg, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h4pt_pos.le _)
      apply Real.exp_le_exp.mpr
      have hsq : (4 * Real.sqrt ((n : ℝ) * t)) ^ 2 < ‖z‖ ^ 2 :=
        pow_lt_pow_left₀ h_out (by positivity) (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hdiv_lt : 2 * (n : ℝ) < ‖z‖ ^ 2 / (8 * t) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hexp_eq : -((n : ℝ) * 2) + -‖z‖ ^ 2 / (4 * (2 * t)) =
          (‖z‖ ^ 2 / (8 * t) - 2 * (n : ℝ)) + (-‖z‖ ^ 2 / (4 * t)) := by
        field_simp [ht.ne']
        ring
      rw [hexp_eq]
      linarith

theorem exp_half_div_three_lt : rexp (1 / 2) / 3 < 0.55 := by
  have hsq : (rexp (1 / 2)) ^ 2 < (1.648721271 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hexp : rexp (1 / 2) < 1.648721271 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  linarith

theorem sqrt_two_div_exp_two_lt : Real.sqrt 2 / rexp 2 < 0.192 := by
  have hsqrt : Real.sqrt 2 < 1.4142136 := by
    have h2 : (2 : ℝ) < 1.4142136 ^ 2 := by norm_num
    exact (Real.sqrt_lt' (by norm_num)).mpr h2
  have hexp2 : (2.7182818283 : ℝ) ^ 2 < rexp 2 := by
    have h1 : (2.7182818283 : ℝ) < rexp 1 := Real.exp_one_gt_d9
    have hsq : (2.7182818283 : ℝ) ^ 2 < (rexp 1) ^ 2 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
  have hexp2_pos : (0 : ℝ) < rexp 2 := Real.exp_pos 2
  rw [div_lt_iff₀ hexp2_pos]
  nlinarith

/-- Numerical tail contraction bound `(exp(1/2)/3)^n + (√2 / exp 2)^n < 0.173` for all `n ≥ 3`. -/
theorem flatCore_tail_sum_lt {n : ℕ} (hn : 3 ≤ n) :
    (rexp (1 / 2) / 3) ^ n + (Real.sqrt 2 / rexp 2) ^ n < 0.173 := by
  have ha_sq : (rexp (1 / 2)) ^ 2 < (1.648721271 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have ha : rexp (1 / 2) / 3 < 1.648721271 / 3 := by
    have hexp : rexp (1 / 2) < 1.648721271 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) ha_sq
    linarith
  have hb : Real.sqrt 2 / rexp 2 < 1.4142136 / 7.389056 := by
    have hsqrt : Real.sqrt 2 < 1.4142136 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hexp2 : (7.389056 : ℝ) < rexp 2 := by
      have h1 : (2.7182818283 : ℝ) < rexp 1 := Real.exp_one_gt_d9
      have hsq : (2.7182818283 : ℝ) ^ 2 < (rexp 1) ^ 2 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
      linarith [show (7.389056 : ℝ) < 2.7182818283 ^ 2 by norm_num]
    rw [div_lt_iff₀ (Real.exp_pos 2)]
    linarith [mul_lt_mul_of_pos_left hexp2 (show (0 : ℝ) < 1.4142136 / 7.389056 by norm_num)]
  have ha_le1 : rexp (1 / 2) / 3 ≤ 1 := by linarith
  have hb_le1 : Real.sqrt 2 / rexp 2 ≤ 1 := by linarith
  have ha_n : (rexp (1 / 2) / 3) ^ n ≤ (rexp (1 / 2) / 3) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) ha_le1 hn
  have hb_n : (Real.sqrt 2 / rexp 2) ^ n ≤ (Real.sqrt 2 / rexp 2) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) hb_le1 hn
  have ha3 : (rexp (1 / 2) / 3) ^ 3 < (1.648721271 / 3) ^ 3 :=
    pow_lt_pow_left₀ ha (by positivity) (by norm_num)
  have hb3 : (Real.sqrt 2 / rexp 2) ^ 3 < (1.4142136 / 7.389056) ^ 3 :=
    pow_lt_pow_left₀ hb (by positivity) (by norm_num)
  have hsum : (1.648721271 / 3 : ℝ) ^ 3 + (1.4142136 / 7.389056) ^ 3 < 0.173 := by norm_num
  linarith

/-- Weak-`(1,1)` tail bootstrap inequality:
for `n ≥ 3`, if `0 ≤ h_n ≤ 2 * K_norm + 4 * ((exp(1/2)/3)^n + (√2/exp 2)^n) * h_n`, then
`h_n ≤ 6.5 * K_norm`. -/
theorem flatCore_weakOneOne_bootstrap {n : ℕ} (hn : 3 ≤ n) {h_n K_norm : ℝ}
    (hh : 0 ≤ h_n)
    (hsplit : h_n ≤ 2 * K_norm +
      4 * ((rexp (1 / 2) / 3) ^ n + (Real.sqrt 2 / rexp 2) ^ n) * h_n) :
    h_n ≤ 6.5 * K_norm := by
  have htail : (rexp (1 / 2) / 3) ^ n + (Real.sqrt 2 / rexp 2) ^ n < 0.173 :=
    flatCore_tail_sum_lt hn
  nlinarith

/-! ## 3. Ergodic Exponential Cesàro Averages & Window Subinterval Containment -/

/-- From the ergodic exponential Cesàro average bound
`∫_{0}^{∞} e^{-a} F(v - a) da ≤ κ`, any continuous nonnegative log-time profile `F`
attains a value `≤ (e^δ / δ) κ` on `[v - δ, v]` for every `δ > 0`. -/
theorem exists_le_of_ergodic_exp_integral_bound {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_nonneg : ∀ s, 0 ≤ F s) {v δ kappa : ℝ} (hδ : 0 < δ)
    (h_int : IntegrableOn (fun a => rexp (-a) * F (v - a)) (Ioi 0))
    (h_erg : ∫ a in Ioi 0, rexp (-a) * F (v - a) ≤ kappa) :
    ∃ u ∈ Icc (v - δ) v, F u ≤ (rexp δ / δ) * kappa := by
  have h_ne : (Icc (v - δ) v).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn h_ne hF_cont.continuousOn
  refine ⟨u₀, hu₀_mem, ?_⟩
  have h_integrand_cont : Continuous (fun a => rexp (-a) * F (v - a)) :=
    (Real.continuous_exp.comp continuous_neg).mul (hF_cont.comp (continuous_const.sub continuous_id))
  have h_const_le : δ * (rexp (-δ) * F u₀) ≤ ∫ a in (0 : ℝ)..δ, rexp (-a) * F (v - a) := by
    have hconst : ∫ _ in (0 : ℝ)..δ, rexp (-δ) * F u₀ = δ * (rexp (-δ) * F u₀) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const
      (h_integrand_cont.intervalIntegrable 0 δ)
    intro a ha
    have hv_mem : v - a ∈ Icc (v - δ) v := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hFu : F u₀ ≤ F (v - a) := hu₀_min hv_mem
    have hexp_le : rexp (-δ) ≤ rexp (-a) := Real.exp_le_exp.mpr (by linarith [ha.2])
    exact mul_le_mul hexp_le hFu (hF_nonneg u₀) (Real.exp_nonneg _)
  have h_ioc_le : ∫ a in (0 : ℝ)..δ, rexp (-a) * F (v - a) ≤ kappa := by
    rw [intervalIntegral.integral_of_le hδ.le]
    refine (setIntegral_mono_set h_int ?_ ?_).trans h_erg
    · exact ae_of_all _ fun a => mul_nonneg (Real.exp_nonneg _) (hF_nonneg _)
    · exact ae_of_all _ fun a ha => Ioc_subset_Ioi_self ha
  have h_prod : δ * (rexp (-δ) * F u₀) ≤ kappa := h_const_le.trans h_ioc_le
  have h_fac_pos : 0 < rexp δ / δ := div_pos (Real.exp_pos δ) hδ
  have h_mul := mul_le_mul_of_nonneg_left h_prod h_fac_pos.le
  have h_lhs : (rexp δ / δ) * (δ * (rexp (-δ) * F u₀)) = F u₀ := by
    have hexp_mul : rexp δ * rexp (-δ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      (rexp δ / δ) * (δ * (rexp (-δ) * F u₀))
          = ((rexp δ / δ) * δ) * rexp (-δ) * F u₀ := by ring
      _ = (rexp δ * rexp (-δ)) * F u₀ := by rw [div_mul_cancel₀ _ hδ.ne']
      _ = F u₀ := by rw [hexp_mul, one_mul]
  rwa [h_lhs] at h_mul

/-- Applying the ergodic exponential Cesàro average bound at both `v = v₀ + δ` and `v = v₀` yields
sample points `≤ (e^δ / δ) κ` on both `[v₀, v₀ + δ]` and `[v₀ - δ, v₀]`. -/
theorem exists_right_and_left_le_of_ergodic_exp_integral {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_nonneg : ∀ s, 0 ≤ F s) {v₀ δ kappa : ℝ} (hδ : 0 < δ)
    (h_int_right : IntegrableOn (fun a => rexp (-a) * F (v₀ + δ - a)) (Ioi 0))
    (h_erg_right : ∫ a in Ioi 0, rexp (-a) * F (v₀ + δ - a) ≤ kappa)
    (h_int_left : IntegrableOn (fun a => rexp (-a) * F (v₀ - a)) (Ioi 0))
    (h_erg_left : ∫ a in Ioi 0, rexp (-a) * F (v₀ - a) ≤ kappa) :
    (∃ u ∈ Icc v₀ (v₀ + δ), F u ≤ (rexp δ / δ) * kappa) ∧
      (∃ u ∈ Icc (v₀ - δ) v₀, F u ≤ (rexp δ / δ) * kappa) := by
  refine ⟨?_, exists_le_of_ergodic_exp_integral_bound hF_cont hF_nonneg hδ h_int_left h_erg_left⟩
  simpa [add_sub_cancel_right] using
    exists_le_of_ergodic_exp_integral_bound hF_cont hF_nonneg hδ h_int_right h_erg_right

/-- `1 / 2 < log 2` (`0.5 < 0.693147...`), ensuring zero endpoint padding on a single dyadic octave
`[1, 2]`. -/
theorem one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Whenever `t_b / t_a ≥ exp(1/2)` with `t_a > 0`, the log-time window `[log t_a, log t_b]` has
length at least `1 / 2`. -/
theorem log_sub_log_ge_one_half {t_a t_b : ℝ} (hta : 0 < t_a) (hratio : rexp (1 / 2) ≤ t_b / t_a) :
    1 / 2 ≤ Real.log t_b - Real.log t_a := by
  have htb : 0 < t_b := by
    have hpos : 0 < t_b / t_a := lt_of_lt_of_le (Real.exp_pos _) hratio
    exact (div_pos_iff_of_pos_right hta).mp hpos
  rw [← Real.log_div htb.ne' hta.ne']
  calc
    (1 / 2 : ℝ) = Real.log (rexp (1 / 2)) := (Real.log_exp (1 / 2)).symm
    _ ≤ Real.log (t_b / t_a) := Real.log_le_log (Real.exp_pos _) hratio

/-- Whenever `M_I > lam ≥ 8 * kappa` with `kappa > 0`, the Tauberian step size
`δ = 2 * kappa / M_I` lies strictly in `(0, 1 / 4)`. -/
theorem tauberian_delta_bounds {kappa lam M_I : ℝ} (hkappa : 0 < kappa)
    (hlam : 8 * kappa ≤ lam) (hM : lam < M_I) :
    0 < 2 * kappa / M_I ∧ 2 * kappa / M_I < 1 / 4 := by
  have hM_pos : 0 < M_I := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hM_pos]
  linarith

/-- Whenever `v_b - v_a ≥ 1 / 2`, `v₀ ∈ [v_a, v_b]` (interior or boundary), and `δ ≤ 1 / 4`,
at least one of `[v₀, v₀ + δ]` or `[v₀ - δ, v₀]` lies wholly inside `[v_a, v_b]`. -/
theorem right_or_left_Icc_subset_of_width_ge_half {v_a v_b v₀ δ : ℝ}
    (hwidth : 1 / 2 ≤ v_b - v_a) (hv₀ : v₀ ∈ Icc v_a v_b) (hδ_le : δ ≤ 1 / 4) :
    Icc v₀ (v₀ + δ) ⊆ Icc v_a v_b ∨ Icc (v₀ - δ) v₀ ⊆ Icc v_a v_b := by
  by_cases hmid : v₀ ≤ (v_a + v_b) / 2
  · left
    intro s hs
    exact ⟨by linarith [hv₀.1, hs.1], by linarith [hs.2]⟩
  · right
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hv₀.2, hs.2]⟩

/-- Specialization of `right_or_left_Icc_subset_of_width_ge_half` to `[0, log 2]` (`t ∈ [1, 2]`). -/
theorem right_or_left_Icc_subset_zero_log_two {v₀ δ : ℝ}
    (hv₀ : v₀ ∈ Icc 0 (Real.log 2)) (hδ_le : δ ≤ 1 / 4) :
    Icc v₀ (v₀ + δ) ⊆ Icc 0 (Real.log 2) ∨ Icc (v₀ - δ) v₀ ⊆ Icc 0 (Real.log 2) :=
  right_or_left_Icc_subset_of_width_ge_half (by linarith [one_half_lt_log_two]) hv₀ hδ_le

/-! ## 4. Truncated Derivative Identity & 1D Log-Time Cubic Tauberian Core -/

/-- Exact pointwise derivative of the above-`c` positive part `s ↦ max (F s - c) 0` for any
differentiable `F: ℝ → ℝ`: equals `deriv F s` when `F s > c` and `0` when `F s ≤ c` (including
any non-differentiable crossing point, where `0` is a global minimum). -/
theorem deriv_max_sub_const_eq {F : ℝ → ℝ} (hF : Differentiable ℝ F) (c s : ℝ) :
    deriv (fun x => max (F x - c) 0) s = if c < F s then deriv F s else 0 := by
  split_ifs with hcs
  · have hopen : IsOpen {x : ℝ | c < F x} := isOpen_lt continuous_const hF.continuous
    have hmem : {x : ℝ | c < F x} ∈ 𝓝 s := hopen.mem_nhds hcs
    have heq : (fun x => max (F x - c) 0) =ᶠ[𝓝 s] (fun x => F x - c) := by
      filter_upwards [hmem] with x hx
      exact max_eq_left (sub_nonneg.mpr (le_of_lt hx))
    rw [heq.deriv_eq, ((hF s).hasDerivAt.sub_const c).deriv]
  · have hle : F s - c ≤ 0 := sub_nonpos.mpr (not_lt.mp hcs)
    have hmin : IsLocalMin (fun x => max (F x - c) 0) s := by
      apply Filter.Eventually.of_forall
      intro x
      simp [max_eq_right hle]
    exact hmin.deriv_eq_zero

/-- For `C¹` `F: ℝ → ℝ`, `s ↦ (deriv (fun x => max (F x - c) 0) s)²` equals the indicator of
`{s | c < F s}` times `(deriv F s)²`, hence is integrable on every compact interval `[a, b]`. -/
theorem integrableOn_sq_deriv_max_sub_const {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (c a b : ℝ) :
    IntegrableOn (fun s => (deriv (fun x => max (F x - c) 0) s) ^ 2) (Icc a b) := by
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hF'_cont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have heq : (fun s => (deriv (fun x => max (F x - c) 0) s) ^ 2) =
      ({s : ℝ | c < F s}).indicator (fun s => (deriv F s) ^ 2) := by
    ext s
    rw [deriv_max_sub_const_eq hF_diff]
    by_cases hcs : c < F s <;> simp [hcs]
  rw [heq]
  exact ((hF'_cont.pow 2).integrableOn_Icc).indicator
    (isOpen_lt continuous_const hF.continuous).measurableSet

/-- Elementary 1D Cauchy–Schwarz inequality on `[a, b]` (`a ≤ b`):
`(∫_a^b f(s) ds)² ≤ (b - a) ∫_a^b f(s)² ds`. -/
theorem sq_intervalIntegral_le_sub_mul_integral_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, (f s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set I := ∫ s in a..b, f s
    set μ := I / (b - a)
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hf_int : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
    have hf2_int : IntervalIntegrable (fun s => (f s) ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable_of_Icc hab
    have hnonneg : 0 ≤ ∫ s in a..b, (f s - μ) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun s _ => sq_nonneg _)
    have hexpand : (fun s => (f s - μ) ^ 2) =
        fun s => ((f s) ^ 2 + (-2 * μ) * f s) + μ ^ 2 := by
      ext s; ring
    rw [hexpand,
      intervalIntegral.integral_add (hf2_int.add (hf_int.const_mul (-2 * μ)))
        intervalIntegrable_const,
      intervalIntegral.integral_add hf2_int (hf_int.const_mul (-2 * μ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have hmul := mul_nonneg hpos.le hnonneg
    have hid : (b - a) * (((∫ s in a..b, (f s) ^ 2) + -2 * μ * I) + (b - a) * μ ^ 2) =
        (b - a) * (∫ s in a..b, (f s) ^ 2) - I ^ 2 := by
      dsimp [μ]
      field_simp [hpos.ne']
      ring
    linarith

theorem exp_one_fourth_lt : rexp (1 / 4) < 1.2840255 := by
  have hpow : (rexp (1 / 4)) ^ 4 < (1.2840255 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow

theorem one_sub_exp_one_fourth_div_two_gt : 0.35798725 < 1 - rexp (1 / 4) / 2 := by
  linarith [exp_one_fourth_lt]

theorem one_sub_exp_one_fourth_div_two_pos : 0 < 1 - rexp (1 / 4) / 2 := by
  linarith [one_sub_exp_one_fourth_div_two_gt]

/-- Forward (`[v₀, v₀ + δ]`) above-`2κ` cubic Tauberian lower bound: if `F(v₀) = M_I > 8κ` and `F` dips to `≤ (e^δ / δ) κ` at some point of
`[v₀, v₀ + δ]` (`δ = 2κ / M_I`), then the truncated derivative energy on `[v₀, v₀ + δ]` is at least
`((1/2) (1 - e^{1/4}/2)²) M_I³ / κ`. -/
theorem cubic_tauberian_right_of_exists_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {v₀ kappa M_I : ℝ} (hkappa : 0 < kappa) (hM : 8 * kappa < M_I) (hv₀_val : F v₀ = M_I)
    (hmin : ∃ w ∈ Icc v₀ (v₀ + 2 * kappa / M_I),
      F w ≤ (rexp (2 * kappa / M_I) / (2 * kappa / M_I)) * kappa) :
    ((1 / 2) * (1 - rexp (1 / 4) / 2) ^ 2) * (M_I ^ 3 / kappa) ≤
      ∫ s in Ioc v₀ (v₀ + 2 * kappa / M_I),
        (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2 := by
  set δ := 2 * kappa / M_I
  have hM_pos : 0 < M_I := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 4 := (tauberian_delta_bounds hkappa le_rfl hM).2
  set L := (rexp (1 / 4) / 2) * M_I
  have hexp_gt_one : 1 < rexp (1 / 4) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hL_gt_2k : 2 * kappa < L := by
    dsimp [L]
    nlinarith
  have hL_lt_M : L < M_I := by
    dsimp [L]
    linarith [mul_pos one_sub_exp_one_fourth_div_two_pos hM_pos]
  have h_ed_le_L : (rexp δ / δ) * kappa ≤ L := by
    have h_kd : kappa / δ = M_I / 2 := by
      dsimp [δ]
      field_simp [hkappa.ne', hM_pos.ne']
    have hexp_le : rexp δ ≤ rexp (1 / 4) := Real.exp_le_exp.mpr hδ_lt.le
    calc
      (rexp δ / δ) * kappa = rexp δ * (kappa / δ) := by ring
      _ = rexp δ * (M_I / 2) := by rw [h_kd]
      _ ≤ rexp (1 / 4) * (M_I / 2) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = L := by ring
  obtain ⟨w, hw_mem, hw_le⟩ := hmin
  set S : Set ℝ := Icc v₀ (v₀ + δ) ∩ {u | F u ≤ L}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le hF.continuous continuous_const)
  have hS_ne : S.Nonempty := ⟨w, hw_mem, hw_le.trans h_ed_le_L⟩
  have hS_bdd : BddBelow S := ⟨v₀, fun u hu => hu.1.1⟩
  set u₁ := sInf S
  have hu₁_mem : u₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hv₀_le_u₁ : v₀ ≤ u₁ := hu₁_mem.1.1
  have hu₁_le_end : u₁ ≤ v₀ + δ := hu₁_mem.1.2
  have hFu₁_le : F u₁ ≤ L := hu₁_mem.2
  have hv₀_lt_u₁ : v₀ < u₁ := by
    rcases eq_or_lt_of_le hv₀_le_u₁ with heq | hlt
    · exfalso; rw [← heq, hv₀_val] at hFu₁_le; linarith
    · exact hlt
  have h_gt_on_Ico : ∀ s ∈ Ico v₀ u₁, L < F s := by
    intro s hs
    by_contra hle
    rw [not_lt] at hle
    have hs_mem_S : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hu₁_le_end⟩, hle⟩
    exact not_lt_of_ge (csInf_le hS_bdd hs_mem_S) hs.2
  have hL_le_Fu₁ : L ≤ F u₁ := by
    by_contra hlt
    rw [not_le] at hlt
    have hopen : IsOpen {x : ℝ | F x < L} := isOpen_lt hF.continuous continuous_const
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen u₁ hlt
    set s := max v₀ (u₁ - r / 2)
    have hs_mem : s ∈ Ico v₀ u₁ := ⟨le_max_left _ _, max_lt hv₀_lt_u₁ (by linarith)⟩
    have hs_dist : dist s u₁ < r := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs_mem.2])]
      have hge : u₁ - r / 2 ≤ s := le_max_right _ _
      linarith
    have hFs_lt : F s < L := hr_ball hs_dist
    linarith [h_gt_on_Ico s hs_mem]
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hF'_cont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hderiv_eq : ∀ s ∈ Icc v₀ u₁,
      deriv (fun x => max (F x - 2 * kappa) 0) s = deriv F s := by
    intro s hs
    rw [deriv_max_sub_const_eq hF_diff]
    have hFs_ge_L : L ≤ F s := by
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · exact hL_le_Fu₁
      · exact (h_gt_on_Ico s ⟨hs.1, hslt⟩).le
    have hgt : 2 * kappa < F s := hL_gt_2k.trans_le hFs_ge_L
    split_ifs
    rfl
  have hftc : ∫ s in v₀..u₁, deriv F s = F u₁ - F v₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hF_diff x).hasDerivAt) (hF'_cont.intervalIntegrable v₀ u₁)
  have hcs : (F u₁ - F v₀) ^ 2 ≤ (u₁ - v₀) * ∫ s in v₀..u₁, (deriv F s) ^ 2 := by
    rw [← hftc]
    exact sq_intervalIntegral_le_sub_mul_integral_sq hv₀_le_u₁ hF'_cont.continuousOn
  have hdiff_ge : (1 - rexp (1 / 4) / 2) * M_I ≤ F v₀ - F u₁ := by
    rw [hv₀_val]
    dsimp [L] at hFu₁_le
    linarith
  have hsq_ge : ((1 - rexp (1 / 4) / 2) * M_I) ^ 2 ≤ (F u₁ - F v₀) ^ 2 := by
    have hpos_lhs : 0 ≤ (1 - rexp (1 / 4) / 2) * M_I :=
      mul_nonneg one_sub_exp_one_fourth_div_two_pos.le hM_pos.le
    have hneg_sq : (F u₁ - F v₀) ^ 2 = (F v₀ - F u₁) ^ 2 := by ring
    rw [hneg_sq]
    exact pow_le_pow_left₀ hpos_lhs hdiff_ge 2
  have hint_eq : ∫ s in v₀..u₁, (deriv F s) ^ 2 =
      ∫ s in Ioc v₀ u₁, (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2 := by
    rw [intervalIntegral.integral_of_le hv₀_le_u₁]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [hderiv_eq s ⟨hs.1.le, hs.2⟩]
  have hint_nonneg : 0 ≤ ∫ s in v₀..u₁, (deriv F s) ^ 2 :=
    intervalIntegral.integral_nonneg hv₀_le_u₁ (fun _ _ => sq_nonneg _)
  have hlen_le : u₁ - v₀ ≤ δ := by linarith
  have hstep1 : ((1 - rexp (1 / 4) / 2) * M_I) ^ 2 ≤
      δ * ∫ s in Ioc v₀ u₁, (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2 := by
    rw [← hint_eq]
    exact hsq_ge.trans (hcs.trans (mul_le_mul_of_nonneg_right hlen_le hint_nonneg))
  set J := ∫ s in Ioc v₀ (v₀ + δ), (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2
  have hmono : ∫ s in Ioc v₀ u₁, (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2 ≤ J := by
    refine setIntegral_mono_set
      ((integrableOn_sq_deriv_max_sub_const hF (2 * kappa) v₀ (v₀ + δ)).mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun _ => sq_nonneg _) ?_
    exact ae_of_all _ fun _ hx => Ioc_subset_Ioc_right hu₁_le_end hx
  have hstep2 : ((1 - rexp (1 / 4) / 2) * M_I) ^ 2 ≤ δ * J :=
    hstep1.trans (mul_le_mul_of_nonneg_left hmono hδ_pos.le)
  have hmul := mul_le_mul_of_nonneg_left hstep2 (show 0 ≤ M_I / (2 * kappa) by positivity)
  have hlhs : (M_I / (2 * kappa)) * ((1 - rexp (1 / 4) / 2) * M_I) ^ 2 =
      ((1 / 2) * (1 - rexp (1 / 4) / 2) ^ 2) * (M_I ^ 3 / kappa) := by
    field_simp [hkappa.ne']
  have hrhs : (M_I / (2 * kappa)) * (δ * J) = J := by
    have h_inv : (M_I / (2 * kappa)) * δ = 1 := by
      dsimp [δ]
      field_simp [hkappa.ne', hM_pos.ne']
    rw [← mul_assoc, h_inv, one_mul]
  rwa [hlhs, hrhs] at hmul

/-- Backward (`[v₀ - δ, v₀]`) above-`2κ` cubic Tauberian lower bound, deduced from
`cubic_tauberian_right_of_exists_le` via log-time reflection `s ↦ F(-s)`. -/
theorem cubic_tauberian_left_of_exists_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {v₀ kappa M_I : ℝ} (hkappa : 0 < kappa) (hM : 8 * kappa < M_I) (hv₀_val : F v₀ = M_I)
    (hmin : ∃ w ∈ Icc (v₀ - 2 * kappa / M_I) v₀,
      F w ≤ (rexp (2 * kappa / M_I) / (2 * kappa / M_I)) * kappa) :
    ((1 / 2) * (1 - rexp (1 / 4) / 2) ^ 2) * (M_I ^ 3 / kappa) ≤
      ∫ s in Ioc (v₀ - 2 * kappa / M_I) v₀,
        (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2 := by
  set δ := 2 * kappa / M_I
  have hM_pos : 0 < M_I := by linarith
  have hδ_pos : 0 < δ := by positivity
  set Frev : ℝ → ℝ := fun s => F (-s)
  have hFrev : ContDiff ℝ 1 Frev := hF.comp contDiff_neg
  obtain ⟨w, hw_mem, hw_le⟩ := hmin
  have hmin_rev : ∃ w' ∈ Icc (-v₀) (-v₀ + δ), Frev w' ≤ (rexp δ / δ) * kappa :=
    ⟨-w, ⟨by linarith [hw_mem.2], by linarith [hw_mem.1]⟩, by simpa [Frev] using hw_le⟩
  have hright := cubic_tauberian_right_of_exists_le hFrev hkappa hM (by simp [Frev, hv₀_val])
    hmin_rev
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hFrev_diff : Differentiable ℝ Frev := hFrev.differentiable one_ne_zero
  set g : ℝ → ℝ := fun x => (deriv (fun y => max (F y - 2 * kappa) 0) x) ^ 2
  have hpt : ∀ s : ℝ, (deriv (fun x => max (Frev x - 2 * kappa) 0) s) ^ 2 = g (-s) := by
    intro s
    dsimp [g]
    rw [deriv_max_sub_const_eq hFrev_diff, deriv_max_sub_const_eq hF_diff]
    by_cases hlt : 2 * kappa < F (-s)
    · have hlt' : 2 * kappa < Frev s := hlt
      have hd : deriv Frev s = -deriv F (-s) := by
        have hc : HasDerivAt Frev (deriv F (-s) * -1) s :=
          (hF_diff (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
        simpa using hc.deriv
      simp [hlt, hlt', hd]
    · have hlt' : ¬ (2 * kappa < Frev s) := hlt
      simp [hlt, hlt']
  have hint_eq : ∫ s in Ioc (-v₀) (-v₀ + δ),
      (deriv (fun x => max (Frev x - 2 * kappa) 0) s) ^ 2 =
      ∫ s in Ioc (v₀ - δ) v₀, g s := by
    have h1 : ∫ s in Ioc (-v₀) (-v₀ + δ),
        (deriv (fun x => max (Frev x - 2 * kappa) 0) s) ^ 2 =
        ∫ s in (-v₀)..(-v₀ + δ), g (-s) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ => hpt s
    rw [h1, intervalIntegral.integral_comp_neg]
    have h_bounds : -(-v₀ + δ) = v₀ - δ ∧ -(-v₀) = v₀ := ⟨by ring, by ring⟩
    rw [h_bounds.1, h_bounds.2, intervalIntegral.integral_of_le (by linarith)]
  rwa [hint_eq] at hright

/-- **1D Log-Time Padded Two-Sided Cubic Tauberian Inequality**:
for any nonnegative `C¹` profile `F: ℝ → ℝ` attaining `F v₀ = M_I > lam ≥ 8κ` at
`v₀ ∈ [v_a, v_b]` (interior or boundary!) and obeying the ergodic exponential Cesàro average bound
`∫_0^∞ e^{-a} F(v - a) da ≤ κ`, the above-`2κ` square-function integral on
`[v_a - 1/4, v_b + 1/4]` is bounded below by `(1 - e^{1/4}/2)² (M_I³ / κ)`. -/
theorem cubic_tauberian_log_time_padded {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hF_nonneg : ∀ s, 0 ≤ F s) {v_a v_b v₀ kappa lam M_I : ℝ}
    (hv₀ : v₀ ∈ Icc v_a v_b) (hv₀_val : F v₀ = M_I)
    (hkappa : 0 < kappa) (hlam : 8 * kappa ≤ lam) (hM : lam < M_I)
    (h_int : ∀ v : ℝ, IntegrableOn (fun a => rexp (-a) * F (v - a)) (Ioi 0))
    (h_erg : ∀ v : ℝ, ∫ a in Ioi 0, rexp (-a) * F (v - a) ≤ kappa) :
    (1 - rexp (1 / 4) / 2) ^ 2 * (M_I ^ 3 / kappa) ≤
      ∫ s in Icc (v_a - 1 / 4) (v_b + 1 / 4),
        (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2 := by
  set δ := 2 * kappa / M_I
  have h8M : 8 * kappa < M_I := lt_of_le_of_lt hlam hM
  obtain ⟨hδ_pos, hδ_lt⟩ := tauberian_delta_bounds hkappa hlam hM
  obtain ⟨hmin_r, hmin_l⟩ := exists_right_and_left_le_of_ergodic_exp_integral hF.continuous
    hF_nonneg hδ_pos (h_int (v₀ + δ)) (h_erg (v₀ + δ)) (h_int v₀) (h_erg v₀)
  have hr := cubic_tauberian_right_of_exists_le hF hkappa h8M hv₀_val hmin_r
  have hl := cubic_tauberian_left_of_exists_le hF hkappa h8M hv₀_val hmin_l
  set g : ℝ → ℝ := fun s => (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2
  have hg_int_pad : IntegrableOn g (Icc (v_a - 1 / 4) (v_b + 1 / 4)) :=
    integrableOn_sq_deriv_max_sub_const hF (2 * kappa) (v_a - 1 / 4) (v_b + 1 / 4)
  have hsub_l : Ioc (v₀ - δ) v₀ ⊆ Icc (v_a - 1 / 4) (v_b + 1 / 4) := fun s hs =>
    ⟨by linarith [hv₀.1, hs.1], by linarith [hv₀.2, hs.2]⟩
  have hsub_r : Ioc v₀ (v₀ + δ) ⊆ Icc (v_a - 1 / 4) (v_b + 1 / 4) := fun s hs =>
    ⟨by linarith [hv₀.1, hs.1], by linarith [hv₀.2, hs.2]⟩
  have hdisj : Disjoint (Ioc (v₀ - δ) v₀) (Ioc v₀ (v₀ + δ)) :=
    Set.disjoint_left.mpr fun s hsl hsr => by linarith [hsl.2, hsr.1]
  have hunion_le : (∫ s in Ioc (v₀ - δ) v₀, g s) + (∫ s in Ioc v₀ (v₀ + δ), g s) ≤
      ∫ s in Icc (v_a - 1 / 4) (v_b + 1 / 4), g s := by
    rw [← setIntegral_union hdisj measurableSet_Ioc (hg_int_pad.mono_set hsub_l)
      (hg_int_pad.mono_set hsub_r)]
    exact setIntegral_mono_set hg_int_pad (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hx => Set.union_subset hsub_l hsub_r hx)
  calc
    (1 - rexp (1 / 4) / 2) ^ 2 * (M_I ^ 3 / kappa)
        = ((1 / 2) * (1 - rexp (1 / 4) / 2) ^ 2) * (M_I ^ 3 / kappa) +
          ((1 / 2) * (1 - rexp (1 / 4) / 2) ^ 2) * (M_I ^ 3 / kappa) := by ring
    _ ≤ (∫ s in Ioc (v₀ - δ) v₀, g s) + (∫ s in Ioc v₀ (v₀ + δ), g s) := add_le_add hl hr
    _ ≤ ∫ s in Icc (v_a - 1 / 4) (v_b + 1 / 4), g s := hunion_le

/-- **1D Log-Time Unpadded Cubic Tauberian Inequality**:
whenever `v_b - v_a ≥ 1 / 2` (and `v₀ ∈ [v_a, v_b]`, boundary or interior!), zero endpoint padding
is required:
`((1/2) (1 - e^{1/4}/2)²) (M_I³ / κ) ≤ ∫_{v_a}^{v_b} (deriv (max(F - 2κ, 0)))² ds`. -/
theorem cubic_tauberian_log_time_unpadded {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hF_nonneg : ∀ s, 0 ≤ F s) {v_a v_b v₀ kappa lam M_I : ℝ}
    (hwidth : 1 / 2 ≤ v_b - v_a) (hv₀ : v₀ ∈ Icc v_a v_b) (hv₀_val : F v₀ = M_I)
    (hkappa : 0 < kappa) (hlam : 8 * kappa ≤ lam) (hM : lam < M_I)
    (h_int : ∀ v : ℝ, IntegrableOn (fun a => rexp (-a) * F (v - a)) (Ioi 0))
    (h_erg : ∀ v : ℝ, ∫ a in Ioi 0, rexp (-a) * F (v - a) ≤ kappa) :
    ((1 / 2) * (1 - rexp (1 / 4) / 2) ^ 2) * (M_I ^ 3 / kappa) ≤
      ∫ s in Icc v_a v_b, (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2 := by
  set δ := 2 * kappa / M_I
  have h8M : 8 * kappa < M_I := lt_of_le_of_lt hlam hM
  obtain ⟨hδ_pos, hδ_lt⟩ := tauberian_delta_bounds hkappa hlam hM
  obtain ⟨hmin_r, hmin_l⟩ := exists_right_and_left_le_of_ergodic_exp_integral hF.continuous
    hF_nonneg hδ_pos (h_int (v₀ + δ)) (h_erg (v₀ + δ)) (h_int v₀) (h_erg v₀)
  set g : ℝ → ℝ := fun s => (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2
  have hg_int : IntegrableOn g (Icc v_a v_b) :=
    integrableOn_sq_deriv_max_sub_const hF (2 * kappa) v_a v_b
  rcases right_or_left_Icc_subset_of_width_ge_half hwidth hv₀ hδ_lt.le with hsub | hsub
  · refine (cubic_tauberian_right_of_exists_le hF hkappa h8M hv₀_val hmin_r).trans ?_
    exact setIntegral_mono_set hg_int (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hx => hsub (Ioc_subset_Icc_self hx))
  · refine (cubic_tauberian_left_of_exists_le hF hkappa h8M hv₀_val hmin_l).trans ?_
    exact setIntegral_mono_set hg_int (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hx => hsub (Ioc_subset_Icc_self hx))

/-- **Single-Octave (`[0, log 2]`, i.e. `t ∈ [1, 2]`) Unpadded Cubic Tauberian Inequality**. -/
theorem cubic_tauberian_log_time_single_octave {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hF_nonneg : ∀ s, 0 ≤ F s) {v₀ kappa lam M_I : ℝ}
    (hv₀ : v₀ ∈ Icc 0 (Real.log 2)) (hv₀_val : F v₀ = M_I)
    (hkappa : 0 < kappa) (hlam : 8 * kappa ≤ lam) (hM : lam < M_I)
    (h_int : ∀ v : ℝ, IntegrableOn (fun a => rexp (-a) * F (v - a)) (Ioi 0))
    (h_erg : ∀ v : ℝ, ∫ a in Ioi 0, rexp (-a) * F (v - a) ≤ kappa) :
    ((1 / 2) * (1 - rexp (1 / 4) / 2) ^ 2) * (M_I ^ 3 / kappa) ≤
      ∫ s in Icc 0 (Real.log 2), (deriv (fun x => max (F x - 2 * kappa) 0) s) ^ 2 :=
  cubic_tauberian_log_time_unpadded hF hF_nonneg (by linarith [one_half_lt_log_two])
    hv₀ hv₀_val hkappa hlam hM h_int h_erg

/-! ## 5. Exact `κ = λ / (8 + B)` Weak-Type Cubic Tauberian Optimization & Numerical Bounds -/

/-- Exact padded/global cubic Tauberian coefficient bound:
`2 * (1 - exp(1/4) / 2)^{-2/3} < 3.967`. -/
theorem padded_tauberian_const_lt_3967 :
    2 * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) < 3.967 := by
  set c := 1 - rexp (1 / 4) / 2
  have hc_gt : 0.35798725 < c := one_sub_exp_one_fourth_div_two_gt
  have hc_pos : 0 < c := one_sub_exp_one_fourth_div_two_pos
  have hc_sq_gt : (0.35798725 : ℝ) ^ 2 < c ^ 2 :=
    pow_lt_pow_left₀ hc_gt (by norm_num) (by norm_num)
  have hpow3 : (2 * c ^ (-(2 / 3 : ℝ))) ^ 3 = 8 / c ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc_pos.le]
    have hexp : -(2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hc_pos.le, Real.rpow_natCast]
    ring
  have hnum : (8 : ℝ) < 3.967 ^ 3 * 0.35798725 ^ 2 := by norm_num
  have hdiv_lt : 8 / c ^ 2 < 3.967 ^ 3 := by
    rw [div_lt_iff₀ (pow_pos hc_pos 2)]
    linarith [mul_lt_mul_of_pos_left hc_sq_gt (show (0 : ℝ) < 3.967 ^ 3 by norm_num)]
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (hpow3.trans_lt hdiv_lt)

/-- Clean integer bound `2 * (1 - exp(1/4) / 2)^{-2/3} < 4`. -/
theorem padded_tauberian_const_lt_four :
    2 * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) < 4 := by
  linarith [padded_tauberian_const_lt_3967]

/-- Exact unpadded single-octave cubic Tauberian coefficient bound:
`2^{4/3} * (1 - exp(1/4) / 2)^{-2/3} < 4.998`. -/
theorem unpadded_octave_tauberian_const_lt_4998 :
    (2 : ℝ) ^ (4 / 3 : ℝ) * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) < 4.998 := by
  set c := 1 - rexp (1 / 4) / 2
  have hc_gt : 0.35798725 < c := one_sub_exp_one_fourth_div_two_gt
  have hc_pos : 0 < c := one_sub_exp_one_fourth_div_two_pos
  have hc_sq_gt : (0.35798725 : ℝ) ^ 2 < c ^ 2 :=
    pow_lt_pow_left₀ hc_gt (by norm_num) (by norm_num)
  have hpow3 : ((2 : ℝ) ^ (4 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) ^ 3 = 16 / c ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc_pos.le]
    have hexp2 : (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    have hexpc : -(2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
    rw [hexp2, hexpc, Real.rpow_natCast, Real.rpow_neg hc_pos.le, Real.rpow_natCast]
    ring
  have hnum : (16 : ℝ) < 4.998 ^ 3 * 0.35798725 ^ 2 := by norm_num
  have hdiv_lt : 16 / c ^ 2 < 4.998 ^ 3 := by
    rw [div_lt_iff₀ (pow_pos hc_pos 2)]
    linarith [mul_lt_mul_of_pos_left hc_sq_gt (show (0 : ℝ) < 4.998 ^ 3 by norm_num)]
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (hpow3.trans_lt hdiv_lt)

/-- Clean integer bound `2^{4/3} * (1 - exp(1/4) / 2)^{-2/3} < 5`. -/
theorem unpadded_octave_tauberian_const_lt_five :
    (2 : ℝ) ^ (4 / 3 : ℝ) * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) < 5 := by
  linarith [unpadded_octave_tauberian_const_lt_4998]

/-- Exact `κ = λ / (8 + B)` threshold-balancing identity & inequality:
for any `c₀ > 0`, `Q ≥ 0`, `m ≥ 0`, `lam > 0`, setting
`B:= c₀^{-1/3} Q^{1/3}` and `kappa:= lam / (8 + B)` satisfies `0 < kappa`, `8 * kappa ≤ lam`,
and `m / kappa + (Q * kappa * m) / (c₀ * (lam³ / kappa)) ≤ (16 + 2 * B) * (m / lam)`. -/
theorem cubic_tauberian_kappa_optimization {c₀ Q m lam : ℝ}
    (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hm : 0 ≤ m) (hlam : 0 < lam) :
    let B := c₀ ^ (-(1 / 3 : ℝ)) * Q ^ (1 / 3 : ℝ)
    let kappa := lam / (8 + B)
    0 < kappa ∧ 8 * kappa ≤ lam ∧
      m / kappa + (Q * kappa * m) / (c₀ * (lam ^ 3 / kappa)) ≤ (16 + 2 * B) * (m / lam) := by
  intro B kappa
  have hB_nonneg : 0 ≤ B := by positivity
  have h8B_pos : 0 < 8 + B := by linarith
  have hkappa_pos : 0 < kappa := div_pos hlam h8B_pos
  have h8k_le : 8 * kappa ≤ lam := by
    dsimp [kappa]
    rw [mul_div_assoc', div_le_iff₀ h8B_pos]
    nlinarith
  refine ⟨hkappa_pos, h8k_le, ?_⟩
  have hB3 : B ^ 3 = Q / c₀ := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast (c₀ ^ _), ← Real.rpow_mul hc₀.le,
      ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ]
    have he1 : -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 := by norm_num
    have he2 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [he1, he2, Real.rpow_neg_one, Real.rpow_one, inv_mul_eq_div]
  have h_term1 : m / kappa = (8 + B) * (m / lam) := by
    dsimp [kappa]
    field_simp [h8B_pos.ne', hlam.ne']
  have h_term2 : (Q * kappa * m) / (c₀ * (lam ^ 3 / kappa)) =
      (B ^ 3 / (8 + B) ^ 2) * (m / lam) := by
    have hQ_eq : Q = c₀ * B ^ 3 := by rw [hB3]; field_simp [hc₀.ne']
    rw [hQ_eq]
    dsimp [kappa]
    field_simp [hc₀.ne', h8B_pos.ne', hlam.ne']
  have hB_bound : B ^ 3 / (8 + B) ^ 2 ≤ 8 + B := by
    rw [div_le_iff₀ (pow_pos h8B_pos 2)]
    nlinarith [sq_nonneg B]
  rw [h_term1, h_term2, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hm hlam.le)
  linarith

/-- Measure-theoretic weak-`(1,1)` cubic Tauberian bound: if for every cap `κ > 0` there is a balayage domain `Ω` of measure
`μ(Ω) ≤ m / κ` outside which `M(x) > 8κ ⟹ c₀ (M(x)³ / κ) ≤ sqF(x)` with `∫_{Ωᶜ} sqF ≤ Q κ m`,
then for every `λ > 0`, `λ · μ{x: M(x) > λ} ≤ (16 + 2 c₀^{-1/3} Q^{1/3}) · m`. -/
theorem weakOneOne_of_cubic_tauberian {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (M : X → ℝ) {c₀ Q m : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hm : 0 ≤ m)
    (hbal : ∀ kappa : ℝ, 0 < kappa →
      ∃ (Ω : Set X) (sqF : X → ℝ),
        MeasurableSet Ω ∧
        μ Ω ≤ ENNReal.ofReal (m / kappa) ∧
        IntegrableOn sqF Ωᶜ μ ∧
        (∀ x ∈ Ωᶜ, 0 ≤ sqF x) ∧
        (∀ x ∈ Ωᶜ, 8 * kappa < M x → c₀ * (M x ^ 3 / kappa) ≤ sqF x) ∧
        ∫ x in Ωᶜ, sqF x ∂μ ≤ Q * kappa * m) :
    ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam * μ {x | lam < M x} ≤
        ENNReal.ofReal (16 + 2 * c₀ ^ (-(1 / 3 : ℝ)) * Q ^ (1 / 3 : ℝ)) * ENNReal.ofReal m := by
  intro lam hlam
  set B := c₀ ^ (-(1 / 3 : ℝ)) * Q ^ (1 / 3 : ℝ)
  set kappa := lam / (8 + B)
  obtain ⟨hkappa_pos, h8k_le, hopt⟩ := cubic_tauberian_kappa_optimization hc₀ hQ hm hlam
  obtain ⟨Ω, sqF, hΩ_meas, hΩ_vol, hsqF_int, hsqF_nn, htaub, hsqF_bound⟩ := hbal kappa hkappa_pos
  set A := c₀ * (lam ^ 3 / kappa)
  have hA_pos : 0 < A := by positivity
  set E_ext : Set X := {x | ENNReal.ofReal A ≤ ENNReal.ofReal (sqF x)} ∩ Ωᶜ
  have h_sub : {x | lam < M x} ⊆ Ω ∪ E_ext := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · right
      refine ⟨ENNReal.ofReal_le_ofReal ?_, hxΩ⟩
      have h8M : 8 * kappa < M x := lt_of_le_of_lt h8k_le hx
      have hpow : lam ^ 3 ≤ M x ^ 3 := pow_le_pow_left₀ hlam.le hx.le 3
      have hA_le : A ≤ c₀ * (M x ^ 3 / kappa) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hkappa_pos.le) hc₀.le
      exact hA_le.trans (htaub x hxΩ h8M)
  have h_markov_mul : ENNReal.ofReal A * μ E_ext ≤ ENNReal.ofReal (Q * kappa * m) := by
    have h_meas_eq : μ E_ext =
        (μ.restrict Ωᶜ) {x | ENNReal.ofReal A ≤ ENNReal.ofReal (sqF x)} :=
      (Measure.restrict_apply' hΩ_meas.compl).symm
    rw [h_meas_eq]
    have h_aem : AEMeasurable (fun x => ENNReal.ofReal (sqF x)) (μ.restrict Ωᶜ) :=
      hsqF_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have h_lint := mul_meas_ge_le_lintegral₀ h_aem (ENNReal.ofReal A)
    have h_ae_nn : 0 ≤ᵐ[μ.restrict Ωᶜ] sqF :=
      ae_restrict_of_forall_mem hΩ_meas.compl hsqF_nn
    have h_lint_eq : (∫⁻ x, ENNReal.ofReal (sqF x) ∂μ.restrict Ωᶜ) =
        ENNReal.ofReal (∫ x in Ωᶜ, sqF x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hsqF_int h_ae_nn).symm
    exact h_lint.trans (h_lint_eq.le.trans (ENNReal.ofReal_le_ofReal hsqF_bound))
  have h_ext_vol : μ E_ext ≤ ENNReal.ofReal ((Q * kappa * m) / A) := by
    have hA_ne_zero : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.mpr hA_pos).ne'
    rw [ENNReal.ofReal_div_of_pos hA_pos, ENNReal.le_div_iff_mul_le (Or.inl hA_ne_zero)
      (Or.inl ENNReal.ofReal_ne_top)]
    rwa [mul_comm]
  have h_tot_vol : μ {x | lam < M x} ≤
      ENNReal.ofReal (m / kappa + (Q * kappa * m) / A) := by
    calc
      μ {x | lam < M x} ≤ μ (Ω ∪ E_ext) := measure_mono h_sub
      _ ≤ μ Ω + μ E_ext := measure_union_le Ω E_ext
      _ ≤ ENNReal.ofReal (m / kappa) + ENNReal.ofReal ((Q * kappa * m) / A) :=
          add_le_add hΩ_vol h_ext_vol
      _ = ENNReal.ofReal (m / kappa + (Q * kappa * m) / A) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  calc
    ENNReal.ofReal lam * μ {x | lam < M x}
        ≤ ENNReal.ofReal lam * ENNReal.ofReal (m / kappa + (Q * kappa * m) / A) :=
          mul_le_mul_of_nonneg_left h_tot_vol zero_le
    _ = ENNReal.ofReal (lam * (m / kappa + (Q * kappa * m) / A)) :=
          (ENNReal.ofReal_mul hlam.le).symm
    _ ≤ ENNReal.ofReal (lam * ((16 + 2 * B) * (m / lam))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hopt hlam.le)
    _ = ENNReal.ofReal ((16 + 2 * B) * m) := by
          congr 1
          field_simp [hlam.ne']
    _ = ENNReal.ofReal (16 + 2 * B) * ENNReal.ofReal m :=
          ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (16 + 2 * c₀ ^ (-(1 / 3 : ℝ)) * Q ^ (1 / 3 : ℝ)) * ENNReal.ofReal m := by
          congr 2
          dsimp [B]
          ring

/-- **Global / Padded Weak-`(1,1)` Cubic Tauberian Bound**:
specializing `c₀ = (1 - exp(1/4)/2)²` gives `16 + 2 (1 - exp(1/4)/2)^{-2/3} Q^{1/3}
≤ 16 + 3.967 Q^{1/3} ≤ 16 + 4 Q^{1/3}`. -/
theorem global_padded_cubic_tauberian_norm_bounds {h_n Q_global : ℝ} (hQ : 0 ≤ Q_global)
    (h_exact : h_n ≤ 16 + 2 * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) * Q_global ^ (1 / 3 : ℝ)) :
    h_n ≤ 16 + 3.967 * Q_global ^ (1 / 3 : ℝ) ∧
      h_n ≤ 16 + 4 * Q_global ^ (1 / 3 : ℝ) := by
  have hQrpow : 0 ≤ Q_global ^ (1 / 3 : ℝ) := Real.rpow_nonneg hQ _
  have h1 : h_n ≤ 16 + 3.967 * Q_global ^ (1 / 3 : ℝ) :=
    h_exact.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right padded_tauberian_const_lt_3967.le hQrpow) 16)
  exact ⟨h1, h1.trans (by linarith)⟩

/-- Exact conversion `2 * ((1/2) * c²)^{-1/3} = 2^{4/3} * c^{-2/3}` for the unpadded single-octave
Tauberian constant. -/
theorem unpadded_octave_c0_rpow_eq :
    2 * (((1 / 2 : ℝ) * (1 - rexp (1 / 4) / 2) ^ 2) ^ (-(1 / 3 : ℝ))) =
      (2 : ℝ) ^ (4 / 3 : ℝ) * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) := by
  set c := 1 - rexp (1 / 4) / 2
  have hc_pos : 0 < c := one_sub_exp_one_fourth_div_two_pos
  rw [Real.mul_rpow (by norm_num) (sq_nonneg c)]
  have hhalf : (1 / 2 : ℝ) ^ (-(1 / 3 : ℝ)) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
  have hcsq : (c ^ 2) ^ (-(1 / 3 : ℝ)) = c ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc_pos.le]
    norm_num
  have h2mul : (2 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) := by
    have hexp : (4 / 3 : ℝ) = 1 + 1 / 3 := by norm_num
    rw [hexp, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hhalf, hcsq, ← mul_assoc, h2mul]

/-- **Unpadded Single-Octave (`[1, 2]`) Weak-`(1,1)` Cubic Tauberian Bound**:
`H_oct ≤ 16 + 2^{4/3} (1 - exp(1/4)/2)^{-2/3} Q_oct^{1/3} ≤ 16 + 4.998 Q_oct^{1/3}
≤ 16 + 5 Q_oct^{1/3}`. -/
theorem single_octave_unpadded_cubic_tauberian_norm_bounds {H_oct Q_oct : ℝ} (hQ : 0 ≤ Q_oct)
    (h_exact : H_oct ≤ 16 +
      (2 : ℝ) ^ (4 / 3 : ℝ) * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) * Q_oct ^ (1 / 3 : ℝ)) :
    H_oct ≤ 16 + 4.998 * Q_oct ^ (1 / 3 : ℝ) ∧
      H_oct ≤ 16 + 5 * Q_oct ^ (1 / 3 : ℝ) := by
  have hQrpow : 0 ≤ Q_oct ^ (1 / 3 : ℝ) := Real.rpow_nonneg hQ _
  have h1 : H_oct ≤ 16 + 4.998 * Q_oct ^ (1 / 3 : ℝ) :=
    h_exact.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right unpadded_octave_tauberian_const_lt_4998.le hQrpow) 16)
  exact ⟨h1, h1.trans (by linarith)⟩

/-- Measure-level **Global / Padded Weak-`(1,1)` Cubic Tauberian Bound**:
yields both the exact constant `16 + 2 (1 - exp(1/4)/2)^{-2/3} Q_global^{1/3}` and the numerical
bound `16 + 4 Q_global^{1/3}`. -/
theorem weakOneOne_global_padded_cubic_tauberian {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (M : X → ℝ) {Q_global m : ℝ} (hQ : 0 ≤ Q_global) (hm : 0 ≤ m)
    (hbal : ∀ kappa : ℝ, 0 < kappa →
      ∃ (Ω : Set X) (sqF : X → ℝ),
        MeasurableSet Ω ∧
        μ Ω ≤ ENNReal.ofReal (m / kappa) ∧
        IntegrableOn sqF Ωᶜ μ ∧
        (∀ x ∈ Ωᶜ, 0 ≤ sqF x) ∧
        (∀ x ∈ Ωᶜ, 8 * kappa < M x →
          (1 - rexp (1 / 4) / 2) ^ 2 * (M x ^ 3 / kappa) ≤ sqF x) ∧
        ∫ x in Ωᶜ, sqF x ∂μ ≤ Q_global * kappa * m) :
    ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam * μ {x | lam < M x} ≤
        ENNReal.ofReal
          (16 + 2 * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) * Q_global ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal m ∧
      ENNReal.ofReal lam * μ {x | lam < M x} ≤
        ENNReal.ofReal (16 + 4 * Q_global ^ (1 / 3 : ℝ)) * ENNReal.ofReal m := by
  intro lam hlam
  set c := 1 - rexp (1 / 4) / 2
  have hc_pos : 0 < c := one_sub_exp_one_fourth_div_two_pos
  have hc0_pos : 0 < c ^ 2 := pow_pos hc_pos 2
  have hmain := weakOneOne_of_cubic_tauberian μ M hc0_pos hQ hm hbal lam hlam
  have hcsq : (c ^ 2) ^ (-(1 / 3 : ℝ)) = c ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc_pos.le]
    norm_num
  rw [hcsq] at hmain
  refine ⟨hmain, hmain.trans ?_⟩
  have hle : 16 + 2 * c ^ (-(2 / 3 : ℝ)) * Q_global ^ (1 / 3 : ℝ) ≤
      16 + 4 * Q_global ^ (1 / 3 : ℝ) :=
    (global_padded_cubic_tauberian_norm_bounds hQ le_rfl).2
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le

/-- Measure-level **Unpadded Single-Octave (`[1, 2]`) Weak-`(1,1)` Cubic Tauberian Bound**:
yields both the exact constant `16 + 2^{4/3} (1 - exp(1/4)/2)^{-2/3} Q_oct^{1/3}` and the numerical
bound `16 + 5 Q_oct^{1/3}`. -/
theorem weakOneOne_single_octave_unpadded_cubic_tauberian {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (M : X → ℝ) {Q_oct m : ℝ} (hQ : 0 ≤ Q_oct) (hm : 0 ≤ m)
    (hbal : ∀ kappa : ℝ, 0 < kappa →
      ∃ (Ω : Set X) (sqF : X → ℝ),
        MeasurableSet Ω ∧
        μ Ω ≤ ENNReal.ofReal (m / kappa) ∧
        IntegrableOn sqF Ωᶜ μ ∧
        (∀ x ∈ Ωᶜ, 0 ≤ sqF x) ∧
        (∀ x ∈ Ωᶜ, 8 * kappa < M x →
          ((1 / 2) * (1 - rexp (1 / 4) / 2) ^ 2) * (M x ^ 3 / kappa) ≤ sqF x) ∧
        ∫ x in Ωᶜ, sqF x ∂μ ≤ Q_oct * kappa * m) :
    ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam * μ {x | lam < M x} ≤
        ENNReal.ofReal
          (16 + (2 : ℝ) ^ (4 / 3 : ℝ) * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) *
            Q_oct ^ (1 / 3 : ℝ)) * ENNReal.ofReal m ∧
      ENNReal.ofReal lam * μ {x | lam < M x} ≤
        ENNReal.ofReal (16 + 5 * Q_oct ^ (1 / 3 : ℝ)) * ENNReal.ofReal m := by
  intro lam hlam
  have hc_pos : 0 < 1 - rexp (1 / 4) / 2 := one_sub_exp_one_fourth_div_two_pos
  have hc0_pos : 0 < (1 / 2 : ℝ) * (1 - rexp (1 / 4) / 2) ^ 2 := by positivity
  have hmain := weakOneOne_of_cubic_tauberian μ M hc0_pos hQ hm hbal lam hlam
  rw [unpadded_octave_c0_rpow_eq] at hmain
  refine ⟨hmain, hmain.trans ?_⟩
  have hle : 16 + (2 : ℝ) ^ (4 / 3 : ℝ) * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) *
      Q_oct ^ (1 / 3 : ℝ) ≤ 16 + 5 * Q_oct ^ (1 / 3 : ℝ) :=
    (single_octave_unpadded_cubic_tauberian_norm_bounds hQ le_rfl).2
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le

/-! ## 6. Dyadic Time-Octave Additivity & Conditional Naor–Tao Synthesis -/

/-- Number of consecutive dyadic time octaves covering `[e^{-1/4} t_min, e^{1/4} n² t_min]`:
`K_n = ⌈(2 log n + 1/2) / log 2⌉`. -/
noncomputable def dyadicOctaveCount (n : ℕ) : ℕ :=
  Nat.ceil ((2 * Real.log (n : ℝ) + 1 / 2) / Real.log 2)

/-- For every `n ≥ 1`, `K_n ≤ 3 * log n + 2`. -/
theorem dyadicOctaveCount_le {n : ℕ} (hn : 1 ≤ n) :
    (dyadicOctaveCount n : ℝ) ≤ 3 * Real.log (n : ℝ) + 2 := by
  unfold dyadicOctaveCount
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have harg_nn : 0 ≤ (2 * Real.log (n : ℝ) + 1 / 2) / Real.log 2 := by positivity
  have hceil : (Nat.ceil ((2 * Real.log (n : ℝ) + 1 / 2) / Real.log 2) : ℝ) <
      (2 * Real.log (n : ℝ) + 1 / 2) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one harg_nn
  have hrhs : (2 * Real.log (n : ℝ) + 1 / 2) / Real.log 2 + 1 < 3 * Real.log (n : ℝ) + 2 := by
    rw [ ← lt_sub_iff_add_lt, div_lt_iff₀ hlog2_pos ]
    nlinarith
  linarith

/-- Covering endpoint inequality: `e^{1/4} n² t_min ≤ 2^{K_n} (e^{-1/4} t_min)` for `n ≥ 1` and
`t_min > 0`. -/
theorem padded_window_upper_le_two_pow_dyadicOctaveCount {n : ℕ} (hn : 1 ≤ n)
    {t_min : ℝ} (ht : 0 < t_min) :
    rexp (1 / 4) * (n : ℝ) ^ 2 * t_min ≤
      (2 : ℝ) ^ dyadicOctaveCount n * (rexp (-1 / 4) * t_min) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hceil : (2 * Real.log (n : ℝ) + 1 / 2) / Real.log 2 ≤ (dyadicOctaveCount n : ℝ) :=
    Nat.le_ceil _
  have hmul : 2 * Real.log (n : ℝ) + 1 / 2 ≤ (dyadicOctaveCount n : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp hceil
  have hexp_le : rexp (2 * Real.log (n : ℝ) + 1 / 2) ≤
      rexp ((dyadicOctaveCount n : ℝ) * Real.log 2) :=
    Real.exp_le_exp.mpr hmul
  have hlhs : rexp (2 * Real.log (n : ℝ) + 1 / 2) = (n : ℝ) ^ 2 * rexp (1 / 2) := by
    rw [Real.exp_add, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn_pos]
  have hrhs : rexp ((dyadicOctaveCount n : ℝ) * Real.log 2) = (2 : ℝ) ^ dyadicOctaveCount n := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hlhs, hrhs] at hexp_le
  have ht0_pos : 0 < rexp (-1 / 4) * t_min := by positivity
  have hscale := mul_le_mul_of_nonneg_right hexp_le ht0_pos.le
  have h_id : ((n : ℝ) ^ 2 * rexp (1 / 2)) * (rexp (-1 / 4) * t_min) =
      rexp (1 / 4) * (n : ℝ) ^ 2 * t_min := by
    have hexp_prod : rexp (1 / 2) * rexp (-1 / 4) = rexp (1 / 4) := by
      rw [← Real.exp_add]
      norm_num
    calc
      ((n : ℝ) ^ 2 * rexp (1 / 2)) * (rexp (-1 / 4) * t_min)
          = (rexp (1 / 2) * rexp (-1 / 4)) * (n : ℝ) ^ 2 * t_min := by ring
      _ = rexp (1 / 4) * (n : ℝ) ^ 2 * t_min := by rw [hexp_prod]
  rwa [h_id] at hscale

/-- Exact telescoping additivity of 1D interval integrals across `K` consecutive dyadic octaves
`[2^k t₀, 2^{k+1} t₀]`. -/
theorem intervalIntegral_dyadic_octaves_eq_sum {g : ℝ → ℝ} (t₀ : ℝ) :
    ∀ K : ℕ, (∀ j < K, IntervalIntegrable g volume ((2 : ℝ) ^ j * t₀) ((2 : ℝ) ^ (j + 1) * t₀)) →
      ∫ t in t₀..((2 : ℝ) ^ K * t₀), g t =
        ∑ k ∈ Finset.range K, ∫ t in ((2 : ℝ) ^ k * t₀)..((2 : ℝ) ^ (k + 1) * t₀), g t
  | 0, _ => by simp
  | K + 1, hint => by
      have hint_prev : IntervalIntegrable g volume t₀ ((2 : ℝ) ^ K * t₀) := by
        clear intervalIntegral_dyadic_octaves_eq_sum
        induction K with
        | zero => simp
        | succ m ihm =>
            exact (ihm fun j hj => hint j (by omega)).trans (hint m (by omega))
      have hint_last : IntervalIntegrable g volume ((2 : ℝ) ^ K * t₀) ((2 : ℝ) ^ (K + 1) * t₀) :=
        hint K (by omega)
      rw [Finset.sum_range_succ,
        ← intervalIntegral_dyadic_octaves_eq_sum t₀ K (fun j hj => hint j (by omega)),
        intervalIntegral.integral_add_adjacent_intervals hint_prev hint_last]

/-- Linear time-octave additivity for any nonnegative integrable temporal energy density `g ≥ 0`: the integral over `[e^{-1/4} t_min, e^{1/4} n² t_min]` is
bounded by the sum over `K_n` consecutive dyadic octaves `[2^k t₀, 2^{k+1} t₀]`
(`t₀ = e^{-1/4} t_min`). -/
theorem setIntegral_padded_window_le_sum_dyadic_octaves {n : ℕ} (hn : 1 ≤ n)
    {t_min : ℝ} (ht : 0 < t_min) {g : ℝ → ℝ} (hg_nn : ∀ t, 0 ≤ g t)
    (hg_int : IntegrableOn g
      (Icc (rexp (-1 / 4) * t_min) ((2 : ℝ) ^ dyadicOctaveCount n * (rexp (-1 / 4) * t_min)))) :
    let t₀ := rexp (-1 / 4) * t_min
    ∫ t in Icc t₀ (rexp (1 / 4) * (n : ℝ) ^ 2 * t_min), g t ≤
      ∑ k ∈ Finset.range (dyadicOctaveCount n),
        ∫ t in Icc ((2 : ℝ) ^ k * t₀) ((2 : ℝ) ^ (k + 1) * t₀), g t := by
  intro t₀
  set K := dyadicOctaveCount n
  have ht₀_pos : 0 < t₀ := by positivity
  have h_upper : rexp (1 / 4) * (n : ℝ) ^ 2 * t_min ≤ (2 : ℝ) ^ K * t₀ :=
    padded_window_upper_le_two_pow_dyadicOctaveCount hn ht
  have h1_le_2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
  have ht₀_le_end : t₀ ≤ (2 : ℝ) ^ K * t₀ := by nlinarith
  have h_mono : ∫ t in Icc t₀ (rexp (1 / 4) * (n : ℝ) ^ 2 * t_min), g t ≤
      ∫ t in Icc t₀ ((2 : ℝ) ^ K * t₀), g t :=
    setIntegral_mono_set hg_int (ae_of_all _ fun _ => hg_nn _)
      (ae_of_all _ fun _ hx => ⟨hx.1, hx.2.trans h_upper⟩)
  have h_ivl : ∀ j < K, IntervalIntegrable g volume ((2 : ℝ) ^ j * t₀) ((2 : ℝ) ^ (j + 1) * t₀) := by
    intro j hj
    have hj_lo : t₀ ≤ (2 : ℝ) ^ j * t₀ := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hj_hi : (2 : ℝ) ^ (j + 1) * t₀ ≤ (2 : ℝ) ^ K * t₀ := by
      have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hj_le : (2 : ℝ) ^ j * t₀ ≤ (2 : ℝ) ^ (j + 1) * t₀ := by
      have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hj_le]
    exact hg_int.mono_set fun x hx => ⟨hj_lo.trans hx.1, hx.2.trans hj_hi⟩
  have h_sum_eq : ∫ t in Icc t₀ ((2 : ℝ) ^ K * t₀), g t =
      ∑ k ∈ Finset.range K, ∫ t in Icc ((2 : ℝ) ^ k * t₀) ((2 : ℝ) ^ (k + 1) * t₀), g t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₀_le_end,
      intervalIntegral_dyadic_octaves_eq_sum t₀ K h_ivl]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_le : (2 : ℝ) ^ k * t₀ ≤ (2 : ℝ) ^ (k + 1) * t₀ := by
      have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    rw [intervalIntegral.integral_of_le hk_le, ← integral_Icc_eq_integral_Ioc]
  exact h_mono.trans h_sum_eq.le

/-- Windowed supremum `Q_{n, [e^{-1/4} t_min, e^{1/4} n² t_min]}^{(>2κ), *} ≤ (3 log n + 2) Q_oct`. -/
theorem windowed_Q_padded_le_mul_single_octave {n : ℕ} (hn : 1 ≤ n)
    {t_min Q_oct : ℝ} (ht : 0 < t_min) (hQ : 0 ≤ Q_oct) (Q_win : ℝ → ℝ → ℝ)
    (h_subadd : Q_win (rexp (-1 / 4) * t_min) (rexp (1 / 4) * (n : ℝ) ^ 2 * t_min) ≤
      ∑ k ∈ Finset.range (dyadicOctaveCount n),
        Q_win ((2 : ℝ) ^ k * (rexp (-1 / 4) * t_min))
          ((2 : ℝ) ^ (k + 1) * (rexp (-1 / 4) * t_min)))
    (h_dil : ∀ t₀ : ℝ, 0 < t₀ → Q_win t₀ (2 * t₀) ≤ Q_oct) :
    Q_win (rexp (-1 / 4) * t_min) (rexp (1 / 4) * (n : ℝ) ^ 2 * t_min) ≤
      (3 * Real.log (n : ℝ) + 2) * Q_oct := by
  have hsum_le : ∑ k ∈ Finset.range (dyadicOctaveCount n),
      Q_win ((2 : ℝ) ^ k * (rexp (-1 / 4) * t_min))
        ((2 : ℝ) ^ (k + 1) * (rexp (-1 / 4) * t_min)) ≤
      (dyadicOctaveCount n : ℝ) * Q_oct := by
    calc
      ∑ k ∈ Finset.range (dyadicOctaveCount n),
          Q_win ((2 : ℝ) ^ k * (rexp (-1 / 4) * t_min))
            ((2 : ℝ) ^ (k + 1) * (rexp (-1 / 4) * t_min))
          ≤ ∑ _k ∈ Finset.range (dyadicOctaveCount n), Q_oct := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h2k : (2 : ℝ) ^ (k + 1) * (rexp (-1 / 4) * t_min) =
                2 * ((2 : ℝ) ^ k * (rexp (-1 / 4) * t_min)) := by ring
            rw [h2k]
            exact h_dil _ (by positivity)
      _ = (dyadicOctaveCount n : ℝ) * Q_oct := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact h_subadd.trans (hsum_le.trans
    (mul_le_mul_of_nonneg_right (dyadicOctaveCount_le hn) hQ))

/-- Time-windowed Euclidean heat maximal operator `ℋ_{*, [t_a, t_b]} f(x) = sup_{t ∈ [t_a, t_b]} ‖H_t f(x)‖ₑ`. -/
noncomputable def heatMaximalWindowed (n : ℕ) (t_a t_b : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ⨆ t ∈ Icc t_a t_b, ‖heatSemigroup n t f x‖ₑ

/-- Explicit hypothesis predicate (`Prop` definition) encoding polynomial scale localization (`Naor–Tao 2010`, *J. Funct. Anal.* 259, Theorem 1.1 p. 736 & Theorem 2.1 p. 743):
a universal constant `C_NT ≥ 0` bounds `h_n ≤ C_NT * (1 + M)` whenever `M` bounds all polynomial
scale-ratio `[t_min, n² t_min]` windowed heat maximal norms `H_win t_min (n² t_min)`. -/
def NaorTaoScaleLocalization (n : ℕ) (C_NT h_n : ℝ) (H_win : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ C_NT ∧ ∀ M : ℝ, (∀ t_min : ℝ, 0 < t_min → H_win t_min ((n : ℝ) ^ 2 * t_min) ≤ M) →
    h_n ≤ C_NT * (1 + M)

/-- **Conditional `(log n)^{1/3}` Synthesis:**
combining `NaorTaoScaleLocalization`, the padded windowed cubic Tauberian bound `(1.5)`, and linear
dyadic time-octave additivity `(1.7)` yields both the exact padded-octave estimate
`h_n ≤ C_NT * (17 + 3.967 * (3 log n + 2)^{1/3} * Q_oct^{1/3})` and the clean `(log n)^{1/3}` form
`h_n ≤ (17 * C_NT) * (1 + (log n)^{1/3} * Q_oct^{1/3})` for all `n ≥ 3`. -/
theorem conditional_heat_maximal_log_one_third_bound {n : ℕ} (hn : 3 ≤ n)
    {C_NT h_n Q_oct : ℝ} (hQ : 0 ≤ Q_oct) (H_win Q_win : ℝ → ℝ → ℝ)
    (hNT : NaorTaoScaleLocalization n C_NT h_n H_win)
    (hTaub : ∀ t_a t_b : ℝ, 0 < t_a → t_a ≤ t_b →
      0 ≤ Q_win (rexp (-1 / 4) * t_a) (rexp (1 / 4) * t_b) ∧
      H_win t_a t_b ≤ 16 + 2 * (1 - rexp (1 / 4) / 2) ^ (-(2 / 3 : ℝ)) *
        (Q_win (rexp (-1 / 4) * t_a) (rexp (1 / 4) * t_b)) ^ (1 / 3 : ℝ))
    (hOct : ∀ t_min : ℝ, 0 < t_min →
      Q_win (rexp (-1 / 4) * t_min) (rexp (1 / 4) * (n : ℝ) ^ 2 * t_min) ≤
        (3 * Real.log (n : ℝ) + 2) * Q_oct) :
    h_n ≤ C_NT * (17 + 3.967 * (3 * Real.log (n : ℝ) + 2) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ)) ∧
      h_n ≤ (17 * C_NT) * (1 + (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ)) := by
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have h3log_nn : 0 ≤ 3 * Real.log (n : ℝ) + 2 := by linarith
  have h_win_bound : ∀ t_min : ℝ, 0 < t_min →
      H_win t_min ((n : ℝ) ^ 2 * t_min) ≤
        16 + 3.967 * (3 * Real.log (n : ℝ) + 2) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ) := by
    intro t_min ht
    have hta_le_tb : t_min ≤ (n : ℝ) ^ 2 * t_min := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    obtain ⟨hQwin_nn, hH⟩ := hTaub t_min ((n : ℝ) ^ 2 * t_min) ht hta_le_tb
    have h1 := (global_padded_cubic_tauberian_norm_bounds hQwin_nn hH).1
    have hOct' : Q_win (rexp (-1 / 4) * t_min) (rexp (1 / 4) * ((n : ℝ) ^ 2 * t_min)) ≤
        (3 * Real.log (n : ℝ) + 2) * Q_oct := by
      rw [← mul_assoc (rexp (1 / 4))]
      exact hOct t_min ht
    have hQ_le : (Q_win (rexp (-1 / 4) * t_min)
        (rexp (1 / 4) * ((n : ℝ) ^ 2 * t_min))) ^ (1 / 3 : ℝ) ≤
        (3 * Real.log (n : ℝ) + 2) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ) := by
      rw [← Real.mul_rpow h3log_nn hQ]
      exact Real.rpow_le_rpow hQwin_nn hOct' (by positivity)
    linarith [mul_le_mul_of_nonneg_left hQ_le (show (0 : ℝ) ≤ 3.967 by norm_num)]
  have h_eq18 : h_n ≤ C_NT *
      (17 + 3.967 * (3 * Real.log (n : ℝ) + 2) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ)) := by
    have hM := hNT.2 _ h_win_bound
    linarith
  refine ⟨h_eq18, h_eq18.trans ?_⟩
  have h3log_le_8log : 3 * Real.log (n : ℝ) + 2 ≤ 8 * Real.log (n : ℝ) := by linarith
  have hrpow_le : (3 * Real.log (n : ℝ) + 2) ^ (1 / 3 : ℝ) ≤
      2 * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := by
    have h8 : (8 * Real.log (n : ℝ)) ^ (1 / 3 : ℝ) = 2 * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      have h82 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
        have : (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h82]
    rw [← h8]
    exact Real.rpow_le_rpow h3log_nn h3log_le_8log (by positivity)
  have hQrpow_nn : 0 ≤ Q_oct ^ (1 / 3 : ℝ) := Real.rpow_nonneg hQ _
  have h_inner : 17 + 3.967 * (3 * Real.log (n : ℝ) + 2) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ) ≤
      17 * (1 + (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ)) := by
    have hmul1 : 3.967 * (3 * Real.log (n : ℝ) + 2) ^ (1 / 3 : ℝ) ≤
        17 * (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := by
      have hlog_rpow_nn : 0 ≤ (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_nonneg (by linarith) _
      linarith [mul_le_mul_of_nonneg_left hrpow_le (show (0 : ℝ) ≤ 3.967 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hmul1 hQrpow_nn]
  calc
    C_NT * (17 + 3.967 * (3 * Real.log (n : ℝ) + 2) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ))
        ≤ C_NT * (17 * (1 + (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h_inner hNT.1
    _ = (17 * C_NT) * (1 + (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * Q_oct ^ (1 / 3 : ℝ)) := by ring

end EuclideanMaximal
