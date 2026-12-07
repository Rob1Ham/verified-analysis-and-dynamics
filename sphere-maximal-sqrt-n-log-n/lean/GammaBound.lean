/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# An upper bound of Stirling type for `Γ(n/2 + 1)`

For every integer `n ≥ 1`,

    Γ(n/2 + 1) ≤ √(π e / 2) · √n · (n / (2e))^(n/2).

Equality holds at `n = 1`.  (Stirling's formula gives the ratio of the two
sides the limit `√π / √(π e / 2) = √(2/e)` as `n → ∞`.)

The proof is an induction in steps of two.  With `G x = √(2x) (x/e)^x` the
claim is `Γ(x + 1) ≤ C · G x` at `x = n/2`; since `Γ(x + 2) = (x + 1) Γ(x + 1)`
it is enough that `(x + 1) G x ≤ G (x + 1)`, which is the inequality
`1 ≤ (x + 1/2) · log (1 + 1/x)`, the first term of the series
`log (1 + 1/x) = 2 Σ_k (2k+1)⁻¹ (2x+1)^(-(2k+1))`.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

open Real

namespace SpectorStockdale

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

/-- `1 ≤ (x + 1/2) (log (x + 1) - log x)` for `x > 0`; equivalently
`e ≤ (1 + 1/x)^(x + 1/2)`. -/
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

/-- The constant `√(π e / 2) ≈ 2.0664`. -/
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

/-- **The Gamma bound.**  For every integer `n ≥ 1`,
`Γ(n/2 + 1) ≤ √(π e / 2) · √n · (n / (2e))^(n/2)`. -/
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

end SpectorStockdale
