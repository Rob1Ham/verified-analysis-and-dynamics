/-
Shared unit-circle quadratic spectrum `3 z² - 4 z + 3 = 0` (`λ, λ̄ = (2 ± i√5)/3`)
governing both Case #94 at `(β, C) = (5, 1/2)` and Case #176 at `(α, β, C) = (4/3, 11/3, 1/4)`.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Niven

namespace NonconvergentOrbits.Case94

/-- `s = i√5`. -/
noncomputable def s : ℂ := Complex.I * ((Real.sqrt 5 : ℝ) : ℂ)

theorem s_sq : s ^ 2 = -5 := by
  unfold s
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem s_re : s.re = 0 := by simp [s]

theorem s_im : s.im = Real.sqrt 5 := by simp [s]

theorem conj_s : (starRingEnd ℂ) s = -s := by simp [s]

/-- The critical multiplier `λ = (2 + i√5)/3`. -/
noncomputable def lam : ℂ := (2 + s) / 3

/-- Its complex conjugate `(2 - i√5)/3`. -/
noncomputable def lamb : ℂ := (2 - s) / 3

theorem conj_lam : (starRingEnd ℂ) lam = lamb := by
  unfold lam lamb
  rw [map_div₀, map_add, conj_s, Complex.conj_ofNat, Complex.conj_ofNat]
  ring

theorem lam_re : lam.re = 2 / 3 := by simp [lam, s]

theorem lam_im : lam.im = Real.sqrt 5 / 3 := by simp [lam, s]

/-! ### Factorization and roots -/

theorem factorization (z : ℂ) :
    6 * z ^ 3 - 5 * z ^ 2 + 2 * z + 3 = (2 * z + 1) * (3 * z ^ 2 - 4 * z + 3) := by
  ring

theorem quadratic_factor (z : ℂ) : 3 * z ^ 2 - 4 * z + 3 = 3 * (z - lam) * (z - lamb) := by
  unfold lam lamb
  linear_combination (1 / 3 : ℂ) * s_sq

theorem roots_iff (z : ℂ) :
    6 * z ^ 3 - 5 * z ^ 2 + 2 * z + 3 = 0 ↔ z = -1 / 2 ∨ z = lam ∨ z = lamb := by
  rw [factorization, quadratic_factor]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · left
      linear_combination (1 / 2 : ℂ) * h1
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · rcases mul_eq_zero.mp h3 with h5 | h6
        · norm_num at h5
        · right; left; exact sub_eq_zero.mp h6
      · right; right; exact sub_eq_zero.mp h4
  · rintro (h | h | h)
    · rw [h]; norm_num
    · rw [h]; simp
    · rw [h]; simp

/-! ### The pair lies on the unit circle; the real root lies inside -/

theorem lam_mul_lamb : lam * lamb = 1 := by
  unfold lam lamb
  linear_combination (-(1 / 9) : ℂ) * s_sq

theorem normSq_lam : Complex.normSq lam = 1 := by
  rw [Complex.normSq_apply, lam_re, lam_im]
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith

theorem norm_lam : ‖lam‖ = 1 := by
  rw [Complex.norm_def, normSq_lam, Real.sqrt_one]

theorem norm_lamb : ‖lamb‖ = 1 := by
  rw [← conj_lam, Complex.norm_conj, norm_lam]

theorem norm_real_root : ‖(-1 / 2 : ℂ)‖ < 1 := by
  rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_lt]
  constructor <;> norm_num

/-! ### Powers of `λ`: no strong resonance -/

theorem lam_pow_two : lam ^ 2 = (-1 + 4 * s) / 9 := by
  unfold lam
  linear_combination (1 / 9 : ℂ) * s_sq

theorem lam_pow_three : lam ^ 3 = (-22 + 7 * s) / 27 := by
  unfold lam
  linear_combination ((s + 6) / 27 : ℂ) * s_sq

theorem lam_pow_four : lam ^ 4 = (-79 - 8 * s) / 81 := by
  unfold lam
  linear_combination ((s ^ 2 + 8 * s + 19) / 81 : ℂ) * s_sq

theorem lam_pow_one_ne : lam ^ 1 ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [pow_one, lam_re] at this
  norm_num at this

theorem lam_pow_two_ne : lam ^ 2 ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [lam_pow_two] at this
  simp [s] at this
  norm_num at this

theorem lam_pow_three_ne : lam ^ 3 ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [lam_pow_three] at this
  simp [s] at this
  norm_num at this

theorem lam_pow_four_ne : lam ^ 4 ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [lam_pow_four] at this
  simp [s] at this
  norm_num at this

/-- (C.2) of Kuznetsov's Theorem 4.5: `λ^k ≠ 1` for `k = 1, 2, 3, 4`. -/
theorem no_strong_resonance : lam ^ 1 ≠ 1 ∧ lam ^ 2 ≠ 1 ∧ lam ^ 3 ≠ 1 ∧ lam ^ 4 ≠ 1 :=
  ⟨lam_pow_one_ne, lam_pow_two_ne, lam_pow_three_ne, lam_pow_four_ne⟩

/-! ### `λ` is not a root of unity -/

/-- `(3λ)^(n+1) = a + b·i√5` with integers `a ≡ 2`, `b ≡ 1 (mod 3)`. -/
theorem three_lam_pow (n : ℕ) :
    ∃ a b : ℤ, (3 * lam) ^ (n + 1) = (a : ℂ) + (b : ℂ) * s ∧ a % 3 = 2 ∧ b % 3 = 1 := by
  have h3 : 3 * lam = 2 + s := by unfold lam; ring
  induction n with
  | zero => exact ⟨2, 1, by rw [h3]; push_cast; ring, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨a, b, hab, ha, hb⟩ := ih
    refine ⟨2 * a - 5 * b, a + 2 * b, ?_, by omega, by omega⟩
    rw [pow_succ, hab, h3]
    push_cast
    linear_combination (b : ℂ) * s_sq

/-- `λ^n ≠ 1` for every `n ≥ 1`. -/
theorem lam_pow_ne_one (n : ℕ) (hn : 1 ≤ n) : lam ^ n ≠ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  obtain ⟨a, b, hab, ha, _⟩ := three_lam_pow m
  rw [mul_pow, h, mul_one] at hab
  have hre := congrArg Complex.re hab
  simp [s] at hre
  have ha' : a = 3 ^ (m + 1) := by exact_mod_cast hre.symm
  have hdvd : (3 : ℤ) ∣ a := by
    rw [ha']
    exact dvd_pow_self 3 (Nat.succ_ne_zero m)
  omega

/-! ### The angle `θ₀ = arccos(2/3)` -/

theorem lam_eq_exp : lam = Complex.exp ((Real.arccos (2 / 3) : ℝ) * Complex.I) := by
  have hsin : Real.sin (Real.arccos (2 / 3)) = Real.sqrt 5 / 3 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (2 / 3) ^ 2 = 5 / 3 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hcos : Real.cos (Real.arccos (2 / 3)) = 2 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin, hcos]
  apply Complex.ext
  · rw [lam_re]; simp
  · rw [lam_im]; simp

/-- `arccos(2/3)/(2π)` is irrational, by Mathlib's `niven` applied to `2/3 ∉ {-1, -1/2, 0, 1/2, 1}`. -/
theorem irrational_angle : Irrational (Real.arccos (2 / 3) / (2 * Real.pi)) := by
  rintro ⟨r, hr⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hθ : Real.arccos (2 / 3) = ((2 * r : ℚ) : ℝ) * Real.pi := by
    push_cast
    field_simp at hr
    linarith
  have hcos : Real.cos (Real.arccos (2 / 3)) = 2 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hn := niven (θ := Real.arccos (2 / 3)) ⟨2 * r, hθ⟩ ⟨2 / 3, by rw [hcos]; norm_num⟩
  rw [hcos] at hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  norm_num at hn

end NonconvergentOrbits.Case94
