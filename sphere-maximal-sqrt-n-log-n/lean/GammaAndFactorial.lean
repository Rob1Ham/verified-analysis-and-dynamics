/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Elementary Gamma and Factorial Bounds (`Lemma 2.0(a), (b), (c)`)

Formalizes Lemma 2.0:
* `(a)` `gamma_half_upper`: `Γ(m/2 + 1) ≤ √(π e / 2) √m (m / (2e))^{m/2}` for `m ≥ 1`,
  together with the exact spherical cap-to-heat constant
  `capHeatConstant d = 2 √2 Γ(d/2 + 1) / (d / (2e))^{d/2}`, proving both
  `capHeatConstant d ≤ 2 √(π e) √d` and `2 ≤ capHeatConstant d` for all `d ≥ 1`.
* `(b)` `gamma_lower_elementary`: `Γ(y) ≥ e⁻¹ ((y - 1) / e)^{y - 1}` for all `y ≥ 2`,
  proved by bounding Euler's Gamma integral from below on the unit interval `[y - 1, y]`.
* `(c)` `poisson_weight_le_inv_sqrt`: for `p_j(r) = e^{-r} r^j / j!`,
  `sup_{r ≥ 0} p_j(r) = p_j(j) ≤ 1 / √(2 π j)` (`j ≥ 1`) and `p_j(r) ≤ 1 / √(j + 1)` (`j ≥ 0`).
-/
import GammaBound
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Real Set MeasureTheory Filter
open scoped Nat

namespace SphericalMaximal

/-! ## Lemma 2.0(a): Half-integer Gamma upper bound and `C₁(d)` bounds -/

/-- **Lemma 2.0(a):** For every integer `m ≥ 1`,
`Γ(m/2 + 1) ≤ √(π e / 2) · √m · (m / (2e))^(m/2)`. -/
theorem gamma_half_upper (m : ℕ) (hm : 0 < m) :
    Real.Gamma ((m : ℝ) / 2 + 1)
      ≤ √(π * rexp 1 / 2) * (√(m : ℝ) * ((m : ℝ) / (2 * rexp 1)) ^ ((m : ℝ) / 2)) :=
  SpectorStockdale.Gamma_half_add_one_le m hm

/-- The exact dimension-dependent constant `C₁(d) = 2 √2 Γ(d/2 + 1) / (d / (2e))^(d/2)`
in Theorem 2. -/
noncomputable def capHeatConstant (d : ℕ) : ℝ :=
  2 * √2 * Real.Gamma ((d : ℝ) / 2 + 1) / ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2)

theorem capHeatConstant_pos {d : ℕ} (hd : 0 < d) : 0 < capHeatConstant d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold capHeatConstant
  positivity

/-- Upper bound `C₁(d) ≤ 2 √(π e) √d` for all `d ≥ 1` (from Lemma 2.0(a)). -/
theorem capHeatConstant_le (d : ℕ) (hd : 0 < d) :
    capHeatConstant d ≤ 2 * √(π * rexp 1) * √(d : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : 0 < ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) := by positivity
  unfold capHeatConstant
  rw [div_le_iff₀ hpow]
  have hG := gamma_half_upper d hd
  have hmul := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 2 * √2)
  have hconst : 2 * √2 * √(π * rexp 1 / 2) = 2 * √(π * rexp 1) := by
    have h2 : √2 * √(π * rexp 1 / 2) = √(2 * (π * rexp 1 / 2)) :=
      (Real.sqrt_mul (by norm_num) _).symm
    rw [mul_assoc, h2]
    congr 2
    ring
  calc 2 * √2 * Real.Gamma ((d : ℝ) / 2 + 1)
      ≤ 2 * √2 * (√(π * rexp 1 / 2) * (√(d : ℝ) * ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2))) := hmul
    _ = (2 * √2 * √(π * rexp 1 / 2)) * √(d : ℝ) * ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) := by
        ring
    _ = 2 * √(π * rexp 1) * √(d : ℝ) * ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) := by
        rw [hconst]

/-- Two-step monotonicity `C₁(d) ≤ C₁(d + 2)` for `d ≥ 1`, using `(1 + 2/d)^(d/2) ≤ e`. -/
theorem capHeatConstant_step {d : ℕ} (hd : 0 < d) :
    capHeatConstant d ≤ capHeatConstant (d + 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold capHeatConstant
  have hGrec : Real.Gamma (((d + 2 : ℕ) : ℝ) / 2 + 1) =
      ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [show (((d + 2 : ℕ) : ℝ) / 2 + 1) = ((d : ℝ) / 2 + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  rw [hGrec]
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hp1 : 0 < ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) := by positivity
  have hp2 : 0 < (((d + 2 : ℕ) : ℝ) / (2 * rexp 1)) ^ (((d + 2 : ℕ) : ℝ) / 2) := by positivity
  rw [div_le_div_iff₀ hp1 hp2]
  suffices hpow_le : (((d + 2 : ℕ) : ℝ) / (2 * rexp 1)) ^ (((d + 2 : ℕ) : ℝ) / 2)
      ≤ ((d : ℝ) / 2 + 1) * ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) by
    have hmul := mul_le_mul_of_nonneg_left hpow_le
      (by positivity : 0 ≤ 2 * √2 * Real.Gamma ((d : ℝ) / 2 + 1))
    linarith
  have hexp_split : (((d + 2 : ℕ) : ℝ) / 2) = (d : ℝ) / 2 + 1 := by push_cast; ring
  rw [hexp_split, Real.rpow_add_one (by positivity)]
  have hratio : (((d + 2 : ℕ) : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2)
      = ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) * (1 + 2 / (d : ℝ)) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp [hd'.ne']
  rw [hratio]
  have h1_exp : (1 + 2 / (d : ℝ)) ^ ((d : ℝ) / 2) ≤ rexp 1 := by
    have hbase : 1 + 2 / (d : ℝ) ≤ rexp (2 / (d : ℝ)) := by
      linarith [Real.add_one_le_exp (2 / (d : ℝ))]
    calc (1 + 2 / (d : ℝ)) ^ ((d : ℝ) / 2)
        ≤ (rexp (2 / (d : ℝ))) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = rexp ((2 / (d : ℝ)) * ((d : ℝ) / 2)) := (Real.exp_mul _ _).symm
      _ = rexp 1 := by congr 1; field_simp [hd'.ne']
  calc ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) * (1 + 2 / (d : ℝ)) ^ ((d : ℝ) / 2) *
        (((d + 2 : ℕ) : ℝ) / (2 * rexp 1))
      ≤ ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) * rexp 1 *
        (((d + 2 : ℕ) : ℝ) / (2 * rexp 1)) := by gcongr
    _ = ((d : ℝ) / 2 + 1) * ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) := by
        push_cast
        have he : rexp 1 ≠ 0 := (Real.exp_pos 1).ne'
        field_simp [he]

/-- For every `d ≥ 1`, `2 ≤ capHeatConstant d` (used for obtuse/hemispherical caps in Theorem 2). -/
theorem two_le_capHeatConstant (d : ℕ) (hd : 0 < d) : 2 ≤ capHeatConstant d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction m using Nat.twoStepInduction with
  | zero =>
    unfold capHeatConstant
    have hG : Real.Gamma (((0 + 1 : ℕ) : ℝ) / 2 + 1) = √π / 2 := by
      rw [show (((0 + 1 : ℕ) : ℝ) / 2 + 1) = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    rw [hG, show (((0 + 1 : ℕ) : ℝ) / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hpos : 0 < √(((0 + 1 : ℕ) : ℝ) / (2 * rexp 1)) := by positivity
    rw [le_div_iff₀ hpos]
    have hle : ((0 + 1 : ℕ) : ℝ) / (2 * rexp 1) ≤ 2 * (π / 4) := by
      have := Real.pi_gt_three
      have : (1 : ℝ) ≤ rexp 1 := Real.one_le_exp zero_le_one
      have he : 0 < rexp 1 := Real.exp_pos 1
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    have hsq4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 2 * √(((0 + 1 : ℕ) : ℝ) / (2 * rexp 1))
        ≤ 2 * √(2 * (π / 4)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)
      _ = 2 * (√2 * (√π / 2)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_div pi_pos.le, hsq4]
      _ = 2 * √2 * (√π / 2) := by ring
  | one =>
    unfold capHeatConstant
    rw [show (((1 + 1 : ℕ) : ℝ) / 2 + 1) = 2 by norm_num, Real.Gamma_two,
      show (((1 + 1 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    have hpos : 0 < ((1 + 1 : ℕ) : ℝ) / (2 * rexp 1) := by positivity
    rw [le_div_iff₀ hpos]
    have hsimp : ((1 + 1 : ℕ) : ℝ) / (2 * rexp 1) = (rexp 1)⁻¹ := by
      push_cast; field_simp
    rw [hsimp]
    have h1 : (rexp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
    have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
    nlinarith
  | more m ih _ =>
    exact ih.trans (capHeatConstant_step (by omega))

/-! ## Lemma 2.0(b): Elementary Gamma lower bound on `[y - 1, y]` -/

/-- **Lemma 2.0(b):** For every real `y ≥ 2`,
`e⁻¹ · ((y - 1) / e)^(y - 1) ≤ Γ(y)`. -/
theorem gamma_lower_elementary {y : ℝ} (hy : 2 ≤ y) :
    (rexp 1)⁻¹ * ((y - 1) / rexp 1) ^ (y - 1) ≤ Real.Gamma y := by
  have hy_pos : 0 < y := by linarith
  have hy1_pos : 0 < y - 1 := by linarith
  rw [Real.Gamma_eq_integral hy_pos]
  have hsub : Icc (y - 1) y ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hy1_pos ht.1
  have hconv : IntegrableOn (fun t : ℝ => rexp (-t) * t ^ (y - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hy_pos
  have hset_le : ∫ t in Icc (y - 1) y, rexp (-t) * t ^ (y - 1)
      ≤ ∫ t in Ioi 0, rexp (-t) * t ^ (y - 1) := by
    refine setIntegral_mono_set hconv ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
  have hconst_le : ∫ _ in Icc (y - 1) y, (rexp (-y) * (y - 1) ^ (y - 1))
      ≤ ∫ t in Icc (y - 1) y, rexp (-t) * t ^ (y - 1) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hconv.mono_set hsub)
      measurableSet_Icc fun t ht => ?_
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2]))
      (Real.rpow_le_rpow hy1_pos.le ht.1 (by linarith))
      (Real.rpow_nonneg hy1_pos.le _) (Real.exp_pos _).le
  have hconst_eval : ∫ _ in Icc (y - 1) y, (rexp (-y) * (y - 1) ^ (y - 1))
      = rexp (-y) * (y - 1) ^ (y - 1) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have halg : (rexp 1)⁻¹ * ((y - 1) / rexp 1) ^ (y - 1) = rexp (-y) * (y - 1) ^ (y - 1) := by
    rw [Real.div_rpow hy1_pos.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
      div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_neg]
    calc rexp (-1) * ((y - 1) ^ (y - 1) * rexp (-(y - 1)))
        = (rexp (-1) * rexp (-(y - 1))) * (y - 1) ^ (y - 1) := by ring
      _ = rexp (-y) * (y - 1) ^ (y - 1) := by
          rw [← Real.exp_add]
          congr 2
          ring
  linarith

/-- Specialization of Lemma 2.0(b) to `y = (d + 1) / 2` for every integer `d ≥ 3`. -/
theorem gamma_half_add_half_lower (d : ℕ) (hd : 3 ≤ d) :
    (rexp 1)⁻¹ * (((d : ℝ) - 1) / (2 * rexp 1)) ^ (((d : ℝ) - 1) / 2)
      ≤ Real.Gamma (((d : ℝ) + 1) / 2) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h := gamma_lower_elementary (y := ((d : ℝ) + 1) / 2) (by linarith)
  have e1 : ((d : ℝ) + 1) / 2 - 1 = ((d : ℝ) - 1) / 2 := by ring
  have e2 : ((d : ℝ) - 1) / 2 / rexp 1 = ((d : ℝ) - 1) / (2 * rexp 1) := by
    field_simp
  rwa [e1, e2] at h

/-! ## Lemma 2.0(c): Poisson-weight inequalities -/

/-- The Poisson weight `p_j(r) = e^{-r} r^j / j!`. -/
noncomputable def poissonWeight (j : ℕ) (r : ℝ) : ℝ :=
  rexp (-r) * r ^ j / (j ! : ℝ)

theorem poissonWeight_nonneg (j : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ poissonWeight j r := by
  unfold poissonWeight
  positivity

/-- For all `j : ℕ` and `r ≥ 0`, `p_j(r) ≤ p_j(j)`. -/
theorem poissonWeight_le_mode (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    poissonWeight j r ≤ poissonWeight j j := by
  unfold poissonWeight
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, mul_one, div_one,
      neg_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hfac : (0 : ℝ) < (j ! : ℝ) := by positivity
    apply div_le_div_of_nonneg_right _ hfac.le
    have h1 : r / (j : ℝ) ≤ rexp (r / (j : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (r / (j : ℝ) - 1)]
    have h2 : (r / (j : ℝ)) ^ j ≤ (rexp (r / (j : ℝ) - 1)) ^ j :=
      pow_le_pow_left₀ (by positivity) h1 j
    rw [div_pow, ← Real.exp_nat_mul] at h2
    have hexp_eq : (j : ℝ) * (r / (j : ℝ) - 1) = r - (j : ℝ) := by
      field_simp [hj'.ne']
    rw [hexp_eq, div_le_iff₀ (pow_pos hj' j)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-r)).le
    calc rexp (-r) * r ^ j
        ≤ rexp (-r) * (rexp (r - (j : ℝ)) * (j : ℝ) ^ j) := h3
      _ = (rexp (-r) * rexp (r - (j : ℝ))) * (j : ℝ) ^ j := by ring
      _ = rexp (-(j : ℝ)) * (j : ℝ) ^ j := by
          rw [← Real.exp_add]
          congr 2
          ring

/-- **Lemma 2.0(c) (sharp Stirling form):** For `j ≥ 1`,
`e^{-j} j^j / j! ≤ 1 / √(2 π j)`. -/
theorem poissonWeight_mode_le_inv_sqrt_two_pi {j : ℕ} (hj : 0 < j) :
    poissonWeight j j ≤ 1 / √(2 * π * (j : ℝ)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hst := Stirling.le_factorial_stirling j
  have hfac : (0 : ℝ) < (j ! : ℝ) := by positivity
  have hsq : 0 < √(2 * π * (j : ℝ)) := by positivity
  unfold poissonWeight
  rw [div_le_div_iff₀ hfac hsq, one_mul]
  calc rexp (-(j : ℝ)) * (j : ℝ) ^ j * √(2 * π * (j : ℝ))
      = √(2 * π * (j : ℝ)) * ((j : ℝ) / rexp 1) ^ j := by
        rw [div_pow, ← Real.exp_nat_mul, Real.exp_neg]
        have he : rexp (j : ℝ) ≠ 0 := (Real.exp_pos (j : ℝ)).ne'
        field_simp [he]
    _ ≤ (j ! : ℝ) := hst

/-- **Lemma 2.0(c) (uniform `(j + 1)^{-1/2}` form):** For every `j : ℕ` and every `r ≥ 0`,
`p_j(r) ≤ 1 / √(j + 1)`. -/
theorem poisson_weight_le_inv_sqrt (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    poissonWeight j r ≤ 1 / √((j : ℝ) + 1) := by
  refine (poissonWeight_le_mode j hr).trans ?_
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp [poissonWeight]
  · refine (poissonWeight_mode_le_inv_sqrt_two_pi hj).trans ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hpi : 3 < π := Real.pi_gt_three
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    nlinarith

end SphericalMaximal
