/-
# Exact Complex-Root Jury Stability Domain & Refutation of Jin–Li–Sun (2025) Theorem 6

This module proves the exact linearized stability domain of Equation #67
(`x_{n+3} = (p + x_{n+2}) / (A + x_n)`, `p > 0`, `A > 0`), whose linearized characteristic
polynomial at `x̄ = (1 - A + √((1 - A)² + 4 p)) / 2` is
`P(λ) = λ³ - (1 / (A + x̄)) λ² + x̄ / (A + x̄)`.
-/
import Case67GlobalStability.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

namespace Case67GlobalStability

open Set
open scoped Topology

/-! ## 1. Characteristic Polynomial & Neimark–Sacker Curve -/

/-- Characteristic polynomial `P(z) = z³ - (1 / (A + x̄)) z² + x̄ / (A + x̄)` over `ℂ`. -/
def case67CharPoly (p A : ℝ) (z : ℂ) : ℂ :=
  z ^ 3 - ((1 / (A + case67Eq p A) : ℝ) : ℂ) * z ^ 2 +
    ((case67Eq p A / (A + case67Eq p A) : ℝ) : ℂ)

/-- Neimark–Sacker threshold `p_NS(A) = A² (-A² + 3 A - 1) / (1 - 2 A)²`. -/
def case67PNS (A : ℝ) : ℝ :=
  A ^ 2 * (-A ^ 2 + 3 * A - 1) / (1 - 2 * A) ^ 2

/-! ## 2. Real-Root Extraction & Quadratic Quotient Factorization of `z³ - a z² + b` -/

section CubicJuryCore

private def realCubic (a b t : ℝ) : ℝ := t ^ 3 - a * t ^ 2 + b

private theorem realCubic_strictMono_nonpos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    StrictMonoOn (realCubic a b) (Iic 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  unfold realCubic
  have ht₁0 : t₁ ≤ 0 := ht₁
  have ht₂0 : t₂ ≤ 0 := ht₂
  have hsq : t₂ ^ 2 < t₁ ^ 2 := by nlinarith
  have hcb : t₁ ^ 3 < t₂ ^ 3 := by
    have : t₁ ^ 3 - t₂ ^ 3 = (t₁ - t₂) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) := by ring
    have hpos : 0 < t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 := by nlinarith
    nlinarith
  nlinarith

private theorem exists_neg_root_and_factor {a b : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (_hb1 : b < 1)
    (_h_neg1 : 0 < 1 + a - b) (h_pos1 : 0 < 1 - a + b) :
    ∃ r : ℝ, -1 < r ∧ r < 0 ∧ realCubic a b r = 0 ∧
      let s := r - a
      let q := r * (r - a)
      s < 0 ∧ 0 < q ∧ q = -b / r ∧
      0 < 1 + s + q ∧ 0 < 1 - s + q ∧
      (∀ z : ℂ,
        z ^ 3 - (a : ℂ) * z ^ 2 + (b : ℂ) =
          (z - (r : ℂ)) * (z ^ 2 + (s : ℂ) * z + (q : ℂ))) := by
  have hcont : ContinuousOn (realCubic a b) (Icc (-1) 0) := by
    unfold realCubic; fun_prop
  have hv_lo : realCubic a b (-1) < 0 := by unfold realCubic; linarith
  have hv_hi : 0 < realCubic a b 0 := by unfold realCubic; linarith
  have h0_mem : (0 : ℝ) ∈ Icc (realCubic a b (-1)) (realCubic a b 0) := ⟨hv_lo.le, hv_hi.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont h0_mem
  have hr_gt : -1 < r := lt_of_le_of_ne hr_mem.1 fun h => by rw [← h] at hr_eq; linarith
  have hr_lt : r < 0 := lt_of_le_of_ne hr_mem.2 fun h => by rw [h] at hr_eq; linarith
  refine ⟨r, hr_gt, hr_lt, hr_eq, ?_⟩
  dsimp only
  have hr_ne : r ≠ 0 := hr_lt.ne
  have hcub : r ^ 3 - a * r ^ 2 + b = 0 := hr_eq
  have hs_neg : r - a < 0 := by linarith
  have hq_pos : 0 < r * (r - a) := mul_pos_of_neg_of_neg hr_lt hs_neg
  have hq_eq : r * (r - a) = -b / r := by
    rw [eq_div_iff hr_ne]
    linear_combination hcub
  have hfac1 : (1 - r) * (1 + (r - a) + r * (r - a)) = 1 - a + b := by
    linear_combination -hcub
  have hfac_neg1 : (-1 - r) * (1 - (r - a) + r * (r - a)) = -(1 + a - b) := by
    linear_combination -hcub
  have hQ1 : 0 < 1 + (r - a) + r * (r - a) := by
    have : 0 < 1 - r := by linarith
    nlinarith
  have hQneg1 : 0 < 1 - (r - a) + r * (r - a) := by
    have : -1 - r < 0 := by linarith
    nlinarith
  refine ⟨hs_neg, hq_pos, hq_eq, hQ1, hQneg1, fun z => ?_⟩
  have hcubC : (r : ℂ) ^ 3 - (a : ℂ) * (r : ℂ) ^ 2 + (b : ℂ) = 0 := by exact_mod_cast hcub
  push_cast
  linear_combination hcubC

private theorem norm_sq_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  ring

private theorem quad_factor_roots {s q : ℝ}
    (hs : s < 0) (hq : 0 < q) (hQ1 : 0 < 1 + s + q) (hQneg1 : 0 < 1 - s + q) :
    (q < 1 → ∀ z : ℂ, z ^ 2 + (s : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < 1) ∧
    (q = 1 →
      (∃ z : ℂ, z ^ 2 + (s : ℂ) * z + (q : ℂ) = 0 ∧ z.im ≠ 0 ∧ ‖z‖ = 1) ∧
      (∀ z : ℂ, z ^ 2 + (s : ℂ) * z + (q : ℂ) = 0 → ‖z‖ ≤ 1)) ∧
    (1 < q → ∃ z : ℂ, z ^ 2 + (s : ℂ) * z + (q : ℂ) = 0 ∧ 1 < ‖z‖ ∧
      (s ^ 2 < 4 * q → z.im ≠ 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Case `q < 1`
    intro hq1 z hz
    rcases lt_or_ge (s ^ 2) (4 * q) with hdisc | hdisc
    · set d := Real.sqrt (4 * q - s ^ 2)
      have hd2 : d ^ 2 = 4 * q - s ^ 2 := Real.sq_sqrt (by linarith)
      have hdC : (d : ℂ) ^ 2 = 4 * (q : ℂ) - (s : ℂ) ^ 2 := by exact_mod_cast hd2
      let z₁ : ℂ := ((-s / 2 : ℝ) : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I
      let z₂ : ℂ := ((-s / 2 : ℝ) : ℂ) + ((-d / 2 : ℝ) : ℂ) * Complex.I
      have hfac : z ^ 2 + (s : ℂ) * z + (q : ℂ) = (z - z₁) * (z - z₂) := by
        dsimp [z₁, z₂]; push_cast
        linear_combination -(1 / 4 : ℂ) * hdC + ((d : ℂ) ^ 2 / 4) * Complex.I_sq
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
      rcases hz with rfl | rfl
      · have hn := norm_sq_add_mul_I (-s / 2) (d / 2)
        have hval : (-s / 2) ^ 2 + (d / 2) ^ 2 = q := by linear_combination (1 / 4 : ℝ) * hd2
        rw [hval] at hn
        nlinarith [norm_nonneg z₁]
      · have hn := norm_sq_add_mul_I (-s / 2) (-d / 2)
        have hval : (-s / 2) ^ 2 + (-d / 2) ^ 2 = q := by linear_combination (1 / 4 : ℝ) * hd2
        rw [hval] at hn
        nlinarith [norm_nonneg z₂]
    · set d := Real.sqrt (s ^ 2 - 4 * q)
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd2 : d ^ 2 = s ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
      let r₁ : ℝ := (-s - d) / 2
      let r₂ : ℝ := (-s + d) / 2
      have hprod : r₁ * r₂ = q := by dsimp [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hd2
      have hsum1 : (1 - r₁) * (1 - r₂) = 1 + s + q := by
        dsimp [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hd2
      have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
      have hr₁_pos : 0 < r₁ := by nlinarith
      have hr₁_le_r₂ : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith
      have hr₁_lt1 : r₁ < 1 := by nlinarith
      have hr₂_lt1 : r₂ < 1 := by nlinarith
      have hdC : (d : ℂ) ^ 2 = (s : ℂ) ^ 2 - 4 * (q : ℂ) := by exact_mod_cast hd2
      have hfac : z ^ 2 + (s : ℂ) * z + (q : ℂ) = (z - (r₁ : ℂ)) * (z - (r₂ : ℂ)) := by
        dsimp [r₁, r₂]; push_cast; linear_combination (1 / 4 : ℂ) * hdC
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
      rcases hz with rfl | rfl
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁_pos]; exact hr₁_lt1
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂_pos]; exact hr₂_lt1
  · -- Case `q = 1`
    rintro rfl
    have hs_gt : -2 < s := by linarith
    have hs_sq : s ^ 2 < 4 := by nlinarith
    set d := Real.sqrt (4 - s ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have hd2 : d ^ 2 = 4 - s ^ 2 := Real.sq_sqrt (by linarith)
    have hdC : (d : ℂ) ^ 2 = 4 - (s : ℂ) ^ 2 := by exact_mod_cast hd2
    let z₁ : ℂ := ((-s / 2 : ℝ) : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I
    let z₂ : ℂ := ((-s / 2 : ℝ) : ℂ) + ((-d / 2 : ℝ) : ℂ) * Complex.I
    have hfac : ∀ z : ℂ, z ^ 2 + (s : ℂ) * z + ((1 : ℝ) : ℂ) = (z - z₁) * (z - z₂) := fun z => by
      dsimp [z₁, z₂]; push_cast
      linear_combination -(1 / 4 : ℂ) * hdC + ((d : ℂ) ^ 2 / 4) * Complex.I_sq
    have hz₁_norm : ‖z₁‖ = 1 := by
      have hn := norm_sq_add_mul_I (-s / 2) (d / 2)
      have hval : (-s / 2) ^ 2 + (d / 2) ^ 2 = 1 := by linear_combination (1 / 4 : ℝ) * hd2
      rw [hval] at hn
      nlinarith [norm_nonneg z₁]
    have hz₂_norm : ‖z₂‖ = 1 := by
      have hn := norm_sq_add_mul_I (-s / 2) (-d / 2)
      have hval : (-s / 2) ^ 2 + (-d / 2) ^ 2 = 1 := by linear_combination (1 / 4 : ℝ) * hd2
      rw [hval] at hn
      nlinarith [norm_nonneg z₂]
    refine ⟨⟨z₁, ?_, ?_, hz₁_norm⟩, fun z hz => ?_⟩
    · rw [hfac z₁, sub_self, zero_mul]
    · have him : z₁.im = d / 2 := by simp [z₁]
      rw [him]; linarith
    · rw [hfac z, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
      rcases hz with rfl | rfl <;> linarith [hz₁_norm, hz₂_norm]
  · -- Case `1 < q`
    intro hq1
    rcases lt_or_ge (s ^ 2) (4 * q) with hdisc | hdisc
    · set d := Real.sqrt (4 * q - s ^ 2)
      have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
      have hd2 : d ^ 2 = 4 * q - s ^ 2 := Real.sq_sqrt (by linarith)
      have hdC : (d : ℂ) ^ 2 = 4 * (q : ℂ) - (s : ℂ) ^ 2 := by exact_mod_cast hd2
      let z₁ : ℂ := ((-s / 2 : ℝ) : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I
      refine ⟨z₁, ?_, ?_, fun _ => ?_⟩
      · dsimp [z₁]; push_cast
        linear_combination -(1 / 4 : ℂ) * hdC + ((d : ℂ) ^ 2 / 4) * Complex.I_sq
      · have hn := norm_sq_add_mul_I (-s / 2) (d / 2)
        have hval : (-s / 2) ^ 2 + (d / 2) ^ 2 = q := by linear_combination (1 / 4 : ℝ) * hd2
        rw [hval] at hn
        nlinarith [norm_nonneg z₁]
      · have him : z₁.im = d / 2 := by simp [z₁]
        rw [him]; linarith
    · set d := Real.sqrt (s ^ 2 - 4 * q)
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd2 : d ^ 2 = s ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
      let r₁ : ℝ := (-s - d) / 2
      let r₂ : ℝ := (-s + d) / 2
      have hprod : r₁ * r₂ = q := by dsimp [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hd2
      have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
      have hr₁_le_r₂ : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith
      have hr₂_gt1 : 1 < r₂ := by nlinarith
      have hdC : (d : ℂ) ^ 2 = (s : ℂ) ^ 2 - 4 * (q : ℂ) := by exact_mod_cast hd2
      refine ⟨(r₂ : ℂ), ?_, ?_, fun hlt => absurd hlt (not_lt.mpr hdisc)⟩
      · have hfac : (r₂ : ℂ) ^ 2 + (s : ℂ) * (r₂ : ℂ) + (q : ℂ) =
            ((r₂ : ℂ) - (r₁ : ℂ)) * ((r₂ : ℂ) - (r₂ : ℂ)) := by
          dsimp [r₁, r₂]; push_cast; linear_combination (1 / 4 : ℂ) * hdC
        rw [hfac, sub_self, mul_zero]
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂_pos]; exact hr₂_gt1

end CubicJuryCore

/-! ## 3. Exact Jury Stability Domain & Parameter Characterization for Equation #67 -/

theorem case67_charPoly_trichotomy {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    let xbar := case67Eq p A
    ((∀ z : ℂ, case67CharPoly p A z = 0 → ‖z‖ < 1) ↔ (1 - 2 * A) * xbar < A ^ 2) ∧
    ((∃ z : ℂ, case67CharPoly p A z = 0 ∧ 1 < ‖z‖) ↔ A ^ 2 < (1 - 2 * A) * xbar) ∧
    (A ^ 2 = (1 - 2 * A) * xbar →
      (∃ z : ℂ, case67CharPoly p A z = 0 ∧ z.im ≠ 0 ∧ ‖z‖ = 1) ∧
      (∀ z : ℂ, case67CharPoly p A z = 0 → ‖z‖ ≤ 1)) := by
  intro xbar
  have hx : 0 < xbar := case67Eq_pos hp A
  have hx_sub : 1 - A < xbar := (case67Eq_gt_sub hp A).1
  have hden : 0 < A + xbar := by linarith
  set a := 1 / (A + xbar)
  set b := xbar / (A + xbar)
  have ha : 0 < a := div_pos zero_lt_one hden
  have hb0 : 0 < b := div_pos hx hden
  have hb1 : b < 1 := (div_lt_one hden).mpr (by linarith)
  have h_neg1 : 0 < 1 + a - b := by
    have : 1 + a - b = (A + 1) / (A + xbar) := by
      dsimp [a, b]; field_simp [hden.ne']; ring
    rw [this]; positivity
  have h_pos1 : 0 < 1 - a + b := by
    have : 1 - a + b = (2 * xbar - (1 - A)) / (A + xbar) := by
      dsimp [a, b]; field_simp [hden.ne']; ring
    rw [this]; exact div_pos (by linarith) hden
  obtain ⟨r, hr_gt, hr_lt, hr_eq, hs_neg, hq_pos, hq_eq, hQ1, hQneg1, hfac⟩ :=
    exists_neg_root_and_factor ha hb0 hb1 h_neg1 h_pos1
  set s := r - a
  set q := r * (r - a)
  have hquad := quad_factor_roots hs_neg hq_pos hQ1 hQneg1
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr_lt]; linarith
  have hPb : realCubic a b (-b) = xbar * (A ^ 2 - (1 - 2 * A) * xbar) / (A + xbar) ^ 3 := by
    unfold realCubic
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hmono := realCubic_strictMono_nonpos ha b
  have hq_rew : -b / r = b / (-r) := by ring
  have hnr_pos : 0 < -r := neg_pos.mpr hr_lt
  have hq_lt1_iff : q < 1 ↔ (1 - 2 * A) * xbar < A ^ 2 := by
    have h1 : q < 1 ↔ r < -b := by
      rw [hq_eq, hq_rew, div_lt_one hnr_pos]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have h2 : r < -b ↔ 0 < realCubic a b (-b) := by
      have hr_le0 : r ∈ Iic (0 : ℝ) := hr_lt.le
      have hnb_le0 : -b ∈ Iic (0 : ℝ) := by change -b ≤ 0; linarith
      rw [← hr_eq]
      exact (hmono.lt_iff_lt hr_le0 hnb_le0).symm
    have h3 : 0 < realCubic a b (-b) ↔ (1 - 2 * A) * xbar < A ^ 2 := by
      rw [hPb, div_pos_iff_of_pos_right (pow_pos hden 3)]
      exact ⟨fun h => by linarith [pos_of_mul_pos_right h hx.le],
             fun h => mul_pos hx (by linarith)⟩
    exact h1.trans (h2.trans h3)
  have hq_gt1_iff : 1 < q ↔ A ^ 2 < (1 - 2 * A) * xbar := by
    have h1 : 1 < q ↔ -b < r := by
      rw [hq_eq, hq_rew, one_lt_div hnr_pos]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have h2 : -b < r ↔ realCubic a b (-b) < 0 := by
      have hr_le0 : r ∈ Iic (0 : ℝ) := hr_lt.le
      have hnb_le0 : -b ∈ Iic (0 : ℝ) := by change -b ≤ 0; linarith
      rw [← hr_eq]
      exact (hmono.lt_iff_lt hnb_le0 hr_le0).symm
    have h3 : realCubic a b (-b) < 0 ↔ A ^ 2 < (1 - 2 * A) * xbar := by
      rw [hPb, div_neg_iff]
      have hd3 : 0 < (A + xbar) ^ 3 := pow_pos hden 3
      constructor
      · rintro (⟨_, hbad⟩ | ⟨hneg, _⟩)
        · linarith
        · have : A ^ 2 - (1 - 2 * A) * xbar < 0 := neg_of_mul_neg_right hneg hx.le
          linarith
      · intro hlt
        exact Or.inr ⟨mul_neg_of_pos_of_neg hx (by linarith), hd3⟩
    exact h1.trans (h2.trans h3)
  have hq_eq1_iff : q = 1 ↔ A ^ 2 = (1 - 2 * A) * xbar := by
    constructor
    · intro hq1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hq_gt1_iff.mpr hlt; linarith
      · have := hq_lt1_iff.mpr hgt; linarith
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hq_lt1_iff.mp hlt; linarith
      · have := hq_gt1_iff.mp hgt; linarith
  have hPolyEq : ∀ z : ℂ, case67CharPoly p A z =
      (z - (r : ℂ)) * (z ^ 2 + (s : ℂ) * z + (q : ℂ)) := fun z => by
    simpa [case67CharPoly, a, b] using hfac z
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hall
      rw [← hq_lt1_iff]
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with hq1 | hqgt
      · obtain ⟨⟨z₀, hz₀, _, hnorm1⟩, _⟩ := hquad.2.1 hq1.symm
        have hp0 : case67CharPoly p A z₀ = 0 := by rw [hPolyEq, hz₀, mul_zero]
        linarith [hall z₀ hp0]
      · obtain ⟨z₀, hz₀, hgt1, _⟩ := hquad.2.2 hqgt
        have hp0 : case67CharPoly p A z₀ = 0 := by rw [hPolyEq, hz₀, mul_zero]
        linarith [hall z₀ hp0]
    · intro hJ z hz
      rw [hPolyEq, mul_eq_zero, sub_eq_zero] at hz
      rcases hz with rfl | hz2
      · exact hr_norm
      · exact hquad.1 (hq_lt1_iff.mpr hJ) z hz2
  · constructor
    · rintro ⟨z, hz, hgt1⟩
      rw [← hq_gt1_iff]
      by_contra hnot
      rcases lt_or_eq_of_le (not_lt.mp hnot) with hqlt | hq1
      · rw [hPolyEq, mul_eq_zero, sub_eq_zero] at hz
        rcases hz with rfl | hz2
        · linarith [hr_norm]
        · linarith [hquad.1 hqlt z hz2]
      · rw [hPolyEq, mul_eq_zero, sub_eq_zero] at hz
        rcases hz with rfl | hz2
        · linarith [hr_norm]
        · linarith [(hquad.2.1 hq1).2 z hz2]
    · intro hJ
      obtain ⟨z₀, hz₀, hgt1, _⟩ := hquad.2.2 (hq_gt1_iff.mpr hJ)
      exact ⟨z₀, by rw [hPolyEq, hz₀, mul_zero], hgt1⟩
  · intro heq
    obtain ⟨⟨z₀, hz₀, him0, hnorm1⟩, hle1⟩ := hquad.2.1 (hq_eq1_iff.mpr heq)
    refine ⟨⟨z₀, by rw [hPolyEq, hz₀, mul_zero], him0, hnorm1⟩, fun z hz => ?_⟩
    rw [hPolyEq, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | hz2
    · exact hr_norm.le
    · exact hle1 z hz2

theorem case67_jury_param_trichotomy {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    let xbar := case67Eq p A
    let A_gold := (3 - Real.sqrt 5) / 2
    (((1 - 2 * A) * xbar < A ^ 2) ↔
      (1 / 2 ≤ A ∨ (A_gold < A ∧ A < 1 / 2 ∧ p < case67PNS A))) ∧
    ((A ^ 2 < (1 - 2 * A) * xbar) ↔
      (A ≤ A_gold ∨ (A_gold < A ∧ A < 1 / 2 ∧ case67PNS A < p))) ∧
    ((A ^ 2 = (1 - 2 * A) * xbar) ↔
      (A_gold < A ∧ A < 1 / 2 ∧ p = case67PNS A)) := by
  intro xbar A_gold
  have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs73 : Real.sqrt 5 < 7 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hAg_lt_half : A_gold < 1 / 2 := by dsimp [A_gold]; linarith
  have hAg_gt_third : 1 / 3 < A_gold := by dsimp [A_gold]; linarith
  have hquad_gold : ∀ t : ℝ, t < 1 / 2 →
      (-t ^ 2 + 3 * t - 1 > 0 ↔ A_gold < t) ∧
      (-t ^ 2 + 3 * t - 1 ≤ 0 ↔ t ≤ A_gold) := by
    intro t ht
    let R₂ := (3 + Real.sqrt 5) / 2
    have ht_lt_R₂ : t < R₂ := by dsimp [R₂]; linarith
    have hfac : -t ^ 2 + 3 * t - 1 = (t - A_gold) * (R₂ - t) := by
      dsimp [A_gold, R₂]; linear_combination -(1 / 4 : ℝ) * hs5_sq
    have hR₂_pos : 0 < R₂ - t := by linarith
    rw [hfac]
    exact ⟨⟨fun h => by linarith [pos_of_mul_pos_left h hR₂_pos.le],
            fun h => mul_pos (by linarith) hR₂_pos⟩,
           ⟨fun h => by
              by_contra hgt
              have : 0 < (t - A_gold) * (R₂ - t) := mul_pos (by linarith) hR₂_pos
              linarith,
            fun h => mul_nonpos_of_nonpos_of_nonneg (by linarith) hR₂_pos.le⟩⟩
  have hx_pos : 0 < xbar := case67Eq_pos hp A
  have hx_gt_sub : 1 - A < xbar := (case67Eq_gt_sub hp A).1
  set S := Real.sqrt ((1 - A) ^ 2 + 4 * p)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (case67Eq_rad_pos hp A)
  have hS_sq : S ^ 2 = (1 - A) ^ 2 + 4 * p := Real.sq_sqrt (case67Eq_rad_pos hp A).le
  have h2diff : 2 * (A ^ 2 - (1 - 2 * A) * xbar) = (3 * A - 1) - (1 - 2 * A) * S := by
    dsimp [xbar, case67Eq, S]; ring
  have hsq_diff : (3 * A - 1) ^ 2 - ((1 - 2 * A) * S) ^ 2 =
      4 * (A ^ 2 * (-A ^ 2 + 3 * A - 1) - (1 - 2 * A) ^ 2 * p) := by
    linear_combination -(1 - 2 * A) ^ 2 * hS_sq
  have h_le_gold : A ≤ A_gold → A ^ 2 < (1 - 2 * A) * xbar := by
    intro hle
    have hlt_half : A < 1 / 2 := lt_of_le_of_lt hle hAg_lt_half
    have hq_nonpos : -A ^ 2 + 3 * A - 1 ≤ 0 := ((hquad_gold A hlt_half).2).mpr hle
    have hid : A ^ 2 - (1 - 2 * A) * (1 - A) = -A ^ 2 + 3 * A - 1 := by ring
    have h12 : 0 < 1 - 2 * A := by linarith
    have hmul : (1 - 2 * A) * (1 - A) < (1 - 2 * A) * xbar := mul_lt_mul_of_pos_left hx_gt_sub h12
    linarith
  have h_mid : A_gold < A → A < 1 / 2 →
      (((1 - 2 * A) * xbar < A ^ 2 ↔ p < case67PNS A) ∧
       (A ^ 2 < (1 - 2 * A) * xbar ↔ case67PNS A < p) ∧
       (A ^ 2 = (1 - 2 * A) * xbar ↔ p = case67PNS A)) := by
    intro hgt hlt
    have h3A : 0 < 3 * A - 1 := by linarith
    have h12 : 0 < 1 - 2 * A := by linarith
    have h12_sq : 0 < (1 - 2 * A) ^ 2 := sq_pos_of_pos h12
    have hsum_pos : 0 < (3 * A - 1) + (1 - 2 * A) * S := by positivity
    have hprod_id : ((3 * A - 1) - (1 - 2 * A) * S) * ((3 * A - 1) + (1 - 2 * A) * S) =
        4 * (1 - 2 * A) ^ 2 * (case67PNS A - p) := by
      unfold case67PNS
      have h12_ne : (1 - 2 * A) ^ 2 ≠ 0 := h12_sq.ne'
      calc
        ((3 * A - 1) - (1 - 2 * A) * S) * ((3 * A - 1) + (1 - 2 * A) * S)
          = (3 * A - 1) ^ 2 - ((1 - 2 * A) * S) ^ 2 := by ring
        _ = 4 * (A ^ 2 * (-A ^ 2 + 3 * A - 1) - (1 - 2 * A) ^ 2 * p) := hsq_diff
        _ = 4 * (1 - 2 * A) ^ 2 *
              (A ^ 2 * (-A ^ 2 + 3 * A - 1) / (1 - 2 * A) ^ 2 - p) := by
            have hcancel : (1 - 2 * A) ^ 2 *
                (A ^ 2 * (-A ^ 2 + 3 * A - 1) / (1 - 2 * A) ^ 2 - p) =
                A ^ 2 * (-A ^ 2 + 3 * A - 1) - (1 - 2 * A) ^ 2 * p := by
              rw [mul_sub, mul_div_cancel₀ _ h12_ne]
            linear_combination -4 * hcancel
    have hc4 : 0 < 4 * (1 - 2 * A) ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro h
      · have hpos : 0 < (3 * A - 1) - (1 - 2 * A) * S := by linarith [h2diff]
        have hp2 : 0 < 4 * (1 - 2 * A) ^ 2 * (case67PNS A - p) := by
          rw [← hprod_id]; exact mul_pos hpos hsum_pos
        have := pos_of_mul_pos_right hp2 hc4.le
        linarith
      · have hp2 : 0 < 4 * (1 - 2 * A) ^ 2 * (case67PNS A - p) := mul_pos hc4 (by linarith)
        rw [← hprod_id] at hp2
        have hpos : 0 < (3 * A - 1) - (1 - 2 * A) * S := pos_of_mul_pos_left hp2 hsum_pos.le
        linarith [h2diff]
    · constructor <;> intro h
      · have hneg : (3 * A - 1) - (1 - 2 * A) * S < 0 := by linarith [h2diff]
        have hn2 : 4 * (1 - 2 * A) ^ 2 * (case67PNS A - p) < 0 := by
          rw [← hprod_id]; exact mul_neg_of_neg_of_pos hneg hsum_pos
        have := neg_of_mul_neg_right hn2 hc4.le
        linarith
      · have hn2 : 4 * (1 - 2 * A) ^ 2 * (case67PNS A - p) < 0 :=
          mul_neg_of_pos_of_neg hc4 (by linarith)
        rw [← hprod_id] at hn2
        have hneg : (3 * A - 1) - (1 - 2 * A) * S < 0 := neg_of_mul_neg_left hn2 hsum_pos.le
        linarith [h2diff]
    · constructor <;> intro h
      · have hz : (3 * A - 1) - (1 - 2 * A) * S = 0 := by linarith [h2diff]
        rw [hz, zero_mul] at hprod_id
        rcases mul_eq_zero.mp hprod_id.symm with hbad | hok
        · linarith [hc4]
        · linarith
      · rw [h, sub_self, mul_zero] at hprod_id
        rcases mul_eq_zero.mp hprod_id with hz | hbad
        · linarith [h2diff]
        · linarith [hsum_pos]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      rcases le_or_gt (1 / 2) A with hge | hlt
      · exact Or.inl hge
      · rcases le_or_gt A A_gold with hle | hgt
        · linarith [h_le_gold hle]
        · exact Or.inr ⟨hgt, hlt, ((h_mid hgt hlt).1).mp h⟩
    · rintro (hge | ⟨hgt, hlt, hp_lt⟩)
      · have : (1 - 2 * A) * xbar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx_pos.le
        have : 0 < A ^ 2 := sq_pos_of_pos hA
        linarith
      · exact ((h_mid hgt hlt).1).mpr hp_lt
  · constructor
    · intro h
      rcases le_or_gt A A_gold with hle | hgt
      · exact Or.inl hle
      · rcases lt_or_ge A (1 / 2) with hlt | hge
        · exact Or.inr ⟨hgt, hlt, ((h_mid hgt hlt).2.1).mp h⟩
        · have : (1 - 2 * A) * xbar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx_pos.le
          have : 0 < A ^ 2 := sq_pos_of_pos hA
          linarith
    · rintro (hle | ⟨hgt, hlt, hp_gt⟩)
      · exact h_le_gold hle
      · exact ((h_mid hgt hlt).2.1).mpr hp_gt
  · constructor
    · intro h
      rcases le_or_gt A A_gold with hle | hgt
      · linarith [h_le_gold hle]
      · rcases lt_or_ge A (1 / 2) with hlt | hge
        · exact ⟨hgt, hlt, ((h_mid hgt hlt).2.2).mp h⟩
        · have : (1 - 2 * A) * xbar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx_pos.le
          have : 0 < A ^ 2 := sq_pos_of_pos hA
          linarith
    · rintro ⟨hgt, hlt, hp_eq⟩
      exact ((h_mid hgt hlt).2.2).mpr hp_eq

/-! ## 4. Explicit Counterexample & Auxiliary-Map Obstruction Refuting Jin–Li–Sun (2025) Thm. 6 -/

theorem jin_li_sun_2025_thm6_counterexample :
    (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 1 / 2 ∧
    ∃ z : ℂ, case67CharPoly (1 / 2) (1 / 5) z = 0 ∧ z.im ≠ 0 ∧ 1 < ‖z‖ := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  set p : ℝ := 1 / 2
  set A : ℝ := 1 / 5
  set xbar := case67Eq p A
  have hp : 0 < p := by norm_num [p]
  have hA : 0 < A := by norm_num [A]
  have hx_eq : xbar = (4 + Real.sqrt 66) / 10 := by
    dsimp [xbar, case67Eq, p, A]
    have hrad : (1 - (1 / 5 : ℝ)) ^ 2 + 4 * (1 / 2 : ℝ) = 66 / 25 := by norm_num
    have hs25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrad, Real.sqrt_div (by norm_num), hs25]
    ring
  have hs66_gt : (8 : ℝ) < Real.sqrt 66 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx_gt : (6 / 5 : ℝ) < xbar := by rw [hx_eq]; linarith
  have hden : 0 < A + xbar := by dsimp [A]; linarith
  set a := 1 / (A + xbar)
  set b := xbar / (A + xbar)
  have ha : 0 < a := div_pos zero_lt_one hden
  have hb0 : 0 < b := div_pos (by linarith) hden
  have hb1 : b < 1 := (div_lt_one hden).mpr (by dsimp [A]; linarith)
  have h_neg1 : 0 < 1 + a - b := by
    have : 1 + a - b = (A + 1) / (A + xbar) := by dsimp [a, b]; field_simp [hden.ne']; ring
    rw [this]; dsimp [A]; positivity
  have h_pos1 : 0 < 1 - a + b := by
    have : 1 - a + b = (2 * xbar - (1 - A)) / (A + xbar) := by
      dsimp [a, b]; field_simp [hden.ne']; ring
    rw [this]; dsimp [A]; exact div_pos (by linarith) hden
  obtain ⟨r, hr_gt, hr_lt, hr_eq, hs_neg, hq_pos, hq_eq, hQ1, hQneg1, hfac⟩ :=
    exists_neg_root_and_factor ha hb0 hb1 h_neg1 h_pos1
  have ha_lt : a < (5 / 7 : ℝ) := by
    dsimp [a, A]; rw [div_lt_iff₀ (by linarith)]; linarith
  have h_half : 0 < realCubic a b (-1 / 2) := by
    unfold realCubic; dsimp [a, b, A]
    rw [show (-1 / 2 : ℝ) ^ 3 - 1 / (1 / 5 + xbar) * (-1 / 2) ^ 2 + xbar / (1 / 5 + xbar) =
        (7 * xbar - 11 / 5) / (8 * (1 / 5 + xbar)) by field_simp [hden.ne']; ring]
    exact div_pos (by linarith) (by linarith)
  have hmono := realCubic_strictMono_nonpos ha b
  have hr_lt_half : r < -1 / 2 := by
    by_contra hge
    have hle : (-1 / 2 : ℝ) ≤ r := not_lt.mp hge
    have hm := hmono.monotoneOn (by norm_num : (-1 / 2 : ℝ) ∈ Iic 0) hr_lt.le hle
    rw [hr_eq] at hm
    linarith
  have hPb_neg : realCubic a b (-b) < 0 := by
    have hPb : realCubic a b (-b) = xbar * (A ^ 2 - (1 - 2 * A) * xbar) / (A + xbar) ^ 3 := by
      unfold realCubic; dsimp [a, b]; field_simp [hden.ne']; ring
    rw [hPb]
    have hnum : xbar * (A ^ 2 - (1 - 2 * A) * xbar) < 0 := by
      dsimp [A]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    exact div_neg_of_neg_of_pos hnum (pow_pos hden 3)
  have hnb_lt_r : -b < r := by
    by_contra hge
    have hle : r ≤ -b := not_lt.mp hge
    have hm := hmono.monotoneOn hr_lt.le (by change -b ≤ 0; linarith) hle
    rw [hr_eq] at hm
    linarith
  have hq_rew : -b / r = b / (-r) := by ring
  have hq_gt1 : 1 < r * (r - a) := by
    rw [hq_eq, hq_rew, one_lt_div (neg_pos.mpr hr_lt)]
    linarith
  have hdisc_neg : (r - a) ^ 2 < 4 * (r * (r - a)) := by
    have hid : (r - a) ^ 2 - 4 * (r * (r - a)) = (a - r) * (a + 3 * r) := by ring
    have h1 : 0 < a - r := by linarith
    have h2 : a + 3 * r < 0 := by linarith
    have : (a - r) * (a + 3 * r) < 0 := mul_neg_of_pos_of_neg h1 h2
    linarith
  obtain ⟨z₀, hz₀, hgt1, him_fn⟩ :=
    (quad_factor_roots hs_neg hq_pos hQ1 hQneg1).2.2 hq_gt1
  refine ⟨z₀, ?_, him_fn hdisc_neg, hgt1⟩
  have hPolyEq : case67CharPoly p A z₀ =
      (z₀ - (r : ℂ)) * (z₀ ^ 2 + ((r - a : ℝ) : ℂ) * z₀ + ((r * (r - a) : ℝ) : ℂ)) := by
    simpa [case67CharPoly, a, b] using hfac z₀
  rw [hPolyEq, hz₀, mul_zero]

theorem jin_li_sun_aux_map_obstruction {p A : ℝ}
    (hA0 : 0 < A) (hA1 : A ≤ 1) (hAp : A < p) :
    let xbar := case67Eq p A
    let F : ℝ → ℝ := fun x => (A + xbar) ^ 2 * (p + x) / (A + x) ^ 3
    F xbar = xbar ∧
    HasDerivAt F ((1 - 3 * xbar) / (A + xbar)) xbar ∧
    deriv F xbar < -1 := by
  intro xbar F
  have hp : 0 < p := lt_trans hA0 hAp
  have hx : 0 < xbar := case67Eq_pos hp A
  have hden : 0 < A + xbar := by linarith
  have hquad := case67Eq_quad hp A
  have hpx : p + xbar = xbar * (A + xbar) := by linear_combination -hquad
  have hFx : F xbar = xbar := by
    dsimp [F]
    rw [hpx]
    field_simp [hden.ne']
  have hd_num : HasDerivAt (fun x => (A + xbar) ^ 2 * (p + x)) ((A + xbar) ^ 2 * 1) xbar :=
    ((hasDerivAt_id xbar).const_add p).const_mul ((A + xbar) ^ 2)
  have hd_den : HasDerivAt (fun x => (A + x) ^ 3) (3 * (A + xbar) ^ (3 - 1) * 1) xbar :=
    ((hasDerivAt_id xbar).const_add A).pow 3
  have hd_div := hd_num.div hd_den (pow_ne_zero 3 hden.ne')
  have hdF : HasDerivAt F ((1 - 3 * xbar) / (A + xbar)) xbar := by
    refine hd_div.congr_deriv ?_
    rw [hpx]
    field_simp [hden.ne']
    ring
  have h2x_gt : 1 + A < 2 * xbar := by
    dsimp [xbar, case67Eq]
    have h4A_lt : (2 * A) ^ 2 < (1 - A) ^ 2 + 4 * p := by
      have : 0 ≤ (1 - A) * (1 + 3 * A) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hlt_sqrt : 2 * A < Real.sqrt ((1 - A) ^ 2 + 4 * p) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * A)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h4A_lt
    linarith
  have hsl_lt : (1 - 3 * xbar) / (A + xbar) < -1 := by
    rw [div_lt_iff₀ hden]
    linarith
  exact ⟨hFx, hdF, hdF.deriv.symm ▸ hsl_lt⟩

end Case67GlobalStability
