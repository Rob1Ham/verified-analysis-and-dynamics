/-
# Sharp Dimension-26 Exterior Heat Extinction Threshold and Temporal Harnack Inequality

Formalizes:
1. Yongxi Lin's (2026, §4.5, pp. 10-11) harmonic-radius ratio `linRho n`, unique positive root
   `linRoot n ∈ (n / (2 * linRho n), n / 2)` solving `exp(-(linRho n - 1) * a) = 1 - 2 * a / n`,
   and variational supremum `C_Delta n = sup_{a > 0} linHeatObjective n a`.
2. Strict dimension monotonicity `C_Delta m < C_Delta n` (`1 ≤ m < n`), exact dimension cutoff
   `C_Delta n < 2 ↔ n ≤ 26` (`n ≥ 1`, with `C_Delta 26 < 2 < C_Delta 27 < C_Delta 28`), and
   universal bound `C_Delta n < √n` (`n ≥ 2`).
3. Structural extinction of `(Φ(x, t) - 2κ)_+` and the exterior above-`2κ` temporal square
   function for `1 ≤ k ≤ 26`.
4. Same-point probability-measure Jensen temporal Harnack inequality and concrete `heatSemigroup`
   bound `t * max (-∂_t H_t f(x)) 0 / H_t f(x) ≤ √((1/2) n log n)`.
-/

import HeatMaximalBounds.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

open Set MeasureTheory Real Filter
open scoped ENNReal Topology Nat

namespace HeatMaximalBounds

/-! ## 1. Harmonic-Radius Ratio `linRho` and Root `linRoot` (`Lin 2026, §4.1 & §4.5`) -/

/-- Harmonic-radius ratio `ρ_n` from Yongxi Lin (2026), Corollary 4.1 (p. 8) and §4.5 (p. 10):
`ρ_2 = e`, and `ρ_n = (n / 2)^{2 / (n - 2)}` for `n ≠ 2` (so `ρ_1 = 4`). -/
noncomputable def linRho (n : ℕ) : ℝ :=
  if n = 2 then rexp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))

theorem linRho_one : linRho 1 = 4 := by
  unfold linRho
  norm_num

theorem linRho_two : linRho 2 = rexp 1 := by
  simp [linRho]

theorem linRho_ne_two {n : ℕ} (hn : n ≠ 2) :
    linRho n = ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2)) := by
  simp [linRho, hn]

theorem one_lt_linRho {n : ℕ} (hn : 1 ≤ n) : 1 < linRho n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [linRho_one]; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · rw [linRho_two]
      linarith [Real.exp_one_gt_d9]
    · have hne : n ≠ 2 := by omega
      rw [linRho_ne_two hne]
      have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hsub : 0 < (n : ℝ) - 2 := by linarith
      exact Real.one_lt_rpow (by linarith) (by positivity)

theorem linRho_pos {n : ℕ} (hn : 1 ≤ n) : 0 < linRho n :=
  lt_trans zero_lt_one (one_lt_linRho hn)

theorem linRho_rpow_one_sub_half {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≠ 2) :
    (linRho n) ^ (1 - (n : ℝ) / 2) = 2 / (n : ℝ) := by
  rw [linRho_ne_two hn2]
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  rw [← Real.rpow_mul hn_pos.le]
  have hne : (n : ℝ) - 2 ≠ 0 := by
    intro h
    have : (n : ℝ) = 2 := by linarith
    exact hn2 (by exact_mod_cast this)
  have hexp : (2 / ((n : ℝ) - 2)) * (1 - (n : ℝ) / 2) = -1 := by
    field_simp [hne]
    ring
  rw [hexp, Real.rpow_neg_one]
  ring

/-- Derivative of `z ↦ z ^ p * exp (-z)` on `(0, ∞)`. -/
private lemma hasDerivAt_rpow_mul_exp_neg {p z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun w => w ^ p * rexp (-w)) ((p - z) * z ^ (p - 1) * rexp (-z)) z := by
  have h1 : HasDerivAt (fun w => w ^ p) (p * z ^ (p - 1)) z := by
    simpa using (hasDerivAt_id z).rpow_const (Or.inl hz.ne')
  have h2 : HasDerivAt (fun w => rexp (-w)) (-rexp (-z)) z := by
    simpa using (hasDerivAt_id z).neg.exp
  have hmul := h1.mul h2
  have hz_eq : z ^ p = z * z ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hz, Real.rpow_one]
  refine hmul.congr_deriv ?_
  rw [hz_eq]
  ring

/-- `z ↦ z ^ p * exp (-z)` is strictly increasing on `(0, p]`. -/
private lemma strictMonoOn_rpow_mul_exp_neg {p : ℝ} (_hp : 0 < p) :
    StrictMonoOn (fun z => z ^ p * rexp (-z)) (Ioc 0 p) := by
  have hcont : ContinuousOn (fun z => z ^ p * rexp (-z)) (Ioc 0 p) :=
    fun z hz => (hasDerivAt_rpow_mul_exp_neg hz.1).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 p) hcont
  intro z hz
  rw [interior_Ioc] at hz
  rw [(hasDerivAt_rpow_mul_exp_neg hz.1).deriv]
  have hsub : 0 < p - z := sub_pos.mpr hz.2
  have hrpow : 0 < z ^ (p - 1) := Real.rpow_pos_of_pos hz.1 _
  positivity

/-- `z ↦ z ^ p * exp (-z)` is strictly decreasing on `[p, ∞)` for `p > 0`. -/
private lemma strictAntiOn_rpow_mul_exp_neg {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (fun z => z ^ p * rexp (-z)) (Ici p) := by
  have hcont : ContinuousOn (fun z => z ^ p * rexp (-z)) (Ici p) :=
    fun z hz => (hasDerivAt_rpow_mul_exp_neg (lt_of_lt_of_le hp hz)).continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Ici p) hcont
  intro z hz
  rw [interior_Ici] at hz
  have hz_pos : 0 < z := lt_trans hp hz
  rw [(hasDerivAt_rpow_mul_exp_neg hz_pos).deriv]
  have hsub : p - z < 0 := sub_neg.mpr hz
  have hrpow : 0 < z ^ (p - 1) := Real.rpow_pos_of_pos hz_pos _
  have hexp : 0 < rexp (-z) := Real.exp_pos _
  nlinarith [mul_pos hrpow hexp]

/-- Defining gap `g_{ρ, n}(a) = exp(-(ρ - 1) a) - (1 - 2 a / n)` for the root equation. -/
noncomputable def linRootGapRho (n : ℕ) (rho a : ℝ) : ℝ :=
  rexp (-(rho - 1) * a) - (1 - 2 * a / (n : ℝ))

/-- At `a_0 = n / (2 * linRho n)`, `exp(-(linRho n - 1) * a_0) < 1 - 2 * a_0 / n` (`n ≥ 1`). -/
private lemma linRootGap_at_lower_lt_zero {n : ℕ} (hn : 1 ≤ n) :
    linRootGapRho n (linRho n) ((n : ℝ) / (2 * linRho n)) < 0 := by
  by_cases hn2 : n = 2
  · subst hn2
    unfold linRootGapRho
    rw [linRho_two]
    have hexp_pos : 0 < rexp 1 := Real.exp_pos 1
    have harg : -(rexp 1 - 1) * (((2 : ℕ) : ℝ) / (2 * rexp 1)) = -1 + rexp (-1) := by
      rw [Real.exp_neg]
      push_cast
      field_simp [hexp_pos.ne']
      ring
    have hrhs : 1 - 2 * (((2 : ℕ) : ℝ) / (2 * rexp 1)) / ((2 : ℕ) : ℝ) = 1 - rexp (-1) := by
      rw [Real.exp_neg]
      push_cast
      field_simp [hexp_pos.ne']
    rw [harg, hrhs]
    have he1 : rexp (-1) < 0.368 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
    have hexp_lt : rexp (-1 + rexp (-1)) < 5 / 8 := by
      have hlt_arg : -1 + rexp (-1) < -(3 / 5 : ℝ) := by linarith
      have hstep1 : rexp (-1 + rexp (-1)) < rexp (-(3 / 5 : ℝ)) := Real.exp_lt_exp.mpr hlt_arg
      have hstep2 : (8 / 5 : ℝ) < rexp (3 / 5 : ℝ) := by
        have h := Real.add_one_lt_exp (x := (3 / 5 : ℝ)) (by norm_num)
        linarith
      have hstep3 : rexp (-(3 / 5 : ℝ)) < 5 / 8 := by
        rw [Real.exp_neg]
        have : (5 / 8 : ℝ) = (8 / 5 : ℝ)⁻¹ := by norm_num
        rw [this]
        exact inv_strictAnti₀ (by norm_num) hstep2
      exact lt_trans hstep1 hstep3
    linarith
  · have hrho_gt : 1 < linRho n := one_lt_linRho hn
    have hrho_pos : 0 < linRho n := linRho_pos hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn_sub_ne : (n : ℝ) - 2 ≠ 0 := by
      intro h
      exact hn2 (by exact_mod_cast (by linarith : (n : ℝ) = 2))
    let a0 : ℝ := (n : ℝ) / (2 * linRho n)
    let b0 : ℝ := (n : ℝ) / 2
    let p : ℝ := (n : ℝ) / 2
    have ha0_pos : 0 < a0 := by positivity
    have hp_pos : 0 < p := by positivity
    have ha0_lt_b0 : a0 < b0 := by
      dsimp [a0, b0]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hb0_eq : linRho n * a0 = b0 := by
      dsimp [a0, b0]
      field_simp [hrho_pos.ne']
    let F : ℝ → ℝ := fun z =>
      rexp (-z) - rexp (-a0) * (1 + 2 * a0 / ((n : ℝ) - 2) * ((z / a0) ^ (1 - p) - 1))
    have hder_F : ∀ z : ℝ, 0 < z →
        HasDerivAt F (-rexp (-z) - (-(rexp (-a0) * (z / a0) ^ (-p)))) z := by
      intro z hz_pos
      have hdiv_pos : 0 < z / a0 := div_pos hz_pos ha0_pos
      have hd1 : HasDerivAt (fun w => rexp (-w)) (-rexp (-z)) z := by
        simpa using (hasDerivAt_id z).neg.exp
      have hd2 : HasDerivAt (fun w => w / a0) (1 / a0) z := (hasDerivAt_id z).div_const a0
      have hd3 := hd2.rpow_const (p := 1 - p) (Or.inl hdiv_pos.ne')
      have hd4 : HasDerivAt
          (fun w => rexp (-a0) * (1 + 2 * a0 / ((n : ℝ) - 2) * ((w / a0) ^ (1 - p) - 1)))
          (-(rexp (-a0) * (z / a0) ^ (-p))) z := by
        have hd_inner := (hasDerivAt_const z (1 : ℝ)).add
          ((hd3.sub_const 1).const_mul (2 * a0 / ((n : ℝ) - 2)))
        refine (hd_inner.const_mul (rexp (-a0))).congr_deriv ?_
        have h1p : (1 - p) - 1 = -p := by ring
        rw [h1p]
        have hp_def : 1 - p = -(((n : ℝ) - 2) / 2) := by dsimp [p]; ring
        rw [hp_def]
        field_simp [hn_sub_ne, ha0_pos.ne']
        ring
      exact hd1.sub hd4
    have hcont : ContinuousOn F (Icc a0 b0) :=
      fun z hz => (hder_F z (lt_of_lt_of_le ha0_pos hz.1)).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn F (Icc a0 b0) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc a0 b0) hcont
      intro z hz
      rw [interior_Icc] at hz
      have hz_pos : 0 < z := lt_trans ha0_pos hz.1
      rw [(hder_F z hz_pos).deriv]
      have hpsi := strictMonoOn_rpow_mul_exp_neg hp_pos
        ⟨ha0_pos, ha0_lt_b0.le⟩ ⟨hz_pos, hz.2.le⟩ hz.1
      have hpow_z : 0 < z ^ (-p) := Real.rpow_pos_of_pos hz_pos _
      have hmul := mul_lt_mul_of_pos_right hpsi hpow_z
      have hz_cancel : z ^ p * rexp (-z) * z ^ (-p) = rexp (-z) := by
        rw [mul_right_comm, ← Real.rpow_add hz_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      have ha_cancel : a0 ^ p * rexp (-a0) * z ^ (-p) = rexp (-a0) * (z / a0) ^ (-p) := by
        rw [div_rpow hz_pos.le ha0_pos.le, Real.rpow_neg ha0_pos.le, div_inv_eq_mul]
        ring
      rw [hz_cancel, ha_cancel] at hmul
      linarith
    have hlt : F b0 < F a0 := hanti (left_mem_Icc.mpr ha0_lt_b0.le)
      (right_mem_Icc.mpr ha0_lt_b0.le) ha0_lt_b0
    have hFa0 : F a0 = 0 := by simp [F, div_self ha0_pos.ne']
    have hdiv_b0 : b0 / a0 = linRho n := by
      rw [← hb0_eq, mul_div_cancel_right₀ _ ha0_pos.ne']
    have hrpow_b0 : (linRho n) ^ (1 - p) = 2 / (n : ℝ) :=
      linRho_rpow_one_sub_half hn hn2
    have hFb0 : F b0 = rexp (-b0) - rexp (-a0) * (1 - 2 * a0 / (n : ℝ)) := by
      dsimp [F]
      rw [hdiv_b0, hrpow_b0]
      congr 2
      field_simp [hn_sub_ne, hn_pos.ne']
      ring
    rw [hFa0, hFb0] at hlt
    show linRootGapRho n (linRho n) a0 < 0
    unfold linRootGapRho
    have hexp_split : rexp (-(linRho n - 1) * a0) * rexp (-a0) = rexp (-b0) := by
      rw [← Real.exp_add, ← hb0_eq]
      congr 1
      ring
    have hexp_pos : 0 < rexp (-a0) := Real.exp_pos _
    nlinarith

/-- Strict monotonicity of the secant slope `a ↦ (exp(-c * a) - 1) / a + d` on `(0, ∞)`
for every `c > 0`. -/
private lemma strictMonoOn_linSecant {c d : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun a => (rexp (-c * a) - 1) / a + d) (Ioi 0) := by
  have hder_at : ∀ a : ℝ, 0 < a → HasDerivAt (fun w => (rexp (-c * w) - 1) / w + d)
      ((1 - (1 + c * a) * rexp (-c * a)) / a ^ 2) a := by
    intro a ha_pos
    have hd_lin : HasDerivAt (fun w => -c * w) (-c) a := by
      simpa using (hasDerivAt_id a).const_mul (-c)
    have hd_exp : HasDerivAt (fun w => rexp (-c * w) - 1) (rexp (-c * a) * (-c)) a :=
      hd_lin.exp.sub_const 1
    have hd_div := hd_exp.div (hasDerivAt_id a) ha_pos.ne'
    refine (hd_div.add_const d).congr_deriv ?_
    simp only [id_eq]
    ring
  have hcont : ContinuousOn (fun a => (rexp (-c * a) - 1) / a + d) (Ioi 0) :=
    fun a ha => (hder_at a ha).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont
  intro a ha
  rw [interior_Ioi] at ha
  have ha_pos : 0 < a := ha
  rw [(hder_at a ha_pos).deriv]
  have hca : 0 < c * a := mul_pos hc ha_pos
  have hexp_lt : (1 + c * a) * rexp (-c * a) < 1 := by
    have h1 : 1 + c * a < rexp (c * a) := by
      linarith [Real.add_one_lt_exp hca.ne']
    calc (1 + c * a) * rexp (-c * a)
        < rexp (c * a) * rexp (-c * a) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hnum : 0 < 1 - (1 + c * a) * rexp (-c * a) := sub_pos.mpr hexp_lt
  exact div_pos hnum (sq_pos_of_pos ha_pos)

/-- Existence and uniqueness of the positive root solving `exp(-(ρ - 1) a) = 1 - 2 a / n`
for any `n ≥ 1` and `ρ > 1` whenever `linRootGapRho n rho a0 < 0` at some `0 < a0 < n / 2`. -/
theorem existsUnique_linRootRho {n : ℕ} (hn : 1 ≤ n) {rho a0 : ℝ}
    (hrho : 1 < rho) (ha0_pos : 0 < a0) (ha0_lt : a0 < (n : ℝ) / 2)
    (hgap_neg : linRootGapRho n rho a0 < 0) :
    ∃! a : ℝ, 0 < a ∧ rexp (-(rho - 1) * a) = 1 - 2 * a / (n : ℝ) := by
  have hc : 0 < rho - 1 := sub_pos.mpr hrho
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let a1 : ℝ := (n : ℝ) / 2
  have ha1_pos : 0 < a1 := by positivity
  let sec : ℝ → ℝ := fun a => (rexp (-(rho - 1) * a) - 1) / a + 2 / (n : ℝ)
  have hsec_mul : ∀ a : ℝ, 0 < a → sec a * a = linRootGapRho n rho a := by
    intro a ha
    dsimp [sec, linRootGapRho]
    field_simp [ha.ne', hn_pos.ne']
    ring
  have hsec_eq : ∀ {a : ℝ}, 0 < a → (sec a = 0 ↔ linRootGapRho n rho a = 0) := by
    intro a ha
    constructor <;> intro h
    · have hm := hsec_mul a ha
      rw [h, zero_mul] at hm
      exact hm.symm
    · have hm := hsec_mul a ha
      rw [h] at hm
      exact (mul_eq_zero.mp hm).resolve_right ha.ne'
  have hsec_a0 : sec a0 < 0 := by
    have hm := hsec_mul a0 ha0_pos
    nlinarith
  have hsec_a1 : 0 < sec a1 := by
    have hgap_a1 : 0 < linRootGapRho n rho a1 := by
      dsimp [linRootGapRho, a1]
      have : 1 - 2 * ((n : ℝ) / 2) / (n : ℝ) = 0 := by field_simp [hn_pos.ne']; ring
      rw [this, sub_zero]
      exact Real.exp_pos _
    have hm := hsec_mul a1 ha1_pos
    nlinarith
  have hmono : StrictMonoOn sec (Ioi 0) := strictMonoOn_linSecant hc
  have hcont : ContinuousOn sec (Icc a0 a1) := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le ha0_pos ha.1
    have hcexp : Continuous (fun w : ℝ => rexp (-(rho - 1) * w) - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
    exact ((hcexp.continuousAt.div continuousAt_id ha_pos.ne').add
      continuousAt_const).continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (sec a0) (sec a1) := ⟨hsec_a0.le, hsec_a1.le⟩
  obtain ⟨a, ha_mem, ha_zero⟩ := intermediate_value_Icc ha0_lt.le hcont hmem
  have ha_pos : 0 < a := lt_of_lt_of_le ha0_pos ha_mem.1
  refine ⟨a, ⟨ha_pos, sub_eq_zero.mp ((hsec_eq ha_pos).mp ha_zero)⟩, ?_⟩
  rintro b ⟨hb_pos, hb_eq⟩
  have hb_zero : sec b = 0 := (hsec_eq hb_pos).mpr (sub_eq_zero.mpr hb_eq)
  exact hmono.injOn hb_pos ha_pos (hb_zero.trans ha_zero.symm)

/-- Existence and uniqueness of Yongxi Lin's (2026, §4.5, p. 10) positive heat root `a(n)`
across all dimensions `n ≥ 1`. -/
theorem existsUnique_linHeatRoot {n : ℕ} (hn : 1 ≤ n) :
    ∃! a : ℝ, 0 < a ∧ rexp (-(linRho n - 1) * a) = 1 - 2 * a / (n : ℝ) := by
  have hrho : 1 < linRho n := one_lt_linRho hn
  have hrho_pos : 0 < linRho n := linRho_pos hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have ha0_lt : (n : ℝ) / (2 * linRho n) < (n : ℝ) / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact existsUnique_linRootRho hn hrho (by positivity) ha0_lt (linRootGap_at_lower_lt_zero hn)

/-- The unique positive solution `a(n)` of `exp(-(linRho n - 1) * a) = 1 - 2 * a / n` (`n ≥ 1`),
and `0` at `n = 0`. -/
noncomputable def linRoot (n : ℕ) : ℝ :=
  if h : 1 ≤ n then Classical.choose (existsUnique_linHeatRoot h).exists else 0

theorem linRoot_pos {n : ℕ} (hn : 1 ≤ n) : 0 < linRoot n := by
  simp only [linRoot, hn, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_linHeatRoot hn).exists).1

theorem linRoot_eq {n : ℕ} (hn : 1 ≤ n) :
    rexp (-(linRho n - 1) * linRoot n) = 1 - 2 * linRoot n / (n : ℝ) := by
  simp only [linRoot, hn, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_linHeatRoot hn).exists).2

theorem eq_linRoot_of_pos {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha_pos : 0 < a) (ha_eq : rexp (-(linRho n - 1) * a) = 1 - 2 * a / (n : ℝ)) :
    a = linRoot n :=
  (existsUnique_linHeatRoot hn).unique ⟨ha_pos, ha_eq⟩ ⟨linRoot_pos hn, linRoot_eq hn⟩

/-- Sign characterization of `linRootGapRho n (linRho n)` relative to `linRoot n`:
negative on `(0, linRoot n)` and positive on `(linRoot n, ∞)`. -/
theorem linRootGap_lt_zero_iff {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    linRootGapRho n (linRho n) a < 0 ↔ a < linRoot n := by
  have hc : 0 < linRho n - 1 := sub_pos.mpr (one_lt_linRho hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let sec : ℝ → ℝ := fun w => (rexp (-(linRho n - 1) * w) - 1) / w + 2 / (n : ℝ)
  have hmono : StrictMonoOn sec (Ioi 0) := strictMonoOn_linSecant hc
  have hsec_mul : ∀ w : ℝ, 0 < w → sec w * w = linRootGapRho n (linRho n) w := by
    intro w hw
    dsimp [sec, linRootGapRho]
    field_simp [hw.ne', hn_pos.ne']
    ring
  have hsec_root : sec (linRoot n) = 0 := by
    have hr_pos := linRoot_pos hn
    have hm := hsec_mul (linRoot n) hr_pos
    have hgap0 : linRootGapRho n (linRho n) (linRoot n) = 0 :=
      sub_eq_zero.mpr (linRoot_eq hn)
    rw [hgap0] at hm
    exact (mul_eq_zero.mp hm).resolve_right hr_pos.ne'
  have ha_mul := hsec_mul a ha
  constructor
  · intro hneg
    have hsec_neg : sec a < 0 := by nlinarith
    rw [← hsec_root] at hsec_neg
    by_contra hge
    have : sec (linRoot n) ≤ sec a := hmono.monotoneOn (linRoot_pos hn) ha (le_of_not_gt hge)
    linarith
  · intro hlt
    have hsec_lt : sec a < sec (linRoot n) := hmono ha (linRoot_pos hn) hlt
    rw [hsec_root] at hsec_lt
    nlinarith

theorem linRootGap_pos_iff {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    0 < linRootGapRho n (linRho n) a ↔ linRoot n < a := by
  have hc : 0 < linRho n - 1 := sub_pos.mpr (one_lt_linRho hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let sec : ℝ → ℝ := fun w => (rexp (-(linRho n - 1) * w) - 1) / w + 2 / (n : ℝ)
  have hmono : StrictMonoOn sec (Ioi 0) := strictMonoOn_linSecant hc
  have hsec_mul : ∀ w : ℝ, 0 < w → sec w * w = linRootGapRho n (linRho n) w := by
    intro w hw
    dsimp [sec, linRootGapRho]
    field_simp [hw.ne', hn_pos.ne']
    ring
  have hsec_root : sec (linRoot n) = 0 := by
    have hr_pos := linRoot_pos hn
    have hm := hsec_mul (linRoot n) hr_pos
    have hgap0 : linRootGapRho n (linRho n) (linRoot n) = 0 :=
      sub_eq_zero.mpr (linRoot_eq hn)
    rw [hgap0] at hm
    exact (mul_eq_zero.mp hm).resolve_right hr_pos.ne'
  have ha_mul := hsec_mul a ha
  constructor
  · intro hpos
    have hsec_pos : 0 < sec a := by nlinarith
    rw [← hsec_root] at hsec_pos
    by_contra hle
    have : sec a ≤ sec (linRoot n) := hmono.monotoneOn ha (linRoot_pos hn) (le_of_not_gt hle)
    linarith
  · intro hgt
    have hsec_gt : sec (linRoot n) < sec a := hmono (linRoot_pos hn) ha hgt
    rw [hsec_root] at hsec_gt
    nlinarith

theorem linRoot_gt_lower {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (2 * linRho n) < linRoot n := by
  have hrho_pos := linRho_pos hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact (linRootGap_lt_zero_iff hn (by positivity)).mp (linRootGap_at_lower_lt_zero hn)

theorem linRoot_lt_half {n : ℕ} (hn : 1 ≤ n) :
    linRoot n < (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < linRootGapRho n (linRho n) ((n : ℝ) / 2) := by
    dsimp [linRootGapRho]
    have : 1 - 2 * ((n : ℝ) / 2) / (n : ℝ) = 0 := by field_simp [hn_pos.ne']; ring
    rw [this, sub_zero]
    exact Real.exp_pos _
  exact (linRootGap_pos_iff hn (by positivity)).mp hpos

/-- Existence and uniqueness in the exact open interval `(n / (2 * linRho n), n / 2)`
stated in Yongxi Lin (2026), §4.5, p. 10. -/
theorem existsUnique_linHeatRoot_in_Ioo {n : ℕ} (hn : 1 ≤ n) :
    ∃! a : ℝ, (n : ℝ) / (2 * linRho n) < a ∧ a < (n : ℝ) / 2 ∧
      rexp (-(linRho n - 1) * a) = 1 - 2 * a / (n : ℝ) := by
  refine ⟨linRoot n, ⟨linRoot_gt_lower hn, linRoot_lt_half hn, linRoot_eq hn⟩, ?_⟩
  rintro a ⟨ha_lo, _, ha_eq⟩
  have hrho_pos := linRho_pos hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have ha_pos : 0 < a := lt_trans (by positivity) ha_lo
  exact eq_linRoot_of_pos hn ha_pos ha_eq

/-- Outer joining point `b(n) = ρ_n a(n) > n / 2` from Yongxi Lin (2026), §4.5, p. 11. -/
noncomputable def linOuterJoin (n : ℕ) : ℝ :=
  linRho n * linRoot n

theorem half_lt_linOuterJoin {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 2 < linOuterJoin n := by
  unfold linOuterJoin
  have hrho_pos := linRho_pos hn
  have hgt := linRoot_gt_lower hn
  calc (n : ℝ) / 2 = linRho n * ((n : ℝ) / (2 * linRho n)) := by
        field_simp [hrho_pos.ne']
    _ < linRho n * linRoot n := mul_lt_mul_of_pos_left hgt hrho_pos

theorem exp_neg_linOuterJoin {n : ℕ} (hn : 1 ≤ n) :
    rexp (-linOuterJoin n) = (1 - 2 * linRoot n / (n : ℝ)) * rexp (-linRoot n) := by
  rw [← linRoot_eq hn, ← Real.exp_add]
  unfold linOuterJoin
  congr 1
  ring

/-! ## 2. Exact Exterior Heat Constant `C_Delta(n)` & Variational Formula (`Lin 2026, §4.5`) -/

/-- Two-parameter heat majorant objective
`J_{n, ρ}(a) = Γ(n/2)⁻¹ * (2 (ρ a)^{n/2} e^{-a} / n + ∫_{ρ a}^∞ z^{n/2 - 1} e^{-z} dz)`. -/
noncomputable def linHeatObjectiveRho (n : ℕ) (rho a : ℝ) : ℝ :=
  (Real.Gamma ((n : ℝ) / 2))⁻¹ *
    (2 * (rho * a) ^ ((n : ℝ) / 2) * rexp (-a) / (n : ℝ) +
      ∫ z in Ioi (rho * a), z ^ ((n : ℝ) / 2 - 1) * rexp (-z))

/-- Single-parameter variational objective `J_n(a) = J_{n, ρ_n}(a)` (`Lin 2026, §4.5, p. 11`). -/
noncomputable def linHeatObjective (n : ℕ) (a : ℝ) : ℝ :=
  linHeatObjectiveRho n (linRho n) a

/-- Exact Laplacian partial-balayage heat constant `C_Delta(n) = C_Δ^{(n)}(h_{1/4})`
from Yongxi Lin (2026), §4.5, p. 11 (Theorem 1.3-1.4(2)). -/
noncomputable def C_Delta (n : ℕ) : ℝ :=
  linHeatObjective n (linRoot n)

/-- Integrability of `z ↦ z ^ (p - 1) * exp (-z)` on `(0, ∞)` for `p > 0`. -/
private lemma integrableOn_rpow_mul_exp_neg_Ioi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun z => z ^ (p - 1) * rexp (-z)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent hp
  refine h.congr_fun (fun z _ => ?_) measurableSet_Ioi
  ring

/-- Derivative of the upper Gamma tail `b ↦ ∫_{b}^∞ z ^ (p - 1) * exp (-z) dz` on `(0, ∞)`. -/
private lemma hasDerivAt_upperGammaTail {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    HasDerivAt (fun w => ∫ z in Ioi w, z ^ (p - 1) * rexp (-z))
      (-(b ^ (p - 1) * rexp (-b))) b := by
  let f : ℝ → ℝ := fun z => z ^ (p - 1) * rexp (-z)
  have hint_all : IntegrableOn f (Ioi 0) := integrableOn_rpow_mul_exp_neg_Ioi hp
  have hsplit : ∀ᶠ w in 𝓝 b,
      (∫ z in Ioi w, f z) = (∫ z in Ioi 0, f z) - ∫ z in (0 : ℝ)..w, f z := by
    filter_upwards [lt_mem_nhds hb] with w hw
    have hunion : Ioc 0 w ∪ Ioi w = Ioi 0 := Ioc_union_Ioi_eq_Ioi hw.le
    have hdisj : Disjoint (Ioc 0 w) (Ioi w) := Ioc_disjoint_Ioi le_rfl
    have h1 : IntegrableOn f (Ioc 0 w) := hint_all.mono_set Ioc_subset_Ioi_self
    have h2 : IntegrableOn f (Ioi w) := hint_all.mono_set (Ioi_subset_Ioi hw.le)
    have hsum := setIntegral_union hdisj measurableSet_Ioi h1 h2
    rw [hunion] at hsum
    rw [intervalIntegral.integral_of_le hw.le]
    linarith
  have hint_loc : IntervalIntegrable f volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (hint_all.mono_set Ioc_subset_Ioi_self)
  have hcont_b : ContinuousAt f b :=
    (continuousAt_id.rpow_const (Or.inl hb.ne')).mul
      (Real.continuous_exp.comp continuous_neg).continuousAt
  have hmeas : StronglyMeasurableAtFilter f (𝓝 b) volume :=
    (((measurable_id.pow_const (p - 1)).mul
      (Real.measurable_exp.comp measurable_neg)).stronglyMeasurable).stronglyMeasurableAtFilter
  have hftc := intervalIntegral.integral_hasDerivAt_right hint_loc hmeas hcont_b
  have hsub := (hasDerivAt_const b (∫ z in Ioi 0, f z)).sub hftc
  simp only [zero_sub] at hsub
  exact hsub.congr_of_eventuallyEq hsplit

/-- Closed formula for `C_Delta 2` matching Yongxi Lin (2026), §4.5, p. 11:
`C_Delta 2 = (1 + (e - 1) * a(2)) * exp(-a(2))`. -/
theorem C_Delta_two_eq :
    C_Delta 2 = (1 + (rexp 1 - 1) * linRoot 2) * rexp (-linRoot 2) := by
  unfold C_Delta linHeatObjective linHeatObjectiveRho
  have hG : Real.Gamma ((2 : ℕ) / 2 : ℝ) = 1 := by norm_num
  rw [hG, inv_one, one_mul, linRho_two]
  have ha_pos : 0 < linRoot 2 := linRoot_pos (by decide)
  have hb_pos : 0 < rexp 1 * linRoot 2 := by positivity
  have hpow1 : (rexp 1 * linRoot 2) ^ ((2 : ℕ) / 2 : ℝ) = rexp 1 * linRoot 2 := by
    norm_num
  have hint_eq : (∫ z in Ioi (rexp 1 * linRoot 2), z ^ (((2 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) =
      rexp (-(rexp 1 * linRoot 2)) := by
    have hcongr : EqOn (fun z : ℝ => z ^ (((2 : ℕ) : ℝ) / 2 - 1) * rexp (-z))
        (fun z : ℝ => rexp (-z)) (Ioi (rexp 1 * linRoot 2)) := by
      intro z _
      norm_num
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hderiv : ∀ x ∈ Ici (rexp 1 * linRoot 2),
        HasDerivAt (fun z => -rexp (-z)) (rexp (-x)) x := by
      intro x _
      have hd : HasDerivAt (fun z => rexp (-z)) (-rexp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      exact hd.neg.congr_deriv (by ring)
    have htend : Tendsto (fun z => -rexp (-z)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    have hint : IntegrableOn (fun z => rexp (-z)) (Ioi (rexp 1 * linRoot 2)) := by
      have h := integrableOn_rpow_mul_exp_neg_Ioi (p := 1) one_pos
      refine (h.mono_set (Ioi_subset_Ioi hb_pos.le)).congr_fun (fun z _ => ?_) measurableSet_Ioi
      norm_num
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    ring
  rw [hpow1, hint_eq]
  have hroot := exp_neg_linOuterJoin (n := 2) (by decide)
  unfold linOuterJoin at hroot
  rw [linRho_two] at hroot
  rw [hroot]
  push_cast
  ring

/-- Derivative of `linHeatObjectiveRho n rho` with respect to `a > 0` for `n ≥ 1` and `ρ > 0`. -/
private lemma hasDerivAt_linHeatObjectiveRho_a {n : ℕ} (hn : 1 ≤ n) {rho a : ℝ}
    (hrho : 0 < rho) (ha : 0 < a) :
    HasDerivAt (linHeatObjectiveRho n rho)
      ((Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (rho ^ ((n : ℝ) / 2) * a ^ ((n : ℝ) / 2 - 1) * rexp (-a) *
          (-linRootGapRho n rho a))) a := by
  let p : ℝ := (n : ℝ) / 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp_pos : 0 < p := by positivity
  have hb_pos : 0 < rho * a := mul_pos hrho ha
  have hd_prod : HasDerivAt (fun w => rho * w) rho a := by
    simpa using (hasDerivAt_id a).const_mul rho
  have hd_t1 : HasDerivAt (fun w => 2 * (rho * w) ^ p * rexp (-w) / (n : ℝ))
      (rho ^ p * a ^ (p - 1) * rexp (-a) * (1 - 2 * a / (n : ℝ))) a := by
    have hd_rpow := hd_prod.rpow_const (p := p) (Or.inl hb_pos.ne')
    have hd_exp : HasDerivAt (fun w => rexp (-w)) (-rexp (-a)) a := by
      simpa using (hasDerivAt_id a).neg.exp
    have hd_mul := ((hd_rpow.const_mul 2).mul hd_exp).div_const (n : ℝ)
    refine hd_mul.congr_deriv ?_
    have hr1 : (rho * a) ^ (p - 1) * rho = rho ^ p * a ^ (p - 1) := by
      rw [mul_rpow hrho.le ha.le, mul_right_comm]
      have : rho ^ (p - 1) * rho = rho ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hrho, Real.rpow_one]
      rw [this]
    have hr2 : (rho * a) ^ p = rho ^ p * a ^ (p - 1) * a := by
      rw [mul_rpow hrho.le ha.le, mul_assoc]
      congr 1
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
    have hcomm : rho * p * (rho * a) ^ (p - 1) = p * ((rho * a) ^ (p - 1) * rho) := by ring
    rw [hcomm, hr1, hr2]
    dsimp [p]
    field_simp [hn_pos.ne']
    ring
  have hd_t2 : HasDerivAt (fun w => ∫ z in Ioi (rho * w), z ^ (p - 1) * rexp (-z))
      (-(rho ^ p * a ^ (p - 1) * rexp (-a) * rexp (-(rho - 1) * a))) a := by
    have hd_comp := (hasDerivAt_upperGammaTail hp_pos hb_pos).comp a hd_prod
    refine hd_comp.congr_deriv ?_
    have hr1 : (rho * a) ^ (p - 1) * rho = rho ^ p * a ^ (p - 1) := by
      rw [mul_rpow hrho.le ha.le, mul_right_comm]
      have : rho ^ (p - 1) * rho = rho ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hrho, Real.rpow_one]
      rw [this]
    have hexp : rexp (-(rho * a)) = rexp (-a) * rexp (-(rho - 1) * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    calc -((rho * a) ^ (p - 1) * (rexp (-a) * rexp (-(rho - 1) * a))) * rho
        = -(((rho * a) ^ (p - 1) * rho) * rexp (-a) * rexp (-(rho - 1) * a)) := by ring
      _ = -(rho ^ p * a ^ (p - 1) * rexp (-a) * rexp (-(rho - 1) * a)) := by rw [hr1]
  have hd_sum := (hd_t1.add hd_t2).const_mul (Real.Gamma p)⁻¹
  exact hd_sum.congr_deriv (by dsimp [linRootGapRho, p]; ring)

/-- Strict monotonicity of `ρ ↦ linHeatObjectiveRho n ρ a` on `(1, ∞)` for fixed `a > 0`. -/
theorem strictMonoOn_linHeatObjectiveRho_rho {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun rho => linHeatObjectiveRho n rho a) (Ioi 1) := by
  let p : ℝ := (n : ℝ) / 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp_pos : 0 < p := by positivity
  have hG_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp_pos
  have hder_at : ∀ rho : ℝ, 1 < rho → HasDerivAt (fun r => linHeatObjectiveRho n r a)
      ((Real.Gamma p)⁻¹ * (rho ^ (p - 1) * a ^ p * (rexp (-a) - rexp (-(rho * a))))) rho := by
    intro rho hrho_gt
    have hrho : 0 < rho := lt_trans zero_lt_one hrho_gt
    have hb_pos : 0 < rho * a := mul_pos hrho ha
    have hd_prod : HasDerivAt (fun r => r * a) a rho := by
      simpa using (hasDerivAt_id rho).mul_const a
    have hd_t1 : HasDerivAt (fun r => 2 * (r * a) ^ p * rexp (-a) / (n : ℝ))
        (rho ^ (p - 1) * a ^ p * rexp (-a)) rho := by
      have hd_rpow := hd_prod.rpow_const (p := p) (Or.inl hb_pos.ne')
      have hd_mul := ((hd_rpow.const_mul 2).mul_const (rexp (-a))).div_const (n : ℝ)
      refine hd_mul.congr_deriv ?_
      have hr : (rho * a) ^ (p - 1) * a = rho ^ (p - 1) * a ^ p := by
        rw [mul_rpow hrho.le ha.le, mul_assoc]
        congr 1
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
      have hcomm : a * p * (rho * a) ^ (p - 1) = p * ((rho * a) ^ (p - 1) * a) := by ring
      rw [hcomm, hr]
      dsimp [p]
      field_simp [hn_pos.ne']
    have hd_t2 : HasDerivAt (fun r => ∫ z in Ioi (r * a), z ^ (p - 1) * rexp (-z))
        (-(rho ^ (p - 1) * a ^ p * rexp (-(rho * a)))) rho := by
      have hd_comp := (hasDerivAt_upperGammaTail hp_pos hb_pos).comp rho hd_prod
      refine hd_comp.congr_deriv ?_
      have hr : (rho * a) ^ (p - 1) * a = rho ^ (p - 1) * a ^ p := by
        rw [mul_rpow hrho.le ha.le, mul_assoc]
        congr 1
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
      calc -((rho * a) ^ (p - 1) * rexp (-(rho * a))) * a
          = -(((rho * a) ^ (p - 1) * a) * rexp (-(rho * a))) := by ring
        _ = -(rho ^ (p - 1) * a ^ p * rexp (-(rho * a))) := by rw [hr]
    exact ((hd_t1.add hd_t2).const_mul (Real.Gamma p)⁻¹).congr_deriv (by ring)
  have hcont : ContinuousOn (fun r => linHeatObjectiveRho n r a) (Ioi 1) :=
    fun rho hrho => (hder_at rho hrho).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ioi 1) hcont
  intro rho hrho
  rw [interior_Ioi, mem_Ioi] at hrho
  rw [(hder_at rho hrho).deriv]
  have hrho_pos : 0 < rho := lt_trans zero_lt_one hrho
  have hexp_lt : rexp (-(rho * a)) < rexp (-a) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hsub : 0 < rexp (-a) - rexp (-(rho * a)) := sub_pos.mpr hexp_lt
  have hr1 : 0 < rho ^ (p - 1) := Real.rpow_pos_of_pos hrho_pos _
  have hr2 : 0 < a ^ p := Real.rpow_pos_of_pos ha _
  positivity

/-- Variational maximization theorem for `C_Delta(n)`: for every `n ≥ 1` and `a > 0`,
`linHeatObjective n a < C_Delta n` whenever `a ≠ linRoot n`. -/
theorem linHeatObjective_lt_C_Delta_of_ne {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : 0 < a) (hne : a ≠ linRoot n) :
    linHeatObjective n a < C_Delta n := by
  let p : ℝ := (n : ℝ) / 2
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hG_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp_pos
  have hrho_pos : 0 < linRho n := linRho_pos hn
  have hr_pos : 0 < linRoot n := linRoot_pos hn
  have hcont_all : ContinuousOn (linHeatObjective n) (Ioi 0) :=
    fun w hw => (hasDerivAt_linHeatObjectiveRho_a hn hrho_pos hw).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (linHeatObjective n) (Icc a (linRoot n)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a (linRoot n))
        (hcont_all.mono (fun w hw => lt_of_lt_of_le ha hw.1))
      intro w hw
      rw [interior_Icc] at hw
      have hw_pos : 0 < w := lt_trans ha hw.1
      unfold linHeatObjective
      rw [(hasDerivAt_linHeatObjectiveRho_a hn hrho_pos hw_pos).deriv]
      have hgap_neg : linRootGapRho n (linRho n) w < 0 :=
        (linRootGap_lt_zero_iff hn hw_pos).mpr hw.2
      have hneg_pos : 0 < -linRootGapRho n (linRho n) w := neg_pos.mpr hgap_neg
      have hr1 : 0 < (linRho n) ^ p := Real.rpow_pos_of_pos hrho_pos _
      have hr2 : 0 < w ^ (p - 1) := Real.rpow_pos_of_pos hw_pos _
      positivity
    exact hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  · have hanti : StrictAntiOn (linHeatObjective n) (Icc (linRoot n) a) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc (linRoot n) a)
        (hcont_all.mono (fun w hw => lt_of_lt_of_le hr_pos hw.1))
      intro w hw
      rw [interior_Icc] at hw
      have hw_pos : 0 < w := lt_trans hr_pos hw.1
      unfold linHeatObjective
      rw [(hasDerivAt_linHeatObjectiveRho_a hn hrho_pos hw_pos).deriv]
      have hgap_pos : 0 < linRootGapRho n (linRho n) w :=
        (linRootGap_pos_iff hn hw_pos).mpr hw.1
      have hr1 : 0 < (linRho n) ^ p := Real.rpow_pos_of_pos hrho_pos _
      have hr2 : 0 < w ^ (p - 1) := Real.rpow_pos_of_pos hw_pos _
      have hexp : 0 < rexp (-w) := Real.exp_pos _
      have hprod_pos : 0 < (Real.Gamma p)⁻¹ * ((linRho n) ^ p * w ^ (p - 1) * rexp (-w)) := by
        positivity
      nlinarith
    exact hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt

theorem linHeatObjective_le_C_Delta {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    linHeatObjective n a ≤ C_Delta n := by
  rcases eq_or_ne a (linRoot n) with rfl | hne
  · exact le_rfl
  · exact (linHeatObjective_lt_C_Delta_of_ne hn ha hne).le

/-- Variational supremum identity `C_Delta n = ⨆ a : {a : ℝ // 0 < a}, linHeatObjective n a`
for every `n ≥ 1`. -/
theorem C_Delta_eq_iSup {n : ℕ} (hn : 1 ≤ n) :
    C_Delta n = ⨆ a : {a : ℝ // 0 < a}, linHeatObjective n a.1 := by
  have hne : Nonempty {a : ℝ // 0 < a} := ⟨⟨linRoot n, linRoot_pos hn⟩⟩
  apply le_antisymm
  · exact le_ciSup (f := fun a : {a : ℝ // 0 < a} => linHeatObjective n a.1)
      ⟨C_Delta n, by rintro _ ⟨a, rfl⟩; exact linHeatObjective_le_C_Delta hn a.2⟩
      ⟨linRoot n, linRoot_pos hn⟩
  · exact @ciSup_le ℝ {a : ℝ // 0 < a} _ hne (fun a => linHeatObjective n a.1) (C_Delta n)
      (fun a => linHeatObjective_le_C_Delta hn a.2)

/-! ## 3. Radial Majorant Representation & Strict Monotonicity of `C_Delta` -/

private lemma gamma_half : Real.Gamma (1 / 2 : ℝ) = Real.sqrt π := by
  have h := Real.Gamma_mul_Gamma_add_half (1 / 2 : ℝ)
  norm_num [Real.Gamma_one] at h
  exact h

private lemma lintegral_Ioi_add_left (f : ℝ → ℝ≥0∞) (z : ℝ) :
    (∫⁻ u in Ioi (0 : ℝ), f (z + u)) = ∫⁻ w in Ioi z, f w := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have hcongr : (fun u => (Ioi (0 : ℝ)).indicator (fun u => f (z + u)) u) =
      fun u => (Ioi z).indicator f (z + u) := by
    ext u
    by_cases hu : u ∈ Ioi (0 : ℝ) <;> by_cases hzu : z + u ∈ Ioi z <;>
      simp only [Set.indicator_apply, hu, hzu, ↓reduceIte]
    · exfalso; rw [mem_Ioi] at hu hzu; linarith
    · exfalso; rw [mem_Ioi] at hu hzu; linarith
  rw [hcongr, lintegral_add_left_eq_self (fun w => (Ioi z).indicator f w) z]

private lemma lintegral_Ioc_add_right (f : ℝ → ℝ≥0∞) (z₁ z₂ u : ℝ) :
    (∫⁻ w in Ioc z₁ z₂, f (w + u)) = ∫⁻ x in Ioc (z₁ + u) (z₂ + u), f x := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  have hcongr : (fun w => (Ioc z₁ z₂).indicator (fun w => f (w + u)) w) =
      fun w => (Ioc (z₁ + u) (z₂ + u)).indicator f (w + u) := by
    ext w
    by_cases hw : w ∈ Ioc z₁ z₂ <;> by_cases hwu : w + u ∈ Ioc (z₁ + u) (z₂ + u) <;>
      simp only [Set.indicator_apply, hw, hwu, ↓reduceIte]
    · exfalso; rw [mem_Ioc] at hw hwu; exact hwu ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · exfalso; rw [mem_Ioc] at hw hwu; exact hw ⟨by linarith [hwu.1], by linarith [hwu.2]⟩
  rw [hcongr, lintegral_add_right_eq_self (fun x => (Ioc (z₁ + u) (z₂ + u)).indicator f x) u]

private lemma lintegral_mul_left_real {f : ℝ → ℝ≥0∞} (hf : Measurable f) {w : ℝ} (hw : 0 < w) :
    (∫⁻ x : ℝ, f x) = ENNReal.ofReal w * ∫⁻ v : ℝ, f (w * v) := by
  have hmap := Measure.map_addHaar_smul (volume : Measure ℝ) hw.ne'
  rw [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hw)] at hmap
  have hl := lintegral_map hf (measurable_const_mul w) (μ := (volume : Measure ℝ))
  change (∫⁻ x, f x ∂Measure.map (w • ·) (volume : Measure ℝ)) = ∫⁻ v, f (w * v) at hl
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hl
  calc (∫⁻ x : ℝ, f x)
      = ENNReal.ofReal w * (ENNReal.ofReal w⁻¹ * ∫⁻ x : ℝ, f x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hw.le, mul_inv_cancel₀ hw.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal w * ∫⁻ v : ℝ, f (w * v) := by rw [hl]

private lemma lintegral_Ioo_mul_left {g : ℝ → ℝ≥0∞} (hg : Measurable g) {w : ℝ} (hw : 0 < w) :
    (∫⁻ z in Ioo 0 w, g z) = ENNReal.ofReal w * ∫⁻ v in Ioo (0 : ℝ) 1, g (w * v) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    lintegral_mul_left_real (hg.indicator measurableSet_Ioo) hw]
  congr 2
  ext v
  by_cases h1 : w * v ∈ Ioo 0 w <;> by_cases h2 : v ∈ Ioo (0 : ℝ) 1 <;>
    simp only [Set.indicator_apply, h1, h2, ↓reduceIte]
  · exfalso
    rw [mem_Ioo] at h1 h2
    exact h2 ⟨(mul_pos_iff_of_pos_left hw).mp h1.1, (mul_lt_iff_lt_one_right hw).mp h1.2⟩
  · exfalso
    rw [mem_Ioo] at h1 h2
    exact h1 ⟨mul_pos hw h2.1, (mul_lt_iff_lt_one_right hw).mpr h2.2⟩

private lemma lintegral_Ioi_mul_left {g : ℝ → ℝ≥0∞} (hg : Measurable g) {w : ℝ} (hw : 0 < w) :
    (∫⁻ u in Ioi (0 : ℝ), g u) = ENNReal.ofReal w * ∫⁻ v in Ioi (0 : ℝ), g (w * v) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    lintegral_mul_left_real (hg.indicator measurableSet_Ioi) hw]
  congr 2
  ext v
  by_cases h1 : w * v ∈ Ioi (0 : ℝ) <;> by_cases h2 : v ∈ Ioi (0 : ℝ) <;>
    simp only [Set.indicator_apply, h1, h2, ↓reduceIte]
  · exfalso; rw [mem_Ioi] at h1 h2; exact h2 ((mul_pos_iff_of_pos_left hw).mp h1)
  · exfalso; rw [mem_Ioi] at h1 h2; exact h1 (mul_pos hw h2)

private lemma lintegral_Ioo_rpow_sub_one {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    (∫⁻ w in Ioo 0 u, ENNReal.ofReal (w ^ (p - 1))) = ENNReal.ofReal (u ^ p / p) := by
  have hp_re : 0 < Complex.re (p : ℂ) := by simp [hp]
  have h1_re : 0 < Complex.re (1 : ℂ) := by simp
  have hconv := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (Complex.betaIntegral_convergent (u := (p : ℂ)) (v := 1) hp_re h1_re)
  have hre_int : IntegrableOn (fun v : ℝ => v ^ (p - 1)) (Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hconv)
      (fun v hv => ?_) measurableSet_Ioo
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    have hexp : (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [sub_self, Complex.cpow_zero, mul_one, hexp, ← Complex.ofReal_cpow hv.1.le,
      Complex.ofReal_re]
  have heval01 : (∫ v in Ioo (0 : ℝ) 1, v ^ (p - 1)) = 1 / p := by
    have hbeta := Complex.betaIntegral_eval_one_right (u := (p : ℂ)) hp_re
    unfold Complex.betaIntegral at hbeta
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hbeta
    have hre := congrArg Complex.re hbeta
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hconv] at hre
    have hcongr : EqOn (fun v : ℝ => Complex.reCLM ((v : ℂ) ^ ((p : ℂ) - 1) *
        (1 - (v : ℂ)) ^ ((1 : ℂ) - 1))) (fun v : ℝ => v ^ (p - 1)) (Ioo (0 : ℝ) 1) := by
      intro v hv
      dsimp only [Complex.reCLM_apply]
      have hexp : (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [sub_self, Complex.cpow_zero, mul_one, hexp, ← Complex.ofReal_cpow hv.1.le,
        Complex.ofReal_re]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr] at hre
    have hrhs : Complex.re (1 / (p : ℂ)) = 1 / p := by
      rw [show (1 / (p : ℂ)) = ((1 / p : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rwa [hrhs] at hre
  have hlin01 : (∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (p - 1))) =
      ENNReal.ofReal (1 / p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hre_int, heval01]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (Real.rpow_pos_of_pos hv.1 _).le
  have hmeas : Measurable (fun w : ℝ => ENNReal.ofReal (w ^ (p - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))
  rw [lintegral_Ioo_mul_left hmeas hu]
  have hcongr_v : EqOn (fun v : ℝ => ENNReal.ofReal ((u * v) ^ (p - 1)))
      (fun v : ℝ => ENNReal.ofReal (u ^ (p - 1)) * ENNReal.ofReal (v ^ (p - 1))) (Ioo (0 : ℝ) 1) := by
    intro v hv
    dsimp only
    rw [mul_rpow hu.le hv.1.le, ENNReal.ofReal_mul (Real.rpow_pos_of_pos hu _).le]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_v, lintegral_const_mul _ hmeas,
    hlin01, ← mul_assoc, ← ENNReal.ofReal_mul hu.le,
    ← Real.rpow_one_add' hu.le (by linarith), show 1 + (p - 1) = p by ring,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hu _).le, mul_one_div]

private lemma lintegral_Ioo_rpow_mul_sub_rpow_neg_half {p : ℝ} (hp : 0 < p) :
    (∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (p - 1) * (1 - v) ^ (-(1 / 2 : ℝ)))) =
      ENNReal.ofReal (Real.Gamma p * Real.sqrt π / Real.Gamma (p + 1 / 2)) := by
  let s : ℂ := (p : ℂ)
  let t : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hs : 0 < Complex.re s := by simp [s, hp]
  have ht : 0 < Complex.re t := by simp [t]
  have hconv := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (Complex.betaIntegral_convergent (u := s) (v := t) hs ht)
  have hpt : EqOn (fun v : ℝ => Complex.reCLM ((v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (t - 1)))
      (fun v : ℝ => v ^ (p - 1) * (1 - v) ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
    intro v hv
    dsimp only [Complex.reCLM_apply]
    have hc1 : (v : ℂ) ^ (s - 1) = ((v ^ (p - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hv.1.le]
      congr 1
      dsimp [s]; push_cast; rfl
    have h1v_pos : 0 ≤ 1 - v := sub_nonneg.mpr hv.2.le
    have hc2 : (1 - (v : ℂ)) ^ (t - 1) = (((1 - v) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow h1v_pos]
      congr 1
      · push_cast; rfl
      · dsimp [t]; push_cast; norm_num
    rw [hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre_int : IntegrableOn (fun v : ℝ => v ^ (p - 1) * (1 - v) ^ (-(1 / 2 : ℝ)))
      (Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hconv) hpt measurableSet_Ioo
  have hbeta_eq : Complex.re (Complex.betaIntegral s t) =
      Real.Gamma p * Real.sqrt π / Real.Gamma (p + 1 / 2) := by
    have hgm := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
    have hst : s + t = ((p + 1 / 2 : ℝ) : ℂ) := by dsimp [s, t]; push_cast; rfl
    rw [hst, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hgm
    have hG_pos : 0 < Real.Gamma (p + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hG_ne : ((Real.Gamma (p + 1 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG_pos.ne'
    have hsol : Complex.betaIntegral s t =
        ((Real.Gamma p * Real.Gamma (1 / 2 : ℝ) / Real.Gamma (p + 1 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, eq_div_iff hG_ne, mul_comm, ← hgm]
    rw [hsol, Complex.ofReal_re, gamma_half]
  have hint_eq : (∫ v in Ioo (0 : ℝ) 1, v ^ (p - 1) * (1 - v) ^ (-(1 / 2 : ℝ))) =
      Real.Gamma p * Real.sqrt π / Real.Gamma (p + 1 / 2) := by
    rw [← hbeta_eq]
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hconv,
      setIntegral_congr_fun measurableSet_Ioo hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hre_int, hint_eq]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact mul_nonneg (Real.rpow_pos_of_pos hv.1 _).le
    (Real.rpow_pos_of_pos (sub_pos.mpr hv.2) _).le

private lemma lintegral_Ioi_exp_add_mul_rpow_neg_half (z : ℝ) :
    ENNReal.ofReal ((Real.sqrt π)⁻¹) *
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-(z + u)) * u ^ (-(1 / 2 : ℝ)))) =
      ENNReal.ofReal (rexp (-z)) := by
  have hcongr : EqOn (fun u : ℝ => ENNReal.ofReal (rexp (-(z + u)) * u ^ (-(1 / 2 : ℝ))))
      (fun u : ℝ => ENNReal.ofReal (rexp (-z)) * ENNReal.ofReal (u ^ ((1 / 2 : ℝ) - 1) * rexp (-u)))
      (Ioi (0 : ℝ)) := by
    intro u _
    dsimp only
    have hrew : rexp (-(z + u)) * u ^ (-(1 / 2 : ℝ)) =
        rexp (-z) * (u ^ ((1 / 2 : ℝ) - 1) * rexp (-u)) := by
      rw [neg_add, Real.exp_add]
      have : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [this]
      ring
    rw [hrew, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hmeas_g : Measurable (fun u : ℝ => ENNReal.ofReal (u ^ ((1 / 2 : ℝ) - 1) * rexp (-u))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const ((1 / 2 : ℝ) - 1)).mul (Real.measurable_exp.comp measurable_neg))
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul _ hmeas_g]
  have hint := integrableOn_rpow_mul_exp_neg_Ioi (p := (1 / 2 : ℝ)) (by norm_num)
  have hlin : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((1 / 2 : ℝ) - 1) * rexp (-u))) =
      ENNReal.ofReal (Real.sqrt π) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      rw [← gamma_half, Real.Gamma_eq_integral (by norm_num)]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.rpow_pos_of_pos hu _).le (Real.exp_pos _).le
  rw [hlin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma linRho_rpow_half {m : ℕ} (hm : 1 ≤ m) :
    (linRho m) ^ ((m : ℝ) / 2) = ((m : ℝ) / 2) * linRho m := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [linRho_two]
    norm_num
  · have hpos : 0 < linRho m := linRho_pos hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := linRho_rpow_one_sub_half hm hm2
    calc (linRho m) ^ ((m : ℝ) / 2)
        = (linRho m) ^ ((1 : ℝ) + (-(1 - (m : ℝ) / 2))) := by congr 1; ring
      _ = linRho m * ((linRho m) ^ (1 - (m : ℝ) / 2))⁻¹ := by
          rw [Real.rpow_add hpos, Real.rpow_one, Real.rpow_neg hpos.le]
      _ = ((m : ℝ) / 2) * linRho m := by
          rw [h1]
          field_simp [hm_pos.ne']

private lemma linOuterJoin_rpow_half_identity {m : ℕ} (hm : 1 ≤ m) :
    (2 * linRoot m / (m : ℝ)) * (linOuterJoin m) ^ ((m : ℝ) / 2) =
      linOuterJoin m * (linRoot m) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  unfold linOuterJoin
  rw [mul_rpow (linRho_pos hm).le (linRoot_pos hm).le, linRho_rpow_half hm]
  field_simp [hm_pos.ne']

/-- Inner fundamental-solution majorant profile of Yongxi Lin (2026), §4.5, pp. 10–11,
as a function of `w = |x|^2` (`w > 0`). -/
noncomputable def linMajorantInner (m : ℕ) (w : ℝ) : ℝ :=
  if m = 2 then
    rexp (-linRoot 2) * (1 - linRoot 2 * Real.log (w / linRoot 2))
  else
    rexp (-linRoot m) *
      (1 + 2 * linRoot m / ((m : ℝ) - 2) * ((w / linRoot m) ^ (1 - (m : ℝ) / 2) - 1))

/-- Full radial majorant profile `k_m(w)` (`w = |x|^2 > 0`) for `(4 π (1/4))^{m/2} h_{1/4}(x) = e^{-|x|^2}`
from Yongxi Lin (2026), §4.5, pp. 10–11. -/
noncomputable def linMajorantProfile (m : ℕ) (w : ℝ) : ℝ :=
  if w < linOuterJoin m then linMajorantInner m w else rexp (-w)

/-- Scaled radial derivative weight `H_m(w) = -w^{m/2} k_m'(w)` on `(0, ∞) \ {linOuterJoin m}`. -/
noncomputable def linMajorantFlux (m : ℕ) (w : ℝ) : ℝ :=
  if w < linOuterJoin m then (linRoot m) ^ ((m : ℝ) / 2) * rexp (-linRoot m)
  else w ^ ((m : ℝ) / 2) * rexp (-w)

private lemma measurable_linMajorantInner (m : ℕ) : Measurable (linMajorantInner m) := by
  unfold linMajorantInner
  split_ifs
  · exact measurable_const.mul (measurable_const.sub
      (measurable_const.mul (Real.measurable_log.comp (measurable_id.div_const (linRoot 2)))))
  · exact measurable_const.mul (measurable_const.add
      (measurable_const.mul
        (((measurable_id.div_const (linRoot m)).pow_const (1 - (m : ℝ) / 2)).sub
          (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)))))

private lemma measurable_linMajorantProfile (m : ℕ) : Measurable (linMajorantProfile m) :=
  Measurable.ite measurableSet_Iio (measurable_linMajorantInner m)
    (Real.measurable_exp.comp measurable_neg)

private lemma measurable_linMajorantFlux (m : ℕ) : Measurable (linMajorantFlux m) :=
  Measurable.ite measurableSet_Iio measurable_const
    ((measurable_id.pow_const ((m : ℝ) / 2)).mul (Real.measurable_exp.comp measurable_neg))

private lemma linMajorantInner_at_root {m : ℕ} (hm : 1 ≤ m) :
    linMajorantInner m (linRoot m) = rexp (-linRoot m) := by
  have ha_pos : 0 < linRoot m := linRoot_pos hm
  unfold linMajorantInner
  split_ifs with hm2
  · subst hm2
    rw [div_self ha_pos.ne', Real.log_one, mul_zero, sub_zero, mul_one]
  · rw [div_self ha_pos.ne', Real.one_rpow, sub_self, mul_zero, add_zero, mul_one]

private lemma linMajorantInner_at_outerJoin {m : ℕ} (hm : 1 ≤ m) :
    linMajorantInner m (linOuterJoin m) = rexp (-linOuterJoin m) := by
  have ha_pos : 0 < linRoot m := linRoot_pos hm
  have hdiv : linOuterJoin m / linRoot m = linRho m := by
    unfold linOuterJoin
    exact mul_div_cancel_right₀ _ ha_pos.ne'
  rw [exp_neg_linOuterJoin hm]
  unfold linMajorantInner
  split_ifs with hm2
  · subst hm2
    rw [hdiv, linRho_two, Real.log_exp]
    push_cast
    ring
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm_sub : (m : ℝ) - 2 ≠ 0 := by
      intro h
      exact hm2 (by exact_mod_cast (by linarith : (m : ℝ) = 2))
    rw [hdiv, linRho_rpow_one_sub_half hm hm2]
    field_simp [hm_pos.ne', hm_sub]
    ring

private lemma hasDerivAt_linMajorantInner {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (linMajorantInner m)
      (-(linRoot m) ^ ((m : ℝ) / 2) * rexp (-linRoot m) * w ^ (-((m : ℝ) / 2))) w := by
  have ha_pos : 0 < linRoot m := linRoot_pos hm
  have hdiv_pos : 0 < w / linRoot m := div_pos hw ha_pos
  unfold linMajorantInner
  split_ifs with hm2
  · subst hm2
    have hd_div : HasDerivAt (fun x => x / linRoot 2) (1 / linRoot 2) w :=
      (hasDerivAt_id w).div_const (linRoot 2)
    have hd_log := hd_div.log hdiv_pos.ne'
    have hd := ((hasDerivAt_const w (1 : ℝ)).sub (hd_log.const_mul (linRoot 2))).const_mul
      (rexp (-linRoot 2))
    refine hd.congr_deriv ?_
    have hp2 : ((2 : ℕ) : ℝ) / 2 = (1 : ℝ) := by norm_num
    rw [hp2, Real.rpow_one, Real.rpow_neg_one]
    field_simp [ha_pos.ne', hw.ne']
    ring
  · have hm_sub : (m : ℝ) - 2 ≠ 0 := by
      intro h
      exact hm2 (by exact_mod_cast (by linarith : (m : ℝ) = 2))
    let p : ℝ := (m : ℝ) / 2
    have hd_div : HasDerivAt (fun x => x / linRoot m) (1 / linRoot m) w :=
      (hasDerivAt_id w).div_const (linRoot m)
    have hd_rpow := hd_div.rpow_const (p := 1 - p) (Or.inl hdiv_pos.ne')
    have hd := ((hasDerivAt_const w (1 : ℝ)).add
      ((hd_rpow.sub_const 1).const_mul (2 * linRoot m / ((m : ℝ) - 2)))).const_mul
      (rexp (-linRoot m))
    refine hd.congr_deriv ?_
    have h1p : (1 - p) - 1 = -p := by ring
    have hp_sub : 1 - p = -(((m : ℝ) - 2) / 2) := by dsimp [p]; ring
    rw [h1p, hp_sub, div_rpow hw.le ha_pos.le, Real.rpow_neg ha_pos.le, Real.rpow_neg hw.le]
    dsimp [p]
    field_simp [hm_sub, ha_pos.ne', (Real.rpow_pos_of_pos ha_pos ((m : ℝ) / 2)).ne',
      (Real.rpow_pos_of_pos hw ((m : ℝ) / 2)).ne']
    ring

private lemma continuousOn_linMajorantProfile {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (linMajorantProfile m) (Ioi 0) := by
  intro w hw
  rw [mem_Ioi] at hw
  apply ContinuousAt.continuousWithinAt
  have hc_in : ContinuousAt (linMajorantInner m) w :=
    (hasDerivAt_linMajorantInner hm hw).continuousAt
  have hc_out : ContinuousAt (fun x => rexp (-x)) w :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  rcases lt_trichotomy w (linOuterJoin m) with hlt | rfl | hgt
  · refine hc_in.congr (Filter.eventuallyEq_of_mem (gt_mem_nhds hlt) fun x hx => ?_)
    unfold linMajorantProfile
    split_ifs with h
    · rfl
    · exact absurd hx h
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hjoin := linMajorantInner_at_outerJoin hm
    have hval : linMajorantProfile m (linOuterJoin m) = rexp (-linOuterJoin m) := by
      unfold linMajorantProfile
      split_ifs with h
      · exact absurd h (lt_irrefl _)
      · rfl
    have hlim1 : Tendsto (fun x => ‖linMajorantInner m x - linMajorantInner m (linOuterJoin m)‖)
        (𝓝 (linOuterJoin m)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hc_in
    have hlim2 : Tendsto (fun x => ‖rexp (-x) - rexp (-linOuterJoin m)‖)
        (𝓝 (linOuterJoin m)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hc_out
    have hlim : Tendsto (fun x => ‖linMajorantInner m x - linMajorantInner m (linOuterJoin m)‖ +
        ‖rexp (-x) - rexp (-linOuterJoin m)‖) (𝓝 (linOuterJoin m)) (𝓝 0) := by
      simpa using hlim1.add hlim2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hlim
    rw [hval]
    unfold linMajorantProfile
    split_ifs
    · rw [← hjoin]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  · refine hc_out.congr (Filter.eventuallyEq_of_mem (lt_mem_nhds hgt) fun x hx => ?_)
    unfold linMajorantProfile
    split_ifs with h
    · exact absurd h (not_lt.mpr hx.le)
    · rfl

/-- Strict pointwise majorization `exp(-w) < linMajorantInner m w` across the entire punctured
collar `(0, linOuterJoin m) \ {linRoot m}` (`m ≥ 1`). -/
private lemma exp_neg_lt_linMajorantInner {m : ℕ} (hm : 1 ≤ m) {w : ℝ}
    (hw_pos : 0 < w) (hw_lt : w < linOuterJoin m) (hw_ne : w ≠ linRoot m) :
    rexp (-w) < linMajorantInner m w := by
  let a : ℝ := linRoot m
  let b : ℝ := linOuterJoin m
  let p : ℝ := (m : ℝ) / 2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have ha_pos : 0 < a := linRoot_pos hm
  have ha_lt_p : a < p := linRoot_lt_half hm
  have hp_lt_b : p < b := half_lt_linOuterJoin hm
  let G : ℝ → ℝ := fun x => linMajorantInner m x - rexp (-x)
  have hGa : G a = 0 := sub_eq_zero.mpr (linMajorantInner_at_root hm)
  have hGb : G b = 0 := sub_eq_zero.mpr (linMajorantInner_at_outerJoin hm)
  have hder_G : ∀ x : ℝ, 0 < x →
      HasDerivAt G ((x ^ p * rexp (-x) - a ^ p * rexp (-a)) * x ^ (-p)) x := by
    intro x hx
    have hd1 := hasDerivAt_linMajorantInner hm hx
    have hd2 : HasDerivAt (fun y => rexp (-y)) (-rexp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    refine (hd1.sub hd2).congr_deriv ?_
    have hcancel : x ^ p * rexp (-x) * x ^ (-p) = rexp (-x) := by
      rw [mul_right_comm, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
    calc -(a ^ p) * rexp (-a) * x ^ (-p) - -rexp (-x)
        = x ^ p * rexp (-x) * x ^ (-p) - a ^ p * rexp (-a) * x ^ (-p) := by
          rw [hcancel]; ring
      _ = (x ^ p * rexp (-x) - a ^ p * rexp (-a)) * x ^ (-p) := by ring
  have hcont_G : ContinuousOn G (Ioi 0) :=
    fun x hx => (hder_G x hx).continuousAt.continuousWithinAt
  have hGp_pos : 0 < G p := by
    have hmono : StrictMonoOn G (Icc a p) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a p)
        (hcont_G.mono fun x hx => lt_of_lt_of_le ha_pos hx.1)
      intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_trans ha_pos hx.1
      rw [(hder_G x hx_pos).deriv]
      have hpsi := strictMonoOn_rpow_mul_exp_neg hp_pos
        ⟨ha_pos, ha_lt_p.le⟩ ⟨hx_pos, hx.2.le⟩ hx.1
      have hxp : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx_pos _
      exact mul_pos (sub_pos.mpr hpsi) hxp
    have hlt := hmono (left_mem_Icc.mpr ha_lt_p.le) (right_mem_Icc.mpr ha_lt_p.le) ha_lt_p
    rwa [hGa] at hlt
  suffices hpos : 0 < G w from sub_pos.mp hpos
  rcases lt_or_gt_of_ne hw_ne with hw_lt_a | hw_gt_a
  · have hanti : StrictAntiOn G (Icc w a) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc w a)
        (hcont_G.mono fun x hx => lt_of_lt_of_le hw_pos hx.1)
      intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_trans hw_pos hx.1
      rw [(hder_G x hx_pos).deriv]
      have hpsi := strictMonoOn_rpow_mul_exp_neg hp_pos
        ⟨hx_pos, (lt_trans hx.2 ha_lt_p).le⟩ ⟨ha_pos, ha_lt_p.le⟩ hx.2
      have hxp : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx_pos _
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hpsi) hxp
    have hlt := hanti (left_mem_Icc.mpr hw_lt_a.le) (right_mem_Icc.mpr hw_lt_a.le) hw_lt_a
    rwa [hGa] at hlt
  · rcases le_or_gt w p with hw_le_p | hw_gt_p
    · have hmono : StrictMonoOn G (Icc a w) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc a w)
          (hcont_G.mono fun x hx => lt_of_lt_of_le ha_pos hx.1)
        intro x hx
        rw [interior_Icc] at hx
        have hx_pos : 0 < x := lt_trans ha_pos hx.1
        rw [(hder_G x hx_pos).deriv]
        have hpsi := strictMonoOn_rpow_mul_exp_neg hp_pos
          ⟨ha_pos, ha_lt_p.le⟩ ⟨hx_pos, le_trans hx.2.le hw_le_p⟩ hx.1
        have hxp : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx_pos _
        exact mul_pos (sub_pos.mpr hpsi) hxp
      have hlt := hmono (left_mem_Icc.mpr hw_gt_a.le) (right_mem_Icc.mpr hw_gt_a.le) hw_gt_a
      rwa [hGa] at hlt
    · rcases le_or_gt (a ^ p * rexp (-a)) (w ^ p * rexp (-w)) with hge | hlt_psi
      · have hmono : StrictMonoOn G (Icc p w) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc p w)
            (hcont_G.mono fun x hx => lt_of_lt_of_le hp_pos hx.1)
          intro x hx
          rw [interior_Icc] at hx
          have hx_pos : 0 < x := lt_trans hp_pos hx.1
          rw [(hder_G x hx_pos).deriv]
          have hpsi := strictAntiOn_rpow_mul_exp_neg hp_pos hx.1.le hw_gt_p.le hx.2
          have hxp : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx_pos _
          exact mul_pos (sub_pos.mpr (lt_of_le_of_lt hge hpsi)) hxp
        exact lt_trans hGp_pos
          (hmono (left_mem_Icc.mpr hw_gt_p.le) (right_mem_Icc.mpr hw_gt_p.le) hw_gt_p)
      · have hanti : StrictAntiOn G (Icc w b) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc w b)
            (hcont_G.mono fun x hx => lt_of_lt_of_le hw_pos hx.1)
          intro x hx
          rw [interior_Icc] at hx
          have hx_pos : 0 < x := lt_trans hw_pos hx.1
          rw [(hder_G x hx_pos).deriv]
          have hpsi := strictAntiOn_rpow_mul_exp_neg hp_pos hw_gt_p.le
            (lt_trans hw_gt_p hx.1).le hx.1
          have hxp : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx_pos _
          exact mul_neg_of_neg_of_pos (sub_neg.mpr (lt_trans hpsi hlt_psi)) hxp
        have hlt := hanti (left_mem_Icc.mpr hw_lt.le) (right_mem_Icc.mpr hw_lt.le) hw_lt
        rwa [hGb] at hlt

private lemma outerJoin_rpow_mul_exp_lt_root {m : ℕ} (hm : 1 ≤ m) :
    (linOuterJoin m) ^ ((m : ℝ) / 2) * rexp (-linOuterJoin m) <
      (linRoot m) ^ ((m : ℝ) / 2) * rexp (-linRoot m) := by
  by_contra hnot
  have hle := not_lt.mp hnot
  let a : ℝ := linRoot m
  let b : ℝ := linOuterJoin m
  let p : ℝ := (m : ℝ) / 2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt_b : p < b := half_lt_linOuterJoin hm
  have ha_lt_p : a < p := linRoot_lt_half hm
  let G : ℝ → ℝ := fun x => linMajorantInner m x - rexp (-x)
  have hGp_pos : 0 < G p :=
    sub_pos.mpr (exp_neg_lt_linMajorantInner hm hp_pos hp_lt_b ha_lt_p.ne')
  have hGb : G b = 0 := sub_eq_zero.mpr (linMajorantInner_at_outerJoin hm)
  have hder_G : ∀ x : ℝ, 0 < x →
      HasDerivAt G ((x ^ p * rexp (-x) - a ^ p * rexp (-a)) * x ^ (-p)) x := by
    intro x hx
    have hd1 := hasDerivAt_linMajorantInner hm hx
    have hd2 : HasDerivAt (fun y => rexp (-y)) (-rexp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    refine (hd1.sub hd2).congr_deriv ?_
    have hcancel : x ^ p * rexp (-x) * x ^ (-p) = rexp (-x) := by
      rw [mul_right_comm, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
    calc -(a ^ p) * rexp (-a) * x ^ (-p) - -rexp (-x)
        = x ^ p * rexp (-x) * x ^ (-p) - a ^ p * rexp (-a) * x ^ (-p) := by
          rw [hcancel]; ring
      _ = (x ^ p * rexp (-x) - a ^ p * rexp (-a)) * x ^ (-p) := by ring
  have hmono : StrictMonoOn G (Icc p b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc p b)
      (fun x hx => (hder_G x (lt_of_lt_of_le hp_pos hx.1)).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := lt_trans hp_pos hx.1
    rw [(hder_G x hx_pos).deriv]
    have hpsi := strictAntiOn_rpow_mul_exp_neg hp_pos hx.1.le hp_lt_b.le hx.2
    have hxp : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx_pos _
    exact mul_pos (sub_pos.mpr (lt_of_le_of_lt hle hpsi)) hxp
  have hlt := hmono (left_mem_Icc.mpr hp_lt_b.le) (right_mem_Icc.mpr hp_lt_b.le) hp_lt_b
  linarith

theorem exp_neg_le_linMajorantProfile {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w) :
    rexp (-w) ≤ linMajorantProfile m w := by
  unfold linMajorantProfile
  split_ifs with hlt
  · rcases eq_or_ne w (linRoot m) with rfl | hne
    · exact (linMajorantInner_at_root hm).symm.le
    · exact (exp_neg_lt_linMajorantInner hm hw hlt hne).le
  · exact le_rfl

theorem exp_neg_lt_linMajorantProfile {m : ℕ} (hm : 1 ≤ m) {w : ℝ}
    (hw_pos : 0 < w) (hw_lt : w < linOuterJoin m) (hw_ne : w ≠ linRoot m) :
    rexp (-w) < linMajorantProfile m w := by
  unfold linMajorantProfile
  simp only [hw_lt, ↓reduceIte]
  exact exp_neg_lt_linMajorantInner hm hw_pos hw_lt hw_ne

/-- Pointwise radial majorization of the Euclidean heat kernel `h_{1/4}(y)` (`y ≠ 0`) by
Yongxi Lin's partial-balayage profile (`Lin 2026, §4.5, pp. 10–11`). -/
theorem heatKernel_quarter_le_linMajorant {m : ℕ} (hm : 1 ≤ m)
    (y : EuclideanSpace ℝ (Fin m)) (hy : y ≠ 0) :
    heatKernel m (1 / 4) y ≤ (π : ℝ) ^ (-((m : ℝ) / 2)) * linMajorantProfile m (‖y‖ ^ 2) := by
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  unfold heatKernel
  have h4 : (4 : ℝ) * π * (1 / 4 : ℝ) = π := by ring
  have harg : -‖y‖ ^ 2 / (4 * (1 / 4 : ℝ)) = -(‖y‖ ^ 2) := by ring
  rw [h4, harg]
  exact mul_le_mul_of_nonneg_left (exp_neg_le_linMajorantProfile hm hy_pos)
    (Real.rpow_pos_of_pos Real.pi_pos _).le

private lemma linMajorantFlux_pos {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w) :
    0 < linMajorantFlux m w := by
  unfold linMajorantFlux
  split_ifs
  · exact mul_pos (Real.rpow_pos_of_pos (linRoot_pos hm) _) (Real.exp_pos _)
  · exact mul_pos (Real.rpow_pos_of_pos hw _) (Real.exp_pos _)

private lemma antitoneOn_linMajorantFlux {m : ℕ} (hm : 1 ≤ m) :
    AntitoneOn (linMajorantFlux m) (Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hle
  rw [mem_Ioi] at hw₁ hw₂
  let p : ℝ := (m : ℝ) / 2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt_b : p < linOuterJoin m := half_lt_linOuterJoin hm
  have hanti_tail := (strictAntiOn_rpow_mul_exp_neg hp_pos).antitoneOn
  unfold linMajorantFlux
  by_cases h1 : w₁ < linOuterJoin m <;> by_cases h2 : w₂ < linOuterJoin m <;>
    simp only [h1, h2, ↓reduceIte]
  · exact le_rfl
  · have hb_le_w2 : linOuterJoin m ≤ w₂ := not_lt.mp h2
    have htail_le : w₂ ^ p * rexp (-w₂) ≤ (linOuterJoin m) ^ p * rexp (-linOuterJoin m) :=
      hanti_tail hp_lt_b.le (le_trans hp_lt_b.le hb_le_w2) hb_le_w2
    exact le_trans htail_le (outerJoin_rpow_mul_exp_lt_root hm).le
  · exact absurd (lt_of_le_of_lt hle h2) h1
  · have hb_le_w1 : linOuterJoin m ≤ w₁ := not_lt.mp h1
    exact hanti_tail (le_trans hp_lt_b.le hb_le_w1)
      (le_trans hp_lt_b.le (le_trans hb_le_w1 hle)) hle

private lemma integral_Ioc_linMajorantFlux {m : ℕ} (hm : 1 ≤ m) {z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hz : z₁ ≤ z₂) :
    (∫ w in Ioc z₁ z₂, linMajorantFlux m w * w ^ (-((m : ℝ) / 2))) =
      linMajorantProfile m z₁ - linMajorantProfile m z₂ := by
  let p : ℝ := (m : ℝ) / 2
  let b : ℝ := linOuterJoin m
  have hb_inner : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ ≤ u₂ → u₂ ≤ b →
      (∫ w in Ioc u₁ u₂, linMajorantFlux m w * w ^ (-p)) =
        linMajorantProfile m u₁ - linMajorantProfile m u₂ := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂b
    have hprof_eq : ∀ u : ℝ, u ≤ b → linMajorantProfile m u = linMajorantInner m u := by
      intro u hub
      unfold linMajorantProfile
      split_ifs with hlt
      · rfl
      · have hub_eq : u = b := le_antisymm hub (not_lt.mp hlt)
        rw [hub_eq, linMajorantInner_at_outerJoin hm]
    rw [hprof_eq u₁ (le_trans hu₁₂ hu₂b), hprof_eq u₂ hu₂b]
    have hcont_f : ContinuousOn (fun w => -linMajorantInner m w) (Icc u₁ u₂) :=
      fun w hw => (hasDerivAt_linMajorantInner hm (lt_of_lt_of_le hu₁ hw.1)).neg.continuousAt.continuousWithinAt
    have hder_f : ∀ w ∈ Ioo u₁ u₂,
        HasDerivAt (fun x => -linMajorantInner m x)
          ((linRoot m) ^ p * rexp (-linRoot m) * w ^ (-p)) w := by
      intro w hw
      refine (hasDerivAt_linMajorantInner hm (lt_trans hu₁ hw.1)).neg.congr_deriv ?_
      dsimp [p]; ring
    have hint_f : IntervalIntegrable
        (fun w => (linRoot m) ^ p * rexp (-linRoot m) * w ^ (-p)) volume u₁ u₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu₁₂]
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le hu₁ hw.1
      exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hw_pos.ne')) |>.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu₁₂ hcont_f hder_f hint_f
    rw [intervalIntegral.integral_of_le hu₁₂, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hftc
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hcongr : EqOn (fun w => linMajorantFlux m w * w ^ (-p))
        (fun w => (linRoot m) ^ p * rexp (-linRoot m) * w ^ (-p)) (Ioo u₁ u₂) := by
      intro w hw
      have hwb : w < b := lt_of_lt_of_le hw.2 hu₂b
      dsimp only [linMajorantFlux, p]
      split_ifs with h
      · rfl
      · exact absurd hwb h
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, hftc]
    ring
  have hb_outer : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → b ≤ u₁ → u₁ ≤ u₂ →
      (∫ w in Ioc u₁ u₂, linMajorantFlux m w * w ^ (-p)) =
        linMajorantProfile m u₁ - linMajorantProfile m u₂ := by
    intro u₁ u₂ hu₁ hbu₁ hu₁₂
    have hprof1 : linMajorantProfile m u₁ = rexp (-u₁) := by
      unfold linMajorantProfile
      split_ifs with h
      · exact absurd h (not_lt.mpr hbu₁)
      · rfl
    have hprof2 : linMajorantProfile m u₂ = rexp (-u₂) := by
      unfold linMajorantProfile
      split_ifs with h
      · exact absurd h (not_lt.mpr (le_trans hbu₁ hu₁₂))
      · rfl
    rw [hprof1, hprof2]
    have hcont_f : ContinuousOn (fun w => -rexp (-w)) (Icc u₁ u₂) :=
      ((Real.continuous_exp.comp continuous_neg).neg).continuousOn
    have hder_f : ∀ w ∈ Ioo u₁ u₂, HasDerivAt (fun x => -rexp (-x)) (rexp (-w)) w := by
      intro w _
      have hd : HasDerivAt (fun x => rexp (-x)) (-rexp (-w)) w := by
        simpa using (hasDerivAt_id w).neg.exp
      exact hd.neg.congr_deriv (by ring)
    have hint_f : IntervalIntegrable (fun w => rexp (-w)) volume u₁ u₂ :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable u₁ u₂
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu₁₂ hcont_f hder_f hint_f
    rw [intervalIntegral.integral_of_le hu₁₂] at hftc
    have hcongr : EqOn (fun w => linMajorantFlux m w * w ^ (-p))
        (fun w => rexp (-w)) (Ioc u₁ u₂) := by
      intro w hw
      have hw_pos : 0 < w := lt_trans hu₁ hw.1
      have hnot : ¬ w < b := not_lt.mpr (le_trans hbu₁ hw.1.le)
      dsimp only [linMajorantFlux, p]
      split_ifs with h
      · exact absurd h hnot
      · rw [mul_right_comm, ← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, hftc]
    ring
  rcases le_or_gt z₂ b with hz₂b | hbz₂
  · exact hb_inner hz₁ hz hz₂b
  · rcases le_or_gt b z₁ with hbz₁ | hz₁b
    · exact hb_outer hz₁ hbz₁ hz
    · have hb_pos : 0 < b := lt_trans hz₁ hz₁b
      have hint_on : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ ≤ u₂ →
          IntegrableOn (fun w => linMajorantFlux m w * w ^ (-p)) (Ioc u₁ u₂) volume := by
        intro u₁ u₂ hu₁ hu₁₂
        have hc : IntegrableOn (fun w : ℝ => linMajorantFlux m u₁ * w ^ (-p)) (Ioc u₁ u₂) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hu₁₂]
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hu₁₂]
          intro w hw
          have hw_pos : 0 < w := lt_of_lt_of_le hu₁ hw.1
          exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hw_pos.ne'))
            |>.continuousWithinAt
        refine hc.mono' (((measurable_linMajorantFlux m).mul
            (measurable_id.pow_const (-p))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        have hw_pos : 0 < w := lt_trans hu₁ hw.1
        have hnonneg : 0 ≤ linMajorantFlux m w * w ^ (-p) :=
          mul_nonneg (linMajorantFlux_pos hm hw_pos).le (Real.rpow_pos_of_pos hw_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact mul_le_mul_of_nonneg_right
          (antitoneOn_linMajorantFlux hm hu₁ hw_pos hw.1.le)
          (Real.rpow_pos_of_pos hw_pos _).le
      rw [← Ioc_union_Ioc_eq_Ioc hz₁b.le hbz₂.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_on hz₁ hz₁b.le) (hint_on hb_pos hbz₂.le),
        hb_inner hz₁ hz₁b.le le_rfl, hb_outer hb_pos le_rfl hbz₂.le]
      ring

private lemma ofReal_linMajorantProfile_add_lintegral {m : ℕ} (hm : 1 ≤ m) {z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hz : z₁ ≤ z₂) :
    ENNReal.ofReal (linMajorantProfile m z₂) +
      (∫⁻ w in Ioc z₁ z₂, ENNReal.ofReal (linMajorantFlux m w * w ^ (-((m : ℝ) / 2)))) =
      ENNReal.ofReal (linMajorantProfile m z₁) := by
  let p : ℝ := (m : ℝ) / 2
  have hint : IntegrableOn (fun w => linMajorantFlux m w * w ^ (-p)) (Ioc z₁ z₂) volume := by
    have hc : IntegrableOn (fun w : ℝ => linMajorantFlux m z₁ * w ^ (-p)) (Ioc z₁ z₂) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hz]
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hz]
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le hz₁ hw.1
      exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hw_pos.ne'))
        |>.continuousWithinAt
    refine hc.mono' (((measurable_linMajorantFlux m).mul
        (measurable_id.pow_const (-p))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hw_pos : 0 < w := lt_trans hz₁ hw.1
    have hnonneg : 0 ≤ linMajorantFlux m w * w ^ (-p) :=
      mul_nonneg (linMajorantFlux_pos hm hw_pos).le (Real.rpow_pos_of_pos hw_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right
      (antitoneOn_linMajorantFlux hm hz₁ hw_pos hw.1.le)
      (Real.rpow_pos_of_pos hw_pos _).le
  have hnonneg_ae : ∀ᵐ w ∂(volume.restrict (Ioc z₁ z₂)),
      0 ≤ linMajorantFlux m w * w ^ (-p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hw_pos : 0 < w := lt_trans hz₁ hw.1
    exact mul_nonneg (linMajorantFlux_pos hm hw_pos).le (Real.rpow_pos_of_pos hw_pos _).le
  have hlin_eq := (ofReal_integral_eq_lintegral_ofReal hint hnonneg_ae).symm.trans
    (congrArg ENNReal.ofReal (integral_Ioc_linMajorantFlux hm hz₁ hz))
  have hint_nonneg : 0 ≤ linMajorantProfile m z₁ - linMajorantProfile m z₂ := by
    rw [← integral_Ioc_linMajorantFlux hm hz₁ hz]
    exact integral_nonneg_of_ae hnonneg_ae
  have hk2_pos : 0 < linMajorantProfile m z₂ :=
    lt_of_lt_of_le (Real.exp_pos _) (exp_neg_le_linMajorantProfile hm (lt_of_lt_of_le hz₁ hz))
  rw [hlin_eq, ← ENNReal.ofReal_add hk2_pos.le hint_nonneg]
  congr 1
  linarith

/-- Radial integral identity for `linMajorantProfile m`:
`∫_0^∞ k_m(w) w^{m/2 - 1} dw = Γ(m/2) * C_Delta m` (`m ≥ 1`). -/
theorem lintegral_linMajorantProfile_eq {m : ℕ} (hm : 1 ≤ m) :
    (∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (linMajorantProfile m w * w ^ ((m : ℝ) / 2 - 1))) =
      ENNReal.ofReal (Real.Gamma ((m : ℝ) / 2) * C_Delta m) := by
  let p : ℝ := (m : ℝ) / 2
  let a : ℝ := linRoot m
  let b : ℝ := linOuterJoin m
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have ha_pos : 0 < a := linRoot_pos hm
  have hb_pos : 0 < b := lt_trans hp_pos (half_lt_linOuterJoin hm)
  have hunion : Ioc 0 b ∪ Ioi b = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hb_pos.le
  rw [← hunion, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := b))]
  -- Outer tail on `(b, ∞)`:
  have h_outer : (∫⁻ w in Ioi b, ENNReal.ofReal (linMajorantProfile m w * w ^ (p - 1))) =
      ENNReal.ofReal (∫ w in Ioi b, w ^ (p - 1) * rexp (-w)) := by
    have hcongr : EqOn (fun w => ENNReal.ofReal (linMajorantProfile m w * w ^ (p - 1)))
        (fun w => ENNReal.ofReal (w ^ (p - 1) * rexp (-w))) (Ioi b) := by
      intro w hw
      rw [mem_Ioi] at hw
      dsimp only [linMajorantProfile]
      split_ifs with h
      · exact absurd h (not_lt.mpr hw.le)
      · rw [mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_rpow_mul_exp_neg_Ioi hp_pos).mono_set (Ioi_subset_Ioi hb_pos.le))]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact mul_nonneg (Real.rpow_pos_of_pos (lt_trans hb_pos hw) _).le (Real.exp_pos _).le
  -- Inner collar on `(0, b)` via Tonelli:
  have h_inner : (∫⁻ w in Ioo 0 b, ENNReal.ofReal (linMajorantProfile m w * w ^ (p - 1))) =
      ENNReal.ofReal (2 * b ^ p * rexp (-a) / (m : ℝ)) := by
    have hcongr1 : EqOn (fun w => ENNReal.ofReal (linMajorantProfile m w * w ^ (p - 1)))
        (fun w => (ENNReal.ofReal (rexp (-b)) +
          ∫⁻ u in Ioo w b, ENNReal.ofReal (a ^ p * rexp (-a) * u ^ (-p))) *
          ENNReal.ofReal (w ^ (p - 1))) (Ioo 0 b) := by
      intro w hw
      dsimp only
      have hw_prof := ofReal_linMajorantProfile_add_lintegral hm hw.1 hw.2.le
      have hkb : linMajorantProfile m b = rexp (-b) := by
        unfold linMajorantProfile
        split_ifs with h
        · exact absurd h (lt_irrefl _)
        · rfl
      rw [hkb, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hw_prof
      have hflux_eq : EqOn (fun u => ENNReal.ofReal (linMajorantFlux m u * u ^ (-p)))
          (fun u => ENNReal.ofReal (a ^ p * rexp (-a) * u ^ (-p))) (Ioo w b) := by
        intro u hu
        dsimp only [linMajorantFlux]
        split_ifs with h
        · rfl
        · exact absurd hu.2 h
      rw [setLIntegral_congr_fun measurableSet_Ioo hflux_eq] at hw_prof
      have hk_nonneg : 0 ≤ linMajorantProfile m w :=
        le_trans (Real.exp_pos _).le (exp_neg_le_linMajorantProfile hm hw.1)
      rw [ENNReal.ofReal_mul hk_nonneg, ← hw_prof]
    have hmeas_w : Measurable (fun w : ℝ => ENNReal.ofReal (w ^ (p - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))
    have hmeas_u : Measurable (fun u : ℝ => ENNReal.ofReal (a ^ p * rexp (-a) * u ^ (-p))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-p)))
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr1]
    simp_rw [add_mul]
    have hmeas_const_w : Measurable (fun w : ℝ => ENNReal.ofReal (rexp (-b)) * ENNReal.ofReal (w ^ (p - 1))) :=
      hmeas_w.const_mul _
    rw [lintegral_add_left hmeas_const_w,
      lintegral_const_mul _ hmeas_w, lintegral_Ioo_rpow_sub_one hp_pos hb_pos]
    -- Evaluate the iterated integral over `0 < w < u < b`:
    have htonelli : (∫⁻ w in Ioo 0 b,
        (∫⁻ u in Ioo w b, ENNReal.ofReal (a ^ p * rexp (-a) * u ^ (-p))) *
          ENNReal.ofReal (w ^ (p - 1))) =
        ENNReal.ofReal (a ^ p * rexp (-a) * b / p) := by
      let K : ℝ → ℝ → ℝ≥0∞ := fun w u =>
        (Ioo w b).indicator
          (fun u => ENNReal.ofReal (a ^ p * rexp (-a) * u ^ (-p)) * ENNReal.ofReal (w ^ (p - 1))) u
      have hK_meas : Measurable (Function.uncurry K) := by
        have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < b} :=
          (isOpen_lt continuous_fst continuous_snd).measurableSet.inter
            (isOpen_lt continuous_snd (continuous_const : Continuous fun _ : ℝ × ℝ => b)).measurableSet
        have hval : Measurable (fun q : ℝ × ℝ =>
            ENNReal.ofReal (a ^ p * rexp (-a) * q.2 ^ (-p)) * ENNReal.ofReal (q.1 ^ (p - 1))) :=
          (hmeas_u.comp measurable_snd).mul (hmeas_w.comp measurable_fst)
        have heq : Function.uncurry K = {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < b}.indicator
            (fun q => ENNReal.ofReal (a ^ p * rexp (-a) * q.2 ^ (-p)) *
              ENNReal.ofReal (q.1 ^ (p - 1))) := by
          ext ⟨w, u⟩
          simp [Function.uncurry, K, Set.indicator_apply, mem_Ioo]
        rw [heq]
        exact hval.indicator hS
      have hlhs' : (∫⁻ w in Ioo 0 b,
          (∫⁻ u in Ioo w b, ENNReal.ofReal (a ^ p * rexp (-a) * u ^ (-p))) *
            ENNReal.ofReal (w ^ (p - 1))) =
          ∫⁻ w in Ioo 0 b, ∫⁻ u in Ioo 0 b, K w u := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
        dsimp only [K]
        rw [← lintegral_mul_const _ hmeas_u, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioo]
        congr 1
        ext u
        by_cases h1 : u ∈ Ioo w b <;> by_cases h2 : u ∈ Ioo 0 b <;>
          simp only [Set.indicator_apply, h1, h2, ↓reduceIte]
        · exfalso; exact h2 ⟨lt_trans hw.1 h1.1, h1.2⟩
      rw [hlhs', lintegral_lintegral_swap hK_meas.aemeasurable]
      have hrhs' : (∫⁻ u in Ioo 0 b, ∫⁻ w in Ioo 0 b, K w u) =
          ∫⁻ u in Ioo 0 b, ENNReal.ofReal (a ^ p * rexp (-a) / p) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have hKu : (∫⁻ w in Ioo 0 b, K w u) =
            ENNReal.ofReal (a ^ p * rexp (-a) * u ^ (-p)) *
              ∫⁻ w in Ioo 0 u, ENNReal.ofReal (w ^ (p - 1)) := by
          rw [← lintegral_const_mul _ hmeas_w, ← lintegral_indicator measurableSet_Ioo,
            ← lintegral_indicator measurableSet_Ioo]
          congr 1
          ext w
          by_cases h1 : w ∈ Ioo 0 b <;> by_cases h2 : u ∈ Ioo w b <;> by_cases h3 : w ∈ Ioo 0 u <;>
            simp only [K, Set.indicator_apply, h1, h2, h3, ↓reduceIte]
          · exfalso; exact h3 ⟨h1.1, h2.1⟩
          · exfalso; exact h2 ⟨h3.2, hu.2⟩
          · exfalso; exact h1 ⟨h3.1, lt_trans h3.2 hu.2⟩
          · exfalso; exact h1 ⟨h3.1, lt_trans h3.2 hu.2⟩
        have hap : 0 ≤ a ^ p * rexp (-a) * u ^ (-p) :=
          mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ha_pos _).le (Real.exp_pos _).le)
            (Real.rpow_pos_of_pos hu.1 _).le
        rw [hKu, lintegral_Ioo_rpow_sub_one hp_pos hu.1, ← ENNReal.ofReal_mul hap]
        congr 1
        have hcancel : u ^ (-p) * u ^ p = 1 := by
          rw [← Real.rpow_add hu.1, neg_add_cancel, Real.rpow_zero]
        calc a ^ p * rexp (-a) * u ^ (-p) * (u ^ p / p)
            = a ^ p * rexp (-a) * (u ^ (-p) * u ^ p) / p := by ring
          _ = a ^ p * rexp (-a) / p := by rw [hcancel, mul_one]
      have hap_div : 0 ≤ a ^ p * rexp (-a) / p :=
        div_nonneg (mul_nonneg (Real.rpow_pos_of_pos ha_pos _).le (Real.exp_pos _).le) hp_pos.le
      rw [hrhs', setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hap_div]
      congr 1
      ring
    have hbp_pos : 0 ≤ b ^ p / p := div_nonneg (Real.rpow_pos_of_pos hb_pos _).le hp_pos.le
    have hap_b_pos : 0 ≤ a ^ p * rexp (-a) * b / p :=
      div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ha_pos _).le (Real.exp_pos _).le) hb_pos.le) hp_pos.le
    rw [htonelli, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hbp_pos) hap_b_pos]
    congr 1
    have hid := linOuterJoin_rpow_half_identity hm
    have hexp_b := exp_neg_linOuterJoin hm
    dsimp [a, b, p] at hid hexp_b ⊢
    rw [hexp_b]
    calc (1 - 2 * linRoot m / (m : ℝ)) * rexp (-linRoot m) *
            ((linOuterJoin m) ^ ((m : ℝ) / 2) / ((m : ℝ) / 2)) +
          (linRoot m) ^ ((m : ℝ) / 2) * rexp (-linRoot m) * linOuterJoin m / ((m : ℝ) / 2)
        = ((linOuterJoin m) ^ ((m : ℝ) / 2) -
            (2 * linRoot m / (m : ℝ)) * (linOuterJoin m) ^ ((m : ℝ) / 2) +
            linOuterJoin m * (linRoot m) ^ ((m : ℝ) / 2)) *
            rexp (-linRoot m) / ((m : ℝ) / 2) := by ring
      _ = (linOuterJoin m) ^ ((m : ℝ) / 2) * rexp (-linRoot m) / ((m : ℝ) / 2) := by rw [hid]; ring
      _ = 2 * (linOuterJoin m) ^ ((m : ℝ) / 2) * rexp (-linRoot m) / (m : ℝ) := by field_simp [hm_pos.ne']
  rw [h_inner, h_outer]
  have ht1_nonneg : 0 ≤ 2 * b ^ p * rexp (-a) / (m : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hb_pos _).le) (Real.exp_pos _).le) hm_pos.le
  have ht2_nonneg : 0 ≤ ∫ w in Ioi b, w ^ (p - 1) * rexp (-w) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro w hw
    exact mul_nonneg (Real.rpow_pos_of_pos (lt_trans hb_pos hw) _).le (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add ht1_nonneg ht2_nonneg]
  congr 1
  unfold C_Delta linHeatObjective linHeatObjectiveRho
  dsimp [a, b, p, linOuterJoin]
  have hG_ne : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hp_pos).ne'
  field_simp [hG_ne]

private lemma lintegral_Ioc_outerJoin_weight {n : ℕ} (hn : 1 ≤ n) :
    (∫⁻ w in Ioc (linRoot n) (linOuterJoin n),
      ENNReal.ofReal (((linOuterJoin n) ^ ((n : ℝ) / 2) * w ^ (-((n : ℝ) / 2)) - 1) /
        ((n : ℝ) / 2))) =
      ENNReal.ofReal (linRoot n / ((n : ℝ) / 2)) := by
  let p : ℝ := (n : ℝ) / 2
  let a : ℝ := linRoot n
  let b : ℝ := linOuterJoin n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have ha_pos : 0 < a := linRoot_pos hn
  have hab : a < b := lt_trans (linRoot_lt_half hn) (half_lt_linOuterJoin hn)
  have hcont_g : ContinuousOn (fun w : ℝ => (b ^ p * w ^ (-p) - 1) / p) (Icc a b) := by
    intro w hw
    have hw_pos : 0 < w := lt_of_lt_of_le ha_pos hw.1
    exact (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hw_pos.ne'))).sub
      continuousAt_const).div_const p).continuousWithinAt
  have hint_g : IntegrableOn (fun w : ℝ => (b ^ p * w ^ (-p) - 1) / p) (Ioc a b) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab.le]
  have hnonneg_ae : ∀ᵐ w ∂(volume.restrict (Ioc a b)),
      0 ≤ (b ^ p * w ^ (-p) - 1) / p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hw_pos : 0 < w := lt_trans ha_pos hw.1
    apply div_nonneg _ hp_pos.le
    rw [sub_nonneg]
    have hwp : w ^ p ≤ b ^ p := Real.rpow_le_rpow hw_pos.le hw.2 hp_pos.le
    calc (1 : ℝ) = w ^ p * w ^ (-p) := by
          rw [← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ b ^ p * w ^ (-p) :=
          mul_le_mul_of_nonneg_right hwp (Real.rpow_pos_of_pos hw_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g hnonneg_ae]
  congr 1
  rw [← intervalIntegral.integral_of_le hab.le]
  by_cases hn2 : n = 2
  · subst hn2
    have hp1 : p = 1 := by dsimp [p]; norm_num
    let F : ℝ → ℝ := fun w => b * Real.log w - w
    have hcont_F : ContinuousOn F (Icc a b) := by
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le ha_pos hw.1
      exact ((continuousAt_const.mul (Real.continuousAt_log hw_pos.ne')).sub
        continuousAt_id).continuousWithinAt
    have hder_F : ∀ w ∈ Ioo a b, HasDerivAt F ((b ^ p * w ^ (-p) - 1) / p) w := by
      intro w hw
      have hw_pos : 0 < w := lt_trans ha_pos hw.1
      have hd := (((hasDerivAt_id w).log hw_pos.ne').const_mul b).sub (hasDerivAt_id w)
      refine hd.congr_deriv ?_
      simp only [id_eq]
      rw [hp1, Real.rpow_one, Real.rpow_neg_one]
      ring
    have hint_iv : IntervalIntegrable (fun w => (b ^ p * w ^ (-p) - 1) / p) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le hab.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_F hder_F hint_iv]
    dsimp [F, b, a]
    unfold linOuterJoin
    rw [linRho_two, Real.log_mul (Real.exp_pos 1).ne' ha_pos.ne', Real.log_exp]
    ring
  · have hp_ne1 : 1 - p ≠ 0 := by
      dsimp [p]
      intro h
      exact hn2 (by exact_mod_cast (by linarith : (n : ℝ) = 2))
    let F : ℝ → ℝ := fun w => (b ^ p * w ^ (1 - p) / (1 - p) - w) / p
    have hcont_F : ContinuousOn F (Icc a b) := by
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le ha_pos hw.1
      exact ((((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hw_pos.ne'))).div_const
        (1 - p)).sub continuousAt_id).div_const p).continuousWithinAt
    have hder_F : ∀ w ∈ Ioo a b, HasDerivAt F ((b ^ p * w ^ (-p) - 1) / p) w := by
      intro w hw
      have hw_pos : 0 < w := lt_trans ha_pos hw.1
      have hd_rpow := ((hasDerivAt_id w).rpow_const (p := 1 - p) (Or.inl hw_pos.ne')).const_mul
        (b ^ p)
      have hd := ((hd_rpow.div_const (1 - p)).sub (hasDerivAt_id w)).div_const p
      refine hd.congr_deriv ?_
      simp only [id_eq]
      have h1p : (1 - p) - 1 = -p := by ring
      rw [h1p]
      field_simp [hp_ne1, hp_pos.ne']
    have hint_iv : IntervalIntegrable (fun w => (b ^ p * w ^ (-p) - 1) / p) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le hab.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_F hder_F hint_iv]
    have hba : b ^ p * a ^ (1 - p) = p * b := by
      have hid := linOuterJoin_rpow_half_identity hn
      dsimp [a, b, p] at hid ⊢
      have ha1p : a * a ^ (-((n : ℝ) / 2)) = a ^ (1 - (n : ℝ) / 2) := by
        have h1n_ne : 1 + -((n : ℝ) / 2) ≠ 0 := by
          intro h; apply hp_ne1; dsimp [p]; linarith
        calc a * a ^ (-((n : ℝ) / 2))
            = a ^ (1 + -((n : ℝ) / 2)) := (Real.rpow_one_add' ha_pos.le h1n_ne).symm
          _ = a ^ (1 - (n : ℝ) / 2) := by rw [sub_eq_add_neg]
      have hmul := congrArg (fun x => x * a ^ (-((n : ℝ) / 2))) hid
      have hcancel : a ^ ((n : ℝ) / 2) * a ^ (-((n : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add ha_pos, add_neg_cancel, Real.rpow_zero]
      have hrhs : b * a ^ ((n : ℝ) / 2) * a ^ (-((n : ℝ) / 2)) = b := by
        rw [mul_assoc, hcancel, mul_one]
      have hlhs : (2 * a / (n : ℝ)) * b ^ ((n : ℝ) / 2) * a ^ (-((n : ℝ) / 2)) =
          (2 / (n : ℝ)) * (b ^ ((n : ℝ) / 2) * a ^ (1 - (n : ℝ) / 2)) := by
        rw [← ha1p]; ring
      rw [hlhs, hrhs] at hmul
      field_simp [hn_pos.ne'] at hmul ⊢
      linarith
    have hb_pos : 0 < b := lt_trans ha_pos hab
    have hb_self' : b ^ p * b ^ (1 - p) = b := by
      rw [← Real.rpow_add hb_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
    dsimp [F]
    rw [hb_self', hba]
    field_simp [hp_ne1, hp_pos.ne']
    ring

/-- **Strict One-Step Dimension Monotonicity (`Lin 2026, §4.5`):**
For every `n ≥ 1`, `C_Delta n < C_Delta (n + 1)`. -/
theorem C_Delta_lt_succ {n : ℕ} (hn : 1 ≤ n) : C_Delta n < C_Delta (n + 1) := by
  let m : ℕ := n + 1
  have hm : 1 ≤ m := by omega
  let p : ℝ := (n : ℝ) / 2
  let pm : ℝ := (m : ℝ) / 2
  let a : ℝ := linRoot n
  let b : ℝ := linOuterJoin n
  let bm : ℝ := linOuterJoin m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hpm_eq : pm = p + 1 / 2 := by dsimp [pm, p, m]; push_cast; ring
  have ha_pos : 0 < a := linRoot_pos hn
  have ha_lt_p : a < p := linRoot_lt_half hn
  have hab : a < b := lt_trans ha_lt_p (half_lt_linOuterJoin hn)
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hsp_pos : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  -- 1D slice projection of `k_m` and its derivative weight:
  let T_enn : ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((Real.sqrt π)⁻¹) *
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (linMajorantProfile m (z + u) * u ^ (-(1 / 2 : ℝ)))
  let D_enn : ℝ → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((Real.sqrt π)⁻¹) *
      ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (linMajorantFlux m (w + u) * (w + u) ^ (-pm) * u ^ (-(1 / 2 : ℝ)))
  have hT_meas : Measurable T_enn := by
    refine Measurable.const_mul ?_ _
    have hjoint : Measurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal (linMajorantProfile m (q.1 + q.2) * q.2 ^ (-(1 / 2 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_linMajorantProfile m).comp (measurable_fst.add measurable_snd)).mul
          (measurable_snd.pow_const _))
    exact hjoint.lintegral_prod_right'
  have hD_meas : Measurable D_enn := by
    refine Measurable.const_mul ?_ _
    have hjoint : Measurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal (linMajorantFlux m (q.1 + q.2) * (q.1 + q.2) ^ (-pm) *
          q.2 ^ (-(1 / 2 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_linMajorantFlux m).comp (measurable_fst.add measurable_snd)).mul
          ((measurable_fst.add measurable_snd).pow_const (-pm))).mul
          (measurable_snd.pow_const _))
    exact hjoint.lintegral_prod_right'
  have hzp_meas : Measurable (fun z : ℝ => ENNReal.ofReal (z ^ (p - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))
  -- Step A: Global Beta-Gamma projection `∫_0^∞ T_enn(z) z^{p-1} dz = Γ(p) * C_Delta m`.
  have h_global : (∫⁻ z in Ioi (0 : ℝ), T_enn z * ENNReal.ofReal (z ^ (p - 1))) =
      ENNReal.ofReal (Real.Gamma p * C_Delta m) := by
    let F : ℝ → ℝ → ℝ≥0∞ := fun z w =>
      (Ioo 0 w).indicator
        (fun z => ENNReal.ofReal (linMajorantProfile m w) *
          ENNReal.ofReal (z ^ (p - 1) * (w - z) ^ (-(1 / 2 : ℝ)))) z
    have hF_meas : Measurable (Function.uncurry F) := by
      have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} :=
        (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_fst).measurableSet.inter
          (isOpen_lt continuous_fst continuous_snd).measurableSet
      have hval : Measurable (fun q : ℝ × ℝ =>
          ENNReal.ofReal (linMajorantProfile m q.2) *
            ENNReal.ofReal (q.1 ^ (p - 1) * (q.2 - q.1) ^ (-(1 / 2 : ℝ)))) :=
        (ENNReal.measurable_ofReal.comp ((measurable_linMajorantProfile m).comp measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp
            ((measurable_fst.pow_const (p - 1)).mul
              ((measurable_snd.sub measurable_fst).pow_const (-(1 / 2 : ℝ)))))
      have heq : Function.uncurry F = {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}.indicator
          (fun q => ENNReal.ofReal (linMajorantProfile m q.2) *
            ENNReal.ofReal (q.1 ^ (p - 1) * (q.2 - q.1) ^ (-(1 / 2 : ℝ)))) := by
        ext ⟨z, w⟩
        simp [Function.uncurry, F, Set.indicator_apply, mem_Ioo]
      rw [heq]
      exact hval.indicator hS
    have h_step1 : (∫⁻ z in Ioi (0 : ℝ), T_enn z * ENNReal.ofReal (z ^ (p - 1))) =
        ENNReal.ofReal ((Real.sqrt π)⁻¹) * ∫⁻ z in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), F z w := by
      simp_rw [T_enn, mul_assoc]
      have hm_inner : Measurable (fun z : ℝ =>
          (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (linMajorantProfile m (z + u) * u ^ (-(1 / 2 : ℝ)))) *
            ENNReal.ofReal (z ^ (p - 1))) :=
        (ENNReal.measurable_ofReal.comp
          (((measurable_linMajorantProfile m).comp (measurable_fst.add measurable_snd)).mul
            (measurable_snd.pow_const (-(1 / 2 : ℝ))))).lintegral_prod_right'.mul hzp_meas
      rw [lintegral_const_mul _ hm_inner]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [mem_Ioi] at hz
      have hum : Measurable (fun u : ℝ =>
          ENNReal.ofReal (linMajorantProfile m (z + u) * u ^ (-(1 / 2 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp
          (((measurable_linMajorantProfile m).comp (measurable_const.add measurable_id)).mul
            (measurable_id.pow_const (-(1 / 2 : ℝ))))
      rw [← lintegral_mul_const _ hum]
      have htr := lintegral_Ioi_add_left
        (fun w => ENNReal.ofReal (linMajorantProfile m w * (w - z) ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (z ^ (p - 1))) z
      have hcongr_u : EqOn
          (fun u : ℝ => ENNReal.ofReal (linMajorantProfile m (z + u) * u ^ (-(1 / 2 : ℝ))) *
            ENNReal.ofReal (z ^ (p - 1)))
          (fun u : ℝ => ENNReal.ofReal (linMajorantProfile m (z + u) *
            ((z + u) - z) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (z ^ (p - 1))) (Ioi (0 : ℝ)) := by
        intro u _; simp
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_u, htr,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      congr 1
      ext w
      by_cases h1 : w ∈ Ioi z <;> by_cases h2 : w ∈ Ioi (0 : ℝ) <;> by_cases h3 : z ∈ Ioo 0 w <;>
        simp only [F, Set.indicator_apply, h1, h2, h3, ↓reduceIte]
      · rw [mem_Ioi] at h1
        have hk_nonneg : 0 ≤ linMajorantProfile m w :=
          le_trans (Real.exp_pos _).le (exp_neg_le_linMajorantProfile hm (lt_trans hz h1))
        have hu_nonneg : 0 ≤ (w - z) ^ (-(1 / 2 : ℝ)) :=
          (Real.rpow_pos_of_pos (sub_pos.mpr h1) _).le
        rw [ENNReal.ofReal_mul hk_nonneg, mul_assoc, ← ENNReal.ofReal_mul hu_nonneg,
          mul_comm (z ^ (p - 1))]
      · exfalso; rw [mem_Ioi] at h1; exact h3 ⟨hz, h1⟩
      · exfalso; rw [mem_Ioi] at h1 h2; exact h2 (lt_trans hz h1)
      · exfalso; rw [mem_Ioi] at h1 h2; exact h2 (lt_trans hz h1)
      · exfalso; exact h1 h3.2
    rw [h_step1, lintegral_lintegral_swap hF_meas.aemeasurable]
    have h_step2 : (∫⁻ w in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), F z w) =
        ENNReal.ofReal (Real.Gamma p * Real.sqrt π / Real.Gamma pm) *
          ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (linMajorantProfile m w * w ^ (pm - 1)) := by
      have hmeas_kw : Measurable (fun w : ℝ =>
          ENNReal.ofReal (linMajorantProfile m w * w ^ (pm - 1))) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_linMajorantProfile m).mul (measurable_id.pow_const (pm - 1)))
      rw [← lintegral_const_mul _ hmeas_kw]
      refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      rw [mem_Ioi] at hw
      have hgm : Measurable (fun z : ℝ =>
          ENNReal.ofReal (z ^ (p - 1) * (w - z) ^ (-(1 / 2 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_id.pow_const (p - 1)).mul
            ((measurable_const.sub measurable_id).pow_const (-(1 / 2 : ℝ))))
      have hFw : (∫⁻ z in Ioi (0 : ℝ), F z w) =
          ENNReal.ofReal (linMajorantProfile m w) *
            ∫⁻ z in Ioo 0 w, ENNReal.ofReal (z ^ (p - 1) * (w - z) ^ (-(1 / 2 : ℝ))) := by
        rw [← lintegral_const_mul _ hgm, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ioo]
        congr 1
        ext z
        by_cases h1 : z ∈ Ioi (0 : ℝ) <;> by_cases h2 : z ∈ Ioo 0 w <;>
          simp only [F, Set.indicator_apply, h1, h2, ↓reduceIte]
        · exfalso; exact h1 h2.1
      rw [hFw, lintegral_Ioo_mul_left hgm hw]
      have hscale : EqOn
          (fun v : ℝ => ENNReal.ofReal ((w * v) ^ (p - 1) * (w - w * v) ^ (-(1 / 2 : ℝ))))
          (fun v : ℝ => ENNReal.ofReal (w ^ (p - 1) * w ^ (-(1 / 2 : ℝ))) *
            ENNReal.ofReal (v ^ (p - 1) * (1 - v) ^ (-(1 / 2 : ℝ)))) (Ioo (0 : ℝ) 1) := by
        intro v hv
        dsimp only
        have h1v : 0 < 1 - v := sub_pos.mpr hv.2
        have hwv : w - w * v = w * (1 - v) := by ring
        rw [hwv, mul_rpow hw.le hv.1.le, mul_rpow hw.le h1v.le,
          show w ^ (p - 1) * v ^ (p - 1) * (w ^ (-(1 / 2 : ℝ)) * (1 - v) ^ (-(1 / 2 : ℝ))) =
            (w ^ (p - 1) * w ^ (-(1 / 2 : ℝ))) * (v ^ (p - 1) * (1 - v) ^ (-(1 / 2 : ℝ))) by ring,
          ENNReal.ofReal_mul (by positivity)]
      have hvm : Measurable (fun v : ℝ =>
          ENNReal.ofReal (v ^ (p - 1) * (1 - v) ^ (-(1 / 2 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_id.pow_const (p - 1)).mul
            ((measurable_const.sub measurable_id).pow_const (-(1 / 2 : ℝ))))
      rw [setLIntegral_congr_fun measurableSet_Ioo hscale, lintegral_const_mul _ hvm,
        lintegral_Ioo_rpow_mul_sub_rpow_neg_half hp_pos, ← hpm_eq]
      have hk_nonneg : 0 ≤ linMajorantProfile m w :=
        le_trans (Real.exp_pos _).le (exp_neg_le_linMajorantProfile hm hw)
      have hw_pow : w * (w ^ (p - 1) * w ^ (-(1 / 2 : ℝ))) = w ^ (pm - 1) := by
        rw [← mul_assoc, ← Real.rpow_one_add' hw.le (by linarith),
          ← Real.rpow_add hw, hpm_eq]
        congr 1; ring
      rw [← mul_assoc (ENNReal.ofReal w), ← ENNReal.ofReal_mul hw.le, hw_pow,
        ← mul_assoc, ← ENNReal.ofReal_mul hk_nonneg,
        mul_comm _ (ENNReal.ofReal (Real.Gamma p * _ / _))]
    rw [h_step2, lintegral_linMajorantProfile_eq hm]
    have hG_pm_pos : 0 < Real.Gamma pm := Real.Gamma_pos_of_pos (by rw [hpm_eq]; linarith)
    have hG_p_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp_pos
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [pm] at hG_pm_pos ⊢
    field_simp [hsp_pos.ne', hG_pm_pos.ne']
  -- Step B: Pointwise lower bound `ENNReal.ofReal (exp(-z)) ≤ T_enn z` (`z > 0`) and strict `<` at `z = a`.
  have hT_ge_exp : ∀ {z : ℝ}, 0 < z → ENNReal.ofReal (rexp (-z)) ≤ T_enn z := by
    intro z hz
    rw [← lintegral_Ioi_exp_add_mul_rpow_neg_half z]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine setLIntegral_mono (ENNReal.measurable_ofReal.comp
      (((measurable_linMajorantProfile m).comp (measurable_const.add measurable_id)).mul
        (measurable_id.pow_const (-(1 / 2 : ℝ))))) fun u hu => ?_
    rw [mem_Ioi] at hu
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (exp_neg_le_linMajorantProfile hm (add_pos hz hu))
      (Real.rpow_pos_of_pos hu _).le
  have hT_gt_at_a : ENNReal.ofReal (rexp (-a)) < T_enn a := by
    have hp_lt_pm : p < pm := by rw [hpm_eq]; linarith
    have hpm_lt_bm : pm < bm := half_lt_linOuterJoin hm
    let u₁ : ℝ := pm - a
    let u₂ : ℝ := (pm + bm) / 2 - a
    have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith
    have hu₁₂ : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
    let g_diff : ℝ → ℝ := fun u =>
      (linMajorantProfile m (a + u) - rexp (-(a + u))) * u ^ (-(1 / 2 : ℝ))
    have hg_cont : ContinuousOn g_diff (Icc u₁ u₂) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hu₁_pos hu.1
      have hau_pos : 0 < a + u := add_pos ha_pos hu_pos
      have hc1 : ContinuousWithinAt (fun x => linMajorantProfile m (a + x)) (Icc u₁ u₂) u :=
        (continuousOn_linMajorantProfile hm (a + u) hau_pos).comp
          (continuous_const.add continuous_id).continuousWithinAt
          (fun x hx => add_pos ha_pos (lt_of_lt_of_le hu₁_pos hx.1))
      have hc2 : ContinuousWithinAt (fun x => rexp (-(a + x))) (Icc u₁ u₂) u :=
        (Real.continuous_exp.comp (continuous_const.add continuous_id).neg).continuousWithinAt
      have hc3 : ContinuousWithinAt (fun x => x ^ (-(1 / 2 : ℝ))) (Icc u₁ u₂) u :=
        (continuousAt_id.rpow_const (Or.inl hu_pos.ne')).continuousWithinAt
      exact (hc1.sub hc2).mul hc3
    obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hu₁₂.le) hg_cont
    have hg_pos_at_min : 0 < g_diff u_min := by
      have hu_pos : 0 < u_min := lt_of_lt_of_le hu₁_pos hu_min_mem.1
      have hau_ge_pm : pm ≤ a + u_min := by dsimp [u₁] at hu_min_mem; linarith [hu_min_mem.1]
      have hau_lt_bm : a + u_min < bm := by dsimp [u₂] at hu_min_mem; linarith [hu_min_mem.2]
      have hau_gt_am : linRoot m < a + u_min := lt_of_lt_of_le (linRoot_lt_half hm) hau_ge_pm
      exact mul_pos
        (sub_pos.mpr (exp_neg_lt_linMajorantProfile hm (add_pos ha_pos hu_pos) hau_lt_bm hau_gt_am.ne'))
        (Real.rpow_pos_of_pos hu_pos _)
    have h_diff_pos : 0 < ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g_diff u) := by
      have hsub : Icc u₁ u₂ ⊆ Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le hu₁_pos hu.1
      have hg_meas : Measurable (fun u : ℝ => ENNReal.ofReal (g_diff u)) :=
        ENNReal.measurable_ofReal.comp
          ((((measurable_linMajorantProfile m).comp (measurable_const.add measurable_id)).sub
            (Real.measurable_exp.comp (measurable_const.add measurable_id).neg)).mul
            (measurable_id.pow_const (-(1 / 2 : ℝ))))
      calc (0 : ℝ≥0∞)
          < ENNReal.ofReal (g_diff u_min * (u₂ - u₁)) :=
            ENNReal.ofReal_pos.mpr (mul_pos hg_pos_at_min (sub_pos.mpr hu₁₂))
        _ = ENNReal.ofReal (g_diff u_min) * volume (Icc u₁ u₂) := by
            rw [Real.volume_Icc, ENNReal.ofReal_mul hg_pos_at_min.le]
        _ = ∫⁻ _ in Icc u₁ u₂, ENNReal.ofReal (g_diff u_min) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u in Icc u₁ u₂, ENNReal.ofReal (g_diff u) :=
            setLIntegral_mono hg_meas fun u hu => ENNReal.ofReal_le_ofReal (hu_min hu)
        _ ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g_diff u) :=
            lintegral_mono_set hsub
    have hsplit_a : (∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (linMajorantProfile m (a + u) * u ^ (-(1 / 2 : ℝ)))) =
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-(a + u)) * u ^ (-(1 / 2 : ℝ)))) +
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g_diff u) := by
      have hm_exp_u : Measurable (fun u : ℝ =>
          ENNReal.ofReal (rexp (-(a + u)) * u ^ (-(1 / 2 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp
          ((Real.measurable_exp.comp (measurable_const.add measurable_id).neg).mul
            (measurable_id.pow_const (-(1 / 2 : ℝ))))
      rw [← lintegral_add_left hm_exp_u]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [mem_Ioi] at hu
      have hg_nonneg : 0 ≤ g_diff u :=
        mul_nonneg (sub_nonneg.mpr (exp_neg_le_linMajorantProfile hm (add_pos ha_pos hu)))
          (Real.rpow_pos_of_pos hu _).le
      rw [← ENNReal.ofReal_add (by positivity) hg_nonneg]
      congr 1
      dsimp [g_diff]
      ring
    rw [← lintegral_Ioi_exp_add_mul_rpow_neg_half a]
    dsimp only [T_enn]
    rw [hsplit_a, mul_add]
    have hbase_fin : ENNReal.ofReal ((Real.sqrt π)⁻¹) *
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (rexp (-(a + u)) * u ^ (-(1 / 2 : ℝ)))) ≠ ⊤ := by
      rw [lintegral_Ioi_exp_add_mul_rpow_neg_half a]
      exact ENNReal.ofReal_ne_top
    have hextra_pos : 0 < ENNReal.ofReal ((Real.sqrt π)⁻¹) *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g_diff u) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hsp_pos)).ne' h_diff_pos.ne'
    exact ENNReal.lt_add_right hbase_fin hextra_pos.ne'
  -- Step C: Increment identity `T_enn z₂ + ∫_{z₁}^{z₂} D_enn = T_enn z₁` and scaling monotonicity.
  have hT_inc : ∀ {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ →
      T_enn z₂ + (∫⁻ w in Ioc z₁ z₂, D_enn w) = T_enn z₁ := by
    intro z₁ z₂ hz₁ hz₁₂
    dsimp only [T_enn, D_enn]
    have hm_D_inner : Measurable (fun w : ℝ =>
        ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (linMajorantFlux m (w + u) * (w + u) ^ (-pm) * u ^ (-(1 / 2 : ℝ)))) :=
      (ENNReal.measurable_ofReal.comp
        ((((measurable_linMajorantFlux m).comp (measurable_fst.add measurable_snd)).mul
          ((measurable_fst.add measurable_snd).pow_const (-pm))).mul
          (measurable_snd.pow_const (-(1 / 2 : ℝ))))).lintegral_prod_right'
    rw [lintegral_const_mul _ hm_D_inner, ← mul_add]
    congr 1
    have hswap : (∫⁻ w in Ioc z₁ z₂, ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (linMajorantFlux m (w + u) * (w + u) ^ (-pm) * u ^ (-(1 / 2 : ℝ)))) =
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w in Ioc z₁ z₂,
          ENNReal.ofReal (linMajorantFlux m (w + u) * (w + u) ^ (-pm) * u ^ (-(1 / 2 : ℝ))) := by
      refine lintegral_lintegral_swap ?_
      exact (ENNReal.measurable_ofReal.comp
        ((((measurable_linMajorantFlux m).comp (measurable_fst.add measurable_snd)).mul
          ((measurable_fst.add measurable_snd).pow_const (-pm))).mul
          (measurable_snd.pow_const (-(1 / 2 : ℝ))))).aemeasurable
    have hm_prof_z2 : Measurable (fun u : ℝ =>
        ENNReal.ofReal (linMajorantProfile m (z₂ + u) * u ^ (-(1 / 2 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_linMajorantProfile m).comp (measurable_const.add measurable_id)).mul
          (measurable_id.pow_const (-(1 / 2 : ℝ))))
    rw [hswap, ← lintegral_add_left hm_prof_z2]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [mem_Ioi] at hu
    have hcongr_w : EqOn
        (fun w : ℝ => ENNReal.ofReal (linMajorantFlux m (w + u) * (w + u) ^ (-pm) *
          u ^ (-(1 / 2 : ℝ))))
        (fun w : ℝ => ENNReal.ofReal (linMajorantFlux m (w + u) * (w + u) ^ (-pm)) *
          ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)))) (Ioc z₁ z₂) := by
      intro w hw
      dsimp only
      have hwu_pos : 0 < w + u := add_pos (lt_trans hz₁ hw.1) hu
      rw [ENNReal.ofReal_mul (mul_nonneg (linMajorantFlux_pos hm hwu_pos).le
        (Real.rpow_pos_of_pos hwu_pos _).le)]
    have hm_flux_w : Measurable (fun w : ℝ =>
        ENNReal.ofReal (linMajorantFlux m (w + u) * (w + u) ^ (-pm))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_linMajorantFlux m).comp (measurable_id.add measurable_const)).mul
          ((measurable_id.add measurable_const).pow_const (-pm)))
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr_w,
      lintegral_mul_const _ hm_flux_w,
      lintegral_Ioc_add_right
        (fun x => ENNReal.ofReal (linMajorantFlux m x * x ^ (-pm))) z₁ z₂ u]
    have hk2_nonneg : 0 ≤ linMajorantProfile m (z₂ + u) :=
      le_trans (Real.exp_pos _).le (exp_neg_le_linMajorantProfile hm (add_pos (lt_of_lt_of_le hz₁ hz₁₂) hu))
    have hk1_nonneg : 0 ≤ linMajorantProfile m (z₁ + u) :=
      le_trans (Real.exp_pos _).le (exp_neg_le_linMajorantProfile hm (add_pos hz₁ hu))
    rw [ENNReal.ofReal_mul hk2_nonneg, ENNReal.ofReal_mul hk1_nonneg, ← add_mul,
      ofReal_linMajorantProfile_add_lintegral hm (add_pos hz₁ hu) (add_le_add hz₁₂ le_rfl)]
  have hD_scale : ∀ {w : ℝ}, 0 < w →
      ENNReal.ofReal (w ^ p) * D_enn w =
        ENNReal.ofReal ((Real.sqrt π)⁻¹) *
          ∫⁻ v in Ioi (0 : ℝ),
            ENNReal.ofReal (linMajorantFlux m (w * (1 + v)) * (1 + v) ^ (-pm) *
              v ^ (-(1 / 2 : ℝ))) := by
    intro w hw
    dsimp only [D_enn]
    have hgm : Measurable (fun u : ℝ =>
        ENNReal.ofReal (linMajorantFlux m (w + u) * (w + u) ^ (-pm) * u ^ (-(1 / 2 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_linMajorantFlux m).comp (measurable_const.add measurable_id)).mul
          ((measurable_const.add measurable_id).pow_const (-pm))).mul
          (measurable_id.pow_const (-(1 / 2 : ℝ))))
    have hring : ∀ x y z t : ℝ≥0∞, x * (y * (z * t)) = y * ((x * z) * t) := fun _ _ _ _ => by ring
    rw [lintegral_Ioi_mul_left hgm hw, hring]
    congr 1
    have hvm_raw : Measurable (fun v : ℝ =>
        ENNReal.ofReal (linMajorantFlux m (w + w * v) * (w + w * v) ^ (-pm) *
          (w * v) ^ (-(1 / 2 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_linMajorantFlux m).comp
          (measurable_const.add (measurable_const.mul measurable_id))).mul
          ((measurable_const.add (measurable_const.mul measurable_id)).pow_const (-pm))).mul
          ((measurable_const.mul measurable_id).pow_const (-(1 / 2 : ℝ))))
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le,
      ← lintegral_const_mul _ hvm_raw]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [mem_Ioi] at hv
    have h1v : 0 < 1 + v := by linarith
    have hw_prod_pos : 0 ≤ w ^ p * w := mul_nonneg (Real.rpow_pos_of_pos hw _).le hw.le
    rw [← ENNReal.ofReal_mul hw_prod_pos]
    congr 1
    have hw_add : w + w * v = w * (1 + v) := by ring
    have hw_cancel : w ^ p * w * w ^ (-pm) * w ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add_one hw.ne', ← Real.rpow_add hw, ← Real.rpow_add hw, hpm_eq]
      have : p + 1 + -(p + 1 / 2) + -(1 / 2 : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero]
    rw [hw_add, mul_rpow hw.le h1v.le, mul_rpow hw.le hv.le]
    calc (w ^ p * w) * (linMajorantFlux m (w * (1 + v)) *
            (w ^ (-pm) * (1 + v) ^ (-pm)) * (w ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ))))
        = (w ^ p * w * w ^ (-pm) * w ^ (-(1 / 2 : ℝ))) *
            (linMajorantFlux m (w * (1 + v)) * (1 + v) ^ (-pm) * v ^ (-(1 / 2 : ℝ))) := by ring
      _ = linMajorantFlux m (w * (1 + v)) * (1 + v) ^ (-pm) * v ^ (-(1 / 2 : ℝ)) := by
          rw [hw_cancel, one_mul]
  have hD_anti : ∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ →
      ENNReal.ofReal (w₂ ^ p) * D_enn w₂ ≤ ENNReal.ofReal (w₁ ^ p) * D_enn w₁ := by
    intro w₁ w₂ hw₁ hw₁₂
    have hw₂ : 0 < w₂ := lt_of_lt_of_le hw₁ hw₁₂
    rw [hD_scale hw₁, hD_scale hw₂]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine setLIntegral_mono (ENNReal.measurable_ofReal.comp
      ((((measurable_linMajorantFlux m).comp
        (measurable_const.mul (measurable_const.add measurable_id))).mul
        ((measurable_const.add measurable_id).pow_const (-pm))).mul
        (measurable_id.pow_const (-(1 / 2 : ℝ))))) fun v hv => ?_
    rw [mem_Ioi] at hv
    have h1v : 0 < 1 + v := by linarith
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hv _).le
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos h1v _).le
    exact antitoneOn_linMajorantFlux hm (mul_pos hw₁ h1v) (mul_pos hw₂ h1v)
      (mul_le_mul_of_nonneg_right hw₁₂ h1v.le)
  -- Step D: Purely additive Tonelli lower bound on `(0, b]`:
  let K₀ : ℝ≥0∞ := ENNReal.ofReal (a ^ p) * D_enn a
  have h_I1 : T_enn a * ENNReal.ofReal (a ^ p / p) + K₀ * ENNReal.ofReal (a / p) ≤
      ∫⁻ z in Ioc 0 a, T_enn z * ENNReal.ofReal (z ^ (p - 1)) := by
    have hcongr1 : EqOn (fun z => T_enn z * ENNReal.ofReal (z ^ (p - 1)))
        (fun z => T_enn a * ENNReal.ofReal (z ^ (p - 1)) +
          (∫⁻ w in Ioc z a, D_enn w) * ENNReal.ofReal (z ^ (p - 1))) (Ioc 0 a) := by
      intro z hz
      dsimp only
      rw [← hT_inc hz.1 hz.2, add_mul]
    have hm_Ta_zp : Measurable (fun z : ℝ => T_enn a * ENNReal.ofReal (z ^ (p - 1))) :=
      hzp_meas.const_mul _
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr1,
      lintegral_add_left hm_Ta_zp, lintegral_const_mul _ hzp_meas,
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := a)),
      lintegral_Ioo_rpow_sub_one hp_pos ha_pos,
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := a))]
    apply add_le_add le_rfl
    let G₁ : ℝ → ℝ → ℝ≥0∞ := fun z w =>
      (Ioc z a).indicator (fun w => D_enn w * ENNReal.ofReal (z ^ (p - 1))) w
    have hG₁_meas : Measurable (Function.uncurry G₁) := by
      have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ a} :=
        (isOpen_lt continuous_fst continuous_snd).measurableSet.inter
          (isClosed_le continuous_snd (continuous_const : Continuous fun _ : ℝ × ℝ => a)).measurableSet
      have heq : Function.uncurry G₁ = {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ a}.indicator
          (fun q => D_enn q.2 * ENNReal.ofReal (q.1 ^ (p - 1))) := by
        ext ⟨z, w⟩
        simp [Function.uncurry, G₁, Set.indicator_apply, mem_Ioc]
      rw [heq]
      exact ((hD_meas.comp measurable_snd).mul (hzp_meas.comp measurable_fst)).indicator hS
    have hswap1 : (∫⁻ z in Ioc 0 a, (∫⁻ w in Ioc z a, D_enn w) * ENNReal.ofReal (z ^ (p - 1))) =
        ∫⁻ w in Ioc 0 a, D_enn w * ENNReal.ofReal (w ^ p / p) := by
      have hl : (∫⁻ z in Ioc 0 a, (∫⁻ w in Ioc z a, D_enn w) * ENNReal.ofReal (z ^ (p - 1))) =
          ∫⁻ z in Ioc 0 a, ∫⁻ w in Ioc 0 a, G₁ z w := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
        rw [← lintegral_mul_const _ hD_meas, ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext w
        by_cases h1 : w ∈ Ioc z a <;> by_cases h2 : w ∈ Ioc 0 a <;>
          simp only [G₁, Set.indicator_apply, h1, h2, ↓reduceIte]
        · exfalso; exact h2 ⟨lt_trans hz.1 h1.1, h1.2⟩
      rw [hl, lintegral_lintegral_swap hG₁_meas.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
      have hw_slice : (∫⁻ z in Ioc 0 a, G₁ z w) =
          D_enn w * ∫⁻ z in Ioo 0 w, ENNReal.ofReal (z ^ (p - 1)) := by
        rw [← lintegral_const_mul _ hzp_meas, ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext z
        by_cases h1 : z ∈ Ioc 0 a <;> by_cases h2 : w ∈ Ioc z a <;> by_cases h3 : z ∈ Ioo 0 w <;>
          simp only [G₁, Set.indicator_apply, h1, h2, h3, ↓reduceIte]
        · exfalso; exact h3 ⟨h1.1, h2.1⟩
        · exfalso; exact h2 ⟨h3.2, hw.2⟩
        · exfalso; exact h1 ⟨h3.1, le_trans h3.2.le hw.2⟩
        · exfalso; exact h1 ⟨h3.1, le_trans h3.2.le hw.2⟩
      rw [hw_slice, lintegral_Ioo_rpow_sub_one hp_pos hw.1]
    rw [hswap1]
    have hK0_vol : K₀ * ENNReal.ofReal (a / p) =
        (K₀ * ENNReal.ofReal p⁻¹) * volume (Ioc 0 a) := by
      rw [Real.volume_Ioc, sub_zero, mul_assoc K₀,
        ← ENNReal.ofReal_mul (inv_pos.mpr hp_pos).le, inv_mul_eq_div]
    calc K₀ * ENNReal.ofReal (a / p)
        = (K₀ * ENNReal.ofReal p⁻¹) * volume (Ioc 0 a) := hK0_vol
      _ = ∫⁻ _ in Ioc 0 a, K₀ * ENNReal.ofReal p⁻¹ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ w in Ioc 0 a, D_enn w * ENNReal.ofReal (w ^ p / p) := by
          have hm_rhs1 : Measurable (fun w : ℝ => D_enn w * ENNReal.ofReal (w ^ p / p)) :=
            hD_meas.mul (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const p).div_const p))
          refine setLIntegral_mono hm_rhs1 fun w hw => ?_
          calc K₀ * ENNReal.ofReal p⁻¹
              ≤ (ENNReal.ofReal (w ^ p) * D_enn w) * ENNReal.ofReal p⁻¹ :=
                mul_le_mul_of_nonneg_right (hD_anti hw.1 hw.2) zero_le
            _ = D_enn w * (ENNReal.ofReal (w ^ p) * ENNReal.ofReal p⁻¹) := by ring
            _ = D_enn w * ENNReal.ofReal (w ^ p / p) := by
                rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw.1 _).le, div_eq_mul_inv]
  let I₂ : ℝ≥0∞ := ∫⁻ z in Ioc a b, T_enn z * ENNReal.ofReal (z ^ (p - 1))
  let J₂ : ℝ≥0∞ := ∫⁻ w in Ioc a b, D_enn w * ENNReal.ofReal ((b ^ p - w ^ p) / p)
  have hIoc_rpow : ∀ {u : ℝ}, 0 < u → u ≤ b →
      (∫⁻ z in Ioc u b, ENNReal.ofReal (z ^ (p - 1))) = ENNReal.ofReal ((b ^ p - u ^ p) / p) := by
    intro u hu hub
    have hu_le_b : u ^ p ≤ b ^ p := Real.rpow_le_rpow hu.le hub hp_pos.le
    have hsplit : (∫⁻ z in Ioc 0 u, ENNReal.ofReal (z ^ (p - 1))) +
        (∫⁻ z in Ioc u b, ENNReal.ofReal (z ^ (p - 1))) =
        ∫⁻ z in Ioc 0 b, ENNReal.ofReal (z ^ (p - 1)) := by
      rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc hu.le hub]
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := u)),
      lintegral_Ioo_rpow_sub_one hp_pos hu,
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := b)),
      lintegral_Ioo_rpow_sub_one hp_pos hb_pos] at hsplit
    have hrhs_add : ENNReal.ofReal (b ^ p / p) =
        ENNReal.ofReal (u ^ p / p) + ENNReal.ofReal ((b ^ p - u ^ p) / p) := by
      rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (sub_nonneg.mpr hu_le_b) hp_pos.le)]
      congr 1; ring
    rw [hrhs_add] at hsplit
    exact le_antisymm (ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top hsplit.le)
      (ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top hsplit.ge)
  have h_I2_J2 : I₂ + J₂ = T_enn a * ENNReal.ofReal ((b ^ p - a ^ p) / p) := by
    let G₂ : ℝ → ℝ → ℝ≥0∞ := fun z w =>
      (Ioo a z).indicator (fun w => D_enn w * ENNReal.ofReal (z ^ (p - 1))) w
    have hG₂_meas : Measurable (Function.uncurry G₂) := by
      have hS : MeasurableSet {q : ℝ × ℝ | a < q.2 ∧ q.2 < q.1} :=
        (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => a) continuous_snd).measurableSet.inter
          (isOpen_lt continuous_snd continuous_fst).measurableSet
      have heq : Function.uncurry G₂ = {q : ℝ × ℝ | a < q.2 ∧ q.2 < q.1}.indicator
          (fun q => D_enn q.2 * ENNReal.ofReal (q.1 ^ (p - 1))) := by
        ext ⟨z, w⟩
        simp [Function.uncurry, G₂, Set.indicator_apply, mem_Ioo]
      rw [heq]
      exact ((hD_meas.comp measurable_snd).mul (hzp_meas.comp measurable_fst)).indicator hS
    have hJ2_eq : J₂ = ∫⁻ z in Ioc a b, (∫⁻ w in Ioc a z, D_enn w) * ENNReal.ofReal (z ^ (p - 1)) := by
      have hr : (∫⁻ z in Ioc a b, (∫⁻ w in Ioc a z, D_enn w) * ENNReal.ofReal (z ^ (p - 1))) =
          ∫⁻ z in Ioc a b, ∫⁻ w in Ioc a b, G₂ z w := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
        rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := a) (b := z)),
          ← lintegral_mul_const _ hD_meas, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext w
        by_cases h1 : w ∈ Ioo a z <;> by_cases h2 : w ∈ Ioc a b <;>
          simp only [G₂, Set.indicator_apply, h1, h2, ↓reduceIte]
        · exfalso; exact h2 ⟨h1.1, le_trans h1.2.le hz.2⟩
      rw [hr, lintegral_lintegral_swap hG₂_meas.aemeasurable]
      dsimp only [J₂]
      refine (setLIntegral_congr_fun measurableSet_Ioc fun w hw => ?_).symm
      have hw_slice : (∫⁻ z in Ioc a b, G₂ z w) =
          D_enn w * ∫⁻ z in Ioc w b, ENNReal.ofReal (z ^ (p - 1)) := by
        rw [← lintegral_const_mul _ hzp_meas, ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext z
        by_cases h1 : z ∈ Ioc a b <;> by_cases h2 : w ∈ Ioo a z <;> by_cases h3 : z ∈ Ioc w b <;>
          simp only [G₂, Set.indicator_apply, h1, h2, h3, ↓reduceIte]
        · exfalso; exact h3 ⟨h2.2, h1.2⟩
        · exfalso; exact h2 ⟨hw.1, h3.1⟩
        · exfalso; exact h1 ⟨lt_trans hw.1 h3.1, h3.2⟩
        · exfalso; exact h1 ⟨lt_trans hw.1 h3.1, h3.2⟩
      rw [hw_slice, hIoc_rpow (lt_trans ha_pos hw.1) hw.2]
    dsimp only [I₂]
    have hm_T_zp : Measurable (fun z : ℝ => T_enn z * ENNReal.ofReal (z ^ (p - 1))) :=
      hT_meas.mul hzp_meas
    rw [hJ2_eq, ← lintegral_add_left hm_T_zp]
    have hcongr2 : EqOn
        (fun z => T_enn z * ENNReal.ofReal (z ^ (p - 1)) +
          (∫⁻ w in Ioc a z, D_enn w) * ENNReal.ofReal (z ^ (p - 1)))
        (fun z => T_enn a * ENNReal.ofReal (z ^ (p - 1))) (Ioc a b) := by
      intro z hz
      dsimp only
      rw [← add_mul, hT_inc ha_pos hz.1.le]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr2,
      lintegral_const_mul _ hzp_meas, hIoc_rpow ha_pos hab.le]
  have h_J2_le : J₂ ≤ K₀ * ENNReal.ofReal (a / p) := by
    have hwm : Measurable (fun w : ℝ => ENNReal.ofReal ((b ^ p * w ^ (-p) - 1) / p)) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_const.mul (measurable_id.pow_const (-p))).sub
          (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)))).div_const p)
    have hwm_K0 : Measurable (fun w : ℝ => K₀ * ENNReal.ofReal ((b ^ p * w ^ (-p) - 1) / p)) :=
      hwm.const_mul K₀
    have hweight : ENNReal.ofReal (a / p) =
        ∫⁻ w in Ioc a b, ENNReal.ofReal ((b ^ p * w ^ (-p) - 1) / p) :=
      (lintegral_Ioc_outerJoin_weight hn).symm
    rw [hweight, ← lintegral_const_mul _ hwm]
    refine setLIntegral_mono hwm_K0 fun w hw => ?_
    have hw_pos : 0 < w := lt_trans ha_pos hw.1
    have hw_cancel : w ^ p * w ^ (-p) = 1 := by
      rw [← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero]
    have hD_w : D_enn w = (ENNReal.ofReal (w ^ p) * D_enn w) * ENNReal.ofReal (w ^ (-p)) := by
      rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw_pos _).le,
        hw_cancel, ENNReal.ofReal_one, one_mul]
    rw [hD_w, mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw_pos _).le]
    have hrew : w ^ (-p) * ((b ^ p - w ^ p) / p) = (b ^ p * w ^ (-p) - 1) / p := by
      calc w ^ (-p) * ((b ^ p - w ^ p) / p)
          = (b ^ p * w ^ (-p) - w ^ p * w ^ (-p)) / p := by ring
        _ = (b ^ p * w ^ (-p) - 1) / p := by rw [hw_cancel]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (hD_anti ha_pos hw.1.le) zero_le
  have h_Ioc_0b : T_enn a * ENNReal.ofReal (2 * b ^ p / (n : ℝ)) ≤
      ∫⁻ z in Ioc 0 b, T_enn z * ENNReal.ofReal (z ^ (p - 1)) := by
    let I₁ : ℝ≥0∞ := ∫⁻ z in Ioc 0 a, T_enn z * ENNReal.ofReal (z ^ (p - 1))
    have ha_le_b : a ^ p ≤ b ^ p := Real.rpow_le_rpow ha_pos.le hab.le hp_pos.le
    have h2n_eq : 2 * b ^ p / (n : ℝ) = b ^ p / p := by
      dsimp [p]; field_simp [hn_pos.ne']
    calc T_enn a * ENNReal.ofReal (2 * b ^ p / (n : ℝ))
        = T_enn a * ENNReal.ofReal (b ^ p / p) := by rw [h2n_eq]
      _ = T_enn a * ENNReal.ofReal (a ^ p / p) +
            T_enn a * ENNReal.ofReal ((b ^ p - a ^ p) / p) := by
          rw [← mul_add, ← ENNReal.ofReal_add (by positivity)
            (div_nonneg (sub_nonneg.mpr ha_le_b) hp_pos.le)]
          congr 2; ring
      _ = T_enn a * ENNReal.ofReal (a ^ p / p) + (I₂ + J₂) := by rw [h_I2_J2]
      _ ≤ T_enn a * ENNReal.ofReal (a ^ p / p) + (I₂ + K₀ * ENNReal.ofReal (a / p)) :=
          add_le_add le_rfl (add_le_add le_rfl h_J2_le)
      _ = (T_enn a * ENNReal.ofReal (a ^ p / p) + K₀ * ENNReal.ofReal (a / p)) + I₂ := by ac_rfl
      _ ≤ I₁ + I₂ := add_le_add h_I1 le_rfl
      _ = ∫⁻ z in Ioc 0 b, T_enn z * ENNReal.ofReal (z ^ (p - 1)) := by
          dsimp only [I₁, I₂]
          rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
            Ioc_union_Ioc_eq_Ioc ha_pos.le hab.le]
  -- Step E: Strict comparison on `(0, b]` + monotone tail on `(b, ∞)`:
  have h_lt_inner : ENNReal.ofReal (2 * b ^ p * rexp (-a) / (n : ℝ)) <
      ∫⁻ z in Ioc 0 b, T_enn z * ENNReal.ofReal (z ^ (p - 1)) := by
    have hcoef_pos : 0 < 2 * b ^ p / (n : ℝ) := by positivity
    have hfactor : ENNReal.ofReal (2 * b ^ p * rexp (-a) / (n : ℝ)) =
        ENNReal.ofReal (rexp (-a)) * ENNReal.ofReal (2 * b ^ p / (n : ℝ)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1; ring
    rw [hfactor]
    refine lt_of_lt_of_le ?_ h_Ioc_0b
    exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hcoef_pos).ne'
      ENNReal.ofReal_ne_top hT_gt_at_a
  have h_le_outer : ENNReal.ofReal (∫ z in Ioi b, z ^ (p - 1) * rexp (-z)) ≤
      ∫⁻ z in Ioi b, T_enn z * ENNReal.ofReal (z ^ (p - 1)) := by
    have hint_tail : IntegrableOn (fun z => z ^ (p - 1) * rexp (-z)) (Ioi b) volume :=
      (integrableOn_rpow_mul_exp_neg_Ioi hp_pos).mono_set (Ioi_subset_Ioi hb_pos.le)
    have hm_T_zp : Measurable (fun z : ℝ => T_enn z * ENNReal.ofReal (z ^ (p - 1))) :=
      hT_meas.mul hzp_meas
    rw [ofReal_integral_eq_lintegral_ofReal hint_tail]
    · refine setLIntegral_mono hm_T_zp fun z hz => ?_
      rw [mem_Ioi] at hz
      have hz_pos : 0 < z := lt_trans hb_pos hz
      rw [mul_comm (z ^ (p - 1)), ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hT_ge_exp hz_pos) zero_le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg (Real.rpow_pos_of_pos (lt_trans hb_pos hz) _).le (Real.exp_pos _).le
  have h_sum_lt : ENNReal.ofReal (Real.Gamma p * C_Delta n) <
      ENNReal.ofReal (Real.Gamma p * C_Delta m) := by
    have hlhs_split : ENNReal.ofReal (Real.Gamma p * C_Delta n) =
        ENNReal.ofReal (2 * b ^ p * rexp (-a) / (n : ℝ)) +
          ENNReal.ofReal (∫ z in Ioi b, z ^ (p - 1) * rexp (-z)) := by
      have ht1_nonneg : 0 ≤ 2 * b ^ p * rexp (-a) / (n : ℝ) := by positivity
      have ht2_nonneg : 0 ≤ ∫ z in Ioi b, z ^ (p - 1) * rexp (-z) := by
        apply setIntegral_nonneg measurableSet_Ioi
        intro z hz
        exact mul_nonneg (Real.rpow_pos_of_pos (lt_trans hb_pos hz) _).le (Real.exp_pos _).le
      rw [← ENNReal.ofReal_add ht1_nonneg ht2_nonneg]
      congr 1
      unfold C_Delta linHeatObjective linHeatObjectiveRho
      dsimp [a, b, p, linOuterJoin]
      have hG_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hp_pos).ne'
      field_simp [hG_ne]
    have hrhs_split : ENNReal.ofReal (Real.Gamma p * C_Delta m) =
        (∫⁻ z in Ioc 0 b, T_enn z * ENNReal.ofReal (z ^ (p - 1))) +
          ∫⁻ z in Ioi b, T_enn z * ENNReal.ofReal (z ^ (p - 1)) := by
      rw [← h_global, ← lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
        Ioc_union_Ioi_eq_Ioi hb_pos.le]
    rw [hlhs_split, hrhs_split]
    let X : ℝ≥0∞ := ∫⁻ z in Ioc 0 b, T_enn z * ENNReal.ofReal (z ^ (p - 1))
    let Y : ℝ≥0∞ := ∫⁻ z in Ioi b, T_enn z * ENNReal.ofReal (z ^ (p - 1))
    rcases eq_or_ne X ⊤ with hX_top | _
    · change _ < X + Y
      rw [hX_top, top_add]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    · exact lt_of_lt_of_le
        (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top h_lt_inner)
        (add_le_add le_rfl h_le_outer)
  have hlt_real : Real.Gamma p * C_Delta n < Real.Gamma p * C_Delta m :=
    not_le.mp fun hle => not_le_of_gt h_sum_lt (ENNReal.ofReal_le_ofReal hle)
  exact lt_of_mul_lt_mul_left hlt_real (Real.Gamma_pos_of_pos hp_pos).le

/-- **Strict Dimension Monotonicity of `C_Delta` (`Lin 2026, §4.5`):**
Whenever `1 ≤ m < n`, `C_Delta m < C_Delta n`. -/
theorem C_Delta_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    C_Delta m < C_Delta n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn
  induction k with
  | zero => exact C_Delta_lt_succ hm
  | succ k ih =>
    have hstep := C_Delta_lt_succ (n := m + k + 1) (by omega)
    have heq : m + (k + 1) + 1 = m + k + 1 + 1 := by omega
    rw [heq]
    exact lt_trans ih hstep

theorem C_Delta_strictMonoOn : StrictMonoOn C_Delta (Ici 1) :=
  fun _ hm _ _ hmn => C_Delta_strictMono hm hmn

theorem C_Delta_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    C_Delta m ≤ C_Delta n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (C_Delta_strictMono hm hlt).le

/-! ## 4. Sharp `n = 26 / 27` Threshold, `< √n` Bound & Extinction Corollaries -/

/-- Degree-6 nonnegative Taylor lower polynomial for `exp u` (`u ≥ 0`). -/
private noncomputable def taylorExp7 (u : ℝ) : ℝ :=
  1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720

private lemma taylorExp7_le_exp {u : ℝ} (hu : 0 ≤ u) : taylorExp7 u ≤ rexp u := by
  have h := Real.sum_le_exp_of_nonneg hu 7
  refine le_trans (le_of_eq ?_) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  unfold taylorExp7
  push_cast
  ring

private lemma taylorExp7_pos {u : ℝ} (hu : 0 ≤ u) : 0 < taylorExp7 u := by
  unfold taylorExp7
  positivity

/-- Certified rational upper bound on `exp (-x)` via `x = m + u` (`m : ℕ`, `0 ≤ u`). -/
private lemma exp_neg_le_of_split (m : ℕ) {x u : ℝ} (hx : x = (m : ℝ) + u) (hu : 0 ≤ u) :
    rexp (-x) ≤ ((27182818283 / 10000000000 : ℝ) ^ m * taylorExp7 u)⁻¹ := by
  have he_lo : (27182818283 / 10000000000 : ℝ) ≤ rexp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow : (27182818283 / 10000000000 : ℝ) ^ m ≤ (rexp 1) ^ m :=
    pow_le_pow_left₀ (by norm_num) he_lo m
  have hm_exp : rexp (m : ℝ) = (rexp 1) ^ m := by
    simp
  have hexp_x : (27182818283 / 10000000000 : ℝ) ^ m * taylorExp7 u ≤ rexp x := by
    rw [hx, Real.exp_add, hm_exp]
    exact mul_le_mul hpow (taylorExp7_le_exp hu) (taylorExp7_pos hu).le (by positivity)
  rw [Real.exp_neg]
  exact inv_anti₀ (mul_pos (by positivity) (taylorExp7_pos hu)) hexp_x

/-- Certified rational lower bound on `exp (-x)` via `x = m - v` (`m : ℕ`, `0 ≤ v`). -/
private lemma le_exp_neg_of_split (m : ℕ) {x v : ℝ} (hx : x = (m : ℝ) - v) (hv : 0 ≤ v) :
    taylorExp7 v / (27182818286 / 10000000000 : ℝ) ^ m ≤ rexp (-x) := by
  have he_hi : rexp 1 ≤ (27182818286 / 10000000000 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hpow : (rexp 1) ^ m ≤ (27182818286 / 10000000000 : ℝ) ^ m :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he_hi m
  have hm_exp : rexp (m : ℝ) = (rexp 1) ^ m := by
    simp
  have hneg : -x = v - (m : ℝ) := by linarith
  rw [hneg, sub_eq_add_neg, Real.exp_add, Real.exp_neg, hm_exp, ← div_eq_mul_inv]
  exact div_le_div₀ (Real.exp_pos v).le (taylorExp7_le_exp hv) (by positivity) hpow

/-- Exact integer-order upper Gamma integral `∫_{b}^∞ z^k e^{-z} dz = k! e^{-b} ∑_{j=0}^k b^j / j!`. -/
private lemma integral_Ioi_pow_mul_exp_neg (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ z in Ioi b, z ^ k * rexp (-z)) =
      (k ! : ℝ) * rexp (-b) * ∑ j ∈ Finset.range (k + 1), b ^ j / (j ! : ℝ) := by
  let Q : ℝ → ℝ := fun z => ∑ j ∈ Finset.range (k + 1), z ^ j / (j ! : ℝ)
  let F : ℝ → ℝ := fun z => -(k ! : ℝ) * rexp (-z) * Q z
  have hderiv : ∀ z ∈ Ici b, HasDerivAt F (z ^ k * rexp (-z)) z := by
    intro z _
    have hd_Q : HasDerivAt Q (∑ j ∈ Finset.range k, z ^ j / (j ! : ℝ)) z := by
      have hd_sum : HasDerivAt Q
          (∑ j ∈ Finset.range (k + 1), ((j : ℝ) * z ^ (j - 1)) / (j ! : ℝ)) z := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        exact ((hasDerivAt_id z).pow j |>.congr_deriv (by simp)).div_const (j ! : ℝ)
      refine hd_sum.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hj_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hj_ne]
    have hd_exp : HasDerivAt (fun w => -(k ! : ℝ) * rexp (-w)) ((k ! : ℝ) * rexp (-z)) z := by
      have h1 : HasDerivAt (fun w => rexp (-w)) (-rexp (-z)) z := by
        simpa using (hasDerivAt_id z).neg.exp
      exact (h1.const_mul (-(k ! : ℝ))).congr_deriv (by ring)
    refine (hd_exp.mul hd_Q).congr_deriv ?_
    have hQ_sub : Q z - ∑ j ∈ Finset.range k, z ^ j / (j ! : ℝ) = z ^ k / (k ! : ℝ) := by
      dsimp [Q]
      rw [Finset.sum_range_succ]
      ring
    have hfact_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc (k ! : ℝ) * rexp (-z) * Q z + -(k ! : ℝ) * rexp (-z) * ∑ j ∈ Finset.range k, z ^ j / (j ! : ℝ)
        = (k ! : ℝ) * rexp (-z) * (Q z - ∑ j ∈ Finset.range k, z ^ j / (j ! : ℝ)) := by ring
      _ = (k ! : ℝ) * rexp (-z) * (z ^ k / (k ! : ℝ)) := by rw [hQ_sub]
      _ = z ^ k * rexp (-z) := by field_simp [hfact_ne]
  have htend_term : ∀ j : ℕ, Tendsto (fun z : ℝ => z ^ j * rexp (-z)) atTop (𝓝 0) := by
    intro j
    refine squeeze_zero_norm' ?_
      (by simpa using tendsto_const_nhds (x := ((j + 1)! : ℝ)).mul tendsto_inv_atTop_zero)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    have hsum := Real.sum_le_exp_of_nonneg hz.le (j + 2)
    have hterm : z ^ (j + 1) / ((j + 1)! : ℝ) ≤ ∑ i ∈ Finset.range (j + 2), z ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (fun i _ => (by positivity : (0 : ℝ) ≤ z ^ i / (i ! : ℝ)))
        (Finset.mem_range.mpr (by omega))
    have hle : z ^ (j + 1) / ((j + 1)! : ℝ) ≤ rexp z := hterm.trans hsum
    have hw_pos : 0 ≤ rexp (-z) * (((j + 1)! : ℝ) / z) :=
      mul_nonneg (Real.exp_pos (-z)).le (div_nonneg (Nat.cast_nonneg ((j + 1)!)) hz.le)
    have hmul := mul_le_mul_of_nonneg_right hle hw_pos
    have hfact_ne : (((j + 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hexp_cancel : rexp z * (rexp (-z) * (((j + 1)! : ℝ) / z)) = ((j + 1)! : ℝ) * z⁻¹ := by
      calc rexp z * (rexp (-z) * (((j + 1)! : ℝ) / z))
          = (rexp z * rexp (-z)) * (((j + 1)! : ℝ) * z⁻¹) := by ring
        _ = ((j + 1)! : ℝ) * z⁻¹ := by rw [← Real.exp_add]; simp
    have hlhs_cancel : z ^ (j + 1) / ((j + 1)! : ℝ) * (rexp (-z) * (((j + 1)! : ℝ) / z)) =
        z ^ j * rexp (-z) := by
      rw [pow_succ]
      field_simp [hfact_ne, hz.ne']
    rw [hlhs_cancel, hexp_cancel] at hmul
    exact hmul
  have htend_sum : ∀ m : ℕ,
      Tendsto (fun z : ℝ => ∑ j ∈ Finset.range m, (-(k ! : ℝ) / (j ! : ℝ)) * (z ^ j * rexp (-z)))
        atTop (𝓝 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      simpa using ih.add (tendsto_const_nhds.mul (htend_term m))
  have htend : Tendsto F atTop (𝓝 0) := by
    have hF_eq : F = fun z => ∑ j ∈ Finset.range (k + 1),
        (-(k ! : ℝ) / (j ! : ℝ)) * (z ^ j * rexp (-z)) := by
      ext z
      dsimp [F, Q]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hF_eq]
    exact htend_sum (k + 1)
  have hint : IntegrableOn (fun z => z ^ k * rexp (-z)) (Ioi b) := by
    have h := integrableOn_rpow_mul_exp_neg_Ioi (p := (k : ℝ) + 1) (by positivity)
    refine (h.mono_set (Ioi_subset_Ioi hb.le)).congr_fun (fun z _ => ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  dsimp [F, Q]
  ring

/-- **Unconditional Sub-`2` Certificate at `n = 26` (Theorem 1.3-1.4(2)):**
`C_Delta 26 < 2` (`numerically 1.984449075810... < 2`). -/
theorem C_Delta_26_lt_two : C_Delta 26 < 2 := by
  have hn26 : 1 ≤ 26 := by decide
  have hrho_eq : linRho 26 = (13 : ℝ) ^ (1 / 12 : ℝ) := by
    rw [linRho_ne_two (by decide)]
    norm_num
  have hrho_lo : (619 / 500 : ℝ) < linRho 26 := by
    rw [hrho_eq]
    have hpow : ((619 / 500 : ℝ) ^ (12 : ℕ)) < 13 := by norm_num
    have h1 : ((619 / 500 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) < (13 : ℝ) ^ (1 / 12 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    have hexp1 : ((12 : ℕ) : ℝ) * (1 / 12 : ℝ) = 1 := by push_cast; norm_num
    rwa [hexp1, Real.rpow_one] at h1
  have hrho_hi : linRho 26 < (2477 / 2000 : ℝ) := by
    rw [hrho_eq]
    have hpow : (13 : ℝ) < (2477 / 2000 : ℝ) ^ (12 : ℕ) := by norm_num
    have h1 : (13 : ℝ) ^ (1 / 12 : ℝ) < ((2477 / 2000 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) hpow (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    have hexp1 : ((12 : ℕ) : ℝ) * (1 / 12 : ℝ) = 1 := by push_cast; norm_num
    rwa [hexp1, Real.rpow_one] at h1
  have ha_lo : (123 / 10 : ℝ) < linRoot 26 := by
    rw [← linRootGap_lt_zero_iff hn26 (by norm_num)]
    unfold linRootGapRho
    have hexp1 : rexp (-(linRho 26 - 1) * (123 / 10 : ℝ)) <
        rexp (-((619 / 500 - 1) * (123 / 10 : ℝ))) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hexp2 := exp_neg_le_of_split 2
      (x := (619 / 500 - 1) * (123 / 10 : ℝ)) (u := 4637 / 5000) (by norm_num) (by norm_num)
    have hnum : ((27182818283 / 10000000000 : ℝ) ^ 2 * taylorExp7 (4637 / 5000))⁻¹ <
        1 - 2 * (123 / 10 : ℝ) / (26 : ℕ) := by
      unfold taylorExp7
      norm_num
    linarith
  have ha_hi : linRoot 26 < (308 / 25 : ℝ) := by
    rw [← linRootGap_pos_iff hn26 (by norm_num)]
    unfold linRootGapRho
    have hexp1 : rexp (-((2477 / 2000 - 1) * (308 / 25 : ℝ))) <
        rexp (-(linRho 26 - 1) * (308 / 25 : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hexp2 := le_exp_neg_of_split 3
      (x := (2477 / 2000 - 1) * (308 / 25 : ℝ)) (v := 771 / 12500) (by norm_num) (by norm_num)
    have hnum : 1 - 2 * (308 / 25 : ℝ) / (26 : ℕ) <
        taylorExp7 (771 / 12500) / (27182818286 / 10000000000 : ℝ) ^ 3 := by
      unfold taylorExp7
      norm_num
    linarith
  -- Now bound `C_Delta 26` using `(123 / 10) < linRoot 26 < (308 / 25)` and `hrho_lo`, `hrho_hi`.
  unfold C_Delta linHeatObjective linHeatObjectiveRho
  have hG26 : Real.Gamma (((26 : ℕ) : ℝ) / 2) = (12 ! : ℝ) := by
    rw [show (((26 : ℕ) : ℝ) / 2) = ((12 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  rw [hG26]
  set a : ℝ := linRoot 26
  set b : ℝ := linRho 26 * a
  set b_lo : ℝ := (619 / 500 : ℝ) * (123 / 10 : ℝ)
  set b_hi : ℝ := (2477 / 2000 : ℝ) * (308 / 25 : ℝ)
  have hb_gt : b_lo < b := mul_lt_mul'' hrho_lo ha_lo (by norm_num) (by norm_num)
  have ha_pos : 0 < a := linRoot_pos hn26
  have hrpow13 : b ^ (((26 : ℕ) : ℝ) / 2) = b ^ (13 : ℕ) := by
    rw [show (((26 : ℕ) : ℝ) / 2) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- Bound Term 1 using `a ↦ a^13 * exp(-a)` increasing on `(0, 13]` and `linRho 26 < 2477 / 2000`.
  have ht1_le : 2 * b ^ (((26 : ℕ) : ℝ) / 2) * rexp (-a) / ((26 : ℕ) : ℝ) ≤
      2 * b_hi ^ (13 : ℕ) * ((27182818283 / 10000000000 : ℝ) ^ 12 * taylorExp7 (8 / 25))⁻¹ / 26 := by
    rw [hrpow13]
    have hpsi := strictMonoOn_rpow_mul_exp_neg (p := 13) (by norm_num)
      ⟨ha_pos, ha_hi.le.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ ha_hi
    simp only [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpsi
    have hb_pow : b ^ (13 : ℕ) * rexp (-a) < b_hi ^ (13 : ℕ) * rexp (-(308 / 25 : ℝ)) := by
      calc (linRho 26 * a) ^ (13 : ℕ) * rexp (-a)
          = (linRho 26) ^ (13 : ℕ) * (a ^ (13 : ℕ) * rexp (-a)) := by ring
        _ < (2477 / 2000 : ℝ) ^ (13 : ℕ) * ((308 / 25 : ℝ) ^ (13 : ℕ) * rexp (-(308 / 25 : ℝ))) :=
            mul_lt_mul'' (pow_lt_pow_left₀ hrho_hi (linRho_pos hn26).le (by decide))
              hpsi (by positivity) (by positivity)
        _ = b_hi ^ (13 : ℕ) * rexp (-(308 / 25 : ℝ)) := by dsimp [b_hi]; ring
    have hexp_a := exp_neg_le_of_split 12 (x := (308 / 25 : ℝ)) (u := 8 / 25)
      (by norm_num) (by norm_num)
    have hprod : b ^ (13 : ℕ) * rexp (-a) ≤
        b_hi ^ (13 : ℕ) * ((27182818283 / 10000000000 : ℝ) ^ 12 * taylorExp7 (8 / 25))⁻¹ :=
      hb_pow.le.trans (mul_le_mul_of_nonneg_left hexp_a (by positivity))
    push_cast
    linarith
  -- Bound Term 2 using `b > b_lo` and exact polynomial Gamma tail at `k = 12`.
  have ht2_le : (∫ z in Ioi b, z ^ (((26 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) ≤
      (12 ! : ℝ) * ((27182818283 / 10000000000 : ℝ) ^ 15 * taylorExp7 (1137 / 5000))⁻¹ *
        ∑ j ∈ Finset.range 13, b_lo ^ j / (j ! : ℝ) := by
    have hcongr : EqOn (fun z : ℝ => z ^ (((26 : ℕ) : ℝ) / 2 - 1) * rexp (-z))
        (fun z : ℝ => z ^ (12 : ℕ) * rexp (-z)) (Ioi b) := by
      intro z _
      dsimp only
      rw [show (((26 : ℕ) : ℝ) / 2 - 1) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hint_blo : IntegrableOn (fun z : ℝ => z ^ (12 : ℕ) * rexp (-z)) (Ioi b_lo) := by
      have h := integrableOn_rpow_mul_exp_neg_Ioi (p := 13) (by norm_num)
      refine (h.mono_set (Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ b_lo))).congr_fun
        (fun z _ => ?_) measurableSet_Ioi
      dsimp only
      rw [show (13 : ℝ) - 1 = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hmono_set : (∫ z in Ioi b, z ^ (12 : ℕ) * rexp (-z)) ≤
        ∫ z in Ioi b_lo, z ^ (12 : ℕ) * rexp (-z) := by
      refine setIntegral_mono_set hint_blo ?_ (Eventually.of_forall (Ioi_subset_Ioi hb_gt.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz_pos : 0 < z := lt_trans (by positivity : (0 : ℝ) < b_lo) hz
      positivity
    rw [integral_Ioi_pow_mul_exp_neg 12 (by positivity : (0 : ℝ) < b_lo)] at hmono_set
    have hexp_blo := exp_neg_le_of_split 15 (x := b_lo) (u := 1137 / 5000)
      (by dsimp [b_lo]; norm_num) (by norm_num)
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range 13, b_lo ^ j / (j ! : ℝ) :=
      Finset.sum_nonneg fun j _ => by positivity
    calc (∫ z in Ioi b, z ^ (12 : ℕ) * rexp (-z))
        ≤ (12 ! : ℝ) * rexp (-b_lo) * ∑ j ∈ Finset.range 13, b_lo ^ j / (j ! : ℝ) := hmono_set
      _ ≤ (12 ! : ℝ) * ((27182818283 / 10000000000 : ℝ) ^ 15 * taylorExp7 (1137 / 5000))⁻¹ *
            ∑ j ∈ Finset.range 13, b_lo ^ j / (j ! : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hsum_nonneg
          exact mul_le_mul_of_nonneg_left hexp_blo (by positivity)
  -- Combine both rational bounds and finish by `norm_num`.
  have hcomb : (12 ! : ℝ)⁻¹ *
      (2 * b ^ (((26 : ℕ) : ℝ) / 2) * rexp (-a) / ((26 : ℕ) : ℝ) +
        ∫ z in Ioi b, z ^ (((26 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) ≤
      (12 ! : ℝ)⁻¹ *
        (2 * b_hi ^ (13 : ℕ) *
            ((27182818283 / 10000000000 : ℝ) ^ 12 * taylorExp7 (8 / 25))⁻¹ / 26 +
          (12 ! : ℝ) * ((27182818283 / 10000000000 : ℝ) ^ 15 * taylorExp7 (1137 / 5000))⁻¹ *
            ∑ j ∈ Finset.range 13, b_lo ^ j / (j ! : ℝ)) :=
    mul_le_mul_of_nonneg_left (add_le_add ht1_le ht2_le) (by positivity)
  refine lt_of_le_of_lt hcomb ?_
  dsimp [b_lo, b_hi, taylorExp7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  norm_num

/-- Rational multiple formula `Γ(m + 1/2) = (∏_{k < m} (k + 1/2)) * √π`. -/
private lemma gamma_nat_add_half_eq (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2) = (∏ k ∈ Finset.range m, ((k : ℝ) + 1 / 2)) * Real.sqrt π := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.prod_empty, one_mul]
    exact gamma_half
  | succ m ih =>
    rw [Nat.cast_succ, show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

/-- **Unconditional Super-`2` Certificate & Refutation at `n = 27`
(Repaired Theorem 1.3-1.4(2)):**
`2 < C_Delta 27` (`numerically 2 < 2.010690395785...`), refuting sub-`2κ` extinction at `n = 27`. -/
theorem two_lt_C_Delta_27 : 2 < C_Delta 27 := by
  have hn27 : 1 ≤ 27 := by decide
  set a0 : ℝ := 64 / 5
  set s0 : ℝ := 397 / 100
  set b0 : ℝ := s0 ^ 2
  set rho_lo : ℝ := b0 / a0
  have ha0_pos : 0 < a0 := by dsimp [a0]; norm_num
  have hrho_lo_gt1 : 1 < rho_lo := by dsimp [rho_lo, b0, s0, a0]; norm_num
  have hrho_lt : rho_lo < linRho 27 := by
    rw [linRho_ne_two (by decide)]
    have hpow : rho_lo ^ (25 : ℕ) < ((27 : ℝ) / 2) ^ (2 : ℕ) := by
      dsimp [rho_lo, b0, s0, a0]
      norm_num
    have h1 : (rho_lo ^ (25 : ℕ)) ^ (1 / 25 : ℝ) < (((27 : ℝ) / 2) ^ (2 : ℕ)) ^ (1 / 25 : ℝ) :=
      Real.rpow_lt_rpow (by dsimp [rho_lo, b0, s0, a0]; positivity) hpow (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by dsimp [rho_lo, b0, s0, a0]; positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    have hexp25 : ((25 : ℕ) : ℝ) * (1 / 25 : ℝ) = 1 := by push_cast; norm_num
    rw [hexp25, Real.rpow_one] at h1
    convert h1 using 2
    push_cast
    norm_num
  -- Variational step: `C_Delta 27 ≥ linHeatObjective 27 a0 > linHeatObjectiveRho 27 rho_lo a0`.
  have hvar1 : linHeatObjective 27 a0 ≤ C_Delta 27 := linHeatObjective_le_C_Delta hn27 ha0_pos
  have hvar2 : linHeatObjectiveRho 27 rho_lo a0 < linHeatObjective 27 a0 :=
    strictMonoOn_linHeatObjectiveRho_rho hn27 ha0_pos hrho_lo_gt1 (one_lt_linRho hn27) hrho_lt
  suffices hcert : 2 ≤ linHeatObjectiveRho 27 rho_lo a0 from lt_of_le_of_lt hcert (lt_of_lt_of_le hvar2 hvar1)
  unfold linHeatObjectiveRho
  have hb0_eq : rho_lo * a0 = b0 := div_mul_cancel₀ b0 ha0_pos.ne'
  rw [hb0_eq]
  -- Lower bound the Gamma tail on `[b0, 36] ⊆ (b0, ∞)` by an 8-term telescoping antiderivative.
  let P8 : ℝ → ℝ := fun z =>
    -rexp (-z) * ∑ j ∈ Finset.range 8,
      (Real.Gamma (27 / 2 : ℝ) / Real.Gamma ((27 / 2 : ℝ) - (j : ℝ))) *
        z ^ ((25 / 2 : ℝ) - (j : ℝ))
  have hder_P8 : ∀ z : ℝ, 0 < z →
      HasDerivAt P8
        (z ^ (25 / 2 : ℝ) * rexp (-z) -
          (Real.Gamma (27 / 2 : ℝ) / Real.Gamma (11 / 2 : ℝ)) * z ^ (9 / 2 : ℝ) * rexp (-z)) z := by
    intro z hz
    let S8 : ℝ → ℝ := fun w => ∑ j ∈ Finset.range 8,
      (Real.Gamma (27 / 2 : ℝ) / Real.Gamma ((27 / 2 : ℝ) - (j : ℝ))) *
        w ^ ((25 / 2 : ℝ) - (j : ℝ))
    have hd_S8 : HasDerivAt S8
        (∑ j ∈ Finset.range 8,
          (Real.Gamma (27 / 2 : ℝ) / Real.Gamma ((27 / 2 : ℝ) - (j : ℝ))) *
            (((25 / 2 : ℝ) - (j : ℝ)) * z ^ (((25 / 2 : ℝ) - (j : ℝ)) - 1))) z := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact (((hasDerivAt_id z).rpow_const (Or.inl hz.ne') |>.congr_deriv (by simp)).const_mul _)
    have hd_exp : HasDerivAt (fun w => -rexp (-w)) (rexp (-z)) z := by
      have h1 : HasDerivAt (fun w => rexp (-w)) (-rexp (-z)) z := by
        simpa using (hasDerivAt_id z).neg.exp
      exact h1.neg.congr_deriv (by ring)
    refine (hd_exp.mul hd_S8).congr_deriv ?_
    -- Telescope the 8-term sum explicitly using `Real.Gamma_add_one`.
    have hstep : ∀ j ∈ Finset.range 8,
        (Real.Gamma (27 / 2 : ℝ) / Real.Gamma ((27 / 2 : ℝ) - (j : ℝ))) *
          (((25 / 2 : ℝ) - (j : ℝ)) * z ^ (((25 / 2 : ℝ) - (j : ℝ)) - 1)) =
        (Real.Gamma (27 / 2 : ℝ) / Real.Gamma ((27 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ))) *
          z ^ ((25 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
      intro j hj
      have hj_lt : j < 8 := Finset.mem_range.mp hj
      have hj_real : (j : ℝ) < 8 := by exact_mod_cast hj_lt
      have harg_pos : 0 < (27 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hG_rec : Real.Gamma ((27 / 2 : ℝ) - (j : ℝ)) =
          ((25 / 2 : ℝ) - (j : ℝ)) * Real.Gamma ((27 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
        have h1 : (27 / 2 : ℝ) - (j : ℝ) = ((27 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)) + 1 := by
          push_cast; ring
        have h2 : (25 / 2 : ℝ) - (j : ℝ) = (27 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [h1, h2, Real.Gamma_add_one harg_pos.ne']
      have hsub_ne : (25 / 2 : ℝ) - (j : ℝ) ≠ 0 := by linarith
      have hexp_eq : ((25 / 2 : ℝ) - (j : ℝ)) - 1 = (25 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp_eq, hG_rec]
      calc (Real.Gamma (27 / 2 : ℝ) /
              (((25 / 2 : ℝ) - (j : ℝ)) * Real.Gamma ((27 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)))) *
              (((25 / 2 : ℝ) - (j : ℝ)) * z ^ ((25 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)))
          = ((((25 / 2 : ℝ) - (j : ℝ)) * Real.Gamma (27 / 2 : ℝ)) /
              (((25 / 2 : ℝ) - (j : ℝ)) * Real.Gamma ((27 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)))) *
              z ^ ((25 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)) := by ring
        _ = (Real.Gamma (27 / 2 : ℝ) / Real.Gamma ((27 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ))) *
              z ^ ((25 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
            rw [mul_div_mul_left _ _ hsub_ne]
    rw [Finset.sum_congr rfl hstep]
    dsimp [S8]
    nth_rw 1 [Finset.sum_range_succ']
    nth_rw 2 [Finset.sum_range_succ]
    simp only [Nat.cast_zero, sub_zero, div_self (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 27 / 2)).ne',
      one_mul]
    norm_num
    ring
  have hb0_pos : 0 < b0 := by dsimp [b0, s0]; norm_num
  have hb0_lt36 : b0 ≤ 36 := by dsimp [b0, s0]; norm_num
  have htail_lb : P8 36 - P8 b0 ≤ ∫ z in Ioi b0, z ^ (((27 : ℕ) : ℝ) / 2 - 1) * rexp (-z) := by
    have hint_all : IntegrableOn (fun z : ℝ => z ^ (((27 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) (Ioi b0) :=
      (integrableOn_rpow_mul_exp_neg_Ioi (p := 27 / 2) (by norm_num)).mono_set
        (Ioi_subset_Ioi hb0_pos.le) |>.congr_fun (fun z _ => by norm_num) measurableSet_Ioi
    have hsub_set : (∫ z in Ioc b0 36, z ^ (((27 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) ≤
        ∫ z in Ioi b0, z ^ (((27 : ℕ) : ℝ) / 2 - 1) * rexp (-z) := by
      refine setIntegral_mono_set hint_all ?_ (Eventually.of_forall fun _ hz => Ioc_subset_Ioi_self hz)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz_pos : 0 < z := lt_trans hb0_pos hz
      exact mul_nonneg (Real.rpow_pos_of_pos hz_pos _).le (Real.exp_pos _).le
    rw [← intervalIntegral.integral_of_le hb0_lt36] at hsub_set
    have hcont_P8 : ContinuousOn P8 (uIcc b0 36) := by
      rw [uIcc_of_le hb0_lt36]
      exact fun z hz => (hder_P8 z (lt_of_lt_of_le hb0_pos hz.1)).continuousAt.continuousWithinAt
    have hcont_P8' : ContinuousOn (fun z : ℝ =>
        z ^ (25 / 2 : ℝ) * rexp (-z) -
          (Real.Gamma (27 / 2 : ℝ) / Real.Gamma (11 / 2 : ℝ)) * z ^ (9 / 2 : ℝ) * rexp (-z))
        (uIcc b0 36) := by
      rw [uIcc_of_le hb0_lt36]
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le hb0_pos hz.1
      exact (((continuousAt_id.rpow_const (Or.inl hz_pos.ne')).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt).sub
        ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hz_pos.ne'))).mul
          (Real.continuous_exp.comp continuous_neg).continuousAt)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hder_P8 z (lt_of_lt_of_le hb0_pos (uIcc_of_le hb0_lt36 ▸ hz).1))
      hcont_P8'.intervalIntegrable
    have hmono_iv : (∫ z in b0..36,
        (z ^ (25 / 2 : ℝ) * rexp (-z) -
          (Real.Gamma (27 / 2 : ℝ) / Real.Gamma (11 / 2 : ℝ)) * z ^ (9 / 2 : ℝ) * rexp (-z))) ≤
        ∫ z in b0..36, z ^ (((27 : ℕ) : ℝ) / 2 - 1) * rexp (-z) := by
      apply intervalIntegral.integral_mono_on hb0_lt36 hcont_P8'.intervalIntegrable
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb0_lt36).mpr
          (hint_all.mono_set Ioc_subset_Ioi_self))
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le hb0_pos hz.1
      have hG_pos1 : 0 < Real.Gamma (27 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      have hG_pos2 : 0 < Real.Gamma (11 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      have hrem_nonneg : 0 ≤ (Real.Gamma (27 / 2 : ℝ) / Real.Gamma (11 / 2 : ℝ)) *
          z ^ (9 / 2 : ℝ) * rexp (-z) := by
        have : 0 < z ^ (9 / 2 : ℝ) := Real.rpow_pos_of_pos hz_pos _
        positivity
      rw [show (((27 : ℕ) : ℝ) / 2 - 1) = (25 / 2 : ℝ) by norm_num]
      linarith
    linarith
  -- Rationalize powers of `b0 = s0^2` and `36 = 6^2`, plus `√π ∈ (17724/10000, 17725/10000)`.
  have hsqrt_pi_hi : Real.sqrt π < 17725 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact lt_trans Real.pi_lt_d6 (by norm_num)
  have hsqrt_pi_lo : 17724 / 10000 < Real.sqrt π := by
    rw [Real.lt_sqrt (by norm_num)]
    exact lt_trans (by norm_num) Real.pi_gt_d6
  have hb0_pow : ∀ m : ℕ, b0 ^ (((m : ℝ)) / 2) = s0 ^ m := by
    intro m
    dsimp [b0]
    have hs0_pos : 0 < s0 := by dsimp [s0]; norm_num
    rw [← Real.rpow_natCast s0 2, ← Real.rpow_mul hs0_pos.le]
    have hexp_m : ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) := by push_cast; ring
    rw [hexp_m, Real.rpow_natCast]
  have h36_pow : ∀ m : ℕ, (36 : ℝ) ^ (((m : ℝ)) / 2) = (6 : ℝ) ^ m := by
    intro m
    rw [show (36 : ℝ) = (6 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (6 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    have hexp_m : ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) := by push_cast; ring
    rw [hexp_m, Real.rpow_natCast]
  have hG27_pos : 0 < Real.Gamma (((27 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hcomb_1 :
      (Real.Gamma (((27 : ℕ) : ℝ) / 2))⁻¹ *
        (2 * b0 ^ (((27 : ℕ) : ℝ) / 2) * rexp (-a0) / ((27 : ℕ) : ℝ) + (P8 36 - P8 b0)) ≤
      (Real.Gamma (((27 : ℕ) : ℝ) / 2))⁻¹ *
        (2 * b0 ^ (((27 : ℕ) : ℝ) / 2) * rexp (-a0) / ((27 : ℕ) : ℝ) +
          ∫ z in Ioi b0, z ^ (((27 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl htail_lb) (inv_pos.mpr hG27_pos).le
  refine le_trans ?_ hcomb_1
  -- Cancel `Γ(27/2)` and evaluate each `Γ(m + 1/2)` in terms of `√π`.
  have hlhs_simp :
      (Real.Gamma (((27 : ℕ) : ℝ) / 2))⁻¹ *
        (2 * b0 ^ (((27 : ℕ) : ℝ) / 2) * rexp (-a0) / ((27 : ℕ) : ℝ) + (P8 36 - P8 b0)) =
      (2 * s0 ^ (27 : ℕ) * rexp (-a0) / 27) / Real.Gamma ((13 : ℝ) + 1 / 2) +
        rexp (-b0) * (∑ j ∈ Finset.range 8,
          s0 ^ (25 - 2 * j) / Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2)) -
        rexp (-36) * (∑ j ∈ Finset.range 8,
          (6 : ℝ) ^ (25 - 2 * j) / Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2)) := by
    have h27_split : (27 : ℝ) / 2 = (13 : ℝ) + 1 / 2 := by norm_num
    have hG27_ne : Real.Gamma ((27 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hb27 : b0 ^ (27 / 2 : ℝ) = s0 ^ (27 : ℕ) := by simpa using hb0_pow 27
    dsimp [P8]
    rw [hb27]
    have hsum_b0 : ∑ j ∈ Finset.range 8,
        (Real.Gamma (27 / 2 : ℝ) / Real.Gamma ((27 / 2 : ℝ) - (j : ℝ))) *
          b0 ^ ((25 / 2 : ℝ) - (j : ℝ)) =
        Real.Gamma (27 / 2 : ℝ) * ∑ j ∈ Finset.range 8,
          s0 ^ (25 - 2 * j) / Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < 8 := Finset.mem_range.mp hj
      have hexp_j : (25 / 2 : ℝ) - (j : ℝ) = (((25 - 2 * j : ℕ) : ℝ)) / 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
      have hG_j : (27 / 2 : ℝ) - (j : ℝ) = (((13 - j : ℕ) : ℝ)) + 1 / 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hexp_j, hb0_pow (25 - 2 * j), hG_j]
      ring
    have hsum_36 : ∑ j ∈ Finset.range 8,
        (Real.Gamma (27 / 2 : ℝ) / Real.Gamma ((27 / 2 : ℝ) - (j : ℝ))) *
          (36 : ℝ) ^ ((25 / 2 : ℝ) - (j : ℝ)) =
        Real.Gamma (27 / 2 : ℝ) * ∑ j ∈ Finset.range 8,
          (6 : ℝ) ^ (25 - 2 * j) / Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < 8 := Finset.mem_range.mp hj
      have hexp_j : (25 / 2 : ℝ) - (j : ℝ) = (((25 - 2 * j : ℕ) : ℝ)) / 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
      have hG_j : (27 / 2 : ℝ) - (j : ℝ) = (((13 - j : ℕ) : ℝ)) + 1 / 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hexp_j, h36_pow (25 - 2 * j), hG_j]
      ring
    rw [hsum_b0, hsum_36]
    rw [h27_split] at hG27_ne ⊢
    field_simp [hG27_ne]
    ring
  rw [hlhs_simp]
  have hexp_a0 := le_exp_neg_of_split 13 (x := a0) (v := 1 / 5) (by dsimp [a0]; norm_num) (by norm_num)
  have hexp_b0 := le_exp_neg_of_split 16 (x := b0) (v := 2391 / 10000)
    (by dsimp [b0, s0]; norm_num) (by norm_num)
  have hexp_36 := exp_neg_le_of_split 36 (x := 36) (u := 0) (by norm_num) (by norm_num)
  have hG13_eq : Real.Gamma ((13 : ℝ) + 1 / 2) =
      (∏ k ∈ Finset.range 13, ((k : ℝ) + 1 / 2)) * Real.sqrt π := by
    simpa using gamma_nat_add_half_eq 13
  have ht1_lb :
      (2 * s0 ^ (27 : ℕ) * (taylorExp7 (1 / 5) / (27182818286 / 10000000000 : ℝ) ^ 13) / 27) /
        ((∏ k ∈ Finset.range 13, ((k : ℝ) + 1 / 2)) * (17725 / 10000 : ℝ)) ≤
      (2 * s0 ^ (27 : ℕ) * rexp (-a0) / 27) / Real.Gamma ((13 : ℝ) + 1 / 2) := by
    rw [hG13_eq]
    have hprod_pos : 0 < ∏ k ∈ Finset.range 13, ((k : ℝ) + 1 / 2) :=
      Finset.prod_pos fun k _ => by positivity
    apply div_le_div₀ (by dsimp [s0, taylorExp7]; positivity)
    · have hs0_pos : 0 ≤ 2 * s0 ^ (27 : ℕ) := by dsimp [s0]; positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_a0 hs0_pos) (by norm_num)
    · exact mul_pos hprod_pos (Real.sqrt_pos.mpr Real.pi_pos)
    · exact mul_le_mul_of_nonneg_left hsqrt_pi_hi.le hprod_pos.le
  have hsum_b0_lb :
      ∑ j ∈ Finset.range 8,
        s0 ^ (25 - 2 * j) /
          ((∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2)) * (17725 / 10000 : ℝ)) ≤
      ∑ j ∈ Finset.range 8,
        s0 ^ (25 - 2 * j) / Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [gamma_nat_add_half_eq (13 - j)]
    have hprod_pos : 0 < ∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2) :=
      Finset.prod_pos fun k _ => by positivity
    exact div_le_div_of_nonneg_left (by dsimp [s0]; positivity)
      (mul_pos hprod_pos (Real.sqrt_pos.mpr Real.pi_pos))
      (mul_le_mul_of_nonneg_left hsqrt_pi_hi.le hprod_pos.le)
  have hsum_36_ub :
      ∑ j ∈ Finset.range 8,
        (6 : ℝ) ^ (25 - 2 * j) / Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2) ≤
      ∑ j ∈ Finset.range 8,
        (6 : ℝ) ^ (25 - 2 * j) /
          ((∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2)) * (17724 / 10000 : ℝ)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [gamma_nat_add_half_eq (13 - j)]
    have hprod_pos : 0 < ∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2) :=
      Finset.prod_pos fun k _ => by positivity
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos hprod_pos (by norm_num))
      (mul_le_mul_of_nonneg_left hsqrt_pi_lo.le hprod_pos.le)
  have hsum_b0_nonneg : 0 ≤ ∑ j ∈ Finset.range 8,
      s0 ^ (25 - 2 * j) /
        ((∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2)) * (17725 / 10000 : ℝ)) :=
    Finset.sum_nonneg fun j _ => by
      have : 0 < ∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2) :=
        Finset.prod_pos fun k _ => by positivity
      dsimp [s0]; positivity
  have hsum_36_nonneg : 0 ≤ ∑ j ∈ Finset.range 8,
      (6 : ℝ) ^ (25 - 2 * j) / Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2) :=
    Finset.sum_nonneg fun j _ => by
      have : 0 < Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
  have hmid_lb :
      (taylorExp7 (2391 / 10000) / (27182818286 / 10000000000 : ℝ) ^ 16) *
        (∑ j ∈ Finset.range 8,
          s0 ^ (25 - 2 * j) /
            ((∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2)) * (17725 / 10000 : ℝ))) ≤
      rexp (-b0) * (∑ j ∈ Finset.range 8,
        s0 ^ (25 - 2 * j) / Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2)) :=
    mul_le_mul hexp_b0 hsum_b0_lb hsum_b0_nonneg (Real.exp_pos _).le
  have hrem_ub :
      rexp (-36) * (∑ j ∈ Finset.range 8,
        (6 : ℝ) ^ (25 - 2 * j) / Real.Gamma (((13 - j : ℕ) : ℝ) + 1 / 2)) ≤
      ((27182818283 / 10000000000 : ℝ) ^ 36 * taylorExp7 0)⁻¹ *
        (∑ j ∈ Finset.range 8,
          (6 : ℝ) ^ (25 - 2 * j) /
            ((∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2)) * (17724 / 10000 : ℝ))) :=
    mul_le_mul hexp_36 hsum_36_ub hsum_36_nonneg
      (inv_pos.mpr (mul_pos (by positivity) (taylorExp7_pos le_rfl))).le
  suffices hrat :
      (2 : ℝ) ≤
        (2 * s0 ^ (27 : ℕ) * (taylorExp7 (1 / 5) / (27182818286 / 10000000000 : ℝ) ^ 13) / 27) /
          ((∏ k ∈ Finset.range 13, ((k : ℝ) + 1 / 2)) * (17725 / 10000 : ℝ)) +
        (taylorExp7 (2391 / 10000) / (27182818286 / 10000000000 : ℝ) ^ 16) *
          (∑ j ∈ Finset.range 8,
            s0 ^ (25 - 2 * j) /
              ((∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2)) * (17725 / 10000 : ℝ))) -
        ((27182818283 / 10000000000 : ℝ) ^ 36 * taylorExp7 0)⁻¹ *
          (∑ j ∈ Finset.range 8,
            (6 : ℝ) ^ (25 - 2 * j) /
              ((∏ k ∈ Finset.range (13 - j), ((k : ℝ) + 1 / 2)) * (17724 / 10000 : ℝ))) by
    linarith
  dsimp [s0, taylorExp7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  norm_num

/-- Global Stirling lower bound `√(π * n) ≤ A_n n` for the ball-to-heat comparison factor `A_n`
(`Defs.lean`) across all dimensions `n ≥ 1`. -/
theorem sqrt_pi_mul_le_A_n {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (π * (n : ℝ)) ≤ A_n n := by
  unfold A_n
  let p : ℝ := (n : ℝ) / 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp_pos : 0 < p := by positivity
  -- Step 1: Log-convexity of `Γ` at `p` and `p + 1` gives `Γ(p + 1/2)^2 ≤ (2 / n) * Γ(p + 1)^2`.
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := p) (t := p + 1) (a := 1 / 2) (b := 1 / 2)
    hp_pos (by positivity) (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (p + 1) = p + 1 / 2 := by ring
  rw [hmid] at hconv
  have hG_p : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp_pos
  have hG_p1 : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG_phalf : 0 < Real.Gamma (p + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hsq_conv : (Real.Gamma (p + 1 / 2)) ^ 2 ≤ Real.Gamma p * Real.Gamma (p + 1) := by
    calc (Real.Gamma (p + 1 / 2)) ^ 2
        ≤ (Real.Gamma p ^ (1 / 2 : ℝ) * Real.Gamma (p + 1) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hG_phalf.le hconv 2
      _ = (Real.Gamma p ^ (1 / 2 : ℝ)) ^ (2 : ℕ) *
            (Real.Gamma (p + 1) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := mul_pow _ _ 2
      _ = Real.Gamma p * Real.Gamma (p + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hG_p.le,
            ← Real.rpow_natCast, ← Real.rpow_mul hG_p1.le]
          norm_num [Real.rpow_one]
  have hG_rec : Real.Gamma (p + 1) = p * Real.Gamma p := Real.Gamma_add_one hp_pos.ne'
  have hphalf_le : Real.Gamma (p + 1 / 2) ≤ Real.sqrt (1 / p) * Real.Gamma (p + 1) := by
    rw [← Real.sqrt_sq hG_phalf.le, ← Real.sqrt_sq hG_p1.le, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have : (1 / p) * (Real.Gamma (p + 1)) ^ 2 = Real.Gamma p * Real.Gamma (p + 1) := by
      rw [hG_rec]; field_simp [hp_pos.ne']
    rwa [this]
  -- Step 2: Legendre duplication at `s = p + 1/2` gives `Γ(p + 1/2) * Γ(p + 1) = n! * 2^{-n} * √π`.
  have hdup := Real.Gamma_mul_Gamma_add_half (p + 1 / 2)
  have hs1 : (p + 1 / 2) + 1 / 2 = p + 1 := by ring
  have hs2 : 2 * (p + 1 / 2) = ((n : ℝ) + 1) := by dsimp [p]; ring
  have hs3 : 1 - ((n : ℝ) + 1) = -(n : ℝ) := by ring
  rw [hs1, hs2, hs3, Real.Gamma_nat_eq_factorial] at hdup
  -- Step 3: Combine with Stirling `√(2 * π * n) * (n / e)^n ≤ n!`.
  have hstirl := Stirling.le_factorial_stirling n
  have hprod_ge : Real.sqrt (2 * π * (n : ℝ)) * ((n : ℝ) / rexp 1) ^ n *
      (2 : ℝ) ^ (-(n : ℝ)) * Real.sqrt π ≤
      Real.sqrt (1 / p) * (Real.Gamma (p + 1)) ^ 2 := by
    calc Real.sqrt (2 * π * (n : ℝ)) * ((n : ℝ) / rexp 1) ^ n * (2 : ℝ) ^ (-(n : ℝ)) * Real.sqrt π
        ≤ (n ! : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) * Real.sqrt π := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right hstirl (by positivity)
      _ = Real.Gamma (p + 1 / 2) * Real.Gamma (p + 1) := hdup.symm
      _ ≤ (Real.sqrt (1 / p) * Real.Gamma (p + 1)) * Real.Gamma (p + 1) :=
          mul_le_mul_of_nonneg_right hphalf_le hG_p1.le
      _ = Real.sqrt (1 / p) * (Real.Gamma (p + 1)) ^ 2 := by ring
  -- Step 4: Multiply both sides by `(2 * e / n)^n` and cancel `√(2 / n)`.
  have hscale_pos : 0 < (2 * rexp 1 / (n : ℝ)) ^ n := by positivity
  have hmul_scale := mul_le_mul_of_nonneg_right hprod_ge hscale_pos.le
  have hlhs_eq : Real.sqrt (2 * π * (n : ℝ)) * ((n : ℝ) / rexp 1) ^ n *
      (2 : ℝ) ^ (-(n : ℝ)) * Real.sqrt π * (2 * rexp 1 / (n : ℝ)) ^ n =
      Real.sqrt (1 / p) * (π * (n : ℝ)) := by
    have h2n : (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have hpow_cancel : ((n : ℝ) / rexp 1) ^ n * ((2 : ℝ) ^ n)⁻¹ * (2 * rexp 1 / (n : ℝ)) ^ n = 1 := by
      rw [← inv_pow, ← mul_pow, ← mul_pow]
      have hbase : ((n : ℝ) / rexp 1) * (2 : ℝ)⁻¹ * (2 * rexp 1 / (n : ℝ)) = 1 := by
        field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
      rw [hbase, one_pow]
    have hsqrt_id : Real.sqrt (2 * π * (n : ℝ)) * Real.sqrt π =
        Real.sqrt (1 / p) * (π * (n : ℝ)) := by
      dsimp [p]
      rw [one_div_div]
      calc Real.sqrt (2 * π * (n : ℝ)) * Real.sqrt π
          = Real.sqrt ((2 * π * (n : ℝ)) * π) := (Real.sqrt_mul (by positivity) π).symm
        _ = Real.sqrt ((2 / (n : ℝ)) * (π * (n : ℝ)) ^ 2) := by
            congr 1; field_simp [hn_pos.ne']
        _ = Real.sqrt (2 / (n : ℝ)) * (π * (n : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc Real.sqrt (2 * π * (n : ℝ)) * ((n : ℝ) / rexp 1) ^ n *
          (2 : ℝ) ^ (-(n : ℝ)) * Real.sqrt π * (2 * rexp 1 / (n : ℝ)) ^ n
        = (Real.sqrt (2 * π * (n : ℝ)) * Real.sqrt π) *
            (((n : ℝ) / rexp 1) ^ n * ((2 : ℝ) ^ n)⁻¹ * (2 * rexp 1 / (n : ℝ)) ^ n) := by
          rw [h2n]; ring
      _ = Real.sqrt (1 / p) * (π * (n : ℝ)) := by rw [hpow_cancel, mul_one, hsqrt_id]
  have hrhs_eq : Real.sqrt (1 / p) * (Real.Gamma (p + 1)) ^ 2 * (2 * rexp 1 / (n : ℝ)) ^ n =
      Real.sqrt (1 / p) * (Real.Gamma (p + 1) * (2 * rexp 1 / (n : ℝ)) ^ p) ^ 2 := by
    have hrpow_sq : ((2 * rexp 1 / (n : ℝ)) ^ p) ^ (2 : ℕ) = (2 * rexp 1 / (n : ℝ)) ^ n := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show p * ((2 : ℕ) : ℝ) = (n : ℝ) by dsimp [p]; ring, Real.rpow_natCast]
    rw [mul_pow, hrpow_sq]
    ring
  rw [hlhs_eq, hrhs_eq] at hmul_scale
  have hsq_le : π * (n : ℝ) ≤ (Real.Gamma (p + 1) * (2 * rexp 1 / (n : ℝ)) ^ p) ^ 2 :=
    le_of_mul_le_mul_left hmul_scale (Real.sqrt_pos.mpr (by positivity))
  have hA_nonneg : 0 ≤ Real.Gamma (p + 1) * (2 * rexp 1 / (n : ℝ)) ^ p := by positivity
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hA_nonneg)

/-- For `n ≥ 6`, `linRho n ≤ 2`. -/
private lemma linRho_le_two_of_six_le {n : ℕ} (hn : 6 ≤ n) : linRho n ≤ 2 := by
  rw [linRho_ne_two (by omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  have hnat : (6 + k) ^ 2 ≤ 4 * 2 ^ (4 + k) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk1 : 2 * k + 13 ≤ 4 * 2 ^ (4 + k) := by
        have hpow_ge : 4 + k ≤ 2 ^ (4 + k) := Nat.le_of_lt Nat.lt_two_pow_self
        omega
      calc (6 + (k + 1)) ^ 2 = (6 + k) ^ 2 + (2 * k + 13) := by ring
        _ ≤ 4 * 2 ^ (4 + k) + 4 * 2 ^ (4 + k) := Nat.add_le_add ih hk1
        _ = 4 * 2 ^ (4 + (k + 1)) := by ring
  have hreal : (((6 + k : ℕ) : ℝ) / 2) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (4 + k) := by
    have hnat_r : (((6 + k : ℕ) : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ (4 + k) := by exact_mod_cast hnat
    linarith [show (((6 + k : ℕ) : ℝ) / 2) ^ (2 : ℕ) = (((6 + k : ℕ) : ℝ)) ^ 2 / 4 by ring]
  have hsub_pos : 0 < (((6 + k : ℕ) : ℝ) - 2) := by
    have : (6 : ℝ) ≤ ((6 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 6 k
    linarith
  have hexp_pos : 0 < (1 : ℝ) / (((6 + k : ℕ) : ℝ) - 2) := div_pos one_pos hsub_pos
  have hsub_eq : (((6 + k : ℕ) : ℝ) - 2) = ((4 + k : ℕ) : ℝ) := by push_cast; ring
  have hrpow := Real.rpow_le_rpow (by positivity) hreal hexp_pos.le
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (2 : ℝ) (4 + k), ← Real.rpow_mul zero_le_two] at hrpow
  have hexp1 : ((2 : ℕ) : ℝ) * (1 / (((6 + k : ℕ) : ℝ) - 2)) =
      2 / (((6 + k : ℕ) : ℝ) - 2) := by push_cast; ring
  have hexp2 : ((4 + k : ℕ) : ℝ) * (1 / (((6 + k : ℕ) : ℝ) - 2)) = 1 := by
    rw [hsub_eq]
    have : ((4 + k : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [this]
  rwa [hexp1, hexp2, Real.rpow_one] at hrpow

/-- For all `n ≥ 6`, `C_Delta n < √n` unconditionally via `sqrt_pi_mul_le_A_n`. -/
theorem C_Delta_lt_sqrt_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    C_Delta n < Real.sqrt (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  unfold C_Delta linHeatObjective linHeatObjectiveRho
  let p : ℝ := (n : ℝ) / 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp_pos : 0 < p := by positivity
  have hG_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp_pos
  -- Tail term `≤ 1`:
  have htail_le : (Real.Gamma p)⁻¹ * (∫ z in Ioi (linRho n * linRoot n), z ^ (p - 1) * rexp (-z)) ≤ 1 := by
    have hint_all := integrableOn_rpow_mul_exp_neg_Ioi hp_pos
    have hb_pos : 0 < linRho n * linRoot n := mul_pos (linRho_pos hn1) (linRoot_pos hn1)
    have hle_G : (∫ z in Ioi (linRho n * linRoot n), z ^ (p - 1) * rexp (-z)) ≤ Real.Gamma p := by
      rw [Real.Gamma_eq_integral hp_pos]
      have hcongr : (∫ x in Ioi 0, rexp (-x) * x ^ (p - 1)) =
          ∫ z in Ioi 0, z ^ (p - 1) * rexp (-z) :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ => by ring
      rw [hcongr]
      refine setIntegral_mono_set hint_all ?_ (Eventually.of_forall (Ioi_subset_Ioi hb_pos.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg (Real.rpow_pos_of_pos hz _).le (Real.exp_pos _).le
    calc (Real.Gamma p)⁻¹ * (∫ z in Ioi (linRho n * linRoot n), z ^ (p - 1) * rexp (-z))
        ≤ (Real.Gamma p)⁻¹ * Real.Gamma p := mul_le_mul_of_nonneg_left hle_G (inv_pos.mpr hG_pos).le
      _ = 1 := inv_mul_cancel₀ hG_pos.ne'
  -- Initial term `< (linRho n)^p / A_n n ≤ n / √(π n) = √n / √π`:
  have ht1_lt : (Real.Gamma p)⁻¹ * (2 * (linRho n * linRoot n) ^ p * rexp (-linRoot n) / (n : ℝ)) <
      Real.sqrt (n : ℝ) / Real.sqrt π := by
    have ha_pos : 0 < linRoot n := linRoot_pos hn1
    have ha_lt : linRoot n < p := linRoot_lt_half hn1
    have hpsi := strictMonoOn_rpow_mul_exp_neg hp_pos ⟨ha_pos, ha_lt.le⟩ ⟨hp_pos, le_rfl⟩ ha_lt
    have hrho_pos : 0 < linRho n := linRho_pos hn1
    have hG_rec : Real.Gamma (p + 1) = p * Real.Gamma p := Real.Gamma_add_one hp_pos.ne'
    have hG_p1_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hrew1 : (Real.Gamma p)⁻¹ * (2 * (linRho n * linRoot n) ^ p * rexp (-linRoot n) / (n : ℝ)) =
        (linRho n) ^ p * ((linRoot n) ^ p * rexp (-linRoot n)) / Real.Gamma (p + 1) := by
      rw [mul_rpow hrho_pos.le ha_pos.le, hG_rec]
      dsimp [p]
      field_simp [hn_pos.ne', hG_pos.ne']
    have hpe_eq : p ^ p * rexp (-p) / Real.Gamma (p + 1) = (A_n n)⁻¹ := by
      unfold A_n
      have hbase_inv : (p ^ p * rexp (-p)) * (2 * rexp 1 / (n : ℝ)) ^ p = 1 := by
        have hexp_rpow : rexp (-p) = (rexp 1) ^ (-p) := by rw [Real.exp_one_rpow]
        have hr1 : (2 * rexp 1 / (n : ℝ)) ^ p = p ^ (-p) * (rexp 1) ^ p := by
          have : 2 * rexp 1 / (n : ℝ) = p⁻¹ * rexp 1 := by
            dsimp [p]; field_simp [hn_pos.ne']
          rw [this, mul_rpow (inv_pos.mpr hp_pos).le (Real.exp_pos 1).le,
            Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le]
        rw [hexp_rpow, hr1]
        have hc1 : p ^ p * p ^ (-p) = 1 := by
          rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
        have hc2 : (rexp 1) ^ (-p) * (rexp 1) ^ p = 1 := by
          rw [← Real.rpow_add (Real.exp_pos 1), neg_add_cancel, Real.rpow_zero]
        calc (p ^ p * (rexp 1) ^ (-p)) * (p ^ (-p) * (rexp 1) ^ p)
            = (p ^ p * p ^ (-p)) * ((rexp 1) ^ (-p) * (rexp 1) ^ p) := by ring
          _ = 1 := by rw [hc1, hc2, mul_one]
      have hA_ne : Real.Gamma (p + 1) * (2 * rexp 1 / (n : ℝ)) ^ p ≠ 0 :=
        mul_ne_zero hG_p1_pos.ne' (Real.rpow_pos_of_pos (by positivity) _).ne'
      rw [div_eq_iff hG_p1_pos.ne']
      show p ^ p * rexp (-p) = (Real.Gamma (p + 1) * (2 * rexp 1 / (n : ℝ)) ^ p)⁻¹ * Real.Gamma (p + 1)
      apply mul_right_cancel₀ hA_ne
      calc (p ^ p * rexp (-p)) * (Real.Gamma (p + 1) * (2 * rexp 1 / (n : ℝ)) ^ p)
          = Real.Gamma (p + 1) * ((p ^ p * rexp (-p)) * (2 * rexp 1 / (n : ℝ)) ^ p) := by ring
        _ = Real.Gamma (p + 1) := by rw [hbase_inv, mul_one]
        _ = ((Real.Gamma (p + 1) * (2 * rexp 1 / (n : ℝ)) ^ p)⁻¹ * Real.Gamma (p + 1)) *
              (Real.Gamma (p + 1) * (2 * rexp 1 / (n : ℝ)) ^ p) := by
            rw [mul_right_comm, inv_mul_cancel₀ hA_ne, one_mul]
    have hrho_p_le : (linRho n) ^ p ≤ (n : ℝ) := by
      have hr_id : (linRho n) ^ p = p * linRho n := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hrho_pos, Real.rpow_one]
        have hr_inv : (linRho n) ^ (p - 1) = p := by
          have := linRho_rpow_one_sub_half hn1 (by omega)
          have hneg : p - 1 = -(1 - (n : ℝ) / 2) := by dsimp [p]; ring
          rw [hneg, Real.rpow_neg hrho_pos.le, this]
          dsimp [p]; field_simp [hn_pos.ne']
        rw [hr_inv]
      rw [hr_id]
      have hle2 := linRho_le_two_of_six_le hn
      dsimp [p]
      nlinarith
    rw [hrew1]
    calc (linRho n) ^ p * ((linRoot n) ^ p * rexp (-linRoot n)) / Real.Gamma (p + 1)
        < (linRho n) ^ p * (p ^ p * rexp (-p)) / Real.Gamma (p + 1) := by
          apply div_lt_div_of_pos_right _ hG_p1_pos
          exact mul_lt_mul_of_pos_left hpsi (Real.rpow_pos_of_pos hrho_pos _)
      _ = (linRho n) ^ p * (p ^ p * rexp (-p) / Real.Gamma (p + 1)) := mul_div_assoc _ _ _
      _ = (linRho n) ^ p / A_n n := by rw [hpe_eq, div_eq_mul_inv]
      _ ≤ (n : ℝ) / Real.sqrt (π * (n : ℝ)) := by
          exact div_le_div₀ hn_pos.le hrho_p_le (Real.sqrt_pos.mpr (by positivity))
            (sqrt_pi_mul_le_A_n hn1)
      _ = Real.sqrt (n : ℝ) / Real.sqrt π := by
          calc (n : ℝ) / Real.sqrt (π * (n : ℝ))
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) /
                  (Real.sqrt π * Real.sqrt (n : ℝ)) := by
                rw [Real.mul_self_sqrt hn_pos.le, Real.sqrt_mul Real.pi_pos.le]
            _ = Real.sqrt (n : ℝ) / Real.sqrt π :=
                mul_div_mul_right _ _ (Real.sqrt_pos.mpr hn_pos).ne'
  -- Finish: `√n / √π + 1 < √n` for `n ≥ 6` since `√π > 7 / 4` and `√n ≥ √6 > 7 / 3`.
  have hsum_lt : (Real.Gamma p)⁻¹ *
      (2 * (linRho n * linRoot n) ^ p * rexp (-linRoot n) / (n : ℝ) +
        ∫ z in Ioi (linRho n * linRoot n), z ^ (p - 1) * rexp (-z)) <
      Real.sqrt (n : ℝ) / Real.sqrt π + 1 := by
    rw [mul_add]
    exact add_lt_add_of_lt_of_le ht1_lt htail_le
  refine lt_trans hsum_lt ?_
  have hsp_gt : (7 / 4 : ℝ) < Real.sqrt π := by
    rw [Real.lt_sqrt (by norm_num)]
    exact lt_trans (by norm_num) Real.pi_gt_d2
  have hsn_gt : (7 / 3 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdiv_lt : Real.sqrt (n : ℝ) / Real.sqrt π < (4 / 7 : ℝ) * Real.sqrt (n : ℝ) := by
    rw [div_eq_mul_inv, mul_comm]
    have hinv_lt : (Real.sqrt π)⁻¹ < 4 / 7 := by
      have : (4 / 7 : ℝ) = (7 / 4 : ℝ)⁻¹ := by norm_num
      rw [this]
      exact inv_strictAnti₀ (by norm_num) hsp_gt
    exact mul_lt_mul_of_pos_right hinv_lt (Real.sqrt_pos.mpr hn_pos)
  linarith

/-- `C_Delta 2 < √2` (`1.09405... < 1.41421...`). -/
theorem C_Delta_two_lt_sqrt_two : C_Delta 2 < Real.sqrt 2 := by
  rw [C_Delta_two_eq]
  have ha_gt : (3 / 5 : ℝ) < linRoot 2 := by
    rw [← linRootGap_lt_zero_iff (by decide) (by norm_num)]
    unfold linRootGapRho
    rw [linRho_two]
    have harg : -(rexp 1 - 1) * (3 / 5 : ℝ) < -1 := by linarith [Real.exp_one_gt_d9]
    have hexp : rexp (-(rexp 1 - 1) * (3 / 5 : ℝ)) < 2 / 5 :=
      lt_trans (Real.exp_lt_exp.mpr harg) (lt_trans Real.exp_neg_one_lt_d9 (by norm_num))
    push_cast
    linarith
  have ha_lt : linRoot 2 < 3 / 4 := by
    rw [← linRootGap_pos_iff (by decide) (by norm_num)]
    unfold linRootGapRho
    rw [linRho_two]
    have hexp1 : rexp (-((2719 / 1000 - 1) * (3 / 4 : ℝ))) <
        rexp (-(rexp 1 - 1) * (3 / 4 : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith [Real.exp_one_lt_d9])
    have hexp2 := le_exp_neg_of_split 2
      (x := (2719 / 1000 - 1) * (3 / 4 : ℝ)) (v := 2843 / 4000) (by norm_num) (by norm_num)
    have hnum : (1 : ℝ) - 2 * (3 / 4 : ℝ) / ((2 : ℕ) : ℝ) <
        taylorExp7 (2843 / 4000) / (27182818286 / 10000000000 : ℝ) ^ 2 := by
      unfold taylorExp7
      push_cast
      norm_num
    linarith
  have hexp_le : rexp (-linRoot 2) < (taylorExp7 (3 / 5))⁻¹ := by
    have hlt1 : rexp (-linRoot 2) < rexp (-(3 / 5 : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
    have hle2 := exp_neg_le_of_split 0 (x := 3 / 5) (u := 3 / 5) (by norm_num) (by norm_num)
    simp only [pow_zero, one_mul] at hle2
    exact lt_of_lt_of_le hlt1 hle2
  have h1_lt : 1 + (rexp 1 - 1) * linRoot 2 < 47 / 20 := by
    have he_lt : rexp 1 - 1 < 18 / 10 := by linarith [Real.exp_one_lt_d9]
    have he_pos : 0 < rexp 1 - 1 := by linarith [Real.exp_one_gt_d9]
    have ha_pos : 0 < linRoot 2 := linRoot_pos (by decide)
    nlinarith
  have hprod_lt : (1 + (rexp 1 - 1) * linRoot 2) * rexp (-linRoot 2) <
      (47 / 20 : ℝ) * (taylorExp7 (3 / 5))⁻¹ := by
    have hpos1 : 0 < 1 + (rexp 1 - 1) * linRoot 2 := by
      have : 0 < rexp 1 - 1 := by linarith [Real.exp_one_gt_d9]
      have : 0 < linRoot 2 := linRoot_pos (by decide)
      positivity
    exact mul_lt_mul'' h1_lt hexp_le hpos1.le (Real.exp_pos _).le
  refine lt_trans hprod_lt ?_
  rw [Real.lt_sqrt (by unfold taylorExp7; positivity)]
  unfold taylorExp7
  norm_num

/-- `C_Delta 3 < √3` (`1.15084... < 1.73205...`). -/
theorem C_Delta_three_lt_sqrt_three : C_Delta 3 < Real.sqrt 3 := by
  have hn3 : 1 ≤ 3 := by decide
  unfold C_Delta linHeatObjective linHeatObjectiveRho
  have hG3 : Real.Gamma (((3 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt π := by
    rw [show (((3 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), gamma_half]
  have hrho3 : linRho 3 = 9 / 4 := by
    rw [linRho_ne_two (by decide)]
    norm_num
  rw [hG3, hrho3]
  set a : ℝ := linRoot 3
  have ha_pos : 0 < a := linRoot_pos hn3
  have ha_lt : a < 3 / 2 := by
    have := linRoot_lt_half hn3
    norm_num at this
    exact this
  have hb_gt : (3 / 2 : ℝ) < (9 / 4 : ℝ) * a := by
    have := half_lt_linOuterJoin hn3
    unfold linOuterJoin at this
    rw [hrho3] at this
    norm_num at this
    exact this
  -- Term 1 `< (135 / 32) * exp(-3 / 2)`:
  have ht1_lt : 2 * ((9 / 4 : ℝ) * a) ^ (((3 : ℕ) : ℝ) / 2) * rexp (-a) / ((3 : ℕ) : ℝ) <
      (135 / 32 : ℝ) * rexp (-(3 / 2 : ℝ)) := by
    have hpsi := strictMonoOn_rpow_mul_exp_neg (p := 3 / 2) (by norm_num)
      ⟨ha_pos, ha_lt.le⟩ ⟨by norm_num, le_rfl⟩ ha_lt
    have hr94 : (9 / 4 : ℝ) ^ (3 / 2 : ℝ) = 27 / 8 := by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      have hexp3 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by push_cast; norm_num
      rw [hexp3, Real.rpow_natCast]
      norm_num
    have hr32 : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) < 15 / 8 := by
      have : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) = (3 / 2 : ℝ) * Real.sqrt (3 / 2 : ℝ) := by
        have hadd := Real.rpow_add (x := (3 / 2 : ℝ)) (by norm_num) 1 (1 / 2 : ℝ)
        rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.rpow_one, ← Real.sqrt_eq_rpow] at hadd
        exact hadd
      rw [this]
      have hsq : Real.sqrt (3 / 2 : ℝ) < 5 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    rw [show (((3 : ℕ) : ℝ) / 2) = (3 / 2 : ℝ) by norm_num,
      mul_rpow (by norm_num) ha_pos.le, hr94]
    push_cast
    calc 2 * ((27 / 8 : ℝ) * a ^ (3 / 2 : ℝ)) * rexp (-a) / 3
        = (9 / 4 : ℝ) * (a ^ (3 / 2 : ℝ) * rexp (-a)) := by ring
      _ < (9 / 4 : ℝ) * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * rexp (-(3 / 2 : ℝ))) :=
          mul_lt_mul_of_pos_left hpsi (by norm_num)
      _ < (9 / 4 : ℝ) * ((15 / 8 : ℝ) * rexp (-(3 / 2 : ℝ))) :=
          mul_lt_mul_of_pos_left
            (mul_lt_mul_of_pos_right hr32 (Real.exp_pos _)) (by norm_num)
      _ = (135 / 32 : ℝ) * rexp (-(3 / 2 : ℝ)) := by ring
  -- Term 2 `≤ (5 / 2) * exp(-3 / 2)` since `z ^ (1/2) ≤ z` for `z ≥ 3 / 2 > 1`:
  have ht2_le : (∫ z in Ioi ((9 / 4 : ℝ) * a), z ^ (((3 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) ≤
      (5 / 2 : ℝ) * rexp (-(3 / 2 : ℝ)) := by
    have hint_lin : IntegrableOn (fun z : ℝ => z ^ (1 : ℕ) * rexp (-z)) (Ioi (3 / 2 : ℝ)) := by
      have h := integrableOn_rpow_mul_exp_neg_Ioi (p := 2) (by norm_num)
      refine (h.mono_set (Ioi_subset_Ioi (by norm_num))).congr_fun (fun z _ => ?_) measurableSet_Ioi
      norm_num
    have hint_half : IntegrableOn (fun z : ℝ => z ^ (((3 : ℕ) : ℝ) / 2 - 1) * rexp (-z))
        (Ioi (3 / 2 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_Ioi (p := 3 / 2) (by norm_num)).mono_set
        (Ioi_subset_Ioi (by norm_num)) |>.congr_fun (fun z _ => by norm_num) measurableSet_Ioi
    have hstep1 : (∫ z in Ioi ((9 / 4 : ℝ) * a), z ^ (((3 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) ≤
        ∫ z in Ioi (3 / 2 : ℝ), z ^ (((3 : ℕ) : ℝ) / 2 - 1) * rexp (-z) := by
      refine setIntegral_mono_set hint_half ?_ (Eventually.of_forall (Ioi_subset_Ioi hb_gt.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz_pos : 0 < z := lt_trans (by norm_num : (0 : ℝ) < 3 / 2) hz
      exact mul_nonneg (Real.rpow_pos_of_pos hz_pos _).le (Real.exp_pos _).le
    have hstep2 : (∫ z in Ioi (3 / 2 : ℝ), z ^ (((3 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) ≤
        ∫ z in Ioi (3 / 2 : ℝ), z ^ (1 : ℕ) * rexp (-z) := by
      apply setIntegral_mono_on hint_half hint_lin measurableSet_Ioi
      intro z hz
      rw [mem_Ioi] at hz
      have hz1 : 1 ≤ z := by linarith
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc z ^ (((3 : ℕ) : ℝ) / 2 - 1)
          ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
        _ = z ^ (1 : ℕ) := by rw [Real.rpow_one, pow_one]
    have heval := integral_Ioi_pow_mul_exp_neg 1 (b := (3 / 2 : ℝ)) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at heval
    push_cast at heval
    linarith
  have hexp_32 := exp_neg_le_of_split 1 (x := 3 / 2) (u := 1 / 2) (by norm_num) (by norm_num)
  have hsp_gt : (177 / 100 : ℝ) < Real.sqrt π := by
    rw [Real.lt_sqrt (by norm_num)]
    exact lt_trans (by norm_num) Real.pi_gt_d2
  have hnum_lt : ((1 / 2 : ℝ) * Real.sqrt π)⁻¹ *
      (2 * ((9 / 4 : ℝ) * a) ^ (((3 : ℕ) : ℝ) / 2) * rexp (-a) / ((3 : ℕ) : ℝ) +
        ∫ z in Ioi ((9 / 4 : ℝ) * a), z ^ (((3 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) <
      ((1 / 2 : ℝ) * (177 / 100 : ℝ))⁻¹ *
        ((215 / 32 : ℝ) * ((27182818283 / 10000000000 : ℝ) ^ 1 * taylorExp7 (1 / 2))⁻¹) := by
    have hsum_lt : 2 * ((9 / 4 : ℝ) * a) ^ (((3 : ℕ) : ℝ) / 2) * rexp (-a) / ((3 : ℕ) : ℝ) +
        (∫ z in Ioi ((9 / 4 : ℝ) * a), z ^ (((3 : ℕ) : ℝ) / 2 - 1) * rexp (-z)) <
        (215 / 32 : ℝ) * ((27182818283 / 10000000000 : ℝ) ^ 1 * taylorExp7 (1 / 2))⁻¹ := by
      have : (135 / 32 : ℝ) * rexp (-(3 / 2 : ℝ)) + (5 / 2 : ℝ) * rexp (-(3 / 2 : ℝ)) =
          (215 / 32 : ℝ) * rexp (-(3 / 2 : ℝ)) := by ring
      linarith [mul_le_mul_of_nonneg_left hexp_32 (by norm_num : (0 : ℝ) ≤ 215 / 32)]
    have hinv_lt : ((1 / 2 : ℝ) * Real.sqrt π)⁻¹ < ((1 / 2 : ℝ) * (177 / 100 : ℝ))⁻¹ :=
      inv_strictAnti₀ (by norm_num) (mul_lt_mul_of_pos_left hsp_gt (by norm_num))
    have hsum_pos : 0 < 2 * ((9 / 4 : ℝ) * a) ^ (((3 : ℕ) : ℝ) / 2) * rexp (-a) / ((3 : ℕ) : ℝ) +
        ∫ z in Ioi ((9 / 4 : ℝ) * a), z ^ (((3 : ℕ) : ℝ) / 2 - 1) * rexp (-z) := by
      have ht1_pos : 0 < 2 * ((9 / 4 : ℝ) * a) ^ (((3 : ℕ) : ℝ) / 2) * rexp (-a) / ((3 : ℕ) : ℝ) := by
        have : 0 < (9 / 4 : ℝ) * a := by positivity
        positivity
      have ht2_nonneg : 0 ≤ ∫ z in Ioi ((9 / 4 : ℝ) * a), z ^ (((3 : ℕ) : ℝ) / 2 - 1) * rexp (-z) := by
        apply setIntegral_nonneg measurableSet_Ioi
        intro z hz
        rw [mem_Ioi] at hz
        have hz_pos : 0 < z := lt_trans (by positivity) hz
        exact mul_nonneg (Real.rpow_pos_of_pos hz_pos _).le (Real.exp_pos _).le
      linarith
    exact mul_lt_mul'' hinv_lt hsum_lt (by positivity) hsum_pos.le
  refine lt_trans hnum_lt ?_
  rw [Real.lt_sqrt (by unfold taylorExp7; positivity)]
  unfold taylorExp7
  norm_num

/-- **Structural Exterior Above-`2κ` Extinction Corollary (Theorem 1.3-1.4(2)):**
Whenever `Φ(x, t) ≤ C * κ` on `Ωᶜ × (0, ∞)` for a constant `C ≤ 2` (in particular `C = C_Delta k < 2`
for any `1 ≤ k ≤ 26`), `(Φ(x, t) - 2κ)_+ = 0` identically and the exterior above-`2κ` temporal
square function vanishes identically. -/
theorem exterior_excess_and_square_function_eq_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) (Phi : X → ℝ → ℝ) {C kappa : ℝ}
    (hC : C ≤ 2) (hkappa : 0 ≤ kappa)
    (h_ext : ∀ x ∈ Ωᶜ, ∀ t : ℝ, 0 < t → Phi x t ≤ C * kappa) :
    (∀ x ∈ Ωᶜ, ∀ t : ℝ, 0 < t → max (Phi x t - 2 * kappa) 0 = 0) ∧
      (∫⁻ x in Ωᶜ, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t * (deriv (fun s => max (Phi x s - 2 * kappa) 0) t) ^ 2) ∂volume ∂μ) = 0 := by
  have hvanish : ∀ x ∈ Ωᶜ, ∀ t : ℝ, 0 < t → max (Phi x t - 2 * kappa) 0 = 0 := by
    intro x hx t ht
    apply max_eq_right
    have h1 := h_ext x hx t ht
    nlinarith
  refine ⟨hvanish, ?_⟩
  have h_inner_zero : ∀ x ∈ Ωᶜ,
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t * (deriv (fun s => max (Phi x s - 2 * kappa) 0) t) ^ 2)) = 0 := by
    intro x hx
    have hcongr : EqOn
        (fun t : ℝ => ENNReal.ofReal (t * (deriv (fun s => max (Phi x s - 2 * kappa) 0) t) ^ 2))
        (fun _ => 0) (Ioi (0 : ℝ)) := by
      intro t ht
      rw [mem_Ioi] at ht
      dsimp only
      have hev : (fun s => max (Phi x s - 2 * kappa) 0) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [lt_mem_nhds ht] with s hs
        exact hvanish x hx s hs
      rw [hev.deriv_eq, deriv_const, sq, mul_zero, mul_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    simp
  rw [setLIntegral_congr_fun hΩ.compl h_inner_zero]
  simp

/-- **Unconditional Super-`2` Certificate & Refutation at `n = 28`
(Repaired Theorem 1.3-1.4(2)):**
`2 < C_Delta 28`, refuting sub-`2κ` extinction at `n = 28`. -/
theorem two_lt_C_Delta_28 : 2 < C_Delta 28 :=
  lt_trans two_lt_C_Delta_27 (C_Delta_lt_succ (by decide))

/-- **Sharp Sub-`2` Regime (`1 ≤ n ≤ 26`, Theorem 1.3-1.4(2)):**
For every dimension `1 ≤ n ≤ 26`, `C_Delta n < 2`. -/
theorem C_Delta_lt_two_of_le_26 {n : ℕ} (hn1 : 1 ≤ n) (hn26 : n ≤ 26) :
    C_Delta n < 2 :=
  lt_of_le_of_lt (C_Delta_mono hn1 hn26) C_Delta_26_lt_two

/-- **Sharp Super-`2` Regime (`n ≥ 27`, ):**
For every dimension `n ≥ 27`, `2 < C_Delta n`. -/
theorem two_lt_C_Delta_of_27_le {n : ℕ} (hn27 : 27 ≤ n) :
    2 < C_Delta n :=
  lt_of_lt_of_le two_lt_C_Delta_27 (C_Delta_mono (by decide) hn27)

/-- **Exact Dimension Characterization of the Sub-`2` Heat Constant (`n ≥ 1`):**
`C_Delta n < 2 ↔ n ≤ 26` (and in fact `C_Delta n ≤ 2 ↔ n ≤ 26`). -/
theorem C_Delta_lt_two_iff {n : ℕ} (hn : 1 ≤ n) :
    C_Delta n < 2 ↔ n ≤ 26 := by
  constructor
  · intro hlt
    by_contra hgt
    have hn27 : 27 ≤ n := by omega
    exact not_lt_of_ge (two_lt_C_Delta_of_27_le hn27).le hlt
  · exact C_Delta_lt_two_of_le_26 hn

/-- **Universal Sub-`√n` Bound (`Lin 2026, §4.5` / Theorem 1.3-1.4(3)):**
For every dimension `n ≥ 2`, `C_Delta n < √n`. -/
theorem C_Delta_lt_sqrt {n : ℕ} (hn : 2 ≤ n) :
    C_Delta n < Real.sqrt (n : ℝ) := by
  rcases lt_or_ge n 6 with hlt6 | hge6
  · interval_cases n
    · exact C_Delta_two_lt_sqrt_two
    · exact C_Delta_three_lt_sqrt_three
    · have hlt2 : C_Delta 4 < 2 := C_Delta_lt_two_of_le_26 (by decide) (by decide)
      have h2_le : (2 : ℝ) ≤ Real.sqrt ((4 : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      linarith
    · have hlt2 : C_Delta 5 < 2 := C_Delta_lt_two_of_le_26 (by decide) (by decide)
      have h2_le : (2 : ℝ) ≤ Real.sqrt ((5 : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      linarith
  · exact C_Delta_lt_sqrt_of_six_le hge6

/-- Explicit PDE/potential-theoretic exterior heat majorization hypothesis
(Yongxi Lin 2026, Corollary 4.1 & §4.5, pp. 8–11), declared as a `Prop` predicate
(with codimension/effective dimension parameter `k`, where `k = n` in general and
`1 ≤ k ≤ 26` for codimension-`k` cylindrical extrusions). -/
def HasExteriorLinHeatCap {X : Type*} (k : ℕ) (Ω : Set X) (Phi : X → ℝ → ℝ) (kappa : ℝ) : Prop :=
  ∀ x ∈ Ωᶜ, ∀ t : ℝ, 0 < t → Phi x t ≤ C_Delta k * kappa

/-- **Sharp `1 ≤ k ≤ 26` Exterior Sub-`2κ` Extinction Theorem (Theorem 1.3-1.4(2)):**
Under `HasExteriorLinHeatCap k Ω Phi kappa` with `1 ≤ k ≤ 26` and `κ ≥ 0`:
1. `(Φ(x, t) - 2κ)_+ = 0` identically on `Ωᶜ × (0, ∞)`,
2. the `ℝ≥0∞` exterior above-`2κ` temporal square function vanishes identically, and
3. the Bochner exterior above-`2κ` square function
   `∫ x in Ωᶜ, ∫ t in Ioi 0, ({s | 2κ < Φ(x, s)}.indicator (fun s => s * (dtPhi x s)^2) t)` vanishes. -/
theorem exterior_sub_two_kappa_extinction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω)
    (Phi dtPhi : X → ℝ → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk26 : k ≤ 26)
    {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (h_cap : HasExteriorLinHeatCap k Ω Phi kappa) :
    (∀ x ∈ Ωᶜ, ∀ t : ℝ, 0 < t → max (Phi x t - 2 * kappa) 0 = 0) ∧
      (∫⁻ x in Ωᶜ, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t * (deriv (fun s => max (Phi x s - 2 * kappa) 0) t) ^ 2) ∂volume ∂μ) = 0 ∧
      (∫ x in Ωᶜ, ∫ t in Ioi (0 : ℝ),
        {s : ℝ | 2 * kappa < Phi x s}.indicator (fun s => s * (dtPhi x s) ^ 2) t ∂volume ∂μ) = 0 := by
  have hC_le : C_Delta k ≤ 2 := (C_Delta_lt_two_of_le_26 hk1 hk26).le
  have hmain := exterior_excess_and_square_function_eq_zero μ hΩ Phi hC_le hkappa h_cap
  refine ⟨hmain.1, hmain.2, ?_⟩
  have h_bochner_inner : ∀ x ∈ Ωᶜ,
      (∫ t in Ioi (0 : ℝ),
        {s : ℝ | 2 * kappa < Phi x s}.indicator (fun s => s * (dtPhi x s) ^ 2) t) = 0 := by
    intro x hx
    have hzero_on : EqOn
        (fun t : ℝ => {s : ℝ | 2 * kappa < Phi x s}.indicator (fun s => s * (dtPhi x s) ^ 2) t)
        (fun _ => (0 : ℝ)) (Ioi (0 : ℝ)) := by
      intro t ht
      rw [mem_Ioi] at ht
      dsimp only
      apply Set.indicator_of_notMem
      show ¬ 2 * kappa < Phi x t
      intro hgt
      have hle := h_cap x hx t ht
      nlinarith
    rw [setIntegral_congr_fun measurableSet_Ioi hzero_on]
    simp
  rw [setIntegral_congr_fun hΩ.compl h_bochner_inner]
  simp

/-! ## 5. Same-Point Jensen Temporal Harnack & Exterior Collar Bound (`Theorem 3.1(3)`) -/

/-- Elementary quadratic lower bound `u - u^2 / 2 ≤ log(1 + u)` for all `u ≥ 0`. -/
private lemma sub_half_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun w => Real.log (1 + w) - (w - w ^ 2 / 2)
  have hder : ∀ w : ℝ, 0 ≤ w → HasDerivAt f (w ^ 2 / (1 + w)) w := by
    intro w hw
    have hw1 : 0 < 1 + w := by linarith
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + w)⁻¹ * 1) w :=
      (Real.hasDerivAt_log hw1.ne').comp w ((hasDerivAt_id w).const_add 1)
    have hd2 : HasDerivAt (fun x => x - x ^ 2 / 2) (1 - 2 * w / 2) w :=
      (hasDerivAt_id w).sub
        (((hasDerivAt_id w).pow 2).div_const 2 |>.congr_deriv (by simp only [id_eq]; ring))
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hw1.ne']
    ring
  have hcont : ContinuousOn f (Ici 0) :=
    fun w hw => (hder w hw).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro w hw
      rw [interior_Ici] at hw
      exact (hder w hw.le).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [interior_Ici, mem_Ioi] at hw
      rw [(hder w hw.le).deriv]
      exact div_nonneg (sq_nonneg w) (by linarith)
  have h0 : f 0 ≤ f u := hmono self_mem_Ici hu hu
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp [f] at h0
  linarith

/-- **Unconditional Probability-Measure Jensen Temporal Harnack Inequality**
(Theorem 1.3-1.4(3), eq. (3.4)):
For any probability measure `γ` on `X`, integrable a.e.-nonnegative observable `S : X → ℝ`,
and dimension `n ≥ 2`, if `(1 + η) ^ (n / 2) * ∫ z, exp(-η * S z) ∂γ ≤ √n` for every `η > 0`,
then `(n / 2) - ∫ z, S z ∂γ ≤ √((1 / 2) * n * log n)`. -/
theorem jensen_temporal_harnack_le {X : Type*} [MeasurableSpace X]
    (γ : Measure X) [IsProbabilityMeasure γ] {n : ℕ} (hn : 2 ≤ n)
    {S : X → ℝ} (hS_int : Integrable S γ) (hS_nonneg : 0 ≤ᵐ[γ] S)
    (h_mom : ∀ η : ℝ, 0 < η →
      (1 + η) ^ ((n : ℝ) / 2) * ∫ z, rexp (-η * S z) ∂γ ≤ Real.sqrt (n : ℝ)) :
    (n : ℝ) / 2 - ∫ z, S z ∂γ ≤ Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  let η : ℝ := Real.sqrt (2 * Real.log (n : ℝ) / (n : ℝ))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : η ^ 2 = 2 * Real.log (n : ℝ) / (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hf_int : Integrable (fun z => -η * S z) γ := hS_int.const_mul (-η)
  have hexp_int : Integrable (rexp ∘ fun z => -η * S z) γ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp_aestronglyMeasurable hf_int.aestronglyMeasurable) ?_
    filter_upwards [hS_nonneg] with z hz
    have hz_nonneg : 0 ≤ S z := hz
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hjensen : rexp (∫ z, -η * S z ∂γ) ≤ ∫ z, rexp (-η * S z) ∂γ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hf_int hexp_int
  rw [integral_const_mul] at hjensen
  have h1η_pos : 0 < 1 + η := by linarith
  have hrpow_pos : 0 < (1 + η) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos h1η_pos _
  have hchain : (1 + η) ^ ((n : ℝ) / 2) * rexp (-η * ∫ z, S z ∂γ) ≤ Real.sqrt (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hjensen hrpow_pos.le).trans (h_mom η hη_pos)
  have hlhs_exp : (1 + η) ^ ((n : ℝ) / 2) * rexp (-η * ∫ z, S z ∂γ) =
      rexp (Real.log (1 + η) * ((n : ℝ) / 2) + (-η * ∫ z, S z ∂γ)) := by
    rw [Real.rpow_def_of_pos h1η_pos, ← Real.exp_add]
  have hrhs_exp : Real.sqrt (n : ℝ) = rexp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
    ring_nf
  rw [hlhs_exp, hrhs_exp, Real.exp_le_exp] at hchain
  let D : ℝ := (n : ℝ) / 2 - ∫ z, S z ∂γ
  have hD_lin : η * D ≤ ((n : ℝ) / 2) * (η - Real.log (1 + η)) + (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    dsimp [D]
    linarith
  have hlog_quad : η - Real.log (1 + η) ≤ η ^ 2 / 2 := by
    linarith [sub_half_sq_le_log_one_add hη_pos.le]
  have hD_quad : η * D ≤ Real.log (n : ℝ) := by
    calc η * D ≤ ((n : ℝ) / 2) * (η ^ 2 / 2) + (1 / 2 : ℝ) * Real.log (n : ℝ) := by
          nlinarith
      _ = Real.log (n : ℝ) := by
          rw [hη_sq]
          field_simp [hn_pos.ne']
          ring
  have hη_mul_rhs : η * Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
    dsimp [η]
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (2 * Real.log (n : ℝ) / (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) =
        (Real.log (n : ℝ)) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [hprod, Real.sqrt_sq hlog_pos.le]
  rw [← hη_mul_rhs] at hD_quad
  exact le_of_mul_le_mul_left hD_quad hη_pos

/-- Positive-part form `max ((n / 2) - ∫ S dγ) 0 ≤ √((1 / 2) * n * log n)` of the
probability-measure Jensen temporal Harnack inequality (eq. (3.4)). -/
theorem jensen_temporal_harnack_pos_part_le {X : Type*} [MeasurableSpace X]
    (γ : Measure X) [IsProbabilityMeasure γ] {n : ℕ} (hn : 2 ≤ n)
    {S : X → ℝ} (hS_int : Integrable S γ) (hS_nonneg : 0 ≤ᵐ[γ] S)
    (h_mom : ∀ η : ℝ, 0 < η →
      (1 + η) ^ ((n : ℝ) / 2) * ∫ z, rexp (-η * S z) ∂γ ≤ Real.sqrt (n : ℝ)) :
    max ((n : ℝ) / 2 - ∫ z, S z ∂γ) 0 ≤ Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
  max_le (jensen_temporal_harnack_le γ hn hS_int hS_nonneg h_mom) (Real.sqrt_nonneg _)

/-- Exact rescaling identity for `heatKernel` at shrunk time `t / (1 + η)`:
`h_{t / (1 + η)}(y) = (1 + η)^{n / 2} * exp(-η * ‖y‖² / (4 t)) * h_t(y)`. -/
theorem heatKernel_rescale_div_one_add (n : ℕ) {t η : ℝ} (ht : 0 < t) (hη : 0 < 1 + η)
    (y : EuclideanSpace ℝ (Fin n)) :
    heatKernel n (t / (1 + η)) y =
      (1 + η) ^ ((n : ℝ) / 2) * rexp (-η * (‖y‖ ^ 2 / (4 * t))) * heatKernel n t y := by
  unfold heatKernel
  have h4pt : 0 < 4 * π * t := by positivity
  have hbase : 4 * π * (t / (1 + η)) = (4 * π * t) / (1 + η) := by ring
  have hrpow : ((4 * π * t) / (1 + η)) ^ (-((n : ℝ) / 2)) =
      (4 * π * t) ^ (-((n : ℝ) / 2)) * (1 + η) ^ ((n : ℝ) / 2) := by
    rw [Real.div_rpow h4pt.le hη.le, Real.rpow_neg hη.le, div_inv_eq_mul]
  have hexp : -‖y‖ ^ 2 / (4 * (t / (1 + η))) =
      (-η * (‖y‖ ^ 2 / (4 * t))) + (-‖y‖ ^ 2 / (4 * t)) := by
    field_simp [ht.ne', hη.ne']
    ring
  rw [hbase, hrpow, hexp, Real.exp_add]
  ring

theorem heatKernel_pos (n : ℕ) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    0 < heatKernel n t y := by
  unfold heatKernel
  have : 0 < 4 * π * t := by positivity
  positivity

theorem heatKernel_le_const (n : ℕ) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t y ≤ (4 * π * t) ^ (-((n : ℝ) / 2)) := by
  unfold heatKernel
  have h4pt : 0 < (4 * π * t) ^ (-((n : ℝ) / 2)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hexp : rexp (-‖y‖ ^ 2 / (4 * t)) ≤ 1 := by
    rw [neg_div]
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ ‖y‖ ^ 2 / (4 * t) := by positivity
    linarith
  nlinarith

/-- Pointwise temporal derivative of the Euclidean heat kernel `s ↦ heatKernel n s y` (`s > 0`). -/
theorem hasDerivAt_heatKernel_time (n : ℕ) {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => heatKernel n s y)
      (-(((n : ℝ) / 2 - ‖y‖ ^ 2 / (4 * t)) / t) * heatKernel n t y) t := by
  unfold heatKernel
  let p : ℝ := -((n : ℝ) / 2)
  have h4pt : 0 < 4 * π * t := by positivity
  have hd_lin : HasDerivAt (fun s => 4 * π * s) (4 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * π)
  have hd_rpow := hd_lin.rpow_const (p := p) (Or.inl h4pt.ne')
  have hd_q : HasDerivAt (fun s => -‖y‖ ^ 2 / (4 * s)) (‖y‖ ^ 2 / (4 * t ^ 2)) t := by
    have hd_denom : HasDerivAt (fun s => 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have h4t_ne : 4 * t ≠ 0 := by positivity
    refine ((hasDerivAt_const t (-‖y‖ ^ 2)).div hd_denom h4t_ne).congr_deriv ?_
    field_simp [ht.ne']
    ring
  have hd_exp := hd_q.exp
  refine (hd_rpow.mul hd_exp).congr_deriv ?_
  have hrpow_sub : (4 * π * t) ^ (p - 1) * (4 * π) = (4 * π * t) ^ p / t := by
    have : (4 * π * t) ^ p = (4 * π * t) ^ (p - 1) * (4 * π * t) := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add h4pt, Real.rpow_one]
    rw [this]
    field_simp [ht.ne']
  have hcomm : 4 * π * p * (4 * π * t) ^ (p - 1) = p * ((4 * π * t) ^ (p - 1) * (4 * π)) := by
    ring
  rw [hcomm, hrpow_sub]
  dsimp [p]
  field_simp [ht.ne']
  ring

/-- Uniform envelope for `|∂_s heatKernel n s y|` across `s ∈ [t / 2, 2 t]` (`t > 0`). -/
private lemma norm_deriv_heatKernel_le_on_Icc (n : ℕ) {t s : ℝ} (ht : 0 < t)
    (hs : s ∈ Icc (t / 2) (2 * t)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖-(((n : ℝ) / 2 - ‖y‖ ^ 2 / (4 * s)) / s) * heatKernel n s y‖ ≤
      (2 / t) * ((n : ℝ) / 2 + 1) * (2 * π * t) ^ (-((n : ℝ) / 2)) := by
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  let u : ℝ := ‖y‖ ^ 2 / (4 * s)
  have hu_nonneg : 0 ≤ u := by positivity
  have hue_le : u * rexp (-u) ≤ 1 := by
    have h1 : u ≤ rexp u := by linarith [Real.add_one_le_exp u]
    calc u * rexp (-u) ≤ rexp u * rexp (-u) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hexp_le : rexp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have habs_u : |(n : ℝ) / 2 - u| * rexp (-u) ≤ (n : ℝ) / 2 + 1 := by
    have htri : |(n : ℝ) / 2 - u| ≤ (n : ℝ) / 2 + u := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      rcases le_or_gt u ((n : ℝ) / 2) with hle | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
      · rw [abs_of_neg (sub_neg.mpr hgt)]; linarith
    calc |(n : ℝ) / 2 - u| * rexp (-u)
        ≤ ((n : ℝ) / 2 + u) * rexp (-u) := mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ = ((n : ℝ) / 2) * rexp (-u) + u * rexp (-u) := by ring
      _ ≤ ((n : ℝ) / 2) * 1 + 1 := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
          nlinarith
      _ = (n : ℝ) / 2 + 1 := by ring
  have hrpow_le : (4 * π * s) ^ (-((n : ℝ) / 2)) ≤ (2 * π * t) ^ (-((n : ℝ) / 2)) := by
    have h2pt : 0 < 2 * π * t := by positivity
    have hle_base : 2 * π * t ≤ 4 * π * s := by nlinarith [hs.1, Real.pi_pos]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg h2pt.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h2pt _)
      (Real.rpow_le_rpow h2pt.le hle_base (by positivity))
  have hinv_s : s⁻¹ ≤ 2 / t := by
    rw [le_div_iff₀ ht, inv_mul_le_iff₀ hs_pos]
    linarith [hs.1]
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos hs_pos,
    abs_of_pos (heatKernel_pos n hs_pos y)]
  unfold heatKernel
  have hrew : |(n : ℝ) / 2 - ‖y‖ ^ 2 / (4 * s)| / s *
      ((4 * π * s) ^ (-((n : ℝ) / 2)) * rexp (-‖y‖ ^ 2 / (4 * s))) =
      s⁻¹ * (|(n : ℝ) / 2 - u| * rexp (-u)) * (4 * π * s) ^ (-((n : ℝ) / 2)) := by
    dsimp [u]
    have : -‖y‖ ^ 2 / (4 * s) = -(‖y‖ ^ 2 / (4 * s)) := by ring
    rw [this]
    ring
  rw [hrew]
  calc s⁻¹ * (|(n : ℝ) / 2 - u| * rexp (-u)) * (4 * π * s) ^ (-((n : ℝ) / 2))
      ≤ (2 / t) * ((n : ℝ) / 2 + 1) * (4 * π * s) ^ (-((n : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos (by positivity) _).le
        exact mul_le_mul hinv_s habs_u (by positivity) (by positivity)
    _ ≤ (2 / t) * ((n : ℝ) / 2 + 1) * (2 * π * t) ^ (-((n : ℝ) / 2)) := by
        exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)

private lemma continuous_norm_sq_sub (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) => ‖x - z‖ ^ 2) := by
  simp_rw [← dist_eq_norm]
  exact (continuous_const.dist continuous_id).pow 2

private lemma continuous_heatKernel_sub (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) => heatKernel n s (x - z)) := by
  unfold heatKernel
  exact continuous_const.mul
    (Real.continuous_exp.comp (((continuous_norm_sq_sub n x).neg).div_const (4 * s)))

/-- Differentiation under the integral sign for `s ↦ heatSemigroup n s f x` (`s > 0`)
for every `f ∈ L¹(ℝⁿ)`. -/
theorem hasDerivAt_heatSemigroup_time (n : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f volume)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heatSemigroup n s f x)
      (∫ z, (-(((n : ℝ) / 2 - ‖x - z‖ ^ 2 / (4 * t)) / t) * heatKernel n t (x - z)) * f z) t := by
  unfold heatSemigroup
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s z => heatKernel n s (x - z) * f z
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s z =>
    (-(((n : ℝ) / 2 - ‖x - z‖ ^ 2 / (4 * s)) / s) * heatKernel n s (x - z)) * f z
  let s_nhd : Set ℝ := Icc (t / 2) (2 * t)
  have hs_mem : s_nhd ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  let C_env : ℝ := (2 / t) * ((n : ℝ) / 2 + 1) * (2 * π * t) ^ (-((n : ℝ) / 2))
  have hcont_dk : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
      -(((n : ℝ) / 2 - ‖x - z‖ ^ 2 / (4 * t)) / t) * heatKernel n t (x - z)) := by
    have hc1 : Continuous (fun _ : EuclideanSpace ℝ (Fin n) => (n : ℝ) / 2) := continuous_const
    have hc2 : Continuous (fun z : EuclideanSpace ℝ (Fin n) => ‖x - z‖ ^ 2 / (4 * t)) :=
      (continuous_norm_sq_sub n x).div_const (4 * t)
    exact (((hc1.sub hc2).div_const t).neg).mul (continuous_heatKernel_sub n x t)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [lt_mem_nhds ht] with s _
    exact (continuous_heatKernel_sub n x s).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hF_int : Integrable (F t) μ := by
    refine Integrable.mono' (hf.norm.const_mul ((4 * π * t) ^ (-((n : ℝ) / 2))))
      ((continuous_heatKernel_sub n x t).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards with z
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (heatKernel_pos n ht (x - z))]
    exact mul_le_mul_of_nonneg_right (heatKernel_le_const n ht (x - z)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t) μ :=
    hcont_dk.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂μ, ∀ s ∈ s_nhd, ‖F' s z‖ ≤ C_env * ‖f z‖ := by
    filter_upwards with z s hs
    dsimp only [F']
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_deriv_heatKernel_le_on_Icc n ht hs (x - z))
      (norm_nonneg _)
  have hbound_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) => C_env * ‖f z‖) μ :=
    hf.norm.const_mul C_env
  have h_diff : ∀ᵐ z ∂μ, ∀ s ∈ s_nhd, HasDerivAt (fun r => F r z) (F' s z) s := by
    filter_upwards with z s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    exact (hasDerivAt_heatKernel_time n hs_pos (x - z)).mul_const (f z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) hs_mem hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2

/-- **Concrete Euclidean `heatSemigroup` Same-Point Temporal Harnack Bound**
(Theorem 1.3-1.4(3), eq. (3.4) with general `≤ √n * κ` exterior heat cap):
For any `n ≥ 2`, nonnegative `f ∈ L¹(ℝⁿ)`, `x ∈ ℝⁿ`, `t > 0`, and `κ > 0`, if
`κ ≤ heatSemigroup n t f x` and `heatSemigroup n τ f x ≤ √n * κ` for all `τ > 0`, then
`t * max (-deriv (fun s => heatSemigroup n s f x) t) 0 / heatSemigroup n t f x ≤ √((1/2) n log n)`. -/
theorem exterior_heatSemigroup_temporal_harnack_of_le_sqrt
    {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume) (hf_nonneg : ∀ z, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin n)} {t kappa : ℝ} (ht : 0 < t) (hkappa : 0 < kappa)
    (h_lower : kappa ≤ heatSemigroup n t f x)
    (h_upper : ∀ τ : ℝ, 0 < τ → heatSemigroup n τ f x ≤ Real.sqrt (n : ℝ) * kappa) :
    t * max (-deriv (fun s => heatSemigroup n s f x) t) 0 / heatSemigroup n t f x ≤
      Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  generalize hH_def : heatSemigroup n t f x = H
  rw [hH_def] at h_lower
  have hH_pos : 0 < H := lt_of_lt_of_le hkappa h_lower
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => heatKernel n t (x - z) * f z / H
  have hw_nonneg : ∀ z, 0 ≤ w z := fun z =>
    div_nonneg (mul_nonneg (heatKernel_pos n ht (x - z)).le (hf_nonneg z)) hH_pos.le
  have hkf_int : Integrable (fun z => heatKernel n t (x - z) * f z) volume := by
    refine Integrable.mono' (hf_int.norm.const_mul ((4 * π * t) ^ (-((n : ℝ) / 2))))
      ((continuous_heatKernel_sub n x t).aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (heatKernel_pos n ht (x - z))]
    exact mul_le_mul_of_nonneg_right (heatKernel_le_const n ht (x - z)) (norm_nonneg _)
  have hw_int : Integrable w volume := hkf_int.div_const H
  have hw_aem : AEMeasurable (fun z => ENNReal.ofReal (w z)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hw_int.aemeasurable
  have hw_int_eq_one : ∫ z, w z = 1 := by
    dsimp [w]
    rw [integral_div]
    change heatSemigroup n t f x / H = 1
    rw [hH_def]
    exact div_self hH_pos.ne'
  let γ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.withDensity (fun z => ENNReal.ofReal (w z))
  have hγ_univ : γ univ = 1 := by
    simp only [γ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nonneg),
      hw_int_eq_one, ENNReal.ofReal_one]
  have : IsProbabilityMeasure γ := ⟨hγ_univ⟩
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ‖x - z‖ ^ 2 / (4 * t)
  have hS_cont : Continuous S := (continuous_norm_sq_sub n x).div_const (4 * t)
  have hS_nonneg : ∀ z, 0 ≤ S z := fun z => by dsimp [S]; positivity
  have hSw_int : Integrable (fun z => w z * S z) volume := by
    refine Integrable.mono' (hf_int.norm.const_mul ((4 * π * t) ^ (-((n : ℝ) / 2)) / H))
      (hw_int.aestronglyMeasurable.mul hS_cont.aestronglyMeasurable) ?_
    filter_upwards with z
    have hnonneg : 0 ≤ w z * S z := mul_nonneg (hw_nonneg z) (hS_nonneg z)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    dsimp [w, S, heatKernel]
    let u : ℝ := ‖x - z‖ ^ 2 / (4 * t)
    have hu_nonneg : 0 ≤ u := by positivity
    have hue : u * rexp (-u) ≤ 1 := by
      have h1 : u ≤ rexp u := by linarith [Real.add_one_le_exp u]
      calc u * rexp (-u) ≤ rexp u * rexp (-u) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hrew : (4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-‖x - z‖ ^ 2 / (4 * t)) * f z / H *
        (‖x - z‖ ^ 2 / (4 * t)) =
        ((4 * π * t) ^ (-((n : ℝ) / 2)) / H) * (u * rexp (-u)) * f z := by
      dsimp [u]
      have : -‖x - z‖ ^ 2 / (4 * t) = -(‖x - z‖ ^ 2 / (4 * t)) := by ring
      rw [this]
      ring
    rw [hrew]
    have hf_le : f z ≤ ‖f z‖ := le_norm_self _
    have hconst_pos : 0 < (4 * π * t) ^ (-((n : ℝ) / 2)) / H := by
      have : 0 < 4 * π * t := by positivity
      positivity
    calc ((4 * π * t) ^ (-((n : ℝ) / 2)) / H) * (u * rexp (-u)) * f z
        ≤ ((4 * π * t) ^ (-((n : ℝ) / 2)) / H) * 1 * f z := by
          apply mul_le_mul_of_nonneg_right _ (hf_nonneg z)
          exact mul_le_mul_of_nonneg_left hue hconst_pos.le
      _ ≤ ((4 * π * t) ^ (-((n : ℝ) / 2)) / H) * ‖f z‖ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hf_le hconst_pos.le
  have hS_int_γ : Integrable S γ := by
    refine ⟨hS_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hS_nonneg)]
    dsimp only [γ]
    simp_rw [← Function.comp_apply (f := ENNReal.ofReal) (g := S)]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_aem
      (ENNReal.measurable_ofReal.comp_aemeasurable hS_cont.aemeasurable)]
    refine lt_of_eq_of_lt
      (lintegral_congr fun z => (ENNReal.ofReal_mul (hw_nonneg z)).symm) ?_
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun z => mul_nonneg (hw_nonneg z) (hS_nonneg z))).mp
      hSw_int.hasFiniteIntegral
  have hint_with_γ : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous g → (∀ z, 0 ≤ g z) → ∫ z, g z ∂γ = ∫ z, w z * g z := by
    intro g hg_cont hg_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg)
        hg_cont.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun z => mul_nonneg (hw_nonneg z) (hg_nonneg z))
        (hw_int.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable)]
    dsimp only [γ]
    simp_rw [← Function.comp_apply (f := ENNReal.ofReal) (g := g)]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_aem
      (ENNReal.measurable_ofReal.comp_aemeasurable hg_cont.aemeasurable)]
    congr 1
    exact lintegral_congr fun z => (ENNReal.ofReal_mul (hw_nonneg z)).symm
  have h_mom : ∀ η : ℝ, 0 < η →
      (1 + η) ^ ((n : ℝ) / 2) * ∫ z, rexp (-η * S z) ∂γ ≤ Real.sqrt (n : ℝ) := by
    intro η hη
    have h1η : 0 < 1 + η := by linarith
    have hτ : 0 < t / (1 + η) := div_pos ht h1η
    have hint_γ : ∫ z, rexp (-η * S z) ∂γ = ∫ z, w z * rexp (-η * S z) :=
      hint_with_γ _ (Real.continuous_exp.comp (continuous_const.mul hS_cont))
        (fun z => (Real.exp_pos _).le)
    rw [hint_γ, ← integral_const_mul]
    have hresc : (∫ z, (1 + η) ^ ((n : ℝ) / 2) * (w z * rexp (-η * S z))) =
        heatSemigroup n (t / (1 + η)) f x / H := by
      unfold heatSemigroup
      rw [← integral_div]
      refine integral_congr_ae ?_
      filter_upwards with z
      dsimp [w, S]
      rw [heatKernel_rescale_div_one_add n ht h1η (x - z)]
      ring
    rw [hresc]
    calc heatSemigroup n (t / (1 + η)) f x / H
        ≤ (Real.sqrt (n : ℝ) * kappa) / H :=
          div_le_div_of_nonneg_right (h_upper (t / (1 + η)) hτ) hH_pos.le
      _ ≤ (Real.sqrt (n : ℝ) * H) / H := by
          apply div_le_div_of_nonneg_right _ hH_pos.le
          exact mul_le_mul_of_nonneg_left h_lower (Real.sqrt_nonneg _)
      _ = Real.sqrt (n : ℝ) := mul_div_cancel_right₀ _ hH_pos.ne'
  have hjensen := jensen_temporal_harnack_pos_part_le γ hn hS_int_γ
    (Eventually.of_forall hS_nonneg) h_mom
  have hint_S_γ : ∫ z, S z ∂γ = ∫ z, w z * S z :=
    hint_with_γ S hS_cont hS_nonneg
  have hderiv := (hasDerivAt_heatSemigroup_time n hf_int x ht).deriv
  have hratio_eq : -t * deriv (fun s => heatSemigroup n s f x) t / H =
      (n : ℝ) / 2 - ∫ z, S z ∂γ := by
    have hsub : (n : ℝ) / 2 - ∫ z, S z ∂γ = ∫ z, (((n : ℝ) / 2) * w z - w z * S z) := by
      rw [hint_S_γ, integral_sub (hw_int.const_mul ((n : ℝ) / 2)) hSw_int,
        integral_const_mul, hw_int_eq_one, mul_one]
    rw [hsub, hderiv, ← integral_const_mul, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards with z
    dsimp [w, S]
    field_simp [ht.ne', hH_pos.ne']
  have hpos_part : t * max (-deriv (fun s => heatSemigroup n s f x) t) 0 / H =
      max (-t * deriv (fun s => heatSemigroup n s f x) t / H) 0 := by
    have htH : 0 ≤ t / H := div_nonneg ht.le hH_pos.le
    calc t * max (-deriv (fun s => heatSemigroup n s f x) t) 0 / H
        = (t / H) * max (-deriv (fun s => heatSemigroup n s f x) t) 0 := by ring
      _ = max ((t / H) * (-deriv (fun s => heatSemigroup n s f x) t)) ((t / H) * 0) :=
          mul_max_of_nonneg _ _ htH
      _ = max (-t * deriv (fun s => heatSemigroup n s f x) t / H) 0 := by ring_nf
  rw [hpos_part, hratio_eq]
  exact hjensen

/-- Sharp numerical constant evaluation `3 / (4 * √2) < 0.5304` (eq. (3.5)). -/
theorem three_div_four_sqrt_two_lt : (3 : ℝ) / (4 * Real.sqrt 2) < 0.5304 := by
  have hpos : 0 < 4 * Real.sqrt 2 := by positivity
  rw [div_lt_iff₀ hpos]
  have hsq : (3 : ℝ) ^ 2 < (0.5304 * (4 * Real.sqrt 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [sq_nonneg (0.5304 * (4 * Real.sqrt 2) - 3)]

/-- **Exterior Collar Integral Bound (Theorem 1.3-1.4(3), eq. (3.5)):**
Whenever `t * (-∂_t Φ(z))_+ / Φ(z) ≤ √((1/2) n log n)` on the exterior collar `E` (where `Φ > κ`)
and the weighted collar Dirichlet integral satisfies
`∫ z in E, (Φ z / κ) * gradSq z ∂μ ≤ (3 / 2) * κ * m`,
the exterior collar integral satisfies
`(1 / (2 * κ)) * ∫ z in E, t z * max (-dtPhi z) 0 * gradSq z ∂μ ≤ (3 / (4 * √2)) * √(n log n) * κ * m`. -/
theorem exterior_collar_bound_integral {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {E : Set Z} (hE_meas : MeasurableSet E) {n : ℕ} (hn : 1 ≤ n)
    {Phi dtPhi gradSq t_fn : Z → ℝ} {kappa m : ℝ} (hkappa : 0 < kappa)
    (hPhi_pos : ∀ z ∈ E, kappa < Phi z)
    (hgrad_nonneg : ∀ z ∈ E, 0 ≤ gradSq z)
    (h_harnack : ∀ z ∈ E,
      t_fn z * max (-dtPhi z) 0 / Phi z ≤ Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)))
    (h_col_int : IntegrableOn (fun z => t_fn z * max (-dtPhi z) 0 * gradSq z) E μ)
    (h_dir_int : IntegrableOn (fun z => (Phi z / kappa) * gradSq z) E μ)
    (h_dir_bound : (∫ z in E, (Phi z / kappa) * gradSq z ∂μ) ≤ (3 / 2 : ℝ) * kappa * m) :
    (1 / (2 * kappa)) * (∫ z in E, t_fn z * max (-dtPhi z) 0 * gradSq z ∂μ) ≤
      (3 / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * kappa * m := by
  let H_bound : ℝ := Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ))
  have hH_nonneg : 0 ≤ H_bound := Real.sqrt_nonneg _
  have hpt : ∀ z ∈ E,
      (1 / (2 * kappa)) * (t_fn z * max (-dtPhi z) 0 * gradSq z) ≤
        ((1 / 2 : ℝ) * H_bound) * ((Phi z / kappa) * gradSq z) := by
    intro z hz
    have hPhi_z : 0 < Phi z := lt_trans hkappa (hPhi_pos z hz)
    have hrew : (1 / (2 * kappa)) * (t_fn z * max (-dtPhi z) 0 * gradSq z) =
        (1 / 2 : ℝ) * ((t_fn z * max (-dtPhi z) 0 / Phi z) * ((Phi z / kappa) * gradSq z)) := by
      field_simp [hkappa.ne', hPhi_z.ne']
    rw [hrew, mul_assoc]
    have hw_nonneg : 0 ≤ (Phi z / kappa) * gradSq z :=
      mul_nonneg (div_nonneg hPhi_z.le hkappa.le) (hgrad_nonneg z hz)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h_harnack z hz) hw_nonneg) (by norm_num)
  have hint_le : (1 / (2 * kappa)) * (∫ z in E, t_fn z * max (-dtPhi z) 0 * gradSq z ∂μ) ≤
      ((1 / 2 : ℝ) * H_bound) * (∫ z in E, (Phi z / kappa) * gradSq z ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono_on (h_col_int.const_mul _) (h_dir_int.const_mul _) hE_meas hpt
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH_rew : ((1 / 2 : ℝ) * H_bound) * ((3 / 2 : ℝ) * kappa * m) =
      (3 / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * kappa * m := by
    dsimp [H_bound]
    have h12 : (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) =
        (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by ring
    rw [← h12, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    ring
  calc (1 / (2 * kappa)) * (∫ z in E, t_fn z * max (-dtPhi z) 0 * gradSq z ∂μ)
      ≤ ((1 / 2 : ℝ) * H_bound) * (∫ z in E, (Phi z / kappa) * gradSq z ∂μ) := hint_le
    _ ≤ ((1 / 2 : ℝ) * H_bound) * ((3 / 2 : ℝ) * kappa * m) :=
        mul_le_mul_of_nonneg_left h_dir_bound (mul_nonneg (by norm_num) hH_nonneg)
    _ = (3 / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * kappa * m := hH_rew

/-- **Concrete Euclidean Heat-Measure Temporal Harnack Bound (eq. (3.4)):**
Instantiates the probability-measure Jensen Harnack inequality directly for
`dγ_{x,t}(z) = heatKernel n t (x - z) dν(z) / H_t ν(x)` on `EuclideanSpace ℝ (Fin n)`
for any Borel measure `ν` obeying `H_τ ν(x) ≤ C_Delta n * κ` (`n ≥ 2`). -/
theorem exterior_heatMeasure_temporal_harnack
    {n : ℕ} (hn : 2 ≤ n) (ν : Measure (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} {t kappa : ℝ} (ht : 0 < t) (hkappa : 0 < kappa)
    (hk_int : ∀ τ : ℝ, 0 < τ → Integrable (fun z => heatKernel n τ (x - z)) ν)
    (hS_int : Integrable (fun z => ‖x - z‖ ^ 2 * heatKernel n t (x - z)) ν)
    (h_lower : kappa ≤ ∫ z, heatKernel n t (x - z) ∂ν)
    (h_upper : ∀ τ : ℝ, 0 < τ → (∫ z, heatKernel n τ (x - z) ∂ν) ≤ C_Delta n * kappa) :
    let H := ∫ z, heatKernel n t (x - z) ∂ν
    let γ := ν.withDensity (fun z => ENNReal.ofReal (heatKernel n t (x - z) / H))
    IsProbabilityMeasure γ ∧
      max ((n : ℝ) / 2 - ∫ z, (‖x - z‖ ^ 2 / (4 * t)) ∂γ) 0 ≤
        Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  intro H γ
  have hH_pos : 0 < H := lt_of_lt_of_le hkappa h_lower
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => heatKernel n t (x - z) / H
  have hw_nonneg : ∀ z, 0 ≤ w z := fun z =>
    div_nonneg (heatKernel_pos n ht (x - z)).le hH_pos.le
  have hw_cont : Continuous w := (continuous_heatKernel_sub n x t).div_const H
  have hw_int : Integrable w ν := (hk_int t ht).div_const H
  have hw_aem : AEMeasurable (fun z => ENNReal.ofReal (w z)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hw_cont.aemeasurable
  have hw_int_one : ∫ z, w z ∂ν = 1 := by
    dsimp [w]
    rw [integral_div]
    exact div_self hH_pos.ne'
  have hγ_prob : IsProbabilityMeasure γ := by
    constructor
    simp only [γ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ z, ENNReal.ofReal (w z) ∂ν) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nonneg),
      hw_int_one, ENNReal.ofReal_one]
  refine ⟨hγ_prob, ?_⟩
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ‖x - z‖ ^ 2 / (4 * t)
  have hS_cont : Continuous S := (continuous_norm_sq_sub n x).div_const (4 * t)
  have hS_nonneg : ∀ z, 0 ≤ S z := fun z => by dsimp [S]; positivity
  have hSw_int : Integrable (fun z => w z * S z) ν := by
    have hcongr : (fun z => w z * S z) =
        fun z => (1 / (4 * t * H)) * (‖x - z‖ ^ 2 * heatKernel n t (x - z)) := by
      ext z; dsimp [w, S]; ring
    rw [hcongr]
    exact hS_int.const_mul _
  have hS_int_γ : Integrable S γ := by
    refine ⟨hS_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hS_nonneg)]
    dsimp only [γ]
    change (∫⁻ z, (ENNReal.ofReal ∘ S) z ∂ν.withDensity (fun z => ENNReal.ofReal (w z))) < ⊤
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_aem
      (ENNReal.measurable_ofReal.comp_aemeasurable hS_cont.aemeasurable)]
    refine lt_of_eq_of_lt
      (lintegral_congr fun z => (ENNReal.ofReal_mul (hw_nonneg z)).symm) ?_
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun z => mul_nonneg (hw_nonneg z) (hS_nonneg z))).mp
      hSw_int.hasFiniteIntegral
  have h_mom : ∀ η : ℝ, 0 < η →
      (1 + η) ^ ((n : ℝ) / 2) * ∫ z, rexp (-η * S z) ∂γ ≤ Real.sqrt (n : ℝ) := by
    intro η hη
    have h1η : 0 < 1 + η := by linarith
    have hτ : 0 < t / (1 + η) := div_pos ht h1η
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z => rexp (-η * S z)
    have hg_cont : Continuous g := Real.continuous_exp.comp (continuous_const.mul hS_cont)
    have hg_nonneg : ∀ z, 0 ≤ g z := fun _ => (Real.exp_pos _).le
    have hint_γ : ∫ z, g z ∂γ = ∫ z, w z * g z ∂ν := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg)
          hg_cont.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun z => mul_nonneg (hw_nonneg z) (hg_nonneg z))
          (hw_int.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable)]
      dsimp only [γ]
      change (∫⁻ z, (ENNReal.ofReal ∘ g) z ∂ν.withDensity (fun z => ENNReal.ofReal (w z))).toReal = _
      rw [lintegral_withDensity_eq_lintegral_mul₀ hw_aem
        (ENNReal.measurable_ofReal.comp_aemeasurable hg_cont.aemeasurable)]
      congr 1
      exact lintegral_congr fun z => (ENNReal.ofReal_mul (hw_nonneg z)).symm
    change (1 + η) ^ ((n : ℝ) / 2) * ∫ z, g z ∂γ ≤ Real.sqrt (n : ℝ)
    rw [hint_γ, ← integral_const_mul]
    have hresc : (∫ z, (1 + η) ^ ((n : ℝ) / 2) * (w z * g z) ∂ν) =
        (∫ z, heatKernel n (t / (1 + η)) (x - z) ∂ν) / H := by
      rw [← integral_div]
      refine integral_congr_ae ?_
      filter_upwards with z
      dsimp [w, g, S]
      rw [heatKernel_rescale_div_one_add n ht h1η (x - z)]
      ring
    rw [hresc]
    have hC_lt_sqrt : C_Delta n ≤ Real.sqrt (n : ℝ) := (C_Delta_lt_sqrt hn).le
    calc (∫ z, heatKernel n (t / (1 + η)) (x - z) ∂ν) / H
        ≤ (C_Delta n * kappa) / H :=
          div_le_div_of_nonneg_right (h_upper (t / (1 + η)) hτ) hH_pos.le
      _ ≤ (Real.sqrt (n : ℝ) * kappa) / H :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_lt_sqrt hkappa.le) hH_pos.le
      _ ≤ (Real.sqrt (n : ℝ) * H) / H :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_lower (Real.sqrt_nonneg _)) hH_pos.le
      _ = Real.sqrt (n : ℝ) := mul_div_cancel_right₀ _ hH_pos.ne'
  exact jensen_temporal_harnack_pos_part_le γ hn hS_int_γ
    (Eventually.of_forall hS_nonneg) h_mom

/-- **Concrete Euclidean `heatSemigroup` Temporal Harnack Bound under `C_Delta n` Cap
(Theorem 1.3-1.4(3), eq. (3.4)):**
Combines `C_Delta n < √n` (`n ≥ 2`) with `exterior_heatSemigroup_temporal_harnack_of_le_sqrt`. -/
theorem exterior_heatSemigroup_temporal_harnack
    {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume) (hf_nonneg : ∀ z, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin n)} {t kappa : ℝ} (ht : 0 < t) (hkappa : 0 < kappa)
    (h_lower : kappa ≤ heatSemigroup n t f x)
    (h_upper : ∀ τ : ℝ, 0 < τ → heatSemigroup n τ f x ≤ C_Delta n * kappa) :
    t * max (-deriv (fun s => heatSemigroup n s f x) t) 0 / heatSemigroup n t f x ≤
      Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  refine exterior_heatSemigroup_temporal_harnack_of_le_sqrt hn hf_int hf_nonneg ht hkappa h_lower
    fun τ hτ => le_trans (h_upper τ hτ) ?_
  exact mul_le_mul_of_nonneg_right (C_Delta_lt_sqrt hn).le hkappa.le

/-- **End-to-End Concrete `heatSemigroup` Exterior Collar Bound (Theorem 1.3-1.4(3), eq. (3.5)):**
On any measurable exterior collar subset `E ⊆ Ωᶜ ×ˢ Ioi 0` where `heatSemigroup n t f x > κ`,
under `HasExteriorLinHeatCap n Ω (fun x t => heatSemigroup n t f x) kappa` (`n ≥ 2`) and the
weighted collar Dirichlet bound `≤ (3 / 2) * κ * m`, the exterior collar integral satisfies
`I_col_ext ≤ (3 / (4 * √2)) * √(n log n) * κ * m` (with `3 / (4 * √2) < 0.5304`). -/
theorem exterior_heatSemigroup_collar_bound
    {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume) (hf_nonneg : ∀ z, 0 ≤ f z)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {E : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Ωᶜ ×ˢ Ioi (0 : ℝ))
    {gradSq : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {kappa m : ℝ} (hkappa : 0 < kappa)
    (h_collar_gt : ∀ z ∈ E, kappa < heatSemigroup n z.2 f z.1)
    (hgrad_nonneg : ∀ z ∈ E, 0 ≤ gradSq z)
    (h_cap : HasExteriorLinHeatCap n Ω (fun x t => heatSemigroup n t f x) kappa)
    (h_col_int : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
        z.2 * max (-deriv (fun s => heatSemigroup n s f z.1) z.2) 0 * gradSq z)
      E (volume.prod volume))
    (h_dir_int : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ => (heatSemigroup n z.2 f z.1 / kappa) * gradSq z)
      E (volume.prod volume))
    (h_dir_bound :
      (∫ z in E, (heatSemigroup n z.2 f z.1 / kappa) * gradSq z ∂(volume.prod volume)) ≤
        (3 / 2 : ℝ) * kappa * m) :
    (1 / (2 * kappa)) *
      (∫ z in E, z.2 * max (-deriv (fun s => heatSemigroup n s f z.1) z.2) 0 * gradSq z
        ∂(volume.prod volume)) ≤
      (3 / (4 * Real.sqrt 2)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * kappa * m := by
  refine exterior_collar_bound_integral (volume.prod volume) hE_meas (by omega) hkappa
    h_collar_gt hgrad_nonneg ?_ h_col_int h_dir_int h_dir_bound
  intro z hz
  have hz_mem := hE_sub hz
  exact exterior_heatSemigroup_temporal_harnack hn hf_int hf_nonneg hz_mem.2 hkappa
    (h_collar_gt z hz).le (h_cap z.1 hz_mem.1)

end HeatMaximalBounds
