/-
# Exact `1 / log 2` Constant-Drift Bellman Function and Subordinated Poisson Variation Constant `C_{1/2}`

This module formalizes two sharp one-dimensional and semigroup-subordination constants:

1. **Exact Optimal Weak-`(1, 1)` Constant `1 / log 2` for the 1D Constant-Drift Hessian (`§§1–3`):**
   * Strict separation `√2 < 10 / 7 < 1 / log 2` above the 2D Euclidean Hessian constant `√2`
     (Guerra, `arXiv:2608.23388v1`, 2026; Lin, 2026, Corollary A.1).
   * Closed-form `C¹` radial Bellman function `driftBellmanPsi : ℝ → ℝ` (`0` on `r ≤ 1 - log 2`,
     `(2 exp(r - 1) - r) / log 2 - 1` on `1 - log 2 < r < 1`, `r / log 2 - 1` on `r ≥ 1`), its
     global `C¹` regularity, and its 2D/complex pointwise Bellman inequality
     `(if 1 ≤ s_par² + s_perp² then 1 else 0) + ψ(r) + ψ'(r) s_par ≤ (1 / log 2) √((r + s_par)² + s_perp²)`.
   * Integral Bellman upper bound along arbitrary `C¹` real and complex profiles `m` on `[a, b]`
     with `m(a) = 0`: `∫_a^b 1_{|m'(t)| ≥ 1} e^t dt ≤ (1 / log 2) ∫_a^b |m(t) + m'(t)| e^t dt`.
   * Explicit real extremal family `hardyExtremalProfile M ε` establishing `1 / log 2 ≤ C` for every
     universal weak-type `(1, 1)` constant `C` of both the Hardy-minus-identity operator `T_H` on
     `(0, ∞)` and the 1D constant-drift Hessian `H_v^{(1)}` on `(ℝ, e^{2vx} dx)` (`v ≠ 0`).

2. **Subordinated Poisson Semigroup Variation Constant `C_{1/2} ∈ (1.141831, 1.141832)` (`§§4–6`):**
   * Lévy `1/2`-stable subordinator density `levyHalfDensity s = (1 / (2 √π)) s^{-3/2} exp(-1 / (4s))`
     on `(0, ∞)`, its exact derivative `((1 - 6s) / (4s²)) ψ_{1/2}(s)` (sign change at `s_* = 1 / 6`),
     and unit total mass `∫_{s > 0} ψ_{1/2}(s) ds = 1`.
   * Exact closed-form ergodic-subordination variation identity
     `C_{1/2} = ∫_{s > 0} s |ψ_{1/2}'(s)| ds = 1 - (4 / √π) ∫_{u > √(3/2)} e^{-u²} du + √(6 / π) e^{-3/2}`
     and certified rational enclosure `1141831 / 1000000 < C_{1/2} < 1141832 / 1000000` via telescoping
     degree-`12` Kummer polynomials (cf. Junge and Xu, `J. Amer. Math. Soc.` 20 (2007), Remark 4.7, p. 408).
   * Improper ergodic integration-by-parts identity `P_t f = ∫_0^∞ (-s ψ_{1/2}'(s)) M_{t² s} f ds`
     and universal weak-`(1, 1)` transfer `≤ C_{1/2} < 1.141832` from Hopf-Dunford-Schwartz's
     ergodic constant `1`.
-/
import RieszHessianBounds.Defs
import RieszHessianBounds.ConstantDriftOrder2Hessian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open Set Filter MeasureTheory Real intervalIntegral
open scoped ENNReal Topology

namespace RieszHessianBounds

/-! ## 1. Strict Numerical Separation `√2 < 10 / 7 < 1 / log 2` -/

/-- Rational separation `√2 < 10 / 7 < 1 / log 2` and tight decimal bracket
`1.44269504 < 1 / log 2 < 1.44269505`. -/
theorem sqrt_two_lt_inv_log_two :
    Real.sqrt 2 < (10 : ℝ) / 7 ∧
      (10 : ℝ) / 7 < 1 / Real.log 2 ∧
      Real.sqrt 2 < 1 / Real.log 2 ∧
      (1.44269504 : ℝ) < 1 / Real.log 2 ∧
      1 / Real.log 2 < (1.44269505 : ℝ) := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog_pos : 0 < Real.log 2 := by linarith
  have hsqrt2 : Real.sqrt 2 < (10 : ℝ) / 7 := by
    have hsq : Real.sqrt 2 ^ 2 < ((10 : ℝ) / 7) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h10_7 : (10 : ℝ) / 7 < 1 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog_pos]
    linarith
  have hdec_lo : (1.44269504 : ℝ) < 1 / Real.log 2 := by
    rw [lt_div_iff₀ hlog_pos]
    linarith
  have hdec_hi : 1 / Real.log 2 < (1.44269505 : ℝ) := by
    rw [div_lt_iff₀ hlog_pos]
    linarith
  exact ⟨hsqrt2, h10_7, hsqrt2.trans h10_7, hdec_lo, hdec_hi⟩

/-! ## 2. Closed-Form `C¹` Radial Bellman Function `driftBellmanPsi` & Global Pointwise Inequality -/

/-- Closed-form radial Bellman function `ψ : ℝ → ℝ` attaining the exact `1 / log 2` bound:
* `0` for `r ≤ 1 - log 2`,
* `(2 exp(r - 1) - r) / log 2 - 1` for `1 - log 2 < r < 1`,
* `r / log 2 - 1` for `r ≥ 1`. -/
noncomputable def driftBellmanPsi (r : ℝ) : ℝ :=
  if r ≤ 1 - Real.log 2 then 0
  else if r < 1 then (2 * Real.exp (r - 1) - r) / Real.log 2 - 1
  else r / Real.log 2 - 1

/-- Explicit derivative `ψ' : ℝ → ℝ` of `driftBellmanPsi`. -/
noncomputable def driftBellmanPsiDeriv (r : ℝ) : ℝ :=
  if r ≤ 1 - Real.log 2 then 0
  else if r < 1 then (2 * Real.exp (r - 1) - 1) / Real.log 2
  else 1 / Real.log 2

theorem one_sub_log_two_pos : 0 < 1 - Real.log 2 := by
  linarith [Real.log_two_lt_d9]

theorem two_mul_exp_sub_one_eq (r : ℝ) :
    2 * Real.exp (r - 1) = Real.exp (r - 1 + Real.log 2) := by
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Global nonnegativity `0 ≤ driftBellmanPsi r` for all `r ∈ ℝ`. -/
theorem driftBellmanPsi_nonneg (r : ℝ) : 0 ≤ driftBellmanPsi r := by
  unfold driftBellmanPsi
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  split_ifs with h1 h2
  · exact le_rfl
  · rw [sub_nonneg, le_div_iff₀ hlog_pos, one_mul, two_mul_exp_sub_one_eq]
    have hexp := Real.add_one_le_exp (r - 1 + Real.log 2)
    linarith
  · have hr1 : 1 ≤ r := not_lt.mp h2
    have hlog_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    rw [sub_nonneg, le_div_iff₀ hlog_pos]
    linarith

/-- Global derivative sandwich `0 ≤ driftBellmanPsiDeriv r ≤ 1 / log 2` for all `r ∈ ℝ`. -/
theorem driftBellmanPsiDeriv_bounds (r : ℝ) :
    0 ≤ driftBellmanPsiDeriv r ∧ driftBellmanPsiDeriv r ≤ 1 / Real.log 2 := by
  unfold driftBellmanPsiDeriv
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  split_ifs with h1 h2
  · exact ⟨le_rfl, by positivity⟩
  · have hr_gt : 1 - Real.log 2 < r := not_le.mp h1
    have hexp_gt : 1 < 2 * Real.exp (r - 1) := by
      rw [two_mul_exp_sub_one_eq]
      exact Real.one_lt_exp_iff.mpr (by linarith)
    have hexp_lt : Real.exp (r - 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    constructor
    · exact div_nonneg (by linarith) hlog_pos.le
    · rw [div_le_div_iff_of_pos_right hlog_pos]
      linarith
  · exact ⟨by positivity, le_rfl⟩

theorem continuous_driftBellmanPsiDeriv : Continuous driftBellmanPsiDeriv := by
  have h1 : Continuous (fun r : ℝ =>
      if r ≤ 1 - Real.log 2 then (0 : ℝ) else (2 * Real.exp (r - 1) - 1) / Real.log 2) := by
    refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const (fun r hr => ?_)
    have h2 : 2 * Real.exp (r - 1) = 1 := by
      rw [two_mul_exp_sub_one_eq, show r - 1 + Real.log 2 = 0 by linarith, Real.exp_zero]
    rw [h2, sub_self, zero_div]
  have heq : driftBellmanPsiDeriv = fun r : ℝ =>
      if r ≤ 1 then
        (if r ≤ 1 - Real.log 2 then (0 : ℝ) else (2 * Real.exp (r - 1) - 1) / Real.log 2)
      else 1 / Real.log 2 := by
    ext r
    unfold driftBellmanPsiDeriv
    by_cases hr0 : r ≤ 1 - Real.log 2
    · have hr1 : r ≤ 1 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      simp [hr0, hr1]
    · by_cases hr1 : r < 1
      · simp [hr0, hr1, hr1.le]
      · by_cases hreq : r = 1
        · subst hreq
          simp [hr0]
          ring
        · have hgt : 1 < r := lt_of_le_of_ne (not_lt.mp hr1) (Ne.symm hreq)
          simp [hr0, hr1, not_le.mpr hgt]
  rw [heq]
  refine Continuous.if_le h1 continuous_const continuous_id continuous_const (fun r hr => ?_)
  subst hr
  have hr0 : ¬((1 : ℝ) ≤ 1 - Real.log 2) := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  simp [hr0]
  ring

/-- Exact derivative `HasDerivAt driftBellmanPsi (driftBellmanPsiDeriv r) r` at every `r ∈ ℝ`
(including smooth `C¹` matching across both free-boundary knots `r = 1 - log 2` and `r = 1`). -/
theorem hasDerivAt_driftBellmanPsi (r : ℝ) :
    HasDerivAt driftBellmanPsi (driftBellmanPsiDeriv r) r := by
  set r₀ := 1 - Real.log 2
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ne : Real.log 2 ≠ 0 := hlog_pos.ne'
  have hr₀_lt_1 : r₀ < 1 := by simp [r₀, hlog_pos]
  let g_mid : ℝ → ℝ := fun x => (2 * Real.exp (x - 1) - x) / Real.log 2 - 1
  let g_hi : ℝ → ℝ := fun x => x / Real.log 2 - 1
  have hg_mid_deriv : ∀ x : ℝ, HasDerivAt g_mid ((2 * Real.exp (x - 1) - 1) / Real.log 2) x := by
    intro x
    have hd1 : HasDerivAt (fun y : ℝ => 2 * Real.exp (y - 1) - y)
        (2 * (Real.exp (x - 1) * 1) - 1) x :=
      (((hasDerivAt_id x).sub_const 1).exp.const_mul 2).sub (hasDerivAt_id x)
    have hd2 : HasDerivAt g_mid ((2 * (Real.exp (x - 1) * 1) - 1) / Real.log 2 - 0) x :=
      (hd1.div_const (Real.log 2)).sub (hasDerivAt_const x 1)
    simpa using hd2
  have hg_hi_deriv : ∀ x : ℝ, HasDerivAt g_hi (1 / Real.log 2) x := by
    intro x
    have hd : HasDerivAt g_hi (1 / Real.log 2 - 0) x :=
      ((hasDerivAt_id x).div_const (Real.log 2)).sub (hasDerivAt_const x 1)
    simpa using hd
  have hval_r0 : g_mid r₀ = 0 := by
    dsimp only [g_mid]
    have h2 : 2 * Real.exp (r₀ - 1) = 1 := by
      rw [two_mul_exp_sub_one_eq, show r₀ - 1 + Real.log 2 = 0 by simp [r₀], Real.exp_zero]
    rw [h2]
    dsimp only [r₀]
    field_simp [hlog_ne]
    ring
  have hval_1 : g_mid 1 = g_hi 1 := by
    dsimp only [g_mid, g_hi]
    norm_num
  rcases lt_trichotomy r r₀ with hlt0 | rfl | hgt0
  · have h_ev : driftBellmanPsi =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt0] with x hx
      unfold driftBellmanPsi
      exact if_pos hx.out.le
    have hd0 : driftBellmanPsiDeriv r = 0 := by
      unfold driftBellmanPsiDeriv
      exact if_pos hlt0.le
    rw [hd0]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have hd0 : driftBellmanPsiDeriv r₀ = 0 := by
      unfold driftBellmanPsiDeriv
      exact if_pos le_rfl
    rw [hd0]
    have h_left : HasDerivWithinAt driftBellmanPsi 0 (Iic r₀) r₀ := by
      refine (hasDerivWithinAt_const r₀ (Iic r₀) (0 : ℝ)).congr (fun x hx => ?_) ?_
      · unfold driftBellmanPsi; exact if_pos hx
      · unfold driftBellmanPsi; exact if_pos le_rfl
    have h_right : HasDerivWithinAt driftBellmanPsi 0 (Ici r₀) r₀ := by
      have hmid0 : (2 * Real.exp (r₀ - 1) - 1) / Real.log 2 = 0 := by
        have h2 : 2 * Real.exp (r₀ - 1) = 1 := by
          rw [two_mul_exp_sub_one_eq, show r₀ - 1 + Real.log 2 = 0 by simp [r₀], Real.exp_zero]
        rw [h2, sub_self, zero_div]
      have hw : HasDerivWithinAt g_mid 0 (Ici r₀) r₀ := by
        rw [← hmid0]
        exact (hg_mid_deriv r₀).hasDerivWithinAt
      refine hw.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr₀_lt_1)]
          with x hx_ge hx_lt1
        rcases eq_or_lt_of_le (mem_Ici.mp hx_ge) with rfl | hx_gt
        · unfold driftBellmanPsi
          rw [if_pos le_rfl, hval_r0]
        · unfold driftBellmanPsi
          rw [if_neg (not_le.mpr hx_gt), if_pos hx_lt1.out]
      · unfold driftBellmanPsi
        rw [if_pos le_rfl, hval_r0]
    have hunion := h_left.union h_right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rcases lt_trichotomy r 1 with hlt1 | rfl | hgt1
    · have h_ev : driftBellmanPsi =ᶠ[𝓝 r] g_mid := by
        filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
        unfold driftBellmanPsi
        rw [if_neg (not_le.mpr hx.1), if_pos hx.2]
      have hd_eq : driftBellmanPsiDeriv r = (2 * Real.exp (r - 1) - 1) / Real.log 2 := by
        unfold driftBellmanPsiDeriv
        rw [if_neg (not_le.mpr hgt0), if_pos hlt1]
      rw [hd_eq]
      exact (hg_mid_deriv r).congr_of_eventuallyEq h_ev
    · have hd1 : driftBellmanPsiDeriv 1 = 1 / Real.log 2 := by
        unfold driftBellmanPsiDeriv
        rw [if_neg (not_le.mpr hr₀_lt_1), if_neg (lt_irrefl 1)]
      rw [hd1]
      have h_left : HasDerivWithinAt driftBellmanPsi (1 / Real.log 2) (Iic 1) 1 := by
        have hw : HasDerivWithinAt g_mid (1 / Real.log 2) (Iic 1) 1 := by
          have hm1 : (2 * Real.exp ((1 : ℝ) - 1) - 1) / Real.log 2 = 1 / Real.log 2 := by norm_num
          rw [← hm1]
          exact (hg_mid_deriv 1).hasDerivWithinAt
        refine hw.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hr₀_lt_1)]
            with x hx_le hx_gt
          rcases eq_or_lt_of_le (mem_Iic.mp hx_le) with rfl | hlt
          · unfold driftBellmanPsi
            rw [if_neg (not_le.mpr hr₀_lt_1), if_neg (lt_irrefl 1), hval_1]
          · unfold driftBellmanPsi
            rw [if_neg (not_le.mpr hx_gt.out), if_pos hlt]
        · unfold driftBellmanPsi
          rw [if_neg (not_le.mpr hr₀_lt_1), if_neg (lt_irrefl 1), hval_1]
      have h_right : HasDerivWithinAt driftBellmanPsi (1 / Real.log 2) (Ici 1) 1 := by
        have hw : HasDerivWithinAt g_hi (1 / Real.log 2) (Ici 1) 1 :=
          (hg_hi_deriv 1).hasDerivWithinAt
        refine hw.congr (fun x hx => ?_) ?_
        · have hx_gt0 : r₀ < x := lt_of_lt_of_le hr₀_lt_1 hx
          unfold driftBellmanPsi
          rw [if_neg (not_le.mpr hx_gt0), if_neg (not_lt.mpr hx)]
        · unfold driftBellmanPsi
          rw [if_neg (not_le.mpr hr₀_lt_1), if_neg (lt_irrefl 1)]
      have hunion := h_left.union h_right
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have h_ev : driftBellmanPsi =ᶠ[𝓝 r] g_hi := by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx
        have hx_gt0 : r₀ < x := lt_trans hr₀_lt_1 hx
        unfold driftBellmanPsi
        rw [if_neg (not_le.mpr hx_gt0), if_neg (not_lt.mpr hx.out.le)]
      have hd_eq : driftBellmanPsiDeriv r = 1 / Real.log 2 := by
        unfold driftBellmanPsiDeriv
        rw [if_neg (not_le.mpr hgt0), if_neg (not_lt.mpr hgt1.le)]
      rw [hd_eq]
      exact (hg_hi_deriv r).congr_of_eventuallyEq h_ev

theorem deriv_driftBellmanPsi (r : ℝ) :
    deriv driftBellmanPsi r = driftBellmanPsiDeriv r :=
  (hasDerivAt_driftBellmanPsi r).deriv

theorem contDiff_driftBellmanPsi : ContDiff ℝ 1 driftBellmanPsi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (hasDerivAt_driftBellmanPsi r).differentiableAt, ?_⟩
  have hfun : deriv driftBellmanPsi = driftBellmanPsiDeriv := funext deriv_driftBellmanPsi
  rw [hfun]
  exact continuous_driftBellmanPsiDeriv

private lemma driftBellman_legendre_nonpos {r : ℝ} (_hr : 0 ≤ r) :
    driftBellmanPsi r - r * driftBellmanPsiDeriv r ≤ 0 := by
  unfold driftBellmanPsi driftBellmanPsiDeriv
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  split_ifs with h1 h2
  · simp
  · have hr_gt : 1 - Real.log 2 < r := not_le.mp h1
    set δ := r - (1 - Real.log 2)
    have hδ_pos : 0 ≤ δ := by linarith
    have hexp_δ : 2 * Real.exp (r - 1) = Real.exp δ := by
      rw [two_mul_exp_sub_one_eq]
      congr 1
      dsimp only [δ]
      ring
    have h1mr : 1 - r ≤ Real.log 2 * Real.exp (-δ) := by
      have hlin : 1 - r ≤ Real.log 2 * (1 - δ) := by
        dsimp only [δ]
        nlinarith
      have hexp := Real.add_one_le_exp (-δ)
      nlinarith
    have hmul : (1 - r) * Real.exp δ ≤ Real.log 2 := by
      calc
        (1 - r) * Real.exp δ ≤ (Real.log 2 * Real.exp (-δ)) * Real.exp δ :=
          mul_le_mul_of_nonneg_right h1mr (Real.exp_pos δ).le
        _ = Real.log 2 * (Real.exp (-δ) * Real.exp δ) := by ring
        _ = Real.log 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have halg : ((2 * Real.exp (r - 1) - r) / Real.log 2 - 1) -
        r * ((2 * Real.exp (r - 1) - 1) / Real.log 2) =
        ((1 - r) * (2 * Real.exp (r - 1)) - Real.log 2) / Real.log 2 := by
      field_simp [hlog_pos.ne']
      ring
    rw [halg, hexp_δ]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlog_pos.le
  · field_simp [hlog_pos.ne']
    linarith

private lemma driftBellman_at_pos_one {r : ℝ} (hr : 0 ≤ r) :
    1 + driftBellmanPsi r + driftBellmanPsiDeriv r ≤ (1 / Real.log 2) * (r + 1) := by
  unfold driftBellmanPsi driftBellmanPsiDeriv
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  split_ifs with h1 h2
  · rw [one_div_mul_eq_div, le_div_iff₀ hlog_pos]
    linarith
  · have hr_gt : 1 - Real.log 2 < r := not_le.mp h1
    set θ := (r - (1 - Real.log 2)) / Real.log 2
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hlog_pos.le
    have hθ1 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one hlog_pos).mpr (by linarith)
      linarith
    have hconv_arg : (1 - θ) • (-Real.log 2) + θ • (0 : ℝ) = r - 1 := by
      dsimp only [θ, smul_eq_mul]
      field_simp [hlog_pos.ne']
      ring
    have hconv := convexOn_exp.2 (mem_univ (-Real.log 2)) (mem_univ (0 : ℝ)) hθ1 hθ0 (by ring)
    rw [hconv_arg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_zero] at hconv
    dsimp only [smul_eq_mul] at hconv
    have h2exp : 2 * Real.exp (r - 1) ≤ r + 1 := by
      have h2 : 2 * Real.exp (r - 1) ≤ 1 + θ := by linarith
      have hθ_le_r : θ ≤ r := by
        have hdiff : r - θ = (1 - θ) * (1 - Real.log 2) := by
          dsimp only [θ]
          field_simp [hlog_pos.ne']
          ring
        nlinarith
      linarith
    rw [one_div_mul_eq_div]
    have hlhs : 1 + ((2 * Real.exp (r - 1) - r) / Real.log 2 - 1) +
        (2 * Real.exp (r - 1) - 1) / Real.log 2 =
        (4 * Real.exp (r - 1) - r - 1) / Real.log 2 := by
      field_simp [hlog_pos.ne']
      ring
    rw [hlhs, div_le_div_iff_of_pos_right hlog_pos]
    linarith
  · field_simp [hlog_pos.ne']
    linarith

private lemma driftBellman_at_neg_one {r : ℝ} (hr : 0 ≤ r) :
    1 + driftBellmanPsi r - driftBellmanPsiDeriv r ≤ (1 / Real.log 2) * |r - 1| := by
  unfold driftBellmanPsi driftBellmanPsiDeriv
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  split_ifs with h1 h2
  · have hr1 : r ≤ 1 := by linarith
    rw [abs_of_nonpos (by linarith), one_div_mul_eq_div, le_div_iff₀ hlog_pos]
    linarith
  · rw [abs_of_nonpos (by linarith), one_div_mul_eq_div]
    field_simp [hlog_pos.ne']
    linarith
  · have hr1 : 1 ≤ r := not_lt.mp h2
    rw [abs_of_nonneg (by linarith), one_div_mul_eq_div]
    field_simp [hlog_pos.ne']
    linarith

/-- **Global 2D / Complex Pointwise Bellman Inequality (`1 / log 2`):**
For every `r ≥ 0` and all `s_par, s_perp ∈ ℝ`,
`(if 1 ≤ s_par² + s_perp² then 1 else 0) + ψ(r) + ψ'(r) s_par ≤ (1 / log 2) √((r + s_par)² + s_perp²)`. -/
theorem driftBellmanPsi_pointwise_ineq {r : ℝ} (hr : 0 ≤ r) (s_par s_perp : ℝ) :
    (if 1 ≤ s_par ^ 2 + s_perp ^ 2 then (1 : ℝ) else 0) +
        driftBellmanPsi r + driftBellmanPsiDeriv r * s_par ≤
      (1 / Real.log 2) * Real.sqrt ((r + s_par) ^ 2 + s_perp ^ 2) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < 1 / Real.log 2 := by positivity
  obtain ⟨hd_lo, hd_hi⟩ := driftBellmanPsiDeriv_bounds r
  have hsqrt_ge_abs : |r + s_par| ≤ Real.sqrt ((r + s_par) ^ 2 + s_perp ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s_perp])
  split_ifs with hs1
  · rcases lt_or_ge s_par (-1) with hlt_neg1 | hge_neg1
    · suffices h1 : 1 + driftBellmanPsi r + driftBellmanPsiDeriv r * s_par ≤
          (1 / Real.log 2) * |r + s_par| by
        exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_ge_abs hc_pos.le)
      by_cases hr1 : r < 1
      · have hrs_neg : r + s_par < 0 := by linarith
        have hneg1 := driftBellman_at_neg_one hr
        rw [abs_of_nonpos (by linarith : r - 1 ≤ 0)] at hneg1
        rw [abs_of_neg hrs_neg]
        have hstep : driftBellmanPsiDeriv r * (s_par + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hd_lo (by linarith)
        have hstep2 : 0 ≤ (1 / Real.log 2) * (-s_par - 1) :=
          mul_nonneg hc_pos.le (by linarith)
        linarith
      · have hr_ge1 : 1 ≤ r := not_lt.mp hr1
        have hr_gt0 : 1 - Real.log 2 < r := by linarith
        have hpsi : driftBellmanPsi r = r / Real.log 2 - 1 := by
          unfold driftBellmanPsi
          rw [if_neg (not_le.mpr hr_gt0), if_neg hr1]
        have hdpsi : driftBellmanPsiDeriv r = 1 / Real.log 2 := by
          unfold driftBellmanPsiDeriv
          rw [if_neg (not_le.mpr hr_gt0), if_neg hr1]
        rw [hpsi, hdpsi]
        have hlhs : 1 + (r / Real.log 2 - 1) + (1 / Real.log 2) * s_par =
            (1 / Real.log 2) * (r + s_par) := by ring
        rw [hlhs]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hc_pos.le
    · rcases lt_or_ge 1 s_par with hgt_pos1 | hle_pos1
      · suffices h1 : 1 + driftBellmanPsi r + driftBellmanPsiDeriv r * s_par ≤
            (1 / Real.log 2) * |r + s_par| by
          exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_ge_abs hc_pos.le)
        have hrs_pos : 0 ≤ r + s_par := by linarith
        rw [abs_of_nonneg hrs_pos]
        have hpos1 := driftBellman_at_pos_one hr
        have hslope : driftBellmanPsiDeriv r * (s_par - 1) ≤ (1 / Real.log 2) * (s_par - 1) :=
          mul_le_mul_of_nonneg_right hd_hi (by linarith)
        linarith
      · -- Concave chord interpolation on `s_par ∈ [-1, 1]`
        set α := (1 - s_par) / 2
        set β := (1 + s_par) / 2
        have hα : 0 ≤ α := by dsimp [α]; linarith
        have hβ : 0 ≤ β := by dsimp [β]; linarith
        have hαβ : α + β = 1 := by dsimp [α, β]; ring
        have hneg1 := driftBellman_at_neg_one hr
        have hpos1 := driftBellman_at_pos_one hr
        have hlin_comb : 1 + driftBellmanPsi r + driftBellmanPsiDeriv r * s_par =
            α * (1 + driftBellmanPsi r - driftBellmanPsiDeriv r) +
              β * (1 + driftBellmanPsi r + driftBellmanPsiDeriv r) := by
          dsimp [α, β]
          ring
        have hchord1 : 1 + driftBellmanPsi r + driftBellmanPsiDeriv r * s_par ≤
            (1 / Real.log 2) * (α * |r - 1| + β * (r + 1)) := by
          rw [hlin_comb]
          nlinarith
        have hchord_nn : 0 ≤ α * |r - 1| + β * (r + 1) := by positivity
        have hsq_le : (α * |r - 1| + β * (r + 1)) ^ 2 ≤ (r + s_par) ^ 2 + s_perp ^ 2 := by
          have habs_sq : |r - 1| ^ 2 = (r - 1) ^ 2 := sq_abs _
          have hjensen : (α * |r - 1| + β * (r + 1)) ^ 2 ≤
              α * |r - 1| ^ 2 + β * (r + 1) ^ 2 := by
            have hdiff : (α + β) * (α * |r - 1| ^ 2 + β * (r + 1) ^ 2) -
                (α * |r - 1| + β * (r + 1)) ^ 2 = α * β * (|r - 1| - (r + 1)) ^ 2 := by ring
            rw [hαβ, one_mul] at hdiff
            have hnn : 0 ≤ α * β * (|r - 1| - (r + 1)) ^ 2 := by positivity
            linarith
          have haff : α * (r - 1) ^ 2 + β * (r + 1) ^ 2 = r ^ 2 + 2 * r * s_par + 1 := by
            dsimp [α, β]
            ring
          rw [habs_sq, haff] at hjensen
          have hperp : r ^ 2 + 2 * r * s_par + 1 ≤ (r + s_par) ^ 2 + s_perp ^ 2 := by
            nlinarith
          exact hjensen.trans hperp
        have hsqrt_le : α * |r - 1| + β * (r + 1) ≤
            Real.sqrt ((r + s_par) ^ 2 + s_perp ^ 2) := by
          rw [← Real.sqrt_sq hchord_nn]
          exact Real.sqrt_le_sqrt hsq_le
        exact hchord1.trans (mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le)
  · -- Sub-unit step `s_par² + s_perp² < 1`: indicator vanishes
    have hleg := driftBellman_legendre_nonpos hr
    have hrewrite : 0 + driftBellmanPsi r + driftBellmanPsiDeriv r * s_par =
        (driftBellmanPsi r - r * driftBellmanPsiDeriv r) +
          driftBellmanPsiDeriv r * (r + s_par) := by ring
    rw [hrewrite]
    have hprod : driftBellmanPsiDeriv r * (r + s_par) ≤ (1 / Real.log 2) * |r + s_par| := by
      calc
        driftBellmanPsiDeriv r * (r + s_par)
          ≤ driftBellmanPsiDeriv r * |r + s_par| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hd_lo
        _ ≤ (1 / Real.log 2) * |r + s_par| :=
            mul_le_mul_of_nonneg_right hd_hi (abs_nonneg _)
    have h1 : (driftBellmanPsi r - r * driftBellmanPsiDeriv r) +
        driftBellmanPsiDeriv r * (r + s_par) ≤ (1 / Real.log 2) * |r + s_par| := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_ge_abs hc_pos.le)

/-! ## 3. Integral Bellman Consequence on `[a, b]` & Extremal Family `h_{M, ε}` -/

/-- Even radial extension `x ↦ driftBellmanPsi |x|` on `ℝ` is globally differentiable, because
`driftBellmanPsi` vanishes identically on `(- (1 - log 2), 1 - log 2)`. -/
theorem hasDerivAt_driftBellmanPsi_abs (x : ℝ) :
    HasDerivAt (fun y : ℝ => driftBellmanPsi |y|)
      (driftBellmanPsiDeriv |x| * (if 0 ≤ x then 1 else -1)) x := by
  set r₀ := 1 - Real.log 2
  have hr₀_pos : 0 < r₀ := one_sub_log_two_pos
  by_cases hx_small : |x| < r₀
  · have h_ev : (fun y : ℝ => driftBellmanPsi |y|) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {y : ℝ | |y| < r₀} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hx_small] with y hy
      unfold driftBellmanPsi
      exact if_pos (le_of_lt hy)
    have hd0 : driftBellmanPsiDeriv |x| = 0 := by
      unfold driftBellmanPsiDeriv
      exact if_pos hx_small.le
    rw [hd0, zero_mul]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hx_small
      exact hx_small hr₀_pos
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · have h_ev : (fun y : ℝ => driftBellmanPsi |y|) =ᶠ[𝓝 x]
          (fun y : ℝ => driftBellmanPsi (-y)) := by
        filter_upwards [Iio_mem_nhds hx_neg] with y hy
        rw [abs_of_neg hy]
      rw [if_neg (not_le.mpr hx_neg), abs_of_neg hx_neg]
      exact ((hasDerivAt_driftBellmanPsi (-x)).comp x (hasDerivAt_neg x)).congr_of_eventuallyEq h_ev
    · have h_ev : (fun y : ℝ => driftBellmanPsi |y|) =ᶠ[𝓝 x] driftBellmanPsi := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy
        rw [abs_of_pos hy]
      rw [if_pos hx_pos.le, mul_one, abs_of_pos hx_pos]
      exact (hasDerivAt_driftBellmanPsi x).congr_of_eventuallyEq h_ev

/-- Complex radial extension `z ↦ driftBellmanPsi ‖z‖` along any differentiable curve `m : ℝ → ℂ`
is differentiable everywhere on `ℝ` (flat near `0` because `1 - log 2 > 0`). -/
theorem hasDerivAt_driftBellmanPsi_complex_norm {m : ℝ → ℂ} {m' : ℂ} {t : ℝ}
    (hm : HasDerivAt m m' t) :
    HasDerivAt (fun τ : ℝ => driftBellmanPsi ‖m τ‖)
      (driftBellmanPsiDeriv ‖m t‖ *
        (if m t = 0 then 0 else ((m t).re * m'.re + (m t).im * m'.im) / ‖m t‖)) t := by
  set r₀ := 1 - Real.log 2
  have hr₀_pos : 0 < r₀ := one_sub_log_two_pos
  by_cases hsmall : ‖m t‖ < r₀
  · have hev_lt : ∀ᶠ τ in 𝓝 t, ‖m τ‖ < r₀ :=
      hm.continuousAt.norm.eventually (gt_mem_nhds hsmall)
    have h_ev : (fun τ : ℝ => driftBellmanPsi ‖m τ‖) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [hev_lt] with τ hτ
      unfold driftBellmanPsi
      exact if_pos hτ.le
    have hd0 : driftBellmanPsiDeriv ‖m t‖ = 0 := by
      unfold driftBellmanPsiDeriv
      exact if_pos hsmall.le
    rw [hd0, zero_mul]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have hne0 : m t ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hsmall
      exact hsmall hr₀_pos
    have hnorm_pos : 0 < ‖m t‖ := norm_pos_iff.mpr hne0
    have hre : HasDerivAt (fun τ => (m τ).re) m'.re t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hm)
    have him : HasDerivAt (fun τ => (m τ).im) m'.im t :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hm)
    have hsq : HasDerivAt (fun τ => (m τ).re ^ 2 + (m τ).im ^ 2)
        (2 * (m t).re * m'.re + 2 * (m t).im * m'.im) t :=
      ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)
    have hsq_eq : (m t).re ^ 2 + (m t).im ^ 2 = ‖m t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hsum_pos : (m t).re ^ 2 + (m t).im ^ 2 ≠ 0 := by
      rw [hsq_eq]
      exact pow_ne_zero 2 hnorm_pos.ne'
    have hnorm_eq : (fun τ => ‖m τ‖) = fun τ => Real.sqrt ((m τ).re ^ 2 + (m τ).im ^ 2) := by
      ext τ
      rw [← Real.sqrt_sq (norm_nonneg (m τ)), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring_nf
    have hnorm_deriv : HasDerivAt (fun τ => ‖m τ‖)
        (((m t).re * m'.re + (m t).im * m'.im) / ‖m t‖) t := by
      rw [hnorm_eq]
      refine (hsq.sqrt hsum_pos).congr_deriv ?_
      have hsqrt_eq : Real.sqrt ((m t).re ^ 2 + (m t).im ^ 2) = ‖m t‖ := by
        rw [hsq_eq, Real.sqrt_sq (norm_nonneg _)]
      rw [hsqrt_eq]
      field_simp [hnorm_pos.ne']
    rw [if_neg hne0]
    exact (hasDerivAt_driftBellmanPsi ‖m t‖).comp t hnorm_deriv

/-- **Integral Bellman Consequence Along `C¹` Real Profiles (`m : ℝ → ℝ` with `m a = 0`):**
For any `ContDiff ℝ 1 m` and `a ≤ b` with `m a = 0`,
`∫ t in a..b, (if 1 ≤ |deriv m t| then exp t else 0) ≤ (1 / log 2) * ∫ t in a..b, |m t + deriv m t| * exp t`. -/
theorem driftBellman_integral_real {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) {a b : ℝ}
    (hab : a ≤ b) (hma : m a = 0) :
    ∫ t in a..b, (if 1 ≤ |deriv m t| then Real.exp t else 0) ≤
      (1 / Real.log 2) * ∫ t in a..b, |m t + deriv m t| * Real.exp t := by
  let F : ℝ → ℝ := fun t => Real.exp t * driftBellmanPsi |m t|
  let F' : ℝ → ℝ := fun t => Real.exp t *
    (driftBellmanPsi |m t| +
      driftBellmanPsiDeriv |m t| * ((if 0 ≤ m t then (1 : ℝ) else -1) * deriv m t))
  have hm_diff : Differentiable ℝ m := hm.differentiable one_ne_zero
  have hm'_cont : Continuous (deriv m) := hm.continuous_deriv le_rfl
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have hcomp := (hasDerivAt_driftBellmanPsi_abs (m t)).comp t (hm_diff t).hasDerivAt
    have hprod := (Real.hasDerivAt_exp t).mul hcomp
    exact hprod.congr_deriv (by dsimp [F']; ring)
  have hF'_cont : Continuous F' := by
    have hcont_psi : Continuous (fun t => driftBellmanPsi |m t|) :=
      contDiff_driftBellmanPsi.continuous.comp (continuous_abs.comp hm.continuous)
    refine continuous_exp.mul (hcont_psi.add ?_)
    have h_zero_mul : Continuous (fun x : ℝ =>
        driftBellmanPsiDeriv |x| * (if 0 ≤ x then (1 : ℝ) else -1)) := by
      have hc1 : Continuous (fun x : ℝ => driftBellmanPsiDeriv |x| * (-1 : ℝ)) :=
        (continuous_driftBellmanPsiDeriv.comp continuous_abs).mul continuous_const
      have hc2 : Continuous (fun x : ℝ => driftBellmanPsiDeriv |x| * (1 : ℝ)) :=
        (continuous_driftBellmanPsiDeriv.comp continuous_abs).mul continuous_const
      have heq_br : (fun x : ℝ => driftBellmanPsiDeriv |x| * (if 0 ≤ x then (1 : ℝ) else -1)) =
          fun x : ℝ => if 0 ≤ x then driftBellmanPsiDeriv |x| * 1 else driftBellmanPsiDeriv |x| * (-1) := by
        ext x; split_ifs <;> ring
      rw [heq_br]
      refine Continuous.if_le hc2 hc1 continuous_const continuous_id (fun x hx => ?_)
      rw [← hx]
      have hd0 : driftBellmanPsiDeriv 0 = 0 := by
        unfold driftBellmanPsiDeriv
        exact if_pos one_sub_log_two_pos.le
      simp [hd0]
    have heq : (fun t => driftBellmanPsiDeriv |m t| *
          ((if 0 ≤ m t then (1 : ℝ) else -1) * deriv m t)) =
        fun t => (driftBellmanPsiDeriv |m t| * (if 0 ≤ m t then (1 : ℝ) else -1)) * deriv m t := by
      ext t; ring
    rw [heq]
    exact (h_zero_mul.comp hm.continuous).mul hm'_cont
  let ind_fn : ℝ → ℝ := fun t => if 1 ≤ |deriv m t| then Real.exp t else 0
  let rhs_fn : ℝ → ℝ := fun t => (1 / Real.log 2) * (|m t + deriv m t| * Real.exp t)
  have hind_int : IntervalIntegrable ind_fn volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hset_meas : MeasurableSet {t : ℝ | 1 ≤ |deriv m t|} :=
      isClosed_le continuous_const (continuous_abs.comp hm'_cont) |>.measurableSet
    have hind_eq : ind_fn = {t : ℝ | 1 ≤ |deriv m t|}.indicator Real.exp := by
      ext t
      by_cases ht : 1 ≤ |deriv m t| <;> simp [ind_fn, ht]
    rw [hind_eq]
    exact (Real.continuous_exp.integrableOn_Ioc).indicator hset_meas
  have hF'_int : IntervalIntegrable F' volume a b := hF'_cont.intervalIntegrable a b
  have hrhs_int : IntervalIntegrable rhs_fn volume a b := by
    have hcont : Continuous rhs_fn := by
      dsimp only [rhs_fn]
      fun_prop
    exact hcont.intervalIntegrable a b
  have hpt : ∀ t : ℝ, ind_fn t + F' t ≤ rhs_fn t := by
    intro t
    dsimp only [ind_fn, F', rhs_fn]
    set sgn : ℝ := if 0 ≤ m t then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by
      dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_m : |m t| + sgn * deriv m t = sgn * (m t + deriv m t) := by
      dsimp [sgn]
      split_ifs with hm0
      · rw [abs_of_nonneg hm0]; ring
      · rw [abs_of_neg (not_le.mp hm0)]; ring
    have hbell := driftBellmanPsi_pointwise_ineq (abs_nonneg (m t)) (sgn * deriv m t) 0
    have hs_sq : (sgn * deriv m t) ^ 2 + (0 : ℝ) ^ 2 = |deriv m t| ^ 2 := by
      rw [mul_pow, hsgn_sq, sq_abs]
      ring
    have h_iff : (1 ≤ (sgn * deriv m t) ^ 2 + (0 : ℝ) ^ 2) ↔ (1 ≤ |deriv m t|) := by
      rw [hs_sq]
      constructor <;> intro h <;> nlinarith [abs_nonneg (deriv m t)]
    have hite : (if 1 ≤ (sgn * deriv m t) ^ 2 + (0 : ℝ) ^ 2 then (1 : ℝ) else 0) =
        (if 1 ≤ |deriv m t| then 1 else 0) := if_congr h_iff rfl rfl
    have hrad : Real.sqrt ((|m t| + sgn * deriv m t) ^ 2 + (0 : ℝ) ^ 2) = |m t + deriv m t| := by
      have h0 : (|m t| + sgn * deriv m t) ^ 2 + (0 : ℝ) ^ 2 = (|m t| + sgn * deriv m t) ^ 2 := by ring
      rw [h0, Real.sqrt_sq_eq_abs, hsgn_m, abs_mul,
          show |sgn| = 1 by (dsimp [sgn]; split_ifs <;> norm_num), one_mul]
    rw [hite, hrad] at hbell
    have hmul := mul_le_mul_of_nonneg_right hbell (Real.exp_pos t).le
    have hlhs_eq : ((if 1 ≤ |deriv m t| then (1 : ℝ) else 0) + driftBellmanPsi |m t| +
        driftBellmanPsiDeriv |m t| * (sgn * deriv m t)) * Real.exp t =
        (if 1 ≤ |deriv m t| then Real.exp t else 0) +
          Real.exp t * (driftBellmanPsi |m t| +
            driftBellmanPsiDeriv |m t| * (sgn * deriv m t)) := by
      split_ifs <;> ring
    linarith
  have hint_le : ∫ t in a..b, (ind_fn t + F' t) ≤ ∫ t in a..b, rhs_fn t :=
    intervalIntegral.integral_mono_on hab (hind_int.add hF'_int) hrhs_int (fun t _ => hpt t)
  rw [intervalIntegral.integral_add hind_int hF'_int] at hint_le
  have hftc : ∫ t in a..b, F' t = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t) hF'_int
  have hFa : F a = 0 := by
    dsimp only [F]
    rw [hma, abs_zero]
    unfold driftBellmanPsi
    rw [if_pos one_sub_log_two_pos.le, mul_zero]
  have hFb_nn : 0 ≤ F b :=
    mul_nonneg (Real.exp_pos b).le (driftBellmanPsi_nonneg |m b|)
  have hrhs_pull : ∫ t in a..b, rhs_fn t =
      (1 / Real.log 2) * ∫ t in a..b, |m t + deriv m t| * Real.exp t := by
    dsimp only [rhs_fn]
    exact intervalIntegral.integral_const_mul _ _
  linarith

/-- **Integral Bellman Consequence Along `C¹` Complex Profiles (`m : ℝ → ℂ` with `m a = 0`):**
For any `ContDiff ℝ 1 m` and `a ≤ b` with `m a = 0`,
`∫ t in a..b, (if 1 ≤ ‖deriv m t‖ then exp t else 0) ≤ (1 / log 2) * ∫ t in a..b, ‖m t + deriv m t‖ * exp t`. -/
theorem driftBellman_integral_complex {m : ℝ → ℂ} (hm : ContDiff ℝ 1 m) {a b : ℝ}
    (hab : a ≤ b) (hma : m a = 0) :
    ∫ t in a..b, (if 1 ≤ ‖deriv m t‖ then Real.exp t else 0) ≤
      (1 / Real.log 2) * ∫ t in a..b, ‖m t + deriv m t‖ * Real.exp t := by
  let s_par : ℝ → ℝ := fun t =>
    if m t = 0 then 0 else ((m t).re * (deriv m t).re + (m t).im * (deriv m t).im) / ‖m t‖
  let F : ℝ → ℝ := fun t => Real.exp t * driftBellmanPsi ‖m t‖
  let F' : ℝ → ℝ := fun t => Real.exp t *
    (driftBellmanPsi ‖m t‖ + driftBellmanPsiDeriv ‖m t‖ * s_par t)
  have hm_diff : Differentiable ℝ m := hm.differentiable one_ne_zero
  have hm'_cont : Continuous (deriv m) := hm.continuous_deriv le_rfl
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have hcomp := hasDerivAt_driftBellmanPsi_complex_norm (hm_diff t).hasDerivAt
    have hprod := (Real.hasDerivAt_exp t).mul hcomp
    exact hprod.congr_deriv (by dsimp [F', s_par]; ring)
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Ioc a b)) := by
    have hderiv_eq : F' = deriv F := funext fun t => ((hF_deriv t).deriv).symm
    rw [hderiv_eq]
    exact (aemeasurable_deriv F _).aestronglyMeasurable
  have hF'_int : IntervalIntegrable F' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    -- Bound `|F' t|` on `Ioc a b` using continuity of `m` and `deriv m` on compact `Icc a b`
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hm.continuous.continuousOn (s := Icc a b))
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hm'_cont.continuousOn (s := Icc a b))
    let B : ℝ := Real.exp b * ((1 / Real.log 2) * (max M₁ 0 + max M₂ 0) + 1)
    have hdom : IntegrableOn (fun _ : ℝ => B) (Ioc a b) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' hF'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_cc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hexp_le : Real.exp t ≤ Real.exp b := Real.exp_le_exp.mpr ht.2
    have hpsi_le : driftBellmanPsi ‖m t‖ ≤ (1 / Real.log 2) * ‖m t‖ + 1 := by
      have hleg := driftBellman_legendre_nonpos (norm_nonneg (m t))
      have hd := (driftBellmanPsiDeriv_bounds ‖m t‖).2
      have : ‖m t‖ * driftBellmanPsiDeriv ‖m t‖ ≤ ‖m t‖ * (1 / Real.log 2) :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      linarith
    have hspar_le : |s_par t| ≤ ‖deriv m t‖ := by
      dsimp only [s_par]
      split_ifs with h0
      · simp
      · have hnorm_pos : 0 < ‖m t‖ := norm_pos_iff.mpr h0
        rw [abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos]
        have hcs : ((m t).re * (deriv m t).re + (m t).im * (deriv m t).im) ^ 2 ≤
            (‖m t‖ * ‖deriv m t‖) ^ 2 := by
          have hn1 : ‖m t‖ ^ 2 = (m t).re ^ 2 + (m t).im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          have hn2 : ‖deriv m t‖ ^ 2 = (deriv m t).re ^ 2 + (deriv m t).im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [mul_pow, hn1, hn2]
          have hlag : ((m t).re ^ 2 + (m t).im ^ 2) * ((deriv m t).re ^ 2 + (deriv m t).im ^ 2) -
              ((m t).re * (deriv m t).re + (m t).im * (deriv m t).im) ^ 2 =
              ((m t).re * (deriv m t).im - (m t).im * (deriv m t).re) ^ 2 := by ring
          nlinarith [sq_nonneg ((m t).re * (deriv m t).im - (m t).im * (deriv m t).re)]
        have hrhs_nn : 0 ≤ ‖m t‖ * ‖deriv m t‖ := by positivity
        rw [← sq_abs] at hcs
        nlinarith [abs_nonneg ((m t).re * (deriv m t).re + (m t).im * (deriv m t).im)]
    obtain ⟨hd0, hd1⟩ := driftBellmanPsiDeriv_bounds ‖m t‖
    have hpsi0 := driftBellmanPsi_nonneg ‖m t‖
    have hm1_le : ‖m t‖ ≤ max M₁ 0 := (hM₁ t ht_cc).trans (le_max_left _ _)
    have hm2_le : ‖deriv m t‖ ≤ max M₂ 0 := (hM₂ t ht_cc).trans (le_max_left _ _)
    have hterm_abs : |driftBellmanPsi ‖m t‖ + driftBellmanPsiDeriv ‖m t‖ * s_par t| ≤
        (1 / Real.log 2) * (max M₁ 0 + max M₂ 0) + 1 := by
      have hab1 : |driftBellmanPsiDeriv ‖m t‖ * s_par t| ≤ (1 / Real.log 2) * max M₂ 0 := by
        rw [abs_mul, abs_of_nonneg hd0]
        calc
          driftBellmanPsiDeriv ‖m t‖ * |s_par t|
            ≤ (1 / Real.log 2) * ‖deriv m t‖ := mul_le_mul hd1 hspar_le (abs_nonneg _) (by positivity)
          _ ≤ (1 / Real.log 2) * max M₂ 0 :=
              mul_le_mul_of_nonneg_left hm2_le (by positivity)
      have hab0 : driftBellmanPsi ‖m t‖ ≤ (1 / Real.log 2) * max M₁ 0 + 1 := by
        have : (1 / Real.log 2) * ‖m t‖ ≤ (1 / Real.log 2) * max M₁ 0 :=
          mul_le_mul_of_nonneg_left hm1_le (by positivity)
        linarith
      rw [abs_le] at hab1 ⊢
      constructor <;> linarith
    rw [Real.norm_eq_abs, show F' t = Real.exp t *
      (driftBellmanPsi ‖m t‖ + driftBellmanPsiDeriv ‖m t‖ * s_par t) from rfl,
      abs_mul, abs_of_pos (Real.exp_pos t)]
    exact mul_le_mul hexp_le hterm_abs (abs_nonneg _) (Real.exp_pos b).le
  let ind_fn : ℝ → ℝ := fun t => if 1 ≤ ‖deriv m t‖ then Real.exp t else 0
  let rhs_fn : ℝ → ℝ := fun t => (1 / Real.log 2) * (‖m t + deriv m t‖ * Real.exp t)
  have hind_int : IntervalIntegrable ind_fn volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hset_meas : MeasurableSet {t : ℝ | 1 ≤ ‖deriv m t‖} :=
      isClosed_le continuous_const hm'_cont.norm |>.measurableSet
    have hind_eq : ind_fn = {t : ℝ | 1 ≤ ‖deriv m t‖}.indicator Real.exp := by
      ext t; by_cases ht : 1 ≤ ‖deriv m t‖ <;> simp [ind_fn, ht]
    rw [hind_eq]
    exact (Real.continuous_exp.integrableOn_Ioc).indicator hset_meas
  have hrhs_int : IntervalIntegrable rhs_fn volume a b := by
    have hcont : Continuous rhs_fn := by dsimp only [rhs_fn]; fun_prop
    exact hcont.intervalIntegrable a b
  have hpt : ∀ t : ℝ, ind_fn t + F' t ≤ rhs_fn t := by
    intro t
    dsimp only [ind_fn, F', rhs_fn]
    let s_perp : ℝ :=
      if m t = 0 then ‖deriv m t‖
      else ((m t).re * (deriv m t).im - (m t).im * (deriv m t).re) / ‖m t‖
    have hlag1 : (s_par t) ^ 2 + s_perp ^ 2 = ‖deriv m t‖ ^ 2 := by
      dsimp only [s_par, s_perp]
      split_ifs with h0
      · ring
      · have hpos : ‖m t‖ ≠ 0 := (norm_pos_iff.mpr h0).ne'
        have hn1 : ‖m t‖ ^ 2 = (m t).re ^ 2 + (m t).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hn2 : ‖deriv m t‖ ^ 2 = (deriv m t).re ^ 2 + (deriv m t).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        field_simp [hpos]
        rw [hn1, hn2]
        ring
    have hlag2 : (‖m t‖ + s_par t) ^ 2 + s_perp ^ 2 = ‖m t + deriv m t‖ ^ 2 := by
      have hexp1 : (‖m t‖ + s_par t) ^ 2 + s_perp ^ 2 =
          ‖m t‖ ^ 2 + 2 * ‖m t‖ * s_par t + ((s_par t) ^ 2 + s_perp ^ 2) := by ring
      rw [hexp1, hlag1]
      have hprod : 2 * ‖m t‖ * s_par t =
          2 * ((m t).re * (deriv m t).re + (m t).im * (deriv m t).im) := by
        dsimp only [s_par]
        split_ifs with h0
        · simp [h0]
        · have hpos : ‖m t‖ ≠ 0 := (norm_pos_iff.mpr h0).ne'
          field_simp [hpos]
      rw [hprod, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply,
          Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im]
      ring
    have hbell := driftBellmanPsi_pointwise_ineq (norm_nonneg (m t)) (s_par t) s_perp
    have h_iff : (1 ≤ (s_par t) ^ 2 + s_perp ^ 2) ↔ (1 ≤ ‖deriv m t‖) := by
      rw [hlag1]
      constructor <;> intro h <;> nlinarith [norm_nonneg (deriv m t)]
    have hite : (if 1 ≤ (s_par t) ^ 2 + s_perp ^ 2 then (1 : ℝ) else 0) =
        (if 1 ≤ ‖deriv m t‖ then 1 else 0) := if_congr h_iff rfl rfl
    rw [hite, hlag2, Real.sqrt_sq (norm_nonneg _)] at hbell
    have hmul := mul_le_mul_of_nonneg_right hbell (Real.exp_pos t).le
    have hlhs_eq : ((if 1 ≤ ‖deriv m t‖ then (1 : ℝ) else 0) + driftBellmanPsi ‖m t‖ +
        driftBellmanPsiDeriv ‖m t‖ * s_par t) * Real.exp t =
        (if 1 ≤ ‖deriv m t‖ then Real.exp t else 0) +
          Real.exp t * (driftBellmanPsi ‖m t‖ + driftBellmanPsiDeriv ‖m t‖ * s_par t) := by
      split_ifs <;> ring
    linarith
  have hint_le : ∫ t in a..b, (ind_fn t + F' t) ≤ ∫ t in a..b, rhs_fn t :=
    intervalIntegral.integral_mono_on hab (hind_int.add hF'_int) hrhs_int (fun t _ => hpt t)
  rw [intervalIntegral.integral_add hind_int hF'_int] at hint_le
  have hftc : ∫ t in a..b, F' t = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t) hF'_int
  have hFa : F a = 0 := by
    dsimp only [F]
    rw [hma, norm_zero]
    unfold driftBellmanPsi
    rw [if_pos one_sub_log_two_pos.le, mul_zero]
  have hFb_nn : 0 ≤ F b :=
    mul_nonneg (Real.exp_pos b).le (driftBellmanPsi_nonneg ‖m b‖)
  have hrhs_pull : ∫ t in a..b, rhs_fn t =
      (1 / Real.log 2) * ∫ t in a..b, ‖m t + deriv m t‖ * Real.exp t := by
    dsimp only [rhs_fn]
    exact intervalIntegral.integral_const_mul _ _
  linarith

/-! ### Real Extremal Family `h_{M, ε}` Establishing Sharp Lower Bound `≥ 1 / log 2` -/

/-- Explicit real-valued extremal family `h_{M, ε} : ℝ → ℝ` for the Hardy-minus-identity operator
`(T_H h)(u) = -h(u) + (1 / u) ∫_{s ∈ (0, u)} h(s) ds`:
`h_{M, ε}(u) = (M / ε) 1_{(0, ε)}(u) + (M - 1 - log u) 1_{(1, 2 exp(M - 1))}(u)`. -/
noncomputable def hardyExtremalProfile (M eps u : ℝ) : ℝ :=
  (Ioo 0 eps).indicator (fun _ => M / eps) u +
    (Ioo 1 (2 * Real.exp (M - 1))).indicator (fun y => M - 1 - Real.log y) u

private lemma hasDerivAt_mul_sub_log (M : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y => y * (M - Real.log y)) (M - 1 - Real.log u) u := by
  have hd : HasDerivAt (fun y => y * (M - Real.log y))
      (1 * (M - Real.log u) + u * (0 - u⁻¹)) u :=
    (hasDerivAt_id u).mul ((hasDerivAt_const u M).sub (Real.hasDerivAt_log hu.ne'))
  convert hd using 1
  field_simp [hu.ne']
  ring

theorem integrable_hardyExtremalProfile {M eps : ℝ} (_hM : 1 < M) (_heps0 : 0 < eps) :
    Integrable (hardyExtremalProfile M eps) volume := by
  unfold hardyExtremalProfile
  have h1 : Integrable ((Ioo 0 eps).indicator (fun _ : ℝ => M / eps)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have h2 : Integrable ((Ioo 1 (2 * Real.exp (M - 1))).indicator
      (fun y : ℝ => M - 1 - Real.log y)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    have hcont : ContinuousOn (fun y : ℝ => M - 1 - Real.log y) (Icc 1 (2 * Real.exp (M - 1))) := by
      refine ContinuousOn.sub continuousOn_const (Real.continuousOn_log.mono ?_)
      intro y hy
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith [hy.1]
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact h1.add h2

/-- Exact `L¹` norm identity `∫ u, |h_{M, ε}(u)| du = (2 exp(M - 1)) * log 2` for `M > 1` and
`0 < ε < 1`. -/
theorem integral_abs_hardyExtremalProfile {M eps : ℝ} (hM : 1 < M)
    (heps0 : 0 < eps) (heps1 : eps < 1) :
    ∫ u, |hardyExtremalProfile M eps u| = (2 * Real.exp (M - 1)) * Real.log 2 ∧
      ∫ u in Ioi (0 : ℝ), |hardyExtremalProfile M eps u| = (2 * Real.exp (M - 1)) * Real.log 2 := by
  set u₀ := Real.exp (M - 1)
  set B := 2 * u₀
  have hu₀_gt1 : 1 < u₀ := Real.one_lt_exp_iff.mpr (by linarith)
  have hB_gt_u₀ : u₀ < B := by dsimp [B]; linarith
  have habs_split : (fun u => |hardyExtremalProfile M eps u|) =
      (Ioo 0 eps).indicator (fun _ => M / eps) +
        (Ioo 1 B).indicator (fun y => |M - 1 - Real.log y|) := by
    ext u
    rw [Pi.add_apply]
    unfold hardyExtremalProfile
    dsimp only [B, u₀]
    by_cases hu1 : u ∈ Ioo 0 eps
    · have hu2 : u ∉ Ioo 1 (2 * Real.exp (M - 1)) := fun h => by linarith [hu1.2, h.1]
      have hM_pos : 0 < M := by linarith
      simp only [indicator_of_mem hu1, indicator_of_notMem hu2, add_zero]
      exact abs_of_pos (div_pos hM_pos heps0)
    · by_cases hu2 : u ∈ Ioo 1 (2 * Real.exp (M - 1))
      · simp only [indicator_of_notMem hu1, indicator_of_mem hu2, zero_add]
      · simp only [indicator_of_notMem hu1, indicator_of_notMem hu2, add_zero, abs_zero]
  have hint1 : Integrable ((Ioo 0 eps).indicator (fun _ : ℝ => M / eps)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hcont_abs : ContinuousOn (fun y : ℝ => |M - 1 - Real.log y|) (Icc 1 B) := by
    refine ContinuousOn.abs (ContinuousOn.sub continuousOn_const (Real.continuousOn_log.mono ?_))
    intro y hy
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith [hy.1]
  have hint2 : Integrable ((Ioo 1 B).indicator (fun y : ℝ => |M - 1 - Real.log y|)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact hcont_abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpart1 : ∫ u, (Ioo 0 eps).indicator (fun _ : ℝ => M / eps) u = M := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal heps0.le, smul_eq_mul,
        mul_div_cancel₀ _ heps0.ne']
  have hpart2 : ∫ u, (Ioo 1 B).indicator (fun y : ℝ => |M - 1 - Real.log y|) u =
      B * Real.log 2 - M := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (hu₀_gt1.trans hB_gt_u₀).le]
    have hint_a : IntervalIntegrable (fun y : ℝ => |M - 1 - Real.log y|) volume 1 u₀ :=
      (hcont_abs.mono (Icc_subset_Icc_right hB_gt_u₀.le)).intervalIntegrable_of_Icc hu₀_gt1.le
    have hint_b : IntervalIntegrable (fun y : ℝ => |M - 1 - Real.log y|) volume u₀ B :=
      (hcont_abs.mono (Icc_subset_Icc_left hu₀_gt1.le)).intervalIntegrable_of_Icc hB_gt_u₀.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_a hint_b]
    have h_int_a : ∫ y in (1 : ℝ)..u₀, |M - 1 - Real.log y| = u₀ - M := by
      have hcongr : EqOn (fun y : ℝ => |M - 1 - Real.log y|)
          (fun y : ℝ => M - 1 - Real.log y) (uIcc 1 u₀) := by
        intro y hy
        rw [uIcc_of_le hu₀_gt1.le] at hy
        have hlog_le : Real.log y ≤ M - 1 := by
          rw [← Real.log_exp (M - 1)]
          exact Real.log_le_log (by linarith [hy.1]) hy.2
        exact abs_of_nonneg (by linarith)
      rw [intervalIntegral.integral_congr hcongr]
      have hcont_sub : ContinuousOn (fun y : ℝ => M - 1 - Real.log y) (uIcc 1 u₀) := by
        rw [uIcc_of_le hu₀_gt1.le]
        refine ContinuousOn.sub continuousOn_const (Real.continuousOn_log.mono fun y hy => ?_)
        simp only [mem_compl_iff, mem_singleton_iff]
        linarith [hy.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y => y * (M - Real.log y))
          (fun y hy => by
            rw [uIcc_of_le hu₀_gt1.le] at hy
            exact hasDerivAt_mul_sub_log M (by linarith [hy.1]))
          hcont_sub.intervalIntegrable]
      simp [u₀, Real.log_exp]
    have h_int_b : ∫ y in u₀..B, |M - 1 - Real.log y| = B * Real.log 2 - u₀ := by
      have hcongr : EqOn (fun y : ℝ => |M - 1 - Real.log y|)
          (fun y : ℝ => -(M - 1 - Real.log y)) (uIcc u₀ B) := by
        intro y hy
        rw [uIcc_of_le hB_gt_u₀.le] at hy
        have hlog_ge : M - 1 ≤ Real.log y := by
          rw [← Real.log_exp (M - 1)]
          exact Real.log_le_log (by linarith) hy.1
        exact abs_of_nonpos (by linarith)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
      have hcont_sub : ContinuousOn (fun y : ℝ => M - 1 - Real.log y) (uIcc u₀ B) := by
        rw [uIcc_of_le hB_gt_u₀.le]
        refine ContinuousOn.sub continuousOn_const (Real.continuousOn_log.mono fun y hy => ?_)
        simp only [mem_compl_iff, mem_singleton_iff]
        linarith [hy.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y => y * (M - Real.log y))
          (fun y hy => by
            rw [uIcc_of_le hB_gt_u₀.le] at hy
            exact hasDerivAt_mul_sub_log M (by linarith [hy.1]))
          hcont_sub.intervalIntegrable]
      have hlogB : Real.log B = Real.log 2 + (M - 1) := by
        dsimp only [B, u₀]
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      rw [hlogB]
      dsimp only [B, u₀]
      rw [Real.log_exp]
      ring
    linarith
  have htot : ∫ u, |hardyExtremalProfile M eps u| = B * Real.log 2 := by
    have hpt_eq : ∀ u, |hardyExtremalProfile M eps u| =
        (Ioo 0 eps).indicator (fun _ => M / eps) u +
          (Ioo 1 B).indicator (fun y => |M - 1 - Real.log y|) u := congr_fun habs_split
    simp_rw [hpt_eq]
    rw [integral_add hint1 hint2, hpart1, hpart2]
    ring
  refine ⟨htot, ?_⟩
  rw [← htot]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards with u hu
  have hu_le : u ≤ 0 := not_lt.mp hu
  have h1 : u ∉ Ioo 0 eps := fun h => by linarith [h.1]
  have h2 : u ∉ Ioo 1 (2 * Real.exp (M - 1)) := fun h => by linarith [h.1]
  unfold hardyExtremalProfile
  rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, abs_zero]

/-- Pointwise exceedance `1 ≤ |(T_H h_{M, ε})(u)|` across the entire union
`(ε, 1) ∪ (1, 2 exp(M - 1))`. -/
theorem hardyExtremalProfile_exceeds_one {M eps u : ℝ} (hM : 1 < M)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hu : u ∈ Ioo eps 1 ∪ Ioo 1 (2 * Real.exp (M - 1))) :
    1 ≤ |-hardyExtremalProfile M eps u +
          (1 / u) * ∫ s in Ioo 0 u, hardyExtremalProfile M eps s| := by
  set B := 2 * Real.exp (M - 1)
  rcases hu with hu_gap | hu_tail
  · have hu_pos : 0 < u := heps0.trans hu_gap.1
    have hval0 : hardyExtremalProfile M eps u = 0 := by
      unfold hardyExtremalProfile
      have h1 : u ∉ Ioo 0 eps := fun h => lt_irrefl u (h.2.trans hu_gap.1)
      have h2 : u ∉ Ioo 1 (2 * Real.exp (M - 1)) := fun h => lt_irrefl u (hu_gap.2.trans h.1)
      rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
    have hint_eq : ∫ s in Ioo 0 u, hardyExtremalProfile M eps s = M := by
      have hae : EqOn (hardyExtremalProfile M eps)
          ((Ioo 0 eps).indicator (fun _ => M / eps)) (Ioo 0 u) := by
        intro s hs
        unfold hardyExtremalProfile
        have hs2 : s ∉ Ioo 1 (2 * Real.exp (M - 1)) := fun h => by linarith [hs.2, hu_gap.2, h.1]
        rw [indicator_of_notMem hs2, add_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hae,
          setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_right hu_gap.1.le),
          setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal heps0.le, smul_eq_mul,
          mul_div_cancel₀ _ heps0.ne']
    rw [hval0, hint_eq, neg_zero, zero_add]
    have hgt1 : 1 ≤ (1 / u) * M := by
      rw [one_div_mul_eq_div, one_le_div hu_pos]
      linarith [hu_gap.2]
    exact hgt1.trans (le_abs_self _)
  · have hu_pos : 0 < u := lt_trans zero_lt_one hu_tail.1
    have hval : hardyExtremalProfile M eps u = M - 1 - Real.log u := by
      unfold hardyExtremalProfile
      have h1 : u ∉ Ioo 0 eps := fun h => by linarith [h.2, heps1, hu_tail.1]
      rw [indicator_of_notMem h1, indicator_of_mem hu_tail, zero_add]
    have hint_eq : ∫ s in Ioo 0 u, hardyExtremalProfile M eps s = u * (M - Real.log u) := by
      unfold hardyExtremalProfile
      have hint1 : IntegrableOn ((Ioo 0 eps).indicator (fun _ : ℝ => M / eps)) (Ioo 0 u) volume :=
        ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ioo)
      have hcont_sub : ContinuousOn (fun y : ℝ => M - 1 - Real.log y) (Icc 1 u) := by
        refine ContinuousOn.sub continuousOn_const (Real.continuousOn_log.mono fun y hy => ?_)
        simp only [mem_compl_iff, mem_singleton_iff]
        linarith [hy.1]
      have hint2 : IntegrableOn
          ((Ioo 1 B).indicator (fun y : ℝ => M - 1 - Real.log y)) (Ioo 0 u) volume := by
        have hcont_B : ContinuousOn (fun y : ℝ => M - 1 - Real.log y) (Icc 1 B) := by
          refine ContinuousOn.sub continuousOn_const (Real.continuousOn_log.mono fun y hy => ?_)
          simp only [mem_compl_iff, mem_singleton_iff]
          linarith [hy.1]
        exact ((integrable_indicator_iff measurableSet_Ioo).mpr
          (hcont_B.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).integrableOn
      rw [integral_add hint1 hint2]
      have hp1 : ∫ s in Ioo 0 u, (Ioo 0 eps).indicator (fun _ : ℝ => M / eps) s = M := by
        rw [setIntegral_indicator measurableSet_Ioo,
            inter_eq_right.mpr (Ioo_subset_Ioo_right (heps1.trans hu_tail.1).le),
            setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal heps0.le, smul_eq_mul,
            mul_div_cancel₀ _ heps0.ne']
      have hp2 : ∫ s in Ioo 0 u,
          (Ioo 1 B).indicator (fun y : ℝ => M - 1 - Real.log y) s =
          u * (M - Real.log u) - M := by
        rw [setIntegral_indicator measurableSet_Ioo]
        have hsub : Ioo 0 u ∩ Ioo 1 B = Ioo 1 u := by
          ext s; simp only [mem_inter_iff, mem_Ioo]
          exact ⟨fun ⟨⟨_, hsu⟩, ⟨h1s, _⟩⟩ => ⟨h1s, hsu⟩,
                 fun ⟨h1s, hsu⟩ => ⟨⟨by linarith, hsu⟩, ⟨h1s, hsu.trans hu_tail.2⟩⟩⟩
        rw [hsub, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hu_tail.1.le]
        have hcont_u : ContinuousOn (fun y : ℝ => M - 1 - Real.log y) (uIcc 1 u) := by
          rwa [uIcc_of_le hu_tail.1.le]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun y => y * (M - Real.log y))
            (fun y hy => by
              rw [uIcc_of_le hu_tail.1.le] at hy
              exact hasDerivAt_mul_sub_log M (by linarith [hy.1]))
            hcont_u.intervalIntegrable]
        simp
      rw [hp1, hp2]
      ring
    rw [hval, hint_eq]
    have hcalc : -(M - 1 - Real.log u) + (1 / u) * (u * (M - Real.log u)) = 1 := by
      field_simp [hu_pos.ne']
      ring
    rw [hcalc]
    simp

/-- **Sharp Weak-`(1, 1)` Lower Bound `1 / log 2 ≤ C` for Hardy-Minus-Identity on `(0, ∞)`:**
Any universal weak-type `(1, 1)` constant `C` for `(T_H h)(u) = -h(u) + (1 / u) ∫_{s ∈ (0, u)} h(s) ds`
on `Ioi (0 : ℝ)` satisfies `1 / Real.log 2 ≤ C`. -/
theorem one_div_log_two_le_hardy_minus_id_weak_const (C : ℝ)
    (hC : ∀ (h : ℝ → ℝ), IntegrableOn h (Ioi 0) volume →
      ∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam * volume {u : ℝ | 0 < u ∧
            lam < |-h u + (1 / u) * ∫ s in Ioo 0 u, h s|} ≤
          ENNReal.ofReal C * ∫⁻ u in Ioi 0, ‖h u‖ₑ) :
    1 / Real.log 2 ≤ C := by
  by_contra! hlt
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hC_pos : 0 ≤ C
  · set η := 1 - C * Real.log 2
    have hη_pos : 0 < η := by
      have : C * Real.log 2 < 1 := (lt_div_iff₀ hlog_pos).mp hlt
      linarith
    set δ := min (1 / 2) (η / 3)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set M : ℝ := 2
    set B : ℝ := 2 * Real.exp (M - 1)
    have hM : 1 < M := by norm_num
    have hB_gt2 : 2 < B := by
      dsimp [B, M]
      norm_num
    set eps : ℝ := min (1 / 2) (δ * B)
    have heps0 : 0 < eps := lt_min (by norm_num) (by positivity)
    have heps1 : eps < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have heps_le : eps ≤ δ * B := min_le_right _ _
    let h := hardyExtremalProfile M eps
    have hh_int : Integrable h volume := integrable_hardyExtremalProfile hM heps0
    have hl1_real := (integral_abs_hardyExtremalProfile hM heps0 heps1).2
    have hl1_enn : ∫⁻ u in Ioi (0 : ℝ), ‖h u‖ₑ = ENNReal.ofReal (B * Real.log 2) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm hh_int.integrableOn]
      simp_rw [Real.norm_eq_abs]
      rw [hl1_real]
    set lam := 1 - δ
    have hlam_pos : 0 < lam := by dsimp [lam]; linarith
    have hlam_lt1 : lam < 1 := by dsimp [lam]; linarith
    let E : Set ℝ := Ioo eps 1 ∪ Ioo 1 B
    have hE_sub : E ⊆ {u : ℝ | 0 < u ∧ lam < |-h u + (1 / u) * ∫ s in Ioo 0 u, h s|} := by
      intro u hu
      have hu_pos : 0 < u := by
        rcases hu with h1 | h2
        · exact heps0.trans h1.1
        · exact lt_trans zero_lt_one h2.1
      refine ⟨hu_pos, lt_of_lt_of_le hlam_lt1 ?_⟩
      exact hardyExtremalProfile_exceeds_one hM heps0 heps1 hu
    have hE_vol : volume E = ENNReal.ofReal (B - eps) := by
      have hdisj : Disjoint (Ioo eps 1) (Ioo 1 B) :=
        disjoint_iff_inf_le.mpr fun x hx => lt_irrefl x (hx.1.2.trans hx.2.1)
      rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    have hbound := hC h hh_int.integrableOn lam hlam_pos
    rw [hl1_enn] at hbound
    have hle_enn : ENNReal.ofReal (lam * (B - eps)) ≤ ENNReal.ofReal (C * (B * Real.log 2)) := by
      rw [ENNReal.ofReal_mul hlam_pos.le, ← hE_vol, ENNReal.ofReal_mul hC_pos]
      exact (mul_le_mul_of_nonneg_left (measure_mono hE_sub) zero_le).trans hbound
    have hle_real : lam * (B - eps) ≤ C * (B * Real.log 2) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    have hlow : (1 - 2 * δ) * B ≤ lam * (B - eps) := by
      have hBeps : (1 - δ) * B ≤ B - eps := by linarith
      calc
        (1 - 2 * δ) * B ≤ (1 - δ) * ((1 - δ) * B) := by
          have : 0 ≤ δ ^ 2 * B := by positivity
          nlinarith
        _ ≤ lam * (B - eps) := mul_le_mul_of_nonneg_left hBeps hlam_pos.le
    have hcontra : C * Real.log 2 < 1 - 2 * δ := by
      have hδ_le : δ ≤ η / 3 := min_le_right _ _
      dsimp [η] at hδ_le
      linarith
    nlinarith
  · -- When `C < 0`, `ENNReal.ofReal C = 0` gives an immediate contradiction
    push_neg at hC_pos
    let h := hardyExtremalProfile 2 (1 / 2)
    have hh_int : Integrable h volume :=
      integrable_hardyExtremalProfile (by norm_num) (by norm_num)
    have hbound := hC h hh_int.integrableOn (1 / 2) (by norm_num)
    rw [ENNReal.ofReal_of_nonpos hC_pos.le, zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at hbound
    have hne0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := by simp
    have hvol0 : volume {u : ℝ | 0 < u ∧
        (1 / 2 : ℝ) < |-h u + (1 / u) * ∫ s in Ioo 0 u, h s|} = 0 :=
      hbound.resolve_left hne0
    have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ {u : ℝ | 0 < u ∧
        (1 / 2 : ℝ) < |-h u + (1 / u) * ∫ s in Ioo 0 u, h s|} := by
      intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      refine ⟨hu_pos, lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) ?_⟩
      exact hardyExtremalProfile_exceeds_one (by norm_num) (by norm_num) (by norm_num) (Or.inl hu)
    have hpos_vol : (0 : ENNReal) < volume (Ioo (1 / 2 : ℝ) 1) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact lt_irrefl _ (hpos_vol.trans_le ((measure_mono hsub).trans (le_of_eq hvol0)))

/-- **Sharp Weak-`(1, 1)` Lower Bound `1 / log 2 ≤ C` for 1D Constant-Drift Hessian (`v > 0`):**
On `(ℝ, exp(2 v x) dx)` (`v > 0`), any universal weak-type `(1, 1)` constant `C` for
`(H_v^{(1)} f)(x) = -f(x) + 2 v exp(-2 v x) ∫_{y < x} f(y) exp(2 v y) dy` satisfies
`1 / Real.log 2 ≤ C`. -/
theorem one_div_log_two_le_drift_hessian_pos_weak_const {v : ℝ} (hv : 0 < v) (C : ℝ)
    (hC : ∀ (f : ℝ → ℝ),
      Integrable f (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))) →
      ∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam *
          (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))
            {x : ℝ | lam < |-f x + 2 * v * Real.exp (-2 * v * x) *
              ∫ y in Iio x, f y * Real.exp (2 * v * y)|} ≤
          ENNReal.ofReal C *
            ∫⁻ x, ‖f x‖ₑ ∂(volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))) :
    1 / Real.log 2 ≤ C := by
  by_contra! hlt
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set μ_v : Measure ℝ := volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))
  have h2v : 0 < 2 * v := by positivity
  have hd_meas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  -- Helper: evaluate `μ_v (Ioo a b)` explicitly via FTC on `exp (2 * v * x)`
  have hμv_Ioo : ∀ {a b : ℝ}, a ≤ b →
      μ_v (Ioo a b) = ENNReal.ofReal ((Real.exp (2 * v * b) - Real.exp (2 * v * a)) / (2 * v)) := by
    intro a b hab
    dsimp only [μ_v]
    rw [withDensity_apply _ measurableSet_Ioo]
    have hint_on : IntegrableOn (fun x : ℝ => Real.exp (2 * v * x)) (Ioo a b) volume :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (Eventually.of_forall fun x => (Real.exp_pos _).le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    congr 1
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun y : ℝ => Real.exp (2 * v * y) / (2 * v)) (Real.exp (2 * v * x)) x := by
      intro x _
      have hd := (((hasDerivAt_id x).const_mul (2 * v)).exp).div_const (2 * v)
      exact hd.congr_deriv (by dsimp only [id_eq]; field_simp [h2v.ne'])
    have hint_iv : IntervalIntegrable (fun x : ℝ => Real.exp (2 * v * x)) volume a b :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    ring
  -- Helper: for any integrable `h`, relate `f x = 2 * v * h (exp(2 * v * x))` to `T_H h`
  have hf_props : ∀ {M eps : ℝ}, 1 < M → 0 < eps → eps < 1 →
      let h := hardyExtremalProfile M eps
      let f : ℝ → ℝ := fun x => 2 * v * h (Real.exp (2 * v * x))
      Integrable f μ_v ∧
        ∫⁻ x, ‖f x‖ₑ ∂μ_v = ENNReal.ofReal ((2 * Real.exp (M - 1)) * Real.log 2) ∧
        ∀ x : ℝ, -f x + 2 * v * Real.exp (-2 * v * x) * (∫ y in Iio x, f y * Real.exp (2 * v * y)) =
          (2 * v) * (-h (Real.exp (2 * v * x)) +
            (1 / Real.exp (2 * v * x)) * ∫ s in Ioo 0 (Real.exp (2 * v * x)), h s) := by
    intro M eps hM heps0 heps1 h f
    have hh_int : Integrable h volume := integrable_hardyExtremalProfile hM heps0
    have hh : IntegrableOn h (Ioi 0) volume := hh_int.integrableOn
    have hf_exp_int : Integrable (fun x : ℝ => Real.exp (2 * v * x) * f x) volume := by
      have hg_int : Integrable (fun y : ℝ => Real.exp y • h (Real.exp y)) volume :=
        (integrable_comp_exp h).mpr hh
      have hmul_int : Integrable
          (fun x : ℝ => Real.exp (2 * v * x) • h (Real.exp (2 * v * x))) volume :=
        hg_int.comp_mul_left' h2v.ne'
      have heq : (fun x : ℝ => Real.exp (2 * v * x) * f x) =
          fun x : ℝ => (2 * v) * (Real.exp (2 * v * x) • h (Real.exp (2 * v * x))) := by
        ext x; dsimp [f, smul_eq_mul]; ring
      rw [heq]
      exact hmul_int.const_mul (2 * v)
    have hf_int_μv : Integrable f μ_v := by
      dsimp only [μ_v]
      rw [integrable_withDensity_iff hd_meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hf_exp_int.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
      ring
    have hl1_eq : ∫⁻ x, ‖f x‖ₑ ∂μ_v = ENNReal.ofReal ((2 * Real.exp (M - 1)) * Real.log 2) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm hf_int_μv]
      congr 1
      dsimp only [μ_v]
      rw [integral_withDensity_eq_integral_toReal_smul hd_meas
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have heq1 : (fun x : ℝ => (ENNReal.ofReal (Real.exp (2 * v * x))).toReal • ‖f x‖) =
          fun x : ℝ => (2 * v) * (Real.exp (2 * v * x) • ‖h (Real.exp (2 * v * x))‖) := by
        ext x
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
        dsimp only [f, smul_eq_mul]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2v, ← Real.norm_eq_abs]
        ring
      rw [heq1, MeasureTheory.integral_const_mul,
          Measure.integral_comp_mul_left (fun y => Real.exp y • ‖h (Real.exp y)‖) (2 * v),
          abs_of_pos (inv_pos.mpr h2v), smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ h2v.ne', one_mul, integral_comp_exp (fun u => ‖h u‖)]
      simp_rw [Real.norm_eq_abs]
      exact (integral_abs_hardyExtremalProfile hM heps0 heps1).2
    have hprefix : ∀ x : ℝ,
        ∫ y in Iio x, f y * Real.exp (2 * v * y) =
          ∫ s in Ioo 0 (Real.exp (2 * v * x)), h s := by
      intro x
      let h_ind : ℝ → ℝ := (Ioo 0 (Real.exp (2 * v * x))).indicator h
      have hrew1 : ∫ s in Ioo 0 (Real.exp (2 * v * x)), h s = ∫ s in Ioi (0 : ℝ), h_ind s := by
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
      rw [hrew1, ← integral_comp_exp h_ind]
      have hmul_comp :=
        Measure.integral_comp_mul_left (fun z => Real.exp z • h_ind (Real.exp z)) (2 * v)
      rw [abs_of_pos (inv_pos.mpr h2v), smul_eq_mul] at hmul_comp
      have hcancel : ∫ z, Real.exp z • h_ind (Real.exp z) =
          (2 * v) * ∫ y, Real.exp (2 * v * y) • h_ind (Real.exp (2 * v * y)) := by
        rw [hmul_comp, ← mul_assoc, mul_inv_cancel₀ h2v.ne', one_mul]
      rw [hcancel, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Iio]
      congr 1
      ext y
      dsimp only [h_ind, f, smul_eq_mul]
      by_cases hy : y < x
      · have hexp_mem : Real.exp (2 * v * y) ∈ Ioo 0 (Real.exp (2 * v * x)) :=
          ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy h2v)⟩
        rw [indicator_of_mem (mem_Iio.mpr hy), indicator_of_mem hexp_mem]
        ring
      · have hexp_not : Real.exp (2 * v * y) ∉ Ioo 0 (Real.exp (2 * v * x)) := by
          intro hm
          have hlt := Real.exp_lt_exp.mp hm.2
          exact hy (by nlinarith)
        rw [indicator_of_notMem hy, indicator_of_notMem hexp_not]
        ring
    refine ⟨hf_int_μv, hl1_eq, fun x => ?_⟩
    rw [hprefix x]
    dsimp only [f]
    rw [show -2 * v * x = -(2 * v * x) by ring, Real.exp_neg, one_div]
    ring
  by_cases hC_pos : 0 ≤ C
  · set η := 1 - C * Real.log 2
    have hη_pos : 0 < η := by
      have : C * Real.log 2 < 1 := (lt_div_iff₀ hlog_pos).mp hlt
      linarith
    set δ := min (1 / 2) (η / 3)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set M : ℝ := 2
    set B : ℝ := 2 * Real.exp (M - 1)
    have hM : 1 < M := by norm_num
    have hB_gt2 : 2 < B := by
      dsimp [B, M]
      norm_num
    set eps : ℝ := min (1 / 2) (δ * B)
    have heps0 : 0 < eps := lt_min (by norm_num) (by positivity)
    have heps1 : eps < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have heps_le : eps ≤ δ * B := min_le_right _ _
    obtain ⟨hf_int, hl1_eq, hrel⟩ := hf_props hM heps0 heps1
    let f : ℝ → ℝ := fun x => 2 * v * hardyExtremalProfile M eps (Real.exp (2 * v * x))
    set lam := 2 * v * (1 - δ)
    have hlam_pos : 0 < lam := mul_pos h2v (by linarith)
    let x_eps : ℝ := Real.log eps / (2 * v)
    let x_B : ℝ := Real.log B / (2 * v)
    have hxeps_neg : x_eps < 0 := div_neg_of_neg_of_pos (Real.log_neg heps0 heps1) h2v
    have hxB_pos : 0 < x_B := div_pos (Real.log_pos (by linarith)) h2v
    let E_x : Set ℝ := Ioo x_eps 0 ∪ Ioo 0 x_B
    have hEx_sub : E_x ⊆ {x : ℝ | lam < |-f x + 2 * v * Real.exp (-2 * v * x) *
        ∫ y in Iio x, f y * Real.exp (2 * v * y)|} := by
      intro x hx
      change lam < |-f x + 2 * v * Real.exp (-2 * v * x) *
          ∫ y in Iio x, f y * Real.exp (2 * v * y)|
      rw [hrel x, abs_mul, abs_of_pos h2v]
      have hu_mem : Real.exp (2 * v * x) ∈ Ioo eps 1 ∪ Ioo 1 B := by
        rcases hx with hx1 | hx2
        · left
          have h1 : Real.log eps < 2 * v * x := by linarith [(div_lt_iff₀ h2v).mp hx1.1]
          have h2 : 2 * v * x < 0 := mul_neg_of_pos_of_neg h2v hx1.2
          exact ⟨by rwa [← Real.exp_log heps0, Real.exp_lt_exp], Real.exp_lt_one_iff.mpr h2⟩
        · right
          have h1 : 0 < 2 * v * x := mul_pos h2v hx2.1
          have h2 : 2 * v * x < Real.log B := by linarith [(lt_div_iff₀ h2v).mp hx2.2]
          exact ⟨Real.one_lt_exp_iff.mpr h1,
            by rwa [← Real.exp_log (by linarith : 0 < B), Real.exp_lt_exp]⟩
      have hexceed := hardyExtremalProfile_exceeds_one hM heps0 heps1 hu_mem
      have h1mlt : 1 - δ < 1 := by linarith
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le h1mlt hexceed) h2v
    have hEx_vol : μ_v E_x = ENNReal.ofReal ((B - eps) / (2 * v)) := by
      have hdisj : Disjoint (Ioo x_eps 0) (Ioo 0 x_B) :=
        disjoint_iff_inf_le.mpr fun x hx => lt_irrefl x (hx.1.2.trans hx.2.1)
      rw [measure_union hdisj measurableSet_Ioo,
          hμv_Ioo hxeps_neg.le, hμv_Ioo hxB_pos.le]
      have hexp_eps : Real.exp (2 * v * x_eps) = eps := by
        dsimp [x_eps]
        rw [mul_div_cancel₀ _ h2v.ne', Real.exp_log heps0]
      have hexp_B : Real.exp (2 * v * x_B) = B := by
        dsimp [x_B]
        rw [mul_div_cancel₀ _ h2v.ne', Real.exp_log (by linarith : 0 < B)]
      rw [hexp_eps, hexp_B, mul_zero, Real.exp_zero,
          ← ENNReal.ofReal_add (div_nonneg (by linarith) h2v.le) (div_nonneg (by linarith) h2v.le)]
      congr 1
      ring
    have hbound := hC f hf_int lam hlam_pos
    rw [hl1_eq] at hbound
    have hle_enn : ENNReal.ofReal ((1 - δ) * (B - eps)) ≤ ENNReal.ofReal (C * (B * Real.log 2)) := by
      have hlhs : ENNReal.ofReal ((1 - δ) * (B - eps)) = ENNReal.ofReal lam * μ_v E_x := by
        rw [hEx_vol, ← ENNReal.ofReal_mul hlam_pos.le]
        congr 1
        dsimp [lam]
        field_simp [h2v.ne']
      rw [hlhs, ENNReal.ofReal_mul hC_pos]
      exact (mul_le_mul_of_nonneg_left (measure_mono hEx_sub) zero_le).trans hbound
    have hle_real : (1 - δ) * (B - eps) ≤ C * (B * Real.log 2) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    have hlow : (1 - 2 * δ) * B ≤ (1 - δ) * (B - eps) := by
      have hBeps : (1 - δ) * B ≤ B - eps := by linarith
      calc
        (1 - 2 * δ) * B ≤ (1 - δ) * ((1 - δ) * B) := by
          have : 0 ≤ δ ^ 2 * B := by positivity
          nlinarith
        _ ≤ (1 - δ) * (B - eps) := mul_le_mul_of_nonneg_left hBeps (by linarith)
    have hcontra : C * Real.log 2 < 1 - 2 * δ := by
      have hδ_le : δ ≤ η / 3 := min_le_right _ _
      dsimp [η] at hδ_le
      linarith
    nlinarith
  · push_neg at hC_pos
    obtain ⟨hf_int, _, hrel⟩ := hf_props (M := 2) (eps := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    let f : ℝ → ℝ := fun x => 2 * v * hardyExtremalProfile 2 (1 / 2) (Real.exp (2 * v * x))
    have hbound := hC f hf_int v hv
    rw [ENNReal.ofReal_of_nonpos hC_pos.le, zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at hbound
    have hne0 : ENNReal.ofReal v ≠ 0 := ENNReal.ofReal_pos.mpr hv |>.ne'
    have hvol0 := hbound.resolve_left hne0
    let x_eps : ℝ := Real.log (1 / 2 : ℝ) / (2 * v)
    have hxeps_neg : x_eps < 0 :=
      div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num)) h2v
    have hsub : Ioo x_eps 0 ⊆ {x : ℝ | v < |-f x + 2 * v * Real.exp (-2 * v * x) *
        ∫ y in Iio x, f y * Real.exp (2 * v * y)|} := by
      intro x hx
      change v < |-f x + 2 * v * Real.exp (-2 * v * x) *
          ∫ y in Iio x, f y * Real.exp (2 * v * y)|
      rw [hrel x, abs_mul, abs_of_pos h2v]
      have h1 : Real.log (1 / 2 : ℝ) < 2 * v * x := by linarith [(div_lt_iff₀ h2v).mp hx.1]
      have h2 : 2 * v * x < 0 := mul_neg_of_pos_of_neg h2v hx.2
      have hu_mem : Real.exp (2 * v * x) ∈ Ioo (1 / 2 : ℝ) 1 :=
        ⟨by rwa [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), Real.exp_lt_exp],
         Real.exp_lt_one_iff.mpr h2⟩
      have hexceed := hardyExtremalProfile_exceeds_one (M := 2) (by norm_num) (by norm_num)
        (by norm_num) (Or.inl hu_mem)
      nlinarith
    have hpos_vol : (0 : ENNReal) < μ_v (Ioo x_eps 0) := by
      rw [hμv_Ioo hxeps_neg.le]
      have hexp_eps : Real.exp (2 * v * x_eps) = 1 / 2 := by
        dsimp [x_eps]
        rw [mul_div_cancel₀ _ h2v.ne', Real.exp_log (by norm_num)]
      rw [hexp_eps, mul_zero, Real.exp_zero]
      exact ENNReal.ofReal_pos.mpr (div_pos (by norm_num) h2v)
    exact lt_irrefl _ (hpos_vol.trans_le ((measure_mono hsub).trans (le_of_eq hvol0)))

/-! ### Operator-Level `1 / log 2` Weak-`(1, 1)` Upper Bounds & `v ≠ 0` / Complex Extensions -/

/-- Step 1: Operator-level `1 / log 2` weak-`(1, 1)` upper bound on `(0, ∞)` for any continuous
`g : ℝ → ℂ` integrable on `(0, ∞)` that vanishes on `(-∞, δ]` for some `δ > 0`. -/
private lemma hardy_minus_id_complex_weak_of_cont_zero_le {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_int : IntegrableOn g (Ioi 0) volume) {δ : ℝ} (hδ : 0 < δ)
    (hg_zero : ∀ u ≤ δ, g u = 0) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * volume {u : ℝ | 0 < u ∧
        lam < ‖-g u + (1 / u) • ∫ s in Ioo 0 u, g s‖} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ u in Ioi 0, ‖g u‖ₑ := by
  let g₁ : ℝ → ℂ := fun u => lam⁻¹ • g u
  have hg₁_cont : Continuous g₁ := hg_cont.const_smul lam⁻¹
  let G₁ : ℝ → ℂ := fun u => ∫ s in (0 : ℝ)..u, g₁ s
  have hG₁_deriv : ∀ u : ℝ, HasDerivAt G₁ (g₁ u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable 0 u)
      (hg₁_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hg₁_cont.continuousAt
  have hG₁_cont : Continuous G₁ := continuous_iff_continuousAt.mpr fun u =>
    (hG₁_deriv u).continuousAt
  let m : ℝ → ℂ := fun t => Real.exp (-t) • G₁ (Real.exp t)
  have hm_deriv : ∀ t : ℝ, HasDerivAt m (-m t + g₁ (Real.exp t)) t := by
    intro t
    have hd1 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-t)) t :=
      ((hasDerivAt_neg t).exp).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun τ : ℝ => G₁ (Real.exp τ))
        (Real.exp t • g₁ (Real.exp t)) t :=
      (hG₁_deriv (Real.exp t)).scomp t (Real.hasDerivAt_exp t)
    refine (hd1.smul hd2).congr_deriv ?_
    have hexp_mul : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [neg_smul, smul_smul, hexp_mul, one_smul]
    exact add_comm _ _
  have hm_cont : Continuous m := (Real.continuous_exp.comp continuous_neg).smul
    (hG₁_cont.comp Real.continuous_exp)
  have hm_cd : ContDiff ℝ 1 m := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hm_deriv t).differentiableAt, ?_⟩
    have hfun : deriv m = fun t => -m t + g₁ (Real.exp t) :=
      funext fun t => (hm_deriv t).deriv
    rw [hfun]
    exact hm_cont.neg.add (hg₁_cont.comp Real.continuous_exp)
  set a := Real.log δ
  have hexp_a : Real.exp a = δ := Real.exp_log hδ
  have hma : m a = 0 := by
    dsimp only [m, G₁, g₁]
    rw [hexp_a]
    have h0 : ∫ s in (0 : ℝ)..δ, lam⁻¹ • g s = 0 := by
      have hcongr : EqOn (fun s : ℝ => lam⁻¹ • g s) (fun _ => 0) (uIcc 0 δ) := by
        intro s hs
        rw [uIcc_of_le hδ.le] at hs
        simp [hg_zero s hs.2]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [h0, smul_zero]
  have hG_orig : ∀ {u : ℝ}, 0 < u → G₁ u = lam⁻¹ • ∫ s in Ioo 0 u, g s := by
    intro u hu
    dsimp only [G₁, g₁]
    rw [intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_smul]
  have hderiv_norm : ∀ t : ℝ,
      ‖deriv m t‖ = lam⁻¹ * ‖-g (Real.exp t) + (1 / Real.exp t) • ∫ s in Ioo 0 (Real.exp t), g s‖ ∧
      ‖m t + deriv m t‖ = lam⁻¹ * ‖g (Real.exp t)‖ := by
    intro t
    have hd := (hm_deriv t).deriv
    rw [hd]
    set u := Real.exp t
    have hu : 0 < u := Real.exp_pos t
    have hsum : m t + (-m t + g₁ u) = g₁ u := by abel
    have h2 : ‖m t + (-m t + g₁ u)‖ = lam⁻¹ * ‖g u‖ := by
      rw [hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
    have h1_eq : -m t + g₁ u = -(lam⁻¹ • (-g u + (1 / u) • ∫ s in Ioo 0 u, g s)) := by
      change -(Real.exp (-t) • G₁ u) + lam⁻¹ • g u = _
      rw [hG_orig hu, Real.exp_neg, smul_smul, mul_comm u⁻¹ lam⁻¹, ← smul_smul, one_div,
          smul_add, smul_neg, neg_add, neg_neg]
      abel
    have h1 : ‖-m t + g₁ u‖ = lam⁻¹ * ‖-g u + (1 / u) • ∫ s in Ioo 0 u, g s‖ := by
      rw [h1_eq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
    exact ⟨h1, h2⟩
  -- For any `B > δ`, bound the exceedance measure on `Ioc 0 B`
  let T_norm : ℝ → ℝ := fun u => ‖-g u + (1 / u) • ∫ s in Ioo 0 u, g s‖
  have hT_zero_le : ∀ {u : ℝ}, 0 < u → u ≤ δ → T_norm u = 0 := by
    intro u hu huδ
    dsimp only [T_norm]
    have hgu : g u = 0 := hg_zero u huδ
    have hint0 : ∫ s in Ioo 0 u, g s = 0 := by
      have hcongr : EqOn g (fun _ => 0) (Ioo 0 u) := fun s hs => hg_zero s (hs.2.le.trans huδ)
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_zero]
    simp [hgu, hint0]
  have hT_meas_on : Measurable (fun u : ℝ =>
      ‖-g u + (1 / u) • ∫ s in (0 : ℝ)..u, g s‖) := by
    have hG_c : Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..u, g s) :=
      intervalIntegral.continuous_primitive (fun x y => hg_cont.intervalIntegrable x y) 0
    exact (hg_cont.measurable.neg.add
      ((measurable_const.div measurable_id).smul hG_c.measurable)).norm
  have hB_bound : ∀ {B : ℝ}, δ < B →
      ENNReal.ofReal lam * volume {u : ℝ | u ∈ Ioc 0 B ∧ lam < T_norm u} ≤
        ENNReal.ofReal (1 / Real.log 2) * ∫⁻ u in Ioi 0, ‖g u‖ₑ := by
    intro B hB
    set b := Real.log B
    have hexp_b : Real.exp b = B := Real.exp_log (hδ.trans hB)
    have hab : a ≤ b := Real.log_le_log hδ hB.le
    have hbell := driftBellman_integral_complex hm_cd hab hma
    let S_B : Set ℝ := {u : ℝ | u ∈ Ioc δ B ∧ lam < T_norm u}
    have hSB_eq_meas : S_B = Ioc δ B ∩
        {u : ℝ | lam < ‖-g u + (1 / u) • ∫ s in (0 : ℝ)..u, g s‖} := by
      ext u
      simp only [S_B, mem_setOf_eq, mem_inter_iff]
      refine ⟨fun ⟨hu, hlt⟩ => ⟨hu, ?_⟩, fun ⟨hu, hlt⟩ => ⟨hu, ?_⟩⟩
      · have hu0 : 0 < u := hδ.trans hu.1
        rwa [intervalIntegral.integral_of_le hu0.le, integral_Ioc_eq_integral_Ioo]
      · have hu0 : 0 < u := hδ.trans hu.1
        rwa [intervalIntegral.integral_of_le hu0.le, integral_Ioc_eq_integral_Ioo] at hlt
    have hSB_meas : MeasurableSet S_B := by
      rw [hSB_eq_meas]
      exact measurableSet_Ioc.inter (measurableSet_lt measurable_const hT_meas_on)
    have hSB_same : {u : ℝ | u ∈ Ioc 0 B ∧ lam < T_norm u} = S_B := by
      ext u
      simp only [S_B, mem_setOf_eq, mem_Ioc]
      refine ⟨fun ⟨⟨hu0, huB⟩, hlt⟩ => ⟨⟨?_, huB⟩, hlt⟩,
              fun ⟨⟨huδ, huB⟩, hlt⟩ => ⟨⟨hδ.trans huδ, huB⟩, hlt⟩⟩
      by_contra hle
      rw [not_lt] at hle
      rw [hT_zero_le hu0 hle] at hlt
      exact lt_irrefl _ (hlam.trans hlt)
    -- Relate `volume.real S_B` to the LHS of `hbell` via `integral_comp_exp`
    have hSB_vol : volume.real S_B ≤
        ∫ t in a..b, (if 1 ≤ ‖deriv m t‖ then Real.exp t else 0) := by
      have hcomp := integral_comp_exp (S_B.indicator (fun _ : ℝ => (1 : ℝ)))
      have hrhs_vol : ∫ y in Ioi (0 : ℝ), S_B.indicator (fun _ : ℝ => (1 : ℝ)) y = volume.real S_B := by
        rw [setIntegral_indicator hSB_meas,
            inter_eq_right.mpr (fun u (hu : u ∈ S_B) => hδ.trans hu.1.1),
            setIntegral_const, smul_eq_mul, mul_one]
      have hlhs_iv : ∫ t, Real.exp t • S_B.indicator (fun _ : ℝ => (1 : ℝ)) (Real.exp t) =
          ∫ t in a..b, Real.exp t * S_B.indicator (fun _ : ℝ => (1 : ℝ)) (Real.exp t) := by
        rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1 with t
        by_cases ht : t ∈ Ioc a b
        · simp [ht, smul_eq_mul]
        · have hnot : Real.exp t ∉ S_B := by
            intro hmem
            apply ht
            refine ⟨?_, ?_⟩
            · rw [← Real.exp_lt_exp, hexp_a]; exact hmem.1.1
            · rw [← Real.exp_le_exp, hexp_b]; exact hmem.1.2
          simp [ht, hnot]
      rw [hrhs_vol, hlhs_iv] at hcomp
      rw [← hcomp]
      have hint1 : IntervalIntegrable
          (fun t : ℝ => Real.exp t * S_B.indicator (fun _ : ℝ => (1 : ℝ)) (Real.exp t)) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        have hm_pre : MeasurableSet ((Real.exp) ⁻¹' S_B) :=
          hSB_meas.preimage Real.continuous_exp.measurable
        have heq_ind : (fun t : ℝ => Real.exp t * S_B.indicator (fun _ : ℝ => (1 : ℝ)) (Real.exp t)) =
            (Real.exp ⁻¹' S_B).indicator Real.exp := by
          ext t
          by_cases ht : Real.exp t ∈ S_B <;> simp [ht]
        rw [heq_ind]
        exact (Real.continuous_exp.integrableOn_Ioc).indicator hm_pre
      have hint2 : IntervalIntegrable
          (fun t : ℝ => if 1 ≤ ‖deriv m t‖ then Real.exp t else 0) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        have hm'_cont : Continuous (deriv m) := hm_cd.continuous_deriv le_rfl
        have hms : MeasurableSet {t : ℝ | 1 ≤ ‖deriv m t‖} :=
          isClosed_le continuous_const hm'_cont.norm |>.measurableSet
        have heq_ind : (fun t : ℝ => if 1 ≤ ‖deriv m t‖ then Real.exp t else 0) =
            {t : ℝ | 1 ≤ ‖deriv m t‖}.indicator Real.exp := by
          ext t; by_cases ht : 1 ≤ ‖deriv m t‖ <;> simp [ht]
        rw [heq_ind]
        exact (Real.continuous_exp.integrableOn_Ioc).indicator hms
      refine intervalIntegral.integral_mono_on hab hint1 hint2 fun t _ => ?_
      by_cases hexp_mem : Real.exp t ∈ S_B
      · rw [indicator_of_mem hexp_mem, mul_one]
        have h1 : 1 ≤ ‖deriv m t‖ := by
          rw [(hderiv_norm t).1]
          have hlt : lam < T_norm (Real.exp t) := hexp_mem.2
          rw [le_inv_mul_iff₀ hlam, mul_one]
          exact hlt.le
        rw [if_pos h1]
      · rw [indicator_of_notMem hexp_mem, mul_zero]
        split_ifs <;> positivity
    -- Relate the RHS of `hbell` to `lam⁻¹ * ∫ u in Ioi 0, ‖g u‖`
    have hrhs_le : ∫ t in a..b, ‖m t + deriv m t‖ * Real.exp t ≤
        lam⁻¹ * ∫ u in Ioi (0 : ℝ), ‖g u‖ := by
      have heq_rhs : (fun t : ℝ => ‖m t + deriv m t‖ * Real.exp t) =
          fun t : ℝ => lam⁻¹ * (Real.exp t * ‖g (Real.exp t)‖) := by
        ext t
        rw [(hderiv_norm t).2]
        ring
      rw [heq_rhs, intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam.le)
      have hcomp := integral_comp_exp ((Ioc δ B).indicator fun u => ‖g u‖)
      have hrhs_set : ∫ y in Ioi (0 : ℝ), (Ioc δ B).indicator (fun u => ‖g u‖) y =
          ∫ y in Ioc δ B, ‖g y‖ := by
        rw [setIntegral_indicator measurableSet_Ioc,
            inter_eq_right.mpr (fun u (hu : u ∈ Ioc δ B) => hδ.trans hu.1)]
      have hlhs_iv : ∫ t, Real.exp t • (Ioc δ B).indicator (fun u => ‖g u‖) (Real.exp t) =
          ∫ t in a..b, Real.exp t * ‖g (Real.exp t)‖ := by
        rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1 with t
        have hiff : Real.exp t ∈ Ioc δ B ↔ t ∈ Ioc a b := by
          simp only [mem_Ioc]
          rw [← hexp_a, ← hexp_b, Real.exp_lt_exp, Real.exp_le_exp]
        by_cases ht : t ∈ Ioc a b
        · rw [indicator_of_mem ht, indicator_of_mem (hiff.mpr ht), smul_eq_mul]
        · rw [indicator_of_notMem ht, indicator_of_notMem (mt hiff.mp ht), smul_zero]
      rw [hlhs_iv, hrhs_set] at hcomp
      rw [hcomp]
      exact setIntegral_mono_set hg_int.norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun u hu => hδ.trans hu.1)
    have hcomb : lam * volume.real S_B ≤ (1 / Real.log 2) * ∫ u in Ioi (0 : ℝ), ‖g u‖ := by
      have hc_nn : 0 ≤ 1 / Real.log 2 := by
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      have h1 : volume.real S_B ≤ (1 / Real.log 2) * (lam⁻¹ * ∫ u in Ioi (0 : ℝ), ‖g u‖) :=
        hSB_vol.trans (hbell.trans (mul_le_mul_of_nonneg_left hrhs_le hc_nn))
      calc
        lam * volume.real S_B
          ≤ lam * ((1 / Real.log 2) * (lam⁻¹ * ∫ u in Ioi (0 : ℝ), ‖g u‖)) :=
            mul_le_mul_of_nonneg_left h1 hlam.le
        _ = (1 / Real.log 2) * ((lam * lam⁻¹) * ∫ u in Ioi (0 : ℝ), ‖g u‖) := by ring
        _ = (1 / Real.log 2) * ∫ u in Ioi (0 : ℝ), ‖g u‖ := by
            rw [mul_inv_cancel₀ hlam.ne', one_mul]
    have hSB_fin : volume S_B ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Ioc_lt_top.ne) (measure_mono fun u hu => hu.1)
    rw [hSB_same]
    have hlhs_enn : ENNReal.ofReal lam * volume S_B = ENNReal.ofReal (lam * volume.real S_B) := by
      rw [ENNReal.ofReal_mul hlam.le, Measure.real, ENNReal.ofReal_toReal hSB_fin]
    have hrhs_enn : ENNReal.ofReal ((1 / Real.log 2) * ∫ u in Ioi (0 : ℝ), ‖g u‖) =
        ENNReal.ofReal (1 / Real.log 2) * ∫⁻ u in Ioi 0, ‖g u‖ₑ := by
      have hc_nn : 0 ≤ 1 / Real.log 2 := by
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      rw [ENNReal.ofReal_mul hc_nn, ofReal_integral_norm_eq_lintegral_enorm hg_int]
    rw [hlhs_enn, ← hrhs_enn]
    exact ENNReal.ofReal_le_ofReal hcomb
  -- Exhaust `Ioi 0` by `Ioc 0 (δ + n + 1)` as `n → ∞`
  let A : ℕ → Set ℝ := fun n => {u : ℝ | u ∈ Ioc 0 (δ + (n : ℝ) + 1) ∧ lam < T_norm u}
  have hA_mono : Monotone A := by
    intro i j hij u hu
    have hij_r : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    exact ⟨⟨hu.1.1, hu.1.2.trans (by linarith)⟩, hu.2⟩
  have hA_union : (⋃ n : ℕ, A n) = {u : ℝ | 0 < u ∧ lam < T_norm u} := by
    ext u
    simp only [A, mem_iUnion, mem_setOf_eq, mem_Ioc]
    refine ⟨fun ⟨n, ⟨hu0, _⟩, hlt⟩ => ⟨hu0, hlt⟩, fun ⟨hu0, hlt⟩ => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt u
    exact ⟨n, ⟨hu0, by linarith⟩, hlt⟩
  rw [← hA_union, hA_mono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => hB_bound (by
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)

/-- **Unconditional Operator-Level `1 / log 2` Weak-`(1, 1)` Upper Bound for `T_H` on `L¹(0, ∞; ℂ)`:**
For every `h ∈ L¹((0, ∞); ℂ)` and every threshold `lam > 0`,
`ENNReal.ofReal lam * volume {u > 0 | lam < ‖-h u + (1 / u) • ∫ s in Ioo 0 u, h s‖} ≤
  ENNReal.ofReal (1 / log 2) * ∫⁻ u in Ioi 0, ‖h u‖ₑ`. -/
theorem hardy_minus_id_complex_weak_one_one_le_inv_log_two
    {h : ℝ → ℂ} (hh : IntegrableOn h (Ioi 0) volume) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * volume {u : ℝ | 0 < u ∧
        lam < ‖-h u + (1 / u) • ∫ s in Ioo 0 u, h s‖} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ u in Ioi 0, ‖h u‖ₑ := by
  let h₀ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator h
  have hh₀ : Integrable h₀ volume := (integrable_indicator_iff measurableSet_Ioi).mpr hh
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => by dsimp [δ]; positivity
  have happrox : ∀ k : ℕ, ∃ φ : ℝ → ℂ,
      HasCompactSupport φ ∧ (∫ u, ‖h₀ u - φ u‖) ≤ δ k ∧ Continuous φ ∧ Integrable φ volume :=
    fun k => hh₀.exists_hasCompactSupport_integral_sub_le (hδ_pos k)
  let φ : ℕ → ℝ → ℂ := fun k => Classical.choose (happrox k)
  have hφ_spec : ∀ k : ℕ,
      (∫ u, ‖h₀ u - φ k u‖) ≤ δ k ∧ Continuous (φ k) ∧ Integrable (φ k) volume :=
    fun k => ⟨(Classical.choose_spec (happrox k)).2.1,
              (Classical.choose_spec (happrox k)).2.2.1,
              (Classical.choose_spec (happrox k)).2.2.2⟩
  let χ : ℕ → ℝ → ℝ := fun k u => max 0 (min 1 ((u - δ k) / δ k))
  let g : ℕ → ℝ → ℂ := fun k u => (χ k u) • φ k u
  have hχ_bounds : ∀ k u, 0 ≤ χ k u ∧ χ k u ≤ 1 := fun k u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_cont : ∀ k, Continuous (g k) := fun k => by
    have hχ_c : Continuous (χ k) :=
      continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
    exact hχ_c.smul (hφ_spec k).2.1
  have hg_zero : ∀ k u, u ≤ δ k → g k u = 0 := by
    intro k u hu
    dsimp only [g, χ]
    have hle0 : (u - δ k) / δ k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hδ_pos k).le
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0, zero_smul]
  have hg_int : ∀ k, Integrable (g k) volume := by
    intro k
    refine ((hφ_spec k).2.2.norm).mono' (hg_cont k).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (hχ_bounds k u).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bounds k u).2
  have hg_diff_le : ∀ k u,
      ‖g k u - h₀ u‖ ≤ (Ioo 0 (2 * δ k)).indicator (fun x => ‖h₀ x‖) u + ‖h₀ u - φ k u‖ := by
    intro k u
    rcases le_or_gt u 0 with hu0 | hu_pos
    · have hg0 : g k u = 0 := hg_zero k u (hu0.trans (hδ_pos k).le)
      have hh0 : h₀ u = 0 := indicator_of_notMem (not_lt.mpr hu0) _
      have hind0 : (Ioo 0 (2 * δ k)).indicator (fun x => ‖h₀ x‖) u = 0 :=
        indicator_of_notMem (fun hm : u ∈ Ioo 0 (2 * δ k) => not_lt.mpr hu0 hm.1) _
      rw [hg0, hh0, hind0, sub_zero, norm_zero, zero_add]
      exact norm_nonneg _
    · rcases lt_or_ge u (2 * δ k) with hu_lt | hu_ge
      · rw [indicator_of_mem (show u ∈ Ioo 0 (2 * δ k) from ⟨hu_pos, hu_lt⟩)]
        have hdecomp : g k u - h₀ u =
            χ k u • (φ k u - h₀ u) - (1 - χ k u) • h₀ u := by
          dsimp only [g]
          rw [smul_sub, sub_smul, one_smul]
          abel
        rw [hdecomp]
        obtain ⟨hχ0, hχ1⟩ := hχ_bounds k u
        calc
          ‖χ k u • (φ k u - h₀ u) - (1 - χ k u) • h₀ u‖
            ≤ ‖χ k u • (φ k u - h₀ u)‖ + ‖(1 - χ k u) • h₀ u‖ := norm_sub_le _ _
          _ = χ k u * ‖h₀ u - φ k u‖ + (1 - χ k u) * ‖h₀ u‖ := by
              rw [norm_smul, norm_smul, norm_sub_rev,
                  Real.norm_of_nonneg hχ0, Real.norm_of_nonneg (by linarith)]
          _ ≤ 1 * ‖h₀ u - φ k u‖ + 1 * ‖h₀ u‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          _ = ‖h₀ u‖ + ‖h₀ u - φ k u‖ := by ring
      · have hχ1_eq : χ k u = 1 := by
          dsimp only [χ]
          have hge1 : 1 ≤ (u - δ k) / δ k := (one_le_div (hδ_pos k)).mpr (by linarith)
          rw [min_eq_left hge1, max_eq_right zero_le_one]
        have hg_eq : g k u = φ k u := by
          change χ k u • φ k u = φ k u
          rw [hχ1_eq, one_smul]
        rw [hg_eq, norm_sub_rev]
        have hind_nn : 0 ≤ (Ioo 0 (2 * δ k)).indicator (fun x => ‖h₀ x‖) u :=
          indicator_nonneg (fun x _ => norm_nonneg _) u
        linarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    dsimp [δ]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hind_lim : Tendsto (fun k => ∫ u, (Ioo 0 (2 * δ k)).indicator (fun x => ‖h₀ x‖) u)
      atTop (𝓝 0) := by
    have hpt_lim : ∀ u : ℝ, Tendsto
        (fun k => (Ioo 0 (2 * δ k)).indicator (fun x => ‖h₀ x‖) u) atTop (𝓝 0) := by
      intro u
      rcases le_or_gt u 0 with hu0 | hu_pos
      · refine tendsto_const_nhds.congr fun k => ?_
        exact (indicator_of_notMem (fun hm : u ∈ Ioo 0 (2 * δ k) => not_lt.mpr hu0 hm.1) _).symm
      · have hev : ∀ᶠ k in atTop, 2 * δ k ≤ u :=
          (tendsto_const_nhds.mul hδ_lim).eventually (by simpa using gt_mem_nhds hu_pos |>.mono fun _ h => h.le)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        exact (indicator_of_notMem (fun hm : u ∈ Ioo 0 (2 * δ k) => not_lt.mpr hk hm.2) _).symm
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ‖h₀ x‖)
      (fun k => (hh₀.norm.indicator measurableSet_Ioo).aestronglyMeasurable)
      hh₀.norm
      (fun k => Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)]
        by_cases hm : u ∈ Ioo 0 (2 * δ k) <;> simp [hm])
      (Eventually.of_forall hpt_lim)
    simpa using hdom
  have hl1_lim : Tendsto (fun k => ∫ u, ‖g k u - h₀ u‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (by simpa using hind_lim.add hδ_lim)
    have hint_diff : Integrable (fun u => ‖g k u - h₀ u‖) volume := ((hg_int k).sub hh₀).norm
    have hint_ind : Integrable ((Ioo 0 (2 * δ k)).indicator fun x => ‖h₀ x‖) volume :=
      hh₀.norm.indicator measurableSet_Ioo
    have hint_φ : Integrable (fun u => ‖h₀ u - φ k u‖) volume := (hh₀.sub (hφ_spec k).2.2).norm
    calc
      ∫ u, ‖g k u - h₀ u‖
        ≤ ∫ u, ((Ioo 0 (2 * δ k)).indicator (fun x => ‖h₀ x‖) u + ‖h₀ u - φ k u‖) :=
          integral_mono hint_diff (hint_ind.add hint_φ) (hg_diff_le k)
      _ = (∫ u, (Ioo 0 (2 * δ k)).indicator (fun x => ‖h₀ x‖) u) + ∫ u, ‖h₀ u - φ k u‖ :=
          integral_add hint_ind hint_φ
      _ ≤ (∫ u, (Ioo 0 (2 * δ k)).indicator (fun x => ‖h₀ x‖) u) + δ k :=
          add_le_add le_rfl (hφ_spec k).1
  have heLp_lim : Tendsto (fun k => eLpNorm (g k - h₀) 1 volume) atTop (𝓝 0) := by
    have heq : (fun k => eLpNorm (g k - h₀) 1 volume) =
        fun k => ENNReal.ofReal (∫ u, ‖g k u - h₀ u‖) := by
      ext k
      rw [eLpNorm_one_eq_lintegral_eNorm,
          ← ofReal_integral_norm_eq_lintegral_enorm ((hg_int k).sub hh₀)]
      · simp only [Pi.sub_apply]
      · exact ((hg_int k).sub hh₀).aestronglyMeasurable
    rw [heq, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hl1_lim
  obtain ⟨ns, hns_mono, hae_conv⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp_lim).exists_seq_tendsto_ae
  have hl1_sub : Tendsto (fun j => ∫ u, ‖g (ns j) u - h₀ u‖) atTop (𝓝 0) :=
    hl1_lim.comp hns_mono.tendsto_atTop
  -- Pointwise convergence of the prefix integral `∫ s in Ioo 0 u, g (ns j) s` for all `u > 0`
  have hpref_lim : ∀ {u : ℝ}, 0 < u →
      Tendsto (fun j => ∫ s in Ioo 0 u, g (ns j) s) atTop (𝓝 (∫ s in Ioo 0 u, h s)) := by
    intro u hu
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hl1_sub
    have hcongr_h : ∫ s in Ioo 0 u, h s = ∫ s in Ioo 0 u, h₀ s :=
      (setIntegral_congr_fun measurableSet_Ioo fun s hs => indicator_of_mem hs.1 h).symm
    rw [hcongr_h, ← integral_sub (hg_int (ns j)).integrableOn hh₀.integrableOn]
    calc
      ‖∫ s in Ioo 0 u, (g (ns j) s - h₀ s)‖
        ≤ ∫ s in Ioo 0 u, ‖g (ns j) s - h₀ s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s, ‖g (ns j) s - h₀ s‖ :=
          setIntegral_le_integral ((hg_int (ns j)).sub hh₀).norm
            (Eventually.of_forall fun _ => norm_nonneg _)
  -- Norm convergence of `g (ns j)` in `L¹(0, ∞)`
  have hnorm_lim : Tendsto (fun j => ∫ u in Ioi (0 : ℝ), ‖g (ns j) u‖)
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), ‖h u‖)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hl1_sub ε hε] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hj
    rw [Real.dist_eq]
    have hg_set : ∫ u in Ioi (0 : ℝ), ‖g (ns j) u‖ = ∫ u, ‖g (ns j) u‖ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards with u hu
      rw [hg_zero (ns j) u ((not_lt.mp hu).trans (hδ_pos (ns j)).le), norm_zero]
    have hh_set : ∫ u in Ioi (0 : ℝ), ‖h u‖ = ∫ u, ‖h₀ u‖ := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
      congr 1 with u
      by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [h₀, hu]
    rw [hg_set, hh_set, ← integral_sub (hg_int (ns j)).norm hh₀.norm]
    refine lt_of_le_of_lt ?_ hj
    calc
      |∫ u, (‖g (ns j) u‖ - ‖h₀ u‖)|
        ≤ ∫ u, |‖g (ns j) u‖ - ‖h₀ u‖| := by
            have hn := MeasureTheory.norm_integral_le_integral_norm
              (μ := volume) (fun u : ℝ => ‖g (ns j) u‖ - ‖h₀ u‖)
            simpa only [Real.norm_eq_abs] using hn
      _ ≤ ∫ u, ‖g (ns j) u - h₀ u‖ :=
          integral_mono ((hg_int (ns j)).norm.sub hh₀.norm).abs
            ((hg_int (ns j)).sub hh₀).norm fun u => abs_norm_sub_norm_le _ _
  -- Apply Fatou (`superlevel_le_of_ae_le_liminf`) on `μ_+ := volume.restrict (Ioi 0)`
  set μ_pos : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℂ := fun u => -h u + (1 / u) • ∫ s in Ioo 0 u, h s
  let F_j : ℕ → ℝ → ℂ := fun j u => -g (ns j) u + (1 / u) • ∫ s in Ioo 0 u, g (ns j) s
  have hae_pos : ∀ᵐ u ∂μ_pos, ‖F u‖ₑ ≤ liminf (fun j => ‖F_j j u‖ₑ) atTop := by
    have hae_restr : ∀ᵐ u ∂μ_pos, Tendsto (fun j => g (ns j) u) atTop (𝓝 (h₀ u)) :=
      ae_restrict_of_ae hae_conv
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_restr] with u hu hgu
    have hu' : 0 < u := hu
    have hh0_eq : h₀ u = h u := indicator_of_mem hu h
    rw [hh0_eq] at hgu
    have hFj : Tendsto (fun j => F_j j u) atTop (𝓝 (F u)) :=
      hgu.neg.add ((hpref_lim hu').const_smul (1 / u))
    have henorm : Tendsto (fun j => ‖F_j j u‖ₑ) atTop (𝓝 ‖F u‖ₑ) := by
      simp only [← ofReal_norm]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hFj.norm
    exact le_of_eq henorm.liminf_eq.symm
  have hset_restr : volume {u : ℝ | 0 < u ∧ lam < ‖F u‖} = μ_pos {u : ℝ | lam < ‖F u‖} := by
    dsimp [μ_pos]
    rw [Measure.restrict_apply' measurableSet_Ioi]
    congr 1 with u
    simp [and_comm]
  rw [hset_restr]
  -- Conclude via `ε`-room and `ENNReal.le_of_forall_pos_le_add`
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη_real : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
  have hc_pos : 0 < 1 / Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  set C0 : ℝ := 1 / Real.log 2
  have hroom : ∀ᶠ j in atTop,
      C0 * (∫ u in Ioi (0 : ℝ), ‖g (ns j) u‖) ≤ C0 * (∫ u in Ioi (0 : ℝ), ‖h u‖) + η := by
    have ht := (hnorm_lim.const_mul C0)
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith :
        C0 * (∫ u in Ioi (0 : ℝ), ‖h u‖) < C0 * (∫ u in Ioi (0 : ℝ), ‖h u‖) + η))] with j hj
    exact hj.le
  rw [eventually_atTop] at hroom
  obtain ⟨J₀, hJ₀⟩ := hroom
  have hae_shift : ∀ᵐ u ∂μ_pos, ‖F u‖ₑ ≤ liminf (fun k => ‖F_j (k + J₀) u‖ₑ) atTop := by
    filter_upwards [hae_pos] with u hu
    have hsh : liminf (fun k => ‖F_j (k + J₀) u‖ₑ) atTop = liminf (fun j => ‖F_j j u‖ₑ) atTop :=
      Filter.liminf_nat_add (fun j => ‖F_j j u‖ₑ) J₀
    rwa [hsh]
  have hstep_k : ∀ k : ℕ,
      ENNReal.ofReal lam * μ_pos {u : ℝ | lam < ‖F_j (k + J₀) u‖} ≤
        ENNReal.ofReal C0 * (∫⁻ u in Ioi 0, ‖h u‖ₑ) + η := by
    intro k
    set idx := ns (k + J₀)
    have hgk_bound := hardy_minus_id_complex_weak_of_cont_zero_le (hg_cont idx)
      (hg_int idx).integrableOn (hδ_pos idx) (hg_zero idx) hlam
    have hset_k : μ_pos {u : ℝ | lam < ‖F_j (k + J₀) u‖} =
        volume {u : ℝ | 0 < u ∧ lam < ‖F_j (k + J₀) u‖} := by
      dsimp [μ_pos]
      rw [Measure.restrict_apply' measurableSet_Ioi]
      congr 1 with u
      simp [and_comm]
    rw [hset_k]
    refine hgk_bound.trans ?_
    have hlint_gk : ENNReal.ofReal C0 * (∫⁻ u in Ioi 0, ‖g idx u‖ₑ) =
        ENNReal.ofReal (C0 * ∫ u in Ioi (0 : ℝ), ‖g idx u‖) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hg_int idx).integrableOn,
          ENNReal.ofReal_mul hc_pos.le]
    have hlint_h : ENNReal.ofReal C0 * (∫⁻ u in Ioi 0, ‖h u‖ₑ) + η =
        ENNReal.ofReal (C0 * (∫ u in Ioi (0 : ℝ), ‖h u‖) + (η : ℝ)) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm hh,
          ← ENNReal.ofReal_mul hc_pos.le,
          ENNReal.ofReal_add (mul_nonneg hc_pos.le (integral_nonneg fun _ => norm_nonneg _))
            hη_real.le,
          ENNReal.ofReal_coe_nnreal]
    rw [hlint_gk, hlint_h]
    exact ENNReal.ofReal_le_ofReal (hJ₀ (k + J₀) (Nat.le_add_left J₀ k))
  exact superlevel_le_of_ae_le_liminf μ_pos F (fun k => F_j (k + J₀)) hlam hae_shift hstep_k

/-- **Unconditional Operator-Level `1 / log 2` Weak-`(1, 1)` Upper Bound for `T_H` on `L¹(0, ∞; ℝ)`:**
Immediate real-scalar specialization of `hardy_minus_id_complex_weak_one_one_le_inv_log_two`. -/
theorem hardy_minus_id_real_weak_one_one_le_inv_log_two
    {h : ℝ → ℝ} (hh : IntegrableOn h (Ioi 0) volume) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * volume {u : ℝ | 0 < u ∧
        lam < |-h u + (1 / u) * ∫ s in Ioo 0 u, h s|} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ u in Ioi 0, ‖h u‖ₑ := by
  let hc : ℝ → ℂ := fun u => (h u : ℂ)
  have hhc : IntegrableOn hc (Ioi 0) volume := Complex.ofRealCLM.integrable_comp hh
  have hbound := hardy_minus_id_complex_weak_one_one_le_inv_log_two hhc hlam
  have hlint : ∫⁻ u in Ioi 0, ‖hc u‖ₑ = ∫⁻ u in Ioi 0, ‖h u‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [hc, ← ofReal_norm]
  have hset : {u : ℝ | 0 < u ∧ lam < |-h u + (1 / u) * ∫ s in Ioo 0 u, h s|} =
      {u : ℝ | 0 < u ∧ lam < ‖-hc u + (1 / u) • ∫ s in Ioo 0 u, hc s‖} := by
    ext u
    simp only [mem_setOf_eq, hc]
    have hint : (∫ s in Ioo 0 u, (h s : ℂ)) = ((∫ s in Ioo 0 u, h s : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hh.mono_set fun _ hs => hs.1)
    have hval : -(h u : ℂ) + (1 / u) • (∫ s in Ioo 0 u, (h s : ℂ)) =
        ((-h u + (1 / u) * ∫ s in Ioo 0 u, h s : ℝ) : ℂ) := by
      rw [hint, Complex.real_smul]
      push_cast
      ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
  rw [hset, ← hlint]
  exact hbound

/-- **Sharp Weak-`(1, 1)` Lower Bound `1 / log 2 ≤ C` for Complex Hardy-Minus-Identity on `(0, ∞)`:**
Embedding real profiles `h : ℝ → ℝ` via `ℝ ↪ ℂ` reduces the complex lower bound immediately to
`one_div_log_two_le_hardy_minus_id_weak_const`. -/
theorem one_div_log_two_le_hardy_minus_id_complex_weak_const (C : ℝ)
    (hC : ∀ (h : ℝ → ℂ), IntegrableOn h (Ioi 0) volume →
      ∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam * volume {u : ℝ | 0 < u ∧
            lam < ‖-h u + (1 / u) • ∫ s in Ioo 0 u, h s‖} ≤
          ENNReal.ofReal C * ∫⁻ u in Ioi 0, ‖h u‖ₑ) :
    1 / Real.log 2 ≤ C := by
  refine one_div_log_two_le_hardy_minus_id_weak_const C fun h hh lam hlam => ?_
  let hc : ℝ → ℂ := fun u => (h u : ℂ)
  have hhc : IntegrableOn hc (Ioi 0) volume := Complex.ofRealCLM.integrable_comp hh
  have hbound := hC hc hhc lam hlam
  have hlint : ∫⁻ u in Ioi 0, ‖hc u‖ₑ = ∫⁻ u in Ioi 0, ‖h u‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [hc, ← ofReal_norm]
  have hset : {u : ℝ | 0 < u ∧ lam < |-h u + (1 / u) * ∫ s in Ioo 0 u, h s|} =
      {u : ℝ | 0 < u ∧ lam < ‖-hc u + (1 / u) • ∫ s in Ioo 0 u, hc s‖} := by
    ext u
    simp only [mem_setOf_eq, hc]
    have hint : (∫ s in Ioo 0 u, (h s : ℂ)) = ((∫ s in Ioo 0 u, h s : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hh.mono_set fun _ hs => hs.1)
    have hval : -(h u : ℂ) + (1 / u) • (∫ s in Ioo 0 u, (h s : ℂ)) =
        ((-h u + (1 / u) * ∫ s in Ioo 0 u, h s : ℝ) : ℂ) := by
      rw [hint, Complex.real_smul]
      push_cast
      ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
  rw [hset, ← hlint]
  exact hbound

/-- Exponential change of variables `u = exp(2 v x)` (`v > 0`) transferring the `1 / log 2`
weak-`(1, 1)` upper bound from `T_H` on `L¹((0, ∞); ℂ)` to `H_v^{(1)}` on `L¹(μ_v; ℂ)`. -/
theorem drift_hessian_pos_complex_weak_one_one_le_inv_log_two
    {v : ℝ} (hv : 0 < v) {f : ℝ → ℂ}
    (hf : Integrable f (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))))
    {lam : ℝ} (hlam : 0 < lam) :
    let μ_v := volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))
    ENNReal.ofReal lam * μ_v {x : ℝ | lam <
        ‖-f x + (2 * v * Real.exp (-2 * v * x)) • ∫ y in Iio x, Real.exp (2 * v * y) • f y‖} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ x, ‖f x‖ₑ ∂μ_v := by
  intro μ_v
  have h2v : 0 < 2 * v := by positivity
  have hd_meas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  let h : ℝ → ℂ := fun u => if 0 < u then (1 / (2 * v)) • f (Real.log u / (2 * v)) else 0
  have hh_comp : ∀ x : ℝ, (2 * v) • h (Real.exp (2 * v * x)) = f x := by
    intro x
    dsimp only [h]
    rw [if_pos (Real.exp_pos _), smul_smul, one_div, mul_inv_cancel₀ h2v.ne', one_smul,
        Real.log_exp, mul_div_cancel_left₀ x h2v.ne']
  have hf_exp_int : Integrable (fun x : ℝ => Real.exp (2 * v * x) • f x) volume := by
    have hf_re : Integrable (fun x : ℝ => (f x).re) μ_v := Complex.reCLM.integrable_comp hf
    have hf_im : Integrable (fun x : ℝ => (f x).im) μ_v := Complex.imCLM.integrable_comp hf
    have hre_w := (integrable_withDensity_iff hd_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf_re
    have him_w := (integrable_withDensity_iff hd_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf_im
    have hc_re := Complex.ofRealCLM.integrable_comp hre_w
    have hc_im := (Complex.ofRealCLM.integrable_comp him_w).mul_const Complex.I
    refine (hc_re.add hc_im).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
    apply Complex.ext <;> · simp; ring
  have hh_int : IntegrableOn h (Ioi 0) volume := by
    rw [← integrable_comp_exp]
    have hmul := hf_exp_int.comp_mul_left' (inv_ne_zero h2v.ne')
    have hsmul : Integrable
        (fun z : ℝ => (1 / (2 * v)) • (Real.exp (2 * v * ((2 * v)⁻¹ * z)) • f ((2 * v)⁻¹ * z)))
        volume := hmul.smul (1 / (2 * v))
    refine hsmul.congr (Eventually.of_forall fun z => ?_)
    dsimp only [h]
    rw [if_pos (Real.exp_pos z), mul_inv_cancel_left₀ h2v.ne', Real.log_exp,
        smul_comm (Real.exp z) (1 / (2 * v)), show (2 * v)⁻¹ * z = z / (2 * v) by ring]
  have hl1_eq : ∫⁻ u in Ioi 0, ‖h u‖ₑ = ∫⁻ x, ‖f x‖ₑ ∂μ_v := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hh_int,
        ← ofReal_integral_norm_eq_lintegral_enorm hf]
    congr 1
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        ← integral_comp_exp (fun u => ‖h u‖)]
    have hmul_comp :=
      Measure.integral_comp_mul_left (fun z => Real.exp z • ‖h (Real.exp z)‖) (2 * v)
    rw [abs_of_pos (inv_pos.mpr h2v), smul_eq_mul] at hmul_comp
    have hcancel : ∫ z, Real.exp z • ‖h (Real.exp z)‖ =
        (2 * v) * ∫ x, Real.exp (2 * v * x) • ‖h (Real.exp (2 * v * x))‖ := by
      rw [hmul_comp, ← mul_assoc, mul_inv_cancel₀ h2v.ne', one_mul]
    rw [hcancel, ← MeasureTheory.integral_const_mul]
    congr 1 with x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← hh_comp x, norm_smul,
        Real.norm_of_nonneg h2v.le, smul_eq_mul, smul_eq_mul]
    ring
  have hprefix : ∀ x : ℝ,
      ∫ y in Iio x, Real.exp (2 * v * y) • f y =
        ∫ s in Ioo 0 (Real.exp (2 * v * x)), h s := by
    intro x
    let h_ind : ℝ → ℂ := (Ioo 0 (Real.exp (2 * v * x))).indicator h
    have hrew1 : ∫ s in Ioo 0 (Real.exp (2 * v * x)), h s = ∫ s in Ioi (0 : ℝ), h_ind s := by
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    rw [hrew1, ← integral_comp_exp h_ind]
    have hmul_comp :=
      Measure.integral_comp_mul_left (fun z => Real.exp z • h_ind (Real.exp z)) (2 * v)
    rw [abs_of_pos (inv_pos.mpr h2v)] at hmul_comp
    have hcancel : ∫ z, Real.exp z • h_ind (Real.exp z) =
        (2 * v) • ∫ y, Real.exp (2 * v * y) • h_ind (Real.exp (2 * v * y)) := by
      rw [hmul_comp, smul_smul, mul_inv_cancel₀ h2v.ne', one_smul]
    rw [hcancel, ← MeasureTheory.integral_smul, ← MeasureTheory.integral_indicator measurableSet_Iio]
    congr 1 with y
    dsimp only [h_ind]
    by_cases hy : y < x
    · have hexp_mem : Real.exp (2 * v * y) ∈ Ioo 0 (Real.exp (2 * v * x)) :=
        ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy h2v)⟩
      rw [indicator_of_mem (mem_Iio.mpr hy), indicator_of_mem hexp_mem,
          smul_comm (2 * v), hh_comp y]
    · have hexp_not : Real.exp (2 * v * y) ∉ Ioo 0 (Real.exp (2 * v * x)) := by
        intro hm
        exact hy (by nlinarith [Real.exp_lt_exp.mp hm.2])
      rw [indicator_of_notMem hy, indicator_of_notMem hexp_not, smul_zero, smul_zero]
  have hrel : ∀ x : ℝ,
      ‖-f x + (2 * v * Real.exp (-2 * v * x)) • ∫ y in Iio x, Real.exp (2 * v * y) • f y‖ =
        (2 * v) * ‖-h (Real.exp (2 * v * x)) +
          (1 / Real.exp (2 * v * x)) • ∫ s in Ioo 0 (Real.exp (2 * v * x)), h s‖ := by
    intro x
    have hvec : -f x + (2 * v * Real.exp (-2 * v * x)) • ∫ y in Iio x, Real.exp (2 * v * y) • f y =
        (2 * v) • (-h (Real.exp (2 * v * x)) +
          (1 / Real.exp (2 * v * x)) • ∫ s in Ioo 0 (Real.exp (2 * v * x)), h s) := by
      rw [hprefix x, ← hh_comp x, show -2 * v * x = -(2 * v * x) by ring, Real.exp_neg,
          smul_add, smul_neg, smul_smul, one_div]
    rw [hvec, norm_smul, Real.norm_of_nonneg h2v.le]
  -- Push forward via `toMeasurable` and 1D Jacobian formula on `φ x = exp(2 v x)`
  let A₀ : Set ℝ := {u : ℝ | 0 < u ∧ lam / (2 * v) < ‖-h u + (1 / u) • ∫ s in Ioo 0 u, h s‖}
  let U : Set ℝ := toMeasurable volume A₀ ∩ Ioi 0
  have hU_meas : MeasurableSet U := (measurableSet_toMeasurable volume A₀).inter measurableSet_Ioi
  have hA₀_sub_U : A₀ ⊆ U := fun u hu => ⟨subset_toMeasurable volume A₀ hu, hu.1⟩
  have hU_vol : volume U = volume A₀ :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable A₀))
      (measure_mono hA₀_sub_U)
  let φ : ℝ → ℝ := fun x => Real.exp (2 * v * x)
  have hφ_cont : Continuous φ := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  let S : Set ℝ := φ ⁻¹' U
  have hS_meas : MeasurableSet S := hU_meas.preimage hφ_cont.measurable
  have hφ_image : φ '' S = U := by
    ext u
    simp only [S, mem_image, mem_preimage]
    refine ⟨fun ⟨x, hx, hφx⟩ => hφx ▸ hx, fun hu => ?_⟩
    refine ⟨Real.log u / (2 * v), ?_, ?_⟩
    · have hφ_eq : φ (Real.log u / (2 * v)) = u := by
        dsimp [φ]
        rw [mul_div_cancel₀ _ h2v.ne', Real.exp_log hu.2]
      rwa [hφ_eq]
    · dsimp [φ]
      rw [mul_div_cancel₀ _ h2v.ne', Real.exp_log hu.2]
  have hφ_mono : MonotoneOn φ S := fun x _ y _ hxy =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy h2v.le)
  have hφ_deriv : ∀ x ∈ S, HasDerivWithinAt φ (2 * v * Real.exp (2 * v * x)) S x := by
    intro x _
    have hd : HasDerivAt φ (2 * v * Real.exp (2 * v * x)) x :=
      (((hasDerivAt_id' x).const_mul (2 * v)).exp).congr_deriv (by ring)
    exact hd.hasDerivWithinAt
  have hjac := lintegral_deriv_eq_volume_image_of_monotoneOn hS_meas hφ_deriv hφ_mono
  rw [hφ_image] at hjac
  have hjac_μv : volume U = ENNReal.ofReal (2 * v) * μ_v S := by
    rw [← hjac]
    dsimp only [μ_v]
    rw [withDensity_apply _ hS_meas, ← lintegral_const_mul _ hd_meas]
    refine setLIntegral_congr_fun hS_meas fun x _ => ?_
    rw [ENNReal.ofReal_mul h2v.le]
  have hex_sub : {x : ℝ | lam <
      ‖-f x + (2 * v * Real.exp (-2 * v * x)) • ∫ y in Iio x, Real.exp (2 * v * y) • f y‖} ⊆ S := by
    intro x hx
    change φ x ∈ U
    apply hA₀_sub_U
    refine ⟨Real.exp_pos _, ?_⟩
    rw [div_lt_iff₀' h2v, ← hrel x]
    exact hx
  have h2v_ne0 : ENNReal.ofReal (2 * v) ≠ 0 := (ENNReal.ofReal_pos.mpr h2v).ne'
  have h2v_netop : ENNReal.ofReal (2 * v) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hTH_bound := hardy_minus_id_complex_weak_one_one_le_inv_log_two hh_int (div_pos hlam h2v)
  calc
    ENNReal.ofReal lam * μ_v {x : ℝ | lam <
        ‖-f x + (2 * v * Real.exp (-2 * v * x)) • ∫ y in Iio x, Real.exp (2 * v * y) • f y‖}
      ≤ ENNReal.ofReal lam * μ_v S := mul_le_mul_of_nonneg_left (measure_mono hex_sub) zero_le
    _ = ENNReal.ofReal (lam / (2 * v)) * (ENNReal.ofReal (2 * v) * μ_v S) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hlam.le h2v.le),
            div_mul_cancel₀ _ h2v.ne']
    _ = ENNReal.ofReal (lam / (2 * v)) * volume A₀ := by rw [← hjac_μv, hU_vol]
    _ ≤ ENNReal.ofReal (1 / Real.log 2) * ∫⁻ u in Ioi 0, ‖h u‖ₑ := hTH_bound
    _ = ENNReal.ofReal (1 / Real.log 2) * ∫⁻ x, ‖f x‖ₑ ∂μ_v := by rw [hl1_eq]

/-- Set-level reflection invariance `x ↦ -x` relating `driftMeasure` at `v` and `-v` on `ℝ`. -/
private lemma drift_measure_neg_reflection_set (v : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    let μ_v := volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))
    let μ_neg := volume.withDensity (fun y : ℝ => ENNReal.ofReal (Real.exp (2 * (-v) * y)))
    μ_v ((fun x : ℝ => -x) ⁻¹' S) = μ_neg S := by
  intro μ_v μ_neg
  have emb : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hpre_meas : MeasurableSet ((fun x : ℝ => -x) ⁻¹' S) := hS.preimage continuous_neg.measurable
  rw [withDensity_apply _ hpre_meas, withDensity_apply _ hS,
      ← lintegral_indicator hpre_meas, ← lintegral_indicator hS]
  have hmap := emb.lintegral_map (μ := volume)
    (S.indicator fun y => ENNReal.ofReal (Real.exp (2 * (-v) * y)))
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
  rw [hmap]
  refine lintegral_congr fun x => ?_
  by_cases hx : -x ∈ S
  · have hx' : x ∈ (fun z : ℝ => -z) ⁻¹' S := hx
    rw [indicator_of_mem hx', indicator_of_mem hx]
    ring_nf
  · have hx' : x ∉ (fun z : ℝ => -z) ⁻¹' S := hx
    rw [indicator_of_notMem hx', indicator_of_notMem hx]

/-- Function-level `L¹` reflection invariance `x ↦ -x` relating `driftMeasure` at `v` and `-v`. -/
private lemma drift_measure_neg_reflection_fun {E : Type*} [NormedAddCommGroup E]
    (v : ℝ) (f : ℝ → E) :
    let μ_v := volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))
    let μ_neg := volume.withDensity (fun y : ℝ => ENNReal.ofReal (Real.exp (2 * (-v) * y)))
    (Integrable f μ_v ↔ Integrable (fun y => f (-y)) μ_neg) ∧
      ∫⁻ x, ‖f x‖ₑ ∂μ_v = ∫⁻ y, ‖f (-y)‖ₑ ∂μ_neg := by
  intro μ_v μ_neg
  have emb : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hd_v : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hd_neg : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (2 * (-v) * y))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hmap_μ : Measure.map (fun x : ℝ => -x) μ_v = μ_neg :=
    Measure.ext fun S hS => by
      rw [Measure.map_apply continuous_neg.measurable hS]
      exact drift_measure_neg_reflection_set v hS
  refine ⟨?_, ?_⟩
  · have hiff := emb.integrable_map_iff (μ := μ_v) (g := fun y : ℝ => f (-y))
    rw [hmap_μ] at hiff
    have hcomp_eq : ((fun y : ℝ => f (-y)) ∘ fun x : ℝ => -x) = f := by
      ext x
      simp
    rw [hcomp_eq] at hiff
    exact hiff.symm
  · rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hd_v.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hd_neg.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hmap := emb.lintegral_map (μ := volume)
      (fun y : ℝ => ENNReal.ofReal (Real.exp (2 * (-v) * y)) * ‖f (-y)‖ₑ)
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
    dsimp only [Pi.mul_apply]
    rw [hmap]
    refine lintegral_congr fun x => ?_
    simp only [neg_neg]
    ring_nf

/-- **Unconditional Operator-Level `1 / log 2` Weak-`(1, 1)` Upper Bound for `H_v^{(1)}` (`v ≠ 0`)
on `L¹(μ_v; ℂ)` and `L¹(μ_v; ℝ)`:**
Covers both `v > 0` (via `u = exp(2vx)`) and `v < 0` (via reflection `x ↦ -x` to `-v > 0`). -/
theorem drift_hessian_nonzero_complex_weak_one_one_le_inv_log_two
    {v : ℝ} (hv : v ≠ 0) {f : ℝ → ℂ}
    (hf : Integrable f (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))))
    {lam : ℝ} (hlam : 0 < lam) :
    let μ_v := volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))
    ENNReal.ofReal lam * μ_v {x : ℝ | lam <
        ‖-f x + (2 * |v| * Real.exp (-2 * v * x)) •
          (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • f y
           else ∫ y in Ioi x, Real.exp (2 * v * y) • f y)‖} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ x, ‖f x‖ₑ ∂μ_v := by
  intro μ_v
  rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
  · -- Negative drift `v < 0`: reflect `x ↦ -x` to `w := -v > 0`
    set w := -v
    have hw_pos : 0 < w := neg_pos.mpr hv_neg
    have habs_v : |v| = w := abs_of_neg hv_neg
    have hnot_pos : ¬ (0 < v) := not_lt.mpr hv_neg.le
    have hint_refl := drift_measure_neg_reflection_fun v f
    set μ_w := volume.withDensity (fun y : ℝ => ENNReal.ofReal (Real.exp (2 * w * y)))
    let g : ℝ → ℂ := fun y => f (-y)
    have hg_int : Integrable g μ_w := hint_refl.1.mp hf
    have hpos_bound := drift_hessian_pos_complex_weak_one_one_le_inv_log_two hw_pos hg_int hlam
    have hrel_neg : ∀ x : ℝ,
        -f x + (2 * |v| * Real.exp (-2 * v * x)) •
          (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • f y
           else ∫ y in Ioi x, Real.exp (2 * v * y) • f y) =
        -g (-x) + (2 * w * Real.exp (-2 * w * (-x))) •
          ∫ z in Iio (-x), Real.exp (2 * w * z) • g z := by
      intro x
      rw [if_neg hnot_pos, habs_v]
      have hint_eq : ∫ y in Ioi x, Real.exp (2 * v * y) • f y =
          ∫ z in Iio (-x), Real.exp (2 * w * z) • g z := by
        have hcomp := integral_comp_neg_Ioi x (fun z : ℝ => Real.exp (2 * w * z) • g z)
        have hcongr : (fun y : ℝ => Real.exp (2 * v * y) • f y) =
            fun y : ℝ => Real.exp (2 * w * (-y)) • g (-y) := by
          ext y
          dsimp [w, g]
          rw [neg_neg]
          ring_nf
        rw [hcongr, hcomp, ← setIntegral_congr_set Iio_ae_eq_Iic]
      rw [hint_eq]
      dsimp [w, g]
      rw [neg_neg]
      ring_nf
    let A_w : Set ℝ := {y : ℝ | lam <
      ‖-g y + (2 * w * Real.exp (-2 * w * y)) • ∫ z in Iio y, Real.exp (2 * w * z) • g z‖}
    let S_w : Set ℝ := toMeasurable μ_w A_w
    have hSw_meas : MeasurableSet S_w := measurableSet_toMeasurable μ_w A_w
    have hsub : {x : ℝ | lam <
        ‖-f x + (2 * |v| * Real.exp (-2 * v * x)) •
          (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • f y
           else ∫ y in Ioi x, Real.exp (2 * v * y) • f y)‖} ⊆ (fun x : ℝ => -x) ⁻¹' S_w := by
      intro x hx
      apply subset_toMeasurable μ_w A_w
      change lam < _
      rwa [← hrel_neg x]
    calc
      ENNReal.ofReal lam * μ_v {x : ℝ | lam <
          ‖-f x + (2 * |v| * Real.exp (-2 * v * x)) •
            (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • f y
             else ∫ y in Ioi x, Real.exp (2 * v * y) • f y)‖}
        ≤ ENNReal.ofReal lam * μ_v ((fun x : ℝ => -x) ⁻¹' S_w) :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ = ENNReal.ofReal lam * μ_w A_w := by
          rw [drift_measure_neg_reflection_set v hSw_meas, measure_toMeasurable]
      _ ≤ ENNReal.ofReal (1 / Real.log 2) * ∫⁻ y, ‖g y‖ₑ ∂μ_w := hpos_bound
      _ = ENNReal.ofReal (1 / Real.log 2) * ∫⁻ x, ‖f x‖ₑ ∂μ_v := by
          rw [hint_refl.2]
  · -- Positive drift `v > 0`
    have habs_v : |v| = v := abs_of_pos hv_pos
    have hset : {x : ℝ | lam <
        ‖-f x + (2 * |v| * Real.exp (-2 * v * x)) •
          (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • f y
           else ∫ y in Ioi x, Real.exp (2 * v * y) • f y)‖} =
      {x : ℝ | lam <
        ‖-f x + (2 * v * Real.exp (-2 * v * x)) • ∫ y in Iio x, Real.exp (2 * v * y) • f y‖} := by
      ext x
      simp [hv_pos, habs_v]
    rw [hset]
    exact drift_hessian_pos_complex_weak_one_one_le_inv_log_two hv_pos hf hlam

/-- Real-scalar specialization of `drift_hessian_nonzero_complex_weak_one_one_le_inv_log_two`
for all `v ≠ 0`. -/
theorem drift_hessian_nonzero_real_weak_one_one_le_inv_log_two
    {v : ℝ} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))))
    {lam : ℝ} (hlam : 0 < lam) :
    let μ_v := volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))
    ENNReal.ofReal lam * μ_v {x : ℝ | lam <
        |-f x + (2 * |v| * Real.exp (-2 * v * x)) *
          (if 0 < v then ∫ y in Iio x, f y * Real.exp (2 * v * y)
           else ∫ y in Ioi x, f y * Real.exp (2 * v * y))|} ≤
      ENNReal.ofReal (1 / Real.log 2) * ∫⁻ x, ‖f x‖ₑ ∂μ_v := by
  intro μ_v
  let fc : ℝ → ℂ := fun x => (f x : ℂ)
  have hfc : Integrable fc μ_v := Complex.ofRealCLM.integrable_comp hf
  have hbound := drift_hessian_nonzero_complex_weak_one_one_le_inv_log_two hv hfc hlam
  have hlint : ∫⁻ x, ‖fc x‖ₑ ∂μ_v = ∫⁻ x, ‖f x‖ₑ ∂μ_v := by
    refine lintegral_congr fun x => ?_
    simp [fc, ← ofReal_norm]
  have hd_meas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hf_exp : Integrable (fun y : ℝ => f y * Real.exp (2 * v * y)) volume := by
    have hw := (integrable_withDensity_iff hd_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf
    refine hw.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hset : {x : ℝ | lam <
      |-f x + (2 * |v| * Real.exp (-2 * v * x)) *
        (if 0 < v then ∫ y in Iio x, f y * Real.exp (2 * v * y)
         else ∫ y in Ioi x, f y * Real.exp (2 * v * y))|} =
    {x : ℝ | lam <
      ‖-fc x + (2 * |v| * Real.exp (-2 * v * x)) •
        (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • fc y
         else ∫ y in Ioi x, Real.exp (2 * v * y) • fc y)‖} := by
    ext x
    simp only [mem_setOf_eq, fc]
    have hsmul_eq : (fun y : ℝ => Real.exp (2 * v * y) • (f y : ℂ)) =
        fun y : ℝ => ((f y * Real.exp (2 * v * y) : ℝ) : ℂ) := by
      ext y
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hsmul_eq]
    have hint_io : (∫ y in Iio x, ((f y * Real.exp (2 * v * y) : ℝ) : ℂ)) =
        ((∫ y in Iio x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hf_exp.integrableOn
    have hint_oi : (∫ y in Ioi x, ((f y * Real.exp (2 * v * y) : ℝ) : ℂ)) =
        ((∫ y in Ioi x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hf_exp.integrableOn
    by_cases hv0 : 0 < v
    · simp only [if_pos hv0, hint_io]
      have hval : -(f x : ℂ) + (2 * |v| * Real.exp (-2 * v * x)) •
            ((∫ y in Iio x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) =
          ((-f x + (2 * |v| * Real.exp (-2 * v * x)) *
            ∫ y in Iio x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) := by
        rw [Complex.real_smul]
        push_cast
        ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
    · simp only [if_neg hv0, hint_oi]
      have hval : -(f x : ℂ) + (2 * |v| * Real.exp (-2 * v * x)) •
            ((∫ y in Ioi x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) =
          ((-f x + (2 * |v| * Real.exp (-2 * v * x)) *
            ∫ y in Ioi x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) := by
        rw [Complex.real_smul]
        push_cast
        ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
  rw [hset, ← hlint]
  exact hbound

/-- **Sharp Weak-`(1, 1)` Lower Bound `1 / log 2 ≤ C` for 1D Constant-Drift Hessian (`v ≠ 0`,
Real and Complex):**
Covers all `v ≠ 0` (via `x ↦ -x` reflection for `v < 0`) and both `ℝ` and `ℂ` (via `ℝ ↪ ℂ`). -/
theorem one_div_log_two_le_drift_hessian_nonzero_real_and_complex_weak_const
    {v : ℝ} (hv : v ≠ 0) (C_r C_c : ℝ)
    (hCr : ∀ (f : ℝ → ℝ),
      Integrable f (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))) →
      ∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam *
          (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))
            {x : ℝ | lam < |-f x + (2 * |v| * Real.exp (-2 * v * x)) *
              (if 0 < v then ∫ y in Iio x, f y * Real.exp (2 * v * y)
               else ∫ y in Ioi x, f y * Real.exp (2 * v * y))|} ≤
          ENNReal.ofReal C_r *
            ∫⁻ x, ‖f x‖ₑ ∂(volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))))
    (hCc : ∀ (f : ℝ → ℂ),
      Integrable f (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))) →
      ∀ (lam : ℝ), 0 < lam →
        ENNReal.ofReal lam *
          (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))
            {x : ℝ | lam < ‖-f x + (2 * |v| * Real.exp (-2 * v * x)) •
              (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • f y
               else ∫ y in Ioi x, Real.exp (2 * v * y) • f y)‖} ≤
          ENNReal.ofReal C_c *
            ∫⁻ x, ‖f x‖ₑ ∂(volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))) :
    1 / Real.log 2 ≤ C_r ∧ 1 / Real.log 2 ≤ C_c := by
  have hreal_gen : ∀ (C : ℝ),
      (∀ (f : ℝ → ℝ),
        Integrable f (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))) →
        ∀ (lam : ℝ), 0 < lam →
          ENNReal.ofReal lam *
            (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))
              {x : ℝ | lam < |-f x + (2 * |v| * Real.exp (-2 * v * x)) *
                (if 0 < v then ∫ y in Iio x, f y * Real.exp (2 * v * y)
                 else ∫ y in Ioi x, f y * Real.exp (2 * v * y))|} ≤
            ENNReal.ofReal C *
              ∫⁻ x, ‖f x‖ₑ ∂(volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))))) →
      1 / Real.log 2 ≤ C := by
    intro C hC
    rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
    · set w := -v
      have hw_pos : 0 < w := neg_pos.mpr hv_neg
      have habs_v : |v| = w := abs_of_neg hv_neg
      have hnot_pos : ¬ (0 < v) := not_lt.mpr hv_neg.le
      refine one_div_log_two_le_drift_hessian_pos_weak_const hw_pos C fun g hg lam hlam => ?_
      let f : ℝ → ℝ := fun x => g (-x)
      have hint_refl := drift_measure_neg_reflection_fun v f
      have hgv_eq : (fun y : ℝ => f (-y)) = g := by ext y; simp [f]
      have hf_int : Integrable f
          (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))) := by
        rw [hint_refl.1, hgv_eq]
        exact hg
      have hbound := hC f hf_int lam hlam
      have hlint : ∫⁻ x, ‖f x‖ₑ
          ∂(volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))) =
          ∫⁻ y, ‖g y‖ₑ ∂(volume.withDensity (fun y : ℝ => ENNReal.ofReal (Real.exp (2 * w * y)))) := by
        rw [hint_refl.2]
        exact lintegral_congr fun y => by simp [f]
      have hrel : ∀ y : ℝ,
          -g y + 2 * w * Real.exp (-2 * w * y) * ∫ z in Iio y, g z * Real.exp (2 * w * z) =
            -f (-y) + (2 * |v| * Real.exp (-2 * v * (-y))) *
              (if 0 < v then ∫ u in Iio (-y), f u * Real.exp (2 * v * u)
               else ∫ u in Ioi (-y), f u * Real.exp (2 * v * u)) := by
        intro y
        rw [if_neg hnot_pos, habs_v]
        have hint_eq : ∫ u in Ioi (-y), f u * Real.exp (2 * v * u) =
            ∫ z in Iio y, g z * Real.exp (2 * w * z) := by
          have hcomp := integral_comp_neg_Ioi (-y) (fun z : ℝ => g z * Real.exp (2 * w * z))
          rw [neg_neg] at hcomp
          have hcongr : (fun u : ℝ => f u * Real.exp (2 * v * u)) =
              fun u : ℝ => g (-u) * Real.exp (2 * w * (-u)) := by
            ext u; dsimp [f, w]; ring_nf
          rw [hcongr, hcomp, ← setIntegral_congr_set Iio_ae_eq_Iic]
        rw [hint_eq]
        dsimp [f, w]
        ring_nf
      set μ_v := volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))
      set μ_w := volume.withDensity (fun y : ℝ => ENNReal.ofReal (Real.exp (2 * w * y)))
      let A_v : Set ℝ := {x : ℝ | lam < |-f x + (2 * |v| * Real.exp (-2 * v * x)) *
        (if 0 < v then ∫ u in Iio x, f u * Real.exp (2 * v * u)
         else ∫ u in Ioi x, f u * Real.exp (2 * v * u))|}
      let S_v : Set ℝ := toMeasurable μ_v A_v
      have hSv_meas : MeasurableSet S_v := measurableSet_toMeasurable μ_v A_v
      have hw_neg : -w = v := neg_neg v
      have hpre_eq : μ_w ((fun y : ℝ => -y) ⁻¹' S_v) = μ_v S_v := by
        simpa [μ_w, μ_v, hw_neg] using drift_measure_neg_reflection_set w hSv_meas
      have hsub : {y : ℝ | lam < |-g y + 2 * w * Real.exp (-2 * w * y) *
          ∫ z in Iio y, g z * Real.exp (2 * w * z)|} ⊆ (fun y : ℝ => -y) ⁻¹' S_v := by
        intro y hy
        apply subset_toMeasurable μ_v A_v
        change lam < |-f (-y) + (2 * |v| * Real.exp (-2 * v * (-y))) *
          (if 0 < v then ∫ u in Iio (-y), f u * Real.exp (2 * v * u)
           else ∫ u in Ioi (-y), f u * Real.exp (2 * v * u))|
        rwa [← hrel y]
      calc
        ENNReal.ofReal lam * μ_w {y : ℝ | lam < |-g y + 2 * w * Real.exp (-2 * w * y) *
            ∫ z in Iio y, g z * Real.exp (2 * w * z)|}
          ≤ ENNReal.ofReal lam * μ_w ((fun y : ℝ => -y) ⁻¹' S_v) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
        _ = ENNReal.ofReal lam * μ_v A_v := by rw [hpre_eq, measure_toMeasurable]
        _ ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ∂μ_v := hbound
        _ = ENNReal.ofReal C * ∫⁻ y, ‖g y‖ₑ ∂μ_w := by rw [hlint]
    · have habs_v : |v| = v := abs_of_pos hv_pos
      refine one_div_log_two_le_drift_hessian_pos_weak_const hv_pos C fun f hf lam hlam => ?_
      simpa [hv_pos, habs_v, mul_assoc] using hC f hf lam hlam
  refine ⟨hreal_gen C_r hCr, hreal_gen C_c fun f hf lam hlam => ?_⟩
  set μ_v := volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x)))
  let fc : ℝ → ℂ := fun x => (f x : ℂ)
  have hfc : Integrable fc μ_v := Complex.ofRealCLM.integrable_comp hf
  have hbound := hCc fc hfc lam hlam
  have hlint : ∫⁻ x, ‖fc x‖ₑ ∂μ_v = ∫⁻ x, ‖f x‖ₑ ∂μ_v := by
    refine lintegral_congr fun x => ?_
    simp [fc, ← ofReal_norm]
  have hd_meas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * v * x))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hf_exp : Integrable (fun y : ℝ => f y * Real.exp (2 * v * y)) volume := by
    have hw := (integrable_withDensity_iff hd_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf
    refine hw.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hset : {x : ℝ | lam <
      |-f x + (2 * |v| * Real.exp (-2 * v * x)) *
        (if 0 < v then ∫ y in Iio x, f y * Real.exp (2 * v * y)
         else ∫ y in Ioi x, f y * Real.exp (2 * v * y))|} =
    {x : ℝ | lam <
      ‖-fc x + (2 * |v| * Real.exp (-2 * v * x)) •
        (if 0 < v then ∫ y in Iio x, Real.exp (2 * v * y) • fc y
         else ∫ y in Ioi x, Real.exp (2 * v * y) • fc y)‖} := by
    ext x
    simp only [mem_setOf_eq, fc]
    have hsmul_eq : (fun y : ℝ => Real.exp (2 * v * y) • (f y : ℂ)) =
        fun y : ℝ => ((f y * Real.exp (2 * v * y) : ℝ) : ℂ) := by
      ext y
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hsmul_eq]
    have hint_io : (∫ y in Iio x, ((f y * Real.exp (2 * v * y) : ℝ) : ℂ)) =
        ((∫ y in Iio x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hf_exp.integrableOn
    have hint_oi : (∫ y in Ioi x, ((f y * Real.exp (2 * v * y) : ℝ) : ℂ)) =
        ((∫ y in Ioi x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hf_exp.integrableOn
    by_cases hv0 : 0 < v
    · simp only [if_pos hv0, hint_io]
      have hval : -(f x : ℂ) + (2 * |v| * Real.exp (-2 * v * x)) •
            ((∫ y in Iio x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) =
          ((-f x + (2 * |v| * Real.exp (-2 * v * x)) *
            ∫ y in Iio x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) := by
        rw [Complex.real_smul]
        push_cast
        ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
    · simp only [if_neg hv0, hint_oi]
      have hval : -(f x : ℂ) + (2 * |v| * Real.exp (-2 * v * x)) •
            ((∫ y in Ioi x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) =
          ((-f x + (2 * |v| * Real.exp (-2 * v * x)) *
            ∫ y in Ioi x, f y * Real.exp (2 * v * y) : ℝ) : ℂ) := by
        rw [Complex.real_smul]
        push_cast
        ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
  rw [hset, ← hlint]
  exact hbound

/-! ## 4. Lévy `1/2`-Stable Subordinator Density `ψ_{1/2}` and Exact Closed-Form Variation `C_{1/2}` -/

/-- Lévy `1/2`-stable subordinator density
`ψ_{1/2}(s) = (1 / (2 √π)) s^{-3/2} exp(-1 / (4s))` for `s > 0`. -/
noncomputable def levyHalfDensity (s : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt Real.pi)) * s ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * s))

/-- Normalized error function `erf(u) = (2 / √π) ∫_{0..u} exp(-t²) dt`. -/
noncomputable def erfNormalized (u : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2)

theorem levyHalfDensity_pos {s : ℝ} (hs : 0 < s) : 0 < levyHalfDensity s := by
  unfold levyHalfDensity
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrpow : 0 < s ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hs _
  positivity

theorem levyHalfDensity_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ levyHalfDensity s :=
  (levyHalfDensity_pos hs).le

/-- Exact derivative `ψ_{1/2}'(s) = ((1 - 6s) / (4s²)) ψ_{1/2}(s)` for all `s > 0`, exhibiting
the unique interior critical point / sign change at `s_* = 1 / 6`. -/
theorem hasDerivAt_levyHalfDensity {s : ℝ} (hs : 0 < s) :
    HasDerivAt levyHalfDensity (((1 - 6 * s) / (4 * s ^ 2)) * levyHalfDensity s) s := by
  unfold levyHalfDensity
  have hpi_ne : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
  have hrpow : HasDerivAt (fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ) - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have harg : HasDerivAt (fun x : ℝ => -1 / (4 * x)) (1 / (4 * s ^ 2)) s := by
    have heq : (fun x : ℝ => -1 / (4 * x)) = fun x : ℝ => -(1 / 4 : ℝ) * x⁻¹ := by
      ext x; ring
    rw [heq]
    exact ((hasDerivAt_inv hs.ne').const_mul (-(1 / 4 : ℝ))).congr_deriv (by field_simp [hs.ne'])
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-1 / (4 * x)))
      (Real.exp (-1 / (4 * s)) * (1 / (4 * s ^ 2))) s := harg.exp
  have hprod := (hrpow.const_mul (1 / (2 * Real.sqrt Real.pi))).mul hexp
  refine hprod.congr_deriv ?_
  have hrpow_sub : s ^ (-(3 / 2 : ℝ) - 1) = s ^ (-(3 / 2 : ℝ)) * s⁻¹ := by
    rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]
  rw [hrpow_sub]
  field_simp [hs.ne', hpi_ne]
  ring

theorem deriv_levyHalfDensity {s : ℝ} (hs : 0 < s) :
    deriv levyHalfDensity s = ((1 - 6 * s) / (4 * s ^ 2)) * levyHalfDensity s :=
  (hasDerivAt_levyHalfDensity hs).deriv

theorem deriv_levyHalfDensity_sign {s : ℝ} (hs : 0 < s) :
    (s < 1 / 6 → 0 < deriv levyHalfDensity s) ∧
      (deriv levyHalfDensity (1 / 6) = 0) ∧
      (1 / 6 < s → deriv levyHalfDensity s < 0) := by
  have hpos := levyHalfDensity_pos hs
  have h4s2 : 0 < 4 * s ^ 2 := by positivity
  refine ⟨fun hlt => ?_, ?_, fun hgt => ?_⟩
  · rw [deriv_levyHalfDensity hs]
    exact mul_pos (div_pos (by linarith) h4s2) hpos
  · rw [deriv_levyHalfDensity (by norm_num : (0 : ℝ) < 1 / 6)]
    norm_num
  · rw [deriv_levyHalfDensity hs]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) h4s2) hpos

private lemma hasDerivAt_erfNormalized (u : ℝ) :
    HasDerivAt erfNormalized ((2 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)) u := by
  unfold erfNormalized
  have hcont : Continuous (fun t : ℝ => Real.exp (-t ^ 2)) := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u))
    hcont.continuousAt
  exact hd.const_mul (2 / Real.sqrt Real.pi)

private lemma tendsto_erfNormalized_atTop :
    Tendsto erfNormalized atTop (𝓝 1) := by
  have hgauss_int : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-1 * t ^ 2)) (Ioi 0) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
    simpa using h1
  have hgauss_val : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    have h1 := integral_gaussian_Ioi (1 : ℝ)
    simpa using h1
  have htend := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hgauss_int tendsto_id
  have hmul := htend.const_mul (2 / Real.sqrt Real.pi)
  rw [hgauss_val] at hmul
  have hcancel : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  rwa [hcancel] at hmul

/-- Explicit antiderivative `levyCdfAux` of `levyHalfDensity` on `[0, ∞)` (`-1` at `0`, `0` at `+∞`). -/
private noncomputable def levyCdfAux (s : ℝ) : ℝ :=
  if 0 < s then -erfNormalized (1 / (2 * Real.sqrt s)) else -1

private lemma hasDerivAt_inv_two_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ => 1 / (2 * Real.sqrt x)) (-(1 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ))) s := by
  have heq : (fun x : ℝ => 1 / (2 * Real.sqrt x)) =ᶠ[𝓝 s]
      fun x : ℝ => (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.out.le]
    ring
  have hd : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)))
      ((1 / 2 : ℝ) * (-(1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ) - 1))) s :=
    (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul (1 / 2 : ℝ)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
  ring

private lemma hasDerivAt_levyCdfAux {s : ℝ} (hs : 0 < s) :
    HasDerivAt levyCdfAux (levyHalfDensity s) s := by
  have hchain : HasDerivAt (erfNormalized ∘ fun x : ℝ => 1 / (2 * Real.sqrt x))
      (((2 / Real.sqrt Real.pi) * Real.exp (-(1 / (2 * Real.sqrt s)) ^ 2)) *
        (-(1 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)))) s :=
    HasDerivAt.comp s (h₂ := erfNormalized) (h := fun x : ℝ => 1 / (2 * Real.sqrt x))
      (hasDerivAt_erfNormalized (1 / (2 * Real.sqrt s))) (hasDerivAt_inv_two_sqrt hs)
  have hcomp := hchain.neg
  have hderiv_eq : -(((2 / Real.sqrt Real.pi) * Real.exp (-(1 / (2 * Real.sqrt s)) ^ 2)) *
      (-(1 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)))) = levyHalfDensity s := by
    have hsq : -(1 / (2 * Real.sqrt s)) ^ 2 = -1 / (4 * s) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hs.le]
      ring
    rw [hsq]
    unfold levyHalfDensity
    ring
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv hderiv_eq
  filter_upwards [Ioi_mem_nhds hs] with x hx
  unfold levyCdfAux
  rw [ite_eq_left_iff.mpr fun h => (h hx.out).elim]
  rfl

private lemma tendsto_inv_two_sqrt_nhdsGT_zero :
    Tendsto (fun s : ℝ => 1 / (2 * Real.sqrt s)) (𝓝[>] 0) atTop := by
  have hsqrt0 : Tendsto (fun s : ℝ => 2 * Real.sqrt s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (Real.continuous_sqrt.tendsto 0).const_mul 2
      rw [Real.sqrt_zero, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      rw [mem_Ioi]
      positivity
  exact (tendsto_inv_nhdsGT_zero.comp hsqrt0).congr fun s => by simp [one_div]

private lemma tendsto_inv_two_sqrt_atTop :
    Tendsto (fun s : ℝ => 1 / (2 * Real.sqrt s)) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun s : ℝ => 2 * Real.sqrt s) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) Real.tendsto_sqrt_atTop
  exact (tendsto_inv_atTop_zero.comp hsqrt_top).congr fun s => by simp [one_div]

private lemma tendsto_levyCdfAux_nhdsGT_zero :
    Tendsto levyCdfAux (𝓝[>] 0) (𝓝 (-1)) := by
  have heq : levyCdfAux =ᶠ[𝓝[>] 0] fun s : ℝ => -erfNormalized (1 / (2 * Real.sqrt s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    unfold levyCdfAux
    exact if_pos hs
  exact Tendsto.congr' heq.symm (tendsto_erfNormalized_atTop.comp tendsto_inv_two_sqrt_nhdsGT_zero).neg

private lemma continuousWithinAt_levyCdfAux_zero :
    ContinuousWithinAt levyCdfAux (Ici 0) 0 := by
  rw [ContinuousWithinAt, show levyCdfAux 0 = -1 by (unfold levyCdfAux; simp)]
  rw [tendsto_nhds]
  intro U hU hmem
  have hgt := (tendsto_nhds.mp tendsto_levyCdfAux_nhdsGT_zero) U hU hmem
  rw [mem_nhdsWithin_iff_eventually] at hgt ⊢
  filter_upwards [hgt] with s hs hs_ge
  rcases eq_or_lt_of_le (mem_Ici.mp hs_ge) with rfl | hs_pos
  · simpa [levyCdfAux] using hmem
  · exact hs hs_pos

private lemma tendsto_levyCdfAux_atTop :
    Tendsto levyCdfAux atTop (𝓝 0) := by
  have heq : levyCdfAux =ᶠ[atTop] fun s : ℝ => -erfNormalized (1 / (2 * Real.sqrt s)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    unfold levyCdfAux
    exact if_pos hs
  have herf0 : erfNormalized 0 = 0 := by unfold erfNormalized; simp
  have hcont0 : ContinuousAt erfNormalized 0 := (hasDerivAt_erfNormalized 0).continuousAt
  have ht := (hcont0.tendsto.comp tendsto_inv_two_sqrt_atTop).neg
  rw [herf0, neg_zero] at ht
  exact Tendsto.congr' heq.symm ht

/-- Integrability of `levyHalfDensity` on `(0, ∞)`. -/
theorem integrableOn_levyHalfDensity : IntegrableOn levyHalfDensity (Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonneg continuousWithinAt_levyCdfAux_zero
    (fun _ hs => hasDerivAt_levyCdfAux hs)
    (fun _ hs => levyHalfDensity_nonneg hs)
    tendsto_levyCdfAux_atTop

/-- **Unit Total Mass of the Lévy `1/2`-Stable Subordinator Density:**
`∫ s in Ioi (0 : ℝ), levyHalfDensity s = 1`. -/
theorem integral_levyHalfDensity_eq_one :
    ∫ s in Ioi (0 : ℝ), levyHalfDensity s = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg continuousWithinAt_levyCdfAux_zero
    (fun _ hs => hasDerivAt_levyCdfAux hs)
    (fun _ hs => levyHalfDensity_nonneg hs)
    tendsto_levyCdfAux_atTop
  have h0 : levyCdfAux 0 = -1 := by unfold levyCdfAux; simp
  linarith

private lemma mul_levyHalfDensity_eq {s : ℝ} (hs : 0 < s) :
    s * levyHalfDensity s =
      (1 / (2 * Real.sqrt Real.pi)) * (Real.sqrt s)⁻¹ * Real.exp (-1 / (4 * s)) := by
  unfold levyHalfDensity
  have hrpow : s * s ^ (-(3 / 2 : ℝ)) = (Real.sqrt s)⁻¹ := by
    have h1 : s * s ^ (-(3 / 2 : ℝ)) = s ^ (1 + -(3 / 2 : ℝ)) := by
      rw [Real.rpow_add hs, Real.rpow_one]
    rw [h1, show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  calc
    s * ((1 / (2 * Real.sqrt Real.pi)) * s ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * s)))
      = (1 / (2 * Real.sqrt Real.pi)) * (s * s ^ (-(3 / 2 : ℝ))) * Real.exp (-1 / (4 * s)) := by ring
    _ = (1 / (2 * Real.sqrt Real.pi)) * (Real.sqrt s)⁻¹ * Real.exp (-1 / (4 * s)) := by rw [hrpow]

private lemma tendsto_mul_levyHalfDensity_nhdsGT_zero :
    Tendsto (fun s : ℝ => s * levyHalfDensity s) (𝓝[>] 0) (𝓝 0) := by
  -- Substitute `w = 1 / (4 * s) → +∞`: `s * ψ_{1/2}(s) = (1 / √π) * √w * exp(-w)`
  have hw_top : Tendsto (fun s : ℝ => 1 / (4 * s)) (𝓝[>] 0) atTop := by
    have h4s : Tendsto (fun s : ℝ => 4 * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (continuous_id.tendsto (0 : ℝ)).const_mul 4 |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : 0 < s := hs
        rw [mem_Ioi]
        positivity
    exact (tendsto_inv_nhdsGT_zero.comp h4s).congr fun s => by simp [one_div]
  have hdec : Tendsto (fun w : ℝ => Real.sqrt w * Real.exp (-w)) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun w _ => by positivity)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun w hw => ?_)
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    rw [pow_one]
    have hsqrt_le : Real.sqrt w ≤ w := by
      have hsq : Real.sqrt w ^ 2 ≤ w ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        nlinarith
      nlinarith [Real.sqrt_nonneg w]
    exact mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
  have hcomp := (hdec.const_mul (1 / Real.sqrt Real.pi)).comp hw_top
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  rw [Function.comp_apply, mul_levyHalfDensity_eq hs']
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_w : Real.sqrt (1 / (4 * s)) = (1 / 2 : ℝ) * (Real.sqrt s)⁻¹ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num), hsqrt4]
    field_simp [(Real.sqrt_pos.mpr hs').ne']
  rw [hsqrt_w, show -(1 / (4 * s)) = -1 / (4 * s) by ring]
  ring

private lemma tendsto_mul_levyHalfDensity_atTop :
    Tendsto (fun s : ℝ => s * levyHalfDensity s) atTop (𝓝 0) := by
  have ht0 : Tendsto (fun s : ℝ => (1 / (2 * Real.sqrt Real.pi)) * (Real.sqrt s)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul
      (1 / (2 * Real.sqrt Real.pi))
  refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs =>
      mul_nonneg hs.le (levyHalfDensity_nonneg hs))
    (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs => ?_) ht0
  rw [mul_levyHalfDensity_eq hs]
  have hexp_le : Real.exp (-1 / (4 * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  exact mul_le_of_le_one_right (by positivity) hexp_le

private noncomputable def levyLowPrim (s : ℝ) : ℝ :=
  if 0 < s then s * levyHalfDensity s - levyCdfAux s else 1

private noncomputable def levyHighPrim (s : ℝ) : ℝ :=
  -(s * levyHalfDensity s) + levyCdfAux s

private lemma hasDerivAt_levyLowPrim {s : ℝ} (hs : 0 < s) :
    HasDerivAt levyLowPrim (s * deriv levyHalfDensity s) s := by
  have heq : levyLowPrim =ᶠ[𝓝 s] fun x : ℝ => x * levyHalfDensity x - levyCdfAux x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    unfold levyLowPrim
    exact if_pos hx
  have hd_prod : HasDerivAt (fun x : ℝ => x * levyHalfDensity x)
      (1 * levyHalfDensity s + s * deriv levyHalfDensity s) s := by
    rw [deriv_levyHalfDensity hs]
    exact (hasDerivAt_id s).mul (hasDerivAt_levyHalfDensity hs)
  have hd := hd_prod.sub (hasDerivAt_levyCdfAux hs)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

private lemma hasDerivAt_levyHighPrim {s : ℝ} (hs : 0 < s) :
    HasDerivAt levyHighPrim (-s * deriv levyHalfDensity s) s := by
  have hd_prod : HasDerivAt (fun x : ℝ => x * levyHalfDensity x)
      (1 * levyHalfDensity s + s * deriv levyHalfDensity s) s := by
    rw [deriv_levyHalfDensity hs]
    exact (hasDerivAt_id s).mul (hasDerivAt_levyHalfDensity hs)
  have hd := hd_prod.neg.add (hasDerivAt_levyCdfAux hs)
  exact hd.congr_deriv (by ring)

private lemma continuousOn_levyLowPrim : ContinuousOn levyLowPrim (Icc 0 (1 / 6)) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · -- Right-continuity at `s = 0`
    have htend : Tendsto levyLowPrim (𝓝[>] 0) (𝓝 1) := by
      have heq : levyLowPrim =ᶠ[𝓝[>] 0] fun x : ℝ => x * levyHalfDensity x - levyCdfAux x := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        unfold levyLowPrim
        exact if_pos hx
      have ht := tendsto_mul_levyHalfDensity_nhdsGT_zero.sub tendsto_levyCdfAux_nhdsGT_zero
      rw [show (0 : ℝ) - (-1) = 1 by norm_num] at ht
      exact Tendsto.congr' heq.symm ht
    rw [ContinuousWithinAt, show levyLowPrim 0 = 1 by (unfold levyLowPrim; simp)]
    rw [tendsto_nhds]
    intro U hU hmem
    have hgt := (tendsto_nhds.mp htend) U hU hmem
    rw [mem_nhdsWithin_iff_eventually] at hgt ⊢
    filter_upwards [hgt] with x hx hx_cc
    rcases eq_or_lt_of_le hx_cc.1 with rfl | hx_pos
    · simpa [levyLowPrim] using hmem
    · exact hx hx_pos
  · exact (hasDerivAt_levyLowPrim hs_pos).continuousAt.continuousWithinAt

private lemma levy_sixth_eval :
    (1 / 6 : ℝ) * levyHalfDensity (1 / 6) =
        (1 / 2 : ℝ) * Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) ∧
      levyCdfAux (1 / 6) = -erfNormalized (Real.sqrt (3 / 2)) := by
  have h16 : (0 : ℝ) < 1 / 6 := by norm_num
  have harg_erf : 1 / (2 * Real.sqrt (1 / 6 : ℝ)) = Real.sqrt (3 / 2) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h6 : (6 : ℝ) = 4 * (3 / 2 : ℝ) := by norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt6 : Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
      rw [h6, Real.sqrt_mul (by norm_num), hsqrt4]
    have hne : Real.sqrt 6 ≠ 0 := by positivity
    field_simp [hne]
    linarith [hsqrt6]
  refine ⟨?_, ?_⟩
  · rw [mul_levyHalfDensity_eq h16]
    have hexp : (-1 : ℝ) / (4 * (1 / 6 : ℝ)) = -3 / 2 := by norm_num
    have hrad : (1 / (2 * Real.sqrt Real.pi)) * (Real.sqrt (1 / 6 : ℝ))⁻¹ =
        (1 / 2 : ℝ) * Real.sqrt (6 / Real.pi) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6)]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hs6 : Real.sqrt 6 ≠ 0 := by positivity
      field_simp [hpi, hs6]
    rw [hexp, hrad]
  · unfold levyCdfAux
    rw [if_pos h16, harg_erf]

private lemma continuousOn_levyHalfDensity : ContinuousOn levyHalfDensity (Ioi 0) :=
  fun _ hs => (hasDerivAt_levyHalfDensity hs).continuousAt.continuousWithinAt

private lemma continuousOn_deriv_levyHalfDensity :
    ContinuousOn (deriv levyHalfDensity) (Ioi 0) := by
  have heq_on : EqOn (deriv levyHalfDensity)
      (fun s : ℝ => ((1 - 6 * s) / (4 * s ^ 2)) * levyHalfDensity s) (Ioi 0) :=
    fun _ hs => deriv_levyHalfDensity hs
  refine ContinuousOn.congr ?_ heq_on
  refine ContinuousOn.mul ?_ continuousOn_levyHalfDensity
  refine ContinuousOn.div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    (continuousOn_const.mul (continuousOn_id.pow 2))
    (fun s hs => ?_)
  have hs_pos : 0 < s := hs
  change 4 * s ^ 2 ≠ 0
  exact (by positivity : 0 < 4 * s ^ 2).ne'

/-- Finite-interval integration by parts on `[ε, M]` (`0 < ε < 1 / 6 < M`) for `s |ψ_{1/2}'(s)|`. -/
theorem subordinated_poisson_variation_ibp_interval {eps M : ℝ}
    (heps : 0 < eps) (heps6 : eps < 1 / 6) (hM : 1 / 6 < M) :
    ∫ s in eps..M, s * |deriv levyHalfDensity s| =
      Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) + 2 * erfNormalized (Real.sqrt (3 / 2)) -
        (eps * levyHalfDensity eps + erfNormalized (1 / (2 * Real.sqrt eps))) -
        (M * levyHalfDensity M + erfNormalized (1 / (2 * Real.sqrt M))) := by
  have hsub_Ioi : Icc eps M ⊆ Ioi 0 := fun s hs => heps.trans_le hs.1
  have hcont_abs : ContinuousOn (fun s : ℝ => s * |deriv levyHalfDensity s|) (Icc eps M) :=
    continuousOn_id.mul ((continuousOn_deriv_levyHalfDensity.mono hsub_Ioi).abs)
  have hint_a : IntervalIntegrable (fun s : ℝ => s * |deriv levyHalfDensity s|) volume eps (1 / 6) :=
    (hcont_abs.mono (Icc_subset_Icc_right hM.le)).intervalIntegrable_of_Icc heps6.le
  have hint_b : IntervalIntegrable (fun s : ℝ => s * |deriv levyHalfDensity s|) volume (1 / 6) M :=
    (hcont_abs.mono (Icc_subset_Icc_left heps6.le)).intervalIntegrable_of_Icc hM.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_a hint_b]
  have hpart_a : ∫ s in eps..(1 / 6 : ℝ), s * |deriv levyHalfDensity s| =
      levyLowPrim (1 / 6) - levyLowPrim eps := by
    have hcongr : EqOn (fun s : ℝ => s * |deriv levyHalfDensity s|)
        (fun s : ℝ => s * deriv levyHalfDensity s) (uIcc eps (1 / 6)) := by
      intro s hs
      dsimp only
      rw [uIcc_of_le heps6.le] at hs
      have hs_pos : 0 < s := heps.trans_le hs.1
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rw [(deriv_levyHalfDensity_sign hs_pos).2.1]; simp
      · rw [abs_of_pos ((deriv_levyHalfDensity_sign hs_pos).1 hlt)]
    rw [intervalIntegral.integral_congr hcongr]
    have hint_low : IntervalIntegrable (fun s : ℝ => s * deriv levyHalfDensity s) volume eps (1 / 6) :=
      hint_a.congr (fun x hx => by
        rw [uIoc_of_le heps6.le] at hx
        exact hcongr (by rw [uIcc_of_le heps6.le]; exact ⟨hx.1.le, hx.2⟩))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [uIcc_of_le heps6.le] at hs
        exact hasDerivAt_levyLowPrim (heps.trans_le hs.1))
      hint_low
  have hpart_b : ∫ s in (1 / 6 : ℝ)..M, s * |deriv levyHalfDensity s| =
      levyHighPrim M - levyHighPrim (1 / 6) := by
    have hcongr : EqOn (fun s : ℝ => s * |deriv levyHalfDensity s|)
        (fun s : ℝ => -s * deriv levyHalfDensity s) (uIcc (1 / 6) M) := by
      intro s hs
      dsimp only
      rw [uIcc_of_le hM.le] at hs
      have hs_pos : 0 < s := by linarith [hs.1]
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [(deriv_levyHalfDensity_sign (by norm_num : (0 : ℝ) < 1 / 6)).2.1]; simp
      · rw [abs_of_neg ((deriv_levyHalfDensity_sign hs_pos).2.2 hgt)]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hint_high : IntervalIntegrable (fun s : ℝ => -s * deriv levyHalfDensity s) volume (1 / 6) M :=
      hint_b.congr (fun x hx => by
        rw [uIoc_of_le hM.le] at hx
        exact hcongr (by rw [uIcc_of_le hM.le]; exact ⟨hx.1.le, hx.2⟩))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [uIcc_of_le hM.le] at hs
        exact hasDerivAt_levyHighPrim (by linarith [hs.1]))
      hint_high
  rw [hpart_a, hpart_b]
  obtain ⟨h16_d, h16_cdf⟩ := levy_sixth_eval
  have hM_pos : 0 < M := by linarith
  unfold levyLowPrim levyHighPrim
  rw [if_pos (by norm_num : (0 : ℝ) < 1 / 6), if_pos heps, h16_d, h16_cdf]
  unfold levyCdfAux
  rw [if_pos heps, if_pos hM_pos]
  ring

/-- Global integrability of `s ↦ s * |deriv levyHalfDensity s|` on `(0, ∞)`. -/
theorem integrableOn_mul_abs_deriv_levyHalfDensity :
    IntegrableOn (fun s : ℝ => s * |deriv levyHalfDensity s|) (Ioi 0) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (1 / 6) ∪ Ioi (1 / 6) :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 6)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hint_low : IntegrableOn (fun s : ℝ => s * deriv levyHalfDensity s) (Ioc 0 (1 / 6)) volume :=
      intervalIntegral.integrableOn_deriv_of_nonneg continuousOn_levyLowPrim
        (fun s hs => hasDerivAt_levyLowPrim hs.1)
        (fun s hs => mul_nonneg hs.1.le ((deriv_levyHalfDensity_sign hs.1).1 hs.2).le)
    refine hint_low.congr_fun (fun s hs => ?_) measurableSet_Ioc
    dsimp only
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [(deriv_levyHalfDensity_sign (by norm_num : (0 : ℝ) < 1 / 6)).2.1]; simp
    · rw [abs_of_pos ((deriv_levyHalfDensity_sign hs.1).1 hlt)]
  · have hcont_high : ContinuousWithinAt levyHighPrim (Ici (1 / 6)) (1 / 6) :=
      (hasDerivAt_levyHighPrim (by norm_num : (0 : ℝ) < 1 / 6)).continuousAt.continuousWithinAt
    have htend_high : Tendsto levyHighPrim atTop (𝓝 0) := by
      have heq : levyHighPrim = fun s : ℝ => -(s * levyHalfDensity s) + levyCdfAux s := by
        ext s; unfold levyHighPrim; ring
      rw [heq]
      simpa using tendsto_mul_levyHalfDensity_atTop.neg.add tendsto_levyCdfAux_atTop
    have hint_high : IntegrableOn (fun s : ℝ => -s * deriv levyHalfDensity s) (Ioi (1 / 6)) volume :=
      integrableOn_Ioi_deriv_of_nonneg hcont_high
        (fun s hs => hasDerivAt_levyHighPrim (by linarith [mem_Ioi.mp hs]))
        (fun s hs => by
          have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
          have hd_neg := (deriv_levyHalfDensity_sign hs_pos).2.2 hs
          nlinarith)
        htend_high
    refine hint_high.congr_fun (fun s hs => ?_) measurableSet_Ioi
    dsimp only
    have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
    rw [abs_of_neg ((deriv_levyHalfDensity_sign hs_pos).2.2 hs)]
    ring

/-- **Exact Closed-Form Value of `C_{1/2} = ∫_{s > 0} s |ψ_{1/2}'(s)| ds`:**
Gives both the compact Gaussian error-integral form and the complementary-error (`erfc`) form
`1 - (4 / √π) ∫_{u > √(3/2)} exp(-u²) du + √(6 / π) exp(-3 / 2)`. -/
theorem subordinated_poisson_variation_closed_form :
    ∫ s in Ioi (0 : ℝ), s * |deriv levyHalfDensity s| =
        Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) +
          (4 / Real.sqrt Real.pi) * (∫ u in (0 : ℝ)..Real.sqrt (3 / 2), Real.exp (-u ^ 2)) - 1 ∧
      ∫ s in Ioi (0 : ℝ), s * |deriv levyHalfDensity s| =
        1 - (4 / Real.sqrt Real.pi) * (∫ u in Ioi (Real.sqrt (3 / 2)), Real.exp (-u ^ 2)) +
          Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (1 / 6) ∪ Ioi (1 / 6) :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 6)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 6)) (Ioi (1 / 6)) :=
    disjoint_iff_inf_le.mpr fun s hs => not_lt.mpr hs.1.2 hs.2
  have hint := integrableOn_mul_abs_deriv_levyHalfDensity
  have hval1 : ∫ s in Ioi (0 : ℝ), s * |deriv levyHalfDensity s| =
      Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) +
        (4 / Real.sqrt Real.pi) * (∫ u in (0 : ℝ)..Real.sqrt (3 / 2), Real.exp (-u ^ 2)) - 1 := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self)
        (hint.mono_set (Ioi_subset_Ioi (by norm_num)))]
    -- First piece `Ioc 0 (1 / 6)`
    have hp1 : ∫ s in Ioc (0 : ℝ) (1 / 6), s * |deriv levyHalfDensity s| =
        levyLowPrim (1 / 6) - levyLowPrim 0 := by
      have hcongr : EqOn (fun s : ℝ => s * |deriv levyHalfDensity s|)
          (fun s : ℝ => s * deriv levyHalfDensity s) (Ioc 0 (1 / 6)) := by
        intro s hs
        dsimp only
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [(deriv_levyHalfDensity_sign (by norm_num : (0 : ℝ) < 1 / 6)).2.1]; simp
        · rw [abs_of_pos ((deriv_levyHalfDensity_sign hs.1).1 hlt)]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have hint_iv : IntervalIntegrable (fun s : ℝ => s * deriv levyHalfDensity s) volume 0 (1 / 6) :=
        intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := levyLowPrim)
          (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 6)]; exact continuousOn_levyLowPrim)
          (fun s hs => by
            rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hs
            exact hasDerivAt_levyLowPrim hs.1)
          (fun s hs => by
            rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hs
            exact mul_nonneg hs.1.le ((deriv_levyHalfDensity_sign hs.1).1 hs.2).le)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
        continuousOn_levyLowPrim (fun s hs => hasDerivAt_levyLowPrim hs.1) hint_iv
    -- Second piece `Ioi (1 / 6)`
    have hp2 : ∫ s in Ioi (1 / 6 : ℝ), s * |deriv levyHalfDensity s| =
        0 - levyHighPrim (1 / 6) := by
      have hcongr : EqOn (fun s : ℝ => s * |deriv levyHalfDensity s|)
          (fun s : ℝ => -s * deriv levyHalfDensity s) (Ioi (1 / 6)) := by
        intro s hs
        dsimp only
        have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
        rw [abs_of_neg ((deriv_levyHalfDensity_sign hs_pos).2.2 hs)]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      have hcont_high : ContinuousWithinAt levyHighPrim (Ici (1 / 6)) (1 / 6) :=
        (hasDerivAt_levyHighPrim (by norm_num : (0 : ℝ) < 1 / 6)).continuousAt.continuousWithinAt
      have htend_high : Tendsto levyHighPrim atTop (𝓝 0) := by
        have heq : levyHighPrim = fun s : ℝ => -(s * levyHalfDensity s) + levyCdfAux s := by
          ext s; unfold levyHighPrim; ring
        rw [heq]
        simpa using tendsto_mul_levyHalfDensity_atTop.neg.add tendsto_levyCdfAux_atTop
      exact integral_Ioi_of_hasDerivAt_of_nonneg hcont_high
        (fun s hs => hasDerivAt_levyHighPrim (by linarith [mem_Ioi.mp hs]))
        (fun s hs => by
          have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
          have hd_neg := (deriv_levyHalfDensity_sign hs_pos).2.2 hs
          nlinarith)
        htend_high
    rw [hp1, hp2]
    obtain ⟨h16_d, h16_cdf⟩ := levy_sixth_eval
    unfold levyLowPrim levyHighPrim
    rw [if_pos (by norm_num : (0 : ℝ) < 1 / 6), if_neg (lt_irrefl (0 : ℝ)), h16_d, h16_cdf]
    unfold erfNormalized
    ring
  refine ⟨hval1, ?_⟩
  rw [hval1]
  -- Relate `∫_{0..√(3/2)} exp(-u²)` and `∫_{Ioi √(3/2)} exp(-u²)` via `integral_gaussian_Ioi 1`
  set u₀ := Real.sqrt (3 / 2)
  have hu₀_pos : 0 ≤ u₀ := Real.sqrt_nonneg _
  have hgauss_int : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2)) (Ioi 0) volume := by
    simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn (s := Ioi 0)
  have hgauss_tot : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi (1 : ℝ)
  have hsplit_u : Ioi (0 : ℝ) = Ioc 0 u₀ ∪ Ioi u₀ := (Ioc_union_Ioi_eq_Ioi hu₀_pos).symm
  have hdisj_u : Disjoint (Ioc 0 u₀) (Ioi u₀) :=
    disjoint_iff_inf_le.mpr fun u hu => not_lt.mpr hu.1.2 hu.2
  rw [hsplit_u, setIntegral_union hdisj_u measurableSet_Ioi
      (hgauss_int.mono_set Ioc_subset_Ioi_self)
      (hgauss_int.mono_set (Ioi_subset_Ioi hu₀_pos)),
      ← intervalIntegral.integral_of_le hu₀_pos] at hgauss_tot
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4pi : (4 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 2 := by field_simp [hpi_ne]; ring
  have hlin : (4 / Real.sqrt Real.pi) * (∫ u in (0 : ℝ)..u₀, Real.exp (-u ^ 2)) +
      (4 / Real.sqrt Real.pi) * (∫ u in Ioi u₀, Real.exp (-u ^ 2)) = 2 := by
    rw [← mul_add, hgauss_tot, h4pi]
  linarith

/-! ## 5. Certified Rational Enclosure `1141831 / 1000000 < C_{1/2} < 1141832 / 1000000` -/

/-- Recursive Kummer coefficients `c_0 = 1`, `c_{k + 1} = (2 / (2 k + 3)) c_k` (`= 2^k / (2k + 1)!!`). -/
private noncomputable def kummerCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 / (2 * (k : ℝ) + 3)) * kummerCoeff k

private lemma kummerCoeff_pos (k : ℕ) : 0 < kummerCoeff k := by
  induction k with
  | zero => simp [kummerCoeff]
  | succ k ih =>
    simp only [kummerCoeff]
    positivity

private lemma hasDerivAt_kummerPoly (K : ℕ) (u : ℝ) :
    HasDerivAt
      (fun x : ℝ => Real.exp (-x ^ 2) * ∑ k ∈ Finset.range (K + 1), kummerCoeff k * x ^ (2 * k + 1))
      (Real.exp (-u ^ 2) * (1 - 2 * kummerCoeff K * u ^ (2 * K + 2))) u := by
  have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-u ^ 2) * (-2 * u)) u := by
    have hneg : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * u ^ (2 - 1))) u :=
      (hasDerivAt_pow 2 u).neg
    exact hneg.exp.congr_deriv (by ring)
  induction K with
  | zero =>
    have heq : (fun x : ℝ =>
        Real.exp (-x ^ 2) * ∑ k ∈ Finset.range 1, kummerCoeff k * x ^ (2 * k + 1)) =
        fun x : ℝ => Real.exp (-x ^ 2) * x := by
      ext x
      simp [kummerCoeff]
    rw [heq]
    exact (hd_exp.mul (hasDerivAt_id u)).congr_deriv (by simp [kummerCoeff]; ring)
  | succ K ih =>
    have hsplit : (fun x : ℝ =>
        Real.exp (-x ^ 2) * ∑ k ∈ Finset.range (K + 2), kummerCoeff k * x ^ (2 * k + 1)) =
      fun x : ℝ =>
        (Real.exp (-x ^ 2) * ∑ k ∈ Finset.range (K + 1), kummerCoeff k * x ^ (2 * k + 1)) +
          Real.exp (-x ^ 2) * (kummerCoeff (K + 1) * x ^ (2 * K + 3)) := by
      ext x
      rw [Finset.sum_range_succ, mul_add]
      ring_nf
    rw [hsplit]
    have hd_term : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2) * (kummerCoeff (K + 1) * x ^ (2 * K + 3)))
        (Real.exp (-u ^ 2) * (-2 * u) * (kummerCoeff (K + 1) * u ^ (2 * K + 3)) +
          Real.exp (-u ^ 2) * (kummerCoeff (K + 1) * (((2 * K + 3 : ℕ) : ℝ) * u ^ (2 * K + 3 - 1)))) u :=
      hd_exp.mul ((hasDerivAt_pow (2 * K + 3) u).const_mul (kummerCoeff (K + 1)))
    refine (ih.add hd_term).congr_deriv ?_
    have hsub_idx : 2 * K + 3 - 1 = 2 * K + 2 := by omega
    rw [hsub_idx]
    have hrec : kummerCoeff (K + 1) * ((2 * K + 3 : ℕ) : ℝ) = 2 * kummerCoeff K := by
      simp only [kummerCoeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hne : (2 * (K : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hne]
    have hpow1 : u * u ^ (2 * K + 3) = u ^ (2 * (K + 1) + 2) := by
      rw [show 2 * K + 3 = (2 * K + 2) + 1 by omega,
          show 2 * (K + 1) + 2 = (2 * K + 2) + 2 by omega, pow_add, pow_add]
      ring
    symm
    calc
      Real.exp (-u ^ 2) * (1 - 2 * kummerCoeff (K + 1) * u ^ (2 * (K + 1) + 2))
        = Real.exp (-u ^ 2) * (1 - 2 * kummerCoeff K * u ^ (2 * K + 2)) +
            Real.exp (-u ^ 2) * (2 * kummerCoeff K * u ^ (2 * K + 2) -
              2 * kummerCoeff (K + 1) * (u * u ^ (2 * K + 3))) := by rw [hpow1]; ring
      _ = Real.exp (-u ^ 2) * (1 - 2 * kummerCoeff K * u ^ (2 * K + 2)) +
            (Real.exp (-u ^ 2) * (-2 * u) * (kummerCoeff (K + 1) * u ^ (2 * K + 3)) +
              Real.exp (-u ^ 2) * (kummerCoeff (K + 1) * (((2 * K + 3 : ℕ) : ℝ) * u ^ (2 * K + 2)))) := by
            rw [← hrec]; ring

/-- **Certified Six-Decimal Rational Bracket for `C_{1/2}`:**
`1141831 / 1000000 < ∫_{s > 0} s |ψ_{1/2}'(s)| ds < 1141832 / 1000000`
(`C_{1/2} = 1.141831626...`). Proved via the degree-`12` Kummer polynomial identity,
`Real.exp_one_gt_d9`/`lt_d9`, and `Real.pi_gt_d20`/`lt_d20` (`zero native_decide`). -/
theorem subordinated_poisson_variation_bounds :
    (1141831 : ℝ) / 1000000 < ∫ s in Ioi (0 : ℝ), s * |deriv levyHalfDensity s| ∧
      ∫ s in Ioi (0 : ℝ), s * |deriv levyHalfDensity s| < (1141832 : ℝ) / 1000000 := by
  rw [subordinated_poisson_variation_closed_form.1]
  set u₀ := Real.sqrt (3 / 2)
  have hu₀_nn : 0 ≤ u₀ := Real.sqrt_nonneg _
  have hu₀_sq : u₀ ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  -- Apply Kummer telescoping identity at `K = 12` on `[0, u₀]`
  let P₁₂ : ℝ → ℝ := fun x =>
    Real.exp (-x ^ 2) * ∑ k ∈ Finset.range 13, kummerCoeff k * x ^ (2 * k + 1)
  let P₁₂' : ℝ → ℝ := fun x => Real.exp (-x ^ 2) * (1 - 2 * kummerCoeff 12 * x ^ 26)
  have hP_deriv : ∀ x ∈ uIcc 0 u₀, HasDerivAt P₁₂ (P₁₂' x) x :=
    fun x _ => hasDerivAt_kummerPoly 12 x
  have hP'_cont : Continuous P₁₂' := by dsimp [P₁₂']; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
    (hP'_cont.intervalIntegrable 0 u₀)
  have hP0 : P₁₂ 0 = 0 := by
    dsimp [P₁₂]
    simp
  have hP_u0 : P₁₂ u₀ = Real.exp (-3 / 2) * u₀ *
      ∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k := by
    dsimp [P₁₂]
    have hexp_u0 : Real.exp (-u₀ ^ 2) = Real.exp (-3 / 2) := by
      rw [hu₀_sq]
      norm_num
    have hsum : (∑ k ∈ Finset.range 13, kummerCoeff k * u₀ ^ (2 * k + 1)) =
        u₀ * ∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, pow_mul, hu₀_sq]
      ring
    rw [hexp_u0, hsum]
    ring
  have hint_g : IntervalIntegrable (fun x : ℝ => Real.exp (-x ^ 2)) volume 0 u₀ :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2)).intervalIntegrable 0 u₀
  have hint_r : IntervalIntegrable
      (fun x : ℝ => 2 * kummerCoeff 12 * (x ^ 26 * Real.exp (-x ^ 2))) volume 0 u₀ :=
    (by fun_prop : Continuous fun x : ℝ => 2 * kummerCoeff 12 * (x ^ 26 * Real.exp (-x ^ 2))).intervalIntegrable 0 u₀
  have hsplit_int : ∫ x in (0 : ℝ)..u₀, P₁₂' x =
      (∫ x in (0 : ℝ)..u₀, Real.exp (-x ^ 2)) -
        2 * kummerCoeff 12 * ∫ x in (0 : ℝ)..u₀, x ^ 26 * Real.exp (-x ^ 2) := by
    have heq : P₁₂' = fun x : ℝ =>
        Real.exp (-x ^ 2) - 2 * kummerCoeff 12 * (x ^ 26 * Real.exp (-x ^ 2)) := by
      ext x; dsimp [P₁₂']; ring
    rw [heq, intervalIntegral.integral_sub hint_g hint_r, intervalIntegral.integral_const_mul]
  rw [hP0, sub_zero, hP_u0, hsplit_int] at hftc
  -- Remainder `R₁₂ := ∫_{0..u₀} x^26 exp(-x²)` satisfies `0 ≤ R₁₂ ≤ u₀^27 / 27`
  set R₁₂ := ∫ x in (0 : ℝ)..u₀, x ^ 26 * Real.exp (-x ^ 2)
  have hR_lo : 0 ≤ R₁₂ :=
    intervalIntegral.integral_nonneg hu₀_nn fun x hx => by positivity
  have hR_hi : R₁₂ ≤ u₀ ^ 27 / 27 := by
    have hpow_int : IntervalIntegrable (fun x : ℝ => x ^ 26) volume 0 u₀ :=
      (continuous_pow 26).intervalIntegrable 0 u₀
    have hmono : R₁₂ ≤ ∫ x in (0 : ℝ)..u₀, x ^ 26 := by
      refine intervalIntegral.integral_mono_on hu₀_nn
        ((by fun_prop : Continuous fun x : ℝ => x ^ 26 * Real.exp (-x ^ 2)).intervalIntegrable 0 u₀)
        hpow_int fun x hx => ?_
      have hexp1 : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_of_le_one_right (pow_nonneg hx.1 26) hexp1
    have hpow_val : ∫ x in (0 : ℝ)..u₀, x ^ 26 = u₀ ^ 27 / 27 := by
      have hd : ∀ x ∈ uIcc 0 u₀, HasDerivAt (fun y : ℝ => y ^ 27 / 27) (x ^ 26) x := by
        intro x _
        convert (hasDerivAt_pow 27 x).div_const (27 : ℝ) using 1
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hpow_int]
      norm_num
    exact hmono.trans_eq hpow_val
  -- Rewrite the main expression in terms of `S₁₂ := 1 + 2 * ∑_{k=0}^{12} c_k (3/2)^k`
  set S₁₂ : ℝ := 1 + 2 * ∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k
  have h4u0 : (4 / Real.sqrt Real.pi) * u₀ = 2 * Real.sqrt (6 / Real.pi) := by
    dsimp [u₀]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6)]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h6]
    field_simp [hpi, hs2]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hexpr : Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) +
      (4 / Real.sqrt Real.pi) * (∫ u in (0 : ℝ)..u₀, Real.exp (-u ^ 2)) - 1 =
      Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) * S₁₂ - 1 +
        (8 / Real.sqrt Real.pi) * kummerCoeff 12 * R₁₂ := by
    have h_int : ∫ u in (0 : ℝ)..u₀, Real.exp (-u ^ 2) =
        Real.exp (-3 / 2) * u₀ * (∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k) +
          2 * kummerCoeff 12 * R₁₂ := by linarith [hftc]
    rw [h_int, mul_add]
    have h1 : (4 / Real.sqrt Real.pi) *
        (Real.exp (-3 / 2) * u₀ * ∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k) =
        Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) *
          (2 * ∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k) := by
      calc
        (4 / Real.sqrt Real.pi) *
            (Real.exp (-3 / 2) * u₀ * ∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k)
          = ((4 / Real.sqrt Real.pi) * u₀) * Real.exp (-3 / 2) *
              ∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k := by ring
        _ = Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) *
              (2 * ∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k) := by rw [h4u0]; ring
    rw [h1]
    dsimp [S₁₂]
    ring
  rw [hexpr]
  -- Express `√(6 / π) * exp(-3 / 2) = √(6 / (π * (exp 1)^3))`
  have hmain_factor : Real.sqrt (6 / Real.pi) * Real.exp (-3 / 2) =
      Real.sqrt (6 / (Real.pi * Real.exp 1 ^ 3)) := by
    have hexp_sq : (Real.exp (-3 / 2)) ^ 2 = (Real.exp 1 ^ 3)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      norm_num
    rw [← Real.sqrt_sq (Real.exp_pos (-3 / 2)).le, ← Real.sqrt_mul (by positivity), hexp_sq]
    congr 1
    field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
  rw [hmain_factor]
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := by linarith [Real.pi_lt_d20]
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hc12_pos : 0 < kummerCoeff 12 := kummerCoeff_pos 12
  have hS12_pos : 0 < S₁₂ := by
    dsimp [S₁₂]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 13, kummerCoeff k * (3 / 2 : ℝ) ^ k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (kummerCoeff_pos k).le (by positivity)
    linarith
  constructor
  · -- Lower bound: `2.141831 < √(6 / (π e³)) * S₁₂`, and remainder is `≥ 0`
    have hrem_nn : 0 ≤ (8 / Real.sqrt Real.pi) * kummerCoeff 12 * R₁₂ := by positivity
    suffices hlo : (2141831 : ℝ) / 1000000 <
        Real.sqrt (6 / (Real.pi * Real.exp 1 ^ 3)) * S₁₂ by linarith
    have hdenom_lt : Real.pi * Real.exp 1 ^ 3 < (3.1415926536 : ℝ) * (2.7182818286 : ℝ) ^ 3 := by
      have he3 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
      exact mul_lt_mul'' hpi_hi he3 Real.pi_pos.le (by positivity)
    have hsq_gt : ((2141831 : ℝ) / 1000000) ^ 2 <
        (6 / ((3.1415926536 : ℝ) * (2.7182818286 : ℝ) ^ 3)) * S₁₂ ^ 2 := by
      dsimp [S₁₂]
      norm_num [Finset.sum_range_succ, kummerCoeff]
    have hfrac_gt : 6 / ((3.1415926536 : ℝ) * (2.7182818286 : ℝ) ^ 3) <
        6 / (Real.pi * Real.exp 1 ^ 3) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hdenom_lt
    have hprod_sq : ((2141831 : ℝ) / 1000000) ^ 2 <
        (Real.sqrt (6 / (Real.pi * Real.exp 1 ^ 3)) * S₁₂) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq_gt.trans (mul_lt_mul_of_pos_right hfrac_gt (pow_pos hS12_pos 2))
    nlinarith [mul_pos (Real.sqrt_pos.mpr (by positivity : 0 < 6 / (Real.pi * Real.exp 1 ^ 3))) hS12_pos]
  · -- Upper bound: bound main term + remainder `≤ √(6 / π) * 4 * c_12 * (3/2)^13 / 27`
    have hu27 : u₀ ^ 27 = (3 / 2 : ℝ) ^ 13 * u₀ := by
      rw [show (27 : ℕ) = 2 * 13 + 1 by norm_num, pow_succ, pow_mul, hu₀_sq]
    have hrem_le : (8 / Real.sqrt Real.pi) * kummerCoeff 12 * R₁₂ ≤
        Real.sqrt (6 / Real.pi) * (4 * kummerCoeff 12 * (3 / 2 : ℝ) ^ 13 / 27) := by
      calc
        (8 / Real.sqrt Real.pi) * kummerCoeff 12 * R₁₂
          ≤ (8 / Real.sqrt Real.pi) * kummerCoeff 12 * (u₀ ^ 27 / 27) :=
            mul_le_mul_of_nonneg_left hR_hi (by positivity)
        _ = (2 * ((4 / Real.sqrt Real.pi) * u₀)) * (kummerCoeff 12 * (3 / 2 : ℝ) ^ 13 / 27) := by
            rw [hu27]; ring
        _ = Real.sqrt (6 / Real.pi) * (4 * kummerCoeff 12 * (3 / 2 : ℝ) ^ 13 / 27) := by
            rw [h4u0]; ring
    have hdenom_gt : (3.1415926535 : ℝ) * (2.7182818283 : ℝ) ^ 3 < Real.pi * Real.exp 1 ^ 3 :=
      mul_lt_mul'' hpi_lo (pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num))
        (by norm_num) (by norm_num)
    have hmain_hi : Real.sqrt (6 / (Real.pi * Real.exp 1 ^ 3)) * S₁₂ <
        (2141831630 : ℝ) / 1000000000 := by
      have hfrac_lt : 6 / (Real.pi * Real.exp 1 ^ 3) <
          6 / ((3.1415926535 : ℝ) * (2.7182818283 : ℝ) ^ 3) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hdenom_gt
      have hsq_lt : (6 / ((3.1415926535 : ℝ) * (2.7182818283 : ℝ) ^ 3)) * S₁₂ ^ 2 <
          ((2141831630 : ℝ) / 1000000000) ^ 2 := by
        dsimp [S₁₂]
        norm_num [Finset.sum_range_succ, kummerCoeff]
      have hprod_sq : (Real.sqrt (6 / (Real.pi * Real.exp 1 ^ 3)) * S₁₂) ^ 2 <
          ((2141831630 : ℝ) / 1000000000) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact (mul_lt_mul_of_pos_right hfrac_lt (pow_pos hS12_pos 2)).trans hsq_lt
      nlinarith
    have hrem_strict : Real.sqrt (6 / Real.pi) * (4 * kummerCoeff 12 * (3 / 2 : ℝ) ^ 13 / 27) <
        (370 : ℝ) / 1000000000 := by
      have h6pi : 6 / Real.pi < 6 / (3.1415926535 : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
      have hsq_rem : (6 / (3.1415926535 : ℝ)) *
          (4 * kummerCoeff 12 * (3 / 2 : ℝ) ^ 13 / 27) ^ 2 <
          ((370 : ℝ) / 1000000000) ^ 2 := by
        norm_num [kummerCoeff]
      have hprod_sq : (Real.sqrt (6 / Real.pi) * (4 * kummerCoeff 12 * (3 / 2 : ℝ) ^ 13 / 27)) ^ 2 <
          ((370 : ℝ) / 1000000000) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact (mul_lt_mul_of_pos_right h6pi (by positivity)).trans hsq_rem
      nlinarith
    linarith

/-! ## 6. Ergodic Integration by Parts and Subordinated Poisson Weak-`(1, 1)` Transfer -/

/-- **Improper Ergodic Integration-by-Parts Identity (`P_t = ∫_0^∞ (-s ψ_{1/2}'(s)) M_{t² s} ds`):**
For any continuous trajectory `g : ℝ → ℝ` bounded on `[0, ∞)` (`∀ u ≥ 0, |g u| ≤ B`) and any
`t > 0`,
`∫ s in Ioi 0, ψ_{1/2}(s) g(t² s) ds = ∫ s in Ioi 0, (-s ψ_{1/2}'(s)) ((1 / (t² s)) ∫_{0..t² s} g(u) du) ds`. -/
theorem subordinated_poisson_ergodic_ibp {g : ℝ → ℝ} (hg_cont : Continuous g)
    {B : ℝ} (hB_bound : ∀ u : ℝ, 0 ≤ u → |g u| ≤ B) {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), levyHalfDensity s * g (t ^ 2 * s) =
      ∫ s in Ioi (0 : ℝ),
        (-s * deriv levyHalfDensity s) * ((1 / (t ^ 2 * s)) * ∫ u in (0 : ℝ)..(t ^ 2 * s), g u) := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hB_nn : 0 ≤ B := (abs_nonneg (g 0)).trans (hB_bound 0 le_rfl)
  let v_fn : ℝ → ℝ := fun s => (1 / t ^ 2) * ∫ u in (0 : ℝ)..(t ^ 2 * s), g u
  have hv_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt v_fn (g (t ^ 2 * s)) s := by
    intro s _
    have hright := intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 (t ^ 2 * s))
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (t ^ 2 * s)))
      hg_cont.continuousAt
    have hcomp := (hright.comp s ((hasDerivAt_id s).const_mul (t ^ 2))).const_mul (1 / t ^ 2)
    exact hcomp.congr_deriv (by field_simp [ht2.ne'])
  have hv_bound : ∀ {s : ℝ}, 0 < s → |v_fn s| ≤ B * s := by
    intro s hs
    have hts : 0 ≤ t ^ 2 * s := by positivity
    dsimp only [v_fn]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr ht2), intervalIntegral.integral_of_le hts]
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le
      (integrableOn_const (μ := volume)
        (hs := (measure_Ioc_lt_top (μ := volume) (a := (0 : ℝ)) (b := t ^ 2 * s)).ne) (C := B))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]
        exact hB_bound u hu.1.le)
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hts,
        smul_eq_mul, Real.norm_eq_abs] at hnorm
    calc
      (1 / t ^ 2) * |∫ u in Ioc 0 (t ^ 2 * s), g u|
        ≤ (1 / t ^ 2) * ((t ^ 2 * s) * B) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = B * s := by field_simp [ht2.ne']
  -- Integrability of `u * v'` on `Ioi 0`
  have huv'_int : IntegrableOn (fun s : ℝ => levyHalfDensity s * g (t ^ 2 * s)) (Ioi 0) volume := by
    have hcont_on : ContinuousOn (fun s : ℝ => levyHalfDensity s * g (t ^ 2 * s)) (Ioi 0) :=
      continuousOn_levyHalfDensity.mul (hg_cont.comp (continuous_const.mul continuous_id)).continuousOn
    refine (integrableOn_levyHalfDensity.const_mul B).mono'
      (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (levyHalfDensity_pos hs'), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB_bound _ (by positivity)) (levyHalfDensity_nonneg hs')
  -- Integrability of `u' * v` on `Ioi 0`
  have hu'v_int : IntegrableOn (fun s : ℝ => deriv levyHalfDensity s * v_fn s) (Ioi 0) volume := by
    have hcont_v : Continuous v_fn := by
      dsimp [v_fn]
      have hprim : Continuous (fun r : ℝ => ∫ u in (0 : ℝ)..r, g u) :=
        intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
      exact continuous_const.mul (hprim.comp (continuous_const.mul continuous_id))
    have hcont_on : ContinuousOn (fun s : ℝ => deriv levyHalfDensity s * v_fn s) (Ioi 0) :=
      continuousOn_deriv_levyHalfDensity.mul hcont_v.continuousOn
    refine (integrableOn_mul_abs_deriv_levyHalfDensity.const_mul B).mono'
      (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |deriv levyHalfDensity s| * |v_fn s|
        ≤ |deriv levyHalfDensity s| * (B * s) :=
          mul_le_mul_of_nonneg_left (hv_bound hs') (abs_nonneg _)
      _ = B * (s * |deriv levyHalfDensity s|) := by ring
  -- Vanishing boundary limits at `0⁺` and `+∞`
  have h_zero : Tendsto (levyHalfDensity * v_fn) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using tendsto_mul_levyHalfDensity_nhdsGT_zero.const_mul B)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (levyHalfDensity_pos hs')]
    calc
      levyHalfDensity s * |v_fn s| ≤ levyHalfDensity s * (B * s) :=
        mul_le_mul_of_nonneg_left (hv_bound hs') (levyHalfDensity_nonneg hs')
      _ = B * (s * levyHalfDensity s) := by ring
  have h_infty : Tendsto (levyHalfDensity * v_fn) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun s hs => ?_)
      (by simpa using tendsto_mul_levyHalfDensity_atTop.const_mul B)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (levyHalfDensity_pos hs)]
    calc
      levyHalfDensity s * |v_fn s| ≤ levyHalfDensity s * (B * s) :=
        mul_le_mul_of_nonneg_left (hv_bound hs) (levyHalfDensity_nonneg hs)
      _ = B * (s * levyHalfDensity s) := by ring
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun s hs => (hasDerivAt_levyHalfDensity hs).congr_deriv (deriv_levyHalfDensity hs).symm)
    hv_deriv huv'_int hu'v_int h_zero h_infty
  rw [sub_zero, zero_sub, ← MeasureTheory.integral_neg] at hibp
  rw [hibp]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  dsimp [v_fn]
  field_simp [ht2.ne', hs'.ne']

/-- **Universal Subordinated Poisson Maximal Weak-`(1, 1)` Bound `≤ C_{1/2} < 1.141832`:**
Whenever a family of operators `(M_r)_{r > 0}` (such as the Cesàro ergodic averages of a Markovian
semigroup by Hopf-Dunford-Schwartz) satisfies a weak-type `(1, 1)` bound with constant `1` on
`(X, μ)`, the subordinated Poisson maximal operator
`P_* f(x) = sup_{t > 0} |∫_{s > 0} (-s ψ_{1/2}'(s)) M_{t² s} f(x) ds|`
satisfies the weak-type `(1, 1)` bound with constant `C_{1/2} = ∫_{s > 0} s |ψ_{1/2}'(s)| ds < 1.141832`. -/
theorem subordinated_poisson_maximal_weak_one_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (M : ℝ → (X → ℝ) → X → ℝ) {f : X → ℝ}
    (hM_weak : ∀ (a : ℝ), 0 < a →
      ENNReal.ofReal a * μ {x : X | ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : 0 < r, ‖M r f x‖ₑ} ≤
        ∫⁻ x, ‖f x‖ₑ ∂μ) :
    let C_half := ∫ s in Ioi (0 : ℝ), s * |deriv levyHalfDensity s|
    ∀ (lam : ℝ), 0 < lam →
      ENNReal.ofReal lam *
          μ {x : X | ENNReal.ofReal lam <
            ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ s in Ioi (0 : ℝ), (-s * deriv levyHalfDensity s) * M (t ^ 2 * s) f x‖ₑ} ≤
        ENNReal.ofReal C_half * ∫⁻ x, ‖f x‖ₑ ∂μ ∧
      ENNReal.ofReal lam *
          μ {x : X | ENNReal.ofReal lam <
            ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ s in Ioi (0 : ℝ), (-s * deriv levyHalfDensity s) * M (t ^ 2 * s) f x‖ₑ} ≤
        ENNReal.ofReal ((1141832 : ℝ) / 1000000) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  intro C_half lam hlam
  obtain ⟨hC_lo, hC_hi⟩ := subordinated_poisson_variation_bounds
  have hC_pos : 0 < C_half := lt_trans (by norm_num) hC_lo
  -- Show superlevel inclusion `{P_* f > lam} ⊆ {M_* f > lam / C_{1/2}}`
  have hsub : {x : X | ENNReal.ofReal lam <
      ⨆ t : ℝ, ⨆ _ : 0 < t,
        ‖∫ s in Ioi (0 : ℝ), (-s * deriv levyHalfDensity s) * M (t ^ 2 * s) f x‖ₑ} ⊆
      {x : X | ENNReal.ofReal (lam / C_half) < ⨆ r : ℝ, ⨆ _ : 0 < r, ‖M r f x‖ₑ} := by
    intro x hx
    change ENNReal.ofReal lam <
      ⨆ t : ℝ, ⨆ _ : 0 < t,
        ‖∫ s in Ioi (0 : ℝ), (-s * deriv levyHalfDensity s) * M (t ^ 2 * s) f x‖ₑ at hx
    change ENNReal.ofReal (lam / C_half) < ⨆ r : ℝ, ⨆ _ : 0 < r, ‖M r f x‖ₑ
    set M_star : ENNReal := ⨆ r : ℝ, ⨆ _ : 0 < r, ‖M r f x‖ₑ
    by_cases htop : M_star = ⊤
    · rw [htop]
      exact ENNReal.ofReal_lt_top
    · obtain ⟨t, ht_sup⟩ := lt_iSup_iff.mp hx
      obtain ⟨ht_pos, hlt_int⟩ := lt_iSup_iff.mp ht_sup
      set B : ℝ := M_star.toReal
      have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
      have hM_le : ∀ {s : ℝ}, 0 < s → |M (t ^ 2 * s) f x| ≤ B := by
        intro s hs
        have hr_pos : 0 < t ^ 2 * s := mul_pos (sq_pos_of_pos ht_pos) hs
        have henn : ‖M (t ^ 2 * s) f x‖ₑ ≤ M_star :=
          le_iSup_of_le (t ^ 2 * s) (le_iSup_of_le hr_pos le_rfl)
        have h1 := ENNReal.toReal_mono htop henn
        rwa [eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
      have hint_dom : IntegrableOn (fun s : ℝ => B * (s * |deriv levyHalfDensity s|)) (Ioi 0) volume :=
        integrableOn_mul_abs_deriv_levyHalfDensity.const_mul B
      have hnorm_le : ‖∫ s in Ioi (0 : ℝ), (-s * deriv levyHalfDensity s) * M (t ^ 2 * s) f x‖ ≤
          B * C_half := by
        calc
          ‖∫ s in Ioi (0 : ℝ), (-s * deriv levyHalfDensity s) * M (t ^ 2 * s) f x‖
            ≤ ∫ s in Ioi (0 : ℝ), B * (s * |deriv levyHalfDensity s|) := by
              refine MeasureTheory.norm_integral_le_of_norm_le hint_dom ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              have hs' : 0 < s := hs
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hs']
              calc
                s * |deriv levyHalfDensity s| * |M (t ^ 2 * s) f x|
                  ≤ s * |deriv levyHalfDensity s| * B :=
                    mul_le_mul_of_nonneg_left (hM_le hs') (by positivity)
                _ = B * (s * |deriv levyHalfDensity s|) := by ring
          _ = B * C_half := MeasureTheory.integral_const_mul B _
      have hlam_lt : lam < ‖∫ s in Ioi (0 : ℝ),
          (-s * deriv levyHalfDensity s) * M (t ^ 2 * s) f x‖ := by
        rw [eNorm_eq_ofReal_abs] at hlt_int
        have habs := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le).mp hlt_int
        rwa [Real.norm_eq_abs]
      have hdiv_lt : lam / C_half < B := (div_lt_iff₀ hC_pos).mpr (hlam_lt.trans_le hnorm_le)
      have hB_pos : 0 < B := (div_pos hlam hC_pos).trans hdiv_lt
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr hdiv_lt
  have h1 : ENNReal.ofReal lam *
      μ {x : X | ENNReal.ofReal lam <
        ⨆ t : ℝ, ⨆ _ : 0 < t,
          ‖∫ s in Ioi (0 : ℝ), (-s * deriv levyHalfDensity s) * M (t ^ 2 * s) f x‖ₑ} ≤
      ENNReal.ofReal C_half * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    have hlam_split : ENNReal.ofReal lam =
        ENNReal.ofReal C_half * ENNReal.ofReal (lam / C_half) := by
      rw [← ENNReal.ofReal_mul hC_pos.le, mul_div_cancel₀ _ hC_pos.ne']
    calc
      ENNReal.ofReal lam *
          μ {x : X | ENNReal.ofReal lam <
            ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ s in Ioi (0 : ℝ), (-s * deriv levyHalfDensity s) * M (t ^ 2 * s) f x‖ₑ}
        ≤ ENNReal.ofReal lam *
            μ {x : X | ENNReal.ofReal (lam / C_half) < ⨆ r : ℝ, ⨆ _ : 0 < r, ‖M r f x‖ₑ} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ = ENNReal.ofReal C_half *
            (ENNReal.ofReal (lam / C_half) *
              μ {x : X | ENNReal.ofReal (lam / C_half) < ⨆ r : ℝ, ⨆ _ : 0 < r, ‖M r f x‖ₑ}) := by
          rw [hlam_split, mul_assoc]
      _ ≤ ENNReal.ofReal C_half * ∫⁻ x, ‖f x‖ₑ ∂μ :=
          mul_le_mul_of_nonneg_left (hM_weak (lam / C_half) (div_pos hlam hC_pos)) zero_le
  refine ⟨h1, h1.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC_hi.le) zero_le

end RieszHessianBounds
