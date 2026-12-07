/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Thue–Morse Parabolic Cantor Phased-Array & Parallel-Disk Obstructions

This file formalizes unconditional analytical, combinatorial, and geometric-measure obstructions
showing why exterior weak-`(1,1)` and temporal square-function bounds require interior parabolic
absorption rather than abstract pointwise/Cesàro caps alone, and why Laguerre-potential Laplacian
wake ratios grow linearly as `> n - 1` at interior global maximizers:

1. **Pure-Cesàro Cubic Lower Bound on the Above-`2κ` Square Function:**
   For any nonnegative `C¹` function `f: ℝ → ℝ` obeying the global Cesàro cap
   `(1 / T) ∫₀ᵀ f(t) dt ≤ κ` (`T > 0`) with supremum `≥ A > 4κ`, the temporal square function
   above `2κ` satisfies `∫₀^∞ t |∂_t(f(t) - 2κ)_+|² dt ≥ A²(A - 2κ) / (8κ) ≥ A³ / (16κ)`.
2. **Packed Delayed Micro-Shell Quadratic Divergence:**
   Exact shell peak `4.116 exp(-0.304) > 3.03 > 3`, post-peak self-shell `< 0.095` and off-shell
   `< 0.055` decay bounds across all `n ≥ 3`, Cauchy–Schwarz temporal drop
   `≥ T₀ κ² / (M_n² ε²)`, and normalized cavity divergence `C_n / ε² → +∞` as `ε ↓ 0`.
3. **Thue–Morse Generating Identities & Base-2-to-Base-4 Parabolic Cantor Phased Array:**
   Exact Thue–Morse product polynomial identities, even/odd leaf cardinalities `2^{J-1}`,
   half-density cousin-block cardinalities `2^{J - 1 - (k + 1)}`, spatial and base-4 parabolic
   elapsed-time sandwiches, 1D Gaussian octave lower bound `> 0.05450 · 2^{k+1}`, transverse
   `(n - 1)`-cube survival `(1 - n⁻²)ⁿ⁻¹ > 7/9 > 0.777`, slab volume preservation
   `(1 - (4/5)/n)ⁿ⁻¹ > exp(-4/5) > 0.449`, bit-flipping symmetry on odd-parity leaves, octave sum
   lower bound `≥ 0.01035 (J - 1) κ`, exterior weak-`(1,1)` divergence `> 0.0023 (J - 1) → +∞`,
   and cubic square-function divergence `≥ 1.5 × 10⁻⁸ (J - 1)³ → +∞` for `J ≥ 388`.
4. **Trace–Determinant Wall-Weight Barrier & Distributional Wake Blowup `> n - 1`:**
   Exact maximization `(1 - θ)ⁿ⁻¹ θ ≤ (1/n)(1 - 1/n)ⁿ⁻¹` with sharp `1/(e n)` vs `1/(e(n - 1))`
   comparison bounds (`(1 - 1/n)ⁿ < 1/e < (1 - 1/n)ⁿ⁻¹`), right-hand limit `n` as `θ ↓ 0`,
   spherical-shell high-`λ` wake limit `n - 1`, and parallel `(n - 1)`-disk interior global
   maximizer wake limit `(n - 1) + c_n / x_out > n - 1`, refuting any dimension-free constant `C`
   once `n > C + 1`.
-/
import EuclideanMaximal.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Digits.Defs

open Set MeasureTheory Filter Real
open scoped ENNReal Topology

namespace EuclideanMaximal

/-! ## 1. Self-Contained Exponential, Bernoulli, & Gamma Helper Bounds -/

/-- Quadratic upper bound `exp(-u) ≤ 1 - u + u² / 2` for all `u ≥ 0`, proved directly via
FTC-2 on `∫₀ᵘ (exp(-x) + x - 1) dx ≥ 0`. -/
theorem exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun y : ℝ => -Real.exp (-y) + y ^ 2 / 2 - y)
        (Real.exp (-x) + x - 1) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).neg.exp).neg
    have h2 := ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).sub (hasDerivAt_id x)
    convert h1.add h2 using 1
    · ext y; simp; ring
    · simp only [Pi.neg_apply, id_eq]; ring
  have hcont : Continuous (fun x : ℝ => Real.exp (-x) + x - 1) :=
    ((Real.continuous_exp.comp continuous_neg).add continuous_id).sub continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u)
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..u, (Real.exp (-x) + x - 1) := by
    refine intervalIntegral.integral_nonneg hu fun x _ => ?_
    linarith [Real.add_one_le_exp (-x)]
  rw [hftc] at hnonneg
  simp only [neg_zero, Real.exp_zero] at hnonneg
  linarith

/-- Cubic lower bound `1 - u + u² / 2 - u³ / 6 ≤ exp(-u)` for all `u ≥ 0`, proved via FTC-2
from `exp_neg_le_quad`. -/
theorem cubic_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun y : ℝ => Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6))
        (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := by
    intro x _
    have h1 := (hasDerivAt_id x).neg.exp
    have h2 := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const (2 : ℝ))).sub ((hasDerivAt_pow 3 x).div_const (6 : ℝ))
    convert h1.sub h2 using 1
    · ext y; simp
    · simp only [Pi.neg_apply, id_eq]; ring
  have hcont : Continuous (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) :=
    (((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
      (Real.continuous_exp.comp continuous_neg))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u)
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..u, (1 - x + x ^ 2 / 2 - Real.exp (-x)) := by
    refine intervalIntegral.integral_nonneg hu fun x hx => ?_
    linarith [exp_neg_le_quad hx.1]
  rw [hftc] at hnonneg
  simp only [neg_zero, Real.exp_zero] at hnonneg
  linarith

/-- Elementary Bernoulli inequality `1 - m * x ≤ (1 - x) ^ m` for `0 ≤ x ≤ 1` and `m: ℕ`. -/
theorem one_sub_mul_le_pow_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have h1mx : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1mx
    have hexp : 1 - ((m : ℝ) + 1) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
      have hsq : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
      nlinarith
    simpa [pow_succ] using hexp.trans hmul

/-- For every integer `n ≥ 2`, `1 ≤ Γ(n / 2 + 1)`. -/
theorem one_le_gamma_half_add_one : ∀ n : ℕ, 2 ≤ n → 1 ≤ Real.Gamma ((n : ℝ) / 2 + 1)
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, _ => by
    have h : ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 := by norm_num
    rw [h, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  | 3, _ => by
    have h52 : ((3 : ℕ) : ℝ) / 2 + 1 = 3 / 2 + 1 := by norm_num
    have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have hsqrt : (4 / 3 : ℝ) < √π := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [Real.pi_gt_three]
    linarith
  | n + 4, _ => by
    have ih : 1 ≤ Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1) :=
      one_le_gamma_half_add_one (n + 2) (by omega)
    have hstep : ((n + 4 : ℕ) : ℝ) / 2 + 1 = (((n + 2 : ℕ) : ℝ) / 2 + 1) + 1 := by
      push_cast; ring
    have harg_ge : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / 2 + 1 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      linarith
    rw [hstep, Real.Gamma_add_one (by linarith)]
    nlinarith

/-! ## 2. Pure-Cesàro Cubic Lower Bound on the Above-`2κ` Square Function -/

/-- Step 1 (post-peak Cesàro drop interval): if a nonnegative continuous function `f` obeys the global
Cesàro cap `(1 / T) ∫₀ᵀ f ≤ κ` (`T > 0`) and reaches `f(t_*) ≥ A - ε` with `A > 4κ` and
`0 ≤ ε < A / 2 - 2κ`, then with `δ = 2κ / (A - 2κ) ∈ (0, 1)` there exists a post-peak time
`t_1 ∈ (t_*, (1 + δ) t_*]` where `f(t_1) ≤ A / 2`. -/
theorem cesaro_exists_drop_point {κ A ε t_star : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hA : 4 * κ < A) (hf_cont : Continuous f)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hf_cesaro : ∀ T : ℝ, 0 < T → (1 / T) * (∫ t in (0 : ℝ)..T, f t) ≤ κ)
    (ht_star : 0 < t_star) (_hε0 : 0 ≤ ε) (hε : ε < A / 2 - 2 * κ)
    (hf_peak : A - ε ≤ f t_star) :
    let δ := 2 * κ / (A - 2 * κ)
    δ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ t_1 ∈ Set.Ioc t_star ((1 + δ) * t_star), f t_1 ≤ A / 2 := by
  intro δ
  have hA2κ : 2 * κ < A - 2 * κ := by linarith
  have hdenom : 0 < A - 2 * κ := by linarith
  have hδ_pos : 0 < δ := div_pos (by positivity) hdenom
  have hδ_lt : δ < 1 := (div_lt_one hdenom).2 hA2κ
  refine ⟨⟨hδ_pos, hδ_lt⟩, ?_⟩
  by_contra! hgt
  have hpeak_gt : A / 2 < f t_star := by linarith
  have hall_gt : ∀ t ∈ Set.Icc t_star ((1 + δ) * t_star), A / 2 < f t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact hpeak_gt
    · exact hgt t ⟨hlt, ht.2⟩
  have hright_gt : t_star < (1 + δ) * t_star := by nlinarith
  have hK_nonempty : (Set.Icc t_star ((1 + δ) * t_star)).Nonempty :=
    Set.nonempty_Icc.2 hright_gt.le
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ :=
    isCompact_Icc.exists_isMinOn hK_nonempty hf_cont.continuousOn
  have hf_min_gt : A / 2 < f t_min := hall_gt t_min ht_min_mem
  have hint_pre : 0 ≤ ∫ t in (0 : ℝ)..t_star, f t :=
    intervalIntegral.integral_nonneg ht_star.le (fun t ht => hf_nonneg t ht.1)
  have hint_lower : δ * t_star * f t_min ≤ ∫ t in t_star..((1 + δ) * t_star), f t := by
    have hconst : ∫ _t in t_star..((1 + δ) * t_star), f t_min = δ * t_star * f t_min := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hconst_int : IntervalIntegrable (fun _ : ℝ => f t_min) volume t_star ((1 + δ) * t_star) :=
      intervalIntegrable_const
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hright_gt.le
      hconst_int (hf_cont.intervalIntegrable _ _)
      (fun t ht => ht_min_le ht)
  have hT_pos : 0 < (1 + δ) * t_star := by positivity
  have hint_total : ∫ t in (0 : ℝ)..((1 + δ) * t_star), f t ≤ (1 + δ) * t_star * κ := by
    have hces := hf_cesaro ((1 + δ) * t_star) hT_pos
    have := mul_le_mul_of_nonneg_left hces hT_pos.le
    have hcancel : (1 + δ) * t_star * (1 / ((1 + δ) * t_star) *
        ∫ t in (0 : ℝ)..((1 + δ) * t_star), f t) = ∫ t in (0 : ℝ)..((1 + δ) * t_star), f t := by
      field_simp [hT_pos.ne']
    linarith
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 t_star)
    (hf_cont.intervalIntegrable (μ := volume) t_star ((1 + δ) * t_star))
  have hident : (1 + δ) * t_star * κ = δ * t_star * (A / 2) := by
    dsimp [δ]
    field_simp [hdenom.ne']
    ring
  have hstrict : δ * t_star * (A / 2) < δ * t_star * f t_min :=
    mul_lt_mul_of_pos_left hf_min_gt (by positivity)
  linarith [hadj, hident, hstrict, hint_pre, hint_lower, hint_total]

/-- Core `C¹` Cauchy–Schwarz drop lemma above threshold `θ`: if `f` is `C¹`, `0 < t_0 < t_1`,
`f(t_0) ≥ B > M > θ`, and `f(t_1) ≤ M`, then stopping at the earliest crossing time into
`(-∞, M]` keeps `f > θ` throughout `[t_0, t_2]` and yields both the unweighted and `t`-weighted
derivative square bounds on `t_0..t_1`. -/
theorem c1_above_threshold_drop_sq_bound {θ M B t_0 t_1 : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (ht0 : 0 < t_0) (ht01 : t_0 < t_1)
    (hθM : θ < M) (hMB : M < B) (hf0 : B ≤ f t_0) (hf1 : f t_1 ≤ M) :
    (B - M) ^ 2 / (t_1 - t_0) ≤
        ∫ t in t_0..t_1, (if θ < f t then (deriv f t) ^ 2 else 0) ∧
      t_0 * (B - M) ^ 2 / (t_1 - t_0) ≤
        ∫ t in t_0..t_1, t * (if θ < f t then (deriv f t) ^ 2 else 0) := by
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  let S : Set ℝ := Set.Icc t_0 t_1 ∩ {t | f t ≤ M}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hf_cont)
  have hS_nonempty : S.Nonempty := ⟨t_1, ⟨ht01.le, le_rfl⟩, hf1⟩
  have hS_bdd : BddBelow S := ⟨t_0, fun _ ht => ht.1.1⟩
  let t_2 : ℝ := sInf S
  have ht2_mem : t_2 ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have ht2_ge : t_0 ≤ t_2 := ht2_mem.1.1
  have ht2_le : t_2 ≤ t_1 := ht2_mem.1.2
  have hf_t2_le : f t_2 ≤ M := ht2_mem.2
  have ht2_gt : t_0 < t_2 := by
    refine lt_of_le_of_ne ht2_ge ?_
    intro heq
    have : f t_0 ≤ M := heq ▸ hf_t2_le
    linarith
  have hf_t2_ge : M ≤ f t_2 := by
    by_contra! hlt
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.1
      (hf_cont.continuousAt.eventually_lt continuousAt_const hlt)
    let u := max t_0 (t_2 - r / 2)
    have hu_lt : u < t_2 := max_lt ht2_gt (by linarith)
    have hu_ge : t_0 ≤ u := le_max_left _ _
    have hu_dist : dist u t_2 < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hu_lt)]
      have : t_2 - r / 2 ≤ u := le_max_right _ _
      linarith
    have hu_mem : u ∈ S := ⟨⟨hu_ge, hu_lt.le.trans ht2_le⟩, (hr_ball hu_dist).le⟩
    exact absurd (csInf_le hS_bdd hu_mem) (not_le.2 hu_lt)
  have hall_above : ∀ t ∈ Set.Icc t_0 t_2, θ < f t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · linarith
    · by_contra! hle
      have ht_mem : t ∈ S := ⟨⟨ht.1, hlt.le.trans ht2_le⟩, hle.trans hθM.le⟩
      exact absurd (csInf_le hS_bdd ht_mem) (not_le.2 hlt)
  -- FTC-2 and quadratic completion on [t_0, t_2]
  have hftc : ∫ t in t_0..t_2, deriv f t = f t_2 - f t_0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hf.differentiable (by simp) x)
      (hdf_cont.intervalIntegrable t_0 t_2)
  let c : ℝ := (f t_0 - f t_2) / (t_2 - t_0)
  have hdt2 : 0 < t_2 - t_0 := sub_pos.2 ht2_gt
  have hdt1 : 0 < t_1 - t_0 := sub_pos.2 ht01
  have hsq_nonneg : 0 ≤ ∫ t in t_0..t_2, (deriv f t + c) ^ 2 :=
    intervalIntegral.integral_nonneg ht2_ge (fun t _ => sq_nonneg _)
  have hsq_expand : ∫ t in t_0..t_2, (deriv f t + c) ^ 2 =
      (∫ t in t_0..t_2, (deriv f t) ^ 2) + 2 * c * (∫ t in t_0..t_2, deriv f t) +
        (t_2 - t_0) * c ^ 2 := by
    have hfun : (fun t => (deriv f t + c) ^ 2) =
        fun t => ((deriv f t) ^ 2 + 2 * c * deriv f t) + c ^ 2 := by
      ext t; ring
    have hi1 : IntervalIntegrable (fun t => (deriv f t) ^ 2) volume t_0 t_2 :=
      (hdf_cont.pow 2).intervalIntegrable t_0 t_2
    have hi2 : IntervalIntegrable (fun t => 2 * c * deriv f t) volume t_0 t_2 :=
      (continuous_const.mul hdf_cont).intervalIntegrable t_0 t_2
    have hi3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume t_0 t_2 := intervalIntegrable_const
    rw [hfun, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have hcs_t2 : (B - M) ^ 2 / (t_1 - t_0) ≤ ∫ t in t_0..t_2, (deriv f t) ^ 2 := by
    have hstep1 : (f t_0 - f t_2) ^ 2 / (t_2 - t_0) ≤ ∫ t in t_0..t_2, (deriv f t) ^ 2 := by
      rw [hsq_expand, hftc] at hsq_nonneg
      have halg : 2 * c * (f t_2 - f t_0) + (t_2 - t_0) * c ^ 2 =
          -((f t_0 - f t_2) ^ 2 / (t_2 - t_0)) := by
        dsimp [c]
        field_simp [hdt2.ne']
        ring
      linarith
    have hBM_pos : 0 < B - M := sub_pos.2 hMB
    have hBM_le : B - M ≤ f t_0 - f t_2 := by linarith
    have hstep0 : (B - M) ^ 2 / (t_1 - t_0) ≤ (f t_0 - f t_2) ^ 2 / (t_2 - t_0) := by
      calc
        (B - M) ^ 2 / (t_1 - t_0) ≤ (B - M) ^ 2 / (t_2 - t_0) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hdt2 (by linarith)
        _ ≤ (f t_0 - f t_2) ^ 2 / (t_2 - t_0) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hBM_pos.le hBM_le 2) hdt2.le
    exact hstep0.trans hstep1
  -- Measurability & interval integrability of the truncated integrands
  let g0 : ℝ → ℝ := fun t => if θ < f t then (deriv f t) ^ 2 else 0
  let g1 : ℝ → ℝ := fun t => t * g0 t
  have hg0_meas : Measurable g0 :=
    Measurable.ite (isOpen_lt continuous_const hf_cont).measurableSet
      (hdf_cont.pow 2).measurable measurable_const
  have hg1_meas : Measurable g1 := measurable_id.mul hg0_meas
  have hg0_int : ∀ a b : ℝ, IntervalIntegrable g0 volume a b := by
    intro a b
    refine ((hdf_cont.pow 2).intervalIntegrable a b).mono_fun'
      hg0_meas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have hsq : 0 ≤ (deriv f t) ^ 2 := sq_nonneg (deriv f t)
    dsimp [g0]
    split_ifs
    · rw [abs_of_nonneg hsq]
    · rw [abs_zero]; exact hsq
  have hg1_int : ∀ a b : ℝ, IntervalIntegrable g1 volume a b := by
    intro a b
    refine ((continuous_abs.mul (hdf_cont.pow 2)).intervalIntegrable a b).mono_fun'
      hg1_meas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have hsq : 0 ≤ (deriv f t) ^ 2 := sq_nonneg (deriv f t)
    dsimp [g1, g0]
    split_ifs
    · rw [abs_mul, abs_of_nonneg hsq]
    · rw [mul_zero, abs_zero]; positivity
  have hcongr0 : ∫ t in t_0..t_2, (deriv f t) ^ 2 = ∫ t in t_0..t_2, g0 t := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le ht2_ge] at ht
    simp [g0, hall_above t ht]
  have hmono0 : ∫ t in t_0..t_2, g0 t ≤ ∫ t in t_0..t_1, g0 t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg0_int t_0 t_2) (hg0_int t_2 t_1)]
    have htail : 0 ≤ ∫ t in t_2..t_1, g0 t :=
      intervalIntegral.integral_nonneg ht2_le (fun t _ => by dsimp [g0]; split_ifs <;> positivity)
    linarith
  have hbound1 : t_0 * (B - M) ^ 2 / (t_1 - t_0) ≤ ∫ t in t_0..t_2, g1 t := by
    have hmul : t_0 * ((B - M) ^ 2 / (t_1 - t_0)) ≤ t_0 * ∫ t in t_0..t_2, (deriv f t) ^ 2 :=
      mul_le_mul_of_nonneg_left hcs_t2 ht0.le
    rw [← intervalIntegral.integral_const_mul] at hmul
    have hle_g1 : ∫ t in t_0..t_2, t_0 * (deriv f t) ^ 2 ≤ ∫ t in t_0..t_2, g1 t := by
      refine intervalIntegral.integral_mono_on ht2_ge
        ((continuous_const.mul (hdf_cont.pow 2)).intervalIntegrable t_0 t_2) (hg1_int t_0 t_2) ?_
      intro t ht
      dsimp [g1, g0]
      simp only [hall_above t ht, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _)
    rw [mul_div_assoc]
    exact hmul.trans hle_g1
  have hmono1 : ∫ t in t_0..t_2, g1 t ≤ ∫ t in t_0..t_1, g1 t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg1_int t_0 t_2) (hg1_int t_2 t_1)]
    have htail : 0 ≤ ∫ t in t_2..t_1, g1 t := by
      refine intervalIntegral.integral_nonneg ht2_le (fun t ht => ?_)
      have ht_pos : 0 ≤ t := (ht0.le.trans ht2_ge).trans ht.1
      dsimp [g1, g0]
      split_ifs <;> positivity
    linarith
  exact ⟨(hcongr0 ▸ hcs_t2).trans hmono0, hbound1.trans hmono1⟩

/-- Step 2 (Cauchy–Schwarz drop lower bound): on the drop interval `[t_*, t_1]` (`t_1 ≤ (1 + δ) t_*`),
Cauchy–Schwarz yields `(A / 2 - ε)² / δ` as a lower bound for the `t`-weighted above-`2κ`
derivative square integral on `t_*..t_1`, in `ENNReal` on `(0, ∞)` with zero integrability
assumption, and as a Bochner integral on `(0, ∞)` under `IntegrableOn`. -/
theorem cesaro_drop_interval_sq_lower_bound {κ A ε t_star t_1 : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hA : 4 * κ < A) (hf : ContDiff ℝ 1 f)
    (ht_star : 0 < t_star) (_hε0 : 0 ≤ ε) (hε : ε < A / 2 - 2 * κ)
    (hf_peak : A - ε ≤ f t_star)
    (ht_1 : t_1 ∈ Set.Ioc t_star ((1 + 2 * κ / (A - 2 * κ)) * t_star))
    (hf_drop : f t_1 ≤ A / 2) :
    let δ := 2 * κ / (A - 2 * κ)
    (A / 2 - ε) ^ 2 / (δ * t_star) ≤
        ∫ t in t_star..t_1, (if 2 * κ < f t then (deriv f t) ^ 2 else 0) ∧
      (A / 2 - ε) ^ 2 / δ ≤
        ∫ t in t_star..t_1, t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0) ∧
      ENNReal.ofReal ((A / 2 - ε) ^ 2 / δ) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0)) := by
  intro δ
  have hdenom : 0 < A - 2 * κ := by linarith
  have hδ_pos : 0 < δ := div_pos (by positivity) hdenom
  have hdt_le : t_1 - t_star ≤ δ * t_star := by linarith [ht_1.2]
  have hdt_pos : 0 < t_1 - t_star := sub_pos.2 ht_1.1
  obtain ⟨h0, h1⟩ := c1_above_threshold_drop_sq_bound (θ := 2 * κ) (M := A / 2) (B := A - ε)
    hf ht_star ht_1.1 (by linarith) (by linarith) hf_peak hf_drop
  have hdiff_eq : (A - ε) - A / 2 = A / 2 - ε := by ring
  rw [hdiff_eq] at h0 h1
  have h0' : (A / 2 - ε) ^ 2 / (δ * t_star) ≤
      ∫ t in t_star..t_1, (if 2 * κ < f t then (deriv f t) ^ 2 else 0) :=
    (div_le_div_of_nonneg_left (sq_nonneg _) hdt_pos hdt_le).trans h0
  have h1' : (A / 2 - ε) ^ 2 / δ ≤
      ∫ t in t_star..t_1, t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0) := by
    have hstep : (A / 2 - ε) ^ 2 / δ ≤ t_star * (A / 2 - ε) ^ 2 / (t_1 - t_star) := by
      have : (A / 2 - ε) ^ 2 / δ = t_star * (A / 2 - ε) ^ 2 / (δ * t_star) := by
        field_simp [ht_star.ne', hδ_pos.ne']
      rw [this]
      exact div_le_div_of_nonneg_left (by positivity) hdt_pos hdt_le
    exact hstep.trans h1
  let g1 : ℝ → ℝ := fun t => t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0)
  have hg1_meas : Measurable g1 :=
    measurable_id.mul (Measurable.ite (isOpen_lt continuous_const hf.continuous).measurableSet
      ((hf.continuous_deriv le_rfl).pow 2).measurable measurable_const)
  have hg1_int_Ioc : IntegrableOn g1 (Set.Ioc t_star t_1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht_1.1.le]
    refine ((continuous_abs.mul ((hf.continuous_deriv le_rfl).pow 2)).intervalIntegrable
      t_star t_1).mono_fun' hg1_meas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have hsq : 0 ≤ (deriv f t) ^ 2 := sq_nonneg (deriv f t)
    dsimp [g1]
    split_ifs
    · rw [abs_mul, abs_of_nonneg hsq]
    · rw [mul_zero, abs_zero]; positivity
  have hg1_nonneg_Ioc : 0 ≤ᵐ[volume.restrict (Set.Ioc t_star t_1)] g1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := ht_star.le.trans ht.1.le
    dsimp [g1]
    split_ifs <;> positivity
  have hlint : ENNReal.ofReal ((A / 2 - ε) ^ 2 / δ) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g1 t) := by
    calc
      ENNReal.ofReal ((A / 2 - ε) ^ 2 / δ) ≤ ENNReal.ofReal (∫ t in t_star..t_1, g1 t) :=
        ENNReal.ofReal_le_ofReal h1'
      _ = ENNReal.ofReal (∫ t in Set.Ioc t_star t_1, g1 t) := by
        rw [intervalIntegral.integral_of_le ht_1.1.le]
      _ = ∫⁻ t in Set.Ioc t_star t_1, ENNReal.ofReal (g1 t) :=
        ofReal_integral_eq_lintegral_ofReal hg1_int_Ioc hg1_nonneg_Ioc
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g1 t) :=
        lintegral_mono_set (fun t ht => lt_trans ht_star ht.1)
  exact ⟨h0', h1', hlint⟩

/-- Bochner-integral companion to `cesaro_drop_interval_sq_lower_bound` on `(0, ∞)`. -/
theorem cesaro_pointwise_integral_lower_bound {κ A ε t_star : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hA : 4 * κ < A) (hf : ContDiff ℝ 1 f)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hf_cesaro : ∀ T : ℝ, 0 < T → (1 / T) * (∫ t in (0 : ℝ)..T, f t) ≤ κ)
    (ht_star : 0 < t_star) (hε0 : 0 ≤ ε) (hε : ε < A / 2 - 2 * κ)
    (hf_peak : A - ε ≤ f t_star)
    (hint : IntegrableOn (fun t => t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0))
      (Set.Ioi (0 : ℝ))) :
    (A / 2 - ε) ^ 2 / (2 * κ / (A - 2 * κ)) ≤
      ∫ t in Set.Ioi (0 : ℝ), t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0) := by
  obtain ⟨_, t_1, ht_1, hf_drop⟩ :=
    cesaro_exists_drop_point hκ hA hf.continuous hf_nonneg hf_cesaro ht_star hε0 hε hf_peak
  obtain ⟨_, h1, _⟩ :=
    cesaro_drop_interval_sq_lower_bound hκ hA hf ht_star hε0 hε hf_peak ht_1 hf_drop
  rw [intervalIntegral.integral_of_le ht_1.1.le] at h1
  refine h1.trans (setIntegral_mono_set hint ?_ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    split_ifs <;> positivity
  · exact Eventually.of_forall fun t ht => lt_trans ht_star ht.1

/-- Elementary cubic comparison `A³ / (16κ) ≤ A²(A - 2κ) / (8κ)` for `A > 4κ > 0`. -/
theorem cesaro_cubic_algebraic_bound {κ A : ℝ} (hκ : 0 < κ) (hA : 4 * κ < A) :
    A ^ 3 / (16 * κ) ≤ A ^ 2 * (A - 2 * κ) / (8 * κ) := by
  have hdiff : 0 < A ^ 2 * (A - 2 * κ) / (8 * κ) - A ^ 3 / (16 * κ) := by
    have h : A ^ 2 * (A - 2 * κ) / (8 * κ) - A ^ 3 / (16 * κ) =
        A ^ 2 * (A - 4 * κ) / (16 * κ) := by
      field_simp [hκ.ne']
      ring
    rw [h]
    have hA_pos : 0 < A := by linarith
    have hA4 : 0 < A - 4 * κ := by linarith
    positivity
  linarith

/-- **Pure-Cesàro Cubic Lower Bound (`ENNReal` `lintegral` form, zero integrability hypothesis):**
If `f: ℝ → ℝ` is `C¹`, nonnegative on `[0, ∞)`, obeys `(1 / T) ∫₀ᵀ f ≤ κ` for all `T > 0`,
and reaches arbitrarily close to `A > 4κ` on `(0, ∞)`, then the above-`2κ` temporal square
function satisfies `A³ / (16κ) ≤ A²(A - 2κ) / (8κ) ≤ ∫⁻_{t > 0} t (f'(t))² 1_{f(t) > 2κ} dt`. -/
theorem lemma_2_2A_cesaro_cubic_lintegral {κ A : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hA : 4 * κ < A) (hf : ContDiff ℝ 1 f)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hf_cesaro : ∀ T : ℝ, 0 < T → (1 / T) * (∫ t in (0 : ℝ)..T, f t) ≤ κ)
    (hf_sup : ∀ ε : ℝ, 0 < ε → ∃ t_star : ℝ, 0 < t_star ∧ A - ε ≤ f t_star) :
    ENNReal.ofReal (A ^ 3 / (16 * κ)) ≤ ENNReal.ofReal (A ^ 2 * (A - 2 * κ) / (8 * κ)) ∧
      ENNReal.ofReal (A ^ 2 * (A - 2 * κ) / (8 * κ)) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0)) := by
  refine ⟨ENNReal.ofReal_le_ofReal (cesaro_cubic_algebraic_bound hκ hA), ?_⟩
  let δ := 2 * κ / (A - 2 * κ)
  have hdenom : 0 < A - 2 * κ := by linarith
  have hlim_val : (A / 2 - 0) ^ 2 / δ = A ^ 2 * (A - 2 * κ) / (8 * κ) := by
    dsimp [δ]
    field_simp [hdenom.ne', hκ.ne']
    ring
  have hne : (𝓝[Set.Ioo (0 : ℝ) (A / 2 - 2 * κ)] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have hpos : 0 < A / 2 - 2 * κ := by linarith
    rw [closure_Ioo hpos.ne]
    exact ⟨le_rfl, hpos.le⟩
  have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal ((A / 2 - ε) ^ 2 / δ))
      (𝓝[Set.Ioo (0 : ℝ) (A / 2 - 2 * κ)] 0)
      (𝓝 (ENNReal.ofReal (A ^ 2 * (A - 2 * κ) / (8 * κ)))) := by
    rw [← hlim_val]
    have hcont : Continuous (fun ε : ℝ => ENNReal.ofReal ((A / 2 - ε) ^ 2 / δ)) :=
      ENNReal.continuous_ofReal.comp
        (((continuous_const.sub continuous_id).pow 2).div_const δ)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨t_star, ht_star, hf_peak⟩ := hf_sup ε hε.1
  obtain ⟨_, t_1, ht_1, hf_drop⟩ :=
    cesaro_exists_drop_point hκ hA hf.continuous hf_nonneg hf_cesaro ht_star hε.1.le hε.2 hf_peak
  exact (cesaro_drop_interval_sq_lower_bound hκ hA hf ht_star hε.1.le hε.2
    hf_peak ht_1 hf_drop).2.2

/-- **Pure-Cesàro Cubic Lower Bound (Real Bochner-integral form):**
Under `IntegrableOn` on `(0, ∞)`, `A³ / (16κ) ≤ A²(A - 2κ) / (8κ) ≤ ∫_{t > 0} t |f'(t)|² 1_{f > 2κ}`. -/
theorem lemma_2_2A_cesaro_cubic_integral {κ A : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hA : 4 * κ < A) (hf : ContDiff ℝ 1 f)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hf_cesaro : ∀ T : ℝ, 0 < T → (1 / T) * (∫ t in (0 : ℝ)..T, f t) ≤ κ)
    (hf_sup : ∀ ε : ℝ, 0 < ε → ∃ t_star : ℝ, 0 < t_star ∧ A - ε ≤ f t_star)
    (hint : IntegrableOn (fun t => t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0))
      (Set.Ioi (0 : ℝ))) :
    A ^ 3 / (16 * κ) ≤ A ^ 2 * (A - 2 * κ) / (8 * κ) ∧
      A ^ 2 * (A - 2 * κ) / (8 * κ) ≤
        ∫ t in Set.Ioi (0 : ℝ), t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0) := by
  refine ⟨cesaro_cubic_algebraic_bound hκ hA, ?_⟩
  let δ := 2 * κ / (A - 2 * κ)
  have hdenom : 0 < A - 2 * κ := by linarith
  have hlim_val : (A / 2 - 0) ^ 2 / δ = A ^ 2 * (A - 2 * κ) / (8 * κ) := by
    dsimp [δ]
    field_simp [hdenom.ne', hκ.ne']
    ring
  have hne : (𝓝[Set.Ioo (0 : ℝ) (A / 2 - 2 * κ)] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have hpos : 0 < A / 2 - 2 * κ := by linarith
    rw [closure_Ioo hpos.ne]
    exact ⟨le_rfl, hpos.le⟩
  have htend : Tendsto (fun ε : ℝ => (A / 2 - ε) ^ 2 / δ)
      (𝓝[Set.Ioo (0 : ℝ) (A / 2 - 2 * κ)] 0)
      (𝓝 (A ^ 2 * (A - 2 * κ) / (8 * κ))) := by
    rw [← hlim_val]
    have hcont : Continuous (fun ε : ℝ => (A / 2 - ε) ^ 2 / δ) :=
      (((continuous_const.sub continuous_id).pow 2).div_const δ)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨t_star, ht_star, hf_peak⟩ := hf_sup ε hε.1
  exact cesaro_pointwise_integral_lower_bound hκ hA hf hf_nonneg hf_cesaro
    ht_star hε.1.le hε.2 hf_peak hint

/-! ## 3. Micro-Shell Quadratic Divergence Algebra -/

/-- Micro-shell synchronized focal peak inequality `4.116 * exp(-0.304) > 3.03 > 3`. -/
theorem microShell_peak_const_gt :
    (3 : ℝ) < 3.03 ∧ (3.03 : ℝ) < 4.116 * Real.exp (-0.304) := by
  refine ⟨by norm_num, ?_⟩
  have hcub := cubic_le_exp_neg (u := (304 / 1000 : ℝ)) (by norm_num)
  have harg : (-0.304 : ℝ) = -(304 / 1000 : ℝ) := by norm_num
  rw [harg]
  nlinarith

/-- Self-shell post-peak heat bound `1 / (2ⁿ Γ(n / 2 + 1)) < 95 / 1000` across all `n ≥ 3` -/
theorem microShell_self_decay_lt {n : ℕ} (hn : 3 ≤ n) :
    1 / ((2 : ℝ) ^ n * Real.Gamma ((n : ℝ) / 2 + 1)) < 95 / 1000 := by
  have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hdenom_pos : 0 < (2 : ℝ) ^ n * Real.Gamma ((n : ℝ) / 2 + 1) := by positivity
  rw [div_lt_iff₀ hdenom_pos]
  by_cases hn3 : n = 3
  · subst hn3
    have h52 : ((3 : ℕ) : ℝ) / 2 + 1 = 3 / 2 + 1 := by norm_num
    have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have hpi : (100 / 57 : ℝ) < √π := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [Real.pi_gt_d2]
    linarith
  · have hn4 : 4 ≤ n := by omega
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn4
    have hG1 : 1 ≤ Real.Gamma ((n : ℝ) / 2 + 1) := one_le_gamma_half_add_one n (by omega)
    nlinarith

/-- Off-shell disjoint-ball sum bound `(√2 / (5 * (3 / 4)))ⁿ < 55 / 1000` across all `n ≥ 3` -/
theorem microShell_off_shell_sum_lt {n : ℕ} (hn : 3 ≤ n) :
    (Real.sqrt 2 / (5 * (3 / 4 : ℝ))) ^ n < 55 / 1000 := by
  have hsqrt2 : Real.sqrt 2 < 71 / 50 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hbase_nonneg : 0 ≤ Real.sqrt 2 / (5 * (3 / 4 : ℝ)) := by positivity
  have hbase_lt : Real.sqrt 2 / (5 * (3 / 4 : ℝ)) < 38 / 100 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  calc
    (Real.sqrt 2 / (5 * (3 / 4 : ℝ))) ^ n < (38 / 100 : ℝ) ^ n :=
      pow_lt_pow_left₀ hbase_lt hbase_nonneg (by omega)
    _ ≤ (38 / 100 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ < 55 / 1000 := by norm_num

/-- Combined post-peak shell decay `< 0.15 < 2` for all `n ≥ 3`. -/
theorem microShell_post_peak_total_lt {n : ℕ} (hn : 3 ≤ n) :
    1 / ((2 : ℝ) ^ n * Real.Gamma ((n : ℝ) / 2 + 1)) +
      (Real.sqrt 2 / (5 * (3 / 4 : ℝ))) ^ n < 15 / 100 := by
  linarith [microShell_self_decay_lt hn, microShell_off_shell_sum_lt hn]

/-- Pointwise micro-shell Cauchy–Schwarz drop on `[T₀, T₀ + M_n² ε²]`: if `f` is `C¹` with
`f(T₀) ≥ 3κ` and `f(T₀ + M_n² ε²) ≤ 2κ`, then
`T₀ κ² / (M_n² ε²) ≤ ∫_{T₀}^{T₀ + M_n² ε²} t |f'(t)|² 1_{f(t) > 2κ} dt`. -/
theorem microShell_cauchy_schwarz_drop {κ T_0 M_n ε : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hT0 : 0 < T_0) (hM : 0 < M_n) (hε : 0 < ε)
    (hf : ContDiff ℝ 1 f) (hpeak : 3 * κ ≤ f T_0)
    (hdrop : f (T_0 + M_n ^ 2 * ε ^ 2) ≤ 2 * κ) :
    T_0 * κ ^ 2 / (M_n ^ 2 * ε ^ 2) ≤
      ∫ t in T_0..(T_0 + M_n ^ 2 * ε ^ 2),
        t * (if 2 * κ < f t then (deriv f t) ^ 2 else 0) := by
  have hne : (𝓝[Set.Ioo (0 : ℝ) (κ / 2)] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have hpos : 0 < κ / 2 := by positivity
    rw [closure_Ioo hpos.ne]
    exact ⟨le_rfl, hpos.le⟩
  have hlim_val : T_0 * (κ - 0) ^ 2 / (M_n ^ 2 * ε ^ 2) = T_0 * κ ^ 2 / (M_n ^ 2 * ε ^ 2) := by
    ring
  have htend : Tendsto (fun η : ℝ => T_0 * (κ - η) ^ 2 / (M_n ^ 2 * ε ^ 2))
      (𝓝[Set.Ioo (0 : ℝ) (κ / 2)] 0) (𝓝 (T_0 * κ ^ 2 / (M_n ^ 2 * ε ^ 2))) := by
    rw [← hlim_val]
    have hcont : Continuous (fun η : ℝ => T_0 * (κ - η) ^ 2 / (M_n ^ 2 * ε ^ 2)) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).div_const _
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hdt_pos : 0 < M_n ^ 2 * ε ^ 2 := by positivity
  have ht01 : T_0 < T_0 + M_n ^ 2 * ε ^ 2 := by linarith
  obtain ⟨_, h1⟩ := c1_above_threshold_drop_sq_bound (θ := 2 * κ) (M := 2 * κ + η) (B := 3 * κ)
    hf hT0 ht01 (by linarith [hη.1]) (by linarith [hη.2]) hpeak (by linarith [hη.1])
  have hsub1 : (T_0 + M_n ^ 2 * ε ^ 2) - T_0 = M_n ^ 2 * ε ^ 2 := by ring
  have hsub2 : 3 * κ - (2 * κ + η) = κ - η := by ring
  rw [hsub1, hsub2] at h1
  exact h1

/-- **Micro-Shell Cavity Square-Function Divergence:**
Normalizing the cavity square-function drop across `N_ε > 0` disjoint cavity balls of radius
`ε / (4n)` against total mass `m_ε ≤ κ N_ε ω_n (M_n ε)ⁿ` (`m_ε > 0`) at `T₀ = 4 / (n - 2)` yields
`C_n / ε²` with `C_n = 4 / ((n - 2)(4 n M_n)ⁿ M_n²) > 0`, which diverges to `+∞` as `ε ↓ 0`. -/
theorem obstruction_2_2_quadratic_divergence {n : ℕ} (hn : 3 ≤ n) {κ M_n : ℝ}
    (hκ : 0 < κ) (hM : 0 < M_n) :
    let C_n := 4 / (((n : ℝ) - 2) * (4 * (n : ℝ) * M_n) ^ n * M_n ^ 2)
    0 < C_n ∧
      (∀ (ε N_ε m_ε : ℝ), 0 < ε → 0 < N_ε → 0 < m_ε →
        m_ε ≤ κ * N_ε * omega_n n * (M_n * ε) ^ n →
        C_n / ε ^ 2 ≤
          (N_ε * omega_n n * (ε / (4 * (n : ℝ))) ^ n *
            ((4 / ((n : ℝ) - 2)) * κ ^ 2 / (M_n ^ 2 * ε ^ 2))) / (κ * m_ε)) ∧
      Tendsto (fun ε : ℝ => C_n / ε ^ 2) (𝓝[Set.Ioi 0] 0) atTop := by
  intro C_n
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_sub : 0 < (n : ℝ) - 2 := by linarith
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hCn_pos : 0 < C_n := by
    dsimp [C_n]
    positivity
  refine ⟨hCn_pos, ?_, ?_⟩
  · intro ε N_ε m_ε hε hN hm hm_le
    have homega : 0 < omega_n n := omega_n_pos n
    have hnum_pos : 0 ≤ N_ε * omega_n n * (ε / (4 * (n : ℝ))) ^ n *
        ((4 / ((n : ℝ) - 2)) * κ ^ 2 / (M_n ^ 2 * ε ^ 2)) := by positivity
    have hstep := div_le_div_of_nonneg_left hnum_pos (mul_pos hκ hm)
      (mul_le_mul_of_nonneg_left hm_le hκ.le)
    have hexact : (N_ε * omega_n n * (ε / (4 * (n : ℝ))) ^ n *
        ((4 / ((n : ℝ) - 2)) * κ ^ 2 / (M_n ^ 2 * ε ^ 2))) /
        (κ * (κ * N_ε * omega_n n * (M_n * ε) ^ n)) = C_n / ε ^ 2 := by
      dsimp [C_n]
      simp only [div_pow, mul_pow]
      field_simp [hκ.ne', hN.ne', homega.ne', hM.ne', hε.ne', hn_pos.ne', hn_sub.ne']
    exact hexact ▸ hstep
  · have ht0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    have hsq_zero : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[Set.Ioi 0] 0) (𝓝[Set.Ioi 0] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨ht0.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact sq_pos_of_pos hε
    have hinv_top : Tendsto (fun ε : ℝ => (ε ^ 2)⁻¹) (𝓝[Set.Ioi 0] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsq_zero
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hCn_pos hinv_top

/-! ## 4. Thue–Morse Generating Identities & Parabolic Cantor Phased Array -/

/-- Number of `true` bits (`1`-bits) in a length-`J` binary bitstring `r: Fin J → Bool`. -/
def bitCount {J : ℕ} (r : Fin J → Bool) : ℕ :=
  ∑ j : Fin J, if r j then 1 else 0

/-- Binary parity (`Thue–Morse` bit) of `r: Fin J → Bool`: `true` iff `bitCount r` is odd. -/
def parity {J : ℕ} (r : Fin J → Bool) : Bool :=
  decide (bitCount r % 2 = 1)

/-- Dyadic base-2 spatial coordinate `x_r = ∑_{j=0}^{J-1} r_j 2^{-(j+1)} ∈ [0, 1)`. -/
noncomputable def xBase2 {J : ℕ} (r : Fin J → Bool) : ℝ :=
  ∑ j : Fin J, if r j then (2 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0

/-- Base-4 parabolic clock `s(r) = ∑_{j=0}^{J-1} r_j 4^{-(j+1)} ∈ [0, 1/3)`. -/
noncomputable def sBase4 {J : ℕ} (r : Fin J → Bool) : ℝ :=
  ∑ j : Fin J, if r j then (4 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0

/-- Even-parity cousin sub-collection `ℬ_k(q)` at scale `k < J`: all even-parity leaves agreeing
with `q` on bits `< k` and having bit `k` equal to `false` (`0`). -/
def cousinBlock {J : ℕ} (q : Fin J → Bool) (k : ℕ) (hk : k < J) : Finset (Fin J → Bool) :=
  Finset.univ.filter (fun r =>
    parity r = false ∧ (∀ j : Fin J, (j : ℕ) < k → r j = q j) ∧ r ⟨k, hk⟩ = false)

/-- Flipping bit `i` of `r: Fin J → Bool`. -/
def flipBit {J : ℕ} (i : Fin J) (r : Fin J → Bool) : Fin J → Bool :=
  Function.update r i (!r i)

theorem flipBit_involutive {J : ℕ} (i : Fin J) (r : Fin J → Bool) :
    flipBit i (flipBit i r) = r := by
  ext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

theorem parity_flipBit {J : ℕ} (i : Fin J) (r : Fin J → Bool) :
    parity (flipBit i r) = !parity r := by
  have hsum : bitCount (flipBit i r) + bitCount r =
      2 * (∑ j ∈ Finset.univ.erase i, if r j then 1 else 0) + 1 := by
    unfold bitCount
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : (∑ x ∈ Finset.univ.erase i, if flipBit i r x then 1 else 0) =
        ∑ x ∈ Finset.univ.erase i, if r x then 1 else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [flipBit, hne]
    rw [hrest]
    have hi : flipBit i r i = !r i := by simp [flipBit]
    rw [hi]
    cases r i <;> simp <;> omega
  unfold parity
  rcases Nat.mod_two_eq_zero_or_one (bitCount r) with hmod | hmod
  · have hmod' : bitCount (flipBit i r) % 2 = 1 := by omega
    simp [hmod, hmod']
  · have hmod' : bitCount (flipBit i r) % 2 = 0 := by omega
    simp [hmod, hmod']

/-- Adding `2^J` to `m < 2^J` increments the binary digit sum `(Nat.digits 2 m).sum` by `1`. -/
theorem digits_two_sum_add_two_pow :
    ∀ (J m : ℕ), m < 2 ^ J → (Nat.digits 2 (m + 2 ^ J)).sum = (Nat.digits 2 m).sum + 1
  | 0, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp
  | J + 1, m, hm => by
    have hpos : 0 < m + 2 ^ (J + 1) := by positivity
    rw [Nat.digits_of_two_le_of_pos le_rfl hpos, List.sum_cons]
    have h2 : m + 2 ^ (J + 1) = m + 2 ^ J * 2 := by ring
    have hmod : (m + 2 ^ (J + 1)) % 2 = m % 2 := by
      rw [h2, Nat.add_mul_mod_self_right]
    have hdiv : (m + 2 ^ (J + 1)) / 2 = m / 2 + 2 ^ J := by
      rw [h2, Nat.add_mul_div_right _ _ (by omega)]
    have hm_div : m / 2 < 2 ^ J := by
      rw [pow_succ] at hm
      omega
    rw [hmod, hdiv, digits_two_sum_add_two_pow J (m / 2) hm_div]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Nat.digits_of_two_le_of_pos le_rfl (Nat.pos_of_ne_zero hm0), List.sum_cons]
      omega

/-- **Headline Theorem (Thue–Morse Product Generating Polynomial Identity, integer form):**
`∏_{j=0}^{J-1} (1 - z^{2^j}) = ∑_{m=0}^{2^J - 1} (-1)^{popcount(m)} z^m`, where `(Nat.digits 2 m).sum`
is the exact base-2 popcount of `m`. -/
theorem thueMorse_prod_eq_sum_digits (J : ℕ) (z : ℝ) :
    ∏ j ∈ Finset.range J, (1 - z ^ (2 ^ j)) =
      ∑ m ∈ Finset.range (2 ^ J), (-1 : ℝ) ^ (Nat.digits 2 m).sum * z ^ m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, mul_two, Finset.sum_range_add]
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hsecond : (∑ x ∈ Finset.range (2 ^ J),
        (-1 : ℝ) ^ (Nat.digits 2 (2 ^ J + x)).sum * z ^ (2 ^ J + x)) =
        -(∑ x ∈ Finset.range (2 ^ J),
          (-1 : ℝ) ^ (Nat.digits 2 x).sum * z ^ x * z ^ (2 ^ J)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < 2 ^ J := Finset.mem_range.1 hm
      rw [add_comm (2 ^ J) m, digits_two_sum_add_two_pow J m hm_lt, pow_succ, pow_add]
      ring
    rw [hsecond, sub_eq_add_neg]

/-- **Headline Theorem (Thue–Morse Product Generating Polynomial Identity, `Fin J → Bool` form):**
`∏_{j: Fin J} (1 - z^{2^j}) = ∑_{r: Fin J → Bool} (-1)^{parity(r)} z^{∑ r_j 2^j}`. -/
theorem thueMorse_prod_eq_sum_bool (J : ℕ) (z : ℝ) :
    ∏ j : Fin J, (1 - z ^ (2 ^ (j : ℕ))) =
      ∑ r : Fin J → Bool,
        (if parity r then (-1 : ℝ) else 1) * z ^ (∑ j : Fin J, if r j then 2 ^ (j : ℕ) else 0) := by
  have hbit : ∀ {K : ℕ} (r : Fin K → Bool),
      (if parity r then (-1 : ℝ) else 1) = (-1 : ℝ) ^ bitCount r := by
    intro K r
    unfold parity
    rcases Nat.even_or_odd' (bitCount r) with ⟨k, hk | hk⟩
    · have hm : bitCount r % 2 = 0 := by omega
      rw [decide_eq_false (by omega), hk]
      simp [pow_mul]
    · have hm : bitCount r % 2 = 1 := by omega
      rw [decide_eq_true hm, hk]
      simp [pow_add, pow_mul]
  simp_rw [hbit]
  induction J with
  | zero =>
    simp [bitCount]
  | succ J ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hsnoc : ∀ (b : Bool) (r : Fin J → Bool),
        (Fin.snocEquiv (fun _ : Fin (J + 1) => Bool)) (b, r) = Fin.snoc r b :=
      fun _ _ => rfl
    rw [← (Fin.snocEquiv (fun _ : Fin (J + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool, hsnoc true r, hsnoc false r]
    have hcnt_t : bitCount (Fin.snoc r true : Fin (J + 1) → Bool) = bitCount r + 1 := by
      unfold bitCount
      rw [Fin.sum_univ_castSucc]
      simp
    have hcnt_f : bitCount (Fin.snoc r false : Fin (J + 1) → Bool) = bitCount r := by
      unfold bitCount
      rw [Fin.sum_univ_castSucc]
      simp
    have hexp_t : (∑ j : Fin (J + 1),
        if (Fin.snoc r true : Fin (J + 1) → Bool) j then 2 ^ (j : ℕ) else 0) =
        (∑ j : Fin J, if r j then 2 ^ (j : ℕ) else 0) + 2 ^ J := by
      rw [Fin.sum_univ_castSucc]
      simp
    have hexp_f : (∑ j : Fin (J + 1),
        if (Fin.snoc r false : Fin (J + 1) → Bool) j then 2 ^ (j : ℕ) else 0) =
        (∑ j : Fin J, if r j then 2 ^ (j : ℕ) else 0) := by
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hcnt_t, hcnt_f, hexp_t, hexp_f, pow_succ, pow_add]
    ring

/-- **Headline Theorem (Exact Even/Odd Thue–Morse Leaf Cardinalities `= 2^{J - 1}` for `J ≥ 1`):**
Both `{r: Fin J → Bool | parity r = false}` and `{q: Fin J → Bool | parity q = true}` have
exact cardinality `2 ^ (J - 1)`. -/
theorem card_parity_false_and_true {J : ℕ} (hJ : 1 ≤ J) :
    (Finset.univ.filter (fun r : Fin J → Bool => parity r = false)).card = 2 ^ (J - 1) ∧
      (Finset.univ.filter (fun q : Fin J → Bool => parity q = true)).card = 2 ^ (J - 1) := by
  let i0 : Fin J := ⟨J - 1, by omega⟩
  set E := Finset.univ.filter (fun r : Fin J → Bool => parity r = false)
  set O := Finset.univ.filter (fun q : Fin J → Bool => parity q = true)
  have hbij : E.card = O.card := by
    refine Finset.card_bij (fun r _ => flipBit i0 r) ?_ ?_ ?_
    · intro r hr
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [parity_flipBit, hr]
      rfl
    · intro r1 _ r2 _ heq
      have := congrArg (flipBit i0) heq
      simpa [flipBit_involutive] using this
    · intro q hq
      refine ⟨flipBit i0 q, ?_, flipBit_involutive i0 q⟩
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [parity_flipBit, hq]
      rfl
  have hsum : E.card + O.card = 2 ^ J := by
    have hcompl : O = Finset.univ.filter (fun r : Fin J → Bool => ¬(parity r = false)) := by
      ext r; simp [O]
    rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    simp
  have hpow : 2 ^ J = 2 * 2 ^ (J - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hJ, pow_succ']
  rw [hpow] at hsum
  generalize E.card = cE at hbij hsum
  generalize O.card = cO at hbij hsum
  generalize 2 ^ (J - 1) = p at hsum
  omega

/-- **Headline Theorem (Exact Half-Density Cousin Block Cardinality):**
For `J ≥ 2`, any leaf `q: Fin J → Bool`, and any scale `k < J - 1` (`hk: k < J`), the terminal
bit `r_{J-1}` varies freely to match even parity, so `(cousinBlock q k hk).card = 2^{J - 1 - (k + 1)}`. -/
theorem card_cousinBlock {J : ℕ} (_hJ : 2 ≤ J) (q : Fin J → Bool)
    {k : ℕ} (hk_lt : k < J - 1) (hk : k < J := by omega) :
    (cousinBlock q k hk).card = 2 ^ (J - 1 - (k + 1)) := by
  let P : (Fin J → Bool) → Prop :=
    fun r => (∀ j : Fin J, (j : ℕ) < k → r j = q j) ∧ r ⟨k, hk⟩ = false
  set B_all := Finset.univ.filter P
  set B_even := cousinBlock q k hk
  set B_odd := Finset.univ.filter (fun r : Fin J → Bool => parity r = true ∧ P r)
  let i_last : Fin J := ⟨J - 1, by omega⟩
  have hflip_P : ∀ r : Fin J → Bool, P r → P (flipBit i_last r) := by
    intro r ⟨hpre, hmid⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj_ne : j ≠ i_last := by
        intro heq; subst heq; dsimp [i_last] at hj; omega
      simpa [flipBit, hj_ne] using hpre j hj
    · have hk_ne : (⟨k, hk⟩ : Fin J) ≠ i_last := by
        intro heq
        have : k = J - 1 := congrArg Fin.val heq
        omega
      simpa [flipBit, hk_ne] using hmid
  have hbij_eo : B_even.card = B_odd.card := by
    refine Finset.card_bij (fun r _ => flipBit i_last r) ?_ ?_ ?_
    · intro r hr
      simp only [B_even, cousinBlock, B_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨by rw [parity_flipBit, hr.1]; rfl, hflip_P r ⟨hr.2.1, hr.2.2⟩⟩
    · intro r1 _ r2 _ heq
      have := congrArg (flipBit i_last) heq
      simpa [flipBit_involutive] using this
    · intro r hr
      refine ⟨flipBit i_last r, ?_, flipBit_involutive i_last r⟩
      simp only [B_even, cousinBlock, B_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hp := hflip_P r hr.2
      exact ⟨by rw [parity_flipBit, hr.1]; rfl, hp.1, hp.2⟩
  have hpart : B_even.card + B_odd.card = B_all.card := by
    have hev : B_even = B_all.filter (fun r => parity r = false) := by
      ext r; simp [B_even, cousinBlock, B_all, P, and_comm, and_left_comm]
    have hod : B_odd = B_all.filter (fun r => ¬(parity r = false)) := by
      ext r; simp [B_odd, B_all, P, and_comm]
    rw [hev, hod, Finset.card_filter_add_card_filter_not]
  have hall_card : B_all.card = 2 ^ (J - (k + 1)) := by
    let mkLeaf : (Fin (J - (k + 1)) → Bool) → (Fin J → Bool) := fun s j =>
      if h1 : (j : ℕ) < k then q j
      else if _h2 : (j : ℕ) = k then false
      else s ⟨(j : ℕ) - (k + 1), by omega⟩
    have hcard_univ : (Finset.univ : Finset (Fin (J - (k + 1)) → Bool)).card =
        2 ^ (J - (k + 1)) := by
      rw [Finset.card_univ]; simp
    rw [← hcard_univ]
    symm
    refine Finset.card_bij (fun s _ => mkLeaf s) ?_ ?_ ?_
    · intro s _
      simp only [B_all, P, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun j hj => by simp [mkLeaf, hj], by simp [mkLeaf]⟩
    · intro s1 _ s2 _ heq
      ext m
      have hm_lt : k + 1 + (m : ℕ) < J := by omega
      have hval := congrFun heq ⟨k + 1 + (m : ℕ), hm_lt⟩
      have hnot1 : ¬(k + 1 + (m : ℕ) < k) := by omega
      have hnot2 : ¬(k + 1 + (m : ℕ) = k) := by omega
      have hidx : k + 1 + (m : ℕ) - (k + 1) = (m : ℕ) := by omega
      simpa [mkLeaf, hnot1, hnot2, hidx] using hval
    · intro r hr
      simp only [B_all, P, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨fun m => r ⟨k + 1 + (m : ℕ), by omega⟩, Finset.mem_univ _, ?_⟩
      ext j
      dsimp [mkLeaf]
      split_ifs with h1 h2
      · exact (hr.1 j h1).symm
      · have hj_eq : j = ⟨k, hk⟩ := Fin.ext h2
        rw [hj_eq, hr.2]
      · congr 1
        ext
        dsimp
        omega
  have hpow : 2 ^ (J - (k + 1)) = 2 * 2 ^ (J - 1 - (k + 1)) := by
    have hge : 1 ≤ J - (k + 1) := by omega
    have hsub : J - (k + 1) - 1 = J - 1 - (k + 1) := by omega
    conv_lhs => rw [← Nat.sub_add_cancel hge, pow_succ', hsub]
  rw [hpow] at hall_card
  generalize B_even.card = cE at hbij_eo hpart
  generalize B_odd.card = cO at hbij_eo hpart
  generalize B_all.card = cA at hpart hall_card
  generalize 2 ^ (J - 1 - (k + 1)) = p at hall_card
  omega

/-- Finite geometric tail identity `∑_{m=a}^{b-1} r^{-(m+1)} = (r^{-a} - r^{-b}) / (r - 1)` for `r > 1`. -/
theorem geom_tail_zpow_sum {r : ℝ} (hr : 1 < r) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, r ^ (-((m : ℕ) + 1 : ℤ)) =
      (r ^ (-(a : ℤ)) - r ^ (-(b : ℤ))) / (r - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    have hr0 : r ≠ 0 := by linarith
    have hr1 : r - 1 ≠ 0 := by linarith
    have hstep : r ^ (-((b : ℕ) + 1 : ℤ)) * r = r ^ (-(b : ℤ)) := by
      rw [← zpow_add_one₀ hr0]
      congr 1
      omega
    have hcast : (-(↑(b + 1) : ℤ)) = -((b : ℕ) + 1 : ℤ) := by push_cast; ring
    rw [hcast, ← hstep]
    field_simp [hr1]
    ring

/-- Generalized weighted difference bound between `q` (with `q_k = true`) and a cousin leaf `r`
agreeing with `q` below `k` and having `r_k = false`. -/
theorem base_coord_diff_bounds {J : ℕ} {q r : Fin J → Bool} {k : ℕ} (hk : k < J)
    (hpre : ∀ j : Fin J, (j : ℕ) < k → r j = q j)
    (hqk : q ⟨k, hk⟩ = true) (hrk : r ⟨k, hk⟩ = false)
    {b : ℝ} (hb : 1 < b) :
    let S := ∑ j : Fin J, ((if q j then b ^ (-((j : ℕ) + 1 : ℤ)) else 0) -
        (if r j then b ^ (-((j : ℕ) + 1 : ℤ)) else 0))
    let tail := (b ^ (-((k : ℕ) + 1 : ℤ)) - b ^ (-(J : ℤ))) / (b - 1)
    b ^ (-((k : ℕ) + 1 : ℤ)) - tail ≤ S ∧ S ≤ b ^ (-((k : ℕ) + 1 : ℤ)) + tail := by
  intro S tail
  let term : Fin J → ℝ := fun j =>
    (if q j then b ^ (-((j : ℕ) + 1 : ℤ)) else 0) -
      (if r j then b ^ (-((j : ℕ) + 1 : ℤ)) else 0)
  have hb0 : 0 < b := by linarith
  have hS_split : S = b ^ (-((k : ℕ) + 1 : ℤ)) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin J => k < (j : ℕ)), term j := by
    change ∑ j : Fin J, term j = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨k, hk⟩)]
    have hk_term : term ⟨k, hk⟩ = b ^ (-((k : ℕ) + 1 : ℤ)) := by
      simp [term, hqk, hrk]
    rw [hk_term]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ⟨k, hk⟩)
      (fun j : Fin J => k < (j : ℕ))]
    have hzero : ∑ j ∈ (Finset.univ.erase ⟨k, hk⟩).filter (fun j : Fin J => ¬(k < (j : ℕ))),
        term j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hj_ne : (j : ℕ) ≠ k := fun h => hj.1 (Fin.ext h)
      have hj_lt : (j : ℕ) < k := by omega
      simp [term, hpre j hj_lt]
    rw [hzero, add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · exact fun h => h.2
    · intro hlt
      exact ⟨fun heq => by subst heq; exact Nat.lt_irrefl k hlt, hlt⟩
  have htail_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin J => k < (j : ℕ)),
      b ^ (-((j : ℕ) + 1 : ℤ)) = tail := by
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin J => k < (j : ℕ)),
        b ^ (-((j : ℕ) + 1 : ℤ)) = ∑ m ∈ Finset.Ico (k + 1) J, b ^ (-((m : ℕ) + 1 : ℤ)) := by
      refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.2 ⟨by omega, j.isLt⟩
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro m hm
        rcases Finset.mem_Ico.1 hm with ⟨hm1, hm2⟩
        exact ⟨⟨m, hm2⟩, by simp; omega, rfl⟩
    rw [hbij, geom_tail_zpow_sum hb (by omega)]
    simp [tail]
  have habs : ∀ j : Fin J, |term j| ≤ b ^ (-((j : ℕ) + 1 : ℤ)) := by
    intro j
    have hpos : 0 ≤ b ^ (-((j : ℕ) + 1 : ℤ)) := zpow_nonneg hb0.le _
    dsimp [term]
    cases q j <;> cases r j
    · change |(0 : ℝ) - 0| ≤ _; rw [sub_zero, abs_zero]; exact hpos
    · change |(0 : ℝ) - b ^ (-((j : ℕ) + 1 : ℤ))| ≤ _; rw [zero_sub, abs_neg, abs_of_nonneg hpos]
    · change |b ^ (-((j : ℕ) + 1 : ℤ)) - 0| ≤ _; rw [sub_zero, abs_of_nonneg hpos]
    · change |b ^ (-((j : ℕ) + 1 : ℤ)) - b ^ (-((j : ℕ) + 1 : ℤ))| ≤ _
      rw [sub_self, abs_zero]; exact hpos
  have hup : ∑ j ∈ Finset.univ.filter (fun j : Fin J => k < (j : ℕ)), term j ≤ tail := by
    rw [← htail_sum]
    exact Finset.sum_le_sum fun j _ => (le_abs_self _).trans (habs j)
  have hlo : -tail ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin J => k < (j : ℕ)), term j := by
    rw [← htail_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => neg_le_of_abs_le (habs j)
  rw [hS_split]
  exact ⟨by linarith, by linarith⟩

/-- Numerical constant `(√3 / (4 √π)) exp(-3/2) > 545 / 10000` (`= 0.05450`) in the 1D heat-kernel
octave lower bound. -/
theorem heat1D_octave_const_gt :
    (545 / 10000 : ℝ) < (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) * Real.exp (-3 / 2) := by
  have hsqrt3 : (173205 / 100000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h4sqrtpi_pos : 0 < 4 * Real.sqrt Real.pi := by positivity
  have h4sqrtpi : 4 * Real.sqrt Real.pi < 708985 / 100000 := by
    have hpi_sqrt : Real.sqrt Real.pi < 708985 / 400000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_d6]
    linarith
  have hpref : (173205 / 708985 : ℝ) < Real.sqrt 3 / (4 * Real.sqrt Real.pi) := by
    have hstep1 : (173205 / 100000 : ℝ) / (708985 / 100000) <
        (173205 / 100000 : ℝ) / (4 * Real.sqrt Real.pi) :=
      div_lt_div_of_pos_left (by norm_num) h4sqrtpi_pos h4sqrtpi
    have hstep2 : (173205 / 100000 : ℝ) / (4 * Real.sqrt Real.pi) <
        Real.sqrt 3 / (4 * Real.sqrt Real.pi) :=
      div_lt_div_of_pos_right hsqrt3 h4sqrtpi_pos
    have hsimp : (173205 / 100000 : ℝ) / (708985 / 100000) = 173205 / 708985 := by norm_num
    exact hsimp ▸ hstep1.trans hstep2
  have hcub := cubic_le_exp_neg (u := (3 / 32 : ℝ)) (by norm_num)
  have hbase : (59671 / 65536 : ℝ) ≤ Real.exp (-(3 / 32 : ℝ)) := by linarith
  have hexp16 : ((59671 / 65536 : ℝ) ^ 16) ≤ Real.exp (-3 / 2) := by
    have hp := pow_le_pow_left₀ (by norm_num) hbase 16
    have hexp_pow : Real.exp (-(3 / 32 : ℝ)) ^ 16 = Real.exp (-3 / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    exact hexp_pow ▸ hp
  have hexp_pos : 0 < Real.exp (-3 / 2) := Real.exp_pos _
  have hnum : (545 / 10000 : ℝ) < (173205 / 708985) * (59671 / 65536) ^ 16 := by norm_num
  calc
    (545 / 10000 : ℝ) < (173205 / 708985) * (59671 / 65536) ^ 16 := hnum
    _ ≤ (173205 / 708985) * Real.exp (-3 / 2) :=
      mul_le_mul_of_nonneg_left hexp16 (by norm_num)
    _ < (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) * Real.exp (-3 / 2) :=
      mul_lt_mul_of_pos_right hpref hexp_pos

/-- **Spatial, Base-4 Parabolic, & 1D Heat-Kernel Octave Lower Bound:**
For `J ≥ 2`, any leaf `q`, any scale `k < J - 1` (`hk: k < J`) with `q ⟨k, hk⟩ = true`, any
`r ∈ cousinBlock q k hk`, `y₁ ∈ [xBase2 r, xBase2 r + 2⁻ᴶ)`, `x₁ ∈ [xBase2 q, xBase2 q + 2⁻ᴶ)`,
and `|u| ≤ (1/24) 4⁻ᴶ`, setting `τ = sBase4 q + (1/6) 4⁻ᴶ - (sBase4 r + u)` gives:
1. `0 < x₁ - y₁ ≤ 2 · 2^{-(k+1)}`,
2. `(2/3) · 4^{-(k+1)} < τ < (4/3) · 4^{-(k+1)}`,
3. `(4πτ)^{-1/2} exp(-(x₁ - y₁)² / (4τ)) > 0.05450 · 2^{k+1}`. -/
theorem thueMorse_spatial_and_parabolic_sandwich {J : ℕ} (_hJ : 2 ≤ J)
    {q r : Fin J → Bool} {k : ℕ} (_hk_lt : k < J - 1) (hk : k < J := by omega)
    (hqk : q ⟨k, hk⟩ = true) (hr : r ∈ cousinBlock q k hk)
    {x_1 y_1 u : ℝ}
    (hy1 : y_1 ∈ Set.Ico (xBase2 r) (xBase2 r + (2 : ℝ) ^ (-(J : ℤ))))
    (hx1 : x_1 ∈ Set.Ico (xBase2 q) (xBase2 q + (2 : ℝ) ^ (-(J : ℤ))))
    (hu : |u| ≤ (1 / 24 : ℝ) * (4 : ℝ) ^ (-(J : ℤ))) :
    let τ := sBase4 q + (1 / 6 : ℝ) * (4 : ℝ) ^ (-(J : ℤ)) - (sBase4 r + u)
    (0 < x_1 - y_1 ∧ x_1 - y_1 ≤ 2 * (2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) ∧
      ((2 / 3 : ℝ) * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) < τ ∧
        τ < (4 / 3 : ℝ) * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) ∧
      (545 / 10000 : ℝ) * (2 : ℝ) ^ (k + 1) <
        (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x_1 - y_1) ^ 2 / (4 * τ)) := by
  intro τ
  simp only [cousinBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rcases hr with ⟨_, hpre, hrk⟩
  have hx_diff : xBase2 q - xBase2 r =
      ∑ j : Fin J, ((if q j then (2 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0) -
        (if r j then (2 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0)) := by
    simp [xBase2, Finset.sum_sub_distrib]
  obtain ⟨hx_lo, hx_hi⟩ := base_coord_diff_bounds hk hpre hqk hrk (b := 2) (by norm_num)
  rw [← hx_diff] at hx_lo hx_hi
  have hspatial_pos : 0 < x_1 - y_1 := by linarith [hx1.1, hy1.2, hx_lo]
  have hspatial_hi : x_1 - y_1 ≤ 2 * (2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) := by
    linarith [hx1.2, hy1.1, hx_hi]
  have hs_diff : sBase4 q - sBase4 r =
      ∑ j : Fin J, ((if q j then (4 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0) -
        (if r j then (4 : ℝ) ^ (-((j : ℕ) + 1 : ℤ)) else 0)) := by
    simp [sBase4, Finset.sum_sub_distrib]
  obtain ⟨hs_lo, hs_hi⟩ := base_coord_diff_bounds hk hpre hqk hrk (b := 4) (by norm_num)
  rw [← hs_diff] at hs_lo hs_hi
  have h4J_pos : 0 < (4 : ℝ) ^ (-(J : ℤ)) := zpow_pos (by norm_num) _
  have hu_bounds := abs_le.1 hu
  have hτ_lo : (2 / 3 : ℝ) * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) < τ := by
    dsimp [τ]
    linarith [hs_lo, hu_bounds.2, h4J_pos]
  have hτ_hi : τ < (4 / 3 : ℝ) * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) := by
    dsimp [τ]
    linarith [hs_hi, hu_bounds.1, h4J_pos]
  have h4k_pos : 0 < (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) := zpow_pos (by norm_num) _
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ_lo
  have h24_rel : ((2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) ^ 2 = (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
    conv_rhs => rw [h4, ← zpow_mul]
    congr 1
    ring
  have hsq_le : (x_1 - y_1) ^ 2 ≤ 4 * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) := by
    have hsq := pow_le_pow_left₀ hspatial_pos.le hspatial_hi 2
    calc
      (x_1 - y_1) ^ 2 ≤ (2 * (2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) ^ 2 := hsq
      _ = 4 * ((2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) ^ 2 := by ring
      _ = 4 * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) := by rw [h24_rel]
  have hexp_gt : Real.exp (-3 / 2) < Real.exp (-(x_1 - y_1) ^ 2 / (4 * τ)) := by
    refine Real.exp_lt_exp.2 ?_
    have hquot : (x_1 - y_1) ^ 2 / (4 * τ) < 3 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      calc
        (x_1 - y_1) ^ 2 ≤ 4 * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) := hsq_le
        _ = (3 / 2 : ℝ) * (4 * ((2 / 3 : ℝ) * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)))) := by ring
        _ < (3 / 2 : ℝ) * (4 * τ) := by nlinarith
    rw [neg_div, neg_div]
    linarith
  have hpref_gt : (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) * (2 : ℝ) ^ (k + 1) <
      (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) := by
    have h4piτ_pos : 0 < 4 * Real.pi * τ := by positivity
    have hrpow : (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (4 * Real.pi * τ))⁻¹ := by
      rw [Real.rpow_neg h4piτ_pos.le, ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have h2k_pos : 0 < (2 : ℝ) ^ (k + 1) := by positivity
    have h4k_eq : (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) = (((2 : ℝ) ^ (k + 1))⁻¹) ^ 2 := by
      rw [← h24_rel, zpow_neg, zpow_add_one₀ (by norm_num), zpow_natCast, pow_succ]
      ring
    have hsqrt_lt : Real.sqrt (4 * Real.pi * τ) <
        (4 * Real.sqrt Real.pi / Real.sqrt 3) * ((2 : ℝ) ^ (k + 1))⁻¹ := by
      have hlt_prod : 4 * Real.pi * τ <
          ((4 * Real.sqrt Real.pi / Real.sqrt 3) * ((2 : ℝ) ^ (k + 1))⁻¹) ^ 2 := by
        have hsq_rhs : ((4 * Real.sqrt Real.pi / Real.sqrt 3) * ((2 : ℝ) ^ (k + 1))⁻¹) ^ 2 =
            4 * Real.pi * ((4 / 3 : ℝ) * (4 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
            Real.sq_sqrt (by norm_num), ← h4k_eq]
          ring
        rw [hsq_rhs]
        exact mul_lt_mul_of_pos_left hτ_hi (by positivity)
      exact (Real.sqrt_lt' (by positivity)).2 hlt_prod
    have hinv_gt := inv_strictAnti₀ (Real.sqrt_pos.2 h4piτ_pos) hsqrt_lt
    have hinv_simp : ((4 * Real.sqrt Real.pi / Real.sqrt 3) * ((2 : ℝ) ^ (k + 1))⁻¹)⁻¹ =
        (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) * (2 : ℝ) ^ (k + 1) := by
      field_simp [Real.pi_pos.ne', h2k_pos.ne']
    exact hinv_simp ▸ hinv_gt
  have hprod : (545 / 10000 : ℝ) * (2 : ℝ) ^ (k + 1) <
      (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x_1 - y_1) ^ 2 / (4 * τ)) := by
    have h2k_pos : 0 < (2 : ℝ) ^ (k + 1) := by positivity
    calc
      (545 / 10000 : ℝ) * (2 : ℝ) ^ (k + 1) <
          ((Real.sqrt 3 / (4 * Real.sqrt Real.pi)) * Real.exp (-3 / 2)) * (2 : ℝ) ^ (k + 1) :=
        mul_lt_mul_of_pos_right heat1D_octave_const_gt h2k_pos
      _ = ((Real.sqrt 3 / (4 * Real.sqrt Real.pi)) * (2 : ℝ) ^ (k + 1)) * Real.exp (-3 / 2) := by
        ring
      _ < (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x_1 - y_1) ^ 2 / (4 * τ)) :=
        mul_lt_mul'' hpref_gt hexp_gt (by positivity) (Real.exp_pos _).le
  exact ⟨⟨hspatial_pos, hspatial_hi⟩, ⟨hτ_lo, hτ_hi⟩, hprod⟩

/-- **Headline Theorem (Transverse `(n - 1)`-Cube Heat Survival `> 7/9 > 0.777` for all `n ≥ 3`):** -/
theorem transverse_cube_survival_gt {n : ℕ} (hn : 3 ≤ n) :
    (777 / 1000 : ℝ) < 7 / 9 ∧ (7 / 9 : ℝ) < (1 - ((n : ℝ) ^ 2)⁻¹) ^ (n - 1) := by
  refine ⟨by norm_num, ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn4
  · norm_num
  · have hn_ge4 : 4 ≤ n := hn4
    have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
    have hx0 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
    have hx1 : ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      nlinarith
    have hbern := one_sub_mul_le_pow_sub hx0 hx1 (n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hbern
    have hgt : (7 / 9 : ℝ) < 1 - ((n : ℝ) - 1) * ((n : ℝ) ^ 2)⁻¹ := by
      have hsq_pos : 0 < (n : ℝ) ^ 2 := by positivity
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt',
        mul_inv_lt_iff₀ hsq_pos]
      nlinarith
    exact hgt.trans_le hbern

/-- **Headline Theorem (Extruded Slab Volume Preservation `> exp(-4/5) > 0.449` for all `n ≥ 3`):** -/
theorem slab_volume_preservation_gt {n : ℕ} (hn : 3 ≤ n) :
    (449 / 1000 : ℝ) < Real.exp (-4 / 5) ∧
      Real.exp (-4 / 5) < (1 - (4 / 5 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  constructor
  · have hcub := cubic_le_exp_neg (u := (1 / 10 : ℝ)) (by norm_num)
    have hbase : (5429 / 6000 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by linarith
    have hp := pow_le_pow_left₀ (by norm_num) hbase 8
    have hexp8 : Real.exp (-(1 / 10 : ℝ)) ^ 8 = Real.exp (-4 / 5) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    have hnum : (449 / 1000 : ℝ) < (5429 / 6000) ^ 8 := by norm_num
    exact hnum.trans_le (hexp8 ▸ hp)
  · have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have hn_pos : 0 < (n : ℝ) := by linarith
    let u := (4 / 5 : ℝ) / ((n : ℝ) - 1)
    have hu_pos : 0 ≤ u := by positivity
    have hq := exp_neg_le_quad hu_pos
    have hstep_lt : 1 - u + u ^ 2 / 2 < 1 - (4 / 5 : ℝ) / (n : ℝ) := by
      have hdiff : (1 - (4 / 5 : ℝ) / (n : ℝ)) - (1 - u + u ^ 2 / 2) =
          (4 / 5 : ℝ) * ((6 / 5 : ℝ) * (n : ℝ) - 2) / (2 * (n : ℝ) * ((n : ℝ) - 1) ^ 2) := by
        dsimp [u]
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      have hpos_rhs : 0 < (4 / 5 : ℝ) * ((6 / 5 : ℝ) * (n : ℝ) - 2) /
          (2 * (n : ℝ) * ((n : ℝ) - 1) ^ 2) := by
        have hnum_pos : 0 < (6 / 5 : ℝ) * (n : ℝ) - 2 := by linarith
        positivity
      linarith
    have hbase_lt : Real.exp (-u) < 1 - (4 / 5 : ℝ) / (n : ℝ) := hq.trans_lt hstep_lt
    have hp := pow_lt_pow_left₀ hbase_lt (Real.exp_pos _).le (by omega : n - 1 ≠ 0)
    have hexp_pow : Real.exp (-u) ^ (n - 1) = Real.exp (-4 / 5) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      dsimp [u]
      field_simp [hn1_pos.ne']
    exact hexp_pow ▸ hp

/-- Canonical odd-parity completion of a `(J - 1)`-bit prefix (`J ≥ 1`), setting bit `J - 1` so
that the full leaf has `parity = true`. -/
private def oddLeafOfPrefix {J : ℕ} (hJ : 1 ≤ J) (p : Fin (J - 1) → Bool) : Fin J → Bool :=
  let r0 : Fin J → Bool := fun j => if h : (j : ℕ) < J - 1 then p ⟨j.1, h⟩ else false
  if parity r0 = true then r0 else flipBit ⟨J - 1, by omega⟩ r0

private theorem oddLeafOfPrefix_parity {J : ℕ} (hJ : 1 ≤ J) (p : Fin (J - 1) → Bool) :
    parity (oddLeafOfPrefix hJ p) = true := by
  unfold oddLeafOfPrefix
  dsimp only
  split_ifs with hp
  · exact hp
  · rw [parity_flipBit]
    cases h : parity (fun j : Fin J => if h : (j : ℕ) < J - 1 then p ⟨j.1, h⟩ else false)
    · rfl
    · exact absurd h hp

private theorem oddLeafOfPrefix_apply {J : ℕ} (hJ : 1 ≤ J) (p : Fin (J - 1) → Bool)
    (k : Fin (J - 1)) :
    oddLeafOfPrefix hJ p ⟨k.1, by omega⟩ = p k := by
  have hk_ne : (⟨k.1, by omega⟩ : Fin J) ≠ ⟨J - 1, by omega⟩ := by
    intro heq
    have : k.1 = J - 1 := congrArg Fin.val heq
    omega
  unfold oddLeafOfPrefix
  split_ifs <;> simp [flipBit, hk_ne, k.isLt]

/-- Prefix-complement map on `Fin J → Bool` flipping all `J - 1` initial bits and adjusting the
terminal bit `J - 1` to stay in `{parity = true}`. -/
private def flipPrefixOdd {J : ℕ} (hJ : 2 ≤ J) (q : Fin J → Bool) : Fin J → Bool :=
  oddLeafOfPrefix (by omega) (fun k => !(q ⟨k.1, by omega⟩))

/-- **Headline Theorem (Bit-Flipping Symmetry on Odd-Parity Leaves):**
For `J ≥ 2`, at least `2 ^ (J - 2)` (`≥ (1/2) · 2^{J-1}`) odd-parity leaves `q: Fin J → Bool`
satisfy `(J - 1) / 2 ≤ ∑_{k=0}^{J-2} q_k`. -/
theorem card_odd_leaves_high_prefix_sum {J : ℕ} (hJ : 2 ≤ J) :
    2 ^ (J - 2) ≤
      (Finset.univ.filter (fun q : Fin J → Bool =>
        parity q = true ∧
          ((J : ℝ) - 1) / 2 ≤
            ∑ k : Fin (J - 1), if q ⟨k.1, by omega⟩ then (1 : ℝ) else 0)).card := by
  let i_last : Fin J := ⟨J - 1, by omega⟩
  have hi_last_val : (i_last : ℕ) = J - 1 := rfl
  let prefSum : (Fin J → Bool) → ℝ :=
    fun q => ∑ k : Fin (J - 1), if q ⟨k.1, by omega⟩ then (1 : ℝ) else 0
  set O := Finset.univ.filter (fun q : Fin J → Bool => parity q = true)
  set H := O.filter (fun q => ((J : ℝ) - 1) / 2 ≤ prefSum q)
  set L := O.filter (fun q => ¬(((J : ℝ) - 1) / 2 ≤ prefSum q))
  have hinv_sum : ∀ q : Fin J → Bool, prefSum (flipPrefixOdd hJ q) + prefSum q = (J : ℝ) - 1 := by
    intro q
    change (∑ k : Fin (J - 1), if flipPrefixOdd hJ q ⟨k.1, by omega⟩ then (1 : ℝ) else 0) +
      (∑ k : Fin (J - 1), if q ⟨k.1, by omega⟩ then (1 : ℝ) else 0) = (J : ℝ) - 1
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin (J - 1),
        (if flipPrefixOdd hJ q ⟨k.1, by omega⟩ then (1 : ℝ) else 0) +
          (if q ⟨k.1, by omega⟩ then (1 : ℝ) else 0) = 1 := by
      intro k
      unfold flipPrefixOdd
      rw [oddLeafOfPrefix_apply]
      cases q ⟨k.1, by omega⟩ <;> norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one]
  have hodd_ext : ∀ q1 q2 : Fin J → Bool,
      parity q1 = true → parity q2 = true →
      (∀ k : Fin (J - 1), q1 ⟨k.1, by omega⟩ = q2 ⟨k.1, by omega⟩) → q1 = q2 := by
    intro q1 q2 hp1 hp2 hpre
    by_cases hlast : q1 i_last = q2 i_last
    · ext j
      by_cases hj : (j : ℕ) < J - 1
      · exact hpre ⟨j.1, hj⟩
      · have hjeq : j = i_last := Fin.ext (by rw [hi_last_val]; omega)
        rw [hjeq, hlast]
    · have hq2_eq : q2 = flipBit i_last q1 := by
        ext j
        by_cases hj : (j : ℕ) < J - 1
        · have hjne : j ≠ i_last := fun h => by
            have : (j : ℕ) = J - 1 := by rw [h, hi_last_val]
            omega
          simpa [flipBit, hjne] using (hpre ⟨j.1, hj⟩).symm
        · have hjeq : j = i_last := Fin.ext (by rw [hi_last_val]; omega)
          rw [hjeq]
          simp only [flipBit, Function.update_self]
          cases h1 : q1 i_last <;> cases h2 : q2 i_last <;> simp_all
      rw [hq2_eq, parity_flipBit, hp1] at hp2
      exact absurd hp2 (by decide)
  have hL_le_H : L.card ≤ H.card := by
    refine Finset.card_le_card_of_injOn (flipPrefixOdd hJ) ?_ ?_
    · intro q hq
      have hqL : q ∈ O ∧ ¬(((J : ℝ) - 1) / 2 ≤ prefSum q) := Finset.mem_filter.1 hq
      have hmemO : flipPrefixOdd hJ q ∈ O :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, oddLeafOfPrefix_parity _ _⟩
      exact Finset.mem_filter.2 ⟨hmemO, by linarith [hinv_sum q, hqL.2]⟩
    · intro q1 hq1 q2 hq2 heq
      have hp1 : parity q1 = true := (Finset.mem_filter.1 (Finset.mem_filter.1 hq1).1).2
      have hp2 : parity q2 = true := (Finset.mem_filter.1 (Finset.mem_filter.1 hq2).1).2
      refine hodd_ext q1 q2 hp1 hp2 fun k => ?_
      have hk := congrFun heq ⟨k.1, by omega⟩
      unfold flipPrefixOdd at hk
      rw [oddLeafOfPrefix_apply, oddLeafOfPrefix_apply] at hk
      exact Bool.not_inj hk
  have hpart : H.card + L.card = O.card :=
    Finset.card_filter_add_card_filter_not (s := O) _
  have hO_card : O.card = 2 ^ (J - 1) := (card_parity_false_and_true (by omega)).2
  have hpow : 2 ^ (J - 1) = 2 * 2 ^ (J - 2) := by
    have hge : 1 ≤ J - 1 := by omega
    have hsub : J - 1 - 1 = J - 2 := by omega
    conv_lhs => rw [← Nat.sub_add_cancel hge, pow_succ', hsub]
  rw [hpow] at hO_card
  have hH_eq : H = Finset.univ.filter (fun q : Fin J → Bool =>
      parity q = true ∧ ((J : ℝ) - 1) / 2 ≤ prefSum q) := by
    ext q; simp [H, O]
  rw [← hH_eq]
  generalize H.card = cH at hL_le_H hpart
  generalize L.card = cL at hL_le_H hpart
  generalize O.card = cO at hpart hO_card
  generalize 2 ^ (J - 2) = p at hO_card
  omega

/-- **Thue–Morse Octave Sum Lower Bound:**
Each active octave `k` contributes `(777 / 1000) * ((49 / 100) 2^{-(k+1)}) * ((545 / 10000) 2^{k+1}) κ
> (207 / 10000) κ` (scale-invariant across `k`), so on any leaf `q` with
`(J - 1) / 2 ≤ ∑_{k < J - 1} q_k`, the octave sum is `≥ (1035 / 100000) (J - 1) κ = 0.01035 (J - 1) κ`. -/
theorem obstruction_2_3_octave_sum_lower_bound {J : ℕ} (hJ : 2 ≤ J) {κ : ℝ} (hκ : 0 < κ)
    {q : Fin J → Bool}
    (hq_high : ((J : ℝ) - 1) / 2 ≤
      ∑ k : Fin (J - 1), if q ⟨k.1, by omega⟩ then (1 : ℝ) else 0) :
    (1035 / 100000 : ℝ) * ((J : ℝ) - 1) * κ ≤
      ∑ k : Fin (J - 1),
        if q ⟨k.1, by omega⟩ then
          (777 / 1000 : ℝ) * ((49 / 100 : ℝ) * (2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) *
            ((545 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℕ) + 1)) * κ
        else 0 := by
  have hoctave : ∀ k : Fin (J - 1),
      (207 / 10000 : ℝ) * κ ≤
        (777 / 1000 : ℝ) * ((49 / 100 : ℝ) * (2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) *
          ((545 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℕ) + 1)) * κ := by
    intro k
    have hcancel : (2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) * (2 : ℝ) ^ ((k : ℕ) + 1) = 1 := by
      rw [zpow_neg, zpow_add_one₀ (by norm_num), zpow_natCast, ← pow_succ,
        inv_mul_cancel₀ (by positivity)]
    have hrewrite : (777 / 1000 : ℝ) * ((49 / 100 : ℝ) * (2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) *
        ((545 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℕ) + 1)) * κ =
        ((777 / 1000 : ℝ) * (49 / 100) * (545 / 10000)) *
          ((2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ)) * (2 : ℝ) ^ ((k : ℕ) + 1)) * κ := by ring
    rw [hrewrite, hcancel, mul_one]
    have hconst : (207 / 10000 : ℝ) ≤ (777 / 1000) * (49 / 100) * (545 / 10000) := by norm_num
    exact mul_le_mul_of_nonneg_right hconst hκ.le
  calc
    (1035 / 100000 : ℝ) * ((J : ℝ) - 1) * κ =
        ((207 / 10000 : ℝ) * κ) * (((J : ℝ) - 1) / 2) := by ring
    _ ≤ ((207 / 10000 : ℝ) * κ) *
        (∑ k : Fin (J - 1), if q ⟨k.1, by omega⟩ then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left hq_high (by positivity)
    _ = ∑ k : Fin (J - 1), if q ⟨k.1, by omega⟩ then (207 / 10000 : ℝ) * κ else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    _ ≤ ∑ k : Fin (J - 1),
        if q ⟨k.1, by omega⟩ then
          (777 / 1000 : ℝ) * ((49 / 100 : ℝ) * (2 : ℝ) ^ (-((k : ℕ) + 1 : ℤ))) *
            ((545 / 10000 : ℝ) * (2 : ℝ) ^ ((k : ℕ) + 1)) * κ
        else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs
      · exact hoctave k
      · exact le_rfl

/-- **Simultaneous Exterior Weak-`(1,1)` & Cubic Temporal Square-Function Divergence:**
1. On an exterior high-peak set of measure `vol_E > (224 / 1000) (m_J / κ)` where the maximal field
   reaches `≥ (1035 / 100000)(J - 1)κ` (`J ≥ 2`), choosing threshold `α = (103 / 10000)(J - 1) > 0`
   keeps the strict superlevel `{Φ_* > α κ}` containing `E_high` and forces weak-`(1,1)` ratio
   `α κ vol_E / m_J > (23 / 10000)(J - 1) → +∞` as `J → ∞`.
2. For `J ≥ 388`, `A_J := (1035 / 100000)(J - 1)κ > 4κ`, and combining the pure-Cesàro cubic
   lower bound with `vol_E ≥ (224 / 1000)(m_J / κ)` forces normalized square-function lower bound
   `≥ (15 / 10^9)(J - 1)³ → +∞` as `J → ∞`. -/
theorem obstruction_2_3_weak_one_one_and_cubic_divergence :
    (∀ {J : ℕ}, 2 ≤ J → ∀ {κ m_J vol_E : ℝ}, 0 < κ → 0 < m_J →
      (224 / 1000 : ℝ) * (m_J / κ) < vol_E →
      ∃ α : ℝ, 0 < α ∧
        α * κ < (1035 / 100000 : ℝ) * ((J : ℝ) - 1) * κ ∧
        (23 / 10000 : ℝ) * ((J : ℝ) - 1) < α * κ * vol_E / m_J) ∧
    Tendsto (fun J : ℕ => (23 / 10000 : ℝ) * ((J : ℝ) - 1)) atTop atTop ∧
    (∀ {J : ℕ}, 388 ≤ J → ∀ {κ m_J vol_E : ℝ}, 0 < κ → 0 < m_J →
      (224 / 1000 : ℝ) * (m_J / κ) ≤ vol_E →
      let A_J := (1035 / 100000 : ℝ) * ((J : ℝ) - 1) * κ
      4 * κ < A_J ∧
        (15 / 10 ^ 9 : ℝ) * ((J : ℝ) - 1) ^ 3 ≤
          vol_E * (A_J ^ 3 / (16 * κ)) / (κ * m_J)) ∧
    Tendsto (fun J : ℕ => (15 / 10 ^ 9 : ℝ) * ((J : ℝ) - 1) ^ 3) atTop atTop := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J hJ κ m_J vol_E hκ hm hvol
    have hJ1_pos : 0 < (J : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      linarith
    refine ⟨(103 / 10000 : ℝ) * ((J : ℝ) - 1), by positivity, ?_, ?_⟩
    · nlinarith
    · have h1 : (103 / 10000 : ℝ) * ((J : ℝ) - 1) * κ * ((224 / 1000 : ℝ) * (m_J / κ)) / m_J <
          (103 / 10000 : ℝ) * ((J : ℝ) - 1) * κ * vol_E / m_J := by
        exact div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left hvol (by positivity)) hm
      have hsimp : (103 / 10000 : ℝ) * ((J : ℝ) - 1) * κ *
          ((224 / 1000 : ℝ) * (m_J / κ)) / m_J =
          (23072 / 10000000 : ℝ) * ((J : ℝ) - 1) := by
        field_simp [hκ.ne', hm.ne']
        ring
      rw [hsimp] at h1
      linarith
  · have hsub : Tendsto (fun J : ℕ => (J : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact Filter.Tendsto.const_mul_atTop (by norm_num) hsub
  · intro J hJ κ m_J vol_E hκ hm hvol A_J
    have hJ_real : (388 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have hJ1_pos : 0 < (J : ℝ) - 1 := by linarith
    have hAJ_gt : 4 * κ < A_J := by
      dsimp [A_J]
      nlinarith
    refine ⟨hAJ_gt, ?_⟩
    have h1 : ((224 / 1000 : ℝ) * (m_J / κ)) * (A_J ^ 3 / (16 * κ)) / (κ * m_J) ≤
        vol_E * (A_J ^ 3 / (16 * κ)) / (κ * m_J) := by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvol (by positivity)) (by positivity)
    have hsimp : ((224 / 1000 : ℝ) * (m_J / κ)) * (A_J ^ 3 / (16 * κ)) / (κ * m_J) =
        ((224 / 1000 : ℝ) * (1035 / 100000) ^ 3 / 16) * ((J : ℝ) - 1) ^ 3 := by
      dsimp [A_J]
      field_simp [hκ.ne', hm.ne']
    rw [hsimp] at h1
    have hconst : (15 / 10 ^ 9 : ℝ) ≤ (224 / 1000) * (1035 / 100000) ^ 3 / 16 := by norm_num
    have hpow_pos : 0 ≤ ((J : ℝ) - 1) ^ 3 := by positivity
    exact (mul_le_mul_of_nonneg_right hconst hpow_pos).trans h1
  · have hsub : Tendsto (fun J : ℕ => (J : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hcub : Tendsto (fun J : ℕ => ((J : ℝ) - 1) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hsub
    exact Filter.Tendsto.const_mul_atTop (by norm_num) hcub

/-- Full integrated Cesàro cubic + Thue–Morse Cantor theorem on a measurable exterior set
`E_high ⊆ ℝⁿ`: if `volume E_high ≥ ENNReal.ofReal ((224 / 1000) * (m_J / κ))` (`J ≥ 388`), and
at every `x ∈ E_high` the temporal profile `t ↦ Φ x t` obeys the pure-Cesàro hypotheses with
peak `(1035 / 100000)(J - 1)κ`, then the normalized exterior `ENNReal` temporal square function
is at least `ENNReal.ofReal ((15 / 10^9) * (J - 1) ^ 3)` with zero integrability assumption. -/
theorem obstruction_2_3_full_lintegral_square_function_bound
    {n J : ℕ} (hJ : 388 ≤ J) {κ m_J : ℝ} (hκ : 0 < κ) (hm : 0 < m_J)
    {E_high : Set (EuclideanSpace ℝ (Fin n))} (hE_meas : MeasurableSet E_high)
    (hE_vol : ENNReal.ofReal ((224 / 1000 : ℝ) * (m_J / κ)) ≤ volume E_high)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΦ_c1 : ∀ x ∈ E_high, ContDiff ℝ 1 (Φ x))
    (hΦ_nonneg : ∀ x ∈ E_high, ∀ t : ℝ, 0 ≤ t → 0 ≤ Φ x t)
    (hΦ_cesaro : ∀ x ∈ E_high, ∀ T : ℝ, 0 < T → (1 / T) * (∫ t in (0 : ℝ)..T, Φ x t) ≤ κ)
    (hΦ_peak : ∀ x ∈ E_high, ∀ ε : ℝ, 0 < ε →
      ∃ t_star : ℝ, 0 < t_star ∧ (1035 / 100000 : ℝ) * ((J : ℝ) - 1) * κ - ε ≤ Φ x t_star) :
    ENNReal.ofReal ((15 / 10 ^ 9 : ℝ) * ((J : ℝ) - 1) ^ 3) ≤
      (ENNReal.ofReal (κ * m_J))⁻¹ *
        ∫⁻ x in E_high, ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t * (if 2 * κ < Φ x t then (deriv (Φ x) t) ^ 2 else 0)) := by
  let A_J := (1035 / 100000 : ℝ) * ((J : ℝ) - 1) * κ
  obtain ⟨hAJ_gt, halg⟩ := obstruction_2_3_weak_one_one_and_cubic_divergence.2.2.1
    hJ hκ hm (le_rfl : (224 / 1000 : ℝ) * (m_J / κ) ≤ (224 / 1000 : ℝ) * (m_J / κ))
  have hpt : ∀ x ∈ E_high, ENNReal.ofReal (A_J ^ 3 / (16 * κ)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t * (if 2 * κ < Φ x t then (deriv (Φ x) t) ^ 2 else 0)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := lemma_2_2A_cesaro_cubic_lintegral hκ hAJ_gt
      (hΦ_c1 x hx) (hΦ_nonneg x hx) (hΦ_cesaro x hx) (hΦ_peak x hx)
    exact h1.trans h2
  have hconst_int : ENNReal.ofReal (A_J ^ 3 / (16 * κ)) * volume E_high ≤
      ∫⁻ x in E_high, ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t * (if 2 * κ < Φ x t then (deriv (Φ x) t) ^ 2 else 0)) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hE_meas hpt
  have hAJ_nonneg : 0 ≤ A_J ^ 3 / (16 * κ) := by
    have : 0 < A_J := lt_trans (by positivity) hAJ_gt
    positivity
  have hsplit : ENNReal.ofReal (((224 / 1000 : ℝ) * (m_J / κ)) * (A_J ^ 3 / (16 * κ)) / (κ * m_J)) =
      (ENNReal.ofReal (κ * m_J))⁻¹ *
        (ENNReal.ofReal (A_J ^ 3 / (16 * κ)) *
          ENNReal.ofReal ((224 / 1000 : ℝ) * (m_J / κ))) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_mul (p := (224 / 1000 : ℝ) * (m_J / κ)) (by positivity),
      mul_comm (ENNReal.ofReal ((224 / 1000 : ℝ) * (m_J / κ)))]
  calc
    ENNReal.ofReal ((15 / 10 ^ 9 : ℝ) * ((J : ℝ) - 1) ^ 3) ≤
        ENNReal.ofReal (((224 / 1000 : ℝ) * (m_J / κ)) * (A_J ^ 3 / (16 * κ)) / (κ * m_J)) :=
      ENNReal.ofReal_le_ofReal halg
    _ = (ENNReal.ofReal (κ * m_J))⁻¹ *
        (ENNReal.ofReal (A_J ^ 3 / (16 * κ)) *
          ENNReal.ofReal ((224 / 1000 : ℝ) * (m_J / κ))) := hsplit
    _ ≤ (ENNReal.ofReal (κ * m_J))⁻¹ *
        (ENNReal.ofReal (A_J ^ 3 / (16 * κ)) * volume E_high) := by
      gcongr
    _ ≤ (ENNReal.ofReal (κ * m_J))⁻¹ *
        ∫⁻ x in E_high, ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t * (if 2 * κ < Φ x t then (deriv (Φ x) t) ^ 2 else 0)) := by
      gcongr

/-! ## 5. Trace–Determinant Barrier & Parallel-Disk Wake Blowup -/

/-- **Wall-Tube Weight Maximization:**
For `n ≥ 2` and `θ ∈ [0, 1]`, `(1 - θ)ⁿ⁻¹ θ ≤ (1 / n) (1 - 1 / n)ⁿ⁻¹` (attained at `θ = 1 / n`). -/
theorem trace_det_wall_weight_le_max {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) ^ (n - 1) * θ ≤ (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have h1n_pos : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]
    linarith
  have hu_nonneg : 0 ≤ (1 - θ) / (1 - 1 / (n : ℝ)) :=
    div_nonneg (by linarith [hθ.2]) h1n_pos.le
  have h1 : ((1 - θ) / (1 - 1 / (n : ℝ))) ^ (n - 1) ≤ Real.exp (1 - (n : ℝ) * θ) := by
    have hexp := Real.add_one_le_exp ((1 - θ) / (1 - 1 / (n : ℝ)) - 1)
    have hp : ((1 - θ) / (1 - 1 / (n : ℝ))) ^ (n - 1) ≤
        Real.exp (((1 - θ) / (1 - 1 / (n : ℝ)) - 1)) ^ (n - 1) :=
      pow_le_pow_left₀ hu_nonneg (by linarith) (n - 1)
    rw [← Real.exp_nat_mul] at hp
    have hexp_eq : ((n - 1 : ℕ) : ℝ) * ((1 - θ) / (1 - 1 / (n : ℝ)) - 1) =
        1 - (n : ℝ) * θ := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn_pos.ne', hn1_ne]
      ring
    exact hexp_eq ▸ hp
  have h2 : (n : ℝ) * θ ≤ Real.exp ((n : ℝ) * θ - 1) := by
    linarith [Real.add_one_le_exp ((n : ℝ) * θ - 1)]
  have hprod : ((1 - θ) / (1 - 1 / (n : ℝ))) ^ (n - 1) * ((n : ℝ) * θ) ≤ 1 := by
    calc
      ((1 - θ) / (1 - 1 / (n : ℝ))) ^ (n - 1) * ((n : ℝ) * θ) ≤
          Real.exp (1 - (n : ℝ) * θ) * Real.exp ((n : ℝ) * θ - 1) :=
        mul_le_mul h1 h2 (mul_nonneg hn_pos.le hθ.1) (Real.exp_pos _).le
      _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
      _ = 1 := Real.exp_zero
  have hscale_pos : 0 < (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hprod hscale_pos.le
  have hpow_ne : (1 - 1 / (n : ℝ)) ^ (n - 1) ≠ 0 := pow_ne_zero _ h1n_pos.ne'
  have h1n_theta : (1 / (n : ℝ)) * ((n : ℝ) * θ) = θ := by
    field_simp [hn_pos.ne']
  have hcancel : (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) *
      (((1 - θ) / (1 - 1 / (n : ℝ))) ^ (n - 1) * ((n : ℝ) * θ)) =
      (1 - θ) ^ (n - 1) * θ := by
    rw [div_pow]
    calc
      (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) *
          ((1 - θ) ^ (n - 1) / (1 - 1 / (n : ℝ)) ^ (n - 1) * ((n : ℝ) * θ)) =
          ((1 - 1 / (n : ℝ)) ^ (n - 1) *
            ((1 - θ) ^ (n - 1) / (1 - 1 / (n : ℝ)) ^ (n - 1))) *
            ((1 / (n : ℝ)) * ((n : ℝ) * θ)) := by ring
      _ = (1 - θ) ^ (n - 1) * θ := by
        rw [mul_div_cancel₀ _ hpow_ne, h1n_theta]
  linarith

/-- Strict `x + 1 < exp x` for `x ≠ 0`. -/
theorem add_one_lt_exp_of_ne_zero {x : ℝ} (hx : x ≠ 0) : x + 1 < Real.exp x := by
  refine lt_of_le_of_ne (Real.add_one_le_exp x) ?_
  intro heq
  have hhalf := Real.add_one_le_exp (x / 2)
  have hexp2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add, add_halves]
  by_cases hge : 0 ≤ x / 2 + 1
  · have hsq : (x / 2 + 1) * (x / 2 + 1) ≤ Real.exp x := by
      rw [hexp2]
      exact mul_le_mul hhalf hhalf hge (Real.exp_pos _).le
    have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    nlinarith
  · have hpos : 0 < Real.exp x := Real.exp_pos x
    linarith

/-- **Sharp `(e n)⁻¹` vs. `(e (n - 1))⁻¹` Sandwich:**
1. At exponent `n`, `(1 / n) (1 - 1 / n)ⁿ < 1 / (e n)` and `(1 - θ)ⁿ θ < 1 / (e n)` for all
   `θ ∈ [0, 1]`.
2. At exponent `n - 1` (`n ≥ 2`), `(1 - 1 / n)ⁿ⁻¹` sits strictly between `1 / e` and
   `n / (e (n - 1))` (with `(1 / 2)(1 - 1 / 2)¹ = 1 / 4 > 1 / (2 e)` at `n = 2`), giving the
   exact two-sided bound `1 / (e n) < (1 / n)(1 - 1 / n)ⁿ⁻¹ < 1 / (e (n - 1))` and uniform bound
   `(1 / n)(1 - 1 / n)ⁿ⁻¹ ≤ 1 / (2 n)` across all `n ≥ 2`. -/
theorem trace_det_wall_weight_exp_bounds {n : ℕ} (hn : 2 ≤ n) :
    (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ n < 1 / (Real.exp 1 * (n : ℝ)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) ^ n * θ < 1 / (Real.exp 1 * (n : ℝ))) ∧
      1 / (Real.exp 1 * (n : ℝ)) < (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) ∧
      (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) < 1 / (Real.exp 1 * ((n : ℝ) - 1)) ∧
      (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) ≤ 1 / (2 * (n : ℝ)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have h1n_pos : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]; linarith
  have hpow_n : (1 - 1 / (n : ℝ)) ^ n < 1 / Real.exp 1 := by
    have hlt : 1 - 1 / (n : ℝ) < Real.exp (-(1 / (n : ℝ))) := by
      have := add_one_lt_exp_of_ne_zero (x := -(1 / (n : ℝ))) (neg_ne_zero.2 (by positivity))
      linarith
    have hp := pow_lt_pow_left₀ hlt h1n_pos.le (by omega : n ≠ 0)
    rw [← Real.exp_nat_mul] at hp
    have hexp_eq : (n : ℝ) * -(1 / (n : ℝ)) = -1 := by field_simp [hn_pos.ne']
    rw [hexp_eq, Real.exp_neg, ← one_div] at hp
    exact hp
  have hpart1 : (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ n < 1 / (Real.exp 1 * (n : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left hpow_n (one_div_pos.2 hn_pos)
    have hrhs : (1 / (n : ℝ)) * (1 / Real.exp 1) = 1 / (Real.exp 1 * (n : ℝ)) := by
      field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
    exact hrhs ▸ hmul
  have hpart2 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) ^ n * θ < 1 / (Real.exp 1 * (n : ℝ)) := by
    intro θ hθ
    have hmax := trace_det_wall_weight_le_max (n := n + 1) (by omega) hθ
    simp only [Nat.add_sub_cancel] at hmax
    have hn1p : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlt_n1 : 1 - 1 / ((n + 1 : ℕ) : ℝ) < Real.exp (-(1 / ((n + 1 : ℕ) : ℝ))) := by
      have := add_one_lt_exp_of_ne_zero (x := -(1 / ((n + 1 : ℕ) : ℝ)))
        (neg_ne_zero.2 (by positivity))
      linarith
    have h1n1_pos : 0 < 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [sub_pos, div_lt_one hn1p]
      exact_mod_cast (by omega : 1 < n + 1)
    have hp_n1 := pow_lt_pow_left₀ hlt_n1 h1n1_pos.le (by omega : n + 1 ≠ 0)
    rw [← Real.exp_nat_mul] at hp_n1
    have hexp_n1 : ((n + 1 : ℕ) : ℝ) * -(1 / ((n + 1 : ℕ) : ℝ)) = -1 := by
      field_simp [hn1p.ne']
    rw [hexp_n1, Real.exp_neg] at hp_n1
    have hident : (1 / ((n + 1 : ℕ) : ℝ)) * (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ n =
        (1 / (n : ℝ)) * (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
      rw [pow_succ]
      push_cast
      field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
      ring
    calc
      (1 - θ) ^ n * θ ≤ (1 / ((n + 1 : ℕ) : ℝ)) * (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ n := hmax
      _ = (1 / (n : ℝ)) * (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := hident
      _ < (1 / (n : ℝ)) * (Real.exp 1)⁻¹ := mul_lt_mul_of_pos_left hp_n1 (by positivity)
      _ = 1 / (Real.exp 1 * (n : ℝ)) := by field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
  have hpow_n_sub_1_gt : 1 / Real.exp 1 < (1 - 1 / (n : ℝ)) ^ (n - 1) := by
    have hlt : 1 + 1 / ((n : ℝ) - 1) < Real.exp (1 / ((n : ℝ) - 1)) := by
      have := add_one_lt_exp_of_ne_zero (x := 1 / ((n : ℝ) - 1)) (by positivity)
      linarith
    have hp := pow_lt_pow_left₀ hlt (by positivity) (by omega : n - 1 ≠ 0)
    rw [← Real.exp_nat_mul] at hp
    have hexp_eq : ((n - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1)) = 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hn1_pos.ne']
    rw [hexp_eq] at hp
    have hrec : (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) = ((1 - 1 / (n : ℝ)) ^ (n - 1))⁻¹ := by
      rw [← inv_pow]
      congr 1
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    rw [hrec] at hp
    have hinv := inv_strictAnti₀ (by positivity) hp
    simpa [one_div] using hinv
  have hpart3 : 1 / (Real.exp 1 * (n : ℝ)) < (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) := by
    have hmul := mul_lt_mul_of_pos_left hpow_n_sub_1_gt (one_div_pos.2 hn_pos)
    have hlhs : (1 / (n : ℝ)) * (1 / Real.exp 1) = 1 / (Real.exp 1 * (n : ℝ)) := by
      field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
    exact hlhs ▸ hmul
  have hpart4 : (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) <
      1 / (Real.exp 1 * ((n : ℝ) - 1)) := by
    have hn_succ : n = n - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
    have hpow_split : ∀ a : ℝ, a ^ n = a ^ (n - 1) * a := fun a => by
      conv_lhs => rw [hn_succ, pow_succ]
    have hident : (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) =
        (1 / ((n : ℝ) - 1)) * (1 - 1 / (n : ℝ)) ^ n := by
      rw [hpow_split (1 - 1 / (n : ℝ))]
      field_simp [hn_pos.ne', hn1_pos.ne']
    rw [hident]
    have hmul := mul_lt_mul_of_pos_left hpow_n (one_div_pos.2 hn1_pos)
    have hrhs : (1 / ((n : ℝ) - 1)) * (1 / Real.exp 1) = 1 / (Real.exp 1 * ((n : ℝ) - 1)) := by
      field_simp [hn1_pos.ne', (Real.exp_pos 1).ne']
    exact hrhs ▸ hmul
  have hpart5 : (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ (n - 1) ≤ 1 / (2 * (n : ℝ)) := by
    have hge_neg2 : (-2 : ℝ) ≤ 1 / ((n : ℝ) - 1) := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := by positivity
      linarith
    have hbern2 : (2 : ℝ) ≤ (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) := by
      have h := one_add_mul_le_pow hge_neg2 (n - 1)
      have hcast : 1 + ((n - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1)) = 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [hn1_pos.ne']
        ring
      exact hcast ▸ h
    have hrec : (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) = ((1 - 1 / (n : ℝ)) ^ (n - 1))⁻¹ := by
      rw [← inv_pow]
      congr 1
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    rw [hrec] at hbern2
    have hle_half : (1 - 1 / (n : ℝ)) ^ (n - 1) ≤ 1 / 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hbern2
      simpa [one_div] using this
    have hmul := mul_le_mul_of_nonneg_left hle_half (one_div_nonneg.2 hn_pos.le)
    have hrhs : (1 / (n : ℝ)) * (1 / 2) = 1 / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    exact hrhs ▸ hmul
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-- **Trace–Determinant Ratio Limit `= n`:**
For `n ≥ 2`, `(1 - (1 - θ)ⁿ) / ((1 - θ)ⁿ⁻¹ θ) > n` for all `θ ∈ (0, 1)` and tends to `n` as
`θ ↓ 0⁺`. -/
theorem tendsto_trace_det_ratio {n : ℕ} (hn : 2 ≤ n) :
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1, (n : ℝ) < (1 - (1 - θ) ^ n) / ((1 - θ) ^ (n - 1) * θ)) ∧
      Tendsto (fun θ : ℝ => (1 - (1 - θ) ^ n) / ((1 - θ) ^ (n - 1) * θ))
        (𝓝[Set.Ioi 0] 0) (𝓝 (n : ℝ)) := by
  have hgeom : ∀ θ : ℝ, 1 - (1 - θ) ^ n = θ * ∑ m ∈ Finset.range n, (1 - θ) ^ m := by
    intro θ
    have h := geom_sum_mul (1 - θ) n
    linarith
  refine ⟨?_, ?_⟩
  · intro θ hθ
    have hθ_ne : θ ≠ 0 := hθ.1.ne'
    have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ.2
    have hpow_pos : 0 < (1 - θ) ^ (n - 1) := pow_pos h1θ_pos _
    have hsimp : (1 - (1 - θ) ^ n) / ((1 - θ) ^ (n - 1) * θ) =
        (∑ m ∈ Finset.range n, (1 - θ) ^ m) / (1 - θ) ^ (n - 1) := by
      rw [hgeom θ]
      field_simp [hθ_ne, hpow_pos.ne']
    rw [hsimp, lt_div_iff₀ hpow_pos]
    have hconst : (n : ℝ) * (1 - θ) ^ (n - 1) =
        ∑ _m ∈ Finset.range n, (1 - θ) ^ (n - 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_range.2 (by omega), ?_⟩
    · intro m hm
      have hm_le : m ≤ n - 1 := by
        have := Finset.mem_range.1 hm
        omega
      exact pow_le_pow_of_le_one h1θ_pos.le (by linarith [hθ.1]) hm_le
    · simp only [pow_zero]
      exact pow_lt_one₀ h1θ_pos.le (by linarith [hθ.1]) (by omega)
  · have hcont_sum : ∀ k : ℕ, Continuous (fun θ : ℝ => ∑ m ∈ Finset.range k, (1 - θ) ^ m) := by
      intro k
      induction k with
      | zero => simpa using continuous_const
      | succ k ih =>
        have hstep : (fun θ : ℝ => ∑ m ∈ Finset.range (k + 1), (1 - θ) ^ m) =
            fun θ : ℝ => (∑ m ∈ Finset.range k, (1 - θ) ^ m) + (1 - θ) ^ k := by
          ext θ; exact Finset.sum_range_succ _ _
        rw [hstep]
        exact ih.add ((continuous_const.sub continuous_id).pow k)
    have hnum_t : Tendsto (fun θ : ℝ => ∑ m ∈ Finset.range n, (1 - θ) ^ m)
        (𝓝 (0 : ℝ)) (𝓝 (n : ℝ)) := by
      have h := (hcont_sum n).tendsto (0 : ℝ)
      simpa [nsmul_eq_mul] using h
    have hden_t : Tendsto (fun θ : ℝ => (1 - θ) ^ (n - 1)) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hcont_den : Continuous (fun θ : ℝ => ((1 : ℝ) - θ) ^ (n - 1)) :=
        ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).sub continuous_id).pow (n - 1)
      simpa using hcont_den.tendsto (0 : ℝ)
    have hquot : Tendsto
        (fun θ : ℝ => (∑ m ∈ Finset.range n, (1 - θ) ^ m) / (1 - θ) ^ (n - 1))
        (𝓝[Set.Ioi 0] 0) (𝓝 (n : ℝ)) := by
      have hq := hnum_t.div hden_t one_ne_zero
      rw [div_one] at hq
      exact hq.mono_left nhdsWithin_le_nhds
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    rw [hgeom θ, mul_comm ((1 - θ) ^ (n - 1)) θ, mul_div_mul_left _ _ hθ.ne']

/-- Helper slope limit `((1 + δ)ᵏ - (1 - δ)ᵏ) / δ → 2k` as `δ ↓ 0⁺`. -/
theorem tendsto_symm_pow_diff_div (k : ℕ) :
    Tendsto (fun δ : ℝ => ((1 + δ) ^ k - (1 - δ) ^ k) / δ)
      (𝓝[Set.Ioi 0] 0) (𝓝 (2 * (k : ℝ))) := by
  let P : ℝ → ℝ := fun δ => (1 + δ) ^ k - (1 - δ) ^ k
  have hderiv : HasDerivAt P (2 * (k : ℝ)) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow k).sub
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).pow k) using 1
    · ext δ; rfl
    · simp; ring
  have hslope := hderiv.tendsto_slope_zero_right
  have hP0 : P 0 = 0 := by simp [P]
  simpa [P, hP0, smul_eq_mul, inv_mul_eq_div] using hslope

/-- **Spherical-Shell High-`λ` Wake Limit:**
For `n ≥ 2`, the annular spherical-shell wake ratio
`(n ω_n ((1 + δ)ⁿ⁻¹ - (1 - δ)ⁿ⁻¹)) / (ω_n ((1 + δ)ⁿ - (1 - δ)ⁿ))` converges to `n - 1` as `δ ↓ 0⁺`. -/
theorem tendsto_spherical_shell_wake_ratio {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun δ : ℝ =>
        ((n : ℝ) * omega_n n * ((1 + δ) ^ (n - 1) - (1 - δ) ^ (n - 1))) /
          (omega_n n * ((1 + δ) ^ n - (1 - δ) ^ n)))
      (𝓝[Set.Ioi 0] 0) (𝓝 ((n : ℝ) - 1)) := by
  have homega : omega_n n ≠ 0 := (omega_n_pos n).ne'
  have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnum := (tendsto_symm_pow_diff_div (n - 1)).const_mul (n : ℝ)
  have hden := tendsto_symm_pow_diff_div n
  have hden_ne : 2 * (n : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hn_pos
  have hquot : Tendsto
      (fun δ : ℝ =>
        ((n : ℝ) * (((1 + δ) ^ (n - 1) - (1 - δ) ^ (n - 1)) / δ)) /
          (((1 + δ) ^ n - (1 - δ) ^ n) / δ))
      (𝓝[Set.Ioi 0] 0) (𝓝 ((n : ℝ) * (2 * ((n - 1 : ℕ) : ℝ)) / (2 * (n : ℝ)))) :=
    hnum.div hden hden_ne
  have hval : (n : ℝ) * (2 * ((n - 1 : ℕ) : ℝ)) / (2 * (n : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_pos]
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hδ_ne : δ ≠ 0 := hδ.ne'
  field_simp [homega, hδ_ne]

/-- **Parallel `(n - 1)`-Disk Interior Global Maximizer Wake Ratio `> n - 1`:**
For `n ≥ 2`, `x_out > 0`, `c_n > 0`, and `s_max: ℝ`, as `R_0 → +∞`, the parallel `(n - 1)`-disk
wake ratio converges to `(n - 1) + c_n / x_out > n - 1`. -/
theorem tendsto_parallel_disk_wake_ratio {n : ℕ} (_hn : 2 ≤ n)
    {x_out c_n : ℝ} (hx : 0 < x_out) (hc : 0 < c_n) (s_max : ℝ) :
    Tendsto
      (fun R_0 : ℝ =>
        (omega_n (n - 1) * (R_0 - s_max) ^ (n - 1) *
          (((n : ℝ) - 1) * 2 * x_out + 2 * c_n)) /
          (omega_n (n - 1) * R_0 ^ (n - 1) * 2 * x_out))
      atTop (𝓝 (((n : ℝ) - 1) + c_n / x_out)) ∧
      ((n : ℝ) - 1) < ((n : ℝ) - 1) + c_n / x_out := by
  refine ⟨?_, ?_⟩
  · have homega : omega_n (n - 1) ≠ 0 := (omega_n_pos (n - 1)).ne'
    have hdiv0 : Tendsto (fun R_0 : ℝ => s_max / R_0) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hpow1 : Tendsto (fun R_0 : ℝ => (1 - s_max / R_0) ^ (n - 1)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun R_0 : ℝ => (1 : ℝ) - s_max / R_0) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hdiv0
      simpa using hsub.pow (n - 1)
    have htend := hpow1.mul_const (((n : ℝ) - 1) + c_n / x_out)
    rw [one_mul] at htend
    refine htend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R_0 hR0
    have hratio : (1 - s_max / R_0) ^ (n - 1) = (R_0 - s_max) ^ (n - 1) / R_0 ^ (n - 1) := by
      rw [← div_pow, sub_div, div_self hR0.ne']
    rw [hratio]
    have hRpow_ne : R_0 ^ (n - 1) ≠ 0 := pow_ne_zero _ hR0.ne'
    field_simp [homega, hx.ne', hRpow_ne]
  · have : 0 < c_n / x_out := div_pos hc hx
    linarith

/-- Corollary (unboundedness across dimension): No dimension-free constant `C` can bound the parallel-disk
wake ratio across all dimensions; for every `C: ℝ` and every integer `n > C + 1` (`n ≥ 2`),
sufficiently large disk radius `R_0 > 0` forces the wake ratio strictly above `n - 1 > C`. -/
theorem parallel_disk_refutes_dim_free_wake_bound (C : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hC : C + 1 < (n : ℝ)) {x_out c_n : ℝ} (hx : 0 < x_out) (hc : 0 < c_n) (s_max : ℝ) :
    ∃ R_0 : ℝ, 0 < R_0 ∧
      (n : ℝ) - 1 <
        (omega_n (n - 1) * (R_0 - s_max) ^ (n - 1) *
          (((n : ℝ) - 1) * 2 * x_out + 2 * c_n)) /
          (omega_n (n - 1) * R_0 ^ (n - 1) * 2 * x_out) ∧
      C <
        (omega_n (n - 1) * (R_0 - s_max) ^ (n - 1) *
          (((n : ℝ) - 1) * 2 * x_out + 2 * c_n)) /
          (omega_n (n - 1) * R_0 ^ (n - 1) * 2 * x_out) := by
  obtain ⟨htend, hgt⟩ := tendsto_parallel_disk_wake_ratio hn hx hc s_max
  have hev1 := (tendsto_order.1 htend).1 ((n : ℝ) - 1) hgt
  have hev := hev1.and (eventually_gt_atTop (0 : ℝ))
  obtain ⟨R_0, hR_ratio, hR_pos⟩ := hev.exists
  exact ⟨R_0, hR_pos, hR_ratio, lt_trans (by linarith) hR_ratio⟩

end EuclideanMaximal
