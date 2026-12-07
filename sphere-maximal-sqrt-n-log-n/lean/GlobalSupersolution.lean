/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Global Real-Time Spherical Heat Supersolution `W_d` (`Lemma 5.1`)

Formalizes Section 5.1 (`Lemma 5.1`):
* `beta_d d t = d / (2 (e^{d t} - 1))`,
  `M_d d t = (d / (4 π (1 - e^{-d t})))^{d/2}`,
  `W_d d z t = M_d d t · exp(-beta_d d t · (1 - z))`.
* `global_heat_supersolution_pde`: for every `d ≥ 1`, `t > 0`, and `ξ, η ∈ S^d`,
  `(∂_t - Δ_{S^d}) W_d(⟪ξ, η⟫, t) = β(t)² (1 - ⟪ξ, η⟫)² W_d(⟪ξ, η⟫, t) ≥ 0`,
  where `Δ_{S^d}` is computed intrinsically via second derivatives along the orthonormal
  great-circle frame `SphericalHarmonics.radialFrame ξ` (`AngularHeat.lean`).
* `W_d_short_time_bound`: for `0 < t ≤ 1 / d`,
  `W_d(⟪ξ, η⟫, t) ≤ (2 π t)^{-d/2} exp(-d_{S^d}(ξ, η)² / (2 π² t))`.
* `spherical_supercaloric_nonnegative`: parabolic comparison principle on `[0, T] × S^d`
  generalizing `HeatComparison.spherical_heat_nonnegative` to supersolutions `(∂_t - Δ_{S^d}) v ≥ 0`.
-/
import HeatComparison
import AngularCaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Set Metric Filter MeasureTheory InnerProductSpace Real
open scoped Topology RealInnerProductSpace
open CapCoordinates ConeSurface SphericalHarmonics

namespace SphericalMaximal

/-- Exponential concentration rate `β_d(t) = d / (2 (e^{d t} - 1))` of `W_d`. -/
def beta_d (d : ℕ) (t : ℝ) : ℝ :=
  (d : ℝ) / (2 * (rexp ((d : ℝ) * t) - 1))

/-- Diagonal prefactor `M_d(t) = (d / (4 π (1 - e^{-d t})))^{d/2}` of `W_d`. -/
def M_d (d : ℕ) (t : ℝ) : ℝ :=
  ((d : ℝ) / (4 * π * (1 - rexp (-(d : ℝ) * t)))) ^ ((d : ℝ) / 2)

/-- The global spherical heat supersolution `W_d(z, t)`:
`W_d(cos θ, t) = (d / (4 π (1 - e^{-d t})))^{d/2} exp(-d (1 - cos θ) / (2 (e^{d t} - 1)))`. -/
def W_d (d : ℕ) (z t : ℝ) : ℝ :=
  M_d d t * rexp (-beta_d d t * (1 - z))

theorem exp_dt_sub_one_pos {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    0 < rexp ((d : ℝ) * t) - 1 := by
  have hdt : 0 < (d : ℝ) * t := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  linarith [Real.one_lt_exp_iff.mpr hdt]

theorem one_sub_exp_neg_dt_pos {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    0 < 1 - rexp (-(d : ℝ) * t) := by
  have hdt : -(d : ℝ) * t < 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith
  linarith [Real.exp_lt_one_iff.mpr hdt]

theorem beta_d_pos {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) : 0 < beta_d d t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hexp := exp_dt_sub_one_pos hd ht
  unfold beta_d
  positivity

theorem M_d_pos {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) : 0 < M_d d t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := one_sub_exp_neg_dt_pos hd ht
  unfold M_d
  positivity

theorem W_d_pos {d : ℕ} (hd : 0 < d) (z : ℝ) {t : ℝ} (ht : 0 < t) : 0 < W_d d z t := by
  unfold W_d
  exact mul_pos (M_d_pos hd ht) (Real.exp_pos _)

/-! ## 1. Time and Angular Derivatives of `W_d` -/

theorem hasDerivAt_beta_d {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (beta_d d) (-(2 * (beta_d d t) ^ 2 + (d : ℝ) * beta_d d t)) t := by
  have hexp_pos := exp_dt_sub_one_pos hd ht
  have hd_inner : HasDerivAt (fun s : ℝ => 2 * (rexp ((d : ℝ) * s) - 1))
      (2 * ((d : ℝ) * rexp ((d : ℝ) * t))) t := by
    have h1 : HasDerivAt (fun s : ℝ => (d : ℝ) * s) (d : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (d : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => rexp ((d : ℝ) * s) - 1)
        (rexp ((d : ℝ) * t) * (d : ℝ)) t := (h1.exp).sub_const 1
    exact (h2.const_mul 2).congr_deriv (by ring)
  have hquot := (hasDerivAt_const t (d : ℝ)).div hd_inner (by positivity)
  refine hquot.congr_deriv ?_
  unfold beta_d
  have hne : rexp ((d : ℝ) * t) - 1 ≠ 0 := hexp_pos.ne'
  field_simp [hne]
  ring

theorem hasDerivAt_M_d {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (M_d d) (-(d : ℝ) * beta_d d t * M_d d t) t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1_pos := one_sub_exp_neg_dt_pos hd ht
  have hexp_pos := exp_dt_sub_one_pos hd ht
  let g : ℝ → ℝ := fun s => (d : ℝ) / (4 * π * (1 - rexp (-(d : ℝ) * s)))
  have hg_pos : 0 < g t := by dsimp [g]; positivity
  have hg_deriv : HasDerivAt g
      (-((d : ℝ) ^ 2 * rexp (-(d : ℝ) * t)) /
        (4 * π * (1 - rexp (-(d : ℝ) * t)) ^ 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(d : ℝ) * s) (-(d : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(d : ℝ))
    have hden : HasDerivAt (fun s : ℝ => 4 * π * (1 - rexp (-(d : ℝ) * s)))
        (4 * π * ((d : ℝ) * rexp (-(d : ℝ) * t))) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul (4 * π)).congr_deriv (by ring)
    refine ((hasDerivAt_const t (d : ℝ)).div hden (by positivity)).congr_deriv ?_
    have hpi : π ≠ 0 := pi_pos.ne'
    field_simp [h1_pos.ne', hpi]
    ring
  have hrpow := hg_deriv.rpow_const (p := (d : ℝ) / 2) (Or.inl hg_pos.ne')
  refine (show HasDerivAt (M_d d) _ t from hrpow).congr_deriv ?_
  set G := g t ^ ((d : ℝ) / 2 - 1)
  have hg_split : M_d d t = G * g t := by
    change g t ^ ((d : ℝ) / 2) = _
    rw [← Real.rpow_add_one hg_pos.ne']
    congr 1; ring
  rw [hg_split]
  dsimp [g, beta_d]
  simp only [neg_mul]
  have h1_ne : 1 - rexp (-((d : ℝ) * t)) ≠ 0 := by simpa only [neg_mul] using h1_pos.ne'
  have hpi : π ≠ 0 := pi_pos.ne'
  have he : rexp ((d : ℝ) * t) * rexp (-((d : ℝ) * t)) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp [h1_ne, hexp_pos.ne', hpi]
  linear_combination -G * he

/-- Exact time derivative of `W_d(z, t)`. -/
theorem hasDerivAt_W_d_time {d : ℕ} (hd : 0 < d) (z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => W_d d z s)
      ((-(d : ℝ) * beta_d d t + (2 * (beta_d d t) ^ 2 + (d : ℝ) * beta_d d t) * (1 - z)) *
        W_d d z t) t := by
  have hM := hasDerivAt_M_d hd ht
  have hb : HasDerivAt (fun s => -beta_d d s * (1 - z))
      ((2 * (beta_d d t) ^ 2 + (d : ℝ) * beta_d d t) * (1 - z)) t :=
    ((hasDerivAt_beta_d hd ht).neg.mul_const (1 - z)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s => rexp (-beta_d d s * (1 - z)))
      (rexp (-beta_d d t * (1 - z)) *
        ((2 * (beta_d d t) ^ 2 + (d : ℝ) * beta_d d t) * (1 - z))) t := hb.exp
  have hprod : HasDerivAt (fun s => M_d d s * rexp (-beta_d d s * (1 - z))) _ t :=
    hM.mul hexp
  refine (show HasDerivAt (fun s => W_d d z s) _ t from hprod).congr_deriv ?_
  unfold W_d
  ring

/-- Along a single great circle `cos u • ξ + sin u • v`, the second derivative at `u = 0`
of `u ↦ M * exp(-β (1 - ⟪circle ξ v u, η⟫))` equals `(β² ⟪v, η⟫² - β ⟪ξ, η⟫) * W`. -/
theorem circle_second_W_d (d : ℕ) (t : ℝ) (ξ v η : E (d + 1)) :
    deriv (deriv (fun u : ℝ => W_d d ⟪SphereDimension.circle ξ v u, η⟫_ℝ t)) 0 =
      ((beta_d d t) ^ 2 * ⟪v, η⟫_ℝ ^ 2 - beta_d d t * ⟪ξ, η⟫_ℝ) * W_d d ⟪ξ, η⟫_ℝ t := by
  let a := ⟪ξ, η⟫_ℝ
  let b := ⟪v, η⟫_ℝ
  let M := M_d d t
  let β := beta_d d t
  have h_inner : (fun u : ℝ => W_d d ⟪SphereDimension.circle ξ v u, η⟫_ℝ t) =
      fun u => M * rexp (-β * (1 - (a * cos u + b * sin u))) := by
    ext u
    unfold W_d SphereDimension.circle
    congr 3
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  rw [h_inner]
  have hd1 : ∀ u : ℝ, HasDerivAt
      (fun w : ℝ => M * rexp (-β * (1 - (a * cos w + b * sin w))))
      (M * rexp (-β * (1 - (a * cos u + b * sin u))) *
        (β * (-a * sin u + b * cos u))) u := by
    intro u
    have hg : HasDerivAt (fun w : ℝ => a * cos w + b * sin w) (-a * sin u + b * cos u) u :=
      (((hasDerivAt_cos u).const_mul a).add ((hasDerivAt_sin u).const_mul b)).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun w : ℝ => -β * (1 - (a * cos w + b * sin w)))
        (β * (-a * sin u + b * cos u)) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub hg).const_mul (-β)).congr_deriv (by ring)
    exact ((hexp_arg.exp).const_mul M).congr_deriv (by ring)
  have hderiv1 : deriv (fun w : ℝ => M * rexp (-β * (1 - (a * cos w + b * sin w)))) =
      fun u => M * rexp (-β * (1 - (a * cos u + b * sin u))) *
        (β * (-a * sin u + b * cos u)) := funext fun u => (hd1 u).deriv
  rw [hderiv1]
  have hf1 := hd1 0
  have hf2 : HasDerivAt (fun u : ℝ => β * (-a * sin u + b * cos u))
      (β * (-a * cos 0 - b * sin 0)) 0 := by
    have hcs : HasDerivAt (fun u : ℝ => -a * sin u + b * cos u) (-a * cos 0 - b * sin 0) 0 :=
      (((hasDerivAt_sin 0).const_mul (-a)).add ((hasDerivAt_cos 0).const_mul b)).congr_deriv
        (by ring)
    exact hcs.const_mul β
  have hd2 : HasDerivAt (fun u : ℝ =>
      M * rexp (-β * (1 - (a * cos u + b * sin u))) * (β * (-a * sin u + b * cos u))) _ 0 :=
    hf1.mul hf2
  rw [hd2.deriv]
  unfold W_d
  dsimp [M, β, a, b]
  simp only [cos_zero, sin_zero, mul_one, mul_zero, add_zero, sub_zero, zero_add]
  ring

/-- Orthonormal Parseval identity for the tangent frame `radialFrame ξ`:
`∑ j : Fin d, ⟪radialFrame ξ j.succ, η⟫² = 1 - ⟪ξ, η⟫²` for `ξ, η ∈ S^d`. -/
theorem sum_sq_inner_radialFrame {d : ℕ} (ξ η : SpherePoisson.S (d + 1)) :
    (∑ j : Fin d, ⟪radialFrame ξ j.succ, (η : E (d + 1))⟫_ℝ ^ 2) =
      1 - ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ ^ 2 := by
  have hfull : (∑ k : Fin (d + 1), ⟪radialFrame ξ k, (η : E (d + 1))⟫_ℝ ^ 2) =
      ‖(η : E (d + 1))‖ ^ 2 := by
    simpa [real_inner_comm] using (radialFrame ξ).sum_sq_inner_right (η : E (d + 1))
  rw [Fin.sum_univ_succ, radialFrame_zero ξ, unit_norm η, one_pow] at hfull
  linarith

/-- Exact intrinsic spherical Laplace–Beltrami action on `ξ ↦ W_d(⟪ξ, η⟫, t)`. -/
theorem angular_trace_W_d (d : ℕ) (t : ℝ) (ξ η : SpherePoisson.S (d + 1)) :
    (∑ j : Fin d, deriv (deriv (fun u : ℝ =>
        W_d d ⟪SphereDimension.circle (ξ : E (d + 1)) (radialFrame ξ j.succ) u,
          (η : E (d + 1))⟫_ℝ t)) 0) =
      ((1 - ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ ^ 2) * (beta_d d t) ^ 2 -
        (d : ℝ) * ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ * beta_d d t) *
        W_d d ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ t := by
  simp_rw [circle_second_W_d, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_sq_inner_radialFrame]
  ring

/-- **Lemma 5.1 (Exact PDE Supersolution Identity):**
For every `d ≥ 1`, `t > 0`, and `ξ, η ∈ S^d`,
`(∂_t - Δ_{S^d}) W_d(⟪ξ, η⟫, t) = β_d(t)² (1 - ⟪ξ, η⟫)² W_d(⟪ξ, η⟫, t) ≥ 0`. -/
theorem global_heat_supersolution_pde {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (ξ η : SpherePoisson.S (d + 1)) :
    deriv (fun s => W_d d ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ s) t -
      (∑ j : Fin d, deriv (deriv (fun u : ℝ =>
          W_d d ⟪SphereDimension.circle (ξ : E (d + 1)) (radialFrame ξ j.succ) u,
            (η : E (d + 1))⟫_ℝ t)) 0) =
      (beta_d d t) ^ 2 * (1 - ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ) ^ 2 *
        W_d d ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ t ∧
    0 ≤ deriv (fun s => W_d d ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ s) t -
      (∑ j : Fin d, deriv (deriv (fun u : ℝ =>
          W_d d ⟪SphereDimension.circle (ξ : E (d + 1)) (radialFrame ξ j.succ) u,
            (η : E (d + 1))⟫_ℝ t)) 0) := by
  have ht_deriv := (hasDerivAt_W_d_time hd ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ ht).deriv
  have hang := angular_trace_W_d d t ξ η
  have hid : deriv (fun s => W_d d ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ s) t -
      (∑ j : Fin d, deriv (deriv (fun u : ℝ =>
          W_d d ⟪SphereDimension.circle (ξ : E (d + 1)) (radialFrame ξ j.succ) u,
            (η : E (d + 1))⟫_ℝ t)) 0) =
      (beta_d d t) ^ 2 * (1 - ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ) ^ 2 *
        W_d d ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ t := by
    rw [ht_deriv, hang]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hW := (W_d_pos hd ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ ht).le
  positivity

/-! ## 2. Short-Time Off-Diagonal Gaussian Upper Bound (`0 < t ≤ 1 / d`) -/

/-- For `0 ≤ u ≤ 1`, `u / 2 ≤ 1 - e^{-u}`. -/
theorem half_le_one_sub_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - rexp (-u) := by
  let g : ℝ → ℝ := fun x => (1 - rexp (-x)) - (x - x ^ 2 / 2)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (rexp (-x) - (1 - x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 - rexp (-y)) (rexp (-x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_neg x).exp)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - x) x :=
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    exact h1.sub h2
  have hmono : Monotone g := monotone_of_deriv_nonneg
    (fun x => (hg_deriv x).differentiableAt)
    (fun x => by rw [(hg_deriv x).deriv]; linarith [Real.add_one_le_exp (-x)])
  have hg0 : g 0 ≤ g u := hmono hu0
  dsimp [g] at hg0
  simp only [neg_zero, Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hg0
  nlinarith

/-- For `0 ≤ u ≤ 1`, `e^u - 1 ≤ 2 u` (by convexity of `exp` on `[0, 1]` and `e < 3`). -/
theorem exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    rexp u - 1 ≤ 2 * u := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he3 : rexp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

/-- **Lemma 5.1 (Short-Time Gaussian Upper Bound):**
Whenever `d ≥ 1` and `0 < t ≤ 1 / d`, for all `ξ, η ∈ S^d`,
`W_d(⟪ξ, η⟫, t) ≤ (2 π t)^{-d/2} exp(-d_{S^d}(ξ, η)² / (2 π² t))`. -/
theorem W_d_short_time_bound {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (ht_le : t ≤ 1 / (d : ℝ)) (ξ η : SpherePoisson.S (d + 1)) :
    W_d d ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ t ≤
      (2 * π * t) ^ (-((d : ℝ) / 2)) *
        rexp (-(InnerProductGeometry.angle (ξ : E (d + 1)) (η : E (d + 1))) ^ 2 /
          (2 * π ^ 2 * t)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdt_pos : 0 < (d : ℝ) * t := by positivity
  have hdt_le1 : (d : ℝ) * t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ht_le hd'.le
    field_simp [hd'.ne'] at this
    exact this
  have hM_le : M_d d t ≤ (2 * π * t) ^ (-((d : ℝ) / 2)) := by
    unfold M_d
    have h1 : (d : ℝ) * t / 2 ≤ 1 - rexp (-(d : ℝ) * t) := by
      simpa only [neg_mul] using half_le_one_sub_exp_neg hdt_pos.le hdt_le1
    have hbase : (d : ℝ) / (4 * π * (1 - rexp (-(d : ℝ) * t))) ≤ (2 * π * t)⁻¹ := by
      have hden : 0 < 4 * π * (1 - rexp (-(d : ℝ) * t)) := by
        have := one_sub_exp_neg_dt_pos hd ht; positivity
      rw [inv_eq_one_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith [pi_pos]
    calc ((d : ℝ) / (4 * π * (1 - rexp (-(d : ℝ) * t)))) ^ ((d : ℝ) / 2)
        ≤ ((2 * π * t)⁻¹) ^ ((d : ℝ) / 2) := by
          apply Real.rpow_le_rpow
          · have := one_sub_exp_neg_dt_pos hd ht; positivity
          · exact hbase
          · positivity
      _ = (2 * π * t) ^ (-((d : ℝ) / 2)) := by
          rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  let θ := InnerProductGeometry.angle (ξ : E (d + 1)) (η : E (d + 1))
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hθpi : θ ≤ π := InnerProductGeometry.angle_le_pi _ _
  have hcos : ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ = cos θ := by
    have hc := InnerProductGeometry.cos_angle (ξ : E (d + 1)) (η : E (d + 1))
    rw [unit_norm, unit_norm, mul_one, div_one] at hc
    exact hc.symm
  have h1_sub_cos : 2 * (θ / π) ^ 2 ≤ 1 - ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ := by
    rw [hcos]
    have h_cos := Real.cos_le_one_sub_mul_cos_sq (x := θ) (by rw [abs_of_nonneg hθ0]; exact hθpi)
    have h_eq : 2 / π ^ 2 * θ ^ 2 = 2 * (θ / π) ^ 2 := by ring
    linarith
  have hbeta_ge : 1 / (4 * t) ≤ beta_d d t := by
    unfold beta_d
    have hexp_pos := exp_dt_sub_one_pos hd ht
    have hexp_le := exp_sub_one_le_two_mul hdt_pos.le hdt_le1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp_le : rexp (-beta_d d t * (1 - ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ)) ≤
      rexp (-θ ^ 2 / (2 * π ^ 2 * t)) := by
    apply Real.exp_le_exp.mpr
    have hprod : (1 / (4 * t)) * (2 * (θ / π) ^ 2) ≤
        beta_d d t * (1 - ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ) :=
      mul_le_mul hbeta_ge h1_sub_cos (by positivity) (beta_d_pos hd ht).le
    have hid : (1 / (4 * t)) * (2 * (θ / π) ^ 2) = θ ^ 2 / (2 * π ^ 2 * t) := by
      field_simp [pi_pos.ne', ht.ne']
      ring
    rw [neg_mul, neg_div, neg_le_neg_iff, ← hid]
    exact hprod
  unfold W_d
  exact mul_le_mul hM_le hexp_le (Real.exp_pos _).le (by positivity)

/-! ## 3. Parabolic Comparison Principle for Supersolutions on `[0, T] × S^d` -/

private theorem second_nonneg_at_localMin {f : ℝ → ℝ} {x : ℝ}
    (min : IsLocalMin f x) (c : ContinuousAt f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra! neg
  have max := isLocalMax_of_deriv_deriv_neg neg min.deriv_eq_zero c
  have eq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [min, max] with y low high using le_antisymm high low
  have z := eq.deriv.deriv_eq
  simp at z
  linarith

/-- Parabolic comparison principle on `[0, T] × S^d` for any continuous function `v`
with `v(0, ·) ≥ 0` and `(∂_t - Δ_{S^d}) v ≥ 0` (`HasDerivAt (v · x) L t` with `L ≥ Δ_{S^d} v`). -/
theorem spherical_supercaloric_nonnegative {m : ℕ} (v : ℝ → E (m + 1) → ℝ)
    (T : ℝ) (Tp : 0 ≤ T)
    (joint : Continuous (fun p : ℝ × SpherePoisson.S (m + 1) => v p.1 p.2))
    (initial : ∀ x : SpherePoisson.S (m + 1), 0 ≤ v 0 x)
    (super : ∀ t ∈ Icc 0 T, ∀ x : SpherePoisson.S (m + 1),
      ∃ L : ℝ,
        (∑ j : Fin m, deriv (deriv (fun u =>
            v t (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u))) 0) ≤ L ∧
        HasDerivAt (fun u => v u x) L t) :
    ∀ x : SpherePoisson.S (m + 1), 0 ≤ v T x := by
  intro x
  by_contra! bad
  let ε := -v T x / (2 * (T + 1))
  have ep : 0 < ε := div_pos (neg_pos.mpr bad) (by linarith)
  let w (p : ℝ × SpherePoisson.S (m + 1)) := v p.1 p.2 + ε * p.1
  have wc : Continuous w := joint.add (continuous_const.mul continuous_fst)
  let K := Icc (0 : ℝ) T ×ˢ (univ : Set (SpherePoisson.S (m + 1)))
  have memK : (T, x) ∈ K := ⟨⟨Tp, le_rfl⟩, mem_univ _⟩
  obtain ⟨⟨t, z⟩, tz, attain⟩ :=
    (isCompact_Icc.prod isCompact_univ).exists_isMinOn ⟨(T, x), memK⟩ wc.continuousOn
  have minAt : w (t, z) ≤ w (T, x) := attain memK
  have finalNeg : w (T, x) < 0 := by
    change v T x + ε * T < 0
    have eqε : ε * (2 * (T + 1)) = -v T x := by dsimp [ε]; field_simp
    nlinarith [mul_nonneg ep.le Tp]
  have valNeg := minAt.trans_lt finalNeg
  have tpos : 0 < t := by
    apply lt_of_le_of_ne tz.1.1
    rintro rfl
    exact (not_lt_of_ge (initial z)) (by simpa [w] using valNeg)
  have timeMin : IsMinOn (fun s : ℝ => v s z + ε * s) (Icc 0 T) t := by
    intro s hs
    exact attain (show (s, z) ∈ K from ⟨hs, mem_univ _⟩)
  have trace : 0 ≤ ∑ j : Fin m, deriv (deriv (fun u =>
      v t (SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u))) 0 := by
    apply Finset.sum_nonneg
    intro j _
    let p : ℝ → SpherePoisson.S (m + 1) := fun u =>
      ⟨SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u,
        mem_sphere_zero_iff_norm.mpr (radialFrame_circle z j u)⟩
    have p0 : p 0 = z := Subtype.ext (by simp [p, SphereDimension.circle])
    have pc : Continuous p := continuous_induced_rng.mpr (show Continuous
      (fun u : ℝ => cos u • (z : E (m + 1)) + sin u • (radialFrame z j.succ)) by fun_prop)
    have mc : IsLocalMin (fun u : ℝ => v t (p u)) 0 := by
      apply Eventually.of_forall
      intro u
      change v t (p 0) ≤ v t (p u)
      rw [p0]
      have hz := attain (show (t, p u) ∈ K from ⟨tz.1, mem_univ _⟩)
      change v t z + ε * t ≤ v t (p u) + ε * t at hz
      linarith
    exact second_nonneg_at_localMin mc (joint.comp (continuous_const.prodMk pc)).continuousAt
  obtain ⟨L, hL_ge, hdt⟩ := super t tz.1 z
  have dt : HasDerivAt (fun s : ℝ => v s z + ε * s) (L + ε) t := by
    simpa only [Pi.add_def, id_eq, mul_one] using hdt.add ((hasDerivAt_id t).const_mul ε)
  have back : (0 : ℝ) - t ∈ posTangentConeAt (Icc 0 T) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      (convex_Icc _ _ |>.segment_subset tz.1 ⟨le_rfl, Tp⟩)
  have slope := timeMin.isLocalMinOn.hasFDerivWithinAt_nonneg
    dt.hasFDerivAt.hasFDerivWithinAt back
  change 0 ≤ ((0 : ℝ) - t) • (L + ε) at slope
  have plus : 0 < L + ε := by linarith
  exact (not_le_of_gt (mul_pos tpos plus)) (by simpa using slope)

end SphericalMaximal
