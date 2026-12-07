/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Ambient-Gaussian Angular Subordination (`Lemma 2.1`)

Formalizes Lemma 2.1 unconditionally:
for every integer `d ≥ 2` (`n = d + 1 ≥ 3`), every `τ > 0`, every `f ∈ L¹(S^d, σ)`, and
every `ξ₀ ∈ S^d`,
  `∫⁻ η, ENNReal.ofReal (ambientProjKernel d τ ξ₀ η) * ‖f η‖ₑ ∂σ ≤ sphericalHeatMaximalAbs hn f ξ₀`.
-/
import SphereOperators
import AcuteCapKernel
import GlobalSupersolution
import KernelComposition
import KernelIntegrable
import HarmonicDensity
import PositiveApproximation
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option maxHeartbeats 1600000
noncomputable section
open Set Metric Filter MeasureTheory InnerProductSpace Real
open scoped Topology ENNReal NNReal RealInnerProductSpace
open CapCoordinates ConeSurface SphericalHarmonics SphereExtension

namespace SphericalMaximal

/-! ## 1. Elementary 1D Mean-Value and Finite-Difference Consistency Bounds -/

theorem abs_sub_le_of_deriv_le {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (_hC : 0 ≤ C)
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hb : ∀ x ∈ Icc a b, |g' x| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have hnorm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (C := C)
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => by simpa [Real.norm_eq_abs] using hb x hx)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hnorm

theorem backward_diff_consistency {g g₁ g₂ : ℝ → ℝ} {t δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hd1 : ∀ s ∈ Icc t (t + δ), HasDerivAt g (g₁ s) s)
    (hd2 : ∀ s ∈ Icc t (t + δ), HasDerivAt g₁ (g₂ s) s)
    (hb2 : ∀ s ∈ Icc t (t + δ), |g₂ s| ≤ C) :
    |(g (t + δ) - g t) / δ - g₁ (t + δ)| ≤ C * δ := by
  let φ : ℝ → ℝ := fun u => g (t + δ) - g (t + δ - u) - u * g₁ (t + δ)
  have hφ_deriv : ∀ u ∈ Icc 0 δ, HasDerivAt φ (g₁ (t + δ - u) - g₁ (t + δ)) u := by
    intro u hu
    have hmem : t + δ - u ∈ Icc t (t + δ) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hlin : HasDerivAt (fun v : ℝ => t + δ - v) (-1) u :=
      ((hasDerivAt_const u (t + δ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun v : ℝ => g (t + δ - v)) (g₁ (t + δ - u) * (-1)) u :=
      (hd1 (t + δ - u) hmem).comp u hlin
    have hmul : HasDerivAt (fun v : ℝ => v * g₁ (t + δ)) (g₁ (t + δ)) u :=
      ((hasDerivAt_id u).mul_const (g₁ (t + δ))).congr_deriv (by ring)
    exact (((hasDerivAt_const u (g (t + δ))).sub hcomp).sub hmul).congr_deriv (by ring)
  have hφ'_bound : ∀ u ∈ Icc 0 δ, |g₁ (t + δ - u) - g₁ (t + δ)| ≤ C * δ := by
    intro u hu
    have hsub : Icc (t + δ - u) (t + δ) ⊆ Icc t (t + δ) :=
      fun s hs => ⟨by linarith [hs.1, hu.2], hs.2⟩
    have h1 := abs_sub_le_of_deriv_le (a := t + δ - u) (b := t + δ) (by linarith [hu.1]) hC
      (fun s hs => hd2 s (hsub hs)) (fun s hs => hb2 s (hsub hs))
    rw [abs_sub_comm]
    exact h1.trans (by nlinarith [hu.2, hC])
  have hφ_bound := abs_sub_le_of_deriv_le (a := 0) (b := δ) hδ.le (mul_nonneg hC hδ.le)
    hφ_deriv hφ'_bound
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφδ : φ δ = (g (t + δ) - g t) - δ * g₁ (t + δ) := by simp [φ]
  rw [hφ0, sub_zero, hφδ] at hφ_bound
  have hdiv : ((g (t + δ) - g t) - δ * g₁ (t + δ)) / δ = (g (t + δ) - g t) / δ - g₁ (t + δ) := by
    field_simp [hδ.ne']
  rw [← hdiv, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
  nlinarith

theorem central_first_consistency {g g₁ g₂ : ℝ → ℝ} {r h C₂ : ℝ}
    (hh : 0 < h) (hC₂ : 0 ≤ C₂)
    (hd1 : ∀ x ∈ Icc (r - h) (r + h), HasDerivAt g (g₁ x) x)
    (hd2 : ∀ x ∈ Icc (r - h) (r + h), HasDerivAt g₁ (g₂ x) x)
    (hb2 : ∀ x ∈ Icc (r - h) (r + h), |g₂ x| ≤ C₂) :
    |(g (r + h) - g (r - h)) / (2 * h) - g₁ r| ≤ C₂ * h := by
  let ψ : ℝ → ℝ := fun u => g (r + u) - g (r - u) - 2 * u * g₁ r
  have hψ_deriv : ∀ u ∈ Icc 0 h, HasDerivAt ψ (g₁ (r + u) + g₁ (r - u) - 2 * g₁ r) u := by
    intro u hu
    have hp : HasDerivAt (fun v : ℝ => g (r + v)) (g₁ (r + u)) u := by
      have hm : r + u ∈ Icc (r - h) (r + h) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hl : HasDerivAt (fun v : ℝ => r + v) 1 u :=
        ((hasDerivAt_const u r).add (hasDerivAt_id u)).congr_deriv (by ring)
      exact ((hd1 (r + u) hm).comp u hl).congr_deriv (by ring)
    have hn : HasDerivAt (fun v : ℝ => g (r - v)) (-g₁ (r - u)) u := by
      have hm : r - u ∈ Icc (r - h) (r + h) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hl : HasDerivAt (fun v : ℝ => r - v) (-1) u :=
        ((hasDerivAt_const u r).sub (hasDerivAt_id u)).congr_deriv (by ring)
      exact ((hd1 (r - u) hm).comp u hl).congr_deriv (by ring)
    have hc : HasDerivAt (fun v : ℝ => 2 * v * g₁ r) (2 * g₁ r) u :=
      (((hasDerivAt_id u).const_mul 2).mul_const (g₁ r)).congr_deriv (by ring)
    exact ((hp.sub hn).sub hc).congr_deriv (by ring)
  have hψ'_bound : ∀ u ∈ Icc 0 h, |g₁ (r + u) + g₁ (r - u) - 2 * g₁ r| ≤ 2 * C₂ * h := by
    intro u hu
    have hsub1 : Icc r (r + u) ⊆ Icc (r - h) (r + h) :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hu.2]⟩
    have hsub2 : Icc (r - u) r ⊆ Icc (r - h) (r + h) :=
      fun x hx => ⟨by linarith [hx.1, hu.2], by linarith [hx.2]⟩
    have b_right := abs_sub_le_of_deriv_le (a := r) (b := r + u) (by linarith [hu.1]) hC₂
      (fun x hx => hd2 x (hsub1 hx)) (fun x hx => hb2 x (hsub1 hx))
    have b_left := abs_sub_le_of_deriv_le (a := r - u) (b := r) (by linarith [hu.1]) hC₂
      (fun x hx => hd2 x (hsub2 hx)) (fun x hx => hb2 x (hsub2 hx))
    have htri : |g₁ (r + u) + g₁ (r - u) - 2 * g₁ r| ≤
        |g₁ (r + u) - g₁ r| + |g₁ r - g₁ (r - u)| := by
      rw [show g₁ (r + u) + g₁ (r - u) - 2 * g₁ r = (g₁ (r + u) - g₁ r) - (g₁ r - g₁ (r - u)) by ring]
      exact abs_sub _ _
    nlinarith [hu.2, hC₂]
  have hψ_bound := abs_sub_le_of_deriv_le (a := 0) (b := h) hh.le (by positivity)
    hψ_deriv hψ'_bound
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0, sub_zero, sub_zero] at hψ_bound
  have hdiv : ψ h / (2 * h) = (g (r + h) - g (r - h)) / (2 * h) - g₁ r := by
    dsimp [ψ]; field_simp [hh.ne']
  rw [← hdiv, abs_div, abs_of_pos (by positivity : 0 < 2 * h), div_le_iff₀ (by positivity)]
  nlinarith

theorem central_second_consistency {g g₁ g₂ g₃ : ℝ → ℝ} {r h C₃ : ℝ}
    (hh : 0 < h) (hC₃ : 0 ≤ C₃)
    (hd1 : ∀ x ∈ Icc (r - h) (r + h), HasDerivAt g (g₁ x) x)
    (hd2 : ∀ x ∈ Icc (r - h) (r + h), HasDerivAt g₁ (g₂ x) x)
    (hd3 : ∀ x ∈ Icc (r - h) (r + h), HasDerivAt g₂ (g₃ x) x)
    (hb3 : ∀ x ∈ Icc (r - h) (r + h), |g₃ x| ≤ C₃) :
    |(g (r + h) - 2 * g r + g (r - h)) / h ^ 2 - g₂ r| ≤ 2 * C₃ * h := by
  let φ : ℝ → ℝ := fun u => g (r + u) + g (r - u) - 2 * g r - u ^ 2 * g₂ r
  let φ₁ : ℝ → ℝ := fun u => g₁ (r + u) - g₁ (r - u) - 2 * u * g₂ r
  have hφ_d1 : ∀ u ∈ Icc 0 h, HasDerivAt φ (φ₁ u) u := by
    intro u hu
    have hp : HasDerivAt (fun v : ℝ => g (r + v)) (g₁ (r + u)) u := by
      have hm : r + u ∈ Icc (r - h) (r + h) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hl : HasDerivAt (fun v : ℝ => r + v) 1 u :=
        ((hasDerivAt_const u r).add (hasDerivAt_id u)).congr_deriv (by ring)
      exact ((hd1 (r + u) hm).comp u hl).congr_deriv (by ring)
    have hn : HasDerivAt (fun v : ℝ => g (r - v)) (-g₁ (r - u)) u := by
      have hm : r - u ∈ Icc (r - h) (r + h) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hl : HasDerivAt (fun v : ℝ => r - v) (-1) u :=
        ((hasDerivAt_const u r).sub (hasDerivAt_id u)).congr_deriv (by ring)
      exact ((hd1 (r - u) hm).comp u hl).congr_deriv (by ring)
    have hq : HasDerivAt (fun v : ℝ => v ^ 2 * g₂ r) (2 * u * g₂ r) u :=
      (((hasDerivAt_pow 2 u)).mul_const (g₂ r)).congr_deriv (by ring)
    exact ((((hp.add hn).sub_const (2 * g r)).sub hq)).congr_deriv (by dsimp [φ₁]; ring)
  have hφ₁_d1 : ∀ u ∈ Icc 0 h, HasDerivAt φ₁ (g₂ (r + u) + g₂ (r - u) - 2 * g₂ r) u := by
    intro u hu
    have hp : HasDerivAt (fun v : ℝ => g₁ (r + v)) (g₂ (r + u)) u := by
      have hm : r + u ∈ Icc (r - h) (r + h) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hl : HasDerivAt (fun v : ℝ => r + v) 1 u :=
        ((hasDerivAt_const u r).add (hasDerivAt_id u)).congr_deriv (by ring)
      exact ((hd2 (r + u) hm).comp u hl).congr_deriv (by ring)
    have hn : HasDerivAt (fun v : ℝ => g₁ (r - v)) (-g₂ (r - u)) u := by
      have hm : r - u ∈ Icc (r - h) (r + h) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hl : HasDerivAt (fun v : ℝ => r - v) (-1) u :=
        ((hasDerivAt_const u r).sub (hasDerivAt_id u)).congr_deriv (by ring)
      exact ((hd2 (r - u) hm).comp u hl).congr_deriv (by ring)
    have hc : HasDerivAt (fun v : ℝ => 2 * v * g₂ r) (2 * g₂ r) u :=
      (((hasDerivAt_id u).const_mul 2).mul_const (g₂ r)).congr_deriv (by ring)
    exact ((hp.sub hn).sub hc).congr_deriv (by ring)
  have hφ₂_bound : ∀ u ∈ Icc 0 h, |g₂ (r + u) + g₂ (r - u) - 2 * g₂ r| ≤ 2 * C₃ * h := by
    intro u hu
    have hsub1 : Icc r (r + u) ⊆ Icc (r - h) (r + h) :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hu.2]⟩
    have hsub2 : Icc (r - u) r ⊆ Icc (r - h) (r + h) :=
      fun x hx => ⟨by linarith [hx.1, hu.2], by linarith [hx.2]⟩
    have b_right := abs_sub_le_of_deriv_le (a := r) (b := r + u) (by linarith [hu.1]) hC₃
      (fun x hx => hd3 x (hsub1 hx)) (fun x hx => hb3 x (hsub1 hx))
    have b_left := abs_sub_le_of_deriv_le (a := r - u) (b := r) (by linarith [hu.1]) hC₃
      (fun x hx => hd3 x (hsub2 hx)) (fun x hx => hb3 x (hsub2 hx))
    have htri : |g₂ (r + u) + g₂ (r - u) - 2 * g₂ r| ≤
        |g₂ (r + u) - g₂ r| + |g₂ r - g₂ (r - u)| := by
      rw [show g₂ (r + u) + g₂ (r - u) - 2 * g₂ r = (g₂ (r + u) - g₂ r) - (g₂ r - g₂ (r - u)) by ring]
      exact abs_sub _ _
    nlinarith [hu.2, hC₃]
  have hφ₁_bound : ∀ u ∈ Icc 0 h, |φ₁ u| ≤ 2 * C₃ * h ^ 2 := by
    intro u hu
    have hsub : Icc 0 u ⊆ Icc 0 h := fun x hx => ⟨hx.1, hx.2.trans hu.2⟩
    have b := abs_sub_le_of_deriv_le (a := 0) (b := u) hu.1 (by positivity)
      (fun x hx => hφ₁_d1 x (hsub hx)) (fun x hx => hφ₂_bound x (hsub hx))
    have h0 : φ₁ 0 = 0 := by simp [φ₁]
    rw [h0, sub_zero, sub_zero] at b
    have hmul : 2 * C₃ * h * u ≤ 2 * C₃ * h ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hu.2 (by positivity)
    exact b.trans hmul
  have hφ_bound := abs_sub_le_of_deriv_le (a := 0) (b := h) hh.le (by positivity)
    hφ_d1 hφ₁_bound
  have hφ0 : φ 0 = 0 := by simp [φ]; ring
  rw [hφ0, sub_zero, sub_zero] at hφ_bound
  have hdiv : φ h / h ^ 2 = (g (r + h) - 2 * g r + g (r - h)) / h ^ 2 - g₂ r := by
    dsimp [φ]; field_simp [hh.ne']; ring
  rw [← hdiv, abs_div, abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh)]
  nlinarith

theorem abs_exp_sub_one_sub_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |rexp x - 1 - x| ≤ x ^ 2 := by
  have hlo : 0 ≤ rexp x - 1 - x := by linarith [Real.add_one_le_exp x]
  rw [abs_of_nonneg hlo]
  let ψ : ℝ → ℝ := fun u => 1 + u + u ^ 2 - rexp u
  have hψ_d : ∀ u : ℝ, HasDerivAt ψ (1 + 2 * u - rexp u) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => 1 + v + v ^ 2) (1 + 2 * u) u :=
      (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).add (hasDerivAt_pow 2 u)).congr_deriv
        (by ring)
    exact h1.sub (Real.hasDerivAt_exp u)
  have hmono : MonotoneOn ψ (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun u _ => (hψ_d u).continuousAt.continuousWithinAt)
    (fun u _ => (hψ_d u).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu' : u ∈ Icc 0 1 := interior_subset hu
      rw [(hψ_d u).deriv]
      linarith [exp_sub_one_le_two_mul hu'.1 hu'.2])
  have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  dsimp [ψ] at h0
  rw [Real.exp_zero] at h0
  linarith

/-! ## 2. Scalar Polar Gaussian Kernel and Pointwise Polar Heat Identity -/

def gaussScalar (d : ℕ) (z_sq α s r : ℝ) : ℝ :=
  (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-(r ^ 2 - 2 * r * α + z_sq) / (4 * s))

theorem gaussScalar_eq_ambient (d : ℕ) (z η : E (d + 1)) (hη : ‖η‖ = 1) (s r : ℝ) :
    gaussScalar d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r =
      (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖r • η - z‖ ^ 2 / (4 * s)) := by
  unfold gaussScalar
  congr 3
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hη, real_inner_smul_left]
  ring

def gaussScalar_ds (d : ℕ) (z_sq α s r : ℝ) : ℝ :=
  (-(((d + 1 : ℕ) : ℝ) / (2 * s)) + (r ^ 2 - 2 * r * α + z_sq) / (4 * s ^ 2)) *
    gaussScalar d z_sq α s r

def gaussScalar_dss (d : ℕ) (z_sq α s r : ℝ) : ℝ :=
  ((((d + 1 : ℕ) : ℝ) / (2 * s ^ 2) - 2 * (r ^ 2 - 2 * r * α + z_sq) / (4 * s ^ 3)) +
    (-(((d + 1 : ℕ) : ℝ) / (2 * s)) + (r ^ 2 - 2 * r * α + z_sq) / (4 * s ^ 2)) ^ 2) *
    gaussScalar d z_sq α s r

def gaussScalar_dr (d : ℕ) (z_sq α s r : ℝ) : ℝ :=
  (-(r - α) / (2 * s)) * gaussScalar d z_sq α s r

def gaussScalar_drr (d : ℕ) (z_sq α s r : ℝ) : ℝ :=
  ((r - α) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gaussScalar d z_sq α s r

def gaussScalar_drrr (d : ℕ) (z_sq α s r : ℝ) : ℝ :=
  (3 * (r - α) / (4 * s ^ 2) - (r - α) ^ 3 / (8 * s ^ 3)) * gaussScalar d z_sq α s r

def gaussScalar_ds_dr (d : ℕ) (z_sq α s r : ℝ) : ℝ :=
  ((r - α) / (2 * s ^ 2)) * gaussScalar d z_sq α s r +
    (-(r - α) / (2 * s)) * gaussScalar_ds d z_sq α s r

def gaussScalar_ds_drr (d : ℕ) (z_sq α s r : ℝ) : ℝ :=
  (-(r - α) ^ 2 / (2 * s ^ 3) + 1 / (2 * s ^ 2)) * gaussScalar d z_sq α s r +
    ((r - α) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * gaussScalar_ds d z_sq α s r

theorem hasDerivAt_gaussScalar_s (d : ℕ) (z_sq α : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (fun u => gaussScalar d z_sq α u r) (gaussScalar_ds d z_sq α s r) s := by
  have h4pi : 0 < 4 * π * s := by positivity
  have hlin : HasDerivAt (fun u : ℝ => 4 * π * u) (4 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * π)
  have hp := hlin.rpow_const (p := -(((d + 1 : ℕ) : ℝ) / 2)) (Or.inl h4pi.ne')
  have hq : HasDerivAt (fun u : ℝ => -(r ^ 2 - 2 * r * α + z_sq) / (4 * u))
      ((r ^ 2 - 2 * r * α + z_sq) / (4 * s ^ 2)) s := by
    have hd : HasDerivAt (fun u : ℝ => 4 * u) 4 s := by
      simpa using (hasDerivAt_id s).const_mul 4
    refine ((hasDerivAt_const s (-(r ^ 2 - 2 * r * α + z_sq))).div hd (by positivity)).congr_deriv ?_
    field_simp [hs.ne']; ring
  have hprod := hp.mul hq.exp
  refine (show HasDerivAt (fun u => gaussScalar d z_sq α u r) _ s from hprod).congr_deriv ?_
  have hsplit : (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) =
      (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2) - 1) * (4 * π * s) := by
    rw [← Real.rpow_add_one h4pi.ne']; congr 1; ring
  unfold gaussScalar_ds gaussScalar
  rw [hsplit]
  set G := (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2) - 1)
  have hpi : π ≠ 0 := pi_pos.ne'
  field_simp [hs.ne', hpi]

theorem hasDerivAt_gaussScalar_ss (d : ℕ) (z_sq α : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (fun u => gaussScalar_ds d z_sq α u r) (gaussScalar_dss d z_sq α s r) s := by
  have hsum : HasDerivAt
      (fun u : ℝ => -(((d + 1 : ℕ) : ℝ) / (2 * u)) + (r ^ 2 - 2 * r * α + z_sq) / (4 * u ^ 2))
      (((d + 1 : ℕ) : ℝ) / (2 * s ^ 2) - 2 * (r ^ 2 - 2 * r * α + z_sq) / (4 * s ^ 3)) s := by
    have hd1 : HasDerivAt (fun u : ℝ => -(((d + 1 : ℕ) : ℝ) / (2 * u)))
        (((d + 1 : ℕ) : ℝ) / (2 * s ^ 2)) s := by
      have hd : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      refine (((hasDerivAt_const s (((d + 1 : ℕ) : ℝ))).div hd (by positivity)).neg).congr_deriv ?_
      field_simp [hs.ne']; ring
    have hd2 : HasDerivAt (fun u : ℝ => (r ^ 2 - 2 * r * α + z_sq) / (4 * u ^ 2))
        (-2 * (r ^ 2 - 2 * r * α + z_sq) / (4 * s ^ 3)) s := by
      have hd : HasDerivAt (fun u : ℝ => 4 * u ^ 2) (8 * s) s :=
        ((hasDerivAt_pow 2 s).const_mul 4).congr_deriv (by ring)
      refine ((hasDerivAt_const s (r ^ 2 - 2 * r * α + z_sq)).div hd (by positivity)).congr_deriv ?_
      field_simp [hs.ne']; ring
    exact (hd1.add hd2).congr_deriv (by ring)
  have hprod : HasDerivAt (fun u =>
      (-(((d + 1 : ℕ) : ℝ) / (2 * u)) + (r ^ 2 - 2 * r * α + z_sq) / (4 * u ^ 2)) *
        gaussScalar d z_sq α u r) _ s :=
    hsum.mul (hasDerivAt_gaussScalar_s d z_sq α hs r)
  refine (show HasDerivAt (fun u => gaussScalar_ds d z_sq α u r) _ s from hprod).congr_deriv ?_
  unfold gaussScalar_dss gaussScalar_ds
  ring

theorem hasDerivAt_gaussScalar_r (d : ℕ) (z_sq α : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (gaussScalar d z_sq α s) (gaussScalar_dr d z_sq α s r) r := by
  have harg : HasDerivAt (fun x : ℝ => -(x ^ 2 - 2 * x * α + z_sq) / (4 * s))
      (-(r - α) / (2 * s)) r := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * x * α + z_sq) (2 * r - 2 * α) r := by
      have h1 := hasDerivAt_pow 2 r
      have h2 : HasDerivAt (fun x : ℝ => 2 * x * α) (2 * α) r :=
        (((hasDerivAt_id r).const_mul 2).mul_const α).congr_deriv (by ring)
      exact ((h1.sub h2).add_const z_sq).congr_deriv (by ring)
    refine ((hp.neg).div_const (4 * s)).congr_deriv ?_
    field_simp [hs.ne']; ring
  refine ((harg.exp).const_mul ((4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)))).congr_deriv ?_
  unfold gaussScalar_dr gaussScalar
  ring

theorem hasDerivAt_gaussScalar_rr (d : ℕ) (z_sq α : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (gaussScalar_dr d z_sq α s) (gaussScalar_drr d z_sq α s r) r := by
  have hlin : HasDerivAt (fun x : ℝ => -(x - α) / (2 * s)) (-1 / (2 * s)) r :=
    ((((hasDerivAt_id r).sub_const α).neg).div_const (2 * s)).congr_deriv (by ring)
  refine (hlin.mul (hasDerivAt_gaussScalar_r d z_sq α hs r)).congr_deriv ?_
  unfold gaussScalar_drr gaussScalar_dr
  field_simp [hs.ne']; ring

theorem hasDerivAt_gaussScalar_rrr (d : ℕ) (z_sq α : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (gaussScalar_drr d z_sq α s) (gaussScalar_drrr d z_sq α s r) r := by
  have hsub_id : HasDerivAt (fun x : ℝ => x - α) 1 r := (hasDerivAt_id r).sub_const α
  have hq : HasDerivAt (fun x : ℝ => (x - α) ^ 2 / (4 * s ^ 2) - 1 / (2 * s))
      ((r - α) / (2 * s ^ 2)) r := by
    have h1 : HasDerivAt (fun x : ℝ => (x - α) ^ 2 / (4 * s ^ 2))
        ((2 * (r - α) ^ 1 * 1) / (4 * s ^ 2)) r := (hsub_id.pow 2).div_const (4 * s ^ 2)
    refine (h1.sub_const (1 / (2 * s))).congr_deriv ?_
    field_simp [hs.ne']; ring
  refine (hq.mul (hasDerivAt_gaussScalar_r d z_sq α hs r)).congr_deriv ?_
  unfold gaussScalar_drrr gaussScalar_dr
  field_simp [hs.ne']; ring

theorem hasDerivAt_gaussScalar_dr_s (d : ℕ) (z_sq α : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (fun u => gaussScalar_dr d z_sq α u r) (gaussScalar_ds_dr d z_sq α s r) s := by
  have h1 : HasDerivAt (fun u : ℝ => -(r - α) / (2 * u)) ((r - α) / (2 * s ^ 2)) s := by
    have hd : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    refine ((hasDerivAt_const s (-(r - α))).div hd (by positivity)).congr_deriv ?_
    field_simp [hs.ne']; ring
  exact (h1.mul (hasDerivAt_gaussScalar_s d z_sq α hs r)).congr_deriv rfl

theorem hasDerivAt_gaussScalar_drr_s (d : ℕ) (z_sq α : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (fun u => gaussScalar_drr d z_sq α u r) (gaussScalar_ds_drr d z_sq α s r) s := by
  have h1 : HasDerivAt (fun u : ℝ => (r - α) ^ 2 / (4 * u ^ 2) - 1 / (2 * u))
      (-(r - α) ^ 2 / (2 * s ^ 3) + 1 / (2 * s ^ 2)) s := by
    have hd1 : HasDerivAt (fun u : ℝ => 4 * u ^ 2) (8 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul 4).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    have p1 := (hasDerivAt_const s ((r - α) ^ 2)).div hd1 (by positivity)
    have p2 := (hasDerivAt_const s (1 : ℝ)).div hd2 (by positivity)
    refine (p1.sub p2).congr_deriv ?_
    field_simp [hs.ne']; ring
  exact (h1.mul (hasDerivAt_gaussScalar_s d z_sq α hs r)).congr_deriv rfl

def gaussCircle_d1 (d : ℕ) (z_sq a b s r θ : ℝ) : ℝ :=
  (r * (-a * sin θ + b * cos θ) / (2 * s)) * gaussScalar d z_sq (a * cos θ + b * sin θ) s r

def gaussCircle_d2 (d : ℕ) (z_sq a b s r θ : ℝ) : ℝ :=
  ((r * (-a * cos θ - b * sin θ) / (2 * s)) +
    (r * (-a * sin θ + b * cos θ) / (2 * s)) ^ 2) *
    gaussScalar d z_sq (a * cos θ + b * sin θ) s r

theorem hasDerivAt_gaussCircle_1 (d : ℕ) (z_sq a b : ℝ) {s : ℝ} (hs : 0 < s) (r θ : ℝ) :
    HasDerivAt (fun u => gaussScalar d z_sq (a * cos u + b * sin u) s r)
      (gaussCircle_d1 d z_sq a b s r θ) θ := by
  have hcs : HasDerivAt (fun u => a * cos u + b * sin u) (-a * sin θ + b * cos θ) θ :=
    (((hasDerivAt_cos θ).const_mul a).add ((hasDerivAt_sin θ).const_mul b)).congr_deriv (by ring)
  have harg : HasDerivAt (fun u => -(r ^ 2 - 2 * r * (a * cos u + b * sin u) + z_sq) / (4 * s))
      (r * (-a * sin θ + b * cos θ) / (2 * s)) θ := by
    have hmul := hcs.const_mul (2 * r)
    have hnum := ((hasDerivAt_const θ (r ^ 2)).sub hmul).add_const z_sq
    refine ((hnum.neg).div_const (4 * s)).congr_deriv ?_
    field_simp [hs.ne']; ring
  refine ((harg.exp).const_mul ((4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)))).congr_deriv ?_
  unfold gaussCircle_d1 gaussScalar; ring

theorem hasDerivAt_gaussCircle_2 (d : ℕ) (z_sq a b : ℝ) {s : ℝ} (hs : 0 < s) (r θ : ℝ) :
    HasDerivAt (gaussCircle_d1 d z_sq a b s r) (gaussCircle_d2 d z_sq a b s r θ) θ := by
  have hcs : HasDerivAt (fun u => -a * sin u + b * cos u) (-a * cos θ - b * sin θ) θ :=
    (((hasDerivAt_sin θ).const_mul (-a)).add ((hasDerivAt_cos θ).const_mul b)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u => r * (-a * sin u + b * cos u) / (2 * s))
      (r * (-a * cos θ - b * sin θ) / (2 * s)) θ :=
    ((hcs.const_mul r).div_const (2 * s)).congr_deriv (by ring)
  refine (h1.mul (hasDerivAt_gaussCircle_1 d z_sq a b hs r θ)).congr_deriv ?_
  unfold gaussCircle_d2 gaussCircle_d1; ring

theorem sum_sq_inner_radialFrame_vec {d : ℕ} (η : SpherePoisson.S (d + 1)) (z : E (d + 1)) :
    (∑ q : Fin d, ⟪radialFrame η q.succ, z⟫_ℝ ^ 2) =
      ‖z‖ ^ 2 - ⟪(η : E (d + 1)), z⟫_ℝ ^ 2 := by
  have hfull : (∑ k : Fin (d + 1), ⟪radialFrame η k, z⟫_ℝ ^ 2) = ‖z‖ ^ 2 := by
    simpa [real_inner_comm] using (radialFrame η).sum_sq_inner_right z
  rw [Fin.sum_univ_succ, radialFrame_zero η] at hfull
  linarith

theorem gaussScalar_polar_heat_eq (d : ℕ) (z : E (d + 1)) (η : SpherePoisson.S (d + 1))
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    gaussScalar_ds d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r =
      gaussScalar_drr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r +
        ((d : ℝ) / r) * gaussScalar_dr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r +
        (1 / r ^ 2) * ∑ q : Fin d,
          gaussCircle_d2 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
            ⟪radialFrame η q.succ, z⟫_ℝ s r 0 := by
  have h0 : ∀ q : Fin d,
      gaussCircle_d2 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ ⟪radialFrame η q.succ, z⟫_ℝ s r 0 =
        ((r ^ 2 * ⟪radialFrame η q.succ, z⟫_ℝ ^ 2) / (4 * s ^ 2) -
          r * ⟪(η : E (d + 1)), z⟫_ℝ / (2 * s)) *
          gaussScalar d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r := by
    intro q
    unfold gaussCircle_d2
    simp only [cos_zero, sin_zero, mul_one, mul_zero, add_zero, sub_zero]
    congr 1; field_simp [hs.ne']; ring
  simp_rw [h0, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_sq_inner_radialFrame_vec]
  unfold gaussScalar_ds gaussScalar_drr gaussScalar_dr
  push_cast
  field_simp [hs.ne', hr.ne']
  ring

/-- Fast algebraic uniform bound on `gaussScalar` and all 9 partial derivatives for
`s ≥ s_lo > 0`, `0 ≤ r ≤ r_hi`, `‖η‖ ≤ 1`, `‖v‖ ≤ 1`, `‖z‖ ≤ R_z`. -/
theorem exists_uniform_gaussScalar_bounds (d : ℕ) {s_lo s_hi r_lo r_hi R_z : ℝ}
    (hs_lo : 0 < s_lo) (hr_lo : 0 ≤ r_lo) (hRz : 0 ≤ R_z) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ s ∈ Icc s_lo s_hi, ∀ r ∈ Icc r_lo r_hi,
      ∀ η ∈ closedBall (0 : E (d + 1)) 1, ∀ v ∈ closedBall (0 : E (d + 1)) 1,
      ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ z ∈ closedBall (0 : E (d + 1)) R_z,
        |gaussScalar d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_ds d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_dss d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_dr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_drr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_drrr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_ds_dr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_ds_drr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussCircle_d1 d (‖z‖ ^ 2) ⟪η, z⟫_ℝ ⟪v, z⟫_ℝ s r θ| ≤ C_K ∧
        |gaussCircle_d2 d (‖z‖ ^ 2) ⟪η, z⟫_ℝ ⟪v, z⟫_ℝ s r θ| ≤ C_K := by
  let R_m := max 1 r_hi
  let P₀ : ℝ := (4 * π * s_lo) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
    rexp ((4 * R_m * R_z) / (4 * s_lo))
  let L₁ : ℝ := R_m + 2 * R_z
  let L₂ : ℝ := R_m ^ 2 + 4 * R_m * R_z + R_z ^ 2
  let D_ds : ℝ := ((d + 1 : ℕ) : ℝ) / (2 * s_lo) + L₂ / (4 * s_lo ^ 2)
  let D_dss : ℝ := (((d + 1 : ℕ) : ℝ) / (2 * s_lo ^ 2) + 2 * L₂ / (4 * s_lo ^ 3)) + D_ds ^ 2
  let D_dr : ℝ := L₁ / (2 * s_lo)
  let D_drr : ℝ := L₁ ^ 2 / (4 * s_lo ^ 2) + 1 / (2 * s_lo)
  let D_drrr : ℝ := 3 * L₁ / (4 * s_lo ^ 2) + L₁ ^ 3 / (8 * s_lo ^ 3)
  let D_ds_dr : ℝ := L₁ / (2 * s_lo ^ 2) + D_dr * D_ds
  let D_ds_drr : ℝ := (L₁ ^ 2 / (2 * s_lo ^ 3) + 1 / (2 * s_lo ^ 2)) + D_drr * D_ds
  let D_c1 : ℝ := R_m * (2 * R_z) / (2 * s_lo)
  let D_c2 : ℝ := D_c1 + D_c1 ^ 2
  let C_K : ℝ := P₀ * (1 + D_ds + D_dss + D_dr + D_drr + D_drrr + D_ds_dr + D_ds_drr + D_c1 + D_c2)
  have hRm_pos : 0 < R_m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hP₀_pos : 0 < P₀ := by dsimp [P₀]; positivity
  have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁]; positivity
  have hL₂_nn : 0 ≤ L₂ := by dsimp [L₂]; positivity
  have hD_nn : 0 ≤ D_ds ∧ 0 ≤ D_dss ∧ 0 ≤ D_dr ∧ 0 ≤ D_drr ∧ 0 ≤ D_drrr ∧
      0 ≤ D_ds_dr ∧ 0 ≤ D_ds_drr ∧ 0 ≤ D_c1 ∧ 0 ≤ D_c2 := by
    dsimp [D_ds, D_dss, D_dr, D_drr, D_drrr, D_ds_dr, D_ds_drr, D_c1, D_c2]
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity, by positivity⟩
  have hCK_nn : 0 ≤ C_K := by
    dsimp [C_K]
    rcases hD_nn with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact mul_nonneg hP₀_pos.le (by linarith)
  refine ⟨C_K, hCK_nn, fun s hs r hr η hη v hv θ _ z hz => ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hs_lo hs.1
  have hr_nn : 0 ≤ r := hr_lo.trans hr.1
  have hr_le : r ≤ R_m := hr.2.trans (le_max_right _ _)
  have hη_n : ‖η‖ ≤ 1 := mem_closedBall_zero_iff.mp hη
  have hv_n : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have hz_n : ‖z‖ ≤ R_z := mem_closedBall_zero_iff.mp hz
  -- Bound inner products by `R_z` and `2 * R_z`:
  have ha_abs : |⟪η, z⟫_ℝ| ≤ R_z := by
    calc |⟪η, z⟫_ℝ| ≤ ‖η‖ * ‖z‖ := abs_real_inner_le_norm η z
      _ ≤ 1 * R_z := mul_le_mul hη_n hz_n (norm_nonneg _) zero_le_one
      _ = R_z := one_mul _
  have hb_abs : |⟪v, z⟫_ℝ| ≤ R_z := by
    calc |⟪v, z⟫_ℝ| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm v z
      _ ≤ 1 * R_z := mul_le_mul hv_n hz_n (norm_nonneg _) zero_le_one
      _ = R_z := one_mul _
  -- Universal bound on `|gaussScalar d (‖z‖ ^ 2) α s r| ≤ P₀` whenever `|α| ≤ 2 * R_z`:
  have hG_bound : ∀ α : ℝ, |α| ≤ 2 * R_z → |gaussScalar d (‖z‖ ^ 2) α s r| ≤ P₀ := by
    intro α hα
    unfold gaussScalar
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
    have hp_le : (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) ≤
        (4 * π * s_lo) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hs.1 (by positivity)) (by positivity)
    have hexp_le : rexp (-(r ^ 2 - 2 * r * α + ‖z‖ ^ 2) / (4 * s)) ≤
        rexp ((4 * R_m * R_z) / (4 * s_lo)) := by
      apply Real.exp_le_exp.mpr
      have hα_hi : α ≤ 2 * R_z := (le_abs_self α).trans hα
      have hrα : r * α ≤ R_m * (2 * R_z) :=
        le_trans (mul_le_mul_of_nonneg_left hα_hi hr_nn)
          (mul_le_mul_of_nonneg_right hr_le (by positivity))
      have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
      have hz2_nn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
      have hRmRz_nn : 0 ≤ R_m * R_z := mul_nonneg hRm_pos.le hRz
      have hnum : -(r ^ 2 - 2 * r * α + ‖z‖ ^ 2) ≤ 4 * R_m * R_z := by
        linarith only [hrα, hr2_nn, hz2_nn, hRmRz_nn]
      calc -(r ^ 2 - 2 * r * α + ‖z‖ ^ 2) / (4 * s)
          ≤ (4 * R_m * R_z) / (4 * s) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (4 * R_m * R_z) / (4 * s_lo) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hs.1])
    exact mul_le_mul hp_le hexp_le (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
  have hG_a : |gaussScalar d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ P₀ :=
    hG_bound _ (ha_abs.trans (by linarith only [hRz]))
  have hc_lin1 : |⟪η, z⟫_ℝ * cos θ + ⟪v, z⟫_ℝ * sin θ| ≤ 2 * R_z := by
    calc |⟪η, z⟫_ℝ * cos θ + ⟪v, z⟫_ℝ * sin θ|
        ≤ |⟪η, z⟫_ℝ * cos θ| + |⟪v, z⟫_ℝ * sin θ| := abs_add_le _ _
      _ = |⟪η, z⟫_ℝ| * |cos θ| + |⟪v, z⟫_ℝ| * |sin θ| := by rw [abs_mul, abs_mul]
      _ ≤ R_z * 1 + R_z * 1 := add_le_add
          (mul_le_mul ha_abs (abs_cos_le_one θ) (abs_nonneg _) hRz)
          (mul_le_mul hb_abs (abs_sin_le_one θ) (abs_nonneg _) hRz)
      _ = 2 * R_z := by ring
  have hc_lin2 : |-⟪η, z⟫_ℝ * sin θ + ⟪v, z⟫_ℝ * cos θ| ≤ 2 * R_z := by
    calc |-⟪η, z⟫_ℝ * sin θ + ⟪v, z⟫_ℝ * cos θ|
        ≤ |-⟪η, z⟫_ℝ * sin θ| + |⟪v, z⟫_ℝ * cos θ| := abs_add_le _ _
      _ = |⟪η, z⟫_ℝ| * |sin θ| + |⟪v, z⟫_ℝ| * |cos θ| := by rw [abs_mul, abs_neg, abs_mul]
      _ ≤ R_z * 1 + R_z * 1 := add_le_add
          (mul_le_mul ha_abs (abs_sin_le_one θ) (abs_nonneg _) hRz)
          (mul_le_mul hb_abs (abs_cos_le_one θ) (abs_nonneg _) hRz)
      _ = 2 * R_z := by ring
  have hc_lin3 : |-⟪η, z⟫_ℝ * cos θ - ⟪v, z⟫_ℝ * sin θ| ≤ 2 * R_z := by
    rw [show -⟪η, z⟫_ℝ * cos θ - ⟪v, z⟫_ℝ * sin θ = -(⟪η, z⟫_ℝ * cos θ + ⟪v, z⟫_ℝ * sin θ) by ring,
      abs_neg]
    exact hc_lin1
  have hG_c : |gaussScalar d (‖z‖ ^ 2) (⟪η, z⟫_ℝ * cos θ + ⟪v, z⟫_ℝ * sin θ) s r| ≤ P₀ :=
    hG_bound _ hc_lin1
  have hr_sub_a : |r - ⟪η, z⟫_ℝ| ≤ L₁ := by
    dsimp [L₁]
    have := abs_sub r ⟪η, z⟫_ℝ
    rw [abs_of_nonneg hr_nn] at this
    linarith [ha_abs]
  have hquad_le : |r ^ 2 - 2 * r * ⟪η, z⟫_ℝ + ‖z‖ ^ 2| ≤ L₂ := by
    have hnn : 0 ≤ r ^ 2 - 2 * r * ⟪η, z⟫_ℝ + ‖z‖ ^ 2 := by
      have h1 : |⟪η, z⟫_ℝ| ≤ ‖z‖ :=
        (abs_real_inner_le_norm η z).trans
          ((mul_le_mul_of_nonneg_right hη_n (norm_nonneg z)).trans_eq (one_mul _))
      have hcs : ⟪η, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
      have hsq_id : r ^ 2 - 2 * r * ⟪η, z⟫_ℝ + ⟪η, z⟫_ℝ ^ 2 = (r - ⟪η, z⟫_ℝ) ^ 2 := by ring
      have hsq_nn : 0 ≤ (r - ⟪η, z⟫_ℝ) ^ 2 := sq_nonneg _
      linarith only [hcs, hsq_id, hsq_nn]
    rw [abs_of_nonneg hnn]
    dsimp [L₂]
    have h_neg_a : -⟪η, z⟫_ℝ ≤ R_z := by linarith only [(abs_le.mp ha_abs).1]
    have h_ra : r * (-⟪η, z⟫_ℝ) ≤ R_m * R_z :=
      le_trans (mul_le_mul_of_nonneg_left h_neg_a hr_nn) (mul_le_mul_of_nonneg_right hr_le hRz)
    have h_ra_eq : -2 * r * ⟪η, z⟫_ℝ = 2 * (r * (-⟪η, z⟫_ℝ)) := by ring
    have hz_sq : ‖z‖ ^ 2 ≤ R_z ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_n 2
    have hr_sq : r ^ 2 ≤ R_m ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
    have hRmRz_nn : 0 ≤ R_m * R_z := mul_nonneg hRm_pos.le hRz
    linarith only [h_ra, h_ra_eq, hz_sq, hr_sq, hRmRz_nn]
  -- Monotonicity of `1 / (c * s ^ k)`:
  have h_s1 : 2 * s_lo ≤ 2 * s := by linarith only [hs.1]
  have h_4s2 : 4 * s_lo ^ 2 ≤ 4 * s ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_lo.le hs.1 2) (by norm_num)
  have h_2s2 : 2 * s_lo ^ 2 ≤ 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_lo.le hs.1 2) (by norm_num)
  have h_4s3 : 4 * s_lo ^ 3 ≤ 4 * s ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_lo.le hs.1 3) (by norm_num)
  have h_2s3 : 2 * s_lo ^ 3 ≤ 2 * s ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_lo.le hs.1 3) (by norm_num)
  have h_8s3 : 8 * s_lo ^ 3 ≤ 8 * s ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_lo.le hs.1 3) (by norm_num)
  -- Bound each coefficient factor:
  have hs_2_pos : 0 < 2 * s := by positivity
  have hs_2sq_pos : 0 < 2 * s ^ 2 := by positivity
  have hs_4sq_pos : 0 < 4 * s ^ 2 := by positivity
  have hs_2cb_pos : 0 < 2 * s ^ 3 := by positivity
  have hs_4cb_pos : 0 < 4 * s ^ 3 := by positivity
  have hs_8cb_pos : 0 < 8 * s ^ 3 := by positivity
  have hb_ds_coef : |-(((d + 1 : ℕ) : ℝ) / (2 * s)) + (r ^ 2 - 2 * r * ⟪η, z⟫_ℝ + ‖z‖ ^ 2) / (4 * s ^ 2)| ≤ D_ds := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (show 0 ≤ ((d + 1 : ℕ) : ℝ) / (2 * s) by positivity),
      abs_div, abs_of_pos hs_4sq_pos]
    exact add_le_add
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h_s1)
      (div_le_div₀ hL₂_nn hquad_le (by positivity) h_4s2)
  have hb_ds : |gaussScalar_ds d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ D_ds * P₀ := by
    unfold gaussScalar_ds; rw [abs_mul]
    exact mul_le_mul hb_ds_coef hG_a (abs_nonneg _) hD_nn.1
  have hb_dss : |gaussScalar_dss d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ D_dss * P₀ := by
    unfold gaussScalar_dss; rw [abs_mul]
    refine mul_le_mul ?_ hG_a (abs_nonneg _) hD_nn.2.1
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (show 0 ≤ ((d + 1 : ℕ) : ℝ) / (2 * s ^ 2) by positivity)]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h_2s2
      · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs_4cb_pos]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hquad_le zero_le_two)
          (by positivity) h_4s3
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hb_ds_coef 2
  have hb_dr : |gaussScalar_dr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ D_dr * P₀ := by
    unfold gaussScalar_dr; rw [abs_mul, abs_div, abs_neg, abs_of_pos hs_2_pos]
    exact mul_le_mul (div_le_div₀ hL₁_nn hr_sub_a (by positivity) h_s1) hG_a (abs_nonneg _) hD_nn.2.2.1
  have hb_drr_coef : |(r - ⟪η, z⟫_ℝ) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| ≤ D_drr := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_pow, abs_of_pos hs_4sq_pos]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hr_sub_a 2) (by positivity) h_4s2
    · rw [abs_of_pos (show 0 < 1 / (2 * s) by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) h_s1
  have hb_drr : |gaussScalar_drr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ D_drr * P₀ := by
    unfold gaussScalar_drr; rw [abs_mul]
    exact mul_le_mul hb_drr_coef hG_a (abs_nonneg _) hD_nn.2.2.2.1
  have hb_drrr : |gaussScalar_drrr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ D_drrr * P₀ := by
    unfold gaussScalar_drrr; rw [abs_mul]
    refine mul_le_mul ?_ hG_a (abs_nonneg _) hD_nn.2.2.2.2.1
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hs_4sq_pos]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr_sub_a (by norm_num))
        (by positivity) h_4s2
    · rw [abs_div, abs_pow, abs_of_pos hs_8cb_pos]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hr_sub_a 3) (by positivity) h_8s3
  have hb_ds_dr : |gaussScalar_ds_dr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ D_ds_dr * P₀ := by
    unfold gaussScalar_ds_dr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hs_2sq_pos,
      abs_div, abs_neg, abs_of_pos hs_2_pos]
    have p1 : |r - ⟪η, z⟫_ℝ| / (2 * s ^ 2) * |gaussScalar d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤
        (L₁ / (2 * s_lo ^ 2)) * P₀ :=
      mul_le_mul (div_le_div₀ hL₁_nn hr_sub_a (by positivity) h_2s2) hG_a (abs_nonneg _) (by positivity)
    have p2 : |r - ⟪η, z⟫_ℝ| / (2 * s) * |gaussScalar_ds d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤
        D_dr * (D_ds * P₀) :=
      mul_le_mul (div_le_div₀ hL₁_nn hr_sub_a (by positivity) h_s1) hb_ds (abs_nonneg _) hD_nn.2.2.1
    have hadd := add_le_add p1 p2
    exact hadd.trans_eq (by dsimp [D_ds_dr]; ring)
  have hb_ds_drr : |gaussScalar_ds_drr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ D_ds_drr * P₀ := by
    unfold gaussScalar_ds_drr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hcoef1 : |-(r - ⟪η, z⟫_ℝ) ^ 2 / (2 * s ^ 3) + 1 / (2 * s ^ 2)| ≤
        L₁ ^ 2 / (2 * s_lo ^ 3) + 1 / (2 * s_lo ^ 2) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_neg, abs_pow, abs_of_pos hs_2cb_pos]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hr_sub_a 2) (by positivity) h_2s3
      · rw [abs_of_pos (show 0 < 1 / (2 * s ^ 2) by positivity)]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) h_2s2
    have p1 := mul_le_mul hcoef1 hG_a (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hb_drr_coef hb_ds (abs_nonneg _) hD_nn.2.2.2.1
    exact (add_le_add p1 p2).trans_eq (by dsimp [D_ds_drr]; ring)
  have hb_c1_coef : |r * (-⟪η, z⟫_ℝ * sin θ + ⟪v, z⟫_ℝ * cos θ) / (2 * s)| ≤ D_c1 := by
    rw [abs_div, abs_mul, abs_of_nonneg hr_nn, abs_of_pos hs_2_pos]
    exact div_le_div₀ (by positivity)
      (mul_le_mul hr_le hc_lin2 (abs_nonneg _) hRm_pos.le) (by positivity) h_s1
  have hb_c1 : |gaussCircle_d1 d (‖z‖ ^ 2) ⟪η, z⟫_ℝ ⟪v, z⟫_ℝ s r θ| ≤ D_c1 * P₀ := by
    unfold gaussCircle_d1; rw [abs_mul]
    exact mul_le_mul hb_c1_coef hG_c (abs_nonneg _) hD_nn.2.2.2.2.2.2.2.1
  have hb_c2 : |gaussCircle_d2 d (‖z‖ ^ 2) ⟪η, z⟫_ℝ ⟪v, z⟫_ℝ s r θ| ≤ D_c2 * P₀ := by
    unfold gaussCircle_d2; rw [abs_mul]
    refine mul_le_mul ?_ hG_c (abs_nonneg _) hD_nn.2.2.2.2.2.2.2.2
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_nonneg hr_nn, abs_of_pos hs_2_pos]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hr_le hc_lin3 (abs_nonneg _) hRm_pos.le) (by positivity) h_s1
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hb_c1_coef 2
  rcases hD_nn with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hscale : ∀ c : ℝ, c ≤ 1 + D_ds + D_dss + D_dr + D_drr + D_drrr + D_ds_dr + D_ds_drr + D_c1 + D_c2 →
      c * P₀ ≤ C_K := fun c hc => by
    dsimp [C_K]; rw [mul_comm c P₀]
    exact mul_le_mul_of_nonneg_left hc hP₀_pos.le
  exact ⟨hG_a.trans (by rw [← one_mul P₀]; exact hscale 1 (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9])),
    hb_ds.trans (hscale _ (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9])),
    hb_dss.trans (hscale _ (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9])),
    hb_dr.trans (hscale _ (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9])),
    hb_drr.trans (hscale _ (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9])),
    hb_drrr.trans (hscale _ (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9])),
    hb_ds_dr.trans (hscale _ (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9])),
    hb_ds_drr.trans (hscale _ (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9])),
    hb_c1.trans (hscale _ (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9])),
    hb_c2.trans (hscale _ (by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9]))⟩

/-! ## 3. Truncated Ambient Gaussian Solution `uTrunc` and Initial Convergence -/

def radialZeroExt {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι) (z : E (d + 1)) : ℝ :=
  if z = 0 then 0 else A.temperature 0 (‖z‖⁻¹ • z)

theorem continuous_temperature_zero_ambient {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι) :
    Continuous (A.temperature 0) := by
  unfold FiniteHeatData.temperature
  apply continuous_finsetSum
  intro i hi
  have ch : Continuous (A.mode i) := continuousOn_univ.mp
    (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).continuousOn
  exact continuous_const.mul ch

theorem measurable_radialZeroExt {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι) :
    Measurable (radialZeroExt A) := by
  unfold radialZeroExt
  exact Measurable.ite (measurableSet_singleton (0 : E (d + 1))) measurable_const
    ((continuous_temperature_zero_ambient A).measurable.comp
      (continuous_norm.measurable.inv.smul measurable_id))

theorem radialZeroExt_smul {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {r : ℝ} (hr : 0 < r) (η : SpherePoisson.S (d + 1)) :
    radialZeroExt A (r • (η : E (d + 1))) = A.temperature 0 η := by
  have hne : r • (η : E (d + 1)) ≠ 0 := by
    intro h0
    have hn : ‖r • (η : E (d + 1))‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, unit_norm η, mul_one] at hn
    linarith
  unfold radialZeroExt
  rw [if_neg hne, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, unit_norm η, mul_one, inv_smul_smul₀ hr.ne']

theorem radialZeroExt_nonneg {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    (hpos : ∀ η : SpherePoisson.S (d + 1), 0 ≤ A.temperature 0 η) (z : E (d + 1)) :
    0 ≤ radialZeroExt A z := by
  unfold radialZeroExt
  split_ifs with hz
  · exact le_rfl
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let η : SpherePoisson.S (d + 1) := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne'])⟩
    exact hpos η

theorem radialZeroExt_le_of_sphere_bound {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    (z : E (d + 1)) :
    |radialZeroExt A z| ≤ M := by
  unfold radialZeroExt
  split_ifs with hz
  · simpa using hM0
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let η : SpherePoisson.S (d + 1) := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne'])⟩
    exact hM η

theorem continuousOn_radialZeroExt {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι) :
    ContinuousOn (radialZeroExt A) ({(0 : E (d + 1))}ᶜ) := by
  have hproj : ContinuousOn (fun z : E (d + 1) => ‖z‖⁻¹ • z) ({(0 : E (d + 1))}ᶜ) :=
    (ContinuousOn.inv₀ continuous_norm.continuousOn
      (fun z hz => norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hz))).smul continuousOn_id
  refine ((continuous_temperature_zero_ambient A).comp_continuousOn hproj).congr ?_
  intro z hz
  have hne : z ≠ 0 := mem_compl_singleton_iff.mp hz
  simp [radialZeroExt, hne]

def ballMeasure (d : ℕ) (R_z : ℝ) : Measure (E (d + 1)) :=
  (volume : Measure (E (d + 1))).restrict (closedBall 0 R_z)

instance isFiniteMeasure_ballMeasure (d : ℕ) (R_z : ℝ) :
    IsFiniteMeasure (ballMeasure d R_z) := by
  unfold ballMeasure
  exact ⟨by simp [measure_closedBall_lt_top]⟩

def uTrunc {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι) (R_z s : ℝ) (w : E (d + 1)) : ℝ :=
  ∫ z, (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖w - z‖ ^ 2 / (4 * s)) *
    radialZeroExt A z ∂ballMeasure d R_z

theorem uTrunc_polar_eq {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    (R_z s r : ℝ) (η : E (d + 1)) (hη : ‖η‖ = 1) :
    uTrunc A R_z s (r • η) =
      ∫ z, gaussScalar d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r * radialZeroExt A z ∂ballMeasure d R_z := by
  unfold uTrunc
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [gaussScalar_eq_ambient d z η hη s r]

theorem uTrunc_nonneg_and_le {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    (hpos : ∀ η : SpherePoisson.S (d + 1), 0 ≤ A.temperature 0 η)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    (R_z : ℝ) {s : ℝ} (hs : 0 < s) (w : E (d + 1)) :
    0 ≤ uTrunc A R_z s w ∧ uTrunc A R_z s w ≤ M := by
  have hg_int := ambient_gaussian_integrable (d + 1) hs w
  have hg_one := ambient_gaussian_integral_eq_one (d + 1) hs w
  have hker_nn : ∀ z : E (d + 1),
      0 ≤ (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖w - z‖ ^ 2 / (4 * s)) :=
    fun z => mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hnorm : ∀ z : E (d + 1), ‖z - w‖ = ‖w - z‖ := fun z => norm_sub_rev z w
  have h1 : 0 ≤ uTrunc A R_z s w := by
    unfold uTrunc
    exact integral_nonneg fun z => mul_nonneg (hker_nn z) (radialZeroExt_nonneg A hpos z)
  refine ⟨h1, ?_⟩
  unfold uTrunc ballMeasure
  have hdom_full : Integrable (fun z : E (d + 1) =>
      ((4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖z - w‖ ^ 2 / (4 * s))) * M) volume :=
    hg_int.mul_const M
  have hsub_int : IntegrableOn (fun z : E (d + 1) =>
      (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖w - z‖ ^ 2 / (4 * s)) *
        radialZeroExt A z) (closedBall 0 R_z) volume := by
    refine hdom_full.integrableOn.mono' ?_ ?_
    · exact (((by fun_prop : Continuous _).measurable.mul
        (measurable_radialZeroExt A)).aestronglyMeasurable)
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hker_nn z), hnorm z]
      exact mul_le_mul_of_nonneg_left (radialZeroExt_le_of_sphere_bound A hM0 hM z) (by positivity)
  have h_pt : (∫ z in closedBall 0 R_z,
      (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖w - z‖ ^ 2 / (4 * s)) *
        radialZeroExt A z) ≤
      ∫ z in closedBall 0 R_z,
        ((4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖z - w‖ ^ 2 / (4 * s))) * M := by
    refine setIntegral_mono_on hsub_int hdom_full.integrableOn measurableSet_closedBall fun z _ => ?_
    rw [hnorm z]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (radialZeroExt_le_of_sphere_bound A hM0 hM z)) (by positivity)
  calc (∫ z in closedBall 0 R_z,
        (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖w - z‖ ^ 2 / (4 * s)) *
          radialZeroExt A z)
      ≤ ∫ z : E (d + 1),
          ((4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖z - w‖ ^ 2 / (4 * s))) * M :=
        h_pt.trans (setIntegral_le_integral hdom_full
          (Eventually.of_forall fun z => mul_nonneg (by rw [hnorm z]; exact hker_nn z) hM0))
    _ = (∫ z : E (d + 1),
          (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖z - w‖ ^ 2 / (4 * s))) * M :=
        integral_mul_const M _
    _ = M := by rw [hg_one, one_mul]

theorem continuous_uTrunc_space {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    (R_z : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (fun w : E (d + 1) => uTrunc A R_z s w) := by
  unfold uTrunc
  let B := (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * M
  refine MeasureTheory.continuous_of_dominated ?_ ?_ (integrable_const B) ?_
  · intro w
    exact (((by fun_prop : Continuous _).measurable.mul
      (measurable_radialZeroExt A)).aestronglyMeasurable)
  · intro w
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |(4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖w - z‖ ^ 2 / (4 * s))| ≤
        (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) := by
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
      calc (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖w - z‖ ^ 2 / (4 * s))
          ≤ (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
            exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        _ = _ := mul_one _
    exact mul_le_mul h1 (radialZeroExt_le_of_sphere_bound A hM0 hM z) (abs_nonneg _) (by positivity)
  · filter_upwards with z
    fun_prop

theorem hasDerivAt_ballMeasure {d : ℕ} {R_z a b x₀ B₀ B₁ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b)
    {Φ Φ' : ℝ → E (d + 1) → ℝ}
    (hΦ_meas : ∀ x ∈ Ioo a b, Measurable (Φ x))
    (hΦ'_meas : Measurable (Φ' x₀))
    (hb0 : ∀ z ∈ closedBall (0 : E (d + 1)) R_z, |Φ x₀ z| ≤ B₀)
    (hb1 : ∀ z ∈ closedBall (0 : E (d + 1)) R_z, ∀ x ∈ Ioo a b, |Φ' x z| ≤ B₁)
    (hdiff : ∀ z ∈ closedBall (0 : E (d + 1)) R_z, ∀ x ∈ Ioo a b,
      HasDerivAt (fun y => Φ y z) (Φ' x z) x) :
    HasDerivAt (fun x => ∫ z, Φ x z ∂ballMeasure d R_z)
      (∫ z, Φ' x₀ z ∂ballMeasure d R_z) x₀ := by
  have hae : ∀ᵐ z ∂ballMeasure d R_z, z ∈ closedBall (0 : E (d + 1)) R_z :=
    ae_restrict_mem measurableSet_closedBall
  have hint0 : Integrable (Φ x₀) (ballMeasure d R_z) := by
    refine (integrable_const B₀).mono' (hΦ_meas x₀ hx₀).aestronglyMeasurable ?_
    filter_upwards [hae] with z hz
    simpa [Real.norm_eq_abs] using hb0 z hz
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo a b) (μ := ballMeasure d R_z) (bound := fun _ => B₁)
    (Ioo_mem_nhds hx₀.1 hx₀.2)
    (eventually_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) fun x hx => (hΦ_meas x hx).aestronglyMeasurable)
    hint0 hΦ'_meas.aestronglyMeasurable
    (hae.mono fun z hz x hx => by simpa [Real.norm_eq_abs] using hb1 z hz x hx)
    (integrable_const B₁)
    (hae.mono fun z hz x hx => hdiff z hz x hx)).2

theorem uTrunc_initial_approx {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    {ε R : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hR : 2 < R)
    {γ_init : ℝ} (hγ : 0 < γ_init) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ s₁ →
      ∀ r ∈ Icc ε R, ∀ η : SpherePoisson.S (d + 1),
        |uTrunc A (2 * R) s₀ (r • (η : E (d + 1))) - A.temperature 0 η| ≤ γ_init := by
  let S_shell : Set (E (d + 1)) := closedBall 0 (2 * R) ∩ {z | ε / 2 ≤ ‖z‖}
  have hS_compact : IsCompact S_shell :=
    (isCompact_closedBall 0 (2 * R)).inter_right (isClosed_le continuous_const continuous_norm)
  have hS_sub : S_shell ⊆ {(0 : E (d + 1))}ᶜ := by
    intro z hz h0
    have hn : ε / 2 ≤ ‖z‖ := hz.2
    rw [h0, norm_zero] at hn
    linarith
  have huc : UniformContinuousOn (radialZeroExt A) S_shell :=
    hS_compact.uniformContinuousOn_of_continuous ((continuousOn_radialZeroExt A).mono hS_sub)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (γ_init / 2) (half_pos hγ)
  let δ := min δ₁ (ε / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
  have hδ_le_1 : δ ≤ δ₁ := min_le_left _ _
  let K_tail : ℝ := 2 * M * (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)
  have hK_tail_pos : 0 < K_tail := by dsimp [K_tail]; positivity
  let s₁ := δ ^ 2 / (8 * (max 1 (Real.log (2 * K_tail / γ_init) + 1)))
  have hs₁_pos : 0 < s₁ := by
    dsimp [s₁]
    have : 0 < max 1 (Real.log (2 * K_tail / γ_init) + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  refine ⟨s₁, hs₁_pos, fun s₀ hs₀_pos hs₀_le r hr η => ?_⟩
  let w : E (d + 1) := r • (η : E (d + 1))
  have hw_norm : ‖w‖ = r := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hε0 hr.1), unit_norm η, mul_one]
  have hw_shell : w ∈ S_shell :=
    ⟨mem_closedBall_zero_iff.mpr (by rw [hw_norm]; linarith [hr.2, hR]),
      by simp only [mem_setOf_eq, hw_norm]; linarith [hr.1, hε0]⟩
  have hball_sub_Rz : ball w δ ⊆ closedBall 0 (2 * R) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]
    have htri := norm_add_le (z - w) w
    rw [sub_add_cancel] at htri
    linarith [hr.2, hε1, hw_norm, hδ_le_eps]
  have hball_sub_shell : ball w δ ⊆ S_shell := by
    intro z hz
    refine ⟨hball_sub_Rz hz, ?_⟩
    rw [mem_ball, dist_eq_norm] at hz
    have htri := norm_add_le (w - z) z
    rw [sub_add_cancel, norm_sub_rev] at htri
    change ε / 2 ≤ ‖z‖
    linarith [hr.1, hw_norm, hδ_le_eps]
  let G := fun s (z : E (d + 1)) =>
    (4 * π * s) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖z - w‖ ^ 2 / (4 * s))
  have hG_nn : ∀ s > 0, ∀ z, 0 ≤ G s z := fun s hs z =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hG_int : ∀ s > 0, Integrable (G s) volume := fun s hs => ambient_gaussian_integrable (d + 1) hs w
  have hG_one : ∀ s > 0, (∫ z, G s z) = 1 := fun s hs => ambient_gaussian_integral_eq_one (d + 1) hs w
  have hf_w : A.temperature 0 η = radialZeroExt A w :=
    (radialZeroExt_smul A (lt_of_lt_of_le hε0 hr.1) η).symm
  rw [hf_w]
  have hu_int : IntegrableOn (fun z => G s₀ z * radialZeroExt A z) (closedBall 0 (2 * R)) volume := by
    refine ((hG_int s₀ hs₀_pos).mul_const M).integrableOn.mono' ?_ ?_
    · exact (((by fun_prop : Continuous (G s₀)).measurable.mul
        (measurable_radialZeroExt A)).aestronglyMeasurable)
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn s₀ hs₀_pos z)]
      exact mul_le_mul_of_nonneg_left (radialZeroExt_le_of_sphere_bound A hM_pos.le hM z)
        (hG_nn s₀ hs₀_pos z)
  have hu_eq : uTrunc A (2 * R) s₀ w =
      (∫ z in ball w δ, G s₀ z * radialZeroExt A z) +
      (∫ z in closedBall 0 (2 * R) \ ball w δ, G s₀ z * radialZeroExt A z) := by
    have hunion : closedBall 0 (2 * R) = ball w δ ∪ (closedBall 0 (2 * R) \ ball w δ) :=
      (Set.union_sdiff_cancel hball_sub_Rz).symm
    unfold uTrunc ballMeasure
    have hcongr : (∫ z in closedBall 0 (2 * R),
        (4 * π * s₀) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖w - z‖ ^ 2 / (4 * s₀)) *
          radialZeroExt A z) =
        ∫ z in closedBall 0 (2 * R), G s₀ z * radialZeroExt A z := by
      refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
      dsimp [G]; rw [norm_sub_rev]
    have hint1 : IntegrableOn (fun z => G s₀ z * radialZeroExt A z) (ball w δ) volume :=
      hu_int.mono_set hball_sub_Rz
    have hint2 : IntegrableOn (fun z => G s₀ z * radialZeroExt A z)
        (closedBall 0 (2 * R) \ ball w δ) volume := hu_int.mono_set Set.sdiff_subset
    rw [hcongr]
    conv_lhs => rw [hunion]
    exact setIntegral_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff isOpen_ball.measurableSet) hint1 hint2
  let c_w := radialZeroExt A w
  have hc_int : Integrable (fun z => G s₀ z * c_w) volume := (hG_int s₀ hs₀_pos).mul_const c_w
  have hc_eq : c_w =
      (∫ z in ball w δ, G s₀ z * c_w) + (∫ z in (ball w δ)ᶜ, G s₀ z * c_w) := by
    calc c_w = ∫ z, G s₀ z * c_w := by rw [integral_mul_const, hG_one s₀ hs₀_pos, one_mul]
      _ = (∫ z in ball w δ, G s₀ z * c_w) + (∫ z in (ball w δ)ᶜ, G s₀ z * c_w) :=
        (integral_add_compl isOpen_ball.measurableSet hc_int).symm
  have hdiff_eq : uTrunc A (2 * R) s₀ w - radialZeroExt A w =
      (∫ z in ball w δ, G s₀ z * (radialZeroExt A z - c_w)) +
      (∫ z in closedBall 0 (2 * R) \ ball w δ, G s₀ z * radialZeroExt A z) -
      (∫ z in (ball w δ)ᶜ, G s₀ z * c_w) := by
    change uTrunc A (2 * R) s₀ w - c_w = _
    have hsub_ball : (∫ z in ball w δ, G s₀ z * radialZeroExt A z) -
        (∫ z in ball w δ, G s₀ z * c_w) =
        ∫ z in ball w δ, G s₀ z * (radialZeroExt A z - c_w) := by
      rw [← integral_sub (hu_int.mono_set hball_sub_Rz) hc_int.integrableOn]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ => ?_
      ring
    linarith [hu_eq, hc_eq, hsub_ball]
  have hnear : |∫ z in ball w δ, G s₀ z * (radialZeroExt A z - c_w)| ≤ γ_init / 2 := by
    calc |∫ z in ball w δ, G s₀ z * (radialZeroExt A z - c_w)|
        ≤ ∫ z in ball w δ, |G s₀ z * (radialZeroExt A z - c_w)| := abs_integral_le_integral_abs
      _ ≤ ∫ z in ball w δ, G s₀ z * (γ_init / 2) := by
          have hint_diff : IntegrableOn (fun z => G s₀ z * (radialZeroExt A z - c_w))
              (ball w δ) volume := by
            refine ((hu_int.mono_set hball_sub_Rz).sub hc_int.integrableOn).congr_fun ?_
              isOpen_ball.measurableSet
            intro z _; dsimp only [Pi.sub_apply]; ring
          refine setIntegral_mono_on hint_diff.abs
            ((hG_int s₀ hs₀_pos).mul_const (γ_init / 2)).integrableOn
            isOpen_ball.measurableSet fun z hz => ?_
          rw [abs_mul, abs_of_nonneg (hG_nn s₀ hs₀_pos z)]
          have hd_lt : dist z w < δ₁ := (mem_ball.mp hz).trans_le hδ_le_1
          have hclose := hδ₁ z (hball_sub_shell hz) w hw_shell hd_lt
          rw [Real.dist_eq] at hclose
          exact mul_le_mul_of_nonneg_left hclose.le (hG_nn s₀ hs₀_pos z)
      _ ≤ ∫ z, G s₀ z * (γ_init / 2) :=
          setIntegral_le_integral ((hG_int s₀ hs₀_pos).mul_const (γ_init / 2))
            (Eventually.of_forall fun z => mul_nonneg (hG_nn s₀ hs₀_pos z) (by positivity))
      _ = γ_init / 2 := by rw [integral_mul_const, hG_one s₀ hs₀_pos, one_mul]
  have htail_G : (∫ z in (ball w δ)ᶜ, G s₀ z) ≤
      (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * rexp (-δ ^ 2 / (8 * s₀)) := by
    have hpt : ∀ z ∈ (ball w δ)ᶜ,
        G s₀ z ≤ (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * rexp (-δ ^ 2 / (8 * s₀)) * G (2 * s₀) z := by
      intro z hz
      have hdist : δ ≤ ‖z - w‖ := by
        rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at hz; exact hz
      have hsq : δ ^ 2 ≤ ‖z - w‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hdist 2
      dsimp [G]
      have hpow_eq : (4 * π * s₀) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) =
          (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) *
            (4 * π * (2 * s₀)) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) := by
        have h1 : 4 * π * s₀ = (2 : ℝ)⁻¹ * (4 * π * (2 * s₀)) := by ring
        rw [h1, Real.mul_rpow (by norm_num) (by positivity),
          Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      rw [hpow_eq]
      have hexp_le : rexp (-‖z - w‖ ^ 2 / (4 * s₀)) ≤
          rexp (-δ ^ 2 / (8 * s₀)) * rexp (-‖z - w‖ ^ 2 / (4 * (2 * s₀))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsplit : -‖z - w‖ ^ 2 / (4 * s₀) =
            -‖z - w‖ ^ 2 / (8 * s₀) + -‖z - w‖ ^ 2 / (4 * (2 * s₀)) := by
          field_simp [hs₀_pos.ne']; ring
        rw [hsplit]
        have hdiv : -‖z - w‖ ^ 2 / (8 * s₀) ≤ -δ ^ 2 / (8 * s₀) :=
          div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
        linarith
      calc (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) *
            (4 * π * (2 * s₀)) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖z - w‖ ^ 2 / (4 * s₀))
          ≤ (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) *
            (4 * π * (2 * s₀)) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
            (rexp (-δ ^ 2 / (8 * s₀)) * rexp (-‖z - w‖ ^ 2 / (4 * (2 * s₀)))) := by gcongr
        _ = (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * rexp (-δ ^ 2 / (8 * s₀)) *
            ((4 * π * (2 * s₀)) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
              rexp (-‖z - w‖ ^ 2 / (4 * (2 * s₀)))) := by ring
    have hs2 : 0 < 2 * s₀ := by positivity
    calc (∫ z in (ball w δ)ᶜ, G s₀ z)
        ≤ ∫ z in (ball w δ)ᶜ,
            ((2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * rexp (-δ ^ 2 / (8 * s₀))) * G (2 * s₀) z :=
          setIntegral_mono_on (hG_int s₀ hs₀_pos).integrableOn
            ((hG_int (2 * s₀) hs2).const_mul _).integrableOn
            isOpen_ball.measurableSet.compl hpt
      _ ≤ ∫ z, ((2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * rexp (-δ ^ 2 / (8 * s₀))) * G (2 * s₀) z :=
          setIntegral_le_integral ((hG_int (2 * s₀) hs2).const_mul _)
            (Eventually.of_forall fun z => mul_nonneg (by positivity) (hG_nn (2 * s₀) hs2 z))
      _ = (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * rexp (-δ ^ 2 / (8 * s₀)) := by
          rw [integral_const_mul, hG_one (2 * s₀) hs2, mul_one]
  have hfar1 : |∫ z in closedBall 0 (2 * R) \ ball w δ, G s₀ z * radialZeroExt A z| ≤
      M * ∫ z in (ball w δ)ᶜ, G s₀ z := by
    calc |∫ z in closedBall 0 (2 * R) \ ball w δ, G s₀ z * radialZeroExt A z|
        ≤ ∫ z in closedBall 0 (2 * R) \ ball w δ, |G s₀ z * radialZeroExt A z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z in closedBall 0 (2 * R) \ ball w δ, M * G s₀ z := by
          refine setIntegral_mono_on (hu_int.mono_set Set.sdiff_subset).abs
            ((hG_int s₀ hs₀_pos).const_mul M).integrableOn
            (measurableSet_closedBall.diff isOpen_ball.measurableSet) fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (hG_nn s₀ hs₀_pos z), mul_comm]
          exact mul_le_mul_of_nonneg_right (radialZeroExt_le_of_sphere_bound A hM_pos.le hM z)
            (hG_nn s₀ hs₀_pos z)
      _ ≤ ∫ z in (ball w δ)ᶜ, M * G s₀ z := by
          refine setIntegral_mono_set ((hG_int s₀ hs₀_pos).const_mul M).integrableOn ?_
            (Eventually.of_forall fun z hz => hz.2)
          filter_upwards with z
          exact mul_nonneg hM_pos.le (hG_nn s₀ hs₀_pos z)
      _ = M * ∫ z in (ball w δ)ᶜ, G s₀ z := integral_const_mul M _
  have hfar2 : |∫ z in (ball w δ)ᶜ, G s₀ z * c_w| ≤ M * ∫ z in (ball w δ)ᶜ, G s₀ z := by
    rw [integral_mul_const, abs_mul,
      abs_of_nonneg (setIntegral_nonneg isOpen_ball.measurableSet.compl fun z _ => hG_nn s₀ hs₀_pos z),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (radialZeroExt_le_of_sphere_bound A hM_pos.le hM w)
      (setIntegral_nonneg isOpen_ball.measurableSet.compl fun z _ => hG_nn s₀ hs₀_pos z)
  have hexp_small : K_tail * rexp (-δ ^ 2 / (8 * s₀)) ≤ γ_init / 2 := by
    let L := max 1 (Real.log (2 * K_tail / γ_init) + 1)
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hL_ge : Real.log (2 * K_tail / γ_init) ≤ L := by
      linarith [le_max_right (1 : ℝ) (Real.log (2 * K_tail / γ_init) + 1)]
    have h_s0_bound : 8 * s₀ * L ≤ δ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hs₀_le (by positivity : 0 ≤ 8 * L)
      have heq : s₁ * (8 * L) = δ ^ 2 := by dsimp [s₁, L]; field_simp [hL_pos.ne']
      linarith
    have h_quot : L ≤ δ ^ 2 / (8 * s₀) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hexp1 : rexp (-δ ^ 2 / (8 * s₀)) ≤ rexp (-L) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    have hexp2 : rexp (-L) ≤ (2 * K_tail / γ_init)⁻¹ := by
      rw [Real.exp_neg]
      apply inv_anti₀ (by positivity)
      calc 2 * K_tail / γ_init
          = rexp (Real.log (2 * K_tail / γ_init)) := (Real.exp_log (by positivity)).symm
        _ ≤ rexp L := Real.exp_le_exp.mpr hL_ge
    calc K_tail * rexp (-δ ^ 2 / (8 * s₀))
        ≤ K_tail * (2 * K_tail / γ_init)⁻¹ :=
          mul_le_mul_of_nonneg_left (hexp1.trans hexp2) hK_tail_pos.le
      _ = γ_init / 2 := by field_simp [hK_tail_pos.ne', hγ.ne']
  rw [hdiff_eq]
  have htri1 := abs_sub
    ((∫ z in ball w δ, G s₀ z * (radialZeroExt A z - c_w)) +
      (∫ z in closedBall 0 (2 * R) \ ball w δ, G s₀ z * radialZeroExt A z))
    (∫ z in (ball w δ)ᶜ, G s₀ z * c_w)
  have htri2 := abs_add_le
    (∫ z in ball w δ, G s₀ z * (radialZeroExt A z - c_w))
    (∫ z in closedBall 0 (2 * R) \ ball w δ, G s₀ z * radialZeroExt A z)
  have htail_sum : 2 * (M * ∫ z in (ball w δ)ᶜ, G s₀ z) ≤ K_tail * rexp (-δ ^ 2 / (8 * s₀)) := by
    dsimp [K_tail]
    have := mul_le_mul_of_nonneg_left htail_G (by positivity : 0 ≤ 2 * M)
    linarith
  linarith

/-! ## 4. Harmonic Newtonian Barrier `Φ_{ε, R}` (`d ≥ 2`) -/

def barrier (d : ℕ) (M ε R t r : ℝ) : ℝ :=
  2 * M * (ε ^ ((d : ℝ) - 1) * r ^ (-((d : ℝ) - 1)) +
    (r ^ 2 + 2 * ((d + 1 : ℕ) : ℝ) * t) / R ^ 2)

def barrier_dt (d : ℕ) (M R : ℝ) : ℝ :=
  4 * M * ((d + 1 : ℕ) : ℝ) / R ^ 2

def barrier_dr (d : ℕ) (M ε R r : ℝ) : ℝ :=
  2 * M * (-((d : ℝ) - 1) * ε ^ ((d : ℝ) - 1) * r ^ (-((d : ℝ))) + 2 * r / R ^ 2)

def barrier_drr (d : ℕ) (M ε R r : ℝ) : ℝ :=
  2 * M * (((d : ℝ) - 1) * (d : ℝ) * ε ^ ((d : ℝ) - 1) * r ^ (-((d : ℝ) + 1)) + 2 / R ^ 2)

def barrier_drrr (d : ℕ) (M ε r : ℝ) : ℝ :=
  2 * M * (-((d : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 1) * ε ^ ((d : ℝ) - 1) * r ^ (-((d : ℝ) + 2)))

theorem barrier_nonneg (d : ℕ) {M ε R t r : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hR : 0 < R) (ht : 0 ≤ t) (hr : 0 < r) :
    0 ≤ barrier d M ε R t r := by
  unfold barrier; positivity

theorem barrier_at_eps (d : ℕ) {M ε R t : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hR : 0 < R) (ht : 0 ≤ t) :
    2 * M ≤ barrier d M ε R t ε := by
  unfold barrier
  have h1 : ε ^ ((d : ℝ) - 1) * ε ^ (-((d : ℝ) - 1)) = 1 := by
    rw [← Real.rpow_add hε]; simp
  have h2 : 0 ≤ (ε ^ 2 + 2 * ((d + 1 : ℕ) : ℝ) * t) / R ^ 2 := by positivity
  rw [h1]; nlinarith

theorem barrier_at_R (d : ℕ) {M ε R t : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hR : 0 < R) (ht : 0 ≤ t) :
    2 * M ≤ barrier d M ε R t R := by
  unfold barrier
  have h1 : 0 ≤ ε ^ ((d : ℝ) - 1) * R ^ (-((d : ℝ) - 1)) := by positivity
  have h2 : 1 ≤ (R ^ 2 + 2 * ((d + 1 : ℕ) : ℝ) * t) / R ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hR)]
    have : 0 ≤ 2 * ((d + 1 : ℕ) : ℝ) * t := by positivity
    linarith
  nlinarith

theorem hasDerivAt_barrier_r (d : ℕ) (M ε R t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (barrier d M ε R t) (barrier_dr d M ε R r) r := by
  unfold barrier barrier_dr
  have hp : HasDerivAt (fun x : ℝ => ε ^ ((d : ℝ) - 1) * x ^ (-((d : ℝ) - 1)))
      (-((d : ℝ) - 1) * ε ^ ((d : ℝ) - 1) * r ^ (-((d : ℝ)))) r := by
    have h0 := (Real.hasDerivAt_rpow_const (x := r) (p := -((d : ℝ) - 1)) (Or.inl hr.ne')).const_mul
      (ε ^ ((d : ℝ) - 1))
    refine h0.congr_deriv ?_
    rw [show -((d : ℝ) - 1) - 1 = -(d : ℝ) by ring]; ring
  have hq : HasDerivAt (fun x : ℝ => (x ^ 2 + 2 * ((d + 1 : ℕ) : ℝ) * t) / R ^ 2)
      (2 * r / R ^ 2) r :=
    (((hasDerivAt_pow 2 r).add_const _).div_const (R ^ 2)).congr_deriv (by ring)
  exact ((hp.add hq).const_mul (2 * M))

theorem hasDerivAt_barrier_rr (d : ℕ) (M ε R : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (barrier_dr d M ε R) (barrier_drr d M ε R r) r := by
  unfold barrier_dr barrier_drr
  have hp : HasDerivAt (fun x : ℝ => -((d : ℝ) - 1) * ε ^ ((d : ℝ) - 1) * x ^ (-((d : ℝ))))
      (((d : ℝ) - 1) * (d : ℝ) * ε ^ ((d : ℝ) - 1) * r ^ (-((d : ℝ) + 1))) r := by
    have h0 := (Real.hasDerivAt_rpow_const (x := r) (p := -(d : ℝ)) (Or.inl hr.ne')).const_mul
      (-((d : ℝ) - 1) * ε ^ ((d : ℝ) - 1))
    refine h0.congr_deriv ?_
    rw [show -(d : ℝ) - 1 = -((d : ℝ) + 1) by ring]; ring
  have hq : HasDerivAt (fun x : ℝ => 2 * x / R ^ 2) (2 / R ^ 2) r :=
    (((hasDerivAt_id r).const_mul 2).div_const (R ^ 2)).congr_deriv (by ring)
  exact ((hp.add hq).const_mul (2 * M))

theorem hasDerivAt_barrier_rrr (d : ℕ) (M ε R : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (barrier_drr d M ε R) (barrier_drrr d M ε r) r := by
  unfold barrier_drr barrier_drrr
  have hp : HasDerivAt
      (fun x : ℝ => ((d : ℝ) - 1) * (d : ℝ) * ε ^ ((d : ℝ) - 1) * x ^ (-((d : ℝ) + 1)))
      (-((d : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 1) * ε ^ ((d : ℝ) - 1) * r ^ (-((d : ℝ) + 2))) r := by
    have h0 := (Real.hasDerivAt_rpow_const (x := r) (p := -((d : ℝ) + 1)) (Or.inl hr.ne')).const_mul
      (((d : ℝ) - 1) * (d : ℝ) * ε ^ ((d : ℝ) - 1))
    refine h0.congr_deriv ?_
    rw [show -((d : ℝ) + 1) - 1 = -((d : ℝ) + 2) by ring]; ring
  exact ((hp.add_const (2 / R ^ 2)).const_mul (2 * M)).congr_deriv (by ring)

theorem barrier_pde (d : ℕ) (M ε R : ℝ) (hR : R ≠ 0) {r : ℝ} (hr : 0 < r) :
    barrier_dt d M R = barrier_drr d M ε R r + ((d : ℝ) / r) * barrier_dr d M ε R r := by
  unfold barrier_dt barrier_drr barrier_dr
  have hr_pow : r⁻¹ * r ^ (-(d : ℝ)) = r ^ (-((d : ℝ) + 1)) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
    congr 1; ring
  have hsplit : ((d : ℝ) / r) *
      (2 * M * (-((d : ℝ) - 1) * ε ^ ((d : ℝ) - 1) * r ^ (-(d : ℝ)) + 2 * r / R ^ 2)) =
      2 * M * (-((d : ℝ) - 1) * (d : ℝ) * ε ^ ((d : ℝ) - 1) * (r⁻¹ * r ^ (-(d : ℝ))) +
        2 * (d : ℝ) / R ^ 2) := by
    field_simp [hr.ne', hR]
  rw [hsplit, hr_pow]
  push_cast
  field_simp [hR]; ring

/-! ## 5. Discrete Radial-Angular Trotter Grid and Subordination on `FiniteHeatData` -/

def wMinus (d : ℕ) (r_j h δ : ℝ) : ℝ := δ * (1 / h ^ 2 - (d : ℝ) / (2 * r_j * h))
def wZero (h δ : ℝ) : ℝ := 1 - 2 * δ / h ^ 2
def wPlus (d : ℕ) (r_j h δ : ℝ) : ℝ := δ * (1 / h ^ 2 + (d : ℝ) / (2 * r_j * h))

theorem weights_pos_and_sum {d : ℕ} {ε r_j h δ : ℝ}
    (hε : 0 < ε) (hr : ε ≤ r_j) (hh : 0 < h) (hh_small : (d : ℝ) * h < 2 * ε)
    (hδ : 0 < δ) (hcfl : 2 * δ / h ^ 2 ≤ 1 / 2) :
    0 < wMinus d r_j h δ ∧ 0 < wZero h δ ∧ 0 < wPlus d r_j h δ ∧
    wMinus d r_j h δ + wZero h δ + wPlus d r_j h δ = 1 := by
  have hr_pos : 0 < r_j := lt_of_lt_of_le hε hr
  have h1 : (d : ℝ) / (2 * r_j * h) < 1 / h ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdh : (d : ℝ) * h < 2 * r_j := by linarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold wMinus; exact mul_pos hδ (sub_pos.mpr h1)
  · unfold wZero; linarith
  · unfold wPlus
    have : 0 ≤ (d : ℝ) / (2 * r_j * h) := by positivity
    exact mul_pos hδ (by positivity)
  · unfold wMinus wZero wPlus
    field_simp [hh.ne', hr_pos.ne']; ring

def vMode (d K : ℕ) (ε h δ lam : ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 ∨ K ≤ j then 0 else 1
  | n + 1, j =>
      if j = 0 ∨ K ≤ j then 0
      else
        let r_j := ε + (j : ℝ) * h
        rexp (-lam * (δ / r_j ^ 2)) *
          (wMinus d r_j h δ * vMode d K ε h δ lam n (j - 1) +
           wZero h δ * vMode d K ε h δ lam n j +
           wPlus d r_j h δ * vMode d K ε h δ lam n (j + 1))

theorem vMode_bounds {d K : ℕ} {ε h δ lam : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hh_small : (d : ℝ) * h < 2 * ε)
    (hδ : 0 < δ) (hcfl : 2 * δ / h ^ 2 ≤ 1 / 2) (hlam : 0 ≤ lam) :
    ∀ n j : ℕ, 0 ≤ vMode d K ε h δ lam n j ∧ vMode d K ε h δ lam n j ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro j; unfold vMode
    split_ifs <;> constructor <;> norm_num
  | succ n ih =>
    intro j; unfold vMode
    split_ifs with hj
    · exact ⟨le_rfl, zero_le_one⟩
    · dsimp only
      let r_j := ε + (j : ℝ) * h
      have hr : ε ≤ r_j := by
        dsimp [r_j]
        have : 0 ≤ (j : ℝ) * h := by positivity
        linarith
      have hr_pos : 0 < r_j := lt_of_lt_of_le hε hr
      obtain ⟨wm_pos, wz_pos, wp_pos, w_sum⟩ :=
        weights_pos_and_sum hε hr hh hh_small hδ hcfl
      have hexp_pos : 0 ≤ rexp (-lam * (δ / r_j ^ 2)) := (Real.exp_pos _).le
      have hexp_le1 : rexp (-lam * (δ / r_j ^ 2)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 ≤ lam * (δ / r_j ^ 2) := by positivity
        linarith
      obtain ⟨lo_m, hi_m⟩ := ih (j - 1)
      obtain ⟨lo_z, hi_z⟩ := ih j
      obtain ⟨lo_p, hi_p⟩ := ih (j + 1)
      refine ⟨mul_nonneg hexp_pos (by nlinarith), ?_⟩
      have hconv : wMinus d r_j h δ * vMode d K ε h δ lam n (j - 1) +
          wZero h δ * vMode d K ε h δ lam n j +
          wPlus d r_j h δ * vMode d K ε h δ lam n (j + 1) ≤ 1 := by nlinarith
      exact (mul_le_mul hexp_le1 hconv (by nlinarith) zero_le_one).trans (by norm_num)

theorem vMode_subConvex (d K : ℕ) {ε R h δ : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hh_small : (d : ℝ) * h < 2 * ε)
    (hR_grid : ∀ j : ℕ, j < K → ε + (j : ℝ) * h ≤ R) (hR_pos : 0 < R)
    (hδ : 0 < δ) (hcfl : 2 * δ / h ^ 2 ≤ 1 / 2) :
    ∀ n j : ℕ, ∃ (k : ℕ) (w τ_s : Fin k → ℝ),
      (∀ a, 0 ≤ w a) ∧ (∑ a, w a ≤ 1) ∧
      (∀ a, (n : ℝ) * (δ / R ^ 2) ≤ τ_s a) ∧
      (∀ lam : ℝ, vMode d K ε h δ lam n j = ∑ a, w a * rexp (-lam * τ_s a)) := by
  intro n
  induction n with
  | zero =>
    intro j
    by_cases hj : j = 0 ∨ K ≤ j
    · refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, by simp, fun a => a.elim0, fun lam => ?_⟩
      simp [vMode, hj]
    · refine ⟨1, fun _ => 1, fun _ => 0, fun _ => zero_le_one, by simp,
        fun _ => by simp, fun lam => ?_⟩
      simp [vMode, hj]
  | succ n ih =>
    intro j
    by_cases hj : j = 0 ∨ K ≤ j
    · refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, by simp, fun a => a.elim0, fun lam => ?_⟩
      simp [vMode, hj]
    · push_neg at hj
      let r_j := ε + (j : ℝ) * h
      have hr : ε ≤ r_j := by
        dsimp [r_j]
        have : 0 ≤ (j : ℝ) * h := by positivity
        linarith
      have hr_pos : 0 < r_j := lt_of_lt_of_le hε hr
      have hr_le_R : r_j ≤ R := hR_grid j hj.2
      have hstep_time : δ / R ^ 2 ≤ δ / r_j ^ 2 :=
        div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos hr_pos) (pow_le_pow_left₀ hr_pos.le hr_le_R 2)
      obtain ⟨wm_pos, wz_pos, wp_pos, w_sum⟩ :=
        weights_pos_and_sum hε hr hh hh_small hδ hcfl
      obtain ⟨k₁, w₁, τ₁, hw₁, hsum₁, hτ₁, heq₁⟩ := ih (j - 1)
      obtain ⟨k₂, w₂, τ₂, hw₂, hsum₂, hτ₂, heq₂⟩ := ih j
      obtain ⟨k₃, w₃, τ₃, hw₃, hsum₃, hτ₃, heq₃⟩ := ih (j + 1)
      let e12 : Fin (k₁ + k₂) ≃ Fin k₁ ⊕ Fin k₂ := finSumFinEquiv.symm
      let e : Fin ((k₁ + k₂) + k₃) ≃ (Fin k₁ ⊕ Fin k₂) ⊕ Fin k₃ :=
        finSumFinEquiv.symm.trans (Equiv.sumCongr e12 (Equiv.refl _))
      let W_raw : (Fin k₁ ⊕ Fin k₂) ⊕ Fin k₃ → ℝ :=
        Sum.elim (Sum.elim (fun a => wMinus d r_j h δ * w₁ a) (fun a => wZero h δ * w₂ a))
          (fun a => wPlus d r_j h δ * w₃ a)
      let T_raw : (Fin k₁ ⊕ Fin k₂) ⊕ Fin k₃ → ℝ :=
        Sum.elim (Sum.elim (fun a => τ₁ a + δ / r_j ^ 2) (fun a => τ₂ a + δ / r_j ^ 2))
          (fun a => τ₃ a + δ / r_j ^ 2)
      refine ⟨(k₁ + k₂) + k₃, W_raw ∘ e, T_raw ∘ e, ?_, ?_, ?_, ?_⟩
      · intro a
        simp only [Function.comp_apply]
        rcases he : e a with ((a1 | a2) | a3) <;> simp only [W_raw, Sum.elim_inl, Sum.elim_inr]
        · exact mul_nonneg wm_pos.le (hw₁ a1)
        · exact mul_nonneg wz_pos.le (hw₂ a2)
        · exact mul_nonneg wp_pos.le (hw₃ a3)
      · simp only [Function.comp_apply]
        rw [Equiv.sum_comp e]
        simp only [Fintype.sum_sum_type, W_raw, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
        nlinarith
      · intro a
        have hcast : ((n + 1 : ℕ) : ℝ) * (δ / R ^ 2) = (n : ℝ) * (δ / R ^ 2) + δ / R ^ 2 := by
          push_cast; ring
        rw [hcast]
        simp only [Function.comp_apply]
        rcases he : e a with ((a1 | a2) | a3) <;> simp only [T_raw, Sum.elim_inl, Sum.elim_inr]
        · linarith [hτ₁ a1, hstep_time]
        · linarith [hτ₂ a2, hstep_time]
        · linarith [hτ₃ a3, hstep_time]
      · intro lam
        have hj' : ¬(j = 0 ∨ K ≤ j) := by push Not; exact hj
        rw [vMode, if_neg hj']
        simp only [Function.comp_apply]
        rw [Equiv.sum_comp e (fun y => W_raw y * rexp (-lam * T_raw y))]
        simp only [Fintype.sum_sum_type, W_raw, T_raw, Sum.elim_inl, Sum.elim_inr]
        change rexp (-lam * (δ / r_j ^ 2)) *
            (wMinus d r_j h δ * vMode d K ε h δ lam n (j - 1) +
             wZero h δ * vMode d K ε h δ lam n j +
             wPlus d r_j h δ * vMode d K ε h δ lam n (j + 1)) = _
        rw [heq₁ lam, heq₂ lam, heq₃ lam]
        have hmul_exp : ∀ (k : ℕ) (c : ℝ) (w τ_f : Fin k → ℝ),
            rexp (-lam * (δ / r_j ^ 2)) * (c * ∑ a, w a * rexp (-lam * τ_f a)) =
              ∑ a, c * w a * rexp (-lam * (τ_f a + δ / r_j ^ 2)) := by
          intro k c w τ_f
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [show -lam * (τ_f a + δ / r_j ^ 2) = -lam * (δ / r_j ^ 2) + -lam * τ_f a by ring,
            Real.exp_add]
          ring
        rw [mul_add, mul_add, hmul_exp, hmul_exp, hmul_exp]

def VGrid {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι) (K : ℕ) (ε h δ : ℝ)
    (n j : ℕ) (η : E (d + 1)) : ℝ :=
  ∑ i ∈ A.terms,
    vMode d K ε h δ ((A.degree i : ℝ) * ((A.degree i : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)) n j *
      A.mode i η

theorem VGrid_le_heatMaximal {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    (hpos : ∀ η : SpherePoisson.S (d + 1), 0 ≤ A.temperature 0 η)
    {K m j : ℕ} (hm : 1 ≤ m) {ε R h δ : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hh_small : (d : ℝ) * h < 2 * ε)
    (hR_grid : ∀ q : ℕ, q < K → ε + (q : ℝ) * h ≤ R) (hR_pos : 0 < R)
    (hδ : 0 < δ) (hcfl : 2 * δ / h ^ 2 ≤ 1 / 2)
    (ξ₀ : SpherePoisson.S (d + 1)) :
    ENNReal.ofReal (VGrid A K ε h δ m j ξ₀) ≤
      ⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.temperature t ξ₀) := by
  obtain ⟨k, w, τ_s, hw, hsum, hτ, heq⟩ :=
    vMode_subConvex d K hε hh hh_small hR_grid hR_pos hδ hcfl m j
  have hV_eq : VGrid A K ε h δ m j ξ₀ = ∑ a : Fin k, w a * A.temperature (τ_s a) ξ₀ := by
    unfold VGrid FiniteHeatData.temperature
    simp_rw [heq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [hV_eq]
  have hm_pos : 0 < (m : ℝ) * (δ / R ^ 2) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hτ_pos : ∀ a : Fin k, 0 < τ_s a := fun a => lt_of_lt_of_le hm_pos (hτ a)
  have htemp_nn : ∀ a : Fin k, 0 ≤ A.temperature (τ_s a) ξ₀ :=
    fun a => A.nonnegative hpos (hτ_pos a).le ξ₀
  let B : ℝ≥0∞ := ⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.temperature t ξ₀)
  calc ENNReal.ofReal (∑ a : Fin k, w a * A.temperature (τ_s a) ξ₀)
      = ∑ a : Fin k, ENNReal.ofReal (w a) * ENNReal.ofReal (A.temperature (τ_s a) ξ₀) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (hw a) (htemp_nn a)]
        exact Finset.sum_congr rfl fun a _ => ENNReal.ofReal_mul (hw a)
    _ ≤ ∑ a : Fin k, ENNReal.ofReal (w a) * B := by
        refine Finset.sum_le_sum fun a _ => ?_
        gcongr
        exact le_iSup₂_of_le (τ_s a) (hτ_pos a) le_rfl
    _ = (∑ a : Fin k, ENNReal.ofReal (w a)) * B := (Finset.sum_mul _ _ B).symm
    _ = ENNReal.ofReal (∑ a : Fin k, w a) * B := by
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ => hw a]
    _ ≤ 1 * B := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hsum
    _ = B := one_mul B

theorem continuous_gaussScalar_z (d : ℕ) (η : E (d + 1)) (s r : ℝ) :
    Continuous (fun z : E (d + 1) => gaussScalar d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r) := by
  unfold gaussScalar; fun_prop

theorem continuous_gaussScalar_circle_z (d : ℕ) (η v : E (d + 1)) (s r θ : ℝ) :
    Continuous (fun z : E (d + 1) =>
      gaussScalar d (‖z‖ ^ 2) (⟪η, z⟫_ℝ * cos θ + ⟪v, z⟫_ℝ * sin θ) s r) := by
  unfold gaussScalar; fun_prop

theorem continuous_gaussScalar_ds_z (d : ℕ) (η : E (d + 1)) (s r : ℝ) :
    Continuous (fun z : E (d + 1) => gaussScalar_ds d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r) := by
  unfold gaussScalar_ds gaussScalar; fun_prop

theorem continuous_gaussScalar_dss_z (d : ℕ) (η : E (d + 1)) (s r : ℝ) :
    Continuous (fun z : E (d + 1) => gaussScalar_dss d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r) := by
  unfold gaussScalar_dss gaussScalar; fun_prop

theorem continuous_gaussScalar_dr_z (d : ℕ) (η : E (d + 1)) (s r : ℝ) :
    Continuous (fun z : E (d + 1) => gaussScalar_dr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r) := by
  unfold gaussScalar_dr gaussScalar; fun_prop

theorem continuous_gaussScalar_drr_z (d : ℕ) (η : E (d + 1)) (s r : ℝ) :
    Continuous (fun z : E (d + 1) => gaussScalar_drr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r) := by
  unfold gaussScalar_drr gaussScalar; fun_prop

theorem continuous_gaussScalar_drrr_z (d : ℕ) (η : E (d + 1)) (s r : ℝ) :
    Continuous (fun z : E (d + 1) => gaussScalar_drrr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r) := by
  unfold gaussScalar_drrr gaussScalar; fun_prop

theorem continuous_gaussScalar_ds_dr_z (d : ℕ) (η : E (d + 1)) (s r : ℝ) :
    Continuous (fun z : E (d + 1) => gaussScalar_ds_dr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r) := by
  unfold gaussScalar_ds_dr gaussScalar_ds gaussScalar; fun_prop

theorem continuous_gaussScalar_ds_drr_z (d : ℕ) (η : E (d + 1)) (s r : ℝ) :
    Continuous (fun z : E (d + 1) => gaussScalar_ds_drr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r) := by
  unfold gaussScalar_ds_drr gaussScalar_ds gaussScalar; fun_prop

theorem continuous_gaussCircle_d1_z (d : ℕ) (η v : E (d + 1)) (s r θ : ℝ) :
    Continuous (fun z : E (d + 1) => gaussCircle_d1 d (‖z‖ ^ 2) ⟪η, z⟫_ℝ ⟪v, z⟫_ℝ s r θ) := by
  unfold gaussCircle_d1 gaussScalar; fun_prop

theorem continuous_gaussCircle_d2_z (d : ℕ) (η v : E (d + 1)) (s r θ : ℝ) :
    Continuous (fun z : E (d + 1) => gaussCircle_d2 d (‖z‖ ^ 2) ⟪η, z⟫_ℝ ⟪v, z⟫_ℝ s r θ) := by
  unfold gaussCircle_d2 gaussScalar; fun_prop

theorem measurable_mul_radialZeroExt {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {F : E (d + 1) → ℝ} (hF : Continuous F) :
    Measurable (fun z : E (d + 1) => F z * radialZeroExt A z) :=
  hF.measurable.mul (measurable_radialZeroExt A)

theorem hasDerivAt_mul_radialZeroExt {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {M R_z a b x₀ C : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    (hC : 0 ≤ C)
    (hx₀ : x₀ ∈ Ioo a b)
    (F F' : ℝ → E (d + 1) → ℝ)
    (hF_cont : ∀ x ∈ Ioo a b, Continuous (F x))
    (hF'_cont : Continuous (F' x₀))
    (hb0 : ∀ z ∈ closedBall (0 : E (d + 1)) R_z, |F x₀ z| ≤ C)
    (hb1 : ∀ z ∈ closedBall (0 : E (d + 1)) R_z, ∀ x ∈ Ioo a b, |F' x z| ≤ C)
    (hdiff : ∀ z ∈ closedBall (0 : E (d + 1)) R_z, ∀ x ∈ Ioo a b,
      HasDerivAt (fun y => F y z) (F' x z) x) :
    HasDerivAt (fun x => ∫ z, F x z * radialZeroExt A z ∂ballMeasure d R_z)
      (∫ z, F' x₀ z * radialZeroExt A z ∂ballMeasure d R_z) x₀ :=
  hasDerivAt_ballMeasure (R_z := R_z) (a := a) (b := b) (x₀ := x₀)
    (B₀ := C * M) (B₁ := C * M)
    (Φ := fun x z => F x z * radialZeroExt A z)
    (Φ' := fun x z => F' x z * radialZeroExt A z)
    hx₀
    (fun x hx => measurable_mul_radialZeroExt A (hF_cont x hx))
    (measurable_mul_radialZeroExt A hF'_cont)
    (fun z hz => by
      rw [abs_mul]
      exact mul_le_mul (hb0 z hz) (radialZeroExt_le_of_sphere_bound A hM0 hM z) (abs_nonneg _) hC)
    (fun z hz x hx => by
      rw [abs_mul]
      exact mul_le_mul (hb1 z hz x hx) (radialZeroExt_le_of_sphere_bound A hM0 hM z) (abs_nonneg _) hC)
    (fun z hz x hx => (hdiff z hz x hx).mul_const (radialZeroExt A z))

private theorem integrable_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun z => ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_zero α ℝ μ)
  | insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun z => ∑ i ∈ s, f i z) μ :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact (ha_int.add hs_int).congr (ae_of_all _ fun z => (Finset.sum_insert ha).symm)

private theorem integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ z, ∑ i ∈ s, f i z ∂μ) = ∑ i ∈ s, ∫ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun z => ∑ i ∈ s, f i z) μ :=
        integrable_finset_sum_eq s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hcongr : (∫ z, ∑ i ∈ insert a s, f i z ∂μ) =
          ∫ z, (f a z + ∑ i ∈ s, f i z) ∂μ :=
        integral_congr_ae (ae_of_all _ fun z => Finset.sum_insert ha)
      rw [hcongr, integral_add ha_int hs_int, Finset.sum_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem integrable_mul_radialZeroExt {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {M R_z C : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    (hC : 0 ≤ C) (F : E (d + 1) → ℝ) (hFc : Continuous F)
    (hFb : ∀ z ∈ closedBall (0 : E (d + 1)) R_z, |F z| ≤ C) :
    Integrable (fun z => F z * radialZeroExt A z) (ballMeasure d R_z) := by
  have hae : ∀ᵐ z ∂ballMeasure d R_z, z ∈ closedBall (0 : E (d + 1)) R_z :=
    ae_restrict_mem measurableSet_closedBall
  refine (integrable_const (C * M)).mono' (measurable_mul_radialZeroExt A hFc).aestronglyMeasurable ?_
  filter_upwards [hae] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hFb z hz) (radialZeroExt_le_of_sphere_bound A hM0 hM z) (abs_nonneg _) hC

theorem abs_integral_mul_radialZeroExt_le {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {M R_z C : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    (hC : 0 ≤ C) (F : E (d + 1) → ℝ) (hFc : Continuous F)
    (hFb : ∀ z ∈ closedBall (0 : E (d + 1)) R_z, |F z| ≤ C) :
    |∫ z, F z * radialZeroExt A z ∂ballMeasure d R_z| ≤
      C * M * (ballMeasure d R_z).real univ := by
  have hae : ∀ᵐ z ∂ballMeasure d R_z, z ∈ closedBall (0 : E (d + 1)) R_z :=
    ae_restrict_mem measurableSet_closedBall
  have hint := integrable_mul_radialZeroExt A hM0 hM hC F hFc hFb
  calc |∫ z, F z * radialZeroExt A z ∂ballMeasure d R_z|
      = ‖∫ z, F z * radialZeroExt A z ∂ballMeasure d R_z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖F z * radialZeroExt A z‖ ∂ballMeasure d R_z := norm_integral_le_integral_norm _
    _ ≤ ∫ _, C * M ∂ballMeasure d R_z := by
        refine integral_mono_ae hint.norm (integrable_const _) ?_
        filter_upwards [hae] with z hz
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hFb z hz) (radialZeroExt_le_of_sphere_bound A hM0 hM z) (abs_nonneg _) hC
    _ = C * M * (ballMeasure d R_z).real univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

section StepConsistencyOpaque

attribute [local irreducible] ballMeasure radialZeroExt uTrunc
  gaussScalar gaussScalar_ds gaussScalar_dss gaussScalar_dr gaussScalar_drr gaussScalar_drrr
  gaussScalar_ds_dr gaussScalar_ds_drr gaussCircle_d1 gaussCircle_d2

/-- Polar PDE and 1-step radial-temporal finite-difference consistency for `uTrunc` at
an interior point `(s₀ + t_{n+1}, r_j, η)`. -/
theorem uTrunc_step_consistency {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {M C_K : ℝ} (hM_pos : 0 < M)
    (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    (hCK_nn : 0 ≤ C_K)
    {s₀ τ' ε R R_z : ℝ} (hs₀ : 0 < s₀) (hε0 : 0 < ε) (hR_pos : 0 < R) (hRz_nn : 0 ≤ R_z)
    (hCK : ∀ s ∈ Icc s₀ (s₀ + τ'), ∀ r ∈ Icc (ε / 2) (2 * R),
      ∀ η ∈ closedBall (0 : E (d + 1)) 1, ∀ v ∈ closedBall (0 : E (d + 1)) 1,
      ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ z ∈ closedBall (0 : E (d + 1)) R_z,
        |gaussScalar d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_ds d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_dss d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_dr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_drr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_drrr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_ds_dr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussScalar_ds_drr d (‖z‖ ^ 2) ⟪η, z⟫_ℝ s r| ≤ C_K ∧
        |gaussCircle_d1 d (‖z‖ ^ 2) ⟪η, z⟫_ℝ ⟪v, z⟫_ℝ s r θ| ≤ C_K ∧
        |gaussCircle_d2 d (‖z‖ ^ 2) ⟪η, z⟫_ℝ ⟪v, z⟫_ℝ s r θ| ≤ C_K)
    {t_n δ r_j h : ℝ} (ht_n : 0 ≤ t_n) (hδ_pos : 0 < δ) (ht_n1_le : t_n + δ ≤ τ')
    (hh_pos : 0 < h) (hh_lt : h < ε / 2) (hr_ge : ε ≤ r_j) (hr_le : r_j ≤ R) (hh_le_R : h ≤ R)
    (η : SpherePoisson.S (d + 1)) :
    let B_u := C_K * M * (ballMeasure d R_z).real univ
    (∀ q : Fin d, HasDerivAt
      (deriv (fun θ : ℝ => uTrunc A R_z (s₀ + (t_n + δ))
        (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) θ)))
      (deriv (deriv (fun θ : ℝ => uTrunc A R_z (s₀ + (t_n + δ))
        (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) θ))) 0) 0) ∧
    (∀ q : Fin d, ∀ θ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), DifferentiableAt ℝ
      (fun u : ℝ => uTrunc A R_z (s₀ + (t_n + δ))
        (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) u)) θ) ∧
    ∃ R_u : ℝ,
      |R_u| ≤ δ * ((2 * B_u + ((d : ℝ) / ε) * B_u) * h + (2 * B_u + ((d : ℝ) / ε) * B_u) * δ) ∧
      uTrunc A R_z (s₀ + (t_n + δ)) (r_j • (η : E (d + 1))) -
        (wMinus d r_j h δ * uTrunc A R_z (s₀ + t_n) ((r_j - h) • (η : E (d + 1))) +
         wZero h δ * uTrunc A R_z (s₀ + t_n) (r_j • (η : E (d + 1))) +
         wPlus d r_j h δ * uTrunc A R_z (s₀ + t_n) ((r_j + h) • (η : E (d + 1)))) =
      (δ / r_j ^ 2) * (∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
          uTrunc A R_z (s₀ + (t_n + δ))
            (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) θ))) 0) + R_u := by
  intro B_u
  have hBu_nn : 0 ≤ B_u := by dsimp [B_u]; positivity
  have hM0 : 0 ≤ M := hM_pos.le
  have hr_j_pos : 0 < r_j := lt_of_lt_of_le hε0 hr_ge
  have hs_n_in : s₀ + t_n ∈ Icc s₀ (s₀ + τ') := ⟨by linarith, by linarith⟩
  have hs_n1_in : s₀ + (t_n + δ) ∈ Icc s₀ (s₀ + τ') := ⟨by linarith, by linarith⟩
  have hr_j_in : r_j ∈ Icc (ε / 2) (2 * R) := ⟨by linarith, by linarith⟩
  have hη_ball : (η : E (d + 1)) ∈ closedBall (0 : E (d + 1)) 1 :=
    mem_closedBall_zero_iff.mpr (unit_norm η).le
  have h0_in : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0_ioo : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  -- Circle derivatives at `s₁ := s₀ + (t_n + δ)`:
  let s₁ := s₀ + (t_n + δ)
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; linarith
  have h_circ_d1 : ∀ q : Fin d, ∀ θ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt
      (fun u : ℝ => uTrunc A R_z s₁
        (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) u))
      (∫ z, gaussCircle_d1 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
        ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j θ * radialZeroExt A z ∂ballMeasure d R_z) θ := by
    intro q θ hθ
    have hv_ball : radialFrame η q.succ ∈ closedBall (0 : E (d + 1)) 1 :=
      mem_closedBall_zero_iff.mpr ((radialFrame η).norm_eq_one q.succ).le
    have hcirc_ball : SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) θ ∈
        closedBall (0 : E (d + 1)) 1 :=
      mem_closedBall_zero_iff.mpr (radialFrame_circle η q θ).le
    have h_in2 : ∀ (u : ℝ) (z : E (d + 1)),
        ⟪SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) u, z⟫_ℝ =
          ⟪(η : E (d + 1)), z⟫_ℝ * cos u + ⟪radialFrame η q.succ, z⟫_ℝ * sin u := by
      intro u z; unfold SphereDimension.circle
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    have h_eq_θ : ∀ u : ℝ,
        uTrunc A R_z s₁ (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) u) =
        ∫ z, gaussScalar d (‖z‖ ^ 2)
          (⟪(η : E (d + 1)), z⟫_ℝ * cos u + ⟪radialFrame η q.succ, z⟫_ℝ * sin u) s₁ r_j *
            radialZeroExt A z ∂ballMeasure d R_z := by
      intro u
      rw [uTrunc_polar_eq A R_z s₁ r_j _ (radialFrame_circle η q u)]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [h_in2 u z])
    simp_rw [h_eq_θ]
    exact hasDerivAt_mul_radialZeroExt A hM0 hM hCK_nn hθ
      (fun u z => gaussScalar d (‖z‖ ^ 2)
        (⟪(η : E (d + 1)), z⟫_ℝ * cos u + ⟪radialFrame η q.succ, z⟫_ℝ * sin u) s₁ r_j)
      (fun u z => gaussCircle_d1 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
        ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j u)
      (fun x _ => continuous_gaussScalar_circle_z d η (radialFrame η q.succ) s₁ r_j x)
      (continuous_gaussCircle_d1_z d η (radialFrame η q.succ) s₁ r_j θ)
      (fun z hz => by
        rw [← h_in2 θ z]
        exact (hCK s₁ hs_n1_in r_j hr_j_in _ hcirc_ball _ hv_ball 0 h0_in z hz).1)
      (fun z hz x hx =>
        (hCK s₁ hs_n1_in r_j hr_j_in (η : E (d + 1)) hη_ball _ hv_ball x
          ⟨by linarith [hx.1], by linarith [hx.2]⟩ z hz).2.2.2.2.2.2.2.2.1)
      (fun z _ x _ => hasDerivAt_gaussCircle_1 d (‖z‖ ^ 2)
        ⟪(η : E (d + 1)), z⟫_ℝ ⟪radialFrame η q.succ, z⟫_ℝ hs₁_pos r_j x)
  have h_circ_d2 : ∀ q : Fin d, HasDerivAt
      (deriv (fun θ : ℝ => uTrunc A R_z s₁
        (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) θ)))
      (∫ z, gaussCircle_d2 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
        ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j 0 * radialZeroExt A z ∂ballMeasure d R_z) 0 := by
    intro q
    have hv_ball : radialFrame η q.succ ∈ closedBall (0 : E (d + 1)) 1 :=
      mem_closedBall_zero_iff.mpr ((radialFrame η).norm_eq_one q.succ).le
    have hev : deriv (fun θ : ℝ => uTrunc A R_z s₁
        (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) θ)) =ᶠ[𝓝 0]
        (fun θ : ℝ => ∫ z, gaussCircle_d1 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j θ * radialZeroExt A z ∂ballMeasure d R_z) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
        with θ hθ using (h_circ_d1 q θ hθ).deriv
    have hg1_d : HasDerivAt
        (fun θ : ℝ => ∫ z, gaussCircle_d1 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j θ * radialZeroExt A z ∂ballMeasure d R_z)
        (∫ z, gaussCircle_d2 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j 0 * radialZeroExt A z ∂ballMeasure d R_z) 0 :=
      hasDerivAt_mul_radialZeroExt A hM0 hM hCK_nn h0_ioo
        (fun u z => gaussCircle_d1 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j u)
        (fun u z => gaussCircle_d2 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j u)
        (fun x _ => continuous_gaussCircle_d1_z d η (radialFrame η q.succ) s₁ r_j x)
        (continuous_gaussCircle_d2_z d η (radialFrame η q.succ) s₁ r_j 0)
        (fun z hz =>
          (hCK s₁ hs_n1_in r_j hr_j_in (η : E (d + 1)) hη_ball _ hv_ball 0 h0_in z hz).2.2.2.2.2.2.2.2.1)
        (fun z hz x hx =>
          (hCK s₁ hs_n1_in r_j hr_j_in (η : E (d + 1)) hη_ball _ hv_ball x
            ⟨by linarith [hx.1], by linarith [hx.2]⟩ z hz).2.2.2.2.2.2.2.2.2)
        (fun z _ x _ => hasDerivAt_gaussCircle_2 d (‖z‖ ^ 2)
          ⟪(η : E (d + 1)), z⟫_ℝ ⟪radialFrame η q.succ, z⟫_ℝ hs₁_pos r_j x)
    exact hg1_d.congr_of_eventuallyEq hev
  refine ⟨fun q => by have h := h_circ_d2 q; rwa [h.deriv],
    fun q θ hθ => (h_circ_d1 q θ hθ).differentiableAt, ?_⟩
  -- Radial and temporal derivatives of `uTrunc`:
  let u_r_fn (s r : ℝ) := uTrunc A R_z s (r • (η : E (d + 1)))
  let u_ds (s r : ℝ) := ∫ z, gaussScalar_ds d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r *
    radialZeroExt A z ∂ballMeasure d R_z
  let u_dr (s r : ℝ) := ∫ z, gaussScalar_dr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r *
    radialZeroExt A z ∂ballMeasure d R_z
  let u_drr (s r : ℝ) := ∫ z, gaussScalar_drr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r *
    radialZeroExt A z ∂ballMeasure d R_z
  let u_drrr (s r : ℝ) := ∫ z, gaussScalar_drrr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r *
    radialZeroExt A z ∂ballMeasure d R_z
  let u_dss (s : ℝ) := ∫ z, gaussScalar_dss d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r_j *
    radialZeroExt A z ∂ballMeasure d R_z
  let u_ds_dr (s : ℝ) := ∫ z, gaussScalar_ds_dr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r_j *
    radialZeroExt A z ∂ballMeasure d R_z
  let u_ds_drr (s : ℝ) := ∫ z, gaussScalar_ds_drr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s r_j *
    radialZeroExt A z ∂ballMeasure d R_z
  obtain ⟨C_wide, hCwide_nn, hCwide⟩ := exists_uniform_gaussScalar_bounds d
    (s_lo := s₀ / 2) (s_hi := s₀ + τ' + 1) (r_lo := ε / 4) (r_hi := 3 * R) (R_z := R_z)
    (half_pos hs₀) (by positivity) hRz_nn
  have hs_n_wide : s₀ + t_n ∈ Icc (s₀ / 2) (s₀ + τ' + 1) :=
    ⟨by linarith [hs_n_in.1], by linarith [hs_n_in.2]⟩
  have hu_r_d1 : ∀ r ∈ Icc (ε / 2) (2 * R), HasDerivAt (u_r_fn (s₀ + t_n)) (u_dr (s₀ + t_n) r) r := by
    intro r hr
    dsimp only [u_r_fn, u_dr]
    simp_rw [uTrunc_polar_eq A R_z (s₀ + t_n) _ (η : E (d + 1)) (unit_norm η)]
    have hs_pos : 0 < s₀ + t_n := by linarith
    have hr_w : r ∈ Icc (ε / 4) (3 * R) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact hasDerivAt_mul_radialZeroExt A hM0 hM hCwide_nn
      (a := ε / 4) (b := 3 * R) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      (fun x z => gaussScalar d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ (s₀ + t_n) x)
      (fun x z => gaussScalar_dr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ (s₀ + t_n) x)
      (fun x _ => continuous_gaussScalar_z d η (s₀ + t_n) x)
      (continuous_gaussScalar_dr_z d η (s₀ + t_n) r)
      (fun z hz => (hCwide _ hs_n_wide r hr_w _ hη_ball _ hη_ball 0 h0_in z hz).1)
      (fun z hz x hx => (hCwide _ hs_n_wide x ⟨hx.1.le, hx.2.le⟩ _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.1)
      (fun z _ x _ => hasDerivAt_gaussScalar_r d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ hs_pos x)
  have hu_r_d2 : ∀ r ∈ Icc (ε / 2) (2 * R),
      HasDerivAt (u_dr (s₀ + t_n)) (u_drr (s₀ + t_n) r) r ∧ |u_drr (s₀ + t_n) r| ≤ B_u := by
    intro r hr
    have hs_pos : 0 < s₀ + t_n := by linarith
    have hr_w : r ∈ Icc (ε / 4) (3 * R) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨?_, ?_⟩
    · dsimp only [u_dr, u_drr]
      exact hasDerivAt_mul_radialZeroExt A hM0 hM hCwide_nn
        (a := ε / 4) (b := 3 * R) ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (fun x z => gaussScalar_dr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ (s₀ + t_n) x)
        (fun x z => gaussScalar_drr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ (s₀ + t_n) x)
        (fun x _ => continuous_gaussScalar_dr_z d η (s₀ + t_n) x)
        (continuous_gaussScalar_drr_z d η (s₀ + t_n) r)
        (fun z hz => (hCwide _ hs_n_wide r hr_w _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.1)
        (fun z hz x hx => (hCwide _ hs_n_wide x ⟨hx.1.le, hx.2.le⟩ _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.1)
        (fun z _ x _ => hasDerivAt_gaussScalar_rr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ hs_pos x)
    · dsimp only [u_drr, B_u]
      exact abs_integral_mul_radialZeroExt_le A hM0 hM hCK_nn _
        (continuous_gaussScalar_drr_z d η (s₀ + t_n) r)
        fun z hz => (hCK _ hs_n_in r hr _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.1
  have hu_r_d3 : ∀ r ∈ Icc (ε / 2) (2 * R),
      HasDerivAt (u_drr (s₀ + t_n)) (u_drrr (s₀ + t_n) r) r ∧ |u_drrr (s₀ + t_n) r| ≤ B_u := by
    intro r hr
    have hs_pos : 0 < s₀ + t_n := by linarith
    have hr_w : r ∈ Icc (ε / 4) (3 * R) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨?_, ?_⟩
    · dsimp only [u_drr, u_drrr]
      exact hasDerivAt_mul_radialZeroExt A hM0 hM hCwide_nn
        (a := ε / 4) (b := 3 * R) ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (fun x z => gaussScalar_drr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ (s₀ + t_n) x)
        (fun x z => gaussScalar_drrr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ (s₀ + t_n) x)
        (fun x _ => continuous_gaussScalar_drr_z d η (s₀ + t_n) x)
        (continuous_gaussScalar_drrr_z d η (s₀ + t_n) r)
        (fun z hz => (hCwide _ hs_n_wide r hr_w _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.1)
        (fun z hz x hx => (hCwide _ hs_n_wide x ⟨hx.1.le, hx.2.le⟩ _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.2.1)
        (fun z _ x _ => hasDerivAt_gaussScalar_rrr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ hs_pos x)
    · dsimp only [u_drrr, B_u]
      exact abs_integral_mul_radialZeroExt_le A hM0 hM hCK_nn _
        (continuous_gaussScalar_drrr_z d η (s₀ + t_n) r)
        fun z hz => (hCK _ hs_n_in r hr _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.2.1
  have hr_wide : r_j ∈ Icc (ε / 4) (3 * R) := ⟨by linarith, by linarith⟩
  have hu_s_d1 : ∀ s ∈ Icc s₀ (s₀ + τ'), HasDerivAt (fun u => u_r_fn u r_j) (u_ds s r_j) s := by
    intro s hs
    dsimp only [u_r_fn, u_ds]
    simp_rw [uTrunc_polar_eq A R_z _ r_j (η : E (d + 1)) (unit_norm η)]
    have hs_w : s ∈ Icc (s₀ / 2) (s₀ + τ' + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hasDerivAt_mul_radialZeroExt A hM0 hM hCwide_nn
      (a := s₀ / 2) (b := s₀ + τ' + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (fun x z => gaussScalar d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ x r_j)
      (fun x z => gaussScalar_ds d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ x r_j)
      (fun x _ => continuous_gaussScalar_z d η x r_j)
      (continuous_gaussScalar_ds_z d η s r_j)
      (fun z hz => (hCwide s hs_w r_j hr_wide _ hη_ball _ hη_ball 0 h0_in z hz).1)
      (fun z hz x hx => (hCwide x ⟨hx.1.le, hx.2.le⟩ r_j hr_wide _ hη_ball _ hη_ball 0 h0_in z hz).2.1)
      (fun z _ x hx => hasDerivAt_gaussScalar_s d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
        (lt_trans (half_pos hs₀) hx.1) r_j)
  have hu_s_d2 : ∀ s ∈ Icc s₀ (s₀ + τ'),
      HasDerivAt (fun u => u_ds u r_j) (u_dss s) s ∧ |u_dss s| ≤ B_u := by
    intro s hs
    have hs_w : s ∈ Icc (s₀ / 2) (s₀ + τ' + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨?_, ?_⟩
    · dsimp only [u_ds, u_dss]
      exact hasDerivAt_mul_radialZeroExt A hM0 hM hCwide_nn
        (a := s₀ / 2) (b := s₀ + τ' + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (fun x z => gaussScalar_ds d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ x r_j)
        (fun x z => gaussScalar_dss d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ x r_j)
        (fun x _ => continuous_gaussScalar_ds_z d η x r_j)
        (continuous_gaussScalar_dss_z d η s r_j)
        (fun z hz => (hCwide s hs_w r_j hr_wide _ hη_ball _ hη_ball 0 h0_in z hz).2.1)
        (fun z hz x hx => (hCwide x ⟨hx.1.le, hx.2.le⟩ r_j hr_wide _ hη_ball _ hη_ball 0 h0_in z hz).2.2.1)
        (fun z _ x hx => hasDerivAt_gaussScalar_ss d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          (lt_trans (half_pos hs₀) hx.1) r_j)
    · dsimp only [u_dss, B_u]
      exact abs_integral_mul_radialZeroExt_le A hM0 hM hCK_nn _
        (continuous_gaussScalar_dss_z d η s r_j)
        fun z hz => (hCK s hs r_j hr_j_in _ hη_ball _ hη_ball 0 h0_in z hz).2.2.1
  have hu_dr_s : ∀ s ∈ Icc s₀ (s₀ + τ'),
      HasDerivAt (fun u => u_dr u r_j) (u_ds_dr s) s ∧ |u_ds_dr s| ≤ B_u := by
    intro s hs
    have hs_w : s ∈ Icc (s₀ / 2) (s₀ + τ' + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨?_, ?_⟩
    · dsimp only [u_dr, u_ds_dr]
      exact hasDerivAt_mul_radialZeroExt A hM0 hM hCwide_nn
        (a := s₀ / 2) (b := s₀ + τ' + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (fun x z => gaussScalar_dr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ x r_j)
        (fun x z => gaussScalar_ds_dr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ x r_j)
        (fun x _ => continuous_gaussScalar_dr_z d η x r_j)
        (continuous_gaussScalar_ds_dr_z d η s r_j)
        (fun z hz => (hCwide s hs_w r_j hr_wide _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.1)
        (fun z hz x hx => (hCwide x ⟨hx.1.le, hx.2.le⟩ r_j hr_wide _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.2.2.1)
        (fun z _ x hx => hasDerivAt_gaussScalar_dr_s d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          (lt_trans (half_pos hs₀) hx.1) r_j)
    · dsimp only [u_ds_dr, B_u]
      exact abs_integral_mul_radialZeroExt_le A hM0 hM hCK_nn _
        (continuous_gaussScalar_ds_dr_z d η s r_j)
        fun z hz => (hCK s hs r_j hr_j_in _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.2.2.1
  have hu_drr_s : ∀ s ∈ Icc s₀ (s₀ + τ'),
      HasDerivAt (fun u => u_drr u r_j) (u_ds_drr s) s ∧ |u_ds_drr s| ≤ B_u := by
    intro s hs
    have hs_w : s ∈ Icc (s₀ / 2) (s₀ + τ' + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨?_, ?_⟩
    · dsimp only [u_drr, u_ds_drr]
      exact hasDerivAt_mul_radialZeroExt A hM0 hM hCwide_nn
        (a := s₀ / 2) (b := s₀ + τ' + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (fun x z => gaussScalar_drr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ x r_j)
        (fun x z => gaussScalar_ds_drr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ x r_j)
        (fun x _ => continuous_gaussScalar_drr_z d η x r_j)
        (continuous_gaussScalar_ds_drr_z d η s r_j)
        (fun z hz => (hCwide s hs_w r_j hr_wide _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.1)
        (fun z hz x hx => (hCwide x ⟨hx.1.le, hx.2.le⟩ r_j hr_wide _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.2.2.2.1)
        (fun z _ x hx => hasDerivAt_gaussScalar_drr_s d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          (lt_trans (half_pos hs₀) hx.1) r_j)
    · dsimp only [u_ds_drr, B_u]
      exact abs_integral_mul_radialZeroExt_le A hM0 hM hCK_nn _
        (continuous_gaussScalar_ds_drr_z d η s r_j)
        fun z hz => (hCK s hs r_j hr_j_in _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.2.2.2.1
  -- Polar PDE at `(s₁, r_j, η)`:
  have hu_pde_at_s1 :
      u_ds s₁ r_j =
        u_drr s₁ r_j + ((d : ℝ) / r_j) * u_dr s₁ r_j +
        (1 / r_j ^ 2) * ∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
          uTrunc A R_z s₁
            (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) θ))) 0 := by
    have hc2_eq : ∀ q : Fin d,
        deriv (deriv (fun θ : ℝ => uTrunc A R_z s₁
          (r_j • SphereDimension.circle (η : E (d + 1)) (radialFrame η q.succ) θ))) 0 =
        ∫ z, gaussCircle_d2 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j 0 * radialZeroExt A z ∂ballMeasure d R_z :=
      fun q => (h_circ_d2 q).deriv
    simp_rw [hc2_eq]
    have hint_c2 : ∀ q : Fin d, Integrable (fun z =>
        gaussCircle_d2 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
          ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j 0 * radialZeroExt A z) (ballMeasure d R_z) := by
      intro q
      have hv_ball : radialFrame η q.succ ∈ closedBall (0 : E (d + 1)) 1 :=
        mem_closedBall_zero_iff.mpr ((radialFrame η).norm_eq_one q.succ).le
      exact integrable_mul_radialZeroExt A hM0 hM hCK_nn _
        (continuous_gaussCircle_d2_z d η (radialFrame η q.succ) s₁ r_j 0)
        fun z hz => (hCK s₁ hs_n1_in r_j hr_j_in _ hη_ball _ hv_ball 0 h0_in z hz).2.2.2.2.2.2.2.2.2
    have hint_dr : Integrable (fun z =>
        gaussScalar_dr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s₁ r_j * radialZeroExt A z)
        (ballMeasure d R_z) :=
      integrable_mul_radialZeroExt A hM0 hM hCK_nn _
        (continuous_gaussScalar_dr_z d η s₁ r_j)
        fun z hz => (hCK s₁ hs_n1_in r_j hr_j_in _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.1
    have hint_drr : Integrable (fun z =>
        gaussScalar_drr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s₁ r_j * radialZeroExt A z)
        (ballMeasure d R_z) :=
      integrable_mul_radialZeroExt A hM0 hM hCK_nn _
        (continuous_gaussScalar_drr_z d η s₁ r_j)
        fun z hz => (hCK s₁ hs_n1_in r_j hr_j_in _ hη_ball _ hη_ball 0 h0_in z hz).2.2.2.2.1
    dsimp only [u_ds, u_drr, u_dr]
    have hint_12 : Integrable (fun z =>
        gaussScalar_drr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s₁ r_j * radialZeroExt A z +
          ((d : ℝ) / r_j) * (gaussScalar_dr d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ s₁ r_j *
            radialZeroExt A z)) (ballMeasure d R_z) :=
      hint_drr.add (hint_dr.const_mul _)
    have hint_3 : Integrable (fun z =>
        (1 / r_j ^ 2) * ∑ q : Fin d,
          gaussCircle_d2 d (‖z‖ ^ 2) ⟪(η : E (d + 1)), z⟫_ℝ
            ⟪radialFrame η q.succ, z⟫_ℝ s₁ r_j 0 * radialZeroExt A z) (ballMeasure d R_z) :=
      (integrable_finset_sum_eq Finset.univ fun q _ => hint_c2 q).const_mul _
    rw [← integral_finset_sum_eq Finset.univ fun q _ => hint_c2 q,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add hint_drr (hint_dr.const_mul _),
      ← integral_add hint_12 hint_3]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [gaussScalar_polar_heat_eq d z η hs₁_pos hr_j_pos, ← Finset.sum_mul]
    ring
  -- Assemble Taylor consistency errors:
  have hr_sub_Icc : Icc (r_j - h) (r_j + h) ⊆ Icc (ε / 2) (2 * R) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs_sub : Icc (s₀ + t_n) (s₀ + t_n + δ) ⊆ Icc s₀ (s₀ + τ') :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h_bwd := backward_diff_consistency (g := fun s => u_r_fn s r_j)
    (g₁ := fun s => u_ds s r_j) (g₂ := u_dss) (t := s₀ + t_n) (δ := δ) (C := B_u)
    hδ_pos hBu_nn
    (fun s hs => hu_s_d1 s (hs_sub hs))
    (fun s hs => (hu_s_d2 s (hs_sub hs)).1)
    (fun s hs => (hu_s_d2 s (hs_sub hs)).2)
  rw [show s₀ + t_n + δ = s₁ by dsimp [s₁]; ring] at h_bwd
  have h_c2 := central_second_consistency (g := u_r_fn (s₀ + t_n))
    (g₁ := u_dr (s₀ + t_n)) (g₂ := u_drr (s₀ + t_n)) (g₃ := u_drrr (s₀ + t_n))
    hh_pos hBu_nn
    (fun x hx => hu_r_d1 x (hr_sub_Icc hx))
    (fun x hx => (hu_r_d2 x (hr_sub_Icc hx)).1)
    (fun x hx => (hu_r_d3 x (hr_sub_Icc hx)).1)
    (fun x hx => (hu_r_d3 x (hr_sub_Icc hx)).2)
  have h_c1 := central_first_consistency (g := u_r_fn (s₀ + t_n))
    (g₁ := u_dr (s₀ + t_n)) (g₂ := u_drr (s₀ + t_n))
    hh_pos hBu_nn
    (fun x hx => hu_r_d1 x (hr_sub_Icc hx))
    (fun x hx => (hu_r_d2 x (hr_sub_Icc hx)).1)
    (fun x hx => (hu_r_d2 x (hr_sub_Icc hx)).2)
  have hs_sub2 : Icc (s₀ + t_n) s₁ ⊆ Icc s₀ (s₀ + τ') :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h_shift_drr : |u_drr s₁ r_j - u_drr (s₀ + t_n) r_j| ≤ B_u * δ := by
    have hb := abs_sub_le_of_deriv_le (a := s₀ + t_n) (b := s₁)
      (by dsimp [s₁]; linarith) hBu_nn
      (fun s hs => (hu_drr_s s (hs_sub2 hs)).1)
      (fun s hs => (hu_drr_s s (hs_sub2 hs)).2)
    rwa [show s₁ - (s₀ + t_n) = δ by dsimp [s₁]; ring] at hb
  have h_shift_dr : |u_dr s₁ r_j - u_dr (s₀ + t_n) r_j| ≤ B_u * δ := by
    have hb := abs_sub_le_of_deriv_le (a := s₀ + t_n) (b := s₁)
      (by dsimp [s₁]; linarith) hBu_nn
      (fun s hs => (hu_dr_s s (hs_sub2 hs)).1)
      (fun s hs => (hu_dr_s s (hs_sub2 hs)).2)
    rwa [show s₁ - (s₀ + t_n) = δ by dsimp [s₁]; ring] at hb
  let e_t := (u_r_fn s₁ r_j - u_r_fn (s₀ + t_n) r_j) / δ - u_ds s₁ r_j
  let e_r2 := (u_r_fn (s₀ + t_n) (r_j + h) - 2 * u_r_fn (s₀ + t_n) r_j +
    u_r_fn (s₀ + t_n) (r_j - h)) / h ^ 2 - u_drr (s₀ + t_n) r_j
  let e_r1 := (u_r_fn (s₀ + t_n) (r_j + h) - u_r_fn (s₀ + t_n) (r_j - h)) / (2 * h) -
    u_dr (s₀ + t_n) r_j
  let e_s2 := u_drr s₁ r_j - u_drr (s₀ + t_n) r_j
  let e_s1 := u_dr s₁ r_j - u_dr (s₀ + t_n) r_j
  refine ⟨δ * (e_t - e_r2 - ((d : ℝ) / r_j) * e_r1 + e_s2 + ((d : ℝ) / r_j) * e_s1), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hδ_pos]
    apply mul_le_mul_of_nonneg_left _ hδ_pos.le
    have hd_div : (d : ℝ) / r_j ≤ (d : ℝ) / ε :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg d) hε0 hr_ge
    have m_r1 : |((d : ℝ) / r_j) * e_r1| ≤ ((d : ℝ) / ε) * (B_u * h) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hd_div h_c1 (abs_nonneg _) (by positivity)
    have m_s1 : |((d : ℝ) / r_j) * e_s1| ≤ ((d : ℝ) / ε) * (B_u * δ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hd_div h_shift_dr (abs_nonneg _) (by positivity)
    have t1 := abs_add_le (e_t - e_r2 - ((d : ℝ) / r_j) * e_r1 + e_s2) (((d : ℝ) / r_j) * e_s1)
    have t2 := abs_add_le (e_t - e_r2 - ((d : ℝ) / r_j) * e_r1) e_s2
    have t3 := abs_sub (e_t - e_r2) (((d : ℝ) / r_j) * e_r1)
    have t4 := abs_sub e_t e_r2
    linarith [h_bwd, h_c2, h_shift_drr, m_r1, m_s1]
  · change u_r_fn s₁ r_j -
        (wMinus d r_j h δ * u_r_fn (s₀ + t_n) (r_j - h) +
         wZero h δ * u_r_fn (s₀ + t_n) r_j +
         wPlus d r_j h δ * u_r_fn (s₀ + t_n) (r_j + h)) = _
    have h_w : wMinus d r_j h δ * u_r_fn (s₀ + t_n) (r_j - h) +
        wZero h δ * u_r_fn (s₀ + t_n) r_j +
        wPlus d r_j h δ * u_r_fn (s₀ + t_n) (r_j + h) =
        u_r_fn (s₀ + t_n) r_j +
        δ * ((u_r_fn (s₀ + t_n) (r_j + h) - 2 * u_r_fn (s₀ + t_n) r_j +
            u_r_fn (s₀ + t_n) (r_j - h)) / h ^ 2 +
          ((d : ℝ) / r_j) * ((u_r_fn (s₀ + t_n) (r_j + h) -
            u_r_fn (s₀ + t_n) (r_j - h)) / (2 * h))) := by
      unfold wMinus wZero wPlus
      field_simp [hh_pos.ne', hr_j_pos.ne']; ring
    rw [h_w]
    dsimp [e_t, e_r2, e_r1, e_s2, e_s1]
    have h_et : δ * ((u_r_fn s₁ r_j - u_r_fn (s₀ + t_n) r_j) / δ) =
        u_r_fn s₁ r_j - u_r_fn (s₀ + t_n) r_j := by
      field_simp [hδ_pos.ne']
    linear_combination h_et.symm + δ * hu_pde_at_s1

end StepConsistencyOpaque

/-- Great-circle second-derivative nonnegativity of `VGrid - uTrunc` at an angular minimum. -/
theorem angular_trace_sub_nonneg_of_min {d : ℕ} {ι : Type*} (A : FiniteHeatData d ι)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    (K : ℕ) (ε h δ : ℝ) (n1 j : ℕ) (R_z s₁ r_j : ℝ) (hs₁ : 0 < s₁)
    (η_min : SpherePoisson.S (d + 1))
    (hu_c_d2 : ∀ q : Fin d, HasDerivAt
      (deriv (fun θ : ℝ => uTrunc A R_z s₁
        (r_j • SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ)))
      (deriv (deriv (fun θ : ℝ => uTrunc A R_z s₁
        (r_j • SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0) 0)
    (hu_c_diff : ∀ q : Fin d, ∀ θ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), DifferentiableAt ℝ
      (fun u : ℝ => uTrunc A R_z s₁
        (r_j • SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) u)) θ)
    (hmin_ang : ∀ η : SpherePoisson.S (d + 1),
      VGrid A K ε h δ n1 j η_min - uTrunc A R_z s₁ (r_j • (η_min : E (d + 1))) ≤
        VGrid A K ε h δ n1 j η - uTrunc A R_z s₁ (r_j • (η : E (d + 1)))) :
    0 ≤
      (∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
        VGrid A K ε h δ n1 j
          (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0) -
      (∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
        uTrunc A R_z s₁
          (r_j • SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0) := by
  have hmode_cont : ∀ i ∈ A.terms, Continuous (A.mode i) := fun i hi =>
    continuousOn_univ.mp (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).continuousOn
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro q _
  let γ_q (θ : ℝ) : SpherePoisson.S (d + 1) :=
    ⟨SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ,
      mem_sphere_zero_iff_norm.mpr (radialFrame_circle η_min q θ)⟩
  have hγ0 : γ_q 0 = η_min := Subtype.ext (by simp [γ_q, SphereDimension.circle])
  let f_V (θ : ℝ) := VGrid A K ε h δ n1 j (γ_q θ)
  let f_u (θ : ℝ) := uTrunc A R_z s₁ (r_j • (γ_q θ : E (d + 1)))
  have hf_diff_min : IsLocalMin (fun θ => f_V θ - f_u θ) 0 := by
    apply Eventually.of_forall
    intro θ
    change f_V 0 - f_u 0 ≤ f_V θ - f_u θ
    dsimp only [f_V, f_u]
    rw [hγ0]
    exact hmin_ang (γ_q θ)
  have hc_diff_f : Continuous (fun θ => f_V θ - f_u θ) := by
    have hcγ : Continuous γ_q := continuous_induced_rng.mpr (show Continuous
      (fun u : ℝ => cos u • (η_min : E (d + 1)) + sin u • radialFrame η_min q.succ) by fun_prop)
    have hcV : Continuous f_V := by
      unfold f_V VGrid
      exact continuous_finsetSum _ fun i hi =>
        continuous_const.mul ((hmode_cont i hi).comp (continuous_subtype_val.comp hcγ))
    have hcu : Continuous f_u :=
      (continuous_uTrunc_space A hM_nn hM R_z hs₁).comp
        ((continuous_const (y := r_j)).smul (continuous_subtype_val.comp hcγ))
    exact hcV.sub hcu
  have h_nonneg_sub : 0 ≤ deriv (deriv (fun θ => f_V θ - f_u θ)) 0 := by
    by_contra! hneg
    have hmax := isLocalMax_of_deriv_deriv_neg hneg hf_diff_min.deriv_eq_zero hc_diff_f.continuousAt
    have heq : (fun θ => f_V θ - f_u θ) =ᶠ[𝓝 0] fun _ => f_V 0 - f_u 0 := by
      filter_upwards [hf_diff_min, hmax] with y lo hi using le_antisymm hi lo
    have hz := heq.deriv.deriv_eq
    simp at hz; linarith
  have hfV_c2 : ContDiff ℝ 2 f_V := by
    unfold f_V VGrid
    apply ContDiff.sum
    intro i hi
    have ch : ContDiff ℝ 2 (A.mode i) :=
      contDiffOn_univ.mp (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).contDiffOn
    exact contDiff_const.mul (ch.comp (show ContDiff ℝ 2 (fun u : ℝ =>
      cos u • (η_min : E (d + 1)) + sin u • radialFrame η_min q.succ) by fun_prop))
  have hd1_sub : deriv (fun θ => f_V θ - f_u θ) =ᶠ[𝓝 0] fun θ => deriv f_V θ - deriv f_u θ := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with θ hθ
    exact (((hfV_c2.differentiable (by norm_num) θ).hasDerivAt).sub
      ((hu_c_diff q θ hθ).hasDerivAt)).deriv
  have hd2_sub : deriv (deriv (fun θ => f_V θ - f_u θ)) 0 =
      deriv (deriv f_V) 0 - deriv (deriv f_u) 0 := by
    rw [hd1_sub.deriv_eq]
    exact ((((hfV_c2.deriv' : ContDiff ℝ 1 _).differentiable (by norm_num) 0).hasDerivAt).sub
      (hu_c_d2 q)).deriv
  rwa [hd2_sub] at h_nonneg_sub

/-- 1-step angular-radial consistency for `VGrid` at an interior radial node `0 < j < K`. -/
theorem VGrid_step_consistency {d : ℕ} (hd : 2 ≤ d) {ι : Type*} (A : FiniteHeatData d ι)
    {modeBound : ι → ℝ}
    (hmodeBound_nn : ∀ i ∈ A.terms, 0 ≤ modeBound i)
    (hmodeBound_le : ∀ i ∈ A.terms, ∀ η : SpherePoisson.S (d + 1), |A.mode i η| ≤ modeBound i)
    {K n j : ℕ} (hj0 : j ≠ 0) (hjK : j < K)
    {ε h δ : ℝ} (hε0 : 0 < ε) (hh_pos : 0 < h) (hh_small_d : (d : ℝ) * h < 2 * ε)
    (hδ_pos : 0 < δ) (hcfl : 2 * δ / h ^ 2 ≤ 1 / 2)
    (hΛ_cfl : (1 + ∑ i ∈ A.terms,
      (A.degree i : ℝ) * ((A.degree i : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)) * δ / ε ^ 2 ≤ 1)
    (η_min : SpherePoisson.S (d + 1)) :
    let eig (i : ι) : ℝ := (A.degree i : ℝ) * ((A.degree i : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)
    let B_ang : ℝ := ∑ i ∈ A.terms, (eig i / ε ^ 2) ^ 2 * modeBound i
    let r_j : ℝ := ε + (j : ℝ) * h
    ∃ R_V : ℝ, |R_V| ≤ B_ang * δ ^ 2 ∧
      wMinus d r_j h δ * VGrid A K ε h δ n (j - 1) η_min +
      wZero h δ * VGrid A K ε h δ n j η_min +
      wPlus d r_j h δ * VGrid A K ε h δ n (j + 1) η_min -
      VGrid A K ε h δ (n + 1) j η_min =
        -(δ / r_j ^ 2) * (∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
          VGrid A K ε h δ (n + 1) j
            (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0) + R_V := by
  intro eig B_ang r_j
  have hr_j_ge_eps : ε ≤ r_j := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh_pos.le)
  have heig_nn : ∀ i : ι, 0 ≤ eig i := by
    intro i; dsimp [eig]
    have : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + 1 by omega)
    have : (0 : ℝ) ≤ A.degree i := Nat.cast_nonneg _
    nlinarith
  let Λ_max : ℝ := 1 + ∑ i ∈ A.terms, eig i
  have hΛ_pos : 0 < Λ_max := by
    dsimp [Λ_max]
    have : 0 ≤ ∑ i ∈ A.terms, eig i := Finset.sum_nonneg fun i _ => heig_nn i
    linarith
  have hV_circle_sum :
      (∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
        VGrid A K ε h δ (n + 1) j
          (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0) =
      -(∑ i ∈ A.terms, eig i * vMode d K ε h δ (eig i) (n + 1) j * A.mode i η_min) := by
    have hc_diff : ∀ q : Fin d, ∀ i ∈ A.terms, ContDiff ℝ 2 (fun θ : ℝ =>
        A.mode i (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ)) := by
      intro q i hi
      have ch : ContDiff ℝ 2 (A.mode i) :=
        contDiffOn_univ.mp (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).contDiffOn
      exact ch.comp (show ContDiff ℝ 2 (fun u : ℝ =>
        cos u • (η_min : E (d + 1)) + sin u • radialFrame η_min q.succ) by fun_prop)
    have h_sum_d2 : ∀ q : Fin d,
        deriv (deriv (fun θ : ℝ => VGrid A K ε h δ (n + 1) j
          (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0 =
        ∑ i ∈ A.terms, vMode d K ε h δ (eig i) (n + 1) j *
          deriv (deriv (fun θ : ℝ => A.mode i
            (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0 := by
      intro q
      unfold VGrid
      have hd1_sum : deriv (fun θ : ℝ => ∑ i ∈ A.terms,
          vMode d K ε h δ (eig i) (n + 1) j * A.mode i
            (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ)) =
          fun θ => ∑ i ∈ A.terms, vMode d K ε h δ (eig i) (n + 1) j *
            deriv (fun u => A.mode i
              (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) u)) θ := by
        ext θ
        exact (HasDerivAt.fun_sum fun i hi =>
          (((hc_diff q i hi).differentiable (by norm_num) θ).hasDerivAt.const_mul _)).deriv
      rw [hd1_sum]
      exact (HasDerivAt.fun_sum fun i hi =>
        ((((hc_diff q i hi).deriv' : ContDiff ℝ 1 _).differentiable (by norm_num) 0).hasDerivAt.const_mul _)).deriv
    simp_rw [h_sum_d2]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum]
    have htr := angular_homogeneous_trace (A.degree i) η_min
      ((harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)) _ (mem_univ _))
      (fun r hr => A.homogeneous i hi r η_min hr) (radialFrame η_min) (radialFrame_zero η_min)
    have heig_eq : ((A.degree i : ℝ) * ((A.degree i : ℝ) + ((d : ℝ) + 1) - 2)) = eig i := by
      dsimp [eig]; push_cast; ring
    rw [htr, heig_eq]; ring
  let rem (i : ι) := (rexp (eig i * (δ / r_j ^ 2)) - 1 - eig i * (δ / r_j ^ 2)) *
    vMode d K ε h δ (eig i) (n + 1) j * A.mode i η_min
  refine ⟨∑ i ∈ A.terms, rem i, ?_, ?_⟩
  · calc |∑ i ∈ A.terms, rem i|
        ≤ ∑ i ∈ A.terms, |rem i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ A.terms, (eig i / ε ^ 2) ^ 2 * modeBound i * δ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          dsimp [rem]; rw [abs_mul, abs_mul]
          have hx_nn : 0 ≤ eig i * (δ / r_j ^ 2) := mul_nonneg (heig_nn i) (by positivity)
          have hx_le1 : eig i * (δ / r_j ^ 2) ≤ 1 := by
            have h_eig_le : eig i ≤ Λ_max := by
              dsimp [Λ_max]
              have := Finset.single_le_sum (f := eig) (fun k _ => heig_nn k) hi
              linarith
            have hr2 : ε ^ 2 ≤ r_j ^ 2 := pow_le_pow_left₀ hε0.le hr_j_ge_eps 2
            calc eig i * (δ / r_j ^ 2)
                ≤ Λ_max * (δ / ε ^ 2) :=
                  mul_le_mul h_eig_le (div_le_div_of_nonneg_left hδ_pos.le (sq_pos_of_pos hε0) hr2)
                    (by positivity) hΛ_pos.le
              _ = Λ_max * δ / ε ^ 2 := by ring
              _ ≤ 1 := hΛ_cfl
          have hexp_b := abs_exp_sub_one_sub_le_sq hx_nn hx_le1
          obtain ⟨hv0, hv1⟩ := vMode_bounds hε0 hh_pos hh_small_d hδ_pos hcfl (heig_nn i) (n + 1) j
          have hv_abs : |vMode d K ε h δ (eig i) (n + 1) j| ≤ 1 := by
            rw [abs_of_nonneg hv0]; exact hv1
          have hm_abs := hmodeBound_le i hi η_min
          have hmb_nn := hmodeBound_nn i hi
          have hsq_le : (eig i * (δ / r_j ^ 2)) ^ 2 ≤ (eig i / ε ^ 2) ^ 2 * δ ^ 2 := by
            have h1 : eig i * (δ / r_j ^ 2) ≤ (eig i / ε ^ 2) * δ := by
              rw [show eig i * (δ / r_j ^ 2) = (eig i * δ) / r_j ^ 2 by ring,
                show (eig i / ε ^ 2) * δ = (eig i * δ) / ε ^ 2 by ring]
              exact div_le_div_of_nonneg_left (mul_nonneg (heig_nn i) hδ_pos.le)
                (sq_pos_of_pos hε0) (pow_le_pow_left₀ hε0.le hr_j_ge_eps 2)
            calc (eig i * (δ / r_j ^ 2)) ^ 2
                ≤ ((eig i / ε ^ 2) * δ) ^ 2 := pow_le_pow_left₀ hx_nn h1 2
              _ = (eig i / ε ^ 2) ^ 2 * δ ^ 2 := by ring
          calc |rexp (eig i * (δ / r_j ^ 2)) - 1 - eig i * (δ / r_j ^ 2)| *
                |vMode d K ε h δ (eig i) (n + 1) j| * |A.mode i η_min|
              ≤ (eig i / ε ^ 2) ^ 2 * δ ^ 2 * 1 * modeBound i :=
                mul_le_mul (mul_le_mul (hexp_b.trans hsq_le) hv_abs (abs_nonneg _) (by positivity))
                  hm_abs (abs_nonneg _) (by positivity)
            _ = (eig i / ε ^ 2) ^ 2 * modeBound i * δ ^ 2 := by ring
      _ = B_ang * δ ^ 2 := by rw [← Finset.sum_mul]
  · rw [hV_circle_sum, neg_mul_neg]
    unfold VGrid
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hj_not : ¬(j = 0 ∨ K ≤ j) := by push Not; exact ⟨hj0, hjK⟩
    have hv_def : vMode d K ε h δ (eig i) (n + 1) j =
        rexp (-eig i * (δ / r_j ^ 2)) *
          (wMinus d r_j h δ * vMode d K ε h δ (eig i) n (j - 1) +
           wZero h δ * vMode d K ε h δ (eig i) n j +
           wPlus d r_j h δ * vMode d K ε h δ (eig i) n (j + 1)) := by
      rw [vMode, ite_eq_right_iff.mpr fun h => (hj_not h).elim]
    have hexp_inv : rexp (eig i * (δ / r_j ^ 2)) * vMode d K ε h δ (eig i) (n + 1) j =
        wMinus d r_j h δ * vMode d K ε h δ (eig i) n (j - 1) +
        wZero h δ * vMode d K ε h δ (eig i) n j +
        wPlus d r_j h δ * vMode d K ε h δ (eig i) n (j + 1) := by
      rw [hv_def, ← mul_assoc, ← Real.exp_add]; simp
    dsimp [rem, eig]
    linear_combination A.mode i η_min * hexp_inv.symm

/-- 1-step radial-temporal finite-difference consistency for `barrier` on `[ε / 2, 2 R]`. -/
theorem barrier_step_consistency (d : ℕ) (M ε R t_n δ r_j h B_bar2 B_bar3 : ℝ)
    (hε0 : 0 < ε) (hR_pos : 0 < R) (hδ_pos : 0 < δ) (hh_pos : 0 < h)
    (hh_lt_eps2 : h < ε / 2) (_hh_le_R : h ≤ R)
    (hr_j_ge_eps : ε ≤ r_j) (hr_j_le_R : r_j ≤ R)
    (hBbar2_nn : 0 ≤ B_bar2)
    (hBbar2 : ∀ r ∈ Icc (ε / 2) (2 * R), |barrier_drr d M ε R r| ≤ B_bar2)
    (hBbar3_nn : 0 ≤ B_bar3)
    (hBbar3 : ∀ r ∈ Icc (ε / 2) (2 * R), |barrier_drrr d M ε r| ≤ B_bar3) :
    |wMinus d r_j h δ * barrier d M ε R t_n (r_j - h) +
     wZero h δ * barrier d M ε R t_n r_j +
     wPlus d r_j h δ * barrier d M ε R t_n (r_j + h) -
     barrier d M ε R (t_n + δ) r_j| ≤
    δ * ((2 * B_bar3 + ((d : ℝ) / ε) * B_bar2) * h) := by
  have hr_j_pos : 0 < r_j := lt_of_lt_of_le hε0 hr_j_ge_eps
  have hr_sub_Icc : Icc (r_j - h) (r_j + h) ⊆ Icc (ε / 2) (2 * R) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbar_t_lin : barrier d M ε R (t_n + δ) r_j - barrier d M ε R t_n r_j =
      δ * barrier_dt d M R := by
    unfold barrier barrier_dt; field_simp [hR_pos.ne']; ring
  have hc2 := central_second_consistency (g := barrier d M ε R t_n)
    (g₁ := barrier_dr d M ε R) (g₂ := barrier_drr d M ε R) (g₃ := barrier_drrr d M ε)
    hh_pos hBbar3_nn
    (fun x hx => hasDerivAt_barrier_r d M ε R t_n (by linarith [(hr_sub_Icc hx).1]))
    (fun x hx => hasDerivAt_barrier_rr d M ε R (by linarith [(hr_sub_Icc hx).1]))
    (fun x hx => hasDerivAt_barrier_rrr d M ε R (by linarith [(hr_sub_Icc hx).1]))
    (fun x hx => hBbar3 x (hr_sub_Icc hx))
  have hc1 := central_first_consistency (g := barrier d M ε R t_n)
    (g₁ := barrier_dr d M ε R) (g₂ := barrier_drr d M ε R)
    hh_pos hBbar2_nn
    (fun x hx => hasDerivAt_barrier_r d M ε R t_n (by linarith [(hr_sub_Icc hx).1]))
    (fun x hx => hasDerivAt_barrier_rr d M ε R (by linarith [(hr_sub_Icc hx).1]))
    (fun x hx => hBbar2 x (hr_sub_Icc hx))
  have hpde := barrier_pde d M ε R hR_pos.ne' hr_j_pos
  have halg :
      wMinus d r_j h δ * barrier d M ε R t_n (r_j - h) +
      wZero h δ * barrier d M ε R t_n r_j +
      wPlus d r_j h δ * barrier d M ε R t_n (r_j + h) -
      barrier d M ε R (t_n + δ) r_j =
      δ * (((barrier d M ε R t_n (r_j + h) - 2 * barrier d M ε R t_n r_j +
          barrier d M ε R t_n (r_j - h)) / h ^ 2 - barrier_drr d M ε R r_j) +
        ((d : ℝ) / r_j) * ((barrier d M ε R t_n (r_j + h) -
          barrier d M ε R t_n (r_j - h)) / (2 * h) - barrier_dr d M ε R r_j)) := by
    have h_w : wMinus d r_j h δ * barrier d M ε R t_n (r_j - h) +
        wZero h δ * barrier d M ε R t_n r_j +
        wPlus d r_j h δ * barrier d M ε R t_n (r_j + h) =
        barrier d M ε R t_n r_j +
        δ * ((barrier d M ε R t_n (r_j + h) - 2 * barrier d M ε R t_n r_j +
            barrier d M ε R t_n (r_j - h)) / h ^ 2 +
          ((d : ℝ) / r_j) * ((barrier d M ε R t_n (r_j + h) -
            barrier d M ε R t_n (r_j - h)) / (2 * h))) := by
      unfold wMinus wZero wPlus
      field_simp [hh_pos.ne', hr_j_pos.ne']; ring
    rw [h_w]
    linear_combination -hbar_t_lin - δ * hpde
  rw [halg, abs_mul, abs_of_pos hδ_pos]
  apply mul_le_mul_of_nonneg_left _ hδ_pos.le
  have htri := abs_add_le
    ((barrier d M ε R t_n (r_j + h) - 2 * barrier d M ε R t_n r_j +
        barrier d M ε R t_n (r_j - h)) / h ^ 2 - barrier_drr d M ε R r_j)
    (((d : ℝ) / r_j) * ((barrier d M ε R t_n (r_j + h) -
        barrier d M ε R t_n (r_j - h)) / (2 * h) - barrier_dr d M ε R r_j))
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (d : ℝ) / r_j by positivity)] at htri
  have hd_div : (d : ℝ) / r_j ≤ (d : ℝ) / ε :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg d) hε0 hr_j_ge_eps
  have hm2 : ((d : ℝ) / r_j) * |(barrier d M ε R t_n (r_j + h) -
      barrier d M ε R t_n (r_j - h)) / (2 * h) - barrier_dr d M ε R r_j| ≤
      ((d : ℝ) / ε) * (B_bar2 * h) :=
    mul_le_mul hd_div hc1 (abs_nonneg _) (by positivity)
  linarith

/-- **Core Discrete Parabolic Comparison on `[0, τ'] × Fin (K + 1) × S^d`:** -/
theorem uTrunc_le_heatMaximal_plus_barrier {d : ℕ} (hd : 2 ≤ d) {ι : Type*}
    (A : FiniteHeatData d ι)
    (hpos : ∀ η : SpherePoisson.S (d + 1), 0 ≤ A.temperature 0 η)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M)
    {s₀ τ' ε : ℝ} (hs₀ : 0 < s₀) (hτ' : 0 < τ') (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (N_R : ℕ) (hNR : 2 ≤ N_R)
    {δ₀ : ℝ} (hδ₀_nn : 0 ≤ δ₀)
    (hinit : ∀ r ∈ Icc ε (1 + (N_R : ℝ) * (1 - ε)), ∀ η : SpherePoisson.S (d + 1),
      |uTrunc A (2 * (1 + (N_R : ℝ) * (1 - ε))) s₀ (r • (η : E (d + 1))) - A.temperature 0 η| ≤ δ₀)
    (ξ₀ : SpherePoisson.S (d + 1)) :
    ENNReal.ofReal (uTrunc A (2 * (1 + (N_R : ℝ) * (1 - ε))) (s₀ + τ') ξ₀) ≤
      (⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.temperature t ξ₀)) +
        ENNReal.ofReal (barrier d M ε (1 + (N_R : ℝ) * (1 - ε)) τ' 1 + δ₀) := by
  classical
  let R := 1 + (N_R : ℝ) * (1 - ε)
  have hNR' : (2 : ℝ) ≤ N_R := by exact_mod_cast hNR
  have hR_gt2 : 2 < R := by dsimp [R]; nlinarith
  have hR_pos : 0 < R := by linarith
  let R_z := 2 * R
  have hRz_pos : 0 < R_z := by dsimp [R_z]; positivity
  obtain ⟨C_K, hCK_nn, hCK⟩ := exists_uniform_gaussScalar_bounds d
    (s_lo := s₀) (s_hi := s₀ + τ') (r_lo := ε / 2) (r_hi := 2 * R) (R_z := R_z)
    hs₀ (by positivity) hRz_pos.le
  let B_u : ℝ := C_K * M * (ballMeasure d R_z).real univ
  have hBu_nn : 0 ≤ B_u := by dsimp [B_u]; positivity
  obtain ⟨B_bar2, hBbar2_nn, hBbar2⟩ : ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ r ∈ Icc (ε / 2) (2 * R),
      |barrier_drr d M ε R r| ≤ B₂ := by
    have hc : ContinuousOn (barrier_drr d M ε R) (Icc (ε / 2) (2 * R)) := by
      unfold barrier_drr
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ continuousOn_const)
      refine ContinuousOn.mul continuousOn_const ?_
      exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max 0 b, le_max_left _ _, fun r hr =>
      le_trans (by simpa [Real.norm_eq_abs] using hb r hr) (le_max_right _ _)⟩
  obtain ⟨B_bar3, hBbar3_nn, hBbar3⟩ : ∃ B₃ : ℝ, 0 ≤ B₃ ∧ ∀ r ∈ Icc (ε / 2) (2 * R),
      |barrier_drrr d M ε r| ≤ B₃ := by
    have hc : ContinuousOn (barrier_drrr d M ε) (Icc (ε / 2) (2 * R)) := by
      unfold barrier_drrr
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
      exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max 0 b, le_max_left _ _, fun r hr =>
      le_trans (by simpa [Real.norm_eq_abs] using hb r hr) (le_max_right _ _)⟩
  let eig (i : ι) : ℝ := (A.degree i : ℝ) * ((A.degree i : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)
  have heig_nn : ∀ i : ι, 0 ≤ eig i := by
    intro i; dsimp [eig]
    have : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + 1 by omega)
    have : (0 : ℝ) ≤ A.degree i := Nat.cast_nonneg _
    nlinarith
  have hmode_cont : ∀ i ∈ A.terms, Continuous (A.mode i) := fun i hi =>
    continuousOn_univ.mp (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).continuousOn
  have hmode_bdd : ∀ i ∈ A.terms, ∃ b : ℝ, 0 ≤ b ∧ ∀ η : SpherePoisson.S (d + 1), |A.mode i η| ≤ b := by
    intro i hi
    obtain ⟨b, hb⟩ := (isCompact_univ (X := SpherePoisson.S (d + 1))).exists_bound_of_continuousOn
      ((hmode_cont i hi).comp continuous_subtype_val).continuousOn
    exact ⟨max 0 b, le_max_left _ _, fun η =>
      le_trans (by simpa [Real.norm_eq_abs] using hb η (mem_univ _)) (le_max_right _ _)⟩
  let modeBound (i : ι) : ℝ := if hi : i ∈ A.terms then (hmode_bdd i hi).choose else 0
  have hmodeBound_nn : ∀ i ∈ A.terms, 0 ≤ modeBound i := by
    intro i hi; simp only [modeBound, hi, ↓reduceDIte]; exact (hmode_bdd i hi).choose_spec.1
  have hmodeBound_le : ∀ i ∈ A.terms, ∀ η : SpherePoisson.S (d + 1), |A.mode i η| ≤ modeBound i := by
    intro i hi η; simp only [modeBound, hi, ↓reduceDIte]; exact (hmode_bdd i hi).choose_spec.2 η
  let B_ang : ℝ := ∑ i ∈ A.terms, (eig i / ε ^ 2) ^ 2 * modeBound i
  have hBang_nn : 0 ≤ B_ang := Finset.sum_nonneg fun i hi =>
    mul_nonneg (sq_nonneg _) (hmodeBound_nn i hi)
  let Λ_max : ℝ := 1 + ∑ i ∈ A.terms, eig i
  have hΛ_pos : 0 < Λ_max := by
    dsimp [Λ_max]
    have : 0 ≤ ∑ i ∈ A.terms, eig i := Finset.sum_nonneg fun i _ => heig_nn i
    linarith
  let C_cons : ℝ :=
    (2 * (B_u + B_bar3) + ((d : ℝ) / ε) * (B_u + B_bar2)) +
    (2 * B_u + ((d : ℝ) / ε) * B_u + B_ang)
  have hCcons_nn : 0 ≤ C_cons := by dsimp [C_cons]; positivity
  apply ENNReal.le_of_forall_pos_le_add
  intro η_err hη_err _
  let γ : ℝ := (η_err : ℝ) / (3 * (τ' + 1))
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have : (0 : ℝ) < (η_err : ℝ) := by exact_mod_cast hη_err
    positivity
  obtain ⟨M₁, hM₁_gt⟩ := exists_nat_gt
    (max 2 (max ((1 - ε) * 4 / ε) (max ((1 - ε) * (d : ℝ) / ε) ((1 - ε) * (C_cons + 1) / γ))))
  have hM₁_gt2 : (2 : ℝ) < M₁ := lt_of_le_of_lt (le_max_left _ _) hM₁_gt
  have hM₁_pos : 1 ≤ M₁ := by
    have : (0 : ℝ) < (M₁ : ℝ) := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  have hM₁_rpos : (0 : ℝ) < M₁ := by linarith
  let h := (1 - ε) / (M₁ : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hM₁_rpos
  have hh_lt_eps2 : h < ε / 2 := by
    have h1 : (1 - ε) * 4 / ε < M₁ :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hM₁_gt
    dsimp [h]
    rw [div_lt_iff₀ hM₁_rpos]
    have h2 : (1 - ε) * 4 < M₁ * ε := (div_lt_iff₀ hε0).mp h1
    nlinarith
  have hh_le_R : h ≤ R := by linarith [hh_lt_eps2, hε_half, hR_gt2]
  have hh_small_d : (d : ℝ) * h < 2 * ε := by
    have h1 : (1 - ε) * (d : ℝ) / ε < M₁ :=
      lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hM₁_gt
    dsimp [h]
    rw [mul_div_assoc', div_lt_iff₀ hM₁_rpos]
    have h2 : (1 - ε) * (d : ℝ) < M₁ * ε := (div_lt_iff₀ hε0).mp h1
    nlinarith
  have hCcons_h : C_cons * h ≤ γ := by
    have h1 : (1 - ε) * (C_cons + 1) / γ < M₁ :=
      lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hM₁_gt
    dsimp [h]
    rw [mul_div_assoc', div_le_iff₀ hM₁_rpos]
    have h2 : (1 - ε) * (C_cons + 1) < M₁ * γ := (div_lt_iff₀ hγ_pos).mp h1
    nlinarith
  let K := (1 + N_R) * M₁
  have hM₁_lt_K : M₁ < K := by
    dsimp [K]
    calc M₁ = 1 * M₁ := (one_mul M₁).symm
      _ < (1 + N_R) * M₁ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hr_M₁ : ε + (M₁ : ℝ) * h = 1 := by
    dsimp [h]; field_simp [hM₁_rpos.ne']; ring
  have hr_K : ε + (K : ℝ) * h = R := by
    dsimp [K, h, R]; push_cast; field_simp [hM₁_rpos.ne']; ring
  have hR_grid : ∀ q : ℕ, q < K → ε + (q : ℝ) * h ≤ R := by
    intro q hq; rw [← hr_K]
    have hq' : (q : ℝ) ≤ K := by exact_mod_cast hq.le
    nlinarith
  obtain ⟨m, hm_gt⟩ := exists_nat_gt
    (max 2 (max (4 * τ' / h ^ 2) (max (Λ_max * τ' / ε ^ 2) (τ' * (C_cons + 1) / γ))))
  have hm_gt2 : (2 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have hm_pos : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  have hm_rpos : (0 : ℝ) < m := by linarith
  let δ := τ' / (m : ℝ)
  have hδ_pos : 0 < δ := div_pos hτ' hm_rpos
  have hcfl : 2 * δ / h ^ 2 ≤ 1 / 2 := by
    have h1 : 4 * τ' / h ^ 2 < m :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm_gt
    rw [div_le_iff₀ (sq_pos_of_pos hh_pos)]
    dsimp [δ]
    rw [mul_div_assoc', div_le_iff₀ hm_rpos]
    have h2 : 4 * τ' < m * h ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hh_pos)).mp h1
    linarith
  have hΛ_cfl : Λ_max * δ / ε ^ 2 ≤ 1 := by
    have h1 : Λ_max * τ' / ε ^ 2 < m :=
      lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hm_gt
    dsimp [δ]
    rw [div_le_one (sq_pos_of_pos hε0), mul_div_assoc', div_le_iff₀ hm_rpos]
    have h2 : Λ_max * τ' < m * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε0)).mp h1
    linarith
  have hCcons_δ : C_cons * δ ≤ γ := by
    have h1 : τ' * (C_cons + 1) / γ < m :=
      lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hm_gt
    dsimp [δ]
    rw [mul_div_assoc', div_le_iff₀ hm_rpos]
    have h2 : τ' * (C_cons + 1) < m * γ := (div_lt_iff₀ hγ_pos).mp h1
    nlinarith
  let E_drift := C_cons * (h + δ) + γ
  let D_fn (p : Fin (m + 1) × Fin (K + 1) × SpherePoisson.S (d + 1)) : ℝ :=
    let n : ℕ := p.1.1
    let j : ℕ := p.2.1.1
    let η := p.2.2
    let t_n := (n : ℝ) * δ
    let r_j := ε + (j : ℝ) * h
    VGrid A K ε h δ n j η + barrier d M ε R t_n r_j + δ₀ + E_drift * t_n -
      uTrunc A R_z (s₀ + t_n) (r_j • (η : E (d + 1)))
  have hD_nonneg : ∀ p : Fin (m + 1) × Fin (K + 1) × SpherePoisson.S (d + 1), 0 ≤ D_fn p := by
    intro p₀
    by_contra! hbad
    have hD_cont : Continuous D_fn := by
      rw [continuous_prod_of_discrete_left]
      intro n
      rw [continuous_prod_of_discrete_left]
      intro j
      dsimp only [D_fn]
      have hs_pos : 0 < s₀ + (n.1 : ℝ) * δ := by positivity
      have hcV : Continuous (fun η : SpherePoisson.S (d + 1) => VGrid A K ε h δ n.1 j.1 η) := by
        unfold VGrid
        exact continuous_finsetSum _ fun i hi =>
          continuous_const.mul ((hmode_cont i hi).comp continuous_subtype_val)
      have hcu : Continuous (fun η : SpherePoisson.S (d + 1) =>
          uTrunc A R_z (s₀ + (n.1 : ℝ) * δ) ((ε + (j.1 : ℝ) * h) • (η : E (d + 1)))) :=
        (continuous_uTrunc_space A hM_pos.le hM R_z hs_pos).comp
          ((continuous_const (y := ε + (j.1 : ℝ) * h)).smul continuous_subtype_val)
      exact (((hcV.add continuous_const).add continuous_const).add continuous_const).sub hcu
    obtain ⟨⟨n_min, j_min, η_min⟩, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn ⟨p₀, mem_univ _⟩ hD_cont.continuousOn
    have hval_neg : D_fn (n_min, j_min, η_min) < 0 := (hmin (mem_univ p₀)).trans_lt hbad
    have hn_ne0 : n_min.1 ≠ 0 := by
      intro hn0
      have hD0 : 0 ≤ D_fn (n_min, j_min, η_min) := by
        dsimp only [D_fn]
        rw [hn0, Nat.cast_zero, zero_mul, add_zero, mul_zero, add_zero]
        let j := j_min.1
        have hj_le : j ≤ K := Nat.lt_succ_iff.mp j_min.2
        have hr_mem : ε + (j : ℝ) * h ∈ Icc ε R := by
          refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh_pos.le), ?_⟩
          rw [← hr_K]
          have hjk : (j : ℝ) ≤ K := by exact_mod_cast hj_le
          linarith [mul_le_mul_of_nonneg_right hjk hh_pos.le]
        by_cases hj_bd : j = 0 ∨ K ≤ j
        · have hV0 : VGrid A K ε h δ 0 j η_min = 0 := by unfold VGrid; simp [vMode, hj_bd]
          have hu_le : uTrunc A R_z s₀ ((ε + (j : ℝ) * h) • (η_min : E (d + 1))) ≤ M :=
            (uTrunc_nonneg_and_le A hpos hM_pos.le hM R_z hs₀ _).2
          have hbar_ge : 2 * M ≤ barrier d M ε R 0 (ε + (j : ℝ) * h) := by
            rcases hj_bd with hj0 | hjK
            · rw [hj0, Nat.cast_zero, zero_mul, add_zero]
              exact barrier_at_eps d hM_pos.le hε0 hR_pos le_rfl
            · have hj_eq : j = K := le_antisymm hj_le hjK
              rw [hj_eq, hr_K]
              exact barrier_at_R d hM_pos.le hε0 hR_pos le_rfl
          linarith
        · have hV1 : VGrid A K ε h δ 0 j η_min = A.temperature 0 η_min := by
            unfold VGrid FiniteHeatData.temperature; simp [vMode, hj_bd]
          have hbar_nn : 0 ≤ barrier d M ε R 0 (ε + (j : ℝ) * h) :=
            barrier_nonneg d hM_pos.le hε0 hR_pos le_rfl (lt_of_lt_of_le hε0 hr_mem.1)
          have hin := (abs_le.mp (hinit _ hr_mem η_min)).2
          linarith
      linarith
    obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n_min.1 = n + 1 := ⟨n_min.1 - 1, by omega⟩
    have hn_lt_m : n < m := by have := n_min.2; omega
    have hj_interior : j_min.1 ≠ 0 ∧ j_min.1 < K := by
      have hj_le : j_min.1 ≤ K := Nat.lt_succ_iff.mp j_min.2
      by_contra! hbd
      have hj_or : j_min.1 = 0 ∨ K ≤ j_min.1 := by
        by_cases h0 : j_min.1 = 0
        · exact Or.inl h0
        · exact Or.inr (hbd h0)
      have hD_bd : 0 ≤ D_fn (n_min, j_min, η_min) := by
        dsimp only [D_fn]
        have hV0 : VGrid A K ε h δ n_min.1 j_min.1 η_min = 0 := by
          unfold VGrid
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hn_eq, vMode, ite_eq_left_iff.mpr (fun h => (h hj_or).elim), zero_mul]
        have ht_nn : 0 ≤ (n_min.1 : ℝ) * δ := by positivity
        have hs_pos : 0 < s₀ + (n_min.1 : ℝ) * δ := by positivity
        have hu_le : uTrunc A R_z (s₀ + (n_min.1 : ℝ) * δ)
            ((ε + (j_min.1 : ℝ) * h) • (η_min : E (d + 1))) ≤ M :=
          (uTrunc_nonneg_and_le A hpos hM_pos.le hM R_z hs_pos _).2
        have hbar_ge : 2 * M ≤ barrier d M ε R ((n_min.1 : ℝ) * δ) (ε + (j_min.1 : ℝ) * h) := by
          rcases hj_or with hj0 | hjK
          · rw [hj0, Nat.cast_zero, zero_mul, add_zero]
            exact barrier_at_eps d hM_pos.le hε0 hR_pos ht_nn
          · have hj_eq : j_min.1 = K := le_antisymm hj_le hjK
            rw [hj_eq, hr_K]
            exact barrier_at_R d hM_pos.le hε0 hR_pos ht_nn
        have hE_nn : 0 ≤ E_drift * ((n_min.1 : ℝ) * δ) := by dsimp [E_drift]; positivity
        linarith
      linarith
    let j := j_min.1
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj_interior.1
    have hj_lt_K : j < K := hj_interior.2
    let r_j := ε + (j : ℝ) * h
    have hr_j_ge_eps : ε ≤ r_j := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh_pos.le)
    have hr_j_pos : 0 < r_j := lt_of_lt_of_le hε0 hr_j_ge_eps
    have hr_j_le_R : r_j ≤ R := hR_grid j hj_lt_K
    let t_n := (n : ℝ) * δ
    let t_n1 := t_n + δ
    have ht_n_nn : 0 ≤ t_n := by dsimp [t_n]; positivity
    have ht_n1_eq : ((n + 1 : ℕ) : ℝ) * δ = t_n1 := by dsimp [t_n1, t_n]; push_cast; ring
    have ht_n1_le : t_n1 ≤ τ' := by
      rw [← ht_n1_eq]; dsimp [δ]
      have hnm : ((n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hn_lt_m
      rw [mul_div_assoc']
      exact (div_le_iff₀ hm_rpos).mpr
        ((mul_le_mul_of_nonneg_right hnm hτ'.le).trans_eq (mul_comm _ _))
    obtain ⟨wm_pos, wz_pos, wp_pos, w_sum⟩ :=
      weights_pos_and_sum hε0 hr_j_ge_eps hh_pos hh_small_d hδ_pos hcfl
    let n_prev : Fin (m + 1) := ⟨n, by omega⟩
    let j_m1 : Fin (K + 1) := ⟨j - 1, by omega⟩
    let j_z  : Fin (K + 1) := ⟨j, by omega⟩
    let j_p1 : Fin (K + 1) := ⟨j + 1, by omega⟩
    have hmin_m1 : D_fn (n_min, j_min, η_min) ≤ D_fn (n_prev, j_m1, η_min) := hmin (mem_univ _)
    have hmin_z  : D_fn (n_min, j_min, η_min) ≤ D_fn (n_prev, j_z, η_min)  := hmin (mem_univ _)
    have hmin_p1 : D_fn (n_min, j_min, η_min) ≤ D_fn (n_prev, j_p1, η_min) := hmin (mem_univ _)
    have havg_ge : 0 ≤
        wMinus d r_j h δ * D_fn (n_prev, j_m1, η_min) +
        wZero h δ * D_fn (n_prev, j_z, η_min) +
        wPlus d r_j h δ * D_fn (n_prev, j_p1, η_min) -
        D_fn (n_min, j_min, η_min) := by
      calc (0 : ℝ)
          = (wMinus d r_j h δ + wZero h δ + wPlus d r_j h δ - 1) * D_fn (n_min, j_min, η_min) := by
            rw [w_sum, sub_self, zero_mul]
        _ = wMinus d r_j h δ * D_fn (n_min, j_min, η_min) +
              wZero h δ * D_fn (n_min, j_min, η_min) +
              wPlus d r_j h δ * D_fn (n_min, j_min, η_min) - D_fn (n_min, j_min, η_min) := by ring
        _ ≤ wMinus d r_j h δ * D_fn (n_prev, j_m1, η_min) +
              wZero h δ * D_fn (n_prev, j_z, η_min) +
              wPlus d r_j h δ * D_fn (n_prev, j_p1, η_min) - D_fn (n_min, j_min, η_min) :=
            sub_le_sub_right (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hmin_m1 wm_pos.le)
              (mul_le_mul_of_nonneg_left hmin_z wz_pos.le))
              (mul_le_mul_of_nonneg_left hmin_p1 wp_pos.le)) _
    -- Invoke `uTrunc_step_consistency`, `angular_trace_sub_nonneg_of_min`,
    -- `VGrid_step_consistency`, and `barrier_step_consistency`:
    obtain ⟨hu_c_d2, hu_c_diff, R_u, hRu_bound, hu_eq⟩ := uTrunc_step_consistency A hM_pos hM
      hCK_nn hs₀ hε0 hR_pos hRz_pos.le hCK ht_n_nn hδ_pos ht_n1_le hh_pos hh_lt_eps2
      hr_j_ge_eps hr_j_le_R hh_le_R η_min
    have hang_min : 0 ≤
        (∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
          VGrid A K ε h δ (n + 1) j
            (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0) -
        (∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
          uTrunc A R_z (s₀ + t_n1)
            (r_j • SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0) := by
      refine angular_trace_sub_nonneg_of_min A hM_pos.le hM K ε h δ (n + 1) j R_z
        (s₀ + t_n1) r_j (by dsimp [t_n1]; linarith) η_min hu_c_d2 hu_c_diff ?_
      intro η
      have hm_η : D_fn (n_min, j_min, η_min) ≤ D_fn (n_min, j_min, η) := hmin (mem_univ _)
      dsimp only [D_fn, j, r_j] at hm_η ⊢
      rw [hn_eq, ht_n1_eq] at hm_η
      linarith only [hm_η]
    obtain ⟨R_V, hRV_bound, hV_eq⟩ := VGrid_step_consistency hd A hmodeBound_nn hmodeBound_le
      hj_interior.1 hj_lt_K hε0 hh_pos hh_small_d hδ_pos hcfl hΛ_cfl η_min
    have hr_jm1 : ε + ((j - 1 : ℕ) : ℝ) * h = r_j - h := by
      dsimp [r_j]; rw [Nat.cast_sub hj_pos]; ring
    have hr_jp1 : ε + ((j + 1 : ℕ) : ℝ) * h = r_j + h := by
      dsimp [r_j]; push_cast; ring
    have hbar_step := barrier_step_consistency d M ε R t_n δ r_j h B_bar2 B_bar3
      hε0 hR_pos hδ_pos hh_pos hh_lt_eps2 hh_le_R hr_j_ge_eps hr_j_le_R
      hBbar2_nn hBbar2 hBbar3_nn hBbar3
    -- Assemble the contradiction!
    dsimp only [D_fn, n_prev, j_m1, j_z, j_p1] at havg_ge
    rw [hn_eq, ht_n1_eq, hr_jm1, hr_jp1] at havg_ge
    change 0 ≤
      wMinus d r_j h δ * (VGrid A K ε h δ n (j - 1) η_min +
        barrier d M ε R t_n (r_j - h) + δ₀ + E_drift * t_n -
        uTrunc A R_z (s₀ + t_n) ((r_j - h) • (η_min : E (d + 1)))) +
      wZero h δ * (VGrid A K ε h δ n j η_min +
        barrier d M ε R t_n r_j + δ₀ + E_drift * t_n -
        uTrunc A R_z (s₀ + t_n) (r_j • (η_min : E (d + 1)))) +
      wPlus d r_j h δ * (VGrid A K ε h δ n (j + 1) η_min +
        barrier d M ε R t_n (r_j + h) + δ₀ + E_drift * t_n -
        uTrunc A R_z (s₀ + t_n) ((r_j + h) • (η_min : E (d + 1)))) -
      (VGrid A K ε h δ (n + 1) j η_min + barrier d M ε R t_n1 r_j + δ₀ + E_drift * t_n1 -
        uTrunc A R_z (s₀ + t_n1) (r_j • (η_min : E (d + 1)))) at havg_ge
    let R_bar := wMinus d r_j h δ * barrier d M ε R t_n (r_j - h) +
      wZero h δ * barrier d M ε R t_n r_j +
      wPlus d r_j h δ * barrier d M ε R t_n (r_j + h) -
      barrier d M ε R t_n1 r_j
    let Δ_diff := (∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
        VGrid A K ε h δ (n + 1) j
          (SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0) -
      (∑ q : Fin d, deriv (deriv (fun θ : ℝ =>
        uTrunc A R_z (s₀ + t_n1)
          (r_j • SphereDimension.circle (η_min : E (d + 1)) (radialFrame η_min q.succ) θ))) 0)
    have ht_step_def : t_n1 = t_n + δ := rfl
    have hexpand :
        wMinus d r_j h δ * (VGrid A K ε h δ n (j - 1) η_min +
          barrier d M ε R t_n (r_j - h) + δ₀ + E_drift * t_n -
          uTrunc A R_z (s₀ + t_n) ((r_j - h) • (η_min : E (d + 1)))) +
        wZero h δ * (VGrid A K ε h δ n j η_min +
          barrier d M ε R t_n r_j + δ₀ + E_drift * t_n -
          uTrunc A R_z (s₀ + t_n) (r_j • (η_min : E (d + 1)))) +
        wPlus d r_j h δ * (VGrid A K ε h δ n (j + 1) η_min +
          barrier d M ε R t_n (r_j + h) + δ₀ + E_drift * t_n -
          uTrunc A R_z (s₀ + t_n) ((r_j + h) • (η_min : E (d + 1)))) -
        (VGrid A K ε h δ (n + 1) j η_min + barrier d M ε R t_n1 r_j + δ₀ + E_drift * t_n1 -
          uTrunc A R_z (s₀ + t_n1) (r_j • (η_min : E (d + 1)))) =
        -E_drift * δ - (δ / r_j ^ 2) * Δ_diff + R_V + R_bar + R_u := by
      dsimp only [R_bar, Δ_diff, t_n1]
      linear_combination (δ₀ + E_drift * t_n) * w_sum + hV_eq + hu_eq
    rw [hexpand] at havg_ge
    have hang_term_nn : 0 ≤ (δ / r_j ^ 2) * Δ_diff := mul_nonneg (by positivity) hang_min
    have hrem_upper : R_V + R_bar + R_u ≤ δ * (C_cons * (h + δ)) := by
      have h1 : R_V ≤ B_ang * δ ^ 2 := (le_abs_self _).trans hRV_bound
      have h2 : R_bar ≤ δ * ((2 * B_bar3 + ((d : ℝ) / ε) * B_bar2) * h) :=
        (le_abs_self _).trans hbar_step
      have h3 : R_u ≤ δ * ((2 * B_u + ((d : ℝ) / ε) * B_u) * h +
          (2 * B_u + ((d : ℝ) / ε) * B_u) * δ) := (le_abs_self _).trans hRu_bound
      have hextra : 0 ≤ δ * (B_ang * h + (2 * B_bar3 + ((d : ℝ) / ε) * B_bar2) * δ +
          (2 * B_u + ((d : ℝ) / ε) * B_u) * (h + δ)) := by positivity
      calc R_V + R_bar + R_u
          ≤ B_ang * δ ^ 2 + δ * ((2 * B_bar3 + ((d : ℝ) / ε) * B_bar2) * h) +
              δ * ((2 * B_u + ((d : ℝ) / ε) * B_u) * h +
                (2 * B_u + ((d : ℝ) / ε) * B_u) * δ) := add_le_add (add_le_add h1 h2) h3
        _ ≤ B_ang * δ ^ 2 + δ * ((2 * B_bar3 + ((d : ℝ) / ε) * B_bar2) * h) +
              δ * ((2 * B_u + ((d : ℝ) / ε) * B_u) * h +
                (2 * B_u + ((d : ℝ) / ε) * B_u) * δ) +
              δ * (B_ang * h + (2 * B_bar3 + ((d : ℝ) / ε) * B_bar2) * δ +
                (2 * B_u + ((d : ℝ) / ε) * B_u) * (h + δ)) := le_add_of_nonneg_right hextra
        _ = δ * (C_cons * (h + δ)) := by dsimp [C_cons]; ring
    have hE_def : E_drift * δ = δ * (C_cons * (h + δ)) + γ * δ := by dsimp [E_drift]; ring
    have hγδ_pos : 0 < γ * δ := mul_pos hγ_pos hδ_pos
    linarith
  -- Evaluate `0 ≤ D(m, M₁, ξ₀)`:
  have hD_eval := hD_nonneg (⟨m, Nat.lt_succ_self m⟩, ⟨M₁, Nat.lt_succ_of_lt hM₁_lt_K⟩, ξ₀)
  dsimp only [D_fn] at hD_eval
  have hm_δ : (m : ℝ) * δ = τ' := by dsimp [δ]; field_simp [hm_rpos.ne']
  rw [hm_δ, hr_M₁, one_smul] at hD_eval
  have hE_le : E_drift * τ' ≤ (η_err : ℝ) := by
    have hE3 : E_drift ≤ 3 * γ := by dsimp [E_drift]; linarith [hCcons_h, hCcons_δ]
    calc E_drift * τ'
        ≤ (3 * γ) * τ' := mul_le_mul_of_nonneg_right hE3 hτ'.le
      _ ≤ (3 * γ) * (τ' + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (η_err : ℝ) := by dsimp [γ]; field_simp
  have hu_le_sum : uTrunc A R_z (s₀ + τ') ξ₀ ≤
      VGrid A K ε h δ m M₁ ξ₀ + (barrier d M ε R τ' 1 + δ₀) + (η_err : ℝ) := by linarith
  have hV_nn : 0 ≤ VGrid A K ε h δ m M₁ ξ₀ := by
    obtain ⟨k, w, τ_s, hw, _, hτ, heq⟩ :=
      vMode_subConvex d K hε0 hh_pos hh_small_d hR_grid hR_pos hδ_pos hcfl m M₁
    have hV_eq : VGrid A K ε h δ m M₁ ξ₀ = ∑ a : Fin k, w a * A.temperature (τ_s a) ξ₀ := by
      unfold VGrid FiniteHeatData.temperature
      simp_rw [heq, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hV_eq]
    refine Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (A.nonnegative hpos ?_ ξ₀)
    have : (0 : ℝ) ≤ (m : ℝ) * (δ / R ^ 2) := by positivity
    linarith [hτ a]
  have hbar_nn : 0 ≤ barrier d M ε R τ' 1 + δ₀ := by
    have := barrier_nonneg d hM_pos.le hε0 hR_pos hτ'.le zero_lt_one
    linarith
  have hη_nn : 0 ≤ (η_err : ℝ) := NNReal.coe_nonneg η_err
  calc ENNReal.ofReal (uTrunc A R_z (s₀ + τ') ξ₀)
      ≤ ENNReal.ofReal (VGrid A K ε h δ m M₁ ξ₀ + (barrier d M ε R τ' 1 + δ₀) + (η_err : ℝ)) :=
        ENNReal.ofReal_le_ofReal hu_le_sum
    _ = ENNReal.ofReal (VGrid A K ε h δ m M₁ ξ₀) +
          ENNReal.ofReal (barrier d M ε R τ' 1 + δ₀) + (η_err : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (add_nonneg hV_nn hbar_nn) hη_nn,
          ENNReal.ofReal_add hV_nn hbar_nn, ENNReal.ofReal_coe_nnreal]
    _ ≤ (⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.temperature t ξ₀)) +
          ENNReal.ofReal (barrier d M ε R τ' 1 + δ₀) + (η_err : ℝ≥0∞) := by
        gcongr
        exact VGrid_le_heatMaximal A hpos hm_pos hε0 hh_pos hh_small_d hR_grid hR_pos hδ_pos hcfl ξ₀

/-- **Subordination on Nonnegative `FiniteHeatData` (`d ≥ 2`):** -/
theorem ambient_subordination_finiteHeat {d : ℕ} (hd : 2 ≤ d) {ι : Type*}
    (A : FiniteHeatData d ι)
    (hpos : ∀ η : SpherePoisson.S (d + 1), 0 ≤ A.temperature 0 η)
    {τ : ℝ} (hτ : 0 < τ) (ξ₀ : SpherePoisson.S (d + 1)) :
    ENNReal.ofReal (∫ η : SpherePoisson.S (d + 1),
        ambientProjKernel d τ ξ₀ η * A.temperature 0 η ∂ClosedCaps.sigma (d + 1)) ≤
      ⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.temperature t ξ₀) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ (X := SpherePoisson.S (d + 1))).exists_bound_of_continuousOn
    ((continuous_temperature_zero_ambient A).comp continuous_subtype_val).continuousOn
  let M := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM : ∀ η : SpherePoisson.S (d + 1), |A.temperature 0 η| ≤ M := fun η =>
    le_trans (by simpa [Real.norm_eq_abs] using hM₀ η (mem_univ _)) (le_max_right _ _)
  let G_full (z : E (d + 1)) : ℝ :=
    (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (-‖(ξ₀ : E (d + 1)) - z‖ ^ 2 / (4 * τ)) *
      radialZeroExt A z
  have hG_full_int : Integrable G_full volume := by
    refine ((ambient_gaussian_integrable (d + 1) hτ (ξ₀ : E (d + 1))).mul_const M).mono' ?_ ?_
    · exact (((by fun_prop : Continuous _).measurable.mul
        (measurable_radialZeroExt A)).aestronglyMeasurable)
    · filter_upwards with z
      rw [Real.norm_eq_abs]
      dsimp only [G_full]
      rw [abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le),
        norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (radialZeroExt_le_of_sphere_bound A hM_pos.le hM z)
        (by positivity)
  have hpolar_eq : (∫ z : E (d + 1), G_full z) =
      ∫ η : SpherePoisson.S (d + 1),
        ambientProjKernel d τ ξ₀ η * A.temperature 0 η ∂ClosedCaps.sigma (d + 1) := by
    rw [integral_polar_sphere d hG_full_int]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    have hinner : (∫ r in Ioi (0 : ℝ), G_full (r • (η : E (d + 1))) * r ^ d) =
        (∫ r in Ioi (0 : ℝ), ambientProjIntegrand d τ ξ₀ η r) * A.temperature 0 η := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      dsimp [G_full, ambientProjIntegrand]
      rw [radialZeroExt_smul A (mem_Ioi.mp hr) η, norm_sub_rev]
      ring
    dsimp only; rw [hinner]; rfl
  rw [← hpolar_eq]
  apply ENNReal.le_of_forall_pos_le_add
  intro η_tol hη_tol _
  have htol_pos : (0 : ℝ) < (η_tol : ℝ) := by exact_mod_cast hη_tol
  let ε := min (1 / 4 : ℝ) ((η_tol : ℝ) / (8 * M))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε_pow_small : 2 * M * (ε ^ ((d : ℝ) - 1) * (1 : ℝ) ^ (-((d : ℝ) - 1))) ≤ (η_tol : ℝ) / 4 := by
    rw [Real.one_rpow, mul_one]
    have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hpow_le : ε ^ ((d : ℝ) - 1) ≤ ε ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε_le1 hd1_ge1
    rw [Real.rpow_one] at hpow_le
    have hε_bound : ε ≤ (η_tol : ℝ) / (8 * M) := min_le_right _ _
    calc 2 * M * ε ^ ((d : ℝ) - 1)
        ≤ 2 * M * ((η_tol : ℝ) / (8 * M)) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans hε_bound) (by positivity)
      _ = (η_tol : ℝ) / 4 := by field_simp [hM_pos.ne']; ring
  let R_seq (k : ℕ) : ℝ := 1 + ((k + 2 : ℕ) : ℝ) * (1 - ε)
  have h_tendsto_R : Tendsto (fun k : ℕ => uTrunc A (2 * R_seq k) τ ξ₀)
      atTop (𝓝 (∫ z : E (d + 1), G_full z)) := by
    have h_ind : ∀ k : ℕ, uTrunc A (2 * R_seq k) τ ξ₀ =
        ∫ z : E (d + 1), (closedBall 0 (2 * R_seq k)).indicator G_full z :=
      fun k => (integral_indicator measurableSet_closedBall).symm
    simp_rw [h_ind]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖G_full z‖) ?_ hG_full_int.norm ?_ ?_
    · intro k
      exact (hG_full_int.aestronglyMeasurable.indicator measurableSet_closedBall)
    · intro k; filter_upwards with z; exact norm_indicator_le_norm_self G_full z
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (‖z‖ / (1 - ε))
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have hz_mem : z ∈ closedBall 0 (2 * R_seq k) := by
        rw [mem_closedBall_zero_iff]
        have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
        have h1 : ‖z‖ < (k₀ : ℝ) * (1 - ε) := (div_lt_iff₀ (by linarith)).mp hk₀
        dsimp [R_seq]; push_cast; nlinarith
      exact (indicator_of_mem hz_mem G_full).symm
  have hev1 : ∀ᶠ k : ℕ in atTop,
      |(∫ z : E (d + 1), G_full z) - uTrunc A (2 * R_seq k) τ ξ₀| < (η_tol : ℝ) / 4 := by
    simpa [Real.dist_eq, abs_sub_comm] using
      Metric.tendsto_atTop.mp h_tendsto_R ((η_tol : ℝ) / 4) (by positivity)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hev1
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt
    (√(8 * M * (1 + 2 * ((d + 1 : ℕ) : ℝ) * τ) / (η_tol : ℝ)) / (1 - ε))
  let k := max k₁ k₂
  let N_R := k + 2
  have hNR : 2 ≤ N_R := by dsimp [N_R]; omega
  have hu_close : (∫ z : E (d + 1), G_full z) - uTrunc A (2 * R_seq k) τ ξ₀ ≤ (η_tol : ℝ) / 4 :=
    (le_abs_self _).trans (hk₁ k (le_max_left _ _)).le
  have hR_large : 2 * M * ((1 ^ 2 + 2 * ((d + 1 : ℕ) : ℝ) * τ) / (R_seq k) ^ 2) ≤ (η_tol : ℝ) / 4 := by
    have hk_ge : (k₂ : ℝ) ≤ k := by exact_mod_cast le_max_right k₁ k₂
    have h1 : √(8 * M * (1 + 2 * ((d + 1 : ℕ) : ℝ) * τ) / (η_tol : ℝ)) < (k₂ : ℝ) * (1 - ε) :=
      (div_lt_iff₀ (by linarith)).mp hk₂
    have hR_gt_sq : √(8 * M * (1 + 2 * ((d + 1 : ℕ) : ℝ) * τ) / (η_tol : ℝ)) < R_seq k := by
      dsimp [R_seq]; push_cast at h1 ⊢; nlinarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_gt_sq.le 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hRk_pos : 0 < R_seq k := by dsimp [R_seq]; push_cast; nlinarith
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hRk_pos)]
    have hmul := (div_le_iff₀ htol_pos).mp hsq
    nlinarith
  have hR_gt2 : 2 < R_seq k := by dsimp [R_seq]; push_cast; nlinarith
  obtain ⟨s₁, hs₁_pos, hs₁⟩ := uTrunc_initial_approx A hM_pos hM hε0 hε_half hR_gt2
    (γ_init := (η_tol : ℝ) / 4) (by positivity)
  let s₀ := min (τ / 2) s₁
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hτ) hs₁_pos
  let τ' := τ - s₀
  have hτ'_pos : 0 < τ' := by
    have : s₀ ≤ τ / 2 := min_le_left _ _
    linarith
  have hs₀_τ' : s₀ + τ' = τ := by dsimp [τ']; ring
  have hcomp := uTrunc_le_heatMaximal_plus_barrier hd A hpos hM_pos hM
    hs₀_pos hτ'_pos hε0 hε_half N_R hNR (δ₀ := (η_tol : ℝ) / 4) (by positivity)
    (fun r hr η => hs₁ s₀ hs₀_pos (min_le_right _ _) r hr η) ξ₀
  rw [hs₀_τ'] at hcomp
  have hbar_le : barrier d M ε (R_seq k) τ' 1 + (η_tol : ℝ) / 4 ≤ 3 * ((η_tol : ℝ) / 4) := by
    unfold barrier
    have hτ'_le_τ : τ' ≤ τ := by dsimp [τ']; linarith
    have hdiv_mono : (1 ^ 2 + 2 * ((d + 1 : ℕ) : ℝ) * τ') / (R_seq k) ^ 2 ≤
        (1 ^ 2 + 2 * ((d + 1 : ℕ) : ℝ) * τ) / (R_seq k) ^ 2 := by gcongr
    have hmul_mono := mul_le_mul_of_nonneg_left hdiv_mono (by positivity : 0 ≤ 2 * M)
    linarith [hε_pow_small, hR_large]
  have hfull_le : (∫ z : E (d + 1), G_full z) ≤
      uTrunc A (2 * R_seq k) τ ξ₀ + (η_tol : ℝ) / 4 := by linarith
  have hu_nn : 0 ≤ uTrunc A (2 * R_seq k) τ ξ₀ :=
    (uTrunc_nonneg_and_le A hpos hM_pos.le hM (2 * R_seq k) hτ ξ₀).1
  calc ENNReal.ofReal (∫ z : E (d + 1), G_full z)
      ≤ ENNReal.ofReal (uTrunc A (2 * R_seq k) τ ξ₀ + (η_tol : ℝ) / 4) :=
        ENNReal.ofReal_le_ofReal hfull_le
    _ = ENNReal.ofReal (uTrunc A (2 * R_seq k) τ ξ₀) + ENNReal.ofReal ((η_tol : ℝ) / 4) :=
        ENNReal.ofReal_add hu_nn (by positivity)
    _ ≤ ((⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.temperature t ξ₀)) +
          ENNReal.ofReal (barrier d M ε (R_seq k) τ' 1 + (η_tol : ℝ) / 4)) +
          ENNReal.ofReal ((η_tol : ℝ) / 4) := by gcongr
    _ = (⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.temperature t ξ₀)) +
          ENNReal.ofReal ((barrier d M ε (R_seq k) τ' 1 + (η_tol : ℝ) / 4) + (η_tol : ℝ) / 4) := by
        rw [add_assoc, ← ENNReal.ofReal_add
          (add_nonneg (barrier_nonneg d hM_pos.le hε0 (by linarith) hτ'_pos.le zero_lt_one) (by positivity))
          (by positivity)]
    _ ≤ (⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.temperature t ξ₀)) + (η_tol : ℝ≥0∞) := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## 6. Extension to `C(S^d)` and `L¹(S^d, σ)` (`Lemma 2.1`) -/

theorem sigma_eq_mu (n : ℕ) : ClosedCaps.sigma n = SpherePoisson.μ n := rfl

theorem toSphere_eq_mu (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = SpherePoisson.μ n := rfl

theorem sphericalHeatMaximalAbs_eq_mu {n : ℕ} (hn : 2 ≤ n)
    (f : SpherePoisson.S n → ℂ) (x : SpherePoisson.S n) :
    sphericalHeatMaximalAbs hn f x =
      ⨆ t : ℝ, ⨆ _ : 0 < t,
        ∫⁻ y, ENNReal.ofReal (SphereZonal.density hn t (x, y)) * ‖f y‖ₑ
          ∂SpherePoisson.μ n := rfl

section SubordinationSection6

local instance instIsFiniteMeasureMu (n : ℕ) : IsFiniteMeasure (SpherePoisson.μ n) :=
  inferInstance

attribute [local irreducible] ambientProjKernel SphereZonal.density

private theorem continuous_mul_lam {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) :=
  hf.mul hg

private theorem aestronglyMeasurable_mul_snd_lam {d : ℕ}
    (μ : Measure (SpherePoisson.S (d + 1)))
    {F : SpherePoisson.S (d + 1) × SpherePoisson.S (d + 1) → ℝ}
    {φ : SpherePoisson.S (d + 1) → ℝ}
    (hF : Continuous F) (hφ : AEStronglyMeasurable φ μ) :
    AEStronglyMeasurable (fun p : SpherePoisson.S (d + 1) × SpherePoisson.S (d + 1) =>
      F p * φ p.2) (μ.prod μ) :=
  hF.aestronglyMeasurable.mul hφ.comp_snd

private theorem aemeasurable_ofReal_mul_enorm_lam {d : ℕ}
    (μ : Measure (SpherePoisson.S (d + 1)))
    {K : SpherePoisson.S (d + 1) → ℝ} {f : SpherePoisson.S (d + 1) → ℂ}
    (hK : Continuous K) (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (fun η => ENNReal.ofReal (K η) * ‖f η‖ₑ) μ :=
  hK.measurable.ennreal_ofReal.aemeasurable.mul hf.eNorm

theorem ambient_subordination_continuous_nonneg {d : ℕ} (hd : 2 ≤ d)
    (g : C(SpherePoisson.S (d + 1), ℝ)) (hg : ∀ η, 0 ≤ g η)
    {τ : ℝ} (hτ : 0 < τ) (ξ₀ : SpherePoisson.S (d + 1)) :
    ENNReal.ofReal (∫ η : SpherePoisson.S (d + 1),
        ambientProjKernel d τ ξ₀ η * g η ∂SpherePoisson.μ (d + 1)) ≤
      ⨆ t : ℝ, ⨆ _ : 0 < t,
        ENNReal.ofReal (∫ η : SpherePoisson.S (d + 1),
          SphereZonal.density (by omega : 2 ≤ d + 1) t (ξ₀, η) * g η ∂SpherePoisson.μ (d + 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hn : 2 ≤ d + 1 := by omega
  apply ENNReal.le_of_forall_pos_le_add
  intro ε_nn hε_nn _
  let ε : ℝ := (ε_nn : ℝ)
  have hε : 0 < ε := by exact_mod_cast hε_nn
  obtain ⟨ι, D, hnear⟩ := SpherePolynomial.uniform_harmonic_approximation hd1 g (half_pos hε)
  let A : Data d := addData ⟨ι, D⟩ ⟨Unit, FiniteHeatData.constant d (ε / 2)⟩
  have hA_eq : ∀ η : SpherePoisson.S (d + 1), A.2.temperature 0 η = D.temperature 0 η + ε / 2 := by
    intro η
    change observedC 0 (addData ⟨ι, D⟩ ⟨Unit, FiniteHeatData.constant d (ε / 2)⟩) η = _
    rw [observedC_add, ContinuousMap.add_apply]
    exact congrArg (D.temperature 0 η + ·) (FiniteHeatData.temperature_constant (ε / 2) 0 η)
  have hA_ge : ∀ η : SpherePoisson.S (d + 1), g η ≤ A.2.temperature 0 η := by
    intro η; rw [hA_eq η]; linarith [(abs_lt.mp (hnear η)).1]
  have hA_le : ∀ η : SpherePoisson.S (d + 1), A.2.temperature 0 η ≤ g η + ε := by
    intro η; rw [hA_eq η]; linarith [(abs_lt.mp (hnear η)).2]
  have hA_nn : ∀ η : SpherePoisson.S (d + 1), 0 ≤ A.2.temperature 0 η :=
    fun η => (hg η).trans (hA_ge η)
  have hq_cont : Continuous (fun η : SpherePoisson.S (d + 1) => ambientProjKernel d τ ξ₀ η) :=
    (continuous_ambientProjKernel d hτ).comp (continuous_const.prodMk continuous_id)
  have hint_g : Integrable (fun η : SpherePoisson.S (d + 1) => ambientProjKernel d τ ξ₀ η * g η)
      (SpherePoisson.μ (d + 1)) :=
    (continuous_mul_lam hq_cont g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_A : Integrable (fun η : SpherePoisson.S (d + 1) =>
      ambientProjKernel d τ ξ₀ η * A.2.temperature 0 η) (SpherePoisson.μ (d + 1)) :=
    (continuous_mul_lam hq_cont
      ((continuous_temperature_zero_ambient A.2).comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlhs_le : (∫ η : SpherePoisson.S (d + 1),
        ambientProjKernel d τ ξ₀ η * g η ∂SpherePoisson.μ (d + 1)) ≤
      ∫ η : SpherePoisson.S (d + 1),
        ambientProjKernel d τ ξ₀ η * A.2.temperature 0 η ∂SpherePoisson.μ (d + 1) :=
    integral_mono hint_g hint_A
      fun η => mul_le_mul_of_nonneg_left (hA_ge η) (ambientProjKernel_nonneg d hτ.le ξ₀ η)
  have hfin_mu : ENNReal.ofReal (∫ η : SpherePoisson.S (d + 1),
        ambientProjKernel d τ ξ₀ η * A.2.temperature 0 η ∂SpherePoisson.μ (d + 1)) ≤
      ⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.2.temperature t ξ₀) := by
    rw [← sigma_eq_mu (d + 1)]
    exact ambient_subordination_finiteHeat hd A.2 hA_nn hτ ξ₀
  have hrhs_le : (⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.2.temperature t ξ₀)) ≤
      (⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (∫ η : SpherePoisson.S (d + 1),
        SphereZonal.density hn t (ξ₀, η) * g η ∂SpherePoisson.μ (d + 1))) +
      (ε_nn : ℝ≥0∞) := by
    apply iSup₂_le
    intro t ht
    let t_nn : ℝ≥0 := ⟨t, ht.le⟩
    have ht_nn_pos : 0 < t_nn := ht
    have hA_temp : A.2.temperature t ξ₀ = heatC hd1 t_nn (observedC 0 A) ξ₀ := by
      rw [heatC_on_finite]; rfl
    have hmono := heatC_monotone hd1 t_nn (f := observedC 0 A)
      (g := g + ContinuousMap.const _ ε) (fun η => hA_le η) ξ₀
    rw [map_add, ContinuousMap.add_apply, heatC_constant hd1 t_nn ε,
      ContinuousMap.const_apply, SphereZonal.heatC_density hd1 ht_nn_pos ξ₀ g] at hmono
    have hrow_eq : (∫ η, SphereZonal.row hd1 (t_nn : ℝ) ξ₀ η * g η ∂SpherePoisson.μ (d + 1)) =
        ∫ η : SpherePoisson.S (d + 1),
          SphereZonal.density hn t (ξ₀, η) * g η ∂SpherePoisson.μ (d + 1) :=
      integral_congr_ae (ae_of_all _ fun η => by dsimp [SphereZonal.row, t_nn]; rfl)
    rw [hrow_eq] at hmono
    have h_int_nn : 0 ≤ ∫ η : SpherePoisson.S (d + 1),
        SphereZonal.density hn t (ξ₀, η) * g η ∂SpherePoisson.μ (d + 1) :=
      integral_nonneg fun η => mul_nonneg (SphereZonal.density_nonnegative hd1 ht_nn_pos ξ₀ η) (hg η)
    rw [hA_temp]
    calc ENNReal.ofReal (heatC hd1 t_nn (observedC 0 A) ξ₀)
        ≤ ENNReal.ofReal ((∫ η : SpherePoisson.S (d + 1),
            SphereZonal.density hn t (ξ₀, η) * g η ∂SpherePoisson.μ (d + 1)) + ε) :=
          ENNReal.ofReal_le_ofReal hmono
      _ = ENNReal.ofReal (∫ η : SpherePoisson.S (d + 1),
            SphereZonal.density hn t (ξ₀, η) * g η ∂SpherePoisson.μ (d + 1)) + (ε_nn : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add h_int_nn hε.le, ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ s : ℝ, ⨆ _ : 0 < s, ENNReal.ofReal (∫ η : SpherePoisson.S (d + 1),
            SphereZonal.density hn s (ξ₀, η) * g η ∂SpherePoisson.μ (d + 1))) + (ε_nn : ℝ≥0∞) := by
          gcongr
          exact le_iSup₂_of_le t ht le_rfl
  exact (ENNReal.ofReal_le_ofReal hlhs_le).trans (hfin_mu.trans hrhs_le)

/-- Single smoothed-kernel step for `ambient_gaussian_subordination`:
convolving `ambientProjKernel` against `SphereZonal.density` at time `s > 0` stays bounded
by the unaveraged spherical heat supremum. -/
theorem ambient_subordination_smoothed_step {d : ℕ} (hd : 2 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {s : ℝ≥0} (hs : 0 < s)
    (f : SpherePoisson.S (d + 1) → ℂ)
    (hf : Integrable f (SpherePoisson.μ (d + 1)))
    (ξ₀ : SpherePoisson.S (d + 1)) :
    let hn : 2 ≤ d + 1 := by omega
    let K_s (η : SpherePoisson.S (d + 1)) : ℝ :=
      ∫ z, ambientProjKernel d τ ξ₀ z *
        SphereZonal.density hn (s : ℝ) (z, η) ∂SpherePoisson.μ (d + 1)
    Continuous K_s ∧
    (∀ η, 0 ≤ K_s η) ∧
    (∫⁻ η, ENNReal.ofReal (K_s η) * ‖f η‖ₑ ∂SpherePoisson.μ (d + 1)) ≤
      ⨆ r : ℝ, ⨆ _ : 0 < r,
        ∫⁻ η, ENNReal.ofReal (SphereZonal.density hn r (ξ₀, η)) * ‖f η‖ₑ
          ∂SpherePoisson.μ (d + 1) := by
  intro hn K_s
  have hd1 : 1 ≤ d := by omega
  let q_cont : SphereExtension.SpaceC d :=
    ⟨fun z => ambientProjKernel d τ ξ₀ z,
      (continuous_ambientProjKernel d hτ).comp (continuous_const.prodMk continuous_id)⟩
  have hK_nn : ∀ η, 0 ≤ K_s η := fun η =>
    integral_nonneg fun z => mul_nonneg (ambientProjKernel_nonneg d hτ.le ξ₀ z)
      (SphereZonal.density_nonnegative hd1 hs z η)
  have hK_cont : Continuous K_s := by
    dsimp [K_s]
    let B := ‖q_cont‖ * ‖SphereZonal.density hn (s : ℝ)‖
    refine MeasureTheory.continuous_of_dominated ?_ ?_ (integrable_const B) ?_
    · intro η
      exact (continuous_mul_lam q_cont.continuous
        ((SphereZonal.density hn (s : ℝ)).continuous.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · intro η; filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (q_cont.norm_coe_le_norm z)
        ((SphereZonal.density hn (s : ℝ)).norm_coe_le_norm (z, η)) (abs_nonneg _) (norm_nonneg _)
    · filter_upwards with z
      exact continuous_const.mul ((SphereZonal.density hn (s : ℝ)).continuous.comp
        (continuous_const.prodMk continuous_id))
  refine ⟨hK_cont, hK_nn, ?_⟩
  let φ (η : SpherePoisson.S (d + 1)) : ℝ := ‖f η‖
  have hφ_int : Integrable φ (SpherePoisson.μ (d + 1)) := hf.norm
  let g_s : SphereExtension.SpaceC d :=
    SphereZonal.kernelOperator (SphereZonal.density hn (s : ℝ)) (hφ_int.toL1 φ)
  have hg_apply : ∀ z : SpherePoisson.S (d + 1),
      g_s z = ∫ η, SphereZonal.density hn (s : ℝ) (z, η) * φ η ∂SpherePoisson.μ (d + 1) :=
    SphereZonal.kernelOperator_input (SphereZonal.density hn (s : ℝ)) hφ_int
  have hg_nn : ∀ z, 0 ≤ g_s z := fun z => by
    rw [hg_apply z]
    exact integral_nonneg fun η =>
      mul_nonneg (SphereZonal.density_nonnegative hd1 hs z η) (norm_nonneg _)
  have hlhs_fub :
      (∫⁻ η, ENNReal.ofReal (K_s η) * ‖f η‖ₑ ∂SpherePoisson.μ (d + 1)) =
      ENNReal.ofReal (∫ z, ambientProjKernel d τ ξ₀ z * g_s z ∂SpherePoisson.μ (d + 1)) := by
    have hint_prod : Integrable (fun p : SpherePoisson.S (d + 1) × SpherePoisson.S (d + 1) =>
        ambientProjKernel d τ ξ₀ p.1 * SphereZonal.density hn (s : ℝ) (p.1, p.2) * φ p.2)
        ((SpherePoisson.μ (d + 1)).prod (SpherePoisson.μ (d + 1))) := by
      let C_b := ‖q_cont‖ * ‖SphereZonal.density hn (s : ℝ)‖
      refine ((integrable_const C_b).mul_prod hφ_int).mono' ?_ ?_
      · have hc12 : Continuous (fun p : SpherePoisson.S (d + 1) × SpherePoisson.S (d + 1) =>
            ambientProjKernel d τ ξ₀ p.1 * SphereZonal.density hn (s : ℝ) (p.1, p.2)) :=
          continuous_mul_lam (q_cont.continuous.comp continuous_fst)
            (SphereZonal.density hn (s : ℝ)).continuous
        exact aestronglyMeasurable_mul_snd_lam _ hc12 hφ_int.aestronglyMeasurable
      · filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (f p.2))]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul (q_cont.norm_coe_le_norm p.1)
          ((SphereZonal.density hn (s : ℝ)).norm_coe_le_norm p) (abs_nonneg _) (norm_nonneg _)
    have hswap := integral_integral_swap
      (f := fun z η => ambientProjKernel d τ ξ₀ z * SphereZonal.density hn (s : ℝ) (z, η) * φ η)
      hint_prod
    let K_cm : SphereExtension.SpaceC d := ⟨K_s, hK_cont⟩
    have hint_Kφ : Integrable (fun η => K_s η * φ η) (SpherePoisson.μ (d + 1)) :=
      hφ_int.bdd_mul hK_cont.aestronglyMeasurable (.of_forall fun η => K_cm.norm_coe_le_norm η)
    have h_lhs_boch : (∫⁻ η, ENNReal.ofReal (K_s η) * ‖f η‖ₑ ∂SpherePoisson.μ (d + 1)) =
        ENNReal.ofReal (∫ η, K_s η * φ η ∂SpherePoisson.μ (d + 1)) := by
      have h1 := ofReal_integral_norm_eq_lintegral_eNorm hint_Kφ
      have hcongr_norm : (∫ η, ‖K_s η * φ η‖ ∂SpherePoisson.μ (d + 1)) =
          ∫ η, K_s η * φ η ∂SpherePoisson.μ (d + 1) :=
        integral_congr_ae (ae_of_all _ fun η =>
          Real.norm_of_nonneg (mul_nonneg (hK_nn η) (norm_nonneg _)))
      rw [← hcongr_norm, h1]
      refine lintegral_congr fun η => ?_
      rw [eNorm_mul, Real.eNorm_eq_ofReal (hK_nn η), Real.eNorm_eq_ofReal (norm_nonneg _),
        ofReal_norm]
    rw [h_lhs_boch]
    congr 1
    calc (∫ η, K_s η * φ η ∂SpherePoisson.μ (d + 1))
        = ∫ η, (∫ z, ambientProjKernel d τ ξ₀ z *
            SphereZonal.density hn (s : ℝ) (z, η) * φ η ∂SpherePoisson.μ (d + 1))
            ∂SpherePoisson.μ (d + 1) := by
          refine integral_congr_ae (ae_of_all _ fun η => ?_)
          dsimp [K_s]; rw [← integral_mul_const]
      _ = ∫ z, (∫ η, ambientProjKernel d τ ξ₀ z *
            SphereZonal.density hn (s : ℝ) (z, η) * φ η ∂SpherePoisson.μ (d + 1))
            ∂SpherePoisson.μ (d + 1) := hswap.symm
      _ = ∫ z, ambientProjKernel d τ ξ₀ z * g_s z ∂SpherePoisson.μ (d + 1) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          rw [hg_apply z, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun η => by ring)
  rw [hlhs_fub]
  refine (ambient_subordination_continuous_nonneg hd g_s hg_nn hτ ξ₀).trans ?_
  apply iSup₂_le
  intro t ht
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn_pos : 0 < t_nn := ht
  have hint_prod2 : Integrable (fun p : SpherePoisson.S (d + 1) × SpherePoisson.S (d + 1) =>
      SphereZonal.density hn t (ξ₀, p.1) * SphereZonal.density hn (s : ℝ) (p.1, p.2) * φ p.2)
      ((SpherePoisson.μ (d + 1)).prod (SpherePoisson.μ (d + 1))) := by
    let C_b := ‖SphereZonal.density hn t‖ * ‖SphereZonal.density hn (s : ℝ)‖
    refine ((integrable_const C_b).mul_prod hφ_int).mono' ?_ ?_
    · have hc12 : Continuous (fun p : SpherePoisson.S (d + 1) × SpherePoisson.S (d + 1) =>
          SphereZonal.density hn t (ξ₀, p.1) * SphereZonal.density hn (s : ℝ) (p.1, p.2)) :=
        continuous_mul_lam
          ((SphereZonal.density hn t).continuous.comp (continuous_const.prodMk continuous_fst))
          (SphereZonal.density hn (s : ℝ)).continuous
      exact aestronglyMeasurable_mul_snd_lam _ hc12 hφ_int.aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (f p.2))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul ((SphereZonal.density hn t).norm_coe_le_norm (ξ₀, p.1))
        ((SphereZonal.density hn (s : ℝ)).norm_coe_le_norm p) (abs_nonneg _) (norm_nonneg _)
  have hck : (∫ z, SphereZonal.density hn t (ξ₀, z) * g_s z ∂SpherePoisson.μ (d + 1)) =
      ∫ η, SphereZonal.density hn (t + (s : ℝ)) (ξ₀, η) * φ η ∂SpherePoisson.μ (d + 1) := by
    calc (∫ z, SphereZonal.density hn t (ξ₀, z) * g_s z ∂SpherePoisson.μ (d + 1))
        = ∫ z, (∫ η, SphereZonal.density hn t (ξ₀, z) *
            SphereZonal.density hn (s : ℝ) (z, η) * φ η ∂SpherePoisson.μ (d + 1))
            ∂SpherePoisson.μ (d + 1) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          rw [hg_apply z, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun η => by ring)
      _ = ∫ η, (∫ z, SphereZonal.density hn t (ξ₀, z) *
            SphereZonal.density hn (s : ℝ) (z, η) * φ η ∂SpherePoisson.μ (d + 1))
            ∂SpherePoisson.μ (d + 1) := integral_integral_swap hint_prod2
      _ = ∫ η, SphereZonal.density hn (t + (s : ℝ)) (ξ₀, η) * φ η ∂SpherePoisson.μ (d + 1) := by
          refine integral_congr_ae (ae_of_all _ fun η => ?_)
          dsimp only
          rw [integral_mul_const]
          have hcomp := SphereZonal.density_compose hd1 ht_nn_pos hs ξ₀ η
          rw [NNReal.coe_add] at hcomp
          exact congrArg (· * φ η) hcomp.symm
  rw [hck]
  have hts_pos : 0 < t + (s : ℝ) := add_pos ht hs
  let ts_nn : ℝ≥0 := ⟨t + (s : ℝ), hts_pos.le⟩
  have hts_nn_pos : 0 < ts_nn := hts_pos
  have hd_cont : Continuous (fun η => SphereZonal.density hn (t + (s : ℝ)) (ξ₀, η)) :=
    (SphereZonal.density hn (t + (s : ℝ))).continuous.comp (continuous_const.prodMk continuous_id)
  have hint_ts : Integrable (fun η => SphereZonal.density hn (t + (s : ℝ)) (ξ₀, η) * φ η)
      (SpherePoisson.μ (d + 1)) :=
    hφ_int.bdd_mul hd_cont.aestronglyMeasurable (.of_forall fun η =>
      (SphereZonal.density hn (t + (s : ℝ))).norm_coe_le_norm (ξ₀, η))
  have hboch_lint : ENNReal.ofReal
      (∫ η, SphereZonal.density hn (t + (s : ℝ)) (ξ₀, η) * φ η ∂SpherePoisson.μ (d + 1)) =
      ∫⁻ η, ENNReal.ofReal (SphereZonal.density hn (t + (s : ℝ)) (ξ₀, η)) * ‖f η‖ₑ
        ∂SpherePoisson.μ (d + 1) := by
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm hint_ts
    have h2 : (∫ η, ‖SphereZonal.density hn (t + (s : ℝ)) (ξ₀, η) * φ η‖ ∂SpherePoisson.μ (d + 1)) =
        ∫ η, SphereZonal.density hn (t + (s : ℝ)) (ξ₀, η) * φ η ∂SpherePoisson.μ (d + 1) :=
      integral_congr_ae (ae_of_all _ fun η => Real.norm_of_nonneg
        (mul_nonneg (SphereZonal.density_nonnegative hd1 hts_nn_pos ξ₀ η) (norm_nonneg _)))
    rw [← h2, h1]
    refine lintegral_congr fun η => ?_
    have hd_nn : 0 ≤ SphereZonal.density hn (t + (s : ℝ)) (ξ₀, η) :=
      SphereZonal.density_nonnegative hd1 hts_nn_pos ξ₀ η
    rw [eNorm_mul, Real.eNorm_eq_ofReal hd_nn, Real.eNorm_eq_ofReal (norm_nonneg _),
      ofReal_norm]
  rw [hboch_lint]
  exact le_iSup₂_of_le (t + (s : ℝ)) hts_pos le_rfl

/-- **Lemma 2.1 (`ambient_gaussian_subordination`, eq. (2.3)):**
For every integer `d ≥ 2` (`n = d + 1 ≥ 3`), every `τ > 0`, every `f ∈ L¹(S^d, σ)`,
and every `ξ₀ ∈ S^d`,
`∫⁻ η, ENNReal.ofReal (ambientProjKernel d τ ξ₀ η) * ‖f η‖ₑ ∂σ ≤ sphericalHeatMaximalAbs hn f ξ₀`. -/
theorem ambient_gaussian_subordination {d : ℕ} (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
    (ξ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
    (∫⁻ η, ENNReal.ofReal (ambientProjKernel d τ ξ₀ η) * ‖f η‖ₑ ∂σ) ≤
      sphericalHeatMaximalAbs (by omega : 2 ≤ d + 1) f ξ₀ := by
  dsimp only
  rw [toSphere_eq_mu (d + 1), sphericalHeatMaximalAbs_eq_mu]
  rw [toSphere_eq_mu (d + 1)] at hf
  have hd1 : 1 ≤ d := by omega
  have hn : 2 ≤ d + 1 := by omega
  let q_cont : SphereExtension.SpaceC d :=
    ⟨fun z => ambientProjKernel d τ ξ₀ z,
      (continuous_ambientProjKernel d hτ).comp (continuous_const.prodMk continuous_id)⟩
  let s_seq (k : ℕ) : ℝ≥0 := ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hs_pos : ∀ k : ℕ, 0 < s_seq k := fun k => by
    change (0 : ℝ) < 1 / ((k : ℝ) + 1); positivity
  let K_seq (k : ℕ) (η : SpherePoisson.S (d + 1)) : ℝ :=
    ∫ z, ambientProjKernel d τ ξ₀ z *
      SphereZonal.density hn (s_seq k : ℝ) (z, η) ∂SpherePoisson.μ (d + 1)
  have hstep := fun k : ℕ =>
    ambient_subordination_smoothed_step hd hτ (hs_pos k) f hf ξ₀
  have hK_lim : ∀ η : SpherePoisson.S (d + 1),
      Tendsto (fun k : ℕ => K_seq k η) atTop (𝓝 (ambientProjKernel d τ ξ₀ η)) := by
    intro η
    have hs_tendsto : Tendsto s_seq atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k => hs_pos k⟩
      rw [← NNReal.tendsto_coe]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
        fun k => by simp only [s_seq, one_div]; rfl
    have hdelta := (SphereZonal.density_delta_initial hd1 η q_cont).comp hs_tendsto
    refine hdelta.congr fun k => ?_
    dsimp [Function.comp, K_seq, q_cont, SphereZonal.row]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have hs_real : (0 : ℝ) < (s_seq k : ℝ) := hs_pos k
    rw [SphereZonal.density_symmetric _ hs_real η z, mul_comm]
  have haemeas_k : ∀ k : ℕ,
      AEMeasurable (fun η => ENNReal.ofReal (K_seq k η) * ‖f η‖ₑ) (SpherePoisson.μ (d + 1)) :=
    fun k => aemeasurable_ofReal_mul_enorm_lam _ (hstep k).1 hf.aestronglyMeasurable
  have hpt_lim : ∀ η, ENNReal.ofReal (ambientProjKernel d τ ξ₀ η) * ‖f η‖ₑ ≤
      liminf (fun k => ENNReal.ofReal (K_seq k η) * ‖f η‖ₑ) atTop := by
    intro η
    have hfin : ‖f η‖ₑ ≠ ⊤ := (eNorm_lt_top).ne
    have h_ofReal_lim : Tendsto (fun k => ENNReal.ofReal (K_seq k η)) atTop
        (𝓝 (ENNReal.ofReal (ambientProjKernel d τ ξ₀ η))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hK_lim η)
    have h_mul_lim : Tendsto (fun k => ENNReal.ofReal (K_seq k η) * ‖f η‖ₑ) atTop
        (𝓝 (ENNReal.ofReal (ambientProjKernel d τ ξ₀ η) * ‖f η‖ₑ)) :=
      ENNReal.Tendsto.mul_const h_ofReal_lim (Or.inr hfin)
    rw [h_mul_lim.liminf_eq]
  calc (∫⁻ η, ENNReal.ofReal (ambientProjKernel d τ ξ₀ η) * ‖f η‖ₑ ∂SpherePoisson.μ (d + 1))
      ≤ ∫⁻ η, liminf (fun k => ENNReal.ofReal (K_seq k η) * ‖f η‖ₑ) atTop
          ∂SpherePoisson.μ (d + 1) := lintegral_mono hpt_lim
    _ ≤ liminf (fun k => ∫⁻ η, ENNReal.ofReal (K_seq k η) * ‖f η‖ₑ ∂SpherePoisson.μ (d + 1))
          atTop := lintegral_liminf_le' haemeas_k
    _ ≤ ⨆ r : ℝ, ⨆ _ : 0 < r,
          ∫⁻ η, ENNReal.ofReal (SphereZonal.density hn r (ξ₀, η)) * ‖f η‖ₑ
            ∂SpherePoisson.μ (d + 1) :=
        liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hstep k).2.2)

end SubordinationSection6

end SphericalMaximal
