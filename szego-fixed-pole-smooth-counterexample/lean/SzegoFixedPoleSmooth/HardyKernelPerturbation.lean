import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import SzegoFixedPoleSmooth.DomainGeometry

/-!
# Torus-Invariant Projection, Holomorphic Disk Evaluation, and Reproducing-Kernel Perturbation

This module formalizes §3 (Theorem 1.2) of the accompanying white paper unconditionally in Lean 4 / Mathlib4:
1. Orthogonal projection pairing `inner ℂ (f : E) (H.starProjection p) = inner ℂ (f : E) p`
   and norm contractivity on closed Hilbert subspaces (`projected_pairing`).
2. Compact torus-fiber `[0, 2π] × [0, 2π]` maximum attainment and `𝕋²`-average comparison
   `‖(2π)⁻² ∫_{0..2π} ∫_{0..2π} F(θ₁, θ₂) dθ₂ dθ₁‖ ≤ ‖F(θ₁*, θ₂*)‖ ≤ sSup ...`
   (`torus_average_le_max`).
3. Holomorphic disk `L²` mean-value inequality (`holomorphic_disk_l2_mean_value`, proved via
   `DiffContOnCl.circleAverage` and `Complex.integral_comp_polarCoord_symm`) and Maximum-Modulus
   compact evaluation bound `∀ z ∈ K, ‖g z‖ ≤ 200 * √(∫ ‖g‖² ∂ν)` (`compact_evaluation_sup_bound`).
4. Exact reproducing-kernel perturbation identity
   `K_ν z w = K_μ z w - ((∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_pos) - (∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_neg))`
   whenever `⟨g, h⟩_ν = ⟨g, h⟩_μ + (∫_K g h̄ dμ_pos - ∫_K g h̄ dμ_neg)` (`reproducing_kernel_perturbation`).
-/

noncomputable section

open Set MeasureTheory Filter Real intervalIntegral Metric
open scoped ComplexConjugate Topology InnerProductSpace

namespace SzegoFixedPoleSmooth

/-! ## 1. Hilbert-Space Orthogonal Projection & Compact Torus-Fiber Supremum -/

/-- Orthogonal projection of an ambient evaluation vector onto a closed Hardy subspace represents
the same linear functional on that subspace (with conjugate pairing and norm contraction). -/
theorem projected_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : Submodule ℂ E) [H.HasOrthogonalProjection] (p : E) (f : H) :
    inner ℂ (f : E) (H.starProjection p) = inner ℂ (f : E) p ∧
    inner ℂ (H.starProjection p : E) (f : E) = inner ℂ p (f : E) ∧
    ‖(H.starProjection p : E)‖ ≤ ‖p‖ := by
  have h := H.sub_starProjection_mem_orthogonal p
  have hz := h (f : E) f.property
  rw [inner_sub_right] at hz
  have h1 : inner ℂ (f : E) (H.starProjection p) = inner ℂ (f : E) p :=
    (sub_eq_zero.mp hz).symm
  have h2 : inner ℂ (H.starProjection p : E) (f : E) = inner ℂ p (f : E) := by
    rw [← inner_conj_symm (H.starProjection p : E) (f : E), h1, inner_conj_symm]
  have hself : inner ℂ (H.starProjection p : E) (H.starProjection p : E) =
      inner ℂ (H.starProjection p : E) p := by
    have hs := h (H.starProjection p) (H.starProjection_apply_mem p)
    rw [inner_sub_right] at hs
    exact (sub_eq_zero.mp hs).symm
  have hcs : ‖(H.starProjection p : E)‖ ^ 2 ≤ ‖(H.starProjection p : E)‖ * ‖p‖ := by
    calc ‖(H.starProjection p : E)‖ ^ 2
      _ = (inner ℂ (H.starProjection p : E) (H.starProjection p : E)).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ ≤ ‖inner ℂ (H.starProjection p : E) (H.starProjection p : E)‖ := Complex.re_le_norm _
      _ = ‖inner ℂ (H.starProjection p : E) p‖ := by rw [hself]
      _ ≤ ‖(H.starProjection p : E)‖ * ‖p‖ := norm_inner_le_norm _ _
  have hnorm_le : ‖(H.starProjection p : E)‖ ≤ ‖p‖ := by
    by_cases h0 : ‖(H.starProjection p : E)‖ = 0
    · linarith [norm_nonneg p]
    · have hpos : 0 < ‖(H.starProjection p : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  exact ⟨h1, h2, hnorm_le⟩

/-- On the compact torus `[0, 2π] × [0, 2π]`, any continuous `ℂ`-valued function `F` attains its
maximum modulus at an explicit pair `(θ₁, θ₂) ∈ [0, 2π] × [0, 2π]`, and that maximum dominates
the modulus of the `(2π)⁻²`-normalized `𝕋²` average. -/
theorem torus_average_le_max {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :
    ∃ p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      (∀ q ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi), ‖F q‖ ≤ ‖F p‖) ∧
      ‖(((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) *
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F (θ₁, θ₂)‖ ≤
        ‖F p‖ ∧
      ‖(((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) *
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F (θ₁, θ₂)‖ ≤
        sSup ((fun q => ‖F q‖) '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) := by
  let S := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hS_ne : S.Nonempty := ⟨(0, 0), ⟨le_rfl, h2pi_pos.le⟩, ⟨le_rfl, h2pi_pos.le⟩⟩
  obtain ⟨p, hpS, hp_max⟩ := hS_comp.exists_isMaxOn hS_ne (continuous_norm.comp_continuousOn hF)
  have hp_le : ∀ q ∈ S, ‖F q‖ ≤ ‖F p‖ := fun q hq => hp_max hq
  have hinner : ∀ θ₁ ∈ uIoc (0 : ℝ) (2 * Real.pi),
      ‖∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F (θ₁, θ₂)‖ ≤ 2 * Real.pi * ‖F p‖ := by
    intro θ₁ hθ₁
    rw [uIoc_of_le h2pi_pos.le] at hθ₁
    have hθ₁_mem : θ₁ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hθ₁.1.le, hθ₁.2⟩
    have hbound : ∀ θ₂ ∈ uIoc (0 : ℝ) (2 * Real.pi), ‖F (θ₁, θ₂)‖ ≤ ‖F p‖ := by
      intro θ₂ hθ₂
      rw [uIoc_of_le h2pi_pos.le] at hθ₂
      exact hp_le (θ₁, θ₂) ⟨hθ₁_mem, ⟨hθ₂.1.le, hθ₂.2⟩⟩
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_pos h2pi_pos] at h1
    linarith
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const hinner
  rw [sub_zero, abs_of_pos h2pi_pos] at houter
  have havg : ‖(((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) *
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F (θ₁, θ₂)‖ ≤
      ‖F p‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos h2pi_pos]
    calc (2 * Real.pi)⁻¹ ^ 2 *
          ‖∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F (θ₁, θ₂)‖
      _ ≤ (2 * Real.pi)⁻¹ ^ 2 * (2 * Real.pi * ‖F p‖ * (2 * Real.pi)) := by gcongr
      _ = ‖F p‖ := by field_simp [h2pi_pos.ne']
  have hbdd_im : BddAbove ((fun q => ‖F q‖) '' S) :=
    (hS_comp.image_of_continuousOn (continuous_norm.comp_continuousOn hF)).bddAbove
  have hle_sup : ‖F p‖ ≤ sSup ((fun q => ‖F q‖) '' S) :=
    le_csSup hbdd_im ⟨p, hpS, rfl⟩
  exact ⟨p, hpS, hp_le, havg, le_trans havg hle_sup⟩

/-! ## 2. Holomorphic Disk `L²` Mean-Value Inequality & Compact `K` Evaluation Bound -/

/-- Branch-free radial retraction onto `closedBall (0 : ℂ) ρ` (`ρ > 0`). -/
private def clampDisk (ρ : ℝ) (w : ℂ) : ℂ :=
  (ρ / max ρ ‖w‖ : ℝ) • w

private lemma continuous_clampDisk {ρ : ℝ} (hρ : 0 < ρ) : Continuous (clampDisk ρ) := by
  unfold clampDisk
  refine (Continuous.div continuous_const (continuous_const.max continuous_norm) ?_).smul continuous_id
  intro w
  exact (lt_of_lt_of_le hρ (le_max_left ρ ‖w‖)).ne'

private lemma clampDisk_mem_closedBall {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    clampDisk ρ w ∈ Metric.closedBall (0 : ℂ) ρ := by
  unfold clampDisk
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
  have hm_pos : 0 < max ρ ‖w‖ := lt_of_lt_of_le hρ (le_max_left ρ ‖w‖)
  rw [abs_of_pos (div_pos hρ hm_pos)]
  rcases le_total ‖w‖ ρ with hle | hge
  · rw [max_eq_left hle, div_self hρ.ne', one_mul]
    exact hle
  · rw [max_eq_right hge, div_mul_cancel₀ ρ (lt_of_lt_of_le hρ hge).ne']

private lemma clampDisk_eq_self {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    clampDisk ρ w = w := by
  unfold clampDisk
  rw [max_eq_left hw, div_self hρ.ne', one_smul]

/-- Holomorphic disk `L²` mean-value inequality in `ℂ`: if `g` is complex differentiable on the
closed disk `closedBall z₀ ρ` (`ρ > 0`), then
`‖g z₀‖ ^ 2 ≤ (1 / (π ρ²)) ∫_{ball z₀ ρ} ‖g z‖² dA(z)`. -/
theorem holomorphic_disk_l2_mean_value {g : ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ ρ)) :
    ‖g z₀‖ ^ 2 ≤ (1 / (Real.pi * ρ ^ 2)) * ∫ z in Metric.ball z₀ ρ, ‖g z‖ ^ 2 := by
  let f : ℂ → ℂ := fun w => g (z₀ + w)
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 ρ) := by
    have hmaps : Set.MapsTo (fun w : ℂ => z₀ + w) (Metric.closedBall 0 ρ)
        (Metric.closedBall z₀ ρ) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa using hw
    exact hg.comp (differentiable_id.const_add z₀).differentiableOn hmaps
  have hf_cont : ContinuousOn f (Metric.closedBall 0 ρ) := hf_diff.continuousOn
  -- Continuous global extension of `‖f ·‖ ^ 2` via `clampDisk ρ`
  let f_ext : ℂ → ℝ := fun w => ‖f (clampDisk ρ w)‖ ^ 2
  have hf_ext_cont : Continuous f_ext :=
    ((hf_cont.comp_continuous (continuous_clampDisk hρ) (clampDisk_mem_closedBall hρ)).norm).pow 2
  -- Circle inequality for every r ∈ (0, ρ)
  have hcircle_sq : ∀ r ∈ Ioo (0 : ℝ) ρ,
      r * ‖f 0‖ ^ 2 ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in Ioo (-Real.pi) Real.pi, r * ‖f (Complex.polarCoord.symm (r, θ))‖ ^ 2 := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hsub : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.closedBall 0 ρ := by
      rw [abs_of_pos hr_pos]
      exact Metric.closedBall_subset_closedBall hr.2.le
    have hdiff_r : DiffContOnCl ℂ f (Metric.ball 0 |r|) := by
      refine ⟨hf_diff.mono (subset_trans Metric.ball_subset_closedBall hsub), ?_⟩
      rw [closure_ball 0 (abs_pos.mpr hr_pos.ne').ne']
      exact hf_cont.mono hsub
    have havg : Real.circleAverage f 0 r = f 0 := hdiff_r.circleAverage
    rw [Real.circleAverage_def, Complex.real_smul] at havg
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hnorm_avg : ‖f 0‖ ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖ := by
      rw [← havg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos h2pi_pos]
      gcongr
      exact intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le
    have hmap_eq : ∀ θ : ℝ, circleMap 0 r θ = Complex.polarCoord.symm (r, θ) := by
      intro θ
      rw [circleMap, zero_add, Complex.polarCoord_symm_apply]
      dsimp only
      rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.exp_mul_I]
    have hper : Function.Periodic (fun θ : ℝ => ‖f (circleMap 0 r θ)‖) (2 * Real.pi) := by
      intro θ
      change ‖f (circleMap 0 r (θ + 2 * Real.pi))‖ = ‖f (circleMap 0 r θ)‖
      rw [periodic_circleMap 0 r θ]
    have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖) =
        ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖ := by
      have hp := hper.intervalIntegral_add_eq (-Real.pi) (0 : ℝ)
      have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
      rw [h1, h2] at hp
      exact hp.symm
    rw [hshift] at hnorm_avg
    have hcont_θ : Continuous (fun θ : ℝ => ‖f (circleMap 0 r θ)‖) := by
      apply continuous_norm.comp
      apply hf_cont.comp_continuous (continuous_circleMap 0 r)
      intro θ
      rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hr_pos]
      exact hr.2.le
    have hcont_θ2 : Continuous (fun θ : ℝ => ‖f (circleMap 0 r θ)‖ ^ 2) := hcont_θ.pow 2
    have hint_quad : (∫ θ in (-Real.pi)..Real.pi, 2 * ‖f 0‖ * ‖f (circleMap 0 r θ)‖) ≤
        ∫ θ in (-Real.pi)..Real.pi, (‖f 0‖ ^ 2 + ‖f (circleMap 0 r θ)‖ ^ 2) := by
      apply integral_mono_on (by linarith [Real.pi_pos])
        ((continuous_const.mul hcont_θ).intervalIntegrable _ _)
        ((continuous_const.add hcont_θ2).intervalIntegrable _ _)
      intro θ _
      dsimp only [Pi.add_apply, Pi.mul_apply]
      nlinarith [sq_nonneg (‖f (circleMap 0 r θ)‖ - ‖f 0‖)]
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          (hcont_θ2.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul] at hint_quad
    have hsub_pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hsub_pi] at hint_quad
    have hstep1 : 2 * ‖f 0‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * (2 * ‖f 0‖ * ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖) := by
      have hm := mul_le_mul_of_nonneg_left hnorm_avg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (f 0)))
      calc 2 * ‖f 0‖ ^ 2 = 2 * ‖f 0‖ * ‖f 0‖ := by ring
        _ ≤ 2 * ‖f 0‖ * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖) := hm
        _ = (2 * Real.pi)⁻¹ * (2 * ‖f 0‖ * ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖) := by ring
    have hstep2 : (2 * Real.pi)⁻¹ * (2 * ‖f 0‖ * ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖) ≤
        ‖f 0‖ ^ 2 + (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖ ^ 2 := by
      calc (2 * Real.pi)⁻¹ * (2 * ‖f 0‖ * ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖)
        _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ‖f 0‖ ^ 2 +
              ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖ ^ 2) := by gcongr
        _ = ‖f 0‖ ^ 2 + (2 * Real.pi)⁻¹ *
              ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖ ^ 2 := by
            field_simp [h2pi_pos.ne']
    have hstep3 : ‖f 0‖ ^ 2 ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖ ^ 2 := by linarith
    have hstep4 := mul_le_mul_of_nonneg_left hstep3 hr_pos.le
    have htheta_ioo : (∫ θ in (-Real.pi)..Real.pi, r * ‖f (Complex.polarCoord.symm (r, θ))‖ ^ 2) =
        ∫ θ in Ioo (-Real.pi) Real.pi, r * ‖f (Complex.polarCoord.symm (r, θ))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          integral_Ioc_eq_integral_Ioo]
    calc r * ‖f 0‖ ^ 2
      _ ≤ r * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖ ^ 2) := hstep4
      _ = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, r * ‖f (Complex.polarCoord.symm (r, θ))‖ ^ 2 := by
        simp_rw [← hmap_eq, intervalIntegral.integral_const_mul]
        ring
      _ = (2 * Real.pi)⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi,
            r * ‖f (Complex.polarCoord.symm (r, θ))‖ ^ 2 := by rw [htheta_ioo]
  -- Polar change of variables on ball 0 ρ using f_ext indicator
  let F_ind : ℂ → ℝ := (Metric.ball (0 : ℂ) ρ).indicator f_ext
  have hF_ind_meas : Measurable F_ind := hf_ext_cont.measurable.indicator measurableSet_ball
  have hf_ball_int : IntegrableOn f_ext (Metric.ball (0 : ℂ) ρ) volume :=
    (hf_ext_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      Metric.ball_subset_closedBall
  have hF_ind_int : Integrable F_ind volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hf_ball_int
  have hpolar_eq : (∫ p in polarCoord.target, p.1 * F_ind (Complex.polarCoord.symm p)) =
      ∫ w in Metric.ball (0 : ℂ) ρ, ‖f w‖ ^ 2 := by
    have hp := Complex.integral_comp_polarCoord_symm F_ind
    simp only [smul_eq_mul] at hp
    rw [hp, MeasureTheory.integral_indicator measurableSet_ball]
    refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    simp [f_ext, clampDisk_eq_self hρ hw.le]
  have hpolar_int : IntegrableOn (fun p : ℝ × ℝ => p.1 * F_ind (Complex.polarCoord.symm p))
      polarCoord.target volume := by
    have hli : ∫⁻ p in polarCoord.target,
        ‖p.1 * F_ind (Complex.polarCoord.symm p)‖₊ < ⊤ := by
      have hlp := Complex.lintegral_comp_polarCoord_symm (fun w => (‖F_ind w‖₊ : ENNReal))
      have heq_ae : ∀ p ∈ polarCoord.target,
          (‖p.1 * F_ind (Complex.polarCoord.symm p)‖₊ : ENNReal) =
            ENNReal.ofReal p.1 • (‖F_ind (Complex.polarCoord.symm p)‖₊ : ENNReal) := by
        intro p hp
        have hp1 : 0 ≤ p.1 := le_of_lt hp.1
        simp only [smul_eq_mul, nnNorm_mul, ENNReal.coe_mul, Real.nnNorm_of_nonneg hp1,
          ENNReal.ofReal_eq_coe_nnreal hp1]
      rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet heq_ae, hlp]
      exact hF_ind_int.2
    have haesm : AEStronglyMeasurable
        (fun p : ℝ × ℝ => p.1 * F_ind (Complex.polarCoord.symm p))
        (volume.restrict polarCoord.target) :=
      (measurable_fst.mul (hF_ind_meas.comp
        (Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm).measurable)).aestronglyMeasurable
    exact ⟨haesm, hli⟩
  have hsub_rect : Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    rw [polarCoord_target]
    exact ⟨hr.1, hθ⟩
  have hrect_le : (∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * F_ind (Complex.polarCoord.symm p)) ≤
      ∫ p in polarCoord.target, p.1 * F_ind (Complex.polarCoord.symm p) := by
    apply setIntegral_mono_set hpolar_int ?_ (Eventually.of_forall hsub_rect)
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    exact mul_nonneg (le_of_lt hp.1) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hrect_int : Integrable (fun p : ℝ × ℝ => p.1 * F_ind (Complex.polarCoord.symm p))
      ((volume.restrict (Ioo (0 : ℝ) ρ)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact hpolar_int.mono_set hsub_rect
  have hfub : (∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * F_ind (Complex.polarCoord.symm p)) =
      ∫ r in Ioo (0 : ℝ) ρ, ∫ θ in Ioo (-Real.pi) Real.pi,
        r * F_ind (Complex.polarCoord.symm (r, θ)) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        ← Measure.prod_restrict, integral_prod _ hrect_int]
  have hslice_eq : ∀ r ∈ Ioo (0 : ℝ) ρ,
      (∫ θ in Ioo (-Real.pi) Real.pi, r * F_ind (Complex.polarCoord.symm (r, θ))) =
        ∫ θ in Ioo (-Real.pi) Real.pi, r * ‖f (Complex.polarCoord.symm (r, θ))‖ ^ 2 := by
    intro r hr
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr.1]
      exact hr.2
    have hnorm_le : ‖Complex.polarCoord.symm (r, θ)‖ ≤ ρ := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1]
      exact hr.2.le
    change r * F_ind (Complex.polarCoord.symm (r, θ)) = r * ‖f (Complex.polarCoord.symm (r, θ))‖ ^ 2
    have h1 : F_ind (Complex.polarCoord.symm (r, θ)) = f_ext (Complex.polarCoord.symm (r, θ)) :=
      Set.indicator_of_mem hmem f_ext
    rw [h1]
    dsimp only [f_ext]
    rw [clampDisk_eq_self hρ hnorm_le]
  -- Integrate hcircle_sq over r ∈ Ioo 0 ρ
  have hint_lhs : IntegrableOn (fun r : ℝ => r * ‖f 0‖ ^ 2) (Ioo 0 ρ) volume :=
    ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_rhs_F : IntegrableOn
      (fun r : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in Ioo (-Real.pi) Real.pi, r * F_ind (Complex.polarCoord.symm (r, θ)))
      (Ioo 0 ρ) volume :=
    hrect_int.integral_prod_left.const_mul (2 * Real.pi)⁻¹
  have hint_mono : (∫ r in Ioo (0 : ℝ) ρ, r * ‖f 0‖ ^ 2) ≤
      ∫ r in Ioo (0 : ℝ) ρ, (2 * Real.pi)⁻¹ *
        ∫ θ in Ioo (-Real.pi) Real.pi, r * F_ind (Complex.polarCoord.symm (r, θ)) := by
    apply setIntegral_mono_on hint_lhs hint_rhs_F measurableSet_Ioo
    intro r hr
    rw [hslice_eq r hr]
    exact hcircle_sq r hr
  have hlhs_eval : (∫ r in Ioo (0 : ℝ) ρ, r * ‖f 0‖ ^ 2) = (ρ ^ 2 / 2) * ‖f 0‖ ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le]
    have hftc : (∫ r in (0 : ℝ)..ρ, r * ‖f 0‖ ^ 2) =
        (ρ ^ 2 / 2 * ‖f 0‖ ^ 2) - (0 ^ 2 / 2 * ‖f 0‖ ^ 2) := by
      apply integral_eq_sub_of_hasDerivAt (f := fun r => r ^ 2 / 2 * ‖f 0‖ ^ 2)
      · intro r _
        have hd : HasDerivAt (fun t : ℝ => t ^ 2 / 2) r r := by
          convert ((hasDerivAt_id' r).fun_pow 2).div_const 2 using 1; push_cast; ring
        exact hd.mul_const (‖f 0‖ ^ 2)
      · exact (continuous_id.mul continuous_const).intervalIntegrable 0 ρ
    linarith
  rw [hlhs_eval, MeasureTheory.integral_const_mul, ← hfub] at hint_mono
  have hball_shift : (∫ w in Metric.ball (0 : ℂ) ρ, ‖f w‖ ^ 2) =
      ∫ z in Metric.ball z₀ ρ, ‖g z‖ ^ 2 := by
    let G_ind : ℂ → ℝ := (Metric.ball z₀ ρ).indicator (fun z => ‖g z‖ ^ 2)
    have htrans := integral_add_left_eq_self (μ := volume) G_ind z₀
    have hcongr : (fun w : ℂ => G_ind (z₀ + w)) =
        (Metric.ball (0 : ℂ) ρ).indicator (fun w => ‖f w‖ ^ 2) := by
      ext w
      by_cases hw : w ∈ Metric.ball (0 : ℂ) ρ
      · have hz : z₀ + w ∈ Metric.ball z₀ ρ := by
          rw [Metric.mem_ball, dist_zero_right] at hw
          rw [Metric.mem_ball, dist_eq_norm]
          simpa using hw
        simp [G_ind, Set.indicator_of_mem hw, Set.indicator_of_mem hz, f]
      · have hz : z₀ + w ∉ Metric.ball z₀ ρ := by
          intro hzw
          apply hw
          rw [Metric.mem_ball, dist_eq_norm] at hzw
          rw [Metric.mem_ball, dist_zero_right]
          simpa using hzw
        simp [G_ind, Set.indicator_of_notMem hw, Set.indicator_of_notMem hz]
    rw [← MeasureTheory.integral_indicator measurableSet_ball, ← hcongr, htrans,
        MeasureTheory.integral_indicator measurableSet_ball]
  have hf0_eq : f 0 = g z₀ := by simp [f]
  rw [hf0_eq] at hint_mono
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hcomb : (ρ ^ 2 / 2) * ‖g z₀‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ z in Metric.ball z₀ ρ, ‖g z‖ ^ 2 := by
    calc (ρ ^ 2 / 2) * ‖g z₀‖ ^ 2
      _ ≤ (2 * Real.pi)⁻¹ * ∫ p in Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi,
            p.1 * F_ind (Complex.polarCoord.symm p) := hint_mono
      _ ≤ (2 * Real.pi)⁻¹ * ∫ p in polarCoord.target,
            p.1 * F_ind (Complex.polarCoord.symm p) := by gcongr
      _ = (2 * Real.pi)⁻¹ * ∫ z in Metric.ball z₀ ρ, ‖g z‖ ^ 2 := by
        rw [hpolar_eq, hball_shift]
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ρ))
  calc ‖g z₀‖ ^ 2
    _ = (2 / ρ ^ 2) * ((ρ ^ 2 / 2) * ‖g z₀‖ ^ 2) := by field_simp [hρ.ne']
    _ ≤ (2 / ρ ^ 2) * ((2 * Real.pi)⁻¹ * ∫ z in Metric.ball z₀ ρ, ‖g z‖ ^ 2) := hmul
    _ = (1 / (Real.pi * ρ ^ 2)) * ∫ z in Metric.ball z₀ ρ, ‖g z‖ ^ 2 := by
      field_simp [hρ.ne', hpi_pos.ne']

/-- Compact evaluation bound on `K ⋐ G`: for any `g` complex differentiable on `G = U₁ ∪ U₂` and
any Borel measure `ν` on `ℂ` with `‖g‖²` integrable and dominating Lebesgue area on `G \ K`
(`∀ B ⊆ G \ K, MeasurableSet B → (∫ z in B, ‖g z‖² dA) ≤ ∫ z, ‖g z‖² ∂ν`),
every `z ∈ K` satisfies `‖g z‖ ≤ 200 * √(∫ ξ, ‖g ξ‖² ∂ν)`. -/
theorem compact_evaluation_sup_bound {g : ℂ → ℂ} {ν : Measure ℂ}
    (hg : DifferentiableOn ℂ g lensUnionG)
    (hdom : ∀ B : Set ℂ, B ⊆ lensUnionG \ perturbationK → MeasurableSet B →
      (∫ z in B, ‖g z‖ ^ 2) ≤ ∫ ξ, ‖g ξ‖ ^ 2 ∂ν) :
    ∀ z ∈ perturbationK, ‖g z‖ ≤ 200 * Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2 ∂ν) := by
  obtain ⟨_, hKV, hVG, hopenV, hbddV, _, _, hfr_disks⟩ := isCompact_perturbationK_and_subset_V
  have hc_min : Continuous (fun z : ℂ => min ‖z - c1Center‖ ‖z - c2Center‖) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).min
      (continuous_norm.comp (continuous_id.sub continuous_const))
  have hcl_sub_G : closure domainV ⊆ lensUnionG := by
    have hcl_le : closure domainV ⊆ {z : ℂ | min ‖z - c1Center‖ ‖z - c2Center‖ ≤ 985 / 1000} :=
      closure_minimal (fun z (hz : min ‖z - c1Center‖ ‖z - c2Center‖ < 985 / 1000) => le_of_lt hz)
        (isClosed_le hc_min continuous_const)
    intro z hz
    have hle : min ‖z - c1Center‖ ‖z - c2Center‖ ≤ 985 / 1000 := hcl_le hz
    rcases min_le_iff.mp hle with h1 | h2
    · left; rw [diskU1, Metric.mem_ball, dist_eq_norm]; linarith
    · right; rw [diskU2, Metric.mem_ball, dist_eq_norm]; linarith
  have hdiff_cl : DiffContOnCl ℂ g domainV :=
    ⟨hg.mono hVG, (hg.mono hcl_sub_G).continuousOn⟩
  have hI_nn : 0 ≤ ∫ ξ, ‖g ξ‖ ^ 2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
  have hfr_bound : ∀ ζ ∈ frontier domainV, ‖g ζ‖ ≤ 200 * Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2 ∂ν) := by
    intro ζ hζ
    have hdisk_sub : Metric.closedBall ζ (1 / 200) ⊆ lensUnionG \ perturbationK := by
      rcases hfr_disks ζ hζ with hd1 | hd2
      · exact fun w hw => ⟨subset_union_left (hd1 hw).1, (hd1 hw).2⟩
      · exact fun w hw => ⟨subset_union_right (hd2 hw).1, (hd2 hw).2⟩
    have hball_sub : Metric.ball ζ (1 / 200) ⊆ lensUnionG \ perturbationK :=
      subset_trans Metric.ball_subset_closedBall hdisk_sub
    have hdiff_disk : DifferentiableOn ℂ g (Metric.closedBall ζ (1 / 200)) :=
      hg.mono (subset_trans hdisk_sub Set.sdiff_subset)
    have hmvi := holomorphic_disk_l2_mean_value (by norm_num : (0 : ℝ) < 1 / 200) hdiff_disk
    have hdom_ball := hdom (Metric.ball ζ (1 / 200)) hball_sub measurableSet_ball
    have hpi_gt1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have hcoef_le : 1 / (Real.pi * (1 / 200 : ℝ) ^ 2) ≤ 200 ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hball_nn : 0 ≤ ∫ z in Metric.ball ζ (1 / 200), ‖g z‖ ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hsq_le : ‖g ζ‖ ^ 2 ≤ (200 * Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2 ∂ν)) ^ 2 := by
      calc ‖g ζ‖ ^ 2
        _ ≤ (1 / (Real.pi * (1 / 200 : ℝ) ^ 2)) * ∫ z in Metric.ball ζ (1 / 200), ‖g z‖ ^ 2 := hmvi
        _ ≤ (200 ^ 2) * ∫ ξ, ‖g ξ‖ ^ 2 ∂ν := mul_le_mul hcoef_le hdom_ball hball_nn (by norm_num)
        _ = (200 * Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2 ∂ν)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hI_nn]
    have hrhs_nn : 0 ≤ 200 * Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2 ∂ν) := by positivity
    nlinarith [norm_nonneg (g ζ)]
  intro z hzK
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hbddV hdiff_cl hfr_bound
    (subset_closure (hKV hzK))

/-! ## 3. Exact Reproducing-Kernel Perturbation Identity -/

/-- Exact reproducing-kernel perturbation identity (Theorem 1.2(c)):
Given two reproducing kernels `K_μ, K_ν` for measures `μ, ν` whose inner products differ by a
signed measure `(μ_pos, μ_neg)` supported on `K`:
1. Hermitian symmetry `K_μ z w = conj (K_μ w z)` holds automatically from self-reproducing;
2. `K_ν z w = K_μ z w - ((∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_pos) - (∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_neg))`. -/
theorem reproducing_kernel_perturbation {α : Type*} [MeasurableSpace α]
    {μ ν μ_pos μ_neg : Measure α} {K : Set α}
    {K_μ K_ν : α → α → ℂ} (z w : α)
    (hHerm_μ : ∀ ξ : α, conj (K_μ ξ z) = K_μ z ξ)
    (hrep_μ : (∫ ξ, K_ν ξ w * conj (K_μ ξ z) ∂μ) = K_ν z w)
    (hrep_ν : (∫ ξ, K_μ ξ z * conj (K_ν ξ w) ∂ν) = K_μ w z)
    (hHerm_zw : conj (K_μ w z) = K_μ z w)
    (hsplit : (∫ ξ, K_ν ξ w * conj (K_μ ξ z) ∂ν) =
      (∫ ξ, K_ν ξ w * conj (K_μ ξ z) ∂μ) +
        ((∫ ξ in K, K_ν ξ w * conj (K_μ ξ z) ∂μ_pos) -
         (∫ ξ in K, K_ν ξ w * conj (K_μ ξ z) ∂μ_neg))) :
    K_ν z w = K_μ z w -
      ((∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_pos) -
       (∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_neg)) := by
  -- Conjugate hrep_ν: ∫ K_ν(ξ, w) * conj(K_μ(ξ, z)) ∂ν = conj(K_μ(w, z)) = K_μ(z, w)
  have hν_lhs : (∫ ξ, K_ν ξ w * conj (K_μ ξ z) ∂ν) = K_μ z w := by
    have hconj : (∫ ξ, K_ν ξ w * conj (K_μ ξ z) ∂ν) =
        conj (∫ ξ, K_μ ξ z * conj (K_ν ξ w) ∂ν) := by
      rw [← integral_conj]
      congr 1; ext ξ
      simp [mul_comm]
    rw [hconj, hrep_ν, hHerm_zw]
  have hpos_eq : (∫ ξ in K, K_ν ξ w * conj (K_μ ξ z) ∂μ_pos) =
      ∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_pos := by
    congr 1; ext ξ; rw [hHerm_μ ξ, mul_comm]
  have hneg_eq : (∫ ξ in K, K_ν ξ w * conj (K_μ ξ z) ∂μ_neg) =
      ∫ ξ in K, K_μ z ξ * K_ν ξ w ∂μ_neg := by
    congr 1; ext ξ; rw [hHerm_μ ξ, mul_comm]
  rw [hν_lhs, hrep_μ, hpos_eq, hneg_eq] at hsplit
  linear_combination -hsplit

/-- Automatic Hermitian symmetry `conj (K_μ w z) = K_μ z w` from self-reproducing
`∀ a b, ∫ ξ, K_μ ξ a * conj (K_μ ξ b) ∂μ = K_μ b a`. -/
lemma reproducing_hermitian_symm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K_μ : α → α → ℂ} (hself : ∀ a b : α, (∫ ξ, K_μ ξ a * conj (K_μ ξ b) ∂μ) = K_μ b a)
    (z w : α) :
    conj (K_μ w z) = K_μ z w := by
  rw [← hself z w, ← integral_conj]
  have heq : (fun ξ => conj (K_μ ξ z * conj (K_μ ξ w))) =
      fun ξ => K_μ ξ w * conj (K_μ ξ z) := by
    ext ξ; simp [mul_comm]
  rw [heq, hself w z]

end SzegoFixedPoleSmooth
