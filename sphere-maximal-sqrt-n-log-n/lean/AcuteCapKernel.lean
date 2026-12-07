/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Ambient-Gaussian Radial-Projection Kernel `q_τ`, Lemma 2.2, and Cap Area Bounds

Formalizes polar mass conservation, `Lemma 2.2`, and acute/obtuse spherical-cap surface-area bounds:

* `ambientProjKernel d τ ξ η`: the radial projection kernel `q_τ(ξ, η)` on `S^d ⊂ ℝ^{d+1}`:
  `∫_{r > 0} (4πτ)^{-(d+1)/2} exp(-‖r • η - ξ‖² / (4τ)) r^d dr`.
* `integral_polar_sphere`: general spherical polar-coordinate decomposition on `ℝ^{d+1}`
  (`∫_{ℝ^{d+1}} G(z) dz = ∫_{S^d} (∫_{r > 0} G(r • η) r^d dr) dσ(η)`).
* `q_tau_integral_eq_one`: `∫_{S^d} q_τ(ξ, η) dσ(η) = 1` for every `d : ℕ`, `τ > 0`, `ξ ∈ S^d`.
* `acute_cap_q_tau_lower` (**Lemma 2.2**): for `d ≥ 1` (in particular `d ≥ 2`),
  `θ ∈ (0, π/2)`, `τ_θ = tan² θ / (2 d)`, and `η ∈ C(ξ, θ)`,
  `q_{τ_θ}(ξ, η) ≥ (1 / (2 √(1 + sin² θ))) · (d / (2 π e))^{d/2} · (sin θ)^{-d}`.
* `acute_cap_area_lower`: for `d ≥ 1` and `θ ∈ (0, π/2]`,
  `σ(C(ξ, θ)) ≥ (σ(S^{d-1}) / d) · (sin θ)^d`.
* `obtuse_cap_area_lower`: for `n ≥ 2` and `√2 ≤ r ≤ 2` (`π/2 ≤ θ ≤ π`),
  `σ(S(ξ, r)) ≥ (1 / 2) · σ(S^{n-1})`.
-/
import AngularCaps
import SphereSymmetry
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set MeasureTheory Metric Real Filter
open scoped Topology InnerProductSpace ENNReal
open CapCoordinates ConeSurface SphericalCapBounds

namespace SphericalMaximal

/-! ## 1. Ambient-Gaussian Radial-Projection Kernel `q_τ` -/

/-- The integrand of the ambient-Gaussian radial-projection kernel `q_τ(ξ, η)` on `S^d ⊂ ℝ^{d+1}`. -/
def ambientProjIntegrand (d : ℕ) (τ : ℝ)
    (ξ η : sphere (0 : E (d + 1)) 1) (r : ℝ) : ℝ :=
  (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
    rexp (-‖r • (η : E (d + 1)) - (ξ : E (d + 1))‖ ^ 2 / (4 * τ)) * r ^ d

/-- The ambient-Gaussian radial-projection kernel `q_τ(ξ, η)` on `S^d ⊂ ℝ^{d+1}`. -/
def ambientProjKernel (d : ℕ) (τ : ℝ) (ξ η : sphere (0 : E (d + 1)) 1) : ℝ :=
  ∫ r in Ioi (0 : ℝ), ambientProjIntegrand d τ ξ η r

theorem norm_smul_sub_unit_sq {n : ℕ} (ξ η : sphere (0 : E n) 1) (r : ℝ) :
    ‖r • (η : E n) - (ξ : E n)‖ ^ 2 = r ^ 2 + 1 - 2 * r * ⟪(ξ : E n), (η : E n)⟫_ℝ := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    unit_norm η, unit_norm ξ, real_inner_smul_left, real_inner_comm]
  ring

theorem ambientProjKernel_onSphere (d : ℕ) (τ : ℝ)
    (L : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1)) (ξ η : sphere (0 : E (d + 1)) 1) :
    ambientProjKernel d τ (HallPoisson.onSphere L ξ) (HallPoisson.onSphere L η) =
      ambientProjKernel d τ ξ η := by
  unfold ambientProjKernel ambientProjIntegrand
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have hnorm : ‖r • ((HallPoisson.onSphere L η : sphere (0 : E (d + 1)) 1) : E (d + 1)) -
        ((HallPoisson.onSphere L ξ : sphere (0 : E (d + 1)) 1) : E (d + 1))‖ =
      ‖r • (η : E (d + 1)) - (ξ : E (d + 1))‖ := by
    change ‖r • L η - L ξ‖ = ‖r • (η : E (d + 1)) - (ξ : E (d + 1))‖
    rw [← L.map_smul, ← L.map_sub, L.norm_map]
  rw [hnorm]

theorem ambientProjKernel_symm (d : ℕ) (τ : ℝ) (ξ η : sphere (0 : E (d + 1)) 1) :
    ambientProjKernel d τ ξ η = ambientProjKernel d τ η ξ := by
  unfold ambientProjKernel ambientProjIntegrand
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [norm_smul_sub_unit_sq ξ η r, norm_smul_sub_unit_sq η ξ r, real_inner_comm]

theorem ambientProjIntegrand_nonneg (d : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ξ η : sphere (0 : E (d + 1)) 1) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ambientProjIntegrand d τ ξ η r := by
  unfold ambientProjIntegrand
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
    (pow_nonneg hr d)

theorem ambientProjKernel_nonneg (d : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ξ η : sphere (0 : E (d + 1)) 1) :
    0 ≤ ambientProjKernel d τ ξ η := by
  unfold ambientProjKernel
  refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
  exact ambientProjIntegrand_nonneg d hτ ξ η (mem_Ioi.mp hr).le

/-- Uniform radial majorant for `ambientProjIntegrand` on `(0, ∞)` independent of `(ξ, η)`. -/
theorem ambientProjIntegrand_le_bound (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (ξ η : sphere (0 : E (d + 1)) 1) {r : ℝ} (hr : 0 ≤ r) :
    ambientProjIntegrand d τ ξ η r ≤
      (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (3 / (4 * τ)) *
        (r ^ d * rexp (-((1 / (2 * τ)) * r))) := by
  unfold ambientProjIntegrand
  have hinner : ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ ≤ 1 := by
    calc ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ
        ≤ ‖(ξ : E (d + 1))‖ * ‖(η : E (d + 1))‖ := real_inner_le_norm _ _
      _ = 1 := by rw [unit_norm, unit_norm, mul_one]
  have hsq : 2 * r - 3 ≤ ‖r • (η : E (d + 1)) - (ξ : E (d + 1))‖ ^ 2 := by
    rw [norm_smul_sub_unit_sq]
    nlinarith [sq_nonneg (r - 2)]
  have hexp : rexp (-‖r • (η : E (d + 1)) - (ξ : E (d + 1))‖ ^ 2 / (4 * τ))
      ≤ rexp (3 / (4 * τ)) * rexp (-((1 / (2 * τ)) * r)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiv : -(‖r • (η : E (d + 1)) - (ξ : E (d + 1))‖ ^ 2) / (4 * τ)
        ≤ -(2 * r - 3) / (4 * τ) :=
      div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have heq : -(2 * r - 3) / (4 * τ) = 3 / (4 * τ) + -((1 / (2 * τ)) * r) := by
      field_simp [hτ.ne']
      ring
    linarith
  calc (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
        rexp (-‖r • (η : E (d + 1)) - (ξ : E (d + 1))‖ ^ 2 / (4 * τ)) * r ^ d
      ≤ (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
        (rexp (3 / (4 * τ)) * rexp (-((1 / (2 * τ)) * r))) * r ^ d := by
        gcongr
    _ = (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (3 / (4 * τ)) *
        (r ^ d * rexp (-((1 / (2 * τ)) * r))) := by ring

theorem ambientProjBound_integrableOn (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun r : ℝ =>
      (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * rexp (3 / (4 * τ)) *
        (r ^ d * rexp (-((1 / (2 * τ)) * r)))) (Ioi 0) volume := by
  apply Integrable.const_mul
  have ha : 0 < (d : ℝ) + 1 := by positivity
  have hb : 0 < 1 / (2 * τ) := by positivity
  have hG : IntegrableOn (fun t : ℝ => rexp (-t) * t ^ (((d : ℝ) + 1) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent ha
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ => rexp (-t) * t ^ (((d : ℝ) + 1) - 1)) 0 hb).mpr
    (by simpa using hG)
  have hscaled : IntegrableOn (fun r : ℝ =>
      (((1 / (2 * τ)) ^ d)⁻¹) *
        (rexp (-(1 / (2 * τ) * r)) * (1 / (2 * τ) * r) ^ (((d : ℝ) + 1) - 1))) (Ioi 0) volume :=
    hcomp.const_mul (((1 / (2 * τ)) ^ d)⁻¹)
  refine hscaled.congr_fun ?_ measurableSet_Ioi
  intro r _
  simp only [add_sub_cancel_right, Real.rpow_natCast, mul_pow]
  have hb_ne : (1 / (2 * τ)) ^ d ≠ 0 := pow_ne_zero d hb.ne'
  field_simp [hb_ne]

theorem ambientProjIntegrand_integrableOn (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (ξ η : sphere (0 : E (d + 1)) 1) :
    IntegrableOn (ambientProjIntegrand d τ ξ η) (Ioi 0) volume := by
  refine (ambientProjBound_integrableOn d hτ).mono' ?_ ?_
  · unfold ambientProjIntegrand
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (ambientProjIntegrand_nonneg d hτ.le ξ η (mem_Ioi.mp hr).le)]
    exact ambientProjIntegrand_le_bound d hτ ξ η (mem_Ioi.mp hr).le

/-- Joint continuity of `(ξ, η) ↦ q_τ(ξ, η)` on `S^d × S^d`. -/
theorem continuous_ambientProjKernel (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : sphere (0 : E (d + 1)) 1 × sphere (0 : E (d + 1)) 1 =>
      ambientProjKernel d τ p.1 p.2) := by
  unfold ambientProjKernel
  refine MeasureTheory.continuous_of_dominated ?_ ?_ (ambientProjBound_integrableOn d hτ) ?_
  · intro p
    unfold ambientProjIntegrand
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · intro p
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (ambientProjIntegrand_nonneg d hτ.le p.1 p.2 (mem_Ioi.mp hr).le)]
    exact ambientProjIntegrand_le_bound d hτ p.1 p.2 (mem_Ioi.mp hr).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    unfold ambientProjIntegrand
    fun_prop

/-! ## 2. Polar Coordinate Decomposition and Mass Conservation `∫_{S^d} q_τ = 1` -/

/-- General spherical polar-coordinate integration formula on `E (d + 1) = ℝ^{d+1}`:
`∫ z : ℝ^{d+1}, G(z) dz = ∫_{S^d} (∫_{r > 0} G(r • η) r^d dr) dσ(η)`. -/
theorem integral_polar_sphere (d : ℕ) {G : E (d + 1) → ℝ} (hG : Integrable G volume) :
    (∫ z : E (d + 1), G z) =
      ∫ η : sphere (0 : E (d + 1)) 1,
        (∫ r in Ioi (0 : ℝ), G (r • (η : E (d + 1))) * r ^ d) ∂ClosedCaps.sigma (d + 1) := by
  have : Nontrivial (E (d + 1)) := ⟨0, (CapCoordinates.pole d : E (d + 1)), fun h => by
    have hnorm := unit_norm (CapCoordinates.pole d)
    rw [← h, norm_zero] at hnorm
    norm_num at hnorm⟩
  have hdim : Module.finrank ℝ (E (d + 1)) - 1 = d := by
    rw [finrank_euclideanSpace_fin]; omega
  let Φ := homeomorphUnitSphereProd (E (d + 1))
  have hmp : MeasurePreserving Φ
      ((volume : Measure (E (d + 1))).comap
        (Subtype.val : ({(0 : E (d + 1))}ᶜ : Set (E (d + 1))) → E (d + 1)))
      ((ClosedCaps.sigma (d + 1)).prod (Measure.volumeIoiPow d)) := by
    simpa [ClosedCaps.sigma, hdim] using
      (volume : Measure (E (d + 1))).measurePreserving_homeomorphUnitSphereProd
  let H : sphere (0 : E (d + 1)) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p => G (p.2.1 • (p.1 : E (d + 1)))
  have hcomp_pt : ∀ x : ({(0 : E (d + 1))}ᶜ : Set (E (d + 1))), H (Φ x) = G x.1 := by
    intro x
    change G ((Φ x).2.1 • ((Φ x).1 : E (d + 1))) = G x.1
    have hsymm : (Φ.symm (Φ x)).1 = (Φ x).2.1 • ((Φ x).1 : E (d + 1)) :=
      homeomorphUnitSphereProd_symm_apply_coe (E (d + 1)) (Φ x)
    rw [← hsymm, Homeomorph.symm_apply_apply]
  have hcomp_eq : (H ∘ Φ) = (G ∘ Subtype.val) := funext hcomp_pt
  have hInt_comap : Integrable (G ∘ (Subtype.val : ({(0 : E (d + 1))}ᶜ : Set (E (d + 1))) → E (d + 1)))
      ((volume : Measure (E (d + 1))).comap Subtype.val) := by
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl,
      IntegrableOn, restrict_compl_singleton]
    exact hG
  have hInt_prod : Integrable H ((ClosedCaps.sigma (d + 1)).prod (Measure.volumeIoiPow d)) := by
    refine (hmp.integrable_comp_emb Φ.measurableEmbedding).mp ?_
    rwa [hcomp_eq]
  calc (∫ z : E (d + 1), G z)
      = ∫ x : ({(0 : E (d + 1))}ᶜ : Set (E (d + 1))), G x.1
          ∂((volume : Measure (E (d + 1))).comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl G,
          restrict_compl_singleton]
    _ = ∫ p, H p ∂((ClosedCaps.sigma (d + 1)).prod (Measure.volumeIoiPow d)) := by
        rw [← hmp.integral_comp Φ.measurableEmbedding H]
        simp_rw [hcomp_pt]
    _ = ∫ η : sphere (0 : E (d + 1)) 1,
          (∫ r : Ioi (0 : ℝ), H (η, r) ∂Measure.volumeIoiPow d)
          ∂ClosedCaps.sigma (d + 1) := integral_prod H hInt_prod
    _ = ∫ η : sphere (0 : E (d + 1)) 1,
          (∫ r in Ioi (0 : ℝ), G (r • (η : E (d + 1))) * r ^ d)
          ∂ClosedCaps.sigma (d + 1) := by
        refine integral_congr_ae (ae_of_all _ fun η => ?_)
        dsimp only
        rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
          (by measurability) (.of_forall fun _ => ENNReal.ofReal_lt_top),
          integral_subtype_comap measurableSet_Ioi
            (fun r : ℝ => ENNReal.toReal (ENNReal.ofReal (r ^ d)) • G (r • (η : E (d + 1))))]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [ENNReal.toReal_ofReal (pow_nonneg (mem_Ioi.mp hr).le d), smul_eq_mul, mul_comm]

/-- Ambient Gaussian normalization on `ℝ^n`:
`∫ z : ℝ^n, (4πτ)^{-n/2} exp(-‖z - w‖² / (4τ)) dz = 1`. -/
theorem ambient_gaussian_integral_eq_one (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (w : E n) :
    ∫ z : E n, (4 * π * τ) ^ (-((n : ℝ) / 2)) * rexp (-‖z - w‖ ^ 2 / (4 * τ)) = 1 := by
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure (E n)))
    (fun y : E n => (4 * π * τ) ^ (-((n : ℝ) / 2)) * rexp (-‖y‖ ^ 2 / (4 * τ))) w
  rw [hshift, integral_const_mul]
  have hb : (0 : ℝ) < 1 / (4 * τ) := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E n) hb
  have e : (fun y : E n => rexp (-‖y‖ ^ 2 / (4 * τ))) =
      fun y => rexp (-(1 / (4 * τ)) * ‖y‖ ^ 2) := by
    ext y; congr 1; field_simp
  rw [e, h, finrank_euclideanSpace_fin]
  have e2 : π / (1 / (4 * τ)) = 4 * π * τ := by field_simp
  rw [e2, ← Real.rpow_add (by positivity)]
  simp

theorem ambient_gaussian_integrable (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (w : E n) :
    Integrable (fun z : E n =>
      (4 * π * τ) ^ (-((n : ℝ) / 2)) * rexp (-‖z - w‖ ^ 2 / (4 * τ))) volume :=
  Integrable.of_integral_ne_zero (by rw [ambient_gaussian_integral_eq_one n hτ w]; norm_num)

/-- **Unit mass of `q_τ` on `S^d`:**
For every `d : ℕ`, `τ > 0`, and `ξ ∈ S^d`, `∫_{S^d} q_τ(ξ, η) dσ(η) = 1`. -/
theorem q_tau_integral_eq_one (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (ξ : sphere (0 : E (d + 1)) 1) :
    (∫ η : sphere (0 : E (d + 1)) 1, ambientProjKernel d τ ξ η ∂ClosedCaps.sigma (d + 1)) = 1 := by
  have hpol := integral_polar_sphere d (ambient_gaussian_integrable (d + 1) hτ (ξ : E (d + 1)))
  rw [ambient_gaussian_integral_eq_one (d + 1) hτ (ξ : E (d + 1))] at hpol
  exact hpol.symm

/-! ## 3. Lemma 2.2: Uniform Acute-Cap Lower Bound for `q_{τ_θ}` -/

/-- Translation of improper integral on `(0, ∞)` by `c`:
`∫ s in Ioi 0, g (s + c) = ∫ r in Ioi c, g r`. -/
theorem integral_comp_add_right_Ioi (g : ℝ → ℝ) (c : ℝ) :
    (∫ s in Ioi (0 : ℝ), g (s + c)) = ∫ r in Ioi c, g r := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun r : ℝ => (Ioi c).indicator g r) c]
  congr 1
  ext s
  by_cases hs : 0 < s
  · have hsc : c < s + c := by linarith
    simp [hs, hsc]
  · have hsc : ¬(c < s + c) := by linarith
    simp [hs, hsc]

/-- Elementary inequality `u - u² / 2 ≤ log(1 + u)` for all `u ≥ 0`. -/
theorem sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  have hg_deriv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt g (x ^ 2 / (1 + x)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [mem_Ici.mp hx]
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1.ne'
    have hquad : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - x) x :=
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    refine (hlog.sub hquad).congr_deriv ?_
    field_simp [hx1.ne']
    ring
  have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hg_deriv x hx0).deriv]
      positivity)
  have h0 := hmono (mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at h0
  simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0
  linarith

/-- Membership in the closed chordal cap of radius `2 sin(θ / 2)` is equivalent to
`cos θ ≤ ⟪ξ, η⟫` for `θ ∈ [0, π]`. -/
theorem mem_closed_iff_cos_le_inner {n : ℕ} (ξ η : sphere (0 : E n) 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π) :
    η ∈ ClosedCaps.closed ξ (2 * Real.sin (θ / 2)) ↔
      Real.cos θ ≤ ⟪(ξ : E n), (η : E n)⟫_ℝ := by
  change ‖(η : E n) - (ξ : E n)‖ ≤ 2 * Real.sin (θ / 2) ↔ _
  have hsin_nn : 0 ≤ 2 * Real.sin (θ / 2) := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ / 2) (by linarith) (by linarith)
    linarith
  rw [← sq_le_sq₀ (norm_nonneg _) hsin_nn]
  have hnorm := norm_sub_sq_real (η : E n) (ξ : E n)
  rw [unit_norm, unit_norm, real_inner_comm] at hnorm
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (θ / 2)
    have hs := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    linarith
  constructor <;> intro h <;> nlinarith

/-- **Lemma 2.2:**
For every integer `d ≥ 1` (in particular `d ≥ 2`), every `θ ∈ (0, π/2)`,
`τ_θ = tan² θ / (2 d)`, and every `η ∈ C(ξ, θ) = ClosedCaps.closed ξ (2 sin(θ / 2))`,
`q_{τ_θ}(ξ, η) ≥ (1 / (2 √(1 + sin² θ))) · (d / (2 π e))^{d/2} · (sin θ)^{-d}`. -/
theorem acute_cap_q_tau_lower {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi2 : θ < π / 2)
    (ξ η : sphere (0 : E (d + 1)) 1)
    (hη : η ∈ ClosedCaps.closed ξ (2 * Real.sin (θ / 2))) :
    let τ_θ := Real.tan θ ^ 2 / (2 * (d : ℝ))
    (1 / (2 * √(1 + Real.sin θ ^ 2))) *
        ((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2) * (Real.sin θ) ^ (-((d : ℝ)))
      ≤ ambientProjKernel d τ_θ ξ η := by
  intro τ_θ
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi2⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have htan_eq : Real.tan θ = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
  have htan_pos : 0 < Real.tan θ := by rw [htan_eq]; positivity
  have hτ_pos : 0 < τ_θ := by dsimp [τ_θ]; positivity
  have hcos_le : Real.cos θ ≤ ⟪(ξ : E (d + 1)), (η : E (d + 1))⟫_ℝ :=
    (mem_closed_iff_cos_le_inner ξ η hθ0.le (by linarith)).mp hη
  let c := Real.cos θ
  let sn := Real.sin θ
  have hc_pos : 0 < c := hcos_pos
  have hsn_pos : 0 < sn := hsin_pos
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hsn_ne : sn ≠ 0 := hsn_pos.ne'
  have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hsub_ray : Ioi c⁻¹ ⊆ Ioi (0 : ℝ) := fun r hr => lt_trans hc_inv_pos hr
  have hstep1 : (∫ r in Ioi c⁻¹, ambientProjIntegrand d τ_θ ξ η r) ≤
      ambientProjKernel d τ_θ ξ η := by
    unfold ambientProjKernel
    refine setIntegral_mono_set (ambientProjIntegrand_integrableOn d hτ_pos ξ η) ?_
      (Eventually.of_forall hsub_ray)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ambientProjIntegrand_nonneg d hτ_pos.le ξ η (mem_Ioi.mp hr).le
  let a : ℝ := (1 + sn ^ 2) / (4 * τ_θ)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let K₀ : ℝ := (4 * π * τ_θ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * c⁻¹ ^ d * rexp (-((d : ℝ) / 2))
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hshift_eq : (∫ s in Ioi (0 : ℝ), ambientProjIntegrand d τ_θ ξ η (s + c⁻¹)) =
      ∫ r in Ioi c⁻¹, ambientProjIntegrand d τ_θ ξ η r :=
    integral_comp_add_right_Ioi (ambientProjIntegrand d τ_θ ξ η) c⁻¹
  have hshift_int : IntegrableOn
      (fun s : ℝ => ambientProjIntegrand d τ_θ ξ η (s + c⁻¹)) (Ioi 0) volume := by
    have hint_ray := (ambientProjIntegrand_integrableOn d hτ_pos ξ η).mono_set hsub_ray
    rw [← integrable_indicator_iff measurableSet_Ioi] at hint_ray ⊢
    have htr := hint_ray.comp_add_right c⁻¹
    refine htr.congr (Eventually.of_forall fun s => ?_)
    by_cases hs : 0 < s
    · have hsc : c⁻¹ < s + c⁻¹ := by linarith
      simp [hs, hsc]
    · have hsc : ¬(c⁻¹ < s + c⁻¹) := by linarith
      simp [hs, hsc]
  have hgauss_int : IntegrableOn (fun s : ℝ => K₀ * rexp (-a * s ^ 2)) (Ioi 0) volume :=
    ((integrable_exp_neg_mul_sq ha_pos).const_mul K₀).integrableOn
  have hpointwise : ∀ s ∈ Ioi (0 : ℝ),
      K₀ * rexp (-a * s ^ 2) ≤ ambientProjIntegrand d τ_θ ξ η (s + c⁻¹) := by
    intro s hs
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    have hr_pos : 0 < s + c⁻¹ := by linarith
    have hpow_lb : c⁻¹ ^ d * rexp ((d : ℝ) * s * c - ((d : ℝ) / 2) * s ^ 2 * c ^ 2) ≤
        (s + c⁻¹) ^ d := by
      have h1 : s + c⁻¹ = c⁻¹ * (1 + s * c) := by field_simp [hc_ne]; ring
      rw [h1, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hu0 : 0 ≤ s * c := mul_nonneg hs0 hc_pos.le
      have hlog := sub_sq_div_two_le_log_one_add hu0
      have hmul := mul_le_mul_of_nonneg_left hlog hd'.le
      have hlog_pow : (d : ℝ) * Real.log (1 + s * c) = Real.log ((1 + s * c) ^ d) :=
        (Real.log_pow (1 + s * c) d).symm
      rw [hlog_pow] at hmul
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (by positivity)] at hexp
      refine le_trans ?_ hexp
      apply le_of_eq
      congr 1
      ring
    have hexp_lb : rexp (-((d : ℝ) / 2) - (d : ℝ) * s * c - s ^ 2 / (4 * τ_θ)) ≤
        rexp (-‖(s + c⁻¹) • (η : E (d + 1)) - (ξ : E (d + 1))‖ ^ 2 / (4 * τ_θ)) := by
      apply Real.exp_le_exp.mpr
      have htrig : sn ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hnorm_le : ‖(s + c⁻¹) • (η : E (d + 1)) - (ξ : E (d + 1))‖ ^ 2 ≤
          sn ^ 2 + (s + c⁻¹ - c) ^ 2 := by
        rw [norm_smul_sub_unit_sq]
        nlinarith
      have hdiv_ge : -(sn ^ 2 + (s + c⁻¹ - c) ^ 2) / (4 * τ_θ) ≤
          -‖(s + c⁻¹) • (η : E (d + 1)) - (ξ : E (d + 1))‖ ^ 2 / (4 * τ_θ) :=
        div_le_div_of_nonneg_right (neg_le_neg hnorm_le) (by positivity)
      have hdiff_c : s + c⁻¹ - c = s + sn ^ 2 / c := by
        field_simp [hc_ne]
        linear_combination -htrig
      have h4tau : 4 * τ_θ = 2 * sn ^ 2 / ((d : ℝ) * c ^ 2) := by
        dsimp [τ_θ]
        rw [htan_eq, show Real.sin θ = sn from rfl, show Real.cos θ = c from rfl]
        field_simp [hc_ne, hd'.ne']
        ring
      have hexact : -(sn ^ 2 + (s + c⁻¹ - c) ^ 2) / (4 * τ_θ) =
          -((d : ℝ) / 2) - (d : ℝ) * s * c - s ^ 2 / (4 * τ_θ) := by
        rw [hdiff_c, h4tau]
        field_simp [hc_ne, hsn_ne, hd'.ne']
        linear_combination -sn ^ 2 * htrig
      linarith
    unfold ambientProjIntegrand
    calc K₀ * rexp (-a * s ^ 2)
        = (4 * π * τ_θ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
            rexp (-((d : ℝ) / 2) - (d : ℝ) * s * c - s ^ 2 / (4 * τ_θ)) *
            (c⁻¹ ^ d * rexp ((d : ℝ) * s * c - ((d : ℝ) / 2) * s ^ 2 * c ^ 2)) := by
          dsimp [K₀, a]
          have h_tau_c : 2 * (d : ℝ) * τ_θ * c ^ 2 = sn ^ 2 := by
            dsimp [τ_θ]
            rw [htan_eq, show Real.sin θ = sn from rfl, show Real.cos θ = c from rfl]
            field_simp [hc_ne, hd'.ne']
          have hexp_sum : rexp (-((d : ℝ) / 2)) * rexp (-(1 + sn ^ 2) / (4 * τ_θ) * s ^ 2) =
              rexp (-((d : ℝ) / 2) - (d : ℝ) * s * c - s ^ 2 / (4 * τ_θ)) *
                rexp ((d : ℝ) * s * c - ((d : ℝ) / 2) * s ^ 2 * c ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            rw [← h_tau_c]
            field_simp [hτ_pos.ne']
            ring
          have hneg : -(1 + sn ^ 2) / (4 * τ_θ) * s ^ 2 = -((1 + sn ^ 2) / (4 * τ_θ)) * s ^ 2 := by
            ring
          rw [← hneg]
          linear_combination (4 * π * τ_θ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * c⁻¹ ^ d * hexp_sum
      _ ≤ (4 * π * τ_θ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
            rexp (-‖(s + c⁻¹) • (η : E (d + 1)) - (ξ : E (d + 1))‖ ^ 2 / (4 * τ_θ)) *
            (s + c⁻¹) ^ d := by
          gcongr
  have hstep2 : (∫ s in Ioi (0 : ℝ), K₀ * rexp (-a * s ^ 2)) ≤
      ∫ s in Ioi (0 : ℝ), ambientProjIntegrand d τ_θ ξ η (s + c⁻¹) :=
    setIntegral_mono_on hgauss_int hshift_int measurableSet_Ioi hpointwise
  have hgauss_eval : (∫ s in Ioi (0 : ℝ), K₀ * rexp (-a * s ^ 2)) =
      K₀ * (√(π / a) / 2) := by
    rw [integral_const_mul, integral_gaussian_Ioi a]
  have hK_alg : K₀ * (√(π / a) / 2) =
      (1 / (2 * √(1 + sn ^ 2))) *
        ((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2) * sn ^ (-((d : ℝ))) := by
    have hpi_a : √(π / a) = 2 * √(π * τ_θ) / √(1 + sn ^ 2) := by
      dsimp [a]
      have hdiv : π / ((1 + sn ^ 2) / (4 * τ_θ)) = (4 * π * τ_θ) / (1 + sn ^ 2) := by
        field_simp [hτ_pos.ne']
      rw [hdiv, Real.sqrt_div (by positivity),
        show 4 * π * τ_θ = 2 ^ 2 * (π * τ_θ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    dsimp [K₀]
    rw [hpi_a]
    have h_4pi : 4 * π * τ_θ = (2 * √(π * τ_θ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h_half : (4 * π * τ_θ) ^ (-(1 / 2 : ℝ)) = (2 * √(π * τ_θ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, h_4pi, Real.sqrt_sq (by positivity)]
    have h_pow_split : (4 * π * τ_θ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) =
        (4 * π * τ_θ) ^ (-((d : ℝ) / 2)) * (2 * √(π * τ_θ))⁻¹ := by
      have hexp_eq : -(((d + 1 : ℕ) : ℝ) / 2) = -((d : ℝ) / 2) + (-(1 / 2 : ℝ)) := by
        push_cast; ring
      rw [hexp_eq, Real.rpow_add (by positivity), h_half]
    rw [h_pow_split]
    have hcancel_sqrt : (4 * π * τ_θ) ^ (-((d : ℝ) / 2)) * (2 * √(π * τ_θ))⁻¹ * c⁻¹ ^ d *
          rexp (-((d : ℝ) / 2)) * (2 * √(π * τ_θ) / √(1 + sn ^ 2) / 2) =
        (1 / (2 * √(1 + sn ^ 2))) *
          ((4 * π * τ_θ) ^ (-((d : ℝ) / 2)) * c⁻¹ ^ d * rexp (-((d : ℝ) / 2))) := by
      have hsq_ne : √(π * τ_θ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs1_ne : √(1 + sn ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq_ne, hs1_ne]
    rw [hcancel_sqrt, mul_assoc (1 / (2 * √(1 + sn ^ 2)))]
    congr 1
    have hL2 : 0 < (4 * π * τ_θ) ^ (-((d : ℝ) / 2)) * c⁻¹ ^ d * rexp (-((d : ℝ) / 2)) := by
      positivity
    have hR2 : 0 < ((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2) * sn ^ (-((d : ℝ))) := by
      positivity
    apply Real.log_injOn_pos (Set.mem_Ioi.2 hL2) (Set.mem_Ioi.2 hR2)
    have h_lhs : Real.log ((4 * π * τ_θ) ^ (-((d : ℝ) / 2)) * c⁻¹ ^ d * rexp (-((d : ℝ) / 2))) =
        -((d : ℝ) / 2) * Real.log (4 * π * τ_θ) - (d : ℝ) * Real.log c - (d : ℝ) / 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_pow, Real.log_inv, Real.log_exp]
      ring
    have h_rhs : Real.log (((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2) * sn ^ (-((d : ℝ)))) =
        ((d : ℝ) / 2) * (Real.log (d : ℝ) - Real.log (2 * π) - 1) - (d : ℝ) * Real.log sn := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow hsn_pos,
        Real.log_div hd'.ne' (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      ring
    have htau_log : Real.log (4 * π * τ_θ) =
        Real.log (2 * π) + 2 * Real.log sn - 2 * Real.log c - Real.log (d : ℝ) := by
      have h4 : 4 * π * τ_θ = 2 * π * sn ^ 2 / (c ^ 2 * (d : ℝ)) := by
        dsimp [τ_θ]
        rw [htan_eq, show Real.sin θ = sn from rfl, show Real.cos θ = c from rfl]
        field_simp [hc_ne, hd'.ne']
        ring
      rw [h4, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hd'.ne', Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [h_lhs, h_rhs, htau_log]
    ring
  linarith [hstep1, hshift_eq, hstep2, hgauss_eval, hK_alg]

/-! ## 4. Acute and Obtuse Spherical-Cap Surface-Area Lower Bounds -/

/-- **Acute Cap Surface-Area Lower Bound :**
For `d ≥ 1` and `θ ∈ (0, π / 2]`,
`σ(C(ξ, θ)) = σ(closed ξ (2 sin(θ/2))) ≥ (unitSphereArea d / d) · (sin θ)^d`
`= (σ(S^{d-1}) / d) · (sin θ)^d`. -/
theorem acute_cap_area_lower {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi2 : θ ≤ π / 2) (ξ : sphere (0 : E (d + 1)) 1) :
    (unitSphereArea d / (d : ℝ)) * (Real.sin θ) ^ d ≤
      (ClosedCaps.sigma (d + 1)).real (ClosedCaps.closed ξ (2 * Real.sin (θ / 2))) ∧
    ((ClosedCaps.sigma d).real univ / (d : ℝ)) * (Real.sin θ) ^ d ≤
      (ClosedCaps.sigma (d + 1)).real (ClosedCaps.closed ξ (2 * Real.sin (θ / 2))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : 2 ≤ d + 1 := by omega
  have hr := AngularCaps.radii (θ := θ) ⟨hθ0, by linarith [pi_pos]⟩
  have hform := ClosedCaps.formula hn ξ hr.1.le hr.2
  rw [ConeSurface.total hd]
  suffices hmain : (unitSphereArea d / (d : ℝ)) * (Real.sin θ) ^ d ≤
      sphericalCapMeasure (d + 1) (2 * Real.sin (θ / 2)) by
    rw [hform]
    exact ⟨hmain, hmain⟩
  unfold sphericalCapMeasure
  have h_angle : 2 * Real.arcsin ((2 * Real.sin (θ / 2)) / 2) = θ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero,
      Real.arcsin_sin (by linarith) (by linarith)]
    ring
  rw [h_angle, show d + 1 - 1 = d by omega, show d + 1 - 2 = d - 1 by omega]
  have hArea_pos : 0 < unitSphereArea d := by
    unfold unitSphereArea
    have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hftc : (∫ u in (0 : ℝ)..θ, (Real.sin u) ^ (d - 1) * Real.cos u) =
      (Real.sin θ) ^ d / (d : ℝ) := by
    let F : ℝ → ℝ := fun u => (Real.sin u) ^ d / (d : ℝ)
    have hderiv : ∀ u ∈ uIcc 0 θ,
        HasDerivAt F ((Real.sin u) ^ (d - 1) * Real.cos u) u := by
      intro u _
      have hp := ((Real.hasDerivAt_sin u).pow d).div_const (d : ℝ)
      refine hp.congr_deriv ?_
      field_simp [hd'.ne']
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [hint]
    dsimp [F]
    rw [Real.sin_zero, zero_pow hd.ne', zero_div, sub_zero]
  have hint_mono : (∫ u in (0 : ℝ)..θ, (Real.sin u) ^ (d - 1) * Real.cos u) ≤
      ∫ u in (0 : ℝ)..θ, (Real.sin u) ^ (d - 1) := by
    apply intervalIntegral.integral_mono_on hθ0.le
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    intro u hu
    have hsin_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2])
    calc (Real.sin u) ^ (d - 1) * Real.cos u
        ≤ (Real.sin u) ^ (d - 1) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one u) (pow_nonneg hsin_nn _)
      _ = (Real.sin u) ^ (d - 1) := mul_one _
  calc (unitSphereArea d / (d : ℝ)) * (Real.sin θ) ^ d
      = unitSphereArea d * ((Real.sin θ) ^ d / (d : ℝ)) := by ring
    _ = unitSphereArea d * ∫ u in (0 : ℝ)..θ, (Real.sin u) ^ (d - 1) * Real.cos u := by
        rw [hftc]
    _ ≤ unitSphereArea d * ∫ u in (0 : ℝ)..θ, (Real.sin u) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left hint_mono hArea_pos.le

/-- **Hemisphere and Obtuse Cap Surface-Area Lower Bound :**
For every `n ≥ 2`, `ξ ∈ S^{n-1}`, and `√2 ≤ r ≤ 2` (`π/2 ≤ θ ≤ π`),
`σ(closed ξ r) ≥ (1 / 2) · σ(S^{n-1})`. -/
theorem obtuse_cap_area_lower {n : ℕ} (hn : 2 ≤ n) (ξ : sphere (0 : E n) 1)
    {r : ℝ} (hr_lo : √2 ≤ r) (_hr_hi : r ≤ 2) :
    (1 / 2 : ℝ) * (ClosedCaps.sigma n).real univ ≤
      (ClosedCaps.sigma n).real (ClosedCaps.closed ξ r) := by
  have hsub : ClosedCaps.closed ξ √2 ⊆ ClosedCaps.closed ξ r :=
    fun y (hy : ‖(y : E n) - (ξ : E n)‖ ≤ √2) => hy.trans hr_lo
  refine le_trans ?_ (measureReal_mono hsub)
  have hsqrt2_le2 : √2 ≤ (2 : ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hcap_sqrt2 := ClosedCaps.formula hn ξ (Real.sqrt_nonneg 2) hsqrt2_le2
  have huniv_closed : (univ : Set (sphere (0 : E n) 1)) = ClosedCaps.closed ξ 2 := by
    ext y
    simp only [mem_univ, true_iff]
    change ‖(y : E n) - (ξ : E n)‖ ≤ 2
    calc ‖(y : E n) - (ξ : E n)‖
        ≤ ‖(y : E n)‖ + ‖(ξ : E n)‖ := norm_sub_le _ _
      _ = 2 := by rw [unit_norm, unit_norm]; norm_num
  have hcap_2 := ClosedCaps.formula hn ξ (by norm_num : (0 : ℝ) ≤ 2) le_rfl
  rw [huniv_closed, hcap_2, hcap_sqrt2]
  unfold sphericalCapMeasure
  have ha_sqrt2 : 2 * Real.arcsin (√2 / 2) = π / 2 := by
    rw [← Real.sin_pi_div_four,
      Real.arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
    ring
  have ha_2 : 2 * Real.arcsin ((2 : ℝ) / 2) = π := by
    rw [div_self two_ne_zero, Real.arcsin_one]
    ring
  rw [ha_sqrt2, ha_2]
  have hcont : Continuous (fun u : ℝ => (Real.sin u) ^ (n - 2)) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (π / 2))
    (hcont.intervalIntegrable (μ := volume) (π / 2) π)).symm
  have hsym : (∫ u in (π / 2)..π, (Real.sin u) ^ (n - 2)) =
      ∫ u in (0 : ℝ)..(π / 2), (Real.sin u) ^ (n - 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (Real.sin u) ^ (n - 2)) π (a := 0) (b := π / 2)
    simp only [sub_zero, show π - π / 2 = π / 2 by ring, Real.sin_pi_sub] at hcomp
    exact hcomp.symm
  rw [hsplit, hsym]
  linarith

end SphericalMaximal
