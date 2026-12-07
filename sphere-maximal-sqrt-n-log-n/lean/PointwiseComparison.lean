/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Unconditional Pointwise Spherical-Cap to Heat Comparison (`Theorem 2`, `Lemma 2.3`, `Corollary 4`)

This file proves **unconditionally** (standard Lean axioms only):
* **Equivalence & Non-Vacuity:**
  * `chordalCapMaximal_eq_printed`: `chordalCapMaximal n f x = SpherePoisson.chordalMaximal f x`
    (connecting the plain Mathlib4 `ENNReal` `lintegral` definition in `Statement.lean` to Knopf
    1987, eq. (2), p. 78 in `PrintedWeak.lean`).
  * `sphericalHeatMaximal_le_abs` and `spherical_heat_maximal_forms_agree`: triangle inequality
    `sphericalHeatMaximal hn f x ≤ sphericalHeatMaximalAbs hn f x` and exact agreement
    `sphericalHeatMaximal hn (fun y => (‖f y‖ : ℂ)) x = sphericalHeatMaximalAbs hn f x`.
  * `spherical_heat_maximal_le_of_bounded`: non-vacuity / `L^∞` contractivity
    `‖f‖_∞ ≤ B → sphericalHeatMaximal hn f x ≤ ENNReal.ofReal B`.
* **Ergodic Whole-Sphere Average Bound (`t → +∞`):**
  * `sphere_average_le_heatMaximalAbs`: `(σ.real univ)⁻¹ · ∫⁻ ‖f‖ dσ ≤ sphericalHeatMaximalAbs hn f ξ`.
* **Theorem 2 (`spherical_pointwise_comparison_exact`, `spherical_pointwise_comparison`,
  `sphericalPointwiseHeatComparison`):**
  For all `n ≥ 3` (`d = n - 1 ≥ 2`), `f ∈ L¹(S^{n-1}, σ)`, and `x ∈ S^{n-1}`,
  `chordalCapMaximal n f x ≤ C₁(n - 1) · sphericalHeatMaximalAbs hn f x`
  `≤ 2 √(π e) √(n - 1) · sphericalHeatMaximalAbs hn f x`.
* **Lemma 2.3 (`density_zonal_monotone`, `sphericalHeatMaximal_le_chordalCapMaximal`,
  `circle_maximal_weak_bound`, `sphere2_maximal_weak_bound`):**
  * Zonal monotonicity `⟪x₀, y₂⟫ ≤ ⟪x₀, y₁⟫ → p_t(x₀, y₂) ≤ p_t(x₀, y₁)` via Alexandrov
    hyperplane reflection and the compact hemisphere parabolic minimum principle;
  * Pointwise reverse domination `sphericalHeatMaximal hn f x ≤ chordalCapMaximal n f x`
    via Cavalieri's layer-cake formula (`lintegral_eq_lintegral_meas_lt`);
  * Vitali weak-type `(1, 1)` bounds on `S¹` (`n = 2`, constant `3 π / 2 ≤ 5`) and `S²` (`n = 3`,
    constant `9`) for both `chordalCapMaximal` and `sphericalHeatMaximal`.
* **Corollary 4 (`sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound`):**
  Unconditional operator-norm transfer `SphericalHeatMaximalWeakBound → SphericalCapMaximalImproved`
  across **all** ambient dimensions `n ≥ 2`.
-/
import SphereOperators
import GammaAndFactorial
import AcuteCapKernel
import AmbientSubordination
import PrintedWeak
import CapRanges
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Layercake

set_option maxHeartbeats 800000
noncomputable section
open Set Metric Filter MeasureTheory InnerProductSpace Real
open scoped Topology ENNReal NNReal RealInnerProductSpace
open SphericalCapBounds CapCoordinates ConeSurface SphericalHarmonics SphereExtension

namespace SphericalMaximal

private theorem complex_ofReal_eNorm (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
  rw [← ofReal_norm, Complex.norm_real, ofReal_norm]

private theorem tendsto_finset_sum_aux {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self j s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## 1. Closed-Cap Geometry, Equivalence, and Non-Vacuity Lemmas -/

/-- Closed chordal caps on `S^{n-1}` coincide with subtype metric closed balls. -/
theorem closed_eq_closedBall {n : ℕ} (x : SpherePoisson.S n) (r : ℝ) :
    ClosedCaps.closed x r = Metric.closedBall x r := by
  ext y
  simp only [ClosedCaps.closed, mem_setOf_eq, Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]

/-- Open chordal caps on `S^{n-1}` coincide with subtype metric open balls. -/
theorem cap_eq_ball {n : ℕ} (x : SpherePoisson.S n) (r : ℝ) :
    ConeSurface.cap x r = Metric.ball x r := by
  ext y
  simp only [ConeSurface.cap, mem_setOf_eq, Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]

/-- Every positive-radius closed chordal cap on `S^{n-1}` (`n ≥ 2`, `r ∈ (0, 2]`) has strictly
positive, finite surface measure. -/
theorem closed_measure_pos {n : ℕ} (hn : 2 ≤ n) (x : SpherePoisson.S n)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    0 < (ClosedCaps.sigma n).real (ClosedCaps.closed x r) ∧
    0 < ClosedCaps.sigma n (ClosedCaps.closed x r) ∧
    ClosedCaps.sigma n (ClosedCaps.closed x r) ≠ ⊤ := by
  have hfin : ClosedCaps.sigma n (ClosedCaps.closed x r) ≠ ⊤ := measure_ne_top _ _
  suffices hreal : 0 < (ClosedCaps.sigma n).real (ClosedCaps.closed x r) by
    refine ⟨hreal, ?_, hfin⟩
    by_contra h0
    have hz : ClosedCaps.sigma n (ClosedCaps.closed x r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    simp [Measure.real, hz] at hreal
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 0 < d := by omega
  rcases lt_or_ge r √2 with h_acute | h_obtuse
  · let θ := 2 * Real.arcsin (r / 2)
    have hθ0 : 0 < θ := mul_pos two_pos (Real.arcsin_pos.mpr (by positivity))
    have hr_lt_sin : r / 2 < Real.sin (π / 4) := by
      rw [Real.sin_pi_div_four]
      linarith
    have harcsin_lt : Real.arcsin (r / 2) < π / 4 :=
      (Real.arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).mpr hr_lt_sin
    have hθ_pi2 : θ < π / 2 := by dsimp [θ]; linarith
    have hrad : 2 * Real.sin (θ / 2) = r := by
      have hsqrt2_le2 : √2 ≤ (2 : ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      rw [show θ / 2 = Real.arcsin (r / 2) by dsimp [θ]; ring,
        Real.sin_arcsin (by linarith) (by linarith)]
      ring
    have hlow := (acute_cap_area_lower hd hθ0 hθ_pi2.le x).1
    rw [hrad] at hlow
    have hArea : 0 < unitSphereArea d := by
      unfold unitSphereArea
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    exact lt_of_lt_of_le (by positivity) hlow
  · have hlow := obtuse_cap_area_lower (by omega : 2 ≤ d + 1) x h_obtuse hr2
    have htot : 0 < (ClosedCaps.sigma (d + 1)).real univ := by
      rw [sigma_eq_mu]
      exact SpherePoisson.area_pos (by omega : 2 ≤ d + 1)
    linarith

/-- Equivalence between the plain Mathlib4 `ENNReal` `lintegral` definition `chordalCapMaximal`
(`SphereOperators.lean`) and the Bochner-quotient definition `SpherePoisson.chordalMaximal`
(`PrintedWeak.lean`, matching Knopf 1987, eq. (2), p. 78). -/
theorem chordalCapMaximal_eq_printed {n : ℕ} (hn : 2 ≤ n)
    (f : SpherePoisson.S n → ℂ)
    (hf : Integrable f (ClosedCaps.sigma n))
    (x : SpherePoisson.S n) :
    chordalCapMaximal n f x = SpherePoisson.chordalMaximal f x := by
  let σ := ClosedCaps.sigma n
  have hterm_eq : ∀ {r : ℝ}, r ∈ Ioc (0 : ℝ) 2 →
      (σ (ClosedCaps.closed x r))⁻¹ * (∫⁻ y in ClosedCaps.closed x r, ‖f y‖ₑ ∂σ) =
        ENNReal.ofReal ((∫ y in ClosedCaps.closed x r, ‖f y‖ ∂SpherePoisson.μ n) /
          (SpherePoisson.μ n).real (ClosedCaps.closed x r)) := by
    intro r hr
    obtain ⟨hreal_pos, hmeas_pos, hmeas_fin⟩ := closed_measure_pos hn x hr.1 hr.2
    have hint_on : IntegrableOn (fun y => ‖f y‖) (ClosedCaps.closed x r) σ := hf.norm.integrableOn
    have hlint : (∫⁻ y in ClosedCaps.closed x r, ‖f y‖ₑ ∂σ) =
        ENNReal.ofReal (∫ y in ClosedCaps.closed x r, ‖f y‖ ∂σ) := by
      have h1 := ofReal_integral_norm_eq_lintegral_eNorm hint_on
      have h2 : (∫ y in ClosedCaps.closed x r, ‖‖f y‖‖ ∂σ) =
          ∫ y in ClosedCaps.closed x r, ‖f y‖ ∂σ :=
        integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (norm_nonneg _))
      have h3 : (∫⁻ y in ClosedCaps.closed x r, ‖‖f y‖‖ₑ ∂σ) =
          ∫⁻ y in ClosedCaps.closed x r, ‖f y‖ₑ ∂σ :=
        lintegral_congr fun y => by rw [Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
      rw [← h3, ← h1, h2]
    have hσ_eq : σ (ClosedCaps.closed x r) =
        ENNReal.ofReal (σ.real (ClosedCaps.closed x r)) :=
      (ENNReal.ofReal_toReal hmeas_fin).symm
    rw [hlint, ENNReal.ofReal_div_of_pos hreal_pos, div_eq_mul_inv, mul_comm, ← hσ_eq]
  apply le_antisymm
  · apply iSup₂_le
    intro r hr
    change (σ (ClosedCaps.closed x r))⁻¹ * (∫⁻ y in ClosedCaps.closed x r, ‖f y‖ₑ ∂σ) ≤ _
    rw [hterm_eq hr]
    exact le_iSup (fun t : {t : ℝ // t ∈ Icc 0 2} =>
      ENNReal.ofReal ((∫ y in ClosedCaps.closed x t, ‖f y‖ ∂SpherePoisson.μ n) /
        (SpherePoisson.μ n).real (ClosedCaps.closed x t))) ⟨r, ⟨hr.1.le, hr.2⟩⟩
  · apply iSup_le
    rintro ⟨r, hr0, hr2⟩
    rcases hr0.eq_or_lt with rfl | hr_pos
    · have h0 : (SpherePoisson.μ n).real (ClosedCaps.closed x 0) = 0 := by
        have h := ClosedCaps.formula hn x le_rfl (by norm_num : (0 : ℝ) ≤ 2)
        simpa [sphericalCapMeasure] using h
      simp [h0]
    · change _ ≤ ⨆ s, ⨆ _ : s ∈ Ioc 0 2,
          (σ (ClosedCaps.closed x s))⁻¹ * ∫⁻ y in ClosedCaps.closed x s, ‖f y‖ₑ ∂σ
      rw [← hterm_eq ⟨hr_pos, hr2⟩]
      exact le_iSup₂_of_le r ⟨hr_pos, hr2⟩ le_rfl

/-- Triangle inequality for the spherical heat maximal operator:
`sphericalHeatMaximal hn f x ≤ sphericalHeatMaximalAbs hn f x`. -/
theorem sphericalHeatMaximal_le_abs {n : ℕ} (hn : 2 ≤ n)
    (f : SpherePoisson.S n → ℂ) (x : SpherePoisson.S n) :
    sphericalHeatMaximal hn f x ≤ sphericalHeatMaximalAbs hn f x := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  apply iSup₂_le
  intro t ht
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn_pos : 0 < t_nn := ht
  have h1 : ‖sphericalHeatSemigroup hn t f x‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (SphereZonal.density hn t (x, y)) * ‖f y‖ₑ ∂ClosedCaps.sigma (d + 1) := by
    calc ‖sphericalHeatSemigroup hn t f x‖ₑ
        ≤ ∫⁻ y, ‖(SphereZonal.density hn t (x, y) : ℂ) * f y‖ₑ ∂ClosedCaps.sigma (d + 1) :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, ENNReal.ofReal (SphereZonal.density hn t (x, y)) * ‖f y‖ₑ
            ∂ClosedCaps.sigma (d + 1) := by
          refine lintegral_congr fun y => ?_
          have hnn : 0 ≤ SphereZonal.density hn t (x, y) :=
            SphereZonal.density_nonnegative hd1 ht_nn_pos x y
          rw [eNorm_mul, complex_ofReal_eNorm, Real.eNorm_eq_ofReal hnn]
  exact h1.trans (le_iSup₂_of_le t ht le_rfl)

/-- Exact agreement of `sphericalHeatMaximal` and `sphericalHeatMaximalAbs` on `‖f‖`:
`sphericalHeatMaximal hn (fun y => (‖f y‖ : ℂ)) x = sphericalHeatMaximalAbs hn f x`. -/
theorem spherical_heat_maximal_forms_agree {n : ℕ} (hn : 2 ≤ n)
    (f : SpherePoisson.S n → ℂ)
    (hf : Integrable f (ClosedCaps.sigma n))
    (x : SpherePoisson.S n) :
    sphericalHeatMaximal hn (fun y => (‖f y‖ : ℂ)) x = sphericalHeatMaximalAbs hn f x := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  let g (y : SpherePoisson.S (d + 1)) : ℂ := (‖f y‖ : ℂ)
  have hle : sphericalHeatMaximal hn g x ≤ sphericalHeatMaximalAbs hn f x := by
    refine (sphericalHeatMaximal_le_abs hn g x).trans ?_
    unfold sphericalHeatMaximalAbs
    refine iSup₂_mono fun t _ => lintegral_mono fun y => ?_
    dsimp [g]
    rw [complex_ofReal_eNorm, Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
  refine le_antisymm hle ?_
  apply iSup₂_le
  intro t ht
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn_pos : 0 < t_nn := ht
  let K (y : SpherePoisson.S (d + 1)) : ℝ := SphereZonal.density hn t (x, y)
  have hK_cont : Continuous K :=
    (SphereZonal.density hn t).continuous.comp (continuous_const.prodMk continuous_id)
  have hK_nn : ∀ y, 0 ≤ K y := fun y => SphereZonal.density_nonnegative hd1 ht_nn_pos x y
  have hint_real : Integrable (fun y => K y * ‖f y‖) (ClosedCaps.sigma (d + 1)) :=
    hf.norm.bdd_mul hK_cont.aestronglyMeasurable
      (.of_forall fun y => (SphereZonal.density hn t).norm_coe_le_norm (x, y))
  have hsemi_eq : sphericalHeatSemigroup hn t g x =
      ((∫ y, K y * ‖f y‖ ∂ClosedCaps.sigma (d + 1) : ℝ) : ℂ) := by
    unfold sphericalHeatSemigroup
    dsimp only
    have hfun : (fun y => (SphereZonal.density hn t (x, y) : ℂ) * g y) =
        fun y => ((K y * ‖f y‖ : ℝ) : ℂ) := by
      ext y; dsimp [K, g]; push_cast; rfl
    rw [hfun]
    exact integral_complex_ofReal (f := fun y => K y * ‖f y‖)
  have hint_nn : 0 ≤ ∫ y, K y * ‖f y‖ ∂ClosedCaps.sigma (d + 1) :=
    integral_nonneg fun y => mul_nonneg (hK_nn y) (norm_nonneg _)
  have hnorm_eq : ‖sphericalHeatSemigroup hn t g x‖ₑ =
      ∫⁻ y, ENNReal.ofReal (K y) * ‖f y‖ₑ ∂ClosedCaps.sigma (d + 1) := by
    rw [hsemi_eq, complex_ofReal_eNorm, Real.eNorm_eq_ofReal hint_nn]
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm hint_real
    have h2 : (∫ y, ‖K y * ‖f y‖‖ ∂ClosedCaps.sigma (d + 1)) =
        ∫ y, K y * ‖f y‖ ∂ClosedCaps.sigma (d + 1) :=
      integral_congr_ae (ae_of_all _ fun y =>
        Real.norm_of_nonneg (mul_nonneg (hK_nn y) (norm_nonneg _)))
    rw [← h2, h1]
    refine lintegral_congr fun y => ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal (hK_nn y), Real.eNorm_eq_ofReal (norm_nonneg _),
      ofReal_norm]
  rw [← hnorm_eq]
  exact le_iSup₂_of_le t ht le_rfl

/-- Non-vacuity / `L^∞` contractivity of `sphericalHeatMaximalAbs` and `sphericalHeatMaximal`:
if `‖f y‖ ≤ B` everywhere (`0 ≤ B`), then `sphericalHeatMaximal hn f x ≤ ENNReal.ofReal B`. -/
theorem spherical_heat_maximal_le_of_bounded {n : ℕ} (hn : 2 ≤ n)
    (f : SpherePoisson.S n → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y : SpherePoisson.S n, ‖f y‖ ≤ B)
    (x : SpherePoisson.S n) :
    sphericalHeatMaximalAbs hn f x ≤ ENNReal.ofReal B ∧
    sphericalHeatMaximal hn f x ≤ ENNReal.ofReal B := by
  suffices habs : sphericalHeatMaximalAbs hn f x ≤ ENNReal.ofReal B by
    exact ⟨habs, (sphericalHeatMaximal_le_abs hn f x).trans habs⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  apply iSup₂_le
  intro t ht
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn_pos : 0 < t_nn := ht
  let K (y : SpherePoisson.S (d + 1)) : ℝ := SphereZonal.density hn t (x, y)
  have hK_cont : Continuous K :=
    (SphereZonal.density hn t).continuous.comp (continuous_const.prodMk continuous_id)
  have hK_nn : ∀ y, 0 ≤ K y := fun y => SphereZonal.density_nonnegative hd1 ht_nn_pos x y
  have hK_int : Integrable K (SpherePoisson.μ (d + 1)) :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass1 : (∫⁻ y, ENNReal.ofReal (K y) ∂ClosedCaps.sigma (d + 1)) = 1 := by
    rw [sigma_eq_mu (d + 1), ← ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ hK_nn)]
    have hm1 : (∫ y, K y ∂SpherePoisson.μ (d + 1)) = 1 :=
      (SphereZonal.density_masses hd1 ht_nn_pos x).1
    rw [hm1, ENNReal.ofReal_one]
  calc (∫⁻ y, ENNReal.ofReal (K y) * ‖f y‖ₑ ∂ClosedCaps.sigma (d + 1))
      ≤ ∫⁻ y, ENNReal.ofReal (K y) * ENNReal.ofReal B ∂ClosedCaps.sigma (d + 1) := by
        refine lintegral_mono fun y => ?_
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hB y)
    _ = (∫⁻ y, ENNReal.ofReal (K y) ∂ClosedCaps.sigma (d + 1)) * ENNReal.ofReal B :=
        lintegral_mul_const _ hK_cont.measurable.ennreal_ofReal
    _ = ENNReal.ofReal B := by rw [hmass1, one_mul]

/-! ## 2. Ergodic `t → +∞` Whole-Sphere Average Bound -/

/-- As `t → +∞`, any finite spherical-harmonic heat solution `A.temperature t ξ` converges to
the uniform sphere average `(SpherePoisson.area (d + 1))⁻¹ * ∫ y, A.temperature 0 y ∂μ`. -/
theorem finiteHeatData_tendsto_average {d : ℕ} (hd1 : 1 ≤ d) {ι : Type*}
    (A : FiniteHeatData d ι) (ξ : SpherePoisson.S (d + 1)) :
    Tendsto (fun t : ℝ => A.temperature t ξ) atTop
      (𝓝 ((SpherePoisson.area (d + 1))⁻¹ *
        ∫ y : SpherePoisson.S (d + 1), A.temperature 0 y ∂SpherePoisson.μ (d + 1))) := by
  have harea_pos : 0 < SpherePoisson.area (d + 1) := SpherePoisson.area_pos (by omega)
  have hmass := FiniteHeatData.temperature_mass_by_degree hd1 A 0
  have htarget : (SpherePoisson.area (d + 1))⁻¹ *
      (∫ y : SpherePoisson.S (d + 1), A.temperature 0 y ∂SpherePoisson.μ (d + 1)) =
      ∑ i ∈ A.terms, if A.degree i = 0 then A.mode i 0 else 0 := by
    rw [hmass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact inv_mul_cancel_left₀ harea_pos.ne' (A.mode i 0)
    · simp
  rw [htarget]
  unfold FiniteHeatData.temperature
  refine tendsto_finset_sum_aux A.terms fun i hi => ?_
  by_cases hk0 : A.degree i = 0
  · simp only [hk0, ↓reduceIte, CharP.cast_eq_zero, zero_add, zero_mul, neg_zero,
      Real.exp_zero, one_mul]
    rw [SphericalHarmonics.zero_degree_constant (h := A.mode i) (hk0 ▸ A.homogeneous i hi) ξ]
    exact tendsto_const_nhds
  · simp only [hk0, ↓reduceIte]
    have hk1 : (1 : ℝ) ≤ (A.degree i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hd_real : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + 1 by omega)
    have heig_pos : 0 < (A.degree i : ℝ) * ((A.degree i : ℝ) + ((d + 1 : ℕ) : ℝ) - 2) := by
      nlinarith
    have hexp_bot : Tendsto
        (fun t : ℝ => -((A.degree i : ℝ) * ((A.degree i : ℝ) + (d + 1 : ℝ) - 2)) * t)
        atTop atBot := by
      have hneg : -((A.degree i : ℝ) * ((A.degree i : ℝ) + (d + 1 : ℝ) - 2)) < 0 := by
        push_cast at heig_pos ⊢; linarith
      exact Tendsto.const_mul_atTop_of_neg hneg tendsto_id
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp hexp_bot).mul_const (A.mode i ξ)

/-- Continuous nonnegative sphere data satisfy `(area)⁻¹ * ∫ g dμ ≤ sup_{t > 0} H_t g (ξ)`. -/
theorem continuous_nonneg_average_le_heatMaximal {d : ℕ} (hd1 : 1 ≤ d)
    (g : C(SpherePoisson.S (d + 1), ℝ)) (hg : ∀ y, 0 ≤ g y)
    (ξ : SpherePoisson.S (d + 1)) :
    ENNReal.ofReal ((SpherePoisson.area (d + 1))⁻¹ *
        ∫ y : SpherePoisson.S (d + 1), g y ∂SpherePoisson.μ (d + 1)) ≤
      ⨆ t : ℝ, ⨆ _ : 0 < t,
        ENNReal.ofReal (∫ y : SpherePoisson.S (d + 1),
          SphereZonal.density (by omega : 2 ≤ d + 1) t (ξ, y) * g y ∂SpherePoisson.μ (d + 1)) := by
  have hn : 2 ≤ d + 1 := by omega
  have harea_pos : 0 < SpherePoisson.area (d + 1) := SpherePoisson.area_pos hn
  apply ENNReal.le_of_forall_pos_le_add
  intro ε_nn hε_nn _
  let ε : ℝ := (ε_nn : ℝ)
  have hε : 0 < ε := by exact_mod_cast hε_nn
  obtain ⟨ι, D, hnear⟩ := SpherePolynomial.uniform_harmonic_approximation hd1 g (half_pos hε)
  let A : Data d := addData ⟨ι, D⟩ ⟨Unit, FiniteHeatData.constant d (ε / 2)⟩
  have hA_eq : ∀ y : SpherePoisson.S (d + 1), A.2.temperature 0 y = D.temperature 0 y + ε / 2 := by
    intro y
    change observedC 0 (addData ⟨ι, D⟩ ⟨Unit, FiniteHeatData.constant d (ε / 2)⟩) y = _
    rw [observedC_add, ContinuousMap.add_apply]
    exact congrArg (D.temperature 0 y + ·) (FiniteHeatData.temperature_constant (ε / 2) 0 y)
  have hA_ge : ∀ y : SpherePoisson.S (d + 1), g y ≤ A.2.temperature 0 y := by
    intro y; rw [hA_eq y]; linarith [(abs_lt.mp (hnear y)).1]
  have hA_le : ∀ y : SpherePoisson.S (d + 1), A.2.temperature 0 y ≤ g y + ε := by
    intro y; rw [hA_eq y]; linarith [(abs_lt.mp (hnear y)).2]
  have hA_nn : ∀ y : SpherePoisson.S (d + 1), 0 ≤ A.2.temperature 0 y :=
    fun y => (hg y).trans (hA_ge y)
  have hg_int : Integrable g (SpherePoisson.μ (d + 1)) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have havg_le : (SpherePoisson.area (d + 1))⁻¹ *
        (∫ y, g y ∂SpherePoisson.μ (d + 1)) ≤
      (SpherePoisson.area (d + 1))⁻¹ *
        (∫ y, A.2.temperature 0 y ∂SpherePoisson.μ (d + 1)) :=
    mul_le_mul_of_nonneg_left (integral_mono hg_int (A.2.integrable_temperature 0) hA_ge)
      (inv_nonneg.mpr harea_pos.le)
  have hA_sup : ENNReal.ofReal ((SpherePoisson.area (d + 1))⁻¹ *
        (∫ y, A.2.temperature 0 y ∂SpherePoisson.μ (d + 1))) ≤
      ⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.2.temperature t ξ) := by
    have htend : Tendsto (fun t : ℝ => ENNReal.ofReal (A.2.temperature t ξ)) atTop
        (𝓝 (ENNReal.ofReal ((SpherePoisson.area (d + 1))⁻¹ *
          ∫ y, A.2.temperature 0 y ∂SpherePoisson.μ (d + 1)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (finiteHeatData_tendsto_average hd1 A.2 ξ)
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact le_iSup₂_of_le t ht le_rfl
  have hrhs_le : (⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (A.2.temperature t ξ)) ≤
      (⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal (∫ y : SpherePoisson.S (d + 1),
        SphereZonal.density hn t (ξ, y) * g y ∂SpherePoisson.μ (d + 1))) + (ε_nn : ℝ≥0∞) := by
    apply iSup₂_le
    intro t ht
    let t_nn : ℝ≥0 := ⟨t, ht.le⟩
    have ht_nn_pos : 0 < t_nn := ht
    have hA_temp : A.2.temperature t ξ = heatC hd1 t_nn (observedC 0 A) ξ := by
      rw [heatC_on_finite]; rfl
    have hmono := heatC_monotone hd1 t_nn (f := observedC 0 A)
      (g := g + ContinuousMap.const _ ε) (fun y => hA_le y) ξ
    rw [map_add, ContinuousMap.add_apply, heatC_constant hd1 t_nn ε,
      ContinuousMap.const_apply, SphereZonal.heatC_density hd1 ht_nn_pos ξ g] at hmono
    have h_int_nn : 0 ≤ ∫ y, SphereZonal.density hn t (ξ, y) * g y ∂SpherePoisson.μ (d + 1) :=
      integral_nonneg fun y => mul_nonneg (SphereZonal.density_nonnegative hd1 ht_nn_pos ξ y) (hg y)
    rw [hA_temp]
    calc ENNReal.ofReal (heatC hd1 t_nn (observedC 0 A) ξ)
        ≤ ENNReal.ofReal ((∫ y, SphereZonal.density hn t (ξ, y) * g y ∂SpherePoisson.μ (d + 1)) + ε) :=
          ENNReal.ofReal_le_ofReal hmono
      _ = ENNReal.ofReal (∫ y, SphereZonal.density hn t (ξ, y) * g y ∂SpherePoisson.μ (d + 1)) +
            (ε_nn : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add h_int_nn hε.le, ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ s : ℝ, ⨆ _ : 0 < s, ENNReal.ofReal (∫ y,
            SphereZonal.density hn s (ξ, y) * g y ∂SpherePoisson.μ (d + 1))) + (ε_nn : ℝ≥0∞) := by
          gcongr
          exact le_iSup₂_of_le t ht le_rfl
  exact (ENNReal.ofReal_le_ofReal havg_le).trans (hA_sup.trans hrhs_le)

/-- **Ergodic Sphere-Average Lower Bound for `sphericalHeatMaximalAbs`:**
For every `n ≥ 2`, `f ∈ L¹(S^{n-1}, σ)`, and `ξ ∈ S^{n-1}`,
`ENNReal.ofReal ((σ.real univ)⁻¹) * ∫⁻ y, ‖f y‖ₑ ∂σ ≤ sphericalHeatMaximalAbs hn f ξ`. -/
theorem sphere_average_le_heatMaximalAbs {n : ℕ} (hn : 2 ≤ n)
    (f : SpherePoisson.S n → ℂ)
    (hf : Integrable f (ClosedCaps.sigma n))
    (ξ : SpherePoisson.S n) :
    ENNReal.ofReal (((ClosedCaps.sigma n).real univ)⁻¹) *
        (∫⁻ y, ‖f y‖ₑ ∂ClosedCaps.sigma n) ≤
      sphericalHeatMaximalAbs hn f ξ := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  let φ (y : SpherePoisson.S (d + 1)) : ℝ := ‖f y‖
  have hφ_int : Integrable φ (SpherePoisson.μ (d + 1)) := by
    rw [← sigma_eq_mu (d + 1)]; exact hf.norm
  let g : SphereExtension.SpaceC d :=
    SphereZonal.kernelOperator (SphereZonal.density hn 1) (hφ_int.toL1 φ)
  have hg_apply : ∀ z : SpherePoisson.S (d + 1),
      g z = ∫ y, SphereZonal.density hn 1 (z, y) * φ y ∂SpherePoisson.μ (d + 1) :=
    SphereZonal.kernelOperator_input (SphereZonal.density hn 1) hφ_int
  have hg_nn : ∀ z, 0 ≤ g z := fun z => by
    rw [hg_apply z]
    exact integral_nonneg fun y =>
      mul_nonneg (SphereZonal.density_nonnegative hd1 (t := 1) zero_lt_one z y) (norm_nonneg _)
  have hint_prod1 : Integrable (fun p : SpherePoisson.S (d + 1) × SpherePoisson.S (d + 1) =>
      SphereZonal.density hn 1 (p.1, p.2) * φ p.2)
      ((SpherePoisson.μ (d + 1)).prod (SpherePoisson.μ (d + 1))) := by
    refine ((integrable_const ‖SphereZonal.density hn 1‖).mul_prod hφ_int).mono' ?_ ?_
    · exact (SphereZonal.density hn 1).continuous.aestronglyMeasurable.mul
        (hφ_int.aestronglyMeasurable.comp_snd)
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg (f p.2))]
      exact mul_le_mul_of_nonneg_right ((SphereZonal.density hn 1).norm_coe_le_norm p) (norm_nonneg _)
  have hg_mass : (∫ z, g z ∂SpherePoisson.μ (d + 1)) = ∫ y, φ y ∂SpherePoisson.μ (d + 1) := by
    calc (∫ z, g z ∂SpherePoisson.μ (d + 1))
        = ∫ z, (∫ y, SphereZonal.density hn 1 (z, y) * φ y ∂SpherePoisson.μ (d + 1))
            ∂SpherePoisson.μ (d + 1) := integral_congr_ae (ae_of_all _ hg_apply)
      _ = ∫ y, (∫ z, SphereZonal.density hn 1 (z, y) * φ y ∂SpherePoisson.μ (d + 1))
            ∂SpherePoisson.μ (d + 1) := integral_integral_swap hint_prod1
      _ = ∫ y, φ y ∂SpherePoisson.μ (d + 1) := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          have hm2 : (∫ z, SphereZonal.density hn 1 (z, y) ∂SpherePoisson.μ (d + 1)) = 1 := by
            simpa using (SphereZonal.density_masses hd1 (t := 1) zero_lt_one y).2
          rw [integral_mul_const, hm2, one_mul]
  have htot_eq : (ClosedCaps.sigma (d + 1)).real univ = SpherePoisson.area (d + 1) := by
    rw [sigma_eq_mu]; rfl
  have harea_pos : 0 < SpherePoisson.area (d + 1) := SpherePoisson.area_pos hn
  have hφ_lint : (∫⁻ y, ‖f y‖ₑ ∂ClosedCaps.sigma (d + 1)) =
      ENNReal.ofReal (∫ y, φ y ∂SpherePoisson.μ (d + 1)) := by
    rw [sigma_eq_mu (d + 1)]
    have h1 := (ofReal_integral_norm_eq_lintegral_eNorm hφ_int).symm
    have h2 : (∫ y, ‖φ y‖ ∂SpherePoisson.μ (d + 1)) = ∫ y, φ y ∂SpherePoisson.μ (d + 1) :=
      integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (norm_nonneg _))
    rw [h2] at h1
    rw [← h1]
    refine lintegral_congr fun y => ?_
    dsimp [φ]
    rw [Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
  rw [htot_eq, hφ_lint, ← ENNReal.ofReal_mul (inv_nonneg.mpr harea_pos.le), ← hg_mass]
  refine (continuous_nonneg_average_le_heatMaximal hd1 g hg_nn ξ).trans ?_
  apply iSup₂_le
  intro t ht
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn_pos : 0 < t_nn := ht
  have hint_prod2 : Integrable (fun p : SpherePoisson.S (d + 1) × SpherePoisson.S (d + 1) =>
      SphereZonal.density hn t (ξ, p.1) * SphereZonal.density hn 1 (p.1, p.2) * φ p.2)
      ((SpherePoisson.μ (d + 1)).prod (SpherePoisson.μ (d + 1))) := by
    let C_b := ‖SphereZonal.density hn t‖ * ‖SphereZonal.density hn 1‖
    refine ((integrable_const C_b).mul_prod hφ_int).mono' ?_ ?_
    · have hc12 : Continuous (fun p : SpherePoisson.S (d + 1) × SpherePoisson.S (d + 1) =>
          SphereZonal.density hn t (ξ, p.1) * SphereZonal.density hn 1 (p.1, p.2)) :=
        ((SphereZonal.density hn t).continuous.comp (continuous_const.prodMk continuous_fst)).mul
          (SphereZonal.density hn 1).continuous
      exact hc12.aestronglyMeasurable.mul (hφ_int.aestronglyMeasurable.comp_snd)
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (f p.2))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul ((SphereZonal.density hn t).norm_coe_le_norm (ξ, p.1))
        ((SphereZonal.density hn 1).norm_coe_le_norm p) (abs_nonneg _) (norm_nonneg _)
  have hck : (∫ z, SphereZonal.density hn t (ξ, z) * g z ∂SpherePoisson.μ (d + 1)) =
      ∫ y, SphereZonal.density hn (t + 1) (ξ, y) * φ y ∂SpherePoisson.μ (d + 1) := by
    calc (∫ z, SphereZonal.density hn t (ξ, z) * g z ∂SpherePoisson.μ (d + 1))
        = ∫ z, (∫ y, SphereZonal.density hn t (ξ, z) *
            SphereZonal.density hn 1 (z, y) * φ y ∂SpherePoisson.μ (d + 1))
            ∂SpherePoisson.μ (d + 1) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          rw [hg_apply z, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y => by ring)
      _ = ∫ y, (∫ z, SphereZonal.density hn t (ξ, z) *
            SphereZonal.density hn 1 (z, y) * φ y ∂SpherePoisson.μ (d + 1))
            ∂SpherePoisson.μ (d + 1) := integral_integral_swap hint_prod2
      _ = ∫ y, SphereZonal.density hn (t + 1) (ξ, y) * φ y ∂SpherePoisson.μ (d + 1) := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [integral_mul_const]
          have hcomp := SphereZonal.density_compose hd1 ht_nn_pos (t := 1) zero_lt_one ξ y
          rw [NNReal.coe_add, NNReal.coe_one] at hcomp
          exact congrArg (· * φ y) hcomp.symm
  rw [hck]
  have ht1_pos : 0 < t + 1 := by linarith
  let t1_nn : ℝ≥0 := ⟨t + 1, ht1_pos.le⟩
  have ht1_nn_pos : 0 < t1_nn := ht1_pos
  have hd_cont : Continuous (fun y => SphereZonal.density hn (t + 1) (ξ, y)) :=
    (SphereZonal.density hn (t + 1)).continuous.comp (continuous_const.prodMk continuous_id)
  have hint_t1 : Integrable (fun y => SphereZonal.density hn (t + 1) (ξ, y) * φ y)
      (SpherePoisson.μ (d + 1)) :=
    hφ_int.bdd_mul hd_cont.aestronglyMeasurable (.of_forall fun y =>
      (SphereZonal.density hn (t + 1)).norm_coe_le_norm (ξ, y))
  have hboch_lint : ENNReal.ofReal
      (∫ y, SphereZonal.density hn (t + 1) (ξ, y) * φ y ∂SpherePoisson.μ (d + 1)) =
      ∫⁻ y, ENNReal.ofReal (SphereZonal.density hn (t + 1) (ξ, y)) * ‖f y‖ₑ
        ∂ClosedCaps.sigma (d + 1) := by
    rw [sigma_eq_mu (d + 1)]
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm hint_t1
    have h2 : (∫ y, ‖SphereZonal.density hn (t + 1) (ξ, y) * φ y‖ ∂SpherePoisson.μ (d + 1)) =
        ∫ y, SphereZonal.density hn (t + 1) (ξ, y) * φ y ∂SpherePoisson.μ (d + 1) :=
      integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg
        (mul_nonneg (SphereZonal.density_nonnegative hd1 ht1_nn_pos ξ y) (norm_nonneg _)))
    rw [← h2, h1]
    refine lintegral_congr fun y => ?_
    have hd_nn : 0 ≤ SphereZonal.density hn (t + 1) (ξ, y) :=
      SphereZonal.density_nonnegative hd1 ht1_nn_pos ξ y
    rw [eNorm_mul, Real.eNorm_eq_ofReal hd_nn, Real.eNorm_eq_ofReal (norm_nonneg _),
      ofReal_norm]
  rw [hboch_lint]
  exact le_iSup₂_of_le (t + 1) ht1_pos le_rfl

/-! ## 3. Unconditional Pointwise Cap-to-Heat Majorization (`Theorem 2`) -/

/-- **Theorem 2 (Exact Constant `C₁(d)`, eq. (1.10)):**
For every integer `d ≥ 2` (`n = d + 1 ≥ 3`), every `f ∈ L¹(S^d, σ)`, and every `ξ ∈ S^d`,
`chordalCapMaximal (d + 1) f ξ ≤ ENNReal.ofReal (capHeatConstant d) * sphericalHeatMaximalAbs hn f ξ`. -/
theorem spherical_pointwise_comparison_exact {d : ℕ} (hd : 2 ≤ d)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    chordalCapMaximal (d + 1) f ξ ≤
      ENNReal.ofReal (capHeatConstant d) *
        sphericalHeatMaximalAbs (by omega : 2 ≤ d + 1) f ξ := by
  have hd_pos : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hn : 2 ≤ d + 1 := by omega
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  apply iSup₂_le
  intro r hr
  obtain ⟨hreal_pos, _, hmeas_fin⟩ := closed_measure_pos hn ξ hr.1 hr.2
  have hσ_inv : (σ (ClosedCaps.closed ξ r))⁻¹ =
      ENNReal.ofReal ((σ.real (ClosedCaps.closed ξ r))⁻¹) := by
    have hσ_eq : σ (ClosedCaps.closed ξ r) = ENNReal.ofReal (σ.real (ClosedCaps.closed ξ r)) :=
      (ENNReal.ofReal_toReal hmeas_fin).symm
    rw [hσ_eq, ← ENNReal.ofReal_inv_of_pos hreal_pos]
  change (σ (ClosedCaps.closed ξ r))⁻¹ * (∫⁻ y in ClosedCaps.closed ξ r, ‖f y‖ₑ ∂σ) ≤ _
  rw [hσ_inv]
  rcases lt_or_ge r √2 with h_acute | h_obtuse
  · -- Case 1: Acute cap (`0 < r < √2`, i.e., `0 < θ < π / 2`):
    let θ := 2 * Real.arcsin (r / 2)
    have hθ0 : 0 < θ := mul_pos two_pos (Real.arcsin_pos.mpr (by linarith [hr.1]))
    have hr_lt_sin : r / 2 < Real.sin (π / 4) := by rw [Real.sin_pi_div_four]; linarith
    have harcsin_lt : Real.arcsin (r / 2) < π / 4 :=
      (Real.arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).mpr hr_lt_sin
    have hθ_pi2 : θ < π / 2 := by dsimp [θ]; linarith
    have hrad : 2 * Real.sin (θ / 2) = r := by
      have hsqrt2_le2 : √2 ≤ (2 : ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      rw [show θ / 2 = Real.arcsin (r / 2) by dsimp [θ]; ring,
        Real.sin_arcsin (by linarith [hr.1]) (by linarith)]
      ring
    let τ_θ := Real.tan θ ^ 2 / (2 * (d : ℝ))
    have htan_pos : 0 < Real.tan θ := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ_pi2⟩)
    have hτ_pos : 0 < τ_θ := by dsimp [τ_θ]; positivity
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
    have harea_lb := (acute_cap_area_lower hd_pos hθ0 hθ_pi2.le ξ).1
    rw [hrad] at harea_lb
    have hunit_eq : unitSphereArea d / (d : ℝ) =
        π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
      unfold unitSphereArea
      rw [Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0)]
      have hG_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      field_simp [hd'.ne', hG_ne]
    -- Pointwise cap-kernel product lower bound on `ClosedCaps.closed ξ r`:
    have hpt : ∀ η ∈ ClosedCaps.closed ξ r,
        (σ.real (ClosedCaps.closed ξ r))⁻¹ ≤
          capHeatConstant d * ambientProjKernel d τ_θ ξ η := by
      intro η hη
      have hη' : η ∈ ClosedCaps.closed ξ (2 * Real.sin (θ / 2)) := by rwa [hrad]
      have hq_lb := acute_cap_q_tau_lower hd_pos hθ0 hθ_pi2 ξ η hη'
      have hsin_sq_le1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hsqrt_le : √(1 + Real.sin θ ^ 2) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
      have hprefac : 1 / (2 * √2) ≤ 1 / (2 * √(1 + Real.sin θ ^ 2)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
      have hq_lb2 : (1 / (2 * √2)) * ((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2) *
            (Real.sin θ) ^ (-(d : ℝ)) ≤ ambientProjKernel d τ_θ ξ η := by
        refine le_trans ?_ hq_lb
        gcongr
      rw [inv_le_iff_one_le_mul₀ hreal_pos]
      have hprod_lb : ((unitSphereArea d / (d : ℝ)) * (Real.sin θ) ^ d) *
            (capHeatConstant d *
              ((1 / (2 * √2)) * ((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2) *
                (Real.sin θ) ^ (-(d : ℝ)))) = 1 := by
        rw [hunit_eq]
        unfold capHeatConstant
        have hsin_cancel : (Real.sin θ) ^ d * (Real.sin θ) ^ (-(d : ℝ)) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hsin_pos, add_neg_cancel, Real.rpow_zero]
        have hpow_pi : ((d : ℝ) / (2 * rexp 1)) ^ ((d : ℝ) / 2) =
            π ^ ((d : ℝ) / 2) * ((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2) := by
          rw [← Real.mul_rpow pi_pos.le (by positivity)]
          congr 1; field_simp [pi_pos.ne']
        rw [hpow_pi]
        set P_pi := π ^ ((d : ℝ) / 2)
        set P_d := ((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2)
        set G_d := Real.Gamma ((d : ℝ) / 2 + 1)
        have hPpi_ne : P_pi ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
        have hPd_ne : P_d ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        have hGd_ne : G_d ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        have hsq2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        calc (P_pi / G_d * (Real.sin θ) ^ d) *
              ((2 * √2 * G_d / (P_pi * P_d)) *
                (1 / (2 * √2) * P_d * (Real.sin θ) ^ (-(d : ℝ))))
            = ((P_pi / G_d) * (2 * √2 * G_d / (P_pi * P_d)) * (1 / (2 * √2) * P_d)) *
                ((Real.sin θ) ^ d * (Real.sin θ) ^ (-(d : ℝ))) := by ring
          _ = 1 * 1 := by
              rw [hsin_cancel]
              congr 1
              field_simp [hPpi_ne, hPd_ne, hGd_ne, hsq2_ne]
          _ = 1 := one_mul 1
      have hC_pos := capHeatConstant_pos hd_pos
      calc (1 : ℝ)
          = ((unitSphereArea d / (d : ℝ)) * (Real.sin θ) ^ d) *
              (capHeatConstant d *
                ((1 / (2 * √2)) * ((d : ℝ) / (2 * π * rexp 1)) ^ ((d : ℝ) / 2) *
                  (Real.sin θ) ^ (-(d : ℝ)))) := hprod_lb.symm
        _ ≤ σ.real (ClosedCaps.closed ξ r) * (capHeatConstant d * ambientProjKernel d τ_θ ξ η) :=
            mul_le_mul harea_lb (mul_le_mul_of_nonneg_left hq_lb2 hC_pos.le)
              (mul_nonneg hC_pos.le (by positivity)) hreal_pos.le
        _ = (capHeatConstant d * ambientProjKernel d τ_θ ξ η) * σ.real (ClosedCaps.closed ξ r) :=
            mul_comm _ _
    have hmeas_cap : MeasurableSet (ClosedCaps.closed ξ r) := by
      rw [closed_eq_closedBall]; exact measurableSet_closedBall
    have hC_pos := capHeatConstant_pos hd_pos
    calc ENNReal.ofReal ((σ.real (ClosedCaps.closed ξ r))⁻¹) *
            (∫⁻ y in ClosedCaps.closed ξ r, ‖f y‖ₑ ∂σ)
        = ∫⁻ y in ClosedCaps.closed ξ r,
            ENNReal.ofReal ((σ.real (ClosedCaps.closed ξ r))⁻¹) * ‖f y‖ₑ ∂σ :=
          (lintegral_const_mul'' _ hf.aestronglyMeasurable.eNorm.restrict).symm
      _ ≤ ∫⁻ y in ClosedCaps.closed ξ r,
            (ENNReal.ofReal (capHeatConstant d) *
              ENNReal.ofReal (ambientProjKernel d τ_θ ξ y)) * ‖f y‖ₑ ∂σ := by
          refine setLIntegral_mono' hmeas_cap fun y hy => ?_
          rw [← ENNReal.ofReal_mul hC_pos.le]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpt y hy)) zero_le
      _ ≤ ∫⁻ y,
            (ENNReal.ofReal (capHeatConstant d) *
              ENNReal.ofReal (ambientProjKernel d τ_θ ξ y)) * ‖f y‖ₑ ∂σ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (capHeatConstant d) *
            ∫⁻ y, ENNReal.ofReal (ambientProjKernel d τ_θ ξ y) * ‖f y‖ₑ ∂σ := by
          simp_rw [mul_assoc]
          exact lintegral_const_mul'' _
            (((continuous_ambientProjKernel d hτ_pos).comp
              (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal.aemeasurable.mul
              hf.aestronglyMeasurable.eNorm)
      _ ≤ ENNReal.ofReal (capHeatConstant d) * sphericalHeatMaximalAbs hn f ξ := by
          gcongr
          exact ambient_gaussian_subordination hd hτ_pos f hf ξ
  · -- Case 2: Obtuse / hemispherical cap (`√2 ≤ r ≤ 2`):
    have harea_lb := obtuse_cap_area_lower hn ξ h_obtuse hr.2
    have htot_pos : 0 < σ.real univ := by
      change 0 < (ClosedCaps.sigma (d + 1)).real univ
      rw [sigma_eq_mu]
      exact SpherePoisson.area_pos hn
    have hinv_le : (σ.real (ClosedCaps.closed ξ r))⁻¹ ≤ 2 * (σ.real univ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hreal_pos]
      have hmul := mul_le_mul_of_nonneg_right harea_lb
        (mul_nonneg two_pos.le (inv_nonneg.mpr htot_pos.le))
      have h1 : (1 / 2 : ℝ) * σ.real univ * (2 * (σ.real univ)⁻¹) = 1 := by
        field_simp [htot_pos.ne']
      linarith
    have h2_le_C : (2 : ℝ) ≤ capHeatConstant d := two_le_capHeatConstant d hd_pos
    calc ENNReal.ofReal ((σ.real (ClosedCaps.closed ξ r))⁻¹) *
            (∫⁻ y in ClosedCaps.closed ξ r, ‖f y‖ₑ ∂σ)
        ≤ (ENNReal.ofReal 2 * ENNReal.ofReal ((σ.real univ)⁻¹)) *
            (∫⁻ y, ‖f y‖ₑ ∂σ) := by
          refine mul_le_mul ?_ (setLIntegral_le_lintegral _ _) zero_le zero_le
          rw [← ENNReal.ofReal_mul zero_le_two]
          exact ENNReal.ofReal_le_ofReal hinv_le
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal ((σ.real univ)⁻¹) * ∫⁻ y, ‖f y‖ₑ ∂σ) :=
          mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (capHeatConstant d) * sphericalHeatMaximalAbs hn f ξ :=
          mul_le_mul (ENNReal.ofReal_le_ofReal h2_le_C)
            (sphere_average_le_heatMaximalAbs hn f hf ξ) zero_le zero_le

/-- **Theorem 2 (`spherical_pointwise_comparison`, eq. (1.10)):**
For every ambient dimension `n ≥ 3`, `f ∈ L¹(S^{n-1}, σ)`, and `x ∈ S^{n-1}`,
`chordalCapMaximal n f x ≤ 2 √(π e) √(n - 1) · sphericalHeatMaximalAbs hn f x`. -/
theorem spherical_pointwise_comparison {n : ℕ} (hn : 3 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    chordalCapMaximal n f x ≤
      ENNReal.ofReal (2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ)) *
        sphericalHeatMaximalAbs (by omega : 2 ≤ n) f x := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  have h1 := spherical_pointwise_comparison_exact hd f hf x
  have hC := capHeatConstant_le d (by omega)
  simp only [Nat.add_sub_cancel]
  exact h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC) zero_le)

/-- **Theorem 2 (`SphericalPointwiseHeatComparison`, `Statement.lean`):**
Unconditional proof of `SphericalPointwiseHeatComparison` with explicit constant `C = 2 √(π e)`. -/
theorem sphericalPointwiseHeatComparison : SphericalPointwiseHeatComparison :=
  ⟨2 * √(π * rexp 1), by positivity, fun _ hn f hf x => spherical_pointwise_comparison hn f hf x⟩

/-! ## 4. Zonal Monotonicity of `p_t`, Reverse Domination, and `S¹`/`S²` Vitali Bounds (`Lemma 2.3`) -/

private theorem second_nonneg_at_hemisphere_min {f : ℝ → ℝ} {x : ℝ}
    (min : IsLocalMin f x) (c : ContinuousAt f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra! neg
  have max := isLocalMax_of_deriv_deriv_neg neg min.deriv_eq_zero c
  have eq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [min, max] with y low high using le_antisymm high low
  have z := eq.deriv.deriv_eq
  simp at z; linarith

/-- Parabolic minimum principle on the compact hemisphere `H_w = {x ∈ S^m : 0 ≤ ⟪x, w⟫}`
with nonnegative initial data and nonnegative values along the equator `⟪x, w⟫ = 0`. -/
theorem hemisphere_heat_nonnegative {m : ℕ} (w : E (m + 1)) (v : ℝ → E (m + 1) → ℝ)
    (T : ℝ) (Tp : 0 ≤ T)
    (joint : Continuous (fun p : ℝ × SpherePoisson.S (m + 1) => v p.1 p.2))
    (initial : ∀ x : SpherePoisson.S (m + 1), 0 ≤ ⟪(x : E (m + 1)), w⟫_ℝ → 0 ≤ v 0 x)
    (equator : ∀ t ∈ Icc 0 T, ∀ x : SpherePoisson.S (m + 1), ⟪(x : E (m + 1)), w⟫_ℝ = 0 → 0 ≤ v t x)
    (heat : ∀ t ∈ Icc 0 T, ∀ x : SpherePoisson.S (m + 1),
      HasDerivAt (fun s => v s x)
        (∑ j : Fin m, deriv (deriv (fun u =>
          v t (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u))) 0) t) :
    ∀ x : SpherePoisson.S (m + 1), 0 ≤ ⟪(x : E (m + 1)), w⟫_ℝ → 0 ≤ v T x := by
  intro x hxw
  by_contra! bad
  let ε := -v T x / (2 * (T + 1))
  have ep : 0 < ε := div_pos (neg_pos.mpr bad) (by linarith)
  let g (p : ℝ × SpherePoisson.S (m + 1)) := v p.1 p.2 + ε * p.1
  have gc : Continuous g := joint.add (continuous_const.mul continuous_fst)
  let H_w : Set (SpherePoisson.S (m + 1)) := {y | 0 ≤ ⟪(y : E (m + 1)), w⟫_ℝ}
  have hH_compact : IsCompact H_w :=
    (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)).isCompact
  let K := Icc (0 : ℝ) T ×ˢ H_w
  have memK : (T, x) ∈ K := ⟨⟨Tp, le_rfl⟩, hxw⟩
  obtain ⟨⟨t, z⟩, tz, attain⟩ :=
    (isCompact_Icc.prod hH_compact).exists_isMinOn ⟨(T, x), memK⟩ gc.continuousOn
  have minAt : g (t, z) ≤ g (T, x) := attain memK
  have eqε : ε * (2 * (T + 1)) = -v T x := by dsimp [ε]; field_simp
  have finalNeg : g (T, x) < 0 := by change v T x + ε * T < 0; nlinarith [mul_nonneg ep.le Tp]
  have valNeg : g (t, z) < 0 := minAt.trans_lt finalNeg
  have tpos : 0 < t := by
    apply lt_of_le_of_ne tz.1.1
    rintro rfl
    exact (not_lt_of_ge (initial z tz.2)) (by simpa [g] using valNeg)
  have hzw_pos : 0 < ⟪(z : E (m + 1)), w⟫_ℝ := by
    apply lt_of_le_of_ne tz.2
    intro h0
    have heq0 := equator t tz.1 z h0.symm
    have : 0 ≤ g (t, z) := by change 0 ≤ v t z + ε * t; nlinarith [ep.le, tz.1.1]
    exact (not_lt_of_ge this) valNeg
  have timeMin : IsMinOn (fun s : ℝ => v s z + ε * s) (Icc 0 T) t :=
    fun s hs => attain (show (s, z) ∈ K from ⟨hs, tz.2⟩)
  have trace : 0 ≤ ∑ j : Fin m, deriv (deriv (fun u =>
      v t (SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u))) 0 := by
    apply Finset.sum_nonneg
    intro j _
    let p : ℝ → SpherePoisson.S (m + 1) := fun u =>
      ⟨SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u,
        mem_sphere_zero_iff_norm.mpr (radialFrame_circle z j u)⟩
    have p0 : p 0 = z := Subtype.ext (by simp [p, SphereDimension.circle])
    have pc : Continuous p := continuous_induced_rng.mpr (show Continuous
      (fun u : ℝ => cos u • (z : E (m + 1)) + sin u • radialFrame z j.succ) by fun_prop)
    have hp_in_H : ∀ᶠ u : ℝ in 𝓝 0, p u ∈ H_w := by
      have hc_in : Continuous (fun u : ℝ => ⟪(p u : E (m + 1)), w⟫_ℝ) :=
        (continuous_subtype_val.comp pc).inner continuous_const
      have h0_pos : 0 < ⟪(p 0 : E (m + 1)), w⟫_ℝ := by rwa [p0]
      filter_upwards [hc_in.continuousAt.eventually (lt_mem_nhds h0_pos)] with u hu
      exact hu.le
    have mc : IsLocalMin (fun u : ℝ => v t (p u)) 0 := by
      filter_upwards [hp_in_H] with u hu
      change v t (p 0) ≤ v t (p u)
      rw [p0]
      have hz := attain (show (t, p u) ∈ K from ⟨tz.1, hu⟩)
      change v t z + ε * t ≤ v t (p u) + ε * t at hz
      linarith
    exact second_nonneg_at_hemisphere_min mc (joint.comp (continuous_const.prodMk pc)).continuousAt
  let L_tr := ∑ j : Fin m, deriv (deriv (fun u =>
    v t (SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u))) 0
  have dt : HasDerivAt (fun s : ℝ => v s z + ε * s) (L_tr + ε) t := by
    simpa only [L_tr, Pi.add_def, id_eq, mul_one] using
      (heat t tz.1 z).add ((hasDerivAt_id t).const_mul ε)
  have back : (0 : ℝ) - t ∈ posTangentConeAt (Icc 0 T) t :=
    sub_mem_posTangentConeAt_of_segment_subset (convex_Icc _ _ |>.segment_subset tz.1 ⟨le_rfl, Tp⟩)
  have slope := timeMin.isLocalMinOn.hasFDerivWithinAt_nonneg dt.hasFDerivAt.hasFDerivWithinAt back
  change 0 ≤ ((0 : ℝ) - t) • (L_tr + ε) at slope
  have plus : 0 < L_tr + ε := add_pos_of_nonneg_of_pos trace ep
  exact (not_le_of_gt (mul_pos tpos plus)) (by simpa using slope)

/-- Composition of a finite spherical-harmonic heat solution with any ambient linear isometry `L`
also solves the spherical heat equation along `radialFrame x`. -/
private theorem finite_heat_equation_comp_isometry {m : ℕ} {ι : Type*}
    (A : FiniteHeatData m ι) (L : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1))
    (x : SpherePoisson.S (m + 1)) (t : ℝ) :
    HasDerivAt (fun s => A.temperature s (L x))
      (∑ j : Fin m, deriv (deriv (fun u =>
        A.temperature t (L (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u)))) 0) t := by
  let x' : SpherePoisson.S (m + 1) := HallPoisson.onSphere L x
  let b : OrthonormalBasis (Fin (m + 1)) ℝ (E (m + 1)) := (radialFrame x).map L
  have hb0 : b 0 = (x' : E (m + 1)) := by
    dsimp [b, x', HallPoisson.onSphere]
    rw [radialFrame_zero]
  let eig (i : ι) : ℝ := (A.degree i : ℝ) * ((A.degree i : ℝ) + ((m + 1 : ℕ) : ℝ) - 2)
  have hdt : HasDerivAt (fun s => A.temperature s (L x))
      (∑ i ∈ A.terms, (-eig i * rexp (-eig i * t)) * A.mode i (L x)) t := by
    unfold FiniteHeatData.temperature
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hl : HasDerivAt (fun s : ℝ => -((A.degree i : ℝ) * (A.degree i + (m + 1 : ℝ) - 2)) * s)
        (-eig i) t := by
      dsimp [eig]; push_cast
      simpa using (hasDerivAt_id t).const_mul (-((A.degree i : ℝ) * (A.degree i + (m + 1 : ℝ) - 2)))
    refine (hl.exp.mul_const (A.mode i (L x))).congr_deriv ?_
    dsimp [eig]; push_cast; ring
  refine hdt.congr_deriv ?_
  have hc_mode : ∀ j : Fin m, ∀ i ∈ A.terms, ContDiff ℝ 2 (fun u : ℝ =>
      A.mode i (L (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u))) := by
    intro j i hi
    have ch : ContDiff ℝ 2 (A.mode i) :=
      contDiffOn_univ.mp (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).contDiffOn
    exact ch.comp (L.contDiff.comp (show ContDiff ℝ 2 (fun u : ℝ =>
      cos u • (x : E (m + 1)) + sin u • radialFrame x j.succ) by fun_prop))
  have hsum_j : ∀ j : Fin m,
      deriv (deriv (fun u => A.temperature t
        (L (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u)))) 0 =
      ∑ i ∈ A.terms, rexp (-eig i * t) *
        deriv (deriv (fun u => A.mode i
          (L (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u)))) 0 := by
    intro j
    have htemp_eq : (fun u => A.temperature t
        (L (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u))) =
        fun u => ∑ i ∈ A.terms, rexp (-eig i * t) * A.mode i
          (L (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u)) := by
      ext u; unfold FiniteHeatData.temperature; dsimp [eig]; push_cast; rfl
    rw [htemp_eq]
    have hd1_s : deriv (fun u => ∑ i ∈ A.terms, rexp (-eig i * t) * A.mode i
        (L (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u))) =
        fun u => ∑ i ∈ A.terms, rexp (-eig i * t) * deriv (fun s => A.mode i
          (L (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) s))) u := by
      ext u
      exact (HasDerivAt.fun_sum fun i hi =>
        (((hc_mode j i hi).differentiable (by norm_num) u).hasDerivAt.const_mul _)).deriv
    rw [hd1_s]
    exact (HasDerivAt.fun_sum fun i hi =>
      ((((hc_mode j i hi).deriv' : ContDiff ℝ 1 _).differentiable (by norm_num) 0).hasDerivAt.const_mul _)).deriv
  simp_rw [hsum_j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum]
  have hcirc_L : ∀ j : Fin m, ∀ u : ℝ,
      L (SphereDimension.circle (x : E (m + 1)) (radialFrame x j.succ) u) =
      SphereDimension.circle (x' : E (m + 1)) (b j.succ) u := by
    intro j u
    unfold SphereDimension.circle
    simp [b, x', HallPoisson.onSphere, map_add, map_smul]
  simp_rw [hcirc_L]
  have htr := angular_homogeneous_trace (A.degree i) x'
    ((harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)) _ (mem_univ _))
    (fun r hr => A.homogeneous i hi r x' hr) b hb0
  rw [htr]
  dsimp [eig, x', HallPoisson.onSphere]
  push_cast; ring

/-- **Zonal Monotonicity of `SphereZonal.density` (`Lemma 2.3`):**
For every `n ≥ 2`, `t > 0`, and `x₀, y₁, y₂ ∈ S^{n-1}`, if `⟪x₀, y₂⟫ ≤ ⟪x₀, y₁⟫`, then
`SphereZonal.density hn t (x₀, y₂) ≤ SphereZonal.density hn t (x₀, y₁)`. -/
theorem density_zonal_monotone {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x₀ y₁ y₂ : SpherePoisson.S n)
    (hinner : ⟪(x₀ : E n), (y₂ : E n)⟫_ℝ ≤ ⟪(x₀ : E n), (y₁ : E n)⟫_ℝ) :
    SphereZonal.density hn t (x₀, y₂) ≤ SphereZonal.density hn t (x₀, y₁) := by
  by_cases hy_eq : y₁ = y₂
  · rw [hy_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let w : E (m + 1) := (y₁ : E (m + 1)) - (y₂ : E (m + 1))
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hy_eq
    exact Subtype.ext (sub_eq_zero.mp h0)
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let L : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1) := Submodule.reflection (ℝ ∙ w)ᗮ
  have hLy₁ : HallPoisson.onSphere L y₁ = y₂ :=
    Subtype.ext (Submodule.reflection_sub ((unit_norm y₁).trans (unit_norm y₂).symm))
  have hy₁_in_H : 0 ≤ ⟪(y₁ : E (m + 1)), w⟫_ℝ := by
    have hnorm := norm_sub_sq_real (y₁ : E (m + 1)) (y₂ : E (m + 1))
    rw [unit_norm, unit_norm] at hnorm
    have h1 : ⟪(y₁ : E (m + 1)), w⟫_ℝ = 1 - ⟪(y₁ : E (m + 1)), (y₂ : E (m + 1))⟫_ℝ := by
      dsimp [w]; rw [inner_sub_right, real_inner_self_eq_norm_sq, unit_norm, one_pow]
    have hnn : 0 ≤ ‖(y₁ : E (m + 1)) - (y₂ : E (m + 1))‖ ^ 2 := sq_nonneg _
    linarith
  have hwx₀_nn : 0 ≤ ⟪w, (x₀ : E (m + 1))⟫_ℝ := by
    dsimp [w]
    rw [inner_sub_left, real_inner_comm (x₀ : E (m + 1)) (y₁ : E (m + 1)),
      real_inner_comm (x₀ : E (m + 1)) (y₂ : E (m + 1))]
    linarith
  -- Reflection formula `z - L z = (2 * ⟪z, w⟫ / ‖w‖²) • w`:
  have h_refl_diff : ∀ z : E (m + 1),
      z - L z = (2 * ⟪z, w⟫_ℝ / ‖w‖ ^ 2) • w := by
    intro z
    let α := ⟪z, w⟫_ℝ / ‖w‖ ^ 2
    let z_perp := z - α • w
    have hz_perp : z_perp ∈ (ℝ ∙ w)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp [z_perp, α]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hw_norm_pos.ne']; ring
    have hL_perp : L z_perp = z_perp := Submodule.reflection_mem_subspace_eq_self hz_perp
    have hL_w : L w = -w := Submodule.reflection_orthogonalComplement_singleton_eq_neg w
    have hz_split : z = z_perp + α • w := by dsimp [z_perp]; abel
    have hLz : L z = z_perp - α • w := by
      conv_lhs => rw [hz_split]
      rw [map_add, map_smul, hL_perp, hL_w, smul_neg, sub_eq_add_neg]
    calc z - L z = (z_perp + α • w) - (z_perp - α • w) := by
          rw [hLz]
          conv_lhs => enter [1]; rw [hz_split]
      _ = (2 * α) • w := by rw [two_mul, add_smul]; abel
      _ = (2 * ⟪z, w⟫_ℝ / ‖w‖ ^ 2) • w := by dsimp [α]; rw [mul_div_assoc]
  -- Continuous reflection comparison on `H_w`:
  have h_heatC_refl : ∀ φ : SpaceC m,
      (∀ z : SpherePoisson.S (m + 1), 0 ≤ ⟪(z : E (m + 1)), w⟫_ℝ →
        φ (HallPoisson.onSphere L z) ≤ φ z) →
      heatC hm ⟨t, ht.le⟩ φ y₂ ≤ heatC hm ⟨t, ht.le⟩ φ y₁ := by
    intro φ hφ_ord
    suffices h_eps : ∀ ε > 0, heatC hm ⟨t, ht.le⟩ φ y₂ ≤ heatC hm ⟨t, ht.le⟩ φ y₁ + 2 * ε by
      by_contra! hlt
      let δ := (heatC hm ⟨t, ht.le⟩ φ y₂ - heatC hm ⟨t, ht.le⟩ φ y₁) / 4
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have h_at_δ := h_eps δ hδ
      dsimp [δ] at h_at_δ
      linarith
    intro ε hε
    obtain ⟨ι, A, hnear⟩ := SpherePolynomial.uniform_harmonic_approximation hm φ (half_pos hε)
    let v (s : ℝ) (z : E (m + 1)) : ℝ := A.temperature s z - A.temperature s (L z) + ε
    have hv_cont : Continuous (fun p : ℝ × SpherePoisson.S (m + 1) => v p.1 p.2) := by
      have hc1 := A.continuous_temperature
      let L_sph : SpherePoisson.S (m + 1) → SpherePoisson.S (m + 1) :=
        fun z => ⟨L z, mem_sphere_zero_iff_norm.mpr ((L.norm_map _).trans (unit_norm z))⟩
      have hL_cont : Continuous L_sph :=
        (L.continuous.comp continuous_subtype_val).subtype_mk _
      have hc2 : Continuous (fun p : ℝ × SpherePoisson.S (m + 1) => A.temperature p.1 (L p.2)) :=
        hc1.comp (continuous_fst.prodMk (hL_cont.comp continuous_snd))
      exact (hc1.sub hc2).add continuous_const
    have hv_init : ∀ z : SpherePoisson.S (m + 1), 0 ≤ ⟪(z : E (m + 1)), w⟫_ℝ → 0 ≤ v 0 z := by
      intro z hzw
      dsimp [v]
      have h1 := (abs_lt.mp (hnear z)).1
      have h2 := (abs_lt.mp (hnear (HallPoisson.onSphere L z))).2
      change -(ε / 2) < A.temperature 0 z - φ z at h1
      change A.temperature 0 (L z) - φ (HallPoisson.onSphere L z) < ε / 2 at h2
      have h3 : φ (HallPoisson.onSphere L z) ≤ φ z := hφ_ord z hzw
      linarith
    have hv_eq : ∀ s ∈ Icc 0 t, ∀ z : SpherePoisson.S (m + 1),
        ⟪(z : E (m + 1)), w⟫_ℝ = 0 → 0 ≤ v s z := by
      intro s _ z hzw0
      have hz_orth : (z : E (m + 1)) ∈ (ℝ ∙ w)ᗮ :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hzw0
      have hLz : L z = z := Submodule.reflection_mem_subspace_eq_self hz_orth
      dsimp [v]; rw [hLz]; linarith
    have hv_heat : ∀ s ∈ Icc 0 t, ∀ z : SpherePoisson.S (m + 1),
        HasDerivAt (fun r => v r z)
          (∑ j : Fin m, deriv (deriv (fun u =>
            v s (SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u))) 0) s := by
      intro s _ z
      have h1 := (finite_heat_equation A.terms A.degree A.mode A.harmonic A.homogeneous z).2 s
      have h2 := finite_heat_equation_comp_isometry A L z s
      refine ((h1.sub h2).add (hasDerivAt_const s ε)).congr_deriv ?_
      rw [add_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcA : ContDiff ℝ 2 (fun u => A.temperature s
          (SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u)) := by
        unfold FiniteHeatData.temperature
        refine ContDiff.sum fun i hi => contDiff_const.mul ?_
        have ch : ContDiff ℝ 2 (A.mode i) :=
          contDiffOn_univ.mp (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).contDiffOn
        exact ch.comp (show ContDiff ℝ 2 (fun u : ℝ =>
          cos u • (z : E (m + 1)) + sin u • radialFrame z j.succ) by fun_prop)
      have hcL : ContDiff ℝ 2 (fun u => A.temperature s
          (L (SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u))) := by
        unfold FiniteHeatData.temperature
        refine ContDiff.sum fun i hi => contDiff_const.mul ?_
        have ch : ContDiff ℝ 2 (A.mode i) :=
          contDiffOn_univ.mp (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).contDiffOn
        exact ch.comp (L.contDiff.comp (show ContDiff ℝ 2 (fun u : ℝ =>
          cos u • (z : E (m + 1)) + sin u • radialFrame z j.succ) by fun_prop))
      let f₁ (u : ℝ) := A.temperature s
        (SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u)
      let f₂ (u : ℝ) := A.temperature s
        (L (SphereDimension.circle (z : E (m + 1)) (radialFrame z j.succ) u))
      have hd1_v : deriv (fun u => f₁ u - f₂ u + ε) = fun u => deriv f₁ u - deriv f₂ u := by
        ext u
        exact ((((hcA.differentiable (by norm_num) u).hasDerivAt.sub
          ((hcL.differentiable (by norm_num) u).hasDerivAt)).add
          (hasDerivAt_const u ε)).congr_deriv (by ring)).deriv
      change deriv (deriv f₁) 0 - deriv (deriv f₂) 0 = deriv (deriv (fun u => f₁ u - f₂ u + ε)) 0
      rw [hd1_v]
      exact ((((hcA.deriv' : ContDiff ℝ 1 _).differentiable (by norm_num) 0).hasDerivAt.sub
        (((hcL.deriv' : ContDiff ℝ 1 _).differentiable (by norm_num) 0).hasDerivAt)).deriv).symm
    have hv_t := hemisphere_heat_nonnegative w v t ht.le hv_cont hv_init hv_eq hv_heat y₁ hy₁_in_H
    dsimp [v] at hv_t
    have hLy₁_val : L y₁ = (y₂ : E (m + 1)) := congrArg Subtype.val hLy₁
    rw [hLy₁_val] at hv_t
    let t_nn : ℝ≥0 := ⟨t, ht.le⟩
    have hA_obs : A.temperature t y₁ = heatC hm t_nn (observedC 0 ⟨ι, A⟩) y₁ ∧
        A.temperature t y₂ = heatC hm t_nn (observedC 0 ⟨ι, A⟩) y₂ := by
      rw [heatC_on_finite]; exact ⟨rfl, rfl⟩
    have h_up := heatC_monotone hm t_nn (f := φ)
      (g := observedC 0 ⟨ι, A⟩ + ContinuousMap.const _ (ε / 2))
      (fun z => by change φ z ≤ A.temperature 0 z + ε / 2; linarith [(abs_lt.mp (hnear z)).1]) y₂
    have h_lo := heatC_monotone hm t_nn
      (f := observedC 0 ⟨ι, A⟩) (g := φ + ContinuousMap.const _ (ε / 2))
      (fun z => by change A.temperature 0 z ≤ φ z + ε / 2; linarith [(abs_lt.mp (hnear z)).2]) y₁
    rw [map_add, ContinuousMap.add_apply, heatC_constant hm t_nn (ε / 2),
      ContinuousMap.const_apply] at h_up h_lo
    linarith [hA_obs.1, hA_obs.2]
  -- Test against normalized radial tent bumps `φ_k` centered at `x₀`:
  let φ_seq (k : ℕ) : SpaceC m :=
    ⟨fun z => max (1 - ((k + 1 : ℕ) : ℝ) * ‖(z : E (m + 1)) - (x₀ : E (m + 1))‖ ^ 2) 0,
      (((continuous_const.sub (continuous_const.mul
        ((continuous_subtype_val.sub continuous_const).norm.pow 2)))).max continuous_const)⟩
  have hφ_ord : ∀ k : ℕ, ∀ z : SpherePoisson.S (m + 1), 0 ≤ ⟪(z : E (m + 1)), w⟫_ℝ →
      φ_seq k (HallPoisson.onSphere L z) ≤ φ_seq k z := by
    intro k z hzw
    dsimp [φ_seq, HallPoisson.onSphere]
    apply max_le_max_right 0
    have hin_diff : 0 ≤ ⟪(z : E (m + 1)), (x₀ : E (m + 1))⟫_ℝ -
        ⟪L z, (x₀ : E (m + 1))⟫_ℝ := by
      rw [← inner_sub_left, h_refl_diff z, real_inner_smul_left]
      exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hzw) (sq_nonneg _)) hwx₀_nn
    have hn1 := norm_sub_sq_real (z : E (m + 1)) (x₀ : E (m + 1))
    have hn2 := norm_sub_sq_real (L z) (x₀ : E (m + 1))
    rw [unit_norm, unit_norm] at hn1
    rw [L.norm_map, unit_norm, unit_norm] at hn2
    have hsq_le : ‖(z : E (m + 1)) - (x₀ : E (m + 1))‖ ^ 2 ≤ ‖L z - (x₀ : E (m + 1))‖ ^ 2 := by
      linarith
    have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hsq_le hk_nn]
  have hφ_nn : ∀ k z, 0 ≤ φ_seq k z := fun _ _ => le_max_right _ _
  have hφ_pos_mass : ∀ k : ℕ, 0 < ∫ z, φ_seq k z ∂SpherePoisson.μ (m + 1) := by
    intro k
    have hint : Integrable (φ_seq k) (SpherePoisson.μ (m + 1)) :=
      (φ_seq k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ ∫ z, φ_seq k z ∂SpherePoisson.μ (m + 1) := integral_nonneg (hφ_nn k)
    apply lt_of_le_of_ne hnn
    intro h0
    have hae := (integral_eq_zero_iff_of_nonneg (hφ_nn k) hint).mp h0.symm
    have hall := MeasureTheory.Measure.eq_of_ae_eq hae (φ_seq k).continuous continuous_const
    have hx0_val : φ_seq k x₀ = 0 := congrFun hall x₀
    have hx0_one : φ_seq k x₀ = 1 := by simp [φ_seq]
    linarith
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn_pos : 0 < t_nn := ht
  have h_approx : ∀ y : SpherePoisson.S (m + 1),
      Tendsto (fun k : ℕ =>
        (∫ z, φ_seq k z ∂SpherePoisson.μ (m + 1))⁻¹ * heatC hm t_nn (φ_seq k) y)
      atTop (𝓝 (SphereZonal.density hn t (x₀, y))) := by
    intro y
    rw [SphereZonal.density_symmetric hn ht x₀ y, Metric.tendsto_atTop]
    intro ε hε
    have hc_row : Continuous (fun z : SpherePoisson.S (m + 1) => SphereZonal.density hn t (y, z)) :=
      (SphereZonal.density hn t).continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc_row.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ ^ 2)
    refine ⟨K₀, fun k hk => ?_⟩
    let m_k := ∫ z, φ_seq k z ∂SpherePoisson.μ (m + 1)
    have hmk_pos := hφ_pos_mass k
    have hmk_ne : m_k ≠ 0 := hmk_pos.ne'
    have hφ_int : Integrable (φ_seq k) (SpherePoisson.μ (m + 1)) :=
      (φ_seq k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [SphereZonal.heatC_density hm ht_nn_pos y (φ_seq k), Real.dist_eq]
    have hdiff_id : m_k⁻¹ * (∫ z, SphereZonal.row hm (t_nn : ℝ) y z * φ_seq k z ∂SpherePoisson.μ (m + 1)) -
        SphereZonal.density hn t (y, x₀) =
        m_k⁻¹ * ∫ z, (SphereZonal.density hn t (y, z) - SphereZonal.density hn t (y, x₀)) *
          φ_seq k z ∂SpherePoisson.μ (m + 1) := by
      have hc_int : Integrable (fun z => SphereZonal.row hm (t_nn : ℝ) y z * φ_seq k z)
          (SpherePoisson.μ (m + 1)) :=
        ((SphereZonal.row hm (t_nn : ℝ) y).continuous.mul (φ_seq k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub : (∫ z, (SphereZonal.density hn t (y, z) - SphereZonal.density hn t (y, x₀)) *
          φ_seq k z ∂SpherePoisson.μ (m + 1)) =
          (∫ z, SphereZonal.row hm (t_nn : ℝ) y z * φ_seq k z ∂SpherePoisson.μ (m + 1)) -
          SphereZonal.density hn t (y, x₀) * m_k := by
        have hcongr : (fun z => (SphereZonal.density hn t (y, z) - SphereZonal.density hn t (y, x₀)) *
            φ_seq k z) =
            fun z => SphereZonal.row hm (t_nn : ℝ) y z * φ_seq k z -
              SphereZonal.density hn t (y, x₀) * φ_seq k z := by
          ext z; change _ = SphereZonal.density hn t (y, z) * φ_seq k z - _; ring
        rw [hcongr, integral_sub hc_int (hφ_int.const_mul _), integral_const_mul]
      rw [hsub]
      field_simp [hmk_ne]
    rw [hdiff_id, abs_mul, abs_of_pos (inv_pos.mpr hmk_pos)]
    have hpt_le : ∀ z : SpherePoisson.S (m + 1),
        |(SphereZonal.density hn t (y, z) - SphereZonal.density hn t (y, x₀)) * φ_seq k z| ≤
          (ε / 2) * φ_seq k z := by
      intro z
      rcases lt_or_ge (dist z x₀) δ with hlt | hge
      · rw [abs_mul, abs_of_nonneg (hφ_nn k z)]
        have hd_lt := hδ hlt
        rw [Real.dist_eq] at hd_lt
        exact mul_le_mul_of_nonneg_right hd_lt.le (hφ_nn k z)
      · rw [Subtype.dist_eq, dist_eq_norm] at hge
        have hsq_ge : δ ^ 2 ≤ ‖(z : E (m + 1)) - (x₀ : E (m + 1))‖ ^ 2 :=
          pow_le_pow_left₀ hδ_pos.le hge 2
        have h1_lt : 1 < (K₀ : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hK₀
        have hk1_ge : (K₀ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ ≤ k + 1)
        have hprod_ge : 1 ≤ ((k + 1 : ℕ) : ℝ) * ‖(z : E (m + 1)) - (x₀ : E (m + 1))‖ ^ 2 := by
          have hp1 := mul_le_mul_of_nonneg_right hk1_ge (sq_nonneg δ)
          have hp2 := mul_le_mul_of_nonneg_left hsq_ge (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
          linarith
        have hφ0 : φ_seq k z = 0 := by
          dsimp [φ_seq]
          exact max_eq_right (by linarith)
        rw [hφ0, mul_zero, abs_zero, mul_zero]
    have hint_diff : Integrable
        (fun z => |(SphereZonal.density hn t (y, z) - SphereZonal.density hn t (y, x₀)) * φ_seq k z|)
        (SpherePoisson.μ (m + 1)) :=
      (((hc_row.sub continuous_const).mul (φ_seq k).continuous).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_bound : |∫ z, (SphereZonal.density hn t (y, z) - SphereZonal.density hn t (y, x₀)) *
          φ_seq k z ∂SpherePoisson.μ (m + 1)| ≤ (ε / 2) * m_k := by
      calc |∫ z, (SphereZonal.density hn t (y, z) - SphereZonal.density hn t (y, x₀)) *
              φ_seq k z ∂SpherePoisson.μ (m + 1)|
          ≤ ∫ z, |(SphereZonal.density hn t (y, z) - SphereZonal.density hn t (y, x₀)) *
              φ_seq k z| ∂SpherePoisson.μ (m + 1) := abs_integral_le_integral_abs
        _ ≤ ∫ z, (ε / 2) * φ_seq k z ∂SpherePoisson.μ (m + 1) :=
            integral_mono hint_diff (hφ_int.const_mul _) hpt_le
        _ = (ε / 2) * m_k := integral_const_mul _ _
    calc m_k⁻¹ * |∫ z, (SphereZonal.density hn t (y, z) - SphereZonal.density hn t (y, x₀)) *
            φ_seq k z ∂SpherePoisson.μ (m + 1)|
        ≤ m_k⁻¹ * ((ε / 2) * m_k) := mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr hmk_pos.le)
      _ = ε / 2 := by field_simp [hmk_ne]
      _ < ε := half_lt_self hε
  exact le_of_tendsto_of_tendsto (h_approx y₂) (h_approx y₁) (Eventually.of_forall fun k =>
    mul_le_mul_of_nonneg_left (h_heatC_refl (φ_seq k) (hφ_ord k)) (inv_nonneg.mpr (hφ_pos_mass k).le))

/-- **Pointwise Reverse Domination (`Lemma 2.3`):**
By zonal monotonicity of `SphereZonal.density` and Cavalieri's layer-cake formula, for every
`n ≥ 2`, `f ∈ L¹(S^{n-1}, σ)`, and `x ∈ S^{n-1}`,
`sphericalHeatMaximalAbs hn f x ≤ chordalCapMaximal n f x`. -/
theorem sphericalHeatMaximalAbs_le_chordalCapMaximal {n : ℕ} (hn : 2 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphericalHeatMaximalAbs hn f x ≤ chordalCapMaximal n f x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let ν := σ.withDensity (fun y => ‖f y‖ₑ)
  apply iSup₂_le
  intro t ht
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn_pos : 0 < t_nn := ht
  let K (y : SpherePoisson.S (m + 1)) : ℝ := SphereZonal.density hn t (x, y)
  have hK_cont : Continuous K :=
    (SphereZonal.density hn t).continuous.comp (continuous_const.prodMk continuous_id)
  have hK_nn : ∀ y, 0 ≤ K y := fun y => SphereZonal.density_nonnegative hm ht_nn_pos x y
  have hK_meas : Measurable K := hK_cont.measurable
  have hK_int : Integrable K (SpherePoisson.μ (m + 1)) :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass1 : (∫⁻ y, ENNReal.ofReal (K y) ∂σ) = 1 := by
    have hσ_mu : σ = SpherePoisson.μ (m + 1) := toSphere_eq_mu (m + 1)
    rw [hσ_mu, ← ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ hK_nn)]
    have hm1 : (∫ y, K y ∂SpherePoisson.μ (m + 1)) = 1 :=
      (SphereZonal.density_masses hm ht_nn_pos x).1
    rw [hm1, ENNReal.ofReal_one]
  have hwithD : (∫⁻ y, ENNReal.ofReal (K y) * ‖f y‖ₑ ∂σ) = ∫⁻ y, ENNReal.ofReal (K y) ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hf.aestronglyMeasurable.eNorm
      hK_meas.ennreal_ofReal.aemeasurable]
    exact lintegral_congr fun y => mul_comm _ _
  have hlevel_le : ∀ s : ℝ,
      ν {y | s < K y} ≤ chordalCapMaximal (m + 1) f x * σ {y | s < K y} := by
    intro s
    let E_s : Set (SpherePoisson.S (m + 1)) := {y | s < K y}
    change ν E_s ≤ chordalCapMaximal (m + 1) f x * σ E_s
    rcases E_s.eq_empty_or_nonempty with hE_emp | hE_ne
    · simp [hE_emp]
    · have ⟨y₀, hy₀⟩ := hE_ne
      have hD_ne : ((fun y : SpherePoisson.S (m + 1) => ‖(y : E (m + 1)) - (x : E (m + 1))‖) '' E_s).Nonempty :=
        Set.Nonempty.image _ hE_ne
      have hE_open : IsOpen E_s := isOpen_lt continuous_const hK_cont
      have hx_in_E : x ∈ E_s := by
        have hin : ⟪(x : E (m + 1)), (y₀ : E (m + 1))⟫_ℝ ≤
            ⟪(x : E (m + 1)), (x : E (m + 1))⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq, unit_norm, one_pow]
          exact (real_inner_le_norm _ _).trans_eq (by rw [unit_norm, unit_norm, mul_one])
        exact lt_of_lt_of_le hy₀ (density_zonal_monotone hn ht x x y₀ hin)
      let D_set : Set ℝ := (fun y : SpherePoisson.S (m + 1) => ‖(y : E (m + 1)) - (x : E (m + 1))‖) '' E_s
      have hD_ub : ∀ d ∈ D_set, d ≤ 2 := by
        rintro _ ⟨y, _, rfl⟩
        calc ‖(y : E (m + 1)) - (x : E (m + 1))‖
            ≤ ‖(y : E (m + 1))‖ + ‖(x : E (m + 1))‖ := norm_sub_le _ _
          _ = 2 := by rw [unit_norm, unit_norm]; norm_num
      have hbdd : BddAbove D_set := ⟨2, hD_ub⟩
      let r_s := sSup D_set
      have hr_le2 : r_s ≤ 2 := csSup_le hD_ne hD_ub
      have hr_pos : 0 < r_s := by
        let i₀ : Fin m := ⟨0, hm⟩
        let γ (θ : ℝ) : SpherePoisson.S (m + 1) :=
          ⟨SphereDimension.circle (x : E (m + 1)) (radialFrame x i₀.succ) θ,
            mem_sphere_zero_iff_norm.mpr (radialFrame_circle x i₀ θ)⟩
        have hc_γ : Continuous γ := continuous_induced_rng.mpr (show Continuous
          (fun θ : ℝ => cos θ • (x : E (m + 1)) + sin θ • radialFrame x i₀.succ) by fun_prop)
        have hγ0 : γ 0 = x := Subtype.ext (by simp [γ, SphereDimension.circle])
        have hnhds : γ ⁻¹' E_s ∈ 𝓝 (0 : ℝ) :=
          (hE_open.preimage hc_γ).mem_nhds (by simpa [hγ0] using hx_in_E)
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        let θ₀ := min (δ / 2) 1
        have hθ₀_pos : 0 < θ₀ := lt_min (half_pos hδ_pos) zero_lt_one
        have hθ₀_le1 : θ₀ ≤ 1 := min_le_right _ _
        have hθ₀_ball : θ₀ ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ₀_pos]
          have : θ₀ ≤ δ / 2 := min_le_left _ _
          linarith
        have hγ_mem : γ θ₀ ∈ E_s := hball hθ₀_ball
        have hin_γ : ⟪(γ θ₀ : E (m + 1)), (x : E (m + 1))⟫_ℝ = cos θ₀ := by
          change ⟪SphereDimension.circle (x : E (m + 1)) (radialFrame x i₀.succ) θ₀,
            (x : E (m + 1))⟫_ℝ = cos θ₀
          unfold SphereDimension.circle
          have horth : ⟪radialFrame x i₀.succ, (x : E (m + 1))⟫_ℝ = 0 := by
            rw [← radialFrame_zero x]
            exact (radialFrame x).orthonormal.inner_eq_zero (Fin.succ_ne_zero i₀)
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, unit_norm, one_pow, horth]
          ring
        have hcos_lt1 : cos θ₀ < 1 := by
          rw [← Real.cos_zero]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
            (by linarith [Real.pi_gt_three]) hθ₀_pos
        have hnorm_sq_pos : 0 < ‖(γ θ₀ : E (m + 1)) - (x : E (m + 1))‖ ^ 2 := by
          have hn := norm_sub_sq_real (γ θ₀ : E (m + 1)) (x : E (m + 1))
          rw [unit_norm, unit_norm, hin_γ] at hn
          linarith
        have hnorm_pos : 0 < ‖(γ θ₀ : E (m + 1)) - (x : E (m + 1))‖ := by
          nlinarith [norm_nonneg ((γ θ₀ : E (m + 1)) - (x : E (m + 1)))]
        exact lt_of_lt_of_le hnorm_pos (le_csSup hbdd ⟨γ θ₀, hγ_mem, rfl⟩)
      have hsub_hi : E_s ⊆ ClosedCaps.closed x r_s :=
        fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
      have hsub_lo : ConeSurface.cap x r_s ⊆ E_s := by
        intro y hy
        change ‖(y : E (m + 1)) - (x : E (m + 1))‖ < r_s at hy
        obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hlt_norm⟩ := (lt_csSup_iff hbdd hD_ne).mp hy
        have hsq_le : ‖(y : E (m + 1)) - (x : E (m + 1))‖ ^ 2 ≤
            ‖(y₁ : E (m + 1)) - (x : E (m + 1))‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlt_norm.le 2
        have hn1 := norm_sub_sq_real (y : E (m + 1)) (x : E (m + 1))
        have hn2 := norm_sub_sq_real (y₁ : E (m + 1)) (x : E (m + 1))
        rw [unit_norm, unit_norm, real_inner_comm] at hn1 hn2
        have hin_le : ⟪(x : E (m + 1)), (y₁ : E (m + 1))⟫_ℝ ≤
            ⟪(x : E (m + 1)), (y : E (m + 1))⟫_ℝ := by linarith
        exact lt_of_lt_of_le hy₁ (density_zonal_monotone hn ht x y y₁ hin_le)
      obtain ⟨hnull_edge, _⟩ := ae_eq_set.mp (ClosedCaps.sphere_edge hn x r_s hr_pos.le hr_le2)
      have hsub_compl : ClosedCaps.closed x r_s \ E_s ⊆ ClosedCaps.closed x r_s \ ConeSurface.cap x r_s :=
        fun z hz => ⟨hz.1, fun h => hz.2 (hsub_lo h)⟩
      have hE_ae : E_s =ᵐ[σ] ClosedCaps.closed x r_s :=
        ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub_hi],
          measure_mono_null hsub_compl hnull_edge⟩
      have hσ_eq : σ E_s = σ (ClosedCaps.closed x r_s) := measure_congr hE_ae
      have hν_eq : ν E_s = ∫⁻ y in ClosedCaps.closed x r_s, ‖f y‖ₑ ∂σ := by
        dsimp [ν]
        rw [withDensity_apply _ hE_open.measurableSet]
        exact setLIntegral_congr hE_ae
      obtain ⟨_, hpos_cap, hfin_cap⟩ := closed_measure_pos hn x hr_pos hr_le2
      rw [hν_eq, hσ_eq]
      calc (∫⁻ y in ClosedCaps.closed x r_s, ‖f y‖ₑ ∂σ)
          = ((σ (ClosedCaps.closed x r_s))⁻¹ *
              ∫⁻ y in ClosedCaps.closed x r_s, ‖f y‖ₑ ∂σ) *
              σ (ClosedCaps.closed x r_s) := by
            rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hpos_cap.ne' hfin_cap, one_mul]
        _ ≤ chordalCapMaximal (m + 1) f x * σ (ClosedCaps.closed x r_s) := by
            gcongr
            exact le_iSup₂_of_le r_s ⟨hr_pos, hr_le2⟩ le_rfl
  have hmeas_tail : Measurable (fun s : ℝ => σ {y | s < K y}) :=
    Antitone.measurable fun s₁ s₂ hle => measure_mono fun y hy => lt_of_le_of_lt hle hy
  calc (∫⁻ y, ENNReal.ofReal (K y) * ‖f y‖ₑ ∂σ)
      = ∫⁻ y, ENNReal.ofReal (K y) ∂ν := hwithD
    _ = ∫⁻ s in Ioi (0 : ℝ), ν {y | s < K y} :=
        lintegral_eq_lintegral_meas_lt ν (ae_of_all _ hK_nn) hK_meas.aemeasurable
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), chordalCapMaximal (m + 1) f x * σ {y | s < K y} :=
        lintegral_mono hlevel_le
    _ = chordalCapMaximal (m + 1) f x * ∫⁻ s in Ioi (0 : ℝ), σ {y | s < K y} :=
        lintegral_const_mul _ hmeas_tail
    _ = chordalCapMaximal (m + 1) f x * ∫⁻ y, ENNReal.ofReal (K y) ∂σ := by
        rw [lintegral_eq_lintegral_meas_lt σ (ae_of_all _ hK_nn) hK_meas.aemeasurable]
    _ = chordalCapMaximal (m + 1) f x := by rw [hmass1, mul_one]

/-- **Pointwise Reverse Domination (`Lemma 2.3`):**
For every `n ≥ 2`, `f ∈ L¹(S^{n-1}, σ)`, and `x ∈ S^{n-1}`,
`sphericalHeatMaximal hn f x ≤ chordalCapMaximal n f x`. -/
theorem sphericalHeatMaximal_le_chordalCapMaximal {n : ℕ} (hn : 2 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphericalHeatMaximal hn f x ≤ chordalCapMaximal n f x :=
  (sphericalHeatMaximal_le_abs hn f x).trans
    (sphericalHeatMaximalAbs_le_chordalCapMaximal hn f hf x)

/-- Shared Vitali weak-type `(1, 1)` bound on `S^{n-1}` whenever `3×`-chordal cap dilations
satisfy `σ(closed b (min (3 r) 2)) ≤ D · σ(closed b r)`. -/
theorem vitali_chordal_weak_bound {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ (b : SpherePoisson.S n) {r : ℝ}, r ∈ Ioc (0 : ℝ) 2 →
      (ClosedCaps.sigma n).real (ClosedCaps.closed b (min (3 * r) 2)) ≤
        D * (ClosedCaps.sigma n).real (ClosedCaps.closed b r))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (_hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    weakL1 σ (chordalCapMaximal n f) ≤ ENNReal.ofReal D * ∫⁻ y, ‖f y‖ₑ ∂σ := by
  classical
  intro σ
  let ν := σ.withDensity (fun y => ‖f y‖ₑ)
  apply iSup₂_le
  intro a ha
  let t : Set (SpherePoisson.S n) := {x | ENNReal.ofReal a < chordalCapMaximal n f x}
  have hex : ∀ x ∈ t, ∃ r ∈ Ioc (0 : ℝ) 2,
      ENNReal.ofReal a < (σ (ClosedCaps.closed x r))⁻¹ *
        ∫⁻ y in ClosedCaps.closed x r, ‖f y‖ₑ ∂σ := by
    intro x hx
    change ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
      (σ (ClosedCaps.closed x r))⁻¹ * ∫⁻ y in ClosedCaps.closed x r, ‖f y‖ₑ ∂σ at hx
    obtain ⟨r, hr_lt⟩ := lt_iSup_iff.mp hx
    obtain ⟨hr, hlt⟩ := lt_iSup_iff.mp hr_lt
    exact ⟨r, hr, hlt⟩
  let rad (x : SpherePoisson.S n) : ℝ := if hx : x ∈ t then (hex x hx).choose else 1
  have hrad_mem : ∀ x ∈ t, rad x ∈ Ioc (0 : ℝ) 2 := by
    intro x hx; simp only [rad, hx, ↓reduceDIte]; exact (hex x hx).choose_spec.1
  have hrad_ineq : ∀ x ∈ t,
      ENNReal.ofReal a * σ (ClosedCaps.closed x (rad x)) ≤ ν (ClosedCaps.closed x (rad x)) := by
    intro x hx
    have hlt : ENNReal.ofReal a <
        (σ (ClosedCaps.closed x (rad x)))⁻¹ *
          ∫⁻ y in ClosedCaps.closed x (rad x), ‖f y‖ₑ ∂σ := by
      simp only [rad, hx, ↓reduceDIte]; exact (hex x hx).choose_spec.2
    have hr := hrad_mem x hx
    obtain ⟨_, hpos_m, hfin_m⟩ := closed_measure_pos hn x hr.1 hr.2
    have hmeas_c : MeasurableSet (ClosedCaps.closed x (rad x)) := by
      rw [closed_eq_closedBall]; exact measurableSet_closedBall
    dsimp [ν]
    rw [withDensity_apply _ hmeas_c]
    calc ENNReal.ofReal a * σ (ClosedCaps.closed x (rad x))
        ≤ ((σ (ClosedCaps.closed x (rad x)))⁻¹ *
            ∫⁻ y in ClosedCaps.closed x (rad x), ‖f y‖ₑ ∂σ) *
            σ (ClosedCaps.closed x (rad x)) :=
          mul_le_mul_of_nonneg_right hlt.le zero_le
      _ = ∫⁻ y in ClosedCaps.closed x (rad x), ‖f y‖ₑ ∂σ := by
          rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hpos_m.ne' hfin_m, one_mul]
  let B (x : SpherePoisson.S n) : Set (SpherePoisson.S n) := ClosedCaps.closed x (rad x)
  obtain ⟨u, hu_sub, u_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement B t rad 2 one_lt_two
      (fun x hx => (hrad_mem x hx).1.le) 2 (fun x hx => (hrad_mem x hx).2)
      (fun x hx => ⟨x, by simp [B, ClosedCaps.closed, (hrad_mem x hx).1.le]⟩)
  have u_count : u.Countable := u_disj.countable_of_nonempty_interior fun b hb => by
    refine ⟨b, mem_interior.mpr ⟨Metric.ball b (rad b), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (hrad_mem b (hu_sub hb)).1⟩⟩
    dsimp [B]; rw [closed_eq_closedBall]; exact Metric.ball_subset_closedBall
  have : Countable u := u_count.to_subtype
  have ht_sub : t ⊆ ⋃ b : u, ClosedCaps.closed b.1 (min (3 * rad b.1) 2) := by
    intro x hx
    obtain ⟨b, hb_u, hinter, hrad_le⟩ := hu_cov x hx
    refine mem_iUnion.mpr ⟨⟨b, hb_u⟩, ?_⟩
    have hinter_cb : (Metric.closedBall x (rad x) ∩ Metric.closedBall b (rad b)).Nonempty := by
      simpa only [B, closed_eq_closedBall] using hinter
    have hdist_le : dist x b ≤ rad x + rad b :=
      dist_le_add_of_nonempty_closedBall_inter_closedBall hinter_cb
    rw [Subtype.dist_eq, dist_eq_norm] at hdist_le
    have hnorm_le2 : ‖(x : E n) - (b : E n)‖ ≤ 2 := by
      calc ‖(x : E n) - (b : E n)‖ ≤ ‖(x : E n)‖ + ‖(b : E n)‖ := norm_sub_le _ _
        _ = 2 := by rw [unit_norm, unit_norm]; norm_num
    exact le_min (by linarith) hnorm_le2
  have hcap_doub : ∀ b : u,
      σ (ClosedCaps.closed b.1 (min (3 * rad b.1) 2)) ≤ ENNReal.ofReal D * σ (B b.1) := by
    intro b
    have hr := hrad_mem b.1 (hu_sub b.2)
    have h1 := hD b.1 hr
    dsimp [B]
    rw [← ENNReal.ofReal_toReal (measure_ne_top σ _),
      ← ENNReal.ofReal_toReal (measure_ne_top σ (ClosedCaps.closed b.1 (rad b.1))),
      ← ENNReal.ofReal_mul hD0]
    exact ENNReal.ofReal_le_ofReal h1
  have hpair_disj : Pairwise (Function.onFun Disjoint fun b : u => B b.1) :=
    fun b₁ b₂ hne => u_disj b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hB_meas : ∀ b : u, MeasurableSet (B b.1) := fun b => by
    dsimp [B]; rw [closed_eq_closedBall]; exact measurableSet_closedBall
  calc ENNReal.ofReal a * σ t
      ≤ ENNReal.ofReal a * σ (⋃ b : u, ClosedCaps.closed b.1 (min (3 * rad b.1) 2)) :=
        mul_le_mul_of_nonneg_left (measure_mono ht_sub) zero_le
    _ ≤ ENNReal.ofReal a * ∑' b : u, σ (ClosedCaps.closed b.1 (min (3 * rad b.1) 2)) :=
        mul_le_mul_of_nonneg_left (measure_iUnion_le _) zero_le
    _ = ∑' b : u, ENNReal.ofReal a * σ (ClosedCaps.closed b.1 (min (3 * rad b.1) 2)) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' b : u, ENNReal.ofReal a * (ENNReal.ofReal D * σ (B b.1)) :=
        ENNReal.tsum_le_tsum fun b => mul_le_mul_of_nonneg_left (hcap_doub b) zero_le
    _ = ENNReal.ofReal D * ∑' b : u, ENNReal.ofReal a * σ (B b.1) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => by ring
    _ ≤ ENNReal.ofReal D * ∑' b : u, ν (B b.1) :=
        mul_le_mul_of_nonneg_left
          (ENNReal.tsum_le_tsum fun b => hrad_ineq b.1 (hu_sub b.2)) zero_le
    _ = ENNReal.ofReal D * ν (⋃ b : u, B b.1) := by
        rw [measure_iUnion hpair_disj hB_meas]
    _ ≤ ENNReal.ofReal D * ν univ :=
        mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
    _ = ENNReal.ofReal D * ∫⁻ y, ‖f y‖ₑ ∂σ := by
        dsimp [ν]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- **`Lemma 2.3` on `S¹` (`n = 2`, Unconditional Vitali Weak `(1, 1)` Bound):**
For every `f ∈ L¹(S¹, σ)`, `weakL1 σ (chordalCapMaximal 2 f) ≤ (3 π / 2) ‖f‖₁ ≤ 5 ‖f‖₁`. -/
theorem circle_maximal_weak_bound
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    weakL1 σ (chordalCapMaximal 2 f) ≤ ENNReal.ofReal (3 * π / 2) * (∫⁻ y, ‖f y‖ₑ ∂σ) ∧
    weakL1 σ (chordalCapMaximal 2 f) ≤ ENNReal.ofReal 5 * (∫⁻ y, ‖f y‖ₑ ∂σ) := by
  intro σ
  have hd_ratio : ∀ (b : SpherePoisson.S 2) {r : ℝ}, r ∈ Ioc (0 : ℝ) 2 →
      (ClosedCaps.sigma 2).real (ClosedCaps.closed b (min (3 * r) 2)) ≤
        (3 * π / 2) * (ClosedCaps.sigma 2).real (ClosedCaps.closed b r) := by
    intro b r hr
    let s := min (3 * r) 2
    have hs0 : 0 ≤ s := le_min (by linarith [hr.1]) (by norm_num)
    have hs2 : s ≤ 2 := min_le_right _ _
    rw [ClosedCaps.formula (by norm_num : 2 ≤ 2) b hs0 hs2,
      ClosedCaps.formula (by norm_num : 2 ≤ 2) b hr.1.le hr.2]
    have hcap2 : ∀ u : ℝ, sphericalCapMeasure 2 u = unitSphereArea 1 * (2 * Real.arcsin (u / 2)) := by
      intro u
      unfold sphericalCapMeasure
      norm_num only [Nat.reduceSub, pow_zero, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_one]
    rw [hcap2 s, hcap2 r]
    have hArea_nn : 0 ≤ unitSphereArea 1 := by
      unfold unitSphereArea
      have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      positivity
    let φ := Real.arcsin (s / 2)
    let θ := Real.arcsin (r / 2)
    have hφ0 : 0 ≤ φ := Real.arcsin_nonneg.mpr (by positivity)
    have hφ_pi2 : φ ≤ π / 2 := Real.arcsin_le_pi_div_two _
    have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (by linarith [hr.1])
    have hsin_φ : Real.sin φ = s / 2 := Real.sin_arcsin (by linarith) (by linarith)
    have hsin_θ : Real.sin θ = r / 2 := Real.sin_arcsin (by linarith [hr.1]) (by linarith [hr.2])
    have hs_le_3r : s / 2 ≤ 3 * (r / 2) := by
      have : s ≤ 3 * r := min_le_left _ _
      linarith
    have hmul_sin : 2 / π * φ ≤ Real.sin φ := Real.mul_le_sin hφ0 hφ_pi2
    have hsin_le_θ : Real.sin θ ≤ θ := Real.sin_le hθ0
    have hφ_le : φ ≤ (3 * π / 2) * θ := by
      have h1 : 2 / π * φ ≤ 3 * θ := by
        calc 2 / π * φ ≤ Real.sin φ := hmul_sin
          _ = s / 2 := hsin_φ
          _ ≤ 3 * (r / 2) := hs_le_3r
          _ = 3 * Real.sin θ := by rw [hsin_θ]
          _ ≤ 3 * θ := mul_le_mul_of_nonneg_left hsin_le_θ (by norm_num)
      have hmul_pi := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ π / 2)
      have hcancel : π / 2 * (2 / π * φ) = φ := by field_simp [pi_pos.ne']
      rw [hcancel] at hmul_pi
      linarith
    calc unitSphereArea 1 * (2 * φ)
        ≤ unitSphereArea 1 * (2 * ((3 * π / 2) * θ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hArea_nn
      _ = (3 * π / 2) * (unitSphereArea 1 * (2 * θ)) := by ring
  have h1 := vitali_chordal_weak_bound (by norm_num : 2 ≤ 2) (by positivity) hd_ratio f hf
  have hpi_le : 3 * π / 2 ≤ 5 := by linarith [Real.pi_lt_d2]
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpi_le) zero_le)⟩

/-- **`Lemma 2.3` on `S²` (`n = 3`, Unconditional Vitali Weak `(1, 1)` Bound):**
For every `f ∈ L¹(S², σ)`, `weakL1 σ (chordalCapMaximal 3 f) ≤ 9 ‖f‖₁`. -/
theorem sphere2_maximal_weak_bound
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    weakL1 σ (chordalCapMaximal 3 f) ≤ ENNReal.ofReal 9 * ∫⁻ y, ‖f y‖ₑ ∂σ := by
  intro σ
  refine vitali_chordal_weak_bound (by norm_num : 2 ≤ 3) (by norm_num) ?_ f hf
  intro b r hr
  let s := min (3 * r) 2
  have hs0 : 0 ≤ s := le_min (by linarith [hr.1]) (by norm_num)
  have hs2 : s ≤ 2 := min_le_right _ _
  rw [ClosedCaps.formula (by norm_num : 2 ≤ 3) b hs0 hs2,
    ClosedCaps.formula (by norm_num : 2 ≤ 3) b hr.1.le hr.2,
    three_dimensional_cap s hs0 hs2, three_dimensional_cap r hr.1.le hr.2]
  have hArea_nn : 0 ≤ unitSphereArea 2 := by
    unfold unitSphereArea
    have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ) / 2)
    positivity
  have hs_le : s ≤ 3 * r := min_le_left _ _
  have hs_sq : s ^ 2 ≤ 9 * r ^ 2 := by
    calc s ^ 2 ≤ (3 * r) ^ 2 := pow_le_pow_left₀ hs0 hs_le 2
      _ = 9 * r ^ 2 := by ring
  calc unitSphereArea 2 * (s ^ 2 / 2)
      ≤ unitSphereArea 2 * (9 * r ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hArea_nn
    _ = 9 * (unitSphereArea 2 * (r ^ 2 / 2)) := by ring

/-- Unconditional weak-type `(1, 1)` bound for `sphericalHeatMaximal` on `S¹` (`n = 2`). -/
theorem circle_heat_maximal_weak_bound
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    weakL1 σ (sphericalHeatMaximal (by norm_num : 2 ≤ 2) f)
      ≤ ENNReal.ofReal 5 * ∫⁻ y, ‖f y‖ₑ ∂σ := by
  intro σ
  have hmono : weakL1 σ (sphericalHeatMaximal (by norm_num : 2 ≤ 2) f) ≤
      weakL1 σ (chordalCapMaximal 2 f) := by
    unfold weakL1
    refine iSup₂_mono fun a _ => mul_le_mul_of_nonneg_left (measure_mono fun x hx => ?_) zero_le
    exact lt_of_lt_of_le hx (sphericalHeatMaximal_le_chordalCapMaximal (by norm_num) f hf x)
  exact hmono.trans (circle_maximal_weak_bound f hf).2

/-- Unconditional weak-type `(1, 1)` bound for `sphericalHeatMaximal` on `S²` (`n = 3`). -/
theorem sphere2_heat_maximal_weak_bound
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    weakL1 σ (sphericalHeatMaximal (by norm_num : 2 ≤ 3) f)
      ≤ ENNReal.ofReal 9 * ∫⁻ y, ‖f y‖ₑ ∂σ := by
  intro σ
  have hmono : weakL1 σ (sphericalHeatMaximal (by norm_num : 2 ≤ 3) f) ≤
      weakL1 σ (chordalCapMaximal 3 f) := by
    unfold weakL1
    refine iSup₂_mono fun a _ => mul_le_mul_of_nonneg_left (measure_mono fun x hx => ?_) zero_le
    exact lt_of_lt_of_le hx (sphericalHeatMaximal_le_chordalCapMaximal (by norm_num) f hf x)
  exact hmono.trans (sphere2_maximal_weak_bound f hf)

/-! ## 5. Unconditional Operator-Norm Transfer (`Corollary 4`) -/

/-- Weak-`L¹` scaling helper: if `F ≤ c · G` pointwise (`c > 0`), then `weakL1 μ F ≤ c · weakL1 μ G`. -/
theorem weakL1_le_of_pointwise_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F G : X → ENNReal} {c : ℝ} (hc : 0 < c)
    (hFG : ∀ x, F x ≤ ENNReal.ofReal c * G x) :
    weakL1 μ F ≤ ENNReal.ofReal c * weakL1 μ G := by
  unfold weakL1
  apply iSup₂_le
  intro a ha
  have hsub : {x | ENNReal.ofReal a < F x} ⊆ {x | ENNReal.ofReal (a / c) < G x} := by
    intro x hx
    simp only [mem_setOf_eq] at hx ⊢
    by_contra! hle
    have hmul := (hFG x).trans (mul_le_mul_of_nonneg_left hle zero_le)
    rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ a hc.ne'] at hmul
    exact (not_lt_of_ge hmul) hx
  have hac_pos : 0 < a / c := div_pos ha hc
  have h_eq_a : ENNReal.ofReal a = ENNReal.ofReal c * ENNReal.ofReal (a / c) := by
    rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ a hc.ne']
  calc ENNReal.ofReal a * μ {x | ENNReal.ofReal a < F x}
      ≤ (ENNReal.ofReal c * ENNReal.ofReal (a / c)) * μ {x | ENNReal.ofReal (a / c) < G x} := by
        rw [← h_eq_a]
        exact mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ = ENNReal.ofReal c * (ENNReal.ofReal (a / c) * μ {x | ENNReal.ofReal (a / c) < G x}) :=
        mul_assoc _ _ _
    _ ≤ ENNReal.ofReal c * (⨆ b : ℝ, ⨆ _ : 0 < b, ENNReal.ofReal b * μ {x | ENNReal.ofReal b < G x}) := by
        gcongr
        exact le_iSup₂_of_le (a / c) hac_pos le_rfl

/-- **Corollary 4 (`sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound`):**
Unconditional operator-norm transfer across **all** ambient dimensions `n ≥ 2`:
if the spherical heat maximal operator satisfies `SphericalHeatMaximalWeakBound` (Theorem 3),
then the centered spherical-cap maximal operator satisfies `SphericalCapMaximalImproved` (Theorem 1). -/
theorem sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound
    (hHeat : SphericalHeatMaximalWeakBound) :
    SphericalCapMaximalImproved := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hHeat
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := max (5 / Real.log 2) (2 * √(π * rexp 1) * C₀)
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos (by norm_num) hlog2_pos) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  intro S σ f hf
  rcases eq_or_lt_of_le hn with rfl | hn3
  · -- Base case `n = 2` (`S¹`): proved unconditionally by `circle_maximal_weak_bound`!
    have hcirc := (circle_maximal_weak_bound f hf).2
    have h5_le : (5 : ℝ) ≤ C * √((2 - 1 : ℕ) : ℝ) * Real.log (2 : ℝ) := by
      norm_num only [Nat.reduceSub, Nat.cast_one, Real.sqrt_one, mul_one]
      have hC_ge : 5 / Real.log 2 ≤ C := le_max_left _ _
      calc (5 : ℝ) = (5 / Real.log 2) * Real.log 2 := (div_mul_cancel₀ 5 hlog2_pos.ne').symm
        _ ≤ C * Real.log 2 := mul_le_mul_of_nonneg_right hC_ge hlog2_pos.le
    exact hcirc.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h5_le) zero_le)
  · -- Dimensions `n ≥ 3` (`d = n - 1 ≥ 2`): combine Theorem 2 with `hHeat` applied to `‖f‖`:
    have hn3' : 3 ≤ n := hn3
    have hn2' : 2 ≤ n := by omega
    let g : S → ℂ := fun y => (‖f y‖ : ℂ)
    have hg_int : Integrable g σ := by
      refine ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hf.norm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      simp_rw [g, complex_ofReal_eNorm]
      exact hf.norm.2
    have hc_pos : 0 < 2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      positivity
    have hpt : ∀ x : S,
        chordalCapMaximal n f x ≤
          ENNReal.ofReal (2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ)) *
            sphericalHeatMaximal hn2' g x := by
      intro x
      rw [spherical_heat_maximal_forms_agree hn2' f hf x]
      exact spherical_pointwise_comparison hn3' f hf x
    have hscale := weakL1_le_of_pointwise_mul σ hc_pos hpt
    have hheat_g := hC₀ n hn2' g hg_int
    have hnorm_g : (∫⁻ y, ‖g y‖ₑ ∂σ) = ∫⁻ y, ‖f y‖ₑ ∂σ := by
      refine lintegral_congr fun y => ?_
      dsimp [g]
      rw [complex_ofReal_eNorm, Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
    rw [hnorm_g] at hheat_g
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hC_ge : 2 * √(π * rexp 1) * C₀ ≤ C := le_max_right _ _
    have hconst_le : (2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ)) * (C₀ * Real.log (n : ℝ)) ≤
        C * √((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      calc (2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ)) * (C₀ * Real.log (n : ℝ))
          = (2 * √(π * rexp 1) * C₀) * √((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by ring
        _ ≤ C * √((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _)) hlog_nn
    calc weakL1 σ (chordalCapMaximal n f)
        ≤ ENNReal.ofReal (2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ)) *
            weakL1 σ (sphericalHeatMaximal hn2' g) := hscale
      _ ≤ ENNReal.ofReal (2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ)) *
            (ENNReal.ofReal (C₀ * Real.log (n : ℝ)) * ∫⁻ y, ‖f y‖ₑ ∂σ) :=
          mul_le_mul_of_nonneg_left hheat_g zero_le
      _ = ENNReal.ofReal ((2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ)) * (C₀ * Real.log (n : ℝ))) *
            ∫⁻ y, ‖f y‖ₑ ∂σ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le]
      _ ≤ ENNReal.ofReal (C * √((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) * ∫⁻ y, ‖f y‖ₑ ∂σ :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hconst_le) zero_le

end SphericalMaximal
