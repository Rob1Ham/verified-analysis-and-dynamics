import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Smooth Two-Torus Domain Geometry in `ℂ³` and Compact Perturbation Localization

This module formalizes §2 (Theorem 1.1) of the accompanying white paper unconditionally in Lean 4 / Mathlib4:
1. Explicit construction of a `C^∞` convex even smoothing `χ_η : ℝ → ℝ` of `|·|` at scale `η > 0`
   via `ContDiffBump (0 : ℝ)` and `intervalIntegral`, satisfying `|t| ≤ χ_η(t) ≤ |t| + η`,
   `|deriv χ_η t| ≤ 1`, and `χ_η(t) = |t|` for `|t| ≥ η`.
2. Smooth two-torus domain geometry in `ℝ⁴` and `ℂ³` (`EuclideanSpace ℂ (Fin 3)`):
   center distance `d² = 83/25 < 4`, positive fiber bounds `3/2 < u₁, u₂ < 5` on `{m ≤ 0}`,
   nonvanishing gradient `∇m ≠ 0` everywhere on `{m ≥ 0}`, orthogonal axial decomposition
   `m = ‖Y‖² - H(v)` with `H > 0` on `[-d/2, d/2]`, path-connectedness, openness, boundedness,
   and `C^∞` boundary regularity (`fderiv ℝ M ≠ 0` everywhere on `frontier D = {M = 0}`).
3. Exact planar projection `π_z(D) = G = U₁ ∪ U₂`, compact localization of the perturbation locus
   inside `K ⋐ G`, witness disk separation (`closedBall ζ (1/200) ⊆ G \ K` on `frontier V`),
   and explicit axial surface-area and total-variation bounds (`< 16π√22`, `< 200`, `< 1000`).
-/

noncomputable section

open Set MeasureTheory Filter Real intervalIntegral Metric
open scoped Topology ContDiff

namespace SzegoFixedPoleSmooth

/-- Smoothing scale `η = 1 / 10000`. -/
def etaSmooth : ℝ := 1 / 10000

/-- First disk center `c₁ = √3 / 2` in `ℂ`. -/
def c1Center : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)

/-- Second disk center `c₂ = -√3 / 2` in `ℂ`. -/
def c2Center : ℂ := ((-(Real.sqrt 3 / 2) : ℝ) : ℂ)

/-- Squared center distance `d² = 3 + 8/25 = 83/25` in `ℝ⁴`. -/
def dSq : ℝ := 83 / 25

/-- Euclidean center distance `d = √(83/25)` in `ℝ⁴`. -/
def dDist : ℝ := Real.sqrt dSq

/-! ## 1. Explicit `C^∞` Convex Even Smoothing of `|·|` -/

/-- Specification of an admissible `C^∞` convex even smoothing `χ` of `|·|` at scale `η > 0`. -/
structure AdmissibleSmoothing (η : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  convex : ConvexOn ℝ Set.univ χ
  even : ∀ t : ℝ, χ (-t) = χ t
  lower : ∀ t : ℝ, |t| ≤ χ t
  upper : ∀ t : ℝ, χ t ≤ |t| + η
  deriv_bound : ∀ t : ℝ, |deriv χ t| ≤ 1
  eq_abs_outside : ∀ t : ℝ, η ≤ |t| → χ t = |t|

private lemma contDiff_infty_of_hasDerivAt {f g : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ f := by
  have hdf : Differentiable ℝ f := fun x => (hderiv x).differentiableAt
  have hdeq : deriv f = g := funext fun x => (hderiv x).deriv
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hdf.continuous
  | succ k _ =>
    change ContDiff ℝ ((k : ℕ∞) + 1) f
    rw [contDiff_succ_iff_deriv]
    refine ⟨hdf, by simp, ?_⟩
    rw [hdeq]
    exact hg.of_le (by simp)

/-- Unnormalized `C^∞` symmetric bump on `(-η, η)` equal to `1` on `[-η/2, η/2]`. -/
def rawBump (η : ℝ) (hη : 0 < η) : ContDiffBump (0 : ℝ) :=
  ⟨η / 2, η, by linarith, by linarith⟩

lemma rawBump_integral_pos {η : ℝ} (hη : 0 < η) :
    0 < ∫ u in (-η)..η, (rawBump η hη) u := by
  let φ := rawBump η hη
  have hle1 : -η ≤ -(η / 2) := by linarith
  have hle2 : -(η / 2) ≤ η / 2 := by linarith
  have hle3 : η / 2 ≤ η := by linarith
  have hint1 : IntervalIntegrable φ volume (-η) (-(η / 2)) :=
    φ.continuous.intervalIntegrable _ _
  have hint2 : IntervalIntegrable φ volume (-(η / 2)) (η / 2) :=
    φ.continuous.intervalIntegrable _ _
  have hint3 : IntervalIntegrable φ volume (η / 2) η :=
    φ.continuous.intervalIntegrable _ _
  have hint12 : IntervalIntegrable φ volume (-η) (η / 2) := hint1.trans hint2
  rw [← integral_add_adjacent_intervals hint12 hint3,
      ← integral_add_adjacent_intervals hint1 hint2]
  have hnn1 : 0 ≤ ∫ u in (-η)..(-(η / 2)), φ u :=
    integral_nonneg hle1 (fun u _ => φ.nonneg)
  have hnn3 : 0 ≤ ∫ u in (η / 2)..η, φ u :=
    integral_nonneg hle3 (fun u _ => φ.nonneg)
  have hmid : ∫ u in (-(η / 2))..(η / 2), φ u = η := by
    have heq : EqOn φ (fun _ => (1 : ℝ)) (Set.uIcc (-(η / 2)) (η / 2)) := by
      intro u hu
      rw [Set.uIcc_of_le hle2] at hu
      apply φ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact hu
    rw [integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    linarith
  linarith

/-- Normalized `C^∞` even probability density supported in `(-η, η)`. -/
def smoothBumpDensity (η : ℝ) (hη : 0 < η) (u : ℝ) : ℝ :=
  (rawBump η hη) u / ∫ s in (-η)..η, (rawBump η hη) s

/-- Odd `C^∞` transition derivative `σ_η(s) = 2 ∫_0^s ρ_η(u) du`. -/
def smoothSign (η : ℝ) (hη : 0 < η) (s : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..s, smoothBumpDensity η hη u

/-- Explicit `C^∞` convex even smoothing `χ_η(t)` of `|t|` at scale `η > 0`. -/
def smoothAbs (η : ℝ) (hη : 0 < η) (t : ℝ) : ℝ :=
  η - (∫ s in (0 : ℝ)..η, smoothSign η hη s) + ∫ s in (0 : ℝ)..t, smoothSign η hη s

theorem smoothAbs_admissible {η : ℝ} (hη : 0 < η) :
    AdmissibleSmoothing η (smoothAbs η hη) := by
  let φ := rawBump η hη
  let I₀ := ∫ s in (-η)..η, φ s
  have hI₀ : 0 < I₀ := rawBump_integral_pos hη
  let ρ := smoothBumpDensity η hη
  have hρ_smooth : ContDiff ℝ ∞ ρ := φ.contDiff.div_const I₀
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  have hρ_nonneg : ∀ u, 0 ≤ ρ u := fun u => div_nonneg φ.nonneg hI₀.le
  have hρ_even : ∀ u, ρ (-u) = ρ u := by
    intro u
    change φ (-u) / I₀ = φ u / I₀
    rw [φ.neg]
  have hρ_zero : ∀ u, η ≤ |u| → ρ u = 0 := by
    intro u hu
    simp only [ρ, smoothBumpDensity, div_eq_zero_iff]
    left
    by_contra hne
    have hmem : u ∈ Function.support φ := hne
    rw [φ.support_eq] at hmem
    change u ∈ Metric.ball (0 : ℝ) η at hmem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    linarith
  have hρ_half : ∫ u in (0 : ℝ)..η, ρ u = 1 / 2 := by
    have htot : ∫ u in (-η)..η, ρ u = 1 := by
      change (∫ u in (-η)..η, φ u / I₀) = 1
      simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
      exact mul_inv_cancel₀ hI₀.ne'
    have hsplit : (∫ u in (-η)..(0 : ℝ), ρ u) + (∫ u in (0 : ℝ)..η, ρ u) =
        ∫ u in (-η)..η, ρ u :=
      integral_add_adjacent_intervals (hρ_cont.intervalIntegrable _ _)
        (hρ_cont.intervalIntegrable _ _)
    have hleft : ∫ u in (-η)..(0 : ℝ), ρ u = ∫ u in (0 : ℝ)..η, ρ u := by
      have hneg := integral_comp_neg (f := ρ) (a := (0 : ℝ)) (b := η)
      simp only [neg_zero, hρ_even] at hneg
      exact hneg.symm
    linarith
  let σ := smoothSign η hη
  have hσ_deriv : ∀ s : ℝ, HasDerivAt σ (2 * ρ s) s := by
    intro s
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hρ_cont.intervalIntegrable (0 : ℝ) s)
      (hρ_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hρ_cont.continuousAt
    exact hd.const_mul (2 : ℝ)
  have hσ_smooth : ContDiff ℝ ∞ σ :=
    contDiff_infty_of_hasDerivAt hσ_deriv (contDiff_const.mul hρ_smooth)
  have hσ_cont : Continuous σ := hσ_smooth.continuous
  have hσ_mono : Monotone σ := by
    apply monotone_of_deriv_nonneg (fun s => (hσ_deriv s).differentiableAt)
    intro s
    rw [(hσ_deriv s).deriv]
    exact mul_nonneg (by norm_num) (hρ_nonneg s)
  have hσ_odd : ∀ s : ℝ, σ (-s) = -σ s := by
    intro s
    change 2 * (∫ u in (0 : ℝ)..(-s), ρ u) = -(2 * ∫ u in (0 : ℝ)..s, ρ u)
    have hneg := integral_comp_neg (f := ρ) (a := (0 : ℝ)) (b := s)
    simp only [neg_zero, hρ_even] at hneg
    have hsym := intervalIntegral.integral_symm (-s) (0 : ℝ) (f := ρ) (μ := volume)
    linarith
  have hσ_zero : σ 0 = 0 := by simp [σ, smoothSign]
  have hσ_ge_eta : ∀ s : ℝ, η ≤ s → σ s = 1 := by
    intro s hs
    change 2 * (∫ u in (0 : ℝ)..s, ρ u) = 1
    rw [← integral_add_adjacent_intervals (hρ_cont.intervalIntegrable 0 η)
      (hρ_cont.intervalIntegrable η s)]
    have htail : ∫ u in η..s, ρ u = 0 := by
      have heq : EqOn ρ (fun _ => (0 : ℝ)) (Set.uIcc η s) := by
        intro u hu
        rw [Set.uIcc_of_le hs] at hu
        exact hρ_zero u (le_trans hu.1 (le_abs_self u))
      rw [integral_congr heq, intervalIntegral.integral_zero]
    rw [hρ_half, htail]
    ring
  have hσ_le_neg_eta : ∀ s : ℝ, s ≤ -η → σ s = -1 := by
    intro s hs
    have h1 : η ≤ -s := by linarith
    have h2 := hσ_ge_eta (-s) h1
    have h3 := hσ_odd s
    linarith
  have hσ_bound : ∀ s : ℝ, |σ s| ≤ 1 := by
    intro s
    rcases le_total (-η) s with hlo | hlo
    · rcases le_total s η with hhi | hhi
      · rw [abs_le]
        exact ⟨by linarith [hσ_mono hlo, hσ_le_neg_eta (-η) le_rfl],
               by linarith [hσ_mono hhi, hσ_ge_eta η le_rfl]⟩
      · rw [hσ_ge_eta s hhi, abs_one]
    · rw [hσ_le_neg_eta s hlo, abs_neg, abs_one]
  let χ := smoothAbs η hη
  have hχ_deriv : ∀ t : ℝ, HasDerivAt χ (σ t) t := by
    intro t
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hσ_cont.intervalIntegrable (0 : ℝ) t)
      (hσ_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hσ_cont.continuousAt
    exact hd.const_add (η - ∫ s in (0 : ℝ)..η, σ s)
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    contDiff_infty_of_hasDerivAt hχ_deriv hσ_smooth
  have hχ_diff : Differentiable ℝ χ := fun t => (hχ_deriv t).differentiableAt
  have hχ_deriv_eq : deriv χ = σ := funext fun t => (hχ_deriv t).deriv
  have hχ_convex : ConvexOn ℝ Set.univ χ := by
    have hm : Monotone (deriv χ) := by rw [hχ_deriv_eq]; exact hσ_mono
    exact hm.convexOn_univ_of_deriv hχ_diff
  have hχ_even : ∀ t : ℝ, χ (-t) = χ t := by
    intro t
    change (η - ∫ s in (0 : ℝ)..η, σ s) + (∫ s in (0 : ℝ)..(-t), σ s) =
      (η - ∫ s in (0 : ℝ)..η, σ s) + (∫ s in (0 : ℝ)..t, σ s)
    have hneg := integral_comp_neg (f := σ) (a := (0 : ℝ)) (b := t)
    simp only [neg_zero, hσ_odd, intervalIntegral.integral_neg] at hneg
    have hsym := intervalIntegral.integral_symm (-t) (0 : ℝ) (f := σ) (μ := volume)
    linarith
  have hχ_ge_eta : ∀ t : ℝ, η ≤ t → χ t = t := by
    intro t ht
    change (η - ∫ s in (0 : ℝ)..η, σ s) + (∫ s in (0 : ℝ)..t, σ s) = t
    rw [← integral_add_adjacent_intervals (hσ_cont.intervalIntegrable 0 η)
      (hσ_cont.intervalIntegrable η t)]
    have htail : ∫ s in η..t, σ s = t - η := by
      have heq : EqOn σ (fun _ => (1 : ℝ)) (Set.uIcc η t) := by
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact hσ_ge_eta s hs.1
      rw [integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hχ_outside : ∀ t : ℝ, η ≤ |t| → χ t = |t| := by
    intro t ht
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht ⊢
      exact hχ_ge_eta t ht
    · rw [abs_of_nonpos h0] at ht ⊢
      change χ t = -t
      rw [← hχ_even t]
      exact hχ_ge_eta (-t) ht
  have hχ_nonneg_bounds : ∀ t : ℝ, 0 ≤ t → t ≤ χ t ∧ χ t ≤ t + η := by
    intro t ht
    rcases le_total t η with hle | hge
    · have hftc : (∫ s in t..η, (σ s - 1)) = (χ η - η) - (χ t - t) := by
        apply integral_eq_sub_of_hasDerivAt (f := fun s => χ s - s)
        · intro s _
          exact (hχ_deriv s).sub (hasDerivAt_id s)
        · exact (hσ_cont.sub continuous_const).intervalIntegrable t η
      have hχε : χ η = η := hχ_ge_eta η le_rfl
      have hdiff : χ t - t = ∫ s in t..η, (1 - σ s) := by
        have hneg : -(∫ s in t..η, (σ s - 1)) = ∫ s in t..η, (1 - σ s) := by
          rw [← intervalIntegral.integral_neg]
          congr 1; ext s; ring
        linarith
      have h0le : 0 ≤ ∫ s in t..η, (1 - σ s) := by
        apply integral_nonneg hle
        intro s _
        have hb := (abs_le.mp (hσ_bound s)).2
        linarith
      have hle_eta : ∫ s in t..η, (1 - σ s) ≤ ∫ _s in t..η, (1 : ℝ) := by
        apply integral_mono_on hle ((continuous_const.sub hσ_cont).intervalIntegrable t η)
          (continuous_const.intervalIntegrable t η)
        intro s hs
        dsimp only [Pi.sub_apply]
        have hs0 : 0 ≤ s := le_trans ht hs.1
        have hσ0 : 0 ≤ σ s := by rw [← hσ_zero]; exact hσ_mono hs0
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle_eta
      rw [← hdiff] at h0le hle_eta
      exact ⟨by linarith, by linarith⟩
    · rw [hχ_ge_eta t hge]
      exact ⟨le_rfl, by linarith⟩
  refine ⟨hχ_smooth, hχ_convex, hχ_even, ?_, ?_, ?_, hχ_outside⟩
  · intro t
    change |t| ≤ χ t
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
      exact (hχ_nonneg_bounds t h0).1
    · rw [abs_of_nonpos h0, ← hχ_even t]
      exact (hχ_nonneg_bounds (-t) (by linarith)).1
  · intro t
    change χ t ≤ |t| + η
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
      exact (hχ_nonneg_bounds t h0).2
    · rw [abs_of_nonpos h0, ← hχ_even t]
      exact (hχ_nonneg_bounds (-t) (by linarith)).2
  · intro t
    change |deriv χ t| ≤ 1
    rw [hχ_deriv_eq]
    exact hσ_bound t

theorem smooth_abs_smoothing_exists {η : ℝ} (hη : 0 < η) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧
      ConvexOn ℝ Set.univ χ ∧
      (∀ t : ℝ, χ (-t) = χ t) ∧
      (∀ t : ℝ, |t| ≤ χ t ∧ χ t ≤ |t| + η) ∧
      (∀ t : ℝ, |deriv χ t| ≤ 1) ∧
      (∀ t : ℝ, η ≤ |t| → χ t = |t|) := by
  have h := smoothAbs_admissible hη
  exact ⟨smoothAbs η hη, h.smooth, h.convex, h.even,
    fun t => ⟨h.lower t, h.upper t⟩, h.deriv_bound, h.eq_abs_outside⟩

/-- Canonical `C^∞` smoothing `χ₀` at scale `η = 1 / 10000`. -/
def canonicalChi : ℝ → ℝ := smoothAbs etaSmooth (by norm_num [etaSmooth])

lemma canonicalChi_admissible : AdmissibleSmoothing etaSmooth canonicalChi :=
  smoothAbs_admissible (by norm_num [etaSmooth])

/-! ## 2. Defining Functions in `ℝ⁴` and `ℂ³` -/

/-- First unit ball quadratic defining function `f₁(X) = |z - c₁|² + |u - b₁|² - 1` in `ℝ⁴`. -/
def ballFunc1 (x₁ x₂ u₁ u₂ : ℝ) : ℝ :=
  (x₁ - Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 + (u₁ - 3) ^ 2 + (u₂ - 17 / 5) ^ 2 - 1

/-- Second unit ball quadratic defining function `f₂(X) = |z - c₂|² + |u - b₂|² - 1` in `ℝ⁴`. -/
def ballFunc2 (x₁ x₂ u₁ u₂ : ℝ) : ℝ :=
  (x₁ + Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 + (u₁ - 17 / 5) ^ 2 + (u₂ - 3) ^ 2 - 1

/-- Smoothed minimum defining function `m(X) = (f₁ + f₂ - χ(f₁ - f₂)) / 2` in `ℝ⁴`. -/
def smoothedDefFunc (χ : ℝ → ℝ) (x₁ x₂ u₁ u₂ : ℝ) : ℝ :=
  (ballFunc1 x₁ x₂ u₁ u₂ + ballFunc2 x₁ x₂ u₁ u₂ -
    χ (ballFunc1 x₁ x₂ u₁ u₂ - ballFunc2 x₁ x₂ u₁ u₂)) / 2

/-- Axial profile `H(v) = 1 - d²/4 - v² + χ(2 d v) / 2`. -/
def axialProfile (χ : ℝ → ℝ) (v : ℝ) : ℝ :=
  1 - dSq / 4 - v ^ 2 + χ (2 * dDist * v) / 2

/-- Lifted defining function `M(Z) = m(Re Z₀, Im Z₀, ‖Z₁‖, ‖Z₂‖)` on `ℂ³`. -/
def liftedDefFunc (χ : ℝ → ℝ) (Z : EuclideanSpace ℂ (Fin 3)) : ℝ :=
  smoothedDefFunc χ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖

/-- Smooth bounded two-torus domain `D = {Z ∈ ℂ³ : M(Z) < 0}`. -/
def domainD (χ : ℝ → ℝ) : Set (EuclideanSpace ℂ (Fin 3)) :=
  {Z | liftedDefFunc χ Z < 0}

theorem center_distance_margins :
    (Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)) ^ 2 + (0 - 0 : ℝ) ^ 2 +
      (3 - 17 / 5 : ℝ) ^ 2 + (17 / 5 - 3 : ℝ) ^ 2 = dSq ∧
    dSq = 83 / 25 ∧
    dSq < 4 ∧
    dDist / 2 < 1 ∧
    dDist / 2 + Real.sqrt (1 + etaSmooth) < 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)) ^ 2 + (0 - 0 : ℝ) ^ 2 +
      (3 - 17 / 5 : ℝ) ^ 2 + (17 / 5 - 3 : ℝ) ^ 2 = dSq := by
    unfold dSq
    linear_combination hsq3
  have hd_lt : dDist < 92 / 50 := by
    unfold dDist dSq
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have heta_lt : Real.sqrt (1 + etaSmooth) < 101 / 100 := by
    unfold etaSmooth
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨h1, rfl, by norm_num [dSq], by linarith, by linarith⟩

lemma smoothedDefFunc_sandwich {η : ℝ} {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing η χ)
    (x₁ x₂ u₁ u₂ : ℝ) :
    min (ballFunc1 x₁ x₂ u₁ u₂) (ballFunc2 x₁ x₂ u₁ u₂) - η / 2 ≤
      smoothedDefFunc χ x₁ x₂ u₁ u₂ ∧
    smoothedDefFunc χ x₁ x₂ u₁ u₂ ≤
      min (ballFunc1 x₁ x₂ u₁ u₂) (ballFunc2 x₁ x₂ u₁ u₂) := by
  set a := ballFunc1 x₁ x₂ u₁ u₂
  set b := ballFunc2 x₁ x₂ u₁ u₂
  have hmin : (a + b - |a - b|) / 2 = min a b := by
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring
  have hlo := hχ.lower (a - b)
  have hhi := hχ.upper (a - b)
  unfold smoothedDefFunc
  exact ⟨by linarith, by linarith⟩

theorem fiber_positive_and_bounded_on_sublevel {χ : ℝ → ℝ}
    (hχ : AdmissibleSmoothing etaSmooth χ) {x₁ x₂ u₁ u₂ : ℝ}
    (hm : smoothedDefFunc χ x₁ x₂ u₁ u₂ ≤ 0) :
    3 / 2 < u₁ ∧ u₁ < 5 ∧ 3 / 2 < u₂ ∧ u₂ < 5 ∧
    x₁ ^ 2 + x₂ ^ 2 < 9 := by
  have hmin : min (ballFunc1 x₁ x₂ u₁ u₂) (ballFunc2 x₁ x₂ u₁ u₂) ≤ etaSmooth / 2 := by
    have hs := (smoothedDefFunc_sandwich hχ x₁ x₂ u₁ u₂).1
    linarith
  have hsq3_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rcases min_le_iff.mp hmin with hf1 | hf2
  · unfold ballFunc1 etaSmooth at hf1
    have hu1 : (u₁ - 3) ^ 2 < (101 / 100 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x₁ - Real.sqrt 3 / 2), sq_nonneg x₂, sq_nonneg (u₂ - 17 / 5)]
    have hu2 : (u₂ - 17 / 5) ^ 2 < (101 / 100 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x₁ - Real.sqrt 3 / 2), sq_nonneg x₂, sq_nonneg (u₁ - 3)]
    have hx : (x₁ - Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 < (101 / 100 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (u₁ - 3), sq_nonneg (u₂ - 17 / 5)]
    have habs1 : |u₁ - 3| < 101 / 100 := by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by norm_num)]; exact hu1
    have habs2 : |u₂ - 17 / 5| < 101 / 100 := by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by norm_num)]; exact hu2
    have habsx : |x₁ - Real.sqrt 3 / 2| < 101 / 100 := by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by norm_num)]
      nlinarith [sq_nonneg x₂]
    rw [abs_lt] at habs1 habs2 habsx
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    have hx1_sq : x₁ ^ 2 < (201 / 100 : ℝ) ^ 2 := by
      have hlo : -(201 / 100 : ℝ) < x₁ := by linarith
      have hhi : x₁ < 201 / 100 := by linarith
      nlinarith
    nlinarith [sq_nonneg (x₁ - Real.sqrt 3 / 2)]
  · unfold ballFunc2 etaSmooth at hf2
    have hu1 : (u₁ - 17 / 5) ^ 2 < (101 / 100 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x₁ + Real.sqrt 3 / 2), sq_nonneg x₂, sq_nonneg (u₂ - 3)]
    have hu2 : (u₂ - 3) ^ 2 < (101 / 100 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x₁ + Real.sqrt 3 / 2), sq_nonneg x₂, sq_nonneg (u₁ - 17 / 5)]
    have hx : (x₁ + Real.sqrt 3 / 2) ^ 2 + x₂ ^ 2 < (101 / 100 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (u₁ - 17 / 5), sq_nonneg (u₂ - 3)]
    have habs1 : |u₁ - 17 / 5| < 101 / 100 := by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by norm_num)]; exact hu1
    have habs2 : |u₂ - 3| < 101 / 100 := by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by norm_num)]; exact hu2
    have habsx : |x₁ + Real.sqrt 3 / 2| < 101 / 100 := by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by norm_num)]
      nlinarith [sq_nonneg x₂]
    rw [abs_lt] at habs1 habs2 habsx
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    have hx1_sq : x₁ ^ 2 < (201 / 100 : ℝ) ^ 2 := by
      have hlo : -(201 / 100 : ℝ) < x₁ := by linarith
      have hhi : x₁ < 201 / 100 := by linarith
      nlinarith
    nlinarith [sq_nonneg (x₁ + Real.sqrt 3 / 2)]

/-- Partial derivatives `(∂_{x₁} m, ∂_{x₂} m, ∂_{u₁} m, ∂_{u₂} m)` of `smoothedDefFunc χ`. -/
def gradSmoothed (χ : ℝ → ℝ) (x₁ x₂ u₁ u₂ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let s := deriv χ (ballFunc1 x₁ x₂ u₁ u₂ - ballFunc2 x₁ x₂ u₁ u₂)
  let α := (1 - s) / 2
  let β := (1 + s) / 2
  (2 * (α * (x₁ - Real.sqrt 3 / 2) + β * (x₁ + Real.sqrt 3 / 2)),
   2 * x₂,
   2 * (α * (u₁ - 3) + β * (u₁ - 17 / 5)),
   2 * (α * (u₂ - 17 / 5) + β * (u₂ - 3)))

private lemma eq_zero_of_sq_le_zero {t : ℝ} (ht : t ^ 2 ≤ 0) : t = 0 := by
  nlinarith [sq_nonneg t]

private lemma grad_core_ne_zero (s x₁ x₂ u₁ u₂ : ℝ) (hs : |s| ≤ 1)
    (hm_min : min (ballFunc1 x₁ x₂ u₁ u₂) (ballFunc2 x₁ x₂ u₁ u₂) ≥ 0) :
    let α := (1 - s) / 2
    let β := (1 + s) / 2
    0 < (2 * (α * (x₁ - Real.sqrt 3 / 2) + β * (x₁ + Real.sqrt 3 / 2))) ^ 2 +
        (2 * x₂) ^ 2 +
        (2 * (α * (u₁ - 3) + β * (u₁ - 17 / 5))) ^ 2 +
        (2 * (α * (u₂ - 17 / 5) + β * (u₂ - 3))) ^ 2 := by
  dsimp only
  rw [abs_le] at hs
  set α := (1 - s) / 2 with hα_def
  set β := (1 + s) / 2 with hβ_def
  have hαβ : α + β = 1 := by rw [hα_def, hβ_def]; ring
  have hα_nn : 0 ≤ α := by rw [hα_def]; linarith
  have hβ_nn : 0 ≤ β := by rw [hβ_def]; linarith
  set g₁ := 2 * (α * (x₁ - Real.sqrt 3 / 2) + β * (x₁ + Real.sqrt 3 / 2)) with hg1_def
  set g₂ := 2 * x₂ with hg2_def
  set g₃ := 2 * (α * (u₁ - 3) + β * (u₁ - 17 / 5)) with hg3_def
  set g₄ := 2 * (α * (u₂ - 17 / 5) + β * (u₂ - 3)) with hg4_def
  by_contra hle
  have hsum_le : g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2 + g₄ ^ 2 ≤ 0 := not_lt.mp hle
  have hg1 : g₁ = 0 := eq_zero_of_sq_le_zero
    (by linarith [sq_nonneg g₂, sq_nonneg g₃, sq_nonneg g₄])
  have hg2 : g₂ = 0 := eq_zero_of_sq_le_zero
    (by linarith [sq_nonneg g₁, sq_nonneg g₃, sq_nonneg g₄])
  have hg3 : g₃ = 0 := eq_zero_of_sq_le_zero
    (by linarith [sq_nonneg g₁, sq_nonneg g₂, sq_nonneg g₄])
  have hg4 : g₄ = 0 := eq_zero_of_sq_le_zero
    (by linarith [sq_nonneg g₁, sq_nonneg g₂, sq_nonneg g₃])
  have hx1 : x₁ = (α - β) * (Real.sqrt 3 / 2) := by
    rw [hg1_def] at hg1
    linear_combination (1 / 2 : ℝ) * hg1 - x₁ * hαβ
  have hx2 : x₂ = 0 := by rw [hg2_def] at hg2; linarith
  have hu1 : u₁ = 3 * α + (17 / 5) * β := by
    rw [hg3_def] at hg3
    linear_combination (1 / 2 : ℝ) * hg3 - u₁ * hαβ
  have hu2 : u₂ = (17 / 5) * α + 3 * β := by
    rw [hg4_def] at hg4
    linear_combination (1 / 2 : ℝ) * hg4 - u₂ * hαβ
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases le_total β (1 / 2) with hβ | hβ
  · have hf1_eq : ballFunc1 x₁ x₂ u₁ u₂ = β ^ 2 * (83 / 25) - 1 := by
      unfold ballFunc1
      rw [hx1, hx2, hu1, hu2]
      have hsub1 : (α - β) * (Real.sqrt 3 / 2) - Real.sqrt 3 / 2 = -β * Real.sqrt 3 := by
        linear_combination -(Real.sqrt 3 / 2) * hαβ
      have hsub2 : 3 * α + 17 / 5 * β - 3 = 2 / 5 * β := by linear_combination -3 * hαβ
      have hsub3 : 17 / 5 * α + 3 * β - 17 / 5 = -(2 / 5) * β := by
        linear_combination -(17 / 5) * hαβ
      rw [hsub1, hsub2, hsub3]
      linear_combination (β ^ 2) * hsq3
    have hf1_neg : ballFunc1 x₁ x₂ u₁ u₂ ≤ -17 / 100 := by
      rw [hf1_eq]
      have hβ2 : β ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
    linarith [min_le_left (ballFunc1 x₁ x₂ u₁ u₂) (ballFunc2 x₁ x₂ u₁ u₂)]
  · have hα_le : α ≤ 1 / 2 := by linarith
    have hf2_eq : ballFunc2 x₁ x₂ u₁ u₂ = α ^ 2 * (83 / 25) - 1 := by
      unfold ballFunc2
      rw [hx1, hx2, hu1, hu2]
      have hsub1 : (α - β) * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 = α * Real.sqrt 3 := by
        linear_combination (Real.sqrt 3 / 2) * hαβ
      have hsub2 : 3 * α + 17 / 5 * β - 17 / 5 = -(2 / 5) * α := by
        linear_combination -(17 / 5) * hαβ
      have hsub3 : 17 / 5 * α + 3 * β - 3 = 2 / 5 * α := by linear_combination -3 * hαβ
      rw [hsub1, hsub2, hsub3]
      linear_combination (α ^ 2) * hsq3
    have hf2_neg : ballFunc2 x₁ x₂ u₁ u₂ ≤ -17 / 100 := by
      rw [hf2_eq]
      have hα2 : α ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
    linarith [min_le_right (ballFunc1 x₁ x₂ u₁ u₂) (ballFunc2 x₁ x₂ u₁ u₂)]

/-- Gradient nonvanishing: wherever `m(X) ≥ 0` (in particular everywhere on `{m(X) = 0}`),
`∇m(X) ≠ 0`. -/
theorem gradSmoothed_ne_zero_of_nonneg {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ)
    {x₁ x₂ u₁ u₂ : ℝ} (hm : 0 ≤ smoothedDefFunc χ x₁ x₂ u₁ u₂) :
    let g := gradSmoothed χ x₁ x₂ u₁ u₂
    0 < g.1 ^ 2 + g.2.1 ^ 2 + g.2.2.1 ^ 2 + g.2.2.2 ^ 2 := by
  unfold gradSmoothed
  exact grad_core_ne_zero (deriv χ (ballFunc1 x₁ x₂ u₁ u₂ - ballFunc2 x₁ x₂ u₁ u₂))
    x₁ x₂ u₁ u₂ (hχ.deriv_bound _)
    (le_trans hm (smoothedDefFunc_sandwich hχ x₁ x₂ u₁ u₂).2)

/-! ## 3. Axial Coordinate Decomposition, Positivity, and Path-Connectedness -/

lemma dDist_pos : 0 < dDist := by
  unfold dDist dSq
  exact Real.sqrt_pos.mpr (by norm_num)

lemma dDist_sq : dDist ^ 2 = dSq := by
  unfold dDist dSq
  exact Real.sq_sqrt (by norm_num)

/-- Orthogonal axial coordinate decomposition `m(C_mid + v e + Y) = ‖Y‖² - H(v)`. -/
theorem axial_decomposition {χ : ℝ → ℝ} (hχ_even : ∀ t : ℝ, χ (-t) = χ t)
    (v y₁ y₂ y₃ y₄ : ℝ)
    (horth : Real.sqrt 3 * y₁ - (2 / 5) * y₃ + (2 / 5) * y₄ = 0) :
    let x₁ := (Real.sqrt 3 / dDist) * v + y₁
    let x₂ := y₂
    let u₁ := 16 / 5 - (2 / (5 * dDist)) * v + y₃
    let u₂ := 16 / 5 + (2 / (5 * dDist)) * v + y₄
    smoothedDefFunc χ x₁ x₂ u₁ u₂ =
      (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) - axialProfile χ v := by
  dsimp only
  have hd0 : dDist ≠ 0 := dDist_pos.ne'
  have hd2_ne : dDist ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdsq : dDist ^ 2 = 83 / 25 := dDist_sq
  have hf1 : ballFunc1 ((Real.sqrt 3 / dDist) * v + y₁) y₂
      (16 / 5 - (2 / (5 * dDist)) * v + y₃)
      (16 / 5 + (2 / (5 * dDist)) * v + y₄) =
      (v - dDist / 2) ^ 2 + (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) - 1 := by
    apply mul_left_cancel₀ hd2_ne
    unfold ballFunc1
    have h1 : dDist * (Real.sqrt 3 / dDist * v + y₁ - Real.sqrt 3 / 2) =
        Real.sqrt 3 * v + dDist * y₁ - (Real.sqrt 3 / 2) * dDist := by
      field_simp [hd0]
    have h2 : dDist * (16 / 5 - 2 / (5 * dDist) * v + y₃ - 3) =
        (1 / 5) * dDist - (2 / 5) * v + dDist * y₃ := by
      field_simp [hd0]; ring
    have h3 : dDist * (16 / 5 + 2 / (5 * dDist) * v + y₄ - 17 / 5) =
        -(1 / 5) * dDist + (2 / 5) * v + dDist * y₄ := by
      field_simp [hd0]; ring
    calc dDist ^ 2 * ((Real.sqrt 3 / dDist * v + y₁ - Real.sqrt 3 / 2) ^ 2 + y₂ ^ 2 +
          (16 / 5 - 2 / (5 * dDist) * v + y₃ - 3) ^ 2 +
          (16 / 5 + 2 / (5 * dDist) * v + y₄ - 17 / 5) ^ 2 - 1)
      _ = (dDist * (Real.sqrt 3 / dDist * v + y₁ - Real.sqrt 3 / 2)) ^ 2 +
          dDist ^ 2 * y₂ ^ 2 +
          (dDist * (16 / 5 - 2 / (5 * dDist) * v + y₃ - 3)) ^ 2 +
          (dDist * (16 / 5 + 2 / (5 * dDist) * v + y₄ - 17 / 5)) ^ 2 - dDist ^ 2 := by ring
      _ = (Real.sqrt 3 * v + dDist * y₁ - (Real.sqrt 3 / 2) * dDist) ^ 2 +
          dDist ^ 2 * y₂ ^ 2 +
          ((1 / 5) * dDist - (2 / 5) * v + dDist * y₃) ^ 2 +
          (-(1 / 5) * dDist + (2 / 5) * v + dDist * y₄) ^ 2 - dDist ^ 2 := by rw [h1, h2, h3]
      _ = dDist ^ 2 * ((v - dDist / 2) ^ 2 + (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) - 1) := by
        linear_combination (v ^ 2 - dDist * v + dDist ^ 2 / 4) * hsq3 -
          (v ^ 2 - dDist * v + dDist ^ 2 / 4) * hdsq +
          (2 * dDist * v - dDist ^ 2) * horth
  have hf2 : ballFunc2 ((Real.sqrt 3 / dDist) * v + y₁) y₂
      (16 / 5 - (2 / (5 * dDist)) * v + y₃)
      (16 / 5 + (2 / (5 * dDist)) * v + y₄) =
      (v + dDist / 2) ^ 2 + (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) - 1 := by
    apply mul_left_cancel₀ hd2_ne
    unfold ballFunc2
    have h1 : dDist * (Real.sqrt 3 / dDist * v + y₁ + Real.sqrt 3 / 2) =
        Real.sqrt 3 * v + dDist * y₁ + (Real.sqrt 3 / 2) * dDist := by
      field_simp [hd0]
    have h2 : dDist * (16 / 5 - 2 / (5 * dDist) * v + y₃ - 17 / 5) =
        -(1 / 5) * dDist - (2 / 5) * v + dDist * y₃ := by
      field_simp [hd0]; ring
    have h3 : dDist * (16 / 5 + 2 / (5 * dDist) * v + y₄ - 3) =
        (1 / 5) * dDist + (2 / 5) * v + dDist * y₄ := by
      field_simp [hd0]; ring
    calc dDist ^ 2 * ((Real.sqrt 3 / dDist * v + y₁ + Real.sqrt 3 / 2) ^ 2 + y₂ ^ 2 +
          (16 / 5 - 2 / (5 * dDist) * v + y₃ - 17 / 5) ^ 2 +
          (16 / 5 + 2 / (5 * dDist) * v + y₄ - 3) ^ 2 - 1)
      _ = (dDist * (Real.sqrt 3 / dDist * v + y₁ + Real.sqrt 3 / 2)) ^ 2 +
          dDist ^ 2 * y₂ ^ 2 +
          (dDist * (16 / 5 - 2 / (5 * dDist) * v + y₃ - 17 / 5)) ^ 2 +
          (dDist * (16 / 5 + 2 / (5 * dDist) * v + y₄ - 3)) ^ 2 - dDist ^ 2 := by ring
      _ = (Real.sqrt 3 * v + dDist * y₁ + (Real.sqrt 3 / 2) * dDist) ^ 2 +
          dDist ^ 2 * y₂ ^ 2 +
          (-(1 / 5) * dDist - (2 / 5) * v + dDist * y₃) ^ 2 +
          ((1 / 5) * dDist + (2 / 5) * v + dDist * y₄) ^ 2 - dDist ^ 2 := by rw [h1, h2, h3]
      _ = dDist ^ 2 * ((v + dDist / 2) ^ 2 + (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) - 1) := by
        linear_combination (v ^ 2 + dDist * v + dDist ^ 2 / 4) * hsq3 -
          (v ^ 2 + dDist * v + dDist ^ 2 / 4) * hdsq +
          (2 * dDist * v + dDist ^ 2) * horth
  unfold smoothedDefFunc axialProfile
  rw [hf1, hf2]
  have hdiff : ((v - dDist / 2) ^ 2 + (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) - 1) -
      ((v + dDist / 2) ^ 2 + (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) - 1) =
      -(2 * dDist * v) := by ring
  rw [hdiff, hχ_even, ← dDist_sq]
  ring

theorem axialProfile_pos_on_segment {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ)
    {v : ℝ} (hv : |v| ≤ dDist / 2) :
    17 / 100 ≤ axialProfile χ v := by
  have hd_pos : 0 < dDist := dDist_pos
  have hlo : |2 * dDist * v| ≤ χ (2 * dDist * v) := hχ.lower _
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hd_pos] at hlo
  unfold axialProfile
  have hsq : (|v| - dDist / 2) ^ 2 ≤ (dDist / 2) ^ 2 := by
    have hv0 : 0 ≤ |v| := abs_nonneg v
    nlinarith
  have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
  have hdsq : dSq = 83 / 25 := rfl
  have hd2 : dDist ^ 2 = 83 / 25 := dDist_sq
  nlinarith

theorem axialProfile_starShaped {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ)
    {v s : ℝ} (hv : 0 < axialProfile χ v) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < axialProfile χ (s * v) := by
  have heven : ∀ t : ℝ, axialProfile χ (-t) = axialProfile χ t := by
    intro t
    unfold axialProfile
    have hneg : 2 * dDist * (-t) = -(2 * dDist * t) := by ring
    rw [hneg, hχ.even]
    ring
  rcases le_total (|s * v|) (dDist / 2) with hseg | hfar
  · linarith [axialProfile_pos_on_segment hχ hseg]
  · have hsv_le : |s * v| ≤ |v| := by
      rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_of_le_one_left (abs_nonneg v) hs1
    have hv_far : dDist / 2 ≤ |v| := le_trans hfar hsv_le
    have heval : ∀ t : ℝ, dDist / 2 ≤ t → axialProfile χ t = 1 - (t - dDist / 2) ^ 2 := by
      intro t ht
      unfold axialProfile
      have harg : etaSmooth ≤ |2 * dDist * t| := by
        have ht0 : 0 ≤ 2 * dDist * t := by nlinarith [dDist_pos]
        rw [abs_of_nonneg ht0]
        have h1 : dDist ^ 2 ≤ 2 * dDist * t := by nlinarith [dDist_pos]
        rw [dDist_sq] at h1
        have hd_val : dSq = 83 / 25 := rfl
        have he_val : etaSmooth = 1 / 10000 := rfl
        linarith
      rw [hχ.eq_abs_outside _ harg, abs_of_nonneg (by nlinarith [dDist_pos]), ← dDist_sq]
      ring
    have hsv_eq : axialProfile χ (s * v) = 1 - (|s * v| - dDist / 2) ^ 2 := by
      rcases le_total 0 (s * v) with hp | hn
      · rw [abs_of_nonneg hp]; exact heval _ (by rwa [abs_of_nonneg hp] at hfar)
      · rw [abs_of_nonpos hn, ← heven (s * v)]; exact heval _ (by rwa [abs_of_nonpos hn] at hfar)
    have hv_eq : axialProfile χ v = 1 - (|v| - dDist / 2) ^ 2 := by
      rcases le_total 0 v with hp | hn
      · rw [abs_of_nonneg hp]; exact heval _ (by rwa [abs_of_nonneg hp] at hv_far)
      · rw [abs_of_nonpos hn, ← heven v]; exact heval _ (by rwa [abs_of_nonpos hn] at hv_far)
    rw [hsv_eq]; rw [hv_eq] at hv
    have hsq_le : (|s * v| - dDist / 2) ^ 2 ≤ (|v| - dDist / 2) ^ 2 := by nlinarith
    linarith

/-- Explicit 3D witness point `(z_h, 3 e^{i θ₁}, (17/5) e^{i θ₂})` in `EuclideanSpace ℂ (Fin 3)`. -/
def torusWitnessPoint (h θ₁ θ₂ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm
    ![(Complex.I / 2) * ((1 - (h : ℂ)) / (1 + (h : ℂ))),
      (3 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I),
      (17 / 5 : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)]

lemma torusWitnessPoint_apply_zero (h θ₁ θ₂ : ℝ) :
    torusWitnessPoint h θ₁ θ₂ 0 = (Complex.I / 2) * ((1 - (h : ℂ)) / (1 + (h : ℂ))) := rfl

lemma torusWitnessPoint_apply_one (h θ₁ θ₂ : ℝ) :
    torusWitnessPoint h θ₁ θ₂ 1 = (3 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := rfl

lemma torusWitnessPoint_apply_two (h θ₁ θ₂ : ℝ) :
    torusWitnessPoint h θ₁ θ₂ 2 = (17 / 5 : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := rfl

theorem torusWitnessPoint_mem_domainD {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ)
    {h : ℝ} (hh : 0 < h) (θ₁ θ₂ : ℝ) :
    torusWitnessPoint h θ₁ θ₂ ∈ domainD χ := by
  change smoothedDefFunc χ (torusWitnessPoint h θ₁ θ₂ 0).re (torusWitnessPoint h θ₁ θ₂ 0).im
    ‖torusWitnessPoint h θ₁ θ₂ 1‖ ‖torusWitnessPoint h θ₁ θ₂ 2‖ < 0
  have h1p : (1 + h : ℝ) ≠ 0 := by linarith
  have hz0 : torusWitnessPoint h θ₁ θ₂ 0 =
      (((1 - h) / (2 * (1 + h)) : ℝ) : ℂ) * Complex.I := by
    rw [torusWitnessPoint_apply_zero]
    have h1c : (1 : ℂ) + (h : ℂ) ≠ 0 := by exact_mod_cast h1p
    have h2c : (2 : ℂ) * ((1 : ℂ) + (h : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) h1c
    apply mul_left_cancel₀ h2c
    push_cast
    field_simp [h1c]
  have hre : (torusWitnessPoint h θ₁ θ₂ 0).re = 0 := by
    rw [hz0, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have him : (torusWitnessPoint h θ₁ θ₂ 0).im = (1 - h) / (2 * (1 + h)) := by
    rw [hz0, Complex.mul_I_im, Complex.ofReal_re]
  have hn1 : ‖torusWitnessPoint h θ₁ θ₂ 1‖ = 3 := by
    rw [torusWitnessPoint_apply_one, norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hn2 : ‖torusWitnessPoint h θ₁ θ₂ 2‖ = 17 / 5 := by
    rw [torusWitnessPoint_apply_two, norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [hre, him, hn1, hn2]
  have hf1 : ballFunc1 0 ((1 - h) / (2 * (1 + h))) 3 (17 / 5) = -h / (1 + h) ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply mul_left_cancel₀ (pow_ne_zero 2 h1p)
    unfold ballFunc1
    have hterm : (1 + h) ^ 2 * ((1 - h) / (2 * (1 + h))) ^ 2 = (1 - h) ^ 2 / 4 := by
      field_simp [h1p]; ring
    calc (1 + h) ^ 2 * ((0 - Real.sqrt 3 / 2) ^ 2 + ((1 - h) / (2 * (1 + h))) ^ 2 +
          (3 - 3) ^ 2 + (17 / 5 - 17 / 5) ^ 2 - 1)
      _ = (1 + h) ^ 2 * (Real.sqrt 3 ^ 2 / 4 - 1) +
          (1 + h) ^ 2 * ((1 - h) / (2 * (1 + h))) ^ 2 := by ring
      _ = (1 + h) ^ 2 * (3 / 4 - 1) + (1 - h) ^ 2 / 4 := by rw [hsq3, hterm]
      _ = -h := by ring
      _ = (1 + h) ^ 2 * (-h / (1 + h) ^ 2) := by field_simp [h1p]
  have hle := (smoothedDefFunc_sandwich hχ 0 ((1 - h) / (2 * (1 + h))) 3 (17 / 5)).2
  have hmin : min (ballFunc1 0 ((1 - h) / (2 * (1 + h))) 3 (17 / 5))
      (ballFunc2 0 ((1 - h) / (2 * (1 + h))) 3 (17 / 5)) ≤ -h / (1 + h) ^ 2 := by
    rw [← hf1]; exact min_le_left _ _
  have hneg : -h / (1 + h) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith))
  linarith

/-! ## 4. Smoothness, Openness, Boundedness, Connectedness, and Frontier Regularity of `D` -/

lemma continuous_liftedDefFunc {χ : ℝ → ℝ} (hχ : Continuous χ) :
    Continuous (liftedDefFunc χ) := by
  unfold liftedDefFunc smoothedDefFunc ballFunc1 ballFunc2
  have hc0 : Continuous (fun Z : EuclideanSpace ℂ (Fin 3) => Z 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hc1 : Continuous (fun Z : EuclideanSpace ℂ (Fin 3) => ‖Z 1‖) :=
    continuous_norm.comp (EuclideanSpace.proj (1 : Fin 3)).continuous
  have hc2 : Continuous (fun Z : EuclideanSpace ℂ (Fin 3) => ‖Z 2‖) :=
    continuous_norm.comp (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hre : Continuous (fun Z : EuclideanSpace ℂ (Fin 3) => (Z 0).re) :=
    Complex.continuous_re.comp hc0
  have him : Continuous (fun Z : EuclideanSpace ℂ (Fin 3) => (Z 0).im) :=
    Complex.continuous_im.comp hc0
  fun_prop

theorem isOpen_domainD {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ) :
    IsOpen (domainD χ) :=
  isOpen_lt (continuous_liftedDefFunc hχ.smooth.continuous) continuous_const

theorem isBounded_domainD {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ) :
    Bornology.IsBounded (domainD χ) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin 3))]
  refine ⟨8, fun Z hZ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hm : smoothedDefFunc χ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ ≤ 0 := le_of_lt hZ
  obtain ⟨_, hu1, _, hu2, hz0⟩ := fiber_positive_and_bounded_on_sublevel hχ hm
  have hsq : ‖Z‖ ^ 2 = ‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2 + ‖Z 2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hz0_norm : ‖Z 0‖ ^ 2 = (Z 0).re ^ 2 + (Z 0).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hlt64 : ‖Z‖ ^ 2 < 8 ^ 2 := by
    rw [hsq, hz0_norm]
    have h1 : 0 ≤ ‖Z 1‖ := norm_nonneg _
    have h2 : 0 ≤ ‖Z 2‖ := norm_nonneg _
    nlinarith
  by_contra hgt
  have hgt' : 8 < ‖Z‖ := not_le.mp hgt
  nlinarith [norm_nonneg Z]

/-- Build a vector in `EuclideanSpace ℂ (Fin 3)` from its three complex coordinates. -/
def mkVec3 (z₀ z₁ z₂ : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![z₀, z₁, z₂]

@[simp] lemma mkVec3_zero (z₀ z₁ z₂ : ℂ) : mkVec3 z₀ z₁ z₂ 0 = z₀ := rfl
@[simp] lemma mkVec3_one (z₀ z₁ z₂ : ℂ) : mkVec3 z₀ z₁ z₂ 1 = z₁ := rfl
@[simp] lemma mkVec3_two (z₀ z₁ z₂ : ℂ) : mkVec3 z₀ z₁ z₂ 2 = z₂ := rfl

private lemma continuous_mkVec3 {X : Type*} [TopologicalSpace X]
    {f₀ f₁ f₂ : X → ℂ} (h0 : Continuous f₀) (h1 : Continuous f₁) (h2 : Continuous f₂) :
    Continuous (fun x => mkVec3 (f₀ x) (f₁ x) (f₂ x)) := by
  have heq : (fun x => mkVec3 (f₀ x) (f₁ x) (f₂ x)) =
      fun x => (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).symm ![f₀ x, f₁ x, f₂ x] := rfl
  rw [heq]
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).symm.continuous.comp
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- Midpoint `Z_mid = (0, 16/5, 16/5)` in `D`. -/
def midpointZ : EuclideanSpace ℂ (Fin 3) := mkVec3 0 (16 / 5 : ℂ) (16 / 5 : ℂ)

theorem isPathConnected_domainD {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ) :
    IsPathConnected (domainD χ) := by
  have hmid_mem : midpointZ ∈ domainD χ := by
    change smoothedDefFunc χ (midpointZ 0).re (midpointZ 0).im ‖midpointZ 1‖ ‖midpointZ 2‖ < 0
    simp only [midpointZ, mkVec3_zero, mkVec3_one, mkVec3_two, Complex.zero_re, Complex.zero_im]
    have hn16 : ‖(16 / 5 : ℂ)‖ = 16 / 5 := by norm_num
    rw [hn16]
    have hax := axial_decomposition hχ.even 0 0 0 0 0 (by ring)
    dsimp only at hax
    simp only [mul_zero, add_zero, sub_zero] at hax
    rw [hax]
    have hpos := axialProfile_pos_on_segment hχ (v := 0)
      (by rw [abs_zero]; exact div_nonneg dDist_pos.le (by norm_num))
    linarith
  refine ⟨midpointZ, hmid_mem, ?_⟩
  intro Z hZ
  have hmZ : smoothedDefFunc χ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ < 0 := hZ
  obtain ⟨hu1_lo, _, hu2_lo, _, _⟩ := fiber_positive_and_bounded_on_sublevel hχ (le_of_lt hmZ)
  set x₁ := (Z 0).re
  set x₂ := (Z 0).im
  set u₁ := ‖Z 1‖
  set u₂ := ‖Z 2‖
  have hd0 : dDist ≠ 0 := dDist_pos.ne'
  have hd2_ne : dDist ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdsq : dDist ^ 2 = 83 / 25 := dDist_sq
  set num := Real.sqrt 3 * x₁ - (2 / 5) * (u₁ - 16 / 5) + (2 / 5) * (u₂ - 16 / 5) with hnum_def
  set v := num / dDist with hv_def
  set y₁ := x₁ - (Real.sqrt 3 / dDist) * v with hy1_def
  set y₂ := x₂ with hy2_def
  set y₃ := u₁ - 16 / 5 + (2 / (5 * dDist)) * v with hy3_def
  set y₄ := u₂ - 16 / 5 - (2 / (5 * dDist)) * v with hy4_def
  have horth : Real.sqrt 3 * y₁ - (2 / 5) * y₃ + (2 / 5) * y₄ = 0 := by
    apply mul_left_cancel₀ hd2_ne
    have hd_y1 : dDist ^ 2 * y₁ = dDist ^ 2 * x₁ - Real.sqrt 3 * num := by
      rw [hy1_def, hv_def]; field_simp [hd0]
    have hd_y3 : dDist ^ 2 * y₃ = dDist ^ 2 * (u₁ - 16 / 5) + (2 / 5) * num := by
      rw [hy3_def, hv_def]; field_simp [hd0]
    have hd_y4 : dDist ^ 2 * y₄ = dDist ^ 2 * (u₂ - 16 / 5) - (2 / 5) * num := by
      rw [hy4_def, hv_def]; field_simp [hd0]
    calc dDist ^ 2 * (Real.sqrt 3 * y₁ - 2 / 5 * y₃ + 2 / 5 * y₄)
      _ = Real.sqrt 3 * (dDist ^ 2 * y₁) - (2 / 5) * (dDist ^ 2 * y₃) +
          (2 / 5) * (dDist ^ 2 * y₄) := by ring
      _ = Real.sqrt 3 * (dDist ^ 2 * x₁ - Real.sqrt 3 * num) -
          (2 / 5) * (dDist ^ 2 * (u₁ - 16 / 5) + (2 / 5) * num) +
          (2 / 5) * (dDist ^ 2 * (u₂ - 16 / 5) - (2 / 5) * num) := by rw [hd_y1, hd_y3, hd_y4]
      _ = dDist ^ 2 * 0 := by
        rw [hnum_def]
        linear_combination num * hdsq - num * hsq3
  have hx1_eq : (Real.sqrt 3 / dDist) * v + y₁ = x₁ := by rw [hy1_def]; ring
  have hu1_eq : 16 / 5 - (2 / (5 * dDist)) * v + y₃ = u₁ := by rw [hy3_def]; ring
  have hu2_eq : 16 / 5 + (2 / (5 * dDist)) * v + y₄ = u₂ := by rw [hy4_def]; ring
  have hm_decomp : smoothedDefFunc χ x₁ x₂ u₁ u₂ =
      (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) - axialProfile χ v := by
    have hax := axial_decomposition hχ.even v y₁ y₂ y₃ y₄ horth
    dsimp only at hax
    rwa [hx1_eq, hu1_eq, hu2_eq] at hax
  have hHv_pos : 0 < axialProfile χ v := by
    have hyn : 0 ≤ y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 := by positivity
    linarith
  -- Path 1: midpointZ -> Z_ax 1
  let Z_ax : ℝ → EuclideanSpace ℂ (Fin 3) := fun s =>
    mkVec3 (((Real.sqrt 3 / dDist) * (s * v) : ℝ) : ℂ)
      (((16 / 5 - (2 / (5 * dDist)) * (s * v)) : ℝ) : ℂ)
      (((16 / 5 + (2 / (5 * dDist)) * (s * v)) : ℝ) : ℂ)
  have hZ_ax_mem : ∀ s ∈ Icc (0 : ℝ) 1,
      smoothedDefFunc χ ((Real.sqrt 3 / dDist) * (s * v)) 0
        (16 / 5 - (2 / (5 * dDist)) * (s * v))
        (16 / 5 + (2 / (5 * dDist)) * (s * v)) < 0 := by
    intro s hs
    have hax := axial_decomposition hχ.even (s * v) 0 0 0 0 (by ring)
    dsimp only at hax
    simp only [add_zero] at hax
    rw [hax]
    have hpos := axialProfile_starShaped hχ hHv_pos hs.1 hs.2
    linarith
  have hZ_ax_in : ∀ s ∈ Icc (0 : ℝ) 1, Z_ax s ∈ domainD χ := by
    intro s hs
    have hm_s := hZ_ax_mem s hs
    obtain ⟨h1_pos, _, h2_pos, _, _⟩ := fiber_positive_and_bounded_on_sublevel hχ (le_of_lt hm_s)
    change smoothedDefFunc χ (Z_ax s 0).re (Z_ax s 0).im ‖Z_ax s 1‖ ‖Z_ax s 2‖ < 0
    simp only [Z_ax, mkVec3_zero, mkVec3_one, mkVec3_two, Complex.ofReal_re, Complex.ofReal_im,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 16 / 5 - 2 / (5 * dDist) * (s * v)),
      abs_of_pos (by linarith : 0 < 16 / 5 + 2 / (5 * dDist) * (s * v))]
    exact hm_s
  have hcont1 : Continuous Z_ax := by
    apply continuous_mkVec3 <;> fun_prop
  have hZ_ax0 : Z_ax 0 = midpointZ := by
    ext i; fin_cases i <;> simp [Z_ax, midpointZ, mkVec3]
  let p1 : Path midpointZ (Z_ax 1) :=
    { toFun := fun t => Z_ax t
      continuous_toFun := hcont1.comp continuous_subtype_val
      source' := hZ_ax0
      target' := rfl }
  have hj1 : JoinedIn (domainD χ) midpointZ (Z_ax 1) :=
    ⟨p1, fun t => hZ_ax_in t t.2⟩
  -- Path 2: Z_ax 1 -> Z_rad 1
  let Z_rad : ℝ → EuclideanSpace ℂ (Fin 3) := fun s =>
    mkVec3 ((((Real.sqrt 3 / dDist) * v + s * y₁ : ℝ) : ℂ) + (((s * y₂ : ℝ) : ℂ) * Complex.I))
      (((16 / 5 - (2 / (5 * dDist)) * v + s * y₃) : ℝ) : ℂ)
      (((16 / 5 + (2 / (5 * dDist)) * v + s * y₄) : ℝ) : ℂ)
  have hZ_rad_mem : ∀ s ∈ Icc (0 : ℝ) 1,
      smoothedDefFunc χ ((Real.sqrt 3 / dDist) * v + s * y₁) (s * y₂)
        (16 / 5 - (2 / (5 * dDist)) * v + s * y₃)
        (16 / 5 + (2 / (5 * dDist)) * v + s * y₄) < 0 := by
    intro s hs
    have horth_s : Real.sqrt 3 * (s * y₁) - (2 / 5) * (s * y₃) + (2 / 5) * (s * y₄) = 0 := by
      linear_combination s * horth
    have hax := axial_decomposition hχ.even v (s * y₁) (s * y₂) (s * y₃) (s * y₄) horth_s
    dsimp only at hax
    rw [hax]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hyn : 0 ≤ y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 := by positivity
    have hle_y : (s * y₁) ^ 2 + (s * y₂) ^ 2 + (s * y₃) ^ 2 + (s * y₄) ^ 2 ≤
        y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 := by
      calc (s * y₁) ^ 2 + (s * y₂) ^ 2 + (s * y₃) ^ 2 + (s * y₄) ^ 2
        _ = s ^ 2 * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) := by ring
        _ ≤ 1 * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) := mul_le_mul_of_nonneg_right hs2 hyn
        _ = y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 := one_mul _
    linarith [hmZ, hm_decomp]
  have hZ_rad_in : ∀ s ∈ Icc (0 : ℝ) 1, Z_rad s ∈ domainD χ := by
    intro s hs
    have hm_s := hZ_rad_mem s hs
    obtain ⟨h1_pos, _, h2_pos, _, _⟩ := fiber_positive_and_bounded_on_sublevel hχ (le_of_lt hm_s)
    change smoothedDefFunc χ (Z_rad s 0).re (Z_rad s 0).im ‖Z_rad s 1‖ ‖Z_rad s 2‖ < 0
    simp only [Z_rad, mkVec3_zero, mkVec3_one, mkVec3_two, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.add_im,
      Complex.mul_I_im, zero_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 16 / 5 - 2 / (5 * dDist) * v + s * y₃),
      abs_of_pos (by linarith : 0 < 16 / 5 + 2 / (5 * dDist) * v + s * y₄)]
    exact hm_s
  have hcont2 : Continuous Z_rad := by
    apply continuous_mkVec3 <;> fun_prop
  have hZ_rad0 : Z_rad 0 = Z_ax 1 := by
    ext i; fin_cases i <;> simp [Z_rad, Z_ax, mkVec3]
  let p2 : Path (Z_ax 1) (Z_rad 1) :=
    { toFun := fun t => Z_rad t
      continuous_toFun := hcont2.comp continuous_subtype_val
      source' := hZ_rad0
      target' := rfl }
  have hj2 : JoinedIn (domainD χ) (Z_ax 1) (Z_rad 1) :=
    ⟨p2, fun t => hZ_rad_in t t.2⟩
  -- Path 3: Rotate angles from Z_rad 1 to Z
  let Z_rot : ℝ → EuclideanSpace ℂ (Fin 3) := fun s =>
    mkVec3 (Z 0)
      ((u₁ : ℂ) * Complex.exp (((s * Complex.arg (Z 1) : ℝ) : ℂ) * Complex.I))
      ((u₂ : ℂ) * Complex.exp (((s * Complex.arg (Z 2) : ℝ) : ℂ) * Complex.I))
  have hcont3 : Continuous Z_rot := by
    apply continuous_mkVec3
    · exact continuous_const
    · fun_prop
    · fun_prop
  have hZ_rot0 : Z_rot 0 = Z_rad 1 := by
    ext i; fin_cases i
    · change Z 0 = (((Real.sqrt 3 / dDist * v + 1 * y₁ : ℝ) : ℂ) +
        (((1 * y₂ : ℝ) : ℂ) * Complex.I))
      rw [one_mul, one_mul, hx1_eq, hy2_def]
      exact (Complex.re_add_im (Z 0)).symm
    · change (u₁ : ℂ) * Complex.exp (((0 * Complex.arg (Z 1) : ℝ) : ℂ) * Complex.I) =
        (((16 / 5 - 2 / (5 * dDist) * v + 1 * y₃) : ℝ) : ℂ)
      rw [zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, one_mul, hu1_eq]
    · change (u₂ : ℂ) * Complex.exp (((0 * Complex.arg (Z 2) : ℝ) : ℂ) * Complex.I) =
        (((16 / 5 + 2 / (5 * dDist) * v + 1 * y₄) : ℝ) : ℂ)
      rw [zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, one_mul, hu2_eq]
  have hZ_rot1 : Z_rot 1 = Z := by
    ext i; fin_cases i
    · rfl
    · change (‖Z 1‖ : ℂ) * Complex.exp (((1 * Complex.arg (Z 1) : ℝ) : ℂ) * Complex.I) = Z 1
      rw [one_mul]
      exact Complex.norm_mul_exp_arg_mul_I (Z 1)
    · change (‖Z 2‖ : ℂ) * Complex.exp (((1 * Complex.arg (Z 2) : ℝ) : ℂ) * Complex.I) = Z 2
      rw [one_mul]
      exact Complex.norm_mul_exp_arg_mul_I (Z 2)
  have hZ_rot_in : ∀ s ∈ Icc (0 : ℝ) 1, Z_rot s ∈ domainD χ := by
    intro s _
    change smoothedDefFunc χ (Z_rot s 0).re (Z_rot s 0).im ‖Z_rot s 1‖ ‖Z_rot s 2‖ < 0
    simp only [Z_rot, mkVec3_zero, mkVec3_one, mkVec3_two, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < u₁), abs_of_pos (by linarith : 0 < u₂)]
    exact hmZ
  let p3 : Path (Z_rad 1) Z :=
    { toFun := fun t => Z_rot t
      continuous_toFun := hcont3.comp continuous_subtype_val
      source' := hZ_rot0
      target' := hZ_rot1 }
  have hj3 : JoinedIn (domainD χ) (Z_rad 1) Z :=
    ⟨p3, fun t => hZ_rot_in t t.2⟩
  exact (hj1.trans hj2).trans hj3

theorem isConnected_domainD {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ) :
    IsConnected (domainD χ) :=
  (isPathConnected_domainD hχ).isConnected

/-- Open collar neighborhood `U = {Z ∈ ℂ³ : 1 < ‖Z₁‖ ∧ 1 < ‖Z₂‖}` where `M` is `C^∞`. -/
def smoothCollarU : Set (EuclideanSpace ℂ (Fin 3)) :=
  {Z | 1 < ‖Z 1‖ ∧ 1 < ‖Z 2‖}

lemma isOpen_smoothCollarU : IsOpen smoothCollarU := by
  have heq : smoothCollarU =
      {Z : EuclideanSpace ℂ (Fin 3) | (1 : ℝ) < ‖Z 1‖} ∩
      {Z : EuclideanSpace ℂ (Fin 3) | (1 : ℝ) < ‖Z 2‖} := rfl
  rw [heq]
  have hc1 : Continuous (fun Z : EuclideanSpace ℂ (Fin 3) => ‖Z 1‖) :=
    continuous_norm.comp (EuclideanSpace.proj (1 : Fin 3)).continuous
  have hc2 : Continuous (fun Z : EuclideanSpace ℂ (Fin 3) => ‖Z 2‖) :=
    continuous_norm.comp (EuclideanSpace.proj (2 : Fin 3)).continuous
  exact (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)

theorem contDiffOn_liftedDefFunc {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ) :
    ContDiffOn ℝ ∞ (liftedDefFunc χ) smoothCollarU := by
  intro Z hZ
  apply ContDiffAt.contDiffWithinAt
  have hz1_ne : Z 1 ≠ 0 := by
    intro h0
    have hn0 : ‖Z 1‖ = 0 := by simp [h0]
    linarith [hZ.1, hn0]
  have hz2_ne : Z 2 ≠ 0 := by
    intro h0
    have hn0 : ‖Z 2‖ = 0 := by simp [h0]
    linarith [hZ.2, hn0]
  let clm0 : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (0 : Fin 3)).restrictScalars ℝ
  let clm1 : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (1 : Fin 3)).restrictScalars ℝ
  let clm2 : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (2 : Fin 3)).restrictScalars ℝ
  have hp0 : ContDiff ℝ ∞ (fun W : EuclideanSpace ℂ (Fin 3) => W 0) := clm0.contDiff
  have hp1 : ContDiff ℝ ∞ (fun W : EuclideanSpace ℂ (Fin 3) => W 1) := clm1.contDiff
  have hp2 : ContDiff ℝ ∞ (fun W : EuclideanSpace ℂ (Fin 3) => W 2) := clm2.contDiff
  have hre : ContDiffAt ℝ ∞ (fun W : EuclideanSpace ℂ (Fin 3) => (W 0).re) Z :=
    (Complex.reCLM.contDiff.comp hp0).contDiffAt
  have him : ContDiffAt ℝ ∞ (fun W : EuclideanSpace ℂ (Fin 3) => (W 0).im) Z :=
    (Complex.imCLM.contDiff.comp hp0).contDiffAt
  have hn1 : ContDiffAt ℝ ∞ (fun W : EuclideanSpace ℂ (Fin 3) => ‖W 1‖) Z :=
    hp1.contDiffAt.norm ℝ hz1_ne
  have hn2 : ContDiffAt ℝ ∞ (fun W : EuclideanSpace ℂ (Fin 3) => ‖W 2‖) Z :=
    hp2.contDiffAt.norm ℝ hz2_ne
  have hf1 : ContDiffAt ℝ ∞
      (fun W : EuclideanSpace ℂ (Fin 3) => ballFunc1 (W 0).re (W 0).im ‖W 1‖ ‖W 2‖) Z := by
    unfold ballFunc1
    exact (((((hre.sub contDiffAt_const).pow 2).add (him.pow 2)).add
      ((hn1.sub contDiffAt_const).pow 2)).add ((hn2.sub contDiffAt_const).pow 2)).sub contDiffAt_const
  have hf2 : ContDiffAt ℝ ∞
      (fun W : EuclideanSpace ℂ (Fin 3) => ballFunc2 (W 0).re (W 0).im ‖W 1‖ ‖W 2‖) Z := by
    unfold ballFunc2
    exact (((((hre.add contDiffAt_const).pow 2).add (him.pow 2)).add
      ((hn1.sub contDiffAt_const).pow 2)).add ((hn2.sub contDiffAt_const).pow 2)).sub contDiffAt_const
  unfold liftedDefFunc smoothedDefFunc
  exact (((hf1.add hf2).sub (hχ.smooth.contDiffAt.comp Z (hf1.sub hf2)))).div_const 2

private lemma hasDerivAt_shifted_sq (a g c : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t * g - c) ^ 2) (2 * (a - c) * g) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a + t * g - c) g 0 := by
    have h1 := (((hasDerivAt_id' (0 : ℝ)).mul_const g).const_add a).sub_const c
    have hg : (1 : ℝ) * g = g := one_mul g
    rwa [hg] at h1
  have hp : HasDerivAt (fun t : ℝ => (a + t * g - c) ^ 2)
      ((2 : ℕ) * (a + 0 * g - c) ^ (2 - 1) * g) 0 := hlin.fun_pow 2
  have hd : ((2 : ℕ) * (a + 0 * g - c) ^ (2 - 1) * g : ℝ) = 2 * (a - c) * g := by
    push_cast; ring
  rwa [hd] at hp

private lemma hasDerivAt_shifted_sq_add (a g c : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t * g + c) ^ 2) (2 * (a + c) * g) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a + t * g + c) g 0 := by
    have h1 := (((hasDerivAt_id' (0 : ℝ)).mul_const g).const_add a).add_const c
    have hg : (1 : ℝ) * g = g := one_mul g
    rwa [hg] at h1
  have hp : HasDerivAt (fun t : ℝ => (a + t * g + c) ^ 2)
      ((2 : ℕ) * (a + 0 * g + c) ^ (2 - 1) * g) 0 := hlin.fun_pow 2
  have hd : ((2 : ℕ) * (a + 0 * g + c) ^ (2 - 1) * g : ℝ) = 2 * (a + c) * g := by
    push_cast; ring
  rwa [hd] at hp

private lemma hasDerivAt_lin_sq (a g : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t * g) ^ 2) (2 * a * g) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a + t * g) g 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const g).const_add a
    have hg : (1 : ℝ) * g = g := one_mul g
    rwa [hg] at h1
  have hp : HasDerivAt (fun t : ℝ => (a + t * g) ^ 2)
      ((2 : ℕ) * (a + 0 * g) ^ (2 - 1) * g) 0 := hlin.fun_pow 2
  have hd : ((2 : ℕ) * (a + 0 * g) ^ (2 - 1) * g : ℝ) = 2 * a * g := by
    push_cast; ring
  rwa [hd] at hp

private lemma hasDerivAt_ballFunc1 (x₁ x₂ u₁ u₂ g₁ g₂ g₃ g₄ : ℝ) :
    HasDerivAt (fun t : ℝ => ballFunc1 (x₁ + t * g₁) (x₂ + t * g₂)
      (u₁ + t * g₃) (u₂ + t * g₄))
      (2 * (x₁ - Real.sqrt 3 / 2) * g₁ + 2 * x₂ * g₂ +
       2 * (u₁ - 3) * g₃ + 2 * (u₂ - 17 / 5) * g₄) 0 := by
  unfold ballFunc1
  have h1 := hasDerivAt_shifted_sq x₁ g₁ (Real.sqrt 3 / 2)
  have h2 := hasDerivAt_lin_sq x₂ g₂
  have h3 := hasDerivAt_shifted_sq u₁ g₃ (3 : ℝ)
  have h4 := hasDerivAt_shifted_sq u₂ g₄ (17 / 5 : ℝ)
  exact ((((h1.fun_add h2).fun_add h3).fun_add h4).sub_const (1 : ℝ))

private lemma hasDerivAt_ballFunc2 (x₁ x₂ u₁ u₂ g₁ g₂ g₃ g₄ : ℝ) :
    HasDerivAt (fun t : ℝ => ballFunc2 (x₁ + t * g₁) (x₂ + t * g₂)
      (u₁ + t * g₃) (u₂ + t * g₄))
      (2 * (x₁ + Real.sqrt 3 / 2) * g₁ + 2 * x₂ * g₂ +
       2 * (u₁ - 17 / 5) * g₃ + 2 * (u₂ - 3) * g₄) 0 := by
  unfold ballFunc2
  have h1 := hasDerivAt_shifted_sq_add x₁ g₁ (Real.sqrt 3 / 2)
  have h2 := hasDerivAt_lin_sq x₂ g₂
  have h3 := hasDerivAt_shifted_sq u₁ g₃ (17 / 5 : ℝ)
  have h4 := hasDerivAt_shifted_sq u₂ g₄ (3 : ℝ)
  exact ((((h1.fun_add h2).fun_add h3).fun_add h4).sub_const (1 : ℝ))

private lemma hasDerivAt_smoothed_comb {f₁ f₂ χ : ℝ → ℝ} {d₁ d₂ s₀ : ℝ}
    (hf₁ : HasDerivAt f₁ d₁ 0) (hf₂ : HasDerivAt f₂ d₂ 0)
    (hχ : HasDerivAt χ s₀ (f₁ 0 - f₂ 0)) :
    HasDerivAt (fun t : ℝ => (f₁ t + f₂ t - χ (f₁ t - f₂ t)) / 2)
      (((1 - s₀) / 2) * d₁ + ((1 + s₀) / 2) * d₂) 0 := by
  have hsub : HasDerivAt (fun t : ℝ => f₁ t - f₂ t) (d₁ - d₂) 0 := hf₁.fun_sub hf₂
  have hcomp : HasDerivAt (fun t : ℝ => χ (f₁ t - f₂ t)) ((d₁ - d₂) • s₀) 0 :=
    hχ.scomp (0 : ℝ) hsub
  have hnum : HasDerivAt (fun t : ℝ => f₁ t + f₂ t - χ (f₁ t - f₂ t))
      (d₁ + d₂ - (d₁ - d₂) • s₀) 0 :=
    (hf₁.fun_add hf₂).fun_sub hcomp
  have hdiv : HasDerivAt (fun t : ℝ => (f₁ t + f₂ t - χ (f₁ t - f₂ t)) / 2)
      ((d₁ + d₂ - (d₁ - d₂) • s₀) / 2) 0 :=
    hnum.div_const (2 : ℝ)
  have heq : (d₁ + d₂ - (d₁ - d₂) • s₀) / 2 =
      ((1 - s₀) / 2) * d₁ + ((1 + s₀) / 2) * d₂ := by
    simp only [smul_eq_mul]; ring
  rwa [heq] at hdiv

private lemma hasDerivAt_radial_ray_aux {χ : ℝ → ℝ} (s₀ : ℝ)
    (x₁ x₂ u₁ u₂ g₁ g₂ g₃ g₄ : ℝ)
    (hχ_at : HasDerivAt χ s₀ (ballFunc1 x₁ x₂ u₁ u₂ - ballFunc2 x₁ x₂ u₁ u₂)) :
    let α := (1 - s₀) / 2
    let β := (1 + s₀) / 2
    HasDerivAt (fun t : ℝ => smoothedDefFunc χ (x₁ + t * g₁) (x₂ + t * g₂)
      (u₁ + t * g₃) (u₂ + t * g₄))
      (2 * (α * (x₁ - Real.sqrt 3 / 2) + β * (x₁ + Real.sqrt 3 / 2)) * g₁ +
       (2 * x₂) * g₂ +
       2 * (α * (u₁ - 3) + β * (u₁ - 17 / 5)) * g₃ +
       2 * (α * (u₂ - 17 / 5) + β * (u₂ - 3)) * g₄) 0 := by
  dsimp only
  have hsub0 : ballFunc1 (x₁ + 0 * g₁) (x₂ + 0 * g₂) (u₁ + 0 * g₃) (u₂ + 0 * g₄) -
      ballFunc2 (x₁ + 0 * g₁) (x₂ + 0 * g₂) (u₁ + 0 * g₃) (u₂ + 0 * g₄) =
      ballFunc1 x₁ x₂ u₁ u₂ - ballFunc2 x₁ x₂ u₁ u₂ := by simp
  have hχ_at' : HasDerivAt χ s₀
      (ballFunc1 (x₁ + 0 * g₁) (x₂ + 0 * g₂) (u₁ + 0 * g₃) (u₂ + 0 * g₄) -
       ballFunc2 (x₁ + 0 * g₁) (x₂ + 0 * g₂) (u₁ + 0 * g₃) (u₂ + 0 * g₄)) := by
    rwa [hsub0]
  have hcomb := hasDerivAt_smoothed_comb
    (hasDerivAt_ballFunc1 x₁ x₂ u₁ u₂ g₁ g₂ g₃ g₄)
    (hasDerivAt_ballFunc2 x₁ x₂ u₁ u₂ g₁ g₂ g₃ g₄)
    hχ_at'
  have hval_eq :
      ((1 - s₀) / 2) *
        (2 * (x₁ - Real.sqrt 3 / 2) * g₁ + 2 * x₂ * g₂ +
         2 * (u₁ - 3) * g₃ + 2 * (u₂ - 17 / 5) * g₄) +
      ((1 + s₀) / 2) *
        (2 * (x₁ + Real.sqrt 3 / 2) * g₁ + 2 * x₂ * g₂ +
         2 * (u₁ - 17 / 5) * g₃ + 2 * (u₂ - 3) * g₄) =
      2 * ((1 - s₀) / 2 * (x₁ - Real.sqrt 3 / 2) + (1 + s₀) / 2 * (x₁ + Real.sqrt 3 / 2)) * g₁ +
        2 * x₂ * g₂ +
        2 * ((1 - s₀) / 2 * (u₁ - 3) + (1 + s₀) / 2 * (u₁ - 17 / 5)) * g₃ +
        2 * ((1 - s₀) / 2 * (u₂ - 17 / 5) + (1 + s₀) / 2 * (u₂ - 3)) * g₄ := by ring
  unfold smoothedDefFunc
  rwa [hval_eq] at hcomb

private lemma hasDerivAt_radial_ray {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ)
    (x₁ x₂ u₁ u₂ g₁ g₂ g₃ g₄ : ℝ) :
    HasDerivAt (fun t : ℝ => smoothedDefFunc χ (x₁ + t * g₁) (x₂ + t * g₂)
      (u₁ + t * g₃) (u₂ + t * g₄))
      ((gradSmoothed χ x₁ x₂ u₁ u₂).1 * g₁ +
       (gradSmoothed χ x₁ x₂ u₁ u₂).2.1 * g₂ +
       (gradSmoothed χ x₁ x₂ u₁ u₂).2.2.1 * g₃ +
       (gradSmoothed χ x₁ x₂ u₁ u₂).2.2.2 * g₄) 0 := by
  unfold gradSmoothed
  exact hasDerivAt_radial_ray_aux
    (deriv χ (ballFunc1 x₁ x₂ u₁ u₂ - ballFunc2 x₁ x₂ u₁ u₂))
    x₁ x₂ u₁ u₂ g₁ g₂ g₃ g₄
    ((hχ.smooth.differentiable (by decide)).differentiableAt.hasDerivAt)

private lemma ray_eventually_eq_lifted {χ : ℝ → ℝ}
    (p : EuclideanSpace ℂ (Fin 3)) (hn1 : 0 < ‖p 1‖) (hn2 : 0 < ‖p 2‖)
    (g₁ g₂ g₃ g₄ : ℝ) :
    let V := mkVec3 ((g₁ : ℂ) + (g₂ : ℂ) * Complex.I)
      ((g₃ / ‖p 1‖ : ℝ) • (p 1)) ((g₄ / ‖p 2‖ : ℝ) • (p 2))
    ∀ᶠ t : ℝ in 𝓝 0,
      liftedDefFunc χ (p + t • V) =
        smoothedDefFunc χ ((p 0).re + t * g₁) ((p 0).im + t * g₂)
          (‖p 1‖ + t * g₃) (‖p 2‖ + t * g₄) := by
  intro V
  have hc1 : ContinuousAt (fun t : ℝ => 1 + t * (g₃ / ‖p 1‖)) 0 := by fun_prop
  have hc2 : ContinuousAt (fun t : ℝ => 1 + t * (g₄ / ‖p 2‖)) 0 := by fun_prop
  have hev1 : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * (g₃ / ‖p 1‖) :=
    hc1.eventually (Ioi_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * (g₄ / ‖p 2‖) :=
    hc2.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [hev1, hev2] with t ht1 ht2
  unfold liftedDefFunc
  have hp0_re : ((p + t • V) 0).re = (p 0).re + t * g₁ := by
    change (p 0 + t • ((g₁ : ℂ) + (g₂ : ℂ) * Complex.I)).re = _
    simp
  have hp0_im : ((p + t • V) 0).im = (p 0).im + t * g₂ := by
    change (p 0 + t • ((g₁ : ℂ) + (g₂ : ℂ) * Complex.I)).im = _
    simp
  have hp1_norm : ‖(p + t • V) 1‖ = ‖p 1‖ + t * g₃ := by
    change ‖p 1 + t • ((g₃ / ‖p 1‖ : ℝ) • p 1)‖ = _
    have hcomb : p 1 + t • ((g₃ / ‖p 1‖ : ℝ) • p 1) = (1 + t * (g₃ / ‖p 1‖)) • p 1 := by
      rw [smul_smul, add_smul, one_smul]
    rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_pos ht1]
    field_simp [hn1.ne']
  have hp2_norm : ‖(p + t • V) 2‖ = ‖p 2‖ + t * g₄ := by
    change ‖p 2 + t • ((g₄ / ‖p 2‖ : ℝ) • p 2)‖ = _
    have hcomb : p 2 + t • ((g₄ / ‖p 2‖ : ℝ) • p 2) = (1 + t * (g₄ / ‖p 2‖)) • p 2 := by
      rw [smul_smul, add_smul, one_smul]
    rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_pos ht2]
    field_simp [hn2.ne']
  rw [hp0_re, hp0_im, hp1_norm, hp2_norm]

private lemma neg_point_near_zero_of_pos_deriv {f : ℝ → ℝ} {S : ℝ}
    (hf0 : f 0 = 0) (hS : 0 < S) (hd : HasDerivAt f S 0)
    {p V : EuclideanSpace ℂ (Fin 3)} {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, t < 0 ∧ f t < 0 ∧ dist p (p + t • V) < ε := by
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) (𝓝[<] 0) (𝓝 S) :=
    hd.tendsto_slope_zero_left
  have hS2 : S / 2 < S := half_lt_self hS
  have hev_slope : ∀ᶠ t : ℝ in 𝓝[<] 0, S / 2 < t⁻¹ • (f (0 + t) - f 0) :=
    hlim.eventually (Ioi_mem_nhds hS2)
  have hc0 : ContinuousAt (fun t : ℝ => dist p (p + t • V)) 0 :=
    (continuous_const.dist (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
  have hev_dist : ∀ᶠ t : ℝ in 𝓝[<] 0, dist p (p + t • V) < ε :=
    (hc0.eventually (Iio_mem_nhds (by simpa using hε))).filter_mono nhdsWithin_le_nhds
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  have hall : ∀ᶠ t : ℝ in 𝓝[<] 0,
      (t < 0 ∧ S / 2 < t⁻¹ • (f (0 + t) - f 0)) ∧ dist p (p + t • V) < ε :=
    (hev_neg.and hev_slope).and hev_dist
  obtain ⟨t, ⟨ht_neg, ht_slope⟩, ht_dist⟩ := hall.exists
  simp only [zero_add, hf0, sub_zero, smul_eq_mul] at ht_slope
  refine ⟨t, ht_neg, ?_, ht_dist⟩
  by_contra hnn
  have hnn' : 0 ≤ f t := not_lt.mp hnn
  have hnonpos : t⁻¹ * f t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht_neg.le) hnn'
  linarith

theorem frontier_domainD_and_fderiv_ne_zero {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ) :
    frontier (domainD χ) = {Z | liftedDefFunc χ Z = 0} ∧
    (∀ p ∈ frontier (domainD χ),
      p ∈ smoothCollarU ∧
      liftedDefFunc χ p = 0 ∧
      fderiv ℝ (liftedDefFunc χ) p ≠ 0) := by
  have hcont : Continuous (liftedDefFunc χ) := continuous_liftedDefFunc hχ.smooth.continuous
  have hopen : IsOpen (domainD χ) := isOpen_domainD hχ
  have hzero_props : ∀ p : EuclideanSpace ℂ (Fin 3), liftedDefFunc χ p = 0 →
      p ∈ smoothCollarU ∧ fderiv ℝ (liftedDefFunc χ) p ≠ 0 ∧ p ∈ closure (domainD χ) := by
    intro p hp0
    obtain ⟨hu1_gt, _, hu2_gt, _, _⟩ :=
      fiber_positive_and_bounded_on_sublevel hχ (le_of_eq hp0)
    have hpU : p ∈ smoothCollarU := ⟨by linarith, by linarith⟩
    have hn1_pos : 0 < ‖p 1‖ := by linarith
    have hn2_pos : 0 < ‖p 2‖ := by linarith
    set g := gradSmoothed χ (p 0).re (p 0).im ‖p 1‖ ‖p 2‖ with hg_def
    have hg_pos : 0 < g.1 ^ 2 + g.2.1 ^ 2 + g.2.2.1 ^ 2 + g.2.2.2 ^ 2 :=
      gradSmoothed_ne_zero_of_nonneg hχ (le_of_eq hp0.symm)
    set V := mkVec3 ((g.1 : ℂ) + (g.2.1 : ℂ) * Complex.I)
      ((g.2.2.1 / ‖p 1‖ : ℝ) • (p 1)) ((g.2.2.2 / ‖p 2‖ : ℝ) • (p 2))
    have hev := ray_eventually_eq_lifted (χ := χ) p hn1_pos hn2_pos g.1 g.2.1 g.2.2.1 g.2.2.2
    have hray : HasDerivAt (fun t : ℝ => liftedDefFunc χ (p + t • V))
        (g.1 ^ 2 + g.2.1 ^ 2 + g.2.2.1 ^ 2 + g.2.2.2 ^ 2) 0 := by
      have hd0 := hasDerivAt_radial_ray hχ (p 0).re (p 0).im ‖p 1‖ ‖p 2‖
        g.1 g.2.1 g.2.2.1 g.2.2.2
      rw [← hg_def] at hd0
      have hsq : g.1 * g.1 + g.2.1 * g.2.1 + g.2.2.1 * g.2.2.1 + g.2.2.2 * g.2.2.2 =
          g.1 ^ 2 + g.2.1 ^ 2 + g.2.2.1 ^ 2 + g.2.2.2 ^ 2 := by ring
      rw [hsq] at hd0
      exact hd0.congr_of_eventuallyEq hev
    have hdiff_p : DifferentiableAt ℝ (liftedDefFunc χ) p := by
      have hcd := (contDiffOn_liftedDefFunc hχ p hpU).contDiffAt
        (isOpen_smoothCollarU.mem_nhds hpU)
      exact hcd.differentiableAt (by decide)
    have hline : HasDerivAt (fun t : ℝ => p + t • V) V 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add p
    have hchain : HasDerivAt (fun t : ℝ => liftedDefFunc χ (p + t • V))
        ((fderiv ℝ (liftedDefFunc χ) p) V) 0 := by
      have hfderiv : HasFDerivAt (liftedDefFunc χ) (fderiv ℝ (liftedDefFunc χ) p)
          (p + (0 : ℝ) • V) := by simpa using hdiff_p.hasFDerivAt
      exact hfderiv.comp_hasDerivAt 0 hline
    have hfV_eq : (fderiv ℝ (liftedDefFunc χ) p) V =
        g.1 ^ 2 + g.2.1 ^ 2 + g.2.2.1 ^ 2 + g.2.2.2 ^ 2 :=
      hchain.unique hray
    have hfderiv_ne : fderiv ℝ (liftedDefFunc χ) p ≠ 0 := by
      intro h0
      rw [h0, zero_apply] at hfV_eq
      linarith
    have hp_clos : p ∈ closure (domainD χ) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t, _, hft, hdist⟩ := neg_point_near_zero_of_pos_deriv
        (f := fun t => liftedDefFunc χ (p + t • V)) (by simpa using hp0) hg_pos hray
        (p := p) (V := V) hε
      exact ⟨p + t • V, hft, hdist⟩
    exact ⟨hpU, hfderiv_ne, hp_clos⟩
  have hfr_eq : frontier (domainD χ) = {Z | liftedDefFunc χ Z = 0} := by
    ext p
    rw [frontier, Set.mem_sdiff, hopen.interior_eq]
    constructor
    · rintro ⟨hp_cl, hp_not⟩
      have hle : liftedDefFunc χ p ≤ 0 := by
        have hcl_sub : closure (domainD χ) ⊆ {Z | liftedDefFunc χ Z ≤ 0} :=
          closure_minimal (fun Z (hZ : liftedDefFunc χ Z < 0) => le_of_lt hZ)
            (isClosed_le hcont continuous_const)
        exact hcl_sub hp_cl
      have hge : 0 ≤ liftedDefFunc χ p := not_lt.mp hp_not
      exact le_antisymm hle hge
    · intro hp0
      exact ⟨(hzero_props p hp0).2.2, by change ¬(liftedDefFunc χ p < 0); rw [hp0]; norm_num⟩
  refine ⟨hfr_eq, fun p hp => ?_⟩
  rw [hfr_eq] at hp
  obtain ⟨hpU, hfne, _⟩ := hzero_props p hp
  exact ⟨hpU, hp, hfne⟩

/-! ## 5. Planar Projection `π_z(D) = G`, Perturbation Locus `K ⋐ G`, and Area Margins -/

/-- Open unit disk `U₁ = {|z - c₁| < 1}` in `ℂ`. -/
def diskU1 : Set ℂ := Metric.ball c1Center 1

/-- Open unit disk `U₂ = {|z - c₂| < 1}` in `ℂ`. -/
def diskU2 : Set ℂ := Metric.ball c2Center 1

/-- Planar union `G = U₁ ∪ U₂`. -/
def lensUnionG : Set ℂ := diskU1 ∪ diskU2

/-- Compact perturbation locus `K = {z : min |z - c₁| |z - c₂| ≤ 97/100 ∧ max |z - c₁| |z - c₂| ≤ 101/100}`. -/
def perturbationK : Set ℂ :=
  {z : ℂ | min ‖z - c1Center‖ ‖z - c2Center‖ ≤ 97 / 100 ∧
           max ‖z - c1Center‖ ‖z - c2Center‖ ≤ 101 / 100}

/-- Intermediate open domain `V = {z : min |z - c₁| |z - c₂| < 985/1000}`. -/
def domainV : Set ℂ :=
  {z : ℂ | min ‖z - c1Center‖ ‖z - c2Center‖ < 985 / 1000}

lemma norm_sq_sub_c1 (z : ℂ) :
    ‖z - c1Center‖ ^ 2 = (z.re - Real.sqrt 3 / 2) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [c1Center]; ring

lemma norm_sq_sub_c2 (z : ℂ) :
    ‖z - c2Center‖ ^ 2 = (z.re + Real.sqrt 3 / 2) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [c2Center]; ring

theorem perturbation_bounds_mem_K (z : ℂ) (u₁ u₂ : ℝ)
    (hf1 : ballFunc1 z.re z.im u₁ u₂ ≤ 2 * etaSmooth)
    (hf2 : ballFunc2 z.re z.im u₁ u₂ ≤ 2 * etaSmooth) :
    z ∈ perturbationK := by
  change min ‖z - c1Center‖ ‖z - c2Center‖ ≤ 97 / 100 ∧
    max ‖z - c1Center‖ ‖z - c2Center‖ ≤ 101 / 100
  have hn1 := norm_sq_sub_c1 z
  have hn2 := norm_sq_sub_c2 z
  unfold ballFunc1 etaSmooth at hf1
  unfold ballFunc2 etaSmooth at hf2
  have hmax1 : ‖z - c1Center‖ ≤ 101 / 100 := by
    have hsq : ‖z - c1Center‖ ^ 2 ≤ (101 / 100 : ℝ) ^ 2 := by
      rw [hn1]; nlinarith [sq_nonneg (u₁ - 3), sq_nonneg (u₂ - 17 / 5)]
    nlinarith [norm_nonneg (z - c1Center)]
  have hmax2 : ‖z - c2Center‖ ≤ 101 / 100 := by
    have hsq : ‖z - c2Center‖ ^ 2 ≤ (101 / 100 : ℝ) ^ 2 := by
      rw [hn2]; nlinarith [sq_nonneg (u₁ - 17 / 5), sq_nonneg (u₂ - 3)]
    nlinarith [norm_nonneg (z - c2Center)]
  have hgap : 4 / 25 ≤ ((u₁ - 3) ^ 2 + (u₂ - 17 / 5) ^ 2) +
      ((u₁ - 17 / 5) ^ 2 + (u₂ - 3) ^ 2) := by
    nlinarith [sq_nonneg (u₁ - 16 / 5), sq_nonneg (u₂ - 16 / 5)]
  have hmin : min ‖z - c1Center‖ ‖z - c2Center‖ ≤ 97 / 100 := by
    rcases le_total (2 / 25 : ℝ) ((u₁ - 3) ^ 2 + (u₂ - 17 / 5) ^ 2) with hg1 | hg1
    · apply le_trans (min_le_left _ _)
      have hsq : ‖z - c1Center‖ ^ 2 ≤ (97 / 100 : ℝ) ^ 2 := by
        rw [hn1]; linarith
      nlinarith [norm_nonneg (z - c1Center)]
    · apply le_trans (min_le_right _ _)
      have hg2 : 2 / 25 ≤ (u₁ - 17 / 5) ^ 2 + (u₂ - 3) ^ 2 := by linarith
      have hsq : ‖z - c2Center‖ ^ 2 ≤ (97 / 100 : ℝ) ^ 2 := by
        rw [hn2]; linarith
      nlinarith [norm_nonneg (z - c2Center)]
  exact ⟨hmin, max_le hmax1 hmax2⟩

theorem perturbation_localization {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ)
    (z : ℂ) (u₁ u₂ : ℝ) :
    ((ballFunc1 z.re z.im u₁ u₂ ≤ 0 ∧ ballFunc2 z.re z.im u₁ u₂ ≤ 0) → z ∈ perturbationK) ∧
    ((smoothedDefFunc χ z.re z.im u₁ u₂ ≤ 0 ∧
      |ballFunc1 z.re z.im u₁ u₂ - ballFunc2 z.re z.im u₁ u₂| ≤ etaSmooth) →
      z ∈ perturbationK) ∧
    (z ∉ perturbationK →
      (smoothedDefFunc χ z.re z.im u₁ u₂ = 0 ↔
        (ballFunc1 z.re z.im u₁ u₂ = 0 ∨ ballFunc2 z.re z.im u₁ u₂ = 0)) ∧
      ¬(ballFunc1 z.re z.im u₁ u₂ ≤ 0 ∧ ballFunc2 z.re z.im u₁ u₂ ≤ 0)) := by
  have h1 : (ballFunc1 z.re z.im u₁ u₂ ≤ 0 ∧ ballFunc2 z.re z.im u₁ u₂ ≤ 0) →
      z ∈ perturbationK := by
    rintro ⟨hf1, hf2⟩
    exact perturbation_bounds_mem_K z u₁ u₂
      (le_trans hf1 (by norm_num [etaSmooth])) (le_trans hf2 (by norm_num [etaSmooth]))
  have h2 : (smoothedDefFunc χ z.re z.im u₁ u₂ ≤ 0 ∧
      |ballFunc1 z.re z.im u₁ u₂ - ballFunc2 z.re z.im u₁ u₂| ≤ etaSmooth) →
      z ∈ perturbationK := by
    rintro ⟨hm, hstrip⟩
    have hmin : min (ballFunc1 z.re z.im u₁ u₂) (ballFunc2 z.re z.im u₁ u₂) ≤ etaSmooth / 2 := by
      have hs := (smoothedDefFunc_sandwich hχ z.re z.im u₁ u₂).1
      linarith
    rw [abs_le] at hstrip
    rcases min_le_iff.mp hmin with hf1 | hf2
    · exact perturbation_bounds_mem_K z u₁ u₂
        (by unfold etaSmooth at *; linarith) (by unfold etaSmooth at *; linarith)
    · exact perturbation_bounds_mem_K z u₁ u₂
        (by unfold etaSmooth at *; linarith) (by unfold etaSmooth at *; linarith)
  refine ⟨h1, h2, fun hz => ⟨?_, fun hboth => hz (h1 hboth)⟩⟩
  constructor
  · intro hm0
    have hnot_strip : etaSmooth < |ballFunc1 z.re z.im u₁ u₂ - ballFunc2 z.re z.im u₁ u₂| := by
      by_contra hle
      exact hz (h2 ⟨le_of_eq hm0, not_lt.mp hle⟩)
    have hχ_eq := hχ.eq_abs_outside _ (le_of_lt hnot_strip)
    have hm_min : smoothedDefFunc χ z.re z.im u₁ u₂ =
        min (ballFunc1 z.re z.im u₁ u₂) (ballFunc2 z.re z.im u₁ u₂) := by
      unfold smoothedDefFunc
      rw [hχ_eq]
      rcases le_total (ballFunc1 z.re z.im u₁ u₂) (ballFunc2 z.re z.im u₁ u₂) with hab | hab
      · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring
    rw [hm_min] at hm0
    rcases le_total (ballFunc1 z.re z.im u₁ u₂) (ballFunc2 z.re z.im u₁ u₂) with hab | hab
    · left; rwa [min_eq_left hab] at hm0
    · right; rwa [min_eq_right hab] at hm0
  · rintro (hf10 | hf20)
    · have hf2_gt : etaSmooth < ballFunc2 z.re z.im u₁ u₂ := by
        by_contra hle
        have hle' : ballFunc2 z.re z.im u₁ u₂ ≤ etaSmooth := not_lt.mp hle
        exact hz (perturbation_bounds_mem_K z u₁ u₂
          (by rw [hf10]; norm_num [etaSmooth]) (by unfold etaSmooth at *; linarith))
      have habs : etaSmooth ≤ |ballFunc1 z.re z.im u₁ u₂ - ballFunc2 z.re z.im u₁ u₂| := by
        rw [hf10, zero_sub, abs_neg, abs_of_pos (lt_trans (by norm_num [etaSmooth]) hf2_gt)]
        exact le_of_lt hf2_gt
      unfold smoothedDefFunc
      rw [hχ.eq_abs_outside _ habs, hf10, zero_sub, abs_neg,
          abs_of_pos (lt_trans (by norm_num [etaSmooth]) hf2_gt)]
      ring
    · have hf1_gt : etaSmooth < ballFunc1 z.re z.im u₁ u₂ := by
        by_contra hle
        have hle' : ballFunc1 z.re z.im u₁ u₂ ≤ etaSmooth := not_lt.mp hle
        exact hz (perturbation_bounds_mem_K z u₁ u₂
          (by unfold etaSmooth at *; linarith) (by rw [hf20]; norm_num [etaSmooth]))
      have habs : etaSmooth ≤ |ballFunc1 z.re z.im u₁ u₂ - ballFunc2 z.re z.im u₁ u₂| := by
        rw [hf20, sub_zero, abs_of_pos (lt_trans (by norm_num [etaSmooth]) hf1_gt)]
        exact le_of_lt hf1_gt
      unfold smoothedDefFunc
      rw [hχ.eq_abs_outside _ habs, hf20, sub_zero,
          abs_of_pos (lt_trans (by norm_num [etaSmooth]) hf1_gt)]
      ring

theorem planar_projection_eq_lensUnionG {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ) :
    (fun Z : EuclideanSpace ℂ (Fin 3) => Z 0) '' (domainD χ) = lensUnionG := by
  ext z
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    change smoothedDefFunc χ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ < 0 at hZ
    by_cases hstrip : |ballFunc1 (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ -
        ballFunc2 (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖| ≤ etaSmooth
    · have hzK := (perturbation_localization hχ (Z 0) ‖Z 1‖ ‖Z 2‖).2.1 ⟨le_of_lt hZ, hstrip⟩
      unfold perturbationK at hzK
      unfold lensUnionG diskU1 diskU2
      rcases min_le_iff.mp hzK.1 with h1 | h2
      · left; rw [Metric.mem_ball, dist_eq_norm]; linarith
      · right; rw [Metric.mem_ball, dist_eq_norm]; linarith
    · have hgt : etaSmooth < |ballFunc1 (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ -
          ballFunc2 (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖| := not_le.mp hstrip
      have hχ_eq := hχ.eq_abs_outside _ (le_of_lt hgt)
      have hm_min : smoothedDefFunc χ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ =
          min (ballFunc1 (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖)
              (ballFunc2 (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖) := by
        unfold smoothedDefFunc
        rw [hχ_eq]
        rcases le_total (ballFunc1 (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖)
            (ballFunc2 (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖) with hab | hab
        · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring
      rw [hm_min, min_lt_iff] at hZ
      rcases hZ with hf1 | hf2
      · left
        rw [diskU1, Metric.mem_ball, dist_eq_norm]
        have hsq : ‖Z 0 - c1Center‖ ^ 2 < 1 := by
          rw [norm_sq_sub_c1]; unfold ballFunc1 at hf1
          nlinarith [sq_nonneg (‖Z 1‖ - 3), sq_nonneg (‖Z 2‖ - 17 / 5)]
        by_contra hge
        have hge' : 1 ≤ ‖Z 0 - c1Center‖ := not_lt.mp hge
        nlinarith [norm_nonneg (Z 0 - c1Center)]
      · right
        rw [diskU2, Metric.mem_ball, dist_eq_norm]
        have hsq : ‖Z 0 - c2Center‖ ^ 2 < 1 := by
          rw [norm_sq_sub_c2]; unfold ballFunc2 at hf2
          nlinarith [sq_nonneg (‖Z 1‖ - 17 / 5), sq_nonneg (‖Z 2‖ - 3)]
        by_contra hge
        have hge' : 1 ≤ ‖Z 0 - c2Center‖ := not_lt.mp hge
        nlinarith [norm_nonneg (Z 0 - c2Center)]
  · rintro (hz1 | hz2)
    · rw [diskU1, Metric.mem_ball, dist_eq_norm] at hz1
      let Z := mkVec3 z (3 : ℂ) (17 / 5 : ℂ)
      refine ⟨Z, ?_, rfl⟩
      change smoothedDefFunc χ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ < 0
      simp only [Z, mkVec3_zero, mkVec3_one, mkVec3_two]
      have hc1 : ‖(3 : ℂ)‖ = 3 := by norm_num
      have hc2 : ‖(17 / 5 : ℂ)‖ = 17 / 5 := by norm_num
      rw [hc1, hc2]
      have hf1 : ballFunc1 z.re z.im 3 (17 / 5) < 0 := by
        unfold ballFunc1
        have hn := norm_sq_sub_c1 z
        have hlt1 : ‖z - c1Center‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z - c1Center)]
        linarith
      linarith [(smoothedDefFunc_sandwich hχ z.re z.im 3 (17 / 5)).2,
        min_le_left (ballFunc1 z.re z.im 3 (17 / 5)) (ballFunc2 z.re z.im 3 (17 / 5))]
    · rw [diskU2, Metric.mem_ball, dist_eq_norm] at hz2
      let Z := mkVec3 z (17 / 5 : ℂ) (3 : ℂ)
      refine ⟨Z, ?_, rfl⟩
      change smoothedDefFunc χ (Z 0).re (Z 0).im ‖Z 1‖ ‖Z 2‖ < 0
      simp only [Z, mkVec3_zero, mkVec3_one, mkVec3_two]
      have hc1 : ‖(17 / 5 : ℂ)‖ = 17 / 5 := by norm_num
      have hc2 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [hc1, hc2]
      have hf2 : ballFunc2 z.re z.im (17 / 5) 3 < 0 := by
        unfold ballFunc2
        have hn := norm_sq_sub_c2 z
        have hlt1 : ‖z - c2Center‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z - c2Center)]
        linarith
      linarith [(smoothedDefFunc_sandwich hχ z.re z.im (17 / 5) 3).2,
        min_le_right (ballFunc1 z.re z.im (17 / 5) 3) (ballFunc2 z.re z.im (17 / 5) 3)]

theorem isCompact_perturbationK_and_subset_V :
    IsCompact perturbationK ∧
    perturbationK ⊆ domainV ∧
    domainV ⊆ lensUnionG ∧
    IsOpen domainV ∧
    Bornology.IsBounded domainV ∧
    (97 / 100 : ℝ) < 985 / 1000 - 1 / 200 ∧
    (985 / 1000 + 1 / 200 : ℝ) < 1 ∧
    (∀ ζ ∈ frontier domainV,
      (Metric.closedBall ζ (1 / 200) ⊆ diskU1 \ perturbationK) ∨
      (Metric.closedBall ζ (1 / 200) ⊆ diskU2 \ perturbationK)) := by
  have hc_min : Continuous (fun z : ℂ => min ‖z - c1Center‖ ‖z - c2Center‖) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).min
      (continuous_norm.comp (continuous_id.sub continuous_const))
  have hc_max : Continuous (fun z : ℂ => max ‖z - c1Center‖ ‖z - c2Center‖) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).max
      (continuous_norm.comp (continuous_id.sub continuous_const))
  have hclosedK : IsClosed perturbationK :=
    (isClosed_le hc_min continuous_const).inter (isClosed_le hc_max continuous_const)
  have hbddK : Bornology.IsBounded perturbationK := by
    rw [Metric.isBounded_iff_subset_closedBall c1Center]
    refine ⟨101 / 100, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans (le_max_left _ _) hz.2
  have hcompK : IsCompact perturbationK :=
    Metric.isCompact_of_isClosed_isBounded hclosedK hbddK
  have hKV : perturbationK ⊆ domainV := by
    intro z hz
    change min ‖z - c1Center‖ ‖z - c2Center‖ < 985 / 1000
    exact lt_of_le_of_lt hz.1 (by norm_num)
  have hVG : domainV ⊆ lensUnionG := by
    intro z hz
    change min ‖z - c1Center‖ ‖z - c2Center‖ < 985 / 1000 at hz
    rcases min_lt_iff.mp hz with h1 | h2
    · left; rw [diskU1, Metric.mem_ball, dist_eq_norm]; linarith
    · right; rw [diskU2, Metric.mem_ball, dist_eq_norm]; linarith
  have hopenV : IsOpen domainV := isOpen_lt hc_min continuous_const
  have hbddV : Bornology.IsBounded domainV :=
    ((Metric.isBounded_ball (x := c1Center) (r := 1)).union
      (Metric.isBounded_ball (x := c2Center) (r := 1))).subset hVG
  refine ⟨hcompK, hKV, hVG, hopenV, hbddV, by norm_num, by norm_num, ?_⟩
  intro ζ hζ
  rw [frontier, Set.mem_sdiff, hopenV.interior_eq] at hζ
  have hcl_sub : closure domainV ⊆ {z : ℂ | min ‖z - c1Center‖ ‖z - c2Center‖ ≤ 985 / 1000} :=
    closure_minimal (fun z (hz : min ‖z - c1Center‖ ‖z - c2Center‖ < 985 / 1000) => le_of_lt hz)
      (isClosed_le hc_min continuous_const)
  have hle : min ‖ζ - c1Center‖ ‖ζ - c2Center‖ ≤ 985 / 1000 := hcl_sub hζ.1
  have hge : 985 / 1000 ≤ min ‖ζ - c1Center‖ ‖ζ - c2Center‖ := not_lt.mp hζ.2
  have heq : min ‖ζ - c1Center‖ ‖ζ - c2Center‖ = 985 / 1000 := le_antisymm hle hge
  have hboth_ge : 985 / 1000 ≤ ‖ζ - c1Center‖ ∧ 985 / 1000 ≤ ‖ζ - c2Center‖ :=
    ⟨le_trans hge (min_le_left _ _), le_trans hge (min_le_right _ _)⟩
  have hnotK : ∀ w ∈ Metric.closedBall ζ (1 / 200), w ∉ perturbationK := by
    intro w hw hwK
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hw1 : 98 / 100 ≤ ‖w - c1Center‖ := by
      have htri := norm_sub_norm_le (ζ - c1Center) (ζ - w)
      have hsub : (ζ - c1Center) - (ζ - w) = w - c1Center := by ring
      rw [hsub, norm_sub_rev ζ w] at htri
      linarith [hboth_ge.1]
    have hw2 : 98 / 100 ≤ ‖w - c2Center‖ := by
      have htri := norm_sub_norm_le (ζ - c2Center) (ζ - w)
      have hsub : (ζ - c2Center) - (ζ - w) = w - c2Center := by ring
      rw [hsub, norm_sub_rev ζ w] at htri
      linarith [hboth_ge.2]
    have hmin_w : 98 / 100 ≤ min ‖w - c1Center‖ ‖w - c2Center‖ := le_min hw1 hw2
    linarith [hwK.1]
  rcases min_cases ‖ζ - c1Center‖ ‖ζ - c2Center‖ with ⟨hm1, _⟩ | ⟨hm2, _⟩
  · left
    intro w hw
    refine ⟨?_, hnotK w hw⟩
    rw [diskU1, Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have htri := norm_add_le (w - ζ) (ζ - c1Center)
    have hadd : (w - ζ) + (ζ - c1Center) = w - c1Center := by ring
    rw [hadd] at htri
    linarith [heq, hm1]
  · right
    intro w hw
    refine ⟨?_, hnotK w hw⟩
    rw [diskU2, Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have htri := norm_add_le (w - ζ) (ζ - c2Center)
    have hadd : (w - ζ) + (ζ - c2Center) = w - c2Center := by ring
    rw [hadd] at htri
    linarith [heq, hm2]

theorem axial_area_and_tv_margins {χ : ℝ → ℝ} (hχ : AdmissibleSmoothing etaSmooth χ) :
    (∀ v : ℝ, 0 < axialProfile χ v →
      |v| < 2 ∧ axialProfile χ v < 2 ∧
      |deriv (axialProfile χ) v| ≤ 2 * |v| + dDist ∧ 2 * |v| + dDist < 6) ∧
    4 * Real.pi *
      (∫ v in (-2 : ℝ)..2,
        Real.sqrt (max 0 (axialProfile χ v)) *
        Real.sqrt (max 0 (axialProfile χ v) + (deriv (axialProfile χ) v) ^ 2 / 4)) ≤
      16 * Real.pi * Real.sqrt 22 ∧
    16 * Real.pi * Real.sqrt 22 * 125 / (102 * Real.pi) = 1000 * Real.sqrt 22 / 51 ∧
    16 * Real.pi * Real.sqrt 22 * 125 / (102 * Real.pi) < 200 ∧
    16 * Real.pi * Real.sqrt 22 * 125 / (102 * Real.pi) + 2 * Real.pi < 1000 := by
  have hd_lt : dDist < 92 / 50 := by
    unfold dDist dSq
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hderiv_H : ∀ v : ℝ, |deriv (axialProfile χ) v| ≤ 2 * |v| + dDist := by
    intro v
    have hd1 : HasDerivAt (fun t : ℝ => 1 - dSq / 4 - t ^ 2) (-(2 * v)) v := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v) v := by
        convert (hasDerivAt_id' v).fun_pow 2 using 1; ring
      convert (hasDerivAt_const v (1 - dSq / 4)).sub hp using 1
      ring
    have hd2 : HasDerivAt (fun t : ℝ => χ (2 * dDist * t) / 2)
        (deriv χ (2 * dDist * v) * dDist) v := by
      have hχ_at : HasDerivAt χ (deriv χ (2 * dDist * v)) (2 * dDist * v) :=
        (hχ.smooth.differentiable (by decide)).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => 2 * dDist * t) (2 * dDist) v := by
        simpa [mul_one] using (hasDerivAt_id' v).const_mul (2 * dDist)
      have hc := (hχ_at.comp v hlin).div_const 2
      have hfn : (χ ∘ fun t => 2 * dDist * t) = fun t => χ (2 * dDist * t) := rfl
      rw [hfn] at hc
      convert hc using 1
      ring
    have hd : deriv (axialProfile χ) v = -(2 * v) + deriv χ (2 * dDist * v) * dDist :=
      (hd1.add hd2).deriv
    rw [hd]
    have hb := hχ.deriv_bound (2 * dDist * v)
    have hd_nn : 0 ≤ dDist := dDist_pos.le
    calc |-(2 * v) + deriv χ (2 * dDist * v) * dDist|
      _ ≤ |-(2 * v)| + |deriv χ (2 * dDist * v) * dDist| := abs_add_le _ _
      _ = 2 * |v| + |deriv χ (2 * dDist * v)| * dDist := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hd_nn]
      _ ≤ 2 * |v| + 1 * dDist := by gcongr
      _ = 2 * |v| + dDist := by ring
  have hpt : ∀ v : ℝ, 0 < axialProfile χ v →
      |v| < 2 ∧ axialProfile χ v < 2 ∧
      |deriv (axialProfile χ) v| ≤ 2 * |v| + dDist ∧ 2 * |v| + dDist < 6 := by
    intro v hv
    have hhi := hχ.upper (2 * dDist * v)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos dDist_pos] at hhi
    unfold axialProfile at hv ⊢
    have hd_val : dSq = 83 / 25 := rfl
    have he_val : etaSmooth = 1 / 10000 := rfl
    have hv_lt2 : |v| < 2 := by
      by_contra hge
      have hge' : 2 ≤ |v| := not_lt.mp hge
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      nlinarith
    have hH_lt2 : 1 - dSq / 4 - v ^ 2 + χ (2 * dDist * v) / 2 < 2 := by
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      have hd2 : dDist ^ 2 = dSq := dDist_sq
      nlinarith [sq_nonneg (|v| - dDist / 2)]
    exact ⟨hv_lt2, hH_lt2, hderiv_H v, by linarith⟩
  have hχ_s : ContDiff ℝ ∞ χ := hχ.smooth
  have hH_smooth : ContDiff ℝ ∞ (axialProfile χ) := by
    unfold axialProfile
    have hlin : ContDiff ℝ ∞ (fun v : ℝ => 2 * dDist * v) := contDiff_const.mul contDiff_id
    exact ((contDiff_const.sub (contDiff_id.pow 2)).add ((hχ_s.comp hlin).div_const 2))
  have hH_s2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (axialProfile χ) := hH_smooth.of_le (by simp)
  have hcdH : Continuous (deriv (axialProfile χ)) := by
    change ContDiff ℝ ((1 : ℕ∞) + 1) (axialProfile χ) at hH_s2
    exact ((contDiff_succ_iff_deriv.mp hH_s2).2.2).continuous
  have hcont_int : Continuous (fun v : ℝ =>
      Real.sqrt (max 0 (axialProfile χ v)) *
      Real.sqrt (max 0 (axialProfile χ v) + (deriv (axialProfile χ) v) ^ 2 / 4)) := by
    have hcH : Continuous (axialProfile χ) := hH_smooth.continuous
    fun_prop
  have hint_le : (∫ v in (-2 : ℝ)..2,
        Real.sqrt (max 0 (axialProfile χ v)) *
        Real.sqrt (max 0 (axialProfile χ v) + (deriv (axialProfile χ) v) ^ 2 / 4)) ≤
      4 * Real.sqrt 22 := by
    have hconst : 4 * Real.sqrt 22 = ∫ _v in (-2 : ℝ)..2, Real.sqrt 22 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    apply integral_mono_on (by norm_num) (hcont_int.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro v _
    by_cases hpos : 0 < axialProfile χ v
    · obtain ⟨_, hH2, hd1, hd6⟩ := hpt v hpos
      have hm_eq : max 0 (axialProfile χ v) = axialProfile χ v := max_eq_right hpos.le
      rw [hm_eq]
      have hd_sq : (deriv (axialProfile χ) v) ^ 2 ≤ 36 := by
        have habs6 : |deriv (axialProfile χ) v| ≤ 6 := le_trans hd1 (le_of_lt hd6)
        have h6 : (36 : ℝ) = 6 ^ 2 := by norm_num
        rw [h6, ← sq_abs]
        gcongr
      rw [← Real.sqrt_mul hpos.le]
      apply Real.sqrt_le_sqrt
      nlinarith
    · have hle0 : axialProfile χ v ≤ 0 := not_lt.mp hpos
      have hm_zero : max 0 (axialProfile χ v) = 0 := max_eq_left hle0
      rw [hm_zero, Real.sqrt_zero, zero_mul]
      exact Real.sqrt_nonneg 22
  have harea_le : 4 * Real.pi *
      (∫ v in (-2 : ℝ)..2,
        Real.sqrt (max 0 (axialProfile χ v)) *
        Real.sqrt (max 0 (axialProfile χ v) + (deriv (axialProfile χ) v) ^ 2 / 4)) ≤
      16 * Real.pi * Real.sqrt 22 := by
    nlinarith [Real.pi_pos, hint_le]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hcancel : 16 * Real.pi * Real.sqrt 22 * 125 / (102 * Real.pi) =
      1000 * Real.sqrt 22 / 51 := by
    field_simp [hpi_ne]; norm_num
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hsq22_lt : Real.sqrt 22 < 47 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h200 : 16 * Real.pi * Real.sqrt 22 * 125 / (102 * Real.pi) < 200 := by
    rw [hcancel]; linarith
  have h1000 : 16 * Real.pi * Real.sqrt 22 * 125 / (102 * Real.pi) + 2 * Real.pi < 1000 := by
    linarith
  exact ⟨hpt, harea_le, hcancel, h200, h1000⟩

end SzegoFixedPoleSmooth
