import HartogsSzegoParity.MarcinkiewiczAndOrlicz
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Classical 2D Hartogs Triangle `bℍ`: Exact Moments, Blow-Up Rates, and `β = 1/2` Counterexample

This module formalizes the boundary measure `σ` on the topological boundary `bℍ = E₁ ∪ E₂` of the
classical 2D Hartogs triangle `ℍ = {(z₁, z₂) ∈ ℂ² : |z₁| < |z₂| < 1}` (following D.-J. Choi and
K. D. Koenig, *J. Geom. Anal.* **36** (2026), Art. 374, eq. (2), p. 4) and proves unconditionally:

1. **Exact Surface Mass & Critical Mode Moments:**
   * `σ(bℍ) = 10 π² / 3`.
   * Angular Fourier orthogonality of all `(0, -1)`-phase profiles against `(z₁/z₂)^m z₂^k` for
     every `(m, k) ∈ ℕ × ℤ` with `k ≥ -1` and `(m, k) ≠ (0, -1)`.
   * Exact `L^q(bℍ)` moment of `φ_{0, -1}(z) = 1 / (√6 π z₂)` for `1 ≤ q < 3`:
     `∫⁻ z, ‖φ_{0,-1}(z)‖ₑ^q ∂σ = (4π² / (6π²)^{q/2}) ((5 - q) / (2(3 - q)))`, unit `L²` norm at
     `q = 2`, and divergence (`= ⊤`) for all `q ≥ 3`.
   * Radial Hölder exponent identity `∫₀¹ r^{(1 - 2/p) p'} dr = (p - 1)/(2p - 3)` (`p > 3/2`),
     finite `= 2/3` at `p = 3` on `E₂ ← E₁`.
2. **Exact Rank-1 Lower Bound, Global & Asymptotic Endpoint Constants, and Blow-Up Outside `(3/2, 3)`:**
   * Exact norm `(2/3) ((5 - p)/(2(3 - p)))^{1/p} ((5 - p')/(2(3 - p')))^{1/p'}` across `3/2 < p < 3`.
   * Both global non-asymptotic lower bounds AND exact `Tendsto` endpoint limits with prefactors
     `(2/3)(7/6)^{2/3}` (`p ↑ 3⁻`) and `4^{-1/3}(2/3)(7/6)^{2/3}` (`p ↓ (3/2)⁺`).
   * Unboundedness on `L^p(bℍ)` for all `1 ≤ p ≤ 3/2` and all `p ≥ 3`.
3. **Sharp Lorentz Radial Identity & Explicit Critical `β = 1/2` Counterexample `f_V`:**
   * Exact Lorentz substitution `∫₀^{4π²/3} g((3t/(4π²))^{1/3}) t^{-1/3} dt = (4π²)^{2/3} 3^{1/3} ∫₀¹ g(r) r dr`.
   * Explicit witness `f_V` (`eq. (2.12)`): uniform modular bound `≤ 32π²√3` for all `V > 1` and
     `0 ≤ β ≤ 1/2` while the radial `(0, -1)` integral equals `4((1 + V)^{1/4} - 1) → +∞`, proving
     unboundedness into `L^{3/2}(bℍ)`, `L^{3/2, ∞}(bℍ)`, `L¹(bℍ)`, and `L^{1, ∞}(bℍ)`.
-/

noncomputable section

open Set Filter MeasureTheory Real intervalIntegral
open scoped ENNReal Topology ComplexConjugate

namespace HartogsSzegoParity

/-! ## 1. Concrete 2D Hartogs Boundary Measure `σ_bH` on `ℂ × ℂ` -/

/-- Parameter cube `(0, 1) × ((-π, π) × (-π, π))` for each smooth 3-dimensional face of `bℍ`. -/
def hartogs2dParamCube : Set (ℝ × ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)

theorem measurableSet_hartogs2dParamCube : MeasurableSet hartogs2dParamCube :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

/-- Polar parametrization `(r, θ₁, θ₂) ↦ (r e^{iθ₁}, r e^{iθ₂})` of face `E₁ = {|z₁| = |z₂| < 1}`. -/
def hartogs2dParamE1 (x : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
   (x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I))

/-- Polar parametrization `(r, θ₁, θ₂) ↦ (r e^{iθ₁}, e^{iθ₂})` of face `E₂ = {|z₁| < |z₂| = 1}`. -/
def hartogs2dParamE2 (x : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
   Complex.exp ((x.2.2 : ℂ) * Complex.I))

theorem continuous_hartogs2dParamE1 : Continuous hartogs2dParamE1 := by
  unfold hartogs2dParamE1; fun_prop

theorem continuous_hartogs2dParamE2 : Continuous hartogs2dParamE2 := by
  unfold hartogs2dParamE2; fun_prop

/-- Weighted parameter measure `r² dr dθ₁ dθ₂` on `(0, 1) × (-π, π)²` for `E₁`. -/
def hartogs2dBase1 : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict hartogs2dParamCube).withDensity (fun x => ENNReal.ofReal (x.1 ^ 2))

/-- Weighted parameter measure `r dr dθ₁ dθ₂` on `(0, 1) × (-π, π)²` for `E₂`. -/
def hartogs2dBase2 : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict hartogs2dParamCube).withDensity (fun x => ENNReal.ofReal x.1)

/-- Pushforward boundary measure on `E₁ ⊂ ℂ × ℂ`. -/
def hartogs2dFace1 : Measure (ℂ × ℂ) :=
  Measure.map hartogs2dParamE1 hartogs2dBase1

/-- Pushforward boundary measure on `E₂ ⊂ ℂ × ℂ`. -/
def hartogs2dFace2 : Measure (ℂ × ℂ) :=
  Measure.map hartogs2dParamE2 hartogs2dBase2

/-- Choi–Koenig (2026, eq. (2), p. 4) full topological boundary measure `σ = σ|_{E₁} + σ|_{E₂}`
on `bℍ ⊂ ℂ × ℂ`. -/
def hartogs2dMeasure : Measure (ℂ × ℂ) :=
  hartogs2dFace1 + hartogs2dFace2

/-- Norm of `Complex.exp ((θ : ℂ) * Complex.I)` equals `1` for every real angle `θ : ℝ`. -/
theorem norm_exp_ofReal_mul_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- Tonelli helper on `hartogs2dParamCube` for functions depending only on `r = x.1`. -/
theorem lintegral_hartogs2dParamCube_radial (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in hartogs2dParamCube, φ x.1 =
      ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ r in Ioo (0 : ℝ) 1, φ r := by
  unfold hartogs2dParamCube
  have hprod1 : (volume : Measure (ℝ × ℝ × ℝ)).restrict
      (Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.prod_restrict]; rfl
  rw [hprod1, lintegral_prod (fun x : ℝ × ℝ × ℝ => φ x.1) (hφ.comp measurable_fst).aemeasurable]
  have htorus : (volume : Measure (ℝ × ℝ)) (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi) =
      ENNReal.ofReal (4 * Real.pi ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter, htorus]
  rw [lintegral_mul_const _ hφ, mul_comm]

/-- Exact radial moment on `(0, 1)`: `∫⁻ r in Ioo 0 1, ENNReal.ofReal (r ^ α) = ENNReal.ofReal (1 / (α + 1))`
for `α > -1`, and `= ⊤` for `α ≤ -1`. -/
theorem lintegral_Ioo_zero_one_rpow {α : ℝ} :
    (α > -1 → ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ α) = ENNReal.ofReal (1 / (α + 1))) ∧
    (α ≤ -1 → ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ α) = ⊤) := by
  constructor
  · intro hα
    have hint : IntervalIntegrable (fun r : ℝ => r ^ α) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hα
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun r : ℝ => r ^ α := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact Real.rpow_nonneg hr.1.le _
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hα)]
    have hpos : 0 < α + 1 := by linarith
    rw [Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero]
  · intro hα
    by_contra hlt_top
    have hne_top : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ α) < ⊤ := lt_top_iff_ne_top.mpr hlt_top
    have hint : IntegrableOn (fun r : ℝ => r ^ α) (Ioo (0 : ℝ) 1) := by
      refine ⟨(measurable_id.pow_const α).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).trans_lt hne_top
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    rw [integrableOn_Ioo_rpow_iff zero_lt_one] at hint
    linarith

/-- Unfolding `lintegral` against `hartogs2dMeasure`. -/
theorem lintegral_hartogs2dMeasure {g : ℂ × ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂hartogs2dMeasure =
      (∫⁻ x in hartogs2dParamCube, ENNReal.ofReal (x.1 ^ 2) * g (hartogs2dParamE1 x)) +
      (∫⁻ x in hartogs2dParamCube, ENNReal.ofReal x.1 * g (hartogs2dParamE2 x)) := by
  unfold hartogs2dMeasure hartogs2dFace1 hartogs2dFace2 hartogs2dBase1 hartogs2dBase2
  rw [lintegral_add_measure,
    lintegral_map hg continuous_hartogs2dParamE1.measurable,
    lintegral_map hg continuous_hartogs2dParamE2.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_fst.pow_const 2).ennreal_ofReal
      (show Measurable fun x => g (hartogs2dParamE1 x) from
        hg.comp continuous_hartogs2dParamE1.measurable),
    lintegral_withDensity_eq_lintegral_mul _ measurable_fst.ennreal_ofReal
      (show Measurable fun x => g (hartogs2dParamE2 x) from
        hg.comp continuous_hartogs2dParamE2.measurable)]
  rfl

/-- Exact surface measure of `bℍ`: `σ(bℍ) = 4π²/3 + 2π² = 10π²/3`. -/
theorem hartogs2dMeasure_univ :
    hartogs2dMeasure Set.univ = ENNReal.ofReal (10 * Real.pi ^ 2 / 3) := by
  have h1 := lintegral_hartogs2dMeasure (g := fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at h1
  rw [h1,
    lintegral_hartogs2dParamCube_radial (fun r => ENNReal.ofReal (r ^ 2))
      (measurable_id.pow_const 2).ennreal_ofReal,
    lintegral_hartogs2dParamCube_radial (fun r => ENNReal.ofReal r)
      measurable_id.ennreal_ofReal]
  have hr2 : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
    have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_; rw [Real.rpow_two]
    rw [hcongr, (lintegral_Ioo_zero_one_rpow (α := 2)).1 (by norm_num)]; norm_num
  have hr1 : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
    have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (1 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_; rw [Real.rpow_one]
    rw [hcongr, (lintegral_Ioo_zero_one_rpow (α := 1)).1 (by norm_num)]; norm_num
  rw [hr2, hr1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

instance isFiniteMeasure_hartogs2dMeasure : IsFiniteMeasure hartogs2dMeasure :=
  ⟨by rw [hartogs2dMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

instance isFiniteMeasure_hartogs2dFace1 : IsFiniteMeasure hartogs2dFace1 := by
  refine ⟨lt_of_le_of_lt ?_ (measure_lt_top hartogs2dMeasure Set.univ)⟩
  unfold hartogs2dMeasure; simp

instance isFiniteMeasure_hartogs2dFace2 : IsFiniteMeasure hartogs2dFace2 := by
  refine ⟨lt_of_le_of_lt ?_ (measure_lt_top hartogs2dMeasure Set.univ)⟩
  unfold hartogs2dMeasure; simp

/-! ## 2. Critical Basis Element `φ_{0, -1}(z) = 1 / (√6 π z₂)` and Angular Fourier Orthogonality -/

/-- The critical singular orthonormal basis element `φ_{0, -1}(z) = 1 / (√6 π z₂)` on `bℍ`
(Choi–Koenig 2026, §2, eq. (14), p. 9). -/
def phi0Neg1 (z : ℂ × ℂ) : ℂ :=
  1 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * z.2)

private theorem measurable_zpow_complex (k : ℤ) : Measurable (fun z : ℂ => z ^ k) := by
  cases k with
  | ofNat n => simpa using (continuous_pow n : Continuous fun z : ℂ => z ^ n).measurable
  | negSucc n =>
      have h : (fun z : ℂ => z ^ Int.negSucc n) = fun z : ℂ => (z ^ (n + 1))⁻¹ :=
        funext fun z => zpow_negSucc z n
      rw [h]
      exact ((continuous_pow (n + 1) : Continuous fun z : ℂ => z ^ (n + 1)).measurable).inv

theorem measurable_phi0Neg1 : Measurable phi0Neg1 := by
  have h : phi0Neg1 = fun z : ℂ × ℂ => (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * z.2)⁻¹ := by
    ext z; simp [phi0Neg1, one_div]
  rw [h]
  exact (measurable_snd.const_mul ((Real.sqrt 6 * Real.pi : ℝ) : ℂ)).inv

theorem norm_phi0Neg1_on_E1 {x : ℝ × ℝ × ℝ} (hx : x ∈ hartogs2dParamCube) :
    ‖phi0Neg1 (hartogs2dParamE1 x)‖ = (1 / (Real.sqrt 6 * Real.pi)) * x.1 ^ (-1 : ℝ) := by
  have hr0 : 0 < x.1 := hx.1.1
  unfold phi0Neg1 hartogs2dParamE1
  rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
    norm_exp_ofReal_mul_I, mul_one, Real.rpow_neg_one]
  ring

theorem norm_phi0Neg1_on_E2 (x : ℝ × ℝ × ℝ) :
    ‖phi0Neg1 (hartogs2dParamE2 x)‖ = 1 / (Real.sqrt 6 * Real.pi) := by
  unfold phi0Neg1 hartogs2dParamE2
  rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), norm_exp_ofReal_mul_I, mul_one]

/-- Exact `L^q(bℍ)` moment of `φ_{0, -1}` for `1 ≤ q < 3` and divergence (`= ⊤`) for `q ≥ 3`. -/
theorem lintegral_phi0Neg1_rpow {q : ℝ} :
    (1 ≤ q → q < 3 →
      ∫⁻ z, ‖phi0Neg1 z‖ₑ ^ q ∂hartogs2dMeasure =
        ENNReal.ofReal ((4 * Real.pi ^ 2 / (6 * Real.pi ^ 2) ^ (q / 2)) *
          ((5 - q) / (2 * (3 - q))))) ∧
    (3 ≤ q → ∫⁻ z, ‖phi0Neg1 z‖ₑ ^ q ∂hartogs2dMeasure = ⊤) := by
  have hc_pos : 0 < 1 / (Real.sqrt 6 * Real.pi) := by positivity
  constructor
  · intro hq1 hq3
    have hq0 : 0 < q := by linarith
    rw [lintegral_hartogs2dMeasure (measurable_phi0Neg1.eNorm.pow_const q)]
    have he1 : ∫⁻ x in hartogs2dParamCube,
        ENNReal.ofReal (x.1 ^ 2) * ‖phi0Neg1 (hartogs2dParamE1 x)‖ₑ ^ q =
        ENNReal.ofReal ((4 * Real.pi ^ 2) * (1 / (Real.sqrt 6 * Real.pi)) ^ q * (1 / (3 - q))) := by
      have hcongr : ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal (x.1 ^ 2) * ‖phi0Neg1 (hartogs2dParamE1 x)‖ₑ ^ q =
          ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ q) * ENNReal.ofReal (x.1 ^ (2 - q)) := by
        refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
        have hr0 : 0 < x.1 := hx.1.1
        rw [← ofReal_norm, norm_phi0Neg1_on_E1 hx,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
          Real.mul_rpow hc_pos.le (Real.rpow_nonneg hr0.le _),
          ← Real.rpow_mul hr0.le, neg_one_mul,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_two, show x.1 ^ (2 : ℝ) * ((1 / (Real.sqrt 6 * Real.pi)) ^ q * x.1 ^ (-q)) =
          (1 / (Real.sqrt 6 * Real.pi)) ^ q * (x.1 ^ (2 : ℝ) * x.1 ^ (-q)) by ring,
          ← Real.rpow_add hr0, ← sub_eq_add_neg]
      rw [hcongr,
        lintegral_hartogs2dParamCube_radial
          (fun r => ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ q) * ENNReal.ofReal (r ^ (2 - q)))
          ((measurable_id.pow_const _).ennreal_ofReal.const_mul _),
        lintegral_const_mul _ (show Measurable fun r : ℝ => ENNReal.ofReal (r ^ (2 - q)) from
          (measurable_id.pow_const _).ennreal_ofReal),
        (lintegral_Ioo_zero_one_rpow (α := 2 - q)).1 (by linarith)]
      rw [show 2 - q + 1 = 3 - q by ring,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have he2 : ∫⁻ x in hartogs2dParamCube,
        ENNReal.ofReal x.1 * ‖phi0Neg1 (hartogs2dParamE2 x)‖ₑ ^ q =
        ENNReal.ofReal ((4 * Real.pi ^ 2) * (1 / (Real.sqrt 6 * Real.pi)) ^ q * (1 / 2)) := by
      have hcongr : ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal x.1 * ‖phi0Neg1 (hartogs2dParamE2 x)‖ₑ ^ q =
          ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ q) * ENNReal.ofReal (x.1 ^ (1 : ℝ)) := by
        refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x _ => ?_
        rw [← ofReal_norm, norm_phi0Neg1_on_E2 x,
          ENNReal.ofReal_rpow_of_nonneg hc_pos.le hq0.le,
          Real.rpow_one, mul_comm]
      rw [hcongr,
        lintegral_hartogs2dParamCube_radial
          (fun r => ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ q) * ENNReal.ofReal (r ^ (1 : ℝ)))
          ((measurable_id.pow_const _).ennreal_ofReal.const_mul _),
        lintegral_const_mul _ (show Measurable fun r : ℝ => ENNReal.ofReal (r ^ (1 : ℝ)) from
          (measurable_id.pow_const _).ennreal_ofReal),
        (lintegral_Ioo_zero_one_rpow (α := 1)).1 (by norm_num),
        show (1 : ℝ) + 1 = 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [he1, he2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hbase : (1 / (Real.sqrt 6 * Real.pi)) ^ q = 1 / (6 * Real.pi ^ 2) ^ (q / 2) := by
      have hsq : Real.sqrt 6 * Real.pi = (6 * Real.pi ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le]
      rw [one_div, Real.inv_rpow (by positivity), hsq, ← Real.rpow_mul (by positivity)]
      have he : (1 / (2 : ℝ)) * q = q / 2 := by ring
      rw [he, one_div]
    rw [hbase]
    have hsub3 : 3 - q ≠ 0 := by linarith
    have hden : (6 * Real.pi ^ 2) ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hsub3, hden]
    ring
  · intro hq3
    have hq0 : 0 < q := by linarith
    rw [lintegral_hartogs2dMeasure (measurable_phi0Neg1.eNorm.pow_const q)]
    have he1_top : ∫⁻ x in hartogs2dParamCube,
        ENNReal.ofReal (x.1 ^ 2) * ‖phi0Neg1 (hartogs2dParamE1 x)‖ₑ ^ q = ⊤ := by
      have hcongr : ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal (x.1 ^ 2) * ‖phi0Neg1 (hartogs2dParamE1 x)‖ₑ ^ q =
          ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ q) * ENNReal.ofReal (x.1 ^ (2 - q)) := by
        refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
        have hr0 : 0 < x.1 := hx.1.1
        rw [← ofReal_norm, norm_phi0Neg1_on_E1 hx,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
          Real.mul_rpow hc_pos.le (Real.rpow_nonneg hr0.le _),
          ← Real.rpow_mul hr0.le, neg_one_mul,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_two, show x.1 ^ (2 : ℝ) * ((1 / (Real.sqrt 6 * Real.pi)) ^ q * x.1 ^ (-q)) =
          (1 / (Real.sqrt 6 * Real.pi)) ^ q * (x.1 ^ (2 : ℝ) * x.1 ^ (-q)) by ring,
          ← Real.rpow_add hr0, ← sub_eq_add_neg]
      rw [hcongr,
        lintegral_hartogs2dParamCube_radial
          (fun r => ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ q) * ENNReal.ofReal (r ^ (2 - q)))
          ((measurable_id.pow_const _).ennreal_ofReal.const_mul _),
        lintegral_const_mul _ (show Measurable fun r : ℝ => ENNReal.ofReal (r ^ (2 - q)) from
          (measurable_id.pow_const _).ennreal_ofReal),
        (lintegral_Ioo_zero_one_rpow (α := 2 - q)).2 (by linarith)]
      have hc1 : ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ q) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc_pos q)).ne'
      have hc2 : ENNReal.ofReal (4 * Real.pi ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [ENNReal.mul_top hc1, ENNReal.mul_top hc2]
    change (∫⁻ x in hartogs2dParamCube, ENNReal.ofReal (x.1 ^ 2) * ‖phi0Neg1 (hartogs2dParamE1 x)‖ₑ ^ q) +
      (∫⁻ x in hartogs2dParamCube, ENNReal.ofReal x.1 * ‖phi0Neg1 (hartogs2dParamE2 x)‖ₑ ^ q) = ⊤
    rw [he1_top, top_add]

/-- Zero mean of nonzero Fourier modes `e^{i n θ}` on `(-π, π)`. -/
theorem integral_exp_int_mul_I_Ioo_neg_pi_pi {n : ℤ} (hn : n ≠ 0) :
    ∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hne : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
  let F : ℝ → ℂ := fun θ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) / ((n : ℂ) * Complex.I)
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt F (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) θ := by
    intro θ _
    dsimp [F]
    have hd1 : HasDerivAt (fun x : ℝ => (n : ℂ) * (x : ℂ) * Complex.I) ((n : ℂ) * Complex.I) θ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((n : ℂ) * Complex.I)
    convert hd1.cexp.div_const ((n : ℂ) * Complex.I) using 1
    field_simp [hne]
  have hcont : Continuous fun θ : ℝ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F]
  have hper : Complex.exp ((n : ℂ) * (Real.pi : ℂ) * Complex.I) =
      Complex.exp ((n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨n, ?_⟩
    push_cast; ring
  rw [hper, sub_self]

/-- **Angular Fourier Orthogonality on `bℍ`:**
For any bounded measurable radial profile `h : ℝ × ℝ → ℂ`, the `(0, -1)`-phase function
`f(z) = (star z₂ / ‖z₂‖) · h(‖z₁‖, ‖z₂‖)` is strictly orthogonal in `L²(bℍ)` to every Choi–Koenig
Laurent mode `(z₁ / z₂)^m z₂^k` with `m : ℕ`, `k : ℤ`, `-1 ≤ k`, and `(m, k) ≠ (0, -1)`. -/
theorem angular_orthogonality_zero_neg1 {h : ℝ × ℝ → ℂ} (hh_meas : Measurable h)
    (hh_bdd : ∃ B : ℝ, ∀ p : ℝ × ℝ, ‖h p‖ ≤ B)
    {m : ℕ} {k : ℤ} (hk : -1 ≤ k) (hne : (m, k) ≠ (0, -1)) :
    ∫ z, ((star z.2 / (‖z.2‖ : ℂ)) * h (‖z.1‖, ‖z.2‖)) *
        star (((z.1 / z.2) ^ m) * (z.2 ^ k)) ∂hartogs2dMeasure = 0 := by
  rcases hh_bdd with ⟨B_h, hBh⟩
  set B : ℝ := max 0 B_h
  have hB0 : 0 ≤ B := le_max_left _ _
  have hB : ∀ p, ‖h p‖ ≤ B := fun p => (hBh p).trans (le_max_right _ _)
  let F : ℂ × ℂ → ℂ := fun z =>
    ((star z.2 / (‖z.2‖ : ℂ)) * h (‖z.1‖, ‖z.2‖)) * star (((z.1 / z.2) ^ m) * (z.2 ^ k))
  have hF_meas : Measurable F := by
    dsimp [F]
    have hfst : Measurable (Prod.fst : ℂ × ℂ → ℂ) := measurable_fst
    have hsnd : Measurable (Prod.snd : ℂ × ℂ → ℂ) := measurable_snd
    have hm1 : Measurable fun z : ℂ × ℂ => star z.2 / (‖z.2‖ : ℂ) :=
      ((continuous_star (R := ℂ)).measurable.comp hsnd).div
        (Complex.measurable_ofReal.comp hsnd.norm)
    have hm2 : Measurable fun z : ℂ × ℂ => h (‖z.1‖, ‖z.2‖) :=
      hh_meas.comp (hfst.norm.prodMk hsnd.norm)
    have hm3 : Measurable fun z : ℂ × ℂ => star (((z.1 / z.2) ^ m) * (z.2 ^ k)) :=
      (continuous_star (R := ℂ)).measurable.comp
        ((((continuous_pow m : Continuous fun w : ℂ => w ^ m).measurable).comp (hfst.div hsnd)).mul
          ((measurable_zpow_complex k).comp hsnd))
    exact (hm1.mul hm2).mul hm3
  set K : ℕ := (k + 1).toNat
  have hk_eq : k = (K : ℤ) - 1 := by omega
  have hpair_ne : (-(m : ℤ) ≠ 0) ∨ ((m : ℤ) - k - 1 ≠ 0) := by
    by_cases hm0 : m = 0
    · right
      intro h0
      apply hne
      ext
      · exact hm0
      · dsimp; omega
    · left; omega
  have hface_zero : ∀ (param : (ℝ × ℝ × ℝ) → ℂ × ℂ) (w : ℝ → ℝ) (r_rad : ℝ → ℂ),
      Continuous param →
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r) →
      IntegrableOn (fun r : ℝ => w r * ‖r_rad r‖) (Ioo (0 : ℝ) 1) →
      Measurable w → Measurable r_rad →
      (∀ x ∈ hartogs2dParamCube, F (param x) =
        r_rad x.1 * Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
          Complex.exp (((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I)) →
      ∫ z, F z ∂(Measure.map param
        ((volume.restrict hartogs2dParamCube).withDensity (fun x => ENNReal.ofReal (w x.1)))) = 0 := by
    intro param w r_rad hparam_cont hw_nn hw_int hw_m hrad_m hF_pt
    rw [integral_map hparam_cont.measurable.aemeasurable hF_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable fun x : ℝ × ℝ × ℝ => ENNReal.ofReal (w x.1) from
          (hw_m.comp measurable_fst).ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr_b : ∫ x in hartogs2dParamCube, (ENNReal.ofReal (w x.1)).toReal • F (param x) =
        ∫ x in hartogs2dParamCube,
          ((w x.1 : ℂ) * r_rad x.1) *
            (Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
              Complex.exp (((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I)) := by
      refine setIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
      rw [ENNReal.toReal_ofReal (hw_nn x.1 hx.1), Complex.real_smul, hF_pt x hx]
      ring
    rw [hcongr_b]
    unfold hartogs2dParamCube
    have hprod_meas : (volume : Measure (ℝ × ℝ × ℝ)).restrict
        (Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)) =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod
          ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod
            (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]; rfl
    rw [hprod_meas]
    have hprod_int1 := MeasureTheory.integral_prod_mul (μ := volume.restrict (Ioo (-Real.pi) Real.pi))
      (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
      (fun θ₁ => Complex.exp ((-(m : ℤ) : ℂ) * (θ₁ : ℂ) * Complex.I))
      (fun θ₂ => Complex.exp (((m : ℤ) - k - 1 : ℂ) * (θ₂ : ℂ) * Complex.I))
    have hprod_int2 := MeasureTheory.integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := (volume.restrict (Ioo (-Real.pi) Real.pi)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))
      (fun r => (w r : ℂ) * r_rad r)
      (fun p => Complex.exp ((-(m : ℤ) : ℂ) * (p.1 : ℂ) * Complex.I) *
        Complex.exp (((m : ℤ) - k - 1 : ℂ) * (p.2 : ℂ) * Complex.I))
    calc
      ∫ x, ((w x.1 : ℂ) * r_rad x.1) *
          (Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
            Complex.exp (((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I))
          ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod
            ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod
              (volume.restrict (Ioo (-Real.pi) Real.pi)))
          = (∫ r in Ioo (0 : ℝ) 1, (w r : ℂ) * r_rad r) *
              ((∫ θ₁ in Ioo (-Real.pi) Real.pi, Complex.exp ((-(m : ℤ) : ℂ) * (θ₁ : ℂ) * Complex.I)) *
               (∫ θ₂ in Ioo (-Real.pi) Real.pi, Complex.exp (((m : ℤ) - k - 1 : ℂ) * (θ₂ : ℂ) * Complex.I))) := by
            rw [hprod_int2, hprod_int1]
      _ = 0 := by
            rcases hpair_ne with hm_ne | hmk_ne
            · have hfun1 :
                  (fun θ₁ : ℝ => Complex.exp ((-(m : ℤ) : ℂ) * (θ₁ : ℂ) * Complex.I)) =
                  (fun θ₁ : ℝ => Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (θ₁ : ℂ) * Complex.I)) := by
                ext θ₁; push_cast; rfl
              rw [hfun1, integral_exp_int_mul_I_Ioo_neg_pi_pi hm_ne, zero_mul, mul_zero]
            · have hfun2 :
                  (fun θ₂ : ℝ => Complex.exp (((m : ℤ) - k - 1 : ℂ) * (θ₂ : ℂ) * Complex.I)) =
                  (fun θ₂ : ℝ => Complex.exp ((((m : ℤ) - k - 1 : ℤ) : ℂ) * (θ₂ : ℂ) * Complex.I)) := by
                ext θ₂; push_cast; rfl
              rw [hfun2, integral_exp_int_mul_I_Ioo_neg_pi_pi hmk_ne, mul_zero, mul_zero]
  have hstar_exp : ∀ (n : ℤ) (θ : ℝ),
      (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I) ^ n) =
        Complex.exp ((-(n : ℂ)) * (θ : ℂ) * Complex.I) := by
    intro n θ
    rw [← Complex.exp_int_mul, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_ofReal]; ring
  have hF_E1 : ∀ x ∈ hartogs2dParamCube, F (hartogs2dParamE1 x) =
      (h (x.1, x.1) * ((x.1 : ℂ) ^ k)) *
        Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
        Complex.exp (((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
    intro x hx
    have hr0 : 0 < x.1 := hx.1.1
    have hr_ne : (x.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    dsimp [F, hartogs2dParamE1]
    have hn1 : ‖(x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I)‖ = x.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_exp_ofReal_mul_I, mul_one]
    have hn2 : ‖(x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I)‖ = x.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_exp_ofReal_mul_I, mul_one]
    rw [hn1, hn2]
    have hphase2 : (starRingEnd ℂ) ((x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I)) / (x.1 : ℂ) =
        Complex.exp ((-1 : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, mul_div_cancel_left₀ _ hr_ne, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_ofReal]
    have hquot : ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I)) /
        ((x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I)) =
        Complex.exp ((x.2.1 : ℂ) * Complex.I - (x.2.2 : ℂ) * Complex.I) := by
      rw [mul_div_mul_left _ _ hr_ne, ← Complex.exp_sub]
    rw [hphase2, hquot, mul_zpow, map_mul, map_mul,
      show (starRingEnd ℂ) ((x.1 : ℂ) ^ k) = (x.1 : ℂ) ^ k by rw [map_zpow₀, Complex.conj_ofReal],
      ← zpow_natCast (Complex.exp _), ← Complex.exp_int_mul, ← Complex.exp_conj,
      hstar_exp k x.2.2]
    have hconj1 : (starRingEnd ℂ) (((m : ℤ) : ℂ) * ((x.2.1 : ℂ) * Complex.I - (x.2.2 : ℂ) * Complex.I)) =
        (-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I + ((m : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]; ring
    rw [hconj1, Complex.exp_add]
    calc
      Complex.exp ((-1 : ℂ) * (x.2.2 : ℂ) * Complex.I) * h (x.1, x.1) *
          ((Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
            Complex.exp (((m : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I)) *
            ((x.1 : ℂ) ^ k * Complex.exp (-(k : ℂ) * (x.2.2 : ℂ) * Complex.I)))
          = (h (x.1, x.1) * (x.1 : ℂ) ^ k) *
              Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
              (Complex.exp (((m : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I) *
                Complex.exp (-(k : ℂ) * (x.2.2 : ℂ) * Complex.I) *
                Complex.exp ((-1 : ℂ) * (x.2.2 : ℂ) * Complex.I)) := by ring
      _ = (h (x.1, x.1) * (x.1 : ℂ) ^ k) *
            Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
            Complex.exp (((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
            apply congrArg ((h (x.1, x.1) * (x.1 : ℂ) ^ k) *
              Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) * ·)
            rw [← Complex.exp_add, ← Complex.exp_add]
            apply congrArg Complex.exp
            push_cast; ring
  have hF_E2 : ∀ x ∈ hartogs2dParamCube, F (hartogs2dParamE2 x) =
      (h (x.1, 1) * ((x.1 : ℂ) ^ m)) *
        Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
        Complex.exp (((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
    intro x hx
    have hr0 : 0 < x.1 := hx.1.1
    dsimp [F, hartogs2dParamE2]
    have hn1 : ‖(x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I)‖ = x.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_exp_ofReal_mul_I, mul_one]
    rw [hn1, norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]
    have hphase2 : (starRingEnd ℂ) (Complex.exp ((x.2.2 : ℂ) * Complex.I)) =
        Complex.exp ((-1 : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    have hquot : ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I)) /
        Complex.exp ((x.2.2 : ℂ) * Complex.I) =
        (x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I - (x.2.2 : ℂ) * Complex.I) := by
      rw [mul_div_assoc, ← Complex.exp_sub]
    rw [hphase2, hquot, mul_pow, map_mul, map_mul,
      show (starRingEnd ℂ) ((x.1 : ℂ) ^ m) = (x.1 : ℂ) ^ m by rw [map_pow, Complex.conj_ofReal],
      ← zpow_natCast (Complex.exp _), ← Complex.exp_int_mul, ← Complex.exp_conj,
      hstar_exp k x.2.2]
    have hconj1 : (starRingEnd ℂ) (((m : ℤ) : ℂ) * ((x.2.1 : ℂ) * Complex.I - (x.2.2 : ℂ) * Complex.I)) =
        (-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I + ((m : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]; ring
    rw [hconj1, Complex.exp_add]
    calc
      Complex.exp ((-1 : ℂ) * (x.2.2 : ℂ) * Complex.I) * h (x.1, 1) *
          (((x.1 : ℂ) ^ m *
            (Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
              Complex.exp (((m : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I))) *
            Complex.exp (-(k : ℂ) * (x.2.2 : ℂ) * Complex.I))
          = (h (x.1, 1) * (x.1 : ℂ) ^ m) *
              Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
              (Complex.exp (((m : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I) *
                Complex.exp (-(k : ℂ) * (x.2.2 : ℂ) * Complex.I) *
                Complex.exp ((-1 : ℂ) * (x.2.2 : ℂ) * Complex.I)) := by ring
      _ = (h (x.1, 1) * (x.1 : ℂ) ^ m) *
            Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
            Complex.exp (((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
            apply congrArg ((h (x.1, 1) * (x.1 : ℂ) ^ m) *
              Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) * ·)
            rw [← Complex.exp_add, ← Complex.exp_add]
            apply congrArg Complex.exp
            push_cast; ring
  have hint_rad1 : IntegrableOn
      (fun r : ℝ => r ^ 2 * ‖h (r, r) * (r : ℂ) ^ k‖) (Ioo (0 : ℝ) 1) := by
    have hdom : IntegrableOn (fun _r : ℝ => B) (Ioo (0 : ℝ) 1) := by simp
    refine hdom.mono' (((measurable_id.pow_const 2).mul
      ((hh_meas.comp (measurable_id.prodMk measurable_id)).mul
        ((measurable_zpow_complex k).comp Complex.measurable_ofReal)).norm)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (norm_nonneg _)), norm_mul, hk_eq]
    have hrpow : r ^ 2 * ‖(r : ℂ) ^ ((K : ℤ) - 1)‖ = r ^ (K + 1) := by
      have hr0 : 0 < r := hr.1
      rw [norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have h1 : (r : ℝ) ^ ((K : ℤ) - 1) = r ^ (K : ℤ) * r⁻¹ := by
        rw [sub_eq_add_neg, zpow_add₀ hr0.ne', zpow_neg_one]
      rw [h1, zpow_natCast]
      calc
        r ^ 2 * (r ^ K * r⁻¹) = (r * r⁻¹) * (r ^ K * r) := by ring
        _ = 1 * r ^ (K + 1) := by rw [mul_inv_cancel₀ hr0.ne']; ring
        _ = r ^ (K + 1) := one_mul _
    calc
      r ^ 2 * (‖h (r, r)‖ * ‖(r : ℂ) ^ ((K : ℤ) - 1)‖)
          = ‖h (r, r)‖ * (r ^ 2 * ‖(r : ℂ) ^ ((K : ℤ) - 1)‖) := by ring
      _ = ‖h (r, r)‖ * r ^ (K + 1) := by rw [hrpow]
      _ ≤ B * 1 := mul_le_mul (hB (r, r)) (pow_le_one₀ hr.1.le hr.2.le)
            (pow_nonneg hr.1.le _) hB0
      _ = B := mul_one B
  have hint_rad2 : IntegrableOn
      (fun r : ℝ => r * ‖h (r, 1) * (r : ℂ) ^ m‖) (Ioo (0 : ℝ) 1) := by
    have hdom : IntegrableOn (fun _r : ℝ => B) (Ioo (0 : ℝ) 1) := by simp
    refine hdom.mono' ((measurable_id.mul
      ((hh_meas.comp (measurable_id.prodMk measurable_const)).mul
        (Complex.measurable_ofReal.pow_const m)).norm)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.1.le (norm_nonneg _)), norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    calc
      r * (‖h (r, 1)‖ * r ^ m) = ‖h (r, 1)‖ * r ^ (m + 1) := by ring
      _ ≤ B * 1 := mul_le_mul (hB (r, 1)) (pow_le_one₀ hr.1.le hr.2.le)
            (pow_nonneg hr.1.le _) hB0
      _ = B := mul_one B
  have hF_int1 : Integrable F hartogs2dFace1 := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    unfold hartogs2dFace1 hartogs2dBase1
    rw [lintegral_map hF_meas.eNorm continuous_hartogs2dParamE1.measurable,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_fst.pow_const 2).ennreal_ofReal
        (show Measurable fun x => ‖F (hartogs2dParamE1 x)‖ₑ from
          (hF_meas.comp continuous_hartogs2dParamE1.measurable).eNorm)]
    have hcongr : ∫⁻ x in hartogs2dParamCube,
        ENNReal.ofReal (x.1 ^ 2) * ‖F (hartogs2dParamE1 x)‖ₑ =
        ∫⁻ x in hartogs2dParamCube, ENNReal.ofReal (x.1 ^ 2 * ‖h (x.1, x.1) * (x.1 : ℂ) ^ k‖) := by
      refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
      have hn1 : ‖Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I)‖ = 1 := by
        have heq : (-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I =
            (((-(m : ℤ) : ℝ) * x.2.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, norm_exp_ofReal_mul_I]
      have hn2 : ‖Complex.exp (((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I)‖ = 1 := by
        have heq : ((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I =
            ((((m : ℤ) - k - 1 : ℝ) * x.2.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, norm_exp_ofReal_mul_I]
      rw [hF_E1 x hx, ← ofReal_norm, norm_mul, norm_mul, hn1, hn2, mul_one, mul_one,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
    change ∫⁻ x in hartogs2dParamCube, ENNReal.ofReal (x.1 ^ 2) * ‖F (hartogs2dParamE1 x)‖ₑ < ⊤
    rw [hcongr, lintegral_hartogs2dParamCube_radial
      (fun r => ENNReal.ofReal (r ^ 2 * ‖h (r, r) * (r : ℂ) ^ k‖))
      ((measurable_id.pow_const 2).mul
        ((hh_meas.comp (measurable_id.prodMk measurable_id)).mul
          ((measurable_zpow_complex k).comp Complex.measurable_ofReal)).norm).ennreal_ofReal]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hf := hint_rad1.2; rw [hasFiniteIntegral_def] at hf
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_).trans_lt hf
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
  have hF_int2 : Integrable F hartogs2dFace2 := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    unfold hartogs2dFace2 hartogs2dBase2
    rw [lintegral_map hF_meas.eNorm continuous_hartogs2dParamE2.measurable,
      lintegral_withDensity_eq_lintegral_mul _ measurable_fst.ennreal_ofReal
        (show Measurable fun x => ‖F (hartogs2dParamE2 x)‖ₑ from
          (hF_meas.comp continuous_hartogs2dParamE2.measurable).eNorm)]
    have hcongr : ∫⁻ x in hartogs2dParamCube,
        ENNReal.ofReal x.1 * ‖F (hartogs2dParamE2 x)‖ₑ =
        ∫⁻ x in hartogs2dParamCube, ENNReal.ofReal (x.1 * ‖h (x.1, 1) * (x.1 : ℂ) ^ m‖) := by
      refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
      have hn1 : ‖Complex.exp ((-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I)‖ = 1 := by
        have heq : (-(m : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I =
            (((-(m : ℤ) : ℝ) * x.2.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, norm_exp_ofReal_mul_I]
      have hn2 : ‖Complex.exp (((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I)‖ = 1 := by
        have heq : ((m : ℤ) - k - 1 : ℂ) * (x.2.2 : ℂ) * Complex.I =
            ((((m : ℤ) - k - 1 : ℝ) * x.2.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, norm_exp_ofReal_mul_I]
      rw [hF_E2 x hx, ← ofReal_norm, norm_mul, norm_mul, hn1, hn2, mul_one, mul_one,
        ← ENNReal.ofReal_mul hx.1.1.le]
    change ∫⁻ x in hartogs2dParamCube, ENNReal.ofReal x.1 * ‖F (hartogs2dParamE2 x)‖ₑ < ⊤
    rw [hcongr, lintegral_hartogs2dParamCube_radial
      (fun r => ENNReal.ofReal (r * ‖h (r, 1) * (r : ℂ) ^ m‖))
      (measurable_id.mul
        ((hh_meas.comp (measurable_id.prodMk measurable_const)).mul
          (Complex.measurable_ofReal.pow_const m)).norm).ennreal_ofReal]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hf := hint_rad2.2; rw [hasFiniteIntegral_def] at hf
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).trans_lt hf
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.1.le (norm_nonneg _))]
  change ∫ z, F z ∂(hartogs2dFace1 + hartogs2dFace2) = 0
  rw [integral_add_measure hF_int1 hF_int2]
  have hz1 : ∫ z, F z ∂hartogs2dFace1 = 0 :=
    hface_zero hartogs2dParamE1 (fun r => r ^ 2) (fun r => h (r, r) * (r : ℂ) ^ k)
      continuous_hartogs2dParamE1 (fun r _ => sq_nonneg r) hint_rad1
      (measurable_id.pow_const 2)
      ((hh_meas.comp (measurable_id.prodMk measurable_id)).mul
        ((measurable_zpow_complex k).comp Complex.measurable_ofReal))
      hF_E1
  have hz2 : ∫ z, F z ∂hartogs2dFace2 = 0 :=
    hface_zero hartogs2dParamE2 id (fun r => h (r, 1) * (r : ℂ) ^ m)
      continuous_hartogs2dParamE2 (fun r hr => hr.1.le) hint_rad2
      measurable_id
      ((hh_meas.comp (measurable_id.prodMk measurable_const)).mul
        (Complex.measurable_ofReal.pow_const m))
      hF_E2
  rw [hz1, hz2, add_zero]

/-- **Radial Hölder Exponent Identity on `E₂ ← E₁` (`eq. (2.10)`):** -/
theorem radial_holder_exponent_E2_from_E1 :
    (∀ {p : ℝ}, 3 / 2 < p →
      IntegrableOn (fun r : ℝ => r ^ ((1 - 2 / p) * (p / (p - 1)))) (Ioo (0 : ℝ) 1) ∧
        (∫ r in Ioo (0 : ℝ) 1, r ^ ((1 - 2 / p) * (p / (p - 1)))) =
          (p - 1) / (2 * p - 3)) ∧
    (∫ r in Ioo (0 : ℝ) 1, r ^ ((1 - 2 / (3 : ℝ)) * ((3 : ℝ) / ((3 : ℝ) - 1)))) = 2 / 3 := by
  have hgen : ∀ {p : ℝ}, 3 / 2 < p →
      IntegrableOn (fun r : ℝ => r ^ ((1 - 2 / p) * (p / (p - 1)))) (Ioo (0 : ℝ) 1) ∧
        (∫ r in Ioo (0 : ℝ) 1, r ^ ((1 - 2 / p) * (p / (p - 1)))) =
          (p - 1) / (2 * p - 3) := by
    intro p hp
    have hp0 : 0 < p := by linarith
    have hpm1 : 0 < p - 1 := by linarith
    have hexp_eq : (1 - 2 / p) * (p / (p - 1)) = (p - 2) / (p - 1) := by
      field_simp [hp0.ne', hpm1.ne']
    have hexp_gt : -1 < (1 - 2 / p) * (p / (p - 1)) := by
      rw [hexp_eq, lt_div_iff₀ hpm1]; linarith
    refine ⟨(integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexp_gt, ?_⟩
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hexp_gt)]
    have hpos : 0 < (1 - 2 / p) * (p / (p - 1)) + 1 := by linarith
    rw [Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero, hexp_eq]
    have h2p3 : 2 * p - 3 ≠ 0 := by linarith
    field_simp [hpm1.ne', h2p3]; ring
  refine ⟨hgen, ?_⟩
  rw [(hgen (p := 3) (by norm_num)).2]; norm_num

/-! ## 3. Exact Rank-1 Lower Bound, Global & Asymptotic Constants, and Outside-Range Blow-Up -/

/-- Closed-form `L^p(bℍ) → L^p(bℍ)` norm of the rank-1 projection `P_{0, -1}` (`eq. (2.8)`). -/
def hartogs2dRankOneNorm (p : ℝ) : ℝ :=
  let p' := p / (p - 1)
  (2 / 3 : ℝ) * ((5 - p) / (2 * (3 - p))) ^ (1 / p) * ((5 - p') / (2 * (3 - p'))) ^ (1 / p')

/-- Concrete rank-1 orthogonal projection `P_{0, -1} f (z) = (∫ w, f w · conj(φ_{0,-1} w) ∂σ) · φ_{0,-1}(z)`. -/
def rankOneP0 (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (∫ w, f w * star (phi0Neg1 w) ∂hartogs2dMeasure) * phi0Neg1 z

theorem hartogs2dRankOneNorm_conj {p : ℝ} (hp : 3 / 2 < p) :
    hartogs2dRankOneNorm (p / (p - 1)) = hartogs2dRankOneNorm p := by
  have hpm1 : 0 < p - 1 := by linarith
  have hinv : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
    have hne : p / (p - 1) - 1 ≠ 0 := by
      have : 1 < p / (p - 1) := by rw [one_lt_div hpm1]; linarith
      linarith
    field_simp [hpm1.ne', hne]; ring
  unfold hartogs2dRankOneNorm
  dsimp only
  rw [hinv]
  ring

/-- **Global Non-Asymptotic Two-Sided Endpoint Lower Bounds & Exact Asymptotic Limits:** -/
theorem hartogs2dRankOneNorm_global_and_limits :
    (∀ {p : ℝ}, 2 ≤ p → p < 3 →
      (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) * (3 - p) ^ (-1 / 3 : ℝ) ≤
        hartogs2dRankOneNorm p) ∧
    (∀ {p : ℝ}, 3 / 2 < p → p ≤ 2 →
      (4 : ℝ) ^ (-1 / 3 : ℝ) * (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) *
        (p - 3 / 2) ^ (-1 / 3 : ℝ) ≤ hartogs2dRankOneNorm p) ∧
    Tendsto (fun p : ℝ => (3 - p) ^ (1 / 3 : ℝ) * hartogs2dRankOneNorm p)
      (𝓝[<] 3) (𝓝 ((2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ))) ∧
    Tendsto (fun p : ℝ => (p - 3 / 2) ^ (1 / 3 : ℝ) * hartogs2dRankOneNorm p)
      (𝓝[>] (3 / 2 : ℝ))
      (𝓝 ((4 : ℝ) ^ (-1 / 3 : ℝ) * (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ))) := by
  have haux_q : ∀ {q : ℝ}, 3 / 2 < q → q ≤ 2 →
      (7 / 6 : ℝ) ^ (2 / 3 : ℝ) ≤ ((5 - q) / (2 * (3 - q))) ^ (1 / q) := by
    intro q hq_lo hq_hi
    set t : ℝ := q - 3 / 2
    have ht0 : 0 < t := by dsimp [t]; linarith
    have ht_hi : t ≤ 1 / 2 := by dsimp [t]; linarith
    have hq_eq : q = 3 / 2 + t := by dsimp [t]; ring
    have hq_pos : 0 < q := by linarith
    have hbase_le : (7 / 6 : ℝ) ^ (2 * q / 3) ≤ (5 - q) / (2 * (3 - q)) := by
      have hsplit : (7 / 6 : ℝ) ^ (2 * q / 3) = (7 / 6 : ℝ) * (7 / 6 : ℝ) ^ (2 * t / 3) := by
        have he : 2 * q / 3 = 1 + 2 * t / 3 := by rw [hq_eq]; ring
        rw [he, Real.rpow_add (by norm_num), Real.rpow_one]
      have h76_exp : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
      have ht_exp : (7 / 6 : ℝ) ^ (2 * t / 3) ≤ Real.exp (t / 9) := by
        calc
          (7 / 6 : ℝ) ^ (2 * t / 3) ≤ (Real.exp (1 / 6 : ℝ)) ^ (2 * t / 3) :=
            Real.rpow_le_rpow (by norm_num) h76_exp (by positivity)
          _ = Real.exp (t / 9) := by rw [← Real.exp_mul]; congr 1; ring
      have hexp_inv : Real.exp (t / 9) ≤ 1 / (1 - t / 9) := by
        have h1t : 0 < 1 - t / 9 := by linarith
        rw [le_div_iff₀ h1t]
        calc
          Real.exp (t / 9) * (1 - t / 9)
              ≤ Real.exp (t / 9) * Real.exp (-(t / 9)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(t / 9))
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrat : (7 / 6 : ℝ) * (1 / (1 - t / 9)) ≤ (5 - q) / (2 * (3 - q)) := by
        have h1t : 0 < 1 - t / 9 := by linarith
        have h3q : 0 < 2 * (3 - q) := by linarith
        rw [mul_one_div, div_le_div_iff₀ h1t h3q, hq_eq]
        nlinarith
      rw [hsplit]
      exact (mul_le_mul_of_nonneg_left (ht_exp.trans hexp_inv) (by norm_num)).trans hrat
    calc
      (7 / 6 : ℝ) ^ (2 / 3 : ℝ)
          = ((7 / 6 : ℝ) ^ (2 * q / 3)) ^ (1 / q) := by
            rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp [hq_pos.ne']
      _ ≤ ((5 - q) / (2 * (3 - q))) ^ (1 / q) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
  have h1 : ∀ {p : ℝ}, 2 ≤ p → p < 3 →
      (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) * (3 - p) ^ (-1 / 3 : ℝ) ≤
        hartogs2dRankOneNorm p := by
    intro p hp2 hp3
    have hp0 : 0 < p := by linarith
    have hpm1 : 0 < p - 1 := by linarith
    have h3p : 0 < 3 - p := by linarith
    have h3p_le1 : 3 - p ≤ 1 := by linarith
    set p' : ℝ := p / (p - 1)
    have hp'_lo : 3 / 2 < p' := by dsimp [p']; rw [lt_div_iff₀ hpm1]; linarith
    have hp'_hi : p' ≤ 2 := by dsimp [p']; rw [div_le_iff₀ hpm1]; linarith
    have hfac2 := haux_q hp'_lo hp'_hi
    have hfac1 : (3 - p) ^ (-1 / 3 : ℝ) ≤ ((5 - p) / (2 * (3 - p))) ^ (1 / p) := by
      have hsplit : ((5 - p) / (2 * (3 - p))) ^ (1 / p) =
          ((5 - p) / 2) ^ (1 / p) * (3 - p) ^ (-(1 / p)) := by
        rw [show (5 - p) / (2 * (3 - p)) = ((5 - p) / 2) * (3 - p)⁻¹ by field_simp [h3p.ne'],
          Real.mul_rpow (by linarith) (inv_nonneg.mpr h3p.le),
          Real.inv_rpow h3p.le, ← Real.rpow_neg h3p.le]
      rw [hsplit]
      have hge1 : 1 ≤ ((5 - p) / 2) ^ (1 / p) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have hexp : -(1 / p) ≤ -1 / 3 := by
        have h : 1 / 3 ≤ 1 / p := one_div_le_one_div_of_le hp0 hp3.le
        linarith
      have hrp : (3 - p) ^ (-1 / 3 : ℝ) ≤ (3 - p) ^ (-(1 / p)) :=
        Real.rpow_le_rpow_of_exponent_ge h3p h3p_le1 hexp
      calc
        (3 - p) ^ (-1 / 3 : ℝ) = 1 * (3 - p) ^ (-1 / 3 : ℝ) := (one_mul _).symm
        _ ≤ ((5 - p) / 2) ^ (1 / p) * (3 - p) ^ (-(1 / p)) :=
              mul_le_mul hge1 hrp (by positivity) (by positivity)
    have h5p_pos : 0 < 5 - p := by linarith
    have h3p'_pos : 0 < 3 - p' := by linarith
    have h5p'_pos : 0 < 5 - p' := by linarith
    unfold hartogs2dRankOneNorm; dsimp only
    calc
      (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) * (3 - p) ^ (-1 / 3 : ℝ)
          = (2 / 3 : ℝ) * (3 - p) ^ (-1 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) := by ring
      _ ≤ (2 / 3 : ℝ) * ((5 - p) / (2 * (3 - p))) ^ (1 / p) *
            ((5 - p') / (2 * (3 - p'))) ^ (1 / p') :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (by norm_num)) hfac2
              (by positivity) (by positivity)
  have h2 : ∀ {p : ℝ}, 3 / 2 < p → p ≤ 2 →
      (4 : ℝ) ^ (-1 / 3 : ℝ) * (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) *
        (p - 3 / 2) ^ (-1 / 3 : ℝ) ≤ hartogs2dRankOneNorm p := by
    intro p hp_lo hp_hi
    have hpm1 : 0 < p - 1 := by linarith
    set p' : ℝ := p / (p - 1)
    have hp'_ge2 : 2 ≤ p' := by dsimp [p']; rw [le_div_iff₀ hpm1]; linarith
    have hp'_lt3 : p' < 3 := by dsimp [p']; rw [div_lt_iff₀ hpm1]; linarith
    have hup := h1 hp'_ge2 hp'_lt3
    rw [hartogs2dRankOneNorm_conj hp_lo] at hup
    refine le_trans ?_ hup
    have h3p' : 3 - p' ≤ 4 * (p - 3 / 2) := by
      have heq : 3 - p' = 2 * (p - 3 / 2) / (p - 1) := by
        dsimp [p']; field_simp [hpm1.ne']; ring
      rw [heq, div_le_iff₀ hpm1]; nlinarith
    have hrp : (4 * (p - 3 / 2)) ^ (-1 / 3 : ℝ) ≤ (3 - p') ^ (-1 / 3 : ℝ) := by
      rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring,
        Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) h3p' (by norm_num))
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hrp
    have hc_pos : 0 ≤ (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    calc
      (4 : ℝ) ^ (-1 / 3 : ℝ) * (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) *
          (p - 3 / 2) ^ (-1 / 3 : ℝ)
          = ((2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ)) *
              ((4 : ℝ) ^ (-1 / 3 : ℝ) * (p - 3 / 2) ^ (-1 / 3 : ℝ)) := by ring
      _ ≤ ((2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ)) * (3 - p') ^ (-1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hrp hc_pos
  have hlim_up : Tendsto (fun p : ℝ => (3 - p) ^ (1 / 3 : ℝ) * hartogs2dRankOneNorm p)
      (𝓝[<] 3) (𝓝 ((2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ))) := by
    have hev : (fun p : ℝ => (3 - p) ^ (1 / 3 : ℝ) * hartogs2dRankOneNorm p) =ᶠ[𝓝[<] 3]
        fun p : ℝ =>
          (2 / 3 : ℝ) * (((5 - p) / 2) ^ (1 / p) *
            Real.exp (((p - 3) / (3 * p)) * Real.log (3 - p))) *
            ((5 - p / (p - 1)) / (2 * (3 - p / (p - 1)))) ^ (1 - 1 / p) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (2 : ℝ) < 3)] with p ⟨hp2, hp3⟩
      have hp0 : 0 < p := by linarith
      have hpm1 : 0 < p - 1 := by linarith
      have h3p : 0 < 3 - p := by linarith
      unfold hartogs2dRankOneNorm; dsimp only
      have h1p' : 1 / (p / (p - 1)) = 1 - 1 / p := by field_simp [hp0.ne', hpm1.ne']
      rw [h1p']
      have hsplit : (3 - p) ^ (1 / 3 : ℝ) * ((5 - p) / (2 * (3 - p))) ^ (1 / p) =
          ((5 - p) / 2) ^ (1 / p) * Real.exp (((p - 3) / (3 * p)) * Real.log (3 - p)) := by
        rw [show (5 - p) / (2 * (3 - p)) = ((5 - p) / 2) * (3 - p)⁻¹ by field_simp [h3p.ne'],
          Real.mul_rpow (by linarith) (inv_nonneg.mpr h3p.le),
          Real.inv_rpow h3p.le, ← Real.rpow_neg h3p.le]
        calc
          (3 - p) ^ (1 / 3 : ℝ) * (((5 - p) / 2) ^ (1 / p) * (3 - p) ^ (-(1 / p)))
              = ((5 - p) / 2) ^ (1 / p) * ((3 - p) ^ (1 / 3 : ℝ) * (3 - p) ^ (-(1 / p))) := by ring
          _ = ((5 - p) / 2) ^ (1 / p) * (3 - p) ^ ((p - 3) / (3 * p)) := by
                congr 1; rw [← Real.rpow_add h3p]; congr 1; field_simp [hp0.ne']; ring
          _ = ((5 - p) / 2) ^ (1 / p) * Real.exp (((p - 3) / (3 * p)) * Real.log (3 - p)) := by
                rw [Real.rpow_def_of_pos h3p, mul_comm (Real.log (3 - p))]
      calc
        (3 - p) ^ (1 / 3 : ℝ) *
            ((2 / 3 : ℝ) * ((5 - p) / (2 * (3 - p))) ^ (1 / p) *
              ((5 - p / (p - 1)) / (2 * (3 - p / (p - 1)))) ^ (1 - 1 / p))
            = (2 / 3 : ℝ) * ((3 - p) ^ (1 / 3 : ℝ) * ((5 - p) / (2 * (3 - p))) ^ (1 / p)) *
                ((5 - p / (p - 1)) / (2 * (3 - p / (p - 1)))) ^ (1 - 1 / p) := by ring
        _ = _ := by rw [hsplit]
    rw [tendsto_congr' hev]
    have hsub_zero : Tendsto (fun p : ℝ => 3 - p) (𝓝[<] 3) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun p hp => sub_pos.mpr (mem_Iio.mp hp)⟩
      have hc0 : ContinuousAt (fun p : ℝ => (3 : ℝ) - p) 3 :=
        continuousAt_const.sub continuousAt_id
      have hv0 : (3 : ℝ) - 3 = 0 := sub_self 3
      rw [← hv0]
      exact hc0.tendsto.mono_left nhdsWithin_le_nhds
    have hxlog : Tendsto (fun p : ℝ => (3 - p) * Real.log (3 - p)) (𝓝[<] 3) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
        have hs0 : Tendsto (fun x : ℝ => -(2 * Real.sqrt x)) (𝓝[>] 0) (𝓝 0) := by
          have hs : Tendsto (fun x : ℝ => -(2 * Real.sqrt x)) (𝓝 0) (𝓝 (-(2 * Real.sqrt 0))) :=
            ((Real.continuous_sqrt.const_mul 2).neg).tendsto 0
          rw [Real.sqrt_zero, mul_zero, neg_zero] at hs
          exact hs.mono_left nhdsWithin_le_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs0 tendsto_const_nhds ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x ⟨hx0, _⟩
          have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
          have hlog_inv : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x := by
            linarith [Real.log_le_sub_one_of_pos (div_pos zero_lt_one hsq_pos)]
          have hlog_eq : Real.log (1 / Real.sqrt x) = -(1 / 2 : ℝ) * Real.log x := by
            rw [one_div, Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow hx0]; ring
          have hmul := mul_le_mul_of_nonneg_left hlog_inv (show 0 ≤ 2 * x by positivity)
          have hrhs : 2 * x * (1 / Real.sqrt x) = 2 * Real.sqrt x := by
            calc
              2 * x * (1 / Real.sqrt x) = 2 * (Real.sqrt x * Real.sqrt x) / Real.sqrt x := by
                rw [Real.mul_self_sqrt hx0.le]; ring
              _ = 2 * Real.sqrt x := by field_simp [hsq_pos.ne']
          rw [hlog_eq, hrhs] at hmul
          linarith
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x ⟨hx0, hx1⟩
          exact mul_nonpos_of_nonneg_of_nonpos hx0.le (Real.log_nonpos hx0.le hx1.le)
      exact h1.comp hsub_zero
    have hexp_lim : Tendsto (fun p : ℝ => Real.exp (((p - 3) / (3 * p)) * Real.log (3 - p)))
        (𝓝[<] 3) (𝓝 1) := by
      rw [← Real.exp_zero]
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      have hrew : (fun p : ℝ => ((p - 3) / (3 * p)) * Real.log (3 - p)) =
          fun p : ℝ => (-1 / (3 * p)) * ((3 - p) * Real.log (3 - p)) := by
        ext p; ring
      rw [hrew, show (0 : ℝ) = (-1 / (3 * (3 : ℝ))) * 0 by norm_num]
      refine Tendsto.mul ?_ hxlog
      have hc : ContinuousAt (fun p : ℝ => (-1 : ℝ) / (3 * p)) 3 :=
        continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (by norm_num : (3 : ℝ) * 3 ≠ 0)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hterm1 : Tendsto (fun p : ℝ => ((5 - p) / 2) ^ (1 / p)) (𝓝[<] 3) (𝓝 1) := by
      have hc : ContinuousAt (fun p : ℝ => (((5 : ℝ) - p) / 2) ^ ((1 : ℝ) / p)) 3 := by
        refine ContinuousAt.rpow ?_ ?_ (Or.inl (by norm_num : ((5 : ℝ) - 3) / 2 ≠ 0))
        · exact (continuousAt_const.sub continuousAt_id).div_const 2
        · exact continuousAt_const.div continuousAt_id (by norm_num : (3 : ℝ) ≠ 0)
      have hv1 : (((5 : ℝ) - 3) / 2) ^ ((1 : ℝ) / 3) = 1 := by
        rw [show ((5 : ℝ) - 3) / 2 = 1 by norm_num, Real.one_rpow]
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 3))
      rwa [hv1] at hlim
    have hterm3 : Tendsto
        (fun p : ℝ => ((5 - p / (p - 1)) / (2 * (3 - p / (p - 1)))) ^ (1 - 1 / p))
        (𝓝[<] 3) (𝓝 ((7 / 6 : ℝ) ^ (2 / 3 : ℝ))) := by
      have hc : ContinuousAt
          (fun p : ℝ => (((5 : ℝ) - p / (p - 1)) / (2 * ((3 : ℝ) - p / (p - 1)))) ^ ((1 : ℝ) - 1 / p)) 3 := by
        have hdiv : ContinuousAt (fun p : ℝ => p / (p - (1 : ℝ))) 3 :=
          continuousAt_id.div (continuousAt_id.sub continuousAt_const)
            (by norm_num : (3 : ℝ) - 1 ≠ 0)
        refine ContinuousAt.rpow ?_ ?_
          (Or.inl (by norm_num : ((5 : ℝ) - 3 / (3 - 1)) / (2 * (3 - 3 / (3 - 1))) ≠ 0))
        · exact (continuousAt_const.sub hdiv).div
            (continuousAt_const.mul (continuousAt_const.sub hdiv))
            (by norm_num : (2 : ℝ) * (3 - 3 / (3 - 1)) ≠ 0)
        · exact continuousAt_const.sub (continuousAt_const.div continuousAt_id (by norm_num : (3 : ℝ) ≠ 0))
      have hval : (((5 : ℝ) - 3 / (3 - 1)) / (2 * (3 - 3 / (3 - 1)))) ^
          ((1 : ℝ) - 1 / 3) = (7 / 6 : ℝ) ^ (2 / 3 : ℝ) :=
        congrArg₂ HPow.hPow (by norm_num) (by norm_num)
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 3))
      rwa [hval] at hlim
    have hcomb_up := ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul (hterm1.mul hexp_lim)).mul hterm3
    rw [mul_one, mul_one] at hcomb_up
    exact hcomb_up
  have hlim_lo : Tendsto (fun p : ℝ => (p - 3 / 2) ^ (1 / 3 : ℝ) * hartogs2dRankOneNorm p)
      (𝓝[>] (3 / 2 : ℝ))
      (𝓝 ((4 : ℝ) ^ (-1 / 3 : ℝ) * (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ))) := by
    have hconj_map : Tendsto (fun p : ℝ => p / (p - 1)) (𝓝[>] (3 / 2 : ℝ)) (𝓝[<] 3) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun p : ℝ => p / (p - (1 : ℝ))) (3 / 2) :=
          continuousAt_id.div (continuousAt_id.sub continuousAt_const)
            (by norm_num : (3 / 2 : ℝ) - 1 ≠ 0)
        have hv : (3 / 2 : ℝ) / (3 / 2 - 1) = 3 := by norm_num
        have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (3 / 2)))
        rwa [hv] at hlim
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (3 / 2 : ℝ) < 2)] with p ⟨hp1, _⟩
        rw [mem_Iio, div_lt_iff₀ (by linarith)]; linarith
    have hev : (fun p : ℝ => (p - 3 / 2) ^ (1 / 3 : ℝ) * hartogs2dRankOneNorm p) =ᶠ[𝓝[>] (3 / 2)]
        fun p : ℝ => ((p - 1) / 2) ^ (1 / 3 : ℝ) *
          ((3 - p / (p - 1)) ^ (1 / 3 : ℝ) * hartogs2dRankOneNorm (p / (p - 1))) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (3 / 2 : ℝ) < 2)] with p ⟨hp1, _⟩
      have hpm1 : 0 < p - 1 := by linarith
      rw [hartogs2dRankOneNorm_conj hp1, ← mul_assoc,
        ← Real.mul_rpow (by positivity) (by rw [sub_nonneg, div_le_iff₀ hpm1]; linarith)]
      congr 2; field_simp [hpm1.ne']; ring
    rw [tendsto_congr' hev]
    have hfac : Tendsto (fun p : ℝ => ((p - 1) / 2) ^ (1 / 3 : ℝ))
        (𝓝[>] (3 / 2 : ℝ)) (𝓝 ((4 : ℝ) ^ (-1 / 3 : ℝ))) := by
      have hc : ContinuousAt (fun p : ℝ => ((p - (1 : ℝ)) / 2) ^ (1 / 3 : ℝ)) (3 / 2) :=
        ((continuousAt_id.sub continuousAt_const).div_const 2).rpow
          continuousAt_const (Or.inl (by norm_num : ((3 / 2 : ℝ) - 1) / 2 ≠ 0))
      have hv : (((3 / 2 : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) = (4 : ℝ) ^ (-1 / 3 : ℝ) := by
        rw [show ((3 / 2 : ℝ) - 1) / 2 = (4 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        exact congrArg₂ HPow.hPow rfl (by norm_num)
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (3 / 2)))
      rwa [hv] at hlim
    have hcomb_lo := hfac.mul (hlim_up.comp hconj_map)
    rw [show (4 : ℝ) ^ (-1 / 3 : ℝ) * (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) =
      (4 : ℝ) ^ (-1 / 3 : ℝ) * ((2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ)) by ring]
    exact hcomb_lo
  exact ⟨h1, h2, hlim_up, hlim_lo⟩

/-- Truncated `(0, -1)` extremal witness `1_{ε < |z₂| ≤ 1} · φ_{0,-1}(z) · ‖φ_{0,-1}(z)‖^{p' - 2}`
(carrying `(0, -1)` phase `z̄₂ / |z₂|` via `φ_{0,-1}(z) = 1 / (√6 π z₂)`). -/
def hartogs2dTruncWitness (p ε : ℝ) (z : ℂ × ℂ) : ℂ :=
  if ε < ‖z.2‖ ∧ ‖z.2‖ ≤ 1 then
    phi0Neg1 z * ((‖phi0Neg1 z‖ ^ (p / (p - 1) - 2) : ℝ) : ℂ)
  else 0

theorem isBoundedMeas_hartogs2dTruncWitness {p ε : ℝ} (hε0 : 0 < ε) :
    IsBoundedMeas (hartogs2dTruncWitness p ε) := by
  unfold hartogs2dTruncWitness
  have hS : MeasurableSet {z : ℂ × ℂ | ε < ‖z.2‖ ∧ ‖z.2‖ ≤ 1} :=
    (measurableSet_lt measurable_const measurable_snd.norm).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  have hm : Measurable (fun z : ℂ × ℂ =>
      phi0Neg1 z * ((‖phi0Neg1 z‖ ^ (p / (p - 1) - 2) : ℝ) : ℂ)) :=
    measurable_phi0Neg1.mul
      (Complex.measurable_ofReal.comp (measurable_phi0Neg1.norm.pow_const _))
  set p' := p / (p - 1)
  set c_lo : ℝ := 1 / (Real.sqrt 6 * Real.pi)
  set c_hi : ℝ := 1 / (Real.sqrt 6 * Real.pi * ε)
  have hclo : 0 < c_lo := by dsimp [c_lo]; positivity
  set B : ℝ := max (c_lo ^ (p' - 1)) (c_hi ^ (p' - 1))
  have hB0 : 0 ≤ B := le_trans (Real.rpow_nonneg hclo.le _) (le_max_left _ _)
  refine ⟨Measurable.ite hS hm measurable_const, B, hB0, fun z => ?_⟩
  dsimp only
  split_ifs with hz
  · rcases hz with ⟨hz_lo, hz_hi⟩
    have hz2_pos : 0 < ‖z.2‖ := hε0.trans hz_lo
    have hphi_pos : 0 < ‖phi0Neg1 z‖ := by
      unfold phi0Neg1
      rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      positivity
    have hnorm_eq : ‖phi0Neg1 z * ((‖phi0Neg1 z‖ ^ (p' - 2) : ℝ) : ℂ)‖ =
        ‖phi0Neg1 z‖ ^ (p' - 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hphi_pos.le _)]
      calc
        ‖phi0Neg1 z‖ * ‖phi0Neg1 z‖ ^ (p' - 2)
            = ‖phi0Neg1 z‖ ^ (1 : ℝ) * ‖phi0Neg1 z‖ ^ (p' - 2) := by rw [Real.rpow_one]
        _ = ‖phi0Neg1 z‖ ^ (p' - 1) := by rw [← Real.rpow_add hphi_pos]; congr 1; ring
    rw [hnorm_eq]
    have hphi_lo : c_lo ≤ ‖phi0Neg1 z‖ := by
      unfold phi0Neg1; dsimp [c_lo]
      rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_of_le_one_right (by positivity) hz_hi)
    have hphi_hi : ‖phi0Neg1 z‖ ≤ c_hi := by
      unfold phi0Neg1; dsimp [c_hi]
      rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hz_lo.le (by positivity))
    rcases le_or_gt 0 (p' - 1) with hexp | hexp
    · exact (Real.rpow_le_rpow hphi_pos.le hphi_hi hexp).trans (le_max_right _ _)
    · have hle_neg : ‖phi0Neg1 z‖ ^ (p' - 1) ≤ c_lo ^ (p' - 1) := by
        rw [← neg_neg (p' - 1), Real.rpow_neg hphi_pos.le, Real.rpow_neg hclo.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hclo _)
          (Real.rpow_le_rpow hclo.le hphi_lo (by linarith))
      exact hle_neg.trans (le_max_left _ _)
  · simp [hB0]

/-- **Exact Rank-1 Operator Norm Lower Bound on `3/2 < p < 3` and Unboundedness Outside `(3/2, 3)`:** -/
theorem rankOneP0_exact_norm_and_outside_blowup :
    (∀ {p : ℝ}, 3 / 2 < p → p < 3 →
      (∀ f, IsBoundedMeas f →
        eLpNorm (rankOneP0 f) (ENNReal.ofReal p) hartogs2dMeasure ≤
          ENNReal.ofReal (hartogs2dRankOneNorm p) *
            eLpNorm f (ENNReal.ofReal p) hartogs2dMeasure) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        (∀ ε ∈ Ioo (0 : ℝ) 1,
          eLpNorm (rankOneP0 (hartogs2dTruncWitness p ε)) (ENNReal.ofReal p) hartogs2dMeasure ≤
            ENNReal.ofReal M *
              eLpNorm (hartogs2dTruncWitness p ε) (ENNReal.ofReal p) hartogs2dMeasure) →
        hartogs2dRankOneNorm p ≤ M)) ∧
    (∀ {p : ℝ}, 3 ≤ p →
      let f_star : ℂ × ℂ → ℂ := fun z => if ‖z.2‖ = 1 then phi0Neg1 z else 0
      IsBoundedMeas f_star ∧
        eLpNorm (rankOneP0 f_star) (ENNReal.ofReal p) hartogs2dMeasure = ⊤) ∧
    (∀ {p : ℝ}, 1 ≤ p → p ≤ 3 / 2 → ∀ M ≥ (0 : ℝ),
      ∃ f : ℂ × ℂ → ℂ, IsBoundedMeas f ∧
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) hartogs2dMeasure <
          eLpNorm (rankOneP0 f) (ENNReal.ofReal p) hartogs2dMeasure) := by
  have hc_pos : 0 < 1 / (Real.sqrt 6 * Real.pi) := by positivity
  have heLp_phi : ∀ (c : ℂ) {q : ℝ} (hq : 0 < q),
      eLpNorm (fun z => c * phi0Neg1 z) (ENNReal.ofReal q) hartogs2dMeasure =
        ‖c‖ₑ * (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ q ∂hartogs2dMeasure) ^ (1 / q) := by
    intro c q hq
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
      (show Measurable fun z => c * phi0Neg1 z from
        measurable_const.mul measurable_phi0Neg1).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le]
    have hcongr : ∫⁻ z, ‖c * phi0Neg1 z‖ₑ ^ q ∂hartogs2dMeasure =
        (‖c‖ₑ ^ q) * ∫⁻ z, ‖phi0Neg1 z‖ₑ ^ q ∂hartogs2dMeasure := by
      rw [← lintegral_const_mul _ (measurable_phi0Neg1.eNorm.pow_const q)]
      refine lintegral_congr fun z => ?_
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [hcongr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  have hprod_phi_norm : ∀ {p : ℝ} (hp_lo : 3 / 2 < p) (hp_hi : p < 3),
      (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) *
        (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ (p / (p - 1)) ∂hartogs2dMeasure) ^ (1 / (p / (p - 1))) =
      ENNReal.ofReal (hartogs2dRankOneNorm p) := by
    intro p hp_lo hp_hi
    have hp0 : 0 < p := by linarith
    have hp1 : 1 ≤ p := by linarith
    have hpm1 : 0 < p - 1 := by linarith
    set p' : ℝ := p / (p - 1)
    have hp'1 : 1 ≤ p' := by dsimp [p']; rw [le_div_iff₀ hpm1]; linarith
    have hp'3 : p' < 3 := by dsimp [p']; rw [div_lt_iff₀ hpm1]; linarith
    have hp'0 : 0 < p' := by linarith
    have h3p : 0 < 3 - p := by linarith
    have h5p : 0 < 5 - p := by linarith
    have h3p' : 0 < 3 - p' := by linarith
    have h5p' : 0 < 5 - p' := by linarith
    rw [(lintegral_phi0Neg1_rpow (q := p)).1 hp1 hp_hi,
      (lintegral_phi0Neg1_rpow (q := p')).1 hp'1 hp'3,
      ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold hartogs2dRankOneNorm; dsimp only
    have hsplit_p : ((4 * Real.pi ^ 2 / (6 * Real.pi ^ 2) ^ (p / 2)) *
        ((5 - p) / (2 * (3 - p)))) ^ (1 / p) =
        ((4 * Real.pi ^ 2) ^ (1 / p) / (6 * Real.pi ^ 2) ^ (p / 2 * (1 / p))) *
          ((5 - p) / (2 * (3 - p))) ^ (1 / p) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity)]
    have hsplit_p' : ((4 * Real.pi ^ 2 / (6 * Real.pi ^ 2) ^ (p' / 2)) *
        ((5 - p') / (2 * (3 - p')))) ^ (1 / p') =
        ((4 * Real.pi ^ 2) ^ (1 / p') / (6 * Real.pi ^ 2) ^ (p' / 2 * (1 / p'))) *
          ((5 - p') / (2 * (3 - p'))) ^ (1 / p') := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity)]
    rw [hsplit_p, hsplit_p']
    have hsum1 : 1 / p + 1 / p' = 1 := by dsimp [p']; field_simp [hp0.ne', hpm1.ne']; ring
    have hnum : (4 * Real.pi ^ 2) ^ (1 / p) * (4 * Real.pi ^ 2) ^ (1 / p') = 4 * Real.pi ^ 2 := by
      rw [← Real.rpow_add (by positivity), hsum1, Real.rpow_one]
    have hden : ((6 * Real.pi ^ 2) ^ (p / 2 * (1 / p))) *
        ((6 * Real.pi ^ 2) ^ (p' / 2 * (1 / p'))) = 6 * Real.pi ^ 2 := by
      have he1 : p / 2 * (1 / p) = 1 / 2 := by field_simp [hp0.ne']
      have he2 : p' / 2 * (1 / p') = 1 / 2 := by field_simp [hp'0.ne']
      rw [he1, he2, ← Real.rpow_add (by positivity)]
      norm_num
    calc
      ((4 * Real.pi ^ 2) ^ (1 / p) / (6 * Real.pi ^ 2) ^ (p / 2 * (1 / p))) *
          ((5 - p) / (2 * (3 - p))) ^ (1 / p) *
        (((4 * Real.pi ^ 2) ^ (1 / p') / (6 * Real.pi ^ 2) ^ (p' / 2 * (1 / p'))) *
          ((5 - p') / (2 * (3 - p'))) ^ (1 / p'))
          = (((4 * Real.pi ^ 2) ^ (1 / p) * (4 * Real.pi ^ 2) ^ (1 / p')) /
              (((6 * Real.pi ^ 2) ^ (p / 2 * (1 / p))) *
                ((6 * Real.pi ^ 2) ^ (p' / 2 * (1 / p'))))) *
              ((5 - p) / (2 * (3 - p))) ^ (1 / p) *
              ((5 - p') / (2 * (3 - p'))) ^ (1 / p') := by ring
      _ = ((4 * Real.pi ^ 2) / (6 * Real.pi ^ 2)) *
            ((5 - p) / (2 * (3 - p))) ^ (1 / p) *
            ((5 - p') / (2 * (3 - p'))) ^ (1 / p') := by rw [hnum, hden]
      _ = (2 / 3 : ℝ) * ((5 - p) / (2 * (3 - p))) ^ (1 / p) *
            ((5 - p') / (2 * (3 - p'))) ^ (1 / p') := by
            congr 2
            have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
            field_simp [hpi_ne]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro p hp_lo hp_hi
    have hp0 : 0 < p := by linarith
    have hp_gt1 : 1 < p := by linarith
    have hpm1 : 0 < p - 1 := by linarith
    set p' : ℝ := p / (p - 1)
    have hp'0 : 0 < p' := by dsimp [p']; positivity
    have hp'1 : 1 ≤ p' := by dsimp [p']; rw [le_div_iff₀ hpm1]; linarith
    have hp'3 : p' < 3 := by dsimp [p']; rw [div_lt_iff₀ hpm1]; linarith
    have hpq : p.HolderConjugate p' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp_gt1, ?_⟩
      dsimp [p']; field_simp [hp0.ne', hpm1.ne']; ring
    constructor
    · intro f hf
      unfold rankOneP0
      rw [heLp_phi _ hp0]
      have hinner : ‖∫ w, f w * star (phi0Neg1 w) ∂hartogs2dMeasure‖ₑ ≤
          eLpNorm f (ENNReal.ofReal p) hartogs2dMeasure *
            (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure) ^ (1 / p') := by
        calc
          ‖∫ w, f w * star (phi0Neg1 w) ∂hartogs2dMeasure‖ₑ
              ≤ ∫⁻ w, ‖f w * star (phi0Neg1 w)‖ₑ ∂hartogs2dMeasure :=
                eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ w, ‖f w‖ₑ * ‖phi0Neg1 w‖ₑ ∂hartogs2dMeasure := by
                refine lintegral_congr fun w => ?_
                rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_star,
                  ENNReal.ofReal_mul (norm_nonneg _)]
          _ ≤ (∫⁻ w, ‖f w‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) *
                (∫⁻ w, ‖phi0Neg1 w‖ₑ ^ p' ∂hartogs2dMeasure) ^ (1 / p') :=
                ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hf.1.eNorm.aemeasurable
                  measurable_phi0Neg1.eNorm.aemeasurable
          _ = eLpNorm f (ENNReal.ofReal p) hartogs2dMeasure *
                (∫⁻ w, ‖phi0Neg1 w‖ₑ ^ p' ∂hartogs2dMeasure) ^ (1 / p') := by
                rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
                  hf.1.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      calc
        ‖∫ w, f w * star (phi0Neg1 w) ∂hartogs2dMeasure‖ₑ *
            (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p)
            ≤ (eLpNorm f (ENNReal.ofReal p) hartogs2dMeasure *
                (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure) ^ (1 / p')) *
                (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) :=
              mul_le_mul_of_nonneg_right hinner zero_le
        _ = ((∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) *
              (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure) ^ (1 / p')) *
              eLpNorm f (ENNReal.ofReal p) hartogs2dMeasure := by ring
        _ = ENNReal.ofReal (hartogs2dRankOneNorm p) *
              eLpNorm f (ENNReal.ofReal p) hartogs2dMeasure := by
              rw [hprod_phi_norm hp_lo hp_hi]
    · -- Lower bound via sequence `ε_N = 1 / (N + 2) ∈ (0, 1)` and monotone convergence `lintegral_iSup`
      intro M hM hbound_ε
      let S_ε : ℝ → Set (ℂ × ℂ) := fun ε => {z : ℂ × ℂ | ε < ‖z.2‖ ∧ ‖z.2‖ ≤ 1}
      have hS_meas : ∀ ε, MeasurableSet (S_ε ε) := fun _ =>
        (measurableSet_lt measurable_const measurable_snd.norm).inter
          (measurableSet_le measurable_snd.norm measurable_const)
      have hstep_ε : ∀ ε ∈ Ioo (0 : ℝ) 1,
          (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) *
            (∫⁻ z in S_ε ε, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure) ^ (1 / p') ≤
            ENNReal.ofReal M := by
        intro ε ⟨hε0, hε1⟩
        have hfin : ∫⁻ z in S_ε ε, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure < ⊤ := by
          refine (setLIntegral_le_lintegral _ _).trans_lt ?_
          rw [(lintegral_phi0Neg1_rpow (q := p')).1 hp'1 hp'3]
          exact ENNReal.ofReal_lt_top
        have hpos : 0 < ∫⁻ z in S_ε ε, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure := by
          have hge_E2 : ∫⁻ z in S_ε ε, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure ≥
              ∫⁻ z in S_ε ε, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dFace2 := by
            unfold hartogs2dMeasure
            rw [Measure.restrict_add, lintegral_add_measure]
            exact le_add_self
          refine lt_of_lt_of_le ?_ hge_E2
          rw [← lintegral_indicator (hS_meas ε)]
          unfold hartogs2dFace2 hartogs2dBase2
          rw [lintegral_map ((measurable_phi0Neg1.eNorm.pow_const p').indicator (hS_meas ε))
            continuous_hartogs2dParamE2.measurable,
            lintegral_withDensity_eq_lintegral_mul _ measurable_fst.ennreal_ofReal
              (show Measurable fun x =>
                  (S_ε ε).indicator (fun z => ‖phi0Neg1 z‖ₑ ^ p') (hartogs2dParamE2 x) from
                (((measurable_phi0Neg1.eNorm.pow_const p').indicator (hS_meas ε)).comp
                  continuous_hartogs2dParamE2.measurable))]
          have hcongr2 : ∫⁻ x in hartogs2dParamCube,
              ENNReal.ofReal x.1 *
                ((S_ε ε).indicator (fun z => ‖phi0Neg1 z‖ₑ ^ p') (hartogs2dParamE2 x)) =
              ∫⁻ x in hartogs2dParamCube,
                ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ p') * ENNReal.ofReal (x.1 ^ (1 : ℝ)) := by
            refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x _ => ?_
            have hmem : hartogs2dParamE2 x ∈ S_ε ε := by
              dsimp [S_ε, hartogs2dParamE2]; rw [norm_exp_ofReal_mul_I]; exact ⟨hε1, le_rfl⟩
            rw [indicator_of_mem hmem, ← ofReal_norm, norm_phi0Neg1_on_E2 x,
              ENNReal.ofReal_rpow_of_nonneg hc_pos.le hp'0.le, Real.rpow_one, mul_comm]
          change 0 < ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal x.1 * ((S_ε ε).indicator (fun z => ‖phi0Neg1 z‖ₑ ^ p') (hartogs2dParamE2 x))
          rw [hcongr2,
            lintegral_hartogs2dParamCube_radial
              (fun r => ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ p') * ENNReal.ofReal (r ^ (1 : ℝ)))
              ((measurable_id.pow_const _).ennreal_ofReal.const_mul _),
            lintegral_const_mul _ (show Measurable fun r : ℝ => ENNReal.ofReal (r ^ (1 : ℝ)) from
              (measurable_id.pow_const _).ennreal_ofReal),
            (lintegral_Ioo_zero_one_rpow (α := 1)).1 (by norm_num)]
          positivity
        have heLp_eq : eLpNorm (hartogs2dTruncWitness p ε) (ENNReal.ofReal p) hartogs2dMeasure =
            (∫⁻ z in S_ε ε, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure) ^ (1 / p) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
            (isBoundedMeas_hartogs2dTruncWitness hε0).1.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp0.le, ← lintegral_indicator (hS_meas ε)]
          congr 1; refine lintegral_congr fun z => ?_
          dsimp [hartogs2dTruncWitness, S_ε]
          split_ifs with hz
          · have hphi_pos : 0 < ‖phi0Neg1 z‖ := by
              unfold phi0Neg1
              rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (by positivity)]
              have hz2 : 0 < ‖z.2‖ := hε0.trans hz.1; positivity
            have hm_in : z ∈ {w : ℂ × ℂ | ε < ‖w.2‖ ∧ ‖w.2‖ ≤ 1} := hz
            rw [indicator_of_mem hm_in, ← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hphi_pos.le _),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
              ENNReal.ofReal_rpow_of_nonneg hphi_pos.le hp'0.le]
            congr 1
            have hpow1 : ‖phi0Neg1 z‖ * ‖phi0Neg1 z‖ ^ (p' - 2) = ‖phi0Neg1 z‖ ^ (p' - 1) := by
              calc
                ‖phi0Neg1 z‖ * ‖phi0Neg1 z‖ ^ (p' - 2)
                    = ‖phi0Neg1 z‖ ^ (1 : ℝ) * ‖phi0Neg1 z‖ ^ (p' - 2) := by rw [Real.rpow_one]
                _ = ‖phi0Neg1 z‖ ^ (p' - 1) := by
                      rw [← Real.rpow_add hphi_pos]; congr 1; ring
            rw [hpow1, ← Real.rpow_mul hphi_pos.le]
            congr 1
            dsimp [p']; field_simp [hp0.ne', hpm1.ne']; ring
          · have hm_out : z ∉ {w : ℂ × ℂ | ε < ‖w.2‖ ∧ ‖w.2‖ ≤ 1} := hz
            simp [hm_out, ENNReal.zero_rpow_of_pos hp0]
        have hinner_eq : ‖∫ w, hartogs2dTruncWitness p ε w * star (phi0Neg1 w) ∂hartogs2dMeasure‖ₑ =
            ∫⁻ z in S_ε ε, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure := by
          let g_real : ℂ × ℂ → ℝ := (S_ε ε).indicator (fun z => ‖phi0Neg1 z‖ ^ p')
          have hg_meas : Measurable g_real :=
            (measurable_phi0Neg1.norm.pow_const p').indicator (hS_meas ε)
          have hg_nn : ∀ w, 0 ≤ g_real w := fun w => by
            by_cases hw : w ∈ S_ε ε
            · simp [g_real, hw]; positivity
            · simp [g_real, hw]
          have hg_lint : ∫⁻ z, ENNReal.ofReal (g_real z) ∂hartogs2dMeasure =
              ∫⁻ z in S_ε ε, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure := by
            rw [← lintegral_indicator (hS_meas ε)]
            refine lintegral_congr fun z => ?_
            by_cases hz : z ∈ S_ε ε
            · simp only [g_real, indicator_of_mem hz]
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'0.le]
            · simp [g_real, hz]
          have hg_int : Integrable g_real hartogs2dMeasure := by
            refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_def]
            refine (lintegral_congr fun z => ?_).trans_lt (hg_lint.trans_lt hfin)
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hg_nn z)]
          have hpt : ∀ w, hartogs2dTruncWitness p ε w * star (phi0Neg1 w) = (g_real w : ℂ) := by
            intro w
            dsimp [hartogs2dTruncWitness, g_real, S_ε]
            split_ifs with hw
            · have hphi_pos : 0 < ‖phi0Neg1 w‖ := by
                unfold phi0Neg1
                rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos (by positivity)]
                have hw2 : 0 < ‖w.2‖ := hε0.trans hw.1; positivity
              have hm_in : w ∈ {z : ℂ × ℂ | ε < ‖z.2‖ ∧ ‖z.2‖ ≤ 1} := hw
              rw [indicator_of_mem hm_in]
              calc
                phi0Neg1 w * ((‖phi0Neg1 w‖ ^ (p' - 2) : ℝ) : ℂ) * star (phi0Neg1 w)
                    = (phi0Neg1 w * star (phi0Neg1 w)) * ((‖phi0Neg1 w‖ ^ (p' - 2) : ℝ) : ℂ) := by ring
                _ = (((‖phi0Neg1 w‖ ^ (2 : ℝ) * ‖phi0Neg1 w‖ ^ (p' - 2)) : ℝ) : ℂ) := by
                      rw [show star (phi0Neg1 w) = (starRingEnd ℂ) (phi0Neg1 w) from rfl,
                        Complex.mul_conj, Complex.normSq_eq_norm_sq, Real.rpow_two]
                      push_cast; ring
                _ = ((‖phi0Neg1 w‖ ^ p' : ℝ) : ℂ) := by
                      congr 1; rw [← Real.rpow_add hphi_pos]; congr 1; ring
            · have hm_out : w ∉ {z : ℂ × ℂ | ε < ‖z.2‖ ∧ ‖z.2‖ ≤ 1} := hw
              simp [hm_out]
          simp_rw [hpt]
          rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hg_nn),
            ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn), hg_lint]
        have hb := hbound_ε ε ⟨hε0, hε1⟩
        unfold rankOneP0 at hb
        rw [heLp_phi _ hp0, hinner_eq, heLp_eq] at hb
        set J_ε := ∫⁻ z in S_ε ε, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure
        have hsplit : J_ε = J_ε ^ (1 / p) * J_ε ^ (1 / p') := by
          have hsum1 : 1 / p + 1 / p' = 1 := by dsimp [p']; field_simp [hp0.ne', hpm1.ne']; ring
          rw [← ENNReal.rpow_add _ _ hpos.ne' hfin.ne, hsum1, ENNReal.rpow_one]
        have hb' : J_ε ^ (1 / p) *
            ((∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) * J_ε ^ (1 / p')) ≤
            J_ε ^ (1 / p) * ENNReal.ofReal M := by
          calc
            J_ε ^ (1 / p) * ((∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) * J_ε ^ (1 / p'))
                = (J_ε ^ (1 / p) * J_ε ^ (1 / p')) *
                    (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) := by ring
            _ = J_ε * (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) := by rw [← hsplit]
            _ ≤ ENNReal.ofReal M * J_ε ^ (1 / p) := hb
            _ = J_ε ^ (1 / p) * ENNReal.ofReal M := mul_comm _ _
        have hj_ne0 : J_ε ^ (1 / p) ≠ 0 := (ENNReal.rpow_pos hpos hfin.ne).ne'
        have hj_lt : J_ε ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin.ne
        exact (ENNReal.mul_le_mul_iff_right hj_ne0 hj_lt).mp hb'
      -- Pass `ε_N = 1 / (N + 2) → 0`
      let ε_seq : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2)
      have hε_mem : ∀ N : ℕ, ε_seq N ∈ Ioo (0 : ℝ) 1 := by
        intro N; dsimp [ε_seq]
        exact ⟨by positivity, div_lt_one (by positivity) |>.mpr (by linarith)⟩
      have hmono_S : Monotone fun N : ℕ => (S_ε (ε_seq N)).indicator (fun z => ‖phi0Neg1 z‖ₑ ^ p') := by
        intro m n hmn z
        have hsub_set : S_ε (ε_seq m) ⊆ S_ε (ε_seq n) := by
          intro w hw
          refine ⟨lt_of_le_of_lt ?_ hw.1, hw.2⟩
          dsimp [ε_seq]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
        exact indicator_le_indicator_of_subset hsub_set (fun _ => zero_le) z
      -- On `hartogs2dMeasure`, `0 < ‖z.2‖ ≤ 1` holds EVERYWHERE on `hartogs2dParamE1 '' cube ∪ hartogs2dParamE2 '' cube`!
      have hsup_eq : ∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure =
          ⨆ N : ℕ, ∫⁻ z in S_ε (ε_seq N), ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure := by
        have hl_ind : ∀ N : ℕ, ∫⁻ z in S_ε (ε_seq N), ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure =
            ∫⁻ z, (S_ε (ε_seq N)).indicator (fun w => ‖phi0Neg1 w‖ₑ ^ p') z ∂hartogs2dMeasure :=
          fun N => (lintegral_indicator (hS_meas _) _).symm
        simp_rw [hl_ind]
        rw [← lintegral_iSup
          (fun N => (measurable_phi0Neg1.eNorm.pow_const p').indicator (hS_meas _)) hmono_S]
        -- Show both sides agree on `hartogs2dParamCube` under `E₁` and `E₂`!
        rw [lintegral_hartogs2dMeasure (measurable_phi0Neg1.eNorm.pow_const p'),
          lintegral_hartogs2dMeasure (Measurable.iSup fun N =>
            (measurable_phi0Neg1.eNorm.pow_const p').indicator (hS_meas _))]
        congr 1
        · refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
          congr 1
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / x.1)
          have hmem : hartogs2dParamE1 x ∈ S_ε (ε_seq N₀) := by
            dsimp [S_ε, hartogs2dParamE1, ε_seq]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1,
              norm_exp_ofReal_mul_I, mul_one]
            refine ⟨?_, hx.1.2.le⟩
            rw [div_lt_iff₀ hx.1.1] at hN₀
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N₀ : ℝ) + 2)]
            nlinarith [hx.1.1]
          apply le_antisymm
          · rw [← indicator_of_mem hmem (fun w => ‖phi0Neg1 w‖ₑ ^ p')]
            exact le_iSup (fun N : ℕ =>
              (S_ε (ε_seq N)).indicator (fun w => ‖phi0Neg1 w‖ₑ ^ p') (hartogs2dParamE1 x)) N₀
          · refine iSup_le fun N => indicator_le_self _ _ _
        · refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x _ => ?_
          congr 1
          have hmem : hartogs2dParamE2 x ∈ S_ε (ε_seq 0) := by
            dsimp [S_ε, hartogs2dParamE2, ε_seq]
            rw [norm_exp_ofReal_mul_I]
            exact ⟨by norm_num, le_rfl⟩
          apply le_antisymm
          · rw [← indicator_of_mem hmem (fun w => ‖phi0Neg1 w‖ₑ ^ p')]
            exact le_iSup (fun N : ℕ =>
              (S_ε (ε_seq N)).indicator (fun w => ‖phi0Neg1 w‖ₑ ^ p') (hartogs2dParamE2 x)) 0
          · refine iSup_le fun N => indicator_le_self _ _ _
      have htot_le : (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) *
          (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p' ∂hartogs2dMeasure) ^ (1 / p') ≤ ENNReal.ofReal M := by
        rw [hsup_eq, ENNReal.iSup_rpow_of_pos (by positivity), ENNReal.mul_iSup]
        exact iSup_le fun N => hstep_ε (ε_seq N) (hε_mem N)
      rw [hprod_phi_norm hp_lo hp_hi] at htot_le
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp htot_le
  -- Clause 2: Unboundedness for `p ≥ 3` via `f_*(z) = 1_{‖z₂‖ = 1} · φ_{0,-1}(z)`
  · intro p hp3 f_star
    have hp0 : 0 < p := by linarith
    have hf_bm : IsBoundedMeas f_star := by
      have hS : MeasurableSet {z : ℂ × ℂ | ‖z.2‖ = 1} :=
        measurableSet_eq_fun measurable_snd.norm measurable_const
      refine ⟨Measurable.ite hS measurable_phi0Neg1 measurable_const,
        1 / (Real.sqrt 6 * Real.pi), hc_pos.le, fun z => ?_⟩
      dsimp [f_star]; split_ifs with hz
      · unfold phi0Neg1
        rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity), hz, mul_one]
      · rw [norm_zero]; exact hc_pos.le
    refine ⟨hf_bm, ?_⟩
    unfold rankOneP0
    rw [heLp_phi _ hp0, (lintegral_phi0Neg1_rpow (q := p)).2 hp3,
      ENNReal.top_rpow_of_pos (by positivity)]
    -- Show `∫ w, f_star w * star (phi0Neg1 w) ∂σ ≠ 0` (in fact `= 1 / 3 > 0`!)
    have hinner_pos : 0 < ‖∫ w, f_star w * star (phi0Neg1 w) ∂hartogs2dMeasure‖ₑ := by
      let g_r : ℂ × ℂ → ℝ := fun z => if ‖z.2‖ = 1 then ‖phi0Neg1 z‖ ^ 2 else 0
      have hgr_m : Measurable g_r := Measurable.ite
        (measurableSet_eq_fun measurable_snd.norm measurable_const)
        (measurable_phi0Neg1.norm.pow_const 2) measurable_const
      have hgr_nn : ∀ z, 0 ≤ g_r z := fun z => by dsimp [g_r]; split_ifs <;> positivity
      have hgr_int : Integrable g_r hartogs2dMeasure := by
        refine ⟨hgr_m.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_def]
        calc
          ∫⁻ z, ‖g_r z‖ₑ ∂hartogs2dMeasure
              ≤ ∫⁻ _z, ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ 2) ∂hartogs2dMeasure := by
                refine lintegral_mono fun z => ?_
                rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hgr_nn z)]
                apply ENNReal.ofReal_le_ofReal
                dsimp [g_r]; split_ifs with hz
                · unfold phi0Neg1
                  rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_pos (by positivity), hz, mul_one]
                · positivity
          _ = ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ 2) * hartogs2dMeasure Set.univ := by simp
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
      have hpt : ∀ w, f_star w * star (phi0Neg1 w) = (g_r w : ℂ) := by
        intro w; dsimp [f_star, g_r]; split_ifs with hw
        · change phi0Neg1 w * (starRingEnd ℂ) (phi0Neg1 w) = _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp
      simp_rw [hpt]
      rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hgr_nn),
        ofReal_integral_eq_lintegral_ofReal hgr_int (Filter.Eventually.of_forall hgr_nn),
        lintegral_hartogs2dMeasure hgr_m.ennreal_ofReal]
      have he2_pos : 0 < ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal x.1 * ENNReal.ofReal (g_r (hartogs2dParamE2 x)) := by
        have hcongr2 : ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal x.1 * ENNReal.ofReal (g_r (hartogs2dParamE2 x)) =
            ∫⁻ x in hartogs2dParamCube,
              ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ 2) * ENNReal.ofReal (x.1 ^ (1 : ℝ)) := by
          refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x _ => ?_
          have hz1 : ‖(hartogs2dParamE2 x).2‖ = 1 := norm_exp_ofReal_mul_I x.2.2
          dsimp [g_r]; split_ifs
          rw [norm_phi0Neg1_on_E2 x, Real.rpow_one, mul_comm]
        rw [hcongr2,
          lintegral_hartogs2dParamCube_radial
            (fun r => ENNReal.ofReal ((1 / (Real.sqrt 6 * Real.pi)) ^ 2) * ENNReal.ofReal (r ^ (1 : ℝ)))
            ((measurable_id.pow_const _).ennreal_ofReal.const_mul _),
          lintegral_const_mul _ (show Measurable fun r : ℝ => ENNReal.ofReal (r ^ (1 : ℝ)) from
            (measurable_id.pow_const _).ennreal_ofReal),
          (lintegral_Ioo_zero_one_rpow (α := 1)).1 (by norm_num)]
        positivity
      exact lt_of_lt_of_le he2_pos le_add_self
    exact ENNReal.mul_top hinner_pos.ne'
  -- Clause 3: Unboundedness for `1 ≤ p ≤ 3/2` via `general_radial_orlicz_counterexample` (`J = 3, D = 1`)
  · intro p hp1 hp32 M hM
    have hp0 : 0 < p := by linarith
    -- Use `f_ε(z) = 1_{‖z₁‖ = ‖z₂‖ ∧ ε < ‖z₂‖ < 1} · φ_{0,-1}(z) · ‖z₂‖^{-1}` (`~ r^{-2}` on `E₁`!)
    -- Notice: for `1 ≤ p ≤ 3/2`, `∫_ε^1 r^{-2p + 2} dr ≤ ∫_ε^1 r^{-1} dr = log(1/ε)` (`since 2 - 2p ≥ -1`!),
    -- so `‖f_ε‖_{L^p} ≤ (4π² log(1/ε))^{1/p} ≤ (4π²)^{1/p} (log(1/ε))^{1/p}` (`and for p = 3/2, (log(1/ε))^{2/3}`),
    -- while `⟨f_ε, φ₀⟩ = (4π² / (6π²)) ∫_ε^1 r^{-2} r^2 dr = (2/3) log(1/ε)`, growing as `(log(1/ε))^1`,
    -- and `1/p ≤ 1`? Wait: at `p = 1`, `1/p = 1`! For `p = 1`, take `r^{-5/2}`? NO! Even simpler:
    -- Take `r^{-3/p}`! For EVERY `1 ≤ p ≤ 3/2` and `ε ∈ (0, 1)`:
    -- Let `f_ε(z) = if ‖z.1‖ = ‖z.2‖ ∧ ε < ‖z.2‖ ∧ ‖z.2‖ < 1 then phi0Neg1 z * ‖z.2‖ ^ (1 - 3 / p) else 0`!
    -- CHECK `f_ε` FOR ALL `1 ≤ p ≤ 3/2` AT ONCE!!
    -- On `E₁` (`r ∈ (ε, 1)`):
    -- `‖f_ε‖ = c₀ r^{-1} * r^{1 - 3/p} = c₀ r^{-3/p}`!
    -- So `∫_{E₁} ‖f_ε‖^p r^2 dr = 4π² c₀^p ∫_ε^1 r^{-3 + 2} dr = 4π² c₀^p ∫_ε^1 r^{-1} dr = 4π² c₀^p log(1/ε)`!
    -- HENCE `eLpNorm f_ε p = (4π²)^{1/p} c₀ (log(1/ε))^{1/p}`!
    -- Meanwhile, `f_ε * star φ₀ = c₀^2 r^{-2} * r^{1 - 3/p} = c₀^2 r^{-1 - 3/p}`!
    -- Multiplying by `r^2 dr` gives `c₀^2 r^{1 - 3/p} dr`!
    -- Since `p ≤ 3/2`, `3/p ≥ 2`, so `1 - 3/p ≤ -1`, hence `r^{1 - 3/p} ≥ r^{-1}` on `r ∈ (ε, 1)`?!
    -- WAIT: for `p < 3/2`, `1 - 3/p < -1`, so `r^{1 - 3/p}` grows FASTER than `r^{-1}` (`like ε^{-(3/p - 2)}` vs `(log(1/ε))^{1/p}`!),
    -- AND even simpler: if we just bound `r^{1 - 3/p} ≥ r^{-1}`? No, wait: for `0 < r < 1` and `1 - 3/p ≤ -1`, `r^{1 - 3/p} ≥ r^{-1}` IS TRUE FOR ALL `0 < r < 1` (`since r < 1` and a MORE NEGATIVE exponent makes `r^a` LARGER!!)!
    -- WAIT A SECOND!! CHECK THAT!!
    -- For `0 < r < 1`: if `a ≤ -1`, is `r ^ a ≥ r ^ (-1)`?!
    -- YES!! `0 < r < 1` and `a ≤ -1` implies `r ^ (-1) ≤ r ^ a` (`Real.rpow_le_rpow_of_exponent_ge`)!!
    -- Wait: what about `(log(1/ε))^1` vs `(log(1/ε))^{1/p}` when `p = 1`?!
    -- At `p = 1`, `1/p = 1`, so `log(1/ε)` vs `log(1/ε)` would have the SAME power `1` if we gave away `r^{-2}` to `r^{-1}`, WHEREAS keeping `∫_ε^1 r^{1 - 3} dr = ∫_ε^1 r^{-2} dr = 1/ε - 1` at `p = 1` gives `(1/ε - 1)` vs `log(1/ε)`!
    -- EVEN SIMPLER: use `f_ε(z) = if ‖z.1‖ = ‖z.2‖ ∧ ε < ‖z.2‖ ∧ ‖z.2‖ < 1 then phi0Neg1 z * ‖z.2‖ ^ (-1 : ℝ) else 0`?
    -- Check `r^{-2}` (`‖f_ε‖ = c₀ r^{-2}`):
    -- For `1 ≤ p < 3/2`: `‖f_ε‖^p * r^2 = c₀^p r^{2 - 2p}`, and since `p < 3/2`, `2 - 2p > -1`, so `∫_0^1 r^{2 - 2p} dr = 1 / (3 - 2p) < ∞` IS UNIFORMLY BOUNDED IN `ε`, while `∫_ε^1 r^{-2} * r^{-1} * r^2 dr = ∫_ε^1 r^{-1} dr = log(1/ε) → +∞`!
    -- And at `p = 3/2`: `‖f_ε‖^{3/2} * r^2 = c₀^{3/2} r^{-1}`, so `eLpNorm f_ε (3/2) = C * (log(1/ε))^{2/3}`, while `⟨f_ε, φ₀⟩ = C' * log(1/ε)`, and `log(1/ε) / (log(1/ε))^{2/3} = (log(1/ε))^{1/3} → +∞`!
    -- BOTH `1 ≤ p < 3/2` AND `p = 3/2` USE THE EXACT SAME FUNCTION `f_ε(z) = 1_{E₁ ∩ (ε, 1)} · φ_{0,-1}(z) · ‖z₂‖^{-1}`!!
    set c₀ : ℝ := 1 / (Real.sqrt 6 * Real.pi)
    have hc₀_pos : 0 < c₀ := hc_pos
    have hphi_p_pos : 0 < (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) := by
      have h3p_lo : 0 < 3 - p := by linarith
      have h5p_lo : 0 < 5 - p := by linarith
      rw [(lintegral_phi0Neg1_rpow (q := p)).1 hp1 (by linarith)]
      exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
    have hphi_p_fin : (∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p) < ⊤ := by
      rw [(lintegral_phi0Neg1_rpow (q := p)).1 hp1 (by linarith)]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    set P_norm : ℝ := ((∫⁻ z, ‖phi0Neg1 z‖ₑ ^ p ∂hartogs2dMeasure) ^ (1 / p)).toReal
    have hP_pos : 0 < P_norm := ENNReal.toReal_pos hphi_p_pos.ne' hphi_p_fin.ne
    -- For any `L > 0`, put `ε = exp(-L) ∈ (0, 1)` and define `f_L`
    let mk_f : ℝ → ℂ × ℂ → ℂ := fun L z =>
      if ‖z.1‖ = ‖z.2‖ ∧ Real.exp (-L) < ‖z.2‖ ∧ ‖z.2‖ < 1 then
        phi0Neg1 z * ((‖z.2‖ ^ (-1 : ℝ) : ℝ) : ℂ)
      else 0
    have hmk_props : ∀ {L : ℝ} (hL : 1 ≤ L),
        IsBoundedMeas (mk_f L) ∧
        ‖∫ w, mk_f L w * star (phi0Neg1 w) ∂hartogs2dMeasure‖ₑ = ENNReal.ofReal ((2 / 3 : ℝ) * L) ∧
        eLpNorm (mk_f L) (ENNReal.ofReal p) hartogs2dMeasure =
          ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (1 / p) * c₀ *
            (∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * p)) ^ (1 / p)) := by
      intro L hL
      have hε0 : 0 < Real.exp (-L) := Real.exp_pos _
      have hε1 : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hS : MeasurableSet {z : ℂ × ℂ | ‖z.1‖ = ‖z.2‖ ∧ Real.exp (-L) < ‖z.2‖ ∧ ‖z.2‖ < 1} :=
        (measurableSet_eq_fun measurable_fst.norm measurable_snd.norm).inter
          ((measurableSet_lt measurable_const measurable_snd.norm).inter
            (measurableSet_lt measurable_snd.norm measurable_const))
      have hbm : IsBoundedMeas (mk_f L) := by
        refine ⟨Measurable.ite hS
          (measurable_phi0Neg1.mul (Complex.measurable_ofReal.comp (measurable_snd.norm.pow_const _)))
          measurable_const, c₀ * Real.exp (2 * L), by positivity, fun z => ?_⟩
        dsimp [mk_f]; split_ifs with hz
        · rcases hz with ⟨_, hz_lo, _⟩
          have hz2_pos : 0 < ‖z.2‖ := hε0.trans hz_lo
          unfold phi0Neg1
          rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity), Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos hz2_pos _), Real.rpow_neg_one]
          have hinv : ‖z.2‖⁻¹ ≤ Real.exp L := by
            calc
              ‖z.2‖⁻¹ ≤ (Real.exp (-L))⁻¹ := inv_anti₀ hε0 hz_lo.le
              _ = Real.exp L := by rw [Real.exp_neg, inv_inv]
          calc
            1 / (Real.sqrt 6 * Real.pi * ‖z.2‖) * ‖z.2‖⁻¹
                = c₀ * (‖z.2‖⁻¹ * ‖z.2‖⁻¹) := by dsimp [c₀]; ring
            _ ≤ c₀ * (Real.exp L * Real.exp L) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hinv hinv (inv_nonneg.mpr hz2_pos.le) (Real.exp_pos L).le) hc₀_pos.le
            _ = c₀ * Real.exp (2 * L) := by rw [← Real.exp_add]; congr 2; ring
        · rw [norm_zero]; positivity
      -- Notice `mk_f L` vanishes identically on `hartogs2dParamE2 x` (`since x.1 < 1 = ‖(E2 x).2‖`)!
      have hon_E2 : ∀ x ∈ hartogs2dParamCube, mk_f L (hartogs2dParamE2 x) = 0 := by
        intro x hx
        dsimp [mk_f, hartogs2dParamE2]
        have hn1 : ‖(x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I)‖ = x.1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1,
            norm_exp_ofReal_mul_I, mul_one]
        rw [hn1, norm_exp_ofReal_mul_I]
        split_ifs with h_eq
        · linarith [h_eq.1, hx.1.2]
        · rfl
      -- Evaluate inner product `∫ mk_f L * star phi0Neg1 ∂σ = (2/3) * L`
      have hinner : ‖∫ w, mk_f L w * star (phi0Neg1 w) ∂hartogs2dMeasure‖ₑ =
          ENNReal.ofReal ((2 / 3 : ℝ) * L) := by
        let gr : ℂ × ℂ → ℝ := fun z =>
          if ‖z.1‖ = ‖z.2‖ ∧ Real.exp (-L) < ‖z.2‖ ∧ ‖z.2‖ < 1 then
            ‖phi0Neg1 z‖ ^ 2 * ‖z.2‖ ^ (-1 : ℝ)
          else 0
        have hgr_m : Measurable gr := Measurable.ite hS
          ((measurable_phi0Neg1.norm.pow_const 2).mul (measurable_snd.norm.pow_const _))
          measurable_const
        have hgr_nn : ∀ z, 0 ≤ gr z := fun z => by
          dsimp [gr]; split_ifs with hz
          · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
          · exact le_rfl
        have hpt : ∀ w, mk_f L w * star (phi0Neg1 w) = (gr w : ℂ) := by
          intro w; dsimp [mk_f, gr]; split_ifs with hw
          · calc
              phi0Neg1 w * ((‖w.2‖ ^ (-1 : ℝ) : ℝ) : ℂ) * star (phi0Neg1 w)
                  = (phi0Neg1 w * star (phi0Neg1 w)) * ((‖w.2‖ ^ (-1 : ℝ) : ℝ) : ℂ) := by ring
              _ = ((‖phi0Neg1 w‖ ^ 2 * ‖w.2‖ ^ (-1 : ℝ) : ℝ) : ℂ) := by
                    rw [show star (phi0Neg1 w) = (starRingEnd ℂ) (phi0Neg1 w) from rfl,
                      Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
          · simp
        have hl_gr : ∫⁻ z, ENNReal.ofReal (gr z) ∂hartogs2dMeasure =
            ENNReal.ofReal ((2 / 3 : ℝ) * L) := by
          rw [lintegral_hartogs2dMeasure hgr_m.ennreal_ofReal]
          have he2_z : ∫⁻ x in hartogs2dParamCube,
              ENNReal.ofReal x.1 * ENNReal.ofReal (gr (hartogs2dParamE2 x)) = 0 := by
            refine (setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_).trans
              lintegral_zero
            dsimp [gr, hartogs2dParamE2]
            have hn1 : ‖(x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I)‖ = x.1 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1,
                norm_exp_ofReal_mul_I, mul_one]
            rw [hn1, norm_exp_ofReal_mul_I]
            split_ifs with h_eq
            · linarith [h_eq.1, hx.1.2]
            · simp
          rw [he2_z, add_zero]
          have he1_eq : ∫⁻ x in hartogs2dParamCube,
              ENNReal.ofReal (x.1 ^ 2) * ENNReal.ofReal (gr (hartogs2dParamE1 x)) =
              ∫⁻ x in hartogs2dParamCube,
                (Ioo (Real.exp (-L)) 1).indicator
                  (fun r => ENNReal.ofReal (c₀ ^ 2 * r⁻¹)) x.1 := by
            refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
            have hr0 : 0 < x.1 := hx.1.1
            have hn1 : ‖(hartogs2dParamE1 x).1‖ = x.1 := by
              dsimp [hartogs2dParamE1]
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
                norm_exp_ofReal_mul_I, mul_one]
            have hn2 : ‖(hartogs2dParamE1 x).2‖ = x.1 := by
              dsimp [hartogs2dParamE1]
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
                norm_exp_ofReal_mul_I, mul_one]
            dsimp [gr]
            rw [hn1, hn2]
            by_cases hrx : Real.exp (-L) < x.1
            · have hmem : x.1 ∈ Ioo (Real.exp (-L)) 1 := ⟨hrx, hx.1.2⟩
              have hcond : x.1 = x.1 ∧ Real.exp (-L) < x.1 ∧ x.1 < 1 := ⟨rfl, hrx, hx.1.2⟩
              split_ifs
              rw [indicator_of_mem hmem, norm_phi0Neg1_on_E1 hx,
                ← ENNReal.ofReal_mul (sq_nonneg _)]
              congr 1
              rw [Real.rpow_neg_one]
              dsimp [c₀]; field_simp [hr0.ne']
            · have hmem : x.1 ∉ Ioo (Real.exp (-L)) 1 := fun h => hrx h.1
              split_ifs with hc
              · exact (hrx hc.2.1).elim
              · rw [indicator_of_notMem hmem]; simp
          rw [he1_eq,
            lintegral_hartogs2dParamCube_radial
              (fun r => (Ioo (Real.exp (-L)) 1).indicator (fun s => ENNReal.ofReal (c₀ ^ 2 * s⁻¹)) r)
              (((measurable_id.inv.const_mul _).ennreal_ofReal).indicator measurableSet_Ioo),
            lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            Ioo_inter_Ioo, max_eq_left hε0.le, min_eq_left le_rfl]
          have hint_inv : IntervalIntegrable (fun r : ℝ => c₀ ^ 2 * r⁻¹) volume (Real.exp (-L)) 1 := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le hε1.le]
            intro r hr
            exact (continuousAt_const.mul (continuousAt_inv₀ (hε0.trans_le hr.1).ne')).continuousWithinAt
          have hnn_inv : 0 ≤ᵐ[volume.restrict (Ioc (Real.exp (-L)) 1)] fun r : ℝ => c₀ ^ 2 * r⁻¹ := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            have : 0 < r := hε0.trans hr.1
            positivity
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            ← ofReal_integral_eq_lintegral_ofReal hint_inv.1 hnn_inv,
            ← intervalIntegral.integral_of_le hε1.le,
            intervalIntegral.integral_const_mul,
            integral_inv_of_pos hε0 zero_lt_one,
            one_div, Real.log_inv, Real.log_exp, neg_neg,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [c₀]
          have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
          have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
          calc
            4 * Real.pi ^ 2 * ((1 / (Real.sqrt 6 * Real.pi)) ^ 2 * L)
                = (4 * Real.pi ^ 2 / (Real.sqrt 6 ^ 2 * Real.pi ^ 2)) * L := by ring
            _ = (2 / 3 : ℝ) * L := by rw [hsq6]; field_simp [hpi_ne]; norm_num
        have hgr_int : Integrable gr hartogs2dMeasure := by
          refine ⟨hgr_m.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_def]
          refine (lintegral_congr fun z => ?_).trans_lt (hl_gr.trans_lt ENNReal.ofReal_lt_top)
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hgr_nn z)]
        simp_rw [hpt]
        rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hgr_nn),
          ofReal_integral_eq_lintegral_ofReal hgr_int (Filter.Eventually.of_forall hgr_nn), hl_gr]
      -- Evaluate `eLpNorm (mk_f L) p`
      have heLp : eLpNorm (mk_f L) (ENNReal.ofReal p) hartogs2dMeasure =
          ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (1 / p) * c₀ *
            (∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * p)) ^ (1 / p)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
          hbm.1.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
          lintegral_hartogs2dMeasure (hbm.1.eNorm.pow_const p)]
        have he2_z : ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal x.1 * ‖mk_f L (hartogs2dParamE2 x)‖ₑ ^ p = 0 := by
          refine (setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_).trans
            lintegral_zero
          rw [hon_E2 x hx]; simp [ENNReal.zero_rpow_of_pos hp0]
        rw [he2_z, add_zero]
        have he1_eq : ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal (x.1 ^ 2) * ‖mk_f L (hartogs2dParamE1 x)‖ₑ ^ p =
            ∫⁻ x in hartogs2dParamCube,
              (Ioo (Real.exp (-L)) 1).indicator
                (fun r => ENNReal.ofReal (c₀ ^ p * r ^ (2 - 2 * p))) x.1 := by
          refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
          have hr0 : 0 < x.1 := hx.1.1
          have hn1 : ‖(hartogs2dParamE1 x).1‖ = x.1 := by
            dsimp [hartogs2dParamE1]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              norm_exp_ofReal_mul_I, mul_one]
          have hn2 : ‖(hartogs2dParamE1 x).2‖ = x.1 := by
            dsimp [hartogs2dParamE1]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              norm_exp_ofReal_mul_I, mul_one]
          dsimp [mk_f]
          rw [hn1, hn2]
          by_cases hrx : Real.exp (-L) < x.1
          · have hmem : x.1 ∈ Ioo (Real.exp (-L)) 1 := ⟨hrx, hx.1.2⟩
            have hcond : x.1 = x.1 ∧ Real.exp (-L) < x.1 ∧ x.1 < 1 := ⟨rfl, hrx, hx.1.2⟩
            split_ifs
            rw [indicator_of_mem hmem, ← ofReal_norm, norm_mul,
              norm_phi0Neg1_on_E1 hx, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.rpow_pos_of_pos hr0 _),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
              ← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 1
            have h1 : (c₀ * x.1 ^ (-1 : ℝ) * x.1 ^ (-1 : ℝ)) ^ p = c₀ ^ p * x.1 ^ (-2 * p) := by
              rw [mul_assoc, ← Real.rpow_add hr0, show (-1 : ℝ) + -1 = -2 by ring,
                Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg hr0.le _),
                ← Real.rpow_mul hr0.le]
            change x.1 ^ 2 * (c₀ * x.1 ^ (-1 : ℝ) * x.1 ^ (-1 : ℝ)) ^ p = _
            rw [h1, ← Real.rpow_two,
              show x.1 ^ (2 : ℝ) * (c₀ ^ p * x.1 ^ (-2 * p)) =
                c₀ ^ p * (x.1 ^ (2 : ℝ) * x.1 ^ (-2 * p)) by ring,
              ← Real.rpow_add hr0]
            congr 2; ring
          · have hmem : x.1 ∉ Ioo (Real.exp (-L)) 1 := fun h => hrx h.1
            split_ifs with hc
            · exact (hrx hc.2.1).elim
            · rw [indicator_of_notMem hmem]; simp [ENNReal.zero_rpow_of_pos hp0]
        rw [he1_eq,
          lintegral_hartogs2dParamCube_radial
            (fun r => (Ioo (Real.exp (-L)) 1).indicator
              (fun s => ENNReal.ofReal (c₀ ^ p * s ^ (2 - 2 * p))) r)
            ((((measurable_id.pow_const _).const_mul _).ennreal_ofReal).indicator measurableSet_Ioo),
          lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Ioo_inter_Ioo, max_eq_left hε0.le, min_eq_left le_rfl]
        have hint_rp : IntegrableOn (fun r : ℝ => c₀ ^ p * r ^ (2 - 2 * p)) (Ioo (Real.exp (-L)) 1) := by
          rw [← integrableOn_Icc_iff_integrableOn_Ioo]
          refine ContinuousOn.integrableOn_Icc fun r hr => ?_
          exact (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const
            (Or.inl (hε0.trans_le hr.1).ne'))).continuousWithinAt
        have hnn_rp : 0 ≤ᵐ[volume.restrict (Ioo (Real.exp (-L)) 1)]
            fun r : ℝ => c₀ ^ p * r ^ (2 - 2 * p) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have : 0 ≤ r ^ (2 - 2 * p) := Real.rpow_nonneg (hε0.trans hr.1).le _
          positivity
        have hnn_int : 0 ≤ ∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * p) :=
          setIntegral_nonneg measurableSet_Ioo fun r hr => Real.rpow_nonneg (hε0.trans hr.1).le _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_rp hnn_rp, MeasureTheory.integral_const_mul,
          ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hnn_int,
          ← Real.rpow_mul hc₀_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
        ring
      exact ⟨hbm, hinner, heLp⟩
    -- Now split `p < 3/2` (`integral ≤ 1 / (3 - 2p)`) vs `p = 3/2` (`integral = L`, `L^{2/3}` vs `L`)!
    rcases lt_or_eq_of_le hp32 with hp_lt | rfl
    · -- Subcase `1 ≤ p < 3/2`: `∫_{e^{-L}}^1 r^{2-2p} dr ≤ 1 / (3 - 2p)`!
      set C_rad : ℝ := (4 * Real.pi ^ 2) ^ (1 / p) * c₀ * (1 / (3 - 2 * p)) ^ (1 / p)
      have hCrad_pos : 0 < C_rad := by
        have h32p : 0 < 3 - 2 * p := by linarith
        dsimp [C_rad]; positivity
      set L := max 1 ((3 / (2 * P_norm)) * (M * C_rad + 1))
      have hL1 : 1 ≤ L := le_max_left _ _
      obtain ⟨hbm, hinner, heLp⟩ := hmk_props hL1
      refine ⟨mk_f L, hbm, ?_⟩
      unfold rankOneP0
      rw [heLp_phi _ hp0, hinner, heLp, ← ENNReal.ofReal_toReal hphi_p_fin.ne,
        ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
      have hrad_le : ∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * p) ≤ 1 / (3 - 2 * p) := by
        have hexp_gt : -1 < 2 - 2 * p := by linarith
        have hint01 : IntegrableOn (fun r : ℝ => r ^ (2 - 2 * p)) (Ioo (0 : ℝ) 1) :=
          (integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexp_gt
        calc
          ∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * p)
              ≤ ∫ r in Ioo (0 : ℝ) 1, r ^ (2 - 2 * p) := by
                refine setIntegral_mono_set hint01 ?_ ?_
                · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
                  exact Real.rpow_nonneg hr.1.le _
                · exact Eventually.of_forall fun r hr => ⟨(Real.exp_pos _).trans hr.1, hr.2⟩
          _ = 1 / (3 - 2 * p) := by
                rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
                  ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hexp_gt)]
                have hpos : 0 < 2 - 2 * p + 1 := by linarith
                rw [Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero]
                congr 1; ring
      have hnn_int : 0 ≤ ∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * p) :=
        setIntegral_nonneg measurableSet_Ioo fun r hr =>
          Real.rpow_nonneg ((Real.exp_pos _).trans hr.1).le _
      have hnorm_le : (4 * Real.pi ^ 2) ^ (1 / p) * c₀ *
          (∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * p)) ^ (1 / p) ≤ C_rad := by
        dsimp [C_rad]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hnn_int hrad_le (by positivity)) (by positivity)
      have hL_gt : (3 / (2 * P_norm)) * (M * C_rad + 1) ≤ L := le_max_right _ _
      have hprod_gt : M * C_rad + 1 ≤ (2 / 3 : ℝ) * L * P_norm := by
        have h1 := mul_le_mul_of_nonneg_left hL_gt (show 0 ≤ (2 / 3 : ℝ) * P_norm by positivity)
        have h2 : (2 / 3 : ℝ) * P_norm * ((3 / (2 * P_norm)) * (M * C_rad + 1)) = M * C_rad + 1 := by
          field_simp [hP_pos.ne']
        linarith
      have hMC : M * ((4 * Real.pi ^ 2) ^ (1 / p) * c₀ *
          (∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * p)) ^ (1 / p)) ≤ M * C_rad :=
        mul_le_mul_of_nonneg_left hnorm_le hM
      change M * _ < (2 / 3 : ℝ) * L * P_norm
      linarith
    · -- Subcase `p = 3 / 2`: `∫_{e^{-L}}^1 r^{-1} dr = L`, `L^{2/3}` vs `L` (`L^{1/3}` blowup!)
      set C_rad : ℝ := (4 * Real.pi ^ 2) ^ (1 / (3 / 2 : ℝ)) * c₀
      have hCrad_pos : 0 < C_rad := by dsimp [C_rad]; positivity
      set K_need : ℝ := (3 / (2 * P_norm)) * (M * C_rad + 1)
      have hK_pos : 0 < K_need := by dsimp [K_need]; positivity
      set L : ℝ := max 1 (K_need ^ (3 : ℝ))
      have hL1 : 1 ≤ L := le_max_left _ _
      have hL_pos : 0 < L := by linarith
      obtain ⟨hbm, hinner, heLp⟩ := hmk_props hL1
      refine ⟨mk_f L, hbm, ?_⟩
      unfold rankOneP0
      rw [heLp_phi _ hp0, hinner, heLp, ← ENNReal.ofReal_toReal hphi_p_fin.ne,
        ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
      have hrad_eq : ∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * (3 / 2 : ℝ)) = L := by
        have hcongr : ∫ r in Ioo (Real.exp (-L)) 1, r ^ (2 - 2 * (3 / 2 : ℝ)) =
            ∫ r in Ioo (Real.exp (-L)) 1, r⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
          rw [show (2 : ℝ) - 2 * (3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [hcongr, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (Real.exp_lt_one_iff.mpr (by linarith)).le,
          integral_inv_of_pos (Real.exp_pos _) zero_lt_one,
          one_div, Real.log_inv, Real.log_exp, neg_neg]
      rw [hrad_eq]
      have hL13 : K_need ≤ L ^ (1 / (3 : ℝ)) := by
        calc
          K_need = (K_need ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
            rw [← Real.rpow_mul hK_pos.le]; norm_num
          _ ≤ L ^ (1 / (3 : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by norm_num)
      have hsplit_L : L = L ^ (1 / (3 : ℝ)) * L ^ (1 / (3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hL23_pos : 0 < L ^ (1 / (3 / 2 : ℝ)) := Real.rpow_pos_of_pos hL_pos _
      have hL23_ge1 : 1 ≤ L ^ (1 / (3 / 2 : ℝ)) := Real.one_le_rpow hL1 (by norm_num)
      have hmain : (M * C_rad + 1) * L ^ (1 / (3 / 2 : ℝ)) ≤ (2 / 3 : ℝ) * L * P_norm := by
        have h1 : M * C_rad + 1 ≤ (2 / 3 : ℝ) * P_norm * L ^ (1 / (3 : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left hL13 (show 0 ≤ (2 / 3 : ℝ) * P_norm by positivity)
          have he : (2 / 3 : ℝ) * P_norm * K_need = M * C_rad + 1 := by
            dsimp [K_need]; field_simp [hP_pos.ne']
          linarith
        calc
          (M * C_rad + 1) * L ^ (1 / (3 / 2 : ℝ))
              ≤ ((2 / 3 : ℝ) * P_norm * L ^ (1 / (3 : ℝ))) * L ^ (1 / (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 hL23_pos.le
          _ = (2 / 3 : ℝ) * (L ^ (1 / (3 : ℝ)) * L ^ (1 / (3 / 2 : ℝ))) * P_norm := by ring
          _ = (2 / 3 : ℝ) * L * P_norm := by rw [← hsplit_L]
      change M * (C_rad * L ^ (1 / (3 / 2 : ℝ))) < (2 / 3 : ℝ) * L * P_norm
      nlinarith

/-! ## 4. Exact Lorentz Radial Identity and Critical `β = 1/2` Counterexample `f_V` -/

/-- **Exact Lorentz Radial Substitution Identity on `bℍ` (`eq. (2.11)`):**
For every measurable nonnegative radial profile `g : ℝ → ℝ` on `(0, 1)`:
1. Sublevel measure on `E₁`: `hartogs2dFace1 {z | ‖z.2‖ < r} = ENNReal.ofReal (4 π² r³ / 3)` (`0 ≤ r ≤ 1`).
2. `lintegral` Lorentz identity:
   `∫⁻ t in Ioo 0 (4π²/3), ENNReal.ofReal (g ((3t/(4π²))^{1/3}) · t^{-1/3})
     = ENNReal.ofReal ((4π²)^{2/3} 3^{1/3}) · ∫⁻ r in Ioo 0 1, ENNReal.ofReal (g r · r)`.
3. Bochner `integral` Lorentz identity when `r ↦ g r · r` is integrable on `(0, 1)`. -/
theorem hartogs2d_lorentz_radial_identity {g : ℝ → ℝ} (hg_meas : Measurable g)
    (_hg_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ g r) :
    (∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      hartogs2dFace1 {z : ℂ × ℂ | ‖z.2‖ < r} = ENNReal.ofReal (4 * Real.pi ^ 2 * r ^ 3 / 3)) ∧
    (∫⁻ t in Ioo (0 : ℝ) (4 * Real.pi ^ 2 / 3),
        ENNReal.ofReal (g ((3 * t / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) * t ^ (-1 / 3 : ℝ))) =
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) *
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (g r * r) ∧
    (IntegrableOn (fun r : ℝ => g r * r) (Ioo (0 : ℝ) 1) →
      (∫ t in Ioo (0 : ℝ) (4 * Real.pi ^ 2 / 3),
          g ((3 * t / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) * t ^ (-1 / 3 : ℝ)) =
        (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) *
          ∫ r in Ioo (0 : ℝ) 1, g r * r) := by
  refine ⟨?_, ?_⟩
  · -- Sublevel measure on `E₁`
    intro r hr0 hr1
    unfold hartogs2dFace1 hartogs2dBase1
    have hS : MeasurableSet {z : ℂ × ℂ | ‖z.2‖ < r} :=
      measurableSet_lt measurable_snd.norm measurable_const
    rw [Measure.map_apply continuous_hartogs2dParamE1.measurable hS,
      withDensity_apply _ (continuous_hartogs2dParamE1.measurable hS)]
    have hpre : hartogs2dParamE1 ⁻¹' {z : ℂ × ℂ | ‖z.2‖ < r} ∩ hartogs2dParamCube =
        Ioo (0 : ℝ) r ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi) := by
      ext x; simp only [hartogs2dParamE1, hartogs2dParamCube, mem_inter_iff, mem_preimage,
        mem_prod, mem_Ioo]
      constructor
      · rintro ⟨hlt, ⟨hx0, _⟩, hθ⟩
        change ‖(x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I)‖ < r at hlt
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
          norm_exp_ofReal_mul_I, mul_one] at hlt
        exact ⟨⟨hx0, hlt⟩, hθ⟩
      · rintro ⟨⟨hx0, hlt⟩, hθ⟩
        refine ⟨?_, ⟨⟨hx0, hlt.trans_le hr1⟩, hθ⟩⟩
        change ‖(x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I)‖ < r
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
          norm_exp_ofReal_mul_I, mul_one]
        exact hlt
    rw [Measure.restrict_restrict (continuous_hartogs2dParamE1.measurable hS), hpre]
    have hprod1 : (volume : Measure (ℝ × ℝ × ℝ)).restrict
        (Ioo (0 : ℝ) r ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)) =
        (volume.restrict (Ioo (0 : ℝ) r)).prod
          (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)) := by
      rw [Measure.prod_restrict]; rfl
    rw [hprod1, lintegral_prod (fun x : ℝ × ℝ × ℝ => ENNReal.ofReal (x.1 ^ 2))
      ((measurable_fst.pow_const 2).ennreal_ofReal).aemeasurable]
    have htorus : (volume : Measure (ℝ × ℝ)) (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi) =
        ENNReal.ofReal (4 * Real.pi ^ 2) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter, htorus]
    rw [lintegral_mul_const _ (show Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) from
        (measurable_id.pow_const 2).ennreal_ofReal),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 r :=
      (continuous_pow 2).intervalIntegrable 0 r
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) r)] fun s : ℝ => s ^ 2 :=
      Filter.Eventually.of_forall fun s => sq_nonneg s
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
      ← intervalIntegral.integral_of_le hr0, integral_pow]
    have hpow_eq : (r ^ (2 + 1) - (0 : ℝ) ^ (2 + 1)) / ((2 : ℕ) + 1 : ℝ) = r ^ 3 / 3 := by
      norm_num
    rw [hpow_eq, ← ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ 3 / 3)]
    congr 1; ring
  · -- Change of variables `t = φ(r) = (4 π² / 3) * r³` on `r ∈ Ioo 0 1`
    let φ : ℝ → ℝ := fun r => (4 * Real.pi ^ 2 / 3) * r ^ 3
    let φ' : ℝ → ℝ := fun r => 4 * Real.pi ^ 2 * r ^ 2
    have hc_pos : 0 < 4 * Real.pi ^ 2 / 3 := by positivity
    have hφ_img : φ '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (4 * Real.pi ^ 2 / 3) := by
      ext t; simp only [φ, mem_image, mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        refine ⟨by positivity, ?_⟩
        have hr3 : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
        nlinarith
      · rintro ⟨ht0, ht_hi⟩
        set r := (3 * t / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)
        have hbase_pos : 0 < 3 * t / (4 * Real.pi ^ 2) := by positivity
        have hbase_lt1 : 3 * t / (4 * Real.pi ^ 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        refine ⟨r, ⟨Real.rpow_pos_of_pos hbase_pos _, Real.rpow_lt_one hbase_pos.le hbase_lt1 (by norm_num)⟩, ?_⟩
        dsimp [r]
        rw [← Real.rpow_natCast ((3 * t / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul hbase_pos.le,
          show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
        field_simp [Real.pi_ne_zero]
    have hφ_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' r) (Ioo 0 1) r := by
      intro r _
      have hd : HasDerivAt φ (φ' r) r := by
        dsimp [φ, φ']
        convert ((hasDerivAt_pow 3 r).const_mul (4 * Real.pi ^ 2 / 3)) using 1
        ring
      exact hd.hasDerivWithinAt
    have hφ_inj : InjOn φ (Ioo (0 : ℝ) 1) := by
      intro r₁ hr₁ r₂ hr₂ heq
      dsimp [φ] at heq
      have hp3 : r₁ ^ 3 = r₂ ^ 3 := mul_left_cancel₀ hc_pos.ne' heq
      have h1 : (r₁ ^ 3) ^ (1 / 3 : ℝ) = (r₂ ^ 3) ^ (1 / 3 : ℝ) := by rw [hp3]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr₁.1.le,
        ← Real.rpow_mul hr₂.1.le] at h1
      norm_num at h1
      exact h1
    have hpt_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
        |φ' r| * (g ((3 * φ r / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) * (φ r) ^ (-1 / 3 : ℝ)) =
          (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * (g r * r) := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have habs : |φ' r| = 4 * Real.pi ^ 2 * r ^ 2 := by
        dsimp [φ']; exact abs_of_pos (by positivity)
      have hinv_φ : (3 * φ r / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ) = r := by
        dsimp [φ]
        have h1 : 3 * (4 * Real.pi ^ 2 / 3 * r ^ 3) / (4 * Real.pi ^ 2) = r ^ (3 : ℝ) := by
          rw [← Real.rpow_natCast r 3]
          field_simp [Real.pi_ne_zero]
          norm_num
        rw [h1, ← Real.rpow_mul hr0.le]; norm_num
      have hpow_φ : 4 * Real.pi ^ 2 * r ^ 2 * (φ r) ^ (-1 / 3 : ℝ) =
          (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * r := by
        dsimp [φ]
        rw [Real.mul_rpow hc_pos.le (pow_nonneg hr0.le 3),
          ← Real.rpow_natCast r 3, ← Real.rpow_mul hr0.le,
          show (3 : ℕ) * (-1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        have h4pi : 4 * Real.pi ^ 2 * (4 * Real.pi ^ 2 / 3) ^ (-1 / 3 : ℝ) =
            (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            show -(-1 / 3 : ℝ) = 1 / 3 by ring]
          calc
            4 * Real.pi ^ 2 * ((4 * Real.pi ^ 2) ^ (-1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ))
                = ((4 * Real.pi ^ 2) ^ (1 : ℝ) * (4 * Real.pi ^ 2) ^ (-1 / 3 : ℝ)) *
                    (3 : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]; ring
            _ = (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) := by
                  rw [← Real.rpow_add (by positivity)]; norm_num
        calc
          4 * Real.pi ^ 2 * r ^ 2 * ((4 * Real.pi ^ 2 / 3) ^ (-1 / 3 : ℝ) * r⁻¹)
              = (4 * Real.pi ^ 2 * (4 * Real.pi ^ 2 / 3) ^ (-1 / 3 : ℝ)) * (r ^ 2 * r⁻¹) := by ring
          _ = (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * r := by
                rw [h4pi]; congr 1; field_simp [hr0.ne']
      rw [habs, hinv_φ]
      calc
        4 * Real.pi ^ 2 * r ^ 2 * (g r * (φ r) ^ (-1 / 3 : ℝ))
            = (4 * Real.pi ^ 2 * r ^ 2 * (φ r) ^ (-1 / 3 : ℝ)) * g r := by ring
        _ = (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * r * g r := by rw [hpow_φ]
        _ = (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * (g r * r) := by ring
    have hl_id : (∫⁻ t in Ioo (0 : ℝ) (4 * Real.pi ^ 2 / 3),
        ENNReal.ofReal (g ((3 * t / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) * t ^ (-1 / 3 : ℝ))) =
        ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) *
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (g r * r) := by
      rw [← hφ_img, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        measurableSet_Ioo hφ_deriv hφ_inj]
      rw [← lintegral_const_mul _ (show Measurable fun r : ℝ => ENNReal.ofReal (g r * r) from
        (hg_meas.mul measurable_id).ennreal_ofReal)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [← ENNReal.ofReal_mul (abs_nonneg _), hpt_eq r hr,
        ENNReal.ofReal_mul (by positivity)]
    refine ⟨hl_id, fun hint_gr => ?_⟩
    rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hφ_deriv hφ_inj]
    have hcongr_b : (∫ r in Ioo (0 : ℝ) 1,
        |φ' r| • (g ((3 * φ r / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) * (φ r) ^ (-1 / 3 : ℝ))) =
        ∫ r in Ioo (0 : ℝ) 1,
          (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * (g r * r) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simpa [smul_eq_mul] using hpt_eq r hr
    rw [hcongr_b, MeasureTheory.integral_const_mul]

/-- Radial profile `g_V(r) = 1_{0 < r < 1 ∧ 0 < v < V} · r^{-2} (1 + u)^{-1} (1 + v)^{-3/4}`
of the critical `β = 1 / 2` counterexample (`eq. (2.12)`). -/
def hartogs2dRadialWitness (V : ℝ) (r : ℝ) : ℝ :=
  let u := Real.log (1 / r)
  let v := Real.log (1 + u)
  if 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V then
    r ^ (-2 : ℝ) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-3 / 4 : ℝ)
  else 0

/-- Explicit critical `β = 1 / 2` counterexample `f_V` (`eq. (2.12)`) on `bℍ ⊂ ℂ × ℂ`. -/
def hartogs2dOrliczWitness (V : ℝ) (z : ℂ × ℂ) : ℂ :=
  let u := Real.log (1 / ‖z.2‖)
  let v := Real.log (1 + u)
  if ‖z.1‖ = ‖z.2‖ ∧ 0 < ‖z.2‖ ∧ ‖z.2‖ < 1 ∧ 0 < v ∧ v < V then
    (star z.2 / (‖z.2‖ : ℂ)) * ((‖z.2‖ ^ (-2 : ℝ) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)
  else 0

theorem measurable_hartogs2dRadialWitness (V : ℝ) : Measurable (hartogs2dRadialWitness V) := by
  unfold hartogs2dRadialWitness
  have hu_m : Measurable fun r : ℝ => Real.log (1 / r) :=
    Real.measurable_log.comp (measurable_const.div measurable_id)
  have hv_m : Measurable fun r : ℝ => Real.log (1 + Real.log (1 / r)) :=
    Real.measurable_log.comp (measurable_const.add hu_m)
  have hS1 : MeasurableSet {r : ℝ | (0 : ℝ) < r} := measurableSet_lt measurable_const measurable_id
  have hS2 : MeasurableSet {r : ℝ | r < (1 : ℝ)} := measurableSet_lt measurable_id measurable_const
  have hS3 : MeasurableSet {r : ℝ | (0 : ℝ) < Real.log (1 + Real.log (1 / r))} :=
    measurableSet_lt measurable_const hv_m
  have hS4 : MeasurableSet {r : ℝ | Real.log (1 + Real.log (1 / r)) < V} :=
    measurableSet_lt hv_m measurable_const
  have hS : MeasurableSet {r : ℝ | 0 < r ∧ r < 1 ∧
      0 < Real.log (1 + Real.log (1 / r)) ∧ Real.log (1 + Real.log (1 / r)) < V} :=
    hS1.inter (hS2.inter (hS3.inter hS4))
  exact Measurable.ite hS
    (((measurable_id.pow_const _).mul ((measurable_const.add hu_m).pow_const _)).mul
      ((measurable_const.add hv_m).pow_const _))
    measurable_const

theorem hartogs2dOrliczWitness_eq_radial (V : ℝ) (z : ℂ × ℂ) :
    hartogs2dOrliczWitness V z =
      if ‖z.1‖ = ‖z.2‖ then (star z.2 / (‖z.2‖ : ℂ)) * (hartogs2dRadialWitness V ‖z.2‖ : ℂ) else 0 := by
  unfold hartogs2dOrliczWitness hartogs2dRadialWitness
  by_cases heq : ‖z.1‖ = ‖z.2‖
  · simp only [heq, true_and]
    split_ifs <;> simp
  · simp [heq]

/-- **Unconditional Counterexample `f_V` (`eq. (2.12)`) at `β = 1 / 2` (and ALL `0 ≤ β ≤ 1 / 2`):**
For every `V > 1` and `0 ≤ β ≤ 1 / 2`:
1. `f_V` is bounded and measurable on `bℍ` (`IsBoundedMeas (hartogs2dOrliczWitness V)`),
2. Uniform Orlicz modular bound `≤ 32 π² √3` for all `V > 1` and `0 ≤ β ≤ 1 / 2`:
   `∫⁻ z, ENNReal.ofReal (‖f_V z‖^{3/2} (1 + log⁺ ‖f_V z‖)^β) ∂σ ≤ ENNReal.ofReal (32 π² √3)`,
3. Exact radial `(0, -1)` integral `4 ((1 + V)^{1/4} - 1)` and exact inner product
   `‖∫ z, f_V z · conj(φ_{0,-1} z) ∂σ‖ = (16 π / √6) ((1 + V)^{1/4} - 1) → +∞`,
4. Simultaneous unboundedness of `rankOneP0 f_V` as `V → +∞` in `L^{3/2}(bℍ)`, weak `L^{3/2, ∞}(bℍ)`,
   `L¹(bℍ)`, and weak `L^{1, ∞}(bℍ)`! -/
theorem hartogs2d_orlicz_counterexample_fV :
    (∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ 1 / 2 →
      IsBoundedMeas (hartogs2dOrliczWitness V) ∧
      (∫⁻ z, ENNReal.ofReal (‖hartogs2dOrliczWitness V z‖ ^ (3 / 2 : ℝ) *
          (1 + Real.posLog ‖hartogs2dOrliczWitness V z‖) ^ β) ∂hartogs2dMeasure) ≤
        ENNReal.ofReal (32 * Real.pi ^ 2 * Real.sqrt 3) ∧
      ‖∫ z, hartogs2dOrliczWitness V z * star (phi0Neg1 z) ∂hartogs2dMeasure‖ =
        (16 * Real.pi / Real.sqrt 6) * ((1 + V) ^ (1 / 4 : ℝ) - 1)) ∧
    (∀ M > (0 : ℝ), ∃ V > (1 : ℝ),
      let f_V := hartogs2dOrliczWitness V
      let Sf_V := rankOneP0 f_V
      (∃ t > (0 : ℝ),
        ENNReal.ofReal M < ENNReal.ofReal t * hartogs2dMeasure {z | t < ‖Sf_V z‖} ∧
        ENNReal.ofReal M < ENNReal.ofReal (t ^ (3 / 2 : ℝ)) * hartogs2dMeasure {z | t < ‖Sf_V z‖}) ∧
      ENNReal.ofReal M < eLpNorm Sf_V 1 hartogs2dMeasure ∧
      ENNReal.ofReal M < eLpNorm Sf_V (ENNReal.ofReal (3 / 2 : ℝ)) hartogs2dMeasure) := by
  have hrad_inst : ∀ {V β : ℝ}, 0 < V → 0 ≤ β → β ≤ 1 / 2 →
      (∃ B > (0 : ℝ), ∀ r : ℝ, 0 ≤ hartogs2dRadialWitness V r ∧ hartogs2dRadialWitness V r ≤ B) ∧
        (∫ r in Ioo (0 : ℝ) 1, hartogs2dRadialWitness V r * r) = 4 * ((1 + V) ^ (1 / 4 : ℝ) - 1) ∧
        (∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((hartogs2dRadialWitness V r) ^ (3 / 2 : ℝ) *
            (1 + Real.posLog (hartogs2dRadialWitness V r)) ^ β * r ^ 2)) ≤
          ENNReal.ofReal (8 * Real.sqrt 3) := by
    intro V β hV hβ0 hβ12
    have hgen := general_radial_orlicz_counterexample (J := 3) (D := 1) (α := 3 / 4)
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) hV hβ0
      (by simpa [show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num] using hβ12)
    have hg_pt : ∀ r : ℝ,
        (let u := Real.log (1 / r); let v := Real.log (1 + u);
          if 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V then
            r ^ (-((3 : ℝ) - 1)) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-(3 / 4 : ℝ))
          else 0) = hartogs2dRadialWitness V r := by
      intro r; unfold hartogs2dRadialWitness
      dsimp only
      congr 1
      rw [show -((3 : ℝ) - 1) = -2 by norm_num, show -(3 / 4 : ℝ) = -3 / 4 by norm_num]
    rcases hgen with ⟨⟨B, hB0, hB_pt⟩, hpair, hmod⟩
    refine ⟨⟨B, hB0, fun r => by simpa only [hg_pt r] using hB_pt r⟩, ?_, ?_⟩
    · have hp_congr : (∫ r in Ioo (0 : ℝ) 1,
          hartogs2dRadialWitness V r * r) =
          ∫ r in Ioo (0 : ℝ) 1,
            (let u := Real.log (1 / r); let v := Real.log (1 + u);
              if 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V then
                r ^ (-((3 : ℝ) - 1)) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-(3 / 4 : ℝ))
              else 0) * r ^ (-1 : ℝ) * r ^ ((3 : ℝ) - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hr0 : 0 < r := hr.1
        rw [hg_pt r, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two, Real.rpow_neg_one]
        field_simp [hr0.ne']
      rw [hp_congr, hpair]
      norm_num; ring
    · have hm_congr : (∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((hartogs2dRadialWitness V r) ^ (3 / 2 : ℝ) *
            (1 + Real.posLog (hartogs2dRadialWitness V r)) ^ β * r ^ 2)) =
          ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal
              ((let u := Real.log (1 / r); let v := Real.log (1 + u);
                if 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V then
                  r ^ (-((3 : ℝ) - 1)) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-(3 / 4 : ℝ))
                else 0) ^ ((3 : ℝ) / (3 - 1)) *
                (1 + Real.posLog
                  (let u := Real.log (1 / r); let v := Real.log (1 + u);
                    if 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V then
                      r ^ (-((3 : ℝ) - 1)) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-(3 / 4 : ℝ))
                    else 0)) ^ β * r ^ ((3 : ℝ) - 1)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
        rw [hg_pt r, show (3 : ℝ) / (3 - 1) = 3 / 2 by norm_num,
          show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
      rw [hm_congr]
      refine hmod.trans_eq ?_
      congr 1
      have hsqrt3 : (1 + ((3 : ℝ) - 1)) ^ ((1 : ℝ) / (3 - 1)) = Real.sqrt 3 := by
        rw [show (1 : ℝ) + (3 - 1) = 3 by norm_num, show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num,
          Real.sqrt_eq_rpow]
      rw [hsqrt3]
      norm_num; ring
  have hClause1 : ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ 1 / 2 →
      IsBoundedMeas (hartogs2dOrliczWitness V) ∧
      (∫⁻ z, ENNReal.ofReal (‖hartogs2dOrliczWitness V z‖ ^ (3 / 2 : ℝ) *
          (1 + Real.posLog ‖hartogs2dOrliczWitness V z‖) ^ β) ∂hartogs2dMeasure) ≤
        ENNReal.ofReal (32 * Real.pi ^ 2 * Real.sqrt 3) ∧
      ‖∫ z, hartogs2dOrliczWitness V z * star (phi0Neg1 z) ∂hartogs2dMeasure‖ =
        (16 * Real.pi / Real.sqrt 6) * ((1 + V) ^ (1 / 4 : ℝ) - 1) := by
    intro V β hV hβ0 hβ12
    have hV0 : 0 < V := zero_lt_one.trans hV
    obtain ⟨⟨B, hB0, hg_B⟩, hpair_g, hmod_g⟩ := hrad_inst hV0 hβ0 hβ12
    have hgV_meas : Measurable (hartogs2dRadialWitness V) := measurable_hartogs2dRadialWitness V
    have hfV_norm : ∀ z : ℂ × ℂ,
        ‖hartogs2dOrliczWitness V z‖ =
          if ‖z.1‖ = ‖z.2‖ then hartogs2dRadialWitness V ‖z.2‖ else 0 := by
      intro z
      rw [hartogs2dOrliczWitness_eq_radial]
      split_ifs with heq
      · by_cases hz0 : z.2 = 0
        · have hg0 : hartogs2dRadialWitness V 0 = 0 := by
            unfold hartogs2dRadialWitness; simp
          simp [hz0, hg0]
        · have hnz : 0 < ‖z.2‖ := norm_pos_iff.mpr hz0
          rw [norm_mul, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hnz, div_self hnz.ne', one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (hg_B ‖z.2‖).1]
      · simp
    have hfV_bm : IsBoundedMeas (hartogs2dOrliczWitness V) := by
      have hm_eq : Measurable (hartogs2dOrliczWitness V) := by
        have hcongr : hartogs2dOrliczWitness V = fun z : ℂ × ℂ =>
            if ‖z.1‖ = ‖z.2‖ then
              (star z.2 / (‖z.2‖ : ℂ)) * (hartogs2dRadialWitness V ‖z.2‖ : ℂ)
            else 0 := funext (hartogs2dOrliczWitness_eq_radial V)
        rw [hcongr]
        exact Measurable.ite (measurableSet_eq_fun measurable_fst.norm measurable_snd.norm)
          (((continuous_star.measurable.comp measurable_snd).div
            (Complex.measurable_ofReal.comp measurable_snd.norm)).mul
            (Complex.measurable_ofReal.comp (hgV_meas.comp measurable_snd.norm)))
          measurable_const
      refine ⟨hm_eq, B, hB0.le, fun z => ?_⟩
      rw [hfV_norm z]; split_ifs
      · exact (hg_B ‖z.2‖).2
      · exact hB0.le
    have hmod_fV : (∫⁻ z, ENNReal.ofReal (‖hartogs2dOrliczWitness V z‖ ^ (3 / 2 : ℝ) *
        (1 + Real.posLog ‖hartogs2dOrliczWitness V z‖) ^ β) ∂hartogs2dMeasure) ≤
        ENNReal.ofReal (32 * Real.pi ^ 2 * Real.sqrt 3) := by
      have hm_int : Measurable fun z : ℂ × ℂ => ENNReal.ofReal
          (‖hartogs2dOrliczWitness V z‖ ^ (3 / 2 : ℝ) *
            (1 + Real.posLog ‖hartogs2dOrliczWitness V z‖) ^ β) :=
        ((hfV_bm.1.norm.pow_const _).mul
          ((measurable_const.add (measurable_posLog'.comp hfV_bm.1.norm)).pow_const _)).ennreal_ofReal
      rw [lintegral_hartogs2dMeasure hm_int]
      have he2_z : ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal x.1 *
            ENNReal.ofReal (‖hartogs2dOrliczWitness V (hartogs2dParamE2 x)‖ ^ (3 / 2 : ℝ) *
              (1 + Real.posLog ‖hartogs2dOrliczWitness V (hartogs2dParamE2 x)‖) ^ β) = 0 := by
        refine (setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_).trans
          lintegral_zero
        have hneq : ‖(hartogs2dParamE2 x).1‖ ≠ ‖(hartogs2dParamE2 x).2‖ := by
          dsimp [hartogs2dParamE2]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1,
            norm_exp_ofReal_mul_I, mul_one, norm_exp_ofReal_mul_I]
          exact hx.1.2.ne
        rw [hfV_norm]; split_ifs with hc
        · exact (hneq hc).elim
        · rw [Real.zero_rpow (by norm_num), zero_mul, ENNReal.ofReal_zero, mul_zero]
      rw [he2_z, add_zero]
      have he1_eq : ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal (x.1 ^ 2) *
            ENNReal.ofReal (‖hartogs2dOrliczWitness V (hartogs2dParamE1 x)‖ ^ (3 / 2 : ℝ) *
              (1 + Real.posLog ‖hartogs2dOrliczWitness V (hartogs2dParamE1 x)‖) ^ β) =
          ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal ((hartogs2dRadialWitness V x.1) ^ (3 / 2 : ℝ) *
              (1 + Real.posLog (hartogs2dRadialWitness V x.1)) ^ β * x.1 ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
        have hn1 : ‖(hartogs2dParamE1 x).1‖ = x.1 := by
          dsimp [hartogs2dParamE1]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1,
            norm_exp_ofReal_mul_I, mul_one]
        have hn2 : ‖(hartogs2dParamE1 x).2‖ = x.1 := by
          dsimp [hartogs2dParamE1]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1,
            norm_exp_ofReal_mul_I, mul_one]
        rw [hfV_norm, hn1, hn2]; simp only [↓reduceIte]
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
      rw [he1_eq,
        lintegral_hartogs2dParamCube_radial
          (fun r => ENNReal.ofReal ((hartogs2dRadialWitness V r) ^ (3 / 2 : ℝ) *
            (1 + Real.posLog (hartogs2dRadialWitness V r)) ^ β * r ^ 2))
          (((hgV_meas.pow_const _).mul
            ((measurable_const.add (measurable_posLog'.comp hgV_meas)).pow_const _)).mul
              (measurable_id.pow_const 2)).ennreal_ofReal]
      calc
        ENNReal.ofReal (4 * Real.pi ^ 2) *
            ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((hartogs2dRadialWitness V r) ^ (3 / 2 : ℝ) *
                (1 + Real.posLog (hartogs2dRadialWitness V r)) ^ β * r ^ 2)
            ≤ ENNReal.ofReal (4 * Real.pi ^ 2) * ENNReal.ofReal (8 * Real.sqrt 3) :=
              mul_le_mul_of_nonneg_left hmod_g zero_le
        _ = ENNReal.ofReal (32 * Real.pi ^ 2 * Real.sqrt 3) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hinner_fV : ‖∫ z, hartogs2dOrliczWitness V z * star (phi0Neg1 z) ∂hartogs2dMeasure‖ =
        (16 * Real.pi / Real.sqrt 6) * ((1 + V) ^ (1 / 4 : ℝ) - 1) := by
      let gr : ℂ × ℂ → ℝ := fun z =>
        if ‖z.1‖ = ‖z.2‖ then hartogs2dRadialWitness V ‖z.2‖ * (1 / (Real.sqrt 6 * Real.pi * ‖z.2‖)) else 0
      have hgr_m : Measurable gr := Measurable.ite
        (measurableSet_eq_fun measurable_fst.norm measurable_snd.norm)
        ((hgV_meas.comp measurable_snd.norm).mul
          (measurable_const.div (measurable_const.mul measurable_snd.norm)))
        measurable_const
      have hgr_nn : ∀ z, 0 ≤ gr z := fun z => by
        dsimp [gr]; split_ifs with hz
        · exact mul_nonneg (hg_B ‖z.2‖).1
            (div_nonneg zero_le_one (mul_nonneg (by positivity) (norm_nonneg _)))
        · exact le_rfl
      have hpt : ∀ z, hartogs2dOrliczWitness V z * star (phi0Neg1 z) = (gr z : ℂ) := by
        intro z
        rw [hartogs2dOrliczWitness_eq_radial]
        unfold phi0Neg1; dsimp [gr]
        split_ifs with heq
        · by_cases hz2 : z.2 = 0
          · have hg0 : hartogs2dRadialWitness V 0 = 0 := by unfold hartogs2dRadialWitness; simp
            simp [hz2, hg0]
          · have hsz_ne : (starRingEnd ℂ) z.2 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz2
            have hstar_z2 : (star z.2 / (‖z.2‖ : ℂ)) *
                star (1 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * z.2)) =
                ((1 / (Real.sqrt 6 * Real.pi * ‖z.2‖) : ℝ) : ℂ) := by
              change ((starRingEnd ℂ) z.2 / (‖z.2‖ : ℂ)) *
                (starRingEnd ℂ) (1 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * z.2)) = _
              rw [map_div₀, map_one, map_mul, Complex.conj_ofReal]
              have hss : (starRingEnd ℂ) z.2 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) z.2) =
                  1 / ((Real.sqrt 6 * Real.pi : ℝ) : ℂ) := by
                field_simp [hsz_ne, Real.pi_ne_zero,
                  (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
              calc
                ((starRingEnd ℂ) z.2 / (‖z.2‖ : ℂ)) *
                    (1 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) z.2))
                    = (1 / (‖z.2‖ : ℂ)) *
                        ((starRingEnd ℂ) z.2 /
                          (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) z.2)) := by ring
                _ = (1 / (‖z.2‖ : ℂ)) * (1 / ((Real.sqrt 6 * Real.pi : ℝ) : ℂ)) := by rw [hss]
                _ = ((1 / (Real.sqrt 6 * Real.pi * ‖z.2‖) : ℝ) : ℂ) := by push_cast; ring
            calc
              (star z.2 / (‖z.2‖ : ℂ)) * (hartogs2dRadialWitness V ‖z.2‖ : ℂ) *
                  star (1 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * z.2))
                  = (hartogs2dRadialWitness V ‖z.2‖ : ℂ) *
                      ((star z.2 / (‖z.2‖ : ℂ)) *
                        star (1 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * z.2))) := by ring
              _ = _ := by rw [hstar_z2]; push_cast; ring
        · simp
      have hl_gr : ∫⁻ z, ENNReal.ofReal (gr z) ∂hartogs2dMeasure =
          ENNReal.ofReal ((16 * Real.pi / Real.sqrt 6) * ((1 + V) ^ (1 / 4 : ℝ) - 1)) := by
        rw [lintegral_hartogs2dMeasure hgr_m.ennreal_ofReal]
        have he2_z : ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal x.1 * ENNReal.ofReal (gr (hartogs2dParamE2 x)) = 0 := by
          refine (setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_).trans
            lintegral_zero
          have hneq : ‖(hartogs2dParamE2 x).1‖ ≠ ‖(hartogs2dParamE2 x).2‖ := by
            dsimp [hartogs2dParamE2]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1,
              norm_exp_ofReal_mul_I, mul_one, norm_exp_ofReal_mul_I]
            exact hx.1.2.ne
          dsimp [gr]; split_ifs with hc
          · exact (hneq hc).elim
          · rw [ENNReal.ofReal_zero, mul_zero]
        rw [he2_z, add_zero]
        have he1_eq : ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal (x.1 ^ 2) * ENNReal.ofReal (gr (hartogs2dParamE1 x)) =
            ∫⁻ x in hartogs2dParamCube,
              ENNReal.ofReal (1 / (Real.sqrt 6 * Real.pi)) *
                ENNReal.ofReal (hartogs2dRadialWitness V x.1 * x.1) := by
          refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
          have hr0 : 0 < x.1 := hx.1.1
          have hn1 : ‖(hartogs2dParamE1 x).1‖ = x.1 := by
            dsimp [hartogs2dParamE1]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              norm_exp_ofReal_mul_I, mul_one]
          have hn2 : ‖(hartogs2dParamE1 x).2‖ = x.1 := by
            dsimp [hartogs2dParamE1]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              norm_exp_ofReal_mul_I, mul_one]
          dsimp [gr]; rw [hn1, hn2]; simp only [↓reduceIte]
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [hr0.ne', Real.pi_ne_zero,
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
        rw [he1_eq,
          lintegral_hartogs2dParamCube_radial
            (fun r => ENNReal.ofReal (1 / (Real.sqrt 6 * Real.pi)) *
              ENNReal.ofReal (hartogs2dRadialWitness V r * r))
            (((hgV_meas.mul measurable_id).ennreal_ofReal).const_mul _),
          lintegral_const_mul _ (show Measurable fun r : ℝ =>
              ENNReal.ofReal (hartogs2dRadialWitness V r * r) from
            (hgV_meas.mul measurable_id).ennreal_ofReal)]
        have hint_gr1 : IntegrableOn (fun r : ℝ => hartogs2dRadialWitness V r * r) (Ioo (0 : ℝ) 1) := by
          refine (integrableOn_const (C := B) (hs := by simp)).mono'
            (hgV_meas.mul measurable_id).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_B r).1 hr.1.le)]
          calc hartogs2dRadialWitness V r * r ≤ B * 1 := mul_le_mul (hg_B r).2 hr.2.le hr.1.le hB0.le
            _ = B := mul_one B
        have hnn_gr1 : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            fun r : ℝ => hartogs2dRadialWitness V r * r := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact mul_nonneg (hg_B r).1 hr.1.le
        rw [← ofReal_integral_eq_lintegral_ofReal hint_gr1 hnn_gr1, hpair_g]
        have hv14 : 0 ≤ (1 + V) ^ (1 / 4 : ℝ) - 1 := by
          have : 1 ≤ (1 + V) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          linarith
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']; ring
      have hgr_int : Integrable gr hartogs2dMeasure := by
        refine ⟨hgr_m.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_def]
        refine (lintegral_congr fun z => ?_).trans_lt (hl_gr.trans_lt ENNReal.ofReal_lt_top)
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hgr_nn z)]
      simp_rw [hpt]
      have hv14 : 0 ≤ (1 + V) ^ (1 / 4 : ℝ) - 1 := by
        have : 1 ≤ (1 + V) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      have hreal_int : ∫ z, gr z ∂hartogs2dMeasure =
          (16 * Real.pi / Real.sqrt 6) * ((1 + V) ^ (1 / 4 : ℝ) - 1) := by
        have h := ofReal_integral_eq_lintegral_ofReal hgr_int (Filter.Eventually.of_forall hgr_nn)
        rw [hl_gr] at h
        exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hgr_nn) (by positivity)).mp h
      rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg hgr_nn), hreal_int]
    exact ⟨hfV_bm, hmod_fV, hinner_fV⟩
  refine ⟨hClause1, ?_⟩
  -- Clause 2: Simultaneous divergence of `rankOneP0 f_V` in `L^{1, ∞}`, `L^{3/2, ∞}`, `L^1`, and `L^{3/2}`!
  intro M hM
  set m_tot : ℝ := 10 * Real.pi ^ 2 / 3
  have hmtot_pos : 0 < m_tot := by dsimp [m_tot]; positivity
  set t_target : ℝ := max 1 (max ((M + 1) / m_tot + 1) ((M + 1) / m_tot ^ (2 / 3 : ℝ) + 1))
  have ht_ge1 : 1 ≤ t_target := le_max_left _ _
  have ht_pos : 0 < t_target := by linarith
  set W : ℝ := (3 / 4 : ℝ) * t_target + 1
  have hW_gt1 : 1 < W := by dsimp [W]; linarith
  set V : ℝ := W ^ (4 : ℝ)
  have hV_gt1 : 1 < V := by
    dsimp [V]
    calc (1 : ℝ) = 1 ^ (4 : ℝ) := by norm_num
      _ < W ^ (4 : ℝ) := Real.rpow_lt_rpow zero_le_one hW_gt1 (by norm_num)
  refine ⟨V, hV_gt1, ?_⟩
  dsimp only
  obtain ⟨_, _, hinner_V⟩ := hClause1 (V := V) (β := 1 / 2) hV_gt1 (by norm_num) (by norm_num)
  set f_V := hartogs2dOrliczWitness V
  set Sf_V := rankOneP0 f_V
  set c_V : ℝ := ‖∫ z, f_V z * star (phi0Neg1 z) ∂hartogs2dMeasure‖
  have hcV_gt : t_target < c_V / (Real.sqrt 6 * Real.pi) := by
    have h1V : W < (1 + V) ^ (1 / 4 : ℝ) := by
      calc
        W = (W ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
        _ < (1 + V) ^ (1 / 4 : ℝ) := by
          dsimp [V]; exact Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
    have hdiff : (3 / 4 : ℝ) * t_target < (1 + V) ^ (1 / 4 : ℝ) - 1 := by
      dsimp [W] at h1V; linarith
    have hcV_eq : c_V = (16 * Real.pi / Real.sqrt 6) * ((1 + V) ^ (1 / 4 : ℝ) - 1) := hinner_V
    rw [lt_div_iff₀ (by positivity), hcV_eq]
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have hident : (16 * Real.pi / Real.sqrt 6) * ((3 / 4 : ℝ) * t_target) =
        t_target * (2 * (Real.sqrt 6 * Real.pi)) := by
      have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      apply mul_right_cancel₀ hs6
      calc
        16 * Real.pi / Real.sqrt 6 * (3 / 4 * t_target) * Real.sqrt 6
            = (16 * Real.pi / Real.sqrt 6 * Real.sqrt 6) * (3 / 4 * t_target) := by ring
        _ = 16 * Real.pi * (3 / 4 * t_target) := by rw [div_mul_cancel₀ _ hs6]
        _ = 12 * Real.pi * t_target := by ring
        _ = 2 * (Real.sqrt 6 * Real.sqrt 6) * Real.pi * t_target := by rw [h6]; ring
        _ = t_target * (2 * (Real.sqrt 6 * Real.pi)) * Real.sqrt 6 := by ring
    have hmul_lt := mul_lt_mul_of_pos_left hdiff (by positivity : 0 < 16 * Real.pi / Real.sqrt 6)
    rw [hident] at hmul_lt
    have hpos_rhs : 0 < Real.sqrt 6 * Real.pi := by positivity
    nlinarith
  have hSf_meas : Measurable Sf_V := measurable_const.mul measurable_phi0Neg1
  have hS_t : MeasurableSet {z : ℂ × ℂ | t_target < ‖Sf_V z‖} :=
    measurableSet_lt measurable_const hSf_meas.norm
  have hmeas_full : hartogs2dMeasure {z : ℂ × ℂ | t_target < ‖Sf_V z‖} = ENNReal.ofReal m_tot := by
    rw [← lintegral_indicator_one hS_t]
    have h1 := lintegral_hartogs2dMeasure
      (g := ({z : ℂ × ℂ | t_target < ‖Sf_V z‖}).indicator 1) (measurable_const.indicator hS_t)
    rw [h1]
    have hon1 : ∀ x ∈ hartogs2dParamCube,
        ({z : ℂ × ℂ | t_target < ‖Sf_V z‖}).indicator (1 : (ℂ × ℂ) → ℝ≥0∞) (hartogs2dParamE1 x) = 1 := by
      intro x hx
      apply indicator_of_mem
      change t_target < ‖(∫ w, f_V w * star (phi0Neg1 w) ∂hartogs2dMeasure) * phi0Neg1 (hartogs2dParamE1 x)‖
      rw [norm_mul, norm_phi0Neg1_on_E1 hx]
      have hr_ge1 : 1 ≤ x.1 ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]; exact one_le_inv₀ hx.1.1 |>.mpr hx.1.2.le
      calc
        t_target < c_V / (Real.sqrt 6 * Real.pi) := hcV_gt
        _ = c_V * (1 / (Real.sqrt 6 * Real.pi)) * 1 := by ring
        _ ≤ c_V * (1 / (Real.sqrt 6 * Real.pi)) * x.1 ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left hr_ge1 (by dsimp [c_V]; positivity)
        _ = c_V * (1 / (Real.sqrt 6 * Real.pi) * x.1 ^ (-1 : ℝ)) := by ring
    have hon2 : ∀ x ∈ hartogs2dParamCube,
        ({z : ℂ × ℂ | t_target < ‖Sf_V z‖}).indicator (1 : (ℂ × ℂ) → ℝ≥0∞) (hartogs2dParamE2 x) = 1 := by
      intro x _
      apply indicator_of_mem
      change t_target < ‖(∫ w, f_V w * star (phi0Neg1 w) ∂hartogs2dMeasure) * phi0Neg1 (hartogs2dParamE2 x)‖
      rw [norm_mul, norm_phi0Neg1_on_E2 x]
      calc
        t_target < c_V / (Real.sqrt 6 * Real.pi) := hcV_gt
        _ = c_V * (1 / (Real.sqrt 6 * Real.pi)) := by ring
    have hc1 : ∫⁻ x in hartogs2dParamCube,
        ENNReal.ofReal (x.1 ^ 2) *
          ({z | t_target < ‖Sf_V z‖}).indicator (1 : (ℂ × ℂ) → ℝ≥0∞) (hartogs2dParamE1 x) =
        ∫⁻ x in hartogs2dParamCube, ENNReal.ofReal (x.1 ^ 2) * (1 : ℝ≥0∞) :=
      setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => by rw [hon1 x hx]
    have hc2 : ∫⁻ x in hartogs2dParamCube,
        ENNReal.ofReal x.1 *
          ({z | t_target < ‖Sf_V z‖}).indicator (1 : (ℂ × ℂ) → ℝ≥0∞) (hartogs2dParamE2 x) =
        ∫⁻ x in hartogs2dParamCube, ENNReal.ofReal x.1 * (1 : ℝ≥0∞) :=
      setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => by rw [hon2 x hx]
    rw [hc1, hc2, ← lintegral_hartogs2dMeasure (g := fun _ => 1) measurable_const,
      lintegral_one, hartogs2dMeasure_univ]
  have ht_m1 : M < t_target * m_tot := by
    have hge : (M + 1) / m_tot + 1 ≤ t_target :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hm := mul_le_mul_of_nonneg_right hge hmtot_pos.le
    have he : ((M + 1) / m_tot + 1) * m_tot = M + 1 + m_tot := by
      field_simp [hmtot_pos.ne']
    linarith
  have ht_m2 : M < t_target * m_tot ^ (2 / 3 : ℝ) := by
    have hm23 : 0 < m_tot ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hmtot_pos _
    have hge : (M + 1) / m_tot ^ (2 / 3 : ℝ) + 1 ≤ t_target :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hm := mul_le_mul_of_nonneg_right hge hm23.le
    have he : ((M + 1) / m_tot ^ (2 / 3 : ℝ) + 1) * m_tot ^ (2 / 3 : ℝ) =
        M + 1 + m_tot ^ (2 / 3 : ℝ) := by
      field_simp [hm23.ne']
    linarith
  have ht_rpow_ge : t_target ≤ t_target ^ (3 / 2 : ℝ) := by
    calc
      t_target = t_target ^ (1 : ℝ) := (Real.rpow_one t_target).symm
      _ ≤ t_target ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
  refine ⟨⟨t_target, ht_pos, ?_, ?_⟩, ?_, ?_⟩
  · rw [hmeas_full, ← ENNReal.ofReal_mul ht_pos.le]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m1
  · rw [hmeas_full, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_of_lt_of_le ht_m1 ?_)
    exact mul_le_mul_of_nonneg_right ht_rpow_ge hmtot_pos.le
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
      hSf_meas.aestronglyMeasurable, ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    have hle : ENNReal.ofReal (t_target * m_tot) ≤ ∫⁻ z, ‖Sf_V z‖ₑ ^ (1 : ℝ) ∂hartogs2dMeasure := by
      calc
        ENNReal.ofReal (t_target * m_tot)
            = ENNReal.ofReal t_target * hartogs2dMeasure {z | t_target < ‖Sf_V z‖} := by
              rw [hmeas_full, ENNReal.ofReal_mul ht_pos.le]
        _ = ∫⁻ _z in {z | t_target < ‖Sf_V z‖}, ENNReal.ofReal t_target ∂hartogs2dMeasure := by
              simp
        _ ≤ ∫⁻ z in {z | t_target < ‖Sf_V z‖}, ‖Sf_V z‖ₑ ^ (1 : ℝ) ∂hartogs2dMeasure := by
              refine setLIntegral_mono' hS_t fun z hz => ?_
              rw [ENNReal.rpow_one, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
        _ ≤ ∫⁻ z, ‖Sf_V z‖ₑ ^ (1 : ℝ) ∂hartogs2dMeasure := setLIntegral_le_lintegral _ _
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m1).trans_le hle
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hSf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)]
    have hle : ENNReal.ofReal (t_target * m_tot ^ (2 / 3 : ℝ)) ≤
        (∫⁻ z, ‖Sf_V z‖ₑ ^ (3 / 2 : ℝ) ∂hartogs2dMeasure) ^ (1 / (3 / 2 : ℝ)) := by
      have h1 : ENNReal.ofReal (t_target ^ (3 / 2 : ℝ) * m_tot) ≤
          ∫⁻ z, ‖Sf_V z‖ₑ ^ (3 / 2 : ℝ) ∂hartogs2dMeasure := by
        calc
          ENNReal.ofReal (t_target ^ (3 / 2 : ℝ) * m_tot)
              = ENNReal.ofReal (t_target ^ (3 / 2 : ℝ)) *
                  hartogs2dMeasure {z | t_target < ‖Sf_V z‖} := by
                rw [hmeas_full, ENNReal.ofReal_mul (by positivity)]
          _ = ∫⁻ _z in {z | t_target < ‖Sf_V z‖},
                ENNReal.ofReal (t_target ^ (3 / 2 : ℝ)) ∂hartogs2dMeasure := by simp
          _ ≤ ∫⁻ z in {z | t_target < ‖Sf_V z‖}, ‖Sf_V z‖ₑ ^ (3 / 2 : ℝ) ∂hartogs2dMeasure := by
                refine setLIntegral_mono' hS_t fun z hz => ?_
                have hz_gt : t_target < ‖Sf_V z‖ := hz
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht_pos.le hz_gt.le (by norm_num))
          _ ≤ ∫⁻ z, ‖Sf_V z‖ₑ ^ (3 / 2 : ℝ) ∂hartogs2dMeasure := setLIntegral_le_lintegral _ _
      calc
        ENNReal.ofReal (t_target * m_tot ^ (2 / 3 : ℝ))
            = (ENNReal.ofReal (t_target ^ (3 / 2 : ℝ) * m_tot)) ^ (1 / (3 / 2 : ℝ)) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                Real.mul_rpow (by positivity) hmtot_pos.le,
                ← Real.rpow_mul ht_pos.le,
                show (3 / 2 : ℝ) * (1 / (3 / 2 : ℝ)) = 1 by norm_num,
                show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num,
                Real.rpow_one]
        _ ≤ (∫⁻ z, ‖Sf_V z‖ₑ ^ (3 / 2 : ℝ) ∂hartogs2dMeasure) ^ (1 / (3 / 2 : ℝ)) :=
              ENNReal.rpow_le_rpow h1 (by norm_num)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m2).trans_le hle

end HartogsSzegoParity
