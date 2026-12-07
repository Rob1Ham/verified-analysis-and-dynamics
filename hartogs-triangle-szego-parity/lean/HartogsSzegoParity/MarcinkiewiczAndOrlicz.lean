import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Constant-Tracked Marcinkiewicz Interpolation, Self-Adjoint Duality, and Orlicz–Lorentz Bounds

This module develops the measure-theoretic and analytic core shared across the classical 2D
Hartogs triangle `bℍ`, higher-dimensional iterated Hartogs triangles `bℍ_n ⊂ ℂ^n`, and fat Hartogs
triangles `bℍ_{(k)} ⊂ ℂ^2`:

1. **Strong-to-Weak Chebyshev Inequality and General `(q₀, q₁)` Marcinkiewicz Level-Set Split:**
   Proves exact constant-tracked real-variable Marcinkiewicz interpolation
   `∫⁻ x, ‖S f x‖ₑ^p ∂μ ≤ (2^{q₀} p C₀ / (p - q₀) + 2^{q₁} p C₁ / (q₁ - p)) ∫⁻ x, ‖f x‖ₑ^p ∂μ`
   for `0 < q₀ < p < q₁`, specializing at `(q₀, q₁) = (2, 3)`, `C₀ = 1` to `(4p/(p-2) + 8p C₃/(3-p))`.
2. **Self-Adjoint `L^p ↔ L^{p'}` Norm Duality on Finite Measure Spaces:**
   Using clamped phase witnesses `g_N(x) = min(‖S f x‖^{p-1}, N + 1) · (S f x / ‖S f x‖)`, proves exact
   norm symmetry `M` on bounded measurable functions across all conjugate exponents `1 < p < ∞`
   without requiring `S f ∈ L^p(μ)` a priori.
3. **Elimination of `(p - 2)^{-1}` and Two-Sided `(q - p)^{-1/q}` / `(p - q')^{-1/q}` Upper Bounds:**
   Reflects the midpoint strong-type bound at `p_mid = (2 + q)/2` via self-adjoint duality to
   `r₀ = (2 + q)/q < 2`, then interpolates between strong `(r₀, r₀)` and weak `(q, q)` to cover
   the entire upper interval `[2, q)` without complex Riesz–Thorin interpolation, and reflects back
   to cover `(q', 2]`. Also proves Kolmogorov's weak-type set-integral bound and the Lorentz
   `L^{q', 1}(μ) → L^{q'}(μ)` duality bound with constant `C_q^{1/q}`.
4. **General Orlicz-to-Lorentz Rearrangement Embedding & Zygmund–Orlicz Threshold:**
   Proves for `q > 2` (`p_- = q/(q - 1)`) and monotone `ψ ≥ 1`:
   `∫₀^{M₀} f^*(t) t^{-1/q} dt ≤ (q/(q - 2)) M₀^{1 - 1/q} + (q ∫₀^∞ ψ(s)^{-(q-1)} ds)^{1/q} (...)`,
   giving `3 M₀^{2/3} + (3 ∫₀^∞ ψ(s)^{-2} ds)^{1/3} (...)^{2/3}` at `q = 3`, together with the
   exact `β > 1/(q - 1)` characterization for `ψ(s) = (1 + s)^β` and the master radial critical
   Orlicz counterexample `g_V` on `(0, 1)`.
-/

noncomputable section

open Set Filter MeasureTheory Real intervalIntegral
open scoped ENNReal Topology ComplexConjugate

namespace HartogsSzegoParity

/-! ## 1. Bounded Measurable Test Class and Strong-to-Weak Chebyshev Inequality -/

/-- Measurability of `Real.posLog`. -/
theorem measurable_posLog' : Measurable Real.posLog := by
  rw [Real.posLog_def]
  exact measurable_const.max Real.measurable_log

/-- Bounded measurable complex-valued functions on a measurable space `X`. -/
def IsBoundedMeas {X : Type*} [MeasurableSpace X] (f : X → ℂ) : Prop :=
  Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, ‖f x‖ ≤ B

theorem IsBoundedMeas.indicator {X : Type*} [MeasurableSpace X] {f : X → ℂ}
    (hf : IsBoundedMeas f) (s : Set X) (hs : MeasurableSet s) :
    IsBoundedMeas (s.indicator f) := by
  rcases hf with ⟨hfm, B, hB0, hB⟩
  refine ⟨hfm.indicator hs, B, hB0, fun x => ?_⟩
  by_cases hx : x ∈ s
  · simp [hx, hB x]
  · simp [hx, hB0]

theorem IsBoundedMeas.lintegral_rpow_lt_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℂ} (hf : IsBoundedMeas f) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ‖f x‖ₑ ^ r ∂μ < ⊤ := by
  rcases hf with ⟨_, B, _, hB⟩
  calc
    ∫⁻ x, ‖f x‖ₑ ^ r ∂μ ≤ ∫⁻ _x, ENNReal.ofReal (B ^ r) ∂μ := by
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hB x) hr.le)
    _ = ENNReal.ofReal (B ^ r) * μ Set.univ := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

theorem IsBoundedMeas.eLpNorm_lt_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℂ} (hf : IsBoundedMeas f) {r : ℝ} (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) μ < ⊤ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hr]) ENNReal.ofReal_ne_top
    hf.1.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hf.lintegral_rpow_lt_top μ hr).ne

theorem IsBoundedMeas.integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℂ} (hf : IsBoundedMeas f) : Integrable f μ := by
  refine ⟨hf.1.aestronglyMeasurable, ?_⟩
  simpa [hasFiniteIntegral_def] using hf.lintegral_rpow_lt_top μ zero_lt_one

/-- Strong-type `(q, q)` `lintegral` control implies weak-type `(q, q)` tail control via Markov /
Chebyshev's inequality on `{x | t < ‖h x‖}`. -/
theorem weak_tail_of_lintegral_rpow {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {h : X → ℂ} (hh : Measurable h) {q M : ℝ} (hq : 0 < q) (_hM : 0 ≤ M) {I : ℝ≥0∞}
    (hstrong : ∫⁻ x, ‖h x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal M * I) {t : ℝ} (ht : 0 < t) :
    μ {x | t < ‖h x‖} ≤ ENNReal.ofReal (M / t ^ q) * I := by
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  have hset : {x : X | t < ‖h x‖} ⊆ {x : X | ENNReal.ofReal (t ^ q) ≤ ‖h x‖ₑ ^ q} := by
    intro x hx
    change t < ‖h x‖ at hx
    change ENNReal.ofReal (t ^ q) ≤ ‖h x‖ₑ ^ q
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le hx.le hq.le)
  have hmeas : AEMeasurable (fun x => ‖h x‖ₑ ^ q) μ :=
    (hh.eNorm.pow_const q).aemeasurable
  have hcheb := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (t ^ q))
  have h1 : ENNReal.ofReal (t ^ q) * μ {x | t < ‖h x‖} ≤ ENNReal.ofReal M * I := by
    refine ( ?_ : ENNReal.ofReal (t ^ q) * μ {x | t < ‖h x‖} ≤
      ENNReal.ofReal (t ^ q) * μ {x | ENNReal.ofReal (t ^ q) ≤ ‖h x‖ₑ ^ q}).trans
      (hcheb.trans hstrong)
    gcongr
  have hne0 : ENNReal.ofReal (t ^ q) ≠ 0 := by simp [htq]
  have hnetop : ENNReal.ofReal (t ^ q) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    μ {x | t < ‖h x‖}
        = (ENNReal.ofReal (t ^ q))⁻¹ * (ENNReal.ofReal (t ^ q) * μ {x | t < ‖h x‖}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ ≤ (ENNReal.ofReal (t ^ q))⁻¹ * (ENNReal.ofReal M * I) := by gcongr
    _ = ENNReal.ofReal (M / t ^ q) * I := by
          rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos htq,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr htq.le), inv_mul_eq_div]

/-! ## 2. Constant-Tracked `(q₀, q₁)` Marcinkiewicz Level-Set Interpolation -/

/-- Auxiliary Tonelli evaluation of the upper-truncation `f · 1_{‖f‖ > t}` tail integral for
`0 < q₀ < p`. -/
private theorem marcinkiewicz_high_piece {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {f : X → ℂ} (hf : Measurable f) {q₀ p : ℝ} (hq₀ : 0 < q₀) (hpq₀ : q₀ < p) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1 - q₀)) * (∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ) =
      ENNReal.ofReal (1 / (p - q₀)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hexp : -1 < p - 1 - q₀ := by linarith
  have hsub : p - q₀ > 0 := by linarith
  have hp : 0 < p := hq₀.trans hpq₀
  have hswap_eq :
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1 - q₀)) * (∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
        ({y : X | t < ‖f y‖}.indicator
          (fun y => ENNReal.ofReal (t ^ (p - 1 - q₀)) * ‖f y‖ₑ ^ q₀) x) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hS_t : MeasurableSet {x : X | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
    have hconst := lintegral_const_mul (ENNReal.ofReal (t ^ (p - 1 - q₀)))
      (hf.eNorm.pow_const q₀) (μ := μ.restrict {x | t < ‖f x‖})
    rw [← hconst, ← lintegral_indicator hS_t]
  rw [hswap_eq]
  have hmeas_pair : Measurable (Function.uncurry fun (t : ℝ) (x : X) =>
      {y : X | t < ‖f y‖}.indicator
        (fun y => ENNReal.ofReal (t ^ (p - 1 - q₀)) * ‖f y‖ₑ ^ q₀) x) := by
    have hS : MeasurableSet {w : ℝ × X | w.1 < ‖f w.2‖} :=
      measurableSet_lt measurable_fst (hf.norm.comp measurable_snd)
    have hF : Measurable fun w : ℝ × X => ENNReal.ofReal (w.1 ^ (p - 1 - q₀)) * ‖f w.2‖ₑ ^ q₀ :=
      ((measurable_fst.pow_const (p - 1 - q₀)).ennreal_ofReal).mul
        ((hf.eNorm.comp measurable_snd).pow_const q₀)
    have heq : (Function.uncurry fun (t : ℝ) (x : X) =>
        {y : X | t < ‖f y‖}.indicator
          (fun y => ENNReal.ofReal (t ^ (p - 1 - q₀)) * ‖f y‖ₑ ^ q₀) x) =
        {w : ℝ × X | w.1 < ‖f w.2‖}.indicator
          (fun w => ENNReal.ofReal (w.1 ^ (p - 1 - q₀)) * ‖f w.2‖ₑ ^ q₀) := by
      ext ⟨t, x⟩
      by_cases htx : t < ‖f x‖
      · have hm1 : x ∈ {y : X | t < ‖f y‖} := htx
        have hm2 : (t, x) ∈ {w : ℝ × X | w.1 < ‖f w.2‖} := htx
        simp [hm1, hm2]
      · have hm1 : x ∉ {y : X | t < ‖f y‖} := htx
        have hm2 : (t, x) ∉ {w : ℝ × X | w.1 < ‖f w.2‖} := htx
        simp [hm1, hm2]
    rw [heq]
    exact hF.indicator hS
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have Dinner : ∀ x : X,
      (∫⁻ t in Ioi (0 : ℝ),
        {y : X | t < ‖f y‖}.indicator
          (fun y => ENNReal.ofReal (t ^ (p - 1 - q₀)) * ‖f y‖ₑ ^ q₀) x) =
      ENNReal.ofReal (1 / (p - q₀)) * ‖f x‖ₑ ^ p := by
    intro x
    by_cases hfx : 0 < ‖f x‖
    · have hind :
        (∫⁻ t in Ioi (0 : ℝ),
          {y : X | t < ‖f y‖}.indicator
            (fun y => ENNReal.ofReal (t ^ (p - 1 - q₀)) * ‖f y‖ₑ ^ q₀) x) =
        (∫⁻ t in Ioo (0 : ℝ) ‖f x‖, ENNReal.ofReal (t ^ (p - 1 - q₀))) * ‖f x‖ₑ ^ q₀ := by
        have hg_m : Measurable fun t : ℝ =>
            (Ioo (0 : ℝ) ‖f x‖).indicator (fun s : ℝ => ENNReal.ofReal (s ^ (p - 1 - q₀))) t :=
          ((measurable_id.pow_const (p - 1 - q₀)).ennreal_ofReal).indicator measurableSet_Ioo
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_mul_const (‖f x‖ₑ ^ q₀) hg_m]
        congr 1; ext t
        by_cases ht0 : 0 < t
        · by_cases htf : t < ‖f x‖
          · have h1 : t ∈ Ioo (0 : ℝ) ‖f x‖ := ⟨ht0, htf⟩
            have h2 : x ∈ {y : X | t < ‖f y‖} := htf
            have h3 : t ∈ Ioi (0 : ℝ) := ht0
            simp [h1, h2, h3]
          · have h1 : t ∉ Ioo (0 : ℝ) ‖f x‖ := fun h => htf h.2
            have h2 : x ∉ {y : X | t < ‖f y‖} := htf
            have h3 : t ∈ Ioi (0 : ℝ) := ht0
            simp [h1, h2, h3]
        · have h1 : t ∉ Ioo (0 : ℝ) ‖f x‖ := fun h => ht0 h.1
          have h3 : t ∉ Ioi (0 : ℝ) := ht0
          simp [h1, h3]
      rw [hind]
      have hint : IntervalIntegrable (fun t : ℝ => t ^ (p - 1 - q₀)) volume 0 ‖f x‖ :=
        intervalIntegral.intervalIntegrable_rpow' hexp
      have hval : ∫ t in (0 : ℝ)..‖f x‖, t ^ (p - 1 - q₀) = ‖f x‖ ^ (p - q₀) / (p - q₀) := by
        rw [integral_rpow (Or.inl hexp)]
        have hpq_eq : p - 1 - q₀ + 1 = p - q₀ := by ring
        rw [hpq_eq, Real.zero_rpow hsub.ne', sub_zero]
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) ‖f x‖)] fun t : ℝ => t ^ (p - 1 - q₀) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.rpow_nonneg ht.1.le _
      have hl : ∫⁻ t in Ioo (0 : ℝ) ‖f x‖, ENNReal.ofReal (t ^ (p - 1 - q₀)) =
          ENNReal.ofReal (‖f x‖ ^ (p - q₀) / (p - q₀)) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
          ← intervalIntegral.integral_of_le hfx.le, hval]
      rw [hl, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg hfx.le hq₀.le,
        ENNReal.ofReal_rpow_of_nonneg hfx.le hp.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hrp : ‖f x‖ ^ (p - q₀) * ‖f x‖ ^ q₀ = ‖f x‖ ^ p := by
        rw [← Real.rpow_add hfx]; congr 1; ring
      calc
        ‖f x‖ ^ (p - q₀) / (p - q₀) * ‖f x‖ ^ q₀
            = (1 / (p - q₀)) * (‖f x‖ ^ (p - q₀) * ‖f x‖ ^ q₀) := by ring
        _ = 1 / (p - q₀) * ‖f x‖ ^ p := by rw [hrp]
    · have hfx0 : ‖f x‖ = 0 := le_antisymm (not_lt.mp hfx) (norm_nonneg _)
      have hzero : ∀ t ∈ Ioi (0 : ℝ),
          {y : X | t < ‖f y‖}.indicator
            (fun y => ENNReal.ofReal (t ^ (p - 1 - q₀)) * ‖f y‖ₑ ^ q₀) x = 0 := by
        intro t ht
        have hnot : x ∉ {y : X | t < ‖f y‖} := by
          change ¬ (t < ‖f x‖); rw [hfx0]; exact not_lt.mpr ht.le
        simp [hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
      rw [← ofReal_norm, hfx0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, mul_zero]
  simp_rw [Dinner]
  rw [lintegral_const_mul _ (hf.eNorm.pow_const p)]

/-- Auxiliary Tonelli evaluation of the lower-truncation `f · 1_{‖f‖ ≤ t}` tail integral for
`0 < p < q₁`. -/
private theorem marcinkiewicz_low_piece {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {f : X → ℂ} (hf : Measurable f) {p q₁ : ℝ} (hp : 0 < p) (hpq₁ : p < q₁) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1 - q₁)) * (∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ) =
      ENNReal.ofReal (1 / (q₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hexp : p - 1 - q₁ < -1 := by linarith
  have hsub : 0 < q₁ - p := by linarith
  have hq₁ : 0 < q₁ := by linarith
  have hswap_eq :
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1 - q₁)) * (∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
        ({y : X | ‖f y‖ ≤ t}.indicator
          (fun y => ENNReal.ofReal (t ^ (p - 1 - q₁)) * ‖f y‖ₑ ^ q₁) x) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hS_t : MeasurableSet {x : X | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
    have hconst := lintegral_const_mul (ENNReal.ofReal (t ^ (p - 1 - q₁)))
      (hf.eNorm.pow_const q₁) (μ := μ.restrict {x | ‖f x‖ ≤ t})
    rw [← hconst, ← lintegral_indicator hS_t]
  rw [hswap_eq]
  have hmeas_pair : Measurable (Function.uncurry fun (t : ℝ) (x : X) =>
      {y : X | ‖f y‖ ≤ t}.indicator
        (fun y => ENNReal.ofReal (t ^ (p - 1 - q₁)) * ‖f y‖ₑ ^ q₁) x) := by
    have hS : MeasurableSet {w : ℝ × X | ‖f w.2‖ ≤ w.1} :=
      measurableSet_le (hf.norm.comp measurable_snd) measurable_fst
    have hF : Measurable fun w : ℝ × X => ENNReal.ofReal (w.1 ^ (p - 1 - q₁)) * ‖f w.2‖ₑ ^ q₁ :=
      ((measurable_fst.pow_const (p - 1 - q₁)).ennreal_ofReal).mul
        ((hf.eNorm.comp measurable_snd).pow_const q₁)
    have heq : (Function.uncurry fun (t : ℝ) (x : X) =>
        {y : X | ‖f y‖ ≤ t}.indicator
          (fun y => ENNReal.ofReal (t ^ (p - 1 - q₁)) * ‖f y‖ₑ ^ q₁) x) =
        {w : ℝ × X | ‖f w.2‖ ≤ w.1}.indicator
          (fun w => ENNReal.ofReal (w.1 ^ (p - 1 - q₁)) * ‖f w.2‖ₑ ^ q₁) := by
      ext ⟨t, x⟩
      by_cases htx : ‖f x‖ ≤ t
      · have hm1 : x ∈ {y : X | ‖f y‖ ≤ t} := htx
        have hm2 : (t, x) ∈ {w : ℝ × X | ‖f w.2‖ ≤ w.1} := htx
        simp [hm1, hm2]
      · have hm1 : x ∉ {y : X | ‖f y‖ ≤ t} := htx
        have hm2 : (t, x) ∉ {w : ℝ × X | ‖f w.2‖ ≤ w.1} := htx
        simp [hm1, hm2]
    rw [heq]
    exact hF.indicator hS
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have Dinner : ∀ x : X,
      (∫⁻ t in Ioi (0 : ℝ),
        {y : X | ‖f y‖ ≤ t}.indicator
          (fun y => ENNReal.ofReal (t ^ (p - 1 - q₁)) * ‖f y‖ₑ ^ q₁) x) =
      ENNReal.ofReal (1 / (q₁ - p)) * ‖f x‖ₑ ^ p := by
    intro x
    by_cases hfx : 0 < ‖f x‖
    · have hind :
        (∫⁻ t in Ioi (0 : ℝ),
          {y : X | ‖f y‖ ≤ t}.indicator
            (fun y => ENNReal.ofReal (t ^ (p - 1 - q₁)) * ‖f y‖ₑ ^ q₁) x) =
        (∫⁻ t in Ioi ‖f x‖, ENNReal.ofReal (t ^ (p - 1 - q₁))) * ‖f x‖ₑ ^ q₁ := by
        have hIci_eq : ∫⁻ t in Ici ‖f x‖, ENNReal.ofReal (t ^ (p - 1 - q₁)) =
            ∫⁻ t in Ioi ‖f x‖, ENNReal.ofReal (t ^ (p - 1 - q₁)) := by
          rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
        have hg_m : Measurable fun t : ℝ =>
            (Ici ‖f x‖).indicator (fun s : ℝ => ENNReal.ofReal (s ^ (p - 1 - q₁))) t :=
          ((measurable_id.pow_const (p - 1 - q₁)).ennreal_ofReal).indicator measurableSet_Ici
        rw [← hIci_eq, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ici,
          ← lintegral_mul_const (‖f x‖ₑ ^ q₁) hg_m]
        congr 1; ext t
        by_cases htf : ‖f x‖ ≤ t
        · have ht0 : t ∈ Ioi (0 : ℝ) := hfx.trans_le htf
          have h1 : t ∈ Ici ‖f x‖ := htf
          have h2 : x ∈ {y : X | ‖f y‖ ≤ t} := htf
          simp [ht0, h1, h2]
        · have h1 : t ∉ Ici ‖f x‖ := htf
          have h2 : x ∉ {y : X | ‖f y‖ ≤ t} := htf
          by_cases ht0 : t ∈ Ioi (0 : ℝ) <;> simp [ht0, h1, h2]
      rw [hind]
      have hint : IntegrableOn (fun t : ℝ => t ^ (p - 1 - q₁)) (Ioi ‖f x‖) :=
        integrableOn_Ioi_rpow_of_lt hexp hfx
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi ‖f x‖)] fun t : ℝ => t ^ (p - 1 - q₁) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hfx.trans ht).le _
      have hl : ∫⁻ t in Ioi ‖f x‖, ENNReal.ofReal (t ^ (p - 1 - q₁)) =
          ENNReal.ofReal (‖f x‖ ^ (p - q₁) / (q₁ - p)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt hexp hfx]
        congr 1
        have he1 : p - 1 - q₁ + 1 = p - q₁ := by ring
        rw [he1]
        field_simp [hsub.ne', (show p - q₁ ≠ 0 by linarith)]
        ring
      rw [hl, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg hfx.le hq₁.le,
        ENNReal.ofReal_rpow_of_nonneg hfx.le hp.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hrp : ‖f x‖ ^ (p - q₁) * ‖f x‖ ^ q₁ = ‖f x‖ ^ p := by
        rw [← Real.rpow_add hfx]; congr 1; ring
      calc
        ‖f x‖ ^ (p - q₁) / (q₁ - p) * ‖f x‖ ^ q₁
            = (1 / (q₁ - p)) * (‖f x‖ ^ (p - q₁) * ‖f x‖ ^ q₁) := by ring
        _ = 1 / (q₁ - p) * ‖f x‖ ^ p := by rw [hrp]
    · have hfx0 : ‖f x‖ = 0 := le_antisymm (not_lt.mp hfx) (norm_nonneg _)
      have hzero : ∀ t ∈ Ioi (0 : ℝ),
          {y : X | ‖f y‖ ≤ t}.indicator
            (fun y => ENNReal.ofReal (t ^ (p - 1 - q₁)) * ‖f y‖ₑ ^ q₁) x = 0 := by
        intro t _
        by_cases hx_mem : x ∈ {y : X | ‖f y‖ ≤ t}
        · simp [hx_mem, ← ofReal_norm, hfx0, ENNReal.zero_rpow_of_pos hq₁]
        · simp [hx_mem]
      rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
      rw [← ofReal_norm, hfx0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, mul_zero]
  simp_rw [Dinner]
  rw [lintegral_const_mul _ (hf.eNorm.pow_const p)]

/-- **Constant-Tracked `(q₀, q₁)` Marcinkiewicz Interpolation (`0 < q₀ < p < q₁`):** -/
theorem marcinkiewicz_lintegral_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] (S : (X → ℂ) → (X → ℂ)) {f : X → ℂ} (hf : Measurable f) (hSf : Measurable (S f))
    {q₀ p q₁ C₀ C₁ : ℝ} (hq₀ : 0 < q₀) (hpq₀ : q₀ < p) (hpq₁ : p < q₁)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsub : ∀ t > (0 : ℝ), ∀ᵐ x ∂μ,
      ‖S f x‖ ≤ ‖S ({y | t < ‖f y‖}.indicator f) x‖ + ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖)
    (hweak₀ : ∀ t > (0 : ℝ),
      μ {x | t / 2 < ‖S ({y | t < ‖f y‖}.indicator f) x‖} ≤
        ENNReal.ofReal (C₀ / (t / 2) ^ q₀) *
          ∫⁻ x, ‖({y | t < ‖f y‖}.indicator f) x‖ₑ ^ q₀ ∂μ)
    (hweak₁ : ∀ t > (0 : ℝ),
      μ {x | t / 2 < ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖} ≤
        ENNReal.ofReal (C₁ / (t / 2) ^ q₁) *
          ∫⁻ x, ‖({y | ‖f y‖ ≤ t}.indicator f) x‖ₑ ^ q₁ ∂μ) :
    ∫⁻ x, ‖S f x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ q₀ * p * C₀ / (p - q₀) + 2 ^ q₁ * p * C₁ / (q₁ - p)) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp : 0 < p := hq₀.trans hpq₀
  have hq₁ : 0 < q₁ := hp.trans hpq₁
  have hlhs : ∫⁻ x, ‖S f x‖ₑ ^ p ∂μ =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖S f x‖} * ENNReal.ofReal (t ^ (p - 1)) := by
    have h1 := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (Filter.Eventually.of_forall fun x => norm_nonneg (S f x))
      hSf.norm.aemeasurable hp
    refine (lintegral_congr fun x => ?_).trans h1
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hlhs]
  have htail : ∀ t ∈ Ioi (0 : ℝ),
      μ {x | t < ‖S f x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (2 ^ q₀ * C₀) *
          (ENNReal.ofReal (t ^ (p - 1 - q₀)) * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ) +
        ENNReal.ofReal (2 ^ q₁ * C₁) *
          (ENNReal.ofReal (t ^ (p - 1 - q₁)) * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ) := by
    intro t ht
    change 0 < t at ht
    have hsplit_meas : μ {x | t < ‖S f x‖} ≤
        μ {x | t / 2 < ‖S ({y | t < ‖f y‖}.indicator f) x‖} +
          μ {x | t / 2 < ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖} := by
      let N := {x : X | ¬ (‖S f x‖ ≤
        ‖S ({y | t < ‖f y‖}.indicator f) x‖ + ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖)}
      have hN0 : μ N = 0 := ae_iff.mp (hsub t ht)
      have hinc : {x | t < ‖S f x‖} ⊆
          N ∪ ({x | t / 2 < ‖S ({y | t < ‖f y‖}.indicator f) x‖} ∪
            {x | t / 2 < ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖}) := by
        intro x hx
        by_cases hxN : x ∈ N
        · exact Or.inl hxN
        · right
          have hx_le : ‖S f x‖ ≤ ‖S ({y | t < ‖f y‖}.indicator f) x‖ +
              ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖ := not_not.mp hxN
          change t < ‖S f x‖ at hx
          change t / 2 < ‖S ({y | t < ‖f y‖}.indicator f) x‖ ∨
            t / 2 < ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖
          by_contra hcontr
          have hc1 : ‖S ({y | t < ‖f y‖}.indicator f) x‖ ≤ t / 2 := le_of_not_gt (fun h => hcontr (Or.inl h))
          have hc2 : ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖ ≤ t / 2 := le_of_not_gt (fun h => hcontr (Or.inr h))
          linarith [hx_le, hc1, hc2]
      calc
        μ {x | t < ‖S f x‖}
            ≤ μ N + μ ({x | t / 2 < ‖S ({y | t < ‖f y‖}.indicator f) x‖} ∪
                {x | t / 2 < ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖}) :=
              (measure_mono hinc).trans (measure_union_le _ _)
        _ = μ ({x | t / 2 < ‖S ({y | t < ‖f y‖}.indicator f) x‖} ∪
              {x | t / 2 < ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖}) := by rw [hN0, zero_add]
        _ ≤ μ {x | t / 2 < ‖S ({y | t < ‖f y‖}.indicator f) x‖} +
              μ {x | t / 2 < ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖} := measure_union_le _ _
    have hS_hi : MeasurableSet {x : X | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
    have hS_lo : MeasurableSet {x : X | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
    have hind₀ : ∫⁻ x, ‖({y | t < ‖f y‖}.indicator f) x‖ₑ ^ q₀ ∂μ =
        ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ := by
      rw [← lintegral_indicator hS_hi]
      congr 1; ext x
      by_cases hx : x ∈ {y : X | t < ‖f y‖}
      · simp [hx]
      · simp [hx, ENNReal.zero_rpow_of_pos hq₀]
    have hind₁ : ∫⁻ x, ‖({y | ‖f y‖ ≤ t}.indicator f) x‖ₑ ^ q₁ ∂μ =
        ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ := by
      rw [← lintegral_indicator hS_lo]
      congr 1; ext x
      by_cases hx : x ∈ {y : X | ‖f y‖ ≤ t}
      · simp [hx]
      · simp [hx, ENNReal.zero_rpow_of_pos hq₁]
    have hw₀ := hweak₀ t ht; rw [hind₀] at hw₀
    have hw₁ := hweak₁ t ht; rw [hind₁] at hw₁
    have hcoeff₀ : ENNReal.ofReal (C₀ / (t / 2) ^ q₀) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (2 ^ q₀ * C₀) * ENNReal.ofReal (t ^ (p - 1 - q₀)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hdiv : (t / 2) ^ q₀ = t ^ q₀ / (2 : ℝ) ^ q₀ := Real.div_rpow ht.le (by norm_num) q₀
      have hpow : t ^ (p - 1) / t ^ q₀ = t ^ (p - 1 - q₀) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; rfl
      have htq0 : t ^ q₀ ≠ 0 := (Real.rpow_pos_of_pos ht q₀).ne'
      have h2q0 : (2 : ℝ) ^ q₀ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q₀).ne'
      rw [hdiv, ← hpow]
      field_simp [htq0, h2q0]
    have hcoeff₁ : ENNReal.ofReal (C₁ / (t / 2) ^ q₁) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (2 ^ q₁ * C₁) * ENNReal.ofReal (t ^ (p - 1 - q₁)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hdiv : (t / 2) ^ q₁ = t ^ q₁ / (2 : ℝ) ^ q₁ := Real.div_rpow ht.le (by norm_num) q₁
      have hpow : t ^ (p - 1) / t ^ q₁ = t ^ (p - 1 - q₁) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; rfl
      have htq1 : t ^ q₁ ≠ 0 := (Real.rpow_pos_of_pos ht q₁).ne'
      have h2q1 : (2 : ℝ) ^ q₁ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q₁).ne'
      rw [hdiv, ← hpow]
      field_simp [htq1, h2q1]
    calc
      μ {x | t < ‖S f x‖} * ENNReal.ofReal (t ^ (p - 1))
          ≤ (μ {x | t / 2 < ‖S ({y | t < ‖f y‖}.indicator f) x‖} +
              μ {x | t / 2 < ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖}) *
              ENNReal.ofReal (t ^ (p - 1)) := by gcongr
      _ = μ {x | t / 2 < ‖S ({y | t < ‖f y‖}.indicator f) x‖} * ENNReal.ofReal (t ^ (p - 1)) +
            μ {x | t / 2 < ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖} * ENNReal.ofReal (t ^ (p - 1)) :=
            add_mul _ _ _
      _ ≤ (ENNReal.ofReal (C₀ / (t / 2) ^ q₀) * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ) *
            ENNReal.ofReal (t ^ (p - 1)) +
          (ENNReal.ofReal (C₁ / (t / 2) ^ q₁) * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ) *
            ENNReal.ofReal (t ^ (p - 1)) := by gcongr
      _ = (ENNReal.ofReal (C₀ / (t / 2) ^ q₀) * ENNReal.ofReal (t ^ (p - 1))) *
            (∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ) +
          (ENNReal.ofReal (C₁ / (t / 2) ^ q₁) * ENNReal.ofReal (t ^ (p - 1))) *
            (∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ) := by ring
      _ = ENNReal.ofReal (2 ^ q₀ * C₀) *
            (ENNReal.ofReal (t ^ (p - 1 - q₀)) * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ) +
          ENNReal.ofReal (2 ^ q₁ * C₁) *
            (ENNReal.ofReal (t ^ (p - 1 - q₁)) * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ) := by
            rw [hcoeff₀, hcoeff₁]; ring
  have hmeas_t₀ : AEMeasurable (fun t : ℝ =>
      ENNReal.ofReal (t ^ (p - 1 - q₀)) * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ)
      (volume.restrict (Ioi 0)) := by
    have hm1 : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (p - 1 - q₀)) :=
      (measurable_id.pow_const _).ennreal_ofReal
    have hm2 : Antitone fun t : ℝ => ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ := fun _ _ hab =>
      lintegral_mono_set fun _ hx => hab.trans_lt hx
    exact (hm1.mul hm2.measurable).aemeasurable
  have hmeas_t₁ : AEMeasurable (fun t : ℝ =>
      ENNReal.ofReal (t ^ (p - 1 - q₁)) * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ)
      (volume.restrict (Ioi 0)) := by
    have hm1 : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (p - 1 - q₁)) :=
      (measurable_id.pow_const _).ennreal_ofReal
    have hm2 : Monotone fun t : ℝ => ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ := fun _ _ hab =>
      lintegral_mono_set fun _ hx => le_trans hx hab
    exact (hm1.mul hm2.measurable).aemeasurable
  have hint_le := setLIntegral_mono_ae ((hmeas_t₀.const_mul _).add (hmeas_t₁.const_mul _))
    (Filter.Eventually.of_forall fun t ht => htail t ht)
  calc
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖S f x‖} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal (2 ^ q₀ * C₀) *
              (ENNReal.ofReal (t ^ (p - 1 - q₀)) * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ) +
            ENNReal.ofReal (2 ^ q₁ * C₁) *
              (ENNReal.ofReal (t ^ (p - 1 - q₁)) * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ)) :=
          mul_le_mul_of_nonneg_left hint_le zero_le
    _ = ENNReal.ofReal p *
          (ENNReal.ofReal (2 ^ q₀ * C₀) *
            (∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (p - 1 - q₀)) * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ) +
          ENNReal.ofReal (2 ^ q₁ * C₁) *
            (∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (p - 1 - q₁)) * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ)) := by
          rw [lintegral_add_left' (hmeas_t₀.const_mul _),
            lintegral_const_mul'' _ hmeas_t₀, lintegral_const_mul'' _ hmeas_t₁]
    _ = ENNReal.ofReal (2 ^ q₀ * p * C₀ / (p - q₀) + 2 ^ q₁ * p * C₁ / (q₁ - p)) *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
          rw [marcinkiewicz_high_piece μ hf hq₀ hpq₀, marcinkiewicz_low_piece μ hf hp hpq₁]
          have hsub₀ : 0 < p - q₀ := by linarith
          have hsub₁ : 0 < q₁ - p := by linarith
          have hcomb :
              ENNReal.ofReal p *
                (ENNReal.ofReal (2 ^ q₀ * C₀) *
                  (ENNReal.ofReal (1 / (p - q₀)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) +
                ENNReal.ofReal (2 ^ q₁ * C₁) *
                  (ENNReal.ofReal (1 / (q₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ)) =
              ((ENNReal.ofReal p * ENNReal.ofReal (2 ^ q₀ * C₀) * ENNReal.ofReal (1 / (p - q₀))) +
               (ENNReal.ofReal p * ENNReal.ofReal (2 ^ q₁ * C₁) * ENNReal.ofReal (1 / (q₁ - p)))) *
                ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by ring
          rw [hcomb,
            ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring

/-! ## 3. Self-Adjoint `L^p ↔ L^{p'}` Norm Duality on Finite Measure Spaces -/

private theorem enorm_mul_star_eq (z w : ℂ) : ‖z * star w‖ₑ = ‖z‖ₑ * ‖w‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_star,
    ENNReal.ofReal_mul (norm_nonneg z)]

private theorem rpow_one_mul_rpow {x b : ℝ} (hx : 0 < x) : x * x ^ b = x ^ (1 + b) := by
  calc
    x * x ^ b = x ^ (1 : ℝ) * x ^ b := by rw [Real.rpow_one]
    _ = x ^ (1 + b) := (Real.rpow_add hx 1 b).symm

/-- One-way self-adjoint `L^{p'} → L^p` norm transfer on bounded measurable functions. -/
theorem selfAdjoint_lp_of_lp_conj {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S : (X → ℂ) → (X → ℂ))
    (hS_map : ∀ f, IsBoundedMeas f → Measurable (S f) ∧ Integrable (S f) μ)
    (hS_symm : ∀ f g, IsBoundedMeas f → IsBoundedMeas g →
      ∫ x, S f x * star (g x) ∂μ = ∫ x, f x * star (S g x) ∂μ)
    {p M : ℝ} (hp : 1 < p) (_hM : 0 ≤ M)
    (hbound : ∀ g, IsBoundedMeas g →
      eLpNorm (S g) (ENNReal.ofReal (p / (p - 1))) μ ≤
        ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ) :
    ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ := by
  intro f hf
  set p' : ℝ := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hp' : 1 < p' := by dsimp [p']; rw [one_lt_div hpm1]; linarith
  have hp'0 : 0 < p' := by linarith
  have hpq : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [p']; field_simp [hp0.ne', hpm1.ne']; ring
  obtain ⟨hSf_meas, hSf_int⟩ := hS_map f hf
  let b : ℕ → X → ℝ := fun N x => min (‖S f x‖ ^ (p - 1)) ((N : ℝ) + 1)
  let g : ℕ → X → ℂ := fun N x =>
    if S f x = 0 then 0 else ((b N x : ℝ) : ℂ) * (S f x / (‖S f x‖ : ℂ))
  have hb_nn : ∀ N x, 0 ≤ b N x := fun _ _ =>
    le_min (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  have hb_meas : ∀ N, Measurable (b N) := fun _ =>
    (hSf_meas.norm.pow_const (p - 1)).min measurable_const
  have hg_bm : ∀ N, IsBoundedMeas (g N) := by
    intro N
    have hgm : Measurable (g N) := by
      refine Measurable.ite (measurableSet_eq_fun hSf_meas measurable_const) measurable_const ?_
      exact (Complex.measurable_ofReal.comp (hb_meas N)).mul
        (hSf_meas.div (Complex.measurable_ofReal.comp hSf_meas.norm))
    refine ⟨hgm, (N : ℝ) + 1, by positivity, fun x => ?_⟩
    dsimp [g]
    split_ifs with h0
    · simp; positivity
    · have hnx : 0 < ‖S f x‖ := norm_pos_iff.mpr h0
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn N x),
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnx, div_self hnx.ne', mul_one]
      exact min_le_right _ _
  have hg_norm : ∀ N x, ‖g N x‖ = b N x := by
    intro N x
    dsimp [g]
    split_ifs with h0
    · simp [b, h0, Real.zero_rpow hpm1.ne']; positivity
    · have hnx : 0 < ‖S f x‖ := norm_pos_iff.mpr h0
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn N x),
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnx, div_self hnx.ne', mul_one]
  have hpair_pt : ∀ N x, S f x * star (g N x) = ((‖S f x‖ * b N x : ℝ) : ℂ) := by
    intro N x
    dsimp [g]
    split_ifs with h0
    · simp [h0]
    · have hnx : (‖S f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [map_mul, Complex.conj_ofReal, map_div₀, Complex.conj_ofReal]
      calc
        S f x * ((b N x : ℂ) * (star (S f x) / (‖S f x‖ : ℂ)))
            = (b N x : ℂ) * ((S f x * star (S f x)) / (‖S f x‖ : ℂ)) := by ring
        _ = (b N x : ℂ) * (((‖S f x‖ : ℂ) ^ 2) / (‖S f x‖ : ℂ)) := by
              rw [show star (S f x) = (starRingEnd ℂ) (S f x) from rfl,
                Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        _ = (b N x : ℂ) * (‖S f x‖ : ℂ) := by congr 1; field_simp [hnx]
        _ = ((‖S f x‖ * b N x : ℝ) : ℂ) := by push_cast; ring
  have hb_rpow_le : ∀ N x, (b N x) ^ p' ≤ ‖S f x‖ * b N x := by
    intro N x
    by_cases hb0 : b N x = 0
    · rw [hb0, Real.zero_rpow hp'0.ne', mul_zero]
    · have hbp : 0 < b N x := lt_of_le_of_ne (hb_nn N x) (Ne.symm hb0)
      have hle : b N x ≤ ‖S f x‖ ^ (p - 1) := min_le_left _ _
      have hsfx_pos : 0 < ‖S f x‖ := by
        by_contra hc
        have h0 : ‖S f x‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
        rw [h0, Real.zero_rpow hpm1.ne'] at hle
        linarith
      have h1 : (b N x) ^ (1 / (p - 1)) ≤ ‖S f x‖ := by
        calc
          (b N x) ^ (1 / (p - 1)) ≤ (‖S f x‖ ^ (p - 1)) ^ (1 / (p - 1)) :=
            Real.rpow_le_rpow hbp.le hle (by positivity)
          _ = ‖S f x‖ := by
            rw [← Real.rpow_mul hsfx_pos.le, mul_one_div_cancel hpm1.ne', Real.rpow_one]
      have hp'_eq : p' = 1 / (p - 1) + 1 := by dsimp [p']; field_simp [hpm1.ne']; ring
      rw [hp'_eq, Real.rpow_add_one hbp.ne']
      exact mul_le_mul_of_nonneg_right h1 hbp.le
  have hIN_bound : ∀ N : ℕ,
      (∫⁻ x, ENNReal.ofReal (‖S f x‖ * b N x) ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ := by
    intro N
    set IN_real : ℝ := ∫ x, ‖S f x‖ * b N x ∂μ
    have hprod_int : Integrable (fun x => ‖S f x‖ * b N x) μ := by
      refine Integrable.mono' (hSf_int.norm.mul_const ((N : ℝ) + 1))
        (hSf_meas.norm.mul (hb_meas N)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hb_nn N x))]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
    have hIN_nn : 0 ≤ IN_real :=
      integral_nonneg fun x => mul_nonneg (norm_nonneg _) (hb_nn N x)
    have hIN_eq : ∫⁻ x, ENNReal.ofReal (‖S f x‖ * b N x) ∂μ = ENNReal.ofReal IN_real := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hprod_int
        (Filter.Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (hb_nn N x))
    rw [hIN_eq]
    by_cases hIN0 : IN_real = 0
    · rw [hIN0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    · have hIN_pos : 0 < IN_real := lt_of_le_of_ne hIN_nn (Ne.symm hIN0)
      have hsym := hS_symm f (g N) hf (hg_bm N)
      have hlhs_c : ∫ x, S f x * star (g N x) ∂μ = (IN_real : ℂ) := by
        simp_rw [hpair_pt N]
        exact Complex.ofRealCLM.integral_comp_comm hprod_int
      obtain ⟨hSg_meas, _⟩ := hS_map (g N) (hg_bm N)
      have hineq1 : ENNReal.ofReal IN_real ≤ ∫⁻ x, ‖f x‖ₑ * ‖S (g N) x‖ₑ ∂μ := by
        have hnorm_eq : IN_real = ‖∫ x, f x * star (S (g N) x) ∂μ‖ := by
          rw [← hsym, hlhs_c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hIN_nn]
        rw [hnorm_eq]
        calc
          ENNReal.ofReal ‖∫ x, f x * star (S (g N) x) ∂μ‖
              = ‖∫ x, f x * star (S (g N) x) ∂μ‖ₑ := ofReal_norm _
          _ ≤ ∫⁻ x, ‖f x * star (S (g N) x)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ x, ‖f x‖ₑ * ‖S (g N) x‖ₑ ∂μ :=
                lintegral_congr fun x => enorm_mul_star_eq _ _
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
        hf.1.eNorm.aemeasurable hSg_meas.eNorm.aemeasurable
      have heLp_f : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) = eLpNorm f (ENNReal.ofReal p) μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
          hf.1.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      have heLp_Sg : (∫⁻ x, ‖S (g N) x‖ₑ ^ p' ∂μ) ^ (1 / p') =
          eLpNorm (S (g N)) (ENNReal.ofReal p') μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp'0]) ENNReal.ofReal_ne_top
          hSg_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp'0.le]
      have hg_le_IN : eLpNorm (g N) (ENNReal.ofReal p') μ ≤
          (ENNReal.ofReal IN_real) ^ (1 / p') := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp'0]) ENNReal.ofReal_ne_top
          (hg_bm N).1.aestronglyMeasurable, ENNReal.toReal_ofReal hp'0.le, ← hIN_eq]
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
        rw [← ofReal_norm, hg_norm N x, ENNReal.ofReal_rpow_of_nonneg (hb_nn N x) hp'0.le]
        exact ENNReal.ofReal_le_ofReal (hb_rpow_le N x)
      have hb_Sg := hbound (g N) (hg_bm N)
      have hchain : ENNReal.ofReal IN_real ≤
          (ENNReal.ofReal IN_real) ^ (1 / p') *
            (ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ) := by
        calc
          ENNReal.ofReal IN_real
              ≤ (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) * (∫⁻ x, ‖S (g N) x‖ₑ ^ p' ∂μ) ^ (1 / p') :=
                hineq1.trans hholder
          _ = eLpNorm f (ENNReal.ofReal p) μ * eLpNorm (S (g N)) (ENNReal.ofReal p') μ := by
                rw [heLp_f, heLp_Sg]
          _ ≤ eLpNorm f (ENNReal.ofReal p) μ *
                (ENNReal.ofReal M * eLpNorm (g N) (ENNReal.ofReal p') μ) := by gcongr
          _ ≤ eLpNorm f (ENNReal.ofReal p) μ *
                (ENNReal.ofReal M * (ENNReal.ofReal IN_real) ^ (1 / p')) := by gcongr
          _ = (ENNReal.ofReal IN_real) ^ (1 / p') *
                (ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ) := by ring
      have hfac_ne0 : (ENNReal.ofReal IN_real) ^ (1 / p') ≠ 0 := by
        rw [ENNReal.ofReal_rpow_of_pos hIN_pos]
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hIN_pos _)).ne'
      have hfac_lt_top : (ENNReal.ofReal IN_real) ^ (1 / p') ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
      have hpow_split : ENNReal.ofReal IN_real =
          (ENNReal.ofReal IN_real) ^ (1 / p') * (ENNReal.ofReal IN_real) ^ (1 / p) := by
        have hsum1 : 1 / p' + 1 / p = 1 := by
          dsimp [p']; field_simp [hp0.ne', hpm1.ne']; ring
        rw [← ENNReal.rpow_add _ _ (by simp [hIN_pos]) ENNReal.ofReal_ne_top,
          hsum1, ENNReal.rpow_one]
      conv_lhs at hchain => rw [hpow_split]
      exact (ENNReal.mul_le_mul_iff_right hfac_ne0 hfac_lt_top).mp hchain
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
    hSf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hmono : Monotone fun N : ℕ => fun x : X => ENNReal.ofReal (‖S f x‖ * b N x) := by
    intro m n hmn x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hsup_pt : ∀ x : X,
      (⨆ N : ℕ, ENNReal.ofReal (‖S f x‖ * b N x)) = ‖S f x‖ₑ ^ p := by
    intro x
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (‖S f x‖ ^ (p - 1))
    apply le_antisymm
    · refine iSup_le fun N => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      apply ENNReal.ofReal_le_ofReal
      by_cases hx0 : ‖S f x‖ = 0
      · simp [hx0, Real.zero_rpow hp0.ne']
      · have hxp : 0 < ‖S f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        calc
          ‖S f x‖ * b N x ≤ ‖S f x‖ * ‖S f x‖ ^ (p - 1) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hxp.le
          _ = ‖S f x‖ ^ p := by rw [rpow_one_mul_rpow hxp]; congr 1; ring
    · have hmin_eq : b N₀ x = ‖S f x‖ ^ (p - 1) :=
        min_eq_left (hN₀.trans (by linarith))
      have hval : ENNReal.ofReal (‖S f x‖ * b N₀ x) = ‖S f x‖ₑ ^ p := by
        rw [hmin_eq, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        congr 1
        by_cases hx0 : ‖S f x‖ = 0
        · simp [hx0, Real.zero_rpow hp0.ne']
        · have hxp : 0 < ‖S f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
          rw [rpow_one_mul_rpow hxp]; congr 1; ring
      rw [← hval]
      exact le_iSup (fun N : ℕ => ENNReal.ofReal (‖S f x‖ * b N x)) N₀
  have hmeas_N : ∀ N : ℕ, Measurable fun x : X => ENNReal.ofReal (‖S f x‖ * b N x) :=
    fun N => (hSf_meas.norm.mul (hb_meas N)).ennreal_ofReal
  have hl_eq : ∫⁻ x, ‖S f x‖ₑ ^ p ∂μ = ⨆ N : ℕ, ∫⁻ x, ENNReal.ofReal (‖S f x‖ * b N x) ∂μ := by
    simp_rw [← hsup_pt]
    exact lintegral_iSup hmeas_N hmono
  rw [hl_eq, ENNReal.iSup_rpow_of_pos (by positivity)]
  exact iSup_le hIN_bound

/-- **Exact Self-Adjoint `L^p ↔ L^{p'}` Norm Equivalence (`1 < p < ∞`, `p' = p / (p - 1)`):** -/
theorem selfAdjoint_lp_duality_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S : (X → ℂ) → (X → ℂ))
    (hS_map : ∀ f, IsBoundedMeas f → Measurable (S f) ∧ Integrable (S f) μ)
    (hS_symm : ∀ f g, IsBoundedMeas f → IsBoundedMeas g →
      ∫ x, S f x * star (g x) ∂μ = ∫ x, f x * star (S g x) ∂μ)
    {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M) :
    (∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ) ↔
    (∀ g, IsBoundedMeas g →
      eLpNorm (S g) (ENNReal.ofReal (p / (p - 1))) μ ≤
        ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ) := by
  have hpm1 : 0 < p - 1 := by linarith
  have hp' : 1 < p / (p - 1) := by rw [one_lt_div hpm1]; linarith
  have hinv : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
    have hne : p / (p - 1) - 1 ≠ 0 := by linarith
    field_simp [hpm1.ne', hne]; ring
  constructor
  · intro h
    have h' := selfAdjoint_lp_of_lp_conj μ S hS_map hS_symm hp' hM
    rw [hinv] at h'
    exact h' h
  · exact selfAdjoint_lp_of_lp_conj μ S hS_map hS_symm hp hM

/-! ## 4. Kolmogorov Weak-`(q, q)` Set Bound, Lorentz `L^{q', 1} → L^{q'}`, and Two-Sided Upper Synthesis -/

/-- Kolmogorov's set-integral lemma for weak-type `(q, q)` (`q > 1`). -/
theorem kolmogorov_set_lintegral_of_weakType {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {h : X → ℂ} (hh : Measurable h) {q C_q : ℝ} (hq : 1 < q) (hC : 0 ≤ C_q) {J : ℝ} (hJ : 0 ≤ J)
    (hweak : ∀ s > (0 : ℝ), μ {x | s < ‖h x‖} ≤ ENNReal.ofReal (C_q / s ^ q * J))
    {A : Set X} (_hA : MeasurableSet A) (hA_fin : μ A < ⊤) :
    ∫⁻ x in A, ‖h x‖ₑ ∂μ ≤
      ENNReal.ofReal (q / (q - 1) * C_q ^ (1 / q) * J ^ (1 / q)) * (μ A) ^ (1 - 1 / q) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have h1q : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one hq0]; exact hq
  by_cases hA0 : μ A = 0
  · have hzero : ∫⁻ x in A, ‖h x‖ₑ ∂μ = 0 := by simp [Measure.restrict_eq_zero.mpr hA0]
    rw [hzero]; exact zero_le
  by_cases hCJ : C_q * J = 0
  · have htail0 : ∀ s > (0 : ℝ), (μ.restrict A) {x | s < ‖h x‖} = 0 := by
      intro s hs
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hh.norm)]
      refine le_antisymm ((measure_mono inter_subset_left).trans ?_) zero_le
      have hw := hweak s hs
      have hz : C_q / s ^ q * J = 0 := by
        calc C_q / s ^ q * J = (C_q * J) / s ^ q := by ring
          _ = 0 := by rw [hCJ, zero_div]
      simpa [hz] using hw
    have hl := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul (μ.restrict A)
      (Filter.Eventually.of_forall fun x => norm_nonneg (h x))
      hh.norm.aemeasurable zero_lt_one
    have hnorm1 : ∫⁻ x in A, ‖h x‖ₑ ∂μ = ∫⁻ x in A, ENNReal.ofReal (‖h x‖ ^ (1 : ℝ)) ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [Real.rpow_one, ofReal_norm]
    rw [hnorm1, hl]
    have hz_int : (∫⁻ t in Ioi (0 : ℝ),
        (μ.restrict A) {a | t < ‖h a‖} * ENNReal.ofReal (t ^ ((1 : ℝ) - 1))) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans lintegral_zero
      rw [htail0 t ht, zero_mul]
    rw [hz_int, mul_zero]; exact zero_le
  · have hCJ_pos : 0 < C_q * J := lt_of_le_of_ne (mul_nonneg hC hJ) (Ne.symm hCJ)
    have hC_pos : 0 < C_q := by
      rcases eq_or_lt_of_le hC with rfl | hc
      · simp at hCJ_pos
      · exact hc
    have hJ_pos : 0 < J := by
      rcases eq_or_lt_of_le hJ with rfl | hj
      · simp at hCJ_pos
      · exact hj
    set mA : ℝ := (μ A).toReal
    have hmA_pos : 0 < mA := ENNReal.toReal_pos hA0 hA_fin.ne
    set s₀ : ℝ := C_q ^ (1 / q) * J ^ (1 / q) * mA ^ (-1 / q)
    have hs₀_pos : 0 < s₀ := by positivity
    have hs₀_pow : s₀ ^ q = C_q * J / mA := by
      dsimp [s₀]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul hJ_pos.le, ← Real.rpow_mul hmA_pos.le,
        one_div_mul_cancel hq0.ne',
        show -1 / q * q = -1 by field_simp [hq0.ne'],
        Real.rpow_one, Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
    have hl := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul (μ.restrict A)
      (Filter.Eventually.of_forall fun x => norm_nonneg (h x))
      hh.norm.aemeasurable zero_lt_one
    have hnorm1 : ∫⁻ x in A, ‖h x‖ₑ ∂μ =
        ∫⁻ s in Ioi (0 : ℝ), (μ.restrict A) {x | s < ‖h x‖} := by
      calc
        ∫⁻ x in A, ‖h x‖ₑ ∂μ = ∫⁻ x in A, ENNReal.ofReal (‖h x‖ ^ (1 : ℝ)) ∂μ := by
          refine lintegral_congr fun x => ?_
          rw [Real.rpow_one, ofReal_norm]
        _ = ENNReal.ofReal 1 * ∫⁻ s in Ioi (0 : ℝ),
              (μ.restrict A) {x | s < ‖h x‖} * ENNReal.ofReal (s ^ ((1 : ℝ) - 1)) := hl
        _ = ∫⁻ s in Ioi (0 : ℝ), (μ.restrict A) {x | s < ‖h x‖} := by simp
    rw [hnorm1]
    have hIoi_union : Ioi (0 : ℝ) = Ioc 0 s₀ ∪ Ioi s₀ := (Ioc_union_Ioi_eq_Ioi hs₀_pos.le).symm
    rw [hIoi_union, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have hp1 : ∫⁻ s in Ioc (0 : ℝ) s₀, (μ.restrict A) {x | s < ‖h x‖} ≤
        ENNReal.ofReal (s₀ * mA) := by
      calc
        ∫⁻ s in Ioc (0 : ℝ) s₀, (μ.restrict A) {x | s < ‖h x‖}
            ≤ ∫⁻ _s in Ioc (0 : ℝ) s₀, μ A := by
              refine setLIntegral_mono measurable_const fun s _ => ?_
              rw [Measure.restrict_apply (measurableSet_lt measurable_const hh.norm)]
              exact measure_mono inter_subset_right
        _ = μ A * volume (Ioc (0 : ℝ) s₀) := by simp
        _ = ENNReal.ofReal (s₀ * mA) := by
              rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_toReal hA_fin.ne,
                ← ENNReal.ofReal_mul hmA_pos.le, mul_comm]
    have hp2 : ∫⁻ s in Ioi s₀, (μ.restrict A) {x | s < ‖h x‖} ≤
        ENNReal.ofReal (C_q * J * (s₀ ^ (1 - q) / (q - 1))) := by
      calc
        ∫⁻ s in Ioi s₀, (μ.restrict A) {x | s < ‖h x‖}
            ≤ ∫⁻ s in Ioi s₀, ENNReal.ofReal (C_q * J * s ^ (-q)) := by
              refine setLIntegral_mono (((measurable_id.pow_const _).const_mul _).ennreal_ofReal)
                fun s hs => ?_
              change s₀ < s at hs
              rw [Measure.restrict_apply (measurableSet_lt measurable_const hh.norm)]
              refine (measure_mono inter_subset_left).trans ((hweak s (hs₀_pos.trans hs)).trans ?_)
              apply le_of_eq; congr 1
              rw [Real.rpow_neg (hs₀_pos.trans hs).le, div_eq_mul_inv]; ring
        _ = ENNReal.ofReal (C_q * J * (s₀ ^ (1 - q) / (q - 1))) := by
              have hexp : -q < -1 := by linarith
              have hint : IntegrableOn (fun s : ℝ => C_q * J * s ^ (-q)) (Ioi s₀) :=
                (integrableOn_Ioi_rpow_of_lt hexp hs₀_pos).const_mul _
              have hnn : 0 ≤ᵐ[volume.restrict (Ioi s₀)] fun s : ℝ => C_q * J * s ^ (-q) := by
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                have hsp : 0 ≤ s ^ (-q) := Real.rpow_nonneg (hs₀_pos.trans hs).le _
                positivity
              rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, MeasureTheory.integral_const_mul,
                integral_Ioi_rpow_of_lt hexp hs₀_pos]
              congr 1
              have he1 : -q + 1 = 1 - q := by ring
              rw [he1]
              field_simp [hqm1.ne', (show 1 - q ≠ 0 by linarith)]
              ring
    calc
      (∫⁻ s in Ioc (0 : ℝ) s₀, (μ.restrict A) {x | s < ‖h x‖}) +
          ∫⁻ s in Ioi s₀, (μ.restrict A) {x | s < ‖h x‖}
          ≤ ENNReal.ofReal (s₀ * mA) + ENNReal.ofReal (C_q * J * (s₀ ^ (1 - q) / (q - 1))) :=
            add_le_add hp1 hp2
      _ = ENNReal.ofReal (q / (q - 1) * C_q ^ (1 / q) * J ^ (1 / q)) * (μ A) ^ (1 - 1 / q) := by
            have hmA_eq : (μ A) ^ (1 - 1 / q) = ENNReal.ofReal (mA ^ (1 - 1 / q)) := by
              conv_lhs => rw [← ENNReal.ofReal_toReal hA_fin.ne]
              exact ENNReal.ofReal_rpow_of_nonneg hmA_pos.le h1q.le
            rw [hmA_eq, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have ht1 : s₀ * mA = C_q ^ (1 / q) * J ^ (1 / q) * mA ^ (1 - 1 / q) := by
              dsimp [s₀]
              rw [mul_assoc, ← Real.rpow_add_one hmA_pos.ne']
              congr 2; ring
            have ht2 : C_q * J * s₀ ^ (1 - q) = s₀ * mA := by
              have h1 : s₀ ^ (1 - q) = s₀ * (s₀ ^ q)⁻¹ := by
                rw [show 1 - q = 1 + (-q) by ring, Real.rpow_add hs₀_pos, Real.rpow_one,
                  Real.rpow_neg hs₀_pos.le]
              rw [h1, hs₀_pow]
              field_simp [hCJ_pos.ne', hmA_pos.ne']
            calc
              s₀ * mA + C_q * J * (s₀ ^ (1 - q) / (q - 1))
                  = s₀ * mA + (C_q * J * s₀ ^ (1 - q)) / (q - 1) := by ring
              _ = s₀ * mA * (1 + 1 / (q - 1)) := by rw [ht2]; ring
              _ = s₀ * mA * (q / (q - 1)) := by congr 1; field_simp [hqm1.ne']; ring
              _ = q / (q - 1) * C_q ^ (1 / q) * J ^ (1 / q) * mA ^ (1 - 1 / q) := by
                    rw [ht1]; ring

/-- **Lorentz `L^{q', 1}(μ) → L^{q'}(μ)` Duality Bound (`q > 1`, `p_- = q / (q - 1)`):** -/
theorem lorentz_duality_bound_of_weakType {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S : (X → ℂ) → (X → ℂ))
    (hS_map : ∀ f, IsBoundedMeas f → Measurable (S f) ∧ Integrable (S f) μ)
    (hS_symm : ∀ f g, IsBoundedMeas f → IsBoundedMeas g →
      ∫ x, S f x * star (g x) ∂μ = ∫ x, f x * star (S g x) ∂μ)
    {q C_q : ℝ} (hq : 1 < q) (hC : 0 ≤ C_q)
    (hweak : ∀ g, IsBoundedMeas g → ∀ s > (0 : ℝ),
      μ {x | s < ‖S g x‖} ≤ ENNReal.ofReal (C_q / s ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ) :
    ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal (q / (q - 1))) μ ≤
        ENNReal.ofReal (C_q ^ (1 / q)) *
          (ENNReal.ofReal (q / (q - 1)) *
            ∫⁻ lam in Ioi (0 : ℝ), (μ {x | lam < ‖f x‖}) ^ ((q - 1) / q)) := by
  intro f hf
  set p_m : ℝ := q / (q - 1)
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hp_m : 1 < p_m := by dsimp [p_m]; rw [one_lt_div hqm1]; linarith
  have hp_m0 : 0 < p_m := by linarith
  have hpm1 : 0 < p_m - 1 := by linarith
  have hp_conj : p_m / (p_m - 1) = q := by
    dsimp [p_m]; field_simp [hqm1.ne', hpm1.ne']; ring
  have hexp_eq : 1 - 1 / q = (q - 1) / q := by field_simp [hq0.ne']
  obtain ⟨hSf_meas, hSf_int⟩ := hS_map f hf
  let b : ℕ → X → ℝ := fun N x => min (‖S f x‖ ^ (p_m - 1)) ((N : ℝ) + 1)
  let g : ℕ → X → ℂ := fun N x =>
    if S f x = 0 then 0 else ((b N x : ℝ) : ℂ) * (S f x / (‖S f x‖ : ℂ))
  have hb_nn : ∀ N x, 0 ≤ b N x := fun _ _ =>
    le_min (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  have hb_meas : ∀ N, Measurable (b N) := fun _ =>
    (hSf_meas.norm.pow_const (p_m - 1)).min measurable_const
  have hg_bm : ∀ N, IsBoundedMeas (g N) := by
    intro N
    have hgm : Measurable (g N) := by
      refine Measurable.ite (measurableSet_eq_fun hSf_meas measurable_const) measurable_const ?_
      exact (Complex.measurable_ofReal.comp (hb_meas N)).mul
        (hSf_meas.div (Complex.measurable_ofReal.comp hSf_meas.norm))
    refine ⟨hgm, (N : ℝ) + 1, by positivity, fun x => ?_⟩
    dsimp [g]; split_ifs with h0
    · simp; positivity
    · have hnx : 0 < ‖S f x‖ := norm_pos_iff.mpr h0
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn N x),
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnx, div_self hnx.ne', mul_one]
      exact min_le_right _ _
  have hg_norm : ∀ N x, ‖g N x‖ = b N x := by
    intro N x; dsimp [g]; split_ifs with h0
    · simp [b, h0, Real.zero_rpow hpm1.ne']; positivity
    · have hnx : 0 < ‖S f x‖ := norm_pos_iff.mpr h0
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn N x),
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnx, div_self hnx.ne', mul_one]
  have hpair_pt : ∀ N x, S f x * star (g N x) = ((‖S f x‖ * b N x : ℝ) : ℂ) := by
    intro N x; dsimp [g]; split_ifs with h0
    · simp [h0]
    · have hnx : (‖S f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [map_mul, Complex.conj_ofReal, map_div₀, Complex.conj_ofReal]
      calc
        S f x * ((b N x : ℂ) * (star (S f x) / (‖S f x‖ : ℂ)))
            = (b N x : ℂ) * ((S f x * star (S f x)) / (‖S f x‖ : ℂ)) := by ring
        _ = (b N x : ℂ) * (((‖S f x‖ : ℂ) ^ 2) / (‖S f x‖ : ℂ)) := by
              rw [show star (S f x) = (starRingEnd ℂ) (S f x) from rfl,
                Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        _ = (b N x : ℂ) * (‖S f x‖ : ℂ) := by congr 1; field_simp [hnx]
        _ = ((‖S f x‖ * b N x : ℝ) : ℂ) := by push_cast; ring
  have hb_rpow_le : ∀ N x, (b N x) ^ q ≤ ‖S f x‖ * b N x := by
    intro N x
    by_cases hb0 : b N x = 0
    · rw [hb0, Real.zero_rpow hq0.ne', mul_zero]
    · have hbp : 0 < b N x := lt_of_le_of_ne (hb_nn N x) (Ne.symm hb0)
      have hle : b N x ≤ ‖S f x‖ ^ (p_m - 1) := min_le_left _ _
      have hsfx_pos : 0 < ‖S f x‖ := by
        by_contra hc
        have h0 : ‖S f x‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
        rw [h0, Real.zero_rpow hpm1.ne'] at hle
        linarith
      have h1 : (b N x) ^ (1 / (p_m - 1)) ≤ ‖S f x‖ := by
        calc
          (b N x) ^ (1 / (p_m - 1)) ≤ (‖S f x‖ ^ (p_m - 1)) ^ (1 / (p_m - 1)) :=
            Real.rpow_le_rpow hbp.le hle (by positivity)
          _ = ‖S f x‖ := by
            rw [← Real.rpow_mul hsfx_pos.le, mul_one_div_cancel hpm1.ne', Real.rpow_one]
      have hq_eq : q = 1 / (p_m - 1) + 1 := by rw [← hp_conj]; field_simp [hpm1.ne']; ring
      rw [hq_eq, Real.rpow_add_one hbp.ne']
      exact mul_le_mul_of_nonneg_right h1 hbp.le
  set L_lor : ℝ≥0∞ :=
    ENNReal.ofReal p_m * ∫⁻ lam in Ioi (0 : ℝ), (μ {x | lam < ‖f x‖}) ^ ((q - 1) / q)
  have hIN_bound : ∀ N : ℕ,
      (∫⁻ x, ENNReal.ofReal (‖S f x‖ * b N x) ∂μ) ^ (1 / p_m) ≤
        ENNReal.ofReal (C_q ^ (1 / q)) * L_lor := by
    intro N
    set IN_real : ℝ := ∫ x, ‖S f x‖ * b N x ∂μ
    have hprod_int : Integrable (fun x => ‖S f x‖ * b N x) μ := by
      refine Integrable.mono' (hSf_int.norm.mul_const ((N : ℝ) + 1))
        (hSf_meas.norm.mul (hb_meas N)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hb_nn N x))]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
    have hIN_nn : 0 ≤ IN_real :=
      integral_nonneg fun x => mul_nonneg (norm_nonneg _) (hb_nn N x)
    have hIN_eq : ∫⁻ x, ENNReal.ofReal (‖S f x‖ * b N x) ∂μ = ENNReal.ofReal IN_real := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hprod_int
        (Filter.Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (hb_nn N x))
    rw [hIN_eq]
    by_cases hIN0 : IN_real = 0
    · rw [hIN0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    · have hIN_pos : 0 < IN_real := lt_of_le_of_ne hIN_nn (Ne.symm hIN0)
      obtain ⟨hSg_meas, _⟩ := hS_map (g N) (hg_bm N)
      have hgq_le : ∫⁻ x, ‖g N x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal IN_real := by
        rw [← hIN_eq]
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm, hg_norm N x, ENNReal.ofReal_rpow_of_nonneg (hb_nn N x) hq0.le]
        exact ENNReal.ofReal_le_ofReal (hb_rpow_le N x)
      have hweak_IN : ∀ s > (0 : ℝ),
          μ {x | s < ‖S (g N) x‖} ≤ ENNReal.ofReal (C_q / s ^ q * IN_real) := by
        intro s hs
        have hw := hweak (g N) (hg_bm N) s hs
        calc
          μ {x | s < ‖S (g N) x‖}
              ≤ ENNReal.ofReal (C_q / s ^ q) * ∫⁻ x, ‖g N x‖ₑ ^ q ∂μ := hw
          _ ≤ ENNReal.ofReal (C_q / s ^ q) * ENNReal.ofReal IN_real := by gcongr
          _ = ENNReal.ofReal (C_q / s ^ q * IN_real) :=
                (ENNReal.ofReal_mul (by positivity)).symm
      have hlayer_f : ∫⁻ x, ‖f x‖ₑ * ‖S (g N) x‖ₑ ∂μ =
          ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ x in {x | lam < ‖f x‖}, ‖S (g N) x‖ₑ ∂μ := by
        let ν := μ.withDensity (fun x => ‖S (g N) x‖ₑ)
        have h1 := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul ν
          (Filter.Eventually.of_forall fun x => norm_nonneg (f x))
          hf.1.norm.aemeasurable zero_lt_one
        have hl : ∫⁻ x, ‖f x‖ₑ * ‖S (g N) x‖ₑ ∂μ =
            ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ (1 : ℝ)) ∂ν := by
          dsimp [ν]
          rw [lintegral_withDensity_eq_lintegral_mul₀ hSg_meas.eNorm.aemeasurable
            ((hf.1.norm.pow_const (1 : ℝ)).ennreal_ofReal.aemeasurable)]
          refine lintegral_congr fun x => ?_
          dsimp only [Pi.mul_apply]
          rw [Real.rpow_one, ofReal_norm, mul_comm]
        rw [hl, h1]
        simp only [ENNReal.ofReal_one, one_mul, sub_self, Real.rpow_zero, mul_one]
        refine setLIntegral_congr_fun measurableSet_Ioi fun lam _ => ?_
        have hS_lam : MeasurableSet {x : X | lam < ‖f x‖} := measurableSet_lt measurable_const hf.1.norm
        rw [withDensity_apply _ hS_lam]
      have hsym := hS_symm f (g N) hf (hg_bm N)
      have hlhs_c : ∫ x, S f x * star (g N x) ∂μ = (IN_real : ℂ) := by
        simp_rw [hpair_pt N]
        exact Complex.ofRealCLM.integral_comp_comm hprod_int
      have hineq1 : ENNReal.ofReal IN_real ≤ ∫⁻ x, ‖f x‖ₑ * ‖S (g N) x‖ₑ ∂μ := by
        have hnorm_eq : IN_real = ‖∫ x, f x * star (S (g N) x) ∂μ‖ := by
          rw [← hsym, hlhs_c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hIN_nn]
        rw [hnorm_eq]
        calc
          ENNReal.ofReal ‖∫ x, f x * star (S (g N) x) ∂μ‖
              = ‖∫ x, f x * star (S (g N) x) ∂μ‖ₑ := ofReal_norm _
          _ ≤ ∫⁻ x, ‖f x * star (S (g N) x)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ x, ‖f x‖ₑ * ‖S (g N) x‖ₑ ∂μ :=
                lintegral_congr fun x => enorm_mul_star_eq _ _
      have hmeas_lam : AEMeasurable (fun lam : ℝ => (μ {x | lam < ‖f x‖}) ^ ((q - 1) / q))
          (volume.restrict (Ioi 0)) := by
        have hant : Antitone fun lam : ℝ => (μ {x | lam < ‖f x‖}) ^ ((q - 1) / q) :=
          fun _ _ hab => ENNReal.rpow_le_rpow (measure_mono fun _ hx => hab.trans_lt hx)
            (by positivity)
        exact hant.measurable.aemeasurable
      have hchain : ENNReal.ofReal IN_real ≤
          (ENNReal.ofReal IN_real) ^ (1 / q) * (ENNReal.ofReal (C_q ^ (1 / q)) * L_lor) := by
        calc
          ENNReal.ofReal IN_real
              ≤ ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ x in {x | lam < ‖f x‖}, ‖S (g N) x‖ₑ ∂μ :=
                hineq1.trans_eq hlayer_f
          _ ≤ ∫⁻ lam in Ioi (0 : ℝ),
                ENNReal.ofReal (p_m * C_q ^ (1 / q) * IN_real ^ (1 / q)) *
                  (μ {x | lam < ‖f x‖}) ^ ((q - 1) / q) := by
                refine setLIntegral_mono_ae (hmeas_lam.const_mul _)
                  (Filter.Eventually.of_forall fun lam _ => ?_)
                rw [← hexp_eq]
                exact kolmogorov_set_lintegral_of_weakType μ hSg_meas hq hC hIN_nn hweak_IN
                  (measurableSet_lt measurable_const hf.1.norm) (measure_lt_top μ _)
          _ = ENNReal.ofReal (p_m * C_q ^ (1 / q) * IN_real ^ (1 / q)) *
                ∫⁻ lam in Ioi (0 : ℝ), (μ {x | lam < ‖f x‖}) ^ ((q - 1) / q) :=
                lintegral_const_mul'' _ hmeas_lam
          _ = (ENNReal.ofReal IN_real) ^ (1 / q) * (ENNReal.ofReal (C_q ^ (1 / q)) * L_lor) := by
                dsimp [L_lor]
                rw [ENNReal.ofReal_rpow_of_pos hIN_pos,
                  show p_m * C_q ^ (1 / q) * IN_real ^ (1 / q) =
                    IN_real ^ (1 / q) * (C_q ^ (1 / q) * p_m) by ring,
                  ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
                ring
      have hfac_ne0 : (ENNReal.ofReal IN_real) ^ (1 / q) ≠ 0 := by
        rw [ENNReal.ofReal_rpow_of_pos hIN_pos]
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hIN_pos _)).ne'
      have hfac_lt_top : (ENNReal.ofReal IN_real) ^ (1 / q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
      have hpow_split : ENNReal.ofReal IN_real =
          (ENNReal.ofReal IN_real) ^ (1 / q) * (ENNReal.ofReal IN_real) ^ (1 / p_m) := by
        have hsum1 : 1 / q + 1 / p_m = 1 := by
          dsimp [p_m]; field_simp [hq0.ne', hqm1.ne']; ring
        rw [← ENNReal.rpow_add _ _ (by simp [hIN_pos]) ENNReal.ofReal_ne_top, hsum1, ENNReal.rpow_one]
      conv_lhs at hchain => rw [hpow_split]
      exact (ENNReal.mul_le_mul_iff_right hfac_ne0 hfac_lt_top).mp hchain
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp_m0]) ENNReal.ofReal_ne_top
    hSf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp_m0.le]
  have hmono : Monotone fun N : ℕ => fun x : X => ENNReal.ofReal (‖S f x‖ * b N x) := by
    intro m n hmn x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hsup_pt : ∀ x : X,
      (⨆ N : ℕ, ENNReal.ofReal (‖S f x‖ * b N x)) = ‖S f x‖ₑ ^ p_m := by
    intro x
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (‖S f x‖ ^ (p_m - 1))
    apply le_antisymm
    · refine iSup_le fun N => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_m0.le]
      apply ENNReal.ofReal_le_ofReal
      by_cases hx0 : ‖S f x‖ = 0
      · simp [hx0, Real.zero_rpow hp_m0.ne']
      · have hxp : 0 < ‖S f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        calc
          ‖S f x‖ * b N x ≤ ‖S f x‖ * ‖S f x‖ ^ (p_m - 1) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hxp.le
          _ = ‖S f x‖ ^ p_m := by rw [rpow_one_mul_rpow hxp]; congr 1; ring
    · have hmin_eq : b N₀ x = ‖S f x‖ ^ (p_m - 1) := min_eq_left (hN₀.trans (by linarith))
      have hval : ENNReal.ofReal (‖S f x‖ * b N₀ x) = ‖S f x‖ₑ ^ p_m := by
        rw [hmin_eq, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_m0.le]
        congr 1
        by_cases hx0 : ‖S f x‖ = 0
        · simp [hx0, Real.zero_rpow hp_m0.ne']
        · have hxp : 0 < ‖S f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
          rw [rpow_one_mul_rpow hxp]; congr 1; ring
      rw [← hval]
      exact le_iSup (fun N : ℕ => ENNReal.ofReal (‖S f x‖ * b N x)) N₀
  have hmeas_N : ∀ N : ℕ, Measurable fun x : X => ENNReal.ofReal (‖S f x‖ * b N x) :=
    fun N => (hSf_meas.norm.mul (hb_meas N)).ennreal_ofReal
  have hl_eq : ∫⁻ x, ‖S f x‖ₑ ^ p_m ∂μ = ⨆ N : ℕ, ∫⁻ x, ENNReal.ofReal (‖S f x‖ * b N x) ∂μ := by
    simp_rw [← hsup_pt]; exact lintegral_iSup hmeas_N hmono
  rw [hl_eq, ENNReal.iSup_rpow_of_pos (by positivity)]
  exact iSup_le hIN_bound

/-- Explicit upper-endpoint Marcinkiewicz constant across `2 ≤ p < q` (using the exact bound
`(q - p)^{-1/p} ≤ exp(1 / 4) · (q - p)^{-1/q}` for `0 < q - p ≤ 1`). -/
def marcinkiewiczUpperConst (r₀ q M₀ C_q : ℝ) : ℝ :=
  (2 ^ r₀ * q * M₀ / (2 - r₀) + 2 ^ q * q * (C_q + 1)) ^ (1 / (2 : ℝ)) *
    max (Real.exp (1 / 4 : ℝ)) ((q - 2) ^ (1 / (2 : ℝ)))

private theorem marcinkiewicz_prefactor_root_bound {r₀ q M₀ C_q : ℝ}
    (_hr₀ : 1 < r₀) (hr₀2 : r₀ < 2) (hq : 2 < q) (hM₀ : 0 < M₀) (hC : 0 ≤ C_q) :
    0 < marcinkiewiczUpperConst r₀ q M₀ C_q ∧
      ∀ {p : ℝ}, 2 ≤ p → p < q →
        (2 ^ r₀ * p * M₀ / (p - r₀) + 2 ^ q * p * C_q / (q - p)) ^ (1 / p) ≤
          marcinkiewiczUpperConst r₀ q M₀ C_q * (q - p) ^ (-1 / q) := by
  unfold marcinkiewiczUpperConst
  set B_hi : ℝ := 2 ^ r₀ * q * M₀ / (2 - r₀) + 2 ^ q * q * (C_q + 1)
  set scale_q : ℝ := max (Real.exp (1 / 4 : ℝ)) ((q - 2) ^ (1 / (2 : ℝ)))
  have hq0 : 0 < q := by linarith
  have hBhi_gt1 : 1 < B_hi := by
    dsimp [B_hi]
    have h1 : 0 < 2 ^ r₀ * q * M₀ / (2 - r₀) := div_pos (by positivity) (by linarith)
    have h2q : (4 : ℝ) < 2 ^ q := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ < 2 ^ q := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hq
    have hc1 : 1 ≤ C_q + 1 := by linarith
    have h2 : 8 < 2 ^ q * q * (C_q + 1) := by
      calc
        (8 : ℝ) < 2 ^ q * q * 1 := by nlinarith
        _ ≤ 2 ^ q * q * (C_q + 1) := mul_le_mul_of_nonneg_left hc1 (by positivity)
    linarith
  have hscale_pos : 0 < scale_q :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨mul_pos (Real.rpow_pos_of_pos (by linarith) _) hscale_pos, ?_⟩
  intro p hp2 hpq
  have hp0 : 0 < p := by linarith
  have hqp_pos : 0 < q - p := by linarith
  have hpref_le :
      2 ^ r₀ * p * M₀ / (p - r₀) + 2 ^ q * p * C_q / (q - p) ≤
        B_hi * max 1 (1 / (q - p)) := by
    have ht1 : 2 ^ r₀ * p * M₀ / (p - r₀) ≤ 2 ^ r₀ * q * M₀ / (2 - r₀) := by
      calc
        2 ^ r₀ * p * M₀ / (p - r₀)
            ≤ (2 ^ r₀ * q * M₀) / (p - r₀) := by
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpq.le (by positivity)) hM₀.le
        _ ≤ (2 ^ r₀ * q * M₀) / (2 - r₀) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have ht2 : 2 ^ q * p * C_q / (q - p) ≤ 2 ^ q * q * (C_q + 1) * (1 / (q - p)) := by
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hqp_pos.le
      have hpc : p * C_q ≤ q * (C_q + 1) := by nlinarith
      calc
        2 ^ q * p * C_q = 2 ^ q * (p * C_q) := by ring
        _ ≤ 2 ^ q * (q * (C_q + 1)) := mul_le_mul_of_nonneg_left hpc (by positivity)
        _ = 2 ^ q * q * (C_q + 1) := by ring
    have hm1 : 1 ≤ max 1 (1 / (q - p)) := le_max_left _ _
    have hm2 : 1 / (q - p) ≤ max 1 (1 / (q - p)) := le_max_right _ _
    calc
      2 ^ r₀ * p * M₀ / (p - r₀) + 2 ^ q * p * C_q / (q - p)
          ≤ (2 ^ r₀ * q * M₀ / (2 - r₀)) * 1 +
              2 ^ q * q * (C_q + 1) * (1 / (q - p)) := by linarith
      _ ≤ (2 ^ r₀ * q * M₀ / (2 - r₀)) * max 1 (1 / (q - p)) +
            2 ^ q * q * (C_q + 1) * max 1 (1 / (q - p)) :=
            add_le_add (mul_le_mul_of_nonneg_left hm1 (by positivity))
              (mul_le_mul_of_nonneg_left hm2 (by positivity))
      _ = B_hi * max 1 (1 / (q - p)) := by dsimp [B_hi]; ring
  have hB_root : B_hi ^ (1 / p) ≤ B_hi ^ (1 / (2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hBhi_gt1.le (one_div_le_one_div_of_le (by norm_num) hp2)
  have hqp_root : (max 1 (1 / (q - p))) ^ (1 / p) ≤ scale_q * (q - p) ^ (-1 / q) := by
    by_cases hqp1 : q - p ≤ 1
    · -- Exact identity: `(q - p)^{-1/p} = exp(((q - p)/(p q)) log(1/(q - p))) * (q - p)^{-1/q}`,
      -- and for `x = q - p ∈ (0, 1]`, `x log(1/x) ≤ x * (1/x - 1) = 1 - x < 1`, so exponent `≤ 1 / 4`!
      have h1ge : 1 ≤ 1 / (q - p) := one_le_div hqp_pos |>.mpr hqp1
      rw [max_eq_right h1ge, one_div, Real.inv_rpow hqp_pos.le, ← Real.rpow_neg hqp_pos.le]
      have hxlog : (q - p) * Real.log (1 / (q - p)) ≤ 1 := by
        have hlog_le := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hqp_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog_le hqp_pos.le
        have hrhs : (q - p) * (1 / (q - p) - 1) = 1 - (q - p) := by
          field_simp [hqp_pos.ne']
        linarith
      have hpq_ge4 : 4 ≤ p * q := by nlinarith
      have hexp_bound : ((q - p) / (p * q)) * Real.log (1 / (q - p)) ≤ 1 / 4 := by
        calc
          ((q - p) / (p * q)) * Real.log (1 / (q - p))
              = ((q - p) * Real.log (1 / (q - p))) / (p * q) := by ring
          _ ≤ 1 / (p * q) := div_le_div_of_nonneg_right hxlog (by positivity)
          _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpq_ge4
      have hrp_split : (q - p) ^ (-(1 / p)) =
          Real.exp (((q - p) / (p * q)) * Real.log (1 / (q - p))) * (q - p) ^ (-1 / q) := by
        have h1 : (q - p) ^ (-(1 / p)) = (q - p) ^ (-((q - p) / (p * q))) * (q - p) ^ (-1 / q) := by
          rw [← Real.rpow_add hqp_pos]
          congr 1; field_simp [hp0.ne', hq0.ne']; ring
        rw [h1]
        congr 1
        rw [Real.rpow_def_of_pos hqp_pos, one_div, Real.log_inv]
        congr 1; ring
      rw [hrp_split]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hqp_pos.le _)
      exact (Real.exp_le_exp.mpr hexp_bound).trans (le_max_left _ _)
    · have hqp_gt1 : 1 < q - p := lt_of_not_ge hqp1
      have h1le : 1 / (q - p) ≤ 1 := div_le_one hqp_pos |>.mpr hqp_gt1.le
      rw [max_eq_left h1le, Real.one_rpow]
      have h1 : (q - p) ^ (1 / q) ≤ scale_q := by
        dsimp [scale_q]
        refine le_trans ?_ (le_max_right _ _)
        calc
          (q - p) ^ (1 / q) ≤ (q - 2) ^ (1 / q) :=
            Real.rpow_le_rpow hqp_pos.le (by linarith) (by positivity)
          _ ≤ (q - 2) ^ (1 / (2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (one_div_le_one_div_of_le (by norm_num) hq.le)
      have h3 : (1 : ℝ) = (q - p) ^ (1 / q) * (q - p) ^ (-1 / q) := by
        rw [← Real.rpow_add hqp_pos, show 1 / q + -1 / q = 0 by ring, Real.rpow_zero]
      calc
        (1 : ℝ) = (q - p) ^ (1 / q) * (q - p) ^ (-1 / q) := h3
        _ ≤ scale_q * (q - p) ^ (-1 / q) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hqp_pos.le _)
  calc
    (2 ^ r₀ * p * M₀ / (p - r₀) + 2 ^ q * p * C_q / (q - p)) ^ (1 / p)
        ≤ (B_hi * max 1 (1 / (q - p))) ^ (1 / p) :=
          Real.rpow_le_rpow
            (add_nonneg (div_nonneg (by positivity) (by linarith))
              (div_nonneg (by positivity) hqp_pos.le))
            hpref_le (by positivity)
    _ = B_hi ^ (1 / p) * (max 1 (1 / (q - p))) ^ (1 / p) :=
          Real.mul_rpow (by linarith) (by positivity)
    _ ≤ (B_hi ^ (1 / (2 : ℝ)) * scale_q) * (q - p) ^ (-1 / q) := by
          rw [mul_assoc]
          exact mul_le_mul hB_root hqp_root
            (Real.rpow_nonneg (le_max_left 1 (1 / (q - p)) |>.trans' zero_le_one) _)
            (Real.rpow_nonneg (by linarith) _)

/-- **Master Self-Adjoint Two-Sided `(q - p)^{-1/q}` and `(p - q')^{-1/q}` Upper Synthesis:** -/
theorem selfAdjoint_marcinkiewicz_two_sided_upper {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S : (X → ℂ) → (X → ℂ))
    (hS_meas : ∀ f, IsBoundedMeas f → Measurable (S f))
    (hS_sub : ∀ f, IsBoundedMeas f → ∀ t > (0 : ℝ), ∀ᵐ x ∂μ,
      ‖S f x‖ ≤ ‖S ({y | t < ‖f y‖}.indicator f) x‖ + ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖)
    (hS_symm : ∀ f g, IsBoundedMeas f → IsBoundedMeas g →
      ∫ x, S f x * star (g x) ∂μ = ∫ x, f x * star (S g x) ∂μ)
    (hL2 : ∀ g, IsBoundedMeas g →
      ∫⁻ x, ‖S g x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
    {q C_q : ℝ} (hq : 2 < q) (hC : 0 ≤ C_q)
    (hweak : ∀ g, IsBoundedMeas g → ∀ t > (0 : ℝ),
      μ {x | t < ‖S g x‖} ≤ ENNReal.ofReal (C_q / t ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ) :
    (∀ {p : ℝ}, 2 < p → p < q → ∀ f, IsBoundedMeas f →
      ∫⁻ x, ‖S f x‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal (4 * p / (p - 2) + 2 ^ q * p * C_q / (q - p)) *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ∧
    (∃ K_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < q → ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K_plus * (q - p) ^ (-1 / q)) * eLpNorm f (ENNReal.ofReal p) μ) ∧
    (∃ K_minus > (0 : ℝ), ∀ {p : ℝ}, q / (q - 1) < p → p ≤ 2 → ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K_minus * (p - q / (q - 1)) ^ (-1 / q)) *
          eLpNorm f (ENNReal.ofReal p) μ) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hS_map : ∀ f, IsBoundedMeas f → Measurable (S f) ∧ Integrable (S f) μ := by
    intro f hf
    have hsm := hS_meas f hf
    refine ⟨hsm, ⟨hsm.aestronglyMeasurable, ?_⟩⟩
    rw [hasFiniteIntegral_def]
    have hpq2 : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff]; norm_num
    calc
      ∫⁻ x, ‖S f x‖ₑ ∂μ = ∫⁻ x, ‖S f x‖ₑ * 1 ∂μ := by simp
      _ ≤ (∫⁻ x, ‖S f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ _x, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq2 hsm.eNorm.aemeasurable aemeasurable_const
      _ ≤ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (μ Set.univ) ^ (1 / (2 : ℝ)) := by
          refine mul_le_mul' (ENNReal.rpow_le_rpow (hL2 f hf) (by positivity))
            (ENNReal.rpow_le_rpow ?_ (by positivity))
          simp
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf.lintegral_rpow_lt_top μ (by norm_num)).ne)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top μ Set.univ).ne)
  have hmarc_2_q : ∀ {p : ℝ}, 2 < p → p < q → ∀ f, IsBoundedMeas f →
      ∫⁻ x, ‖S f x‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal (4 * p / (p - 2) + 2 ^ q * p * C_q / (q - p)) *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    intro p hp2 hpq f hf
    have hm := marcinkiewicz_lintegral_bound μ S hf.1 (hS_meas f hf) (q₀ := 2) (q₁ := q)
      (C₀ := 1) (C₁ := C_q) (by norm_num) hp2 hpq zero_le_one hC (hS_sub f hf)
      (fun t ht => by
        have hS_hi : MeasurableSet {y : X | t < ‖f y‖} := measurableSet_lt measurable_const hf.1.norm
        have hbm₀ := hf.indicator {y : X | t < ‖f y‖} hS_hi
        have hl2 : ∫⁻ x, ‖S ({y | t < ‖f y‖}.indicator f) x‖ₑ ^ (2 : ℝ) ∂μ ≤
            ENNReal.ofReal 1 * ∫⁻ x, ‖({y | t < ‖f y‖}.indicator f) x‖ₑ ^ (2 : ℝ) ∂μ := by
          simpa using hL2 _ hbm₀
        exact weak_tail_of_lintegral_rpow μ (hS_meas _ hbm₀) (by norm_num) zero_le_one hl2
          (half_pos ht))
      (fun t ht => by
        have hS_lo : MeasurableSet {y : X | ‖f y‖ ≤ t} := measurableSet_le hf.1.norm measurable_const
        have hbm₁ := hf.indicator {y : X | ‖f y‖ ≤ t} hS_lo
        exact hweak _ hbm₁ (t / 2) (half_pos ht))
    have h4 : (2 : ℝ) ^ (2 : ℝ) * p * 1 / (p - 2) = 4 * p / (p - 2) := by norm_num
    rw [h4] at hm
    exact hm
  obtain ⟨p_mid, hp_mid_def⟩ : ∃ x, x = (2 + q) / 2 := ⟨_, rfl⟩
  have hpmid_gt2 : 2 < p_mid := by rw [hp_mid_def]; linarith
  have hpmid_ltq : p_mid < q := by rw [hp_mid_def]; linarith
  have hpmid_pos : 0 < p_mid := by linarith
  obtain ⟨A_mid, hAmid_def⟩ : ∃ x, x = 4 * p_mid / (p_mid - 2) + 2 ^ q * p_mid * C_q / (q - p_mid) :=
    ⟨_, rfl⟩
  have hAmid_pos : 0 < A_mid := by
    rw [hAmid_def]
    have h1 : 0 < 4 * p_mid / (p_mid - 2) := div_pos (by linarith) (by linarith)
    have h2 : 0 ≤ 2 ^ q * p_mid * C_q / (q - p_mid) := div_nonneg (by positivity) (by linarith)
    linarith
  obtain ⟨M_mid, hMmid_def⟩ : ∃ x, x = A_mid ^ (1 / p_mid) := ⟨_, rfl⟩
  have hMmid_pos : 0 < M_mid := by rw [hMmid_def]; exact Real.rpow_pos_of_pos hAmid_pos _
  have hstrong_pmid : ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p_mid) μ ≤
        ENNReal.ofReal M_mid * eLpNorm f (ENNReal.ofReal p_mid) μ := by
    intro f hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hpmid_pos]) ENNReal.ofReal_ne_top
      (hS_meas f hf).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hpmid_pos]) ENNReal.ofReal_ne_top
      hf.1.aestronglyMeasurable, ENNReal.toReal_ofReal hpmid_pos.le]
    have hm := hmarc_2_q hpmid_gt2 hpmid_ltq f hf
    rw [← hAmid_def] at hm
    calc
      (∫⁻ x, ‖S f x‖ₑ ^ p_mid ∂μ) ^ (1 / p_mid)
          ≤ (ENNReal.ofReal A_mid * ∫⁻ x, ‖f x‖ₑ ^ p_mid ∂μ) ^ (1 / p_mid) :=
            ENNReal.rpow_le_rpow hm (by positivity)
      _ = ENNReal.ofReal M_mid * (∫⁻ x, ‖f x‖ₑ ^ p_mid ∂μ) ^ (1 / p_mid) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_pos hAmid_pos, ← hMmid_def]
  obtain ⟨r₀, hr₀_def⟩ : ∃ x, x = p_mid / (p_mid - 1) := ⟨_, rfl⟩
  have hr₀_eq : r₀ = (q + 2) / q := by
    rw [hr₀_def, hp_mid_def]
    field_simp [(show (2 + q) / 2 - 1 ≠ 0 by linarith), hq0.ne']; ring
  have hr₀_gt1 : 1 < r₀ := by rw [hr₀_eq, one_lt_div hq0]; linarith
  have hr₀_lt2 : r₀ < 2 := by rw [hr₀_eq, div_lt_iff₀ hq0]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  obtain ⟨M₀, hM₀_def⟩ : ∃ x, x = M_mid ^ r₀ := ⟨_, rfl⟩
  have hM₀_pos : 0 < M₀ := by rw [hM₀_def]; exact Real.rpow_pos_of_pos hMmid_pos _
  have hstrong_r₀ : ∀ g, IsBoundedMeas g →
      ∫⁻ x, ‖S g x‖ₑ ^ r₀ ∂μ ≤ ENNReal.ofReal M₀ * ∫⁻ x, ‖g x‖ₑ ^ r₀ ∂μ := by
    have hdual := (selfAdjoint_lp_duality_iff μ S hS_map hS_symm (by linarith : 1 < p_mid)
      hMmid_pos.le).mp hstrong_pmid
    rw [← hr₀_def] at hdual
    intro g hg
    have hd := hdual g hg
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hr₀_pos]) ENNReal.ofReal_ne_top
      (hS_meas g hg).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hr₀_pos]) ENNReal.ofReal_ne_top
      hg.1.aestronglyMeasurable, ENNReal.toReal_ofReal hr₀_pos.le] at hd
    calc
      ∫⁻ x, ‖S g x‖ₑ ^ r₀ ∂μ
          = ((∫⁻ x, ‖S g x‖ₑ ^ r₀ ∂μ) ^ (1 / r₀)) ^ r₀ := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hr₀_pos.ne', ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal M_mid * (∫⁻ x, ‖g x‖ₑ ^ r₀ ∂μ) ^ (1 / r₀)) ^ r₀ :=
            ENNReal.rpow_le_rpow hd hr₀_pos.le
      _ = ENNReal.ofReal M₀ * ∫⁻ x, ‖g x‖ₑ ^ r₀ ∂μ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀_pos.le,
              ENNReal.ofReal_rpow_of_pos hMmid_pos, ← hM₀_def, ← ENNReal.rpow_mul,
              one_div_mul_cancel hr₀_pos.ne', ENNReal.rpow_one]
  obtain ⟨hKplus_pos, hroot_fn⟩ :=
    marcinkiewicz_prefactor_root_bound hr₀_gt1 hr₀_lt2 hq hM₀_pos hC
  set K_plus := marcinkiewiczUpperConst r₀ q M₀ C_q
  have hupper_2_q : ∀ {p : ℝ}, 2 ≤ p → p < q → ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K_plus * (q - p) ^ (-1 / q)) * eLpNorm f (ENNReal.ofReal p) μ := by
    intro p hp2 hpq f hf
    have hp0 : 0 < p := by linarith
    have hm := marcinkiewicz_lintegral_bound μ S hf.1 (hS_meas f hf) (q₀ := r₀) (q₁ := q)
      (C₀ := M₀) (C₁ := C_q) hr₀_pos (hr₀_lt2.trans_le hp2) hpq hM₀_pos.le hC
      (hS_sub f hf)
      (fun t ht => by
        have hS_hi : MeasurableSet {y : X | t < ‖f y‖} := measurableSet_lt measurable_const hf.1.norm
        have hbm₀ := hf.indicator {y : X | t < ‖f y‖} hS_hi
        exact weak_tail_of_lintegral_rpow μ (hS_meas _ hbm₀) hr₀_pos hM₀_pos.le
          (hstrong_r₀ _ hbm₀) (half_pos ht))
      (fun t ht => by
        have hS_lo : MeasurableSet {y : X | ‖f y‖ ≤ t} := measurableSet_le hf.1.norm measurable_const
        have hbm₁ := hf.indicator {y : X | ‖f y‖ ≤ t} hS_lo
        exact hweak _ hbm₁ (t / 2) (half_pos ht))
    have hroot := hroot_fn hp2 hpq
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
      (hS_meas f hf).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
      hf.1.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hle_root : ENNReal.ofReal ((2 ^ r₀ * p * M₀ / (p - r₀) + 2 ^ q * p * C_q / (q - p)) ^ (1 / p)) ≤
        ENNReal.ofReal (K_plus * (q - p) ^ (-1 / q)) := ENNReal.ofReal_le_ofReal hroot
    calc
      (∫⁻ x, ‖S f x‖ₑ ^ p ∂μ) ^ (1 / p)
          ≤ (ENNReal.ofReal (2 ^ r₀ * p * M₀ / (p - r₀) + 2 ^ q * p * C_q / (q - p)) *
              ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hm (by positivity)
      _ = ENNReal.ofReal ((2 ^ r₀ * p * M₀ / (p - r₀) + 2 ^ q * p * C_q / (q - p)) ^ (1 / p)) *
            (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
            have hpr : 0 ≤ 2 ^ r₀ * p * M₀ / (p - r₀) + 2 ^ q * p * C_q / (q - p) :=
              add_nonneg (div_nonneg (by positivity) (by linarith))
                (div_nonneg (by positivity) (by linarith))
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hpr (by positivity)]
      _ ≤ ENNReal.ofReal (K_plus * (q - p) ^ (-1 / q)) *
            (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by gcongr
  obtain ⟨K_minus, hKminus_def⟩ : ∃ x, x = K_plus * ((q - 1) ^ (-1 / q)) := ⟨_, rfl⟩
  have hKminus_pos : 0 < K_minus := by
    rw [hKminus_def]
    exact mul_pos hKplus_pos (Real.rpow_pos_of_pos hqm1 _)
  have hupper_lo : ∀ {p : ℝ}, q / (q - 1) < p → p ≤ 2 → ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K_minus * (p - q / (q - 1)) ^ (-1 / q)) *
          eLpNorm f (ENNReal.ofReal p) μ := by
    intro p hplo hp2 f hf
    have hp_gt1 : 1 < p := by
      have hq'1 : 1 < q / (q - 1) := by rw [one_lt_div hqm1]; linarith
      linarith
    have hpm1 : 0 < p - 1 := by linarith
    set p' : ℝ := p / (p - 1)
    have hp'_ge2 : 2 ≤ p' := by dsimp [p']; rw [le_div_iff₀ hpm1]; linarith
    have hsub_p' : q - p' = (q - 1) * (p - q / (q - 1)) / (p - 1) := by
      dsimp [p']; field_simp [hpm1.ne', hqm1.ne']; ring
    have hp'_ltq : p' < q := by
      have hpos : 0 < q - p' := by
        rw [hsub_p']; exact div_pos (mul_pos hqm1 (by linarith)) hpm1
      linarith
    have hdual_bound : ∀ g, IsBoundedMeas g →
        eLpNorm (S g) (ENNReal.ofReal p') μ ≤
          ENNReal.ofReal (K_plus * (q - p') ^ (-1 / q)) * eLpNorm g (ENNReal.ofReal p') μ :=
      hupper_2_q hp'_ge2 hp'_ltq
    have hqp'_pos : 0 < q - p' := by linarith
    have htrans := (selfAdjoint_lp_duality_iff μ S hS_map hS_symm hp_gt1
      (mul_nonneg hKplus_pos.le (Real.rpow_nonneg hqp'_pos.le _))).mpr hdual_bound f hf
    have hconst_le : ENNReal.ofReal (K_plus * (q - p') ^ (-1 / q)) ≤
        ENNReal.ofReal (K_minus * (p - q / (q - 1)) ^ (-1 / q)) := by
      apply ENNReal.ofReal_le_ofReal
      have hpm1_le1 : p - 1 ≤ 1 := by linarith
      have hprod_pos : 0 < (q - 1) * (p - q / (q - 1)) := mul_pos hqm1 (by linarith)
      have hqp'_ge : (q - 1) * (p - q / (q - 1)) ≤ q - p' := by
        rw [hsub_p']
        exact le_div_iff₀ hpm1 |>.mpr (mul_le_of_le_one_right hprod_pos.le hpm1_le1)
      have hrp_le : (q - p') ^ (-1 / q) ≤ ((q - 1) * (p - q / (q - 1))) ^ (-1 / q) := by
        rw [show -1 / q = -(1 / q) by ring,
          Real.rpow_neg hqp'_pos.le, Real.rpow_neg hprod_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hprod_pos _)
          (Real.rpow_le_rpow hprod_pos.le hqp'_ge (by positivity))
      calc
        K_plus * (q - p') ^ (-1 / q)
            ≤ K_plus * ((q - 1) * (p - q / (q - 1))) ^ (-1 / q) :=
              mul_le_mul_of_nonneg_left hrp_le hKplus_pos.le
        _ = K_minus * (p - q / (q - 1)) ^ (-1 / q) := by
              rw [Real.mul_rpow hqm1.le (by linarith), hKminus_def]; ring
    refine htrans.trans ?_
    gcongr
  exact ⟨hmarc_2_q, ⟨K_plus, hKplus_pos, hupper_2_q⟩, ⟨K_minus, hKminus_pos, hupper_lo⟩⟩

/-! ## 5. General Orlicz-to-Lorentz Embedding, Zygmund–Orlicz Equivalence, and Critical Counterexample -/

/-- **General Orlicz-to-Lorentz `lintegral` Embedding (`q > 2`, `p_- = q / (q - 1)`):** -/
theorem orlicz_to_lorentz_lintegral_bound {q M₀ : ℝ} (hq : 2 < q) (hM₀ : 0 < M₀)
    {f_star ψ : ℝ → ℝ} (hf_meas : Measurable f_star) (hf_nn : ∀ t ∈ Ioc (0 : ℝ) M₀, 0 ≤ f_star t)
    (hψ_mono : Monotone ψ) (hψ_ge1 : ∀ s : ℝ, 0 ≤ s → 1 ≤ ψ s) :
    ∫⁻ t in Ioc (0 : ℝ) M₀, ENNReal.ofReal (f_star t * t ^ (-1 / q)) ≤
      ENNReal.ofReal ((q / (q - 2)) * M₀ ^ (1 - 1 / q)) +
        (ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((ψ s) ^ (-(q - 1)))) ^ (1 / q) *
          (∫⁻ t in Ioc (0 : ℝ) M₀,
            ENNReal.ofReal ((f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t)))) ^
              (1 - 1 / q) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hqm2 : 0 < q - 2 := by linarith
  set p_m : ℝ := q / (q - 1)
  have hp_m : 1 < p_m := by dsimp [p_m]; rw [one_lt_div hqm1]; linarith
  have hp_m0 : 0 < p_m := by linarith
  have hpq : p_m.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_m, ?_⟩
    dsimp [p_m]; field_simp [hq0.ne', hqm1.ne']; ring
  have hinv_pm : 1 / p_m = 1 - 1 / q := by
    dsimp [p_m]; field_simp [hq0.ne', hqm1.ne']
  let A : Set ℝ := Ioc (0 : ℝ) M₀ ∩ {t : ℝ | (M₀ / t) ^ (1 / q) ≤ f_star t}
  let B : Set ℝ := Ioc (0 : ℝ) M₀ ∩ {t : ℝ | f_star t < (M₀ / t) ^ (1 / q)}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ioc.inter (measurableSet_le ((measurable_const.div measurable_id).pow_const _) hf_meas)
  have hB_meas : MeasurableSet B :=
    measurableSet_Ioc.inter (measurableSet_lt hf_meas ((measurable_const.div measurable_id).pow_const _))
  have hAB_union : Ioc (0 : ℝ) M₀ = B ∪ A := by
    ext t; simp only [A, B, mem_union, mem_inter_iff]
    exact ⟨fun ht => (lt_or_ge (f_star t) ((M₀ / t) ^ (1 / q))).imp
      (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
  have hAB_disj : Disjoint B A := by
    rw [Set.disjoint_left]
    intro t htB htA
    have h1 : f_star t < (M₀ / t) ^ (1 / q) := htB.2
    have h2 : (M₀ / t) ^ (1 / q) ≤ f_star t := htA.2
    linarith
  have hB_bound : ∫⁻ t in B, ENNReal.ofReal (f_star t * t ^ (-1 / q)) ≤
      ENNReal.ofReal ((q / (q - 2)) * M₀ ^ (1 - 1 / q)) := by
    calc
      ∫⁻ t in B, ENNReal.ofReal (f_star t * t ^ (-1 / q))
          ≤ ∫⁻ t in Ioc (0 : ℝ) M₀, ENNReal.ofReal (M₀ ^ (1 / q) * t ^ (-2 / q)) := by
            rw [← lintegral_indicator hB_meas, ← lintegral_indicator measurableSet_Ioc]
            refine lintegral_mono fun t => ?_
            by_cases htB : t ∈ B
            · rw [indicator_of_mem htB, indicator_of_mem htB.1]
              apply ENNReal.ofReal_le_ofReal
              have ht0 : 0 < t := htB.1.1
              calc
                f_star t * t ^ (-1 / q)
                    ≤ (M₀ / t) ^ (1 / q) * t ^ (-1 / q) :=
                      mul_le_mul_of_nonneg_right htB.2.le (Real.rpow_nonneg ht0.le _)
                _ = M₀ ^ (1 / q) * t ^ (-2 / q) := by
                      rw [Real.div_rpow hM₀.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le,
                        mul_assoc, ← Real.rpow_add ht0]
                      congr 2; ring
            · rw [indicator_of_notMem htB]; exact zero_le
      _ = ENNReal.ofReal ((q / (q - 2)) * M₀ ^ (1 - 1 / q)) := by
            have hexp : -1 < -2 / q := by rw [neg_div, neg_lt_neg_iff, div_lt_one hq0]; exact hq
            have hint : IntervalIntegrable (fun t : ℝ => M₀ ^ (1 / q) * t ^ (-2 / q)) volume 0 M₀ :=
              (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul _
            have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) M₀)]
                fun t : ℝ => M₀ ^ (1 / q) * t ^ (-2 / q) := by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              have htp : 0 ≤ t ^ (-2 / q) := Real.rpow_nonneg ht.1.le _
              positivity
            rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
              ← intervalIntegral.integral_of_le hM₀.le,
              intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp)]
            congr 1
            have he1 : -2 / q + 1 = (q - 2) / q := by field_simp [hq0.ne']; ring
            have hpos_e1 : 0 < (q - 2) / q := div_pos hqm2 hq0
            rw [he1, Real.zero_rpow hpos_e1.ne', sub_zero, div_div_eq_mul_div,
              show M₀ ^ (1 / q) * (M₀ ^ ((q - 2) / q) * q / (q - 2)) =
                (q / (q - 2)) * (M₀ ^ (1 / q) * M₀ ^ ((q - 2) / q)) by ring,
              ← Real.rpow_add hM₀]
            congr 2; field_simp [hq0.ne']; ring
  have hA_bound : ∫⁻ t in A, ENNReal.ofReal (f_star t * t ^ (-1 / q)) ≤
      (ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((ψ s) ^ (-(q - 1)))) ^ (1 / q) *
        (∫⁻ t in Ioc (0 : ℝ) M₀,
          ENNReal.ofReal ((f_star t) ^ p_m * ψ (Real.posLog (f_star t)))) ^ (1 - 1 / q) := by
    let u₁ : ℝ → ℝ≥0∞ := fun t =>
      ENNReal.ofReal (f_star t * (ψ (Real.posLog (f_star t))) ^ (1 / p_m))
    let u₂ : ℝ → ℝ≥0∞ := fun t =>
      ENNReal.ofReal (t ^ (-1 / q) * (ψ ((1 / q) * Real.log (M₀ / t))) ^ (-(1 / p_m)))
    have hu₁_meas : Measurable u₁ :=
      (hf_meas.mul ((hψ_mono.measurable.comp (measurable_posLog'.comp hf_meas)).pow_const _)).ennreal_ofReal
    have hu₂_meas : Measurable u₂ :=
      ((measurable_id.pow_const _).mul
        ((hψ_mono.measurable.comp ((Real.measurable_log.comp
          (measurable_const.div measurable_id)).const_mul _)).pow_const _)).ennreal_ofReal
    have hpt_A : ∀ t ∈ A, ENNReal.ofReal (f_star t * t ^ (-1 / q)) ≤ u₁ t * u₂ t := by
      intro t htA
      have ht0 : 0 < t := htA.1.1
      have htM : t ≤ M₀ := htA.1.2
      have hdiv_ge1 : 1 ≤ M₀ / t := one_le_div ht0 |>.mpr htM
      have hlog_nn : 0 ≤ (1 / q) * Real.log (M₀ / t) :=
        mul_nonneg (by positivity) (Real.log_nonneg hdiv_ge1)
      have hf_ge1 : 1 ≤ f_star t := (Real.one_le_rpow hdiv_ge1 (by positivity)).trans htA.2
      have hposlog_ge : (1 / q) * Real.log (M₀ / t) ≤ Real.posLog (f_star t) := by
        have h1 : Real.log ((M₀ / t) ^ (1 / q)) ≤ Real.log (f_star t) :=
          Real.log_le_log (Real.rpow_pos_of_pos (div_pos hM₀ ht0) _) htA.2
        rw [Real.log_rpow (div_pos hM₀ ht0)] at h1
        rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hf_ge1)]
        linarith
      have hψ1_pos : 0 < ψ ((1 / q) * Real.log (M₀ / t)) :=
        lt_of_lt_of_le zero_lt_one (hψ_ge1 _ hlog_nn)
      have hψ2_pos : 0 < ψ (Real.posLog (f_star t)) :=
        lt_of_lt_of_le zero_lt_one (hψ_ge1 _ Real.posLog_nonneg)
      have hψ_le : ψ ((1 / q) * Real.log (M₀ / t)) ≤ ψ (Real.posLog (f_star t)) :=
        hψ_mono hposlog_ge
      have hψ_inv_le : (ψ (Real.posLog (f_star t))) ^ (-(1 / p_m)) ≤
          (ψ ((1 / q) * Real.log (M₀ / t))) ^ (-(1 / p_m)) := by
        rw [Real.rpow_neg hψ2_pos.le, Real.rpow_neg hψ1_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hψ1_pos _)
          (Real.rpow_le_rpow hψ1_pos.le hψ_le (by positivity))
      dsimp [u₁, u₂]
      rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) (Real.rpow_nonneg hψ2_pos.le _))]
      apply ENNReal.ofReal_le_ofReal
      calc
        f_star t * t ^ (-1 / q)
            = f_star t * t ^ (-1 / q) *
                ((ψ (Real.posLog (f_star t))) ^ (1 / p_m) *
                  (ψ (Real.posLog (f_star t))) ^ (-(1 / p_m))) := by
              rw [← Real.rpow_add hψ2_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ = (f_star t * (ψ (Real.posLog (f_star t))) ^ (1 / p_m)) *
              (t ^ (-1 / q) * (ψ (Real.posLog (f_star t))) ^ (-(1 / p_m))) := by ring
        _ ≤ (f_star t * (ψ (Real.posLog (f_star t))) ^ (1 / p_m)) *
              (t ^ (-1 / q) * (ψ ((1 / q) * Real.log (M₀ / t))) ^ (-(1 / p_m))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hψ_inv_le (Real.rpow_nonneg ht0.le _))
                (mul_nonneg (by linarith) (Real.rpow_nonneg hψ2_pos.le _))
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hpq
      hu₁_meas.aemeasurable hu₂_meas.aemeasurable
    have hu₁_int : ∫⁻ t in A, u₁ t ^ p_m ≤
        ∫⁻ t in Ioc (0 : ℝ) M₀, ENNReal.ofReal ((f_star t) ^ p_m * ψ (Real.posLog (f_star t))) := by
      refine (setLIntegral_mono' hA_meas fun t htA => ?_).trans
        (lintegral_mono_set fun t htA => htA.1)
      dsimp [u₁]
      have hf0 : 0 ≤ f_star t := hf_nn t htA.1
      have hψ0 : 0 < ψ (Real.posLog (f_star t)) :=
        lt_of_lt_of_le zero_lt_one (hψ_ge1 _ Real.posLog_nonneg)
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hf0 (Real.rpow_nonneg hψ0.le _)) hp_m0.le,
        Real.mul_rpow hf0 (Real.rpow_nonneg hψ0.le _),
        ← Real.rpow_mul hψ0.le, one_div_mul_cancel hp_m0.ne', Real.rpow_one]
    have hu₂_int : ∫⁻ t in A, u₂ t ^ q ≤
        ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((ψ s) ^ (-(q - 1))) := by
      have hsub_Ioo : ∫⁻ t in A, u₂ t ^ q ≤ ∫⁻ t in Ioo (0 : ℝ) M₀, u₂ t ^ q := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact lintegral_mono_set fun t htA => htA.1
      let φ : ℝ → ℝ := fun s => M₀ * Real.exp (-q * s)
      let φ' : ℝ → ℝ := fun s => -q * M₀ * Real.exp (-q * s)
      have hφ_img : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) M₀ := by
        ext t; simp only [φ, mem_image, mem_Ioi, mem_Ioo]
        constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨by positivity, ?_⟩
          have hexp : Real.exp (-q * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
          nlinarith
        · rintro ⟨ht0, htM⟩
          refine ⟨(1 / q) * Real.log (M₀ / t), ?_, ?_⟩
          · exact mul_pos (by positivity) (Real.log_pos (one_lt_div ht0 |>.mpr htM))
          · have h1 : -q * ((1 / q) * Real.log (M₀ / t)) = -Real.log (M₀ / t) := by
              field_simp [hq0.ne']
            rw [h1, Real.exp_neg, Real.exp_log (div_pos hM₀ ht0)]
            field_simp [hM₀.ne', ht0.ne']
      have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ioi 0) s := by
        intro s _
        have hd : HasDerivAt φ (φ' s) s := by
          dsimp [φ, φ']
          have hlin : HasDerivAt (fun y : ℝ => -q * y) (-q) s := by
            simpa using (hasDerivAt_id s).const_mul (-q)
          have hexp_d := hlin.exp.const_mul M₀
          convert hexp_d using 1
          ring
        exact hd.hasDerivWithinAt
      have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
        intro s₁ _ s₂ _ heq
        dsimp [φ] at heq
        have hexp_eq : Real.exp (-q * s₁) = Real.exp (-q * s₂) :=
          mul_left_cancel₀ hM₀.ne' heq
        have hlin := Real.exp_injective hexp_eq
        nlinarith
      have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        measurableSet_Ioi hφ_deriv hφ_inj (fun t => u₂ t ^ q)
      rw [hφ_img] at hjac
      refine hsub_Ioo.trans ?_
      rw [hjac, ← lintegral_const_mul _ ((hψ_mono.measurable.pow_const _).ennreal_ofReal)]
      refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_)
      change 0 < s at hs
      have hφ_pos : 0 < φ s := by dsimp [φ]; positivity
      have habs : |φ' s| = q * φ s := by
        dsimp [φ, φ']
        rw [show -q * M₀ * Real.exp (-q * s) = -(q * (M₀ * Real.exp (-q * s))) by ring,
          abs_neg, abs_of_pos (by positivity)]
      have hlog_φ : (1 / q) * Real.log (M₀ / φ s) = s := by
        dsimp [φ]
        have hquot : M₀ / (M₀ * Real.exp (-q * s)) = Real.exp (q * s) := by
          rw [show -q * s = -(q * s) by ring, Real.exp_neg]
          field_simp [hM₀.ne', (Real.exp_pos (q * s)).ne']
        rw [hquot, Real.log_exp]
        field_simp [hq0.ne']
      have hψ_pos : 0 < ψ s := lt_of_lt_of_le zero_lt_one (hψ_ge1 s hs.le)
      dsimp [u₂]
      rw [habs, hlog_φ,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hφ_pos.le _)
          (Real.rpow_nonneg hψ_pos.le _)) hq0.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hq0.le]
      congr 1
      rw [Real.mul_rpow (Real.rpow_nonneg hφ_pos.le _) (Real.rpow_nonneg hψ_pos.le _),
        ← Real.rpow_mul hφ_pos.le, ← Real.rpow_mul hψ_pos.le,
        show -1 / q * q = -1 by field_simp [hq0.ne'],
        show -(1 / p_m) * q = -(q - 1) by dsimp [p_m]; field_simp [hq0.ne', hqm1.ne'],
        Real.rpow_neg_one]
      field_simp [hφ_pos.ne']
    calc
      ∫⁻ t in A, ENNReal.ofReal (f_star t * t ^ (-1 / q))
          ≤ ∫⁻ t in A, u₁ t * u₂ t := setLIntegral_mono' hA_meas hpt_A
      _ ≤ (∫⁻ t in A, u₁ t ^ p_m) ^ (1 / p_m) * (∫⁻ t in A, u₂ t ^ q) ^ (1 / q) := hholder
      _ ≤ (∫⁻ t in Ioc (0 : ℝ) M₀,
            ENNReal.ofReal ((f_star t) ^ p_m * ψ (Real.posLog (f_star t)))) ^ (1 / p_m) *
          (ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((ψ s) ^ (-(q - 1)))) ^ (1 / q) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hu₁_int (by positivity))
              (ENNReal.rpow_le_rpow hu₂_int (by positivity))
      _ = (ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((ψ s) ^ (-(q - 1)))) ^ (1 / q) *
          (∫⁻ t in Ioc (0 : ℝ) M₀,
            ENNReal.ofReal ((f_star t) ^ p_m * ψ (Real.posLog (f_star t)))) ^ (1 - 1 / q) := by
            rw [hinv_pm, mul_comm]
  conv_lhs => rw [hAB_union, lintegral_union hA_meas hAB_disj]
  exact add_le_add hB_bound hA_bound

/-- **Bochner Integral Form of the Orlicz-to-Lorentz Embedding (`q > 2`):** -/
theorem orlicz_to_lorentz_integral_bound {q M₀ : ℝ} (hq : 2 < q) (hM₀ : 0 < M₀)
    {f_star ψ : ℝ → ℝ} (hf_meas : Measurable f_star) (hf_nn : ∀ t ∈ Ioc (0 : ℝ) M₀, 0 ≤ f_star t)
    (hψ_mono : Monotone ψ) (hψ_ge1 : ∀ s : ℝ, 0 ≤ s → 1 ≤ ψ s)
    (hψ_int : IntegrableOn (fun s : ℝ => (ψ s) ^ (-(q - 1))) (Ioi (0 : ℝ)))
    (horl_int : IntegrableOn
      (fun t : ℝ => (f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t))) (Ioc (0 : ℝ) M₀)) :
    IntegrableOn (fun t : ℝ => f_star t * t ^ (-1 / q)) (Ioc (0 : ℝ) M₀) ∧
      (∫ t in Ioc (0 : ℝ) M₀, f_star t * t ^ (-1 / q)) ≤
        (q / (q - 2)) * M₀ ^ (1 - 1 / q) +
          (q * ∫ s in Ioi (0 : ℝ), (ψ s) ^ (-(q - 1))) ^ (1 / q) *
            (∫ t in Ioc (0 : ℝ) M₀,
              (f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t))) ^ (1 - 1 / q) := by
  have hq0 : 0 < q := by linarith
  have hqm2 : 0 < q - 2 := by linarith
  have h1q : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one hq0]; linarith
  have hl := orlicz_to_lorentz_lintegral_bound hq hM₀ hf_meas hf_nn hψ_mono hψ_ge1
  have hψ_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun s : ℝ => (ψ s) ^ (-(q - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact Real.rpow_nonneg (zero_le_one.trans (hψ_ge1 s hs.le)) _
  have horl_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) M₀)]
      fun t : ℝ => (f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg (hf_nn t ht) _)
      (zero_le_one.trans (hψ_ge1 _ Real.posLog_nonneg))
  have hl_ψ : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((ψ s) ^ (-(q - 1))) =
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ), (ψ s) ^ (-(q - 1))) :=
    (ofReal_integral_eq_lintegral_ofReal hψ_int hψ_nn).symm
  have hl_orl : ∫⁻ t in Ioc (0 : ℝ) M₀,
      ENNReal.ofReal ((f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t))) =
      ENNReal.ofReal (∫ t in Ioc (0 : ℝ) M₀,
        (f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t))) :=
    (ofReal_integral_eq_lintegral_ofReal horl_int horl_nn).symm
  rw [hl_ψ, hl_orl] at hl
  have hψ_int_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), (ψ s) ^ (-(q - 1)) := setIntegral_nonneg
    measurableSet_Ioi fun s hs => Real.rpow_nonneg (zero_le_one.trans (hψ_ge1 s hs.le)) _
  have horl_int_nn : 0 ≤ ∫ t in Ioc (0 : ℝ) M₀,
      (f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t)) := setIntegral_nonneg
    measurableSet_Ioc fun t ht => mul_nonneg (Real.rpow_nonneg (hf_nn t ht) _)
      (zero_le_one.trans (hψ_ge1 _ Real.posLog_nonneg))
  set RHS : ℝ := (q / (q - 2)) * M₀ ^ (1 - 1 / q) +
    (q * ∫ s in Ioi (0 : ℝ), (ψ s) ^ (-(q - 1))) ^ (1 / q) *
      (∫ t in Ioc (0 : ℝ) M₀,
        (f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t))) ^ (1 - 1 / q)
  have hRHS_eq : ENNReal.ofReal ((q / (q - 2)) * M₀ ^ (1 - 1 / q)) +
      (ENNReal.ofReal q * ENNReal.ofReal (∫ s in Ioi (0 : ℝ), (ψ s) ^ (-(q - 1)))) ^ (1 / q) *
        (ENNReal.ofReal (∫ t in Ioc (0 : ℝ) M₀,
          (f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t)))) ^ (1 - 1 / q) =
      ENNReal.ofReal RHS := by
    dsimp [RHS]
    rw [← ENNReal.ofReal_mul hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hq0.le hψ_int_nn) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg horl_int_nn h1q.le,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hRHS_eq] at hl
  have hlor_int : IntegrableOn (fun t : ℝ => f_star t * t ^ (-1 / q)) (Ioc (0 : ℝ) M₀) := by
    refine ⟨(hf_meas.mul (measurable_id.pow_const _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_).trans_lt
      (hl.trans_lt ENNReal.ofReal_lt_top)
    have hnn_t : 0 ≤ f_star t * t ^ (-1 / q) :=
      mul_nonneg (hf_nn t ht) (Real.rpow_nonneg ht.1.le _)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hnn_t]
  refine ⟨hlor_int, ?_⟩
  have hlor_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) M₀)] fun t : ℝ => f_star t * t ^ (-1 / q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (hf_nn t ht) (Real.rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hlor_int hlor_nn] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [RHS]; positivity)).mp hl

/-- **Zygmund–Orlicz Integrability Equivalence (`q > 1`):** -/
theorem zygmund_orlicz_integrable_iff {q β : ℝ} (hq : 1 < q) :
    IntegrableOn (fun s : ℝ => ((1 + s) ^ β) ^ (-(q - 1))) (Ioi (0 : ℝ)) ↔ 1 / (q - 1) < β := by
  have hqm1 : 0 < q - 1 := by linarith
  let φ : ℝ → ℝ := fun s => 1 + s
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
    ext t; simp only [φ, mem_image, mem_Ioi]
    exact ⟨fun ⟨s, hs, heq⟩ => by linarith, fun ht => ⟨t - 1, by linarith, by ring⟩⟩
  have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ 1 (Ioi 0) s := fun s _ =>
    ((hasDerivAt_id s).const_add 1).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun s₁ _ s₂ _ h => by dsimp [φ] at h; linarith
  have hjac := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj (fun t : ℝ => t ^ (-β * (q - 1)))
  rw [hφ_img] at hjac
  have hcongr : IntegrableOn (fun s : ℝ => |(1 : ℝ)| • (φ s) ^ (-β * (q - 1))) (Ioi (0 : ℝ)) ↔
      IntegrableOn (fun s : ℝ => ((1 + s) ^ β) ^ (-(q - 1))) (Ioi (0 : ℝ)) := by
    refine integrableOn_congr_fun (fun s hs => ?_) measurableSet_Ioi
    simp only [φ, abs_one, one_smul]
    have hs1 : 0 ≤ 1 + s := by change 0 < s at hs; linarith
    rw [← Real.rpow_mul hs1]
    congr 1; ring
  rw [← hcongr, ← hjac, integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor
  · intro hlt; rw [div_lt_iff₀ hqm1]; linarith
  · intro hgt; rw [div_lt_iff₀ hqm1] at hgt; linarith

/-- **Master Radial Critical Zygmund–Orlicz Counterexample on `(0, 1)`:** -/
theorem general_radial_orlicz_counterexample {J D α : ℝ} (hD : 0 < D) (hDJ : D < J)
    (hα_lo : (J - D) / J < α) (hα_hi : α < 1) {V β : ℝ} (hV : 0 < V)
    (_hβ0 : 0 ≤ β) (hβ_crit : β ≤ D / (J - D)) :
    let g_V : ℝ → ℝ := fun r =>
      let u := Real.log (1 / r)
      let v := Real.log (1 + u)
      if 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V then
        r ^ (-(J - D)) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-α)
      else 0
    (∃ B > (0 : ℝ), ∀ r : ℝ, 0 ≤ g_V r ∧ g_V r ≤ B) ∧
      (∫ r in Ioo (0 : ℝ) 1, g_V r * r ^ (-D) * r ^ (J - 1)) =
        ((1 + V) ^ (1 - α) - 1) / (1 - α) ∧
      (∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((g_V r) ^ (J / (J - D)) * (1 + Real.posLog (g_V r)) ^ β * r ^ (J - 1))) ≤
        ENNReal.ofReal ((1 + (J - D)) ^ (D / (J - D)) / (α * (J / (J - D)) - 1)) := by
  intro g_V
  have hJD : 0 < J - D := by linarith
  have hJ : 0 < J := by linarith
  have hα_pos : 0 < α := (div_pos hJD hJ).trans hα_lo
  set p_m : ℝ := J / (J - D)
  have hp_m_gt1 : 1 < p_m := by dsimp [p_m]; rw [one_lt_div hJD]; linarith
  have hp_m_pos : 0 < p_m := by linarith
  have hαp_gt1 : 1 < α * p_m := by
    dsimp [p_m]
    have h1 : (J - D) / J * (J / (J - D)) = 1 := by field_simp [hJ.ne', hJD.ne']
    rw [← h1]
    exact mul_lt_mul_of_pos_right hα_lo (div_pos hJ hJD)
  have hg_bounds : ∃ B > (0 : ℝ), ∀ r : ℝ, 0 ≤ g_V r ∧ g_V r ≤ B := by
    refine ⟨Real.exp ((J - D) * Real.exp V) + 1, by positivity, fun r => ?_⟩
    dsimp [g_V]
    split_ifs with hr
    · rcases hr with ⟨hr0, hr1, hv0, hvV⟩
      have hu_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_div hr0 |>.mpr hr1)
      have h1u : 1 ≤ 1 + Real.log (1 / r) := by linarith
      have h1v : 1 ≤ 1 + Real.log (1 + Real.log (1 / r)) := by linarith
      refine ⟨by positivity, ?_⟩
      have hu_lt : Real.log (1 / r) < Real.exp V := by
        have h1 : 1 + Real.log (1 / r) = Real.exp (Real.log (1 + Real.log (1 / r))) :=
          (Real.exp_log (by linarith)).symm
        have h2 : Real.exp (Real.log (1 + Real.log (1 / r))) < Real.exp V :=
          Real.exp_lt_exp.mpr hvV
        linarith
      have hr_pow : r ^ (-(J - D)) = Real.exp ((J - D) * Real.log (1 / r)) := by
        rw [one_div, Real.log_inv, Real.rpow_def_of_pos hr0]
        congr 1; ring
      have hle1 : (1 + Real.log (1 / r)) ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ h1u
      have hle2 : (1 + Real.log (1 + Real.log (1 / r))) ^ (-α) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1v hα_pos.le)
      calc
        r ^ (-(J - D)) * (1 + Real.log (1 / r)) ^ (-1 : ℝ) *
            (1 + Real.log (1 + Real.log (1 / r))) ^ (-α)
            ≤ r ^ (-(J - D)) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2
                (by positivity) (by positivity)
        _ = Real.exp ((J - D) * Real.log (1 / r)) := by rw [mul_one, mul_one, hr_pow]
        _ ≤ Real.exp ((J - D) * Real.exp V) + 1 := by
              have hexp_le : Real.exp ((J - D) * Real.log (1 / r)) ≤
                  Real.exp ((J - D) * Real.exp V) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_lt.le hJD.le)
              linarith
    · exact ⟨le_rfl, by positivity⟩
  let r_map : ℝ → ℝ := fun v => Real.exp (-(Real.exp v - 1))
  let r_deriv : ℝ → ℝ := fun v => -Real.exp v * Real.exp (-(Real.exp v - 1))
  set r_min : ℝ := Real.exp (-(Real.exp V - 1))
  have hrmin_pos : 0 < r_min := Real.exp_pos _
  have hrmap_img : r_map '' Ioo (0 : ℝ) V = Ioo r_min 1 := by
    ext r; simp only [r_map, r_min, mem_image, mem_Ioo]
    constructor
    · rintro ⟨v, ⟨hv0, hvV⟩, rfl⟩
      exact ⟨Real.exp_lt_exp.mpr (by linarith [Real.exp_lt_exp.mpr hvV]),
        Real.exp_lt_one_iff.mpr (by linarith [Real.one_lt_exp_iff.mpr hv0])⟩
    · rintro ⟨hr_lo, hr_hi⟩
      have hr0 : 0 < r := hrmin_pos.trans hr_lo
      refine ⟨Real.log (1 + Real.log (1 / r)), ⟨?_, ?_⟩, ?_⟩
      · exact Real.log_pos (by linarith [Real.log_pos (one_lt_div hr0 |>.mpr hr_hi)])
      · have h1 : Real.log (1 / r) < Real.exp V - 1 := by
          have hl := Real.log_lt_log hrmin_pos hr_lo
          rw [Real.log_exp] at hl
          rw [one_div, Real.log_inv]; linarith
        calc
          Real.log (1 + Real.log (1 / r)) < Real.log (Real.exp V) :=
            Real.log_lt_log (by linarith [Real.log_pos (one_lt_div hr0 |>.mpr hr_hi)]) (by linarith)
          _ = V := Real.log_exp V
      · have hu_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_div hr0 |>.mpr hr_hi)
        rw [Real.exp_log (by linarith), add_sub_cancel_left, one_div, Real.log_inv, neg_neg,
          Real.exp_log hr0]
  have hrmap_deriv : ∀ v ∈ Ioo (0 : ℝ) V, HasDerivWithinAt r_map (r_deriv v) (Ioo 0 V) v := by
    intro v _
    have hd : HasDerivAt r_map (r_deriv v) v := by
      dsimp [r_map, r_deriv]
      have h1 : HasDerivAt (fun x : ℝ => -(Real.exp x - 1)) (-Real.exp v) v :=
        ((Real.hasDerivAt_exp v).sub_const 1).neg
      simpa [mul_comm] using h1.exp
    exact hd.hasDerivWithinAt
  have hrmap_inj : InjOn r_map (Ioo (0 : ℝ) V) := by
    intro v₁ _ v₂ _ heq
    dsimp [r_map] at heq
    have h1 := Real.exp_injective heq
    exact Real.exp_injective (by linarith)
  have hgV_on_rmap : ∀ v ∈ Ioo (0 : ℝ) V,
      g_V (r_map v) = (r_map v) ^ (-(J - D)) * Real.exp (-v) * (1 + v) ^ (-α) := by
    intro v ⟨hv0, hvV⟩
    have hrm_mem : r_map v ∈ Ioo r_min 1 := by rw [← hrmap_img]; exact mem_image_of_mem _ ⟨hv0, hvV⟩
    have hr0 : 0 < r_map v := hrmin_pos.trans hrm_mem.1
    have hr1 : r_map v < 1 := hrm_mem.2
    have hu_eq : Real.log (1 / r_map v) = Real.exp v - 1 := by
      dsimp [r_map]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hv_eq : Real.log (1 + Real.log (1 / r_map v)) = v := by
      rw [hu_eq, show 1 + (Real.exp v - 1) = Real.exp v by ring, Real.log_exp]
    dsimp [g_V]
    have hcond : 0 < r_map v ∧ r_map v < 1 ∧
        0 < Real.log (1 + Real.log (1 / r_map v)) ∧ Real.log (1 + Real.log (1 / r_map v)) < V := by
      rw [hv_eq]; exact ⟨hr0, hr1, hv0, hvV⟩
    split_ifs
    rw [hv_eq, hu_eq, show 1 + (Real.exp v - 1) = Real.exp v by ring,
      Real.rpow_neg_one, ← Real.exp_neg]
  have hgV_off : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo r_min 1 → g_V r = 0 := by
    intro r ⟨hr0, hr1⟩ hnot
    dsimp [g_V]
    split_ifs with hc
    · exfalso; apply hnot
      rcases hc with ⟨_, _, hv0, hvV⟩
      rw [← hrmap_img]
      refine ⟨Real.log (1 + Real.log (1 / r)), ⟨hv0, hvV⟩, ?_⟩
      have hu_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_div hr0 |>.mpr hr1)
      dsimp [r_map]
      rw [Real.exp_log (by linarith), add_sub_cancel_left, one_div, Real.log_inv, neg_neg,
        Real.exp_log hr0]
    · rfl
  have hpair_eq : (∫ r in Ioo (0 : ℝ) 1, g_V r * r ^ (-D) * r ^ (J - 1)) =
      ((1 + V) ^ (1 - α) - 1) / (1 - α) := by
    have hrestrict : (∫ r in Ioo (0 : ℝ) 1, g_V r * r ^ (-D) * r ^ (J - 1)) =
        ∫ r in Ioo r_min 1, g_V r * r ^ (-D) * r ^ (J - 1) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr_in : r ∈ Ioo r_min 1
      · have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hrmin_pos.trans hr_in.1, hr_in.2⟩
        simp [hr_in, hr01]
      · by_cases hr01 : r ∈ Ioo (0 : ℝ) 1
        · simp [hr_in, hr01, hgV_off r hr01 hr_in]
        · simp [hr_in, hr01]
    rw [hrestrict, ← hrmap_img,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hrmap_deriv hrmap_inj]
    have hcongr : (∫ v in Ioo (0 : ℝ) V,
        |r_deriv v| • (g_V (r_map v) * (r_map v) ^ (-D) * (r_map v) ^ (J - 1))) =
        ∫ v in Ioo (0 : ℝ) V, (1 + v) ^ (-α) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hrm_pos : 0 < r_map v := Real.exp_pos _
      have habs : |r_deriv v| = Real.exp v * r_map v := by
        dsimp [r_deriv, r_map]
        rw [show -Real.exp v * Real.exp (-(Real.exp v - 1)) =
          -(Real.exp v * Real.exp (-(Real.exp v - 1))) by ring,
          abs_neg, abs_of_pos (by positivity)]
      rw [hgV_on_rmap v hv, habs, smul_eq_mul]
      have hr_cancel : (r_map v) * ((r_map v) ^ (-(J - D)) * (r_map v) ^ (-D) * (r_map v) ^ (J - 1)) = 1 := by
        rw [← Real.rpow_add hrm_pos, ← Real.rpow_add hrm_pos, rpow_one_mul_rpow hrm_pos]
        have hz : 1 + (-(J - D) + -D + (J - 1)) = 0 := by ring
        rw [hz, Real.rpow_zero]
      have hexp_cancel : Real.exp v * Real.exp (-v) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        Real.exp v * r_map v *
            ((r_map v) ^ (-(J - D)) * Real.exp (-v) * (1 + v) ^ (-α) *
              (r_map v) ^ (-D) * (r_map v) ^ (J - 1))
            = (Real.exp v * Real.exp (-v)) *
                (r_map v * ((r_map v) ^ (-(J - D)) * (r_map v) ^ (-D) * (r_map v) ^ (J - 1))) *
                (1 + v) ^ (-α) := by ring
        _ = (1 + v) ^ (-α) := by rw [hexp_cancel, hr_cancel, one_mul, one_mul]
    rw [hcongr, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hV.le]
    have hprim : ∀ v ∈ uIcc (0 : ℝ) V,
        HasDerivAt (fun x : ℝ => ((1 + x) ^ (1 - α) - 1) / (1 - α)) ((1 + v) ^ (-α)) v := by
      intro v hv
      rw [uIcc_of_le hV.le] at hv
      have h1v : 0 < 1 + v := by linarith [hv.1]
      have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 v := (hasDerivAt_id v).const_add 1
      have hd2 := (hd1.rpow_const (p := 1 - α) (Or.inl h1v.ne')).sub_const 1 |>.div_const (1 - α)
      convert hd2 using 1
      have h1a : 1 - α ≠ 0 := by linarith
      rw [show 1 - α - 1 = -α by ring]
      field_simp [h1a]
    have hint_c : ContinuousOn (fun v : ℝ => (1 + v) ^ (-α)) (uIcc 0 V) := by
      rw [uIcc_of_le hV.le]
      intro v hv
      have h1v_ne : (1 : ℝ) + v ≠ 0 := by linarith [hv.1]
      exact (ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const
        (Or.inl h1v_ne)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_c.intervalIntegrable]
    simp [Real.one_rpow]
  have hmod_le : (∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((g_V r) ^ p_m * (1 + Real.posLog (g_V r)) ^ β * r ^ (J - 1))) ≤
      ENNReal.ofReal ((1 + (J - D)) ^ (D / (J - D)) / (α * p_m - 1)) := by
    have hrestrict : (∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((g_V r) ^ p_m * (1 + Real.posLog (g_V r)) ^ β * r ^ (J - 1))) =
        ∫⁻ r in Ioo r_min 1,
          ENNReal.ofReal ((g_V r) ^ p_m * (1 + Real.posLog (g_V r)) ^ β * r ^ (J - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr_in : r ∈ Ioo r_min 1
      · have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hrmin_pos.trans hr_in.1, hr_in.2⟩
        simp [hr_in, hr01]
      · by_cases hr01 : r ∈ Ioo (0 : ℝ) 1
        · simp [hr_in, hr01, hgV_off r hr01 hr_in, Real.zero_rpow hp_m_pos.ne']
        · simp [hr_in, hr01]
    rw [hrestrict, ← hrmap_img,
      MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hrmap_deriv hrmap_inj]
    have hpt_v : ∀ v ∈ Ioo (0 : ℝ) V,
        ENNReal.ofReal |r_deriv v| *
          ENNReal.ofReal ((g_V (r_map v)) ^ p_m *
            (1 + Real.posLog (g_V (r_map v))) ^ β * (r_map v) ^ (J - 1)) ≤
        ENNReal.ofReal ((1 + (J - D)) ^ (D / (J - D)) * (1 + v) ^ (-(α * p_m))) := by
      intro v hv
      have hrm_pos : 0 < r_map v := Real.exp_pos _
      have hv0 : 0 < v := hv.1
      have h1v_pos : 0 < 1 + v := by linarith
      have habs : |r_deriv v| = Real.exp v * r_map v := by
        dsimp [r_deriv, r_map]
        rw [show -Real.exp v * Real.exp (-(Real.exp v - 1)) =
          -(Real.exp v * Real.exp (-(Real.exp v - 1))) by ring,
          abs_neg, abs_of_pos (by positivity)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [habs]
      have hgv_pos : 0 < g_V (r_map v) := by
        rw [hgV_on_rmap v hv]
        exact mul_pos (mul_pos (Real.rpow_pos_of_pos hrm_pos _) (Real.exp_pos _))
          (Real.rpow_pos_of_pos h1v_pos _)
      have hgv_le : g_V (r_map v) ≤ Real.exp ((J - D) * (Real.exp v - 1)) := by
        rw [hgV_on_rmap v hv]
        have hr_pow : (r_map v) ^ (-(J - D)) = Real.exp ((J - D) * (Real.exp v - 1)) := by
          dsimp [r_map]; rw [← Real.exp_mul]; congr 1; ring
        have h1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2 : (1 + v) ^ (-α) ≤ 1 := by
          rw [Real.rpow_neg h1v_pos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hα_pos.le)
        calc
          (r_map v) ^ (-(J - D)) * Real.exp (-v) * (1 + v) ^ (-α)
              ≤ (r_map v) ^ (-(J - D)) * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hrm_pos.le _)) h2
                  (Real.rpow_nonneg h1v_pos.le _) (by positivity)
          _ = Real.exp ((J - D) * (Real.exp v - 1)) := by rw [mul_one, mul_one, hr_pow]
      have hposlog_le : 1 + Real.posLog (g_V (r_map v)) ≤ (1 + (J - D)) * Real.exp v := by
        have hp1 : Real.posLog (g_V (r_map v)) ≤ (J - D) * (Real.exp v - 1) := by
          have hexp_ge1 : 1 ≤ |Real.exp ((J - D) * (Real.exp v - 1))| := by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.one_le_exp (mul_nonneg hJD.le (by linarith [Real.one_lt_exp_iff.mpr hv0]))
          calc
            Real.posLog (g_V (r_map v))
                ≤ Real.posLog (Real.exp ((J - D) * (Real.exp v - 1))) :=
                  Real.posLog_le_posLog (by linarith) hgv_le
            _ = (J - D) * (Real.exp v - 1) := by
                  rw [Real.posLog_eq_log hexp_ge1, Real.log_exp]
        have hexp_gt1 : 1 < Real.exp v := Real.one_lt_exp_iff.mpr hv0
        nlinarith
      have hlog_pow_le : (1 + Real.posLog (g_V (r_map v))) ^ β ≤
          (1 + (J - D)) ^ (D / (J - D)) * Real.exp ((D / (J - D)) * v) := by
        calc
          (1 + Real.posLog (g_V (r_map v))) ^ β
              ≤ (1 + Real.posLog (g_V (r_map v))) ^ (D / (J - D)) :=
                Real.rpow_le_rpow_of_exponent_le
                  (by linarith [@Real.posLog_nonneg (g_V (r_map v))]) hβ_crit
          _ ≤ ((1 + (J - D)) * Real.exp v) ^ (D / (J - D)) :=
                Real.rpow_le_rpow (by linarith [@Real.posLog_nonneg (g_V (r_map v))])
                  hposlog_le (div_pos hD hJD).le
          _ = (1 + (J - D)) ^ (D / (J - D)) * Real.exp ((D / (J - D)) * v) := by
                rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm v]
      have hpow_g : (g_V (r_map v)) ^ p_m =
          (r_map v) ^ (-J) * Real.exp (-p_m * v) * (1 + v) ^ (-(α * p_m)) := by
        rw [hgV_on_rmap v hv,
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hrm_pos.le _) (Real.exp_pos _).le)
            (Real.rpow_nonneg h1v_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hrm_pos.le _) (Real.exp_pos _).le,
          ← Real.rpow_mul hrm_pos.le, ← Real.exp_mul (-v) p_m, ← Real.rpow_mul h1v_pos.le]
        have he1 : -(J - D) * p_m = -J := by dsimp [p_m]; field_simp [hJD.ne']
        rw [he1, show -v * p_m = -p_m * v by ring, show -α * p_m = -(α * p_m) by ring]
      rw [hpow_g]
      have hr_cancel : r_map v * ((r_map v) ^ (-J) * (r_map v) ^ (J - 1)) = 1 := by
        rw [← Real.rpow_add hrm_pos, rpow_one_mul_rpow hrm_pos]
        have hz : 1 + (-J + (J - 1)) = 0 := by ring
        rw [hz, Real.rpow_zero]
      have hexp_cancel : Real.exp v * Real.exp (-p_m * v) * Real.exp ((D / (J - D)) * v) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have hz : v + -p_m * v + D / (J - D) * v = 0 := by
          dsimp [p_m]; field_simp [hJD.ne']; ring
        rw [hz, Real.exp_zero]
      have h1v_rpow_nn : 0 ≤ (1 + v) ^ (-(α * p_m)) := Real.rpow_nonneg h1v_pos.le _
      calc
        Real.exp v * r_map v *
            ((r_map v) ^ (-J) * Real.exp (-p_m * v) * (1 + v) ^ (-(α * p_m)) *
              (1 + Real.posLog (g_V (r_map v))) ^ β * (r_map v) ^ (J - 1))
            = (r_map v * ((r_map v) ^ (-J) * (r_map v) ^ (J - 1))) *
                (Real.exp v * Real.exp (-p_m * v) * (1 + v) ^ (-(α * p_m))) *
                (1 + Real.posLog (g_V (r_map v))) ^ β := by ring
        _ ≤ 1 * (Real.exp v * Real.exp (-p_m * v) * (1 + v) ^ (-(α * p_m))) *
              ((1 + (J - D)) ^ (D / (J - D)) * Real.exp ((D / (J - D)) * v)) := by
              rw [hr_cancel]
              exact mul_le_mul_of_nonneg_left hlog_pow_le (by positivity)
        _ = (Real.exp v * Real.exp (-p_m * v) * Real.exp ((D / (J - D)) * v)) *
              ((1 + (J - D)) ^ (D / (J - D)) * (1 + v) ^ (-(α * p_m))) := by ring
        _ = (1 + (J - D)) ^ (D / (J - D)) * (1 + v) ^ (-(α * p_m)) := by
              rw [hexp_cancel, one_mul]
    calc
      (∫⁻ v in Ioo (0 : ℝ) V, ENNReal.ofReal |r_deriv v| *
          ENNReal.ofReal ((g_V (r_map v)) ^ p_m *
            (1 + Real.posLog (g_V (r_map v))) ^ β * (r_map v) ^ (J - 1)))
          ≤ ∫⁻ v in Ioo (0 : ℝ) V,
              ENNReal.ofReal ((1 + (J - D)) ^ (D / (J - D)) * (1 + v) ^ (-(α * p_m))) :=
            setLIntegral_mono (((measurable_const.add measurable_id).pow_const _).const_mul _).ennreal_ofReal
              hpt_v
      _ ≤ ∫⁻ v in Ioi (0 : ℝ),
            ENNReal.ofReal ((1 + (J - D)) ^ (D / (J - D)) * (1 + v) ^ (-(α * p_m))) :=
            lintegral_mono_set Ioo_subset_Ioi_self
      _ = ENNReal.ofReal ((1 + (J - D)) ^ (D / (J - D)) / (α * p_m - 1)) := by
            let sh : ℝ → ℝ := fun v => 1 + v
            have hsh_img : sh '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
              ext w; simp only [sh, mem_image, mem_Ioi]
              exact ⟨fun ⟨v, hv, heq⟩ => by linarith, fun hw => ⟨w - 1, by linarith, by ring⟩⟩
            have hsh_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt sh 1 (Ioi 0) v := fun s _ =>
              ((hasDerivAt_id s).const_add 1).hasDerivWithinAt
            have hsh_inj : InjOn sh (Ioi (0 : ℝ)) := fun v₁ _ v₂ _ h => by dsimp [sh] at h; linarith
            have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
              measurableSet_Ioi hsh_deriv hsh_inj
              (fun w => ENNReal.ofReal ((1 + (J - D)) ^ (D / (J - D)) * w ^ (-(α * p_m))))
            rw [hsh_img] at hjac
            simp only [sh, abs_one, ENNReal.ofReal_one, one_mul] at hjac
            rw [← hjac]
            have hexp : -(α * p_m) < -1 := by linarith
            have hint : IntegrableOn
                (fun w : ℝ => (1 + (J - D)) ^ (D / (J - D)) * w ^ (-(α * p_m))) (Ioi (1 : ℝ)) :=
              (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul _
            have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))]
                fun w : ℝ => (1 + (J - D)) ^ (D / (J - D)) * w ^ (-(α * p_m)) := by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
              have hwp : 0 ≤ w ^ (-(α * p_m)) := Real.rpow_nonneg (zero_lt_one.trans hw).le _
              positivity
            rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, MeasureTheory.integral_const_mul,
              integral_Ioi_rpow_of_lt hexp zero_lt_one]
            congr 1
            rw [Real.one_rpow]
            have hsub : α * p_m - 1 ≠ 0 := by linarith
            have hsub' : -(α * p_m) + 1 ≠ 0 := by linarith
            field_simp [hsub, hsub']
            ring
  exact ⟨hg_bounds, hpair_eq, hmod_le⟩

end HartogsSzegoParity
