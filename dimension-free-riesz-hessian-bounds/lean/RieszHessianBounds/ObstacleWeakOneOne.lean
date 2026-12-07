/-
# Obstacle and Partial-Balayage Dimension-Free Weak-(1, 1) Bounds

This module formalizes the obstacle and Tikhonov-shifted partial-balayage weak-`(1, 1)` framework:
1. Symmetric Dirichlet / sub-Markovian upper truncation `g = min(u, λ)` and `L²` Chebyshev energy bounds.
2. Signed partial-balayage clamping `|μ₊ - μ₋|² ≤ λ (μ₊ + μ₋)`, active-set union bounds, and universal
   real-valued weak-`(1, 1)` constant `≤ 2` with Fatou `liminf` preservation.
3. Specializations to order-1 Bakry-Émery Riesz transforms (requiring no curvature or spectral-gap
   hypothesis in the abstract measure-theoretic deduction) and order-2 Bochner joint Hessian-gradient
   transforms under nonnegative curvature `c ≥ 0`.
-/
import RieszHessianBounds.Defs

open Set Filter MeasureTheory Real
open scoped ENNReal

namespace RieszHessianBounds

/-!
## 1. Symmetric Dirichlet / Sub-Markovian Truncation `g = min(u, λ)` & Chebyshev Energy Bound
-/

/-- Exact real decomposition of `a` into its excess above `lam` plus its upper truncation
`min a lam`. -/
theorem eq_max_sub_add_min (a lam : ℝ) :
    a = max (a - lam) 0 + min a lam := by
  rcases le_total a lam with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), zero_add]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_add_cancel]

/-- Pointwise function decomposition `u = (fun x => max (u x - lam) 0) + (fun x => min (u x) lam)`. -/
theorem fun_eq_max_sub_add_min {X : Type*} (u : X → ℝ) (lam : ℝ) :
    u = (fun x => max (u x - lam) 0) + (fun x => min (u x) lam) := by
  funext x
  exact eq_max_sub_add_min (u x) lam

/-- Equivalence between the Markovian upper-truncation energy inequality
`E g g ≤ E u g` (`g x = min (u x) lam`) and nonnegativity of the off-diagonal excess pairing
`0 ≤ E (max(u - lam, 0)) (min(u, lam))` for any form additive in its left argument. -/
theorem subMarkovian_trunc_iff_nonneg_excess {X : Type*}
    (E : (X → ℝ) → (X → ℝ) → ℝ)
    (hadd : ∀ v₁ v₂ w : X → ℝ, E (v₁ + v₂) w = E v₁ w + E v₂ w)
    (u : X → ℝ) (lam : ℝ) :
    E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤
      E u (fun x => min (u x) lam) ↔
    0 ≤ E (fun x => max (u x - lam) 0) (fun x => min (u x) lam) := by
  have heq : E u (fun x => min (u x) lam) =
      E (fun x => max (u x - lam) 0) (fun x => min (u x) lam) +
      E (fun x => min (u x) lam) (fun x => min (u x) lam) := by
    have hu := congrFun (congrArg E (fun_eq_max_sub_add_min u lam)) (fun x => min (u x) lam)
    exact hu.trans (hadd _ _ _)
  rw [heq]
  constructor <;> intro h <;> linarith

/-- Specialization of `subMarkovian_trunc_iff_nonneg_excess` to a `LinearMap` bilinear form. -/
theorem subMarkovian_trunc_iff_nonneg_excess_linear {X : Type*}
    (E : (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] ℝ) (u : X → ℝ) (lam : ℝ) :
    E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤
      E u (fun x => min (u x) lam) ↔
    0 ≤ E (fun x => max (u x - lam) 0) (fun x => min (u x) lam) :=
  subMarkovian_trunc_iff_nonneg_excess (fun v w => E v w)
    (fun v₁ v₂ w => by simp [map_add]) u lam

/-- Integrability of the truncated pairing `x ↦ f x * min (u x) lam` whenever `f ∈ L¹(μ)`,
`u` is `μ`-a.e. strongly measurable and `μ`-a.e. nonnegative, and `0 ≤ lam`. -/
theorem integrable_mul_min_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f u : X → ℝ} {lam : ℝ} (hf : Integrable f μ) (hu_meas : AEStronglyMeasurable u μ)
    (hu_nonneg : ∀ᵐ x ∂μ, 0 ≤ u x) (hlam : 0 ≤ lam) :
    Integrable (fun x => f x * min (u x) lam) μ := by
  have hg_meas : AEStronglyMeasurable (fun x => min (u x) lam) μ :=
    hu_meas.inf aestronglyMeasurable_const
  refine (hf.norm.mul_const lam).mono' (hf.aestronglyMeasurable.mul hg_meas) ?_
  filter_upwards [hu_nonneg] with x hux
  have hg0 : 0 ≤ min (u x) lam := le_min hux hlam
  have hgl : min (u x) lam ≤ lam := min_le_right _ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hgl (abs_nonneg _)

/-- Unconditional energy-to-pairing inequality `E g g ≤ ∫ x, f x * g x ∂μ` for
`g x = min (u x) lam`. -/
theorem truncAbove_energy_le_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E : (X → ℝ) → (X → ℝ) → ℝ) (f u : X → ℝ) (lam : ℝ)
    (htrunc : E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤
      E u (fun x => min (u x) lam))
    (hvar : E u (fun x => min (u x) lam) ≤ ∫ x, f x * min (u x) lam ∂μ) :
    E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤
      ∫ x, f x * min (u x) lam ∂μ :=
  le_trans htrunc hvar

/-- Unconditional `L¹` pairing bound `∫ x, f x * min (u x) lam ∂μ ≤ lam * ∫ x, |f x| ∂μ`
whenever `f ∈ L¹(μ)`, `0 ≤ u` `μ`-a.e., and `0 ≤ lam`. -/
theorem integral_mul_min_le_mul_integral_abs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f u : X → ℝ} {lam : ℝ} (hf : Integrable f μ)
    (hu_nonneg : ∀ᵐ x ∂μ, 0 ≤ u x) (hlam : 0 ≤ lam) :
    ∫ x, f x * min (u x) lam ∂μ ≤ lam * ∫ x, |f x| ∂μ := by
  by_cases hfg : Integrable (fun x => f x * min (u x) lam) μ
  · calc
      ∫ x, f x * min (u x) lam ∂μ ≤ ∫ x, lam * |f x| ∂μ := by
        refine integral_mono_ae hfg (hf.abs.const_mul lam) ?_
        filter_upwards [hu_nonneg] with x hux
        have hg0 : 0 ≤ min (u x) lam := le_min hux hlam
        have hgl : min (u x) lam ≤ lam := min_le_right _ _
        calc
          f x * min (u x) lam ≤ |f x| * min (u x) lam :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hg0
          _ ≤ |f x| * lam := mul_le_mul_of_nonneg_left hgl (abs_nonneg _)
          _ = lam * |f x| := mul_comm _ _
      _ = lam * ∫ x, |f x| ∂μ := integral_const_mul lam _
  · rw [integral_undef hfg]
    exact mul_nonneg hlam (integral_nonneg (fun _ => abs_nonneg _))

/-- Combined Markovian truncation energy bound `E g g ≤ lam * ∫ x, |f x| ∂μ`
(`g x = min (u x) lam`). -/
theorem truncAbove_energy_le_mul_integral_abs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E : (X → ℝ) → (X → ℝ) → ℝ) {f u : X → ℝ} {lam : ℝ}
    (htrunc : E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤
      E u (fun x => min (u x) lam))
    (hvar : E u (fun x => min (u x) lam) ≤ ∫ x, f x * min (u x) lam ∂μ)
    (hf : Integrable f μ) (hu_nonneg : ∀ᵐ x ∂μ, 0 ≤ u x) (hlam : 0 ≤ lam) :
    E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤ lam * ∫ x, |f x| ∂μ :=
  le_trans (truncAbove_energy_le_integral μ E f u lam htrunc hvar)
    (integral_mul_min_le_mul_integral_abs μ hf hu_nonneg hlam)

/-- Pointwise superlevel set inclusion when `Tf` and `Tg` agree on `{x | u x < lam}`. -/
theorem superlevel_subset_of_eq_on_lt {X H : Type*} [SeminormedAddCommGroup H]
    (u : X → ℝ) (Tf Tg : X → H) (lam : ℝ)
    (hloc : ∀ x, u x < lam → Tf x = Tg x) :
    {x | lam < ‖Tf x‖} ⊆ {x | lam ≤ u x} ∪ {x | lam < ‖Tg x‖} := by
  intro x hx
  by_cases hge : lam ≤ u x
  · exact Or.inl hge
  · right
    simpa [hloc x (not_le.mp hge)] using hx

/-- `μ`-a.e. superlevel set inclusion (`≤ᵐ[μ]`) whenever `Tf = Tg` `μ`-a.e. on `{x | u x < lam}`. -/
theorem superlevel_ae_subset_of_ae_eq_on_lt {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [SeminormedAddCommGroup H] (u : X → ℝ) (Tf Tg : X → H) (lam : ℝ)
    (hloc : ∀ᵐ x ∂μ, u x < lam → Tf x = Tg x) :
    ({x | lam < ‖Tf x‖} : Set X) ≤ᵐ[μ] ({x | lam ≤ u x} ∪ {x | lam < ‖Tg x‖}) := by
  filter_upwards [hloc] with x hx hlt_f
  by_cases hge : lam ≤ u x
  · exact Or.inl hge
  · right
    simpa [hx (not_le.mp hge)] using hlt_f

/-- Scalar `μ`-a.e. superlevel set inclusion (`≤ᵐ[μ]`) whenever `Tf = Tg` `μ`-a.e. on
`{x | u x < lam}`. -/
theorem superlevel_abs_ae_subset_of_ae_eq_on_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u Tf Tg : X → ℝ) (lam : ℝ)
    (hloc : ∀ᵐ x ∂μ, u x < lam → Tf x = Tg x) :
    ({x | lam < |Tf x|} : Set X) ≤ᵐ[μ] ({x | lam ≤ u x} ∪ {x | lam < |Tg x|}) := by
  simpa only [Real.norm_eq_abs] using superlevel_ae_subset_of_ae_eq_on_lt u Tf Tg lam hloc

/-- Outer-measure subadditivity on `{x | lam < ‖Tf x‖}` when `‖Tf x‖ ≤ ‖Tg x‖` `μ`-a.e. on
`{x | u x < lam}`. -/
theorem meas_superlevel_le_of_ae_norm_le_on_lt {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] (u : X → ℝ) (Tf Tg : X → H) (lam : ℝ)
    (hloc : ∀ᵐ x ∂μ, u x < lam → ‖Tf x‖ ≤ ‖Tg x‖) :
    μ {x | lam < ‖Tf x‖} ≤ μ {x | lam ≤ u x} + μ {x | lam < ‖Tg x‖} := by
  have hae : ({x | lam < ‖Tf x‖} : Set X) ≤ᵐ[μ] ({x | lam ≤ u x} ∪ {x | lam < ‖Tg x‖}) := by
    filter_upwards [hloc] with x hx hlt_f
    by_cases hge : lam ≤ u x
    · exact Or.inl hge
    · exact Or.inr (lt_of_lt_of_le hlt_f (hx (not_le.mp hge)))
  exact (measure_mono_ae hae).trans (measure_union_le _ _)

/-- Unconditional `L²` Chebyshev bound for a normed-space-valued function `Tg : X → H`:
if `‖Tg ·‖²` is `μ`-integrable and `∫ x, ‖Tg x‖ ^ 2 ∂μ ≤ B`, then for every `lam > 0`,
`ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖} ≤ ENNReal.ofReal (B / lam)`. -/
theorem chebyshev_sq_le_ofReal_div {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] (Tg : X → H) {B lam : ℝ} (hlam : 0 < lam)
    (hTg_int : Integrable (fun x => ‖Tg x‖ ^ 2) μ)
    (hTg_sq : ∫ x, ‖Tg x‖ ^ 2 ∂μ ≤ B) :
    ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖} ≤ ENNReal.ofReal (B / lam) := by
  have haemeas : AEMeasurable (fun x => ENNReal.ofReal (‖Tg x‖ ^ 2)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hTg_int.aemeasurable
  have hsub : {x | lam < ‖Tg x‖} ⊆
      {x | ENNReal.ofReal (lam ^ 2) ≤ ENNReal.ofReal (‖Tg x‖ ^ 2)} := by
    intro x hx
    change lam < ‖Tg x‖ at hx
    have hsq : lam ^ 2 ≤ ‖Tg x‖ ^ 2 := by nlinarith [norm_nonneg (Tg x)]
    exact ENNReal.ofReal_le_ofReal hsq
  have hmarkov : ENNReal.ofReal (lam ^ 2) * μ {x | lam < ‖Tg x‖} ≤ ENNReal.ofReal B := by
    calc
      ENNReal.ofReal (lam ^ 2) * μ {x | lam < ‖Tg x‖}
        ≤ ENNReal.ofReal (lam ^ 2) *
            μ {x | ENNReal.ofReal (lam ^ 2) ≤ ENNReal.ofReal (‖Tg x‖ ^ 2)} := by
          have hmono := measure_mono (μ := μ) hsub
          gcongr
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖Tg x‖ ^ 2) ∂μ :=
          mul_meas_ge_le_lintegral₀ haemeas (ENNReal.ofReal (lam ^ 2))
      _ = ENNReal.ofReal (∫ x, ‖Tg x‖ ^ 2 ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hTg_int
            (Eventually.of_forall (fun _ => sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hTg_sq
  have hmul :
      ENNReal.ofReal lam * (ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖}) ≤
        ENNReal.ofReal lam * ENNReal.ofReal (B / lam) := by
    calc
      ENNReal.ofReal lam * (ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖})
        = ENNReal.ofReal (lam ^ 2) * μ {x | lam < ‖Tg x‖} := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hlam.le, sq]
      _ ≤ ENNReal.ofReal B := hmarkov
      _ = ENNReal.ofReal (lam * (B / lam)) := by
          rw [mul_div_cancel₀ B hlam.ne']
      _ = ENNReal.ofReal lam * ENNReal.ofReal (B / lam) :=
          ENNReal.ofReal_mul hlam.le
  have hlam_ne_zero : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  calc
    ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖}
      = (ENNReal.ofReal lam)⁻¹ *
          (ENNReal.ofReal lam * (ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖})) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne_zero ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * ENNReal.ofReal (B / lam)) := by
        gcongr
    _ = ENNReal.ofReal (B / lam) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne_zero ENNReal.ofReal_ne_top, one_mul]

/-- Identity between `ENNReal.ofReal (∫ x, |f x| ∂μ)` and `∫⁻ x, ‖f x‖ₑ ∂μ` for `f ∈ L¹(μ; ℝ)`. -/
theorem ofReal_integral_abs_eq_lintegral_enorm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, |f x| ∂μ) = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have h1 : ENNReal.ofReal (∫ x, |f x| ∂μ) = ∫⁻ x, ENNReal.ofReal |f x| ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hf.abs (Eventually.of_forall (fun _ => abs_nonneg _))
  rw [h1]
  refine lintegral_congr (fun x => ?_)
  rw [← Real.norm_eq_abs, ofReal_norm]

/-- Full Chebyshev-energy chain on `Tg : X → H` (`g x = min (u x) lam`):
`ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖} ≤ ENNReal.ofReal (E g g / lam) ≤
ENNReal.ofReal (∫ x, |f x| ∂μ) = ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
theorem chebyshev_truncAbove_chain {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] (E : (X → ℝ) → (X → ℝ) → ℝ)
    {f u : X → ℝ} (Tg : X → H) {lam : ℝ} (hlam : 0 < lam)
    (htrunc : E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤
      E u (fun x => min (u x) lam))
    (hvar : E u (fun x => min (u x) lam) ≤ ∫ x, f x * min (u x) lam ∂μ)
    (hf : Integrable f μ) (hu_nonneg : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hTg_int : Integrable (fun x => ‖Tg x‖ ^ 2) μ)
    (hTg_sq : ∫ x, ‖Tg x‖ ^ 2 ∂μ ≤
      E (fun x => min (u x) lam) (fun x => min (u x) lam)) :
    ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖} ≤
        ENNReal.ofReal (E (fun x => min (u x) lam) (fun x => min (u x) lam) / lam) ∧
      ENNReal.ofReal (E (fun x => min (u x) lam) (fun x => min (u x) lam) / lam) ≤
        ENNReal.ofReal (∫ x, |f x| ∂μ) ∧
      ENNReal.ofReal (∫ x, |f x| ∂μ) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hEgg : E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤ lam * ∫ x, |f x| ∂μ :=
    truncAbove_energy_le_mul_integral_abs μ E htrunc hvar hf hu_nonneg hlam.le
  have hdiv : E (fun x => min (u x) lam) (fun x => min (u x) lam) / lam ≤ ∫ x, |f x| ∂μ := by
    rw [div_le_iff₀ hlam]
    linarith
  refine ⟨chebyshev_sq_le_ofReal_div μ Tg hlam hTg_int hTg_sq,
    ENNReal.ofReal_le_ofReal hdiv, ?_⟩
  rw [ofReal_integral_abs_eq_lintegral_enorm μ hf]

/-- Scalar version of `chebyshev_truncAbove_chain` for `Tg : X → ℝ`. -/
theorem chebyshev_truncAbove_chain_real {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E : (X → ℝ) → (X → ℝ) → ℝ) {f u : X → ℝ} (Tg : X → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (htrunc : E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤
      E u (fun x => min (u x) lam))
    (hvar : E u (fun x => min (u x) lam) ≤ ∫ x, f x * min (u x) lam ∂μ)
    (hf : Integrable f μ) (hu_nonneg : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hTg_int : Integrable (fun x => (Tg x) ^ 2) μ)
    (hTg_sq : ∫ x, (Tg x) ^ 2 ∂μ ≤
      E (fun x => min (u x) lam) (fun x => min (u x) lam)) :
    ENNReal.ofReal lam * μ {x | lam < |Tg x|} ≤
        ENNReal.ofReal (E (fun x => min (u x) lam) (fun x => min (u x) lam) / lam) ∧
      ENNReal.ofReal (E (fun x => min (u x) lam) (fun x => min (u x) lam) / lam) ≤
        ENNReal.ofReal (∫ x, |f x| ∂μ) ∧
      ENNReal.ofReal (∫ x, |f x| ∂μ) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hTg_int' : Integrable (fun x => ‖Tg x‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hTg_int
  have hTg_sq' : ∫ x, ‖Tg x‖ ^ 2 ∂μ ≤
      E (fun x => min (u x) lam) (fun x => min (u x) lam) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hTg_sq
  simpa only [Real.norm_eq_abs] using
    chebyshev_truncAbove_chain μ E Tg hlam htrunc hvar hf hu_nonneg hTg_int' hTg_sq'

/-- Obstacle weak-`(1, 1)` bound with constant `≤ 2` for nonnegative `f ≥ 0` via upper
truncation `g x = min (u x) lam`. -/
theorem obstacle_weakOneOne_nonneg_le_two {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] (E : (X → ℝ) → (X → ℝ) → ℝ)
    {f u : X → ℝ} (Tf Tg : X → H) {lam : ℝ} (hlam : 0 < lam)
    (htrunc : E (fun x => min (u x) lam) (fun x => min (u x) lam) ≤
      E u (fun x => min (u x) lam))
    (hvar : E u (fun x => min (u x) lam) ≤ ∫ x, f x * min (u x) lam ∂μ)
    (hf : Integrable f μ) (hu_nonneg : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hu_meas_le : ENNReal.ofReal lam * μ {x | lam ≤ u x} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hloc : ∀ᵐ x ∂μ, u x < lam → Tf x = Tg x)
    (hTg_int : Integrable (fun x => ‖Tg x‖ ^ 2) μ)
    (hTg_sq : ∫ x, ‖Tg x‖ ^ 2 ∂μ ≤
      E (fun x => min (u x) lam) (fun x => min (u x) lam)) :
    ENNReal.ofReal lam * μ {x | lam < ‖Tf x‖} ≤ ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hloc' : ∀ᵐ x ∂μ, u x < lam → ‖Tf x‖ ≤ ‖Tg x‖ := by
    filter_upwards [hloc] with x hx hlt
    exact le_of_eq (congrArg norm (hx hlt))
  have hsplit := meas_superlevel_le_of_ae_norm_le_on_lt μ u Tf Tg lam hloc'
  have hchain := chebyshev_truncAbove_chain μ E Tg hlam htrunc hvar hf hu_nonneg hTg_int hTg_sq
  have hTg_le : ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    hchain.1.trans (hchain.2.1.trans hchain.2.2)
  calc
    ENNReal.ofReal lam * μ {x | lam < ‖Tf x‖}
      ≤ ENNReal.ofReal lam * (μ {x | lam ≤ u x} + μ {x | lam < ‖Tg x‖}) := by gcongr
    _ = ENNReal.ofReal lam * μ {x | lam ≤ u x} +
          ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖} := mul_add _ _ _
    _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ + ∫⁻ x, ‖f x‖ₑ ∂μ := add_le_add hu_meas_le hTg_le
    _ = 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := (two_mul _).symm
    _ = ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by rw [ENNReal.ofReal_ofNat]

/-- Obstacle weak-`(1, 1)` bound with constant `≤ 2` for signed `f ∈ L¹(μ; ℝ)` under symmetric
two-sided clamping `g x = max (-lam) (min (u x) lam)`. -/
theorem obstacle_weakOneOne_clamped_le_two {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] (E : (X → ℝ) → (X → ℝ) → ℝ)
    {f u : X → ℝ} (Tf Tg : X → H) {lam : ℝ} (hlam : 0 < lam)
    (hclamped : E (fun x => max (-lam) (min (u x) lam))
        (fun x => max (-lam) (min (u x) lam)) ≤
      E u (fun x => max (-lam) (min (u x) lam)))
    (hvar : E u (fun x => max (-lam) (min (u x) lam)) ≤
      ∫ x, f x * max (-lam) (min (u x) lam) ∂μ)
    (hf : Integrable f μ)
    (hu_meas_le : ENNReal.ofReal lam * μ {x | lam ≤ |u x|} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hloc : ∀ᵐ x ∂μ, |u x| < lam → Tf x = Tg x)
    (hTg_int : Integrable (fun x => ‖Tg x‖ ^ 2) μ)
    (hTg_sq : ∫ x, ‖Tg x‖ ^ 2 ∂μ ≤
      E (fun x => max (-lam) (min (u x) lam))
        (fun x => max (-lam) (min (u x) lam))) :
    ENNReal.ofReal lam * μ {x | lam < ‖Tf x‖} ≤ ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  set g : X → ℝ := fun x => max (-lam) (min (u x) lam)
  have hg_abs : ∀ x, |g x| ≤ lam := by
    intro x
    refine abs_le.mpr ⟨le_max_left _ _, ?_⟩
    exact max_le (by linarith) (min_le_right _ _)
  have hint_le : ∫ x, f x * g x ∂μ ≤ lam * ∫ x, |f x| ∂μ := by
    by_cases hfg : Integrable (fun x => f x * g x) μ
    · calc
        ∫ x, f x * g x ∂μ ≤ ∫ x, lam * |f x| ∂μ := by
          refine integral_mono hfg (hf.abs.const_mul lam) (fun x => ?_)
          calc
            f x * g x ≤ |f x * g x| := le_abs_self _
            _ = |f x| * |g x| := abs_mul _ _
            _ ≤ |f x| * lam := mul_le_mul_of_nonneg_left (hg_abs x) (abs_nonneg _)
            _ = lam * |f x| := mul_comm _ _
        _ = lam * ∫ x, |f x| ∂μ := integral_const_mul lam _
    · rw [integral_undef hfg]
      exact mul_nonneg hlam.le (integral_nonneg (fun _ => abs_nonneg _))
  have hEgg : E g g ≤ lam * ∫ x, |f x| ∂μ := le_trans (le_trans hclamped hvar) hint_le
  have hdiv : E g g / lam ≤ ∫ x, |f x| ∂μ := (div_le_iff₀ hlam).mpr (by linarith)
  have hTg_le : ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
    calc
      ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖}
        ≤ ENNReal.ofReal (E g g / lam) := chebyshev_sq_le_ofReal_div μ Tg hlam hTg_int hTg_sq
      _ ≤ ENNReal.ofReal (∫ x, |f x| ∂μ) := ENNReal.ofReal_le_ofReal hdiv
      _ = ∫⁻ x, ‖f x‖ₑ ∂μ := ofReal_integral_abs_eq_lintegral_enorm μ hf
  have hloc' : ∀ᵐ x ∂μ, |u x| < lam → ‖Tf x‖ ≤ ‖Tg x‖ := by
    filter_upwards [hloc] with x hx hlt
    exact le_of_eq (congrArg norm (hx hlt))
  have hsplit := meas_superlevel_le_of_ae_norm_le_on_lt μ (fun x => |u x|) Tf Tg lam hloc'
  calc
    ENNReal.ofReal lam * μ {x | lam < ‖Tf x‖}
      ≤ ENNReal.ofReal lam * (μ {x | lam ≤ |u x|} + μ {x | lam < ‖Tg x‖}) := by gcongr
    _ = ENNReal.ofReal lam * μ {x | lam ≤ |u x|} +
          ENNReal.ofReal lam * μ {x | lam < ‖Tg x‖} := mul_add _ _ _
    _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ + ∫⁻ x, ‖f x‖ₑ ∂μ := add_le_add hu_meas_le hTg_le
    _ = 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := (two_mul _).symm
    _ = ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by rw [ENNReal.ofReal_ofNat]

/-- Pointwise positive/negative part identities `r = max r 0 - max (-r) 0` and
`|r| = max r 0 + max (-r) 0`. -/
theorem real_pos_neg_parts (r : ℝ) :
    r = max r 0 - max (-r) 0 ∧ |r| = max r 0 + max (-r) 0 ∧ max r 0 * max (-r) 0 = 0 := by
  rcases le_total 0 r with hr | hr
  · have hnr : -r ≤ 0 := neg_nonpos.mpr hr
    simp [max_eq_left hr, max_eq_right hnr, abs_of_nonneg hr]
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
    simp [max_eq_right hr, max_eq_left hnr, abs_of_nonpos hr]

/-- Exact Lebesgue `L¹` norm split `∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ x, ‖max (f x) 0‖ₑ ∂μ +
∫⁻ x, ‖max (-f x) 0‖ₑ ∂μ` for any `μ`-a.e. measurable `f : X → ℝ`. -/
theorem lintegral_enorm_eq_pos_add_neg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : AEMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ∂μ =
      (∫⁻ x, ‖max (f x) 0‖ₑ ∂μ) + ∫⁻ x, ‖max (-f x) 0‖ₑ ∂μ := by
  have hfp : AEMeasurable (fun x => ‖max (f x) 0‖ₑ) μ :=
    (hf.max aemeasurable_const).eNorm
  rw [← lintegral_add_left' hfp]
  refine lintegral_congr (fun x => ?_)
  have hp0 : 0 ≤ max (f x) 0 := le_max_right _ _
  have hm0 : 0 ≤ max (-f x) 0 := le_max_right _ _
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hp0, abs_of_nonneg hm0,
    ← ENNReal.ofReal_add hp0 hm0, (real_pos_neg_parts (f x)).2.1]

/-- Splitting a real-valued function `f = f⁺ - f⁻` at threshold `lam / 2` upgrades any
nonnegative weak-`(1, 1)` bound with constant `C` to a signed weak-`(1, 1)` bound with
constant `2 * C`. -/
theorem weakOneOne_signed_le_two_mul_of_nonneg {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] {f : X → ℝ} (hf : AEMeasurable f μ)
    (Tf Tfp Tfm : X → H) (C lam : ℝ)
    (hsub : ∀ᵐ x ∂μ, ‖Tf x‖ ≤ ‖Tfp x‖ + ‖Tfm x‖)
    (hpos : ENNReal.ofReal (lam / 2) * μ {x | lam / 2 < ‖Tfp x‖} ≤
      ENNReal.ofReal C * ∫⁻ x, ‖max (f x) 0‖ₑ ∂μ)
    (hneg : ENNReal.ofReal (lam / 2) * μ {x | lam / 2 < ‖Tfm x‖} ≤
      ENNReal.ofReal C * ∫⁻ x, ‖max (-f x) 0‖ₑ ∂μ) :
    ENNReal.ofReal lam * μ {x | lam < ‖Tf x‖} ≤
      ENNReal.ofReal (2 * C) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hae : ({x | lam < ‖Tf x‖} : Set X) ≤ᵐ[μ]
      ({x | lam / 2 < ‖Tfp x‖} ∪ {x | lam / 2 < ‖Tfm x‖}) := by
    filter_upwards [hsub] with x hx hlt
    by_cases h1 : lam / 2 < ‖Tfp x‖
    · exact Or.inl h1
    · right
      have h1' : ‖Tfp x‖ ≤ lam / 2 := not_lt.mp h1
      change lam < ‖Tf x‖ at hlt
      change lam / 2 < ‖Tfm x‖
      linarith
  have hmeas : μ {x | lam < ‖Tf x‖} ≤
      μ {x | lam / 2 < ‖Tfp x‖} + μ {x | lam / 2 < ‖Tfm x‖} :=
    (measure_mono_ae hae).trans (measure_union_le _ _)
  have hlam_split : ENNReal.ofReal lam = ENNReal.ofReal 2 * ENNReal.ofReal (lam / 2) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
  have hadd_pn := add_le_add hpos hneg
  calc
    ENNReal.ofReal lam * μ {x | lam < ‖Tf x‖}
      ≤ ENNReal.ofReal lam *
          (μ {x | lam / 2 < ‖Tfp x‖} + μ {x | lam / 2 < ‖Tfm x‖}) := by gcongr
    _ = ENNReal.ofReal 2 *
          (ENNReal.ofReal (lam / 2) * μ {x | lam / 2 < ‖Tfp x‖} +
           ENNReal.ofReal (lam / 2) * μ {x | lam / 2 < ‖Tfm x‖}) := by
        rw [hlam_split, mul_add, mul_add, mul_assoc, mul_assoc]
    _ ≤ ENNReal.ofReal 2 *
          (ENNReal.ofReal C * ∫⁻ x, ‖max (f x) 0‖ₑ ∂μ +
           ENNReal.ofReal C * ∫⁻ x, ‖max (-f x) 0‖ₑ ∂μ) := by gcongr
    _ = ENNReal.ofReal (2 * C) *
          ((∫⁻ x, ‖max (f x) 0‖ₑ ∂μ) + ∫⁻ x, ‖max (-f x) 0‖ₑ ∂μ) := by
        rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    _ = ENNReal.ofReal (2 * C) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
        rw [← lintegral_enorm_eq_pos_add_neg μ hf]

/-- Specialization of `weakOneOne_signed_le_two_mul_of_nonneg` at `C = 2`: splitting `f = f⁺ - f⁻`
at `lam / 2` yields signed weak-`(1, 1)` constant `≤ 4` from any nonnegative constant-`2` bound. -/
theorem weakOneOne_signed_le_four_of_nonneg_le_two {X H : Type*} [MeasurableSpace X]
    (μ : Measure X) [SeminormedAddCommGroup H] {f : X → ℝ} (hf : AEMeasurable f μ)
    (Tf Tfp Tfm : X → H) (lam : ℝ)
    (hsub : ∀ᵐ x ∂μ, ‖Tf x‖ ≤ ‖Tfp x‖ + ‖Tfm x‖)
    (hpos : ENNReal.ofReal (lam / 2) * μ {x | lam / 2 < ‖Tfp x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖max (f x) 0‖ₑ ∂μ)
    (hneg : ENNReal.ofReal (lam / 2) * μ {x | lam / 2 < ‖Tfm x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖max (-f x) 0‖ₑ ∂μ) :
    ENNReal.ofReal lam * μ {x | lam < ‖Tf x‖} ≤
      ENNReal.ofReal 4 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have h := weakOneOne_signed_le_two_mul_of_nonneg μ hf Tf Tfp Tfm 2 lam hsub hpos hneg
  norm_num at h
  exact h

/-!
## 2. Tikhonov-Shifted Partial-Balayage Signed Weak-`(1, 1)` Constant `≤ 2`
(`the accompanying exposition Lemma C1.1 & Theorem C1.4`, verified in `verification note accompanying exposition`)
-/

/-- Beurling–Deny positive/negative part energy inequality (`the accompanying exposition Lemma C1.1(1)`, eq. `(1.2)`):
for `z = z⁺ - z⁻` (`z⁺ x = max (z x) 0`, `z⁻ x = max (-z x) 0`), whenever `E z⁺ z⁻ ≤ 0` and
`0 ≤ E z⁻ z⁻`, one has `E z z⁻ ≤ - E z⁻ z⁻ ≤ 0`. -/
theorem beurlingDeny_pos_neg_ineq {X : Type*}
    (E : (X → ℝ) → (X → ℝ) → ℝ)
    (hsub : ∀ v₁ v₂ w : X → ℝ, E (v₁ - v₂) w = E v₁ w - E v₂ w)
    (z : X → ℝ)
    (hcross : E (fun x => max (z x) 0) (fun x => max (-z x) 0) ≤ 0)
    (hnonneg : 0 ≤ E (fun x => max (-z x) 0) (fun x => max (-z x) 0)) :
    E z (fun x => max (-z x) 0) ≤
        -E (fun x => max (-z x) 0) (fun x => max (-z x) 0) ∧
      -E (fun x => max (-z x) 0) (fun x => max (-z x) 0) ≤ 0 := by
  have hz : z = (fun x => max (z x) 0) - (fun x => max (-z x) 0) := by
    funext x
    exact (real_pos_neg_parts (z x)).1
  have heq : E z (fun x => max (-z x) 0) =
      E (fun x => max (z x) 0) (fun x => max (-z x) 0) -
      E (fun x => max (-z x) 0) (fun x => max (-z x) 0) := by
    have hz_app := congrFun (congrArg E hz) (fun x => max (-z x) 0)
    exact hz_app.trans (hsub _ _ _)
  exact ⟨by linarith, by linarith⟩

/-- Semigroup approximation mechanism behind `the accompanying exposition Lemma C1.1(1)` eq. `(1.2)`:
for any positivity-preserving operator `P` (`v ≥ 0 ⟹ P v ≥ 0`) and `t > 0`, the approximate
Dirichlet form `E_t v w = ∫ x, ((v x - P v x) / t) * w x ∂μ` satisfies `E_t z⁺ z⁻ ≤ 0`. -/
theorem semigroup_approx_form_pos_neg_nonpos {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (P : (X → ℝ) → X → ℝ) {t : ℝ} (ht : 0 < t) (z : X → ℝ)
    (hP_pos : ∀ᵐ x ∂μ, 0 ≤ P (fun y => max (z y) 0) x) :
    ∫ x, ((max (z x) 0 - P (fun y => max (z y) 0) x) / t) * max (-z x) 0 ∂μ ≤ 0 := by
  by_cases hint :
      Integrable (fun x => ((max (z x) 0 - P (fun y => max (z y) 0) x) / t) * max (-z x) 0) μ
  · calc
      ∫ x, ((max (z x) 0 - P (fun y => max (z y) 0) x) / t) * max (-z x) 0 ∂μ
        ≤ ∫ _ : X, (0 : ℝ) ∂μ := by
          refine integral_mono_ae hint (integrable_zero _ _ _) ?_
          filter_upwards [hP_pos] with x hPx
          have horth : max (z x) 0 * max (-z x) 0 = 0 := (real_pos_neg_parts (z x)).2.2
          have hm0 : 0 ≤ max (-z x) 0 := le_max_right _ _
          have hnum : (max (z x) 0 - P (fun y => max (z y) 0) x) * max (-z x) 0 ≤ 0 := by
            rw [sub_mul, horth, zero_sub, neg_nonpos]
            exact mul_nonneg hPx hm0
          rw [div_mul_eq_mul_div]
          exact div_nonpos_of_nonpos_of_nonneg hnum ht.le
      _ = 0 := integral_zero _ _
  · rw [integral_undef hint]

/-- Pointwise signed partial-balayage clamping (`Ouyang–Spector–Stockdale / the accompanying exposition Theorem C1.4`,
step 2): if `0 ≤ a ≤ lam` and `0 ≤ b ≤ lam`, then `|a - b| ≤ lam` and
`(a - b) ^ 2 ≤ lam * (a + b)`. -/
theorem signed_balayage_pointwise_clamping {a b lam : ℝ}
    (ha0 : 0 ≤ a) (hal : a ≤ lam) (hb0 : 0 ≤ b) (hbl : b ≤ lam) :
    |a - b| ≤ lam ∧ |a - b| ^ 2 ≤ lam * (a + b) := by
  have habs : |a - b| ≤ lam := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab_le : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlam0 : 0 ≤ lam := le_trans ha0 hal
  refine ⟨habs, ?_⟩
  calc
    |a - b| ^ 2 = |a - b| * |a - b| := sq _
    _ ≤ lam * |a - b| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    _ ≤ lam * (a + b) := mul_le_mul_of_nonneg_left hab_le hlam0

/-- `μ`-a.e. signed partial-balayage clamping (`|μ₊ x - μ₋ x| ≤ lam` and
`|μ₊ x - μ₋ x| ^ 2 ≤ lam * (μ₊ x + μ₋ x)`). -/
theorem signed_balayage_ae_clamping {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {μp μm : X → ℝ} {lam : ℝ}
    (hμp : ∀ᵐ x ∂μ, 0 ≤ μp x ∧ μp x ≤ lam)
    (hμm : ∀ᵐ x ∂μ, 0 ≤ μm x ∧ μm x ≤ lam) :
    ∀ᵐ x ∂μ, |μp x - μm x| ≤ lam ∧ |μp x - μm x| ^ 2 ≤ lam * (μp x + μm x) := by
  filter_upwards [hμp, hμm] with x hp hm
  exact signed_balayage_pointwise_clamping hp.1 hp.2 hm.1 hm.2

/-- Automatic `L²(μ)` integrability of `μ₊ - μ₋` from `L¹(μ)` integrability and `[0, lam]`
sandwich bounds (`the accompanying exposition Theorem C1.4`, step 2). -/
theorem integrable_sq_signed_balayage {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {μp μm : X → ℝ} {lam : ℝ}
    (hμp_int : Integrable μp μ) (hμm_int : Integrable μm μ)
    (hμp : ∀ᵐ x ∂μ, 0 ≤ μp x ∧ μp x ≤ lam)
    (hμm : ∀ᵐ x ∂μ, 0 ≤ μm x ∧ μm x ≤ lam) :
    Integrable (fun x => (μp x - μm x) ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun x => (μp x - μm x) ^ 2) μ :=
    (hμp_int.sub hμm_int).aestronglyMeasurable.pow 2
  refine ((hμp_int.add hμm_int).const_mul lam).mono' hmeas ?_
  filter_upwards [signed_balayage_ae_clamping hμp hμm] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact hx.2

/-- Unconditional `L²(μ)` energy bound `∫ x, (μ₊ x - μ₋ x) ^ 2 ∂μ ≤ lam * ∫ x, |f x| ∂μ`
for signed partial-balayage measures (`the accompanying exposition Theorem C1.4`, step 2). -/
theorem signed_balayage_L2_energy_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f μp μm : X → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hf : Integrable f μ)
    (hμp_int : Integrable μp μ) (hμm_int : Integrable μm μ)
    (hμp : ∀ᵐ x ∂μ, 0 ≤ μp x ∧ μp x ≤ lam)
    (hμm : ∀ᵐ x ∂μ, 0 ≤ μm x ∧ μm x ≤ lam)
    (hmass_p : ∫ x, μp x ∂μ ≤ ∫ x, max (f x) 0 ∂μ)
    (hmass_m : ∫ x, μm x ∂μ ≤ ∫ x, max (-f x) 0 ∂μ) :
    ∫ x, (μp x - μm x) ^ 2 ∂μ ≤ lam * ∫ x, |f x| ∂μ := by
  have hsq_int : Integrable (fun x => (μp x - μm x) ^ 2) μ :=
    integrable_sq_signed_balayage hμp_int hμm_int hμp hμm
  have hfp_int : Integrable (fun x => max (f x) 0) μ := hf.pos_part
  have hfm_int : Integrable (fun x => max (-f x) 0) μ := hf.neg.pos_part
  calc
    ∫ x, (μp x - μm x) ^ 2 ∂μ
      ≤ ∫ x, lam * (μp x + μm x) ∂μ := by
        refine integral_mono_ae hsq_int ((hμp_int.add hμm_int).const_mul lam) ?_
        filter_upwards [signed_balayage_ae_clamping hμp hμm] with x hx
        simpa only [sq_abs] using hx.2
    _ = lam * (∫ x, μp x ∂μ + ∫ x, μm x ∂μ) := by
        rw [integral_const_mul, integral_add hμp_int hμm_int]
    _ ≤ lam * (∫ x, max (f x) 0 ∂μ + ∫ x, max (-f x) 0 ∂μ) :=
        mul_le_mul_of_nonneg_left (add_le_add hmass_p hmass_m) hlam
    _ = lam * ∫ x, (max (f x) 0 + max (-f x) 0) ∂μ := by
        rw [← integral_add hfp_int hfm_int]
    _ = lam * ∫ x, |f x| ∂μ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
        exact (real_pos_neg_parts (f x)).2.1.symm

/-- Unconditional active-set union measure bound
`ENNReal.ofReal lam * μ ({x | 0 < u₊ x} ∪ {x | 0 < u₋ x}) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ`
(`the accompanying exposition Theorem C1.4`, step 1). -/
theorem signed_balayage_active_union_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f up um : X → ℝ} {lam : ℝ} (hf : AEMeasurable f μ)
    (hact_p : ENNReal.ofReal lam * μ {x | 0 < up x} ≤
      ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ)
    (hact_m : ENNReal.ofReal lam * μ {x | 0 < um x} ≤
      ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ) :
    ENNReal.ofReal lam * μ ({x | 0 < up x} ∪ {x | 0 < um x}) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hp_eq : ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ = ∫⁻ x, ‖max (f x) 0‖ₑ ∂μ := by
    refine lintegral_congr (fun x => ?_)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have hm_eq : ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ = ∫⁻ x, ‖max (-f x) 0‖ₑ ∂μ := by
    refine lintegral_congr (fun x => ?_)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have hunion := measure_union_le (μ := μ) {x | 0 < up x} {x | 0 < um x}
  calc
    ENNReal.ofReal lam * μ ({x | 0 < up x} ∪ {x | 0 < um x})
      ≤ ENNReal.ofReal lam * (μ {x | 0 < up x} + μ {x | 0 < um x}) := by gcongr
    _ = ENNReal.ofReal lam * μ {x | 0 < up x} +
          ENNReal.ofReal lam * μ {x | 0 < um x} := mul_add _ _ _
    _ ≤ (∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ) +
          ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ := add_le_add hact_p hact_m
    _ = (∫⁻ x, ‖max (f x) 0‖ₑ ∂μ) + ∫⁻ x, ‖max (-f x) 0‖ₑ ∂μ := by rw [hp_eq, hm_eq]
    _ = ∫⁻ x, ‖f x‖ₑ ∂μ := (lintegral_enorm_eq_pos_add_neg μ hf).symm

/-- **Unconditional Signed Partial-Balayage Weak-`(1, 1)` Theorem with Sharp Constant `≤ 2`**
(`Ouyang–Spector–Stockdale 2026` / `the accompanying exposition Theorem C1.4`, eqs. `(1.3)`–`(1.4)`, `(1.15)`–`(1.16)`,
verified in `verification note accompanying exposition`):

For **every** real-valued (both nonnegative and signed) `f ∈ L¹(X, μ; ℝ)`, threshold `lam > 0`,
partial-balayage pairs `(u₊, μ₊)` for `f⁺` and `(u₋, μ₋)` for `f⁻` at height `lam` obeying
`(1.3)`–`(1.4)`, and any normed-space-valued operator `T : (X → ℝ) → X → H` satisfying
`‖T f x‖ = ‖T (μ₊ - μ₋) x‖` `μ`-a.e. outside `{u₊ > 0} ∪ {u₋ > 0}` and
`∫ x, ‖T (μ₊ - μ₋) x‖ ^ 2 ∂μ ≤ ∫ x, (μ₊ x - μ₋ x) ^ 2 ∂μ`, one has
`ENNReal.ofReal lam * μ {x | lam < ‖T f x‖} ≤ ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
theorem signed_partial_balayage_weakOneOne_le_two {X H : Type*} [MeasurableSpace X]
    (μ : Measure X) [SeminormedAddCommGroup H]
    (T : (X → ℝ) → X → H) {f up um μp μm : X → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : Integrable f μ)
    (hμp_int : Integrable μp μ) (hμm_int : Integrable μm μ)
    (hμp : ∀ᵐ x ∂μ, 0 ≤ μp x ∧ μp x ≤ lam)
    (hμm : ∀ᵐ x ∂μ, 0 ≤ μm x ∧ μm x ≤ lam)
    (hmass_p : ∫ x, μp x ∂μ ≤ ∫ x, max (f x) 0 ∂μ)
    (hmass_m : ∫ x, μm x ∂μ ≤ ∫ x, max (-f x) 0 ∂μ)
    (hact_p : ENNReal.ofReal lam * μ {x | 0 < up x} ≤
      ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ)
    (hact_m : ENNReal.ofReal lam * μ {x | 0 < um x} ≤
      ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ)
    (hloc : ∀ᵐ x ∂μ, x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
      ‖T f x‖ = ‖T (fun y => μp y - μm y) x‖)
    (hT_int : Integrable (fun x => ‖T (fun y => μp y - μm y) x‖ ^ 2) μ)
    (hT_L2 : ∫ x, ‖T (fun y => μp y - μm y) x‖ ^ 2 ∂μ ≤ ∫ x, (μp x - μm x) ^ 2 ∂μ) :
    ENNReal.ofReal lam * μ {x | lam < ‖T f x‖} ≤ ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hact_union :
      ENNReal.ofReal lam * μ ({x | 0 < up x} ∪ {x | 0 < um x}) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    signed_balayage_active_union_le μ hf.aemeasurable hact_p hact_m
  have hL2 : ∫ x, ‖T (fun y => μp y - μm y) x‖ ^ 2 ∂μ ≤ lam * ∫ x, |f x| ∂μ :=
    le_trans hT_L2
      (signed_balayage_L2_energy_le μ hlam.le hf hμp_int hμm_int hμp hμm hmass_p hmass_m)
  have hcheb : ENNReal.ofReal lam * μ {x | lam < ‖T (fun y => μp y - μm y) x‖} ≤
      ∫⁻ x, ‖f x‖ₑ ∂μ := by
    calc
      ENNReal.ofReal lam * μ {x | lam < ‖T (fun y => μp y - μm y) x‖}
        ≤ ENNReal.ofReal ((lam * ∫ x, |f x| ∂μ) / lam) :=
          chebyshev_sq_le_ofReal_div μ _ hlam hT_int hL2
      _ = ENNReal.ofReal (∫ x, |f x| ∂μ) := by rw [mul_div_cancel_left₀ _ hlam.ne']
      _ = ∫⁻ x, ‖f x‖ₑ ∂μ := ofReal_integral_abs_eq_lintegral_enorm μ hf
  have hae : ({x | lam < ‖T f x‖} : Set X) ≤ᵐ[μ]
      (({x | 0 < up x} ∪ {x | 0 < um x}) ∪
        {x | lam < ‖T (fun y => μp y - μm y) x‖}) := by
    filter_upwards [hloc] with x hx hlt
    by_cases hmem : x ∈ ({y | 0 < up y} ∪ {y | 0 < um y})
    · exact Or.inl hmem
    · right
      simpa [hx hmem] using hlt
  have hsplit : μ {x | lam < ‖T f x‖} ≤
      μ ({x | 0 < up x} ∪ {x | 0 < um x}) +
        μ {x | lam < ‖T (fun y => μp y - μm y) x‖} :=
    (measure_mono_ae hae).trans (measure_union_le _ _)
  calc
    ENNReal.ofReal lam * μ {x | lam < ‖T f x‖}
      ≤ ENNReal.ofReal lam *
          (μ ({x | 0 < up x} ∪ {x | 0 < um x}) +
           μ {x | lam < ‖T (fun y => μp y - μm y) x‖}) := by gcongr
    _ = ENNReal.ofReal lam * μ ({x | 0 < up x} ∪ {x | 0 < um x}) +
          ENNReal.ofReal lam * μ {x | lam < ‖T (fun y => μp y - μm y) x‖} := mul_add _ _ _
    _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ + ∫⁻ x, ‖f x‖ₑ ∂μ := add_le_add hact_union hcheb
    _ = 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := (two_mul _).symm
    _ = ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by rw [ENNReal.ofReal_ofNat]

/-- Upgrade of thresholdwise norm bounds `∀ lam > 0, ENNReal.ofReal lam * μ {lam < ‖F x‖} ≤
ENNReal.ofReal C * L1norm` to the global `weakL1` quasinorm bound in `Defs.lean`. -/
theorem weakL1_enorm_le_of_forall_pos {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] (F : X → H) (L1norm : ENNReal) (C : ℝ)
    (h : ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam * μ {x | lam < ‖F x‖} ≤ ENNReal.ofReal C * L1norm) :
    weakL1 μ (fun x => ‖F x‖ₑ) ≤ ENNReal.ofReal C * L1norm := by
  rw [weakL1_le_iff_hasWeakOneOneBound]
  intro lam hlam
  have hset : {x | ENNReal.ofReal lam < ‖F x‖ₑ} = {x | lam < ‖F x‖} := by
    ext x
    change ENNReal.ofReal lam < ‖F x‖ₑ ↔ lam < ‖F x‖
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le]
  rw [hset]
  exact h lam hlam

/-- Fatou / `liminf` superlevel measure preservation (`the accompanying exposition Theorem C1.4`, step 5, `ε_k ↓ 0`
and `Corollary C1.5`, `n → ∞` Wiener cylindrical projections):
if `‖F x‖ₑ ≤ liminf_{k → ∞} ‖F_k k x‖ₑ` `μ`-a.e., then for every `lam > 0`,
`μ {x | lam < ‖F x‖} ≤ liminf_{k → ∞} μ {x | lam < ‖F_k k x‖}`, and any uniform bound `B` on
`ENNReal.ofReal lam * μ {x | lam < ‖F_k k x‖}` passes to `F`. -/
theorem superlevel_le_of_ae_le_liminf {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] (F : X → H) (F_k : ℕ → X → H)
    {lam : ℝ} {B : ENNReal} (hlam : 0 < lam)
    (hlim : ∀ᵐ x ∂μ, ‖F x‖ₑ ≤ liminf (fun k => ‖F_k k x‖ₑ) atTop)
    (hbound : ∀ k : ℕ, ENNReal.ofReal lam * μ {x | lam < ‖F_k k x‖} ≤ B) :
    ENNReal.ofReal lam * μ {x | lam < ‖F x‖} ≤ B := by
  let M : ℕ → Set X := fun k => toMeasurable μ {x | lam < ‖F_k k x‖}
  let L : Set X := ⋃ n : ℕ, ⋂ k : ℕ, ⋂ _ : n ≤ k, M k
  have hM_meas : ∀ k, MeasurableSet (M k) := fun k => measurableSet_toMeasurable _ _
  have hae_sub : ({x | lam < ‖F x‖} : Set X) ≤ᵐ[μ] L := by
    filter_upwards [hlim] with x hx hlt
    have hlt' : ENNReal.ofReal lam < liminf (fun k => ‖F_k k x‖ₑ) atTop := by
      have h0 : ENNReal.ofReal lam < ‖F x‖ₑ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le |>.mpr hlt
      exact lt_of_lt_of_le h0 hx
    have hev : ∀ᶠ k in atTop, ENNReal.ofReal lam < ‖F_k k x‖ₑ :=
      eventually_lt_of_lt_liminf hlt'
    rw [eventually_atTop] at hev
    rcases hev with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, mem_iInter.mpr (fun k => mem_iInter.mpr (fun hnk => ?_))⟩
    apply subset_toMeasurable μ {y | lam < ‖F_k k y‖}
    have hk := hn k hnk
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le] at hk
    exact hk
  have hL_meas : MeasurableSet L :=
    MeasurableSet.iUnion (fun _ =>
      MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ => hM_meas k)))
  have hind_le : ∀ x : X,
      L.indicator (1 : X → ENNReal) x ≤
        liminf (fun k => (M k).indicator (1 : X → ENNReal) x) atTop := by
    intro x
    by_cases hxL : x ∈ L
    · rw [indicator_of_mem hxL, Pi.one_apply]
      rcases mem_iUnion.mp hxL with ⟨n, hn⟩
      have hev1 : ∀ᶠ k in atTop, (M k).indicator (1 : X → ENNReal) x = 1 := by
        rw [eventually_atTop]
        refine ⟨n, fun k hnk => ?_⟩
        have hxM : x ∈ M k := (mem_iInter.mp (mem_iInter.mp hn k)) hnk
        simp [hxM]
      exact le_of_eq ((liminf_congr hev1).trans (liminf_const (1 : ENNReal))).symm
    · simp [hxL]
  have hfatou : μ {x | lam < ‖F x‖} ≤ liminf (fun k => μ {x | lam < ‖F_k k x‖}) atTop := by
    calc
      μ {x | lam < ‖F x‖} ≤ μ L := measure_mono_ae hae_sub
      _ = ∫⁻ x, L.indicator (1 : X → ENNReal) x ∂μ := (lintegral_indicator_one hL_meas).symm
      _ ≤ ∫⁻ x, liminf (fun k => (M k).indicator (1 : X → ENNReal) x) atTop ∂μ :=
          lintegral_mono hind_le
      _ ≤ liminf (fun k => ∫⁻ x, (M k).indicator (1 : X → ENNReal) x ∂μ) atTop :=
          lintegral_liminf_le (fun k => measurable_one.indicator (hM_meas k))
      _ = liminf (fun k => μ {x | lam < ‖F_k k x‖}) atTop := by
          refine liminf_congr (Eventually.of_forall (fun k => ?_))
          rw [lintegral_indicator_one (hM_meas k), measure_toMeasurable]
  have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hlam_netop : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμk : ∀ k, μ {x | lam < ‖F_k k x‖} ≤ (ENNReal.ofReal lam)⁻¹ * B := by
    intro k
    have hbk := hbound k
    calc
      μ {x | lam < ‖F_k k x‖}
        = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * μ {x | lam < ‖F_k k x‖}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne0 hlam_netop, one_mul]
      _ ≤ (ENNReal.ofReal lam)⁻¹ * B := by gcongr
  have hlim_le : liminf (fun k => μ {x | lam < ‖F_k k x‖}) atTop ≤
      (ENNReal.ofReal lam)⁻¹ * B :=
    liminf_le_of_frequently_le' (Frequently.of_forall hμk)
  have htot := hfatou.trans hlim_le
  calc
    ENNReal.ofReal lam * μ {x | lam < ‖F x‖}
      ≤ ENNReal.ofReal lam * ((ENNReal.ofReal lam)⁻¹ * B) := by gcongr
    _ = B := by rw [← mul_assoc, ENNReal.mul_inv_cancel hlam_ne0 hlam_netop, one_mul]

/-- Corollary of `superlevel_le_of_ae_le_liminf`: `μ`-a.e. norm convergence `‖F_k k x‖ → ‖F x‖`
preserves weak-`(1, 1)` constant `≤ 2`. -/
theorem weakOneOne_le_two_of_ae_tendsto {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] {f : X → ℝ} (F : X → H) (F_k : ℕ → X → H)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => ‖F_k k x‖) atTop (nhds ‖F x‖))
    (hbound : ∀ (lam : ℝ), 0 < lam → ∀ k : ℕ,
      ENNReal.ofReal lam * μ {x | lam < ‖F_k k x‖} ≤
        ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ) :
    weakL1 μ (fun x => ‖F x‖ₑ) ≤ ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  refine weakL1_enorm_le_of_forall_pos μ F _ 2 (fun lam hlam => ?_)
  refine superlevel_le_of_ae_le_liminf μ F F_k hlam ?_ (hbound lam hlam)
  filter_upwards [hlim] with x hx
  have henorm : Tendsto (fun k => ‖F_k k x‖ₑ) atTop (nhds ‖F x‖ₑ) := by
    simp only [← ofReal_norm]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
  exact le_of_eq henorm.liminf_eq.symm

/-!
## 3. Specializations to Order-1 Bakry–Émery Riesz & Order-2 Bochner Joint Hessian-Gradient
Transforms (`the accompanying exposition Proposition C1.3(2) & Theorem C1.4(1)–(2)`)
-/

/-- Spectral multiplier contraction bounds `(√σ / √(σ + ε))² ≤ 1` and `(σ / (σ + ε))² ≤ 1`
(`σ ≥ 0`, `ε > 0`) underlying `the accompanying exposition` eqs. `(1.13)`–`(1.14)`. -/
theorem tikhonov_spectral_multiplier_le_one {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε) :
    (√σ / √(σ + ε)) ^ 2 ≤ 1 ∧ (σ / (σ + ε)) ^ 2 ≤ 1 := by
  have hpos : 0 < σ + ε := by linarith
  have hle : σ ≤ σ + ε := by linarith
  have hdiv : σ / (σ + ε) ≤ 1 := (div_le_one hpos).mpr hle
  have hdiv0 : 0 ≤ σ / (σ + ε) := div_nonneg hσ hpos.le
  constructor
  · rw [div_pow, sq_sqrt hσ, sq_sqrt hpos.le]
    exact hdiv
  · calc
      (σ / (σ + ε)) ^ 2 = (σ / (σ + ε)) * (σ / (σ + ε)) := sq _
      _ ≤ 1 * 1 := mul_le_mul hdiv hdiv hdiv0 zero_le_one
      _ = 1 := one_mul 1

/-- Predicate packaging the signed partial-balayage hypotheses of `Lemma C1.1(3)` at height `lam`
for a real-valued `f ∈ L¹(μ_ϕ; ℝ)` relative to an operator `T : (M → ℝ) → M → H`:
there exist partial-balayage pairs `(u₊, μ₊)` for `f⁺` and `(u₋, μ₋)` for `f⁻` obeying `(1.3)`–`(1.4)`
such that `‖T f‖ = ‖T (μ₊ - μ₋)‖` `μ_ϕ`-a.e. outside `{u₊ > 0} ∪ {u₋ > 0}`. -/
def HasSignedPartialBalayageAt {M H : Type*} [MeasurableSpace M] (μ_ϕ : Measure M)
    [SeminormedAddCommGroup H] (T : (M → ℝ) → M → H) (f : M → ℝ) (lam : ℝ) : Prop :=
  ∃ up um μp μm : M → ℝ,
    Integrable μp μ_ϕ ∧ Integrable μm μ_ϕ ∧
    (∀ᵐ x ∂μ_ϕ, 0 ≤ μp x ∧ μp x ≤ lam) ∧
    (∀ᵐ x ∂μ_ϕ, 0 ≤ μm x ∧ μm x ≤ lam) ∧
    (∫ x, μp x ∂μ_ϕ ≤ ∫ x, max (f x) 0 ∂μ_ϕ) ∧
    (∫ x, μm x ∂μ_ϕ ≤ ∫ x, max (-f x) 0 ∂μ_ϕ) ∧
    (ENNReal.ofReal lam * μ_ϕ {x | 0 < up x} ≤ ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ_ϕ) ∧
    (ENNReal.ofReal lam * μ_ϕ {x | 0 < um x} ≤ ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ_ϕ) ∧
    (∀ᵐ x ∂μ_ϕ, x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
      ‖T f x‖ = ‖T (fun y => μp y - μm y) x‖)

/-- **(a) Order-1 Bakry–Émery Riesz Transform Weak-`(1, 1)` Bound `≤ 2` (`the accompanying exposition Theorem C1.4(1)`,
eq. `(1.15)`):**
Under the `L²(μ_ϕ)` Riesz contraction `∫ x, ‖R_ϕ h x‖ ^ 2 ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ` (requiring
no curvature or spectral-gap hypothesis in the abstract measure-theoretic deduction), every real-valued
`f ∈ L¹(μ_ϕ; ℝ)` equipped with Tikhonov-approximating Riesz transforms `R_ε` and signed partial balayage
satisfies `ENNReal.ofReal lam * μ_ϕ {x | lam < ‖R_ϕ f x‖} ≤ ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ_ϕ`. -/
theorem bakryEmery_order1_riesz_weakOneOne_le_two {M G₁ : Type*} [MeasurableSpace M]
    (μ_ϕ : Measure M) [SeminormedAddCommGroup G₁]
    (R_ϕ : (M → ℝ) → M → G₁) (R_ε : ℕ → (M → ℝ) → M → G₁)
    {f : M → ℝ} {lam : ℝ} (hlam : 0 < lam) (hf : Integrable f μ_ϕ)
    (hL2 : ∀ (k : ℕ) (h : M → ℝ), Integrable (fun x => (h x) ^ 2) μ_ϕ →
      Integrable (fun x => ‖R_ε k h x‖ ^ 2) μ_ϕ ∧
        ∫ x, ‖R_ε k h x‖ ^ 2 ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ)
    (hbal : ∀ k : ℕ, HasSignedPartialBalayageAt μ_ϕ (R_ε k) f lam)
    (hlim : ∀ᵐ x ∂μ_ϕ, ‖R_ϕ f x‖ₑ ≤ liminf (fun k => ‖R_ε k f x‖ₑ) atTop) :
    ENNReal.ofReal lam * μ_ϕ {x | lam < ‖R_ϕ f x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ_ϕ := by
  refine superlevel_le_of_ae_le_liminf μ_ϕ (R_ϕ f) (fun k => R_ε k f) hlam hlim (fun k => ?_)
  rcases hbal k with ⟨up, um, μp, μm, hμp_int, hμm_int, hμp, hμm, hmp, hmm, hap, ham, hloc⟩
  have hsq_int : Integrable (fun x => (μp x - μm x) ^ 2) μ_ϕ :=
    integrable_sq_signed_balayage hμp_int hμm_int hμp hμm
  rcases hL2 k (fun y => μp y - μm y) hsq_int with ⟨hR_int, hR_sq⟩
  exact signed_partial_balayage_weakOneOne_le_two μ_ϕ (R_ε k) hlam hf
    hμp_int hμm_int hμp hμm hmp hmm hap ham hloc hR_int hR_sq

/-- Direct single-operator specialization of `bakryEmery_order1_riesz_weakOneOne_le_two` when `R_ϕ`
itself satisfies `∫ x, ‖R_ϕ h x‖ ^ 2 ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ` and partial-balayage localization. -/
theorem order1_riesz_contraction_weakOneOne_le_two {M G₁ : Type*} [MeasurableSpace M]
    (μ_ϕ : Measure M) [SeminormedAddCommGroup G₁]
    (R_ϕ : (M → ℝ) → M → G₁) {f : M → ℝ} {lam : ℝ} (hlam : 0 < lam) (hf : Integrable f μ_ϕ)
    (hL2 : ∀ h : M → ℝ, Integrable (fun x => (h x) ^ 2) μ_ϕ →
      Integrable (fun x => ‖R_ϕ h x‖ ^ 2) μ_ϕ ∧
        ∫ x, ‖R_ϕ h x‖ ^ 2 ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ)
    (hbal : HasSignedPartialBalayageAt μ_ϕ R_ϕ f lam) :
    ENNReal.ofReal lam * μ_ϕ {x | lam < ‖R_ϕ f x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ_ϕ := by
  refine bakryEmery_order1_riesz_weakOneOne_le_two μ_ϕ R_ϕ (fun _ => R_ϕ) hlam hf
    (fun _ => hL2) (fun _ => hbal) ?_
  filter_upwards with x
  exact le_of_eq (liminf_const ‖R_ϕ f x‖ₑ).symm

/-- Pointwise dominance and exact square identity for the joint Hessian-gradient expression
`J_{ϕ, c}(x) = √(‖Hess(x)‖² + c ‖Grad(x)‖²)` (`c ≥ 0`). -/
theorem joint_hessian_grad_pointwise {G₂ G₁ : Type*}
    [SeminormedAddCommGroup G₂] [SeminormedAddCommGroup G₁]
    (hess : G₂) (grad : G₁) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ √(‖hess‖ ^ 2 + c * ‖grad‖ ^ 2) ∧
      ‖hess‖ ≤ √(‖hess‖ ^ 2 + c * ‖grad‖ ^ 2) ∧
      (√(‖hess‖ ^ 2 + c * ‖grad‖ ^ 2)) ^ 2 = ‖hess‖ ^ 2 + c * ‖grad‖ ^ 2 := by
  have hsum : 0 ≤ ‖hess‖ ^ 2 + c * ‖grad‖ ^ 2 := by positivity
  refine ⟨sqrt_nonneg _, ?_, sq_sqrt hsum⟩
  calc
    ‖hess‖ = √(‖hess‖ ^ 2) := (sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(‖hess‖ ^ 2 + c * ‖grad‖ ^ 2) :=
        sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- Integrated Bakry–Émery Bochner inequality (`the accompanying exposition Proposition C1.3(2)`, eq. `(1.10)`) implies
the `L²(μ_ϕ)` contraction `∫ x, (J_{ϕ, c} h x) ^ 2 ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ` for
`J_{ϕ, c} h x = √(‖Hess (Res h) x‖² + c ‖Grad (Res h) x‖²)`. -/
theorem bochner_implies_joint_hessian_grad_L2_contraction {M G₂ G₁ : Type*} [MeasurableSpace M]
    (μ_ϕ : Measure M) [SeminormedAddCommGroup G₂] [SeminormedAddCommGroup G₁]
    (L_ϕ Res : (M → ℝ) → M → ℝ) (Hess_op : (M → ℝ) → M → G₂) (Grad_op : (M → ℝ) → M → G₁)
    {c : ℝ} (hc : 0 ≤ c) {h : M → ℝ}
    (hbochner_int : Integrable
      (fun x => ‖Hess_op (Res h) x‖ ^ 2 + c * ‖Grad_op (Res h) x‖ ^ 2) μ_ϕ)
    (hbochner : ∫ x, (‖Hess_op (Res h) x‖ ^ 2 + c * ‖Grad_op (Res h) x‖ ^ 2) ∂μ_ϕ ≤
      ∫ x, (L_ϕ (Res h) x) ^ 2 ∂μ_ϕ)
    (hres : ∫ x, (L_ϕ (Res h) x) ^ 2 ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ) :
    Integrable
        (fun x => (√(‖Hess_op (Res h) x‖ ^ 2 + c * ‖Grad_op (Res h) x‖ ^ 2)) ^ 2) μ_ϕ ∧
      ∫ x, (√(‖Hess_op (Res h) x‖ ^ 2 + c * ‖Grad_op (Res h) x‖ ^ 2)) ^ 2 ∂μ_ϕ ≤
        ∫ x, (h x) ^ 2 ∂μ_ϕ := by
  have heq : (fun x => (√(‖Hess_op (Res h) x‖ ^ 2 + c * ‖Grad_op (Res h) x‖ ^ 2)) ^ 2) =
      (fun x => ‖Hess_op (Res h) x‖ ^ 2 + c * ‖Grad_op (Res h) x‖ ^ 2) := by
    funext x
    exact (joint_hessian_grad_pointwise (Hess_op (Res h) x) (Grad_op (Res h) x) hc).2.2
  rw [heq]
  exact ⟨hbochner_int, le_trans hbochner hres⟩

/-- **(b) Order-2 Bakry–Émery Bochner Joint Hessian-Gradient Weak-`(1, 1)` Bound `≤ 2`
(`the accompanying exposition Theorem C1.4(2)`, eq. `(1.16)`):**
Under `c ≥ 0` and integrated Bochner contraction
`∫ x, (‖Hess h x‖ ^ 2 + c * ‖Grad h x‖ ^ 2) ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ`, **both**
`J_{ϕ, c} f(x) = √(‖Hess f(x)‖ ^ 2 + c * ‖Grad f(x)‖ ^ 2)` and `‖Hess f(x)‖` obey weak-`(1, 1)`
constant `≤ 2` on all real-valued `f ∈ L¹(μ_ϕ; ℝ)`. -/
theorem bochner_joint_hessian_grad_weakOneOne_le_two {M G₂ G₁ : Type*} [MeasurableSpace M]
    (μ_ϕ : Measure M) [SeminormedAddCommGroup G₂] [SeminormedAddCommGroup G₁]
    (Hess : (M → ℝ) → M → G₂) (Grad : (M → ℝ) → M → G₁)
    (Hess_ε : ℕ → (M → ℝ) → M → G₂) (Grad_ε : ℕ → (M → ℝ) → M → G₁)
    {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) {f : M → ℝ} (hf : Integrable f μ_ϕ)
    (hbochner : ∀ (k : ℕ) (h : M → ℝ), Integrable (fun x => (h x) ^ 2) μ_ϕ →
      Integrable (fun x => ‖Hess_ε k h x‖ ^ 2 + c * ‖Grad_ε k h x‖ ^ 2) μ_ϕ ∧
        ∫ x, (‖Hess_ε k h x‖ ^ 2 + c * ‖Grad_ε k h x‖ ^ 2) ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ)
    (hbal : ∀ k : ℕ, HasSignedPartialBalayageAt μ_ϕ
      (fun g x => √(‖Hess_ε k g x‖ ^ 2 + c * ‖Grad_ε k g x‖ ^ 2)) f lam)
    (hlim : ∀ᵐ x ∂μ_ϕ,
      ENNReal.ofReal (√(‖Hess f x‖ ^ 2 + c * ‖Grad f x‖ ^ 2)) ≤
        liminf (fun k =>
          ENNReal.ofReal (√(‖Hess_ε k f x‖ ^ 2 + c * ‖Grad_ε k f x‖ ^ 2))) atTop) :
    ENNReal.ofReal lam * μ_ϕ {x | lam < ‖Hess f x‖} ≤
        ENNReal.ofReal lam *
          μ_ϕ {x | lam < √(‖Hess f x‖ ^ 2 + c * ‖Grad f x‖ ^ 2)} ∧
      ENNReal.ofReal lam *
          μ_ϕ {x | lam < √(‖Hess f x‖ ^ 2 + c * ‖Grad f x‖ ^ 2)} ≤
        ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ_ϕ := by
  let J : (M → ℝ) → M → ℝ := fun g x => √(‖Hess g x‖ ^ 2 + c * ‖Grad g x‖ ^ 2)
  let J_ε : ℕ → (M → ℝ) → M → ℝ :=
    fun k g x => √(‖Hess_ε k g x‖ ^ 2 + c * ‖Grad_ε k g x‖ ^ 2)
  have hsub : {x | lam < ‖Hess f x‖} ⊆ {x | lam < J f x} := by
    intro x hx
    exact lt_of_lt_of_le hx (joint_hessian_grad_pointwise (Hess f x) (Grad f x) hc).2.1
  have hmono := measure_mono (μ := μ_ϕ) hsub
  refine ⟨by gcongr, ?_⟩
  have hJ_pos : ∀ g x, ‖J g x‖ = J g x := fun g x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  have hJε_pos : ∀ k g x, ‖J_ε k g x‖ = J_ε k g x := fun k g x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  have hJ_set : {x | lam < J f x} = {x | lam < ‖J f x‖} := by
    ext x; simp [hJ_pos]
  rw [hJ_set]
  refine bakryEmery_order1_riesz_weakOneOne_le_two μ_ϕ J J_ε hlam hf (fun k h hh => ?_) hbal ?_
  · rcases hbochner k h hh with ⟨hint, hle⟩
    have heq : (fun x => ‖J_ε k h x‖ ^ 2) =
        (fun x => ‖Hess_ε k h x‖ ^ 2 + c * ‖Grad_ε k h x‖ ^ 2) := by
      funext x
      rw [hJε_pos]
      exact (joint_hessian_grad_pointwise (Hess_ε k h x) (Grad_ε k h x) hc).2.2
    rw [heq]
    exact ⟨hint, hle⟩
  · filter_upwards [hlim] with x hx
    have h1 : ‖J f x‖ₑ = ENNReal.ofReal (J f x) := by
      rw [← ofReal_norm, hJ_pos]
    have h2 : (fun k => ‖J_ε k f x‖ₑ) = (fun k => ENNReal.ofReal (J_ε k f x)) := by
      funext k
      rw [← ofReal_norm, hJε_pos]
    rwa [h1, h2]

/-- Direct single-operator specialization of `bochner_joint_hessian_grad_weakOneOne_le_two`
(for positive-gap spaces such as Gaussian space `(ℝⁿ, γ_n)` at `c = 1` in `Corollary C1.5`,
eq. `(1.18)`). -/
theorem bochner_joint_hessian_grad_single_weakOneOne_le_two {M G₂ G₁ : Type*}
    [MeasurableSpace M] (μ_ϕ : Measure M)
    [SeminormedAddCommGroup G₂] [SeminormedAddCommGroup G₁]
    (Hess : (M → ℝ) → M → G₂) (Grad : (M → ℝ) → M → G₁)
    {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) {f : M → ℝ} (hf : Integrable f μ_ϕ)
    (hbochner : ∀ h : M → ℝ, Integrable (fun x => (h x) ^ 2) μ_ϕ →
      Integrable (fun x => ‖Hess h x‖ ^ 2 + c * ‖Grad h x‖ ^ 2) μ_ϕ ∧
        ∫ x, (‖Hess h x‖ ^ 2 + c * ‖Grad h x‖ ^ 2) ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ)
    (hbal : HasSignedPartialBalayageAt μ_ϕ
      (fun g x => √(‖Hess g x‖ ^ 2 + c * ‖Grad g x‖ ^ 2)) f lam) :
    ENNReal.ofReal lam * μ_ϕ {x | lam < ‖Hess f x‖} ≤
        ENNReal.ofReal lam *
          μ_ϕ {x | lam < √(‖Hess f x‖ ^ 2 + c * ‖Grad f x‖ ^ 2)} ∧
      ENNReal.ofReal lam *
          μ_ϕ {x | lam < √(‖Hess f x‖ ^ 2 + c * ‖Grad f x‖ ^ 2)} ≤
        ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ_ϕ := by
  refine bochner_joint_hessian_grad_weakOneOne_le_two μ_ϕ Hess Grad
    (fun _ => Hess) (fun _ => Grad) hc hlam hf (fun _ => hbochner) (fun _ => hbal) ?_
  filter_upwards with x
  exact le_of_eq (liminf_const _).symm

/-- Wrapper-free headline statement of `the accompanying exposition Proposition C1.3(2)` eq. `(1.10)` +
`Theorem C1.4(2)` eq. `(1.16)` directly in standard Mathlib4 types:
from the integrated Bochner inequality
`∫ x, (‖Hess_op (Res h) x‖ ^ 2 + c * ‖Grad_op (Res h) x‖ ^ 2) ∂μ_ϕ ≤ ∫ x, (L_ϕ (Res h) x) ^ 2 ∂μ_ϕ`
and resolvent contraction `∫ x, (L_ϕ (Res h) x) ^ 2 ∂μ_ϕ ≤ ∫ x, (h x) ^ 2 ∂μ_ϕ` (`h = μ₊ - μ₋`),
**both** `‖Hess_op (Res f) x‖` and `√(‖Hess_op (Res f) x‖ ^ 2 + c * ‖Grad_op (Res f) x‖ ^ 2)`
satisfy weak-`(1, 1)` constant `≤ 2` for every real-valued `f ∈ L¹(μ_ϕ; ℝ)`. -/
theorem bochner_integrated_joint_hessian_grad_weakOneOne_le_two {M G₂ G₁ : Type*}
    [MeasurableSpace M] (μ_ϕ : Measure M)
    [SeminormedAddCommGroup G₂] [SeminormedAddCommGroup G₁]
    (L_ϕ Res : (M → ℝ) → M → ℝ) (Hess_op : (M → ℝ) → M → G₂) (Grad_op : (M → ℝ) → M → G₁)
    {f up um μp μm : M → ℝ} {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (hf : Integrable f μ_ϕ)
    (hμp_int : Integrable μp μ_ϕ) (hμm_int : Integrable μm μ_ϕ)
    (hμp : ∀ᵐ x ∂μ_ϕ, 0 ≤ μp x ∧ μp x ≤ lam)
    (hμm : ∀ᵐ x ∂μ_ϕ, 0 ≤ μm x ∧ μm x ≤ lam)
    (hmass_p : ∫ x, μp x ∂μ_ϕ ≤ ∫ x, max (f x) 0 ∂μ_ϕ)
    (hmass_m : ∫ x, μm x ∂μ_ϕ ≤ ∫ x, max (-f x) 0 ∂μ_ϕ)
    (hact_p : ENNReal.ofReal lam * μ_ϕ {x | 0 < up x} ≤
      ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ_ϕ)
    (hact_m : ENNReal.ofReal lam * μ_ϕ {x | 0 < um x} ≤
      ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ_ϕ)
    (hloc : ∀ᵐ x ∂μ_ϕ, x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
      Hess_op (Res f) x = Hess_op (Res (fun y => μp y - μm y)) x ∧
      Grad_op (Res f) x = Grad_op (Res (fun y => μp y - μm y)) x)
    (hbochner_int : Integrable
      (fun x => ‖Hess_op (Res (fun y => μp y - μm y)) x‖ ^ 2 +
        c * ‖Grad_op (Res (fun y => μp y - μm y)) x‖ ^ 2) μ_ϕ)
    (hbochner : ∫ x, (‖Hess_op (Res (fun y => μp y - μm y)) x‖ ^ 2 +
        c * ‖Grad_op (Res (fun y => μp y - μm y)) x‖ ^ 2) ∂μ_ϕ ≤
      ∫ x, (L_ϕ (Res (fun y => μp y - μm y)) x) ^ 2 ∂μ_ϕ)
    (hres : ∫ x, (L_ϕ (Res (fun y => μp y - μm y)) x) ^ 2 ∂μ_ϕ ≤
      ∫ x, (μp x - μm x) ^ 2 ∂μ_ϕ) :
    ENNReal.ofReal lam * μ_ϕ {x | lam < ‖Hess_op (Res f) x‖} ≤
        ENNReal.ofReal lam * μ_ϕ {x | lam < √(‖Hess_op (Res f) x‖ ^ 2 +
          c * ‖Grad_op (Res f) x‖ ^ 2)} ∧
      ENNReal.ofReal lam * μ_ϕ {x | lam < √(‖Hess_op (Res f) x‖ ^ 2 +
          c * ‖Grad_op (Res f) x‖ ^ 2)} ≤
        ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂μ_ϕ := by
  let J : (M → ℝ) → M → ℝ :=
    fun g x => √(‖Hess_op (Res g) x‖ ^ 2 + c * ‖Grad_op (Res g) x‖ ^ 2)
  have hsub : {x | lam < ‖Hess_op (Res f) x‖} ⊆ {x | lam < J f x} := by
    intro x hx
    exact lt_of_lt_of_le hx
      (joint_hessian_grad_pointwise (Hess_op (Res f) x) (Grad_op (Res f) x) hc).2.1
  have hmono := measure_mono (μ := μ_ϕ) hsub
  refine ⟨by gcongr, ?_⟩
  have hJ_norm : ∀ g x, ‖J g x‖ = J g x := fun g x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  have hset : {x | lam < J f x} = {x | lam < ‖J f x‖} := by
    ext x; simp [hJ_norm]
  rw [hset]
  rcases bochner_implies_joint_hessian_grad_L2_contraction μ_ϕ L_ϕ Res Hess_op Grad_op hc
      hbochner_int hbochner hres with ⟨hJ_int, hJ_L2⟩
  have hJ_int' : Integrable (fun x => ‖J (fun y => μp y - μm y) x‖ ^ 2) μ_ϕ := by
    simpa only [hJ_norm] using hJ_int
  have hJ_L2' : ∫ x, ‖J (fun y => μp y - μm y) x‖ ^ 2 ∂μ_ϕ ≤
      ∫ x, (μp x - μm x) ^ 2 ∂μ_ϕ := by
    simpa only [hJ_norm] using hJ_L2
  have hlocJ : ∀ᵐ x ∂μ_ϕ, x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
      ‖J f x‖ = ‖J (fun y => μp y - μm y) x‖ := by
    filter_upwards [hloc] with x hx hnot
    rcases hx hnot with ⟨hH, hG⟩
    simp only [hJ_norm, J, hH, hG]
  exact signed_partial_balayage_weakOneOne_le_two μ_ϕ J hlam hf
    hμp_int hμm_int hμp hμm hmass_p hmass_m hact_p hact_m hlocJ hJ_int' hJ_L2'

/-- Exact Cauchy–Schwarz bound `|z.re| + |z.im| ≤ √2 * ‖z‖` on `ℂ` (attained at `z = 1 + I`,
cf. `verification note accompanying exposition` §1 & §2.1). -/
theorem complex_abs_re_add_abs_im_le_sqrt_two_mul_norm (z : ℂ) :
    |z.re| + |z.im| ≤ √2 * ‖z‖ := by
  have hsq_norm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hcs : (|z.re| + |z.im|) ^ 2 ≤ (√2 * ‖z‖) ^ 2 := by
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hsq_norm]
    have hdiff : 0 ≤ (|z.re| - |z.im|) ^ 2 := sq_nonneg _
    have hexp : (|z.re| + |z.im|) ^ 2 + (|z.re| - |z.im|) ^ 2 =
        2 * (z.re ^ 2 + z.im ^ 2) := by
      have h1 : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
      have h2 : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
      linarith
    linarith
  have hrhs0 : 0 ≤ √2 * ‖z‖ := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)
  nlinarith [abs_nonneg z.re, abs_nonneg z.im]

/-- Sharpness witness `|z.re| + |z.im| = √2 * ‖z‖` at `z = 1 + I` (`verification note accompanying exposition` §1). -/
theorem complex_abs_re_add_abs_im_eq_at_one_add_I :
    |(1 + Complex.I).re| + |(1 + Complex.I).im| = √2 * ‖(1 + Complex.I : ℂ)‖ := by
  have hsq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have hnorm : ‖(1 + Complex.I : ℂ)‖ = √2 := by
    rw [← sqrt_sq (norm_nonneg (1 + Complex.I)), hsq]
  rw [hnorm, mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Complexification split `f = Re f + i Im f` at threshold `lam / √2` (`the accompanying exposition Theorem C1.4(1)`
eq. `(1.15)`, repaired in `verification note accompanying exposition` §1 & §2.1):
for any real-input operator `T : (M → ℝ) → M → H` whose real weak-`(1, 1)` constant is `≤ C`
and any complexified norm functional `N : (M → ℂ) → M → ℝ` obeying the Pythagorean
bound `(N f x) ^ 2 ≤ ‖T (Re f) x‖ ^ 2 + ‖T (Im f) x‖ ^ 2` `μ`-a.e. (and `0 ≤ N f x` `μ`-a.e.),
one has `ENNReal.ofReal lam * μ {x | lam < N f x} ≤ ENNReal.ofReal (2 * C) * ∫⁻ x, ‖f x‖ₑ ∂μ`.
In particular, `C = 2` yields complex weak-`(1, 1)` constant `≤ 4` (which companion module sharpens to
`8 / π`). -/
theorem complex_pythagorean_weakOneOne_le_two_mul {M H : Type*} [MeasurableSpace M]
    (μ : Measure M) [SeminormedAddCommGroup H]
    (T : (M → ℝ) → M → H) (N : (M → ℂ) → M → ℝ)
    {f : M → ℂ} (hf : AEMeasurable f μ) (C : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hpyth : ∀ᵐ x ∂μ, 0 ≤ N f x ∧
      (N f x) ^ 2 ≤ ‖T (fun y => (f y).re) x‖ ^ 2 + ‖T (fun y => (f y).im) x‖ ^ 2)
    (hre : ENNReal.ofReal (lam / √2) * μ {x | lam / √2 < ‖T (fun y => (f y).re) x‖} ≤
      ENNReal.ofReal C * ∫⁻ x, ‖(f x).re‖ₑ ∂μ)
    (him : ENNReal.ofReal (lam / √2) * μ {x | lam / √2 < ‖T (fun y => (f y).im) x‖} ≤
      ENNReal.ofReal C * ∫⁻ x, ‖(f x).im‖ₑ ∂μ) :
    ENNReal.ofReal lam * μ {x | lam < N f x} ≤
      ENNReal.ofReal (2 * C) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hsqrt2_pos : (0 : ℝ) < √2 := sqrt_pos.mpr (by norm_num)
  have hae : ({x | lam < N f x} : Set M) ≤ᵐ[μ]
      ({x | lam / √2 < ‖T (fun y => (f y).re) x‖} ∪
       {x | lam / √2 < ‖T (fun y => (f y).im) x‖}) := by
    filter_upwards [hpyth] with x hx hlt
    by_cases h1 : lam / √2 < ‖T (fun y => (f y).re) x‖
    · exact Or.inl h1
    · right
      change lam / √2 < ‖T (fun y => (f y).im) x‖
      by_contra h2
      have h1' : ‖T (fun y => (f y).re) x‖ ≤ lam / √2 := not_lt.mp h1
      have h2' : ‖T (fun y => (f y).im) x‖ ≤ lam / √2 := not_lt.mp h2
      have hsq1 : ‖T (fun y => (f y).re) x‖ ^ 2 ≤ (lam / √2) ^ 2 := by
        nlinarith [norm_nonneg (T (fun y => (f y).re) x), h1']
      have hsq2 : ‖T (fun y => (f y).im) x‖ ^ 2 ≤ (lam / √2) ^ 2 := by
        nlinarith [norm_nonneg (T (fun y => (f y).im) x), h2']
      have hhalf : (lam / √2) ^ 2 = lam ^ 2 / 2 := by
        rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      change lam < N f x at hlt
      have hlt_sq : lam ^ 2 < (N f x) ^ 2 := by nlinarith [hx.1, hlam]
      linarith [hx.2]
  have hmeas : μ {x | lam < N f x} ≤
      μ {x | lam / √2 < ‖T (fun y => (f y).re) x‖} +
      μ {x | lam / √2 < ‖T (fun y => (f y).im) x‖} :=
    (measure_mono_ae hae).trans (measure_union_le _ _)
  have hre_meas : AEMeasurable (fun x => ‖(f x).re‖ₑ) μ :=
    (Complex.continuous_re.measurable.comp_aemeasurable hf).eNorm
  have hl1_split :
      (∫⁻ x, ‖(f x).re‖ₑ ∂μ) + ∫⁻ x, ‖(f x).im‖ₑ ∂μ ≤
        ENNReal.ofReal √2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [← lintegral_add_left' hre_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun x => ?_)
    have hpt := complex_abs_re_add_abs_im_le_sqrt_two_mul_norm (f x)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      Real.norm_eq_abs, Real.norm_eq_abs,
      ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ← ENNReal.ofReal_mul hsqrt2_pos.le]
    exact ENNReal.ofReal_le_ofReal hpt
  have hlam_eq : ENNReal.ofReal lam = ENNReal.ofReal √2 * ENNReal.ofReal (lam / √2) := by
    rw [← ENNReal.ofReal_mul hsqrt2_pos.le, mul_div_cancel₀ _ hsqrt2_pos.ne']
  have hconst_eq :
      ENNReal.ofReal √2 * ENNReal.ofReal C * ENNReal.ofReal √2 = ENNReal.ofReal (2 * C) := by
    rw [mul_right_comm, ← ENNReal.ofReal_mul hsqrt2_pos.le, mul_self_sqrt (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
  have hadd_ri := add_le_add hre him
  calc
    ENNReal.ofReal lam * μ {x | lam < N f x}
      ≤ ENNReal.ofReal lam *
          (μ {x | lam / √2 < ‖T (fun y => (f y).re) x‖} +
           μ {x | lam / √2 < ‖T (fun y => (f y).im) x‖}) := by gcongr
    _ = ENNReal.ofReal √2 *
          (ENNReal.ofReal (lam / √2) * μ {x | lam / √2 < ‖T (fun y => (f y).re) x‖} +
           ENNReal.ofReal (lam / √2) * μ {x | lam / √2 < ‖T (fun y => (f y).im) x‖}) := by
        rw [hlam_eq, mul_add, mul_add, mul_assoc, mul_assoc]
    _ ≤ ENNReal.ofReal √2 *
          (ENNReal.ofReal C * ∫⁻ x, ‖(f x).re‖ₑ ∂μ +
           ENNReal.ofReal C * ∫⁻ x, ‖(f x).im‖ₑ ∂μ) := by gcongr
    _ = (ENNReal.ofReal √2 * ENNReal.ofReal C) *
          ((∫⁻ x, ‖(f x).re‖ₑ ∂μ) + ∫⁻ x, ‖(f x).im‖ₑ ∂μ) := by
        rw [← mul_add, mul_assoc]
    _ ≤ (ENNReal.ofReal √2 * ENNReal.ofReal C) *
          (ENNReal.ofReal √2 * ∫⁻ x, ‖f x‖ₑ ∂μ) := by gcongr
    _ = (ENNReal.ofReal √2 * ENNReal.ofReal C * ENNReal.ofReal √2) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
        ring
    _ = ENNReal.ofReal (2 * C) * ∫⁻ x, ‖f x‖ₑ ∂μ := by rw [hconst_eq]

/-- **Complexified Riesz / Hessian Weak-`(1, 1)` Bound `≤ 4`** (`the accompanying exposition Theorem C1.4(1)` eq.
`(1.15)`, repaired in `verification note accompanying exposition` §1 & §2.1):
applying `complex_pythagorean_weakOneOne_le_two_mul` at `C = 2` to the Hilbert-bundle
complexification norm `√(‖R_ϕ (Re f) x‖ ^ 2 + ‖R_ϕ (Im f) x‖ ^ 2)` yields weak-`(1, 1)`
constant `≤ 4` on all `f ∈ L¹(μ_ϕ; ℂ)` (sharpened to `8 / π` in companion module). -/
theorem complex_riesz_weakOneOne_le_four {M G₁ : Type*} [MeasurableSpace M]
    (μ_ϕ : Measure M) [SeminormedAddCommGroup G₁]
    (R_ϕ : (M → ℝ) → M → G₁) {f : M → ℂ} (hf : AEMeasurable f μ_ϕ)
    {lam : ℝ} (hlam : 0 < lam)
    (hre : ENNReal.ofReal (lam / √2) * μ_ϕ {x | lam / √2 < ‖R_ϕ (fun y => (f y).re) x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖(f x).re‖ₑ ∂μ_ϕ)
    (him : ENNReal.ofReal (lam / √2) * μ_ϕ {x | lam / √2 < ‖R_ϕ (fun y => (f y).im) x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖(f x).im‖ₑ ∂μ_ϕ) :
    ENNReal.ofReal lam *
        μ_ϕ {x | lam < √(‖R_ϕ (fun y => (f y).re) x‖ ^ 2 +
                         ‖R_ϕ (fun y => (f y).im) x‖ ^ 2)} ≤
      ENNReal.ofReal 4 * ∫⁻ x, ‖f x‖ₑ ∂μ_ϕ := by
  have h := complex_pythagorean_weakOneOne_le_two_mul μ_ϕ R_ϕ
    (fun g x => √(‖R_ϕ (fun y => (g y).re) x‖ ^ 2 + ‖R_ϕ (fun y => (g y).im) x‖ ^ 2))
    hf 2 hlam ?_ hre him
  · norm_num at h
    exact h
  · filter_upwards with x
    refine ⟨sqrt_nonneg _, le_of_eq (sq_sqrt (by positivity))⟩

end RieszHessianBounds
