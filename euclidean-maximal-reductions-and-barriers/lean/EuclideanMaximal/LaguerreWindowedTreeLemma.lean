/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Windowed Laminar Moment-Ball Tree Lemma & Bregman Martingale Contraction

This file formalizes the geometric, spherical-cap, and binary moment-tree martingale foundations
for windowed laminar moment-ball unions in `ℝⁿ`:

1. **Variance Quasiconcavity & Binary Measure Split Laws:**
   Exact Euclidean parallel-axis theorem and variance quasiconcavity along convex combinations
   both for weighted `(m, c, V)` moment tuples and for finite positive Borel measures on
   `EuclideanSpace ℝ (Fin n)`.
2. **Moving-Boundary Chain Flux & Sharp Dimension Maxima:**
   Pointwise moving-boundary flux inequality and exact spherical-averaged radial flux envelope
   `F_n(z) = (1 - z)^((n - 2)/2) * (3/2 + (n - 1)/2 * z)` with sharp maxima `< 2` (`n = 2`),
   `≤ (5/3) * √(5/6)` (`n = 3`), and `≤ 3/2` (`n ≥ 4`).
3. **Dyadic Mass-Octave Laminar Chain Theorem & Binarization:**
   Transitivity of comparability on any dyadic mass octave `(A/2, A]` of a laminar family,
   chain decomposition with pairwise mutually singular / disjoint tops summing to `≤ M`, and
   exact-constant binarization into `BinMeasureTree`.
4. **Two-Ball Euclidean Protrusion & Polar Spherical-Cap Tail:**
   Unconditional ball-difference volume bound via shifted cap-ball inclusion and unconditional
   radial-sector and spherical polar-cap tail `≤ 2 * exp(- n * t^2 / 4)`.
5. **Coupled Barycenter–Variance `BinMomentTree` / `BinMeasureTree` Induction:**
   Post-stopping parallel-axis conservation, Bregman Lyapunov bound, multi-epoch telescoping bound,
   Phase-B geometric ball swallowing & `25/144 < 1/5` escape contraction, two-phase windowed tree
   induction across `W ∈ [1, max n (exp (exp (n / 128) / n))]`, the unconditional octave-separated
   laminar `1785600` windowed tree theorem, and the conditional `57536000` full-tree reduction from
   `MovingBallChainFluxHypothesis`.

## Literature Credits

* E. M. Stein and J.-O. Strömberg, *"Behavior of maximal functions in ℝⁿ for large n"*,
  *Arkiv för Matematik* **21** (1983), no. 2, 259–269 (`doi:10.1007/BF02384314`, Theorem 3, p. 264).
* F. Aurenhammer, *Discrete & Computational Geometry* **5** (1990), 243–254 (`doi:10.1007/BF02187788`).
* A. D. Melas, *Annals of Mathematics* (2) **157** (2003), 647–688 (`doi:10.4007/annals.2003.157.647`).
* A. Naor and T. Tao, *Journal of Functional Analysis* **259** (2010), 731–779
  (`doi:10.1016/j.jfa.2009.12.009`, Theorem 1.1, p. 736).
-/
import EuclideanMaximal.Defs
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set MeasureTheory Metric Real
open scoped ENNReal InnerProductSpace Pointwise

namespace EuclideanMaximal

/-! ## 1. Variance Quasiconcavity & Measure Binary Split Laws (`Lemma 4.0(2)`, eqs. (2.1), (4.2)) -/

section VarianceQuasiconcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact parallel-axis identity for a two-component positive weight split `m = w₁ + w₂`:
around any reference vector `x: E`, writing `c = m⁻¹ • (w₁ • c₁ + w₂ • c₂)` and
`V = m⁻¹ * (w₁ * (V₁ + ‖c₁ - c‖ ^ 2) + w₂ * (V₂ + ‖c₂ - c‖ ^ 2))`, one has
`w₁ * (V₁ + ‖c₁ - x‖ ^ 2) + w₂ * (V₂ + ‖c₂ - x‖ ^ 2) = m * (V + ‖c - x‖ ^ 2)`. -/
theorem binary_parallel_axis_shift {w₁ w₂ V₁ V₂ : ℝ} (c₁ c₂ x : E)
    (hm : w₁ + w₂ ≠ 0) :
    let m := w₁ + w₂
    let c := m⁻¹ • (w₁ • c₁ + w₂ • c₂)
    let V := m⁻¹ * (w₁ * (V₁ + ‖c₁ - c‖ ^ 2) + w₂ * (V₂ + ‖c₂ - c‖ ^ 2))
    w₁ * (V₁ + ‖c₁ - x‖ ^ 2) + w₂ * (V₂ + ‖c₂ - x‖ ^ 2) = m * (V + ‖c - x‖ ^ 2) := by
  intro m c V
  have hmc : m • c = w₁ • c₁ + w₂ • c₂ := smul_inv_smul₀ hm _
  have hmV : m * V = w₁ * (V₁ + ‖c₁ - c‖ ^ 2) + w₂ * (V₂ + ‖c₂ - c‖ ^ 2) :=
    mul_inv_cancel_left₀ hm _
  have hdiff₁ : ‖c₁ - x‖ ^ 2 = ‖c₁ - c‖ ^ 2 + 2 * ⟪c₁ - c, c - x⟫_ℝ + ‖c - x‖ ^ 2 := by
    have : c₁ - x = (c₁ - c) + (c - x) := by abel
    rw [this, norm_add_sq_real]
  have hdiff₂ : ‖c₂ - x‖ ^ 2 = ‖c₂ - c‖ ^ 2 + 2 * ⟪c₂ - c, c - x⟫_ℝ + ‖c - x‖ ^ 2 := by
    have : c₂ - x = (c₂ - c) + (c - x) := by abel
    rw [this, norm_add_sq_real]
  have hzero : w₁ • (c₁ - c) + w₂ • (c₂ - c) = 0 := by
    rw [smul_sub, smul_sub]
    have hsum : w₁ • c + w₂ • c = m • c := by
      dsimp [m]; rw [add_smul]
    calc
      (w₁ • c₁ - w₁ • c) + (w₂ • c₂ - w₂ • c)
          = (w₁ • c₁ + w₂ • c₂) - (w₁ • c + w₂ • c) := by abel
      _ = m • c - m • c := by rw [← hmc, hsum]
      _ = 0 := sub_self _
  have hinner : w₁ * ⟪c₁ - c, c - x⟫_ℝ + w₂ * ⟪c₂ - c, c - x⟫_ℝ = 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hzero, inner_zero_left]
  rw [hdiff₁, hdiff₂]
  have hm_eq : w₁ + w₂ = m := rfl
  linear_combination -hmV + 2 * hinner + ‖c - x‖ ^ 2 * hm_eq

/-- Exact two-tuple variance decomposition: for `m = w₁ + w₂ ≠ 0` and
`c = m⁻¹ • (w₁ • c₁ + w₂ • c₂)`,
`m⁻¹ * (w₁ * (V₁ + ‖c₁ - c‖ ^ 2) + w₂ * (V₂ + ‖c₂ - c‖ ^ 2))`
`= (w₁ * V₁ + w₂ * V₂) / m + (w₁ * w₂ / m ^ 2) * ‖c₁ - c₂‖ ^ 2`. -/
theorem binary_variance_decomp {w₁ w₂ V₁ V₂ : ℝ} (c₁ c₂ : E) (hm : w₁ + w₂ ≠ 0) :
    let m := w₁ + w₂
    let c := m⁻¹ • (w₁ • c₁ + w₂ • c₂)
    m⁻¹ * (w₁ * (V₁ + ‖c₁ - c‖ ^ 2) + w₂ * (V₂ + ‖c₂ - c‖ ^ 2)) =
      (w₁ * V₁ + w₂ * V₂) / m + (w₁ * w₂ / m ^ 2) * ‖c₁ - c₂‖ ^ 2 := by
  intro m c
  have hc_exp : c = (w₁ * m⁻¹) • c₁ + (w₂ * m⁻¹) • c₂ := by
    dsimp [c]
    rw [smul_add, smul_smul, smul_smul, mul_comm m⁻¹ w₁, mul_comm m⁻¹ w₂]
  have hc₁ : c₁ - c = (w₂ * m⁻¹) • (c₁ - c₂) := by
    have h1 : (1 : ℝ) = m * m⁻¹ := (mul_inv_cancel₀ hm).symm
    have hmw : m - w₁ = w₂ := by dsimp [m]; ring
    calc
      c₁ - c = (1 : ℝ) • c₁ - ((w₁ * m⁻¹) • c₁ + (w₂ * m⁻¹) • c₂) := by rw [one_smul, hc_exp]
      _ = ((m * m⁻¹) • c₁ - (w₁ * m⁻¹) • c₁) - (w₂ * m⁻¹) • c₂ := by rw [← h1]; abel
      _ = ((m - w₁) * m⁻¹) • c₁ - (w₂ * m⁻¹) • c₂ := by rw [← sub_smul]; ring_nf
      _ = (w₂ * m⁻¹) • (c₁ - c₂) := by rw [hmw, smul_sub]
  have hc₂ : c₂ - c = -(w₁ * m⁻¹) • (c₁ - c₂) := by
    have h1 : (1 : ℝ) = m * m⁻¹ := (mul_inv_cancel₀ hm).symm
    have hmw : m - w₂ = w₁ := by dsimp [m]; ring
    calc
      c₂ - c = (1 : ℝ) • c₂ - ((w₁ * m⁻¹) • c₁ + (w₂ * m⁻¹) • c₂) := by rw [one_smul, hc_exp]
      _ = ((m * m⁻¹) • c₂ - (w₂ * m⁻¹) • c₂) - (w₁ * m⁻¹) • c₁ := by rw [← h1]; abel
      _ = ((m - w₂) * m⁻¹) • c₂ - (w₁ * m⁻¹) • c₁ := by rw [← sub_smul]; ring_nf
      _ = (w₁ * m⁻¹) • (c₂ - c₁) := by rw [hmw, smul_sub]
      _ = -(w₁ * m⁻¹) • (c₁ - c₂) := by rw [← neg_sub c₁ c₂, smul_neg, neg_smul]
  have hn₁ : ‖c₁ - c‖ ^ 2 = (w₂ * m⁻¹) ^ 2 * ‖c₁ - c₂‖ ^ 2 := by
    rw [hc₁, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hn₂ : ‖c₂ - c‖ ^ 2 = (w₁ * m⁻¹) ^ 2 * ‖c₁ - c₂‖ ^ 2 := by
    rw [hc₂, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  rw [hn₁, hn₂]
  dsimp only [m]
  field_simp [hm]
  ring

/-- **Lemma 4.0(2) (Tuple Form — Variance Quasiconcavity):**
For weighted barycenter/variance tuples `(m₁, c₁, V₁)` and `(m₂, c₂, V₂)` with `m₁, m₂ > 0`
and `θ ∈ [0, 1]`, setting `m_θ = (1 - θ) * m₁ + θ * m₂` and
`c_θ = m_θ⁻¹ • (((1 - θ) * m₁) • c₁ + (θ * m₂) • c₂)`, the combined variance
`V_θ = m_θ⁻¹ * (((1 - θ) * m₁) * (V₁ + ‖c₁ - c_θ‖ ^ 2) + (θ * m₂) * (V₂ + ‖c₂ - c_θ‖ ^ 2))`
satisfies the exact decomposition and quasiconcavity chain `(4.2)`. -/
theorem variance_quasiconcave_tuple {m₁ m₂ V₁ V₂ θ : ℝ} (c₁ c₂ : E)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let m_θ := (1 - θ) * m₁ + θ * m₂
    let c_θ := m_θ⁻¹ • (((1 - θ) * m₁) • c₁ + (θ * m₂) • c₂)
    let V_θ := m_θ⁻¹ * (((1 - θ) * m₁) * (V₁ + ‖c₁ - c_θ‖ ^ 2) +
      (θ * m₂) * (V₂ + ‖c₂ - c_θ‖ ^ 2))
    V_θ = ((1 - θ) * m₁ * V₁ + θ * m₂ * V₂) / m_θ +
        ((1 - θ) * m₁ * (θ * m₂) / m_θ ^ 2) * ‖c₁ - c₂‖ ^ 2 ∧
      ((1 - θ) * m₁ / m_θ) * V₁ + (θ * m₂ / m_θ) * V₂ ≤ V_θ ∧
      min V₁ V₂ ≤ ((1 - θ) * m₁ / m_θ) * V₁ + (θ * m₂ / m_θ) * V₂ := by
  intro m_θ c_θ V_θ
  have hw₁ : 0 ≤ (1 - θ) * m₁ := mul_nonneg (sub_nonneg.mpr hθ₁) hm₁.le
  have hw₂ : 0 ≤ θ * m₂ := mul_nonneg hθ₀ hm₂.le
  have hm_pos : 0 < m_θ := by
    dsimp [m_θ]
    rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
    · simp [hm₁]
    · exact add_pos_of_nonneg_of_pos hw₁ (mul_pos hθ_pos hm₂)
  have hdecomp : V_θ = ((1 - θ) * m₁ * V₁ + θ * m₂ * V₂) / m_θ +
      ((1 - θ) * m₁ * (θ * m₂) / m_θ ^ 2) * ‖c₁ - c₂‖ ^ 2 :=
    binary_variance_decomp (V₁ := V₁) (V₂ := V₂) c₁ c₂ hm_pos.ne'
  refine ⟨hdecomp, ?_, ?_⟩
  · rw [hdecomp]
    have hnonneg : 0 ≤ ((1 - θ) * m₁ * (θ * m₂) / m_θ ^ 2) * ‖c₁ - c₂‖ ^ 2 := by positivity
    have hlin : ((1 - θ) * m₁ / m_θ) * V₁ + (θ * m₂ / m_θ) * V₂ =
        ((1 - θ) * m₁ * V₁ + θ * m₂ * V₂) / m_θ := by ring
    linarith
  · have hmin₁ : min V₁ V₂ ≤ V₁ := min_le_left V₁ V₂
    have hmin₂ : min V₁ V₂ ≤ V₂ := min_le_right V₁ V₂
    have hsum1 : (1 - θ) * m₁ / m_θ + θ * m₂ / m_θ = 1 := by
      rw [← add_div]; exact div_self hm_pos.ne'
    have h1 : (1 - θ) * m₁ / m_θ * min V₁ V₂ ≤ (1 - θ) * m₁ / m_θ * V₁ :=
      mul_le_mul_of_nonneg_left hmin₁ (div_nonneg hw₁ hm_pos.le)
    have h2 : θ * m₂ / m_θ * min V₁ V₂ ≤ θ * m₂ / m_θ * V₂ :=
      mul_le_mul_of_nonneg_left hmin₂ (div_nonneg hw₂ hm_pos.le)
    calc
      min V₁ V₂ = ((1 - θ) * m₁ / m_θ + θ * m₂ / m_θ) * min V₁ V₂ := by rw [hsum1, one_mul]
      _ = (1 - θ) * m₁ / m_θ * min V₁ V₂ + θ * m₂ / m_θ * min V₁ V₂ := by ring
      _ ≤ ((1 - θ) * m₁ / m_θ) * V₁ + (θ * m₂ / m_θ) * V₂ := add_le_add h1 h2

end VarianceQuasiconcavity

/-! ### Measure-Theoretic Parallel-Axis Identity & Variance Quasiconcavity -/

section MeasureMoments

/-- Order-1 moment integrability `Integrable id ν` follows from finite total mass and
order-2 moment integrability `Integrable (fun y => ‖y‖ ^ 2) ν`. -/
theorem integrable_id_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure E} [IsFiniteMeasure ν] (h₂ : Integrable (fun y : E => ‖y‖ ^ 2) ν) :
    Integrable (fun y : E => y) ν := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h₂) aestronglyMeasurable_id ?_
  filter_upwards with y
  change ‖y‖ ≤ 1 + ‖y‖ ^ 2
  nlinarith [sq_nonneg (‖y‖ - 1)]

/-- Shifted order-2 moment integrability `Integrable (fun y => ‖y - x‖ ^ 2) ν` for every `x`. -/
theorem integrable_norm_sub_sq_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure E} [IsFiniteMeasure ν] (h₂ : Integrable (fun y : E => ‖y‖ ^ 2) ν) (x : E) :
    Integrable (fun y : E => ‖y - x‖ ^ 2) ν := by
  have hmeas : AEStronglyMeasurable (fun y : E => ‖y - x‖ ^ 2) ν :=
    (((continuous_id.sub continuous_const).norm).pow 2).aestronglyMeasurable
  refine Integrable.mono' ((h₂.const_mul 2).add (integrable_const (2 * ‖x‖ ^ 2))) hmeas ?_
  filter_upwards with y
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
  have hsq : ‖y - x‖ ^ 2 ≤ (‖y‖ + ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖y‖ - ‖x‖)]

/-- Positive real total mass `(ν univ).toReal > 0` for a nonzero finite measure `ν`. -/
theorem measure_univ_toReal_pos {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    0 < (ν univ).toReal := by
  have huniv : ν univ ≠ 0 := by
    intro h0
    exact hν (Measure.measure_univ_eq_zero.mp h0)
  exact ENNReal.toReal_pos huniv (measure_ne_top ν univ)

/-- **Euclidean Parallel-Axis Identity:**
For any nonzero finite Borel measure `ν` on `EuclideanSpace ℝ (Fin n)` with integrable `‖y‖ ^ 2`,
putting `m = (ν univ).toReal`, `c = m⁻¹ • ∫ y, y ∂ν`, and `V = m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν`,
every `x: EuclideanSpace ℝ (Fin n)` satisfies `∫ y, ‖y - x‖ ^ 2 ∂ν = m * (V + ‖c - x‖ ^ 2)`. -/
theorem measure_parallel_axis {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (h₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν)
    (x : EuclideanSpace ℝ (Fin n)) :
    let m : ℝ := (ν univ).toReal
    let c : EuclideanSpace ℝ (Fin n) := m⁻¹ • ∫ y, y ∂ν
    let V : ℝ := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
    ∫ y, ‖y - x‖ ^ 2 ∂ν = m * (V + ‖c - x‖ ^ 2) := by
  intro m c V
  have hm : 0 < m := measure_univ_toReal_pos hν
  have hid : Integrable (fun y : EuclideanSpace ℝ (Fin n) => y) ν :=
    integrable_id_of_integrable_norm_sq h₂
  have hsub_c : Integrable (fun y : EuclideanSpace ℝ (Fin n) => y - c) ν :=
    hid.sub (integrable_const c)
  have hsq_c : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y - c‖ ^ 2) ν :=
    integrable_norm_sub_sq_of_integrable_norm_sq h₂ c
  have hcomm : (fun y : EuclideanSpace ℝ (Fin n) => 2 * ⟪y - c, c - x⟫_ℝ) =
      fun y => 2 * innerSL ℝ (c - x) (y - c) := by
    ext y
    rw [innerSL_apply_apply, real_inner_comm]
  have hinter : Integrable (fun y : EuclideanSpace ℝ (Fin n) => 2 * ⟪y - c, c - x⟫_ℝ) ν := by
    rw [hcomm]
    exact ((innerSL ℝ (c - x)).integrable_comp hsub_c).const_mul 2
  have hpw : (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x‖ ^ 2) =
      fun y => (‖y - c‖ ^ 2 + 2 * ⟪y - c, c - x⟫_ℝ) + ‖c - x‖ ^ 2 := by
    ext y
    have : y - x = (y - c) + (c - x) := by abel
    rw [this, norm_add_sq_real]
  have hint1 : ∫ y, ((‖y - c‖ ^ 2 + 2 * ⟪y - c, c - x⟫_ℝ) + ‖c - x‖ ^ 2) ∂ν =
      (∫ y, (‖y - c‖ ^ 2 + 2 * ⟪y - c, c - x⟫_ℝ) ∂ν) + ∫ y, ‖c - x‖ ^ 2 ∂ν :=
    integral_add (hsq_c.add hinter) (integrable_const _)
  have hint2 : ∫ y, (‖y - c‖ ^ 2 + 2 * ⟪y - c, c - x⟫_ℝ) ∂ν =
      (∫ y, ‖y - c‖ ^ 2 ∂ν) + ∫ y, 2 * ⟪y - c, c - x⟫_ℝ ∂ν :=
    integral_add hsq_c hinter
  rw [hpw, hint1, hint2, integral_const]
  have hmean_zero : ∫ y, (y - c) ∂ν = 0 := by
    rw [integral_sub hid (integrable_const c), integral_const]
    change (∫ y, y ∂ν) - m • c = 0
    dsimp [c]
    rw [smul_inv_smul₀ hm.ne', sub_self]
  have hcross_zero : ∫ y, 2 * ⟪y - c, c - x⟫_ℝ ∂ν = 0 := by
    rw [hcomm, integral_const_mul, (innerSL ℝ (c - x)).integral_comp_comm hsub_c,
      hmean_zero, map_zero, mul_zero]
  rw [hcross_zero, add_zero]
  have hmV : ∫ y, ‖y - c‖ ^ 2 ∂ν = m * V := by
    dsimp [V]; rw [mul_inv_cancel_left₀ hm.ne']
  change (∫ y, ‖y - c‖ ^ 2 ∂ν) + m • ‖c - x‖ ^ 2 = m * (V + ‖c - x‖ ^ 2)
  rw [hmV, smul_eq_mul]
  ring

/-- **Exact Binary Measure Split Laws:**
Any binary sum `ν = ν₁ + ν₂` of nonzero finite Borel measures on `EuclideanSpace ℝ (Fin n)`
with finite order-2 moments obeys the exact moment-tree laws:
`m = m₁ + m₂`, `m • c = m₁ • c₁ + m₂ • c₂`, and
`m * V = m₁ * (V₁ + ‖c₁ - c‖ ^ 2) + m₂ * (V₂ + ‖c₂ - c‖ ^ 2)`. -/
theorem measure_binary_split_laws {n : ℕ}
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (h₂₁ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₁)
    (h₂₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₂) :
    let ν := ν₁ + ν₂
    let m₁ := (ν₁ univ).toReal
    let c₁ := m₁⁻¹ • ∫ y, y ∂ν₁
    let V₁ := m₁⁻¹ * ∫ y, ‖y - c₁‖ ^ 2 ∂ν₁
    let m₂ := (ν₂ univ).toReal
    let c₂ := m₂⁻¹ • ∫ y, y ∂ν₂
    let V₂ := m₂⁻¹ * ∫ y, ‖y - c₂‖ ^ 2 ∂ν₂
    let m := (ν univ).toReal
    let c := m⁻¹ • ∫ y, y ∂ν
    let V := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
    m = m₁ + m₂ ∧
      m • c = m₁ • c₁ + m₂ • c₂ ∧
      m * V = m₁ * (V₁ + ‖c₁ - c‖ ^ 2) + m₂ * (V₂ + ‖c₂ - c‖ ^ 2) := by
  intro ν m₁ c₁ V₁ m₂ c₂ V₂ m c V
  have hm₁ : 0 < m₁ := measure_univ_toReal_pos hν₁
  have hm₂ : 0 < m₂ := measure_univ_toReal_pos hν₂
  have hm_eq : m = m₁ + m₂ := by
    dsimp [m, ν, m₁, m₂]
    rw [add_apply, ENNReal.toReal_add (measure_ne_top ν₁ univ) (measure_ne_top ν₂ univ)]
  have hm : 0 < m := by linarith
  have hid₁ := integrable_id_of_integrable_norm_sq h₂₁
  have hid₂ := integrable_id_of_integrable_norm_sq h₂₂
  have hmc : m • c = m₁ • c₁ + m₂ • c₂ := by
    dsimp [c, c₁, c₂, ν]
    rw [smul_inv_smul₀ hm.ne', smul_inv_smul₀ hm₁.ne', smul_inv_smul₀ hm₂.ne',
      integral_add_measure hid₁ hid₂]
  have hsq₁ := integrable_norm_sub_sq_of_integrable_norm_sq h₂₁ c
  have hsq₂ := integrable_norm_sub_sq_of_integrable_norm_sq h₂₂ c
  have hmV : m * V = m₁ * (V₁ + ‖c₁ - c‖ ^ 2) + m₂ * (V₂ + ‖c₂ - c‖ ^ 2) := by
    calc
      m * V = ∫ y, ‖y - c‖ ^ 2 ∂(ν₁ + ν₂) := by
        dsimp [V, ν]; exact mul_inv_cancel_left₀ hm.ne' _
      _ = (∫ y, ‖y - c‖ ^ 2 ∂ν₁) + (∫ y, ‖y - c‖ ^ 2 ∂ν₂) :=
        integral_add_measure hsq₁ hsq₂
      _ = m₁ * (V₁ + ‖c₁ - c‖ ^ 2) + m₂ * (V₂ + ‖c₂ - c‖ ^ 2) := by
        rw [measure_parallel_axis ν₁ hν₁ h₂₁ c, measure_parallel_axis ν₂ hν₂ h₂₂ c]
  exact ⟨hm_eq, hmc, hmV⟩

/-- **Variance Quasiconcavity (Measure Form):**
For any nonzero finite positive Borel measures `ν₁, ν₂` on `EuclideanSpace ℝ (Fin n)` with
integrable order-2 moments and `θ ∈ [0, 1]`, setting
`ν_θ = ENNReal.ofReal (1 - θ) • ν₁ + ENNReal.ofReal θ • ν₂`, its mass `m_θ`, barycenter `c_θ`,
and variance `V_θ` satisfy the exact decomposition and quasiconcavity chain `(4.2)`. -/
theorem measure_variance_quasiconcave {n : ℕ}
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (h₂₁ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₁)
    (h₂₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₂)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let ν_θ := ENNReal.ofReal (1 - θ) • ν₁ + ENNReal.ofReal θ • ν₂
    let m₁ := (ν₁ univ).toReal
    let c₁ := m₁⁻¹ • ∫ y, y ∂ν₁
    let V₁ := m₁⁻¹ * ∫ y, ‖y - c₁‖ ^ 2 ∂ν₁
    let m₂ := (ν₂ univ).toReal
    let c₂ := m₂⁻¹ • ∫ y, y ∂ν₂
    let V₂ := m₂⁻¹ * ∫ y, ‖y - c₂‖ ^ 2 ∂ν₂
    let m_θ := (ν_θ univ).toReal
    let c_θ := m_θ⁻¹ • ∫ y, y ∂ν_θ
    let V_θ := m_θ⁻¹ * ∫ y, ‖y - c_θ‖ ^ 2 ∂ν_θ
    m_θ = (1 - θ) * m₁ + θ * m₂ ∧
      V_θ = ((1 - θ) * m₁ * V₁ + θ * m₂ * V₂) / m_θ +
          ((1 - θ) * m₁ * (θ * m₂) / m_θ ^ 2) * ‖c₁ - c₂‖ ^ 2 ∧
      ((1 - θ) * m₁ / m_θ) * V₁ + (θ * m₂ / m_θ) * V₂ ≤ V_θ ∧
      min V₁ V₂ ≤ ((1 - θ) * m₁ / m_θ) * V₁ + (θ * m₂ / m_θ) * V₂ := by
  intro ν_θ m₁ c₁ V₁ m₂ c₂ V₂ m_θ c_θ V_θ
  have hm₁ : 0 < m₁ := measure_univ_toReal_pos hν₁
  have hm₂ : 0 < m₂ := measure_univ_toReal_pos hν₂
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hmθ_eq : m_θ = (1 - θ) * m₁ + θ * m₂ := by
    dsimp [m_θ, ν_θ, m₁, m₂]
    have hlt₁ : (ENNReal.ofReal (1 - θ) • ν₁) univ ≠ ⊤ := by
      simp [ENNReal.mul_eq_top, measure_ne_top ν₁ univ]
    have hlt₂ : (ENNReal.ofReal θ • ν₂) univ ≠ ⊤ := by
      simp [ENNReal.mul_eq_top, measure_ne_top ν₂ univ]
    rw [add_apply, ENNReal.toReal_add hlt₁ hlt₂]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1θ, ENNReal.toReal_ofReal hθ₀]
  have hid₁ := integrable_id_of_integrable_norm_sq h₂₁
  have hid₂ := integrable_id_of_integrable_norm_sq h₂₂
  have hcθ_eq : c_θ = m_θ⁻¹ • (((1 - θ) * m₁) • c₁ + (θ * m₂) • c₂) := by
    dsimp [c_θ, ν_θ]
    congr 1
    rw [integral_add_measure (hid₁.smul_measure ENNReal.ofReal_ne_top)
      (hid₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal h1θ, ENNReal.toReal_ofReal hθ₀]
    dsimp [c₁, c₂]
    rw [mul_smul, mul_smul, smul_inv_smul₀ hm₁.ne', smul_inv_smul₀ hm₂.ne']
  have hsq₁ := integrable_norm_sub_sq_of_integrable_norm_sq h₂₁ c_θ
  have hsq₂ := integrable_norm_sub_sq_of_integrable_norm_sq h₂₂ c_θ
  have hVθ_eq : V_θ = m_θ⁻¹ * (((1 - θ) * m₁) * (V₁ + ‖c₁ - c_θ‖ ^ 2) +
      (θ * m₂) * (V₂ + ‖c₂ - c_θ‖ ^ 2)) := by
    dsimp [V_θ, ν_θ]
    congr 1
    rw [integral_add_measure (hsq₁.smul_measure ENNReal.ofReal_ne_top)
      (hsq₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal h1θ, ENNReal.toReal_ofReal hθ₀]
    simp only [smul_eq_mul]
    rw [measure_parallel_axis ν₁ hν₁ h₂₁ c_θ, measure_parallel_axis ν₂ hν₂ h₂₂ c_θ]
    ring
  have htuple := variance_quasiconcave_tuple (V₁ := V₁) (V₂ := V₂) c₁ c₂ hm₁ hm₂ hθ₀ hθ₁
  dsimp only at htuple
  refine ⟨hmθ_eq, ?_⟩
  rw [hVθ_eq, hcθ_eq, hmθ_eq]
  exact htuple

end MeasureMoments

/-! ## 2. Moving-Boundary Chain Flux & Sharp Dimension Maxima (`Lemma 4.1`, eqs. (4.3)–(4.6)) -/

section MovingBoundaryFlux

/-- **Pointwise Moving-Boundary Flux Inequality (`Lemma 4.1`, eq. (4.4)):**
Along a linear mass-interpolation segment `ν(s) = ν₀ + (s - m₀) η` obeying the moment ODEs
`s • c' = b - c`, `s * V' = ‖b - c‖ ^ 2 + Var_η - V`, and
`2 * s * r * r' = (2 / n) * s ^ (2 / n) - s * V'` (with `b - c = ‖b - c‖ • e_b`),
every vector `U` satisfies
`2 * s * r * max (r' + ⟪c', U⟫_ℝ) 0 ≤ (2 / n) * s ^ (2 / n) + V + r ^ 2 * ⟪U, e_b⟫_ℝ ^ 2`. -/
theorem moving_boundary_flux_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {s r r' V V' Var_η : ℝ} {c c' b U e_b : E}
    (hs : 0 < s) (_hr : 0 ≤ r) (hV : 0 ≤ V) (hVar : 0 ≤ Var_η)
    (hc' : s • c' = b - c)
    (heb : b - c = ‖b - c‖ • e_b)
    (hV' : s * V' = ‖b - c‖ ^ 2 + Var_η - V)
    (hr' : 2 * s * r * r' = (2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) - s * V') :
    2 * s * r * max (r' + ⟪c', U⟫_ℝ) 0 ≤
      (2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) + V + r ^ 2 * ⟪U, e_b⟫_ℝ ^ 2 := by
  have hrhs_nonneg : 0 ≤ (2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) + V + r ^ 2 * ⟪U, e_b⟫_ℝ ^ 2 := by
    have hs_rpow : 0 ≤ s ^ (2 / (n : ℝ)) := Real.rpow_nonneg hs.le _
    positivity
  rcases le_total (r' + ⟪c', U⟫_ℝ) 0 with hneg | hpos
  · rw [max_eq_right hneg, mul_zero]
    exact hrhs_nonneg
  · rw [max_eq_left hpos]
    have hinner : s * ⟪c', U⟫_ℝ = ‖b - c‖ * ⟪U, e_b⟫_ℝ := by
      calc
        s * ⟪c', U⟫_ℝ = ⟪s • c', U⟫_ℝ := (real_inner_smul_left c' U s).symm
        _ = ⟪b - c, U⟫_ℝ := by rw [hc']
        _ = ⟪‖b - c‖ • e_b, U⟫_ℝ := by rw [← heb]
        _ = ‖b - c‖ * ⟪U, e_b⟫_ℝ := by rw [real_inner_smul_left, real_inner_comm]
    have hexpand : 2 * s * r * (r' + ⟪c', U⟫_ℝ) =
        2 * s * r * r' + 2 * r * (s * ⟪c', U⟫_ℝ) := by ring
    rw [hexpand, hr', hV', hinner]
    nlinarith [sq_nonneg (‖b - c‖ - r * ⟪U, e_b⟫_ℝ)]

/-- Exact spherical-averaged radial flux envelope `F_n(z)` (`Lemma 4.1`, eq. (4.5)):
`F_n(z):= (1 - z) ^ (((n: ℝ) - 2) / 2) * (3 / 2 + ((n: ℝ) - 1) / 2 * z)`. -/
noncomputable def F_n (n : ℕ) (z : ℝ) : ℝ :=
  (1 - z) ^ (((n : ℝ) - 2) / 2) * (3 / 2 + ((n : ℝ) - 1) / 2 * z)

/-- Exact algebraic reduction of the spherically averaged `(4.4)` upper bound (using
`𝔼[(U · e_b)²] = 1 / n` and `ℋ^{n-1}(S^{n-1}) = n ω_n`) to `F_n n z` (`eq. (4.5)`). -/
theorem F_n_spherical_average_eq {n : ℕ} (hn : 2 ≤ n) {s z : ℝ}
    (hs : 0 < s) (_hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    let V := z * s ^ (2 / (n : ℝ))
    let r := Real.sqrt ((1 - z) * s ^ (2 / (n : ℝ)))
    ((n : ℝ) * r ^ (n - 2) / (2 * s)) *
      ((2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) + V + r ^ 2 * (1 / (n : ℝ))) = F_n n z := by
  intro V r
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1z : 0 < 1 - z := sub_pos.mpr hz₁
  have hs_pow : 0 < s ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hs _
  have hr_sq : r ^ 2 = (1 - z) * s ^ (2 / (n : ℝ)) :=
    Real.sq_sqrt (mul_nonneg h1z.le hs_pow.le)
  have hr_eq : r = (1 - z) ^ (1 / 2 : ℝ) * s ^ (1 / (n : ℝ)) := by
    dsimp [r]
    rw [Real.sqrt_mul h1z.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    congr 2; ring
  have hr_nm2 : r ^ (n - 2) =
      (1 - z) ^ (((n : ℝ) - 2) / 2) * s ^ (1 - 2 / (n : ℝ)) := by
    rw [← Real.rpow_natCast r (n - 2), Nat.cast_sub hn, Nat.cast_ofNat, hr_eq,
      Real.mul_rpow (Real.rpow_nonneg h1z.le _) (Real.rpow_nonneg hs.le _),
      ← Real.rpow_mul h1z.le, ← Real.rpow_mul hs.le]
    congr 2
    · ring
    · field_simp [hn_pos.ne']
  have hs_cancel : s ^ (1 - 2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) = s := by
    rw [← Real.rpow_add hs]
    ring_nf
    exact Real.rpow_one s
  rw [hr_sq, hr_nm2]
  dsimp [V, F_n]
  have hinner_eq : (2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) + z * s ^ (2 / (n : ℝ)) +
      (1 - z) * s ^ (2 / (n : ℝ)) * (1 / (n : ℝ)) =
      s ^ (2 / (n : ℝ)) * ((3 + ((n : ℝ) - 1) * z) / (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  rw [hinner_eq]
  calc
    (n : ℝ) * ((1 - z) ^ (((n : ℝ) - 2) / 2) * s ^ (1 - 2 / (n : ℝ))) / (2 * s) *
        (s ^ (2 / (n : ℝ)) * ((3 + ((n : ℝ) - 1) * z) / (n : ℝ)))
        = (1 - z) ^ (((n : ℝ) - 2) / 2) *
            ((s ^ (1 - 2 / (n : ℝ)) * s ^ (2 / (n : ℝ))) / s) *
            (((n : ℝ) / (n : ℝ)) * ((3 + ((n : ℝ) - 1) * z) / 2)) := by ring
    _ = (1 - z) ^ (((n : ℝ) - 2) / 2) * (3 / 2 + ((n : ℝ) - 1) / 2 * z) := by
        rw [hs_cancel, div_self hs.ne', div_self hn_pos.ne']
        ring

/-- **Sharp Envelope Maximum (`n = 2`, `Lemma 4.1`):**
For every `z ∈ [0, 1)`, `F_2(z) = 3/2 + z/2 < 2`. -/
theorem F_n_two_lt {z : ℝ} (_ : 0 ≤ z) (hz₁ : z < 1) :
    F_n 2 z < 2 := by
  unfold F_n
  norm_num
  linarith

/-- **Sharp Envelope Maximum (`n = 3`, `Lemma 4.1`):**
For every `z ∈ [0, 1)`, `F_3(z) ≤ (5 / 3) * √(5 / 6)` (attained uniquely at `z = 1 / 6`). -/
theorem F_n_three_le {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    F_n 3 z ≤ (5 / 3 : ℝ) * Real.sqrt (5 / 6 : ℝ) := by
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz₁.le
  have hF3 : F_n 3 z = Real.sqrt (1 - z) * (3 / 2 + z) := by
    unfold F_n
    norm_num
    left
    exact (Real.sqrt_eq_rpow (1 - z)).symm
  rw [hF3]
  have hlhs_nonneg : 0 ≤ Real.sqrt (1 - z) * (3 / 2 + z) := by positivity
  have hrhs_nonneg : 0 ≤ (5 / 3 : ℝ) * Real.sqrt (5 / 6 : ℝ) := by positivity
  have hsq : (Real.sqrt (1 - z) * (3 / 2 + z)) ^ 2 ≤
      ((5 / 3 : ℝ) * Real.sqrt (5 / 6 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1z, mul_pow, Real.sq_sqrt (by norm_num)]
    have hfactor : (25 / 9 : ℝ) * (5 / 6) - (1 - z) * (3 / 2 + z) ^ 2 =
        (z - 1 / 6) ^ 2 * (z + 7 / 3) := by ring
    nlinarith [sq_nonneg (z - 1 / 6)]
  nlinarith [sq_nonneg (Real.sqrt (1 - z) * (3 / 2 + z) - (5 / 3 : ℝ) * Real.sqrt (5 / 6 : ℝ))]

/-- Exact attainment of `F_3(1 / 6) = (5 / 3) * √(5 / 6)`. -/
theorem F_n_three_at_one_sixth :
    F_n 3 (1 / 6 : ℝ) = (5 / 3 : ℝ) * Real.sqrt (5 / 6 : ℝ) := by
  unfold F_n
  rw [Real.sqrt_eq_rpow]
  norm_num
  ring

/-- **Sharp Envelope Maximum (`n ≥ 4`, `Lemma 4.1`):**
For every `n ≥ 4` and every `z ∈ [0, 1)`, `F_n(z) ≤ 3 / 2` (attained at `z = 0`). -/
theorem F_n_ge_four_le {n : ℕ} (hn : 4 ≤ n) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    F_n n z ≤ 3 / 2 := by
  unfold F_n
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz₁.le
  have hexp_pow : 0 ≤ ((n : ℝ) - 2) / 2 := by linarith
  have h1 : (1 - z) ^ (((n : ℝ) - 2) / 2) ≤ Real.exp (-(((n : ℝ) - 2) / 2) * z) := by
    have h1z_exp : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    calc
      (1 - z) ^ (((n : ℝ) - 2) / 2) ≤ (Real.exp (-z)) ^ (((n : ℝ) - 2) / 2) :=
        Real.rpow_le_rpow h1z h1z_exp hexp_pow
      _ = Real.exp (-(((n : ℝ) - 2) / 2) * z) := by
        rw [← Real.exp_mul]; congr 1; ring
  have h2_nonneg : 0 ≤ 3 / 2 + ((n : ℝ) - 1) / 2 * z := by
    have : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith
    nlinarith
  have h2 : 3 / 2 + ((n : ℝ) - 1) / 2 * z ≤
      (3 / 2) * Real.exp ((((n : ℝ) - 2) / 2) * z) := by
    have hslope : ((n : ℝ) - 1) / 3 * z ≤ ((n : ℝ) - 2) / 2 * z := by
      have : ((n : ℝ) - 1) / 3 ≤ ((n : ℝ) - 2) / 2 := by linarith
      exact mul_le_mul_of_nonneg_right this hz₀
    have hexp_lin : 1 + ((n : ℝ) - 1) / 3 * z ≤ Real.exp ((((n : ℝ) - 2) / 2) * z) :=
      calc
        1 + ((n : ℝ) - 1) / 3 * z ≤ 1 + ((n : ℝ) - 2) / 2 * z := by linarith
        _ ≤ Real.exp ((((n : ℝ) - 2) / 2) * z) := by
          linarith [Real.add_one_le_exp ((((n : ℝ) - 2) / 2) * z)]
    calc
      3 / 2 + ((n : ℝ) - 1) / 2 * z = (3 / 2) * (1 + ((n : ℝ) - 1) / 3 * z) := by ring
      _ ≤ (3 / 2) * Real.exp ((((n : ℝ) - 2) / 2) * z) :=
        mul_le_mul_of_nonneg_left hexp_lin (by positivity)
  calc
    (1 - z) ^ (((n : ℝ) - 2) / 2) * (3 / 2 + ((n : ℝ) - 1) / 2 * z)
        ≤ Real.exp (-(((n : ℝ) - 2) * z / 2)) *
            ((3 / 2) * Real.exp ((((n : ℝ) - 2) / 2) * z)) := by
      have h1' : (1 - z) ^ (((n : ℝ) - 2) / 2) ≤ Real.exp (-(((n : ℝ) - 2) * z / 2)) := by
        simpa [neg_div, mul_div_right_comm] using h1
      exact mul_le_mul h1' h2 h2_nonneg (Real.exp_nonneg _)
    _ = (3 / 2) * (Real.exp (-(((n : ℝ) - 2) * z / 2)) *
          Real.exp ((((n : ℝ) - 2) / 2) * z)) := by ring
    _ = 3 / 2 := by
      rw [← Real.exp_add]
      have : -(((n : ℝ) - 2) * z / 2) + (((n : ℝ) - 2) / 2) * z = 0 := by ring
      rw [this, Real.exp_zero, mul_one]

/-- Exact attainment `F_n n 0 = 3 / 2` for every `n`. -/
theorem F_n_at_zero (n : ℕ) : F_n n 0 = 3 / 2 := by
  unfold F_n
  simp

end MovingBoundaryFlux

/-! ## 3. Dyadic Mass-Octave Laminar Chain Theorem (`Lemma 4.2(2)`) -/

section DyadicMassOctaves

/-- Finite pairwise mutually singular submeasures `f i ≤ μ` sum to at most `μ` on every set `S`. -/
theorem sum_mutuallySingular_apply_le {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    {I : Finset ι} {f : ι → Measure X} {μ : Measure X}
    (hle : ∀ i ∈ I, f i ≤ μ)
    (hMS : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f i).MutuallySingular (f j))
    (S : Set X) :
    ∑ i ∈ I, f i S ≤ μ S := by
  induction I using Finset.induction_on generalizing S with
  | empty => simp
  | @insert a J haJ ih =>
    have hMS_a : ∀ j : J, (f a).MutuallySingular (f j.1) := fun j =>
      hMS a (Finset.mem_insert_self a J) j.1 (Finset.mem_insert_of_mem j.2)
        (fun h => haJ (h ▸ j.2))
    choose s hs_meas hs_a hs_j using hMS_a
    let U : Set X := ⋃ j : J, s j
    have hUm : MeasurableSet U := MeasurableSet.iUnion hs_meas
    have hfa_U : f a (S ∩ U) = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      calc
        f a (S ∩ U) ≤ f a U := measure_mono inter_subset_right
        _ ≤ ∑' j : J, f a (s j) := measure_iUnion_le s
        _ = 0 := by simp [hs_a]
    have hfa_eq : f a S = f a (S \ U) := by
      rw [← measure_inter_add_sdiff S hUm, hfa_U, zero_add]
    have hfj_eq : ∀ j ∈ J, f j S = f j (S ∩ U) := by
      intro j hj
      have hdiff_sub : S \ U ⊆ (s ⟨j, hj⟩)ᶜ := by
        intro x hx
        exact fun hxj => hx.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩)
      have hfj_diff : f j (S \ U) = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono hdiff_sub).trans (hs_j ⟨j, hj⟩).le)
      rw [← measure_inter_add_sdiff S hUm, hfj_diff, add_zero]
    have hJ_le : ∑ j ∈ J, f j (S ∩ U) ≤ μ (S ∩ U) :=
      ih (fun j hj => hle j (Finset.mem_insert_of_mem hj))
        (fun i hi j hj hij =>
          hMS i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (S ∩ U)
    rw [Finset.sum_insert haJ, hfa_eq, Finset.sum_congr rfl hfj_eq]
    calc
      f a (S \ U) + ∑ j ∈ J, f j (S ∩ U)
          ≤ μ (S \ U) + μ (S ∩ U) :=
        add_le_add (hle a (Finset.mem_insert_self a J) (S \ U)) hJ_le
      _ = μ S := by rw [add_comm, measure_inter_add_sdiff S hUm]

/-- Real total-mass sum bound `∑ i ∈ I, ((f i) univ).toReal ≤ (μ univ).toReal` for pairwise
mutually singular submeasures of a finite measure `μ`. -/
theorem sum_mutuallySingular_toReal_univ_le {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    {I : Finset ι} {f : ι → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (hle : ∀ i ∈ I, f i ≤ μ)
    (hMS : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f i).MutuallySingular (f j)) :
    ∑ i ∈ I, (f i univ).toReal ≤ (μ univ).toReal := by
  have hfin : ∀ i ∈ I, f i univ ≠ ⊤ := fun i hi =>
    ((hle i hi univ).trans_lt (measure_lt_top μ univ)).ne
  rw [← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono (measure_ne_top μ univ)
    (sum_mutuallySingular_apply_le hle hMS univ)

/-- Measure-sum bound `(∑ i ∈ I, f i) ≤ μ` for pairwise mutually singular submeasures. -/
theorem sum_mutuallySingular_measure_le {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    {I : Finset ι} {f : ι → Measure X} {μ : Measure X}
    (hle : ∀ i ∈ I, f i ≤ μ)
    (hMS : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f i).MutuallySingular (f j)) :
    ∑ i ∈ I, f i ≤ μ := by
  rw [Measure.le_iff]
  intro S _hS
  simpa using sum_mutuallySingular_apply_le hle hMS S

/-- Single dyadic mass octave `{ν ∈ 𝒯 | A / 2 < (ν univ).toReal ∧ (ν univ).toReal ≤ A}`. -/
def dyadicMassOctave {X : Type*} [MeasurableSpace X]
    (𝒯 : Set (Measure X)) (A : ℝ) : Set (Measure X) :=
  {ν ∈ 𝒯 | A / 2 < (ν univ).toReal ∧ (ν univ).toReal ≤ A}

/-- In a laminar family on `(A / 2, A]` (`A > 0`), no two incomparable submeasures can share
a common lower bound inside `(A / 2, A]`. -/
theorem laminar_octave_no_common_lower_bound {X : Type*} [MeasurableSpace X]
    {𝒯 : Set (Measure X)} {A : ℝ} (hA : 0 < A)
    (hlam : ∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂)
    {ν₁ ν₂ ν₀ : Measure X}
    (h₁ : ν₁ ∈ dyadicMassOctave 𝒯 A) (h₂ : ν₂ ∈ dyadicMassOctave 𝒯 A)
    (h₀ : ν₀ ∈ dyadicMassOctave 𝒯 A) (hle₁ : ν₀ ≤ ν₁) (hle₂ : ν₀ ≤ ν₂) :
    ν₁ ≤ ν₂ ∨ ν₂ ≤ ν₁ := by
  by_contra hinc
  push Not at hinc
  obtain ⟨E, hEm, hE₁, hE₂⟩ := hlam ν₁ h₁.1 ν₂ h₂.1 hinc.1 hinc.2
  have h0E : ν₀ E = 0 := nonpos_iff_eq_zero.mp ((hle₁ E).trans hE₁.le)
  have h0Ec : ν₀ Eᶜ = 0 := nonpos_iff_eq_zero.mp ((hle₂ Eᶜ).trans hE₂.le)
  have huniv : ν₀ univ = 0 := by
    rw [← measure_add_measure_compl hEm, h0E, h0Ec, add_zero]
  have hpos : 0 < (ν₀ univ).toReal := by linarith [h₀.2.1]
  rw [huniv, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- In a laminar family of submeasures of a finite measure `μ`, on `(A / 2, A]` (`A > 0`),
no two incomparable submeasures can share a common upper bound inside `(A / 2, A]`. -/
theorem laminar_octave_no_common_upper_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {𝒯 : Set (Measure X)} {A : ℝ} (_hA : 0 < A)
    (hsub : ∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ)
    (hlam : ∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂)
    {ν₁ ν₂ ν : Measure X}
    (h₁ : ν₁ ∈ dyadicMassOctave 𝒯 A) (h₂ : ν₂ ∈ dyadicMassOctave 𝒯 A)
    (hν : ν ∈ dyadicMassOctave 𝒯 A) (hle₁ : ν₁ ≤ ν) (hle₂ : ν₂ ≤ ν) :
    ν₁ ≤ ν₂ ∨ ν₂ ≤ ν₁ := by
  by_contra hinc
  push Not at hinc
  obtain ⟨E, hEm, hE₁, hE₂⟩ := hlam ν₁ h₁.1 ν₂ h₂.1 hinc.1 hinc.2
  have h1_eq : ν₁ univ = ν₁ Eᶜ := by
    rw [← measure_add_measure_compl hEm, hE₁, zero_add]
  have h2_eq : ν₂ univ = ν₂ E := by
    rw [← measure_add_measure_compl hEm, hE₂, add_zero]
  have hsum_le : ν₁ univ + ν₂ univ ≤ ν univ := by
    rw [h1_eq, h2_eq]
    calc
      ν₁ Eᶜ + ν₂ E ≤ ν Eᶜ + ν E := add_le_add (hle₁ Eᶜ) (hle₂ E)
      _ = ν univ := by rw [add_comm, measure_add_measure_compl hEm]
  have hf₁ : ν₁ univ ≠ ⊤ := ((hsub ν₁ h₁.1).2 univ |>.trans_lt (measure_lt_top μ univ)).ne
  have hf₂ : ν₂ univ ≠ ⊤ := ((hsub ν₂ h₂.1).2 univ |>.trans_lt (measure_lt_top μ univ)).ne
  have hfν : ν univ ≠ ⊤ := ((hsub ν hν.1).2 univ |>.trans_lt (measure_lt_top μ univ)).ne
  have hreal_le : (ν₁ univ).toReal + (ν₂ univ).toReal ≤ (ν univ).toReal := by
    rw [← ENNReal.toReal_add hf₁ hf₂]
    exact ENNReal.toReal_mono hfν hsum_le
  linarith [h₁.2.1, h₂.2.1, hν.2.2]

/-- **Lemma 4.2(2) (Part 1 — Comparability is an Equivalence Relation on a Dyadic Octave):**
In any laminar family `𝒯` of nonzero submeasures of a finite measure `μ`, on any single
dyadic mass octave `A / 2 < (ν univ).toReal ≤ A` (`A > 0`), comparability `ν₁ ≤ ν₂ ∨ ν₂ ≤ ν₁`
is reflexive, symmetric, and transitive (an `Equivalence` relation on `dyadicMassOctave 𝒯 A`). -/
theorem laminar_octave_comparable_equivalence {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {𝒯 : Set (Measure X)} {A : ℝ} (hA : 0 < A)
    (hsub : ∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ)
    (hlam : ∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) :
    Equivalence (fun a b : dyadicMassOctave 𝒯 A => a.1 ≤ b.1 ∨ b.1 ≤ a.1) where
  refl _ := Or.inl le_rfl
  symm h := h.symm
  trans {a b c} hab hbc := by
    rcases hab with hab | hba <;> rcases hbc with hbc | hcb
    · exact Or.inl (hab.trans hbc)
    · exact laminar_octave_no_common_upper_bound hA hsub hlam a.2 c.2 b.2 hab hcb
    · exact laminar_octave_no_common_lower_bound hA hlam a.2 c.2 b.2 hba hbc
    · exact Or.inr (hcb.trans hba)

/-- Every comparability-connected component (`Relation.ReflTransGen` of comparability) inside
`dyadicMassOctave 𝒯 A` is a totally ordered chain (`IsChain (· ≤ ·)`). -/
theorem laminar_octave_component_isChain {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {𝒯 : Set (Measure X)} {A : ℝ} (hA : 0 < A)
    (hsub : ∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ)
    (hlam : ∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂)
    (ν₀ : dyadicMassOctave 𝒯 A) :
    let comp : Set (Measure X) :=
      Subtype.val '' {ν : dyadicMassOctave 𝒯 A |
        Relation.ReflTransGen (fun a b : dyadicMassOctave 𝒯 A => a.1 ≤ b.1 ∨ b.1 ≤ a.1) ν₀ ν}
    IsChain (· ≤ ·) comp := by
  intro comp
  have heq := laminar_octave_comparable_equivalence hA hsub hlam
  have hrtg : ∀ a b : dyadicMassOctave 𝒯 A,
      Relation.ReflTransGen (fun u v : dyadicMassOctave 𝒯 A => u.1 ≤ v.1 ∨ v.1 ≤ u.1) a b →
        (a.1 ≤ b.1 ∨ b.1 ≤ a.1) := by
    intro a b h
    induction h with
    | refl => exact heq.refl a
    | tail _ hstep ih => exact heq.trans ih hstep
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _hne
  exact heq.trans (heq.symm (hrtg ν₀ a ha)) (hrtg ν₀ b hb)

/-- Helper: every element of a finite partial order is `≤` some maximal element of the finset. -/
theorem finset_exists_le_maximal {α : Type*} [PartialOrder α]
    (S : Finset α) {x : α} (hx : x ∈ S) :
    ∃ m ∈ S, x ≤ m ∧ ∀ y ∈ S, m ≤ y → y = m := by
  classical
  suffices ∀ k : ℕ, ∀ a ∈ S, (S.filter (fun y => a < y)).card = k →
      ∃ m ∈ S, a ≤ m ∧ ∀ y ∈ S, m ≤ y → y = m by
    exact this _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a haS hcard
    by_cases hmax : ∀ y ∈ S, a ≤ y → y = a
    · exact ⟨a, haS, le_rfl, hmax⟩
    · push Not at hmax
      obtain ⟨y, hyS, hay, hne⟩ := hmax
      have hlt : a < y := lt_of_le_of_ne hay hne.symm
      have hssub : S.filter (fun z => y < z) ⊂ S.filter (fun z => a < z) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun heq => ?_⟩
        · rcases Finset.mem_filter.mp hz with ⟨hzS, hyz⟩
          exact Finset.mem_filter.mpr ⟨hzS, hlt.trans hyz⟩
        · have hy_mem : y ∈ S.filter (fun z => a < z) := Finset.mem_filter.mpr ⟨hyS, hlt⟩
          rw [← heq] at hy_mem
          exact lt_irrefl y (Finset.mem_filter.mp hy_mem).2
      have hcard_lt : (S.filter (fun z => y < z)).card < k := by
        rw [← hcard]
        exact Finset.card_lt_card hssub
      obtain ⟨m, hmS, hym, hm_max⟩ := ih _ hcard_lt y hyS rfl
      exact ⟨m, hmS, hay.trans hym, hm_max⟩

open Classical in
/-- **Lemma 4.2(2) (Part 2 — Finite Laminar Octave Chain Decomposition & Top Mass Sum `≤ M`):**
For any finite laminar family `𝒯: Finset (Measure X)` of nonzero submeasures of `μ` and `A > 0`,
the dyadic octave `ℬ = 𝒯.filter (fun ν => A / 2 < (ν univ).toReal ∧ (ν univ).toReal ≤ A)`
partitions along its maximal elements `tops = ℬ.filter (fun ν => ∀ ν' ∈ ℬ, ν ≤ ν' → ν' = ν)`
into pairwise disjoint totally ordered chains `C(top) = ℬ.filter (· ≤ top)` (`top ∈ tops`),
with pairwise mutually singular tops satisfying `∑ top ∈ tops, (top univ).toReal ≤ (μ univ).toReal`. -/
theorem laminar_octave_finset_chains {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (𝒯 : Finset (Measure X)) {A : ℝ} (hA : 0 < A)
    (hsub : ∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ)
    (hlam : ∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) :
    let ℬ := 𝒯.filter (fun ν => A / 2 < (ν univ).toReal ∧ (ν univ).toReal ≤ A)
    let tops := ℬ.filter (fun ν => ∀ ν' ∈ ℬ, ν ≤ ν' → ν' = ν)
    let chainOf (t : Measure X) := ℬ.filter (fun ν => ν ≤ t)
    ℬ = tops.biUnion chainOf ∧
      (∀ t ∈ tops, t ∈ chainOf t ∧ IsChain (· ≤ ·) (chainOf t : Set (Measure X))) ∧
      (∀ t₁ ∈ tops, ∀ t₂ ∈ tops, t₁ ≠ t₂ →
        Disjoint (chainOf t₁) (chainOf t₂) ∧ t₁.MutuallySingular t₂) ∧
      ∑ t ∈ tops, (t univ).toReal ≤ (μ univ).toReal := by
  intro ℬ tops chainOf
  have hmem_oct : ∀ ν ∈ ℬ, ν ∈ dyadicMassOctave (𝒯 : Set (Measure X)) A := by
    intro ν hν
    rcases Finset.mem_filter.mp hν with ⟨hνT, hlo, hhi⟩
    exact ⟨hνT, hlo, hhi⟩
  have hsub_set : ∀ ν ∈ (𝒯 : Set (Measure X)), ν ≠ 0 ∧ ν ≤ μ := hsub
  have hlam_set : ∀ ν₁ ∈ (𝒯 : Set (Measure X)), ∀ ν₂ ∈ (𝒯 : Set (Measure X)),
      ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂ := hlam
  have htops_incomp : ∀ t₁ ∈ tops, ∀ t₂ ∈ tops, t₁ ≠ t₂ → ¬(t₁ ≤ t₂) ∧ ¬(t₂ ≤ t₁) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_filter.mp ht₁ with ⟨ht₁B, hmax₁⟩
    rcases Finset.mem_filter.mp ht₂ with ⟨ht₂B, hmax₂⟩
    refine ⟨fun hle => hne (hmax₁ t₂ ht₂B hle).symm, fun hle => hne (hmax₂ t₁ ht₁B hle)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ν
    simp only [Finset.mem_biUnion]
    constructor
    · intro hν
      obtain ⟨m, hmB, hlem, hmax⟩ := finset_exists_le_maximal ℬ hν
      exact ⟨m, Finset.mem_filter.mpr ⟨hmB, hmax⟩, Finset.mem_filter.mpr ⟨hν, hlem⟩⟩
    · rintro ⟨t, _, hνc⟩
      exact (Finset.mem_filter.mp hνc).1
  · intro t ht
    have htB : t ∈ ℬ := (Finset.mem_filter.mp ht).1
    refine ⟨Finset.mem_filter.mpr ⟨htB, le_rfl⟩, ?_⟩
    intro u₁ hu₁ u₂ hu₂ _hne
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu₁) with ⟨hu₁B, hle₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu₂) with ⟨hu₂B, hle₂⟩
    exact laminar_octave_no_common_upper_bound hA hsub_set hlam_set
      (hmem_oct u₁ hu₁B) (hmem_oct u₂ hu₂B) (hmem_oct t htB) hle₁ hle₂
  · intro t₁ ht₁ t₂ ht₂ hne
    have hinc := htops_incomp t₁ ht₁ t₂ ht₂ hne
    have ht₁B := (Finset.mem_filter.mp ht₁).1
    have ht₂B := (Finset.mem_filter.mp ht₂).1
    have hMS := hlam t₁ (Finset.mem_filter.mp ht₁B).1 t₂ (Finset.mem_filter.mp ht₂B).1
      hinc.1 hinc.2
    refine ⟨Finset.disjoint_left.mpr ?_, hMS⟩
    intro u hu₁ hu₂
    rcases Finset.mem_filter.mp hu₁ with ⟨huB, hle₁⟩
    rcases Finset.mem_filter.mp hu₂ with ⟨_, hle₂⟩
    have hcomp := laminar_octave_no_common_lower_bound hA hlam_set
      (hmem_oct t₁ ht₁B) (hmem_oct t₂ ht₂B) (hmem_oct u huB) hle₁ hle₂
    exact hcomp.elim hinc.1 hinc.2
  · refine sum_mutuallySingular_toReal_univ_le
      (fun t ht => (hsub t (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2) ?_
    intro t₁ ht₁ t₂ ht₂ hne
    have hinc := htops_incomp t₁ ht₁ t₂ ht₂ hne
    exact hlam t₁ (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1
      t₂ (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1 hinc.1 hinc.2

open Classical in
/-- **Lemma 4.2(2) (Weighted `Finset` Version — Laminar Subset Octave Chains):**
For any finite site set `P: Finset α` with positive weights `w: α → ℝ` (`∀ p ∈ P, 0 < w p`),
any laminar family `ℱ: Finset (Finset α)` of nonempty subsets `S ⊆ P` (incomparable sets are
disjoint), and any `A > 0`, on `ℬ = ℱ.filter (fun S => A / 2 < ∑ p ∈ S, w p ∧ ∑ p ∈ S, w p ≤ A)`
inclusion comparability `S₁ ⊆ S₂ ∨ S₂ ⊆ S₁` is transitive, `ℬ` partitions into pairwise disjoint
totally ordered chains along its maximal subsets `tops`, distinct `tops` are pairwise disjoint
subsets of `P`, and `∑ T ∈ tops, ∑ p ∈ T, w p ≤ ∑ p ∈ P, w p`. -/
theorem laminar_finset_weighted_octave_chains {α : Type*}
    (P : Finset α) (w : α → ℝ) (hw : ∀ p ∈ P, 0 < w p)
    (ℱ : Finset (Finset α)) {A : ℝ} (_hA : 0 < A)
    (hsub : ∀ S ∈ ℱ, S.Nonempty ∧ S ⊆ P)
    (hlam : ∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, ¬(S₁ ⊆ S₂) → ¬(S₂ ⊆ S₁) → Disjoint S₁ S₂) :
    let mass (S : Finset α) : ℝ := ∑ p ∈ S, w p
    let ℬ := ℱ.filter (fun S => A / 2 < mass S ∧ mass S ≤ A)
    let tops := ℬ.filter (fun S => ∀ S' ∈ ℬ, S ⊆ S' → S' = S)
    let chainOf (T : Finset α) := ℬ.filter (fun S => S ⊆ T)
    (∀ S₁ ∈ ℬ, ∀ S₂ ∈ ℬ, ∀ S₃ ∈ ℬ,
      (S₁ ⊆ S₂ ∨ S₂ ⊆ S₁) → (S₂ ⊆ S₃ ∨ S₃ ⊆ S₂) → (S₁ ⊆ S₃ ∨ S₃ ⊆ S₁)) ∧
      ℬ = tops.biUnion chainOf ∧
      (∀ T ∈ tops, T ∈ chainOf T ∧ IsChain (· ⊆ ·) (chainOf T : Set (Finset α))) ∧
      (∀ T₁ ∈ tops, ∀ T₂ ∈ tops, T₁ ≠ T₂ →
        Disjoint (chainOf T₁) (chainOf T₂) ∧ Disjoint T₁ T₂) ∧
      ∑ T ∈ tops, mass T ≤ mass P := by
  intro mass ℬ tops chainOf
  have hno_lo : ∀ S₁ ∈ ℬ, ∀ S₂ ∈ ℬ, ∀ S₀ ∈ ℬ, S₀ ⊆ S₁ → S₀ ⊆ S₂ → S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
    intro S₁ h₁ S₂ h₂ S₀ h₀ hle₁ hle₂
    by_contra hinc
    push Not at hinc
    have hdisj := hlam S₁ (Finset.mem_filter.mp h₁).1 S₂ (Finset.mem_filter.mp h₂).1
      hinc.1 hinc.2
    obtain ⟨p, hp₀⟩ := (hsub S₀ (Finset.mem_filter.mp h₀).1).1
    exact Finset.disjoint_left.mp hdisj (hle₁ hp₀) (hle₂ hp₀)
  have hno_hi : ∀ S₁ ∈ ℬ, ∀ S₂ ∈ ℬ, ∀ S ∈ ℬ, S₁ ⊆ S → S₂ ⊆ S → S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
    intro S₁ h₁ S₂ h₂ S hS hle₁ hle₂
    by_contra hinc
    push Not at hinc
    rcases Finset.mem_filter.mp h₁ with ⟨h₁F, hlo₁, _⟩
    rcases Finset.mem_filter.mp h₂ with ⟨h₂F, hlo₂, _⟩
    rcases Finset.mem_filter.mp hS with ⟨hSF, _, hhiS⟩
    have hdisj := hlam S₁ h₁F S₂ h₂F hinc.1 hinc.2
    have hunion_sub : S₁ ∪ S₂ ⊆ S := Finset.union_subset hle₁ hle₂
    have hsum_le : mass S₁ + mass S₂ ≤ mass S := by
      dsimp [mass]
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
        (fun p hp _ => (hw p ((hsub S hSF).2 hp)).le)
    linarith
  have htrans : ∀ S₁ ∈ ℬ, ∀ S₂ ∈ ℬ, ∀ S₃ ∈ ℬ,
      (S₁ ⊆ S₂ ∨ S₂ ⊆ S₁) → (S₂ ⊆ S₃ ∨ S₃ ⊆ S₂) → (S₁ ⊆ S₃ ∨ S₃ ⊆ S₁) := by
    intro S₁ h₁ S₂ h₂ S₃ h₃ h12 h23
    rcases h12 with h12 | h21 <;> rcases h23 with h23 | h32
    · exact Or.inl (h12.trans h23)
    · exact hno_hi S₁ h₁ S₃ h₃ S₂ h₂ h12 h32
    · exact hno_lo S₁ h₁ S₃ h₃ S₂ h₂ h21 h23
    · exact Or.inr (h32.trans h21)
  have htops_disj : ∀ T₁ ∈ tops, ∀ T₂ ∈ tops, T₁ ≠ T₂ → ¬(T₁ ⊆ T₂) ∧ ¬(T₂ ⊆ T₁) := by
    intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_filter.mp hT₁ with ⟨hT₁B, hmax₁⟩
    rcases Finset.mem_filter.mp hT₂ with ⟨hT₂B, hmax₂⟩
    exact ⟨fun h => hne (hmax₁ T₂ hT₂B h).symm, fun h => hne (hmax₂ T₁ hT₁B h)⟩
  refine ⟨htrans, ?_, ?_, ?_, ?_⟩
  · ext S
    simp only [Finset.mem_biUnion]
    constructor
    · intro hS
      obtain ⟨m, hmB, hlem, hmax⟩ := finset_exists_le_maximal ℬ hS
      exact ⟨m, Finset.mem_filter.mpr ⟨hmB, hmax⟩, Finset.mem_filter.mpr ⟨hS, hlem⟩⟩
    · rintro ⟨T, _, hSc⟩
      exact (Finset.mem_filter.mp hSc).1
  · intro T hT
    have hTB := (Finset.mem_filter.mp hT).1
    refine ⟨Finset.mem_filter.mpr ⟨hTB, Subset.rfl⟩, ?_⟩
    intro S₁ hS₁ S₂ hS₂ _
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hS₁) with ⟨hS₁B, hle₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hS₂) with ⟨hS₂B, hle₂⟩
    exact hno_hi S₁ hS₁B S₂ hS₂B T hTB hle₁ hle₂
  · intro T₁ hT₁ T₂ hT₂ hne
    have hinc := htops_disj T₁ hT₁ T₂ hT₂ hne
    have hT₁B := (Finset.mem_filter.mp hT₁).1
    have hT₂B := (Finset.mem_filter.mp hT₂).1
    have hdisj := hlam T₁ (Finset.mem_filter.mp hT₁B).1 T₂ (Finset.mem_filter.mp hT₂B).1
      hinc.1 hinc.2
    refine ⟨Finset.disjoint_left.mpr ?_, hdisj⟩
    intro S hS₁ hS₂
    rcases Finset.mem_filter.mp hS₁ with ⟨hSB, hle₁⟩
    rcases Finset.mem_filter.mp hS₂ with ⟨_, hle₂⟩
    exact (hno_lo T₁ hT₁B T₂ hT₂B S hSB hle₁ hle₂).elim hinc.1 hinc.2
  · have hpair : (tops : Set (Finset α)).PairwiseDisjoint id := by
      intro T₁ hT₁ T₂ hT₂ hne
      have hinc := htops_disj T₁ hT₁ T₂ hT₂ hne
      exact hlam T₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).1
        T₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).1 hinc.1 hinc.2
    dsimp [mass]
    have hbi : ∑ p ∈ tops.biUnion id, w p = ∑ T ∈ tops, ∑ p ∈ T, w p :=
      Finset.sum_biUnion hpair
    rw [← hbi]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => (hw p hp).le)
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨T, hT, hpT⟩
    exact (hsub T (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1).2 hpT

end DyadicMassOctaves

/-! ## 4. Two-Ball Protrusion & Polar Spherical-Cap Tail (`Lemma 4.3(1)–(2)`, eqs. (4.9)–(4.10)) -/

section TwoBallProtrusionAndCaps

/-- **Shifted Cap-Ball Inclusion (`Lemma 4.3(1)` Core):**
In any real inner product space `E`, for `s = ‖c₁ - c₀‖ > 0`, `r₀ > 0`, `ρ > 0`, and
`τ = (r₀ ^ 2 - s ^ 2 - ρ ^ 2) / (2 * s) ≥ 0`,
`Metric.ball c₁ ρ \ Metric.ball c₀ r₀ ⊆ Metric.ball (c₁ + (τ / s) • (c₁ - c₀)) (√(ρ ^ 2 - τ ^ 2))`. -/
theorem ball_sdiff_subset_protrusion_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c₀ c₁ : E) {r₀ ρ : ℝ}
    (hs : 0 < ‖c₁ - c₀‖) (hr₀ : 0 < r₀) (_hρ : 0 < ρ)
    (hτ : 0 ≤ (r₀ ^ 2 - ‖c₁ - c₀‖ ^ 2 - ρ ^ 2) / (2 * ‖c₁ - c₀‖)) :
    let s := ‖c₁ - c₀‖
    let τ := (r₀ ^ 2 - s ^ 2 - ρ ^ 2) / (2 * s)
    Metric.ball c₁ ρ \ Metric.ball c₀ r₀ ⊆
      Metric.ball (c₁ + (τ / s) • (c₁ - c₀)) (Real.sqrt (ρ ^ 2 - τ ^ 2)) := by
  intro s τ x ⟨hx₁, hx₀⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx₁ hx₀ ⊢
  push Not at hx₀
  set v := x - c₁
  set d := c₁ - c₀
  have hs_ne : s ≠ 0 := hs.ne'
  have hv_lt : ‖v‖ < ρ := hx₁
  have hv_sq : ‖v‖ ^ 2 < ρ ^ 2 := by
    nlinarith [norm_nonneg v]
  have hvd_sq : r₀ ^ 2 ≤ ‖v + d‖ ^ 2 := by
    have hsum : v + d = x - c₀ := by dsimp [v, d]; abel
    rw [hsum]
    exact pow_le_pow_left₀ hr₀.le hx₀ 2
  have hexp_vd : ‖v + d‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, d⟫_ℝ + s ^ 2 := by
    dsimp [s, d]
    exact norm_add_sq_real v (c₁ - c₀)
  have h2sτ : 2 * s * τ = r₀ ^ 2 - s ^ 2 - ρ ^ 2 := by
    dsimp [τ]; field_simp [hs_ne]
  have hinner_gt : s * τ < ⟪v, d⟫_ℝ := by linarith
  have hcs : ⟪v, d⟫_ℝ ≤ ‖v‖ * s := real_inner_le_norm v d
  have hτ_lt_v : τ < ‖v‖ := by nlinarith
  have hτ_lt_ρ : τ < ρ := hτ_lt_v.trans hv_lt
  have hrad_pos : 0 < ρ ^ 2 - τ ^ 2 := by nlinarith
  have hshift_eq : x - (c₁ + (τ / s) • d) = v - (τ / s) • d := by
    dsimp [v]; abel
  have hnorm_smul : ‖(τ / s) • d‖ ^ 2 = τ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    change (τ / s) ^ 2 * s ^ 2 = τ ^ 2
    field_simp [hs_ne]
  have hinner_smul : ⟪v, (τ / s) • d⟫_ℝ = (τ / s) * ⟪v, d⟫_ℝ :=
    real_inner_smul_right v d (τ / s)
  have htau_inner : τ ^ 2 ≤ (τ / s) * ⟪v, d⟫_ℝ := by
    have hdiv_nonneg : 0 ≤ τ / s := div_nonneg hτ hs.le
    have : (τ / s) * (s * τ) ≤ (τ / s) * ⟪v, d⟫_ℝ :=
      mul_le_mul_of_nonneg_left hinner_gt.le hdiv_nonneg
    have hcancel : (τ / s) * (s * τ) = τ ^ 2 := by field_simp [hs_ne]
    linarith
  have hdist_sq : ‖x - (c₁ + (τ / s) • d)‖ ^ 2 < ρ ^ 2 - τ ^ 2 := by
    rw [hshift_eq, norm_sub_sq_real, hnorm_smul, hinner_smul]
    linarith
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hdist_sq

/-- When `ρ ≤ τ`, the ball protrusion `Metric.ball c₁ ρ \ Metric.ball c₀ r₀` is empty and has
real Lebesgue volume `0`. -/
theorem two_ball_protrusion_volume_eq_zero {n : ℕ}
    (c₀ c₁ : EuclideanSpace ℝ (Fin n)) {r₀ ρ : ℝ}
    (hs : 0 < ‖c₁ - c₀‖) (hr₀ : 0 < r₀) (hρ : 0 < ρ)
    (hτ_ge : ρ ≤ (r₀ ^ 2 - ‖c₁ - c₀‖ ^ 2 - ρ ^ 2) / (2 * ‖c₁ - c₀‖)) :
    volume.real (Metric.ball c₁ ρ \ Metric.ball c₀ r₀) = 0 := by
  have hτ : 0 ≤ (r₀ ^ 2 - ‖c₁ - c₀‖ ^ 2 - ρ ^ 2) / (2 * ‖c₁ - c₀‖) := hρ.le.trans hτ_ge
  have hsub := ball_sdiff_subset_protrusion_ball c₀ c₁ hs hr₀ hρ hτ
  have hnonpos : ρ ^ 2 - ((r₀ ^ 2 - ‖c₁ - c₀‖ ^ 2 - ρ ^ 2) / (2 * ‖c₁ - c₀‖)) ^ 2 ≤ 0 := by
    nlinarith
  have hsqrt : Real.sqrt (ρ ^ 2 - ((r₀ ^ 2 - ‖c₁ - c₀‖ ^ 2 - ρ ^ 2) / (2 * ‖c₁ - c₀‖)) ^ 2) = 0 :=
    Real.sqrt_eq_zero_of_nonpos hnonpos
  have hemp : Metric.ball c₁ ρ \ Metric.ball c₀ r₀ = ∅ := by
    refine subset_empty_iff.mp ?_
    simpa [hsqrt] using hsub
  simp [hemp]

/-- **Unconditional Two-Ball Protrusion Volume Bound:**
For `n ≥ 1`, `c₀, c₁ ∈ ℝⁿ` with `s = ‖c₁ - c₀‖ > 0`, `r₀, ρ > 0`, and
`τ = (r₀ ^ 2 - s ^ 2 - ρ ^ 2) / (2 * s) ≥ 0`,
`volume.real (Metric.ball c₁ ρ \ Metric.ball c₀ r₀)`
`≤ omega_n n * ρ ^ n * (max 0 (1 - τ ^ 2 / ρ ^ 2)) ^ ((n: ℝ) / 2)`
`≤ omega_n n * ρ ^ n * Real.exp (- (n: ℝ) * τ ^ 2 / (2 * ρ ^ 2))`. -/
theorem two_ball_protrusion_volume_le {n : ℕ} (hn : 0 < n)
    (c₀ c₁ : EuclideanSpace ℝ (Fin n)) {r₀ ρ : ℝ}
    (hs : 0 < ‖c₁ - c₀‖) (hr₀ : 0 < r₀) (hρ : 0 < ρ)
    (hτ : 0 ≤ (r₀ ^ 2 - ‖c₁ - c₀‖ ^ 2 - ρ ^ 2) / (2 * ‖c₁ - c₀‖)) :
    let s := ‖c₁ - c₀‖
    let τ := (r₀ ^ 2 - s ^ 2 - ρ ^ 2) / (2 * s)
    volume.real (Metric.ball c₁ ρ \ Metric.ball c₀ r₀) ≤
        omega_n n * ρ ^ n * (max 0 (1 - τ ^ 2 / ρ ^ 2)) ^ ((n : ℝ) / 2) ∧
      omega_n n * ρ ^ n * (max 0 (1 - τ ^ 2 / ρ ^ 2)) ^ ((n : ℝ) / 2) ≤
        omega_n n * ρ ^ n * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * ρ ^ 2)) ∧
      volume.real (Metric.ball c₁ ρ \ Metric.ball c₀ r₀) ≤
        omega_n n * ρ ^ n * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * ρ ^ 2)) := by
  intro s τ
  have homega : 0 < omega_n n := omega_n_pos n
  have hsecond : omega_n n * ρ ^ n * (max 0 (1 - τ ^ 2 / ρ ^ 2)) ^ ((n : ℝ) / 2) ≤
      omega_n n * ρ ^ n * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * ρ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_or_gt (1 - τ ^ 2 / ρ ^ 2) 0 with hle | hgt
    · rw [max_eq_left hle, Real.zero_rpow (by positivity)]
      exact Real.exp_nonneg _
    · rw [max_eq_right hgt.le]
      have hexp : 1 - τ ^ 2 / ρ ^ 2 ≤ Real.exp (-(τ ^ 2 / ρ ^ 2)) := by
        linarith [Real.add_one_le_exp (-(τ ^ 2 / ρ ^ 2))]
      calc
        (1 - τ ^ 2 / ρ ^ 2) ^ ((n : ℝ) / 2)
            ≤ (Real.exp (-(τ ^ 2 / ρ ^ 2))) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow hgt.le hexp (by positivity)
        _ = Real.exp (-(n : ℝ) * τ ^ 2 / (2 * ρ ^ 2)) := by
          rw [← Real.exp_mul]; congr 1; ring
  have hfirst : volume.real (Metric.ball c₁ ρ \ Metric.ball c₀ r₀) ≤
      omega_n n * ρ ^ n * (max 0 (1 - τ ^ 2 / ρ ^ 2)) ^ ((n : ℝ) / 2) := by
    rcases le_or_gt ρ τ with hρτ | hτρ
    · rw [two_ball_protrusion_volume_eq_zero c₀ c₁ hs hr₀ hρ hρτ]
      positivity
    · have hsub := ball_sdiff_subset_protrusion_ball c₀ c₁ hs hr₀ hρ hτ
      set c' := c₁ + (τ / s) • (c₁ - c₀)
      set r' := Real.sqrt (ρ ^ 2 - τ ^ 2)
      have hrad_pos : 0 < ρ ^ 2 - τ ^ 2 := by nlinarith
      have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hrad_pos
      have hmono : volume.real (Metric.ball c₁ ρ \ Metric.ball c₀ r₀) ≤
          volume.real (Metric.ball c' r') :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
      rw [volume_real_ball_eq_omega_n hn c' hr'_pos] at hmono
      have h1u_pos : 0 < 1 - τ ^ 2 / ρ ^ 2 := by
        have : τ ^ 2 < ρ ^ 2 := by nlinarith
        exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos hρ)).mpr this)
      have hr'_pow : r' ^ n = ρ ^ n * (max 0 (1 - τ ^ 2 / ρ ^ 2)) ^ ((n : ℝ) / 2) := by
        rw [max_eq_right h1u_pos.le]
        have hr'_eq : r' = ρ * (1 - τ ^ 2 / ρ ^ 2) ^ (1 / 2 : ℝ) := by
          dsimp [r']
          have hfac : ρ ^ 2 - τ ^ 2 = ρ ^ 2 * (1 - τ ^ 2 / ρ ^ 2) := by
            field_simp [hρ.ne']
          rw [hfac, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le, Real.sqrt_eq_rpow]
        rw [hr'_eq, mul_pow, ← Real.rpow_natCast ((1 - τ ^ 2 / ρ ^ 2) ^ (1 / 2 : ℝ)) n,
          ← Real.rpow_mul h1u_pos.le]
        congr 2; ring
      rw [hr'_pow, ← mul_assoc] at hmono
      exact hmono
  exact ⟨hfirst, hsecond, hfirst.trans hsecond⟩

/-- **Lemma 4.3(2) (Part 1 — Unconditional Radial Annular-Sector Volume Bound):**
For `n ≥ 1`, any unit vector `e ∈ ℝⁿ` (`‖e‖ = 1`), and any `t > 0`, the radial sector
`{x ∈ Metric.ball 0 1 | 2 ^ (-1/2) < ‖x‖ ∧ t * ‖x‖ < ⟪x, e⟫_ℝ}` has real volume
at most `omega_n n * Real.exp (- n * t ^ 2 / 4)` (and equals `0` whenever `1 ≤ t`). -/
theorem radial_sector_volume_le {n : ℕ} (hn : 0 < n)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    let sector := {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 |
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) < ‖x‖ ∧ t * ‖x‖ < ⟪x, e⟫_ℝ}
    volume.real sector ≤ omega_n n * Real.exp (-(n : ℝ) * t ^ 2 / 4) ∧
      (1 ≤ t → volume.real sector = 0) := by
  intro sector
  have h2_inv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]
  have h_empty_ge_one : 1 ≤ t → sector = ∅ := by
    intro ht1
    ext x
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨_, hnorm, hinner⟩
    have hpos_x : 0 < ‖x‖ := lt_trans (by positivity) hnorm
    have hcs : ⟪x, e⟫_ℝ ≤ ‖x‖ := by
      calc
        ⟪x, e⟫_ℝ ≤ ‖x‖ * ‖e‖ := real_inner_le_norm x e
        _ = ‖x‖ := by rw [he, mul_one]
    have ht_lt : t * ‖x‖ < 1 * ‖x‖ := by linarith
    have : t < 1 := lt_of_mul_lt_mul_right ht_lt hpos_x.le
    linarith
  refine ⟨?_, fun ht1 => by simp [h_empty_ge_one ht1]⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [h_empty_ge_one ht1]
    simp only [measureReal_empty]
    have homega := omega_n_pos n
    positivity
  · set u := t / Real.sqrt 2
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hu_pos : 0 < u := div_pos ht hsqrt2_pos
    have hu_sq : u ^ 2 = t ^ 2 / 2 := by
      dsimp [u]; rw [div_pow, Real.sq_sqrt zero_le_two]
    have hu_lt_one : u ^ 2 < 1 := by
      rw [hu_sq]; nlinarith
    have hrad_pos : 0 < 1 - u ^ 2 := sub_pos.mpr hu_lt_one
    have hr'_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hsub : sector ⊆ Metric.ball (u • e) (Real.sqrt (1 - u ^ 2)) := by
      intro x ⟨hx_ball, hx_lo, hx_ang⟩
      rw [Metric.mem_ball, dist_zero_right] at hx_ball
      rw [Metric.mem_ball, dist_eq_norm]
      rw [h2_inv] at hx_lo
      have hu_lt_ang : u < ⟪x, e⟫_ℝ := by
        have hmul : t * (Real.sqrt 2)⁻¹ < t * ‖x‖ := mul_lt_mul_of_pos_left hx_lo ht
        have heq_u : t * (Real.sqrt 2)⁻¹ = u := (div_eq_mul_inv t (Real.sqrt 2)).symm
        linarith
      have hdist_sq : ‖x - u • e‖ ^ 2 < 1 - u ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hu_pos.le, he, mul_one,
          real_inner_smul_right]
        have hx_sq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdist_sq
    have hmono : volume.real sector ≤ volume.real (Metric.ball (u • e) (Real.sqrt (1 - u ^ 2))) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
    rw [volume_real_ball_eq_omega_n hn (u • e) hr'_pos] at hmono
    have hpow_le : (Real.sqrt (1 - u ^ 2)) ^ n ≤ Real.exp (-(n : ℝ) * t ^ 2 / 4) := by
      have hsqrt_le : Real.sqrt (1 - u ^ 2) ≤ Real.exp (-(u ^ 2 / 2)) := by
        have hexp_sq : (Real.exp (-(u ^ 2 / 2))) ^ 2 = Real.exp (-u ^ 2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hexp : 1 - u ^ 2 ≤ (Real.exp (-(u ^ 2 / 2))) ^ 2 := by
          rw [hexp_sq]; linarith [Real.add_one_le_exp (-u ^ 2)]
        rw [← Real.sqrt_sq (Real.exp_nonneg _)]
        exact Real.sqrt_le_sqrt hexp
      calc
        (Real.sqrt (1 - u ^ 2)) ^ n ≤ (Real.exp (-(u ^ 2 / 2))) ^ n :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le n
        _ = Real.exp (-(n : ℝ) * t ^ 2 / 4) := by
          rw [← Real.exp_nat_mul, hu_sq]; congr 1; ring
    exact hmono.trans (mul_le_mul_of_nonneg_left hpow_le (omega_n_pos n).le)

/-- **Lemma 4.3(2) (Part 2 — Unconditional Polar Spherical-Cap Fraction Bound, eq. (4.10)):**
For every `n ≥ 2`, every unit vector `e ∈ ℝⁿ` (`‖e‖ = 1`), and every `t > 0`, the normalized
surface measure on `S^{n-1} = Metric.sphere (0: EuclideanSpace ℝ (Fin n)) 1` satisfies
`volume.toSphere.real {U | t < ⟪(U: ℝⁿ), e⟫_ℝ} / volume.toSphere.real univ`
`≤ 2 * Real.exp (- n * t ^ 2 / 4)` (and equals `0` whenever `1 ≤ t`). -/
theorem polar_spherical_cap_fraction_le {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    let cap : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      {U | t < ⟪(U : EuclideanSpace ℝ (Fin n)), e⟫_ℝ}
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real cap /
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / 4) ∧
    (1 ≤ t →
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real cap /
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ = 0) := by
  intro cap
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hcap_open : IsOpen cap :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hcap_meas : MeasurableSet cap := hcap_open.measurableSet
  let coneFull : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ t * ‖x‖ < ⟪x, e⟫_ℝ}
  have hcone_eq : Ioo (0 : ℝ) 1 • (Subtype.val '' cap) = coneFull := by
    ext x
    constructor
    · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, rfl⟩
      have hun : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using u.property
      have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
        rw [norm_smul, hun, Real.norm_of_nonneg hr.1.le, mul_one]
      refine ⟨by simpa [hnorm] using hr.1, by simpa [hnorm] using hr.2, ?_⟩
      rw [hnorm, real_inner_smul_left, mul_comm t r]
      exact mul_lt_mul_of_pos_left hu hr.1
    · rintro ⟨hx0, hx1, hang⟩
      let u_vec : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
      have hu_norm : ‖u_vec‖ = 1 := by
        dsimp [u_vec]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), inv_mul_cancel₀ hx0.ne']
      let u_sph : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨u_vec, by rw [Metric.mem_sphere, dist_zero_right, hu_norm]⟩
      refine ⟨‖x‖, ⟨hx0, hx1⟩, u_vec, ⟨u_sph, ?_, rfl⟩, by simp [u_vec, smul_smul, hx0.ne']⟩
      change t < ⟪u_vec, e⟫_ℝ
      dsimp [u_vec]
      rw [real_inner_smul_left, ← div_eq_inv_mul]
      exact (lt_div_iff₀ hx0).mpr hang
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have htoSphere_cap : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real cap =
      (n : ℝ) * volume.real coneFull := by
    rw [Measure.real, Measure.toSphere_apply' _ hcap_meas, hcone_eq, hfinrank]
    simp only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have htoSphere_univ : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ =
      (n : ℝ) * omega_n n := by
    rw [Measure.toSphere_real_apply_univ, hfinrank,
      volume_real_ball_eq_omega_n hn_pos 0 zero_lt_one, one_pow, mul_one]
  have huniv_pos : 0 < (n : ℝ) * omega_n n := mul_pos (by exact_mod_cast hn_pos) (omega_n_pos n)
  have h_empty_ge_one : 1 ≤ t → cap = ∅ := by
    intro ht1
    ext u
    simp only [cap, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have hun : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using u.property
    calc
      ⟪(u : EuclideanSpace ℝ (Fin n)), e⟫_ℝ
          ≤ ‖(u : EuclideanSpace ℝ (Fin n))‖ * ‖e‖ := real_inner_le_norm _ e
      _ = 1 := by rw [hun, he, mul_one]
      _ ≤ t := ht1
  refine ⟨?_, fun ht1 => by simp [h_empty_ge_one ht1]⟩
  set a : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos zero_lt_two _
  have ha_sq : a ^ 2 = 1 / 2 := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have ha_lt_one : a < 1 := by nlinarith
  have ha_pow_le : a ^ n ≤ 1 / 2 := by
    calc
      a ^ n ≤ a ^ 2 := pow_le_pow_of_le_one ha_pos.le ha_lt_one.le hn
      _ = 1 / 2 := ha_sq
  let sector : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | a < ‖x‖ ∧ t * ‖x‖ < ⟪x, e⟫_ℝ}
  have hcone_sub : coneFull ⊆ a • coneFull ∪ Metric.sphere 0 a ∪ sector := by
    intro x ⟨hx0, hx1, hang⟩
    rcases lt_trichotomy ‖x‖ a with hlt | heq | hgt
    · left; left
      refine ⟨a⁻¹ • x, ?_, smul_inv_smul₀ ha_pos.ne' x⟩
      have hnorm : ‖a⁻¹ • x‖ = a⁻¹ * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
      refine ⟨by rw [hnorm]; positivity, ?_, ?_⟩
      · rw [hnorm, inv_mul_lt_iff₀ ha_pos, mul_one]; exact hlt
      · rw [hnorm, real_inner_smul_left]
        calc
          t * (a⁻¹ * ‖x‖) = a⁻¹ * (t * ‖x‖) := by ring
          _ < a⁻¹ * ⟪x, e⟫_ℝ := mul_lt_mul_of_pos_left hang (inv_pos.mpr ha_pos)
    · left; right
      rw [Metric.mem_sphere, dist_zero_right, heq]
    · right
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hx1, hgt, hang⟩
  have hcone_fin : volume coneFull ≠ ⊤ :=
    ((measure_mono (fun x (hx : x ∈ coneFull) =>
      show x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hx.2.1)).trans_lt
      measure_ball_lt_top).ne
  have hsmul_vol : volume (a • coneFull) = ENNReal.ofReal (a ^ n) * volume coneFull := by
    rw [Measure.addHaar_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n))) ha_pos.le,
      hfinrank]
  have hsphere_zero : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) a) = 0 :=
    Measure.addHaar_sphere volume 0 a
  have hsector_fin : volume sector ≠ ⊤ :=
    ((measure_mono (fun _ (hx : _ ∈ sector) => hx.1)).trans_lt measure_ball_lt_top).ne
  have hvol_ineq : volume coneFull ≤ ENNReal.ofReal (a ^ n) * volume coneFull + volume sector := by
    calc
      volume coneFull ≤ volume (a • coneFull ∪ Metric.sphere 0 a ∪ sector) :=
        measure_mono hcone_sub
      _ ≤ volume (a • coneFull ∪ Metric.sphere 0 a) + volume sector :=
        measure_union_le _ _
      _ ≤ volume (a • coneFull) + volume (Metric.sphere 0 a) + volume sector :=
        add_le_add (measure_union_le _ _) le_rfl
      _ = ENNReal.ofReal (a ^ n) * volume coneFull + volume sector := by
        rw [hsmul_vol, hsphere_zero, add_zero]
  have hreal_ineq : volume.real coneFull ≤ a ^ n * volume.real coneFull + volume.real sector := by
    have hrhs_fin : ENNReal.ofReal (a ^ n) * volume coneFull + volume sector ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcone_fin, hsector_fin⟩
    have htr := ENNReal.toReal_mono hrhs_fin hvol_ineq
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcone_fin) hsector_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha_pos.le n)] at htr
    exact htr
  have hcone_le_two_sector : volume.real coneFull ≤ 2 * volume.real sector := by
    have hnonneg_c : 0 ≤ volume.real coneFull := ENNReal.toReal_nonneg
    nlinarith
  have hsector_bound := (radial_sector_volume_le hn_pos e he ht).1
  rw [htoSphere_cap, htoSphere_univ, div_le_iff₀ huniv_pos]
  calc
    (n : ℝ) * volume.real coneFull
        ≤ (n : ℝ) * (2 * volume.real sector) :=
      mul_le_mul_of_nonneg_left hcone_le_two_sector (by positivity)
    _ ≤ (n : ℝ) * (2 * (omega_n n * Real.exp (-(n : ℝ) * t ^ 2 / 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsector_bound zero_le_two)
        (by positivity)
    _ = 2 * Real.exp (-(n : ℝ) * t ^ 2 / 4) * ((n : ℝ) * omega_n n) := by ring

end TwoBallProtrusionAndCaps

/-! ## 5. Coupled Barycenter–Variance `BinMomentTree` & `BinMeasureTree` Induction -/

section BinTreesAndMartingale

/-- Finite binary moment-partition tree over `E`, storing leaf tuples `(m, c, V)` and computing
internal node moments recursively by the exact parallel-axis binary split laws. -/
inductive BinMomentTree (E : Type*) : Type _
  | leaf (m : ℝ) (c : E) (V : ℝ) : BinMomentTree E
  | node (L R : BinMomentTree E) : BinMomentTree E

namespace BinMomentTree

/-- Total mass `m_T` at the root of `T`. -/
def mass {E : Type*} : BinMomentTree E → ℝ
  | .leaf m _ _ => m
  | .node L R => L.mass + R.mass

/-- Barycenter `c_T` at the root of `T`. -/
noncomputable def barycenter {E : Type*} [AddCommGroup E] [Module ℝ E] : BinMomentTree E → E
  | .leaf _ c _ => c
  | .node L R => (L.mass + R.mass)⁻¹ • (L.mass • L.barycenter + R.mass • R.barycenter)

/-- Variance `V_T` at the root of `T`, defined recursively via the parallel-axis split law. -/
noncomputable def variance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    BinMomentTree E → ℝ
  | .leaf _ _ V => V
  | .node L R =>
      let c := (BinMomentTree.node L R).barycenter
      (L.mass + R.mass)⁻¹ *
        (L.mass * (L.variance + ‖L.barycenter - c‖ ^ 2) +
          R.variance * R.mass + R.mass * ‖R.barycenter - c‖ ^ 2)

/-- Positivity of leaf masses and nonnegativity of leaf variances. -/
def Valid {E : Type*} : BinMomentTree E → Prop
  | .leaf m _ V => 0 < m ∧ 0 ≤ V
  | .node L R => Valid L ∧ Valid R

/-- List of all subtrees (nodes) in `T`, pre-order from the root. -/
def allNodes {E : Type*} : BinMomentTree E → List (BinMomentTree E)
  | .leaf m c V => [.leaf m c V]
  | .node L R => (.node L R) :: (L.allNodes ++ R.allNodes)

theorem self_mem_allNodes {E : Type*} (T : BinMomentTree E) : T ∈ T.allNodes := by
  cases T <;> simp [allNodes]

theorem mass_pos {E : Type*} {T : BinMomentTree E} (hT : T.Valid) : 0 < T.mass := by
  induction T with
  | leaf m c V => exact hT.1
  | node L R ihL ihR =>
    dsimp [mass]
    exact add_pos (ihL hT.1) (ihR hT.2)

theorem allNodes_valid {E : Type*} {T : BinMomentTree E} (hT : T.Valid) :
    ∀ u ∈ T.allNodes, u.Valid := by
  induction T with
  | leaf m c V =>
    intro u hu
    simp only [allNodes, List.mem_singleton] at hu
    exact hu ▸ hT
  | node L R ihL ihR =>
    intro u hu
    simp only [allNodes, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | huL | huR
    · exact hT
    · exact ihL hT.1 u huL
    · exact ihR hT.2 u huR

theorem allNodes_mass_le {E : Type*} {T : BinMomentTree E} (hT : T.Valid) :
    ∀ u ∈ T.allNodes, u.mass ≤ T.mass := by
  induction T with
  | leaf m c V =>
    intro u hu
    simp only [allNodes, List.mem_singleton] at hu
    rw [hu]
  | node L R ihL ihR =>
    intro u hu
    simp only [allNodes, List.mem_cons, List.mem_append] at hu
    have hL_pos := mass_pos hT.1
    have hR_pos := mass_pos hT.2
    rcases hu with rfl | huL | huR
    · exact le_rfl
    · dsimp [mass]; linarith [ihL hT.1 u huL]
    · dsimp [mass]; linarith [ihR hT.2 u huR]

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem node_variance_eq (L R : BinMomentTree E) :
    (BinMomentTree.node L R).variance =
      (L.mass + R.mass)⁻¹ *
        (L.mass * (L.variance + ‖L.barycenter - (BinMomentTree.node L R).barycenter‖ ^ 2) +
          R.mass * (R.variance + ‖R.barycenter - (BinMomentTree.node L R).barycenter‖ ^ 2)) := by
  dsimp [variance]
  ring

theorem variance_nonneg {T : BinMomentTree E} (hT : T.Valid) : 0 ≤ T.variance := by
  induction T with
  | leaf m c V => exact hT.2
  | node L R ihL ihR =>
    rw [node_variance_eq]
    have hmL := (mass_pos hT.1).le
    have hmR := (mass_pos hT.2).le
    have hVL := ihL hT.1
    have hVR := ihR hT.2
    positivity

/-- **Exact Binary Split Laws on `BinMomentTree`:**
Every internal node `.node L R` with `Valid (.node L R)` obeys `m = m_L + m_R`,
`m • c = m_L • c_L + m_R • c_R`, and
`m * V = m_L * (V_L + ‖c_L - c‖ ^ 2) + m_R * (V_R + ‖c_R - c‖ ^ 2)`. -/
theorem node_split_laws {L R : BinMomentTree E} (h : (BinMomentTree.node L R).Valid) :
    (BinMomentTree.node L R).mass = L.mass + R.mass ∧
      (BinMomentTree.node L R).mass • (BinMomentTree.node L R).barycenter =
        L.mass • L.barycenter + R.mass • R.barycenter ∧
      (BinMomentTree.node L R).mass * (BinMomentTree.node L R).variance =
        L.mass * (L.variance + ‖L.barycenter - (BinMomentTree.node L R).barycenter‖ ^ 2) +
          R.mass * (R.variance + ‖R.barycenter - (BinMomentTree.node L R).barycenter‖ ^ 2) := by
  have hm : (BinMomentTree.node L R).mass ≠ 0 := (mass_pos h).ne'
  refine ⟨rfl, ?_, ?_⟩
  · change (L.mass + R.mass) • ((L.mass + R.mass)⁻¹ • _) = _
    exact smul_inv_smul₀ hm _
  · rw [node_variance_eq]
    change (L.mass + R.mass) * ((L.mass + R.mass)⁻¹ * _) = _
    exact mul_inv_cancel_left₀ hm _

/-- Shifted parallel-axis conservation at a single binary split around any vector `x: E`. -/
theorem node_parallel_axis_shift {L R : BinMomentTree E}
    (h : (BinMomentTree.node L R).Valid) (x : E) :
    (BinMomentTree.node L R).mass *
        ((BinMomentTree.node L R).variance + ‖(BinMomentTree.node L R).barycenter - x‖ ^ 2) =
      L.mass * (L.variance + ‖L.barycenter - x‖ ^ 2) +
        R.mass * (R.variance + ‖R.barycenter - x‖ ^ 2) := by
  have hm : L.mass + R.mass ≠ 0 := (mass_pos h).ne'
  have hsh := binary_parallel_axis_shift (V₁ := L.variance) (V₂ := R.variance)
    L.barycenter R.barycenter x hm
  dsimp only at hsh
  rw [node_variance_eq]
  exact hsh.symm

/-- Spatial/mass rescaling of a moment tree by scale `s > 0` in dimension `n`. -/
noncomputable def rescale (n : ℕ) (s : ℝ) : BinMomentTree E → BinMomentTree E
  | .leaf m c V => .leaf (m / s ^ n) (s⁻¹ • c) (V / s ^ 2)
  | .node L R => .node (L.rescale n s) (R.rescale n s)

theorem rescale_spec {n : ℕ} {s : ℝ} (hs : 0 < s) {T : BinMomentTree E} (hT : T.Valid) :
    (T.rescale n s).Valid ∧
      (T.rescale n s).mass = T.mass / s ^ n ∧
      (T.rescale n s).barycenter = s⁻¹ • T.barycenter ∧
      (T.rescale n s).variance = T.variance / s ^ 2 := by
  induction T with
  | leaf m c V =>
    refine ⟨⟨div_pos hT.1 (pow_pos hs n), div_nonneg hT.2 (sq_nonneg s)⟩, rfl, rfl, rfl⟩
  | node L R ihL ihR =>
    obtain ⟨hvL, hmL, hcL, hVL⟩ := ihL hT.1
    obtain ⟨hvR, hmR, hcR, hVR⟩ := ihR hT.2
    have hm_pos : 0 < L.mass + R.mass := mass_pos hT
    have hsn_ne : s ^ n ≠ 0 := (pow_pos hs n).ne'
    have hm_eq : (BinMomentTree.node (L.rescale n s) (R.rescale n s)).mass =
        (L.mass + R.mass) / s ^ n := by
      dsimp [mass]; rw [hmL, hmR, add_div]
    have hc_eq : (BinMomentTree.node (L.rescale n s) (R.rescale n s)).barycenter =
        s⁻¹ • (BinMomentTree.node L R).barycenter := by
      have hscalarL : s ^ n / (L.mass + R.mass) * (L.mass / s ^ n) * s⁻¹ =
          s⁻¹ * (L.mass + R.mass)⁻¹ * L.mass := by
        field_simp [hm_pos.ne', hsn_ne, hs.ne']
      have hscalarR : s ^ n / (L.mass + R.mass) * (R.mass / s ^ n) * s⁻¹ =
          s⁻¹ * (L.mass + R.mass)⁻¹ * R.mass := by
        field_simp [hm_pos.ne', hsn_ne, hs.ne']
      calc
        (BinMomentTree.node (L.rescale n s) (R.rescale n s)).barycenter
            = ((L.mass + R.mass) / s ^ n)⁻¹ •
                ((L.mass / s ^ n) • (s⁻¹ • L.barycenter) +
                  (R.mass / s ^ n) • (s⁻¹ • R.barycenter)) := by
              dsimp [barycenter]; rw [hmL, hmR, hcL, hcR, add_div]
        _ = (s ^ n / (L.mass + R.mass) * (L.mass / s ^ n) * s⁻¹) • L.barycenter +
              (s ^ n / (L.mass + R.mass) * (R.mass / s ^ n) * s⁻¹) • R.barycenter := by
              rw [inv_div, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        _ = (s⁻¹ * (L.mass + R.mass)⁻¹ * L.mass) • L.barycenter +
              (s⁻¹ * (L.mass + R.mass)⁻¹ * R.mass) • R.barycenter := by
              rw [hscalarL, hscalarR]
        _ = s⁻¹ • (BinMomentTree.node L R).barycenter := by
              dsimp [barycenter]
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have hV_eq : (BinMomentTree.node (L.rescale n s) (R.rescale n s)).variance =
        (BinMomentTree.node L R).variance / s ^ 2 := by
      rw [node_variance_eq, node_variance_eq, hmL, hmR, hcL, hcR, hVL, hVR, hc_eq]
      have hnL : ‖s⁻¹ • L.barycenter - s⁻¹ • (BinMomentTree.node L R).barycenter‖ ^ 2 =
          ‖L.barycenter - (BinMomentTree.node L R).barycenter‖ ^ 2 / s ^ 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow,
          div_eq_inv_mul]
      have hnR : ‖s⁻¹ • R.barycenter - s⁻¹ • (BinMomentTree.node L R).barycenter‖ ^ 2 =
          ‖R.barycenter - (BinMomentTree.node L R).barycenter‖ ^ 2 / s ^ 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow,
          div_eq_inv_mul]
      rw [hnL, hnR]
      field_simp [hm_pos.ne', hsn_ne, hs.ne']
    exact ⟨⟨hvL, hvR⟩, hm_eq, hc_eq, hV_eq⟩

end InnerProduct

end BinMomentTree

/-- **Inductive Binary Measure-Partition Tree:**
Finite full binary partition tree whose leaves carry positive Borel measures `ν: Measure E`. -/
inductive BinMeasureTree (E : Type*) [MeasurableSpace E] : Type _
  | leaf (ν : Measure E) : BinMeasureTree E
  | node (L R : BinMeasureTree E) : BinMeasureTree E

namespace BinMeasureTree

/-- Recursive total measure `rootMeasure (.node L R) = rootMeasure L + rootMeasure R`. -/
noncomputable def rootMeasure {E : Type*} [MeasurableSpace E] : BinMeasureTree E → Measure E
  | .leaf ν => ν
  | .node L R => L.rootMeasure + R.rootMeasure

/-- List of vertex measures across all nodes of the binary measure tree. -/
noncomputable def nodeMeasures {E : Type*} [MeasurableSpace E] :
    BinMeasureTree E → List (Measure E)
  | .leaf ν => [ν]
  | .node L R => (BinMeasureTree.node L R).rootMeasure :: (L.nodeMeasures ++ R.nodeMeasures)

theorem rootMeasure_mem_nodeMeasures {E : Type*} [MeasurableSpace E] (T : BinMeasureTree E) :
    T.rootMeasure ∈ T.nodeMeasures := by
  cases T <;> simp [nodeMeasures, rootMeasure]

/-- Validity of a binary measure tree on `EuclideanSpace ℝ (Fin n)`: every leaf measure is finite,
nonzero, and has an integrable order-2 moment `‖y‖ ^ 2`. -/
def Valid {n : ℕ} : BinMeasureTree (EuclideanSpace ℝ (Fin n)) → Prop
  | .leaf ν => IsFiniteMeasure ν ∧ ν ≠ 0 ∧ Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν
  | .node L R => Valid L ∧ Valid R

/-- Canonical projection from `BinMeasureTree (ℝⁿ)` to `BinMomentTree (ℝⁿ)`. -/
noncomputable def toMomentTree {n : ℕ} :
    BinMeasureTree (EuclideanSpace ℝ (Fin n)) → BinMomentTree (EuclideanSpace ℝ (Fin n))
  | .leaf ν =>
      let m := (ν univ).toReal
      let c := m⁻¹ • ∫ y, y ∂ν
      let V := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
      .leaf m c V
  | .node L R => .node L.toMomentTree R.toMomentTree

/-- **Exact Measure-to-Moment Tree Bridge:**
For any `Valid` `BinMeasureTree` on `EuclideanSpace ℝ (Fin n)`, its `rootMeasure` is finite,
nonzero, and order-2 integrable, `T.toMomentTree` is `Valid`, and `(mass, barycenter, variance)`
at the root of `T.toMomentTree` equals the exact mass, barycenter, and variance of `T.rootMeasure`
(and hence at every subtree node as well). -/
theorem toMomentTree_spec {n : ℕ} {T : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hT : T.Valid) :
    IsFiniteMeasure T.rootMeasure ∧
      T.rootMeasure ≠ 0 ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) T.rootMeasure ∧
      T.toMomentTree.Valid ∧
      T.toMomentTree.mass = (T.rootMeasure univ).toReal ∧
      T.toMomentTree.barycenter =
        (T.rootMeasure univ).toReal⁻¹ • ∫ y, y ∂T.rootMeasure ∧
      T.toMomentTree.variance =
        (T.rootMeasure univ).toReal⁻¹ *
          ∫ y, ‖y - ((T.rootMeasure univ).toReal⁻¹ • ∫ z, z ∂T.rootMeasure)‖ ^ 2 ∂T.rootMeasure := by
  induction T with
  | leaf ν =>
    obtain ⟨hfin, hne, h₂⟩ := hT
    have hm : 0 < (ν univ).toReal := measure_univ_toReal_pos hne
    have hV : 0 ≤ (ν univ).toReal⁻¹ *
        ∫ y, ‖y - ((ν univ).toReal⁻¹ • ∫ z, z ∂ν)‖ ^ 2 ∂ν :=
      mul_nonneg (inv_nonneg.mpr hm.le) (integral_nonneg fun _ => sq_nonneg _)
    exact ⟨hfin, hne, h₂, ⟨hm, hV⟩, rfl, rfl, rfl⟩
  | node L R ihL ihR =>
    obtain ⟨hfinL, hneL, h₂L, hvL, hmL, hcL, hVL⟩ := ihL hT.1
    obtain ⟨hfinR, hneR, h₂R, hvR, hmR, hcR, hVR⟩ := ihR hT.2
    have : IsFiniteMeasure L.rootMeasure := hfinL
    have : IsFiniteMeasure R.rootMeasure := hfinR
    have hfin : IsFiniteMeasure (L.rootMeasure + R.rootMeasure) := inferInstance
    have hne : L.rootMeasure + R.rootMeasure ≠ 0 := by
      intro h0
      have hL0 : L.rootMeasure univ = 0 := by
        have := congrArg (fun μ : Measure _ => μ univ) h0
        simp only [add_apply, FunLike.coe_zero, Pi.zero_apply, add_eq_zero] at this
        exact this.1
      exact hneL (Measure.measure_univ_eq_zero.mp hL0)
    have h₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
        (L.rootMeasure + R.rootMeasure) := h₂L.add_measure h₂R
    obtain ⟨hms_m, hms_c, hms_V⟩ :=
      measure_binary_split_laws L.rootMeasure R.rootMeasure hneL hneR h₂L h₂R
    have hv : (BinMomentTree.node L.toMomentTree R.toMomentTree).Valid := ⟨hvL, hvR⟩
    obtain ⟨ht_m, ht_c, ht_V⟩ := BinMomentTree.node_split_laws hv
    have hm_pos : 0 < (BinMomentTree.node L.toMomentTree R.toMomentTree).mass :=
      BinMomentTree.mass_pos hv
    have hm_eq : (BinMomentTree.node L.toMomentTree R.toMomentTree).mass =
        ((L.rootMeasure + R.rootMeasure) univ).toReal := by
      rw [ht_m, hmL, hmR, hms_m]
    have hc_eq : (BinMomentTree.node L.toMomentTree R.toMomentTree).barycenter =
        ((L.rootMeasure + R.rootMeasure) univ).toReal⁻¹ •
          ∫ y, y ∂(L.rootMeasure + R.rootMeasure) := by
      have hsmul_eq :
          (BinMomentTree.node L.toMomentTree R.toMomentTree).mass •
              (BinMomentTree.node L.toMomentTree R.toMomentTree).barycenter =
            (BinMomentTree.node L.toMomentTree R.toMomentTree).mass •
              (((L.rootMeasure + R.rootMeasure) univ).toReal⁻¹ •
                ∫ y, y ∂(L.rootMeasure + R.rootMeasure)) := by
        rw [ht_c, hmL, hmR, hcL, hcR, hm_eq, ← hms_c]
      calc
        (BinMomentTree.node L.toMomentTree R.toMomentTree).barycenter
            = (BinMomentTree.node L.toMomentTree R.toMomentTree).mass⁻¹ •
                ((BinMomentTree.node L.toMomentTree R.toMomentTree).mass •
                  (BinMomentTree.node L.toMomentTree R.toMomentTree).barycenter) :=
          (inv_smul_smul₀ hm_pos.ne' _).symm
        _ = (BinMomentTree.node L.toMomentTree R.toMomentTree).mass⁻¹ •
              ((BinMomentTree.node L.toMomentTree R.toMomentTree).mass •
                (((L.rootMeasure + R.rootMeasure) univ).toReal⁻¹ •
                  ∫ y, y ∂(L.rootMeasure + R.rootMeasure))) := by rw [hsmul_eq]
        _ = ((L.rootMeasure + R.rootMeasure) univ).toReal⁻¹ •
              ∫ y, y ∂(L.rootMeasure + R.rootMeasure) := inv_smul_smul₀ hm_pos.ne' _
    have hV_eq : (BinMomentTree.node L.toMomentTree R.toMomentTree).variance =
        ((L.rootMeasure + R.rootMeasure) univ).toReal⁻¹ *
          ∫ y, ‖y - (((L.rootMeasure + R.rootMeasure) univ).toReal⁻¹ •
            ∫ z, z ∂(L.rootMeasure + R.rootMeasure))‖ ^ 2 ∂(L.rootMeasure + R.rootMeasure) := by
      have hmul_eq :
          (BinMomentTree.node L.toMomentTree R.toMomentTree).mass *
              (BinMomentTree.node L.toMomentTree R.toMomentTree).variance =
            (BinMomentTree.node L.toMomentTree R.toMomentTree).mass *
              (((L.rootMeasure + R.rootMeasure) univ).toReal⁻¹ *
                ∫ y, ‖y - (((L.rootMeasure + R.rootMeasure) univ).toReal⁻¹ •
                  ∫ z, z ∂(L.rootMeasure + R.rootMeasure))‖ ^ 2
                  ∂(L.rootMeasure + R.rootMeasure)) := by
        rw [ht_V, hmL, hmR, hcL, hcR, hVL, hVR, hc_eq, hm_eq]
        exact hms_V.symm
      exact mul_left_cancel₀ hm_pos.ne' hmul_eq
    exact ⟨hfin, hne, h₂, hv, hm_eq, hc_eq, hV_eq⟩

theorem foldl_node_spec {n : ℕ} (t : BinMeasureTree (EuclideanSpace ℝ (Fin n)))
    (ts : List (BinMeasureTree (EuclideanSpace ℝ (Fin n))))
    (ht : t.Valid) (hts : ∀ s ∈ ts, s.Valid) :
    let F := ts.foldl BinMeasureTree.node t
    F.Valid ∧
      F.rootMeasure = t.rootMeasure + (ts.map rootMeasure).sum ∧
      (∀ u ∈ t.nodeMeasures, u ∈ F.nodeMeasures) ∧
      (∀ s ∈ ts, ∀ u ∈ s.nodeMeasures, u ∈ F.nodeMeasures) := by
  induction ts generalizing t with
  | nil =>
    simp [ht]
  | cons a rest ih =>
    have ha : a.Valid := hts a List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.Valid := fun s hs => hts s (List.mem_cons_of_mem a hs)
    obtain ⟨hv, hrm, hmem_t, hmem_rest⟩ := ih (.node t a) ⟨ht, ha⟩ hrest
    refine ⟨hv, ?_, ?_, ?_⟩
    · simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [hrm]
      dsimp [rootMeasure]
      rw [add_assoc]
    · intro u hu
      exact hmem_t u (List.mem_cons_of_mem _ (List.mem_append_left _ hu))
    · intro s hs u hu
      rcases List.mem_cons.mp hs with rfl | hs_rest
      · exact hmem_t u (List.mem_cons_of_mem _ (List.mem_append_right _ hu))
      · exact hmem_rest s hs_rest u hu

open Classical in
/-- **Exact-Constant Binarization of Finite Laminar Subtrees:**
Given any nonzero finite Borel measure `r` on `EuclideanSpace ℝ (Fin n)` with integrable `‖y‖ ^ 2`
and any finite laminar family `𝒲` of nonzero submeasures `ν ≤ r`, there exists a `Valid`
`BinMeasureTree` `T` of root `T.rootMeasure = r` whose vertex measures `T.nodeMeasures` contain
every `ν ∈ 𝒲`. -/
theorem binarize_laminar_finset {n : ℕ}
    (r : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure r] (hr_ne : r ≠ 0)
    (hr₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) r)
    (𝒲 : Finset (Measure (EuclideanSpace ℝ (Fin n))))
    (hsub : ∀ ν ∈ 𝒲, ν ≠ 0 ∧ ν ≤ r)
    (hlam : ∀ ν₁ ∈ 𝒲, ∀ ν₂ ∈ 𝒲, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) :
    ∃ T : BinMeasureTree (EuclideanSpace ℝ (Fin n)),
      T.Valid ∧ T.rootMeasure = r ∧ ∀ ν ∈ 𝒲, ν ∈ T.nodeMeasures := by
  suffices ∀ k : ℕ,
      ∀ (r₀ : Measure (EuclideanSpace ℝ (Fin n))), IsFiniteMeasure r₀ → r₀ ≠ 0 →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) r₀ →
      ∀ (S : Finset (Measure (EuclideanSpace ℝ (Fin n)))),
        S.card = k →
        (∀ ν ∈ S, ν ≠ 0 ∧ ν ≤ r₀ ∧ ν ≠ r₀) →
        (∀ ν₁ ∈ S, ∀ ν₂ ∈ S, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) →
        ∃ T : BinMeasureTree (EuclideanSpace ℝ (Fin n)),
          T.Valid ∧ T.rootMeasure = r₀ ∧ ∀ ν ∈ S, ν ∈ T.nodeMeasures by
    let S := 𝒲.erase r
    obtain ⟨T, hv, hrm, hmemS⟩ := this S.card r ‹_› hr_ne hr₂ S rfl
      (fun ν hν =>
        let ⟨hne_r, hνW⟩ := Finset.mem_erase.mp hν
        ⟨(hsub ν hνW).1, (hsub ν hνW).2, hne_r⟩)
      (fun ν₁ h₁ ν₂ h₂ =>
        hlam ν₁ (Finset.mem_of_mem_erase h₁) ν₂ (Finset.mem_of_mem_erase h₂))
    refine ⟨T, hv, hrm, fun ν hν => ?_⟩
    rcases eq_or_ne ν r with rfl | hne
    · rw [← hrm]; exact rootMeasure_mem_nodeMeasures T
    · exact hmemS ν (Finset.mem_erase.mpr ⟨hne, hν⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r₀ hfin₀ hr₀_ne hr₀₂ S hcard hS_sub hS_lam
    have : IsFiniteMeasure r₀ := hfin₀
    rcases S.eq_empty_or_nonempty with rfl | hS_ne
    · exact ⟨.leaf r₀, ⟨hfin₀, hr₀_ne, hr₀₂⟩, rfl, by simp⟩
    · let M := S.filter (fun ν => ∀ ν' ∈ S, ν ≤ ν' → ν' = ν)
      obtain ⟨x₀, hx₀S⟩ := hS_ne
      obtain ⟨m₀, hm₀S, _, hm₀_max⟩ := finset_exists_le_maximal S hx₀S
      have hM_ne : M.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨hm₀S, hm₀_max⟩⟩
      have hM_incomp : ∀ c₁ ∈ M, ∀ c₂ ∈ M, c₁ ≠ c₂ → ¬(c₁ ≤ c₂) ∧ ¬(c₂ ≤ c₁) := by
        intro c₁ hc₁ c₂ hc₂ hne
        rcases Finset.mem_filter.mp hc₁ with ⟨hc₁S, hmax₁⟩
        rcases Finset.mem_filter.mp hc₂ with ⟨hc₂S, hmax₂⟩
        exact ⟨fun h => hne (hmax₁ c₂ hc₂S h).symm, fun h => hne (hmax₂ c₁ hc₁S h)⟩
      have hchild : ∀ c : M, ∃ Tc : BinMeasureTree (EuclideanSpace ℝ (Fin n)),
          Tc.Valid ∧ Tc.rootMeasure = c.1 ∧
            ∀ ν ∈ S.filter (fun ν => ν ≤ c.1), ν ∈ Tc.nodeMeasures := by
        intro ⟨c, hcM⟩
        have hcS : c ∈ S := (Finset.mem_filter.mp hcM).1
        obtain ⟨hc_ne, hc_le, _⟩ := hS_sub c hcS
        have hfin_c : IsFiniteMeasure c :=
          ⟨(hc_le univ).trans_lt (measure_lt_top r₀ univ)⟩
        have hc₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) c :=
          hr₀₂.mono_measure hc_le
        let Sc := S.filter (fun ν => ν ≤ c ∧ ν ≠ c)
        have hSc_ssub : Sc ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ S, fun heq => ?_⟩
          have hc_mem : c ∈ Sc := heq ▸ hcS
          exact (Finset.mem_filter.mp hc_mem).2.2 rfl
        have hSc_card : Sc.card < k := hcard ▸ Finset.card_lt_card hSc_ssub
        obtain ⟨Tc, hv_c, hrm_c, hmem_c⟩ := ih Sc.card hSc_card c hfin_c hc_ne hc₂ Sc rfl
          (fun ν hν => by
            rcases Finset.mem_filter.mp hν with ⟨hνS, hle, hne⟩
            exact ⟨(hS_sub ν hνS).1, hle, hne⟩)
          (fun ν₁ h₁ ν₂ h₂ =>
            hS_lam ν₁ (Finset.mem_filter.mp h₁).1 ν₂ (Finset.mem_filter.mp h₂).1)
        refine ⟨Tc, hv_c, hrm_c, fun ν hν => ?_⟩
        rcases Finset.mem_filter.mp hν with ⟨hνS, hle⟩
        rcases eq_or_ne ν c with rfl | hne
        · rw [← hrm_c]; exact rootMeasure_mem_nodeMeasures Tc
        · exact hmem_c ν (Finset.mem_filter.mpr ⟨hνS, hle, hne⟩)
      choose Tc hTc_valid hTc_root hTc_mem using hchild
      let mList : List M := M.attach.toList
      have hmList_ne : mList ≠ [] := by
        intro hemp
        obtain ⟨c, hcM⟩ := hM_ne
        have : (⟨c, hcM⟩ : M) ∈ mList := Finset.mem_toList.mpr (Finset.mem_attach _ _)
        rw [hemp] at this
        exact List.not_mem_nil this
      obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hmList_ne
      let F_M := (tl.map Tc).foldl BinMeasureTree.node (Tc hd)
      have hFM_spec := foldl_node_spec (Tc hd) (tl.map Tc) (hTc_valid hd)
        (by intro s hs; rcases List.mem_map.mp hs with ⟨x, _, rfl⟩; exact hTc_valid x)
      obtain ⟨hFM_valid, hFM_root_raw, hFM_hd, hFM_tl⟩ := hFM_spec
      have hFM_sum : F_M.rootMeasure = ∑ c ∈ M, c := by
        have hlist_sum : (Tc hd).rootMeasure + ((tl.map Tc).map rootMeasure).sum =
            ((mList.map Tc).map rootMeasure).sum := by
          rw [hcons]; simp
        rw [hFM_root_raw, hlist_sum]
        have hmap_eq : (mList.map Tc).map rootMeasure = mList.map Subtype.val := by
          rw [List.map_map]
          refine List.map_congr_left fun x _ => hTc_root x
        rw [hmap_eq]
        dsimp [mList]
        rw [Finset.sum_map_toList M.attach Subtype.val]
        exact Finset.sum_attach M id
      have hsum_le : (∑ c ∈ M, c) ≤ r₀ :=
        sum_mutuallySingular_measure_le
          (fun c hc => (hS_sub c (Finset.mem_filter.mp hc).1).2.1)
          (fun c₁ hc₁ c₂ hc₂ hne =>
            let hinc := hM_incomp c₁ hc₁ c₂ hc₂ hne
            hS_lam c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hinc.1 hinc.2)
      have hFM_mem_all : ∀ ν ∈ S, ν ∈ F_M.nodeMeasures := by
        intro ν hνS
        obtain ⟨c, hcS, hle, hmax⟩ := finset_exists_le_maximal S hνS
        have hcM : c ∈ M := Finset.mem_filter.mpr ⟨hcS, hmax⟩
        have hc_in_list : (⟨c, hcM⟩ : M) ∈ mList :=
          Finset.mem_toList.mpr (Finset.mem_attach _ _)
        rw [hcons] at hc_in_list
        have hν_in_Tc : ν ∈ (Tc ⟨c, hcM⟩).nodeMeasures :=
          hTc_mem ⟨c, hcM⟩ ν (Finset.mem_filter.mpr ⟨hνS, hle⟩)
        rcases List.mem_cons.mp hc_in_list with heq | htl
        · rw [heq] at hν_in_Tc
          exact hFM_hd ν hν_in_Tc
        · exact hFM_tl (Tc ⟨c, hcM⟩) (List.mem_map_of_mem htl) ν hν_in_Tc
      let μ_sum := ∑ c ∈ M, c
      have : IsFiniteMeasure μ_sum := ⟨(hsum_le univ).trans_lt (measure_lt_top r₀ univ)⟩
      let rem := r₀ - μ_sum
      have hrem_add : μ_sum + rem = r₀ := by
        rw [add_comm]; exact Measure.sub_add_cancel_of_le hsum_le
      rcases eq_or_ne rem 0 with hrem0 | hrem_ne
      · rw [hrem0, add_zero] at hrem_add
        exact ⟨F_M, hFM_valid, hFM_sum.trans hrem_add, hFM_mem_all⟩
      · have hrem_le : rem ≤ r₀ := by
          rw [← hrem_add]; exact Measure.le_add_left le_rfl
        have hfin_rem : IsFiniteMeasure rem :=
          ⟨(hrem_le univ).trans_lt (measure_lt_top r₀ univ)⟩
        have hrem₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) rem :=
          hr₀₂.mono_measure hrem_le
        refine ⟨.node F_M (.leaf rem), ⟨hFM_valid, ⟨hfin_rem, hrem_ne, hrem₂⟩⟩, ?_, ?_⟩
        · dsimp [rootMeasure]; rw [hFM_sum]; exact hrem_add
        · intro ν hνS
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (hFM_mem_all ν hνS))

end BinMeasureTree

/-! ### Stopping Frontiers & Post-Stopping Parallel-Axis Conservation (`Lemma 5.1(1)`, eq. (5.1)) -/

namespace BinMomentTree

/-- Stopped frontier `stoppedFrontier stop T`: the antichain of nodes where `stop` earliest fires
along root-to-leaf paths in `T` (omitting paths where `stop` never fires). -/
def stoppedFrontier {E : Type*} (stop : BinMomentTree E → Bool) :
    BinMomentTree E → List (BinMomentTree E)
  | .leaf m c V => if stop (.leaf m c V) then [.leaf m c V] else []
  | .node L R =>
      if stop (.node L R) then [.node L R]
      else stoppedFrontier stop L ++ stoppedFrontier stop R

/-- Full stopping cut `fullFrontier stop T` (`τ ∧ K_max`): stops where `stop` earliest fires,
and retains unstopped leaves so every root-to-leaf path is accounted for. -/
def fullFrontier {E : Type*} (stop : BinMomentTree E → Bool) :
    BinMomentTree E → List (BinMomentTree E)
  | .leaf m c V => [.leaf m c V]
  | .node L R =>
      if stop (.node L R) then [.node L R]
      else fullFrontier stop L ++ fullFrontier stop R

/-- Upper prefix `unstoppedNodes stop T`: all nodes strictly before `stoppedFrontier stop T`. -/
def unstoppedNodes {E : Type*} (stop : BinMomentTree E → Bool) :
    BinMomentTree E → List (BinMomentTree E)
  | .leaf m c V => if stop (.leaf m c V) then [] else [.leaf m c V]
  | .node L R =>
      if stop (.node L R) then []
      else (.node L R) :: (unstoppedNodes stop L ++ unstoppedNodes stop R)

theorem stoppedFrontier_eq_filter_fullFrontier {E : Type*}
    (stop : BinMomentTree E → Bool) (T : BinMomentTree E) :
    stoppedFrontier stop T = (fullFrontier stop T).filter stop := by
  induction T with
  | leaf m c V =>
    dsimp [stoppedFrontier, fullFrontier]
    cases h : stop (.leaf m c V) <;> simp [h]
  | node L R ihL ihR =>
    dsimp [stoppedFrontier, fullFrontier]
    split_ifs with h
    · simp [h]
    · rw [List.filter_append, ihL, ihR]

theorem sizeOf_mem_fullFrontier_le {E : Type*} (stop : BinMomentTree E → Bool)
    (T : BinMomentTree E) {u : BinMomentTree E} (hu : u ∈ fullFrontier stop T) :
    sizeOf u ≤ sizeOf T := by
  induction T with
  | leaf m c V =>
    dsimp [fullFrontier] at hu
    simp only [List.mem_singleton] at hu; subst hu; exact le_rfl
  | node L R ihL ihR =>
    dsimp [fullFrontier] at hu
    split_ifs at hu
    · simp only [List.mem_singleton] at hu; subst hu; exact le_rfl
    · rcases List.mem_append.mp hu with huL | huR
      · have := ihL huL; simp only [node.sizeOf_spec]; omega
      · have := ihR huR; simp only [node.sizeOf_spec]; omega

theorem mem_fullFrontier_mem_allNodes {E : Type*} (stop : BinMomentTree E → Bool)
    (T : BinMomentTree E) {u : BinMomentTree E} (hu : u ∈ fullFrontier stop T) :
    u ∈ T.allNodes := by
  induction T with
  | leaf m c V =>
    dsimp [fullFrontier] at hu
    simp only [List.mem_singleton] at hu; subst hu; simp [allNodes]
  | node L R ihL ihR =>
    dsimp [fullFrontier] at hu
    split_ifs at hu
    · simp only [List.mem_singleton] at hu; subst hu; exact self_mem_allNodes _
    · rcases List.mem_append.mp hu with huL | huR
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihL huL))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihR huR))

theorem mem_unstoppedNodes_mem_allNodes {E : Type*} (stop : BinMomentTree E → Bool)
    (T : BinMomentTree E) {u : BinMomentTree E} (hu : u ∈ unstoppedNodes stop T) :
    u ∈ T.allNodes := by
  induction T with
  | leaf m c V =>
    dsimp [unstoppedNodes] at hu
    split_ifs at hu
    · exact False.elim (List.not_mem_nil hu)
    · simp only [List.mem_singleton] at hu; subst hu; simp [allNodes]
  | node L R ihL ihR =>
    dsimp [unstoppedNodes] at hu
    split_ifs at hu
    · exact False.elim (List.not_mem_nil hu)
    · simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | huL | huR
      · exact self_mem_allNodes _
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihL huL))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihR huR))

theorem fullFrontier_valid {E : Type*} (stop : BinMomentTree E → Bool)
    {T : BinMomentTree E} (hT : T.Valid) :
    ∀ u ∈ fullFrontier stop T, u.Valid :=
  fun u hu => allNodes_valid hT u (mem_fullFrontier_mem_allNodes stop T hu)

theorem stoppedFrontier_valid {E : Type*} (stop : BinMomentTree E → Bool)
    {T : BinMomentTree E} (hT : T.Valid) :
    ∀ u ∈ stoppedFrontier stop T, u.Valid := by
  rw [stoppedFrontier_eq_filter_fullFrontier]
  exact fun u hu => fullFrontier_valid stop hT u (List.mem_of_mem_filter hu)

theorem fullFrontier_mass_sum {E : Type*} (stop : BinMomentTree E → Bool) (T : BinMomentTree E) :
    ((fullFrontier stop T).map mass).sum = T.mass := by
  induction T with
  | leaf m c V =>
    simp [fullFrontier, mass]
  | node L R ihL ihR =>
    dsimp [fullFrontier]
    split_ifs
    · simp
    · simp [List.map_append, List.sum_append, ihL, ihR, mass]

theorem list_map_filter_sum_le {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : 0 ≤ f a := hf a List.mem_cons_self
    have hrest := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; linarith
    · linarith

theorem list_map_filter_add_not_sum {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp <;> linarith

theorem stoppedFrontier_mass_le {E : Type*} (stop : BinMomentTree E → Bool)
    {T : BinMomentTree E} (hT : T.Valid) :
    ((stoppedFrontier stop T).map mass).sum ≤ T.mass := by
  rw [stoppedFrontier_eq_filter_fullFrontier, ← fullFrontier_mass_sum stop T]
  exact list_map_filter_sum_le _ _ _ fun u hu => (mass_pos (fullFrontier_valid stop hT u hu)).le

/-- Every node in `T.allNodes` lies either in `unstoppedNodes stop T` or inside `u.allNodes`
for some stopped frontier node `u ∈ stoppedFrontier stop T`. -/
theorem allNodes_mem_unstopped_or_stoppedFrontier {E : Type*}
    (stop : BinMomentTree E → Bool) (T : BinMomentTree E) :
    ∀ v ∈ T.allNodes,
      v ∈ unstoppedNodes stop T ∨ ∃ u ∈ stoppedFrontier stop T, v ∈ u.allNodes := by
  induction T with
  | leaf m c V =>
    intro v hv
    simp only [allNodes, List.mem_singleton] at hv
    subst hv
    dsimp [unstoppedNodes, stoppedFrontier]
    split_ifs with h
    · right; exact ⟨.leaf m c V, List.mem_singleton_self _, self_mem_allNodes _⟩
    · left; exact List.mem_singleton_self _
  | node L R ihL ihR =>
    intro v hv
    dsimp [unstoppedNodes, stoppedFrontier]
    split_ifs with h
    · right; exact ⟨.node L R, List.mem_singleton_self _, hv⟩
    · simp only [allNodes, List.mem_cons, List.mem_append] at hv
      rcases hv with rfl | hvL | hvR
      · left; exact List.mem_cons_self
      · rcases ihL v hvL with h1 | ⟨u, hu, hvu⟩
        · left; exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
        · right; exact ⟨u, List.mem_append_left _ hu, hvu⟩
      · rcases ihR v hvR with h1 | ⟨u, hu, hvu⟩
        · left; exact List.mem_cons_of_mem _ (List.mem_append_right _ h1)
        · right; exact ⟨u, List.mem_append_right _ hu, hvu⟩

theorem unstoppedNodes_stop_false {E : Type*} (stop : BinMomentTree E → Bool)
    (T : BinMomentTree E) :
    ∀ v ∈ unstoppedNodes stop T, stop v = false := by
  induction T with
  | leaf m c V =>
    intro v hv
    dsimp [unstoppedNodes] at hv
    split_ifs at hv with h
    · exact False.elim (List.not_mem_nil hv)
    · simp only [List.mem_singleton] at hv; subst hv; simpa using h
  | node L R ihL ihR =>
    intro v hv
    dsimp [unstoppedNodes] at hv
    split_ifs at hv with h
    · exact False.elim (List.not_mem_nil hv)
    · simp only [List.mem_cons, List.mem_append] at hv
      rcases hv with rfl | hvL | hvR
      · simpa using h
      · exact ihL v hvL
      · exact ihR v hvR

section ParallelAxisAndBregman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Post-Stopping Shifted Parallel-Axis Conservation (`Lemma 5.1(1)` Core):**
Around any reference vector `x: E`, `fullFrontier stop T` conserves
`∑ u, m_u * (V_u + ‖c_u - x‖ ^ 2) = m_T * (V_T + ‖c_T - x‖ ^ 2)` identically. -/
theorem fullFrontier_parallel_axis_shift (stop : BinMomentTree E → Bool)
    {T : BinMomentTree E} (hT : T.Valid) (x : E) :
    ((fullFrontier stop T).map (fun u => u.mass * (u.variance + ‖u.barycenter - x‖ ^ 2))).sum =
      T.mass * (T.variance + ‖T.barycenter - x‖ ^ 2) := by
  induction T with
  | leaf m c V =>
    simp [fullFrontier, mass, barycenter, variance]
  | node L R ihL ihR =>
    dsimp [fullFrontier]
    split_ifs
    · simp
    · rw [List.map_append, List.sum_append, ihL hT.1, ihR hT.2,
        ← node_parallel_axis_shift hT x]

/-- **Exact Post-Stopping Parallel-Axis Conservation:**
For every `Valid` binary moment tree `T` and every stopping rule `stop`,
`∑ u ∈ fullFrontier stop T, m_u * (V_u + ‖c_u - c_T‖ ^ 2) = m_T * V_T`. -/
theorem fullFrontier_parallel_axis_eq (stop : BinMomentTree E → Bool)
    {T : BinMomentTree E} (hT : T.Valid) :
    ((fullFrontier stop T).map
        (fun u => u.mass * (u.variance + ‖u.barycenter - T.barycenter‖ ^ 2))).sum =
      T.mass * T.variance := by
  simpa using fullFrontier_parallel_axis_shift stop hT T.barycenter

/-- **Lemma 5.1(1) (Stopped Frontier Inequality & Leaf Equality):**
For every `Valid` binary moment tree `T` and stopping predicate `stop`,
`∑ u ∈ stoppedFrontier stop T, m_u * (V_u + ‖c_u - c_T‖ ^ 2) ≤ m_T * V_T`,
with exact equality whenever `stop` holds at every leaf of `T`. -/
theorem stoppedFrontier_parallel_axis_le (stop : BinMomentTree E → Bool)
    {T : BinMomentTree E} (hT : T.Valid) :
    ((stoppedFrontier stop T).map
        (fun u => u.mass * (u.variance + ‖u.barycenter - T.barycenter‖ ^ 2))).sum ≤
      T.mass * T.variance := by
  rw [stoppedFrontier_eq_filter_fullFrontier, ← fullFrontier_parallel_axis_eq stop hT]
  refine list_map_filter_sum_le _ _ _ fun u hu => ?_
  have hv := fullFrontier_valid stop hT u hu
  have hm := (mass_pos hv).le
  have hV := variance_nonneg hv
  positivity

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem stoppedFrontier_eq_fullFrontier_of_leaves (stop : BinMomentTree E → Bool)
    (T : BinMomentTree E)
    (hleaves : ∀ m c V, BinMomentTree.leaf m c V ∈ T.allNodes →
      stop (.leaf m c V) = true) :
    stoppedFrontier stop T = fullFrontier stop T := by
  induction T with
  | leaf m c V =>
    have h := hleaves m c V (self_mem_allNodes _)
    dsimp [stoppedFrontier, fullFrontier]
    rw [h]
    simp
  | node L R ihL ihR =>
    dsimp [stoppedFrontier, fullFrontier]
    split_ifs
    · rfl
    · rw [ihL (fun m c V h => hleaves m c V (List.mem_cons_of_mem _ (List.mem_append_left _ h))),
        ihR (fun m c V h => hleaves m c V (List.mem_cons_of_mem _ (List.mem_append_right _ h)))]

theorem stoppedFrontier_parallel_axis_eq_of_leaves (stop : BinMomentTree E → Bool)
    {T : BinMomentTree E} (hT : T.Valid)
    (hleaves : ∀ m c V, BinMomentTree.leaf m c V ∈ T.allNodes →
      stop (.leaf m c V) = true) :
    ((stoppedFrontier stop T).map
        (fun u => u.mass * (u.variance + ‖u.barycenter - T.barycenter‖ ^ 2))).sum =
      T.mass * T.variance := by
  rw [stoppedFrontier_eq_fullFrontier_of_leaves stop T hleaves]
  exact fullFrontier_parallel_axis_eq stop hT

end ParallelAxisAndBregman

end BinMomentTree

/-! ### Bregman Lyapunov Potential & Multi-Epoch Sum Bound (`Lemma 5.1(2)`, eqs. (5.2)–(5.6)) -/

section BregmanLyapunov

/-- Concave Bregman potential `Φ(z) = 1 - exp(-lam * z)` (`Lemma 5.1(2)`). -/
noncomputable def bregmanPotential (lam z : ℝ) : ℝ :=
  1 - Real.exp (-lam * z)

/-- Convex Bregman remainder `ψ(u) = exp(-u) - 1 + u ≥ 0` (`eq. (5.3)`). -/
noncomputable def bregmanPsi (u : ℝ) : ℝ :=
  Real.exp (-u) - 1 + u

/-- Sharp single-epoch Bregman constant
`c_sharp lam δ = min (lam * δ) (exp (lam * δ) - 1 - lam * δ)` (`eq. (5.2)`). -/
noncomputable def c_sharp (lam δ : ℝ) : ℝ :=
  min (lam * δ) (Real.exp (lam * δ) - 1 - lam * δ)

theorem bregmanPsi_nonneg (u : ℝ) : 0 ≤ bregmanPsi u := by
  unfold bregmanPsi
  linarith [Real.add_one_le_exp (-u)]

theorem bregmanPotential_nonneg {lam z : ℝ} (hlam : 0 ≤ lam) (hz : 0 ≤ z) :
    0 ≤ bregmanPotential lam z := by
  unfold bregmanPotential
  have hle : -lam * z ≤ 0 := by nlinarith
  linarith [Real.exp_le_one_iff.mpr hle]

theorem bregmanPotential_lt_one (lam z : ℝ) : bregmanPotential lam z < 1 := by
  unfold bregmanPotential
  linarith [Real.exp_pos (-lam * z)]

/-- Positivity `c_sharp lam δ > 0` for all `lam > 0, δ > 0` (`Lemma 5.1(2)`). -/
theorem c_sharp_pos {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    0 < c_sharp lam δ := by
  unfold c_sharp
  set x := lam * δ
  have hx : 0 < x := mul_pos hlam hδ
  refine lt_min hx ?_
  have hsum := Real.sum_le_exp_of_nonneg hx.le 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  nlinarith [sq_pos_of_pos hx]

/-- Monotonicity of `bregmanPsi` on `(-∞, 0]`: if `u ≤ -x ≤ 0`, then
`exp x - 1 - x ≤ bregmanPsi u`. -/
theorem bregmanPsi_ge_of_le_neg {u x : ℝ} (hx : 0 ≤ x) (hu : u ≤ -x) :
    Real.exp x - 1 - x ≤ bregmanPsi u := by
  unfold bregmanPsi
  set t := -u
  have hxt : 0 ≤ t - x := by dsimp [t]; linarith
  have hexp_tx : 1 + (t - x) ≤ Real.exp (t - x) := by
    linarith [Real.add_one_le_exp (t - x)]
  have hexp_x : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hexp_t : Real.exp t = Real.exp x * Real.exp (t - x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod : Real.exp x + (t - x) ≤ Real.exp x * (1 + (t - x)) := by nlinarith
  have hprod2 : Real.exp x * (1 + (t - x)) ≤ Real.exp x * Real.exp (t - x) :=
    mul_le_mul_of_nonneg_left hexp_tx (Real.exp_nonneg x)
  dsimp [t] at hexp_t hprod
  linarith

/-- Pointwise Bregman Taylor identity:
`Φ(z) - Φ(x) + lam * exp(-lam * z) * (x - z) = exp(-lam * z) * ψ(lam * (x - z))`. -/
theorem bregman_pointwise_identity (lam z x : ℝ) :
    bregmanPotential lam z - bregmanPotential lam x +
        lam * Real.exp (-lam * z) * (x - z) =
      Real.exp (-lam * z) * bregmanPsi (lam * (x - z)) := by
  unfold bregmanPotential bregmanPsi
  have hexp : Real.exp (-lam * z) * Real.exp (-(lam * (x - z))) = Real.exp (-lam * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (1 - Real.exp (-lam * z)) - (1 - Real.exp (-lam * x)) +
        lam * Real.exp (-lam * z) * (x - z)
        = Real.exp (-lam * x) - Real.exp (-lam * z) +
            Real.exp (-lam * z) * (lam * (x - z)) := by ring
    _ = Real.exp (-lam * z) * Real.exp (-(lam * (x - z))) - Real.exp (-lam * z) +
            Real.exp (-lam * z) * (lam * (x - z)) := by rw [hexp]
    _ = Real.exp (-lam * z) * (Real.exp (-(lam * (x - z))) - 1 + lam * (x - z)) := by ring

/-- Pointwise combined drop/drift trigger lower bound: whenever `x ≤ z - δ` or `δ ≤ M`
(`M ≥ 0`), `lam * M + ψ(lam * (x - z)) ≥ c_sharp lam δ`. -/
theorem bregman_pointwise_trigger_le {lam δ z x M : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hM : 0 ≤ M)
    (htrig : x ≤ z - δ ∨ δ ≤ M) :
    c_sharp lam δ ≤ lam * M + bregmanPsi (lam * (x - z)) := by
  rcases htrig with hdrop | hdrift
  · have h1 : c_sharp lam δ ≤ Real.exp (lam * δ) - 1 - lam * δ := min_le_right _ _
    have h2 : Real.exp (lam * δ) - 1 - lam * δ ≤ bregmanPsi (lam * (x - z)) :=
      bregmanPsi_ge_of_le_neg (mul_pos hlam hδ).le (by nlinarith)
    have h3 : 0 ≤ lam * M := mul_nonneg hlam.le hM
    linarith
  · have h1 : c_sharp lam δ ≤ lam * δ := min_le_left _ _
    have h2 : lam * δ ≤ lam * M := mul_le_mul_of_nonneg_left hdrift hlam.le
    have h3 : 0 ≤ bregmanPsi (lam * (x - z)) := bregmanPsi_nonneg _
    linarith

theorem list_const_mul_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, f x * c ≤ g x) :
    c * (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hrest := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    linarith

/-- Abstract frontier Bregman identity & inequality (`Lemma 5.1(2)`, eqs. (5.2)–(5.3))
for any list `F: List (BinMomentTree E)` obeying mass conservation and parallel-axis
conservation relative to `(m₀, c₀, V₀)`. -/
theorem bregman_frontier_conservation_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam α δ m₀ V₀ : ℝ} {c₀ : E}
    (hlam : 0 < lam) (hα : 0 < α) (hδ : 0 < δ)
    (F : List (BinMomentTree E))
    (hF_valid : ∀ u ∈ F, u.Valid)
    (hm_sum : (F.map BinMomentTree.mass).sum = m₀)
    (hpa_sum : (F.map (fun u => u.mass * (u.variance + ‖u.barycenter - c₀‖ ^ 2))).sum = m₀ * V₀)
    (event : BinMomentTree E → Bool)
    (hevent_trig : ∀ u ∈ F, event u = true →
      α * u.variance ≤ α * V₀ - δ ∨ δ ≤ α * ‖u.barycenter - c₀‖ ^ 2) :
    let Z₀ := α * V₀
    m₀ * bregmanPotential lam Z₀ -
        (F.map (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum =
      Real.exp (-lam * Z₀) *
        (F.map (fun u => u.mass *
          (lam * (α * ‖u.barycenter - c₀‖ ^ 2) +
            bregmanPsi (lam * (α * u.variance - Z₀))))).sum ∧
    c_sharp lam δ * Real.exp (-lam * Z₀) *
        ((F.filter event).map BinMomentTree.mass).sum ≤
      m₀ * bregmanPotential lam Z₀ -
        (F.map (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum := by
  intro Z₀
  have hlin_sum :
      (F.map (fun u => u.mass * (α * u.variance - Z₀ + α * ‖u.barycenter - c₀‖ ^ 2))).sum = 0 := by
    have hsplit : ∀ l : List (BinMomentTree E),
        (l.map (fun u => u.mass * (α * u.variance - Z₀ + α * ‖u.barycenter - c₀‖ ^ 2))).sum =
          α * (l.map (fun u => u.mass * (u.variance + ‖u.barycenter - c₀‖ ^ 2))).sum -
            Z₀ * (l.map BinMomentTree.mass).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    rw [hsplit F, hpa_sum, hm_sum]
    dsimp [Z₀]
    ring
  have hid_list : ∀ l : List (BinMomentTree E),
      (l.map BinMomentTree.mass).sum * bregmanPotential lam Z₀ -
        (l.map (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum +
        lam * Real.exp (-lam * Z₀) *
          (l.map (fun u => u.mass * (α * u.variance - Z₀ + α * ‖u.barycenter - c₀‖ ^ 2))).sum =
      Real.exp (-lam * Z₀) *
        (l.map (fun u => u.mass *
          (lam * (α * ‖u.barycenter - c₀‖ ^ 2) +
            bregmanPsi (lam * (α * u.variance - Z₀))))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hpw := bregman_pointwise_identity lam Z₀ (α * u.variance)
      linear_combination ih + u.mass * hpw
  have hid : m₀ * bregmanPotential lam Z₀ -
      (F.map (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum =
      Real.exp (-lam * Z₀) *
        (F.map (fun u => u.mass *
          (lam * (α * ‖u.barycenter - c₀‖ ^ 2) +
            bregmanPsi (lam * (α * u.variance - Z₀))))).sum := by
    have h := hid_list F
    rw [hm_sum, hlin_sum, mul_zero, add_zero] at h
    exact h
  refine ⟨hid, ?_⟩
  rw [hid]
  have hfilter_le :
      c_sharp lam δ * ((F.filter event).map BinMomentTree.mass).sum ≤
        ((F.filter event).map (fun u => u.mass *
          (lam * (α * ‖u.barycenter - c₀‖ ^ 2) +
            bregmanPsi (lam * (α * u.variance - Z₀))))).sum := by
    refine list_const_mul_map_sum_le (F.filter event) BinMomentTree.mass _ (c_sharp lam δ) ?_
    intro u hu
    have huF : u ∈ F := List.mem_of_mem_filter hu
    have hev : event u = true := List.of_mem_filter hu
    have hm_u : 0 ≤ u.mass := (BinMomentTree.mass_pos (hF_valid u huF)).le
    have htrig := bregman_pointwise_trigger_le hlam hδ (by positivity) (hevent_trig u huF hev)
    exact mul_le_mul_of_nonneg_left htrig hm_u
  have hfull_ge :
      ((F.filter event).map (fun u => u.mass *
          (lam * (α * ‖u.barycenter - c₀‖ ^ 2) +
            bregmanPsi (lam * (α * u.variance - Z₀))))).sum ≤
        (F.map (fun u => u.mass *
          (lam * (α * ‖u.barycenter - c₀‖ ^ 2) +
            bregmanPsi (lam * (α * u.variance - Z₀))))).sum := by
    refine BinMomentTree.list_map_filter_sum_le F event _ fun u hu => ?_
    have hm_u := (BinMomentTree.mass_pos (hF_valid u hu)).le
    have hpsi := bregmanPsi_nonneg (lam * (α * u.variance - Z₀))
    positivity
  calc
    c_sharp lam δ * Real.exp (-lam * Z₀) *
        ((F.filter event).map BinMomentTree.mass).sum
        = Real.exp (-lam * Z₀) *
            (c_sharp lam δ * ((F.filter event).map BinMomentTree.mass).sum) := by ring
    _ ≤ Real.exp (-lam * Z₀) *
        (F.map (fun u => u.mass *
          (lam * (α * ‖u.barycenter - c₀‖ ^ 2) +
            bregmanPsi (lam * (α * u.variance - Z₀))))).sum :=
      mul_le_mul_of_nonneg_left (hfilter_le.trans hfull_ge) (Real.exp_nonneg _)

/-- **Single-Epoch Bregman Drop Inequality:**
For any `Valid` binary moment tree `T`, stopping rule `stop`, and event `event` on
`F = fullFrontier stop T` implying `Z_u ≤ Z_T - δ ∨ δ ≤ α * ‖c_u - c_T‖ ^ 2`,
`m_T * Φ(Z_T) - ∑ u ∈ F, m_u * Φ(Z_u) ≥ c_sharp lam δ * exp(-lam * Z_T) * ∑_{u ∈ F, event u} m_u`. -/
theorem bregman_single_epoch_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam α δ : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hδ : 0 < δ)
    {T : BinMomentTree E} (hT : T.Valid)
    (stop event : BinMomentTree E → Bool)
    (hevent_trig : ∀ u ∈ T.fullFrontier stop, event u = true →
      α * u.variance ≤ α * T.variance - δ ∨ δ ≤ α * ‖u.barycenter - T.barycenter‖ ^ 2) :
    c_sharp lam δ * Real.exp (-lam * (α * T.variance)) *
        (((T.fullFrontier stop).filter event).map BinMomentTree.mass).sum ≤
      T.mass * bregmanPotential lam (α * T.variance) -
        ((T.fullFrontier stop).map
          (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum :=
  (bregman_frontier_conservation_bound hlam hα hδ (T.fullFrontier stop)
    (BinMomentTree.fullFrontier_valid stop hT)
    (BinMomentTree.fullFrontier_mass_sum stop T)
    (BinMomentTree.fullFrontier_parallel_axis_eq stop hT) event hevent_trig).2

/-- Recursive multi-epoch root list `epochNodes active trig T`:
if `active T` holds, `T` is the current epoch root and subsequent epochs start at strict
descendants `u` where `trig T u` earliest fires while `active` remains true. -/
def epochNodes {E : Type*} (active : BinMomentTree E → Bool)
    (trig : BinMomentTree E → BinMomentTree E → Bool) :
    BinMomentTree E → List (BinMomentTree E)
  | .leaf m c V =>
      if !active (.leaf m c V) then [] else [.leaf m c V]
  | .node L R =>
      if !active (.node L R) then []
      else
        let s := fun u => !active u || trig (.node L R) u
        let F_next := (L.fullFrontier s ++ R.fullFrontier s).filter
          (fun u => active u && trig (.node L R) u)
        (.node L R) ::
          (F_next.attach.flatMap fun x => epochNodes active trig x.1)
termination_by T => sizeOf T
decreasing_by
  have hu_mem : x.1 ∈ L.fullFrontier s ++ R.fullFrontier s := List.mem_of_mem_filter x.2
  have hnode_sz : sizeOf (BinMomentTree.node L R) = 1 + sizeOf L + sizeOf R := rfl
  rcases List.mem_append.mp hu_mem with huL | huR
  · have := BinMomentTree.sizeOf_mem_fullFrontier_le s L huL
    omega
  · have := BinMomentTree.sizeOf_mem_fullFrontier_le s R huR
    omega

/-- Active nodes inside the single epoch rooted at `a` (before the next trigger or exit). -/
def intraEpochNodes {E : Type*} (active : BinMomentTree E → Bool)
    (trig : BinMomentTree E → BinMomentTree E → Bool) :
    BinMomentTree E → List (BinMomentTree E)
  | .leaf m c V => if active (.leaf m c V) then [.leaf m c V] else []
  | .node L R =>
      if !active (.node L R) then []
      else
        let s := fun u => !active u || trig (.node L R) u
        (.node L R) :: (L.unstoppedNodes s ++ R.unstoppedNodes s)

theorem intraEpochNodes_spec {E : Type*} (active : BinMomentTree E → Bool)
    (trig : BinMomentTree E → BinMomentTree E → Bool) (a : BinMomentTree E) :
    ∀ v ∈ intraEpochNodes active trig a,
      v ∈ a.allNodes ∧ active v = true ∧ (v ≠ a → trig a v = false) := by
  cases a with
  | leaf m c V =>
    intro v hv
    dsimp [intraEpochNodes] at hv
    split_ifs at hv with h
    · simp only [List.mem_singleton] at hv
      subst hv
      exact ⟨BinMomentTree.self_mem_allNodes _, h, fun hne => (hne rfl).elim⟩
    · exact False.elim (List.not_mem_nil hv)
  | node L R =>
    intro v hv
    dsimp [intraEpochNodes] at hv
    split_ifs at hv with h
    · exact False.elim (List.not_mem_nil hv)
    · have hact_root : active (.node L R) = true := by
        cases h0 : active (.node L R)
        · simp [h0] at h
        · rfl
      simp only [List.mem_cons, List.mem_append] at hv
      let s := fun u => !active u || trig (.node L R) u
      rcases hv with rfl | hvL | hvR
      · exact ⟨BinMomentTree.self_mem_allNodes _, hact_root, fun hne => (hne rfl).elim⟩
      · have hs0 := BinMomentTree.unstoppedNodes_stop_false s L v hvL
        simp only [s, Bool.or_eq_false_iff, Bool.not_eq_false'] at hs0
        have hv_all := BinMomentTree.mem_unstoppedNodes_mem_allNodes s L hvL
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hv_all), hs0.1, fun _ => hs0.2⟩
      · have hs0 := BinMomentTree.unstoppedNodes_stop_false s R v hvR
        simp only [s, Bool.or_eq_false_iff, Bool.not_eq_false'] at hs0
        have hv_all := BinMomentTree.mem_unstoppedNodes_mem_allNodes s R hvR
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hv_all), hs0.1, fun _ => hs0.2⟩

theorem allNodes_subset_of_mem_allNodes {E : Type*} {T u : BinMomentTree E}
    (hu : u ∈ T.allNodes) : ∀ v ∈ u.allNodes, v ∈ T.allNodes := by
  induction T with
  | leaf m c V =>
    simp only [BinMomentTree.allNodes, List.mem_singleton] at hu
    subst hu; exact fun _ h => h
  | node L R ihL ihR =>
    simp only [BinMomentTree.allNodes, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | huL | huR
    · exact fun _ h => h
    · exact fun v hv => List.mem_cons_of_mem _ (List.mem_append_left _ (ihL huL v hv))
    · exact fun v hv => List.mem_cons_of_mem _ (List.mem_append_right _ (ihR huR v hv))

/-- When `active` is upward-closed on subtrees (e.g. `1 ≤ u.mass` on `Valid` trees), every active
node of `T` belongs to `intraEpochNodes active trig a` for some `a ∈ epochNodes active trig T`. -/
theorem epochNodes_cover_active {E : Type*} (active : BinMomentTree E → Bool)
    (trig : BinMomentTree E → BinMomentTree E → Bool)
    (T : BinMomentTree E)
    (hact_mono : ∀ u ∈ T.allNodes, active u = false → ∀ v ∈ u.allNodes, active v = false) :
    ∀ v ∈ T.allNodes, active v = true →
      ∃ a ∈ epochNodes active trig T, v ∈ intraEpochNodes active trig a := by
  suffices ∀ k : ℕ, ∀ S : BinMomentTree E, sizeOf S ≤ k →
      (∀ u ∈ S.allNodes, active u = false → ∀ v ∈ u.allNodes, active v = false) →
      ∀ v ∈ S.allNodes, active v = true →
        ∃ a ∈ epochNodes active trig S, v ∈ intraEpochNodes active trig a by
    exact this (sizeOf T) T le_rfl hact_mono
  intro k
  induction k with
  | zero =>
    intro S hsz _ v _ _
    cases S <;> simp at hsz
  | succ k ih =>
    intro S hsz hmono v hvS hv_act
    by_cases hS_act : active S = true
    · cases S with
      | leaf m c V =>
        simp only [BinMomentTree.allNodes, List.mem_singleton] at hvS
        subst hvS
        refine ⟨.leaf m c V, ?_, ?_⟩
        · unfold epochNodes; simp [hS_act]
        · dsimp [intraEpochNodes]; simp [hS_act]
      | node L R =>
        let s := fun u => !active u || trig (.node L R) u
        have hepoch_head : BinMomentTree.node L R ∈ epochNodes active trig (.node L R) := by
          unfold epochNodes; simp [hS_act]
        simp only [BinMomentTree.allNodes, List.mem_cons, List.mem_append] at hvS
        rcases hvS with rfl | hvL | hvR
        · refine ⟨.node L R, hepoch_head, ?_⟩
          dsimp [intraEpochNodes]; simp [hS_act]
        · rcases BinMomentTree.allNodes_mem_unstopped_or_stoppedFrontier s L v hvL with hun | ⟨u, hu, hvu⟩
          · refine ⟨.node L R, hepoch_head, ?_⟩
            dsimp [intraEpochNodes]
            simp only [hS_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ hun)
          · rw [BinMomentTree.stoppedFrontier_eq_filter_fullFrontier] at hu
            have hu_full : u ∈ L.fullFrontier s := List.mem_of_mem_filter hu
            have hs_u : s u = true := List.of_mem_filter hu
            have hu_allS : u ∈ (BinMomentTree.node L R).allNodes :=
              List.mem_cons_of_mem _ (List.mem_append_left _
                (BinMomentTree.mem_fullFrontier_mem_allNodes s L hu_full))
            have hu_act : active u = true := by
              by_contra hnot
              simp only [Bool.not_eq_true] at hnot
              have hvf := hmono u hu_allS hnot v hvu
              rw [hv_act] at hvf
              exact Bool.false_ne_true hvf.symm
            have htrig_u : trig (.node L R) u = true := by
              simpa [s, hu_act] using hs_u
            have hu_sz : sizeOf u ≤ k := by
              have := BinMomentTree.sizeOf_mem_fullFrontier_le s L hu_full
              have : sizeOf (BinMomentTree.node L R) = 1 + sizeOf L + sizeOf R := rfl
              omega
            have hmono_u : ∀ w ∈ u.allNodes, active w = false → ∀ z ∈ w.allNodes, active z = false :=
              fun w hw => hmono w (allNodes_subset_of_mem_allNodes hu_allS w hw)
            obtain ⟨a, ha_u, hva⟩ := ih u hu_sz hmono_u v hvu hv_act
            refine ⟨a, ?_, hva⟩
            unfold epochNodes
            simp only [hS_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
              List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            right
            refine ⟨u, ?_, ha_u⟩
            exact List.mem_filter.mpr ⟨List.mem_append_left _ hu_full, by simp [hu_act, htrig_u]⟩
        · rcases BinMomentTree.allNodes_mem_unstopped_or_stoppedFrontier s R v hvR with hun | ⟨u, hu, hvu⟩
          · refine ⟨.node L R, hepoch_head, ?_⟩
            dsimp [intraEpochNodes]
            simp only [hS_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ hun)
          · rw [BinMomentTree.stoppedFrontier_eq_filter_fullFrontier] at hu
            have hu_full : u ∈ R.fullFrontier s := List.mem_of_mem_filter hu
            have hs_u : s u = true := List.of_mem_filter hu
            have hu_allS : u ∈ (BinMomentTree.node L R).allNodes :=
              List.mem_cons_of_mem _ (List.mem_append_right _
                (BinMomentTree.mem_fullFrontier_mem_allNodes s R hu_full))
            have hu_act : active u = true := by
              by_contra hnot
              simp only [Bool.not_eq_true] at hnot
              have hvf := hmono u hu_allS hnot v hvu
              rw [hv_act] at hvf
              exact Bool.false_ne_true hvf.symm
            have htrig_u : trig (.node L R) u = true := by
              simpa [s, hu_act] using hs_u
            have hu_sz : sizeOf u ≤ k := by
              have := BinMomentTree.sizeOf_mem_fullFrontier_le s R hu_full
              have : sizeOf (BinMomentTree.node L R) = 1 + sizeOf L + sizeOf R := rfl
              omega
            have hmono_u : ∀ w ∈ u.allNodes, active w = false → ∀ z ∈ w.allNodes, active z = false :=
              fun w hw => hmono w (allNodes_subset_of_mem_allNodes hu_allS w hw)
            obtain ⟨a, ha_u, hva⟩ := ih u hu_sz hmono_u v hvu hv_act
            refine ⟨a, ?_, hva⟩
            unfold epochNodes
            simp only [hS_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
              List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            right
            refine ⟨u, ?_, ha_u⟩
            exact List.mem_filter.mpr ⟨List.mem_append_right _ hu_full, by simp [hu_act, htrig_u]⟩
    · simp only [Bool.not_eq_true] at hS_act
      have hvf := hmono S (BinMomentTree.self_mem_allNodes S) hS_act v hvS
      rw [hv_act] at hvf
      exact False.elim (Bool.false_ne_true hvf.symm)

/-- Helper: bounding a sum over `l.attach.flatMap g` by a pointwise bound on `(g x).map f`. -/
theorem list_attach_flatMap_map_sum_le {α β : Type*} (l : List α)
    (g : {x // x ∈ l} → List β) (f : β → ℝ) (B : α → ℝ)
    (hB : ∀ x : {x // x ∈ l}, ((g x).map f).sum ≤ B x.1) :
    (((l.attach.flatMap g).map f).sum) ≤ (l.map B).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    have ha := hB ⟨a, List.mem_cons_self⟩
    have hmap_eq :
        ((rest.attach.map fun x => (⟨x.1, List.mem_cons_of_mem a x.2⟩ : {y // y ∈ a :: rest})).flatMap g) =
          rest.attach.flatMap (fun x => g ⟨x.1, List.mem_cons_of_mem a x.2⟩) := by
      rw [List.flatMap_map]
    rw [hmap_eq]
    have hrest := ih (fun x => g ⟨x.1, List.mem_cons_of_mem a x.2⟩)
      (fun x => hB ⟨x.1, List.mem_cons_of_mem a x.2⟩)
    linarith

theorem list_map_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := hf a List.mem_cons_self
    have hrest := ih fun x hx => hf x (List.mem_cons_of_mem a hx)
    linarith

theorem list_map_add_sum {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **Multi-Epoch Telescoping Bregman Bound:**
For any `lam > 0`, `α > 0`, `δ > 0`, and any epoch-trigger rule `(active, trig)` such that
every triggered active descendant `u` of an active node `a` satisfies either
`α * V_u ≤ α * V_a - δ` or `δ ≤ α * ‖c_u - c_a‖ ^ 2`, every `Valid` tree `T` obeys both
the sharp Lyapunov potential bound
`∑ a ∈ epochNodes T, m_a * exp(-lam * α * V_a) ≤ m_T + (1 / c_sharp lam δ) * m_T * Φ(α * V_T)`
and the uniform epoch sum bound
`∑ a ∈ epochNodes T, m_a * exp(-lam * α * V_a) ≤ (1 + 1 / c_sharp lam δ) * m_T`. -/
theorem bregman_epoch_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam α δ : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hδ : 0 < δ)
    (active : BinMomentTree E → Bool)
    (trig : BinMomentTree E → BinMomentTree E → Bool)
    {T : BinMomentTree E} (hT : T.Valid)
    (htrig_valid : ∀ a ∈ T.allNodes, active a = true →
      ∀ u ∈ a.allNodes, active u = true → trig a u = true →
        α * u.variance ≤ α * a.variance - δ ∨ δ ≤ α * ‖u.barycenter - a.barycenter‖ ^ 2) :
    (((epochNodes active trig T).map
        (fun a => a.mass * Real.exp (-lam * α * a.variance))).sum ≤
      T.mass + (1 / c_sharp lam δ) * T.mass * bregmanPotential lam (α * T.variance)) ∧
    (((epochNodes active trig T).map
        (fun a => a.mass * Real.exp (-lam * α * a.variance))).sum ≤
      (1 + 1 / c_sharp lam δ) * T.mass) := by
  have hc_pos : 0 < c_sharp lam δ := c_sharp_pos hlam hδ
  have hmain : ∀ k : ℕ, ∀ S : BinMomentTree E, sizeOf S ≤ k → S.Valid →
      (∀ a ∈ S.allNodes, active a = true →
        ∀ u ∈ a.allNodes, active u = true → trig a u = true →
          α * u.variance ≤ α * a.variance - δ ∨
            δ ≤ α * ‖u.barycenter - a.barycenter‖ ^ 2) →
      ((epochNodes active trig S).map
          (fun a => a.mass * Real.exp (-lam * α * a.variance))).sum ≤
        S.mass + (1 / c_sharp lam δ) * S.mass * bregmanPotential lam (α * S.variance) := by
    intro k
    induction k with
    | zero =>
      intro S hsz _ _
      cases S <;> simp at hsz
    | succ k ih =>
      intro S hsz hSv hStrig
      have hmS : 0 < S.mass := BinMomentTree.mass_pos hSv
      have hVS : 0 ≤ S.variance := BinMomentTree.variance_nonneg hSv
      have hphiS : 0 ≤ bregmanPotential lam (α * S.variance) :=
        bregmanPotential_nonneg hlam.le (mul_nonneg hα.le hVS)
      by_cases hS_act : active S = true
      · cases S with
        | leaf m c V =>
          unfold epochNodes
          simp only [hS_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_singleton,
            List.sum_singleton]
          have hexp_le : Real.exp (-lam * α * V) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have : 0 ≤ lam * α * V := mul_nonneg (mul_nonneg hlam.le hα.le) hSv.2
              linarith)
          have h1 : m * Real.exp (-lam * α * V) ≤ m := by nlinarith [hSv.1]
          have h2 : 0 ≤ (1 / c_sharp lam δ) * m * bregmanPotential lam (α * V) := by
            dsimp [BinMomentTree.mass, BinMomentTree.variance] at hmS hphiS
            positivity
          dsimp [BinMomentTree.mass, BinMomentTree.variance]
          linarith
        | node L R =>
          let root := BinMomentTree.node L R
          let s := fun u => !active u || trig root u
          let ev := fun u => active u && trig root u
          let F := L.fullFrontier s ++ R.fullFrontier s
          let F_next := F.filter ev
          let F_stop := F.filter (fun u => !ev u)
          have hF_all : ∀ u ∈ F, u ∈ root.allNodes := by
            intro u hu
            rcases List.mem_append.mp hu with huL | huR
            · exact List.mem_cons_of_mem _ (List.mem_append_left _
                (BinMomentTree.mem_fullFrontier_mem_allNodes s L huL))
            · exact List.mem_cons_of_mem _ (List.mem_append_right _
                (BinMomentTree.mem_fullFrontier_mem_allNodes s R huR))
          have hF_valid : ∀ u ∈ F, u.Valid := fun u hu =>
            BinMomentTree.allNodes_valid hSv u (hF_all u hu)
          have hF_mass : (F.map BinMomentTree.mass).sum = root.mass := by
            dsimp [F, root, BinMomentTree.mass]
            rw [List.map_append, List.sum_append,
              BinMomentTree.fullFrontier_mass_sum, BinMomentTree.fullFrontier_mass_sum]
          have hF_pa : (F.map (fun u =>
              u.mass * (u.variance + ‖u.barycenter - root.barycenter‖ ^ 2))).sum =
              root.mass * root.variance := by
            dsimp [F]
            rw [List.map_append, List.sum_append,
              BinMomentTree.fullFrontier_parallel_axis_shift s hSv.1 root.barycenter,
              BinMomentTree.fullFrontier_parallel_axis_shift s hSv.2 root.barycenter]
            have hsh := BinMomentTree.node_parallel_axis_shift hSv root.barycenter
            simpa [root] using hsh.symm
          have hev_trig : ∀ u ∈ F, ev u = true →
              α * u.variance ≤ α * root.variance - δ ∨
                δ ≤ α * ‖u.barycenter - root.barycenter‖ ^ 2 := by
            intro u hu hev_u
            simp only [ev, Bool.and_eq_true] at hev_u
            exact hStrig root (BinMomentTree.self_mem_allNodes root) hS_act
              u (hF_all u hu) hev_u.1 hev_u.2
          have hbreg := (bregman_frontier_conservation_bound hlam hα hδ F
            hF_valid hF_mass hF_pa ev hev_trig).2
          have hphi_sub :
              (F_next.map (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum ≤
                (F.map (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum := by
            refine BinMomentTree.list_map_filter_sum_le F ev _ fun u hu => ?_
            have hv_u := hF_valid u hu
            have hm_u := (BinMomentTree.mass_pos hv_u).le
            have hphi_u := bregmanPotential_nonneg hlam.le
              (mul_nonneg hα.le (BinMomentTree.variance_nonneg hv_u))
            positivity
          have hM_partition :
              (F_next.map BinMomentTree.mass).sum + (F_stop.map BinMomentTree.mass).sum =
                root.mass := by
            rw [BinMomentTree.list_map_filter_add_not_sum F ev BinMomentTree.mass, hF_mass]
          have hM_stop_nonneg : 0 ≤ (F_stop.map BinMomentTree.mass).sum :=
            list_map_sum_nonneg F_stop _ fun u hu =>
              (BinMomentTree.mass_pos (hF_valid u (List.mem_of_mem_filter hu))).le
          have hexp_root_le_one : Real.exp (-lam * α * root.variance) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have : 0 ≤ lam * α * root.variance := mul_nonneg (mul_nonneg hlam.le hα.le) hVS
              linarith)
          have hstop_term :
              (F_stop.map BinMomentTree.mass).sum * Real.exp (-lam * α * root.variance) ≤
                (F_stop.map BinMomentTree.mass).sum := by
            nlinarith
          have hnext_term :
              (F_next.map BinMomentTree.mass).sum * Real.exp (-lam * α * root.variance) ≤
                (1 / c_sharp lam δ) *
                  (root.mass * bregmanPotential lam (α * root.variance) -
                    (F_next.map
                      (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum) := by
            have hbreg2 :
                c_sharp lam δ *
                    ((F_next.map BinMomentTree.mass).sum *
                      Real.exp (-lam * α * root.variance)) ≤
                  root.mass * bregmanPotential lam (α * root.variance) -
                    (F_next.map
                      (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum := by
              have hexp_assoc : Real.exp (-lam * (α * root.variance)) =
                  Real.exp (-lam * α * root.variance) := by congr 1; ring
              rw [hexp_assoc] at hbreg
              linarith
            have hdiv := mul_le_mul_of_nonneg_left hbreg2 (one_div_nonneg.mpr hc_pos.le)
            rwa [← mul_assoc, one_div_mul_cancel hc_pos.ne', one_mul] at hdiv
          have hchildren_sum :
              (((F_next.attach.flatMap fun x => epochNodes active trig x.1).map
                  (fun a => a.mass * Real.exp (-lam * α * a.variance))).sum) ≤
                (F_next.map BinMomentTree.mass).sum +
                  (1 / c_sharp lam δ) *
                    (F_next.map
                      (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum := by
            have hstep := list_attach_flatMap_map_sum_le F_next
              (fun x => epochNodes active trig x.1)
              (fun a => a.mass * Real.exp (-lam * α * a.variance))
              (fun u => u.mass +
                (1 / c_sharp lam δ) * (u.mass * bregmanPotential lam (α * u.variance)))
              (fun ⟨u, hu⟩ => by
                have huF : u ∈ F := List.mem_of_mem_filter hu
                have hu_sz : sizeOf u ≤ k := by
                  have hnode_sz : sizeOf (BinMomentTree.node L R) = 1 + sizeOf L + sizeOf R := rfl
                  rcases List.mem_append.mp huF with huL | huR
                  · have := BinMomentTree.sizeOf_mem_fullFrontier_le s L huL; omega
                  · have := BinMomentTree.sizeOf_mem_fullFrontier_le s R huR; omega
                have hu_sub := allNodes_subset_of_mem_allNodes (hF_all u huF)
                have hih := ih u hu_sz (hF_valid u huF)
                  (fun a ha hact u' hu' => hStrig a (hu_sub a ha) hact u' hu')
                linarith)
            rw [list_map_add_sum] at hstep
            have hconst_pull : ∀ l : List (BinMomentTree E),
                (l.map (fun u => (1 / c_sharp lam δ) *
                    (u.mass * bregmanPotential lam (α * u.variance)))).sum =
                  (1 / c_sharp lam δ) *
                    (l.map (fun u => u.mass * bregmanPotential lam (α * u.variance))).sum := by
              intro l
              induction l with
              | nil => simp
              | cons a rest ihl => simp only [List.map_cons, List.sum_cons, ihl]; ring
            rw [hconst_pull] at hstep
            exact hstep
          unfold epochNodes
          simp only [hS_act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons]
          change root.mass * Real.exp (-lam * α * root.variance) +
              (((F_next.attach.flatMap fun x => epochNodes active trig x.1).map
                (fun a => a.mass * Real.exp (-lam * α * a.variance))).sum) ≤
            root.mass + (1 / c_sharp lam δ) * root.mass * bregmanPotential lam (α * root.variance)
          have hroot_split :
              root.mass * Real.exp (-lam * α * root.variance) =
                (F_stop.map BinMomentTree.mass).sum * Real.exp (-lam * α * root.variance) +
                  (F_next.map BinMomentTree.mass).sum * Real.exp (-lam * α * root.variance) := by
            rw [← hM_partition]; ring
          linarith
      · cases S <;>
          (unfold epochNodes
           simp only [hS_act, Bool.not_false, ↓reduceIte, List.map_nil, List.sum_nil]
           positivity)
  have h1 := hmain (sizeOf T) T le_rfl hT htrig_valid
  refine ⟨h1, ?_⟩
  have hphi_lt := (bregmanPotential_lt_one lam (α * T.variance)).le
  have hmT_pos := (BinMomentTree.mass_pos hT).le
  have hbound : (1 / c_sharp lam δ) * T.mass * bregmanPotential lam (α * T.variance) ≤
      (1 / c_sharp lam δ) * T.mass * 1 :=
    mul_le_mul_of_nonneg_left hphi_lt (by positivity)
  linarith

/-! ### Explicit Numerical Evaluation of Single-Epoch Bregman Parameters -/

/-- **Explicit Evaluation & Rational Bounds at `lam = 1/3`, `δ = log 2 / (6 * e)` (`eq. (5.4)`):**
1. `c_sharp (1/3) (log 2 / (6 * e)) = exp(log 2 / (18 * e)) - 1 - log 2 / (18 * e)`,
2. `1 + 1 / c_sharp (1/3) (log 2 / (6 * e)) < 9920`,
3. `290 * (1 + 1 / c_sharp (1/3) (log 2 / (6 * e))) < 2.9 * 10 ^ 6`. -/
theorem c_sharp_thmD_eq_and_bounds :
    let lam : ℝ := 1 / 3
    let δ : ℝ := Real.log 2 / (6 * Real.exp 1)
    let x₀ : ℝ := Real.log 2 / (18 * Real.exp 1)
    c_sharp lam δ = Real.exp x₀ - 1 - x₀ ∧
      1 + 1 / c_sharp lam δ < 9920 ∧
      290 * (1 + 1 / c_sharp lam δ) < 2.9 * (10 : ℝ) ^ 6 := by
  intro lam δ x₀
  have hlog_gt := Real.log_two_gt_d9
  have hlog_lt := Real.log_two_lt_d9
  have hexp_gt := Real.exp_one_gt_d9
  have hexp_lt := Real.exp_one_lt_d9
  have hx₀_eq : lam * δ = x₀ := by dsimp [lam, δ, x₀]; ring
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₀_lt : x₀ < 15 / 1000 := by
    dsimp [x₀]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hx₀_gt : 1416636 / 100000000 < x₀ := by
    dsimp [x₀]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hexp_upper : Real.exp x₀ ≤ 1 / (1 - x₀) :=
    Real.exp_bound_div_one_sub_of_interval hx₀_pos.le (by linarith)
  have hmin_right : Real.exp x₀ - 1 - x₀ ≤ x₀ := by
    have h1x : 0 < 1 - x₀ := by linarith
    have : (1 / (1 - x₀) - 1 - x₀) * (1 - x₀) = x₀ ^ 2 := by field_simp [h1x.ne']; ring
    nlinarith
  have hc_eq : c_sharp lam δ = Real.exp x₀ - 1 - x₀ := by
    unfold c_sharp
    rw [hx₀_eq]
    exact min_eq_right hmin_right
  have hsum4 := Real.sum_le_exp_of_nonneg hx₀_pos.le 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum4
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_succ, Nat.mul_one] at hsum4
  have hc_gt : 1 / 9919 < c_sharp lam δ := by
    rw [hc_eq]
    have hpow2 : (1416636 / 100000000 : ℝ) ^ 2 < x₀ ^ 2 :=
      pow_lt_pow_left₀ hx₀_gt (by norm_num) two_ne_zero
    have hpow3 : (1416636 / 100000000 : ℝ) ^ 3 < x₀ ^ 3 :=
      pow_lt_pow_left₀ hx₀_gt (by norm_num) (by decide)
    linarith
  have hc_pos : 0 < c_sharp lam δ := lt_trans (by norm_num) hc_gt
  have hinv_lt : 1 / c_sharp lam δ < 9919 := by
    rw [div_lt_iff₀ hc_pos]
    linarith
  exact ⟨hc_eq, by linarith, by linarith⟩

/-- Verification that the `(Drop) ∨ (Far Drift)` stopping rule
satisfies the Bregman hypothesis of `bregman_epoch_sum_le` at `lam = 1/3`,
`α = n / (2 * e)`, `ε_n = log 2 / (3 * n)`, `δ = log 2 / (6 * e)`. -/
theorem thmD_drop_or_far_drift_implies_bregman {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (hn : 0 < n) {m_a V_a m_u V_u : ℝ} {c_a c_u : E}
    (hu_act : 1 ≤ m_u)
    (htrig : V_u ≤ V_a - Real.log 2 / (3 * (n : ℝ)) ∨
      (2 * m_u ≤ m_a ∧
        (1 / 6 : ℝ) * (m_a ^ (2 / (n : ℝ)) - m_u ^ (2 / (n : ℝ))) < ‖c_u - c_a‖ ^ 2)) :
    let α : ℝ := (n : ℝ) / (2 * Real.exp 1)
    let δ : ℝ := Real.log 2 / (6 * Real.exp 1)
    α * V_u ≤ α * V_a - δ ∨ δ ≤ α * ‖c_u - c_a‖ ^ 2 := by
  intro α δ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hαε : α * (Real.log 2 / (3 * (n : ℝ))) = δ := by
    dsimp [α, δ]; field_simp [hn_pos.ne']; ring
  rcases htrig with hdrop | ⟨hm2, hdrift⟩
  · left
    have hmul := mul_le_mul_of_nonneg_left hdrop hα_pos.le
    linarith
  · right
    have hmu_pos : 0 < m_u := lt_of_lt_of_le zero_lt_one hu_act
    have hmu_rpow_ge : 1 ≤ m_u ^ (2 / (n : ℝ)) :=
      Real.one_le_rpow hu_act (by positivity)
    have h2_rpow : (2 : ℝ) ^ (2 / (n : ℝ)) ≤ (m_a / m_u) ^ (2 / (n : ℝ)) :=
      Real.rpow_le_rpow zero_le_two ((le_div_iff₀ hmu_pos).mpr (by linarith)) (by positivity)
    have h2_lower : 1 + (2 / (n : ℝ)) * Real.log 2 ≤ (2 : ℝ) ^ (2 / (n : ℝ)) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      linarith [Real.add_one_le_exp (Real.log 2 * (2 / (n : ℝ)))]
    have hdiff_rpow : (2 * Real.log 2) / (n : ℝ) ≤
        m_a ^ (2 / (n : ℝ)) - m_u ^ (2 / (n : ℝ)) := by
      have hfac : m_a ^ (2 / (n : ℝ)) - m_u ^ (2 / (n : ℝ)) =
          m_u ^ (2 / (n : ℝ)) * ((m_a / m_u) ^ (2 / (n : ℝ)) - 1) := by
        rw [Real.div_rpow (by linarith) hmu_pos.le]
        field_simp [(Real.rpow_pos_of_pos hmu_pos _).ne']
      rw [hfac]
      have hsub_ge : (2 / (n : ℝ)) * Real.log 2 ≤ (m_a / m_u) ^ (2 / (n : ℝ)) - 1 := by
        linarith
      calc
        (2 * Real.log 2) / (n : ℝ) = 1 * ((2 / (n : ℝ)) * Real.log 2) := by ring
        _ ≤ m_u ^ (2 / (n : ℝ)) * ((m_a / m_u) ^ (2 / (n : ℝ)) - 1) :=
          mul_le_mul hmu_rpow_ge hsub_ge (by positivity) (by linarith)
    have hnorm_ge : Real.log 2 / (3 * (n : ℝ)) ≤ ‖c_u - c_a‖ ^ 2 := by
      have : (1 / 6 : ℝ) * ((2 * Real.log 2) / (n : ℝ)) = Real.log 2 / (3 * (n : ℝ)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm_ge hα_pos.le
    linarith

end BregmanLyapunov

/-! ### Phase-B Geometric Ball Swallowing & `25 / 144 < 1 / 5` Escape Contraction -/

section PhaseBEscapeContraction

/-- Exact Phase-B numerical margin `(3 / 5) + exp(-1) < √15 / 4` (`0.96788 < 0.96824`). -/
theorem three_fifths_add_exp_neg_one_lt_sqrt15_div_four :
    (3 / 5 : ℝ) + Real.exp (-1) < Real.sqrt 15 / 4 := by
  have hexp := Real.exp_neg_one_lt_d9
  have hlhs_lt : (3 / 5 : ℝ) + Real.exp (-1) < 968 / 1000 := by linarith
  have hrhs_gt : (968 / 1000 : ℝ) < Real.sqrt 15 / 4 := by
    have hsq : ((968 / 1000 : ℝ) * 4) ^ 2 < (Real.sqrt 15) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt : (968 / 1000 : ℝ) * 4 < Real.sqrt 15 := by
      nlinarith [Real.sqrt_nonneg 15]
    linarith
  exact hlhs_lt.trans hrhs_gt

/-- **Phase-B Geometric Ball Swallowing:**
Whenever `0 ≤ V_w ≤ R_w ^ 2 / 16`, `0 ≤ R_v < exp(-1) * R_w`, `0 ≤ V_v`, and
`‖c_v - c_w‖ ≤ (3 / 5) * R_w`, the active radii `r_w = √(max 0 (R_w^2 - V_w))` and
`r_v = √(max 0 (R_v^2 - V_v))` satisfy `(√15 / 4) * R_w ≤ r_w` and
`Metric.ball c_v r_v ⊆ Metric.ball c_w r_w`. -/
theorem phaseB_ball_swallowing {E : Type*} [SeminormedAddCommGroup E]
    (c_w c_v : E) {R_w V_w R_v V_v : ℝ}
    (_hVw₀ : 0 ≤ V_w) (hVw : V_w ≤ R_w ^ 2 / 16)
    (hRv₀ : 0 ≤ R_v) (hRv : R_v < Real.exp (-1) * R_w)
    (hVv₀ : 0 ≤ V_v) (hdrift : ‖c_v - c_w‖ ≤ (3 / 5 : ℝ) * R_w) :
    let r_w := Real.sqrt (max 0 (R_w ^ 2 - V_w))
    let r_v := Real.sqrt (max 0 (R_v ^ 2 - V_v))
    (Real.sqrt 15 / 4) * R_w ≤ r_w ∧ Metric.ball c_v r_v ⊆ Metric.ball c_w r_w := by
  intro r_w r_v
  have hRw_pos : 0 < R_w := by
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have : 0 < Real.exp (-1) * R_w := lt_of_le_of_lt hRv₀ hRv
    exact pos_of_mul_pos_right this hexp_pos.le
  have hrw_ge : (Real.sqrt 15 / 4) * R_w ≤ r_w := by
    have h15 : (15 / 16 : ℝ) * R_w ^ 2 ≤ max 0 (R_w ^ 2 - V_w) :=
      le_trans (by linarith) (le_max_right 0 _)
    have hsq_eq : ((Real.sqrt 15 / 4) * R_w) ^ 2 = (15 / 16 : ℝ) * R_w ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 15 / 4) * R_w), hsq_eq]
    exact Real.sqrt_le_sqrt h15
  have hrv_le : r_v ≤ R_v := by
    have hmax_le : max 0 (R_v ^ 2 - V_v) ≤ R_v ^ 2 :=
      max_le (sq_nonneg R_v) (by linarith)
    rw [← Real.sqrt_sq hRv₀]
    exact Real.sqrt_le_sqrt hmax_le
  refine ⟨hrw_ge, ?_⟩
  intro x hx
  rw [Metric.mem_ball] at hx ⊢
  have hmargin := three_fifths_add_exp_neg_one_lt_sqrt15_div_four
  have hsum_lt : r_v + ‖c_v - c_w‖ < r_w := by
    have : r_v + ‖c_v - c_w‖ < ((3 / 5 : ℝ) + Real.exp (-1)) * R_w := by nlinarith
    have : ((3 / 5 : ℝ) + Real.exp (-1)) * R_w < (Real.sqrt 15 / 4) * R_w :=
      mul_lt_mul_of_pos_right hmargin hRw_pos
    linarith
  calc
    dist x c_w ≤ dist x c_v + dist c_v c_w := dist_triangle x c_v c_w
    _ = dist x c_v + ‖c_v - c_w‖ := by rw [dist_eq_norm c_v c_w]
    _ < r_v + ‖c_v - c_w‖ := by linarith
    _ < r_w := hsum_lt

open Classical in
/-- Escaping antichain `escapeFrontier w R_w` (`F_esc(w)`):
nodes where `‖c_u - c_w‖ > (3 / 5) * R_w` earliest fires along paths from `w`. -/
noncomputable def escapeFrontier {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (w : BinMomentTree E) (R_w : ℝ) : List (BinMomentTree E) :=
  w.stoppedFrontier (fun u => decide ((3 / 5 : ℝ) * R_w < ‖u.barycenter - w.barycenter‖))

theorem sizeOf_mem_escapeFrontier_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : BinMomentTree E) {R_w : ℝ} (hRw : 0 ≤ R_w)
    {u : BinMomentTree E} (hu : u ∈ escapeFrontier w R_w) :
    sizeOf u < sizeOf w := by
  unfold escapeFrontier at hu
  cases w with
  | leaf m c V =>
    dsimp [BinMomentTree.stoppedFrontier] at hu
    have hf : @decide ((3 / 5 : ℝ) * R_w <
        ‖(BinMomentTree.leaf m c V).barycenter - (BinMomentTree.leaf m c V).barycenter‖)
        (Classical.propDecidable _) = false := by
      rw [sub_self, norm_zero, decide_eq_false_iff_not, not_lt]; positivity
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hu
    exact False.elim (List.not_mem_nil hu)
  | node L R =>
    dsimp [BinMomentTree.stoppedFrontier] at hu
    have hf : @decide ((3 / 5 : ℝ) * R_w <
        ‖(BinMomentTree.node L R).barycenter - (BinMomentTree.node L R).barycenter‖)
        (Classical.propDecidable _) = false := by
      rw [sub_self, norm_zero, decide_eq_false_iff_not, not_lt]; positivity
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hu
    have hnode_sz : sizeOf (BinMomentTree.node L R) = 1 + sizeOf L + sizeOf R := rfl
    rcases hu with huL | huR
    · rw [BinMomentTree.stoppedFrontier_eq_filter_fullFrontier] at huL
      have := BinMomentTree.sizeOf_mem_fullFrontier_le _ L (List.mem_of_mem_filter huL); omega
    · rw [BinMomentTree.stoppedFrontier_eq_filter_fullFrontier] at huR
      have := BinMomentTree.sizeOf_mem_fullFrontier_le _ R (List.mem_of_mem_filter huR); omega

/-- **Phase-B `25 / 144 < 1 / 5` Martingale Escape Contraction:**
For any `Valid` binary moment tree `w` with `0 < R_w` and `w.variance ≤ R_w ^ 2 / 16`,
the escaping antichain `escapeFrontier w R_w` satisfies
`∑ u ∈ escapeFrontier w R_w, m_u ≤ (25 / 144) * m_w` and `25 / 144 < 1 / 5`. -/
theorem escapeFrontier_mass_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : BinMomentTree E} (hw : w.Valid) {R_w : ℝ} (hRw : 0 < R_w)
    (hVw : w.variance ≤ R_w ^ 2 / 16) :
    (((escapeFrontier w R_w).map BinMomentTree.mass).sum ≤ (25 / 144 : ℝ) * w.mass) ∧
      (25 / 144 : ℝ) < (1 / 5 : ℝ) := by
  refine ⟨?_, by norm_num⟩
  unfold escapeFrontier
  let stop : BinMomentTree E → Bool := fun u =>
    @decide ((3 / 5 : ℝ) * R_w < ‖u.barycenter - w.barycenter‖) (Classical.propDecidable _)
  have hpa := BinMomentTree.stoppedFrontier_parallel_axis_le stop hw
  have hlower := list_const_mul_map_sum_le
    (w.stoppedFrontier stop)
    BinMomentTree.mass
    (fun u => u.mass * (u.variance + ‖u.barycenter - w.barycenter‖ ^ 2))
    ((9 / 25 : ℝ) * R_w ^ 2)
    (fun u hu => by
      have huv := BinMomentTree.stoppedFrontier_valid stop hw u hu
      have hm_u := (BinMomentTree.mass_pos huv).le
      have hV_u := BinMomentTree.variance_nonneg huv
      rw [BinMomentTree.stoppedFrontier_eq_filter_fullFrontier] at hu
      have hgt : (3 / 5 : ℝ) * R_w < ‖u.barycenter - w.barycenter‖ := by
        simpa [stop] using List.of_mem_filter hu
      have hsq_gt : (9 / 25 : ℝ) * R_w ^ 2 ≤ ‖u.barycenter - w.barycenter‖ ^ 2 := by
        have : ((3 / 5 : ℝ) * R_w) ^ 2 ≤ ‖u.barycenter - w.barycenter‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hgt.le 2
        linarith
      exact mul_le_mul_of_nonneg_left (by linarith) hm_u)
  have hupper : w.mass * w.variance ≤ w.mass * (R_w ^ 2 / 16) :=
    mul_le_mul_of_nonneg_left hVw (BinMomentTree.mass_pos hw).le
  have hpos_R2 : 0 < R_w ^ 2 := sq_pos_of_pos hRw
  nlinarith

/-- **Phase-B Subtree Ball Covering Decomposition:**
For any `Valid` tree `w` (`n ≥ 1`) with `w.variance ≤ R_w ^ 2 / 16` (`R_w = w.mass ^ (1 / n)`),
every node `v ∈ w.allNodes` falls into at least one of three cases:
1. `exp(-1) * R_w ≤ R_v ≤ R_w` (top two radius-`e^{1/2}` blocks),
2. `MB(v) ⊆ MB(w)` (deep node geometrically swallowed by `MB(w)`), or
3. `v ∈ u.allNodes` for some strict escaping descendant `u ∈ escapeFrontier w R_w`. -/
theorem phaseB_subtree_ball_cover {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {w : BinMomentTree E} (hw : w.Valid)
    (hVw : w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16) :
    let R_of (u : BinMomentTree E) : ℝ := u.mass ^ (1 / (n : ℝ))
    let r_of (u : BinMomentTree E) : ℝ :=
      Real.sqrt (max 0 (u.mass ^ (2 / (n : ℝ)) - u.variance))
    let MB (u : BinMomentTree E) : Set E := Metric.ball u.barycenter (r_of u)
    ∀ v ∈ w.allNodes,
      (Real.exp (-1) * R_of w ≤ R_of v ∧ R_of v ≤ R_of w) ∨
        MB v ⊆ MB w ∨
        ∃ u ∈ escapeFrontier w (R_of w), v ∈ u.allNodes := by
  intro R_of r_of MB v hv
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hvv : v.Valid := BinMomentTree.allNodes_valid hw v hv
  have hmw_pos : 0 < w.mass := BinMomentTree.mass_pos hw
  have hmv_pos : 0 < v.mass := BinMomentTree.mass_pos hvv
  have hmv_le : v.mass ≤ w.mass := BinMomentTree.allNodes_mass_le hw v hv
  have hRv_le_Rw : R_of v ≤ R_of w :=
    Real.rpow_le_rpow hmv_pos.le hmv_le (by positivity)
  rcases le_or_gt (Real.exp (-1) * R_of w) (R_of v) with hshallow | hdeep
  · left; exact ⟨hshallow, hRv_le_Rw⟩
  · unfold escapeFrontier
    let stop := fun u : BinMomentTree E =>
      @decide ((3 / 5 : ℝ) * R_of w < ‖u.barycenter - w.barycenter‖) (Classical.propDecidable _)
    rcases BinMomentTree.allNodes_mem_unstopped_or_stoppedFrontier stop w v hv with hun | ⟨u, hu, hvu⟩
    · right; left
      have hstop_f := BinMomentTree.unstoppedNodes_stop_false stop w v hun
      have hdrift : ‖v.barycenter - w.barycenter‖ ≤ (3 / 5 : ℝ) * R_of w := by
        simpa [stop] using hstop_f
      have hRw_sq : (R_of w) ^ 2 = w.mass ^ (2 / (n : ℝ)) := by
        dsimp [R_of]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmw_pos.le]
        congr 1; ring
      have hRv_sq : (R_of v) ^ 2 = v.mass ^ (2 / (n : ℝ)) := by
        dsimp [R_of]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmv_pos.le]
        congr 1; ring
      have hswallow := phaseB_ball_swallowing w.barycenter v.barycenter
        (BinMomentTree.variance_nonneg hw) (by rw [hRw_sq]; exact hVw)
        (Real.rpow_nonneg hmv_pos.le _) hdeep (BinMomentTree.variance_nonneg hvv) hdrift
      dsimp only [MB, r_of]
      rw [← hRw_sq, ← hRv_sq]
      exact hswallow.2
    · right; right
      exact ⟨u, hu, hvu⟩

end PhaseBEscapeContraction

end BinTreesAndMartingale

/-! ## 6. Window Bounds, Flux Envelopes, & Two-Phase Windowed Tree Induction -/

section WindowBoundsAndTwoPhaseInduction

/-- Two-point convexity of `Real.exp` derived directly from `1 + u ≤ exp u`. -/
theorem exp_convex_comb_le {a b θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Real.exp ((1 - θ) * a + θ * b) ≤ (1 - θ) * Real.exp a + θ * Real.exp b := by
  set c := (1 - θ) * a + θ * b
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hpos : 0 < Real.exp c := Real.exp_pos c
  have ha : Real.exp c * (1 + (a - c)) ≤ Real.exp a := by
    calc
      Real.exp c * (1 + (a - c)) ≤ Real.exp c * Real.exp (a - c) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a - c)]) hpos.le
      _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  have hb : Real.exp c * (1 + (b - c)) ≤ Real.exp b := by
    calc
      Real.exp c * (1 + (b - c)) ≤ Real.exp c * Real.exp (b - c) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b - c)]) hpos.le
      _ = Real.exp b := by rw [← Real.exp_add]; congr 1; ring
  have hcomb : (1 - θ) * (Real.exp c * (1 + (a - c))) +
      θ * (Real.exp c * (1 + (b - c))) = Real.exp c := by
    dsimp [c]; ring
  nlinarith

/-- **High-Variance Prefix & Super-Polynomial Window Dominance:**
For every dimension `n ≥ 1200`:
1. `((exp(n / 128) / log 2) + 1) * (n + 1) * exp(-(n - 2) / 64) < 1 / 2` (and `< 1`),
2. `(n: ℝ) < exp(exp(n / 128) / n)`. -/
theorem high_variance_window_bounds {n : ℕ} (hn : 1200 ≤ n) :
    (((Real.exp ((n : ℝ) / 128) / Real.log 2) + 1) * ((n : ℝ) + 1) *
        Real.exp (-((n : ℝ) - 2) / 64) < 1 / 2) ∧
    (((Real.exp ((n : ℝ) / 128) / Real.log 2) + 1) * ((n : ℝ) + 1) *
        Real.exp (-((n : ℝ) - 2) / 64) < 1) ∧
    ((n : ℝ) < Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))) := by
  set x : ℝ := (n : ℝ)
  have hx : (1200 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx_pos : 0 < x := by linarith
  set t : ℝ := (x - 1200) / 128
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hx_eq : x = 1200 + 128 * t := by dsimp [t]; ring
  have hexp1_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp9_gt : (8095 : ℝ) < (Real.exp 1) ^ 9 := by
    have hpow : (2718 / 1000 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
      pow_lt_pow_left₀ hexp1_gt (by norm_num) (by decide)
    linarith [show (8095 : ℝ) < (2718 / 1000 : ℝ) ^ 9 by norm_num]
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_pos : 0 < Real.log 2 := by linarith
  have hexp_ge_one : 1 ≤ Real.exp (x / 128) := Real.one_le_exp (by positivity)
  have hfactor1 : (Real.exp (x / 128) / Real.log 2) + 1 < (5 / 2 : ℝ) * Real.exp (x / 128) := by
    have hdiv_lt : Real.exp (x / 128) / Real.log 2 <
        Real.exp (x / 128) / (693 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (Real.exp_pos _) (by norm_num) hlog2_gt
    linarith
  have hexp_xm4_gt : (8095 : ℝ) * (1 + t) < Real.exp ((x - 4) / 128) := by
    have hgt9 : 9 + t < (x - 4) / 128 := by rw [hx_eq]; linarith
    have hexp_t_ge : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc
      (8095 : ℝ) * (1 + t) ≤ (8095 : ℝ) * Real.exp t :=
        mul_le_mul_of_nonneg_left hexp_t_ge (by norm_num)
      _ < (Real.exp 1) ^ 9 * Real.exp t :=
        mul_lt_mul_of_pos_right hexp9_gt (Real.exp_pos t)
      _ = Real.exp (9 + t) := by
        rw [Real.exp_add, ← Real.exp_nat_mul]
        norm_num
      _ < Real.exp ((x - 4) / 128) := Real.exp_lt_exp.mpr hgt9
  have hhalf : ((Real.exp (x / 128) / Real.log 2) + 1) * (x + 1) *
      Real.exp (-(x - 2) / 64) < 1 / 2 := by
    have hprod_lt :
        ((Real.exp (x / 128) / Real.log 2) + 1) * (x + 1) * Real.exp (-(x - 2) / 64) <
          (5 / 2 : ℝ) * (x + 1) * (Real.exp (x / 128) * Real.exp (-(x - 2) / 64)) := by
      have : ((Real.exp (x / 128) / Real.log 2) + 1) * ((x + 1) * Real.exp (-(x - 2) / 64)) <
          ((5 / 2 : ℝ) * Real.exp (x / 128)) * ((x + 1) * Real.exp (-(x - 2) / 64)) :=
        mul_lt_mul_of_pos_right hfactor1 (by positivity)
      linarith
    have hexp_combine : Real.exp (x / 128) * Real.exp (-(x - 2) / 64) =
        (Real.exp ((x - 4) / 128))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]
      congr 1; ring
    rw [hexp_combine] at hprod_lt
    have hlin : (5 / 2 : ℝ) * (x + 1) < (1 / 2 : ℝ) * Real.exp ((x - 4) / 128) := by
      linarith [hx_eq, hexp_xm4_gt]
    have hinv_lt : (5 / 2 : ℝ) * (x + 1) * (Real.exp ((x - 4) / 128))⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      exact hlin
    exact hprod_lt.trans hinv_lt
  have hsuper : x < Real.exp (Real.exp (x / 128) / x) := by
    have hexp_x128_eq : Real.exp (x / 128) =
        (Real.exp 1) ^ 9 * Real.exp (3 / 8 : ℝ) * Real.exp t := by
      have : x / 128 = (9 : ℕ) * (1 : ℝ) + (3 / 8 : ℝ) + t := by rw [hx_eq]; ring
      rw [this, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
    have hexp38_ge : (11 / 8 : ℝ) ≤ Real.exp (3 / 8 : ℝ) := by
      linarith [Real.add_one_le_exp (3 / 8 : ℝ)]
    have hsum3 := Real.sum_le_exp_of_nonneg ht 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum3
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_succ, Nat.mul_one] at hsum3
    have hcoeff_gt : (11130 : ℝ) < (Real.exp 1) ^ 9 * Real.exp (3 / 8 : ℝ) := by
      nlinarith [Real.exp_pos (3 / 8 : ℝ)]
    have hquad_pos : 0 < 1 + t + t ^ 2 / 2 := by positivity
    have hexp_gt_quad : (9 + t) * x < Real.exp (x / 128) := by
      have h1 : (11130 : ℝ) * (1 + t + t ^ 2 / 2) <
          ((Real.exp 1) ^ 9 * Real.exp (3 / 8 : ℝ)) * Real.exp t := by
        calc
          (11130 : ℝ) * (1 + t + t ^ 2 / 2)
              < ((Real.exp 1) ^ 9 * Real.exp (3 / 8 : ℝ)) * (1 + t + t ^ 2 / 2) :=
            mul_lt_mul_of_pos_right hcoeff_gt hquad_pos
          _ ≤ ((Real.exp 1) ^ 9 * Real.exp (3 / 8 : ℝ)) * Real.exp t :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hexp_x128_eq]
      rw [hx_eq]
      nlinarith [sq_nonneg t]
    have hdiv_gt : 9 + t < Real.exp (x / 128) / x :=
      (lt_div_iff₀ hx_pos).mpr hexp_gt_quad
    have hexp9t_gt : x < Real.exp (9 + t) := by
      have hexp_t_ge : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h9t_eq : Real.exp (9 + t) = (Real.exp 1) ^ 9 * Real.exp t := by
        rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
      rw [h9t_eq, hx_eq]
      nlinarith [Real.exp_pos t]
    exact hexp9t_gt.trans (Real.exp_lt_exp.mpr hdiv_gt)
  exact ⟨hhalf, by linarith, hsuper⟩

/-- **Small-Dimension Window Block Bounds:**
For every `1 ≤ n < 1200`, `(n: ℝ) ≤ (exp(1 / 2)) ^ 15` and
`max n (exp(exp(n / 128) / n)) ≤ (exp(1 / 2)) ^ 20`. -/
theorem small_dim_window_block_cover {n : ℕ} (hn₀ : 0 < n) (hn₁ : n < 1200) :
    ((n : ℝ) ≤ (Real.exp (1 / 2 : ℝ)) ^ 15) ∧
    (max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))) ≤
      (Real.exp (1 / 2 : ℝ)) ^ 20) := by
  have hn_le : n ≤ 1199 := Nat.le_sub_one_of_lt hn₁
  set x : ℝ := (n : ℝ)
  have hx_ge : 1 ≤ x := by dsimp [x]; exact_mod_cast hn₀
  have hx_le : x ≤ 1199 := by dsimp [x]; exact_mod_cast hn_le
  have hx_pos : 0 < x := by linarith
  have hexp1_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp1_lt : Real.exp 1 < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hn_le_15 : x ≤ (Real.exp (1 / 2 : ℝ)) ^ 15 := by
    have h15 : (Real.exp (1 / 2 : ℝ)) ^ 15 = (Real.exp 1) ^ 7 * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; norm_num
    have hpow7 : (1094 : ℝ) < (Real.exp 1) ^ 7 := by
      have : (2718 / 1000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
        pow_lt_pow_left₀ hexp1_gt (by norm_num) (by decide)
      linarith [show (1094 : ℝ) < (2718 / 1000 : ℝ) ^ 7 by norm_num]
    have hexp_half_ge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    rw [h15]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hn_le_20 : x ≤ (Real.exp (1 / 2 : ℝ)) ^ 20 := by
    have hexp_half_ge_one : 1 ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
    exact hn_le_15.trans (pow_le_pow_right₀ hexp_half_ge_one (by decide))
  have hexp_le_10x : Real.exp (x / 128) ≤ 10 * x := by
    set θ : ℝ := (x - 1) / 1198
    have hθ₀ : 0 ≤ θ := by dsimp [θ]; linarith
    have hθ₁ : θ ≤ 1 := by dsimp [θ]; linarith
    have hconv_arg : (1 - θ) * (1 / 128 : ℝ) + θ * (1199 / 128 : ℝ) = x / 128 := by
      dsimp [θ]; ring
    have hconv := exp_convex_comb_le (a := 1 / 128) (b := 1199 / 128) hθ₀ hθ₁
    rw [hconv_arg] at hconv
    have ha_le : Real.exp (1 / 128 : ℝ) ≤ 10 := by
      have hbnd := Real.exp_bound_div_one_sub_of_interval (x := 1 / 128) (by norm_num) (by norm_num)
      linarith
    have hb_le : Real.exp (1199 / 128 : ℝ) ≤ 11990 := by
      have hlt_exp : Real.exp (1199 / 128 : ℝ) <
          (Real.exp 1) ^ 9 * (Real.exp (1 / 16 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.exp_lt_exp.mpr (by norm_num)
      have hpow9_lt : (Real.exp 1) ^ 9 < 8123 := by
        have : (Real.exp 1) ^ 9 < (2719 / 1000 : ℝ) ^ 9 :=
          pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by decide)
        linarith [show (2719 / 1000 : ℝ) ^ 9 < (8123 : ℝ) by norm_num]
      have hexp16_le : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
        have hbnd := Real.exp_bound_div_one_sub_of_interval (x := 1 / 16) (by norm_num) (by norm_num)
        linarith
      have hpow6_le : (Real.exp (1 / 16 : ℝ)) ^ 6 ≤ (16 / 15 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp16_le 6
      have hprod_lt : (Real.exp 1) ^ 9 * (Real.exp (1 / 16 : ℝ)) ^ 6 <
          8123 * (16 / 15 : ℝ) ^ 6 := by
        calc
          (Real.exp 1) ^ 9 * (Real.exp (1 / 16 : ℝ)) ^ 6
              ≤ (Real.exp 1) ^ 9 * (16 / 15 : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow6_le (by positivity)
          _ < 8123 * (16 / 15 : ℝ) ^ 6 :=
            mul_lt_mul_of_pos_right hpow9_lt (by norm_num)
      linarith [show (8123 : ℝ) * (16 / 15 : ℝ) ^ 6 < 11990 by norm_num]
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
    have hlin_comb : (1 - θ) * 10 + θ * 11990 = 10 * x := by dsimp [θ]; ring
    nlinarith
  have hsuper_le_20 : Real.exp (Real.exp (x / 128) / x) ≤ (Real.exp (1 / 2 : ℝ)) ^ 20 := by
    have hdiv_le : Real.exp (x / 128) / x ≤ 10 := (div_le_iff₀ hx_pos).mpr hexp_le_10x
    have h20 : (Real.exp (1 / 2 : ℝ)) ^ 20 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h20]
    exact Real.exp_le_exp.mpr hdiv_le
  exact ⟨hn_le_15, max_le hn_le_20 hsuper_le_20⟩

/-- Covering `[1, W]` (`W ≤ (exp(1 / 2)) ^ K`, `K ≥ 1`) by `Finset.range K` blocks of ratio `e ^ (1 / 2)`. -/
theorem exp_half_block_cover {K : ℕ} (hK : 0 < K) {W : ℝ}
    (hW : W ≤ (Real.exp (1 / 2 : ℝ)) ^ K) {R : ℝ} (hR₀ : 1 ≤ R) (hR₁ : R ≤ W) :
    ∃ k ∈ Finset.range K,
      (Real.exp (1 / 2 : ℝ)) ^ k ≤ R ∧ R ≤ (Real.exp (1 / 2 : ℝ)) ^ (k + 1) := by
  have hR_le : R ≤ (Real.exp (1 / 2 : ℝ)) ^ K := hR₁.trans hW
  clear hW hR₁ W
  induction K with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · refine ⟨0, Finset.mem_range.mpr Nat.zero_lt_one, ?_, ?_⟩
      · simpa using hR₀
      · simpa using hR_le
    · rcases le_or_gt R ((Real.exp (1 / 2 : ℝ)) ^ m) with hle | hgt
      · obtain ⟨k, hk, hk₀, hk₁⟩ := ih hm_pos hle
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hk₀, hk₁⟩
      · exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hgt.le, hR_le⟩

/-! ### Unconditional Flux-Envelope Bounds for Near-Chain, Far-Shell, & High-Variance Regimes -/

/-- **Near-Chain Flux Envelope Bound:**
For `n ≥ 6`, `z ∈ [0, 1)`, `V_a ≥ 0`, and `exp(-1) * max 0 (V_a - log 2 / (3 * n)) ≤ z`,
with `lam = 1 / 3`, `α = n / (2 * e)`, and `δ = log 2 / (6 * e)`:
`F_n n z < 3 * exp(lam * δ) * exp(-lam * α * V_a)` and `exp δ + 3 * exp(lam * δ) < 5`. -/
theorem step3_near_chain_F_n_bound {n : ℕ} (hn : 6 ≤ n) {z V_a : ℝ}
    (hz₀ : 0 ≤ z) (hz₁ : z < 1) (_hVa : 0 ≤ V_a)
    (hz_lb : Real.exp (-1) * max 0 (V_a - Real.log 2 / (3 * (n : ℝ))) ≤ z) :
    let lam : ℝ := 1 / 3
    let α : ℝ := (n : ℝ) / (2 * Real.exp 1)
    let δ : ℝ := Real.log 2 / (6 * Real.exp 1)
    F_n n z < 3 * Real.exp (lam * δ) * Real.exp (-lam * α * V_a) ∧
      Real.exp δ + 3 * Real.exp (lam * δ) < 5 := by
  intro lam α δ
  have hn_real : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz₁
  have h1z_exp : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have hexp_pow : (1 - z) ^ (((n : ℝ) - 2) / 2) ≤ Real.exp (-((n : ℝ) / 3) * z) := by
    calc
      (1 - z) ^ (((n : ℝ) - 2) / 2)
          ≤ (Real.exp (-z)) ^ (((n : ℝ) - 2) / 2) :=
        Real.rpow_le_rpow h1z_pos.le h1z_exp (by linarith)
      _ = Real.exp (-z * (((n : ℝ) - 2) / 2)) := (Real.exp_mul (-z) _).symm
      _ ≤ Real.exp (-((n : ℝ) / 3) * z) := by
        apply Real.exp_le_exp.mpr
        nlinarith
  set x : ℝ := ((n : ℝ) / 6) * z
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hpoly_lt : (3 / 2 + ((n : ℝ) - 1) / 2 * z) * Real.exp (-x) < 3 := by
    have hlin : 3 / 2 + ((n : ℝ) - 1) / 2 * z ≤ 3 / 2 + 3 * x := by dsimp [x]; nlinarith
    have hexpx : 3 / 2 + 3 * x < 3 * Real.exp x := by
      linarith [Real.add_one_le_exp x]
    calc
      (3 / 2 + ((n : ℝ) - 1) / 2 * z) * Real.exp (-x)
          ≤ (3 / 2 + 3 * x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ < (3 * Real.exp x) * Real.exp (-x) :=
        mul_lt_mul_of_pos_right hexpx (Real.exp_pos _)
      _ = 3 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hexp_tail : Real.exp (-x) ≤ Real.exp (lam * δ) * Real.exp (-lam * α * V_a) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmax_ge : V_a - Real.log 2 / (3 * (n : ℝ)) ≤
        max 0 (V_a - Real.log 2 / (3 * (n : ℝ))) := le_max_right 0 _
    have hn_pos : (0 : ℝ) < n := by linarith
    have hmul_lb : ((n : ℝ) / 6) * (Real.exp (-1) * (V_a - Real.log 2 / (3 * (n : ℝ)))) ≤ x := by
      dsimp [x]
      calc
        ((n : ℝ) / 6) * (Real.exp (-1) * (V_a - Real.log 2 / (3 * (n : ℝ))))
            ≤ ((n : ℝ) / 6) * (Real.exp (-1) * max 0 (V_a - Real.log 2 / (3 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmax_ge (Real.exp_pos _).le) (by positivity)
        _ ≤ ((n : ℝ) / 6) * z := mul_le_mul_of_nonneg_left hz_lb (by positivity)
    have hid : -(((n : ℝ) / 6) * (Real.exp (-1) * (V_a - Real.log 2 / (3 * (n : ℝ))))) =
        lam * δ + (-lam * α * V_a) := by
      dsimp [lam, α, δ]
      rw [Real.exp_neg]
      field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
      ring
    exact (neg_le_neg hmul_lb).trans_eq hid
  have hF_lt : F_n n z < 3 * Real.exp (lam * δ) * Real.exp (-lam * α * V_a) := by
    unfold F_n
    have hsplit : Real.exp (-((n : ℝ) / 3) * z) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; dsimp [x]; ring
    calc
      (1 - z) ^ (((n : ℝ) - 2) / 2) * (3 / 2 + ((n : ℝ) - 1) / 2 * z)
          ≤ (Real.exp (-x) * Real.exp (-x)) * (3 / 2 + ((n : ℝ) - 1) / 2 * z) := by
        rw [← hsplit]
        exact mul_le_mul_of_nonneg_right hexp_pow (by nlinarith)
      _ = Real.exp (-x) * ((3 / 2 + ((n : ℝ) - 1) / 2 * z) * Real.exp (-x)) := by ring
      _ < Real.exp (-x) * 3 := mul_lt_mul_of_pos_left hpoly_lt (Real.exp_pos _)
      _ ≤ (Real.exp (lam * δ) * Real.exp (-lam * α * V_a)) * 3 :=
        mul_le_mul_of_nonneg_right hexp_tail (by norm_num)
      _ = 3 * Real.exp (lam * δ) * Real.exp (-lam * α * V_a) := by ring
  have hconst_lt : Real.exp δ + 3 * Real.exp (lam * δ) < 5 := by
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt : δ < 1 / 20 := by
      dsimp [δ]
      rw [div_lt_iff₀ (by positivity)]
      linarith [Real.log_two_lt_d9, Real.exp_one_gt_d9]
    set u : ℝ := lam * δ
    have hu_pos : 0 < u := by dsimp [u, lam]; positivity
    have hu_lt : u < 1 / 60 := by dsimp [u, lam]; linarith
    have hexpδ : Real.exp δ ≤ 1 / (1 - δ) :=
      Real.exp_bound_div_one_sub_of_interval hδ_pos.le (by linarith)
    have hexpu : Real.exp u ≤ 1 / (1 - u) :=
      Real.exp_bound_div_one_sub_of_interval hu_pos.le (by linarith)
    have h1 : 1 / (1 - δ) < 20 / 19 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : 1 / (1 - u) < 60 / 59 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  exact ⟨hF_lt, hconst_lt⟩

/-- Polar-cap restricted moving-boundary flux envelope `capFluxEnvelope n z t`. -/
noncomputable def capFluxEnvelope (n : ℕ) (z t : ℝ) : ℝ :=
  (1 - z) ^ (((n : ℝ) - 2) / 2) *
    (2 * (1 + (n : ℝ) / 2 * z) * Real.exp (-((n : ℝ) / 4) * t ^ 2) +
      Real.sqrt (3 / 2 : ℝ) * Real.exp (-((n : ℝ) / 8) * t ^ 2))

/-- **Cauchy–Schwarz Cap-Flux Reduction:**
Whenever the cap fraction `σ_K` satisfies `0 ≤ σ_K ≤ 2 * exp(-(n / 4) * t ^ 2)` and the
cap-restricted second moment `I_K` obeys Cauchy–Schwarz `I_K ≤ √σ_K * √(3 / (n * (n + 2)))`,
the spherically integrated `(4.4)` bound over `K` is bounded by `capFluxEnvelope n z t`. -/
theorem capFluxEnvelope_from_cauchy_schwarz {n : ℕ} (hn : 2 ≤ n)
    {s z t σ_K I_K : ℝ} (hs : 0 < s) (_hz₀ : 0 ≤ z) (hz₁ : z < 1)
    (_hσ₀ : 0 ≤ σ_K) (hσ : σ_K ≤ 2 * Real.exp (-((n : ℝ) / 4) * t ^ 2))
    (_hI₀ : 0 ≤ I_K)
    (hcs : I_K ≤ Real.sqrt σ_K * Real.sqrt (3 / ((n : ℝ) * ((n : ℝ) + 2)))) :
    let V := z * s ^ (2 / (n : ℝ))
    let r := Real.sqrt ((1 - z) * s ^ (2 / (n : ℝ)))
    ((n : ℝ) * r ^ (n - 2) / (2 * s)) *
      (((2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) + V) * σ_K + r ^ 2 * I_K) ≤
        capFluxEnvelope n z t := by
  intro V r
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1z : 0 < 1 - z := sub_pos.mpr hz₁
  have hs_pow : 0 < s ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hs _
  have hr_sq : r ^ 2 = (1 - z) * s ^ (2 / (n : ℝ)) :=
    Real.sq_sqrt (mul_nonneg h1z.le hs_pow.le)
  have hr_eq : r = (1 - z) ^ (1 / 2 : ℝ) * s ^ (1 / (n : ℝ)) := by
    dsimp [r]
    rw [Real.sqrt_mul h1z.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    congr 2; ring
  have hr_nm2 : r ^ (n - 2) =
      (1 - z) ^ (((n : ℝ) - 2) / 2) * s ^ (1 - 2 / (n : ℝ)) := by
    rw [← Real.rpow_natCast r (n - 2), Nat.cast_sub hn, Nat.cast_ofNat, hr_eq,
      Real.mul_rpow (Real.rpow_nonneg h1z.le _) (Real.rpow_nonneg hs.le _),
      ← Real.rpow_mul h1z.le, ← Real.rpow_mul hs.le]
    congr 2
    · ring
    · field_simp [hn_pos.ne']
  have hs_cancel : s ^ (1 - 2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) = s := by
    rw [← Real.rpow_add hs]; ring_nf; exact Real.rpow_one s
  have hsqrt_σ : Real.sqrt σ_K ≤ Real.sqrt 2 * Real.exp (-((n : ℝ) / 8) * t ^ 2) := by
    have hsq_exp : (Real.exp (-((n : ℝ) / 8) * t ^ 2)) ^ 2 =
        Real.exp (-((n : ℝ) / 4) * t ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc
      Real.sqrt σ_K ≤ Real.sqrt (2 * Real.exp (-((n : ℝ) / 4) * t ^ 2)) :=
        Real.sqrt_le_sqrt hσ
      _ = Real.sqrt 2 * Real.sqrt ((Real.exp (-((n : ℝ) / 8) * t ^ 2)) ^ 2) := by
        rw [Real.sqrt_mul zero_le_two, hsq_exp]
      _ = Real.sqrt 2 * Real.exp (-((n : ℝ) / 8) * t ^ 2) := by
        rw [Real.sqrt_sq (Real.exp_pos _).le]
  have hn_fourth : ((n : ℝ) / 2) * Real.sqrt 2 *
      Real.sqrt (3 / ((n : ℝ) * ((n : ℝ) + 2))) ≤ Real.sqrt (3 / 2 : ℝ) := by
    have h3_le : 3 / ((n : ℝ) * ((n : ℝ) + 2)) ≤ 3 / (n : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hn_pos)
      nlinarith
    calc
      ((n : ℝ) / 2) * Real.sqrt 2 * Real.sqrt (3 / ((n : ℝ) * ((n : ℝ) + 2)))
          ≤ ((n : ℝ) / 2) * Real.sqrt 2 * Real.sqrt (3 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3_le) (by positivity)
      _ = ((n : ℝ) / 2) * Real.sqrt 2 * (Real.sqrt 3 / (n : ℝ)) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hn_pos.le]
      _ = (Real.sqrt 2 * Real.sqrt 3) / 2 := by field_simp [hn_pos.ne']
      _ = Real.sqrt (3 / 2 : ℝ) := by
        rw [Real.sqrt_div (by norm_num), div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
        calc
          Real.sqrt 2 * Real.sqrt 3 = Real.sqrt (2 * 3) := (Real.sqrt_mul zero_le_two 3).symm
          _ = Real.sqrt (3 * 2) := by ring_nf
          _ = Real.sqrt 3 * Real.sqrt 2 := Real.sqrt_mul (by norm_num) 2
          _ = Real.sqrt 3 * (2 / Real.sqrt 2) := by
            congr 1; exact (div_sqrt).symm
          _ = Real.sqrt 3 / Real.sqrt 2 * 2 := by ring
  have hI_term : ((n : ℝ) / 2) * (1 - z) * I_K ≤
      Real.sqrt (3 / 2 : ℝ) * Real.exp (-((n : ℝ) / 8) * t ^ 2) := by
    have h1z_le_one : 1 - z ≤ 1 := by linarith
    calc
      ((n : ℝ) / 2) * (1 - z) * I_K ≤ ((n : ℝ) / 2) * 1 * I_K :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1z_le_one (by positivity)) _hI₀
      _ ≤ ((n : ℝ) / 2) *
            ((Real.sqrt 2 * Real.exp (-((n : ℝ) / 8) * t ^ 2)) *
              Real.sqrt (3 / ((n : ℝ) * ((n : ℝ) + 2)))) := by
        rw [mul_one]
        refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hsqrt_σ (Real.sqrt_nonneg _)
      _ = (((n : ℝ) / 2) * Real.sqrt 2 * Real.sqrt (3 / ((n : ℝ) * ((n : ℝ) + 2)))) *
            Real.exp (-((n : ℝ) / 8) * t ^ 2) := by ring
      _ ≤ Real.sqrt (3 / 2 : ℝ) * Real.exp (-((n : ℝ) / 8) * t ^ 2) :=
        mul_le_mul_of_nonneg_right hn_fourth (Real.exp_pos _).le
  have hmain_algebra :
      ((n : ℝ) * r ^ (n - 2) / (2 * s)) *
          (((2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) + V) * σ_K + r ^ 2 * I_K) =
        (1 - z) ^ (((n : ℝ) - 2) / 2) *
          ((1 + (n : ℝ) / 2 * z) * σ_K + ((n : ℝ) / 2) * (1 - z) * I_K) := by
    rw [hr_nm2, hr_sq]
    dsimp [V]
    have hfactor_s :
        ((2 / (n : ℝ)) * s ^ (2 / (n : ℝ)) + z * s ^ (2 / (n : ℝ))) * σ_K +
            (1 - z) * s ^ (2 / (n : ℝ)) * I_K =
          s ^ (2 / (n : ℝ)) *
            (((2 / (n : ℝ)) + z) * σ_K + (1 - z) * I_K) := by ring
    rw [hfactor_s]
    calc
      (n : ℝ) * ((1 - z) ^ (((n : ℝ) - 2) / 2) * s ^ (1 - 2 / (n : ℝ))) / (2 * s) *
          (s ^ (2 / (n : ℝ)) * ((2 / (n : ℝ) + z) * σ_K + (1 - z) * I_K))
          = (1 - z) ^ (((n : ℝ) - 2) / 2) *
              ((s ^ (1 - 2 / (n : ℝ)) * s ^ (2 / (n : ℝ))) / s) *
              (((n : ℝ) / 2) * ((2 / (n : ℝ) + z) * σ_K + (1 - z) * I_K)) := by ring
      _ = (1 - z) ^ (((n : ℝ) - 2) / 2) *
              ((1 + (n : ℝ) / 2 * z) * σ_K + ((n : ℝ) / 2) * (1 - z) * I_K) := by
          rw [hs_cancel, div_self hs.ne', mul_one]
          congr 1
          have hlin_id : ((n : ℝ) / 2) * ((2 / (n : ℝ) + z) * σ_K + (1 - z) * I_K) =
              (1 + (n : ℝ) / 2 * z) * σ_K + ((n : ℝ) / 2) * (1 - z) * I_K := by
            calc
              ((n : ℝ) / 2) * ((2 / (n : ℝ) + z) * σ_K + (1 - z) * I_K)
                  = (((n : ℝ) / 2) * (2 / (n : ℝ)) + (n : ℝ) / 2 * z) * σ_K +
                      ((n : ℝ) / 2) * (1 - z) * I_K := by ring
              _ = (1 + (n : ℝ) / 2 * z) * σ_K + ((n : ℝ) / 2) * (1 - z) * I_K := by
                  have hnn : ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
                  rw [hnn]
          exact hlin_id
  rw [hmain_algebra]
  unfold capFluxEnvelope
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1z.le _)
  have hfirst : (1 + (n : ℝ) / 2 * z) * σ_K ≤
      2 * (1 + (n : ℝ) / 2 * z) * Real.exp (-((n : ℝ) / 4) * t ^ 2) := by
    have : (1 + (n : ℝ) / 2 * z) * σ_K ≤
        (1 + (n : ℝ) / 2 * z) * (2 * Real.exp (-((n : ℝ) / 4) * t ^ 2)) :=
      mul_le_mul_of_nonneg_left hσ (by positivity)
    linarith
  linarith

/-- **Far-Shell Cap-Flux Bound:**
For `n ≥ 6`, `m ≥ 1`, `z ∈ [0, 1)` with `exp(-1) * max 0 (V_a - log 2 / (3 * n)) ≤ z`, and
`((n: ℝ) / 4) * t ^ 2 ≥ (3 * log 2 / 32) * m`, `capFluxEnvelope n z t` satisfies
`capFluxEnvelope n z t < 6 * exp(-(1 / 3) * (n / (2 * e)) * V_a) * exp(-(3 * log 2 / 64) * m)`. -/
theorem step3_far_shell_capFlux_bound {n m : ℕ} (hn : 6 ≤ n) (_hm : 1 ≤ m)
    {z t V_a : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) (_hVa : 0 ≤ V_a)
    (hz_lb : Real.exp (-1) * max 0 (V_a - Real.log 2 / (3 * (n : ℝ))) ≤ z)
    (ht_lb : (3 * Real.log 2 / 32) * (m : ℝ) ≤ ((n : ℝ) / 4) * t ^ 2) :
    let lam : ℝ := 1 / 3
    let α : ℝ := (n : ℝ) / (2 * Real.exp 1)
    let κ : ℝ := 3 * Real.log 2 / 32
    capFluxEnvelope n z t <
      6 * Real.exp (-lam * α * V_a) * Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) := by
  intro lam α κ
  let δ : ℝ := Real.log 2 / (6 * Real.exp 1)
  have hn_real : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1z : 0 < 1 - z := sub_pos.mpr hz₁
  have h1z_exp : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  set x : ℝ := ((n : ℝ) / 6) * z
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hexp_pow : (1 - z) ^ (((n : ℝ) - 2) / 2) ≤ Real.exp (-x) * Real.exp (-x) := by
    calc
      (1 - z) ^ (((n : ℝ) - 2) / 2)
          ≤ (Real.exp (-z)) ^ (((n : ℝ) - 2) / 2) :=
        Real.rpow_le_rpow h1z.le h1z_exp (by linarith)
      _ = Real.exp (-z * (((n : ℝ) - 2) / 2)) := (Real.exp_mul (-z) _).symm
      _ ≤ Real.exp (-((n : ℝ) / 3) * z) := by apply Real.exp_le_exp.mpr; nlinarith
      _ = Real.exp (-x) * Real.exp (-x) := by rw [← Real.exp_add]; congr 1; dsimp [x]; ring
  have hexp_t4 : Real.exp (-((n : ℝ) / 4) * t ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hκ_pos : 0 ≤ (3 * Real.log 2 / 32) * (m : ℝ) := by positivity
    dsimp [κ] at ht_lb ⊢
    linarith
  have hexp_t8 : Real.exp (-((n : ℝ) / 8) * t ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) := by
    apply Real.exp_le_exp.mpr
    dsimp [κ] at ht_lb ⊢
    linarith
  have hpoly_lt_four : (2 + Real.sqrt (3 / 2 : ℝ) + 6 * x) * Real.exp (-x) < 4 := by
    have hsqrt_lt : Real.sqrt (3 / 2 : ℝ) < 5 / 4 := by
      have hsq : (Real.sqrt (3 / 2 : ℝ)) ^ 2 < (5 / 4 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
    have hsum3 := Real.sum_le_exp_of_nonneg hx_nonneg 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum3
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_succ, Nat.mul_one] at hsum3
    have hlt_exp : 2 + Real.sqrt (3 / 2 : ℝ) + 6 * x < 4 * Real.exp x := by
      nlinarith [sq_nonneg (x - 1 / 2)]
    calc
      (2 + Real.sqrt (3 / 2 : ℝ) + 6 * x) * Real.exp (-x)
          < (4 * Real.exp x) * Real.exp (-x) :=
        mul_lt_mul_of_pos_right hlt_exp (Real.exp_pos _)
      _ = 4 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hexp_tail : Real.exp (-x) ≤ Real.exp (lam * δ) * Real.exp (-lam * α * V_a) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmax_ge : V_a - Real.log 2 / (3 * (n : ℝ)) ≤
        max 0 (V_a - Real.log 2 / (3 * (n : ℝ))) := le_max_right 0 _
    have hmul_lb : ((n : ℝ) / 6) * (Real.exp (-1) * (V_a - Real.log 2 / (3 * (n : ℝ)))) ≤ x := by
      dsimp [x]
      calc
        ((n : ℝ) / 6) * (Real.exp (-1) * (V_a - Real.log 2 / (3 * (n : ℝ))))
            ≤ ((n : ℝ) / 6) * (Real.exp (-1) * max 0 (V_a - Real.log 2 / (3 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmax_ge (Real.exp_pos _).le) (by positivity)
        _ ≤ ((n : ℝ) / 6) * z := mul_le_mul_of_nonneg_left hz_lb (by positivity)
    have hid : -(((n : ℝ) / 6) * (Real.exp (-1) * (V_a - Real.log 2 / (3 * (n : ℝ))))) =
        lam * δ + (-lam * α * V_a) := by
      dsimp [lam, α, δ]
      rw [Real.exp_neg]
      field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
      ring
    exact (neg_le_neg hmul_lb).trans_eq hid
  have h4exp_lt_6 : 4 * Real.exp (lam * δ) < 6 := by
    set u : ℝ := lam * δ
    have hu_pos : 0 < u := by dsimp [u, lam, δ]; positivity
    have hu_lt : u < 1 / 60 := by
      dsimp [u, lam, δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [Real.log_two_lt_d9, Real.exp_one_gt_d9]
    have hexpu := Real.exp_bound_div_one_sub_of_interval hu_pos.le (by linarith)
    have : 1 / (1 - u) < 60 / 59 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  unfold capFluxEnvelope
  have hinner_le :
      2 * (1 + (n : ℝ) / 2 * z) * Real.exp (-((n : ℝ) / 4) * t ^ 2) +
          Real.sqrt (3 / 2 : ℝ) * Real.exp (-((n : ℝ) / 8) * t ^ 2) ≤
        (2 + Real.sqrt (3 / 2 : ℝ) + 6 * x) * Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) := by
    have h1 : 2 * (1 + (n : ℝ) / 2 * z) * Real.exp (-((n : ℝ) / 4) * t ^ 2) ≤
        2 * (1 + 3 * x) * Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) := by
      have hnx : 1 + (n : ℝ) / 2 * z = 1 + 3 * x := by dsimp [x]; ring
      rw [hnx]
      exact mul_le_mul_of_nonneg_left hexp_t4 (by positivity)
    have h2 : Real.sqrt (3 / 2 : ℝ) * Real.exp (-((n : ℝ) / 8) * t ^ 2) ≤
        Real.sqrt (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_t8 (Real.sqrt_nonneg _)
    linarith
  calc
    (1 - z) ^ (((n : ℝ) - 2) / 2) *
        (2 * (1 + (n : ℝ) / 2 * z) * Real.exp (-((n : ℝ) / 4) * t ^ 2) +
          Real.sqrt (3 / 2 : ℝ) * Real.exp (-((n : ℝ) / 8) * t ^ 2))
        ≤ (Real.exp (-x) * Real.exp (-x)) *
            ((2 + Real.sqrt (3 / 2 : ℝ) + 6 * x) * Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ))) :=
      mul_le_mul hexp_pow hinner_le (by positivity) (by positivity)
    _ = Real.exp (-x) * ((2 + Real.sqrt (3 / 2 : ℝ) + 6 * x) * Real.exp (-x)) *
          Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) := by ring
    _ < Real.exp (-x) * 4 * Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) := by
      refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
      exact mul_lt_mul_of_pos_left hpoly_lt_four (Real.exp_pos _)
    _ ≤ (Real.exp (lam * δ) * Real.exp (-lam * α * V_a)) * 4 *
          Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right hexp_tail (by norm_num)
    _ = (4 * Real.exp (lam * δ)) *
          (Real.exp (-lam * α * V_a) * Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ))) := by ring
    _ < 6 * (Real.exp (-lam * α * V_a) * Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ))) :=
      mul_lt_mul_of_pos_right h4exp_lt_6 (by positivity)
    _ = 6 * Real.exp (-lam * α * V_a) * Real.exp (-(1 / 2 : ℝ) * κ * (m : ℝ)) := by ring

/-- **Phase-A High-Variance Flux Bound:**
For `n ≥ 2` and `z ∈ [1 / 32, 1)`, both `F_n n z ≤ n * exp(-(n - 2) / 64)` and
`(1 - z) ^ (n / 2) ≤ exp(-(n - 2) / 64)`. -/
theorem phaseA_high_var_F_n_bound {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz₀ : (1 / 32 : ℝ) ≤ z) (hz₁ : z < 1) :
    F_n n z ≤ (n : ℝ) * Real.exp (-((n : ℝ) - 2) / 64) ∧
      (1 - z) ^ ((n : ℝ) / 2) ≤ Real.exp (-((n : ℝ) - 2) / 64) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz₁
  have h1z_exp : 1 - z ≤ Real.exp (-(1 / 32 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 32 : ℝ))]
  have hpow1 : (1 - z) ^ (((n : ℝ) - 2) / 2) ≤ Real.exp (-((n : ℝ) - 2) / 64) := by
    calc
      (1 - z) ^ (((n : ℝ) - 2) / 2)
          ≤ (Real.exp (-(1 / 32 : ℝ))) ^ (((n : ℝ) - 2) / 2) :=
        Real.rpow_le_rpow h1z_pos.le h1z_exp (by linarith)
      _ = Real.exp (-(1 / 32 : ℝ) * (((n : ℝ) - 2) / 2)) := (Real.exp_mul _ _).symm
      _ = Real.exp (-((n : ℝ) - 2) / 64) := by congr 1; ring
  have hpow2 : (1 - z) ^ ((n : ℝ) / 2) ≤ Real.exp (-((n : ℝ) - 2) / 64) := by
    calc
      (1 - z) ^ ((n : ℝ) / 2)
          ≤ (Real.exp (-(1 / 32 : ℝ))) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow h1z_pos.le h1z_exp (by positivity)
      _ = Real.exp (-(1 / 32 : ℝ) * ((n : ℝ) / 2)) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (-((n : ℝ) - 2) / 64) := by apply Real.exp_le_exp.mpr; linarith
  have hlin : 3 / 2 + ((n : ℝ) - 1) / 2 * z ≤ (n : ℝ) := by nlinarith
  refine ⟨?_, hpow2⟩
  unfold F_n
  calc
    (1 - z) ^ (((n : ℝ) - 2) / 2) * (3 / 2 + ((n : ℝ) - 1) / 2 * z)
        ≤ Real.exp (-((n : ℝ) - 2) / 64) * (n : ℝ) :=
      mul_le_mul hpow1 hlin (by nlinarith) (Real.exp_pos _).le
    _ = (n : ℝ) * Real.exp (-((n : ℝ) - 2) / 64) := mul_comm _ _

/-! ### Moment-Ball Tree Primitives & Two-Phase Windowed Tree Induction -/

namespace BinMomentTree

/-- Scale parameter `R_u = m_u ^ (1 / n)` of a moment-tree node `u`. -/
noncomputable def momentScale (n : ℕ) {E : Type*} (u : BinMomentTree E) : ℝ :=
  u.mass ^ (1 / (n : ℝ))

/-- Active moment-ball radius `r_u = √(max 0 (m_u ^ (2 / n) - V_u))` of `u`. -/
noncomputable def momentRadius (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : BinMomentTree E) : ℝ :=
  Real.sqrt (max 0 (u.mass ^ (2 / (n : ℝ)) - u.variance))

/-- Open Euclidean moment ball `MB(u) = B(c_u, r_u)`. -/
noncomputable def momentBall (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : BinMomentTree E) : Set E :=
  Metric.ball u.barycenter (u.momentRadius n)

theorem sizeOf_mem_allNodes_le {E : Type*} (T : BinMomentTree E)
    {u : BinMomentTree E} (hu : u ∈ T.allNodes) :
    sizeOf u ≤ sizeOf T := by
  induction T with
  | leaf m c V =>
    simp only [allNodes, List.mem_singleton] at hu
    subst hu; exact le_rfl
  | node L R ihL ihR =>
    simp only [allNodes, List.mem_cons, List.mem_append] at hu
    have hnode_sz : sizeOf (BinMomentTree.node L R) = 1 + sizeOf L + sizeOf R := rfl
    rcases hu with rfl | huL | huR
    · exact le_rfl
    · have := ihL huL; omega
    · have := ihR huR; omega

theorem stoppedFrontier_mass_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (stop : BinMomentTree E → Bool) {T : BinMomentTree E} (hT : T.Valid) :
    ((T.stoppedFrontier stop).map mass).sum ≤ T.mass := by
  rw [stoppedFrontier_eq_filter_fullFrontier, ← fullFrontier_mass_sum stop T]
  exact list_map_filter_sum_le _ _ _ fun u hu =>
    (mass_pos (fullFrontier_valid stop hT u hu)).le

end BinMomentTree

/-- Helper: outer measure subadditivity over a `List`-indexed union `⋃ x ∈ l, g x`. -/
theorem measure_biUnion_list_le {α X : Type*} [MeasurableSpace X] (μ : Measure X)
    (l : List α) (g : α → Set X) :
    μ (⋃ x ∈ l, g x) ≤ (l.map (fun x => μ (g x))).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hunion : (⋃ x ∈ a :: rest, g x) = g a ∪ ⋃ x ∈ rest, g x := by
      ext y; simp
    rw [hunion, List.map_cons, List.sum_cons]
    exact (measure_union_le _ _).trans (add_le_add le_rfl ih)

theorem list_map_ennreal_sum_le {α : Type*} (l : List α) (f g : α → ℝ≥0∞)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Helper: summing `c * ENNReal.ofReal (f x)` over `x ∈ l` when `f x ≥ 0`. -/
theorem list_map_const_mul_ofReal_sum_le {α : Type*} (l : List α) (c : ℝ≥0∞)
    (f : α → ℝ) (hf : ∀ x ∈ l, 0 ≤ f x) :
    (l.map (fun x => c * ENNReal.ofReal (f x))).sum = c * ENNReal.ofReal ((l.map f).sum) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hf a List.mem_cons_self
    have hrest_f : ∀ x ∈ rest, 0 ≤ f x := fun x hx => hf x (List.mem_cons_of_mem a hx)
    have hsum_nonneg : 0 ≤ (rest.map f).sum := list_map_sum_nonneg rest f hrest_f
    simp only [List.map_cons, List.sum_cons]
    rw [ih hrest_f, ← mul_add, ← ENNReal.ofReal_add ha hsum_nonneg]

/-- Abstract measure-space form of the Two-Phase Windowed Tree Recurrence,
keeping the ambient measure `μ_vol` and unit-ball factor `V1` opaque so no `PiLp` Haar
typeclass unfolding occurs during elaboration. -/
theorem two_phase_windowed_tree_recurrence_gen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ_vol : Measure E) (V1 : ℝ≥0∞)
    {n : ℕ} (hn : 0 < n) {T : BinMomentTree E} (hT : T.Valid)
    {W C_block δ_n : ℝ} (hC : 0 ≤ C_block) (_hδ₀ : 0 ≤ δ_n) (hδ₁ : δ_n ≤ 1)
    (h_block : ∀ w ∈ T.allNodes, ∀ R₀ : ℝ, 0 < R₀ →
      μ_vol (⋃ (v ∈ w.allNodes)
        (_ : R₀ ≤ v.momentScale n ∧ v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
        v.momentBall n) ≤
      ENNReal.ofReal C_block * V1 * ENNReal.ofReal w.mass)
    (h_high : ∀ r ∈ T.allNodes, 1 ≤ r.momentScale n → r.momentScale n ≤ W →
      let stopLow : BinMomentTree E → Bool := fun w =>
        @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
          (Classical.propDecidable _)
      μ_vol (⋃ (v ∈ r.unstoppedNodes stopLow) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
        ENNReal.ofReal δ_n * V1 * ENNReal.ofReal r.mass) :
    let A_n : ℝ := (5 / 4 : ℝ) * (1 + 2 * C_block)
    ∀ r ∈ T.allNodes, 1 ≤ r.momentScale n → r.momentScale n ≤ W →
      μ_vol (⋃ (v ∈ r.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
        ENNReal.ofReal A_n * V1 * ENNReal.ofReal r.mass := by
  intro A_n
  have hAn_nonneg : 0 ≤ A_n := by dsimp [A_n]; positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  suffices ∀ k : ℕ, ∀ r ∈ T.allNodes, sizeOf r = k →
      1 ≤ r.momentScale n → r.momentScale n ≤ W →
      μ_vol (⋃ (v ∈ r.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
        ENNReal.ofReal A_n * V1 * ENNReal.ofReal r.mass by
    intro r hr h1 hW
    exact this (sizeOf r) r hr rfl h1 hW
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hrT hsz hr1 hrW
    have hrv : r.Valid := BinMomentTree.allNodes_valid hT r hrT
    let stopLow : BinMomentTree E → Bool := fun w =>
      @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
        (Classical.propDecidable _)
    let F_low := r.stoppedFrontier stopLow
    have hcover_r :
        (⋃ (v ∈ r.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) ⊆
          (⋃ (v ∈ r.unstoppedNodes stopLow) (_ : 1 ≤ v.momentScale n), v.momentBall n) ∪
            ⋃ w ∈ F_low, ⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n := by
      intro x hx
      simp only [mem_iUnion] at hx
      rcases hx with ⟨v, hvr, hv1, hxv⟩
      rcases BinMomentTree.allNodes_mem_unstopped_or_stoppedFrontier stopLow r v hvr with
        hun | ⟨w, hw, hvw⟩
      · left; exact mem_iUnion₂.mpr ⟨v, hun, mem_iUnion.mpr ⟨hv1, hxv⟩⟩
      · right; exact mem_iUnion₂.mpr ⟨w, hw, mem_iUnion₂.mpr ⟨v, hvw, mem_iUnion.mpr ⟨hv1, hxv⟩⟩⟩
    have hw_bound : ∀ w ∈ F_low,
        μ_vol (⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
          (ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) * V1) *
            ENNReal.ofReal w.mass := by
      intro w hwF
      have hwF_filt : w ∈ (r.fullFrontier stopLow).filter stopLow := by
        dsimp [F_low] at hwF
        rwa [BinMomentTree.stoppedFrontier_eq_filter_fullFrontier] at hwF
      have hw_r : w ∈ r.allNodes :=
        BinMomentTree.mem_fullFrontier_mem_allNodes stopLow r (List.mem_of_mem_filter hwF_filt)
      have hw_T : w ∈ T.allNodes := allNodes_subset_of_mem_allNodes hrT w hw_r
      have hwv : w.Valid := BinMomentTree.allNodes_valid hT w hw_T
      have hw_stop : 1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16 := by
        simpa [stopLow] using List.of_mem_filter hwF_filt
      set R_w := w.momentScale n
      have hRw_pos : 0 < R_w := lt_of_lt_of_le zero_lt_one hw_stop.1
      set R₁ := Real.exp (-1) * R_w
      set R₂ := Real.exp (-(1 / 2 : ℝ)) * R_w
      have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
      have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
      have hR₁_top : Real.exp (1 / 2 : ℝ) * R₁ = R₂ := by
        dsimp [R₁, R₂]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hR₂_top : Real.exp (1 / 2 : ℝ) * R₂ = R_w := by
        dsimp [R₂]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have hw_in_R₂ : R₂ ≤ R_w ∧ R_w ≤ Real.exp (1 / 2 : ℝ) * R₂ := by
        refine ⟨?_, by rw [hR₂_top]⟩
        dsimp [R₂]
        have : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith
      let F_esc_act := (escapeFrontier w R_w).filter
        (fun u => @decide (1 ≤ u.momentScale n) (Classical.propDecidable _))
      have hcover_w :
          (⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) ⊆
            (⋃ (v ∈ w.allNodes) (_ : R₁ ≤ v.momentScale n ∧
                v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₁), v.momentBall n) ∪
            (⋃ (v ∈ w.allNodes) (_ : R₂ ≤ v.momentScale n ∧
                v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₂), v.momentBall n) ∪
            ⋃ u ∈ F_esc_act, ⋃ (v ∈ u.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n := by
        intro x hx
        simp only [mem_iUnion] at hx
        rcases hx with ⟨v, hvw, hv1, hxv⟩
        have hcases := phaseB_subtree_ball_cover hn hwv hw_stop.2 v hvw
        rcases hcases with ⟨hlow_v, hhigh_v⟩ | hswallow | ⟨u, hu_esc, hvu⟩
        · rcases le_total (v.momentScale n) R₂ with hvR₂ | hR₂v
          · left; left
            exact mem_iUnion₂.mpr ⟨v, hvw, mem_iUnion.mpr ⟨⟨hlow_v, by rwa [hR₁_top]⟩, hxv⟩⟩
          · left; right
            exact mem_iUnion₂.mpr ⟨v, hvw, mem_iUnion.mpr ⟨⟨hR₂v, by rwa [hR₂_top]⟩, hxv⟩⟩
        · left; right
          exact mem_iUnion₂.mpr ⟨w, BinMomentTree.self_mem_allNodes w,
            mem_iUnion.mpr ⟨hw_in_R₂, hswallow hxv⟩⟩
        · right
          have hvu_valid : v.Valid := BinMomentTree.allNodes_valid hwv v hvw
          have hu_w : u ∈ w.allNodes := by
            unfold escapeFrontier at hu_esc
            rw [BinMomentTree.stoppedFrontier_eq_filter_fullFrontier] at hu_esc
            exact BinMomentTree.mem_fullFrontier_mem_allNodes _ w (List.mem_of_mem_filter hu_esc)
          have huv : u.Valid := BinMomentTree.allNodes_valid hwv u hu_w
          have hv_le_u : v.momentScale n ≤ u.momentScale n :=
            Real.rpow_le_rpow (BinMomentTree.mass_pos hvu_valid).le
              (BinMomentTree.allNodes_mass_le huv v hvu) (by positivity)
          have hu1 : 1 ≤ u.momentScale n := hv1.trans hv_le_u
          have hu_act : u ∈ F_esc_act :=
            List.mem_filter.mpr ⟨hu_esc, by simpa using hu1⟩
          exact mem_iUnion₂.mpr ⟨u, hu_act, mem_iUnion₂.mpr ⟨v, hvu, mem_iUnion.mpr ⟨hv1, hxv⟩⟩⟩
      have hb1 := h_block w hw_T R₁ hR₁_pos
      have hb2 := h_block w hw_T R₂ hR₂_pos
      have hesc_each : ∀ u ∈ F_esc_act,
          μ_vol (⋃ (v ∈ u.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
            (ENNReal.ofReal A_n * V1) * ENNReal.ofReal u.mass := by
        intro u hu_act
        have hu_esc : u ∈ escapeFrontier w R_w := List.mem_of_mem_filter hu_act
        have hu1 : 1 ≤ u.momentScale n := by simpa using List.of_mem_filter hu_act
        have hu_w : u ∈ w.allNodes := by
          unfold escapeFrontier at hu_esc
          rw [BinMomentTree.stoppedFrontier_eq_filter_fullFrontier] at hu_esc
          exact BinMomentTree.mem_fullFrontier_mem_allNodes _ w (List.mem_of_mem_filter hu_esc)
        have hu_r : u ∈ r.allNodes := allNodes_subset_of_mem_allNodes hw_r u hu_w
        have hu_T : u ∈ T.allNodes := allNodes_subset_of_mem_allNodes hrT u hu_r
        have huv : u.Valid := BinMomentTree.allNodes_valid hT u hu_T
        have hu_lt_w : sizeOf u < sizeOf w :=
          sizeOf_mem_escapeFrontier_lt w hRw_pos.le hu_esc
        have hw_le_r : sizeOf w ≤ sizeOf r :=
          BinMomentTree.sizeOf_mem_allNodes_le r hw_r
        have hu_lt_k : sizeOf u < k := by omega
        have hu_le_r : u.momentScale n ≤ r.momentScale n :=
          Real.rpow_le_rpow (BinMomentTree.mass_pos huv).le
            (BinMomentTree.allNodes_mass_le hrv u hu_r) (by positivity)
        exact ih (sizeOf u) hu_lt_k u hu_T rfl hu1 (hu_le_r.trans hrW)
      have hesc_union :
          μ_vol (⋃ u ∈ F_esc_act, ⋃ (v ∈ u.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
            (ENNReal.ofReal ((1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal w.mass := by
        have h1 := measure_biUnion_list_le μ_vol F_esc_act
          (fun u => ⋃ (v ∈ u.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n)
        have h2 := list_map_ennreal_sum_le F_esc_act
          (fun u => μ_vol (⋃ (v ∈ u.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n))
          (fun u => (ENNReal.ofReal A_n * V1) * ENNReal.ofReal u.mass)
          hesc_each
        have hmass_pos_f : ∀ u ∈ F_esc_act, 0 ≤ u.mass := by
          intro u hu_act
          have hu_esc := List.mem_of_mem_filter hu_act
          unfold escapeFrontier at hu_esc
          exact (BinMomentTree.mass_pos
            (BinMomentTree.stoppedFrontier_valid _ hwv u hu_esc)).le
        rw [list_map_const_mul_ofReal_sum_le F_esc_act _ _ hmass_pos_f] at h2
        have hsum_le_esc : (F_esc_act.map BinMomentTree.mass).sum ≤ (1 / 5 : ℝ) * w.mass := by
          have hmw_pos : 0 < w.mass := BinMomentTree.mass_pos hwv
          have hRw_sq : R_w ^ 2 = w.mass ^ (2 / (n : ℝ)) := by
            dsimp [R_w, BinMomentTree.momentScale]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hmw_pos.le]
            congr 1; ring
          have hsub_sum : (F_esc_act.map BinMomentTree.mass).sum ≤
              ((escapeFrontier w R_w).map BinMomentTree.mass).sum :=
            BinMomentTree.list_map_filter_sum_le (escapeFrontier w R_w) _ _ fun u hu =>
              (BinMomentTree.mass_pos (BinMomentTree.stoppedFrontier_valid _ hwv u hu)).le
          obtain ⟨h25, hlt15⟩ := escapeFrontier_mass_le hwv hRw_pos (by rw [hRw_sq]; exact hw_stop.2)
          nlinarith
        calc
          μ_vol (⋃ u ∈ F_esc_act, ⋃ (v ∈ u.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n)
              ≤ (ENNReal.ofReal A_n * V1) * ENNReal.ofReal ((F_esc_act.map BinMomentTree.mass).sum) :=
            h1.trans h2
          _ ≤ (ENNReal.ofReal A_n * V1) * ENNReal.ofReal ((1 / 5 : ℝ) * w.mass) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum_le_esc)
          _ = (ENNReal.ofReal ((1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal w.mass := by
            rw [mul_comm (1 / 5 : ℝ) A_n, ENNReal.ofReal_mul hAn_nonneg,
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
            ring
      calc
        μ_vol (⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n)
            ≤ μ_vol ((⋃ (v ∈ w.allNodes) (_ : R₁ ≤ v.momentScale n ∧
                  v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₁), v.momentBall n) ∪
                (⋃ (v ∈ w.allNodes) (_ : R₂ ≤ v.momentScale n ∧
                  v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₂), v.momentBall n) ∪
                ⋃ u ∈ F_esc_act, ⋃ (v ∈ u.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) :=
          measure_mono hcover_w
        _ ≤ μ_vol (⋃ (v ∈ w.allNodes) (_ : R₁ ≤ v.momentScale n ∧
                v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₁), v.momentBall n) +
              μ_vol (⋃ (v ∈ w.allNodes) (_ : R₂ ≤ v.momentScale n ∧
                v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₂), v.momentBall n) +
              μ_vol (⋃ u ∈ F_esc_act, ⋃ (v ∈ u.allNodes) (_ : 1 ≤ v.momentScale n),
                v.momentBall n) := by
          exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ ≤ ENNReal.ofReal C_block * V1 * ENNReal.ofReal w.mass +
              ENNReal.ofReal C_block * V1 * ENNReal.ofReal w.mass +
              (ENNReal.ofReal ((1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal w.mass :=
          add_le_add (add_le_add hb1 hb2) hesc_union
        _ = (ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal w.mass := by
          have hadd1 : ENNReal.ofReal C_block + ENNReal.ofReal C_block =
              ENNReal.ofReal (2 * C_block) := by
            rw [← ENNReal.ofReal_add hC hC]; congr 1; ring
          have hadd2 : ENNReal.ofReal (2 * C_block) + ENNReal.ofReal ((1 / 5 : ℝ) * A_n) =
              ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
          calc
            ENNReal.ofReal C_block * V1 * ENNReal.ofReal w.mass +
                ENNReal.ofReal C_block * V1 * ENNReal.ofReal w.mass +
                (ENNReal.ofReal ((1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal w.mass
                = ((ENNReal.ofReal C_block + ENNReal.ofReal C_block) +
                    ENNReal.ofReal ((1 / 5 : ℝ) * A_n)) * V1 * ENNReal.ofReal w.mass := by ring
            _ = (ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal w.mass := by
              rw [hadd1, hadd2]
    have hlow_union :
        μ_vol (⋃ w ∈ F_low, ⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
          (ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal r.mass := by
      have h1 := measure_biUnion_list_le μ_vol F_low
        (fun w => ⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n)
      have h2 := list_map_ennreal_sum_le F_low
        (fun w => μ_vol (⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n))
        (fun w => (ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal w.mass)
        hw_bound
      have hmass_pos_low : ∀ w ∈ F_low, 0 ≤ w.mass := fun w hw =>
        (BinMomentTree.mass_pos (BinMomentTree.stoppedFrontier_valid stopLow hrv w hw)).le
      rw [list_map_const_mul_ofReal_sum_le F_low _ _ hmass_pos_low] at h2
      have hsum_low_le : (F_low.map BinMomentTree.mass).sum ≤ r.mass :=
        BinMomentTree.stoppedFrontier_mass_sum_le stopLow hrv
      calc
        μ_vol (⋃ w ∈ F_low, ⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n)
            ≤ (ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) * V1) *
                ENNReal.ofReal ((F_low.map BinMomentTree.mass).sum) := h1.trans h2
        _ ≤ (ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal r.mass :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum_low_le)
    have hhigh_r := h_high r hrT hr1 hrW
    have hAn_eq : 1 + (2 * C_block + (1 / 5 : ℝ) * A_n) = A_n := by dsimp [A_n]; ring
    have hδ_le_one : ENNReal.ofReal δ_n * V1 * ENNReal.ofReal r.mass ≤
        ENNReal.ofReal 1 * V1 * ENNReal.ofReal r.mass :=
      mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hδ₁) le_rfl) le_rfl
    calc
      μ_vol (⋃ (v ∈ r.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n)
          ≤ μ_vol ((⋃ (v ∈ r.unstoppedNodes stopLow) (_ : 1 ≤ v.momentScale n), v.momentBall n) ∪
              ⋃ w ∈ F_low, ⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) :=
        measure_mono hcover_r
      _ ≤ μ_vol (⋃ (v ∈ r.unstoppedNodes stopLow) (_ : 1 ≤ v.momentScale n), v.momentBall n) +
            μ_vol (⋃ w ∈ F_low, ⋃ (v ∈ w.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal δ_n * V1 * ENNReal.ofReal r.mass +
            (ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal r.mass :=
        add_le_add hhigh_r hlow_union
      _ ≤ ENNReal.ofReal 1 * V1 * ENNReal.ofReal r.mass +
            (ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n) * V1) * ENNReal.ofReal r.mass :=
        add_le_add hδ_le_one le_rfl
      _ = (ENNReal.ofReal 1 + ENNReal.ofReal (2 * C_block + (1 / 5 : ℝ) * A_n)) *
            V1 * ENNReal.ofReal r.mass := by ring
      _ = ENNReal.ofReal A_n * V1 * ENNReal.ofReal r.mass := by
        rw [← ENNReal.ofReal_add zero_le_one (by positivity), hAn_eq]

/-- **Two-Phase Windowed Tree Recurrence:**
Given any `Valid` binary moment tree `T` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), any single
`e ^ (1 / 2)`-block bound `C_block ≥ 0`, and any high-variance prefix bound `δ_n ∈ [0, 1]`,
strong induction on `sizeOf r` closes the exact recurrence `A_n = (5 / 4) * (1 + 2 * C_block)`. -/
theorem two_phase_windowed_tree_recurrence {n : ℕ} (hn : 0 < n)
    {T : BinMomentTree (EuclideanSpace ℝ (Fin n))} (hT : T.Valid)
    {W C_block δ_n : ℝ} (hC : 0 ≤ C_block) (hδ₀ : 0 ≤ δ_n) (hδ₁ : δ_n ≤ 1)
    (h_block : ∀ w ∈ T.allNodes, ∀ R₀ : ℝ, 0 < R₀ →
      volume (⋃ (v ∈ w.allNodes)
        (_ : R₀ ≤ v.momentScale n ∧ v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
        v.momentBall n) ≤
      ENNReal.ofReal C_block * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal w.mass)
    (h_high : ∀ r ∈ T.allNodes, 1 ≤ r.momentScale n → r.momentScale n ≤ W →
      let stopLow : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun w =>
        @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
          (Classical.propDecidable _)
      volume (⋃ (v ∈ r.unstoppedNodes stopLow) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
        ENNReal.ofReal δ_n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ENNReal.ofReal r.mass) :
    let A_n : ℝ := (5 / 4 : ℝ) * (1 + 2 * C_block)
    ∀ r ∈ T.allNodes, 1 ≤ r.momentScale n → r.momentScale n ≤ W →
      volume (⋃ (v ∈ r.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
        ENNReal.ofReal A_n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ENNReal.ofReal r.mass :=
  two_phase_windowed_tree_recurrence_gen volume
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) hn hT hC hδ₀ hδ₁ h_block h_high

/-- Abstract measure-space helper for `two_phase_windowed_tree_induction`. -/
theorem two_phase_windowed_tree_induction_gen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ_vol : Measure E) (V1 : ℝ≥0∞)
    {n : ℕ} (hn : 0 < n) {T : BinMomentTree E} (hT : T.Valid)
    {W C_block δ_n : ℝ} (_hW₀ : 1 ≤ W)
    (hW₁ : W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))))
    (hT_low : 1 ≤ T.momentScale n) (hT_high : T.momentScale n ≤ W)
    (hC : 1 ≤ C_block) (hδ₀ : 0 ≤ δ_n) (hδ₁ : δ_n ≤ 1)
    (h_block : ∀ w ∈ T.allNodes, ∀ R₀ : ℝ, 0 < R₀ →
      μ_vol (⋃ (v ∈ w.allNodes)
        (_ : R₀ ≤ v.momentScale n ∧ v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
        v.momentBall n) ≤
      ENNReal.ofReal C_block * V1 * ENNReal.ofReal w.mass)
    (h_high : 1200 ≤ n → ∀ r ∈ T.allNodes, 1 ≤ r.momentScale n → r.momentScale n ≤ W →
      let stopLow : BinMomentTree E → Bool := fun w =>
        @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
          (Classical.propDecidable _)
      μ_vol (⋃ (v ∈ r.unstoppedNodes stopLow) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
        ENNReal.ofReal δ_n * V1 * ENNReal.ofReal r.mass) :
    μ_vol (⋃ (v ∈ T.allNodes)
      (_ : 1 ≤ v.momentScale n ∧ v.momentScale n ≤ W), v.momentBall n) ≤
      ENNReal.ofReal (20 * C_block) * V1 * ENNReal.ofReal T.mass := by
  rcases lt_or_ge n 1200 with hsmall | hlarge
  · have hW20 := (small_dim_window_block_cover hn hsmall).2
    have hW_exp20 : W ≤ (Real.exp (1 / 2 : ℝ)) ^ 20 := hW₁.trans hW20
    have hcover :
        (⋃ (v ∈ T.allNodes) (_ : 1 ≤ v.momentScale n ∧ v.momentScale n ≤ W), v.momentBall n) ⊆
          ⋃ k ∈ (List.range 20),
            ⋃ (v ∈ T.allNodes)
              (_ : (Real.exp (1 / 2 : ℝ)) ^ k ≤ v.momentScale n ∧
                   v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ)) ^ k),
              v.momentBall n := by
      intro x hx
      simp only [mem_iUnion] at hx
      rcases hx with ⟨v, hvT, ⟨hv1, hvW⟩, hxv⟩
      obtain ⟨k, hk_fin, hk0, hk1⟩ := exp_half_block_cover (by decide : 0 < 20) hW_exp20 hv1 hvW
      have hk_list : k ∈ List.range 20 := List.mem_range.mpr (Finset.mem_range.mp hk_fin)
      rw [pow_succ'] at hk1
      exact mem_iUnion₂.mpr ⟨k, hk_list, mem_iUnion₂.mpr ⟨v, hvT,
        mem_iUnion.mpr ⟨⟨hk0, hk1⟩, hxv⟩⟩⟩
    have h1 := (measure_mono hcover).trans (measure_biUnion_list_le μ_vol (List.range 20) _)
    have h2 :
        ((List.range 20).map (fun k =>
            μ_vol (⋃ (v ∈ T.allNodes)
              (_ : (Real.exp (1 / 2 : ℝ)) ^ k ≤ v.momentScale n ∧
                   v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ)) ^ k),
              v.momentBall n))).sum ≤
          ((List.range 20).map (fun _ =>
            (ENNReal.ofReal C_block * V1) * ENNReal.ofReal T.mass)).sum := by
      clear h1 hcover
      have hself : T ∈ T.allNodes := BinMomentTree.self_mem_allNodes T
      have hbk : ∀ k : ℕ,
          μ_vol (⋃ (v ∈ T.allNodes)
            (_ : (Real.exp (1 / 2 : ℝ)) ^ k ≤ v.momentScale n ∧
                 v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ)) ^ k),
            v.momentBall n) ≤
          (ENNReal.ofReal C_block * V1) * ENNReal.ofReal T.mass :=
        fun k => h_block T hself ((Real.exp (1 / 2 : ℝ)) ^ k) (pow_pos (Real.exp_pos _) k)
      generalize List.range 20 = l
      induction l with
      | nil => simp
      | cons a rest ihl =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hbk a) ihl
    have hconst_sum :
        ((List.range 20).map (fun _ =>
            (ENNReal.ofReal C_block * V1) * ENNReal.ofReal T.mass)).sum =
          ENNReal.ofReal (20 * C_block) * V1 * ENNReal.ofReal T.mass := by
      rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
      have h20 : ((20 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 20 := by simp
      rw [h20, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    exact h1.trans (h2.trans_eq hconst_sum)
  · have hsub :
        (⋃ (v ∈ T.allNodes) (_ : 1 ≤ v.momentScale n ∧ v.momentScale n ≤ W), v.momentBall n) ⊆
          ⋃ (v ∈ T.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n := by
      intro x hx
      simp only [mem_iUnion] at hx ⊢
      rcases hx with ⟨v, hvT, ⟨hv1, _⟩, hxv⟩
      exact ⟨v, hvT, hv1, hxv⟩
    have hrec := two_phase_windowed_tree_recurrence_gen μ_vol V1 hn hT (zero_le_one.trans hC)
      hδ₀ hδ₁ h_block (h_high hlarge) T (BinMomentTree.self_mem_allNodes T) hT_low hT_high
    have hAn_le_20 : (5 / 4 : ℝ) * (1 + 2 * C_block) ≤ 20 * C_block := by linarith
    calc
      μ_vol (⋃ (v ∈ T.allNodes) (_ : 1 ≤ v.momentScale n ∧ v.momentScale n ≤ W),
          v.momentBall n)
          ≤ μ_vol (⋃ (v ∈ T.allNodes) (_ : 1 ≤ v.momentScale n), v.momentBall n) :=
        measure_mono hsub
      _ ≤ ENNReal.ofReal ((5 / 4 : ℝ) * (1 + 2 * C_block)) * V1 * ENNReal.ofReal T.mass := hrec
      _ ≤ ENNReal.ofReal (20 * C_block) * V1 * ENNReal.ofReal T.mass :=
        mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hAn_le_20) le_rfl) le_rfl

/-- **Full Windowed Tree Induction Across All Dimensions:**
For EVERY `n ≥ 1`, `W ∈ [1, max n (exp(exp(n / 128) / n))]`, and `Valid` tree `T` with
`1 ≤ momentScale n T ≤ W`, given any single-`e ^ (1 / 2)`-block bound `C_block ≥ 1` and
(when `n ≥ 1200`) high-variance prefix bound `δ_n ∈ [0, 1]`, the uniform dimension-free
constant **`C_win = 20 * C_block`** bounds the windowed union of moment balls across `T`:
`volume (⋃ (v ∈ T.allNodes) (_: 1 ≤ v.momentScale n ∧ v.momentScale n ≤ W), v.momentBall n) ≤
  ENNReal.ofReal (20 * C_block) * volume (ball 0 1) * ENNReal.ofReal T.mass`. -/
theorem two_phase_windowed_tree_induction {n : ℕ} (hn : 0 < n)
    {T : BinMomentTree (EuclideanSpace ℝ (Fin n))} (hT : T.Valid)
    {W C_block δ_n : ℝ} (hW₀ : 1 ≤ W)
    (hW₁ : W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))))
    (hT_low : 1 ≤ T.momentScale n) (hT_high : T.momentScale n ≤ W)
    (hC : 1 ≤ C_block) (hδ₀ : 0 ≤ δ_n) (hδ₁ : δ_n ≤ 1)
    (h_block : ∀ w ∈ T.allNodes, ∀ R₀ : ℝ, 0 < R₀ →
      volume (⋃ (v ∈ w.allNodes)
        (_ : R₀ ≤ v.momentScale n ∧ v.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
        v.momentBall n) ≤
      ENNReal.ofReal C_block * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal w.mass)
    (h_high : 1200 ≤ n → ∀ r ∈ T.allNodes, 1 ≤ r.momentScale n → r.momentScale n ≤ W →
      let stopLow : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun w =>
        @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
          (Classical.propDecidable _)
      volume (⋃ (v ∈ r.unstoppedNodes stopLow) (_ : 1 ≤ v.momentScale n), v.momentBall n) ≤
        ENNReal.ofReal δ_n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ENNReal.ofReal r.mass) :
    volume (⋃ (v ∈ T.allNodes)
      (_ : 1 ≤ v.momentScale n ∧ v.momentScale n ≤ W), v.momentBall n) ≤
      ENNReal.ofReal (20 * C_block) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal T.mass :=
  two_phase_windowed_tree_induction_gen volume
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) hn hT hW₀ hW₁ hT_low hT_high
    hC hδ₀ hδ₁ h_block h_high

end WindowBoundsAndTwoPhaseInduction

/-! ## 7. Lindelöf Exhaustion, Simultaneous Measure Rescaling, & Finite `3r`-Vitali Covering -/

section MeasureRescalingAndVitali

/-- Open Euclidean moment ball `momentBallMeasure n ν` of a Borel measure `ν` on `ℝⁿ`. -/
noncomputable def momentBallMeasure (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  let m : ℝ := (ν univ).toReal
  let c : EuclideanSpace ℝ (Fin n) := m⁻¹ • ∫ y, y ∂ν
  let V : ℝ := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
  Metric.ball c (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V)))

/-- Exact `ENNReal` Euclidean ball volume formula in terms of `volume (Metric.ball 0 1)` (`n ≥ 1`). -/
theorem volume_ball_eq_V1_mul_pow {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ENNReal.ofReal (r ^ n) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [zero_pow hn.ne']
  · have hV1_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
        ENNReal.ofReal (omega_n n) := by
      have h1 := volume_real_ball_eq_omega_n hn 0 zero_lt_one
      rw [one_pow, mul_one] at h1
      rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      exact congrArg ENNReal.ofReal h1
    have hball_eq : volume (Metric.ball x r) = ENNReal.ofReal (omega_n n * r ^ n) := by
      have hr1 := volume_real_ball_eq_omega_n hn x hr_pos
      rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      exact congrArg ENNReal.ofReal hr1
    rw [hball_eq, hV1_eq, ENNReal.ofReal_mul (omega_n_pos n).le]

/-- `ENNReal` wrapper around `two_ball_protrusion_volume_le` (`Lemma 4.3(1)`, eq. (4.9)). -/
theorem volume_ball_sdiff_le_protrusion {n : ℕ} (hn : 0 < n)
    (c₀ c₁ : EuclideanSpace ℝ (Fin n)) {r₀ ρ : ℝ}
    (hs : 0 < ‖c₁ - c₀‖) (hr₀ : 0 < r₀) (hρ : 0 < ρ)
    (hτ : 0 ≤ (r₀ ^ 2 - ‖c₁ - c₀‖ ^ 2 - ρ ^ 2) / (2 * ‖c₁ - c₀‖)) :
    let s := ‖c₁ - c₀‖
    let τ := (r₀ ^ 2 - s ^ 2 - ρ ^ 2) / (2 * s)
    volume (Metric.ball c₁ ρ \ Metric.ball c₀ r₀) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal (ρ ^ n * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * ρ ^ 2))) := by
  intro s τ
  have hfin : volume (Metric.ball c₁ ρ \ Metric.ball c₀ r₀) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hreal := (two_ball_protrusion_volume_le hn c₀ c₁ hs hr₀ hρ hτ).2.2
  have hV1_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ENNReal.ofReal (omega_n n) := by
    have h1 := volume_real_ball_eq_omega_n hn 0 zero_lt_one
    rw [one_pow, mul_one] at h1
    rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact congrArg ENNReal.ofReal h1
  rw [← ENNReal.ofReal_toReal hfin, hV1_eq, ← ENNReal.ofReal_mul (omega_n_pos n).le, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Lindelöf Open-Union Exhaustion on `EuclideanSpace ℝ (Fin n)`:**
Because `EuclideanSpace ℝ (Fin n)` is second-countable, any arbitrary union of open sets
`⋃ (i: ι) (_: P i), B i` has Lebesgue measure bounded by `M_bound` as soon as every finite
subcollection `F: Finset ι` satisfying `∀ i ∈ F, P i` has `volume (⋃ i ∈ F, B i) ≤ M_bound`. -/
theorem open_biUnion_measure_le_of_finset {n : ℕ} {ι : Type*} [DecidableEq ι]
    (P : ι → Prop) (B : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hopen : ∀ i, P i → IsOpen (B i)) (M_bound : ℝ≥0∞)
    (hfin : ∀ F : Finset ι, (∀ i ∈ F, P i) → volume (⋃ i ∈ F, B i) ≤ M_bound) :
    volume (⋃ (i : ι) (_ : P i), B i) ≤ M_bound := by
  let S : Set ι := {i | P i}
  obtain ⟨T, hTS, hT_count, hT_eq⟩ :=
    TopologicalSpace.isOpen_biUnion_countable S B (fun i hi => hopen i hi)
  have hS_eq : (⋃ (i : ι) (_ : P i), B i) = ⋃ i ∈ S, B i := rfl
  rw [hS_eq, ← hT_eq]
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · simp
  · have : Nonempty T := hT_ne.to_subtype
    have : Countable T := hT_count.to_subtype
    obtain ⟨g, hg⟩ := exists_surjective_nat T
    let F_seq : ℕ → Finset ι := fun N => (Finset.range N).image (fun k => (g k).1)
    have hT_iUnion : (⋃ i ∈ T, B i) = ⋃ N : ℕ, ⋃ i ∈ F_seq N, B i := by
      ext x
      simp only [mem_iUnion, Finset.mem_image, Finset.mem_range, F_seq]
      constructor
      · rintro ⟨i, hiT, hxi⟩
        obtain ⟨k, hk⟩ := hg ⟨i, hiT⟩
        exact ⟨k + 1, i, ⟨k, Nat.lt_succ_self k, congrArg Subtype.val hk⟩, hxi⟩
      · rintro ⟨N, i, ⟨k, _, rfl⟩, hxi⟩
        exact ⟨(g k).1, (g k).2, hxi⟩
    have hmono : Monotone (fun N : ℕ => ⋃ i ∈ F_seq N, B i) := by
      intro N₁ N₂ hle x hx
      simp only [mem_iUnion, Finset.mem_image, Finset.mem_range, F_seq] at hx ⊢
      rcases hx with ⟨i, ⟨k, hk, rfl⟩, hxi⟩
      exact ⟨(g k).1, ⟨k, lt_of_lt_of_le hk hle, rfl⟩, hxi⟩
    rw [hT_iUnion, hmono.measure_iUnion]
    refine iSup_le fun N => hfin (F_seq N) fun i hi => ?_
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    exact hTS (g k).2

/-- Simultaneous rescaling `(x ↦ s⁻¹ • x, ν ↦ s⁻ⁿ ν.map (s⁻¹ • ·))`. -/
noncomputable def scaleMeasure (n : ℕ) (s : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ENNReal.ofReal ((s ^ n)⁻¹) • ν.map (fun y => s⁻¹ • y)

theorem scaleMeasure_apply {n : ℕ} {s : ℝ}
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    scaleMeasure n s ν A = ENNReal.ofReal ((s ^ n)⁻¹) * ν ((fun y => s⁻¹ • y) ⁻¹' A) := by
  unfold scaleMeasure
  rw [smul_apply, Measure.map_apply (measurable_const_smul s⁻¹) hA, smul_eq_mul]

theorem scaleMeasure_univ {n : ℕ} (s : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    scaleMeasure n s ν univ = ENNReal.ofReal ((s ^ n)⁻¹) * ν univ := by
  rw [scaleMeasure_apply ν MeasurableSet.univ, preimage_univ]

instance scaleMeasure_isFiniteMeasure {n : ℕ} (s : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] :
    IsFiniteMeasure (scaleMeasure n s ν) :=
  ⟨by rw [scaleMeasure_univ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)⟩

theorem scaleMeasure_univ_toReal {n : ℕ} {s : ℝ} (hs : 0 < s)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    (scaleMeasure n s ν univ).toReal = (ν univ).toReal / s ^ n := by
  rw [scaleMeasure_univ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hs.le n)), div_eq_inv_mul]

theorem scaleMeasure_add {n : ℕ} (s : ℝ)
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))) :
    scaleMeasure n s (ν₁ + ν₂) = scaleMeasure n s ν₁ + scaleMeasure n s ν₂ := by
  unfold scaleMeasure
  rw [Measure.map_add _ _ (measurable_const_smul s⁻¹), smul_add]

theorem scaleMeasure_mono {n : ℕ} (s : ℝ)
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))} (hle : ν₁ ≤ ν₂) :
    scaleMeasure n s ν₁ ≤ scaleMeasure n s ν₂ := by
  intro A
  unfold scaleMeasure
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.map_mono hle (measurable_const_smul s⁻¹) A)

theorem scaleMeasure_inv_cancel {n : ℕ} {s : ℝ} (hs : 0 < s)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    scaleMeasure n s⁻¹ (scaleMeasure n s ν) = ν := by
  ext A hA
  rw [scaleMeasure_apply _ hA, scaleMeasure_apply _ (measurable_const_smul s⁻¹⁻¹ hA), ← mul_assoc]
  have hprod : ENNReal.ofReal ((s⁻¹ ^ n)⁻¹) * ENNReal.ofReal ((s ^ n)⁻¹) = 1 := by
    rw [inv_pow, inv_inv, ← ENNReal.ofReal_mul (pow_nonneg hs.le n),
      mul_inv_cancel₀ (pow_ne_zero n hs.ne'), ENNReal.ofReal_one]
  have hpre : (fun y : EuclideanSpace ℝ (Fin n) => s⁻¹ • y) ⁻¹'
      ((fun y => s⁻¹⁻¹ • y) ⁻¹' A) = A := by
    ext y; simp [inv_inv, smul_inv_smul₀ hs.ne']
  rw [hprod, one_mul, hpre]

theorem scaleMeasure_injective {n : ℕ} {s : ℝ} (hs : 0 < s) :
    Function.Injective (scaleMeasure n s) := by
  intro ν₁ ν₂ h
  have := congrArg (scaleMeasure n s⁻¹) h
  rwa [scaleMeasure_inv_cancel hs, scaleMeasure_inv_cancel hs] at this

theorem scaleMeasure_le_iff {n : ℕ} {s : ℝ} (hs : 0 < s)
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))} :
    scaleMeasure n s ν₁ ≤ scaleMeasure n s ν₂ ↔ ν₁ ≤ ν₂ := by
  constructor
  · intro h
    have := scaleMeasure_mono s⁻¹ h
    rwa [scaleMeasure_inv_cancel hs, scaleMeasure_inv_cancel hs] at this
  · exact scaleMeasure_mono s

theorem scaleMeasure_ne_zero_iff {n : ℕ} {s : ℝ} (hs : 0 < s)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} :
    scaleMeasure n s ν ≠ 0 ↔ ν ≠ 0 := by
  have h0 : scaleMeasure n s 0 = 0 := by unfold scaleMeasure; simp
  constructor
  · intro h hν
    exact h (hν ▸ h0)
  · intro h hscale
    exact h (scaleMeasure_injective hs (hscale.trans h0.symm))

theorem scaleMeasure_mutuallySingular {n : ℕ} {s : ℝ} (hs : 0 < s)
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))} (hms : ν₁.MutuallySingular ν₂) :
    (scaleMeasure n s ν₁).MutuallySingular (scaleMeasure n s ν₂) := by
  rcases hms with ⟨S, hS_meas, hS1, hS2⟩
  let S' : Set (EuclideanSpace ℝ (Fin n)) := (fun y => s • y) ⁻¹' S
  have hS'_meas : MeasurableSet S' := measurable_const_smul s hS_meas
  have hpre1 : (fun y : EuclideanSpace ℝ (Fin n) => s⁻¹ • y) ⁻¹' S' = S := by
    ext y; simp [S', smul_inv_smul₀ hs.ne']
  have hpre2 : (fun y : EuclideanSpace ℝ (Fin n) => s⁻¹ • y) ⁻¹' S'ᶜ = Sᶜ := by
    ext y; simp [S', smul_inv_smul₀ hs.ne']
  refine ⟨S', hS'_meas, ?_, ?_⟩
  · rw [scaleMeasure_apply ν₁ hS'_meas, hpre1, hS1, mul_zero]
  · rw [scaleMeasure_apply ν₂ hS'_meas.compl, hpre2, hS2, mul_zero]

theorem smul_ball_eq {n : ℕ} {s : ℝ} (hs : 0 < s)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    s • Metric.ball c r = Metric.ball (s • c) (s * r) := by
  ext x
  simp only [Set.mem_smul_set, Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_mul_of_pos_left hy hs
  · intro hx
    refine ⟨s⁻¹ • x, ?_, smul_inv_smul₀ hs.ne' x⟩
    have hnorm : ‖s⁻¹ • x - c‖ = s⁻¹ * ‖x - s • c‖ := by
      have : s⁻¹ • x - c = s⁻¹ • (x - s • c) := by
        rw [smul_sub, inv_smul_smul₀ hs.ne']
      rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    rw [hnorm]
    exact (inv_mul_lt_iff₀ hs).mpr hx

/-- Simultaneous rescaling preserves order-2 integrability and scales `momentBallMeasure` by `s • ·`. -/
theorem scaleMeasure_integrable_and_momentBall {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (h₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) (scaleMeasure n s ν) ∧
      momentBallMeasure n ν = s • momentBallMeasure n (scaleMeasure n s ν) := by
  have hφ : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) => s⁻¹ • y) ν :=
    (measurable_const_smul s⁻¹).aemeasurable
  have hcomp_sq : ((fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ∘ fun y => s⁻¹ • y) =
      fun y => (s ^ 2)⁻¹ * ‖y‖ ^ 2 := by
    ext y
    simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      mul_pow, inv_pow]
  have hint_map : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (ν.map (fun y => s⁻¹ • y)) := by
    have hmeas_sq : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
        (ν.map (fun y => s⁻¹ • y)) :=
      (Continuous.pow (f := fun y : EuclideanSpace ℝ (Fin n) => ‖y‖)
        continuous_norm 2).aestronglyMeasurable
    rw [integrable_map_measure hmeas_sq hφ, hcomp_sq]
    exact h₂.const_mul _
  have hint_scale : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (scaleMeasure n s ν) :=
    hint_map.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint_scale, ?_⟩
  have hm_pos : 0 < (ν univ).toReal := measure_univ_toReal_pos hν
  have hsn_pos : 0 < s ^ n := pow_pos hs n
  have hm'_eq : (scaleMeasure n s ν univ).toReal = (ν univ).toReal / s ^ n :=
    scaleMeasure_univ_toReal hs ν
  let m := (ν univ).toReal
  let c := m⁻¹ • ∫ y, y ∂ν
  let V := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
  let ν' := scaleMeasure n s ν
  let m' := (ν' univ).toReal
  let c' := m'⁻¹ • ∫ y, y ∂ν'
  let V' := m'⁻¹ * ∫ y, ‖y - c'‖ ^ 2 ∂ν'
  have hc'_eq : c' = s⁻¹ • c := by
    dsimp only [c', m', ν']
    rw [hm'_eq]
    unfold scaleMeasure
    rw [integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hsn_pos.le),
      integral_map hφ (continuous_id' : Continuous fun x : EuclideanSpace ℝ (Fin n) => x).aestronglyMeasurable]
    rw [integral_smul, smul_smul, smul_smul]
    dsimp [c, m]
    rw [smul_smul]
    congr 1
    field_simp [hm_pos.ne', hsn_pos.ne', hs.ne']
  have hV'_eq : V' = V / s ^ 2 := by
    dsimp only [V', m', ν']
    rw [hm'_eq]
    unfold scaleMeasure
    have hmeas_sub : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin n) => ‖y - c'‖ ^ 2)
        (ν.map (fun y => s⁻¹ • y)) :=
      (Continuous.pow (f := fun y : EuclideanSpace ℝ (Fin n) => ‖y - c'‖)
        (continuous_id.sub continuous_const).norm 2).aestronglyMeasurable
    rw [integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hsn_pos.le),
      integral_map hφ hmeas_sub]
    simp only [smul_eq_mul, hc'_eq]
    have hnorm_sub : (fun x : EuclideanSpace ℝ (Fin n) => ‖s⁻¹ • x - s⁻¹ • c‖ ^ 2) =
        fun x => (s ^ 2)⁻¹ * ‖x - c‖ ^ 2 := by
      ext x
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow]
    rw [hnorm_sub, integral_const_mul]
    dsimp [V, m]
    field_simp [hm_pos.ne', hsn_pos.ne', hs.ne']
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm'_rpow : m' ^ (2 / (n : ℝ)) = m ^ (2 / (n : ℝ)) / s ^ 2 := by
    dsimp [m', ν']
    rw [hm'_eq, Real.div_rpow hm_pos.le hsn_pos.le, ← Real.rpow_natCast s n,
      ← Real.rpow_mul hs.le]
    congr 1
    have : (n : ℝ) * (2 / (n : ℝ)) = ((2 : ℕ) : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    rw [this, Real.rpow_natCast]
  have hr_eq : Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V)) =
      s * Real.sqrt (max 0 (m' ^ (2 / (n : ℝ)) - V')) := by
    rw [hm'_rpow, hV'_eq, ← sub_div]
    have hmax_div : max 0 ((m ^ (2 / (n : ℝ)) - V) / s ^ 2) =
        (max 0 (m ^ (2 / (n : ℝ)) - V)) / s ^ 2 := by
      rcases le_total 0 (m ^ (2 / (n : ℝ)) - V) with hge | hle
      · rw [max_eq_right hge, max_eq_right (div_nonneg hge (sq_nonneg s))]
      · rw [max_eq_left hle, max_eq_left (div_nonpos_of_nonpos_of_nonneg hle (sq_nonneg s)),
          zero_div]
    rw [hmax_div, Real.sqrt_div (le_max_left 0 _), Real.sqrt_sq hs.le]
    field_simp [hs.ne']
  unfold momentBallMeasure
  change Metric.ball c (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V))) =
    s • Metric.ball c' (Real.sqrt (max 0 (m' ^ (2 / (n : ℝ)) - V')))
  rw [smul_ball_eq hs, hc'_eq, smul_inv_smul₀ hs.ne', ← hr_eq]

/-! ### Finite `3r`-Vitali Greedy Covering & Unconditional Fixed-Dimension Moment-Ball Bound -/

open Classical in
/-- **Elementary Finite `3r`-Vitali Greedy Covering Lemma:**
For any finite index set `S: Finset ι` of positive-radius balls `B(c_i, r_i)` in a metric space,
there exists a pairwise-disjoint subcollection `D ⊆ S` whose `3 * r_i` enlargements cover every
ball `B(c_j, r_j)` (`j ∈ S`). -/
theorem finite_vitali_three_radius {X ι : Type*} [MetricSpace X] [DecidableEq ι]
    (S : Finset ι) (c : ι → X) (rad : ι → ℝ) (hrad : ∀ i ∈ S, 0 < rad i) :
    ∃ D ⊆ S,
      (D : Set ι).PairwiseDisjoint (fun i => Metric.ball (c i) (rad i)) ∧
      ∀ j ∈ S, ∃ i ∈ D, Metric.ball (c j) (rad j) ⊆ Metric.ball (c i) (3 * rad i) := by
  suffices ∀ k : ℕ, ∀ A : Finset ι, A.card = k → (∀ i ∈ A, 0 < rad i) →
      ∃ D ⊆ A,
        (D : Set ι).PairwiseDisjoint (fun i => Metric.ball (c i) (rad i)) ∧
        ∀ j ∈ A, ∃ i ∈ D, Metric.ball (c j) (rad j) ⊆ Metric.ball (c i) (3 * rad i) by
    exact this S.card S rfl hrad
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A hcard hArad
    rcases A.eq_empty_or_nonempty with rfl | hA_ne
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨i₀, hi₀A, hi₀_max⟩ := A.exists_max_image rad hA_ne
      let A' := A.filter (fun j =>
        Disjoint (Metric.ball (c i₀) (rad i₀)) (Metric.ball (c j) (rad j)))
      have hi₀_not_A' : i₀ ∉ A' := by
        intro hmem
        have hdisj := (Finset.mem_filter.mp hmem).2
        have hcenter : c i₀ ∈ Metric.ball (c i₀) (rad i₀) :=
          Metric.mem_ball_self (hArad i₀ hi₀A)
        exact Set.disjoint_left.mp hdisj hcenter hcenter
      have hA'_ssub : A' ⊂ A :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ A, fun heq => hi₀_not_A' (heq ▸ hi₀A)⟩
      have hA'_card : A'.card < k := hcard ▸ Finset.card_lt_card hA'_ssub
      obtain ⟨D', hD'A', hD'_disj, hD'_cov⟩ := ih A'.card hA'_card A' rfl
        (fun j hj => hArad j (Finset.mem_of_mem_filter j hj))
      refine ⟨insert i₀ D', Finset.insert_subset_iff.mpr ⟨hi₀A, hD'A'.trans hA'_ssub.subset⟩,
        ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine hD'_disj.insert fun j hjD' _ => ?_
        exact (Finset.mem_filter.mp (hD'A' hjD')).2
      · intro j hjA
        by_cases hjA' : j ∈ A'
        · obtain ⟨i, hiD', hsub⟩ := hD'_cov j hjA'
          exact ⟨i, Finset.mem_insert_of_mem hiD', hsub⟩
        · refine ⟨i₀, Finset.mem_insert_self i₀ D', ?_⟩
          have hnot_disj : ¬ Disjoint (Metric.ball (c i₀) (rad i₀)) (Metric.ball (c j) (rad j)) :=
            fun hd => hjA' (Finset.mem_filter.mpr ⟨hjA, hd⟩)
          obtain ⟨z, hz₀, hzj⟩ := Set.not_disjoint_iff.mp hnot_disj
          have hrj_le : rad j ≤ rad i₀ := hi₀_max j hjA
          intro x hxj
          rw [Metric.mem_ball] at hz₀ hzj hxj ⊢
          have h1 := dist_triangle x (c j) (c i₀)
          have h2 := dist_triangle (c j) z (c i₀)
          have h3 : dist (c j) z = dist z (c j) := dist_comm _ _
          linarith

/-- Markov lower bound on `(ν (Metric.ball c (2 * R))).toReal` whenever `momentBallMeasure n ν` is
nonempty (`V ≤ m ^ (2 / n)`): at least `(3 / 4) * m` of `ν`'s mass lies in `B(c, 2 * m ^ (1 / n))`. -/
theorem markov_momentBall_mass_ge {n : ℕ} (_hn : 0 < n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (h₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν)
    (hne_ball : (momentBallMeasure n ν).Nonempty) :
    let m : ℝ := (ν univ).toReal
    let c : EuclideanSpace ℝ (Fin n) := m⁻¹ • ∫ y, y ∂ν
    let R : ℝ := m ^ (1 / (n : ℝ))
    momentBallMeasure n ν ⊆ Metric.ball c (2 * R) ∧
      (3 / 4 : ℝ) * m ≤ (ν (Metric.ball c (2 * R))).toReal := by
  intro m c R
  have hm_pos : 0 < m := measure_univ_toReal_pos hν
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hm_pos _
  have hR_sq : R ^ 2 = m ^ (2 / (n : ℝ)) := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    congr 1; ring
  let V : ℝ := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
  have hV_nonneg : 0 ≤ V :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨x₀, hx₀⟩ := hne_ball
  unfold momentBallMeasure at hx₀
  have hr_pos : 0 < Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V)) := by
    have hdist_nonneg : 0 ≤ dist x₀ c := dist_nonneg
    have hlt : dist x₀ c < Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V)) :=
      Metric.mem_ball.mp hx₀
    linarith
  have hV_le_R2 : V ≤ R ^ 2 := by
    by_contra hgt
    push Not at hgt
    rw [hR_sq] at hgt
    have hmax0 : max 0 (m ^ (2 / (n : ℝ)) - V) = 0 := max_eq_left (by linarith)
    rw [hmax0, Real.sqrt_zero] at hr_pos
    exact lt_irrefl 0 hr_pos
  have hr_le_2R : Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V)) ≤ 2 * R := by
    have hmax_le : max 0 (m ^ (2 / (n : ℝ)) - V) ≤ R ^ 2 := by
      rw [hR_sq]
      exact max_le (Real.rpow_nonneg hm_pos.le _) (by linarith)
    have hr_le_R : Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V)) ≤ R := by
      rw [← Real.sqrt_sq hR_pos.le]
      exact Real.sqrt_le_sqrt hmax_le
    linarith
  have hsub_ball : momentBallMeasure n ν ⊆ Metric.ball c (2 * R) :=
    Metric.ball_subset_ball hr_le_2R
  refine ⟨hsub_ball, ?_⟩
  let B := Metric.ball c (2 * R)
  have hBc_meas : MeasurableSet Bᶜ := Metric.isOpen_ball.measurableSet.compl
  have hsq_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y - c‖ ^ 2) ν :=
    integrable_norm_sub_sq_of_integrable_norm_sq h₂ c
  have hmarkov : (4 * R ^ 2) * (ν Bᶜ).toReal ≤ m * R ^ 2 := by
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => 4 * R ^ 2) Bᶜ ν :=
      integrable_const (4 * R ^ 2)
    have hpt : ∀ y ∈ Bᶜ, 4 * R ^ 2 ≤ ‖y - c‖ ^ 2 := by
      intro y hy
      have hge : 2 * R ≤ ‖y - c‖ := by
        simpa [B, Metric.mem_ball, dist_eq_norm, not_lt] using hy
      have := pow_le_pow_left₀ (by positivity) hge 2
      linarith
    have h1 := setIntegral_mono_on hconst_int hsq_int.integrableOn hBc_meas hpt
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : ∫ y in Bᶜ, ‖y - c‖ ^ 2 ∂ν ≤ ∫ y, ‖y - c‖ ^ 2 ∂ν :=
      setIntegral_le_integral hsq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have h3 : ∫ y, ‖y - c‖ ^ 2 ∂ν = m * V := by
      dsimp [V]; rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
    have h4 : m * V ≤ m * R ^ 2 := mul_le_mul_of_nonneg_left hV_le_R2 hm_pos.le
    have h1' : (4 * R ^ 2) * (ν Bᶜ).toReal = (ν.real Bᶜ) * (4 * R ^ 2) := by
      rw [Measure.real, mul_comm]
    linarith
  have hcompl_le : (ν Bᶜ).toReal ≤ (1 / 4 : ℝ) * m := by
    have hpos4 : 0 < 4 * R ^ 2 := by positivity
    nlinarith
  have hpart : (ν B).toReal + (ν Bᶜ).toReal = m := by
    dsimp [m]
    rw [← ENNReal.toReal_add (measure_ne_top ν B) (measure_ne_top ν Bᶜ),
      measure_add_measure_compl Metric.isOpen_ball.measurableSet]
  linarith

open Classical in
/-- **Unconditional Fixed-Dimension Moment-Ball Union Bound (`(4 / 3) * 6 ^ n`):**
For ANY dimension `n ≥ 1`, ANY finite Borel measure `μ` on `ℝⁿ`, and ANY finite family `F` of
nonzero submeasures `ν ≤ μ` with integrable `‖y‖ ^ 2` (even WITHOUT laminarity or scale windows!),
`volume (⋃ ν ∈ F, momentBallMeasure n ν) ≤ ENNReal.ofReal ((4 / 3) * 6 ^ n) * vol(B(0, 1)) * μ univ`.
In particular, for `1 ≤ n ≤ 5`, `(4 / 3) * 6 ^ n ≤ 10368`, resolving the low-dimension regime
100% unconditionally without Melas's 1D constant. -/
theorem fixed_dim_momentBall_finset_le {n : ℕ} (hn : 0 < n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (F : Finset (Measure (EuclideanSpace ℝ (Fin n))))
    (hF : ∀ ν ∈ F, ν ≠ 0 ∧ ν ≤ μ ∧ Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν) :
    volume (⋃ ν ∈ F, momentBallMeasure n ν) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * (6 : ℝ) ^ n) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μ univ := by
  let F_act := F.filter (fun ν => (momentBallMeasure n ν).Nonempty)
  have hunion_eq : (⋃ ν ∈ F, momentBallMeasure n ν) = ⋃ ν ∈ F_act, momentBallMeasure n ν := by
    ext x
    simp only [mem_iUnion, Finset.mem_filter, F_act]
    constructor
    · rintro ⟨ν, hνF, hx⟩
      exact ⟨ν, ⟨hνF, ⟨x, hx⟩⟩, hx⟩
    · rintro ⟨ν, ⟨hνF, _⟩, hx⟩
      exact ⟨ν, hνF, hx⟩
  rw [hunion_eq]
  let c_of (ν : Measure (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
    (ν univ).toReal⁻¹ • ∫ y, y ∂ν
  let rad_of (ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
    2 * ((ν univ).toReal ^ (1 / (n : ℝ)))
  have hrad_pos : ∀ ν ∈ F_act, 0 < rad_of ν := by
    intro ν hν
    have hνF := (Finset.mem_filter.mp hν).1
    have : IsFiniteMeasure ν := ⟨((hF ν hνF).2.1 univ).trans_lt (measure_lt_top μ univ)⟩
    have hm_pos := measure_univ_toReal_pos (hF ν hνF).1
    dsimp [rad_of]
    positivity
  obtain ⟨D, hDF_act, hD_disj, hD_cov⟩ :=
    finite_vitali_three_radius F_act c_of rad_of hrad_pos
  have hcover_6 :
      (⋃ ν ∈ F_act, momentBallMeasure n ν) ⊆
        ⋃ ν ∈ D, Metric.ball (c_of ν) (6 * ((ν univ).toReal ^ (1 / (n : ℝ)))) := by
    intro x hx
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨ν', hν'act, hxν'⟩
    rcases Finset.mem_filter.mp hν'act with ⟨hν'F, hne_ν'⟩
    obtain ⟨hν'_ne, _, hν'_int⟩ := hF ν' hν'F
    have : IsFiniteMeasure ν' :=
      ⟨((hF ν' hν'F).2.1 univ).trans_lt (measure_lt_top μ univ)⟩
    have hsub2 := (markov_momentBall_mass_ge hn ν' hν'_ne hν'_int hne_ν').1
    obtain ⟨ν, hνD, hsub3⟩ := hD_cov ν' hν'act
    refine ⟨ν, hνD, ?_⟩
    have h3_eq : 3 * rad_of ν = 6 * ((ν univ).toReal ^ (1 / (n : ℝ))) := by
      dsimp [rad_of]; ring
    rw [← h3_eq]
    exact hsub3 (hsub2 hxν')
  have hmass_sum_D :
      (∑ ν ∈ D, (ν univ).toReal) ≤ (4 / 3 : ℝ) * (μ univ).toReal := by
    have hdisj_meas :
        (∑ ν ∈ D, μ (Metric.ball (c_of ν) (rad_of ν))) ≤ μ univ := by
      rw [← measure_biUnion_finset hD_disj (fun _ _ => Metric.isOpen_ball.measurableSet)]
      exact measure_mono (subset_univ _)
    have hsum_toReal :
        ∑ ν ∈ D, (μ (Metric.ball (c_of ν) (rad_of ν))).toReal ≤ (μ univ).toReal := by
      rw [← ENNReal.toReal_sum (fun ν _ => measure_ne_top μ _)]
      exact ENNReal.toReal_mono (measure_ne_top μ univ) hdisj_meas
    have heach : ∀ ν ∈ D,
        (3 / 4 : ℝ) * (ν univ).toReal ≤ (μ (Metric.ball (c_of ν) (rad_of ν))).toReal := by
      intro ν hνD
      have hνact := hDF_act hνD
      rcases Finset.mem_filter.mp hνact with ⟨hνF, hne_ν⟩
      obtain ⟨hν_ne, hν_le, hν_int⟩ := hF ν hνF
      have : IsFiniteMeasure ν := ⟨(hν_le univ).trans_lt (measure_lt_top μ univ)⟩
      have hmk := (markov_momentBall_mass_ge hn ν hν_ne hν_int hne_ν).2
      have hmono_B : (ν (Metric.ball (c_of ν) (rad_of ν))).toReal ≤
          (μ (Metric.ball (c_of ν) (rad_of ν))).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (hν_le _)
      exact hmk.trans hmono_B
    have hsum_34 : (3 / 4 : ℝ) * (∑ ν ∈ D, (ν univ).toReal) ≤
        ∑ ν ∈ D, (μ (Metric.ball (c_of ν) (rad_of ν))).toReal := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum heach
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hvol_each : ∀ ν ∈ D,
      volume (Metric.ball (c_of ν) (6 * ((ν univ).toReal ^ (1 / (n : ℝ))))) =
        (ENNReal.ofReal ((6 : ℝ) ^ n) * V1) * ENNReal.ofReal ((ν univ).toReal) := by
    intro ν hνD
    have hνF := (Finset.mem_filter.mp (hDF_act hνD)).1
    have : IsFiniteMeasure ν := ⟨((hF ν hνF).2.1 univ).trans_lt (measure_lt_top μ univ)⟩
    have hm_pos := measure_univ_toReal_pos (hF ν hνF).1
    have hR_pow : ((ν univ).toReal ^ (1 / (n : ℝ))) ^ n = (ν univ).toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    rw [volume_ball_eq_V1_mul_pow hn _ (by positivity), mul_pow, hR_pow,
      ENNReal.ofReal_mul (by positivity)]
    ring
  calc
    volume (⋃ ν ∈ F_act, momentBallMeasure n ν)
        ≤ volume (⋃ ν ∈ D, Metric.ball (c_of ν) (6 * ((ν univ).toReal ^ (1 / (n : ℝ))))) :=
      measure_mono hcover_6
    _ ≤ ∑ ν ∈ D, volume (Metric.ball (c_of ν) (6 * ((ν univ).toReal ^ (1 / (n : ℝ))))) :=
      measure_biUnion_finset_le D _
    _ = ∑ ν ∈ D, (ENNReal.ofReal ((6 : ℝ) ^ n) * V1) * ENNReal.ofReal ((ν univ).toReal) :=
      Finset.sum_congr rfl hvol_each
    _ = (ENNReal.ofReal ((6 : ℝ) ^ n) * V1) * ∑ ν ∈ D, ENNReal.ofReal ((ν univ).toReal) :=
      (Finset.mul_sum _ _ _).symm
    _ = (ENNReal.ofReal ((6 : ℝ) ^ n) * V1) * ENNReal.ofReal (∑ ν ∈ D, (ν univ).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    _ ≤ (ENNReal.ofReal ((6 : ℝ) ^ n) * V1) * ENNReal.ofReal ((4 / 3 : ℝ) * (μ univ).toReal) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hmass_sum_D)
    _ = ENNReal.ofReal ((4 / 3 : ℝ) * (6 : ℝ) ^ n) * V1 * μ univ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (measure_ne_top μ univ),
        ENNReal.ofReal_mul (by norm_num)]
      ring

theorem volume_smul_set_eq {n : ℕ} {s : ℝ} (hs : 0 < s)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    volume (s • U) = ENNReal.ofReal (s ^ n) * volume U := by
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [Measure.addHaar_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n))) hs.le,
    hfinrank]

open Classical in
/-- **Master Reduction from Arbitrary Laminar Families & Arbitrary `R_min > 0` to Finite Unit-Scale Rooted Families:**
Reduces the windowed moment-ball union bound on an arbitrary (possibly uncountable) laminar family
`𝒯` at scale `[R_min, W * R_min]` to finite laminar families `𝒲` rooted at `r ∈ 𝒲` at unit scale `[1, W]`. -/
theorem windowed_laminar_reduction_to_unit_roots {n : ℕ} (hn : 0 < n)
    {C_win : ℝ} (_hC : 0 ≤ C_win)
    (Q : Set (Measure (EuclideanSpace ℝ (Fin n))) → Prop)
    (hQ_mono : ∀ {A B : Set (Measure (EuclideanSpace ℝ (Fin n)))}, A ⊆ B → Q B → Q A)
    (hQ_scale : ∀ {s : ℝ}, 0 < s → ∀ {A : Set (Measure (EuclideanSpace ℝ (Fin n)))},
      Q A → Q (scaleMeasure n s '' A))
    (h_unit_root : ∀ (W : ℝ), 1 ≤ W →
      W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))) →
      ∀ (r : Measure (EuclideanSpace ℝ (Fin n))), IsFiniteMeasure r → r ≠ 0 →
        1 ≤ (r univ).toReal ^ (1 / (n : ℝ)) → (r univ).toReal ^ (1 / (n : ℝ)) ≤ W →
        Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) r →
      ∀ (𝒲 : Finset (Measure (EuclideanSpace ℝ (Fin n)))),
        r ∈ 𝒲 →
        Q (𝒲 : Set (Measure (EuclideanSpace ℝ (Fin n)))) →
        (∀ ν ∈ 𝒲, ν ≠ 0 ∧ ν ≤ r ∧
          1 ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧ (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W ∧
          Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν) →
        (∀ ν₁ ∈ 𝒲, ∀ ν₂ ∈ 𝒲, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) →
        volume (⋃ ν ∈ 𝒲, momentBallMeasure n ν) ≤
          ENNReal.ofReal C_win * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * r univ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    {R_min W : ℝ} (hR : 0 < R_min) (hW₀ : 1 ≤ W)
    (hW₁ : W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))))
    (𝒯 : Set (Measure (EuclideanSpace ℝ (Fin n)))) (hQ𝒯 : Q 𝒯)
    (h𝒯_sub : ∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ)
    (h𝒯_lam : ∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) :
    volume (⋃ (ν ∈ 𝒯)
      (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
           (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
      (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
      momentBallMeasure n ν) ≤
      ENNReal.ofReal C_win * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μ univ := by
  let P (ν : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
    ν ∈ 𝒯 ∧
      (R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
        (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν
  have hunion_eq :
      (⋃ (ν ∈ 𝒯)
        (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
             (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
        (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
        momentBallMeasure n ν) =
      ⋃ (ν : Measure (EuclideanSpace ℝ (Fin n))) (_ : P ν), momentBallMeasure n ν := by
    ext x; simp only [mem_iUnion, P]; tauto
  rw [hunion_eq]
  refine open_biUnion_measure_le_of_finset P (momentBallMeasure n)
    (fun _ _ => Metric.isOpen_ball) _ fun F hFP => ?_
  let μ' := scaleMeasure n R_min μ
  let F' := F.image (scaleMeasure n R_min)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hRn_pos : 0 < R_min ^ n := pow_pos hR n
  have hsmul_union :
      (⋃ ν ∈ F, momentBallMeasure n ν) = R_min • ⋃ ν' ∈ F', momentBallMeasure n ν' := by
    ext x
    simp only [mem_iUnion, Set.mem_smul_set, Finset.mem_image, F']
    constructor
    · rintro ⟨ν, hνF, hx⟩
      obtain ⟨hνT, _, hν₂⟩ := hFP ν hνF
      obtain ⟨hν_ne, hν_le⟩ := h𝒯_sub ν hνT
      have : IsFiniteMeasure ν := ⟨(hν_le univ).trans_lt (measure_lt_top μ univ)⟩
      have hmb := (scaleMeasure_integrable_and_momentBall hn hR ν hν_ne hν₂).2
      rw [hmb] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨scaleMeasure n R_min ν, ⟨ν, hνF, rfl⟩, hy⟩, rfl⟩
    · rintro ⟨y, ⟨_, ⟨ν, hνF, rfl⟩, hy⟩, rfl⟩
      obtain ⟨hνT, _, hν₂⟩ := hFP ν hνF
      obtain ⟨hν_ne, hν_le⟩ := h𝒯_sub ν hνT
      have : IsFiniteMeasure ν := ⟨(hν_le univ).trans_lt (measure_lt_top μ univ)⟩
      have hmb := (scaleMeasure_integrable_and_momentBall hn hR ν hν_ne hν₂).2
      refine ⟨ν, hνF, ?_⟩
      rw [hmb]
      exact ⟨y, hy, rfl⟩
  have hF'_props : ∀ ν' ∈ F', ν' ≠ 0 ∧ ν' ≤ μ' ∧
      1 ≤ (ν' univ).toReal ^ (1 / (n : ℝ)) ∧ (ν' univ).toReal ^ (1 / (n : ℝ)) ≤ W ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν' := by
    intro ν' hν'
    rcases Finset.mem_image.mp hν' with ⟨ν, hνF, rfl⟩
    obtain ⟨hνT, ⟨hR_low, hR_high⟩, hν₂⟩ := hFP ν hνF
    obtain ⟨hν_ne, hν_le⟩ := h𝒯_sub ν hνT
    have : IsFiniteMeasure ν := ⟨(hν_le univ).trans_lt (measure_lt_top μ univ)⟩
    have hm_pos : 0 < (ν univ).toReal := measure_univ_toReal_pos hν_ne
    have hscale_rpow : (scaleMeasure n R_min ν univ).toReal ^ (1 / (n : ℝ)) =
        (ν univ).toReal ^ (1 / (n : ℝ)) / R_min := by
      rw [scaleMeasure_univ_toReal hR ν, Real.div_rpow hm_pos.le hRn_pos.le,
        ← Real.rpow_natCast R_min n, ← Real.rpow_mul hR.le, mul_one_div_cancel hn_pos.ne',
        Real.rpow_one]
    refine ⟨(scaleMeasure_ne_zero_iff hR).mpr hν_ne, scaleMeasure_mono R_min hν_le, ?_, ?_,
      (scaleMeasure_integrable_and_momentBall hn hR ν hν_ne hν₂).1⟩
    · rw [hscale_rpow, one_le_div hR]; exact hR_low
    · rw [hscale_rpow, div_le_iff₀ hR]; exact hR_high
  have hF'_lam : ∀ ν₁' ∈ F', ∀ ν₂' ∈ F', ¬(ν₁' ≤ ν₂') → ¬(ν₂' ≤ ν₁') →
      ν₁'.MutuallySingular ν₂' := by
    intro ν₁' h1 ν₂' h2 hn12 hn21
    rcases Finset.mem_image.mp h1 with ⟨ν₁, hν₁F, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨ν₂, hν₂F, rfl⟩
    exact scaleMeasure_mutuallySingular hR (h𝒯_lam ν₁ (hFP ν₁ hν₁F).1 ν₂ (hFP ν₂ hν₂F).1
      (fun h => hn12 (scaleMeasure_mono R_min h))
      (fun h => hn21 (scaleMeasure_mono R_min h)))
  have hQF' : Q (F' : Set (Measure (EuclideanSpace ℝ (Fin n)))) := by
    have hsub_img : (F' : Set (Measure (EuclideanSpace ℝ (Fin n)))) ⊆ scaleMeasure n R_min '' 𝒯 := by
      intro ν' hν'
      rcases Finset.mem_image.mp hν' with ⟨ν, hνF, rfl⟩
      exact ⟨ν, (hFP ν hνF).1, rfl⟩
    exact hQ_mono hsub_img (hQ_scale hR hQ𝒯)
  let M := F'.filter (fun r => ∀ ν' ∈ F', r ≤ ν' → ν' = r)
  have hcover_M :
      (⋃ ν' ∈ F', momentBallMeasure n ν') ⊆
        ⋃ r ∈ M, ⋃ ν' ∈ F'.filter (fun ν' => ν' ≤ r), momentBallMeasure n ν' := by
    intro x hx
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨ν', hν'F', hxν'⟩
    obtain ⟨r, hrF', hle, hmax⟩ := finset_exists_le_maximal F' hν'F'
    exact ⟨r, Finset.mem_filter.mpr ⟨hrF', hmax⟩, ν',
      Finset.mem_filter.mpr ⟨hν'F', hle⟩, hxν'⟩
  have hM_sum : (∑ r ∈ M, r univ) ≤ μ' univ := by
    have hM_le : ∀ r ∈ M, r ≤ μ' := fun r hr => (hF'_props r (Finset.mem_filter.mp hr).1).2.1
    have hM_sing : (M : Set (Measure (EuclideanSpace ℝ (Fin n)))).Pairwise Measure.MutuallySingular := by
      intro r₁ hr₁ r₂ hr₂ hne
      rcases Finset.mem_filter.mp hr₁ with ⟨hr₁F', hmax₁⟩
      rcases Finset.mem_filter.mp hr₂ with ⟨hr₂F', hmax₂⟩
      exact hF'_lam r₁ hr₁F' r₂ hr₂F'
        (fun h => hne (hmax₁ r₂ hr₂F' h).symm)
        (fun h => hne (hmax₂ r₁ hr₁F' h))
    exact sum_mutuallySingular_apply_le hM_le hM_sing univ
  set V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hr_bound : ∀ r ∈ M,
      volume (⋃ ν' ∈ F'.filter (fun ν' => ν' ≤ r), momentBallMeasure n ν') ≤
        (ENNReal.ofReal C_win * V1) * r univ := by
    intro r hrM
    have hrF' := (Finset.mem_filter.mp hrM).1
    obtain ⟨hr_ne, hr_le, hr1, hrW, hr₂⟩ := hF'_props r hrF'
    have hfin_r : IsFiniteMeasure r := ⟨(hr_le univ).trans_lt (measure_lt_top μ' univ)⟩
    let 𝒲_r := F'.filter (fun ν' => ν' ≤ r)
    have hr_mem : r ∈ 𝒲_r := Finset.mem_filter.mpr ⟨hrF', le_rfl⟩
    have hQ_r : Q (𝒲_r : Set (Measure (EuclideanSpace ℝ (Fin n)))) :=
      hQ_mono (by intro x hx; exact (Finset.mem_filter.mp hx).1) hQF'
    exact h_unit_root W hW₀ hW₁ r hfin_r hr_ne hr1 hrW hr₂ 𝒲_r hr_mem hQ_r
      (fun ν' hν' => by
        rcases Finset.mem_filter.mp hν' with ⟨hν'F', hle_r⟩
        obtain ⟨hne, _, h1, hW, h2⟩ := hF'_props ν' hν'F'
        exact ⟨hne, hle_r, h1, hW, h2⟩)
      (fun ν₁' h1 ν₂' h2 =>
        hF'_lam ν₁' (Finset.mem_filter.mp h1).1 ν₂' (Finset.mem_filter.mp h2).1)
  have hF'_vol :
      volume (⋃ ν' ∈ F', momentBallMeasure n ν') ≤ (ENNReal.ofReal C_win * V1) * μ' univ := by
    calc
      volume (⋃ ν' ∈ F', momentBallMeasure n ν')
          ≤ volume (⋃ r ∈ M, ⋃ ν' ∈ F'.filter (fun ν' => ν' ≤ r), momentBallMeasure n ν') :=
        measure_mono hcover_M
      _ ≤ ∑ r ∈ M, volume (⋃ ν' ∈ F'.filter (fun ν' => ν' ≤ r), momentBallMeasure n ν') :=
        measure_biUnion_finset_le M _
      _ ≤ ∑ r ∈ M, (ENNReal.ofReal C_win * V1) * r univ := Finset.sum_le_sum hr_bound
      _ = (ENNReal.ofReal C_win * V1) * ∑ r ∈ M, r univ := (Finset.mul_sum _ _ _).symm
      _ ≤ (ENNReal.ofReal C_win * V1) * μ' univ := mul_le_mul' le_rfl hM_sum
  rw [hsmul_union, volume_smul_set_eq hR]
  calc
    ENNReal.ofReal (R_min ^ n) * volume (⋃ ν' ∈ F', momentBallMeasure n ν')
        ≤ ENNReal.ofReal (R_min ^ n) * ((ENNReal.ofReal C_win * V1) * μ' univ) :=
      mul_le_mul' le_rfl hF'_vol
    _ = ENNReal.ofReal C_win * V1 * μ univ := by
      dsimp [μ']
      rw [scaleMeasure_univ]
      have hcancel : ENNReal.ofReal (R_min ^ n) * ENNReal.ofReal ((R_min ^ n)⁻¹) = 1 := by
        rw [← ENNReal.ofReal_mul hRn_pos.le, mul_inv_cancel₀ hRn_pos.ne', ENNReal.ofReal_one]
      calc
        ENNReal.ofReal (R_min ^ n) * ((ENNReal.ofReal C_win * V1) *
            (ENNReal.ofReal ((R_min ^ n)⁻¹) * μ univ))
            = (ENNReal.ofReal (R_min ^ n) * ENNReal.ofReal ((R_min ^ n)⁻¹)) *
                (ENNReal.ofReal C_win * V1 * μ univ) := by ring
        _ = ENNReal.ofReal C_win * V1 * μ univ := by rw [hcancel, one_mul]

end MeasureRescalingAndVitali

/-! ## 8. Unconditional Octave-Separated Laminar `O(1)` Windowed Tree Theorem
& Plain Headline `UnconditionalWindowedTreeLemma` -/

section OctaveSeparatedAndHeadlineTreeLemma

namespace BinMeasureTree

/-- Preorder list of all subtrees of a `BinMeasureTree`. -/
def allSubtrees {E : Type*} [MeasurableSpace E] :
    BinMeasureTree E → List (BinMeasureTree E)
  | .leaf ν => [.leaf ν]
  | .node L R => (.node L R) :: (allSubtrees L ++ allSubtrees R)

theorem self_mem_allSubtrees {E : Type*} [MeasurableSpace E] (T : BinMeasureTree E) :
    T ∈ T.allSubtrees := by
  cases T <;> simp [allSubtrees]

theorem allSubtrees_subset_of_mem {E : Type*} [MeasurableSpace E]
    {T U : BinMeasureTree E} (hU : U ∈ T.allSubtrees) :
    ∀ V ∈ U.allSubtrees, V ∈ T.allSubtrees := by
  induction T with
  | leaf ν =>
    simp only [allSubtrees, List.mem_singleton] at hU
    subst hU; exact fun _ h => h
  | node L R ihL ihR =>
    simp only [allSubtrees, List.mem_cons, List.mem_append] at hU
    rcases hU with rfl | hL | hR
    · exact fun _ h => h
    · exact fun V hV => List.mem_cons_of_mem _ (List.mem_append_left _ (ihL hL V hV))
    · exact fun V hV => List.mem_cons_of_mem _ (List.mem_append_right _ (ihR hR V hV))

/-- Structural node count of a `BinMeasureTree` (independent of `MeasurableSpace` instances). -/
def treeSize {E : Type*} [MeasurableSpace E] : BinMeasureTree E → ℕ
  | .leaf _ => 1
  | .node L R => 1 + treeSize L + treeSize R

theorem treeSize_pos {E : Type*} [MeasurableSpace E] (T : BinMeasureTree E) :
    0 < T.treeSize := by
  cases T <;> simp [treeSize]

theorem treeSize_mem_allSubtrees_le {E : Type*} [MeasurableSpace E]
    (T : BinMeasureTree E) {U : BinMeasureTree E} (hU : U ∈ T.allSubtrees) :
    U.treeSize ≤ T.treeSize := by
  induction T with
  | leaf ν =>
    simp only [allSubtrees, List.mem_singleton] at hU
    subst hU; exact le_rfl
  | node L R ihL ihR =>
    simp only [allSubtrees, List.mem_cons, List.mem_append, treeSize] at hU ⊢
    rcases hU with rfl | hL | hR
    · exact le_rfl
    · have := ihL hL; omega
    · have := ihR hR; omega

theorem allSubtrees_valid_and_le {n : ℕ}
    {T : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hT : T.Valid)
    {U : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hU : U ∈ T.allSubtrees) :
    U.Valid ∧ U.rootMeasure ≤ T.rootMeasure := by
  induction T with
  | leaf ν =>
    simp only [allSubtrees, List.mem_singleton] at hU
    subst hU; exact ⟨hT, le_rfl⟩
  | node L R ihL ihR =>
    simp only [allSubtrees, List.mem_cons, List.mem_append] at hU
    rcases hU with rfl | hL | hR
    · exact ⟨hT, le_rfl⟩
    · obtain ⟨hv, hle⟩ := ihL hT.1 hL
      exact ⟨hv, hle.trans (Measure.le_add_right le_rfl)⟩
    · obtain ⟨hv, hle⟩ := ihR hT.2 hR
      exact ⟨hv, hle.trans (Measure.le_add_left le_rfl)⟩

theorem nodeMeasures_eq_map_allSubtrees {E : Type*} [MeasurableSpace E]
    (T : BinMeasureTree E) :
    T.nodeMeasures = T.allSubtrees.map rootMeasure := by
  induction T with
  | leaf ν => rfl
  | node L R ihL ihR =>
    simp [nodeMeasures, allSubtrees, ihL, ihR]

theorem allNodes_toMomentTree_eq_map {n : ℕ}
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n))) :
    T.toMomentTree.allNodes = T.allSubtrees.map toMomentTree := by
  induction T with
  | leaf ν => rfl
  | node L R ihL ihR =>
    simp [toMomentTree, BinMomentTree.allNodes, allSubtrees, ihL, ihR]

theorem momentBall_toMomentTree_eq {n : ℕ}
    {U : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hU : U.Valid) :
    U.toMomentTree.momentBall n = momentBallMeasure n U.rootMeasure ∧
      U.toMomentTree.momentScale n = (U.rootMeasure univ).toReal ^ (1 / (n : ℝ)) := by
  obtain ⟨_, _, _, _, hm, hc, hV⟩ := toMomentTree_spec hU
  refine ⟨?_, ?_⟩
  · unfold BinMomentTree.momentBall BinMomentTree.momentRadius momentBallMeasure
    rw [hm, hc, hV]
  · unfold BinMomentTree.momentScale
    rw [hm]

/-- Rescaling all leaf measures of a `BinMeasureTree` simultaneously by `scaleMeasure n s`. -/
noncomputable def rescaleMeasure (n : ℕ) (s : ℝ) :
    BinMeasureTree (EuclideanSpace ℝ (Fin n)) → BinMeasureTree (EuclideanSpace ℝ (Fin n))
  | .leaf ν => .leaf (scaleMeasure n s ν)
  | .node L R => .node (rescaleMeasure n s L) (rescaleMeasure n s R)

theorem rescaleMeasure_spec {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {T : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hT : T.Valid) :
    (T.rescaleMeasure n s).Valid ∧
      (T.rescaleMeasure n s).rootMeasure = scaleMeasure n s T.rootMeasure ∧
      (T.rescaleMeasure n s).toMomentTree = T.toMomentTree.rescale n s ∧
      (T.rescaleMeasure n s).allSubtrees = T.allSubtrees.map (rescaleMeasure n s) := by
  induction T with
  | leaf ν =>
    obtain ⟨hfin, hne, h₂⟩ := hT
    have : IsFiniteMeasure ν := hfin
    have hfin' : IsFiniteMeasure (scaleMeasure n s ν) := inferInstance
    have hne' : scaleMeasure n s ν ≠ 0 := (scaleMeasure_ne_zero_iff hs).mpr hne
    have h₂' := (scaleMeasure_integrable_and_momentBall hn hs ν hne h₂).1
    have hv' : (BinMeasureTree.leaf (scaleMeasure n s ν)).Valid := ⟨hfin', hne', h₂'⟩
    refine ⟨hv', rfl, ?_, rfl⟩
    dsimp [rescaleMeasure, toMomentTree, BinMomentTree.rescale]
    congr 1
    · exact scaleMeasure_univ_toReal hs ν
    · have hφ : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) => s⁻¹ • y) ν :=
        (measurable_const_smul s⁻¹).aemeasurable
      have hm_pos : 0 < (ν univ).toReal := measure_univ_toReal_pos hne
      have hsn_pos : 0 < s ^ n := pow_pos hs n
      rw [scaleMeasure_univ_toReal hs ν]
      unfold scaleMeasure
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hsn_pos.le),
        integral_map hφ (continuous_id' : Continuous fun x : EuclideanSpace ℝ (Fin n) => x).aestronglyMeasurable]
      rw [integral_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      field_simp [hm_pos.ne', hsn_pos.ne', hs.ne']
    · have hφ : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) => s⁻¹ • y) ν :=
        (measurable_const_smul s⁻¹).aemeasurable
      have hm_pos : 0 < (ν univ).toReal := measure_univ_toReal_pos hne
      have hsn_pos : 0 < s ^ n := pow_pos hs n
      let c := (ν univ).toReal⁻¹ • ∫ y, y ∂ν
      have hc'_eq : (scaleMeasure n s ν univ).toReal⁻¹ • ∫ y, y ∂(scaleMeasure n s ν) =
          s⁻¹ • c := by
        rw [scaleMeasure_univ_toReal hs ν]
        unfold scaleMeasure
        rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hsn_pos.le),
          integral_map hφ (continuous_id' : Continuous fun x : EuclideanSpace ℝ (Fin n) => x).aestronglyMeasurable]
        rw [integral_smul, smul_smul, smul_smul]
        dsimp [c]
        rw [smul_smul]
        congr 1
        field_simp [hm_pos.ne', hsn_pos.ne', hs.ne']
      rw [hc'_eq, scaleMeasure_univ_toReal hs ν]
      unfold scaleMeasure
      have hmeas_sub : AEStronglyMeasurable
          (fun y : EuclideanSpace ℝ (Fin n) => ‖y - s⁻¹ • c‖ ^ 2)
          (ν.map (fun y => s⁻¹ • y)) :=
        (Continuous.pow (f := fun y : EuclideanSpace ℝ (Fin n) => ‖y - s⁻¹ • c‖)
          (continuous_id.sub continuous_const).norm 2).aestronglyMeasurable
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hsn_pos.le),
        integral_map hφ hmeas_sub]
      simp only [smul_eq_mul]
      have hnorm_sub : (fun x : EuclideanSpace ℝ (Fin n) => ‖s⁻¹ • x - s⁻¹ • c‖ ^ 2) =
          fun x => (s ^ 2)⁻¹ * ‖x - c‖ ^ 2 := by
        ext x
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow]
      rw [hnorm_sub, integral_const_mul]
      dsimp [c]
      field_simp [hm_pos.ne', hsn_pos.ne', hs.ne']
  | node L R ihL ihR =>
    obtain ⟨hvL, hrmL, htmL, hallL⟩ := ihL hT.1
    obtain ⟨hvR, hrmR, htmR, hallR⟩ := ihR hT.2
    refine ⟨⟨hvL, hvR⟩, ?_, ?_, ?_⟩
    · dsimp [rescaleMeasure, rootMeasure]
      rw [hrmL, hrmR, scaleMeasure_add]
    · dsimp [rescaleMeasure, toMomentTree, BinMomentTree.rescale]
      rw [htmL, htmR]
    · simp [rescaleMeasure, allSubtrees, hallL, hallR]

/-- Stopping frontiers and epoch selectors lifted to `BinMeasureTree` via `toMomentTree`. -/
noncomputable def fullFrontierM {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool) :
    BinMeasureTree (EuclideanSpace ℝ (Fin n)) → List (BinMeasureTree (EuclideanSpace ℝ (Fin n)))
  | .leaf ν => [.leaf ν]
  | .node L R =>
      if stop (BinMomentTree.node L.toMomentTree R.toMomentTree) then [.node L R]
      else fullFrontierM stop L ++ fullFrontierM stop R

noncomputable def stoppedFrontierM {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool) :
    BinMeasureTree (EuclideanSpace ℝ (Fin n)) → List (BinMeasureTree (EuclideanSpace ℝ (Fin n)))
  | .leaf ν =>
      if stop ((BinMeasureTree.leaf ν).toMomentTree) then [.leaf ν] else []
  | .node L R =>
      if stop (BinMomentTree.node L.toMomentTree R.toMomentTree) then [.node L R]
      else stoppedFrontierM stop L ++ stoppedFrontierM stop R

noncomputable def unstoppedNodesM {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool) :
    BinMeasureTree (EuclideanSpace ℝ (Fin n)) → List (BinMeasureTree (EuclideanSpace ℝ (Fin n)))
  | .leaf ν =>
      if stop ((BinMeasureTree.leaf ν).toMomentTree) then [] else [.leaf ν]
  | .node L R =>
      if stop (BinMomentTree.node L.toMomentTree R.toMomentTree) then []
      else (.node L R) :: (unstoppedNodesM stop L ++ unstoppedNodesM stop R)

theorem fullFrontierM_map_toMomentTree {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n))) :
    (T.fullFrontierM stop).map toMomentTree = T.toMomentTree.fullFrontier stop := by
  induction T with
  | leaf ν => rfl
  | node L R ihL ihR =>
    dsimp [fullFrontierM, toMomentTree, BinMomentTree.fullFrontier]
    cases h : stop (BinMomentTree.node L.toMomentTree R.toMomentTree)
    · simp [ihL, ihR]
    · rfl

theorem stoppedFrontierM_map_toMomentTree {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n))) :
    (T.stoppedFrontierM stop).map toMomentTree = T.toMomentTree.stoppedFrontier stop := by
  induction T with
  | leaf ν =>
    cases h : stop ((BinMeasureTree.leaf ν).toMomentTree) <;>
      { dsimp [stoppedFrontierM, toMomentTree, BinMomentTree.stoppedFrontier] at h ⊢; simp [h, toMomentTree] }
  | node L R ihL ihR =>
    cases h : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) <;>
      simp [stoppedFrontierM, toMomentTree, BinMomentTree.stoppedFrontier, h, ihL, ihR]

theorem unstoppedNodesM_map_toMomentTree {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n))) :
    (T.unstoppedNodesM stop).map toMomentTree = T.toMomentTree.unstoppedNodes stop := by
  induction T with
  | leaf ν =>
    cases h : stop ((BinMeasureTree.leaf ν).toMomentTree) <;>
      { dsimp [unstoppedNodesM, toMomentTree, BinMomentTree.unstoppedNodes] at h ⊢; simp [h, toMomentTree] }
  | node L R ihL ihR =>
    cases h : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) <;>
      simp [unstoppedNodesM, toMomentTree, BinMomentTree.unstoppedNodes, h, ihL, ihR]

theorem stoppedFrontierM_eq_filter_fullFrontierM {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n))) :
    T.stoppedFrontierM stop = (T.fullFrontierM stop).filter (fun U => stop U.toMomentTree) := by
  induction T with
  | leaf ν =>
    dsimp [stoppedFrontierM, fullFrontierM]
    cases h : stop ((BinMeasureTree.leaf ν).toMomentTree) <;> simp [h]
  | node L R ihL ihR =>
    dsimp [stoppedFrontierM, fullFrontierM]
    cases h : stop (BinMomentTree.node L.toMomentTree R.toMomentTree)
    · simp [ihL, ihR]
    · simp [toMomentTree, h]

theorem mem_fullFrontierM_mem_allSubtrees {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n)))
    {U : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hU : U ∈ T.fullFrontierM stop) :
    U ∈ T.allSubtrees := by
  induction T with
  | leaf ν =>
    dsimp [fullFrontierM] at hU
    simpa [allSubtrees] using hU
  | node L R ihL ihR =>
    dsimp [fullFrontierM] at hU
    split_ifs at hU
    · simp only [List.mem_singleton] at hU; subst hU; exact self_mem_allSubtrees _
    · rcases List.mem_append.mp hU with hL | hR
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihL hL))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihR hR))

theorem mem_unstoppedNodesM_mem_allSubtrees {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n)))
    {U : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hU : U ∈ T.unstoppedNodesM stop) :
    U ∈ T.allSubtrees ∧ stop U.toMomentTree = false := by
  induction T with
  | leaf ν =>
    dsimp [unstoppedNodesM] at hU
    split_ifs at hU with h
    · exact False.elim (List.not_mem_nil hU)
    · simp only [List.mem_singleton] at hU
      subst hU
      exact ⟨self_mem_allSubtrees _, Bool.eq_false_iff.mpr h⟩
  | node L R ihL ihR =>
    dsimp [unstoppedNodesM] at hU
    split_ifs at hU with h
    · exact False.elim (List.not_mem_nil hU)
    · simp only [List.mem_cons, List.mem_append] at hU
      rcases hU with rfl | hL | hR
      · exact ⟨self_mem_allSubtrees _, Bool.eq_false_iff.mpr h⟩
      · exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (ihL hL).1), (ihL hL).2⟩
      · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (ihR hR).1), (ihR hR).2⟩

theorem allSubtrees_mem_unstopped_or_stoppedFrontierM {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n)))
    {V : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hV : V ∈ T.allSubtrees) :
    V ∈ T.unstoppedNodesM stop ∨
      ∃ U ∈ T.stoppedFrontierM stop, V ∈ U.allSubtrees := by
  induction T with
  | leaf ν =>
    simp only [allSubtrees, List.mem_singleton] at hV
    subst hV
    dsimp [unstoppedNodesM, stoppedFrontierM]
    split_ifs
    · right; exact ⟨.leaf ν, List.mem_singleton_self _, self_mem_allSubtrees _⟩
    · left; exact List.mem_singleton_self _
  | node L R ihL ihR =>
    dsimp [unstoppedNodesM, stoppedFrontierM]
    split_ifs with h
    · right; exact ⟨.node L R, List.mem_singleton_self _, hV⟩
    · simp only [allSubtrees, List.mem_cons, List.mem_append] at hV
      rcases hV with rfl | hL | hR
      · left; exact List.mem_cons_self
      · rcases ihL hL with hun | ⟨U, hU, hVU⟩
        · left; exact List.mem_cons_of_mem _ (List.mem_append_left _ hun)
        · right; exact ⟨U, List.mem_append_left _ hU, hVU⟩
      · rcases ihR hR with hun | ⟨U, hU, hVU⟩
        · left; exact List.mem_cons_of_mem _ (List.mem_append_right _ hun)
        · right; exact ⟨U, List.mem_append_right _ hU, hVU⟩

noncomputable def epochNodesM {n : ℕ}
    (active : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (trig : BinMomentTree (EuclideanSpace ℝ (Fin n)) →
      BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool) :
    BinMeasureTree (EuclideanSpace ℝ (Fin n)) → List (BinMeasureTree (EuclideanSpace ℝ (Fin n)))
  | .leaf ν =>
      if !active ((BinMeasureTree.leaf ν).toMomentTree) then [] else [.leaf ν]
  | .node L R =>
      if !active (BinMomentTree.node L.toMomentTree R.toMomentTree) then []
      else
        let s := fun u => !active u || trig (BinMomentTree.node L.toMomentTree R.toMomentTree) u
        let F_next := (L.fullFrontierM s ++ R.fullFrontierM s).filter
          (fun U => active U.toMomentTree &&
            trig (BinMomentTree.node L.toMomentTree R.toMomentTree) U.toMomentTree)
        (.node L R) ::
          (F_next.attach.flatMap fun x => epochNodesM active trig x.1)
termination_by T => T.treeSize
decreasing_by
  have hu_mem : x.1 ∈ L.fullFrontierM s ++ R.fullFrontierM s := List.mem_of_mem_filter x.2
  simp only [treeSize]
  rcases List.mem_append.mp hu_mem with hL | hR
  · have := treeSize_mem_allSubtrees_le L (mem_fullFrontierM_mem_allSubtrees s L hL); omega
  · have := treeSize_mem_allSubtrees_le R (mem_fullFrontierM_mem_allSubtrees s R hR); omega

noncomputable def intraEpochNodesM {n : ℕ}
    (active : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (trig : BinMomentTree (EuclideanSpace ℝ (Fin n)) →
      BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool) :
    BinMeasureTree (EuclideanSpace ℝ (Fin n)) → List (BinMeasureTree (EuclideanSpace ℝ (Fin n)))
  | .leaf ν =>
      if active ((BinMeasureTree.leaf ν).toMomentTree) then [.leaf ν] else []
  | .node L R =>
      if !active (BinMomentTree.node L.toMomentTree R.toMomentTree) then []
      else
        let s := fun u => !active u || trig (BinMomentTree.node L.toMomentTree R.toMomentTree) u
        (.node L R) :: (L.unstoppedNodesM s ++ R.unstoppedNodesM s)

private theorem attach_flatMap_val {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    congr 1

theorem epochNodesM_map_toMomentTree {n : ℕ}
    (active : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (trig : BinMomentTree (EuclideanSpace ℝ (Fin n)) →
      BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n))) :
    (T.epochNodesM active trig).map toMomentTree = epochNodes active trig T.toMomentTree := by
  suffices ∀ k : ℕ, ∀ S : BinMeasureTree (EuclideanSpace ℝ (Fin n)), S.treeSize ≤ k →
      (S.epochNodesM active trig).map toMomentTree = epochNodes active trig S.toMomentTree by
    exact this T.treeSize T le_rfl
  intro k
  induction k with
  | zero =>
    intro S hsz; linarith [treeSize_pos S]
  | succ k ih =>
    intro S hsz
    cases S with
    | leaf ν =>
      cases h : active ((BinMeasureTree.leaf ν).toMomentTree) <;>
        { unfold epochNodesM epochNodes; dsimp [toMomentTree] at h ⊢; simp [h, toMomentTree] }
    | node L R =>
      unfold epochNodesM
      change List.map toMomentTree _ =
        epochNodes active trig (BinMomentTree.node L.toMomentTree R.toMomentTree)
      unfold epochNodes
      cases hact : active (BinMomentTree.node L.toMomentTree R.toMomentTree)
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        congr 1
        let rootM := BinMomentTree.node L.toMomentTree R.toMomentTree
        let s := fun u => !active u || trig rootM u
        let ev := fun u => active u && trig rootM u
        let FM := L.fullFrontierM s ++ R.fullFrontierM s
        have hFM_map : FM.map toMomentTree =
            L.toMomentTree.fullFrontier s ++ R.toMomentTree.fullFrontier s := by
          dsimp [FM]
          rw [List.map_append, fullFrontierM_map_toMomentTree, fullFrontierM_map_toMomentTree]
        have hsz_FM : ∀ U ∈ FM, U.treeSize ≤ k := by
          intro U hU
          simp only [treeSize] at hsz
          rcases List.mem_append.mp hU with hL | hR
          · have := treeSize_mem_allSubtrees_le L (mem_fullFrontierM_mem_allSubtrees s L hL); omega
          · have := treeSize_mem_allSubtrees_le R (mem_fullFrontierM_mem_allSubtrees s R hR); omega
        rw [attach_flatMap_val, attach_flatMap_val, ← hFM_map]
        have hfilter_flatMap : ∀ (l : List (BinMeasureTree (EuclideanSpace ℝ (Fin n)))),
            (∀ U ∈ l, U.treeSize ≤ k) →
            (((l.filter (fun U => ev U.toMomentTree)).flatMap
                (epochNodesM active trig)).map toMomentTree) =
              (((l.map toMomentTree).filter ev).flatMap (epochNodes active trig)) := by
          intro l hl
          induction l with
          | nil => simp
          | cons a rest ihl =>
            have ha_sz : a.treeSize ≤ k := hl a List.mem_cons_self
            have hrest_sz : ∀ U ∈ rest, U.treeSize ≤ k :=
              fun U hU => hl U (List.mem_cons_of_mem a hU)
            cases hev : ev a.toMomentTree
            · have hev' : (fun U : BinMeasureTree _ => ev U.toMomentTree) a = false := hev
              simp only [List.map_cons, List.filter_cons, hev', Bool.false_eq_true,
                ↓reduceIte, ihl hrest_sz]
            · have hev' : (fun U : BinMeasureTree _ => ev U.toMomentTree) a = true := hev
              simp only [List.map_cons, List.filter_cons, hev', ↓reduceIte,
                List.flatMap_cons, List.map_append, ih a ha_sz, ihl hrest_sz]
        exact hfilter_flatMap FM hsz_FM

theorem mem_epochNodesM_mem_allSubtrees {n : ℕ}
    (active : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (trig : BinMomentTree (EuclideanSpace ℝ (Fin n)) →
      BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n))) :
    ∀ A ∈ T.epochNodesM active trig, A ∈ T.allSubtrees ∧ active A.toMomentTree = true := by
  suffices ∀ k : ℕ, ∀ S : BinMeasureTree (EuclideanSpace ℝ (Fin n)), S.treeSize ≤ k →
      ∀ A ∈ S.epochNodesM active trig, A ∈ S.allSubtrees ∧ active A.toMomentTree = true by
    exact this T.treeSize T le_rfl
  intro k
  induction k with
  | zero => intro S hsz; linarith [treeSize_pos S]
  | succ k ih =>
    intro S hsz A hA
    cases S with
    | leaf ν =>
      unfold epochNodesM at hA
      split_ifs at hA with h
      · exact False.elim (List.not_mem_nil hA)
      · simp only [List.mem_singleton] at hA; subst hA
        have hact : active ((BinMeasureTree.leaf ν).toMomentTree) = true := by
          cases h0 : active ((BinMeasureTree.leaf ν).toMomentTree)
          · simp [h0] at h
          · rfl
        exact ⟨self_mem_allSubtrees _, hact⟩
    | node L R =>
      unfold epochNodesM at hA
      split_ifs at hA with h
      · exact False.elim (List.not_mem_nil hA)
      · have hact_root : active (BinMomentTree.node L.toMomentTree R.toMomentTree) = true := by
          cases h0 : active (BinMomentTree.node L.toMomentTree R.toMomentTree)
          · simp [h0] at h
          · rfl
        simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and,
          Subtype.exists] at hA
        rcases hA with rfl | ⟨U, hU_filt, hAU⟩
        · exact ⟨self_mem_allSubtrees _, hact_root⟩
        · have hU_mem := List.mem_of_mem_filter hU_filt
          simp only [treeSize] at hsz
          rcases List.mem_append.mp hU_mem with hL | hR
          · have hUL := mem_fullFrontierM_mem_allSubtrees _ L hL
            have hU_sz : U.treeSize ≤ k := by
              have := treeSize_mem_allSubtrees_le L hUL; omega
            obtain ⟨hAU_sub, hA_act⟩ := ih U hU_sz A hAU
            exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _
              (allSubtrees_subset_of_mem hUL A hAU_sub)), hA_act⟩
          · have hUR := mem_fullFrontierM_mem_allSubtrees _ R hR
            have hU_sz : U.treeSize ≤ k := by
              have := treeSize_mem_allSubtrees_le R hUR; omega
            obtain ⟨hAU_sub, hA_act⟩ := ih U hU_sz A hAU
            exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _
              (allSubtrees_subset_of_mem hUR A hAU_sub)), hA_act⟩

theorem intraEpochNodesM_spec {n : ℕ}
    (active : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (trig : BinMomentTree (EuclideanSpace ℝ (Fin n)) →
      BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (A : BinMeasureTree (EuclideanSpace ℝ (Fin n))) :
    ∀ U ∈ A.intraEpochNodesM active trig,
      U ∈ A.allSubtrees ∧ active U.toMomentTree = true ∧
        (U ≠ A → trig A.toMomentTree U.toMomentTree = false) := by
  cases A with
  | leaf ν =>
    intro U hU
    dsimp [intraEpochNodesM] at hU
    split_ifs at hU with h
    · simp only [List.mem_singleton] at hU; subst hU
      exact ⟨self_mem_allSubtrees _, h, fun hne => (hne rfl).elim⟩
    · exact False.elim (List.not_mem_nil hU)
  | node L R =>
    intro U hU
    dsimp [intraEpochNodesM] at hU
    split_ifs at hU with h
    · exact False.elim (List.not_mem_nil hU)
    · have hact_root : active (BinMomentTree.node L.toMomentTree R.toMomentTree) = true := by
        cases h0 : active (BinMomentTree.node L.toMomentTree R.toMomentTree)
        · simp [h0] at h
        · rfl
      simp only [List.mem_cons, List.mem_append] at hU
      rcases hU with rfl | hL | hR
      · exact ⟨self_mem_allSubtrees _, hact_root, fun hne => (hne rfl).elim⟩
      · obtain ⟨hUL, hs0⟩ := mem_unstoppedNodesM_mem_allSubtrees _ L hL
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hs0
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hUL), hs0.1, fun _ => hs0.2⟩
      · obtain ⟨hUR, hs0⟩ := mem_unstoppedNodesM_mem_allSubtrees _ R hR
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hs0
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hUR), hs0.1, fun _ => hs0.2⟩

theorem epochNodesM_cover_active {n : ℕ}
    (active : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (trig : BinMomentTree (EuclideanSpace ℝ (Fin n)) →
      BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    (T : BinMeasureTree (EuclideanSpace ℝ (Fin n)))
    (hact_mono : ∀ U ∈ T.allSubtrees, active U.toMomentTree = false →
      ∀ V ∈ U.allSubtrees, active V.toMomentTree = false) :
    ∀ V ∈ T.allSubtrees, active V.toMomentTree = true →
      ∃ A ∈ T.epochNodesM active trig, V ∈ A.intraEpochNodesM active trig := by
  suffices ∀ k : ℕ, ∀ S : BinMeasureTree (EuclideanSpace ℝ (Fin n)), S.treeSize ≤ k →
      (∀ U ∈ S.allSubtrees, active U.toMomentTree = false →
        ∀ V ∈ U.allSubtrees, active V.toMomentTree = false) →
      ∀ V ∈ S.allSubtrees, active V.toMomentTree = true →
        ∃ A ∈ S.epochNodesM active trig, V ∈ A.intraEpochNodesM active trig by
    exact this T.treeSize T le_rfl hact_mono
  intro k
  induction k with
  | zero => intro S hsz; linarith [treeSize_pos S]
  | succ k ih =>
    intro S hsz hmono V hVS hV_act
    by_cases hS_act : active S.toMomentTree = true
    · cases S with
      | leaf ν =>
        simp only [allSubtrees, List.mem_singleton] at hVS
        subst hVS
        refine ⟨.leaf ν, ?_, ?_⟩
        · unfold epochNodesM; simp [hS_act]
        · dsimp [intraEpochNodesM]; simp [hS_act]
      | node L R =>
        have hS_act' : active (BinMomentTree.node L.toMomentTree R.toMomentTree) = true := hS_act
        let s := fun u => !active u ||
          trig (BinMomentTree.node L.toMomentTree R.toMomentTree) u
        have hepoch_head : BinMeasureTree.node L R ∈ (BinMeasureTree.node L R).epochNodesM active trig := by
          unfold epochNodesM; simp [hS_act']
        simp only [allSubtrees, List.mem_cons, List.mem_append] at hVS
        rcases hVS with rfl | hVL | hVR
        · refine ⟨.node L R, hepoch_head, ?_⟩
          dsimp [intraEpochNodesM]
          simp only [hS_act', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_cons_self
        · rcases allSubtrees_mem_unstopped_or_stoppedFrontierM s L hVL with hun | ⟨U, hU, hVU⟩
          · refine ⟨.node L R, hepoch_head, ?_⟩
            dsimp [intraEpochNodesM]
            simp only [hS_act', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ hun)
          · rw [stoppedFrontierM_eq_filter_fullFrontierM] at hU
            rcases List.mem_filter.mp hU with ⟨hU_full, hs_U⟩
            have hU_subS : U ∈ (BinMeasureTree.node L R).allSubtrees :=
              List.mem_cons_of_mem _ (List.mem_append_left _
                (mem_fullFrontierM_mem_allSubtrees s L hU_full))
            have hU_act : active U.toMomentTree = true := by
              by_contra hnot
              simp only [Bool.not_eq_true] at hnot
              have hvf := hmono U hU_subS hnot V hVU
              rw [hV_act] at hvf
              exact Bool.false_ne_true hvf.symm
            have htrig_U : trig (BinMomentTree.node L.toMomentTree R.toMomentTree)
                U.toMomentTree = true := by simpa [s, hU_act] using hs_U
            have hU_sz : U.treeSize ≤ k := by
              simp only [treeSize] at hsz
              have := treeSize_mem_allSubtrees_le L (mem_fullFrontierM_mem_allSubtrees s L hU_full)
              omega
            obtain ⟨A, hAU, hVA⟩ := ih U hU_sz
              (fun W hW => hmono W (allSubtrees_subset_of_mem hU_subS W hW)) V hVU hV_act
            refine ⟨A, ?_, hVA⟩
            unfold epochNodesM
            simp only [hS_act', Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
              List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            right
            exact ⟨U, List.mem_filter.mpr ⟨List.mem_append_left _ hU_full,
              by simp [hU_act, htrig_U]⟩, hAU⟩
        · rcases allSubtrees_mem_unstopped_or_stoppedFrontierM s R hVR with hun | ⟨U, hU, hVU⟩
          · refine ⟨.node L R, hepoch_head, ?_⟩
            dsimp [intraEpochNodesM]
            simp only [hS_act', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ hun)
          · rw [stoppedFrontierM_eq_filter_fullFrontierM] at hU
            rcases List.mem_filter.mp hU with ⟨hU_full, hs_U⟩
            have hU_subS : U ∈ (BinMeasureTree.node L R).allSubtrees :=
              List.mem_cons_of_mem _ (List.mem_append_right _
                (mem_fullFrontierM_mem_allSubtrees s R hU_full))
            have hU_act : active U.toMomentTree = true := by
              by_contra hnot
              simp only [Bool.not_eq_true] at hnot
              have hvf := hmono U hU_subS hnot V hVU
              rw [hV_act] at hvf
              exact Bool.false_ne_true hvf.symm
            have htrig_U : trig (BinMomentTree.node L.toMomentTree R.toMomentTree)
                U.toMomentTree = true := by simpa [s, hU_act] using hs_U
            have hU_sz : U.treeSize ≤ k := by
              simp only [treeSize] at hsz
              have := treeSize_mem_allSubtrees_le R (mem_fullFrontierM_mem_allSubtrees s R hU_full)
              omega
            obtain ⟨A, hAU, hVA⟩ := ih U hU_sz
              (fun W hW => hmono W (allSubtrees_subset_of_mem hU_subS W hW)) V hVU hV_act
            refine ⟨A, ?_, hVA⟩
            unfold epochNodesM
            simp only [hS_act', Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
              List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            right
            exact ⟨U, List.mem_filter.mpr ⟨List.mem_append_right _ hU_full,
              by simp [hU_act, htrig_U]⟩, hAU⟩
    · simp only [Bool.not_eq_true] at hS_act
      have hvf := hmono S (self_mem_allSubtrees S) hS_act V hVS
      rw [hV_act] at hvf
      exact False.elim (Bool.false_ne_true hvf.symm)

theorem unstoppedNodesM_trans {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool)
    {S R_top U : BinMeasureTree (EuclideanSpace ℝ (Fin n))}
    (hR : R_top ∈ S.unstoppedNodesM stop) (hU : U ∈ R_top.unstoppedNodesM stop) :
    U ∈ S.unstoppedNodesM stop := by
  induction S with
  | leaf ν =>
    dsimp [unstoppedNodesM] at hR
    split_ifs at hR
    · exact False.elim (List.not_mem_nil hR)
    · simp only [List.mem_singleton] at hR; subst hR; exact hU
  | node L R ihL ihR =>
    dsimp [unstoppedNodesM] at hR ⊢
    cases hs0 : stop (BinMomentTree.node L.toMomentTree R.toMomentTree)
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append] at hR ⊢
      rcases hR with rfl | hL | hR
      · dsimp [unstoppedNodesM] at hU
        simp only [hs0, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append] at hU
        exact hU
      · right; left; exact ihL hL
      · right; right; exact ihR hR
    · simp [hs0] at hR

end BinMeasureTree

/-- Finite geometric series bound `∑ k ∈ range N, r ^ (k + 1) ≤ r / (1 - r)` for `r ∈ [0, 1)`. -/
theorem list_range_geom_sum_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (N : ℕ) :
    ((List.range N).map (fun k => r ^ (k + 1))).sum ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  rw [le_div_iff₀ h1r]
  have hexact : ∀ m : ℕ,
      ((List.range m).map (fun k => r ^ (k + 1))).sum * (1 - r) = r * (1 - r ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, add_mul, ih]
      ring
  rw [hexact N]
  have hpow : 0 ≤ r ^ N := pow_nonneg hr₀ N
  nlinarith

/-- Elementary dyadic shell partition of `(2 ^ (-J) * m_a, m_a]` (`J ≥ 1`) into `(m_a / 2, m_a]`
plus `k ∈ List.range (J - 1)` shells `(2 ^ (-(k + 2)) * m_a, 2 ^ (-(k + 1)) * m_a]`. -/
theorem dyadic_shell_cover {J : ℕ} (hJ : 1 ≤ J) {m_a m_u : ℝ} (_hma : 0 < m_a)
    (hlow : (2 : ℝ) ^ (-(J : ℝ)) * m_a < m_u) (hhigh : m_u ≤ m_a) :
    (m_a / 2 < m_u ∧ m_u ≤ m_a) ∨
      ∃ k ∈ List.range (J - 1),
        (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_a < m_u ∧
          m_u ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a := by
  induction J with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · left
      have h2 : (2 : ℝ) ^ (-(1 : ℝ)) * m_a = m_a / 2 := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_one]; ring
      simp only [Nat.zero_add, Nat.cast_one] at hlow
      rw [h2] at hlow
      exact ⟨hlow, hhigh⟩
    · rcases lt_or_ge ((2 : ℝ) ^ (-(m : ℝ)) * m_a) m_u with hgt | hle
      · rcases ih hm_pos hgt with htop | ⟨k, hk, hk0, hk1⟩
        · left; exact htop
        · right
          refine ⟨k, ?_, hk0, hk1⟩
          rw [List.mem_range] at hk ⊢
          omega
      · right
        refine ⟨m - 1, List.mem_range.mpr (by omega), ?_, ?_⟩
        · have hm2 : m - 1 + 2 = m + 1 := by omega
          rw [hm2]; simpa using hlow
        · have hm1 : m - 1 + 1 = m := by omega
          rw [hm1]; exact hle

/-- Marked Two-Phase Windowed Tree Induction on `BinMeasureTree` (allowing filtering to original
measures `mark ν` while unconditionally including `MB(S_w)` in Phase B Case 2 swallowing, giving
`A'_n = (5 / 4) * (2 + 2 * C_block) ≤ 20 * C_block` for `C_block ≥ 1`). -/
theorem marked_two_phase_tree_induction {n : ℕ} (hn : 0 < n)
    {T : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hT : T.Valid)
    (mark : Measure (EuclideanSpace ℝ (Fin n)) → Prop)
    {W C_block δ_n : ℝ} (_hW₀ : 1 ≤ W)
    (hW₁ : W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))))
    (hT_low : 1 ≤ T.toMomentTree.momentScale n)
    (hT_high : T.toMomentTree.momentScale n ≤ W)
    (hC : 1 ≤ C_block) (_hδ₀ : 0 ≤ δ_n) (hδ₁ : δ_n ≤ 1)
    (h_block : ∀ S_w ∈ T.allSubtrees, ∀ R₀ : ℝ, 0 < R₀ →
      volume (⋃ (U ∈ S_w.allSubtrees)
        (_ : mark U.rootMeasure ∧
             R₀ ≤ U.toMomentTree.momentScale n ∧
             U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
        U.toMomentTree.momentBall n) ≤
      ENNReal.ofReal C_block * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal S_w.toMomentTree.mass)
    (h_high : 1200 ≤ n → ∀ S_r ∈ T.allSubtrees,
      1 ≤ S_r.toMomentTree.momentScale n → S_r.toMomentTree.momentScale n ≤ W →
      let stopLow : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun w =>
        @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
          (Classical.propDecidable _)
      volume (⋃ (U ∈ S_r.unstoppedNodesM stopLow)
        (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
        U.toMomentTree.momentBall n) ≤
      ENNReal.ofReal δ_n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal S_r.toMomentTree.mass) :
    volume (⋃ (U ∈ T.allSubtrees)
      (_ : mark U.rootMeasure ∧
           1 ≤ U.toMomentTree.momentScale n ∧ U.toMomentTree.momentScale n ≤ W),
      U.toMomentTree.momentBall n) ≤
    ENNReal.ofReal (20 * C_block) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      ENNReal.ofReal T.toMomentTree.mass := by
  have hself_ball : ∀ S_w ∈ T.allSubtrees,
      volume (S_w.toMomentTree.momentBall n) ≤
        ENNReal.ofReal 1 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ENNReal.ofReal S_w.toMomentTree.mass := by
    intro S_w hSw
    have hSw_v := (BinMeasureTree.allSubtrees_valid_and_le hT hSw).1
    have hw_v := (BinMeasureTree.toMomentTree_spec hSw_v).2.2.2.1
    have hmw_pos := BinMomentTree.mass_pos hw_v
    have hVw_nn := BinMomentTree.variance_nonneg hw_v
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    unfold BinMomentTree.momentBall BinMomentTree.momentRadius
    rw [volume_ball_eq_V1_mul_pow hn _ (Real.sqrt_nonneg _), ENNReal.ofReal_one, one_mul]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hr_le : Real.sqrt (max 0 (S_w.toMomentTree.mass ^ (2 / (n : ℝ)) - S_w.toMomentTree.variance)) ≤
        S_w.toMomentTree.mass ^ (1 / (n : ℝ)) := by
      have hsq : (S_w.toMomentTree.mass ^ (1 / (n : ℝ))) ^ 2 =
          S_w.toMomentTree.mass ^ (2 / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmw_pos.le]; congr 1; ring
      rw [← Real.sqrt_sq (Real.rpow_nonneg hmw_pos.le (1 / (n : ℝ))), hsq]
      exact Real.sqrt_le_sqrt (max_le (Real.rpow_nonneg hmw_pos.le _) (by linarith))
    calc
      (Real.sqrt (max 0 (S_w.toMomentTree.mass ^ (2 / (n : ℝ)) - S_w.toMomentTree.variance))) ^ n
          ≤ (S_w.toMomentTree.mass ^ (1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_le n
      _ = S_w.toMomentTree.mass := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmw_pos.le, one_div_mul_cancel hn_pos.ne',
          Real.rpow_one]
  -- Abstract `volume` and `V1` to avoid `PiLp` unfolding during induction:
  generalize hV1_def : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = V1 at *
  generalize hvol_def : (volume : Measure (EuclideanSpace ℝ (Fin n))) = μ_vol at *
  clear hV1_def hvol_def
  rcases lt_or_ge n 1200 with hsmall | hlarge
  · have hW_exp20 : W ≤ (Real.exp (1 / 2 : ℝ)) ^ 20 :=
      hW₁.trans (small_dim_window_block_cover hn hsmall).2
    have hcover :
        (⋃ (U ∈ T.allSubtrees)
          (_ : mark U.rootMeasure ∧
               1 ≤ U.toMomentTree.momentScale n ∧ U.toMomentTree.momentScale n ≤ W),
          U.toMomentTree.momentBall n) ⊆
        ⋃ k ∈ List.range 20,
          ⋃ (U ∈ T.allSubtrees)
            (_ : mark U.rootMeasure ∧
                 (Real.exp (1 / 2 : ℝ)) ^ k ≤ U.toMomentTree.momentScale n ∧
                 U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ)) ^ k),
            U.toMomentTree.momentBall n := by
      intro x hx
      simp only [mem_iUnion] at hx
      rcases hx with ⟨U, hUT, ⟨hmU, hU1, hUW⟩, hxU⟩
      obtain ⟨k, hk_fin, hk0, hk1⟩ := exp_half_block_cover (by decide : 0 < 20) hW_exp20 hU1 hUW
      rw [pow_succ'] at hk1
      exact mem_iUnion₂.mpr ⟨k, List.mem_range.mpr (Finset.mem_range.mp hk_fin),
        mem_iUnion₂.mpr ⟨U, hUT, mem_iUnion.mpr ⟨⟨hmU, hk0, hk1⟩, hxU⟩⟩⟩
    have h1 := (measure_mono hcover).trans (measure_biUnion_list_le μ_vol (List.range 20) _)
    have h2 := list_map_ennreal_sum_le (List.range 20) _
      (fun _ => (ENNReal.ofReal C_block * V1) * ENNReal.ofReal T.toMomentTree.mass)
      (fun k _ => h_block T (BinMeasureTree.self_mem_allSubtrees T)
        ((Real.exp (1 / 2 : ℝ)) ^ k) (pow_pos (Real.exp_pos _) k))
    have hconst_sum :
        ((List.range 20).map (fun _ =>
            (ENNReal.ofReal C_block * V1) * ENNReal.ofReal T.toMomentTree.mass)).sum =
          ENNReal.ofReal (20 * C_block) * V1 * ENNReal.ofReal T.toMomentTree.mass := by
      rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
      have h20 : ((20 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 20 := by simp
      rw [h20, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    exact h1.trans (h2.trans_eq hconst_sum)
  · set A'_n : ℝ := (5 / 4 : ℝ) * (2 + 2 * C_block)
    have hA'_nn : 0 ≤ A'_n := by dsimp [A'_n]; positivity
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hrec : ∀ k : ℕ, ∀ S_r ∈ T.allSubtrees, S_r.treeSize = k →
        1 ≤ S_r.toMomentTree.momentScale n → S_r.toMomentTree.momentScale n ≤ W →
        μ_vol (⋃ (U ∈ S_r.allSubtrees)
          (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
          U.toMomentTree.momentBall n) ≤
        ENNReal.ofReal A'_n * V1 * ENNReal.ofReal S_r.toMomentTree.mass := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro S_r hSrT hsz hr1 hrW
        have hSr_v := (BinMeasureTree.allSubtrees_valid_and_le hT hSrT).1
        have hrv := (BinMeasureTree.toMomentTree_spec hSr_v).2.2.2.1
        let stopLow : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun w =>
          @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
            (Classical.propDecidable _)
        let F_low := S_r.stoppedFrontierM stopLow
        have hcover_r :
            (⋃ (U ∈ S_r.allSubtrees)
              (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
              U.toMomentTree.momentBall n) ⊆
            (⋃ (U ∈ S_r.unstoppedNodesM stopLow)
              (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
              U.toMomentTree.momentBall n) ∪
            ⋃ S_w ∈ F_low, ⋃ (U ∈ S_w.allSubtrees)
              (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
              U.toMomentTree.momentBall n := by
          intro x hx
          simp only [mem_iUnion] at hx
          rcases hx with ⟨U, hUSr, ⟨hmU, hU1⟩, hxU⟩
          rcases BinMeasureTree.allSubtrees_mem_unstopped_or_stoppedFrontierM stopLow S_r hUSr with
            hun | ⟨S_w, hSw, hUSw⟩
          · left; exact mem_iUnion₂.mpr ⟨U, hun, mem_iUnion.mpr ⟨⟨hmU, hU1⟩, hxU⟩⟩
          · right; exact mem_iUnion₂.mpr ⟨S_w, hSw, mem_iUnion₂.mpr ⟨U, hUSw,
              mem_iUnion.mpr ⟨⟨hmU, hU1⟩, hxU⟩⟩⟩
        have hw_bound : ∀ S_w ∈ F_low,
            μ_vol (⋃ (U ∈ S_w.allSubtrees)
              (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
              U.toMomentTree.momentBall n) ≤
            (ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) * V1) *
              ENNReal.ofReal S_w.toMomentTree.mass := by
          intro S_w hSwF
          have hSw_filt : S_w ∈ (S_r.fullFrontierM stopLow).filter
              (fun U => stopLow U.toMomentTree) := by
            dsimp [F_low] at hSwF
            rwa [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSwF
          have hSw_Sr : S_w ∈ S_r.allSubtrees :=
            BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopLow S_r
              (List.mem_of_mem_filter hSw_filt)
          have hSw_T : S_w ∈ T.allSubtrees :=
            BinMeasureTree.allSubtrees_subset_of_mem hSrT S_w hSw_Sr
          have hSw_v := (BinMeasureTree.allSubtrees_valid_and_le hT hSw_T).1
          have hwv := (BinMeasureTree.toMomentTree_spec hSw_v).2.2.2.1
          have hmw_pos := BinMomentTree.mass_pos hwv
          have hw_stop : 1 ≤ S_w.toMomentTree.momentScale n ∧
              S_w.toMomentTree.variance ≤ (S_w.toMomentTree.mass ^ (2 / (n : ℝ))) / 16 := by
            simpa [stopLow] using List.of_mem_filter hSw_filt
          set R_w := S_w.toMomentTree.momentScale n
          have hRw_pos : 0 < R_w := lt_of_lt_of_le zero_lt_one hw_stop.1
          set R₁ := Real.exp (-1) * R_w
          set R₂ := Real.exp (-(1 / 2 : ℝ)) * R_w
          have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
          have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
          have hR₁_top : Real.exp (1 / 2 : ℝ) * R₁ = R₂ := by
            dsimp [R₁, R₂]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          have hR₂_top : Real.exp (1 / 2 : ℝ) * R₂ = R_w := by
            dsimp [R₂]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          let stopEsc : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun u =>
            @decide ((3 / 5 : ℝ) * R_w < ‖u.barycenter - S_w.toMomentTree.barycenter‖)
              (Classical.propDecidable _)
          let F_esc_M := (S_w.stoppedFrontierM stopEsc).filter
            (fun U => @decide (1 ≤ U.toMomentTree.momentScale n) (Classical.propDecidable _))
          have hcover_w :
              (⋃ (U ∈ S_w.allSubtrees)
                (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                U.toMomentTree.momentBall n) ⊆
              S_w.toMomentTree.momentBall n ∪
              (⋃ (U ∈ S_w.allSubtrees)
                (_ : mark U.rootMeasure ∧ R₁ ≤ U.toMomentTree.momentScale n ∧
                     U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₁),
                U.toMomentTree.momentBall n) ∪
              (⋃ (U ∈ S_w.allSubtrees)
                (_ : mark U.rootMeasure ∧ R₂ ≤ U.toMomentTree.momentScale n ∧
                     U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₂),
                U.toMomentTree.momentBall n) ∪
              ⋃ S_u ∈ F_esc_M, ⋃ (U ∈ S_u.allSubtrees)
                (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                U.toMomentTree.momentBall n := by
            intro x hx
            simp only [mem_iUnion] at hx
            rcases hx with ⟨V, hVSw, ⟨hmV, hV1⟩, hxV⟩
            have hV_v := (BinMeasureTree.allSubtrees_valid_and_le hSw_v hVSw).1
            have hvv := (BinMeasureTree.toMomentTree_spec hV_v).2.2.2.1
            have hmv_pos := BinMomentTree.mass_pos hvv
            have hVRw : V.toMomentTree.momentScale n ≤ R_w := by
              have hle_m : V.toMomentTree.mass ≤ S_w.toMomentTree.mass := by
                have hmem_all : V.toMomentTree ∈ S_w.toMomentTree.allNodes := by
                  rw [BinMeasureTree.allNodes_toMomentTree_eq_map]
                  exact List.mem_map_of_mem hVSw
                exact BinMomentTree.allNodes_mass_le hwv _ hmem_all
              exact Real.rpow_le_rpow hmv_pos.le hle_m (by positivity)
            rcases le_or_gt R₁ (V.toMomentTree.momentScale n) with hshallow | hdeep
            · rcases le_total (V.toMomentTree.momentScale n) R₂ with hVR₂ | hR₂V
              · left; left; right
                exact mem_iUnion₂.mpr ⟨V, hVSw,
                  mem_iUnion.mpr ⟨⟨hmV, hshallow, by rwa [hR₁_top]⟩, hxV⟩⟩
              · left; right
                exact mem_iUnion₂.mpr ⟨V, hVSw,
                  mem_iUnion.mpr ⟨⟨hmV, hR₂V, by rwa [hR₂_top]⟩, hxV⟩⟩
            · rcases BinMeasureTree.allSubtrees_mem_unstopped_or_stoppedFrontierM stopEsc S_w hVSw
                with hun | ⟨S_u, hSu, hVSu⟩
              · left; left; left
                have hs_f := (BinMeasureTree.mem_unstoppedNodesM_mem_allSubtrees stopEsc S_w hun).2
                have hdrift : ‖V.toMomentTree.barycenter - S_w.toMomentTree.barycenter‖ ≤
                    (3 / 5 : ℝ) * R_w := by simpa [stopEsc] using hs_f
                have hRw_sq : R_w ^ 2 = S_w.toMomentTree.mass ^ (2 / (n : ℝ)) := by
                  dsimp [R_w, BinMomentTree.momentScale]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hmw_pos.le]; congr 1; ring
                have hRV_sq : (V.toMomentTree.momentScale n) ^ 2 =
                    V.toMomentTree.mass ^ (2 / (n : ℝ)) := by
                  dsimp [BinMomentTree.momentScale]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hmv_pos.le]; congr 1; ring
                have hsw := phaseB_ball_swallowing S_w.toMomentTree.barycenter
                  V.toMomentTree.barycenter (BinMomentTree.variance_nonneg hwv)
                  (by rw [hRw_sq]; exact hw_stop.2)
                  (Real.rpow_nonneg hmv_pos.le _) hdeep
                  (BinMomentTree.variance_nonneg hvv) hdrift
                unfold BinMomentTree.momentBall BinMomentTree.momentRadius at hxV ⊢
                rw [← hRV_sq] at hxV
                rw [← hRw_sq]
                exact hsw.2 hxV
              · right
                have hSu_Sw : S_u ∈ S_w.allSubtrees := by
                  rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSu
                  exact BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopEsc S_w
                    (List.mem_of_mem_filter hSu)
                have hSu_v := (BinMeasureTree.allSubtrees_valid_and_le hSw_v hSu_Sw).1
                have huv := (BinMeasureTree.toMomentTree_spec hSu_v).2.2.2.1
                have hV_le_u : V.toMomentTree.momentScale n ≤ S_u.toMomentTree.momentScale n := by
                  have hmem_all : V.toMomentTree ∈ S_u.toMomentTree.allNodes := by
                    rw [BinMeasureTree.allNodes_toMomentTree_eq_map]
                    exact List.mem_map_of_mem hVSu
                  exact Real.rpow_le_rpow hmv_pos.le
                    (BinMomentTree.allNodes_mass_le huv _ hmem_all) (by positivity)
                have hSu_act : S_u ∈ F_esc_M :=
                  List.mem_filter.mpr ⟨hSu, by simpa using hV1.trans hV_le_u⟩
                exact mem_iUnion₂.mpr ⟨S_u, hSu_act, mem_iUnion₂.mpr ⟨V, hVSu,
                  mem_iUnion.mpr ⟨⟨hmV, hV1⟩, hxV⟩⟩⟩
          have hb0 := hself_ball S_w hSw_T
          have hb1 := h_block S_w hSw_T R₁ hR₁_pos
          have hb2 := h_block S_w hSw_T R₂ hR₂_pos
          have hesc_each : ∀ S_u ∈ F_esc_M,
              μ_vol (⋃ (U ∈ S_u.allSubtrees)
                (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                U.toMomentTree.momentBall n) ≤
              (ENNReal.ofReal A'_n * V1) * ENNReal.ofReal S_u.toMomentTree.mass := by
            intro S_u hSu_act
            have hSu_esc : S_u ∈ S_w.stoppedFrontierM stopEsc := List.mem_of_mem_filter hSu_act
            have hSu1 : 1 ≤ S_u.toMomentTree.momentScale n := by
              simpa using List.of_mem_filter hSu_act
            have hSu_Sw : S_u ∈ S_w.allSubtrees := by
              rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSu_esc
              exact BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopEsc S_w
                (List.mem_of_mem_filter hSu_esc)
            have hSu_Sr := BinMeasureTree.allSubtrees_subset_of_mem hSw_Sr S_u hSu_Sw
            have hSu_T := BinMeasureTree.allSubtrees_subset_of_mem hSrT S_u hSu_Sr
            have hSu_v := (BinMeasureTree.allSubtrees_valid_and_le hT hSu_T).1
            have huv := (BinMeasureTree.toMomentTree_spec hSu_v).2.2.2.1
            have hSu_lt_Sw : S_u.treeSize < S_w.treeSize := by
              cases S_w with
              | leaf ν =>
                dsimp [BinMeasureTree.stoppedFrontierM] at hSu_esc
                have hf : stopEsc ((BinMeasureTree.leaf ν).toMomentTree) = false := by
                  dsimp [stopEsc]; rw [sub_self, norm_zero, decide_eq_false_iff_not, not_lt]
                  positivity
                simp [hf] at hSu_esc
              | node L R =>
                dsimp [BinMeasureTree.stoppedFrontierM] at hSu_esc
                have hf : stopEsc (BinMomentTree.node L.toMomentTree R.toMomentTree) = false := by
                  dsimp only [stopEsc]
                  rw [decide_eq_false_iff_not, not_lt]
                  dsimp [BinMeasureTree.toMomentTree]
                  rw [sub_self, norm_zero]
                  positivity
                simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_append,
                  BinMeasureTree.treeSize] at hSu_esc ⊢
                rcases hSu_esc with hL | hR
                · rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hL
                  have := BinMeasureTree.treeSize_mem_allSubtrees_le L
                    (BinMeasureTree.mem_fullFrontierM_mem_allSubtrees _ L
                      (List.mem_of_mem_filter hL))
                  omega
                · rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hR
                  have := BinMeasureTree.treeSize_mem_allSubtrees_le R
                    (BinMeasureTree.mem_fullFrontierM_mem_allSubtrees _ R
                      (List.mem_of_mem_filter hR))
                  omega
            have hSw_le_Sr := BinMeasureTree.treeSize_mem_allSubtrees_le S_r hSw_Sr
            have hSu_lt_k : S_u.treeSize < k := by omega
            have hSu_le_Sr : S_u.toMomentTree.momentScale n ≤ S_r.toMomentTree.momentScale n := by
              have hmem_all : S_u.toMomentTree ∈ S_r.toMomentTree.allNodes := by
                rw [BinMeasureTree.allNodes_toMomentTree_eq_map]
                exact List.mem_map_of_mem hSu_Sr
              exact Real.rpow_le_rpow (BinMomentTree.mass_pos huv).le
                (BinMomentTree.allNodes_mass_le hrv _ hmem_all) (by positivity)
            exact ih S_u.treeSize hSu_lt_k S_u hSu_T rfl hSu1 (hSu_le_Sr.trans hrW)
          have hesc_union :
              μ_vol (⋃ S_u ∈ F_esc_M, ⋃ (U ∈ S_u.allSubtrees)
                (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                U.toMomentTree.momentBall n) ≤
              (ENNReal.ofReal ((1 / 5 : ℝ) * A'_n) * V1) *
                ENNReal.ofReal S_w.toMomentTree.mass := by
            have h2 := list_map_ennreal_sum_le F_esc_M
              (fun S_u => μ_vol (⋃ (U ∈ S_u.allSubtrees)
                (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                U.toMomentTree.momentBall n))
              (fun S_u => (ENNReal.ofReal A'_n * V1) * ENNReal.ofReal S_u.toMomentTree.mass)
              hesc_each
            have hmass_pos_f : ∀ S_u ∈ F_esc_M, 0 ≤ S_u.toMomentTree.mass := by
              intro S_u hSu_act
              have hSu_esc := List.mem_of_mem_filter hSu_act
              rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSu_esc
              have hSu_Sw := BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopEsc S_w
                (List.mem_of_mem_filter hSu_esc)
              have hSu_v := (BinMeasureTree.allSubtrees_valid_and_le hSw_v hSu_Sw).1
              exact (BinMomentTree.mass_pos (BinMeasureTree.toMomentTree_spec hSu_v).2.2.2.1).le
            rw [list_map_const_mul_ofReal_sum_le F_esc_M _ _ hmass_pos_f] at h2
            have hsum_le_esc : (F_esc_M.map (fun S_u => S_u.toMomentTree.mass)).sum ≤
                (1 / 5 : ℝ) * S_w.toMomentTree.mass := by
              have hsub_sum : (F_esc_M.map (fun S_u => S_u.toMomentTree.mass)).sum ≤
                  ((S_w.stoppedFrontierM stopEsc).map (fun S_u => S_u.toMomentTree.mass)).sum := by
                refine BinMomentTree.list_map_filter_sum_le _ _ _ fun S_u hSu => ?_
                rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSu
                have hSu_Sw := BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopEsc S_w
                  (List.mem_of_mem_filter hSu)
                exact (BinMomentTree.mass_pos
                  (BinMeasureTree.toMomentTree_spec
                    (BinMeasureTree.allSubtrees_valid_and_le hSw_v hSu_Sw).1).2.2.2.1).le
              have hmap_eq : ((S_w.stoppedFrontierM stopEsc).map
                  (fun S_u => S_u.toMomentTree.mass)).sum =
                  ((escapeFrontier S_w.toMomentTree R_w).map BinMomentTree.mass).sum := by
                have hmm : ((S_w.stoppedFrontierM stopEsc).map (fun S_u => S_u.toMomentTree.mass)) =
                    ((S_w.stoppedFrontierM stopEsc).map BinMeasureTree.toMomentTree).map
                      BinMomentTree.mass := List.map_map.symm
                rw [hmm, BinMeasureTree.stoppedFrontierM_map_toMomentTree]
                rfl
              rw [hmap_eq] at hsub_sum
              have hRw_sq : R_w ^ 2 = S_w.toMomentTree.mass ^ (2 / (n : ℝ)) := by
                dsimp [R_w, BinMomentTree.momentScale]
                rw [← Real.rpow_natCast, ← Real.rpow_mul hmw_pos.le]; congr 1; ring
              obtain ⟨h25, hlt15⟩ := escapeFrontier_mass_le hwv hRw_pos
                (by rw [hRw_sq]; exact hw_stop.2)
              nlinarith
            calc
              μ_vol (⋃ S_u ∈ F_esc_M, ⋃ (U ∈ S_u.allSubtrees)
                  (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                  U.toMomentTree.momentBall n)
                  ≤ (ENNReal.ofReal A'_n * V1) *
                      ENNReal.ofReal ((F_esc_M.map (fun S_u => S_u.toMomentTree.mass)).sum) :=
                (measure_biUnion_list_le μ_vol F_esc_M _).trans h2
              _ ≤ (ENNReal.ofReal A'_n * V1) *
                    ENNReal.ofReal ((1 / 5 : ℝ) * S_w.toMomentTree.mass) :=
                mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum_le_esc)
              _ = (ENNReal.ofReal ((1 / 5 : ℝ) * A'_n) * V1) *
                    ENNReal.ofReal S_w.toMomentTree.mass := by
                rw [mul_comm (1 / 5 : ℝ) A'_n, ENNReal.ofReal_mul hA'_nn,
                  ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
                ring
          have hC_nn : 0 ≤ C_block := zero_le_one.trans hC
          calc
            μ_vol (⋃ (U ∈ S_w.allSubtrees)
                (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                U.toMomentTree.momentBall n)
                ≤ μ_vol (S_w.toMomentTree.momentBall n ∪
                    (⋃ (U ∈ S_w.allSubtrees)
                      (_ : mark U.rootMeasure ∧ R₁ ≤ U.toMomentTree.momentScale n ∧
                           U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₁),
                      U.toMomentTree.momentBall n) ∪
                    (⋃ (U ∈ S_w.allSubtrees)
                      (_ : mark U.rootMeasure ∧ R₂ ≤ U.toMomentTree.momentScale n ∧
                           U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₂),
                      U.toMomentTree.momentBall n) ∪
                    ⋃ S_u ∈ F_esc_M, ⋃ (U ∈ S_u.allSubtrees)
                      (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                      U.toMomentTree.momentBall n) := measure_mono hcover_w
            _ ≤ μ_vol (S_w.toMomentTree.momentBall n) +
                  μ_vol (⋃ (U ∈ S_w.allSubtrees)
                    (_ : mark U.rootMeasure ∧ R₁ ≤ U.toMomentTree.momentScale n ∧
                         U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₁),
                    U.toMomentTree.momentBall n) +
                  μ_vol (⋃ (U ∈ S_w.allSubtrees)
                    (_ : mark U.rootMeasure ∧ R₂ ≤ U.toMomentTree.momentScale n ∧
                         U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₂),
                    U.toMomentTree.momentBall n) +
                  μ_vol (⋃ S_u ∈ F_esc_M, ⋃ (U ∈ S_u.allSubtrees)
                    (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                    U.toMomentTree.momentBall n) := by
              exact (measure_union_le _ _).trans
                (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
                  le_rfl)
            _ ≤ ENNReal.ofReal 1 * V1 * ENNReal.ofReal S_w.toMomentTree.mass +
                  ENNReal.ofReal C_block * V1 * ENNReal.ofReal S_w.toMomentTree.mass +
                  ENNReal.ofReal C_block * V1 * ENNReal.ofReal S_w.toMomentTree.mass +
                  (ENNReal.ofReal ((1 / 5 : ℝ) * A'_n) * V1) *
                    ENNReal.ofReal S_w.toMomentTree.mass :=
              add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hesc_union
            _ = (ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) * V1) *
                  ENNReal.ofReal S_w.toMomentTree.mass := by
              have hadd_all : ENNReal.ofReal 1 + ENNReal.ofReal C_block + ENNReal.ofReal C_block +
                  ENNReal.ofReal ((1 / 5 : ℝ) * A'_n) =
                  ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) := by
                rw [← ENNReal.ofReal_add zero_le_one hC_nn,
                  ← ENNReal.ofReal_add (by positivity) hC_nn,
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
              calc
                ENNReal.ofReal 1 * V1 * ENNReal.ofReal S_w.toMomentTree.mass +
                    ENNReal.ofReal C_block * V1 * ENNReal.ofReal S_w.toMomentTree.mass +
                    ENNReal.ofReal C_block * V1 * ENNReal.ofReal S_w.toMomentTree.mass +
                    (ENNReal.ofReal ((1 / 5 : ℝ) * A'_n) * V1) *
                      ENNReal.ofReal S_w.toMomentTree.mass
                    = (ENNReal.ofReal 1 + ENNReal.ofReal C_block + ENNReal.ofReal C_block +
                        ENNReal.ofReal ((1 / 5 : ℝ) * A'_n)) * V1 *
                        ENNReal.ofReal S_w.toMomentTree.mass := by ring
                _ = (ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) * V1) *
                      ENNReal.ofReal S_w.toMomentTree.mass := by rw [hadd_all]
        have hlow_union :
            μ_vol (⋃ S_w ∈ F_low, ⋃ (U ∈ S_w.allSubtrees)
              (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
              U.toMomentTree.momentBall n) ≤
            (ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) * V1) *
              ENNReal.ofReal S_r.toMomentTree.mass := by
          have h2 := list_map_ennreal_sum_le F_low _
            (fun S_w => (ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) * V1) *
              ENNReal.ofReal S_w.toMomentTree.mass) hw_bound
          have hmass_pos_low : ∀ S_w ∈ F_low, 0 ≤ S_w.toMomentTree.mass := by
            intro S_w hSw
            dsimp [F_low] at hSw
            rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSw
            have hSw_Sr := BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopLow S_r
              (List.mem_of_mem_filter hSw)
            exact (BinMomentTree.mass_pos
              (BinMeasureTree.toMomentTree_spec
                (BinMeasureTree.allSubtrees_valid_and_le hSr_v hSw_Sr).1).2.2.2.1).le
          rw [list_map_const_mul_ofReal_sum_le F_low _ _ hmass_pos_low] at h2
          have hsum_low_le : (F_low.map (fun S_w => S_w.toMomentTree.mass)).sum ≤
              S_r.toMomentTree.mass := by
            dsimp [F_low]
            have hmap_eq :
                ((S_r.stoppedFrontierM stopLow).map (fun S_w => S_w.toMomentTree.mass)) =
                  ((S_r.stoppedFrontierM stopLow).map BinMeasureTree.toMomentTree).map
                    BinMomentTree.mass := by
              simp only [List.map_map]; rfl
            rw [hmap_eq, BinMeasureTree.stoppedFrontierM_map_toMomentTree]
            exact BinMomentTree.stoppedFrontier_mass_sum_le stopLow hrv
          calc
            μ_vol (⋃ S_w ∈ F_low, ⋃ (U ∈ S_w.allSubtrees)
                (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                U.toMomentTree.momentBall n)
                ≤ (ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) * V1) *
                    ENNReal.ofReal ((F_low.map (fun S_w => S_w.toMomentTree.mass)).sum) :=
              (measure_biUnion_list_le μ_vol F_low _).trans h2
            _ ≤ (ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) * V1) *
                  ENNReal.ofReal S_r.toMomentTree.mass :=
              mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum_low_le)
        have hhigh_r := h_high hlarge S_r hSrT hr1 hrW
        have hA'_eq : 1 + (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) = A'_n := by
          dsimp [A'_n]; ring
        have hδ_le_one : ENNReal.ofReal δ_n * V1 * ENNReal.ofReal S_r.toMomentTree.mass ≤
            ENNReal.ofReal 1 * V1 * ENNReal.ofReal S_r.toMomentTree.mass :=
          mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hδ₁) le_rfl) le_rfl
        calc
          μ_vol (⋃ (U ∈ S_r.allSubtrees)
              (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
              U.toMomentTree.momentBall n)
              ≤ μ_vol ((⋃ (U ∈ S_r.unstoppedNodesM stopLow)
                  (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                  U.toMomentTree.momentBall n) ∪
                ⋃ S_w ∈ F_low, ⋃ (U ∈ S_w.allSubtrees)
                  (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                  U.toMomentTree.momentBall n) := measure_mono hcover_r
          _ ≤ μ_vol (⋃ (U ∈ S_r.unstoppedNodesM stopLow)
                (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                U.toMomentTree.momentBall n) +
              μ_vol (⋃ S_w ∈ F_low, ⋃ (U ∈ S_w.allSubtrees)
                (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
                U.toMomentTree.momentBall n) := measure_union_le _ _
          _ ≤ ENNReal.ofReal δ_n * V1 * ENNReal.ofReal S_r.toMomentTree.mass +
              (ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) * V1) *
                ENNReal.ofReal S_r.toMomentTree.mass := add_le_add hhigh_r hlow_union
          _ ≤ ENNReal.ofReal 1 * V1 * ENNReal.ofReal S_r.toMomentTree.mass +
              (ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n) * V1) *
                ENNReal.ofReal S_r.toMomentTree.mass := add_le_add hδ_le_one le_rfl
          _ = (ENNReal.ofReal 1 + ENNReal.ofReal (1 + 2 * C_block + (1 / 5 : ℝ) * A'_n)) *
              V1 * ENNReal.ofReal S_r.toMomentTree.mass := by ring
          _ = ENNReal.ofReal A'_n * V1 * ENNReal.ofReal S_r.toMomentTree.mass := by
            rw [← ENNReal.ofReal_add zero_le_one (by positivity), hA'_eq]
    have hsub :
        (⋃ (U ∈ T.allSubtrees)
          (_ : mark U.rootMeasure ∧
               1 ≤ U.toMomentTree.momentScale n ∧ U.toMomentTree.momentScale n ≤ W),
          U.toMomentTree.momentBall n) ⊆
        ⋃ (U ∈ T.allSubtrees)
          (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
          U.toMomentTree.momentBall n := by
      intro x hx
      simp only [mem_iUnion] at hx ⊢
      rcases hx with ⟨U, hUT, ⟨hmU, hU1, _⟩, hxU⟩
      exact ⟨U, hUT, ⟨hmU, hU1⟩, hxU⟩
    have hT_rec := hrec T.treeSize T (BinMeasureTree.self_mem_allSubtrees T) rfl hT_low hT_high
    have hA'_le_20 : A'_n ≤ 20 * C_block := by dsimp [A'_n]; linarith
    calc
      μ_vol (⋃ (U ∈ T.allSubtrees)
          (_ : mark U.rootMeasure ∧
               1 ≤ U.toMomentTree.momentScale n ∧ U.toMomentTree.momentScale n ≤ W),
          U.toMomentTree.momentBall n)
          ≤ μ_vol (⋃ (U ∈ T.allSubtrees)
              (_ : mark U.rootMeasure ∧ 1 ≤ U.toMomentTree.momentScale n),
              U.toMomentTree.momentBall n) := measure_mono hsub
      _ ≤ ENNReal.ofReal A'_n * V1 * ENNReal.ofReal T.toMomentTree.mass := hT_rec
      _ ≤ ENNReal.ofReal (20 * C_block) * V1 * ENNReal.ofReal T.toMomentTree.mass :=
        mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hA'_le_20) le_rfl) le_rfl

/-- Reduction of an arbitrary `[R₀, exp(1 / 2) * R₀]` block on a subtree `S_w` (`R₀ > 0`) to
unit-scale `[1, exp(1 / 2)]` rooted subtrees `S_u.rescaleMeasure n R₀`. -/
theorem reduce_block_to_unit_root {n : ℕ} (hn : 0 < n)
    {S_w : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hSw : S_w.Valid)
    (mark : Measure (EuclideanSpace ℝ (Fin n)) → Prop)
    {C_block R₀ : ℝ} (_hC : 0 ≤ C_block) (hR₀ : 0 < R₀)
    (h_unit : ∀ S_u ∈ S_w.allSubtrees,
      R₀ ≤ S_u.toMomentTree.momentScale n →
      S_u.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀ →
      let S_u' := S_u.rescaleMeasure n R₀
      volume (⋃ (U' ∈ S_u'.allSubtrees)
        (_ : mark (scaleMeasure n R₀⁻¹ U'.rootMeasure) ∧
             1 ≤ U'.toMomentTree.momentScale n),
        U'.toMomentTree.momentBall n) ≤
      ENNReal.ofReal C_block * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal S_u'.toMomentTree.mass) :
    volume (⋃ (U ∈ S_w.allSubtrees)
      (_ : mark U.rootMeasure ∧
           R₀ ≤ U.toMomentTree.momentScale n ∧
           U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
      U.toMomentTree.momentBall n) ≤
    ENNReal.ofReal C_block * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      ENNReal.ofReal S_w.toMomentTree.mass := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hRn_pos : 0 < R₀ ^ n := pow_pos hR₀ n
  let stopTop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun u =>
    @decide (u.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀) (Classical.propDecidable _)
  let F_top := (S_w.stoppedFrontierM stopTop).filter
    (fun S_u => @decide (R₀ ≤ S_u.toMomentTree.momentScale n) (Classical.propDecidable _))
  have hcover :
      (⋃ (U ∈ S_w.allSubtrees)
        (_ : mark U.rootMeasure ∧
             R₀ ≤ U.toMomentTree.momentScale n ∧
             U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
        U.toMomentTree.momentBall n) ⊆
      ⋃ S_u ∈ F_top, ⋃ (U ∈ S_u.allSubtrees)
        (_ : mark U.rootMeasure ∧ R₀ ≤ U.toMomentTree.momentScale n),
        U.toMomentTree.momentBall n := by
    intro x hx
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨V, hVSw, ⟨hmV, hVR₀, hVtop⟩, hxV⟩
    rcases BinMeasureTree.allSubtrees_mem_unstopped_or_stoppedFrontierM stopTop S_w hVSw with
      hun | ⟨S_u, hSu, hVSu⟩
    · have hs_f := (BinMeasureTree.mem_unstoppedNodesM_mem_allSubtrees stopTop S_w hun).2
      have hgt : Real.exp (1 / 2 : ℝ) * R₀ < V.toMomentTree.momentScale n := by
        simpa [stopTop] using hs_f
      linarith
    · have hSu_Sw : S_u ∈ S_w.allSubtrees := by
        rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSu
        exact BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopTop S_w
          (List.mem_of_mem_filter hSu)
      have hSu_v := (BinMeasureTree.allSubtrees_valid_and_le hSw hSu_Sw).1
      have huv := (BinMeasureTree.toMomentTree_spec hSu_v).2.2.2.1
      have hV_v := (BinMeasureTree.allSubtrees_valid_and_le hSw hVSw).1
      have hvv := (BinMeasureTree.toMomentTree_spec hV_v).2.2.2.1
      have hV_le_Su : V.toMomentTree.momentScale n ≤ S_u.toMomentTree.momentScale n := by
        have hmem_all : V.toMomentTree ∈ S_u.toMomentTree.allNodes := by
          rw [BinMeasureTree.allNodes_toMomentTree_eq_map]
          exact List.mem_map_of_mem hVSu
        exact Real.rpow_le_rpow (BinMomentTree.mass_pos hvv).le
          (BinMomentTree.allNodes_mass_le huv _ hmem_all) (by positivity)
      have hSu_top : S_u ∈ F_top :=
        List.mem_filter.mpr ⟨hSu, by simpa using hVR₀.trans hV_le_Su⟩
      exact ⟨S_u, hSu_top, V, hVSu, ⟨hmV, hVR₀⟩, hxV⟩
  set V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have heach : ∀ S_u ∈ F_top,
      volume (⋃ (U ∈ S_u.allSubtrees)
        (_ : mark U.rootMeasure ∧ R₀ ≤ U.toMomentTree.momentScale n),
        U.toMomentTree.momentBall n) ≤
      (ENNReal.ofReal C_block * V1) * ENNReal.ofReal S_u.toMomentTree.mass := by
    intro S_u hSu_top
    have hSu_st : S_u ∈ S_w.stoppedFrontierM stopTop := List.mem_of_mem_filter hSu_top
    have hSu_low : R₀ ≤ S_u.toMomentTree.momentScale n := by
      simpa using List.of_mem_filter hSu_top
    rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSu_st
    rcases List.mem_filter.mp hSu_st with ⟨hSu_full, hs⟩
    have hSu_Sw := BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopTop S_w hSu_full
    have hSu_high : S_u.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀ := by
      simpa [stopTop] using hs
    have hSu_v := (BinMeasureTree.allSubtrees_valid_and_le hSw hSu_Sw).1
    obtain ⟨hSu'_v, _, hSu'_tm, hSu'_all⟩ := BinMeasureTree.rescaleMeasure_spec hn hR₀ hSu_v
    have hSu'_mass : (S_u.rescaleMeasure n R₀).toMomentTree.mass =
        S_u.toMomentTree.mass / R₀ ^ n := by
      rw [hSu'_tm]
      exact (BinMomentTree.rescale_spec hR₀ (BinMeasureTree.toMomentTree_spec hSu_v).2.2.2.1).2.1
    have hsmul_sub :
        (⋃ (U ∈ S_u.allSubtrees)
          (_ : mark U.rootMeasure ∧ R₀ ≤ U.toMomentTree.momentScale n),
          U.toMomentTree.momentBall n) ⊆
        R₀ • ⋃ (U' ∈ (S_u.rescaleMeasure n R₀).allSubtrees)
          (_ : mark (scaleMeasure n R₀⁻¹ U'.rootMeasure) ∧
               1 ≤ U'.toMomentTree.momentScale n),
          U'.toMomentTree.momentBall n := by
      intro x hx
      simp only [mem_iUnion, Set.mem_smul_set] at hx ⊢
      rcases hx with ⟨U, hUSu, ⟨hmU, hUR₀⟩, hxU⟩
      have hU_v := (BinMeasureTree.allSubtrees_valid_and_le hSu_v hUSu).1
      obtain ⟨hU'_v, hU'_rm, _, _⟩ := BinMeasureTree.rescaleMeasure_spec hn hR₀ hU_v
      obtain ⟨hfinU, hneU, h₂U, _, hmU_eq, _, _⟩ := BinMeasureTree.toMomentTree_spec hU_v
      have : IsFiniteMeasure U.rootMeasure := hfinU
      have hmb := (scaleMeasure_integrable_and_momentBall hn hR₀ U.rootMeasure hneU h₂U).2
      rw [(BinMeasureTree.momentBall_toMomentTree_eq hU_v).1] at hxU
      rw [hmb] at hxU
      rcases hxU with ⟨y, hy, rfl⟩
      refine ⟨y, ⟨U.rescaleMeasure n R₀, ?_, ?_, ?_⟩, rfl⟩
      · rw [hSu'_all]; exact List.mem_map_of_mem hUSu
      · refine ⟨?_, ?_⟩
        · rw [hU'_rm, scaleMeasure_inv_cancel hR₀]; exact hmU
        · rw [(BinMeasureTree.momentBall_toMomentTree_eq hU'_v).2, hU'_rm,
            scaleMeasure_univ_toReal hR₀,
            Real.div_rpow (measure_univ_toReal_pos hneU).le hRn_pos.le,
            ← Real.rpow_natCast R₀ n, ← Real.rpow_mul hR₀.le, mul_one_div_cancel hn_pos.ne',
            Real.rpow_one, one_le_div hR₀]
          rwa [(BinMeasureTree.momentBall_toMomentTree_eq hU_v).2] at hUR₀
      · rwa [(BinMeasureTree.momentBall_toMomentTree_eq hU'_v).1, hU'_rm]
    have hunit_bound := h_unit S_u hSu_Sw hSu_low hSu_high
    dsimp only at hunit_bound
    calc
      volume (⋃ (U ∈ S_u.allSubtrees)
          (_ : mark U.rootMeasure ∧ R₀ ≤ U.toMomentTree.momentScale n),
          U.toMomentTree.momentBall n)
          ≤ volume (R₀ • ⋃ (U' ∈ (S_u.rescaleMeasure n R₀).allSubtrees)
              (_ : mark (scaleMeasure n R₀⁻¹ U'.rootMeasure) ∧
                   1 ≤ U'.toMomentTree.momentScale n),
              U'.toMomentTree.momentBall n) := measure_mono hsmul_sub
      _ = ENNReal.ofReal (R₀ ^ n) *
            volume (⋃ (U' ∈ (S_u.rescaleMeasure n R₀).allSubtrees)
              (_ : mark (scaleMeasure n R₀⁻¹ U'.rootMeasure) ∧
                   1 ≤ U'.toMomentTree.momentScale n),
              U'.toMomentTree.momentBall n) := volume_smul_set_eq hR₀ _
      _ ≤ ENNReal.ofReal (R₀ ^ n) *
            (ENNReal.ofReal C_block * V1 *
              ENNReal.ofReal (S_u.rescaleMeasure n R₀).toMomentTree.mass) :=
        mul_le_mul' le_rfl hunit_bound
      _ = (ENNReal.ofReal C_block * V1) * ENNReal.ofReal S_u.toMomentTree.mass := by
        rw [hSu'_mass]
        have hmul_cancel : ENNReal.ofReal (R₀ ^ n) *
            ENNReal.ofReal (S_u.toMomentTree.mass / R₀ ^ n) =
            ENNReal.ofReal S_u.toMomentTree.mass := by
          rw [← ENNReal.ofReal_mul hRn_pos.le, mul_div_cancel₀ _ hRn_pos.ne']
        calc
          ENNReal.ofReal (R₀ ^ n) *
              (ENNReal.ofReal C_block * V1 * ENNReal.ofReal (S_u.toMomentTree.mass / R₀ ^ n))
              = (ENNReal.ofReal C_block * V1) *
                  (ENNReal.ofReal (R₀ ^ n) *
                    ENNReal.ofReal (S_u.toMomentTree.mass / R₀ ^ n)) := by ring
          _ = (ENNReal.ofReal C_block * V1) * ENNReal.ofReal S_u.toMomentTree.mass := by
            rw [hmul_cancel]
  have h1 := (measure_mono hcover).trans (measure_biUnion_list_le volume F_top _)
  have h2 := list_map_ennreal_sum_le F_top _
    (fun S_u => (ENNReal.ofReal C_block * V1) * ENNReal.ofReal S_u.toMomentTree.mass) heach
  have hmass_nn : ∀ S_u ∈ F_top, 0 ≤ S_u.toMomentTree.mass := by
    intro S_u hSu
    have hSu_st := List.mem_of_mem_filter hSu
    rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSu_st
    have hSu_Sw := BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopTop S_w
      (List.mem_of_mem_filter hSu_st)
    exact (BinMomentTree.mass_pos
      (BinMeasureTree.toMomentTree_spec
        (BinMeasureTree.allSubtrees_valid_and_le hSw hSu_Sw).1).2.2.2.1).le
  rw [list_map_const_mul_ofReal_sum_le F_top _ _ hmass_nn] at h2
  have hsum_le : (F_top.map (fun S_u => S_u.toMomentTree.mass)).sum ≤ S_w.toMomentTree.mass := by
    have hfilt : (F_top.map (fun S_u => S_u.toMomentTree.mass)).sum ≤
        ((S_w.stoppedFrontierM stopTop).map (fun S_u => S_u.toMomentTree.mass)).sum := by
      refine BinMomentTree.list_map_filter_sum_le _ _ _ fun S_u hSu => ?_
      rw [BinMeasureTree.stoppedFrontierM_eq_filter_fullFrontierM] at hSu
      have hSu_Sw := BinMeasureTree.mem_fullFrontierM_mem_allSubtrees stopTop S_w
        (List.mem_of_mem_filter hSu)
      exact (BinMomentTree.mass_pos
        (BinMeasureTree.toMomentTree_spec
          (BinMeasureTree.allSubtrees_valid_and_le hSw hSu_Sw).1).2.2.2.1).le
    have hmap_eq : ((S_w.stoppedFrontierM stopTop).map (fun S_u => S_u.toMomentTree.mass)) =
        ((S_w.stoppedFrontierM stopTop).map BinMeasureTree.toMomentTree).map
          BinMomentTree.mass := List.map_map.symm
    rw [hmap_eq, BinMeasureTree.stoppedFrontierM_map_toMomentTree] at hfilt
    exact hfilt.trans
      (BinMomentTree.stoppedFrontier_mass_sum_le stopTop
        (BinMeasureTree.toMomentTree_spec hSw).2.2.2.1)
  calc
    volume (⋃ (U ∈ S_w.allSubtrees)
        (_ : mark U.rootMeasure ∧
             R₀ ≤ U.toMomentTree.momentScale n ∧
             U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
        U.toMomentTree.momentBall n)
        ≤ (ENNReal.ofReal C_block * V1) *
            ENNReal.ofReal ((F_top.map (fun S_u => S_u.toMomentTree.mass)).sum) := h1.trans h2
    _ ≤ ENNReal.ofReal C_block * V1 * ENNReal.ofReal S_w.toMomentTree.mass :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum_le)

/-! ### Unconditional Discrete / Octave-Separated Laminar `O(1)` Windowed Tree Theorem -/

/-- Pure real-number radius bound inside a unit-scale epoch (`m ^ (2 / n) ≤ e`). -/
theorem single_ball_epoch_radius_pow_le {n : ℕ} (hn : 0 < n)
    {m V V_a : ℝ} (hm_pos : 0 < m) (hV_nn : 0 ≤ V)
    (hm_high : m ^ (2 / (n : ℝ)) ≤ Real.exp 1)
    (hV_lb : V_a - Real.log 2 / (3 * (n : ℝ)) ≤ V) :
    (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V))) ^ n ≤
      Real.exp ((1 / 3 : ℝ) * (Real.log 2 / (6 * Real.exp 1))) * m *
        Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (m ^ (2 / (n : ℝ))) V with hle | hgt
  · have h0 : max 0 (m ^ (2 / (n : ℝ)) - V) = 0 := max_eq_left (by linarith)
    rw [h0, Real.sqrt_zero, zero_pow hn.ne']
    positivity
  · rw [max_eq_right (by linarith)]
    have hm_rpow_pos : 0 < m ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hm_pos _
    have hbase_le : m ^ (2 / (n : ℝ)) - V ≤ m ^ (2 / (n : ℝ)) * Real.exp (-V / Real.exp 1) := by
      have hdiv_ge : V / Real.exp 1 ≤ V / m ^ (2 / (n : ℝ)) :=
        div_le_div_of_nonneg_left hV_nn hm_rpow_pos hm_high
      have hexp1 : 1 - V / m ^ (2 / (n : ℝ)) ≤ Real.exp (-(V / m ^ (2 / (n : ℝ)))) := by
        linarith [Real.add_one_le_exp (-(V / m ^ (2 / (n : ℝ))))]
      have hexp2 : Real.exp (-(V / m ^ (2 / (n : ℝ)))) ≤ Real.exp (-V / Real.exp 1) := by
        rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hdiv_ge)
      have hfac : m ^ (2 / (n : ℝ)) - V = m ^ (2 / (n : ℝ)) * (1 - V / m ^ (2 / (n : ℝ))) := by
        field_simp [hm_rpow_pos.ne']
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (hexp1.trans hexp2) hm_rpow_pos.le
    have hsqrt_pow : (Real.sqrt (m ^ (2 / (n : ℝ)) - V)) ^ n ≤
        m * Real.exp (-((n : ℝ) / (2 * Real.exp 1)) * V) := by
      have h1 : Real.sqrt (m ^ (2 / (n : ℝ)) - V) ≤
          m ^ (1 / (n : ℝ)) * Real.exp (-V / (2 * Real.exp 1)) := by
        have hrhs_sq : (m ^ (1 / (n : ℝ)) * Real.exp (-V / (2 * Real.exp 1))) ^ 2 =
            m ^ (2 / (n : ℝ)) * Real.exp (-V / Real.exp 1) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, sq, ← Real.exp_add]
          congr 1
          · congr 1; ring
          · congr 1; ring
        rw [← Real.sqrt_sq (by positivity : 0 ≤ m ^ (1 / (n : ℝ)) * Real.exp (-V / (2 * Real.exp 1))),
          hrhs_sq]
        exact Real.sqrt_le_sqrt hbase_le
      calc
        (Real.sqrt (m ^ (2 / (n : ℝ)) - V)) ^ n
            ≤ (m ^ (1 / (n : ℝ)) * Real.exp (-V / (2 * Real.exp 1))) ^ n :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 n
        _ = m * Real.exp (-((n : ℝ) / (2 * Real.exp 1)) * V) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
            one_div_mul_cancel hn_pos.ne', Real.rpow_one, ← Real.exp_nat_mul]
          congr 2; ring
    have hexp_lam : Real.exp (-((n : ℝ) / (2 * Real.exp 1)) * V) ≤
        Real.exp ((1 / 3 : ℝ) * (Real.log 2 / (6 * Real.exp 1))) *
          Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hα_pos : 0 < (n : ℝ) / (2 * Real.exp 1) := by positivity
      have h2 := mul_le_mul_of_nonneg_left hV_lb
        (by positivity : 0 ≤ (1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)))
      calc
        -((n : ℝ) / (2 * Real.exp 1)) * V
            ≤ -((1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V) := by nlinarith
        _ ≤ -((1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) *
              (V_a - Real.log 2 / (3 * (n : ℝ)))) := neg_le_neg h2
        _ = (1 / 3 : ℝ) * (Real.log 2 / (6 * Real.exp 1)) +
              (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) := by
          field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
          ring
    calc
      (Real.sqrt (m ^ (2 / (n : ℝ)) - V)) ^ n
          ≤ m * Real.exp (-((n : ℝ) / (2 * Real.exp 1)) * V) := hsqrt_pow
      _ ≤ m * (Real.exp ((1 / 3 : ℝ) * (Real.log 2 / (6 * Real.exp 1))) *
            Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a)) :=
        mul_le_mul_of_nonneg_left hexp_lam hm_pos.le
      _ = Real.exp ((1 / 3 : ℝ) * (Real.log 2 / (6 * Real.exp 1))) * m *
            Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) := by ring

/-- Pure real-number radius bound at an epoch root (`m_a ^ (2 / n) ≤ e`). -/
theorem epoch_root_radius_pow_le {n : ℕ} (hn : 0 < n)
    {m_a V_a : ℝ} (hma_pos : 0 < m_a) (hVa_nn : 0 ≤ V_a)
    (hma_high : m_a ^ (2 / (n : ℝ)) ≤ Real.exp 1) :
    (Real.sqrt (max 0 (m_a ^ (2 / (n : ℝ)) - V_a))) ^ n ≤
      m_a * Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (m_a ^ (2 / (n : ℝ))) V_a with hle | hgt
  · rw [max_eq_left (by linarith), Real.sqrt_zero, zero_pow hn.ne']; positivity
  · rw [max_eq_right (by linarith)]
    have hm_rp : 0 < m_a ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hma_pos _
    have hbase : m_a ^ (2 / (n : ℝ)) - V_a ≤
        m_a ^ (2 / (n : ℝ)) * Real.exp (-V_a / Real.exp 1) := by
      have hd : V_a / Real.exp 1 ≤ V_a / m_a ^ (2 / (n : ℝ)) :=
        div_le_div_of_nonneg_left hVa_nn hm_rp hma_high
      have he1 : 1 - V_a / m_a ^ (2 / (n : ℝ)) ≤ Real.exp (-(V_a / m_a ^ (2 / (n : ℝ)))) := by
        linarith [Real.add_one_le_exp (-(V_a / m_a ^ (2 / (n : ℝ))))]
      have he2 : Real.exp (-(V_a / m_a ^ (2 / (n : ℝ)))) ≤ Real.exp (-V_a / Real.exp 1) := by
        rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hd)
      have hf : m_a ^ (2 / (n : ℝ)) - V_a =
          m_a ^ (2 / (n : ℝ)) * (1 - V_a / m_a ^ (2 / (n : ℝ))) := by
        field_simp [hm_rp.ne']
      rw [hf]; exact mul_le_mul_of_nonneg_left (he1.trans he2) hm_rp.le
    have h1 : Real.sqrt (m_a ^ (2 / (n : ℝ)) - V_a) ≤
        m_a ^ (1 / (n : ℝ)) * Real.exp (-V_a / (2 * Real.exp 1)) := by
      have hsq : (m_a ^ (1 / (n : ℝ)) * Real.exp (-V_a / (2 * Real.exp 1))) ^ 2 =
          m_a ^ (2 / (n : ℝ)) * Real.exp (-V_a / Real.exp 1) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hma_pos.le, sq, ← Real.exp_add]
        congr 1 <;> (congr 1; ring)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ m_a ^ (1 / (n : ℝ)) * Real.exp (-V_a / (2 * Real.exp 1))),
        hsq]
      exact Real.sqrt_le_sqrt hbase
    calc
      (Real.sqrt (m_a ^ (2 / (n : ℝ)) - V_a)) ^ n
          ≤ (m_a ^ (1 / (n : ℝ)) * Real.exp (-V_a / (2 * Real.exp 1))) ^ n :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 n
      _ = m_a * Real.exp (-(((n : ℝ) / (2 * Real.exp 1)) * V_a)) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hma_pos.le,
          one_div_mul_cancel hn_pos.ne', Real.rpow_one, ← Real.exp_nat_mul]
        congr 2; ring
      _ ≤ m_a * Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hma_pos.le
        have hα_pos : 0 < (n : ℝ) / (2 * Real.exp 1) := by positivity
        nlinarith

/-- Pure real-number radius bound in the high-variance regime (`m ^ (2 / n) / 16 < V`, `n ≥ 2`). -/
theorem high_var_single_ball_radius_pow_le {n : ℕ} (hn : 2 ≤ n)
    {m V : ℝ} (hm_pos : 0 < m) (hV_gt : (m ^ (2 / (n : ℝ))) / 16 < V) :
    (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V))) ^ n ≤
      m * Real.exp (-((n : ℝ) - 2) / 64) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : n ≠ 0 := by omega
  rcases le_or_gt (m ^ (2 / (n : ℝ))) V with hle | hgt
  · rw [max_eq_left (by linarith), Real.sqrt_zero, zero_pow hn_ne]; positivity
  · rw [max_eq_right (by linarith)]
    let z := V / m ^ (2 / (n : ℝ))
    have hm_rp : 0 < m ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hm_pos _
    have hz_ge : (1 / 32 : ℝ) ≤ z := by dsimp [z]; rw [le_div_iff₀ hm_rp]; linarith
    have hz_lt : z < 1 := by dsimp [z]; rwa [div_lt_one hm_rp]
    have hpow2 := (phaseA_high_var_F_n_bound hn hz_ge hz_lt).2
    have hfac : m ^ (2 / (n : ℝ)) - V = m ^ (2 / (n : ℝ)) * (1 - z) := by
      dsimp [z]; field_simp [hm_rp.ne']
    have h1z : 0 ≤ 1 - z := by linarith
    have hsqrt_eq : (Real.sqrt (m ^ (2 / (n : ℝ)) - V)) ^ n =
        m * (1 - z) ^ ((n : ℝ) / 2) := by
      rw [hfac, Real.sqrt_mul hm_rp.le, mul_pow,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm_rp.le,
        ← Real.rpow_mul hm_pos.le,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1z]
      congr 1
      · have : (2 / (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ)) = 1 := by
          field_simp [hn_pos.ne']
        rw [this, Real.rpow_one]
      · congr 1; ring
    rw [hsqrt_eq]
    exact mul_le_mul_of_nonneg_left hpow2 hm_pos.le

/-- Single moment-ball volume bound inside a unit-scale epoch `S_a` (`m ^ (2 / n) ≤ e`). -/
theorem single_ball_epoch_vol_le {n : ℕ} (hn : 0 < n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (_h₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν)
    {V_a : ℝ} (_hVa : 0 ≤ V_a)
    (hm_high : (ν univ).toReal ^ (2 / (n : ℝ)) ≤ Real.exp 1)
    (hV_lb : V_a - Real.log 2 / (3 * (n : ℝ)) ≤
      (ν univ).toReal⁻¹ * ∫ y, ‖y - ((ν univ).toReal⁻¹ • ∫ z, z ∂ν)‖ ^ 2 ∂ν) :
    let lam : ℝ := 1 / 3
    let α : ℝ := (n : ℝ) / (2 * Real.exp 1)
    let δ : ℝ := Real.log 2 / (6 * Real.exp 1)
    volume (momentBallMeasure n ν) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal (Real.exp (lam * δ) * (ν univ).toReal * Real.exp (-lam * α * V_a)) := by
  intro lam α δ
  have hm_pos : 0 < (ν univ).toReal := measure_univ_toReal_pos hν
  have hV_nn : 0 ≤ (ν univ).toReal⁻¹ * ∫ y, ‖y - ((ν univ).toReal⁻¹ • ∫ z, z ∂ν)‖ ^ 2 ∂ν :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (integral_nonneg fun _ => sq_nonneg _)
  unfold momentBallMeasure
  rw [volume_ball_eq_V1_mul_pow hn _ (Real.sqrt_nonneg _)]
  exact mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (single_ball_epoch_radius_pow_le hn hm_pos hV_nn hm_high hV_lb))

/-- Pure tuple version of the far-shell two-ball protrusion bound inside shell `k`. -/
theorem far_shell_protrusion_tuple_le {n k : ℕ} (hn : 0 < n)
    {m_ν V_ν m_a V_a : ℝ} (c_ν c_a : EuclideanSpace ℝ (Fin n))
    (hm_act : 1 ≤ m_ν) (hma_pos : 0 < m_a) (hVν_nn : 0 ≤ V_ν)
    (hm_shell : m_ν ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a)
    (hma_high : m_a ^ (2 / (n : ℝ)) ≤ Real.exp 1)
    (hV_lb : V_a - Real.log 2 / (3 * (n : ℝ)) ≤ V_ν)
    (hdrift : ‖c_ν - c_a‖ ^ 2 ≤ (1 / 6 : ℝ) * (m_a ^ (2 / (n : ℝ)) - m_ν ^ (2 / (n : ℝ)))) :
    volume (Metric.ball c_ν (Real.sqrt (max 0 (m_ν ^ (2 / (n : ℝ)) - V_ν))) \
        Metric.ball c_a (Real.sqrt (max 0 (m_a ^ (2 / (n : ℝ)) - V_a)))) ≤
      ENNReal.ofReal 2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal (m_ν * Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) *
          (3 / 4 : ℝ) ^ (k + 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmν_pos : 0 < m_ν := lt_of_lt_of_le zero_lt_one hm_act
  set r_ν := Real.sqrt (max 0 (m_ν ^ (2 / (n : ℝ)) - V_ν))
  set r_a := Real.sqrt (max 0 (m_a ^ (2 / (n : ℝ)) - V_a))
  rcases (Metric.ball c_ν r_ν \ Metric.ball c_a r_a).eq_empty_or_nonempty with hemp | hne_diff
  · rw [hemp]; simp
  · obtain ⟨x₀, hx₀ν, hx₀_not_a⟩ := hne_diff
    have hrν_pos : 0 < r_ν :=
      lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx₀ν)
    have hVν_lt : V_ν < m_ν ^ (2 / (n : ℝ)) := by
      by_contra hge
      push Not at hge
      have h0 : max 0 (m_ν ^ (2 / (n : ℝ)) - V_ν) = 0 := max_eq_left (by linarith)
      have : r_ν = 0 := by dsimp [r_ν]; rw [h0, Real.sqrt_zero]
      linarith
    have hrν_sq : r_ν ^ 2 = m_ν ^ (2 / (n : ℝ)) - V_ν := by
      dsimp [r_ν]
      rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
    set ΔR2 := m_a ^ (2 / (n : ℝ)) - m_ν ^ (2 / (n : ℝ))
    have h2k_le : (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤ m_a / m_ν := by
      rw [le_div_iff₀ hmν_pos]
      have hpow_pos : 0 < (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
      have hmul := mul_le_mul_of_nonneg_left hm_shell hpow_pos.le
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero,
        one_mul] at hmul
      simpa [mul_comm] using hmul
    have hΔR2_lb : m_ν ^ (2 / (n : ℝ)) * ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ)) ≤
        ΔR2 := by
      have h1 : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (2 / (n : ℝ))) ≤ (m_a / m_ν) ^ (2 / (n : ℝ)) := by
        rw [Real.rpow_mul zero_le_two]
        exact Real.rpow_le_rpow (by positivity) h2k_le (by positivity)
      have h2 : 1 + (2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (2 / (n : ℝ))) := by
        rw [Real.rpow_def_of_pos zero_lt_two]
        have heq : Real.log 2 * (((k + 1 : ℕ) : ℝ) * (2 / (n : ℝ))) =
            (2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ) := by ring
        rw [heq]
        linarith [Real.add_one_le_exp ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ))]
      have hfac : ΔR2 = m_ν ^ (2 / (n : ℝ)) * ((m_a / m_ν) ^ (2 / (n : ℝ)) - 1) := by
        dsimp [ΔR2]
        rw [Real.div_rpow hma_pos.le hmν_pos.le]
        field_simp [(Real.rpow_pos_of_pos hmν_pos (2 / (n : ℝ))).ne']
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hmν_pos.le _)
    have hmν_rpow_ge_one : 1 ≤ m_ν ^ (2 / (n : ℝ)) :=
      Real.one_le_rpow hm_act (by positivity)
    have hΔR2_ge_6ε : 6 * (Real.log 2 / (3 * (n : ℝ))) ≤ ΔR2 := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hstep1 : (2 * Real.log 2 / (n : ℝ)) * 1 ≤
          (2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hk1 (by positivity)
      have hstep2 : 1 * ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ)) ≤ ΔR2 :=
        (mul_le_mul_of_nonneg_right hmν_rpow_ge_one (by positivity)).trans hΔR2_lb
      calc
        6 * (Real.log 2 / (3 * (n : ℝ))) = 1 * ((2 * Real.log 2 / (n : ℝ)) * 1) := by ring
        _ ≤ 1 * ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ)) := by linarith
        _ ≤ ΔR2 := hstep2
    have hΔR2_pos : 0 < ΔR2 := lt_of_lt_of_le (by positivity) hΔR2_ge_6ε
    have hra_sq_pos : 0 < m_a ^ (2 / (n : ℝ)) - V_a := by
      have : m_a ^ (2 / (n : ℝ)) - V_a = ΔR2 + (m_ν ^ (2 / (n : ℝ)) - V_ν) + (V_ν - V_a) := by
        dsimp [ΔR2]; ring
      linarith
    have hra_pos : 0 < r_a := by
      dsimp [r_a]
      rw [max_eq_right hra_sq_pos.le]
      exact Real.sqrt_pos.mpr hra_sq_pos
    have hra_sq : r_a ^ 2 = m_a ^ (2 / (n : ℝ)) - V_a := by
      dsimp [r_a]
      rw [max_eq_right hra_sq_pos.le, Real.sq_sqrt hra_sq_pos.le]
    set s := ‖c_ν - c_a‖
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le (norm_nonneg (c_ν - c_a)) with hs0 | hpos
      · exfalso
        have hceq : c_ν = c_a := sub_eq_zero.mp (norm_eq_zero.mp hs0.symm)
        have hr_lt : r_ν < r_a := by
          have hsq_lt : r_ν ^ 2 < r_a ^ 2 := by
            rw [hrν_sq, hra_sq]
            have : (m_a ^ (2 / (n : ℝ)) - V_a) - (m_ν ^ (2 / (n : ℝ)) - V_ν) =
                ΔR2 + (V_ν - V_a) := by dsimp [ΔR2]; ring
            linarith
          nlinarith [hrν_pos, hra_pos]
        apply hx₀_not_a
        rw [← hceq]
        exact Metric.ball_subset_ball hr_lt.le hx₀ν
      · exact hpos
    set τ := (r_a ^ 2 - s ^ 2 - r_ν ^ 2) / (2 * s)
    have h2sτ : (2 / 3 : ℝ) * ΔR2 ≤ 2 * s * τ := by
      have heq : 2 * s * τ = ΔR2 + (V_ν - V_a) - s ^ 2 := by
        dsimp [τ, ΔR2]
        field_simp [hs_pos.ne']
        rw [hra_sq, hrν_sq]
        ring
      linarith [hdrift, hΔR2_ge_6ε]
    have hτ_nn : 0 ≤ τ := by
      have : 0 < 2 * s * τ := lt_of_lt_of_le (by positivity) h2sτ
      exact (pos_of_mul_pos_right this (by positivity)).le
    have hτ_sq_lb : (2 / 3 : ℝ) * ΔR2 ≤ τ ^ 2 := by
      have h3 : ΔR2 ≤ 3 * s * τ := by linarith
      have hsq9 : ΔR2 ^ 2 ≤ 9 * s ^ 2 * τ ^ 2 := by
        have := pow_le_pow_left₀ hΔR2_pos.le h3 2
        linarith
      have hs_ub : 9 * s ^ 2 * τ ^ 2 ≤ (3 / 2 : ℝ) * ΔR2 * τ ^ 2 := by
        have : 9 * s ^ 2 ≤ (3 / 2 : ℝ) * ΔR2 := by linarith [hdrift]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg τ)
      nlinarith
    have hexp_arg_lb : (2 * Real.log 2 / 3) * ((k + 1 : ℕ) : ℝ) ≤
        (n : ℝ) * τ ^ 2 / (2 * r_ν ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hrν_le_m : r_ν ^ 2 ≤ m_ν ^ (2 / (n : ℝ)) := by rw [hrν_sq]; linarith
      calc
        (2 * Real.log 2 / 3) * ((k + 1 : ℕ) : ℝ) * (2 * r_ν ^ 2)
            ≤ (2 * Real.log 2 / 3) * ((k + 1 : ℕ) : ℝ) * (2 * m_ν ^ (2 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (n : ℝ) * ((2 / 3 : ℝ) *
              (m_ν ^ (2 / (n : ℝ)) * ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ)))) := by
          field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * ((2 / 3 : ℝ) * ΔR2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔR2_lb (by norm_num)) hn_pos.le
        _ ≤ (n : ℝ) * τ ^ 2 := mul_le_mul_of_nonneg_left hτ_sq_lb hn_pos.le
    have hexp_protrusion_le :
        Real.exp (-(n : ℝ) * τ ^ 2 / (2 * r_ν ^ 2)) ≤ (3 / 4 : ℝ) ^ (k + 1) := by
      have h1 : Real.exp (-(n : ℝ) * τ ^ 2 / (2 * r_ν ^ 2)) ≤
          (Real.exp (-(2 * Real.log 2 / 3))) ^ (k + 1) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        calc
          -(n : ℝ) * τ ^ 2 / (2 * r_ν ^ 2) = -((n : ℝ) * τ ^ 2 / (2 * r_ν ^ 2)) := by ring
          _ ≤ -((2 * Real.log 2 / 3) * ((k + 1 : ℕ) : ℝ)) := neg_le_neg hexp_arg_lb
          _ = ((k + 1 : ℕ) : ℝ) * -(2 * Real.log 2 / 3) := by ring
      have hbase34 : Real.exp (-(2 * Real.log 2 / 3)) ≤ 3 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have hlog2 := Real.log_two_gt_d9
        linarith [Real.add_one_le_exp (2 * Real.log 2 / 3)]
      exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le hbase34 (k + 1))
    have hmν_high : m_ν ^ (2 / (n : ℝ)) ≤ Real.exp 1 := by
      have hmν_le_ma : m_ν ≤ m_a := by
        have h2neg_le : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _))
        nlinarith
      exact (Real.rpow_le_rpow hmν_pos.le hmν_le_ma (by positivity)).trans hma_high
    have hrν_pow_le : r_ν ^ n ≤
        2 * m_ν * Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) := by
      have hrad := single_ball_epoch_radius_pow_le hn hmν_pos hVν_nn hmν_high hV_lb
      have hexplamδ_lt : Real.exp ((1 / 3 : ℝ) * (Real.log 2 / (6 * Real.exp 1))) ≤ 2 := by
        set u : ℝ := (1 / 3 : ℝ) * (Real.log 2 / (6 * Real.exp 1))
        have hu_pos : 0 < u := by dsimp [u]; positivity
        have hu_lt : u < 1 / 2 := by
          dsimp [u]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          linarith [Real.log_two_lt_d9, Real.exp_one_gt_d9]
        have hbnd := Real.exp_bound_div_one_sub_of_interval hu_pos.le (by linarith)
        have : 1 / (1 - u) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
        linarith
      calc
        r_ν ^ n ≤ Real.exp ((1 / 3 : ℝ) * (Real.log 2 / (6 * Real.exp 1))) * m_ν *
            Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) := hrad
        _ ≤ 2 * m_ν * Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexplamδ_lt hmν_pos.le) (Real.exp_pos _).le
    have hprot := volume_ball_sdiff_le_protrusion hn c_a c_ν hs_pos hra_pos hrν_pos hτ_nn
    set V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    calc
      volume (Metric.ball c_ν r_ν \ Metric.ball c_a r_a)
          ≤ V1 * ENNReal.ofReal (r_ν ^ n * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * r_ν ^ 2))) := hprot
      _ ≤ V1 * ENNReal.ofReal (2 * (m_ν *
            Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) *
            (3 / 4 : ℝ) ^ (k + 1))) := by
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
        calc
          r_ν ^ n * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * r_ν ^ 2))
              ≤ (2 * m_ν * Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a)) *
                  (3 / 4 : ℝ) ^ (k + 1) :=
            mul_le_mul hrν_pow_le hexp_protrusion_le (Real.exp_pos _).le (by positivity)
          _ = 2 * (m_ν * Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) *
                (3 / 4 : ℝ) ^ (k + 1)) := by ring
      _ = ENNReal.ofReal 2 * V1 *
            ENNReal.ofReal (m_ν * Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) *
              (3 / 4 : ℝ) ^ (k + 1)) := by
        rw [ENNReal.ofReal_mul zero_le_two]
        ring

/-- Far-shell two-ball protrusion bound `MB(ν) \ MB(ν_a)` inside shell `k` (`m_ν ≤ 2 ^ (-(k + 1)) * m_a`). -/
theorem far_shell_protrusion_vol_le {n k : ℕ} (hn : 0 < n)
    (ν ν_a : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure ν] [IsFiniteMeasure ν_a] (_hν : ν ≠ 0) (hνa : ν_a ≠ 0)
    (_h₂ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν)
    (_h₂a : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν_a)
    (hm_act : 1 ≤ (ν univ).toReal)
    (hm_shell : (ν univ).toReal ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * (ν_a univ).toReal)
    (hma_high : (ν_a univ).toReal ^ (2 / (n : ℝ)) ≤ Real.exp 1)
    (hV_lb : (ν_a univ).toReal⁻¹ * ∫ y, ‖y - ((ν_a univ).toReal⁻¹ • ∫ z, z ∂ν_a)‖ ^ 2 ∂ν_a -
        Real.log 2 / (3 * (n : ℝ)) ≤
      (ν univ).toReal⁻¹ * ∫ y, ‖y - ((ν univ).toReal⁻¹ • ∫ z, z ∂ν)‖ ^ 2 ∂ν)
    (hdrift : ‖((ν univ).toReal⁻¹ • ∫ y, y ∂ν) - ((ν_a univ).toReal⁻¹ • ∫ y, y ∂ν_a)‖ ^ 2 ≤
      (1 / 6 : ℝ) * ((ν_a univ).toReal ^ (2 / (n : ℝ)) - (ν univ).toReal ^ (2 / (n : ℝ)))) :
    let lam : ℝ := 1 / 3
    let α : ℝ := (n : ℝ) / (2 * Real.exp 1)
    let V_a : ℝ := (ν_a univ).toReal⁻¹ * ∫ y, ‖y - ((ν_a univ).toReal⁻¹ • ∫ z, z ∂ν_a)‖ ^ 2 ∂ν_a
    volume (momentBallMeasure n ν \ momentBallMeasure n ν_a) ≤
      ENNReal.ofReal 2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal ((ν univ).toReal * Real.exp (-lam * α * V_a) * (3 / 4 : ℝ) ^ (k + 1)) := by
  intro lam α V_a
  have hmν_pos : 0 < (ν univ).toReal := lt_of_lt_of_le zero_lt_one hm_act
  have hma_pos : 0 < (ν_a univ).toReal := measure_univ_toReal_pos hνa
  have hVν_nn : 0 ≤ (ν univ).toReal⁻¹ * ∫ y, ‖y - ((ν univ).toReal⁻¹ • ∫ z, z ∂ν)‖ ^ 2 ∂ν :=
    mul_nonneg (inv_nonneg.mpr hmν_pos.le) (integral_nonneg fun _ => sq_nonneg _)
  unfold momentBallMeasure
  exact far_shell_protrusion_tuple_le hn _ _ hm_act hma_pos hVν_nn hm_shell hma_high hV_lb hdrift

/-- Predicate stating that comparable distinct elements of `𝒯` are dyadic/octave-separated in mass. -/
def IsOctaveSeparated {n : ℕ} (𝒯 : Set (Measure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ν₁ ≠ ν₂ → ν₁ ≤ ν₂ → 2 * (ν₁ univ).toReal ≤ (ν₂ univ).toReal

theorem isOctaveSeparated_mono {n : ℕ}
    {A B : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hAB : A ⊆ B) (hB : IsOctaveSeparated B) : IsOctaveSeparated A :=
  fun ν₁ h1 ν₂ h2 => hB ν₁ (hAB h1) ν₂ (hAB h2)

theorem isOctaveSeparated_scale {n : ℕ} {s : ℝ} (hs : 0 < s)
    {A : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hA : IsOctaveSeparated A) :
    IsOctaveSeparated (scaleMeasure n s '' A) := by
  intro ν₁' h1 ν₂' h2 hne' hle'
  rcases h1 with ⟨ν₁, hν₁A, rfl⟩
  rcases h2 with ⟨ν₂, hν₂A, rfl⟩
  have hne : ν₁ ≠ ν₂ := fun h => hne' (congrArg _ h)
  have hle : ν₁ ≤ ν₂ := (scaleMeasure_le_iff hs).mp hle'
  have h2 := hA ν₁ hν₁A ν₂ hν₂A hne hle
  rw [scaleMeasure_univ_toReal hs, scaleMeasure_univ_toReal hs]
  have hsn_pos : 0 < s ^ n := pow_pos hs n
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hsn_pos]
  exact h2

open Classical in
/-- Reusable dyadic-octave mass-sum bound for any octave-separated laminar `Finset`. -/
theorem octaveSeparated_finset_sum_le {n : ℕ}
    (𝒢 : Finset (Measure (EuclideanSpace ℝ (Fin n))))
    (μ_top : Measure (EuclideanSpace ℝ (Fin n))) (hfin_top : IsFiniteMeasure μ_top)
    (h𝒢_oct : IsOctaveSeparated (𝒢 : Set (Measure (EuclideanSpace ℝ (Fin n)))))
    (h𝒢_le : ∀ ν ∈ 𝒢, ν ≤ μ_top)
    (h𝒢_lam : ∀ ν₁ ∈ 𝒢, ∀ ν₂ ∈ 𝒢, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂)
    (A : ℝ) :
    (∑ ν ∈ 𝒢.filter (fun ν => A / 2 < (ν univ).toReal ∧ (ν univ).toReal ≤ A),
      (ν univ).toReal) ≤ (μ_top univ).toReal := by
  have : IsFiniteMeasure μ_top := hfin_top
  refine sum_mutuallySingular_toReal_univ_le
    (fun ν hν => h𝒢_le ν (Finset.mem_filter.mp hν).1) ?_
  intro ν₁ h1 ν₂ h2 hne
  rcases Finset.mem_filter.mp h1 with ⟨hν₁G, hA1_low, hA1_high⟩
  rcases Finset.mem_filter.mp h2 with ⟨hν₂G, hA2_low, hA2_high⟩
  refine h𝒢_lam ν₁ hν₁G ν₂ hν₂G ?_ ?_
  · intro hle
    have := h𝒢_oct ν₁ hν₁G ν₂ hν₂G hne hle
    linarith
  · intro hle
    have := h𝒢_oct ν₂ hν₂G ν₁ hν₁G hne.symm hle
    linarith

open Classical in
/-- Single `e ^ (1 / 2)`-block bound `C_block = 89280` (`= 9 * 9920`) for octave-separated
finite laminar submeasure families on `BinMeasureTree`. -/
theorem octaveSeparated_single_block_bound {n : ℕ} (hn : 0 < n)
    {T_meas : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hT_valid : T_meas.Valid)
    (𝒲 : Finset (Measure (EuclideanSpace ℝ (Fin n))))
    (h𝒲_oct : IsOctaveSeparated (𝒲 : Set (Measure (EuclideanSpace ℝ (Fin n)))))
    (h𝒲_lam : ∀ ν₁ ∈ 𝒲, ∀ ν₂ ∈ 𝒲, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) :
    ∀ S_w ∈ T_meas.allSubtrees, ∀ R₀ : ℝ, 0 < R₀ →
      volume (⋃ (U ∈ S_w.allSubtrees)
        (_ : U.rootMeasure ∈ 𝒲 ∧
             R₀ ≤ U.toMomentTree.momentScale n ∧
             U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
        U.toMomentTree.momentBall n) ≤
      ENNReal.ofReal 89280 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal S_w.toMomentTree.mass := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  intro S_w hSw R₀ hR₀
  have hSw_v := (BinMeasureTree.allSubtrees_valid_and_le hT_valid hSw).1
  refine reduce_block_to_unit_root hn hSw_v (fun ν => ν ∈ 𝒲) (by norm_num) hR₀ ?_
  intro S_u hSuSw _hSu_low hSu_high
  have hSu_T := BinMeasureTree.allSubtrees_subset_of_mem hSw S_u hSuSw
  have hSu_v := (BinMeasureTree.allSubtrees_valid_and_le hT_valid hSu_T).1
  let S_r := S_u.rescaleMeasure n R₀
  obtain ⟨hSr_v, hSr_rm, _, _⟩ := BinMeasureTree.rescaleMeasure_spec hn hR₀ hSu_v
  let 𝒲' := 𝒲.image (scaleMeasure n R₀)
  have hmark_iff : ∀ ν' : Measure (EuclideanSpace ℝ (Fin n)),
      scaleMeasure n R₀⁻¹ ν' ∈ 𝒲 ↔ ν' ∈ 𝒲' := by
    intro ν'
    simp only [Finset.mem_image, 𝒲']
    constructor
    · intro h
      refine ⟨scaleMeasure n R₀⁻¹ ν', h, ?_⟩
      have := scaleMeasure_inv_cancel (inv_pos.mpr hR₀) ν'
      simpa [inv_inv] using this
    · rintro ⟨ν, hνW, rfl⟩
      rwa [scaleMeasure_inv_cancel hR₀]
  have h𝒲'_oct : IsOctaveSeparated (𝒲' : Set (Measure (EuclideanSpace ℝ (Fin n)))) := by
    have himg : (𝒲' : Set (Measure (EuclideanSpace ℝ (Fin n)))) =
        scaleMeasure n R₀ '' (𝒲 : Set (Measure (EuclideanSpace ℝ (Fin n)))) := by
      ext x; simp [𝒲']
    rw [himg]; exact isOctaveSeparated_scale hR₀ h𝒲_oct
  have h𝒲'_lam : ∀ ν₁' ∈ 𝒲', ∀ ν₂' ∈ 𝒲', ¬(ν₁' ≤ ν₂') → ¬(ν₂' ≤ ν₁') →
      ν₁'.MutuallySingular ν₂' := by
    intro ν₁' h1 ν₂' h2 hn12 hn21
    rcases Finset.mem_image.mp h1 with ⟨ν₁, hν₁W, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨ν₂, hν₂W, rfl⟩
    exact scaleMeasure_mutuallySingular hR₀ (h𝒲_lam ν₁ hν₁W ν₂ hν₂W
      (fun h => hn12 (scaleMeasure_mono R₀ h))
      (fun h => hn21 (scaleMeasure_mono R₀ h)))
  have hSr_scale_high : S_r.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) := by
    have hRn_pos : 0 < R₀ ^ n := pow_pos hR₀ n
    obtain ⟨hfin_u, hne_u, _, _, _, _, _⟩ := BinMeasureTree.toMomentTree_spec hSu_v
    have : IsFiniteMeasure S_u.rootMeasure := hfin_u
    rw [(BinMeasureTree.momentBall_toMomentTree_eq hSr_v).2, hSr_rm,
      scaleMeasure_univ_toReal hR₀,
      Real.div_rpow (measure_univ_toReal_pos hne_u).le hRn_pos.le,
      ← Real.rpow_natCast R₀ n, ← Real.rpow_mul hR₀.le, mul_one_div_cancel hn_pos.ne',
      Real.rpow_one, div_le_iff₀ hR₀]
    rwa [(BinMeasureTree.momentBall_toMomentTree_eq hSu_v).2] at hSu_high
  let ε_n : ℝ := Real.log 2 / (3 * (n : ℝ))
  let α : ℝ := (n : ℝ) / (2 * Real.exp 1)
  let lam : ℝ := 1 / 3
  let δ : ℝ := Real.log 2 / (6 * Real.exp 1)
  let active : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool :=
    fun u => @decide (1 ≤ u.mass) (Classical.propDecidable _)
  let trig : BinMomentTree (EuclideanSpace ℝ (Fin n)) →
      BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun a u =>
    @decide (u.variance ≤ a.variance - ε_n ∨
      (2 * u.mass ≤ a.mass ∧
        (1 / 6 : ℝ) * (a.mass ^ (2 / (n : ℝ)) - u.mass ^ (2 / (n : ℝ))) <
          ‖u.barycenter - a.barycenter‖ ^ 2))
      (Classical.propDecidable _)
  have hact_mono : ∀ U ∈ S_r.allSubtrees, active U.toMomentTree = false →
      ∀ V ∈ U.allSubtrees, active V.toMomentTree = false := by
    intro U hU hf V hV
    have hU_v := (BinMeasureTree.allSubtrees_valid_and_le hSr_v hU).1
    have huv := (BinMeasureTree.toMomentTree_spec hU_v).2.2.2.1
    have hlt1 : U.toMomentTree.mass < 1 := by simpa [active] using hf
    have hV_le_U : V.toMomentTree.mass ≤ U.toMomentTree.mass := by
      have hmem : V.toMomentTree ∈ U.toMomentTree.allNodes := by
        rw [BinMeasureTree.allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hV
      exact BinMomentTree.allNodes_mass_le huv _ hmem
    simpa [active] using lt_of_le_of_lt hV_le_U hlt1
  have hcover_epochs :
      (⋃ (U' ∈ S_r.allSubtrees)
        (_ : scaleMeasure n R₀⁻¹ U'.rootMeasure ∈ 𝒲 ∧ 1 ≤ U'.toMomentTree.momentScale n),
        U'.toMomentTree.momentBall n) ⊆
      ⋃ S_a ∈ S_r.epochNodesM active trig,
        ⋃ (U' ∈ S_a.intraEpochNodesM active trig) (_ : U'.rootMeasure ∈ 𝒲'),
          U'.toMomentTree.momentBall n := by
    intro x hx
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨U', hU'Sr, ⟨hmU', hU'1⟩, hxU'⟩
    have hU'_v := (BinMeasureTree.allSubtrees_valid_and_le hSr_v hU'Sr).1
    have hm_pos := BinMomentTree.mass_pos (BinMeasureTree.toMomentTree_spec hU'_v).2.2.2.1
    have hmass1 : 1 ≤ U'.toMomentTree.mass := by
      have hpow := pow_le_pow_left₀ zero_le_one hU'1 n
      unfold BinMomentTree.momentScale at hpow
      rwa [one_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hm_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one] at hpow
    have hact_U' : active U'.toMomentTree = true := by simpa [active] using hmass1
    obtain ⟨S_a, hSa, hU'Sa⟩ :=
      BinMeasureTree.epochNodesM_cover_active active trig S_r hact_mono U' hU'Sr hact_U'
    exact ⟨S_a, hSa, U', hU'Sa, (hmark_iff _).mp hmU', hxU'⟩
  let V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hepoch_each : ∀ S_a ∈ S_r.epochNodesM active trig,
      volume (⋃ (U' ∈ S_a.intraEpochNodesM active trig) (_ : U'.rootMeasure ∈ 𝒲'),
        U'.toMomentTree.momentBall n) ≤
      (ENNReal.ofReal 9 * V1) *
        ENNReal.ofReal (S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance)) := by
    intro S_a hSa_ep
    have hSa_Sr := (BinMeasureTree.mem_epochNodesM_mem_allSubtrees active trig S_r S_a hSa_ep).1
    obtain ⟨hSa_v, _⟩ := BinMeasureTree.allSubtrees_valid_and_le hSr_v hSa_Sr
    obtain ⟨hfin_a, hne_a, h₂_a, ha_mv, hma_eq, hca_eq, hVa_eq⟩ :=
      BinMeasureTree.toMomentTree_spec hSa_v
    have : IsFiniteMeasure S_a.rootMeasure := hfin_a
    let ν_a := S_a.rootMeasure
    let m_a := S_a.toMomentTree.mass
    let V_a := S_a.toMomentTree.variance
    have hma_pos := BinMomentTree.mass_pos ha_mv
    have hVa_nn := BinMomentTree.variance_nonneg ha_mv
    have hSa_scale_le : S_a.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) := by
      have hmem : S_a.toMomentTree ∈ S_r.toMomentTree.allNodes := by
        rw [BinMeasureTree.allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hSa_Sr
      have hle_m := BinMomentTree.allNodes_mass_le
        (BinMeasureTree.toMomentTree_spec hSr_v).2.2.2.1 _ hmem
      exact (Real.rpow_le_rpow hma_pos.le hle_m (by positivity)).trans hSr_scale_high
    have hma_2n_le_e : m_a ^ (2 / (n : ℝ)) ≤ Real.exp 1 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hma_pos.le _) hSa_scale_le 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul hma_pos.le, sq, ← Real.exp_add] at hsq
      convert hsq using 2 <;> ring
    have hma_lt_2n : m_a < (2 : ℝ) ^ (n : ℝ) := by
      have hexp_half_lt_2 : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hpow := pow_lt_pow_left₀ (hSa_scale_le.trans_lt hexp_half_lt_2)
        (Real.rpow_nonneg hma_pos.le _) hn.ne'
      unfold BinMomentTree.momentScale at hpow
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hma_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one, ← Real.rpow_natCast 2 n] at hpow
    have h2neg_ma_lt_1 : (2 : ℝ) ^ (-(n : ℝ)) * m_a < 1 := by
      rw [Real.rpow_neg zero_le_two, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos zero_lt_two _),
        mul_one]
      exact hma_lt_2n
    let 𝒢_a := 𝒲'.filter (fun ν =>
      ∃ U' ∈ S_a.intraEpochNodesM active trig, U'.rootMeasure = ν)
    have h𝒢a_props : ∀ ν ∈ 𝒢_a,
        ν ≠ 0 ∧ ν ≤ ν_a ∧ Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν ∧
        1 ≤ (ν univ).toReal ∧ (ν univ).toReal ≤ m_a ∧
        V_a - ε_n ≤ (ν univ).toReal⁻¹ * ∫ y, ‖y - ((ν univ).toReal⁻¹ • ∫ z, z ∂ν)‖ ^ 2 ∂ν ∧
        (2 * (ν univ).toReal ≤ m_a →
          ‖((ν univ).toReal⁻¹ • ∫ y, y ∂ν) - ((ν_a univ).toReal⁻¹ • ∫ y, y ∂ν_a)‖ ^ 2 ≤
            (1 / 6 : ℝ) * ((ν_a univ).toReal ^ (2 / (n : ℝ)) - (ν univ).toReal ^ (2 / (n : ℝ)))) := by
      intro ν hνG
      rcases Finset.mem_filter.mp hνG with ⟨_, U', hU'in, rfl⟩
      obtain ⟨hU'sub, hU'act, hU'notrig⟩ :=
        BinMeasureTree.intraEpochNodesM_spec active trig S_a U' hU'in
      obtain ⟨hU'_v, hU'_le_a⟩ := BinMeasureTree.allSubtrees_valid_and_le hSa_v hU'sub
      obtain ⟨hfin_u, hne_u, h₂_u, _, hmu_eq, hcu_eq, hVu_eq⟩ :=
        BinMeasureTree.toMomentTree_spec hU'_v
      have : IsFiniteMeasure U'.rootMeasure := hfin_u
      have hm1 : 1 ≤ U'.toMomentTree.mass := by simpa [active] using hU'act
      have hmu_le_ma : (U'.rootMeasure univ).toReal ≤ m_a := by
        dsimp [m_a]; rw [hma_eq]
        exact ENNReal.toReal_mono (measure_ne_top ν_a univ) (hU'_le_a univ)
      refine ⟨hne_u, hU'_le_a, h₂_u, hmu_eq ▸ hm1, hmu_le_ma, ?_, ?_⟩
      · rcases eq_or_ne U' S_a with rfl | hne_Ua
        · rw [← hVu_eq]
          have : 0 ≤ ε_n := by dsimp [ε_n]; positivity
          linarith
        · have htf := hU'notrig hne_Ua
          simp only [trig, decide_eq_false_iff_not, not_or, not_le] at htf
          rw [← hVu_eq]; exact htf.1.le
      · intro h2m
        have hne_Ua : U' ≠ S_a := by
          intro heq; subst heq
          dsimp [m_a] at h2m; rw [← hma_eq] at h2m; linarith
        have htf := hU'notrig hne_Ua
        simp only [trig, decide_eq_false_iff_not, not_or] at htf
        have hdr := not_and.mp htf.2 (by rwa [hmu_eq])
        push Not at hdr
        rwa [hmu_eq, hcu_eq, hma_eq, hca_eq] at hdr
    let 𝒢_top := 𝒢_a.filter (fun ν => m_a / 2 < (ν univ).toReal ∧ (ν univ).toReal ≤ m_a)
    let 𝒢_sh (k : ℕ) := 𝒢_a.filter (fun ν =>
      (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_a < (ν univ).toReal ∧
        (ν univ).toReal ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a)
    have hcover_a :
        (⋃ (U' ∈ S_a.intraEpochNodesM active trig) (_ : U'.rootMeasure ∈ 𝒲'),
          U'.toMomentTree.momentBall n) ⊆
        momentBallMeasure n ν_a ∪
        (⋃ ν ∈ 𝒢_top, momentBallMeasure n ν) ∪
        ⋃ k ∈ List.range n, ⋃ ν ∈ 𝒢_sh k,
          (momentBallMeasure n ν \ momentBallMeasure n ν_a) := by
      intro x hx
      simp only [mem_iUnion] at hx
      rcases hx with ⟨U', hU'in, hmU', hxU'⟩
      by_cases hxa : x ∈ momentBallMeasure n ν_a
      · left; left; exact hxa
      · have hU'sub := (BinMeasureTree.intraEpochNodesM_spec active trig S_a U' hU'in).1
        have hU'_v := (BinMeasureTree.allSubtrees_valid_and_le hSa_v hU'sub).1
        rw [(BinMeasureTree.momentBall_toMomentTree_eq hU'_v).1] at hxU'
        have hνG : U'.rootMeasure ∈ 𝒢_a :=
          Finset.mem_filter.mpr ⟨hmU', U', hU'in, rfl⟩
        obtain ⟨_, _, _, hm1, hm_le, _, _⟩ := h𝒢a_props _ hνG
        have hshell := dyadic_shell_cover hn hma_pos (h2neg_ma_lt_1.trans_le hm1) hm_le
        rcases hshell with htop | ⟨k, hk_sub, hk0, hk1⟩
        · left; right
          exact mem_iUnion₂.mpr ⟨U'.rootMeasure, Finset.mem_filter.mpr ⟨hνG, htop⟩, hxU'⟩
        · right
          have hk_lt : k ∈ List.range n := by
            rw [List.mem_range] at hk_sub ⊢; omega
          exact mem_iUnion₂.mpr ⟨k, hk_lt, mem_iUnion₂.mpr
            ⟨U'.rootMeasure, Finset.mem_filter.mpr ⟨hνG, hk0, hk1⟩, ⟨hxU', hxa⟩⟩⟩
    have h𝒢a_oct : IsOctaveSeparated (𝒢_a : Set (Measure (EuclideanSpace ℝ (Fin n)))) :=
      isOctaveSeparated_mono (by intro z hz; exact (Finset.mem_filter.mp hz).1) h𝒲'_oct
    have h𝒢a_lam : ∀ ν₁ ∈ 𝒢_a, ∀ ν₂ ∈ 𝒢_a, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) →
        ν₁.MutuallySingular ν₂ :=
      fun ν₁ h1 ν₂ h2 => h𝒲'_lam ν₁ (Finset.mem_filter.mp h1).1 ν₂ (Finset.mem_filter.mp h2).1
    have hvol_a : volume (momentBallMeasure n ν_a) ≤
        (ENNReal.ofReal 1 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
      dsimp only [ν_a]
      rw [← (BinMeasureTree.momentBall_toMomentTree_eq hSa_v).1]
      unfold BinMomentTree.momentBall BinMomentTree.momentRadius
      rw [volume_ball_eq_V1_mul_pow hn _ (Real.sqrt_nonneg _), ENNReal.ofReal_one, one_mul]
      exact mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal (epoch_root_radius_pow_le hn hma_pos hVa_nn hma_2n_le_e))
    have hvol_top : volume (⋃ ν ∈ 𝒢_top, momentBallMeasure n ν) ≤
        (ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
      have hexplamδ_lt : Real.exp (lam * δ) ≤ 2 := by
        let u : ℝ := lam * δ
        have hu_pos : 0 < u := by dsimp [u, lam, δ]; positivity
        have hu_lt : u < 1 / 2 := by
          dsimp [u, lam, δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          linarith [Real.log_two_lt_d9, Real.exp_one_gt_d9]
        have hbnd := Real.exp_bound_div_one_sub_of_interval hu_pos.le (by linarith)
        have : 1 / (1 - u) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
        linarith
      have heach_top : ∀ ν ∈ 𝒢_top,
          volume (momentBallMeasure n ν) ≤
            (ENNReal.ofReal 2 * V1) *
              ENNReal.ofReal ((ν univ).toReal * Real.exp (-lam * α * V_a)) := by
        intro ν hνtop
        have hνG := (Finset.mem_filter.mp hνtop).1
        obtain ⟨hν_ne, hν_le, hν₂, _, hm_le, hV_lb, _⟩ := h𝒢a_props ν hνG
        have : IsFiniteMeasure ν := ⟨(hν_le univ).trans_lt (measure_lt_top ν_a univ)⟩
        have hm_2n : (ν univ).toReal ^ (2 / (n : ℝ)) ≤ Real.exp 1 :=
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hm_le (by positivity)).trans hma_2n_le_e
        have hsb := single_ball_epoch_vol_le hn ν hν_ne hν₂ hVa_nn hm_2n hV_lb
        dsimp only at hsb
        calc
          volume (momentBallMeasure n ν)
              ≤ V1 * ENNReal.ofReal (Real.exp (lam * δ) * (ν univ).toReal *
                  Real.exp (-lam * α * V_a)) := hsb
          _ ≤ V1 * ENNReal.ofReal (2 * ((ν univ).toReal * Real.exp (-lam * α * V_a))) := by
            refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hexplamδ_lt
              (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
          _ = (ENNReal.ofReal 2 * V1) *
                ENNReal.ofReal ((ν univ).toReal * Real.exp (-lam * α * V_a)) := by
            rw [ENNReal.ofReal_mul zero_le_two]; ring
      have hsum_top : (∑ ν ∈ 𝒢_top, (ν univ).toReal) ≤ m_a := by
        change (∑ ν ∈ 𝒢_top, (ν univ).toReal) ≤ S_a.toMomentTree.mass
        rw [hma_eq]
        exact octaveSeparated_finset_sum_le 𝒢_a ν_a hfin_a h𝒢a_oct
          (fun ν hν => (h𝒢a_props ν hν).2.1) h𝒢a_lam m_a
      calc
        volume (⋃ ν ∈ 𝒢_top, momentBallMeasure n ν)
            ≤ ∑ ν ∈ 𝒢_top, volume (momentBallMeasure n ν) := measure_biUnion_finset_le _ _
        _ ≤ ∑ ν ∈ 𝒢_top, (ENNReal.ofReal 2 * V1) *
              ENNReal.ofReal ((ν univ).toReal * Real.exp (-lam * α * V_a)) :=
          Finset.sum_le_sum heach_top
        _ = (ENNReal.ofReal 2 * V1) *
              ENNReal.ofReal ((∑ ν ∈ 𝒢_top, (ν univ).toReal) * Real.exp (-lam * α * V_a)) := by
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
            (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le),
            Finset.sum_mul]
        _ ≤ (ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hsum_top (Real.exp_pos _).le))
    have hvol_shells :
        volume (⋃ k ∈ List.range n, ⋃ ν ∈ 𝒢_sh k,
          (momentBallMeasure n ν \ momentBallMeasure n ν_a)) ≤
        (ENNReal.ofReal 6 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
      have hk_each : ∀ k ∈ List.range n,
          volume (⋃ ν ∈ 𝒢_sh k, (momentBallMeasure n ν \ momentBallMeasure n ν_a)) ≤
            ((ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
              ENNReal.ofReal ((3 / 4 : ℝ) ^ (k + 1)) := by
        intro k _
        have hν_each : ∀ ν ∈ 𝒢_sh k,
            volume (momentBallMeasure n ν \ momentBallMeasure n ν_a) ≤
              (ENNReal.ofReal 2 * V1) *
                ENNReal.ofReal ((ν univ).toReal * Real.exp (-lam * α * V_a) *
                  (3 / 4 : ℝ) ^ (k + 1)) := by
          intro ν hνk
          rcases Finset.mem_filter.mp hνk with ⟨hνG, _, hk1⟩
          obtain ⟨hν_ne, hν_le, hν₂, hm1, _, hV_lb, hdr_imp⟩ := h𝒢a_props ν hνG
          have : IsFiniteMeasure ν := ⟨(hν_le univ).trans_lt (measure_lt_top ν_a univ)⟩
          have h2m_le : 2 * (ν univ).toReal ≤ m_a := by
            have h2k_le_half : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) ≤ 1 / 2 := by
              have hle1 : (-(((k + 1 : ℕ) : ℝ))) ≤ -1 := by
                have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                linarith
              calc
                (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two hle1
                _ = 1 / 2 := by rw [Real.rpow_neg zero_le_two, Real.rpow_one]; ring
            nlinarith
          have hprot := far_shell_protrusion_vol_le (k := k) hn ν ν_a hν_ne hne_a hν₂ h₂_a
            hm1 (by rwa [← hma_eq]) (by rwa [← hma_eq])
            (by rwa [← hVa_eq]) (hdr_imp h2m_le)
          dsimp only at hprot
          rwa [← hVa_eq] at hprot
        have hsum_k : (∑ ν ∈ 𝒢_sh k, (ν univ).toReal) ≤ m_a := by
          have hA_eq : 𝒢_sh k = 𝒢_a.filter (fun ν =>
              ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a) / 2 < (ν univ).toReal ∧
                (ν univ).toReal ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a) := by
            ext ν
            simp only [Finset.mem_filter, 𝒢_sh]
            have hdiv2 : ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a) / 2 =
                (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_a := by
              have : (-(((k + 2 : ℕ) : ℝ))) = (-(((k + 1 : ℕ) : ℝ))) + (-1 : ℝ) := by
                push_cast; ring
              have h2inv : (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ)⁻¹ := by
                rw [Real.rpow_neg zero_le_two, Real.rpow_one]
              rw [this, Real.rpow_add zero_lt_two, h2inv]
              ring
            rw [hdiv2]
          rw [hA_eq]
          change _ ≤ S_a.toMomentTree.mass
          rw [hma_eq]
          exact octaveSeparated_finset_sum_le 𝒢_a ν_a hfin_a h𝒢a_oct
            (fun ν hν => (h𝒢a_props ν hν).2.1) h𝒢a_lam _
        calc
          volume (⋃ ν ∈ 𝒢_sh k, (momentBallMeasure n ν \ momentBallMeasure n ν_a))
              ≤ ∑ ν ∈ 𝒢_sh k, volume (momentBallMeasure n ν \ momentBallMeasure n ν_a) :=
            measure_biUnion_finset_le _ _
          _ ≤ ∑ ν ∈ 𝒢_sh k, (ENNReal.ofReal 2 * V1) *
                ENNReal.ofReal ((ν univ).toReal * Real.exp (-lam * α * V_a) *
                  (3 / 4 : ℝ) ^ (k + 1)) := Finset.sum_le_sum hν_each
          _ = (ENNReal.ofReal 2 * V1) *
                ENNReal.ofReal ((∑ ν ∈ 𝒢_sh k, (ν univ).toReal) *
                  (Real.exp (-lam * α * V_a) * (3 / 4 : ℝ) ^ (k + 1))) := by
            rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
              (fun _ _ => by positivity), Finset.sum_mul]
            congr 2; apply Finset.sum_congr rfl; intro ν _; ring
          _ ≤ (ENNReal.ofReal 2 * V1) *
                ENNReal.ofReal (m_a * (Real.exp (-lam * α * V_a) * (3 / 4 : ℝ) ^ (k + 1))) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hsum_k (by positivity)))
          _ = ((ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
                ENNReal.ofReal ((3 / 4 : ℝ) ^ (k + 1)) := by
            rw [← mul_assoc m_a, ENNReal.ofReal_mul (by positivity)]
            ring
      have h2 := list_map_ennreal_sum_le (List.range n) _
        (fun k => ((ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
          ENNReal.ofReal ((3 / 4 : ℝ) ^ (k + 1))) hk_each
      rw [list_map_const_mul_ofReal_sum_le (List.range n) _ _
        (fun k _ => by positivity)] at h2
      have hgeom := list_range_geom_sum_le (r := 3 / 4) (by norm_num) (by norm_num) n
      have hgeom3 : (((List.range n).map (fun k => (3 / 4 : ℝ) ^ (k + 1))).sum) ≤ 3 := by
        linarith
      calc
        volume (⋃ k ∈ List.range n, ⋃ ν ∈ 𝒢_sh k,
            (momentBallMeasure n ν \ momentBallMeasure n ν_a))
            ≤ ((ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
                ENNReal.ofReal (((List.range n).map (fun k => (3 / 4 : ℝ) ^ (k + 1))).sum) :=
          (measure_biUnion_list_le volume (List.range n) _).trans h2
        _ ≤ ((ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
              ENNReal.ofReal 3 :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hgeom3)
        _ = (ENNReal.ofReal 6 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
          have h23 : ENNReal.ofReal 2 * ENNReal.ofReal 3 = ENNReal.ofReal 6 := by
            rw [← ENNReal.ofReal_mul zero_le_two]; norm_num
          calc
            ((ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
                ENNReal.ofReal 3
                = (ENNReal.ofReal 2 * ENNReal.ofReal 3) * V1 *
                    ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by ring
            _ = (ENNReal.ofReal 6 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
              rw [h23]
    calc
      volume (⋃ (U' ∈ S_a.intraEpochNodesM active trig) (_ : U'.rootMeasure ∈ 𝒲'),
          U'.toMomentTree.momentBall n)
          ≤ volume (momentBallMeasure n ν_a ∪
              (⋃ ν ∈ 𝒢_top, momentBallMeasure n ν) ∪
              ⋃ k ∈ List.range n, ⋃ ν ∈ 𝒢_sh k,
                (momentBallMeasure n ν \ momentBallMeasure n ν_a)) := measure_mono hcover_a
      _ ≤ volume (momentBallMeasure n ν_a) +
            volume (⋃ ν ∈ 𝒢_top, momentBallMeasure n ν) +
            volume (⋃ k ∈ List.range n, ⋃ ν ∈ 𝒢_sh k,
              (momentBallMeasure n ν \ momentBallMeasure n ν_a)) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ (ENNReal.ofReal 1 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) +
            (ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) +
            (ENNReal.ofReal 6 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) :=
        add_le_add (add_le_add hvol_a hvol_top) hvol_shells
      _ = (ENNReal.ofReal 9 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
        have h126 : ENNReal.ofReal 1 + ENNReal.ofReal 2 + ENNReal.ofReal 6 =
            ENNReal.ofReal 9 := by
          rw [← ENNReal.ofReal_add zero_le_one zero_le_two,
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        calc
          (ENNReal.ofReal 1 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) +
              (ENNReal.ofReal 2 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) +
              (ENNReal.ofReal 6 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))
              = (ENNReal.ofReal 1 + ENNReal.ofReal 2 + ENNReal.ofReal 6) * V1 *
                  ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by ring
          _ = (ENNReal.ofReal 9 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
            rw [h126]
  have hSr_mv := (BinMeasureTree.toMomentTree_spec hSr_v).2.2.2.1
  have hbreg_sum :
      (((S_r.epochNodesM active trig).map (fun S_a =>
          S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance))).sum) ≤
        9920 * S_r.toMomentTree.mass := by
    have hmap_eq :
        ((S_r.epochNodesM active trig).map (fun S_a =>
          S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance))) =
        ((S_r.epochNodesM active trig).map BinMeasureTree.toMomentTree).map
          (fun a => a.mass * Real.exp (-lam * α * a.variance)) := by
      simp only [List.map_map]; rfl
    rw [hmap_eq, BinMeasureTree.epochNodesM_map_toMomentTree]
    have hb := (bregman_epoch_sum_le (lam := lam) (α := α) (δ := δ)
      (by dsimp [lam]; positivity) (by dsimp [α]; positivity) (by dsimp [δ]; positivity)
      active trig hSr_mv
      (fun a _ _ u _ hu_act htr => by
        have hmu1 : 1 ≤ u.mass := by simpa [active] using hu_act
        have htr' : u.variance ≤ a.variance - Real.log 2 / (3 * (n : ℝ)) ∨
            (2 * u.mass ≤ a.mass ∧
              (1 / 6 : ℝ) * (a.mass ^ (2 / (n : ℝ)) - u.mass ^ (2 / (n : ℝ))) <
                ‖u.barycenter - a.barycenter‖ ^ 2) := by
          simpa [trig, ε_n] using htr
        exact thmD_drop_or_far_drift_implies_bregman hn hmu1 htr')).2
    have hc_lt := c_sharp_thmD_eq_and_bounds.2.1
    have hm_pos := (BinMomentTree.mass_pos hSr_mv).le
    nlinarith
  have h1 := (measure_mono hcover_epochs).trans
    (measure_biUnion_list_le volume (S_r.epochNodesM active trig) _)
  have h2 := list_map_ennreal_sum_le (S_r.epochNodesM active trig) _
    (fun S_a => (ENNReal.ofReal 9 * V1) *
      ENNReal.ofReal (S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance)))
    hepoch_each
  have hterm_nn : ∀ S_a ∈ S_r.epochNodesM active trig,
      0 ≤ S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance) := by
    intro S_a hSa
    have hSa_Sr := (BinMeasureTree.mem_epochNodesM_mem_allSubtrees active trig S_r S_a hSa).1
    have hSa_v := (BinMeasureTree.allSubtrees_valid_and_le hSr_v hSa_Sr).1
    have hm := (BinMomentTree.mass_pos (BinMeasureTree.toMomentTree_spec hSa_v).2.2.2.1).le
    positivity
  rw [list_map_const_mul_ofReal_sum_le (S_r.epochNodesM active trig) _ _ hterm_nn] at h2
  calc
    volume (⋃ (U' ∈ S_r.allSubtrees)
        (_ : scaleMeasure n R₀⁻¹ U'.rootMeasure ∈ 𝒲 ∧ 1 ≤ U'.toMomentTree.momentScale n),
        U'.toMomentTree.momentBall n)
        ≤ (ENNReal.ofReal 9 * V1) * ENNReal.ofReal
            (((S_r.epochNodesM active trig).map (fun S_a =>
              S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance))).sum) :=
      h1.trans h2
    _ ≤ (ENNReal.ofReal 9 * V1) * ENNReal.ofReal (9920 * S_r.toMomentTree.mass) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hbreg_sum)
    _ = ENNReal.ofReal 89280 * V1 * ENNReal.ofReal S_r.toMomentTree.mass := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      have h9 : ENNReal.ofReal 9 * ENNReal.ofReal 9920 = ENNReal.ofReal 89280 := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      calc
        (ENNReal.ofReal 9 * V1) * (ENNReal.ofReal 9920 * ENNReal.ofReal S_r.toMomentTree.mass)
            = (ENNReal.ofReal 9 * ENNReal.ofReal 9920) * V1 *
                ENNReal.ofReal S_r.toMomentTree.mass := by ring
        _ = ENNReal.ofReal 89280 * V1 * ENNReal.ofReal S_r.toMomentTree.mass := by rw [h9]

open Classical in
/-- High-variance prefix bound (`n ≥ 1200`, `δ_n = 1`) for octave-separated finite laminar
submeasure families on `BinMeasureTree`. -/
theorem octaveSeparated_high_var_bound {n : ℕ} (hn : 0 < n)
    {T_meas : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hT_valid : T_meas.Valid)
    {W : ℝ} (hW₁ : W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))))
    (𝒲 : Finset (Measure (EuclideanSpace ℝ (Fin n))))
    (h𝒲_oct : IsOctaveSeparated (𝒲 : Set (Measure (EuclideanSpace ℝ (Fin n)))))
    (h𝒲_lam : ∀ ν₁ ∈ 𝒲, ∀ ν₂ ∈ 𝒲, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) :
    1200 ≤ n → ∀ S_r ∈ T_meas.allSubtrees,
      1 ≤ S_r.toMomentTree.momentScale n → S_r.toMomentTree.momentScale n ≤ W →
      let stopLow : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun w =>
        @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
          (Classical.propDecidable _)
      volume (⋃ (U ∈ S_r.unstoppedNodesM stopLow)
        (_ : U.rootMeasure ∈ 𝒲 ∧ 1 ≤ U.toMomentTree.momentScale n),
        U.toMomentTree.momentBall n) ≤
      ENNReal.ofReal 1 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal S_r.toMomentTree.mass := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  intro hlarge S_r hSrT _hr_low hr_high
  obtain ⟨hSr_v, _⟩ := BinMeasureTree.allSubtrees_valid_and_le hT_valid hSrT
  obtain ⟨hfin_sr, _, _, hsr_mv, hmsr_eq, _, _⟩ := BinMeasureTree.toMomentTree_spec hSr_v
  have : IsFiniteMeasure S_r.rootMeasure := hfin_sr
  obtain ⟨_, hwin_lt_1, hn_lt_super⟩ := high_variance_window_bounds hlarge
  have hW_le_super : W ≤ Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ)) :=
    hW₁.trans (max_eq_right hn_lt_super.le).le
  let m_r := S_r.toMomentTree.mass
  have hmr_pos := BinMomentTree.mass_pos hsr_mv
  have hmr_le_exp : m_r ≤ Real.exp (Real.exp ((n : ℝ) / 128)) := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hmr_pos.le _) (hr_high.trans hW_le_super) n
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hmr_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one, ← Real.exp_nat_mul,
      mul_div_cancel₀ _ hn_pos.ne'] at h1
  let B_max : ℕ := Nat.floor (Real.exp ((n : ℝ) / 128) / Real.log 2) + 1
  have hB_pos : 1 ≤ B_max := Nat.succ_pos _
  have hB_le : (B_max : ℝ) ≤ Real.exp ((n : ℝ) / 128) / Real.log 2 + 1 := by
    dsimp [B_max]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ Real.exp ((n : ℝ) / 128) / Real.log 2)]
  have h2B_lt_1 : (2 : ℝ) ^ (-(B_max : ℝ)) * m_r < 1 := by
    have hgt_floor : Real.exp ((n : ℝ) / 128) / Real.log 2 < (B_max : ℝ) := by
      dsimp [B_max]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp_lt : Real.exp ((n : ℝ) / 128) < Real.log 2 * (B_max : ℝ) := by
      have := (div_lt_iff₀ hlog_pos).mp hgt_floor; linarith
    have h2B_gt : m_r < (2 : ℝ) ^ (B_max : ℝ) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      exact hmr_le_exp.trans_lt (Real.exp_lt_exp.mpr hexp_lt)
    rw [Real.rpow_neg zero_le_two, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos zero_lt_two _),
      mul_one]
    exact h2B_gt
  let stopLow : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun w =>
    @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
      (Classical.propDecidable _)
  let 𝒢_hi := 𝒲.filter (fun ν =>
    ∃ U ∈ S_r.unstoppedNodesM stopLow, U.rootMeasure = ν ∧ 1 ≤ U.toMomentTree.momentScale n)
  have h𝒢hi_props : ∀ ν ∈ 𝒢_hi,
      ν ≠ 0 ∧ ν ≤ S_r.rootMeasure ∧ 1 ≤ (ν univ).toReal ∧ (ν univ).toReal ≤ m_r ∧
      volume (momentBallMeasure n ν) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ENNReal.ofReal ((ν univ).toReal * Real.exp (-((n : ℝ) - 2) / 64)) := by
    intro ν hνhi
    rcases Finset.mem_filter.mp hνhi with ⟨_, U, hUun, rfl, hU1⟩
    obtain ⟨hUSr, hs_f⟩ := BinMeasureTree.mem_unstoppedNodesM_mem_allSubtrees stopLow S_r hUun
    obtain ⟨hU_v, hU_le_Sr⟩ := BinMeasureTree.allSubtrees_valid_and_le hSr_v hUSr
    obtain ⟨hfin_u, hne_u, _, hu_mv, hmu_eq, _, _⟩ :=
      BinMeasureTree.toMomentTree_spec hU_v
    have : IsFiniteMeasure U.rootMeasure := hfin_u
    have hmu_pos := BinMomentTree.mass_pos hu_mv
    have hm1 : 1 ≤ (U.rootMeasure univ).toReal := by
      have hpow := pow_le_pow_left₀ zero_le_one hU1 n
      unfold BinMomentTree.momentScale at hpow
      rwa [one_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hmu_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one,
        hmu_eq] at hpow
    have hmu_le_mr : (U.rootMeasure univ).toReal ≤ m_r := by
      dsimp [m_r]; rw [hmsr_eq]
      exact ENNReal.toReal_mono (measure_ne_top S_r.rootMeasure univ) (hU_le_Sr univ)
    have hV_gt : (U.toMomentTree.mass ^ (2 / (n : ℝ))) / 16 < U.toMomentTree.variance := by
      simp only [stopLow, decide_eq_false_iff_not, not_and, not_le] at hs_f
      exact hs_f hU1
    refine ⟨hne_u, hU_le_Sr, hm1, hmu_le_mr, ?_⟩
    rw [← (BinMeasureTree.momentBall_toMomentTree_eq hU_v).1, ← hmu_eq]
    unfold BinMomentTree.momentBall BinMomentTree.momentRadius
    rw [volume_ball_eq_V1_mul_pow hn _ (Real.sqrt_nonneg _)]
    exact mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal
        (high_var_single_ball_radius_pow_le (by omega : 2 ≤ n) hmu_pos hV_gt))
  let 𝒢_oct (k : ℕ) := 𝒢_hi.filter (fun ν =>
    ((2 : ℝ) ^ (-(k : ℝ)) * m_r) / 2 < (ν univ).toReal ∧
      (ν univ).toReal ≤ (2 : ℝ) ^ (-(k : ℝ)) * m_r)
  have hcover_hi :
      (⋃ (U ∈ S_r.unstoppedNodesM stopLow)
        (_ : U.rootMeasure ∈ 𝒲 ∧ 1 ≤ U.toMomentTree.momentScale n),
        U.toMomentTree.momentBall n) ⊆
      ⋃ k ∈ List.range B_max, ⋃ ν ∈ 𝒢_oct k, momentBallMeasure n ν := by
    intro x hx
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨U, hUun, ⟨hmU, hU1⟩, hxU⟩
    have hUSr := (BinMeasureTree.mem_unstoppedNodesM_mem_allSubtrees stopLow S_r hUun).1
    have hU_v := (BinMeasureTree.allSubtrees_valid_and_le hSr_v hUSr).1
    rw [(BinMeasureTree.momentBall_toMomentTree_eq hU_v).1] at hxU
    have hνhi : U.rootMeasure ∈ 𝒢_hi :=
      Finset.mem_filter.mpr ⟨hmU, U, hUun, rfl, hU1⟩
    obtain ⟨_, _, hm1, hm_le, _⟩ := h𝒢hi_props _ hνhi
    rcases dyadic_shell_cover hB_pos hmr_pos (h2B_lt_1.trans_le hm1) hm_le with
      htop | ⟨k, hk_sub, hk0, hk1⟩
    · refine ⟨0, List.mem_range.mpr hB_pos, U.rootMeasure, ?_, hxU⟩
      refine Finset.mem_filter.mpr ⟨hνhi, ?_⟩
      simpa using htop
    · refine ⟨k + 1, ?_, U.rootMeasure, ?_, hxU⟩
      · rw [List.mem_range] at hk_sub ⊢; omega
      · refine Finset.mem_filter.mpr ⟨hνhi, ?_, hk1⟩
        have hdiv2 : ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_r) / 2 =
            (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_r := by
          have : (-(((k + 2 : ℕ) : ℝ))) = (-(((k + 1 : ℕ) : ℝ))) + (-1 : ℝ) := by
            push_cast; ring
          have h2inv : (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ)⁻¹ := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_one]
          rw [this, Real.rpow_add zero_lt_two, h2inv]
          ring
        rwa [hdiv2]
  let V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have h𝒢hi_oct : IsOctaveSeparated (𝒢_hi : Set (Measure (EuclideanSpace ℝ (Fin n)))) :=
    isOctaveSeparated_mono (by intro z hz; exact (Finset.mem_filter.mp hz).1) h𝒲_oct
  have h𝒢hi_lam : ∀ ν₁ ∈ 𝒢_hi, ∀ ν₂ ∈ 𝒢_hi, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) →
      ν₁.MutuallySingular ν₂ :=
    fun ν₁ h1 ν₂ h2 => h𝒲_lam ν₁ (Finset.mem_filter.mp h1).1 ν₂ (Finset.mem_filter.mp h2).1
  have hk_hi_each : ∀ k ∈ List.range B_max,
      volume (⋃ ν ∈ 𝒢_oct k, momentBallMeasure n ν) ≤
        V1 * ENNReal.ofReal (m_r * Real.exp (-((n : ℝ) - 2) / 64)) := by
    intro k _
    have hsum_k : (∑ ν ∈ 𝒢_oct k, (ν univ).toReal) ≤ m_r := by
      change _ ≤ S_r.toMomentTree.mass
      rw [hmsr_eq]
      exact octaveSeparated_finset_sum_le 𝒢_hi S_r.rootMeasure hfin_sr h𝒢hi_oct
        (fun ν hν => (h𝒢hi_props ν hν).2.1) h𝒢hi_lam _
    calc
      volume (⋃ ν ∈ 𝒢_oct k, momentBallMeasure n ν)
          ≤ ∑ ν ∈ 𝒢_oct k, volume (momentBallMeasure n ν) := measure_biUnion_finset_le _ _
      _ ≤ ∑ ν ∈ 𝒢_oct k, V1 * ENNReal.ofReal
            ((ν univ).toReal * Real.exp (-((n : ℝ) - 2) / 64)) :=
        Finset.sum_le_sum fun ν hν => (h𝒢hi_props ν (Finset.mem_filter.mp hν).1).2.2.2.2
      _ = V1 * ENNReal.ofReal ((∑ ν ∈ 𝒢_oct k, (ν univ).toReal) *
            Real.exp (-((n : ℝ) - 2) / 64)) := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
          (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le),
          Finset.sum_mul]
      _ ≤ V1 * ENNReal.ofReal (m_r * Real.exp (-((n : ℝ) - 2) / 64)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hsum_k (Real.exp_pos _).le))
  have h1 := (measure_mono hcover_hi).trans
    (measure_biUnion_list_le volume (List.range B_max) _)
  have h2 := list_map_ennreal_sum_le (List.range B_max) _
    (fun _ => V1 * ENNReal.ofReal (m_r * Real.exp (-((n : ℝ) - 2) / 64))) hk_hi_each
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul] at h2
  have hB_cast : ((B_max : ℕ) : ℝ≥0∞) = ENNReal.ofReal (B_max : ℝ) := by simp
  have hprod_le_mr : (B_max : ℝ) * (m_r * Real.exp (-((n : ℝ) - 2) / 64)) ≤ m_r := by
    have hn1_ge_1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hstep1 : (B_max : ℝ) * Real.exp (-((n : ℝ) - 2) / 64) ≤
        ((Real.exp ((n : ℝ) / 128) / Real.log 2) + 1) * ((n : ℝ) + 1) *
          Real.exp (-((n : ℝ) - 2) / 64) := by
      calc
        (B_max : ℝ) * Real.exp (-((n : ℝ) - 2) / 64)
            ≤ ((Real.exp ((n : ℝ) / 128) / Real.log 2) + 1) * 1 *
                Real.exp (-((n : ℝ) - 2) / 64) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hB_le (Real.exp_pos _).le
        _ ≤ ((Real.exp ((n : ℝ) / 128) / Real.log 2) + 1) * ((n : ℝ) + 1) *
              Real.exp (-((n : ℝ) - 2) / 64) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn1_ge_1 (by positivity)) (Real.exp_pos _).le
    have hlt1 : (B_max : ℝ) * Real.exp (-((n : ℝ) - 2) / 64) < 1 :=
      hstep1.trans_lt hwin_lt_1
    nlinarith
  calc
    volume (⋃ (U ∈ S_r.unstoppedNodesM stopLow)
        (_ : U.rootMeasure ∈ 𝒲 ∧ 1 ≤ U.toMomentTree.momentScale n),
        U.toMomentTree.momentBall n)
        ≤ ((B_max : ℕ) : ℝ≥0∞) * (V1 * ENNReal.ofReal (m_r * Real.exp (-((n : ℝ) - 2) / 64))) :=
      h1.trans h2
    _ = V1 * ENNReal.ofReal ((B_max : ℝ) * (m_r * Real.exp (-((n : ℝ) - 2) / 64))) := by
      rw [hB_cast, ← mul_left_comm V1, ← ENNReal.ofReal_mul (Nat.cast_nonneg B_max)]
    _ ≤ ENNReal.ofReal 1 * V1 * ENNReal.ofReal m_r := by
      rw [ENNReal.ofReal_one, one_mul]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hprod_le_mr)

open Classical in
/-- **Unconditional Octave-Separated Laminar `O(1)` Windowed Tree Theorem (ZERO External Hypotheses!):**
For EVERY dimension `n ≥ 1`, EVERY finite Borel measure `μ` on `ℝⁿ`, EVERY `R_min > 0`, EVERY
`W ∈ [1, max n (exp(exp(n / 128) / n))]`, and EVERY (finite or infinite) laminar family `𝒯` of
nonzero submeasures `ν ≤ μ` satisfying dyadic/octave mass separation on comparable distinct elements
(`IsOctaveSeparated 𝒯`), the windowed union of open moment balls has Lebesgue measure at most
`ENNReal.ofReal 1785600 * volume (Metric.ball 0 1) * μ univ` (`C_oct = 20 * 89280 = 1785600`). -/
theorem octaveSeparated_windowed_tree_lemma :
    ∀ (n : ℕ), 0 < n →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ],
    ∀ (R_min W : ℝ), 0 < R_min →
      1 ≤ W → W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))) →
    ∀ (𝒯 : Set (Measure (EuclideanSpace ℝ (Fin n)))),
      IsOctaveSeparated 𝒯 →
      (∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ) →
      (∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) →
      volume (⋃ (ν ∈ 𝒯)
        (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
             (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
        (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
        let m : ℝ := (ν univ).toReal
        let c : EuclideanSpace ℝ (Fin n) := m⁻¹ • ∫ y, y ∂ν
        let V : ℝ := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
        Metric.ball c (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V))))
      ≤ ENNReal.ofReal 1785600 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μ univ := by
  intro n hn μ _ R_min W hR hW₀ hW₁ 𝒯 hOct h𝒯_sub h𝒯_lam
  have hgoal_eq :
      (⋃ (ν ∈ 𝒯)
        (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
             (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
        (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
        let m : ℝ := (ν univ).toReal
        let c : EuclideanSpace ℝ (Fin n) := m⁻¹ • ∫ y, y ∂ν
        let V : ℝ := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
        Metric.ball c (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V)))) =
      ⋃ (ν ∈ 𝒯)
        (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
             (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
        (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
        momentBallMeasure n ν := rfl
  rw [hgoal_eq]
  refine windowed_laminar_reduction_to_unit_roots hn (by norm_num) IsOctaveSeparated
    (by intro A B hAB hB; exact isOctaveSeparated_mono hAB hB)
    (by intro s hs A hA; exact isOctaveSeparated_scale hs hA)
    ?_ μ hR hW₀ hW₁ 𝒯 hOct h𝒯_sub h𝒯_lam
  clear hgoal_eq hOct h𝒯_sub h𝒯_lam 𝒯 R_min hR W hW₀ hW₁
  intro W hW₀ hW₁ r hfin_r hr_ne hr1 hrW hr₂ 𝒲 _ h𝒲_oct h𝒲_props h𝒲_lam
  have : IsFiniteMeasure r := hfin_r
  obtain ⟨T_meas, hT_valid, hT_root, hT_mem⟩ := BinMeasureTree.binarize_laminar_finset r hr_ne hr₂ 𝒲
    (fun ν hν => ⟨(h𝒲_props ν hν).1, (h𝒲_props ν hν).2.1⟩) h𝒲_lam
  have hT_low : 1 ≤ T_meas.toMomentTree.momentScale n := by
    rw [(BinMeasureTree.momentBall_toMomentTree_eq hT_valid).2, hT_root]; exact hr1
  have hT_high : T_meas.toMomentTree.momentScale n ≤ W := by
    rw [(BinMeasureTree.momentBall_toMomentTree_eq hT_valid).2, hT_root]; exact hrW
  have hcover_W :
      (⋃ ν ∈ 𝒲, momentBallMeasure n ν) ⊆
        ⋃ (U ∈ T_meas.allSubtrees)
          (_ : U.rootMeasure ∈ 𝒲 ∧
               1 ≤ U.toMomentTree.momentScale n ∧ U.toMomentTree.momentScale n ≤ W),
          U.toMomentTree.momentBall n := by
    intro x hx
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨ν, hνW, hxν⟩
    have hν_node := hT_mem ν hνW
    rw [BinMeasureTree.nodeMeasures_eq_map_allSubtrees] at hν_node
    rcases List.mem_map.mp hν_node with ⟨U, hUT, hU_rm⟩
    have hU_v := (BinMeasureTree.allSubtrees_valid_and_le hT_valid hUT).1
    obtain ⟨hmb_eq, hsc_eq⟩ := BinMeasureTree.momentBall_toMomentTree_eq hU_v
    obtain ⟨_, _, hν1, hνW_hi, _⟩ := h𝒲_props ν hνW
    refine ⟨U, hUT, ⟨hU_rm.symm ▸ hνW, ?_, ?_⟩, ?_⟩
    · rw [hsc_eq, hU_rm]; exact hν1
    · rw [hsc_eq, hU_rm]; exact hνW_hi
    · rw [hmb_eq, hU_rm]; exact hxν
  have htree_bound := marked_two_phase_tree_induction hn hT_valid (fun ν => ν ∈ 𝒲)
    hW₀ hW₁ hT_low hT_high (C_block := 89280) (δ_n := 1) (by norm_num) zero_le_one le_rfl
    (octaveSeparated_single_block_bound hn hT_valid 𝒲 h𝒲_oct h𝒲_lam)
    (octaveSeparated_high_var_bound hn hT_valid hW₁ 𝒲 h𝒲_oct h𝒲_lam)
  have hm_root_eq : ENNReal.ofReal T_meas.toMomentTree.mass = r univ := by
    rw [(BinMeasureTree.toMomentTree_spec hT_valid).2.2.2.2.1, hT_root,
      ENNReal.ofReal_toReal (measure_ne_top r univ)]
  have h20 : (20 : ℝ) * 89280 = 1785600 := by norm_num
  rw [h20, hm_root_eq] at htree_bound
  exact (measure_mono hcover_W).trans htree_bound

/-! ### Constructive Octave Chains on `BinMeasureTree` & Headline `UnconditionalWindowedTreeLemma` -/

/-- Elementary adjacent-pair step relation along a list (avoiding external `List.Chain'` imports). -/
def IsStepChain {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => R a b ∧ IsStepChain R (b :: t)

namespace BinMeasureTree

/-- Tail of the single unstopped chain inside dyadic mass octave `(A / 2, A]` descending from a
tree node `S` whose root mass lies in `(A / 2, A]` (since `L.mass + R.mass ≤ A`, at most one child
can have mass `> A / 2`). -/
noncomputable def singleOctaveChainAux {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool) (A : ℝ) :
    BinMeasureTree (EuclideanSpace ℝ (Fin n)) → List (BinMeasureTree (EuclideanSpace ℝ (Fin n)))
  | .leaf _ => []
  | .node L R =>
      if !stop L.toMomentTree &&
          @decide (A / 2 < L.toMomentTree.mass) (Classical.propDecidable _) then
        L :: singleOctaveChainAux stop A L
      else if !stop R.toMomentTree &&
          @decide (A / 2 < R.toMomentTree.mass) (Classical.propDecidable _) then
        R :: singleOctaveChainAux stop A R
      else []

theorem singleOctaveChainAux_spec {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool) {A : ℝ}
    {S : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hS : S.Valid)
    (hstop : stop S.toMomentTree = false)
    (hlow : A / 2 < S.toMomentTree.mass) (hhigh : S.toMomentTree.mass ≤ A) :
    (∀ U ∈ S :: S.singleOctaveChainAux stop A,
      U ∈ S.unstoppedNodesM stop ∧ A / 2 < U.toMomentTree.mass ∧ U.toMomentTree.mass ≤ A) ∧
    IsStepChain
      (fun U₁ U₂ => U₂.rootMeasure ≤ U₁.rootMeasure ∧ U₂.toMomentTree.mass < U₁.toMomentTree.mass)
      (S :: S.singleOctaveChainAux stop A) ∧
    (∀ V ∈ S.unstoppedNodesM stop, A / 2 < V.toMomentTree.mass →
      V ∈ S :: S.singleOctaveChainAux stop A) := by
  induction S with
  | leaf ν =>
    refine ⟨?_, trivial, ?_⟩
    · intro U hU
      simp only [singleOctaveChainAux, List.mem_singleton] at hU
      subst hU
      refine ⟨?_, hlow, hhigh⟩
      dsimp [unstoppedNodesM]; simp [hstop]
    · intro V hV _
      dsimp [unstoppedNodesM] at hV
      simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hV
      simpa [singleOctaveChainAux] using hV
  | node L R ihL ihR =>
    obtain ⟨hL_v, hR_v⟩ := hS
    have hL_mv := (toMomentTree_spec hL_v).2.2.2.1
    have hR_mv := (toMomentTree_spec hR_v).2.2.2.1
    have hmL_pos := BinMomentTree.mass_pos hL_mv
    have hmR_pos := BinMomentTree.mass_pos hR_mv
    have hm_sum : (BinMeasureTree.node L R).toMomentTree.mass =
        L.toMomentTree.mass + R.toMomentTree.mass := rfl
    have hself_un : BinMeasureTree.node L R ∈ (BinMeasureTree.node L R).unstoppedNodesM stop := by
      dsimp [unstoppedNodesM]
      have hstop' : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) = false := hstop
      simp [hstop']
    dsimp only [singleOctaveChainAux]
    split_ifs with hcL hcR
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcL
      obtain ⟨hL_mem, hL_ch, hL_cov⟩ := ihL hL_v hcL.1 hcL.2 (by linarith)
      refine ⟨?_, ?_, ?_⟩
      · intro U hU
        rcases List.mem_cons.mp hU with rfl | hUL
        · exact ⟨hself_un, hlow, hhigh⟩
        · obtain ⟨hunL, h1, h2⟩ := hL_mem U hUL
          refine ⟨?_, h1, h2⟩
          dsimp [unstoppedNodesM]
          have hstop' : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) = false := hstop
          simp only [hstop', Bool.false_eq_true, ↓reduceIte]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hunL)
      · refine ⟨⟨Measure.le_add_right le_rfl, ?_⟩, hL_ch⟩
        rw [hm_sum]; linarith
      · intro V hV hV_low
        dsimp [unstoppedNodesM] at hV
        have hstop' : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) = false := hstop
        simp only [hstop', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append] at hV
        rcases hV with rfl | hVL | hVR
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hL_cov V hVL hV_low)
        · exfalso
          have hVR_sub := (mem_unstoppedNodesM_mem_allSubtrees stop R hVR).1
          have hVR_le : V.toMomentTree.mass ≤ R.toMomentTree.mass := by
            have hmem : V.toMomentTree ∈ R.toMomentTree.allNodes := by
              rw [allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hVR_sub
            exact BinMomentTree.allNodes_mass_le hR_mv _ hmem
          linarith [hcL.2]
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcR
      obtain ⟨hR_mem, hR_ch, hR_cov⟩ := ihR hR_v hcR.1 hcR.2 (by linarith)
      refine ⟨?_, ?_, ?_⟩
      · intro U hU
        rcases List.mem_cons.mp hU with rfl | hUR
        · exact ⟨hself_un, hlow, hhigh⟩
        · obtain ⟨hunR, h1, h2⟩ := hR_mem U hUR
          refine ⟨?_, h1, h2⟩
          dsimp [unstoppedNodesM]
          have hstop' : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) = false := hstop
          simp only [hstop', Bool.false_eq_true, ↓reduceIte]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ hunR)
      · refine ⟨⟨Measure.le_add_left le_rfl, ?_⟩, hR_ch⟩
        rw [hm_sum]; linarith
      · intro V hV hV_low
        dsimp [unstoppedNodesM] at hV
        have hstop' : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) = false := hstop
        simp only [hstop', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append] at hV
        rcases hV with rfl | hVL | hVR
        · exact List.mem_cons_self
        · exfalso
          have hL_un_ne : stop L.toMomentTree = false := by
            cases hsL : stop L.toMomentTree
            · rfl
            · cases L with
              | leaf ν => dsimp [unstoppedNodesM] at hVL; simp [hsL] at hVL
              | node L₁ R₁ =>
                dsimp [unstoppedNodesM] at hVL
                have hsL' : stop (BinMomentTree.node L₁.toMomentTree R₁.toMomentTree) = true := hsL
                simp [hsL'] at hVL
          have hVL_sub := (mem_unstoppedNodesM_mem_allSubtrees stop L hVL).1
          have hVL_le : V.toMomentTree.mass ≤ L.toMomentTree.mass := by
            have hmem : V.toMomentTree ∈ L.toMomentTree.allNodes := by
              rw [allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hVL_sub
            exact BinMomentTree.allNodes_mass_le hL_mv _ hmem
          have hA_lt_L : A / 2 < L.toMomentTree.mass := hV_low.trans_le hVL_le
          exact hcL (by simp [hL_un_ne, hA_lt_L])
        · exact List.mem_cons_of_mem _ (hR_cov V hVR hV_low)
    · refine ⟨?_, trivial, ?_⟩
      · intro U hU
        simp only [List.mem_singleton] at hU; subst hU
        exact ⟨hself_un, hlow, hhigh⟩
      · intro V hV hV_low
        dsimp [unstoppedNodesM] at hV
        have hstop' : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) = false := hstop
        simp only [hstop', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append] at hV
        rcases hV with rfl | hVL | hVR
        · exact List.mem_singleton_self _
        · exfalso
          have hL_un_ne : stop L.toMomentTree = false := by
            cases hsL : stop L.toMomentTree
            · rfl
            · cases L with
              | leaf ν => dsimp [unstoppedNodesM] at hVL; simp [hsL] at hVL
              | node L₁ R₁ =>
                dsimp [unstoppedNodesM] at hVL
                have hsL' : stop (BinMomentTree.node L₁.toMomentTree R₁.toMomentTree) = true := hsL
                simp [hsL'] at hVL
          have hVL_sub := (mem_unstoppedNodesM_mem_allSubtrees stop L hVL).1
          have hVL_le : V.toMomentTree.mass ≤ L.toMomentTree.mass := by
            have hmem : V.toMomentTree ∈ L.toMomentTree.allNodes := by
              rw [allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hVL_sub
            exact BinMomentTree.allNodes_mass_le hL_mv _ hmem
          have hA_lt_L : A / 2 < L.toMomentTree.mass := hV_low.trans_le hVL_le
          exact hcL (by simp [hL_un_ne, hA_lt_L])
        · exfalso
          have hR_un_ne : stop R.toMomentTree = false := by
            cases hsR : stop R.toMomentTree
            · rfl
            · cases R with
              | leaf ν => dsimp [unstoppedNodesM] at hVR; simp [hsR] at hVR
              | node L₁ R₁ =>
                dsimp [unstoppedNodesM] at hVR
                have hsR' : stop (BinMomentTree.node L₁.toMomentTree R₁.toMomentTree) = true := hsR
                simp [hsR'] at hVR
          have hVR_sub := (mem_unstoppedNodesM_mem_allSubtrees stop R hVR).1
          have hVR_le : V.toMomentTree.mass ≤ R.toMomentTree.mass := by
            have hmem : V.toMomentTree ∈ R.toMomentTree.allNodes := by
              rw [allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hVR_sub
            exact BinMomentTree.allNodes_mass_le hR_mv _ hmem
          have hA_lt_R : A / 2 < R.toMomentTree.mass := hV_low.trans_le hVR_le
          exact hcR (by simp [hR_un_ne, hA_lt_R])

/-- Antichain of maximal unstopped roots in dyadic mass octave `(A / 2, A]` inside `S`:
every unstopped node of `S` in `(A / 2, A]` lies in `R_top:: singleOctaveChainAux stop A R_top`
for some `R_top ∈ octaveRootsM stop A S`, and their masses sum to `≤ S.toMomentTree.mass`. -/
noncomputable def octaveRootsM {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool) (A : ℝ) :
    BinMeasureTree (EuclideanSpace ℝ (Fin n)) → List (BinMeasureTree (EuclideanSpace ℝ (Fin n)))
  | .leaf ν =>
      let m := ((BinMeasureTree.leaf ν).toMomentTree).mass
      if !stop ((BinMeasureTree.leaf ν).toMomentTree) &&
          @decide (A / 2 < m ∧ m ≤ A) (Classical.propDecidable _) then
        [.leaf ν]
      else []
  | .node L R =>
      let rootM := BinMomentTree.node L.toMomentTree R.toMomentTree
      if stop rootM || !(@decide (A / 2 < rootM.mass) (Classical.propDecidable _)) then []
      else if @decide (rootM.mass ≤ A) (Classical.propDecidable _) then
        [.node L R]
      else
        octaveRootsM stop A L ++ octaveRootsM stop A R

theorem octaveRootsM_spec {n : ℕ}
    (stop : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool) (A : ℝ)
    {S : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hS : S.Valid) :
    (∀ R_top ∈ S.octaveRootsM stop A,
      R_top ∈ S.unstoppedNodesM stop ∧
        A / 2 < R_top.toMomentTree.mass ∧ R_top.toMomentTree.mass ≤ A) ∧
    (∀ V ∈ S.unstoppedNodesM stop,
      A / 2 < V.toMomentTree.mass → V.toMomentTree.mass ≤ A →
      ∃ R_top ∈ S.octaveRootsM stop A, V ∈ R_top :: R_top.singleOctaveChainAux stop A) ∧
    ((S.octaveRootsM stop A).map (fun R_top => R_top.toMomentTree.mass)).sum ≤
      S.toMomentTree.mass := by
  induction S with
  | leaf ν =>
    have hmv := (toMomentTree_spec hS).2.2.2.1
    have hm_pos := BinMomentTree.mass_pos hmv
    dsimp only [octaveRootsM]
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      refine ⟨?_, ?_, by simp⟩
      · intro R_top hR
        simp only [List.mem_singleton] at hR; subst hR
        refine ⟨?_, h.2.1, h.2.2⟩
        dsimp [unstoppedNodesM]; simp [h.1]
      · intro V hV _ _
        dsimp [unstoppedNodesM] at hV
        simp only [h.1, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hV
        subst hV
        exact ⟨.leaf ν, List.mem_singleton_self _, List.mem_cons_self⟩
    · refine ⟨by simp, ?_, by simp [hm_pos.le]⟩
      intro V hV hlow hhigh
      dsimp [unstoppedNodesM] at hV
      split_ifs at hV with hs
      · exact False.elim (List.not_mem_nil hV)
      · simp only [List.mem_singleton] at hV; subst hV
        have hs_f : stop ((BinMeasureTree.leaf ν).toMomentTree) = false := Bool.eq_false_iff.mpr hs
        exact False.elim (h (by simp [hs_f, hlow, hhigh]))
  | node L R ihL ihR =>
    obtain ⟨hL_v, hR_v⟩ := hS
    have hS_v : (BinMeasureTree.node L R).Valid := ⟨hL_v, hR_v⟩
    have hS_mv := (toMomentTree_spec hS_v).2.2.2.1
    have hmS_pos := BinMomentTree.mass_pos hS_mv
    obtain ⟨hL_mem, hL_cov, hL_sum⟩ := ihL hL_v
    obtain ⟨hR_mem, hR_cov, hR_sum⟩ := ihR hR_v
    dsimp only [octaveRootsM]
    split_ifs with h1 h2
    · refine ⟨by simp, ?_, by simp [hmS_pos.le]⟩
      intro V hV hV_low _
      dsimp [unstoppedNodesM] at hV
      split_ifs at hV with hs
      · exact False.elim (List.not_mem_nil hV)
      · have hs_f : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) = false :=
          Bool.eq_false_iff.mpr hs
        simp only [hs_f, Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h1
        have hV_sub : V ∈ (BinMeasureTree.node L R).allSubtrees := by
          have hv_un : V ∈ (BinMeasureTree.node L R).unstoppedNodesM stop := by
            dsimp [unstoppedNodesM]; simp [hs_f, hV]
          exact (mem_unstoppedNodesM_mem_allSubtrees stop _ hv_un).1
        have hV_le : V.toMomentTree.mass ≤ (BinMeasureTree.node L R).toMomentTree.mass := by
          have hmem : V.toMomentTree ∈ (BinMeasureTree.node L R).toMomentTree.allNodes := by
            rw [allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hV_sub
          exact BinMomentTree.allNodes_mass_le hS_mv _ hmem
        have h1' : (BinMeasureTree.node L R).toMomentTree.mass ≤ A / 2 := h1
        linarith
    · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, decide_eq_false_iff_not,
        not_not] at h1
      simp only [decide_eq_true_eq] at h2
      have hstop_f : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) = false :=
        Bool.eq_false_iff.mpr h1.1
      have hself_un : BinMeasureTree.node L R ∈ (BinMeasureTree.node L R).unstoppedNodesM stop := by
        dsimp [unstoppedNodesM]; simp [hstop_f]
      have hch := singleOctaveChainAux_spec stop hS_v hstop_f h1.2 h2
      refine ⟨?_, ?_, by simp⟩
      · intro R_top hR
        simp only [List.mem_singleton] at hR; subst hR
        exact ⟨hself_un, h1.2, h2⟩
      · intro V hV hV_low _
        exact ⟨.node L R, List.mem_singleton_self _, hch.2.2 V hV hV_low⟩
    · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, decide_eq_false_iff_not,
        not_not] at h1
      simp only [decide_eq_true_eq, not_le] at h2
      have hstop_f : stop (BinMomentTree.node L.toMomentTree R.toMomentTree) = false :=
        Bool.eq_false_iff.mpr h1.1
      refine ⟨?_, ?_, ?_⟩
      · intro R_top hR
        rcases List.mem_append.mp hR with hRL | hRR
        · obtain ⟨hunL, ha, hb⟩ := hL_mem R_top hRL
          refine ⟨?_, ha, hb⟩
          dsimp [unstoppedNodesM]; simp only [hstop_f, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hunL)
        · obtain ⟨hunR, ha, hb⟩ := hR_mem R_top hRR
          refine ⟨?_, ha, hb⟩
          dsimp [unstoppedNodesM]; simp only [hstop_f, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ hunR)
      · intro V hV hV_low hV_high
        dsimp [unstoppedNodesM] at hV
        simp only [hstop_f, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append] at hV
        rcases hV with rfl | hVL | hVR
        · exact False.elim (lt_irrefl _ (h2.trans_le hV_high))
        · obtain ⟨R_top, hRL, hVR_top⟩ := hL_cov V hVL hV_low hV_high
          exact ⟨R_top, List.mem_append_left _ hRL, hVR_top⟩
        · obtain ⟨R_top, hRR, hVR_top⟩ := hR_cov V hVR hV_low hV_high
          exact ⟨R_top, List.mem_append_right _ hRR, hVR_top⟩
      · rw [List.map_append, List.sum_append]
        have hm_sum : (BinMeasureTree.node L R).toMomentTree.mass =
            L.toMomentTree.mass + R.toMomentTree.mass := rfl
        linarith

end BinMeasureTree

/-- Linear mass-parameterized segment measure
`ν_s = ((m₁ - s) / (m₁ - m₀)) • ν₀ + ((s - m₀) / (m₁ - m₀)) • ν₁` (`s ∈ [m₀, m₁]`). -/
noncomputable def interpMeasure {n : ℕ}
    (ν₀ ν₁ : Measure (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  let m₀ := (ν₀ univ).toReal
  let m₁ := (ν₁ univ).toReal
  let θ := (s - m₀) / (m₁ - m₀)
  ENNReal.ofReal (1 - θ) • ν₀ + ENNReal.ofReal θ • ν₁

/-- Squared-norm convexity bound: if `v = w₀ • u₀ + w₁ • u₁` with `w₀, w₁ ≥ 0` and `w₀ + w₁ = 1`,
then `‖v - a‖ ^ 2 ≤ max (‖u₀ - a‖ ^ 2) (‖u₁ - a‖ ^ 2)`. -/
theorem norm_sub_sq_le_max_of_convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u₀ u₁ v a : E} {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw_sum : w₀ + w₁ = 1)
    (hv : v = w₀ • u₀ + w₁ • u₁) :
    ‖v - a‖ ^ 2 ≤ max (‖u₀ - a‖ ^ 2) (‖u₁ - a‖ ^ 2) := by
  have hsub : v - a = w₀ • (u₀ - a) + w₁ • (u₁ - a) := by
    calc
      v - a = (w₀ • u₀ + w₁ • u₁) - (w₀ • a + w₁ • a) := by
        rw [hv, ← add_smul, hw_sum, one_smul]
      _ = w₀ • (u₀ - a) + w₁ • (u₁ - a) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm]
  have hnorm : ‖v - a‖ ≤ w₀ * ‖u₀ - a‖ + w₁ * ‖u₁ - a‖ := by
    rw [hsub]
    calc
      ‖w₀ • (u₀ - a) + w₁ • (u₁ - a)‖ ≤ ‖w₀ • (u₀ - a)‖ + ‖w₁ • (u₁ - a)‖ := norm_add_le _ _
      _ = w₀ * ‖u₀ - a‖ + w₁ * ‖u₁ - a‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hw₀, Real.norm_of_nonneg hw₁]
  rcases le_total ‖u₀ - a‖ ‖u₁ - a‖ with hle | hle
  · have hlin : ‖v - a‖ ≤ ‖u₁ - a‖ :=
      calc
        ‖v - a‖ ≤ w₀ * ‖u₀ - a‖ + w₁ * ‖u₁ - a‖ := hnorm
        _ ≤ w₀ * ‖u₁ - a‖ + w₁ * ‖u₁ - a‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hle hw₀) le_rfl
        _ = ‖u₁ - a‖ := by rw [← add_mul, hw_sum, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans (le_max_right _ _)
  · have hlin : ‖v - a‖ ≤ ‖u₀ - a‖ :=
      calc
        ‖v - a‖ ≤ w₀ * ‖u₀ - a‖ + w₁ * ‖u₁ - a‖ := hnorm
        _ ≤ w₀ * ‖u₀ - a‖ + w₁ * ‖u₀ - a‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hw₁)
        _ = ‖u₀ - a‖ := by rw [← add_mul, hw_sum, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans (le_max_left _ _)

/-- Moment, quasiconcavity, and barycenter-drift convexity properties of `interpMeasure ν₀ ν₁ s`
across `s ∈ [m₀, m₁]`. -/
theorem interpMeasure_moments {n : ℕ}
    (ν₀ ν₁ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁]
    (hν₀ : ν₀ ≠ 0) (hν₁ : ν₁ ≠ 0)
    (h₂₀ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₀)
    (h₂₁ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₁)
    (hm_lt : (ν₀ univ).toReal < (ν₁ univ).toReal)
    {s : ℝ} (hs : s ∈ Set.Icc (ν₀ univ).toReal (ν₁ univ).toReal)
    (c_a : EuclideanSpace ℝ (Fin n)) :
    let ν_s := interpMeasure ν₀ ν₁ s
    let m₀ := (ν₀ univ).toReal
    let c₀ := m₀⁻¹ • ∫ y, y ∂ν₀
    let V₀ := m₀⁻¹ * ∫ y, ‖y - c₀‖ ^ 2 ∂ν₀
    let m₁ := (ν₁ univ).toReal
    let c₁ := m₁⁻¹ • ∫ y, y ∂ν₁
    let V₁ := m₁⁻¹ * ∫ y, ‖y - c₁‖ ^ 2 ∂ν₁
    let c_s := s⁻¹ • ∫ y, y ∂ν_s
    let V_s := s⁻¹ * ∫ y, ‖y - c_s‖ ^ 2 ∂ν_s
    (ν_s univ).toReal = s ∧
      min V₀ V₁ ≤ V_s ∧
      ‖c_s - c_a‖ ^ 2 ≤ max (‖c₀ - c_a‖ ^ 2) (‖c₁ - c_a‖ ^ 2) := by
  intro ν_s m₀ c₀ V₀ m₁ c₁ V₁ c_s V_s
  have hm₀_pos : 0 < m₀ := measure_univ_toReal_pos hν₀
  have hm₁_pos : 0 < m₁ := measure_univ_toReal_pos hν₁
  have hs_pos : 0 < s := lt_of_lt_of_le hm₀_pos hs.1
  set θ := (s - m₀) / (m₁ - m₀)
  have hdiff_pos : 0 < m₁ - m₀ := sub_pos.mpr hm_lt
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hs.1) hdiff_pos.le
  have hθ₁ : θ ≤ 1 := (div_le_one hdiff_pos).mpr (sub_le_sub_right hs.2 m₀)
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hqc := measure_variance_quasiconcave ν₀ ν₁ hν₀ hν₁ h₂₀ h₂₁ hθ₀ hθ₁
  dsimp only at hqc
  have hm_eq : (ν_s univ).toReal = s := by
    change ((ENNReal.ofReal (1 - θ) • ν₀ + ENNReal.ofReal θ • ν₁) univ).toReal = s
    rw [hqc.1]
    dsimp [θ, m₀, m₁]
    field_simp [hdiff_pos.ne']
    ring
  have hV_ge : min V₀ V₁ ≤ V_s := by
    have hV_eq : V_s = (ν_s univ).toReal⁻¹ * ∫ y, ‖y - ((ν_s univ).toReal⁻¹ • ∫ z, z ∂ν_s)‖ ^ 2 ∂ν_s := by
      dsimp [V_s, c_s]; rw [hm_eq]
    rw [hV_eq]
    exact hqc.2.2.2.trans hqc.2.2.1
  have hid₀ := integrable_id_of_integrable_norm_sq h₂₀
  have hid₁ := integrable_id_of_integrable_norm_sq h₂₁
  have hcs_eq : c_s = (((1 - θ) * m₀ / s) • c₀ + (θ * m₁ / s) • c₁) := by
    dsimp [c_s, ν_s, interpMeasure]
    change s⁻¹ • ∫ y, y ∂(ENNReal.ofReal (1 - θ) • ν₀ + ENNReal.ofReal θ • ν₁) = _
    rw [integral_add_measure (hid₀.smul_measure ENNReal.ofReal_ne_top)
      (hid₁.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal h1θ, ENNReal.toReal_ofReal hθ₀]
    dsimp [c₀, c₁]
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have hc1 : s⁻¹ * (1 - θ) = ((1 - θ) * m₀ / s) * m₀⁻¹ := by
      calc
        s⁻¹ * (1 - θ) = ((1 - θ) * m₀ * m₀⁻¹) * s⁻¹ := by
          rw [mul_inv_cancel_right₀ hm₀_pos.ne', mul_comm]
        _ = ((1 - θ) * m₀ / s) * m₀⁻¹ := by rw [div_eq_mul_inv]; ring
    have hc2 : s⁻¹ * θ = (θ * m₁ / s) * m₁⁻¹ := by
      calc
        s⁻¹ * θ = (θ * m₁ * m₁⁻¹) * s⁻¹ := by
          rw [mul_inv_cancel_right₀ hm₁_pos.ne', mul_comm]
        _ = (θ * m₁ / s) * m₁⁻¹ := by rw [div_eq_mul_inv]; ring
    rw [hc1, hc2]
  have hw_sum : (1 - θ) * m₀ / s + θ * m₁ / s = 1 := by
    rw [← add_div, div_eq_one_iff_eq hs_pos.ne']
    dsimp [θ]
    have h1 : (1 - (s - m₀) / (m₁ - m₀)) * m₀ + (s - m₀) / (m₁ - m₀) * m₁ =
        ((m₁ - m₀ - (s - m₀)) * m₀ + (s - m₀) * m₁) / (m₁ - m₀) := by
      field_simp [hdiff_pos.ne']
    rw [h1, div_eq_iff hdiff_pos.ne']
    ring
  exact ⟨hm_eq, hV_ge,
    norm_sub_sq_le_max_of_convex (by positivity) (by positivity) hw_sum hcs_eq⟩

/-- Pure real-algebraic verification of all Step 3.2 far-shell polar-cap inequalities along
any intra-epoch segment `s ∈ [m₀, m₁] ⊆ (2 ^ (-(k + 2)) * m_a, 2 ^ (-(k + 1)) * m_a]`. -/
theorem far_shell_segment_cap_props {n k : ℕ} (hn : 6 ≤ n)
    {m₀ m₁ m_a V_a s V_s D_s : ℝ}
    (hm₀_act : 1 ≤ m₀) (hs₀ : m₀ ≤ s) (hs₁ : s ≤ m₁)
    (hm₀_low : (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_a < m₀)
    (hm₁_high : m₁ ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a)
    (hma_pos : 0 < m_a) (hma_e : m_a ^ (2 / (n : ℝ)) ≤ Real.exp 1)
    (hVa_nn : 0 ≤ V_a) (hVs_nn : 0 ≤ V_s) (hVs_lt : V_s < s ^ (2 / (n : ℝ)))
    (hVs_lb : V_a - Real.log 2 / (3 * (n : ℝ)) ≤ V_s)
    (_hDs_nn : 0 ≤ D_s)
    (hDs_sq : D_s ^ 2 ≤ (1 / 6 : ℝ) * (m_a ^ (2 / (n : ℝ)) - m₀ ^ (2 / (n : ℝ)))) :
    let r_s := Real.sqrt (s ^ (2 / (n : ℝ)) - V_s)
    let r_a := Real.sqrt (max 0 (m_a ^ (2 / (n : ℝ)) - V_a))
    0 < m_a ^ (2 / (n : ℝ)) - V_a ∧
      0 < r_a ^ 2 - D_s ^ 2 - r_s ^ 2 ∧
      (0 < D_s →
        capFluxEnvelope n (V_s / s ^ (2 / (n : ℝ)))
            ((r_a ^ 2 - D_s ^ 2 - r_s ^ 2) / (2 * D_s * r_s)) ≤
          6 * Real.exp (-(1 / 3 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) * V_a) *
            Real.exp (-((3 * Real.log 2 / 64) * ((k + 1 : ℕ) : ℝ)))) := by
  intro r_s r_a
  have hn_pos : (0 : ℝ) < n := by positivity
  have hs_act : 1 ≤ s := hm₀_act.trans hs₀
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_act
  have hs_rp_pos : 0 < s ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hs_pos _
  have hs_rp_ge1 : 1 ≤ s ^ (2 / (n : ℝ)) := Real.one_le_rpow hs_act (by positivity)
  have hs_shell : s ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a := hs₁.trans hm₁_high
  set ΔR2_s := m_a ^ (2 / (n : ℝ)) - s ^ (2 / (n : ℝ))
  have h2k_le : (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤ m_a / s := by
    rw [le_div_iff₀ hs_pos]
    have hpow_pos : 0 < (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    have hmul := mul_le_mul_of_nonneg_left hs_shell hpow_pos.le
    rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero,
      one_mul] at hmul
    simpa [mul_comm] using hmul
  have hΔR2_lb : s ^ (2 / (n : ℝ)) * ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ)) ≤
      ΔR2_s := by
    have h1 : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (2 / (n : ℝ))) ≤ (m_a / s) ^ (2 / (n : ℝ)) := by
      rw [Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow (by positivity) h2k_le (by positivity)
    have h2 : 1 + (2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (2 / (n : ℝ))) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      have heq : Real.log 2 * (((k + 1 : ℕ) : ℝ) * (2 / (n : ℝ))) =
          (2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ) := by ring
      rw [heq]
      linarith [Real.add_one_le_exp ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ))]
    have hfac : ΔR2_s = s ^ (2 / (n : ℝ)) * ((m_a / s) ^ (2 / (n : ℝ)) - 1) := by
      dsimp [ΔR2_s]
      rw [Real.div_rpow hma_pos.le hs_pos.le]
      field_simp [hs_rp_pos.ne']
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (by linarith) hs_rp_pos.le
  have hΔR2_ge_6ε : 6 * (Real.log 2 / (3 * (n : ℝ))) ≤ ΔR2_s := by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hstep1 : (2 * Real.log 2 / (n : ℝ)) * 1 ≤
        (2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hk1 (by positivity)
    have hstep2 : 1 * ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ)) ≤ ΔR2_s :=
      (mul_le_mul_of_nonneg_right hs_rp_ge1 (by positivity)).trans hΔR2_lb
    calc
      6 * (Real.log 2 / (3 * (n : ℝ))) = 1 * ((2 * Real.log 2 / (n : ℝ)) * 1) := by ring
      _ ≤ 1 * ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ)) := by linarith
      _ ≤ ΔR2_s := hstep2
  have hΔR2_pos : 0 < ΔR2_s := lt_of_lt_of_le (by positivity) hΔR2_ge_6ε
  -- Show `s ^ (2 / n) - m₀ ^ (2 / n) ≤ ΔR2_s`, so `D_s ^ 2 ≤ (1 / 3) * ΔR2_s`:
  have hDs_le_third : D_s ^ 2 ≤ (1 / 3 : ℝ) * ΔR2_s := by
    have hs_lt_2m0 : s ≤ 2 * m₀ := by
      have h2split : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a =
          2 * ((2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_a) := by
        have : (-(((k + 1 : ℕ) : ℝ))) = 1 + (-(((k + 2 : ℕ) : ℝ))) := by push_cast; ring
        rw [this, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      linarith
    have h2s_le_ma : 2 * s ≤ m_a := by
      have h2k_le1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg k))
      have hmul2 : 2 * ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a) = (2 : ℝ) ^ (-(k : ℝ)) * m_a := by
        have : (-(k : ℝ)) = 1 + (-(((k + 1 : ℕ) : ℝ))) := by push_cast; ring
        rw [this, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      nlinarith
    set q := (2 : ℝ) ^ (2 / (n : ℝ))
    have hq_ge1 : 1 ≤ q := Real.one_le_rpow one_le_two (by positivity)
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge1
    have h_s_le_q_m0 : s ^ (2 / (n : ℝ)) ≤ q * m₀ ^ (2 / (n : ℝ)) := by
      rw [← Real.mul_rpow zero_le_two (zero_le_one.trans hm₀_act)]
      exact Real.rpow_le_rpow hs_pos.le hs_lt_2m0 (by positivity)
    have h_q_s_le_ma : q * s ^ (2 / (n : ℝ)) ≤ m_a ^ (2 / (n : ℝ)) := by
      rw [← Real.mul_rpow zero_le_two hs_pos.le]
      exact Real.rpow_le_rpow (by positivity) h2s_le_ma (by positivity)
    have hm0_lb : q⁻¹ * s ^ (2 / (n : ℝ)) ≤ m₀ ^ (2 / (n : ℝ)) := by
      rwa [inv_mul_le_iff₀ hq_pos]
    have hinv_sub : 1 - q⁻¹ ≤ q - 1 := by
      have : (q - 1) - (1 - q⁻¹) = (q - 1) ^ 2 / q := by field_simp [hq_pos.ne']
      have hnn : 0 ≤ (q - 1) ^ 2 / q := div_nonneg (sq_nonneg _) hq_pos.le
      linarith
    have hdiff_le : s ^ (2 / (n : ℝ)) - m₀ ^ (2 / (n : ℝ)) ≤ ΔR2_s := by
      calc
        s ^ (2 / (n : ℝ)) - m₀ ^ (2 / (n : ℝ))
            ≤ s ^ (2 / (n : ℝ)) - q⁻¹ * s ^ (2 / (n : ℝ)) := by linarith
        _ = s ^ (2 / (n : ℝ)) * (1 - q⁻¹) := by ring
        _ ≤ s ^ (2 / (n : ℝ)) * (q - 1) := mul_le_mul_of_nonneg_left hinv_sub hs_rp_pos.le
        _ = q * s ^ (2 / (n : ℝ)) - s ^ (2 / (n : ℝ)) := by ring
        _ ≤ m_a ^ (2 / (n : ℝ)) - s ^ (2 / (n : ℝ)) := by linarith
    have hma_m0 : m_a ^ (2 / (n : ℝ)) - m₀ ^ (2 / (n : ℝ)) ≤ 2 * ΔR2_s := by
      dsimp [ΔR2_s] at hdiff_le ⊢; linarith
    linarith
  have hra_sq_pos : 0 < m_a ^ (2 / (n : ℝ)) - V_a := by
    have : m_a ^ (2 / (n : ℝ)) - V_a = ΔR2_s + (s ^ (2 / (n : ℝ)) - V_s) + (V_s - V_a) := by
      dsimp [ΔR2_s]; ring
    linarith
  have hra_sq : r_a ^ 2 = m_a ^ (2 / (n : ℝ)) - V_a := by
    dsimp [r_a]; rw [max_eq_right hra_sq_pos.le, Real.sq_sqrt hra_sq_pos.le]
  have hrs_pos : 0 < r_s := Real.sqrt_pos.mpr (sub_pos.mpr hVs_lt)
  have hrs_sq : r_s ^ 2 = s ^ (2 / (n : ℝ)) - V_s := Real.sq_sqrt (sub_pos.mpr hVs_lt).le
  have hgap_lb : (1 / 2 : ℝ) * ΔR2_s ≤ r_a ^ 2 - D_s ^ 2 - r_s ^ 2 := by
    rw [hra_sq, hrs_sq]
    have : (m_a ^ (2 / (n : ℝ)) - V_a) - D_s ^ 2 - (s ^ (2 / (n : ℝ)) - V_s) =
        ΔR2_s + (V_s - V_a) - D_s ^ 2 := by dsimp [ΔR2_s]; ring
    linarith
  have hgap_pos : 0 < r_a ^ 2 - D_s ^ 2 - r_s ^ 2 := lt_of_lt_of_le (by positivity) hgap_lb
  refine ⟨hra_sq_pos, hgap_pos, fun hDs_pos => ?_⟩
  set t_s := (r_a ^ 2 - D_s ^ 2 - r_s ^ 2) / (2 * D_s * r_s)
  have ht_lb : (3 * Real.log 2 / 32) * (((k + 1 : ℕ) : ℝ)) ≤ ((n : ℝ) / 4) * t_s ^ 2 := by
    have hdenom_pos : 0 < 16 * D_s ^ 2 * r_s ^ 2 := by positivity
    have heq_t : ((n : ℝ) / 4) * t_s ^ 2 =
        (n : ℝ) * (r_a ^ 2 - D_s ^ 2 - r_s ^ 2) ^ 2 / (16 * D_s ^ 2 * r_s ^ 2) := by
      dsimp [t_s]; field_simp [hDs_pos.ne', hrs_pos.ne']; ring
    rw [heq_t, le_div_iff₀ hdenom_pos]
    have hnum_lb : (1 / 4 : ℝ) * ΔR2_s ^ 2 ≤ (r_a ^ 2 - D_s ^ 2 - r_s ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hgap_lb 2
      linarith
    have hrs_le_rp : r_s ^ 2 ≤ s ^ (2 / (n : ℝ)) := by rw [hrs_sq]; linarith
    have hden_ub : 16 * D_s ^ 2 * r_s ^ 2 ≤ (16 / 3 : ℝ) * ΔR2_s * s ^ (2 / (n : ℝ)) := by
      calc
        16 * D_s ^ 2 * r_s ^ 2 ≤ 16 * ((1 / 3 : ℝ) * ΔR2_s) * r_s ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDs_le_third (by norm_num))
            (sq_nonneg r_s)
        _ ≤ 16 * ((1 / 3 : ℝ) * ΔR2_s) * s ^ (2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrs_le_rp (by positivity)
        _ = (16 / 3 : ℝ) * ΔR2_s * s ^ (2 / (n : ℝ)) := by ring
    calc
      (3 * Real.log 2 / 32) * ((k + 1 : ℕ) : ℝ) * (16 * D_s ^ 2 * r_s ^ 2)
          ≤ (3 * Real.log 2 / 32) * ((k + 1 : ℕ) : ℝ) *
              ((16 / 3 : ℝ) * ΔR2_s * s ^ (2 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hden_ub (by positivity)
      _ = (n : ℝ) * ((1 / 4 : ℝ) * ΔR2_s *
            (s ^ (2 / (n : ℝ)) * ((2 * Real.log 2 / (n : ℝ)) * ((k + 1 : ℕ) : ℝ)))) := by
        field_simp [hn_pos.ne']; ring
      _ ≤ (n : ℝ) * ((1 / 4 : ℝ) * ΔR2_s * ΔR2_s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hΔR2_lb (by positivity)) hn_pos.le
      _ = (n : ℝ) * ((1 / 4 : ℝ) * ΔR2_s ^ 2) := by ring
      _ ≤ (n : ℝ) * (r_a ^ 2 - D_s ^ 2 - r_s ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hnum_lb hn_pos.le
  set z_s := V_s / s ^ (2 / (n : ℝ))
  have hz₀ : 0 ≤ z_s := div_nonneg hVs_nn hs_rp_pos.le
  have hz₁ : z_s < 1 := (div_lt_one hs_rp_pos).mpr hVs_lt
  have hs_le_ma : s ≤ m_a := by
    have h2neg_le : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _))
    nlinarith
  have hs_e : s ^ (2 / (n : ℝ)) ≤ Real.exp 1 :=
    (Real.rpow_le_rpow hs_pos.le hs_le_ma (by positivity)).trans hma_e
  have hz_lb : Real.exp (-1) * max 0 (V_a - Real.log 2 / (3 * (n : ℝ))) ≤ z_s := by
    rw [Real.exp_neg]
    rcases le_or_gt (V_a - Real.log 2 / (3 * (n : ℝ))) 0 with hle0 | hgt0
    · rw [max_eq_left hle0, mul_zero]; exact hz₀
    · rw [max_eq_right hgt0.le]
      dsimp [z_s]
      calc
        (Real.exp 1)⁻¹ * (V_a - Real.log 2 / (3 * (n : ℝ)))
            = (V_a - Real.log 2 / (3 * (n : ℝ))) / Real.exp 1 := by ring
        _ ≤ (V_a - Real.log 2 / (3 * (n : ℝ))) / s ^ (2 / (n : ℝ)) :=
          div_le_div_of_nonneg_left hgt0.le hs_rp_pos hs_e
        _ ≤ V_s / s ^ (2 / (n : ℝ)) :=
          div_le_div_of_nonneg_right hVs_lb hs_rp_pos.le
  have hcap := (step3_far_shell_capFlux_bound (m := k + 1) hn (Nat.succ_pos k)
    hz₀ hz₁ hVa_nn hz_lb ht_lb).le
  convert hcap using 3
  ring

/-- Geometric sum bound `∑ k ∈ range n, exp(-((3 * log 2 / 64) * (k + 1))) ≤ 32`. -/
theorem far_shell_exp_geom_sum_le (n : ℕ) :
    ((List.range n).map (fun k =>
      Real.exp (-((3 * Real.log 2 / 64) * ((k + 1 : ℕ) : ℝ))))).sum ≤ 32 := by
  set u : ℝ := 3 * Real.log 2 / 64
  have hu_pos : 0 < u := by dsimp [u]; positivity
  set r : ℝ := Real.exp (-u)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)
  have hmap_eq : (List.range n).map (fun k =>
      Real.exp (-((3 * Real.log 2 / 64) * ((k + 1 : ℕ) : ℝ)))) =
      (List.range n).map (fun k => r ^ (k + 1)) := by
    apply List.map_congr_left
    intro k _
    dsimp [r, u]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hmap_eq]
  have hgeom := list_range_geom_sum_le hr₀ hr₁ n
  have hratio_le : r / (1 - r) ≤ 32 := by
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr₁
    rw [div_le_iff₀ h1r_pos]
    have hexp_inv : r * Real.exp u = 1 := by
      dsimp [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hu_le : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have h3log2 : 2 < 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h32u : 1 ≤ 32 * u := by dsimp [u]; linarith
    have h1_sub : 1 = 32 * r * (Real.exp u - 1) - (32 * r * (Real.exp u - 1) - 1) := by ring
    have hr_pos : 0 < r := Real.exp_pos _
    have hprod_ge : r ≤ 32 * r * u := by nlinarith
    have hprod_ge2 : 32 * r * u ≤ 32 * r * (Real.exp u - 1) :=
      mul_le_mul_of_nonneg_left hu_le (by positivity)
    have h32_1r : 32 * (1 - r) = 32 * r * (Real.exp u - 1) := by
      calc
        32 * (1 - r) = 32 * (r * Real.exp u - r) := by rw [hexp_inv]
        _ = 32 * r * (Real.exp u - 1) := by ring
    linarith
  exact hgeom.trans hratio_le

/-- Telescoping moment-ball union bound along any decreasing chain `U₀:: rest` of `Valid`
`BinMeasureTree` nodes (`U_{i+1}.mass < U_i.mass`). -/
theorem chain_momentBall_sdiff_union_le {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    {B_init B_flux : ℝ} (hBi : 0 ≤ B_init) (hBf : 0 ≤ B_flux)
    (U₀ : BinMeasureTree (EuclideanSpace ℝ (Fin n)))
    (rest : List (BinMeasureTree (EuclideanSpace ℝ (Fin n))))
    (hvalid : ∀ U ∈ U₀ :: rest, U.Valid)
    (hchain : IsStepChain
      (fun U₁ U₂ => U₂.rootMeasure ≤ U₁.rootMeasure ∧ U₂.toMomentTree.mass < U₁.toMomentTree.mass)
      (U₀ :: rest))
    (h_init : ∀ U ∈ U₀ :: rest,
      volume (momentBallMeasure n U.rootMeasure \ E) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ENNReal.ofReal (B_init * U.toMomentTree.mass))
    (h_seg : ∀ U₁ ∈ U₀ :: rest, ∀ U₂ ∈ U₀ :: rest,
      U₂.rootMeasure ≤ U₁.rootMeasure → U₂.toMomentTree.mass < U₁.toMomentTree.mass →
      volume (momentBallMeasure n U₁.rootMeasure \ (momentBallMeasure n U₂.rootMeasure ∪ E)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ENNReal.ofReal (B_flux * (U₁.toMomentTree.mass - U₂.toMomentTree.mass))) :
    volume (⋃ U ∈ U₀ :: rest, (momentBallMeasure n U.rootMeasure \ E)) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal ((B_init + B_flux) * U₀.toMomentTree.mass) := by
  set V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set μ_vol : Measure (EuclideanSpace ℝ (Fin n)) := volume
  suffices ∀ (W₀ : BinMeasureTree (EuclideanSpace ℝ (Fin n)))
      (tail : List (BinMeasureTree (EuclideanSpace ℝ (Fin n)))),
      (∀ U ∈ W₀ :: tail, U ∈ U₀ :: rest) →
      IsStepChain
        (fun U₁ U₂ => U₂.rootMeasure ≤ U₁.rootMeasure ∧ U₂.toMomentTree.mass < U₁.toMomentTree.mass)
        (W₀ :: tail) →
      ∃ m_bot : ℝ, 0 ≤ m_bot ∧ m_bot ≤ W₀.toMomentTree.mass ∧
        μ_vol (⋃ U ∈ W₀ :: tail, (momentBallMeasure n U.rootMeasure \ E)) ≤
          V1 * ENNReal.ofReal (B_init * m_bot + B_flux * (W₀.toMomentTree.mass - m_bot)) by
    obtain ⟨m_bot, hm_nn, hm_le, htel⟩ := this U₀ rest (fun _ h => h) hchain
    refine htel.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    nlinarith
  intro W₀ tail
  induction tail generalizing W₀ with
  | nil =>
    intro hsub _
    have hW_v := hvalid W₀ (hsub W₀ List.mem_cons_self)
    have hm_pos := BinMomentTree.mass_pos (BinMeasureTree.toMomentTree_spec hW_v).2.2.2.1
    refine ⟨W₀.toMomentTree.mass, hm_pos.le, le_rfl, ?_⟩
    simp only [List.mem_singleton, iUnion_iUnion_eq_left, sub_self, mul_zero, add_zero]
    exact h_init W₀ (hsub W₀ List.mem_cons_self)
  | cons W₁ tail' ih =>
    intro hsub hch
    rcases hch with ⟨⟨hle01, hlt01⟩, hch'⟩
    obtain ⟨m_bot, hm_nn, hm_le1, htail_le⟩ :=
      ih W₁ (fun U hU => hsub U (List.mem_cons_of_mem W₀ hU)) hch'
    refine ⟨m_bot, hm_nn, hm_le1.trans hlt01.le, ?_⟩
    have hcov :
        (⋃ U ∈ W₀ :: W₁ :: tail', (momentBallMeasure n U.rootMeasure \ E)) ⊆
          (momentBallMeasure n W₀.rootMeasure \ (momentBallMeasure n W₁.rootMeasure ∪ E)) ∪
          ⋃ U ∈ W₁ :: tail', (momentBallMeasure n U.rootMeasure \ E) := by
      intro x hx
      simp only [mem_iUnion, List.mem_cons] at hx
      rcases hx with ⟨U, hUW0 | hUW1 | hUt, hxU, hxE⟩
      · rw [hUW0] at hxU
        by_cases hx1 : x ∈ momentBallMeasure n W₁.rootMeasure
        · right; exact mem_iUnion₂.mpr ⟨W₁, List.mem_cons_self, ⟨hx1, hxE⟩⟩
        · left; exact ⟨hxU, fun hu => hu.elim hx1 hxE⟩
      · rw [hUW1] at hxU
        right; exact mem_iUnion₂.mpr ⟨W₁, List.mem_cons_self, ⟨hxU, hxE⟩⟩
      · right; exact mem_iUnion₂.mpr ⟨U, List.mem_cons_of_mem W₁ hUt, ⟨hxU, hxE⟩⟩
    have hseg01 := h_seg W₀ (hsub W₀ List.mem_cons_self)
      W₁ (hsub W₁ (List.mem_cons_of_mem W₀ List.mem_cons_self)) hle01 hlt01
    calc
      μ_vol (⋃ U ∈ W₀ :: W₁ :: tail', (momentBallMeasure n U.rootMeasure \ E))
          ≤ μ_vol ((momentBallMeasure n W₀.rootMeasure \
                (momentBallMeasure n W₁.rootMeasure ∪ E)) ∪
              ⋃ U ∈ W₁ :: tail', (momentBallMeasure n U.rootMeasure \ E)) := measure_mono hcov
      _ ≤ μ_vol (momentBallMeasure n W₀.rootMeasure \
              (momentBallMeasure n W₁.rootMeasure ∪ E)) +
            μ_vol (⋃ U ∈ W₁ :: tail', (momentBallMeasure n U.rootMeasure \ E)) :=
        measure_union_le _ _
      _ ≤ V1 * ENNReal.ofReal (B_flux * (W₀.toMomentTree.mass - W₁.toMomentTree.mass)) +
            V1 * ENNReal.ofReal (B_init * m_bot + B_flux * (W₁.toMomentTree.mass - m_bot)) :=
        add_le_add hseg01 htail_le
      _ = V1 * ENNReal.ofReal (B_init * m_bot + B_flux * (W₀.toMomentTree.mass - m_bot)) := by
        rw [← mul_add, ← ENNReal.ofReal_add
          (mul_nonneg hBf (sub_nonneg.mpr hlt01.le))
          (add_nonneg (mul_nonneg hBi hm_nn) (mul_nonneg hBf (sub_nonneg.mpr hm_le1)))]
        congr 2; ring

/-- **Moving-Ball Linear-Segment Flux Hypothesis:**
States the 1D moving-ball segment volume bound `(4.7)` along a linear mass interpolation
`interpMeasure ν₀ ν₁ s` (`s ∈ [m₀, m₁]`, `ν₀ ≤ ν₁`, `0 < m₀ < m₁`), both unconstrained (`E = ∅`,
`n ≥ 2`) via `F_n` and outside an epoch ball `MB(ν_a)` (`n ≥ 6`) via `capFluxEnvelope`. -/
def MovingBallChainFluxHypothesis : Prop :=
  (∀ (n : ℕ), 2 ≤ n →
    ∀ (ν₀ ν₁ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁],
      ν₀ ≠ 0 → ν₁ ≠ 0 → ν₀ ≤ ν₁ →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₀ →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₁ →
      (ν₀ univ).toReal < (ν₁ univ).toReal →
    ∀ (B : ℝ), 0 ≤ B →
      (∀ s ∈ Set.Icc (ν₀ univ).toReal (ν₁ univ).toReal,
        let ν_s := interpMeasure ν₀ ν₁ s
        let c_s := s⁻¹ • ∫ y, y ∂ν_s
        let V_s := s⁻¹ * ∫ y, ‖y - c_s‖ ^ 2 ∂ν_s
        V_s < s ^ (2 / (n : ℝ)) → F_n n (V_s / s ^ (2 / (n : ℝ))) ≤ B) →
      volume (momentBallMeasure n ν₁ \ momentBallMeasure n ν₀) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ENNReal.ofReal (B * ((ν₁ univ).toReal - (ν₀ univ).toReal))) ∧
  (∀ (n : ℕ), 6 ≤ n →
    ∀ (ν₀ ν₁ ν_a : Measure (EuclideanSpace ℝ (Fin n)))
      [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν_a],
      ν₀ ≠ 0 → ν₁ ≠ 0 → ν_a ≠ 0 → ν₀ ≤ ν₁ → ν₁ ≤ ν_a →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₀ →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν₁ →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν_a →
      1 ≤ (ν₀ univ).toReal → (ν₀ univ).toReal < (ν₁ univ).toReal →
    ∀ (B : ℝ), 0 ≤ B →
      (∀ s ∈ Set.Icc (ν₀ univ).toReal (ν₁ univ).toReal,
        let ν_s := interpMeasure ν₀ ν₁ s
        let c_s := s⁻¹ • ∫ y, y ∂ν_s
        let V_s := s⁻¹ * ∫ y, ‖y - c_s‖ ^ 2 ∂ν_s
        let m_a := (ν_a univ).toReal
        let c_a := m_a⁻¹ • ∫ y, y ∂ν_a
        let V_a := m_a⁻¹ * ∫ y, ‖y - c_a‖ ^ 2 ∂ν_a
        let r_s := Real.sqrt (s ^ (2 / (n : ℝ)) - V_s)
        let r_a := Real.sqrt (max 0 (m_a ^ (2 / (n : ℝ)) - V_a))
        let D_s := ‖c_s - c_a‖
        V_s < s ^ (2 / (n : ℝ)) →
          0 < m_a ^ (2 / (n : ℝ)) - V_a ∧
          0 < r_a ^ 2 - D_s ^ 2 - r_s ^ 2 ∧
          (0 < D_s →
            capFluxEnvelope n (V_s / s ^ (2 / (n : ℝ)))
              ((r_a ^ 2 - D_s ^ 2 - r_s ^ 2) / (2 * D_s * r_s)) ≤ B)) →
      volume (momentBallMeasure n ν₁ \ (momentBallMeasure n ν₀ ∪ momentBallMeasure n ν_a)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ENNReal.ofReal (B * ((ν₁ univ).toReal - (ν₀ univ).toReal)))

/-- **Unconditional `O(1)` Windowed Tree Lemma (Predicate Form):**
There exists an absolute constant `C_win > 0` such that for every `n ≥ 1`, every finite
measure `μ` on `ℝⁿ`, every `R_min > 0`, every `W ∈ [1, max(n, exp(exp(n/128)/n))]`, and
every laminar family `𝒯` of nonzero submeasures `ν ≤ μ` (where incomparable `ν₁, ν₂ ∈ 𝒯`
are mutually singular `ν₁.MutuallySingular ν₂`), the union of open moment balls
`B(c(ν), √(max 0 (‖ν‖^(2/n) - Var(ν))))` across `R_min ≤ ‖ν‖^(1/n) ≤ W * R_min` has Lebesgue
volume at most `C_win * Vol(B(0, 1)) * μ(ℝⁿ)`. -/
def UnconditionalWindowedTreeLemma : Prop :=
  ∃ C_win : ℝ, 0 < C_win ∧
    ∀ (n : ℕ), 0 < n →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ],
    ∀ (R_min W : ℝ), 0 < R_min →
      1 ≤ W → W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))) →
    ∀ (𝒯 : Set (Measure (EuclideanSpace ℝ (Fin n)))),
      (∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ) →
      (∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) →
      volume (⋃ (ν ∈ 𝒯)
        (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
             (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
        (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
        let m : ℝ := (ν univ).toReal
        let c : EuclideanSpace ℝ (Fin n) := m⁻¹ • ∫ y, y ∂ν
        let V : ℝ := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
        Metric.ball c (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V))))
      ≤ ENNReal.ofReal C_win * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μ univ

open Classical in
/-- Single `e ^ (1 / 2)`-block bound `C_block = 2876800` (`= 290 * 9920`) for `n ≥ 6` under
`MovingBallChainFluxHypothesis`. -/
theorem flux_single_block_bound {n : ℕ} (hn_ge6 : 6 ≤ n)
    (hFlux : MovingBallChainFluxHypothesis)
    {T_meas : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hT_valid : T_meas.Valid) :
    ∀ S_w ∈ T_meas.allSubtrees, ∀ R₀ : ℝ, 0 < R₀ →
      volume (⋃ (U ∈ S_w.allSubtrees)
        (_ : True ∧
             R₀ ≤ U.toMomentTree.momentScale n ∧
             U.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) * R₀),
        U.toMomentTree.momentBall n) ≤
      ENNReal.ofReal 2876800 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal S_w.toMomentTree.mass := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  intro S_w hSw R₀ hR₀
  have hSw_v := (BinMeasureTree.allSubtrees_valid_and_le hT_valid hSw).1
  exact reduce_block_to_unit_root hn hSw_v (fun _ => True) (by norm_num) hR₀ (by
        intro S_u hSu_Sw _hSu_low hSu_high
        have hSu_v := (BinMeasureTree.allSubtrees_valid_and_le hSw_v hSu_Sw).1
        obtain ⟨hSr_v, _, hSr_tm, _⟩ := BinMeasureTree.rescaleMeasure_spec hn hR₀ hSu_v
        let S_r := S_u.rescaleMeasure n R₀
        have hSr_scale_high : S_r.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) := by
          dsimp [S_r]
          unfold BinMomentTree.momentScale
          rw [hSr_tm,
            (BinMomentTree.rescale_spec hR₀ (BinMeasureTree.toMomentTree_spec hSu_v).2.2.2.1).2.1,
            Real.div_rpow (BinMomentTree.mass_pos (BinMeasureTree.toMomentTree_spec hSu_v).2.2.2.1).le
              (pow_pos hR₀ n).le,
            ← Real.rpow_natCast R₀ n, ← Real.rpow_mul hR₀.le, mul_one_div_cancel hn_pos.ne',
            Real.rpow_one, div_le_iff₀ hR₀]
          exact hSu_high
        let ε_n : ℝ := Real.log 2 / (3 * (n : ℝ))
        let α : ℝ := (n : ℝ) / (2 * Real.exp 1)
        let lam : ℝ := 1 / 3
        let δ : ℝ := Real.log 2 / (6 * Real.exp 1)
        let active : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool :=
          fun u => @decide (1 ≤ u.mass) (Classical.propDecidable _)
        let trig : BinMomentTree (EuclideanSpace ℝ (Fin n)) →
            BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun a u =>
          @decide (u.variance ≤ a.variance - ε_n ∨
            (2 * u.mass ≤ a.mass ∧
              (1 / 6 : ℝ) * (a.mass ^ (2 / (n : ℝ)) - u.mass ^ (2 / (n : ℝ))) <
                ‖u.barycenter - a.barycenter‖ ^ 2))
            (Classical.propDecidable _)
        have hact_mono : ∀ U ∈ S_r.allSubtrees, active U.toMomentTree = false →
            ∀ V ∈ U.allSubtrees, active V.toMomentTree = false := by
          intro U hU hf V hV
          have hU_v := (BinMeasureTree.allSubtrees_valid_and_le hSr_v hU).1
          have huv := (BinMeasureTree.toMomentTree_spec hU_v).2.2.2.1
          have hlt1 : U.toMomentTree.mass < 1 := by simpa [active] using hf
          have hV_le_U : V.toMomentTree.mass ≤ U.toMomentTree.mass := by
            have hmem : V.toMomentTree ∈ U.toMomentTree.allNodes := by
              rw [BinMeasureTree.allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hV
            exact BinMomentTree.allNodes_mass_le huv _ hmem
          simpa [active] using lt_of_le_of_lt hV_le_U hlt1
        have hcover_epochs :
            (⋃ (U' ∈ S_r.allSubtrees)
              (_ : True ∧ 1 ≤ U'.toMomentTree.momentScale n),
              U'.toMomentTree.momentBall n) ⊆
            ⋃ S_a ∈ S_r.epochNodesM active trig,
              ⋃ U' ∈ S_a.intraEpochNodesM active trig,
                U'.toMomentTree.momentBall n := by
          intro x hx
          simp only [mem_iUnion] at hx ⊢
          rcases hx with ⟨U', hU'Sr, ⟨_, hU'1⟩, hxU'⟩
          have hU'_v := (BinMeasureTree.allSubtrees_valid_and_le hSr_v hU'Sr).1
          have hm_pos := BinMomentTree.mass_pos (BinMeasureTree.toMomentTree_spec hU'_v).2.2.2.1
          have hmass1 : 1 ≤ U'.toMomentTree.mass := by
            have hpow := pow_le_pow_left₀ zero_le_one hU'1 n
            unfold BinMomentTree.momentScale at hpow
            rwa [one_pow, ← Real.rpow_natCast,
              ← Real.rpow_mul hm_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one] at hpow
          have hact_U' : active U'.toMomentTree = true := by simpa [active] using hmass1
          obtain ⟨S_a, hSa, hU'Sa⟩ :=
            BinMeasureTree.epochNodesM_cover_active active trig S_r hact_mono U' hU'Sr hact_U'
          exact ⟨S_a, hSa, U', hU'Sa, hxU'⟩
        let V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        -- Intra-epoch bound `≤ 290 * V1 * ofReal (m_a * exp(-lam * α * V_a))` for each epoch `S_a`:
        have hepoch_each : ∀ S_a ∈ S_r.epochNodesM active trig,
            volume (⋃ U' ∈ S_a.intraEpochNodesM active trig, U'.toMomentTree.momentBall n) ≤
              (ENNReal.ofReal 290 * V1) *
                ENNReal.ofReal (S_a.toMomentTree.mass *
                  Real.exp (-lam * α * S_a.toMomentTree.variance)) := by
          intro S_a hSa_ep
          obtain ⟨hSa_Sr, hSa_act⟩ :=
            BinMeasureTree.mem_epochNodesM_mem_allSubtrees active trig S_r S_a hSa_ep
          obtain ⟨hSa_v, _⟩ := BinMeasureTree.allSubtrees_valid_and_le hSr_v hSa_Sr
          obtain ⟨hfin_a, hne_a, h₂_a, ha_mv, hma_eq, hca_eq, hVa_eq⟩ :=
            BinMeasureTree.toMomentTree_spec hSa_v
          have : IsFiniteMeasure S_a.rootMeasure := hfin_a
          let ν_a := S_a.rootMeasure
          let m_a := S_a.toMomentTree.mass
          let V_a := S_a.toMomentTree.variance
          have hma_pos := BinMomentTree.mass_pos ha_mv
          have hVa_nn := BinMomentTree.variance_nonneg ha_mv
          have hSa_scale_le : S_a.toMomentTree.momentScale n ≤ Real.exp (1 / 2 : ℝ) := by
            have hmem : S_a.toMomentTree ∈ S_r.toMomentTree.allNodes := by
              rw [BinMeasureTree.allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hSa_Sr
            have hle_m := BinMomentTree.allNodes_mass_le
              (BinMeasureTree.toMomentTree_spec hSr_v).2.2.2.1 _ hmem
            exact (Real.rpow_le_rpow hma_pos.le hle_m (by positivity)).trans hSr_scale_high
          have hma_2n_le_e : m_a ^ (2 / (n : ℝ)) ≤ Real.exp 1 := by
            have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hma_pos.le _) hSa_scale_le 2
            rw [← Real.rpow_natCast, ← Real.rpow_mul hma_pos.le,
              sq, ← Real.exp_add] at hsq
            convert hsq using 2 <;> ring
          have h2neg_ma_lt_1 : (2 : ℝ) ^ (-(n : ℝ)) * m_a < 1 := by
            have hexp_half_lt_2 : Real.exp (1 / 2 : ℝ) < 2 := by
              have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
                rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
            have hpow := pow_lt_pow_left₀ (hSa_scale_le.trans_lt hexp_half_lt_2)
              (Real.rpow_nonneg hma_pos.le _) hn.ne'
            unfold BinMomentTree.momentScale at hpow
            rw [← Real.rpow_natCast, ← Real.rpow_mul hma_pos.le,
              one_div_mul_cancel hn_pos.ne', Real.rpow_one, ← Real.rpow_natCast 2 n] at hpow
            rw [Real.rpow_neg zero_le_two, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos zero_lt_two _),
              mul_one]
            exact hpow
          -- Express `intraEpochNodesM` as `unstoppedNodesM` for a root-exempt stop rule `s_intra`:
          -- Better yet: define the chain list on `S_a` directly!
          -- For the near octave `(m_a / 2, m_a]`, define a root-exempt stop rule on children:
          -- Even simpler: if `S_a =.leaf ν`, `intraEpochNodesM = [S_a]`; if `S_a =.node L R`,
          -- `intraEpochNodesM = S_a:: (L.unstoppedNodesM s ++ R.unstoppedNodesM s)`.
          -- Notice that for `s:= fun u => !active u || trig S_a.toMomentTree u`:
          -- `trig a a = false` AND `active a = true`, so `s S_a.toMomentTree = false`!!
          let s_ep : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool :=
            fun u => !active u || trig S_a.toMomentTree u
          have hs_ep_root : s_ep S_a.toMomentTree = false := by
            have htr_aa : trig S_a.toMomentTree S_a.toMomentTree = false := by
              dsimp only [trig]
              rw [decide_eq_false_iff_not, not_or, not_le, not_and]
              have hε_pos : 0 < ε_n := by dsimp [ε_n]; positivity
              refine ⟨by linarith, fun h2m => absurd h2m (by linarith)⟩
            simp [s_ep, hSa_act, htr_aa]
          have hintra_sub_unstopped : ∀ U' ∈ S_a.intraEpochNodesM active trig,
              U' ∈ S_a.unstoppedNodesM s_ep := by
            cases S_a with
            | leaf ν =>
              intro U' hU'
              dsimp [BinMeasureTree.intraEpochNodesM] at hU'
              simp only [hSa_act, ↓reduceIte, List.mem_singleton] at hU'
              subst hU'
              dsimp [BinMeasureTree.unstoppedNodesM]; simp [hs_ep_root]
            | node L R =>
              intro U' hU'
              have hSa_act' : active (BinMomentTree.node L.toMomentTree R.toMomentTree) = true := hSa_act
              have hs_root' : s_ep (BinMomentTree.node L.toMomentTree R.toMomentTree) = false := hs_ep_root
              dsimp [BinMeasureTree.intraEpochNodesM] at hU'
              simp only [hSa_act', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hU'
              dsimp [BinMeasureTree.unstoppedNodesM]
              simp only [hs_root', Bool.false_eq_true, ↓reduceIte]
              exact hU'
          have hunstopped_props : ∀ U' ∈ S_a.unstoppedNodesM s_ep,
              U'.Valid ∧ U'.rootMeasure ≤ ν_a ∧
              1 ≤ U'.toMomentTree.mass ∧ U'.toMomentTree.mass ≤ m_a ∧
              V_a - ε_n ≤ U'.toMomentTree.variance ∧
              (2 * U'.toMomentTree.mass ≤ m_a →
                ‖U'.toMomentTree.barycenter - S_a.toMomentTree.barycenter‖ ^ 2 ≤
                  (1 / 6 : ℝ) * (m_a ^ (2 / (n : ℝ)) - U'.toMomentTree.mass ^ (2 / (n : ℝ)))) := by
            intro U' hU'
            obtain ⟨hU'_sub, hs_f⟩ := BinMeasureTree.mem_unstoppedNodesM_mem_allSubtrees s_ep S_a hU'
            obtain ⟨hU'_v, hU'_le_a⟩ := BinMeasureTree.allSubtrees_valid_and_le hSa_v hU'_sub
            have hu_mv := (BinMeasureTree.toMomentTree_spec hU'_v).2.2.2.1
            simp only [s_ep, Bool.or_eq_false_iff, Bool.not_eq_false'] at hs_f
            have hm1 : 1 ≤ U'.toMomentTree.mass := by simpa [active] using hs_f.1
            have hm_le : U'.toMomentTree.mass ≤ m_a := by
              have hmem : U'.toMomentTree ∈ S_a.toMomentTree.allNodes := by
                rw [BinMeasureTree.allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hU'_sub
              exact BinMomentTree.allNodes_mass_le ha_mv _ hmem
            have htr_f := hs_f.2
            simp only [trig, decide_eq_false_iff_not, not_or, not_le] at htr_f
            refine ⟨hU'_v, hU'_le_a, hm1, hm_le, htr_f.1.le, fun h2m => ?_⟩
            have hdr := not_and.mp htr_f.2 h2m
            linarith
          -- Cover `intraEpochNodesM` by the single near chain `C_near:= S_a:: singleOctaveChainAux`
          -- PLUS the far shells `k ∈ List.range n` via `octaveRootsM`:
          let C_near := S_a :: S_a.singleOctaveChainAux s_ep m_a
          have hC_near_spec := BinMeasureTree.singleOctaveChainAux_spec s_ep hSa_v hs_ep_root
            (by linarith : m_a / 2 < m_a) le_rfl
          let A_sh (k : ℕ) : ℝ := (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) * m_a
          have hcover_intra :
              (⋃ U' ∈ S_a.intraEpochNodesM active trig, U'.toMomentTree.momentBall n) ⊆
                (⋃ U' ∈ C_near, (momentBallMeasure n U'.rootMeasure \ ∅)) ∪
                ⋃ k ∈ List.range n,
                  ⋃ R_top ∈ S_a.octaveRootsM s_ep (A_sh k),
                    ⋃ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                      (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a) := by
            intro x hx
            simp only [mem_iUnion] at hx
            rcases hx with ⟨U', hU'in, hxU'⟩
            have hU'un := hintra_sub_unstopped U' hU'in
            obtain ⟨hU'_v, _, hm1, hm_le, _, _⟩ := hunstopped_props U' hU'un
            rw [(BinMeasureTree.momentBall_toMomentTree_eq hU'_v).1] at hxU'
            by_cases hxa : x ∈ momentBallMeasure n ν_a
            · left; exact mem_iUnion₂.mpr ⟨S_a, List.mem_cons_self, by simpa using hxa⟩
            · rcases dyadic_shell_cover hn hma_pos (h2neg_ma_lt_1.trans_le hm1) hm_le with
                htop | ⟨k, hk_sub, hk0, hk1⟩
              · left
                exact mem_iUnion₂.mpr ⟨U', hC_near_spec.2.2 U' hU'un htop.1, by simpa using hxU'⟩
              · right
                have hk_lt : k ∈ List.range n := by rw [List.mem_range] at hk_sub ⊢; omega
                have hdiv2 : A_sh k / 2 = (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_a := by
                  dsimp [A_sh]
                  have : (-(((k + 2 : ℕ) : ℝ))) = (-(((k + 1 : ℕ) : ℝ))) + (-1 : ℝ) := by
                    push_cast; ring
                  have h2inv : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
                    rw [Real.rpow_neg zero_le_two, Real.rpow_one]; ring
                  rw [this, Real.rpow_add zero_lt_two, h2inv]
                  ring
                obtain ⟨R_top, hR_mem, hU'R⟩ :=
                  (BinMeasureTree.octaveRootsM_spec s_ep (A_sh k) hSa_v).2.1 U' hU'un
                    (by rwa [hdiv2]) hk1
                exact mem_iUnion₂.mpr ⟨k, hk_lt, mem_iUnion₂.mpr ⟨R_top, hR_mem,
                  mem_iUnion₂.mpr ⟨U', hU'R, ⟨hxU', hxa⟩⟩⟩⟩
          -- 1. Bound the near chain `C_near` by `5 * V1 * ofReal (m_a * exp(-lam * α * V_a))`:
          have hvol_near :
              volume (⋃ U' ∈ C_near, (momentBallMeasure n U'.rootMeasure \ ∅)) ≤
                (ENNReal.ofReal 5 * V1) *
                  ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
            let B_i := Real.exp (lam * δ) * Real.exp (-lam * α * V_a)
            let B_f := 3 * Real.exp (lam * δ) * Real.exp (-lam * α * V_a)
            have htel := chain_momentBall_sdiff_union_le (n := n) ∅
              (B_init := B_i) (B_flux := B_f)
              (by dsimp [B_i]; positivity) (by dsimp [B_f]; positivity)
              S_a (S_a.singleOctaveChainAux s_ep m_a)
              (fun U' hU' => (hunstopped_props U' (hC_near_spec.1 U' hU').1).1)
              hC_near_spec.2.1
              (fun U' hU' => by
                rw [sdiff_empty]
                obtain ⟨hU'_v, _, _, hm_le, hV_lb, _⟩ :=
                  hunstopped_props U' (hC_near_spec.1 U' hU').1
                obtain ⟨hfin_u, hne_u, h₂_u, _, hmu_eq, _, hVu_eq⟩ :=
                  BinMeasureTree.toMomentTree_spec hU'_v
                have : IsFiniteMeasure U'.rootMeasure := hfin_u
                have hm_2n : (U'.rootMeasure univ).toReal ^ (2 / (n : ℝ)) ≤ Real.exp 1 :=
                  (Real.rpow_le_rpow ENNReal.toReal_nonneg (by rwa [← hmu_eq]) (by positivity)).trans
                    hma_2n_le_e
                have hsb := single_ball_epoch_vol_le hn U'.rootMeasure hne_u h₂_u hVa_nn
                  hm_2n (by rwa [← hVu_eq])
                dsimp only at hsb
                rw [← hmu_eq] at hsb
                convert hsb using 3; dsimp [B_i]; ring)
              (fun U₁ h1 U₂ h2 hle_meas hlt_m => by
                rw [union_empty]
                obtain ⟨hU₁_v, _, _, hm₁_le, hV₁_lb, _⟩ :=
                  hunstopped_props U₁ (hC_near_spec.1 U₁ h1).1
                obtain ⟨hU₂_v, _, _, _, hV₂_lb, _⟩ :=
                  hunstopped_props U₂ (hC_near_spec.1 U₂ h2).1
                obtain ⟨hfin₁, hne₁, h₂₁, _, hm₁_eq, _, hV₁_eq⟩ :=
                  BinMeasureTree.toMomentTree_spec hU₁_v
                obtain ⟨hfin₂, hne₂, h₂₂, _, hm₂_eq, _, hV₂_eq⟩ :=
                  BinMeasureTree.toMomentTree_spec hU₂_v
                have : IsFiniteMeasure U₁.rootMeasure := hfin₁
                have : IsFiniteMeasure U₂.rootMeasure := hfin₂
                rw [hm₁_eq, hm₂_eq] at hlt_m ⊢
                refine hFlux.1 n (by omega) U₂.rootMeasure U₁.rootMeasure hne₂ hne₁ hle_meas
                  h₂₂ h₂₁ hlt_m B_f (by dsimp [B_f]; positivity) ?_
                intro s hs
                dsimp only
                intro hVs_lt
                have hs_pos : 0 < s :=
                  lt_of_lt_of_le (measure_univ_toReal_pos hne₂) hs.1
                have hs_rp_pos : 0 < s ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hs_pos _
                have hmom := interpMeasure_moments U₂.rootMeasure U₁.rootMeasure hne₂ hne₁
                  h₂₂ h₂₁ hlt_m hs 0
                have hVs_nn : 0 ≤ s⁻¹ * ∫ y, ‖y - (s⁻¹ • ∫ z, z ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s)‖ ^ 2
                    ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s :=
                  mul_nonneg (inv_nonneg.mpr hs_pos.le) (integral_nonneg fun _ => sq_nonneg _)
                have hVs_lb : V_a - Real.log 2 / (3 * (n : ℝ)) ≤
                    s⁻¹ * ∫ y, ‖y - (s⁻¹ • ∫ z, z ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s)‖ ^ 2
                      ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s :=
                  (le_min (by rwa [← hV₂_eq]) (by rwa [← hV₁_eq])).trans hmom.2.1
                have hs_e : s ^ (2 / (n : ℝ)) ≤ Real.exp 1 := by
                  have hs_le_ma : s ≤ m_a := hs.2.trans (by rwa [← hm₁_eq])
                  exact (Real.rpow_le_rpow hs_pos.le hs_le_ma (by positivity)).trans hma_2n_le_e
                let z_s := (s⁻¹ * ∫ y, ‖y - (s⁻¹ • ∫ z, z ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s)‖ ^ 2
                  ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s) / s ^ (2 / (n : ℝ))
                have hz_lb : Real.exp (-1) * max 0 (V_a - Real.log 2 / (3 * (n : ℝ))) ≤ z_s := by
                  rw [Real.exp_neg]
                  rcases le_or_gt (V_a - Real.log 2 / (3 * (n : ℝ))) 0 with hle0 | hgt0
                  · rw [max_eq_left hle0, mul_zero]; exact div_nonneg hVs_nn hs_rp_pos.le
                  · rw [max_eq_right hgt0.le]
                    calc
                      (Real.exp 1)⁻¹ * (V_a - Real.log 2 / (3 * (n : ℝ)))
                          = (V_a - Real.log 2 / (3 * (n : ℝ))) / Real.exp 1 := by ring
                      _ ≤ (V_a - Real.log 2 / (3 * (n : ℝ))) / s ^ (2 / (n : ℝ)) :=
                        div_le_div_of_nonneg_left hgt0.le hs_rp_pos hs_e
                      _ ≤ z_s := div_le_div_of_nonneg_right hVs_lb hs_rp_pos.le
                exact (step3_near_chain_F_n_bound hn_ge6 (div_nonneg hVs_nn hs_rp_pos.le)
                  ((div_lt_one hs_rp_pos).mpr hVs_lt) hVa_nn hz_lb).1.le)
            have hconst5 : B_i + B_f ≤ 5 * Real.exp (-lam * α * V_a) := by
              have hc := (step3_near_chain_F_n_bound hn_ge6 le_rfl zero_lt_one le_rfl
                (by rw [zero_sub, max_eq_left (neg_nonpos.mpr (by positivity)), mul_zero])).2
              have hexp_le : Real.exp (lam * δ) ≤ Real.exp δ := by
                apply Real.exp_le_exp.mpr
                have hδ_pos : 0 < δ := by dsimp [δ]; positivity
                dsimp [lam]; linarith
              have h4_lt_5 : 4 * Real.exp (lam * δ) ≤ 5 := by linarith
              have : B_i + B_f = (4 * Real.exp (lam * δ)) * Real.exp (-lam * α * V_a) := by
                dsimp [B_i, B_f]; ring
              rw [this]
              exact mul_le_mul_of_nonneg_right h4_lt_5 (Real.exp_pos _).le
            calc
              volume (⋃ U' ∈ C_near, (momentBallMeasure n U'.rootMeasure \ ∅))
                  ≤ V1 * ENNReal.ofReal ((B_i + B_f) * m_a) := htel
              _ ≤ V1 * ENNReal.ofReal (5 * (m_a * Real.exp (-lam * α * V_a))) := by
                refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
                have := mul_le_mul_of_nonneg_right hconst5 hma_pos.le
                linarith
              _ = (ENNReal.ofReal 5 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
                rw [ENNReal.ofReal_mul (by norm_num)]; ring
          -- 2. Bound far shells `k ∈ List.range n` by `285 * V1 * ofReal (m_a * exp(-lam * α * V_a))`:
          have hvol_far :
              volume (⋃ k ∈ List.range n,
                ⋃ R_top ∈ S_a.octaveRootsM s_ep (A_sh k),
                  ⋃ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                    (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a)) ≤
              (ENNReal.ofReal 285 * V1) *
                ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
            let E_k (k : ℕ) : ℝ :=
              2 * (3 / 4 : ℝ) ^ (k + 1) +
                6 * Real.exp (-((3 * Real.log 2 / 64) * ((k + 1 : ℕ) : ℝ)))
            have hk_shell_bound : ∀ k ∈ List.range n,
                volume (⋃ R_top ∈ S_a.octaveRootsM s_ep (A_sh k),
                  ⋃ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                    (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a)) ≤
                (V1 * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
                  ENNReal.ofReal (E_k k) := by
              intro k _
              obtain ⟨hR_mem_spec, _, hR_sum_le⟩ :=
                BinMeasureTree.octaveRootsM_spec s_ep (A_sh k) hSa_v
              let B_ik := 2 * Real.exp (-lam * α * V_a) * (3 / 4 : ℝ) ^ (k + 1)
              let B_fk := 6 * Real.exp (-lam * α * V_a) *
                Real.exp (-((3 * Real.log 2 / 64) * ((k + 1 : ℕ) : ℝ)))
              have hdiv2 : A_sh k / 2 = (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_a := by
                dsimp [A_sh]
                have : (-(((k + 2 : ℕ) : ℝ))) = (-(((k + 1 : ℕ) : ℝ))) + (-1 : ℝ) := by
                  push_cast; ring
                have h2inv : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
                  rw [Real.rpow_neg zero_le_two, Real.rpow_one]; ring
                rw [this, Real.rpow_add zero_lt_two, h2inv]
                ring
              have h2Ak_le_ma : 2 * A_sh k ≤ m_a := by
                dsimp [A_sh]
                have h2neg : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) ≤ 1 / 2 := by
                  have hle1 : (-(((k + 1 : ℕ) : ℝ))) ≤ -1 := by
                    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                    linarith
                  calc
                    (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le one_le_two hle1
                    _ = 1 / 2 := by rw [Real.rpow_neg zero_le_two, Real.rpow_one]; ring
                nlinarith
              have hR_each : ∀ R_top ∈ S_a.octaveRootsM s_ep (A_sh k),
                  volume (⋃ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                    (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a)) ≤
                  (V1 * ENNReal.ofReal (Real.exp (-lam * α * V_a) * E_k k)) *
                    ENNReal.ofReal R_top.toMomentTree.mass := by
                intro R_top hR_top
                obtain ⟨hR_un, hR_low, hR_high⟩ := hR_mem_spec R_top hR_top
                have hR_v := (hunstopped_props R_top hR_un).1
                have hs_R := (BinMeasureTree.mem_unstoppedNodesM_mem_allSubtrees s_ep S_a hR_un).2
                have hch_R := BinMeasureTree.singleOctaveChainAux_spec s_ep hR_v hs_R hR_low hR_high
                have hChain_in_Sa : ∀ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                    U' ∈ S_a.unstoppedNodesM s_ep ∧
                    (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_a < U'.toMomentTree.mass ∧
                    U'.toMomentTree.mass ≤ A_sh k := by
                  intro U' hU'
                  obtain ⟨hun_R, hlo, hhi⟩ := hch_R.1 U' hU'
                  exact ⟨BinMeasureTree.unstoppedNodesM_trans s_ep hR_un hun_R,
                    by rwa [← hdiv2], hhi⟩
                have htel_R := chain_momentBall_sdiff_union_le (n := n)
                  (momentBallMeasure n ν_a)
                  (B_init := B_ik) (B_flux := B_fk)
                  (by dsimp [B_ik]; positivity) (by dsimp [B_fk]; positivity)
                  R_top (R_top.singleOctaveChainAux s_ep (A_sh k))
                  (fun U' hU' => (hunstopped_props U' (hChain_in_Sa U' hU').1).1)
                  hch_R.2.1
                  (fun U' hU' => by
                    obtain ⟨hun_Sa, _, hhi⟩ := hChain_in_Sa U' hU'
                    obtain ⟨hU'_v, _, hm1, _, hV_lb, hdr_imp⟩ := hunstopped_props U' hun_Sa
                    obtain ⟨hfin_u, hne_u, h₂_u, _, hmu_eq, hcu_eq, hVu_eq⟩ :=
                      BinMeasureTree.toMomentTree_spec hU'_v
                    have : IsFiniteMeasure U'.rootMeasure := hfin_u
                    have h2m_le : 2 * U'.toMomentTree.mass ≤ m_a := by linarith
                    have hprot := far_shell_protrusion_vol_le (k := k) hn
                      U'.rootMeasure ν_a hne_u hne_a h₂_u h₂_a
                      (by rwa [← hmu_eq])
                      (by rw [← hmu_eq, ← hma_eq]; exact hhi)
                      (by rwa [← hma_eq])
                      (by rwa [← hVa_eq, ← hVu_eq])
                      (by rw [← hcu_eq, ← hca_eq, ← hma_eq, ← hmu_eq]; exact hdr_imp h2m_le)
                    dsimp only at hprot
                    rw [← hVa_eq, ← hmu_eq] at hprot
                    calc
                      volume (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a)
                          ≤ ENNReal.ofReal 2 * V1 *
                              ENNReal.ofReal (U'.toMomentTree.mass *
                                Real.exp (-lam * α * V_a) * (3 / 4 : ℝ) ^ (k + 1)) := hprot
                      _ = V1 * ENNReal.ofReal (B_ik * U'.toMomentTree.mass) := by
                        rw [mul_comm (ENNReal.ofReal 2) V1, mul_assoc,
                          ← ENNReal.ofReal_mul zero_le_two]
                        congr 2; dsimp [B_ik]; ring)
                  (fun U₁ h1 U₂ h2 hle_meas hlt_m => by
                    obtain ⟨hun₁, _, hhi₁⟩ := hChain_in_Sa U₁ h1
                    obtain ⟨hun₂, hlo₂, hhi₂⟩ := hChain_in_Sa U₂ h2
                    obtain ⟨hU₁_v, hU₁_le_a, _, _, hV₁_lb, hdr₁_imp⟩ := hunstopped_props U₁ hun₁
                    obtain ⟨hU₂_v, _, hm₂_1, _, hV₂_lb, hdr₂_imp⟩ := hunstopped_props U₂ hun₂
                    obtain ⟨hfin₁, hne₁, h₂₁, _, hm₁_eq, hc₁_eq, hV₁_eq⟩ :=
                      BinMeasureTree.toMomentTree_spec hU₁_v
                    obtain ⟨hfin₂, hne₂, h₂₂, _, hm₂_eq, hc₂_eq, hV₂_eq⟩ :=
                      BinMeasureTree.toMomentTree_spec hU₂_v
                    have : IsFiniteMeasure U₁.rootMeasure := hfin₁
                    have : IsFiniteMeasure U₂.rootMeasure := hfin₂
                    have hdr₁ : ‖U₁.toMomentTree.barycenter - S_a.toMomentTree.barycenter‖ ^ 2 ≤
                        (1 / 6 : ℝ) * (m_a ^ (2 / (n : ℝ)) - U₂.toMomentTree.mass ^ (2 / (n : ℝ))) := by
                      have h1_step := hdr₁_imp (by linarith)
                      have hrp_lt : U₂.toMomentTree.mass ^ (2 / (n : ℝ)) ≤
                          U₁.toMomentTree.mass ^ (2 / (n : ℝ)) :=
                        Real.rpow_le_rpow (by linarith) hlt_m.le (by positivity)
                      linarith
                    have hdr₂ : ‖U₂.toMomentTree.barycenter - S_a.toMomentTree.barycenter‖ ^ 2 ≤
                        (1 / 6 : ℝ) * (m_a ^ (2 / (n : ℝ)) - U₂.toMomentTree.mass ^ (2 / (n : ℝ))) :=
                      hdr₂_imp (by linarith)
                    rw [hm₁_eq, hm₂_eq] at hlt_m ⊢
                    refine hFlux.2 n hn_ge6 U₂.rootMeasure U₁.rootMeasure ν_a
                      hne₂ hne₁ hne_a hle_meas hU₁_le_a h₂₂ h₂₁ h₂_a
                      (by rwa [← hm₂_eq]) hlt_m B_fk (by dsimp [B_fk]; positivity) ?_
                    intro s hs
                    dsimp only
                    intro hVs_lt
                    have hmom := interpMeasure_moments U₂.rootMeasure U₁.rootMeasure
                      hne₂ hne₁ h₂₂ h₂₁ hlt_m hs S_a.toMomentTree.barycenter
                    have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs.1
                    have hVs_nn : 0 ≤ s⁻¹ * ∫ y,
                        ‖y - (s⁻¹ • ∫ z, z ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s)‖ ^ 2
                        ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s :=
                      mul_nonneg (inv_nonneg.mpr hs_pos.le) (integral_nonneg fun _ => sq_nonneg _)
                    have hVs_lb : V_a - Real.log 2 / (3 * (n : ℝ)) ≤
                        s⁻¹ * ∫ y,
                          ‖y - (s⁻¹ • ∫ z, z ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s)‖ ^ 2
                          ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s :=
                      (le_min (by rwa [← hV₂_eq]) (by rwa [← hV₁_eq])).trans hmom.2.1
                    have hDs_sq :
                        ‖(s⁻¹ • ∫ y, y ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s) -
                            S_a.toMomentTree.barycenter‖ ^ 2 ≤
                          (1 / 6 : ℝ) * (m_a ^ (2 / (n : ℝ)) -
                            (U₂.rootMeasure univ).toReal ^ (2 / (n : ℝ))) := by
                      refine hmom.2.2.trans ?_
                      rw [← hc₂_eq, ← hc₁_eq, ← hm₂_eq]
                      exact max_le hdr₂ hdr₁
                    have hprops := far_shell_segment_cap_props (k := k) hn_ge6
                      (by rwa [← hm₂_eq]) hs.1 hs.2
                      (by rwa [← hm₂_eq]) (by rw [← hm₁_eq]; exact hhi₁)
                      hma_pos hma_2n_le_e hVa_nn hVs_nn hVs_lt hVs_lb (norm_nonneg _) hDs_sq
                    dsimp only [ν_a]
                    rw [← hVa_eq, ← hca_eq, ← hma_eq]
                    exact hprops)
                calc
                  volume (⋃ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                      (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a))
                      ≤ V1 * ENNReal.ofReal ((B_ik + B_fk) * R_top.toMomentTree.mass) := htel_R
                  _ = (V1 * ENNReal.ofReal (Real.exp (-lam * α * V_a) * E_k k)) *
                        ENNReal.ofReal R_top.toMomentTree.mass := by
                    have heq : (B_ik + B_fk) * R_top.toMomentTree.mass =
                        (Real.exp (-lam * α * V_a) * E_k k) * R_top.toMomentTree.mass := by
                      dsimp [B_ik, B_fk, E_k]; ring
                    rw [heq, ENNReal.ofReal_mul (by dsimp [E_k]; positivity), ← mul_assoc]
              have h2 := list_map_ennreal_sum_le (S_a.octaveRootsM s_ep (A_sh k)) _
                (fun R_top => (V1 * ENNReal.ofReal (Real.exp (-lam * α * V_a) * E_k k)) *
                  ENNReal.ofReal R_top.toMomentTree.mass) hR_each
              have hR_nn : ∀ R_top ∈ S_a.octaveRootsM s_ep (A_sh k),
                  0 ≤ R_top.toMomentTree.mass :=
                fun R_top hR =>
                  (BinMomentTree.mass_pos
                    (BinMeasureTree.toMomentTree_spec
                      (hunstopped_props R_top (hR_mem_spec R_top hR).1).1).2.2.2.1).le
              rw [list_map_const_mul_ofReal_sum_le _ _ _ hR_nn] at h2
              calc
                volume (⋃ R_top ∈ S_a.octaveRootsM s_ep (A_sh k),
                    ⋃ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                      (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a))
                    ≤ (V1 * ENNReal.ofReal (Real.exp (-lam * α * V_a) * E_k k)) *
                        ENNReal.ofReal (((S_a.octaveRootsM s_ep (A_sh k)).map
                          (fun R_top => R_top.toMomentTree.mass)).sum) :=
                  (measure_biUnion_list_le volume (S_a.octaveRootsM s_ep (A_sh k)) _).trans h2
                _ ≤ (V1 * ENNReal.ofReal (Real.exp (-lam * α * V_a) * E_k k)) *
                      ENNReal.ofReal m_a :=
                  mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hR_sum_le)
                _ = (V1 * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
                      ENNReal.ofReal (E_k k) := by
                  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
                  ring
            have h2 := list_map_ennreal_sum_le (List.range n) _
              (fun k => (V1 * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
                ENNReal.ofReal (E_k k)) hk_shell_bound
            rw [list_map_const_mul_ofReal_sum_le (List.range n) _ _
              (fun k _ => by dsimp [E_k]; positivity)] at h2
            have hEk_sum : (((List.range n).map E_k).sum) ≤ 285 := by
              have hsplit_sum : ∀ m : ℕ,
                  ((List.range m).map E_k).sum =
                    2 * ((List.range m).map (fun k => (3 / 4 : ℝ) ^ (k + 1))).sum +
                    6 * ((List.range m).map (fun k =>
                      Real.exp (-((3 * Real.log 2 / 64) * ((k + 1 : ℕ) : ℝ))))).sum := by
                intro m
                induction m with
                | zero => simp
                | succ m ihm =>
                  rw [List.range_succ, List.map_append, List.sum_append,
                    List.map_append, List.sum_append, List.map_append, List.sum_append,
                    List.map_singleton, List.map_singleton, List.map_singleton,
                    List.sum_singleton, List.sum_singleton, List.sum_singleton, ihm]
                  dsimp [E_k]; ring
              rw [hsplit_sum n]
              have hg1 := list_range_geom_sum_le (r := 3 / 4) (by norm_num) (by norm_num) n
              have hg2 := far_shell_exp_geom_sum_le n
              linarith
            calc
              volume (⋃ k ∈ List.range n,
                  ⋃ R_top ∈ S_a.octaveRootsM s_ep (A_sh k),
                    ⋃ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                      (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a))
                  ≤ (V1 * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
                      ENNReal.ofReal (((List.range n).map E_k).sum) :=
                (measure_biUnion_list_le volume (List.range n) _).trans h2
              _ ≤ (V1 * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))) *
                    ENNReal.ofReal 285 :=
                mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hEk_sum)
              _ = (ENNReal.ofReal 285 * V1) *
                    ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by ring
          calc
            volume (⋃ U' ∈ S_a.intraEpochNodesM active trig, U'.toMomentTree.momentBall n)
                ≤ volume ((⋃ U' ∈ C_near, (momentBallMeasure n U'.rootMeasure \ ∅)) ∪
                    ⋃ k ∈ List.range n,
                      ⋃ R_top ∈ S_a.octaveRootsM s_ep (A_sh k),
                        ⋃ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                          (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a)) :=
              measure_mono hcover_intra
            _ ≤ volume (⋃ U' ∈ C_near, (momentBallMeasure n U'.rootMeasure \ ∅)) +
                  volume (⋃ k ∈ List.range n,
                    ⋃ R_top ∈ S_a.octaveRootsM s_ep (A_sh k),
                      ⋃ U' ∈ R_top :: R_top.singleOctaveChainAux s_ep (A_sh k),
                        (momentBallMeasure n U'.rootMeasure \ momentBallMeasure n ν_a)) :=
              measure_union_le _ _
            _ ≤ (ENNReal.ofReal 5 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) +
                  (ENNReal.ofReal 285 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) :=
              add_le_add hvol_near hvol_far
            _ = (ENNReal.ofReal 290 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
              have h5_285 : ENNReal.ofReal 5 + ENNReal.ofReal 285 = ENNReal.ofReal 290 := by
                rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
              calc
                (ENNReal.ofReal 5 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) +
                    (ENNReal.ofReal 285 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a))
                    = (ENNReal.ofReal 5 + ENNReal.ofReal 285) * V1 *
                        ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by ring
                _ = (ENNReal.ofReal 290 * V1) * ENNReal.ofReal (m_a * Real.exp (-lam * α * V_a)) := by
                  rw [h5_285]
        -- Sum over epochs via `bregman_epoch_sum_le` + `c_sharp_thmD_eq_and_bounds`:
        have hSr_mv := (BinMeasureTree.toMomentTree_spec hSr_v).2.2.2.1
        have hbreg_sum :
            (((S_r.epochNodesM active trig).map (fun S_a =>
                S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance))).sum) ≤
              9920 * S_r.toMomentTree.mass := by
          have hmap_eq :
              ((S_r.epochNodesM active trig).map (fun S_a =>
                S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance))) =
              ((S_r.epochNodesM active trig).map BinMeasureTree.toMomentTree).map
                (fun a => a.mass * Real.exp (-lam * α * a.variance)) := by
            simp only [List.map_map]; rfl
          rw [hmap_eq, BinMeasureTree.epochNodesM_map_toMomentTree]
          have hb := (bregman_epoch_sum_le (lam := lam) (α := α) (δ := δ)
            (by dsimp [lam]; positivity) (by dsimp [α]; positivity) (by dsimp [δ]; positivity)
            active trig hSr_mv
            (fun a _ _ u _ hu_act htr => by
              have hmu1 : 1 ≤ u.mass := by simpa [active] using hu_act
              have htr' : u.variance ≤ a.variance - Real.log 2 / (3 * (n : ℝ)) ∨
                  (2 * u.mass ≤ a.mass ∧
                    (1 / 6 : ℝ) * (a.mass ^ (2 / (n : ℝ)) - u.mass ^ (2 / (n : ℝ))) <
                      ‖u.barycenter - a.barycenter‖ ^ 2) := by
                simpa [trig, ε_n] using htr
              exact thmD_drop_or_far_drift_implies_bregman hn hmu1 htr')).2
          have hc_lt := c_sharp_thmD_eq_and_bounds.2.1
          have hm_pos := (BinMomentTree.mass_pos hSr_mv).le
          nlinarith
        have h1 := (measure_mono hcover_epochs).trans
          (measure_biUnion_list_le volume (S_r.epochNodesM active trig) _)
        have h2 := list_map_ennreal_sum_le (S_r.epochNodesM active trig) _
          (fun S_a => (ENNReal.ofReal 290 * V1) *
            ENNReal.ofReal (S_a.toMomentTree.mass *
              Real.exp (-lam * α * S_a.toMomentTree.variance))) hepoch_each
        have hterm_nn : ∀ S_a ∈ S_r.epochNodesM active trig,
            0 ≤ S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance) := by
          intro S_a hSa
          have hSa_Sr := (BinMeasureTree.mem_epochNodesM_mem_allSubtrees active trig S_r S_a hSa).1
          have hSa_v := (BinMeasureTree.allSubtrees_valid_and_le hSr_v hSa_Sr).1
          have hm := (BinMomentTree.mass_pos (BinMeasureTree.toMomentTree_spec hSa_v).2.2.2.1).le
          positivity
        rw [list_map_const_mul_ofReal_sum_le (S_r.epochNodesM active trig) _ _ hterm_nn] at h2
        calc
          volume (⋃ (U' ∈ S_r.allSubtrees)
              (_ : True ∧ 1 ≤ U'.toMomentTree.momentScale n),
              U'.toMomentTree.momentBall n)
              ≤ (ENNReal.ofReal 290 * V1) * ENNReal.ofReal
                  (((S_r.epochNodesM active trig).map (fun S_a =>
                    S_a.toMomentTree.mass * Real.exp (-lam * α * S_a.toMomentTree.variance))).sum) :=
            h1.trans h2
          _ ≤ (ENNReal.ofReal 290 * V1) * ENNReal.ofReal (9920 * S_r.toMomentTree.mass) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hbreg_sum)
          _ = ENNReal.ofReal 2876800 * V1 * ENNReal.ofReal S_r.toMomentTree.mass := by
            rw [ENNReal.ofReal_mul (by norm_num)]
            have h290 : ENNReal.ofReal 290 * ENNReal.ofReal 9920 = ENNReal.ofReal 2876800 := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
            calc
              (ENNReal.ofReal 290 * V1) * (ENNReal.ofReal 9920 * ENNReal.ofReal S_r.toMomentTree.mass)
                  = (ENNReal.ofReal 290 * ENNReal.ofReal 9920) * V1 *
                      ENNReal.ofReal S_r.toMomentTree.mass := by ring
              _ = ENNReal.ofReal 2876800 * V1 * ENNReal.ofReal S_r.toMomentTree.mass := by rw [h290])

open Classical in
/-- High-variance prefix bound (`n ≥ 1200`, `δ_n = 1`) under `MovingBallChainFluxHypothesis`. -/
theorem flux_high_var_bound {n : ℕ} (hn : 0 < n)
    (hFlux : MovingBallChainFluxHypothesis)
    {T_meas : BinMeasureTree (EuclideanSpace ℝ (Fin n))} (hT_valid : T_meas.Valid)
    {W : ℝ} (hW₁ : W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ)))) :
    1200 ≤ n → ∀ S_r ∈ T_meas.allSubtrees,
      1 ≤ S_r.toMomentTree.momentScale n → S_r.toMomentTree.momentScale n ≤ W →
      let stopLow : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun w =>
        @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
          (Classical.propDecidable _)
      volume (⋃ (U ∈ S_r.unstoppedNodesM stopLow)
        (_ : True ∧ 1 ≤ U.toMomentTree.momentScale n),
        U.toMomentTree.momentBall n) ≤
      ENNReal.ofReal 1 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal S_r.toMomentTree.mass := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact (by
        -- High-variance prefix bound (`n ≥ 1200`, `δ_n = 1`):
        intro hlarge S_r hSrT _ hr_high
        obtain ⟨hSr_v, _⟩ := BinMeasureTree.allSubtrees_valid_and_le hT_valid hSrT
        obtain ⟨_, _, _, hsr_mv, _, _, _⟩ := BinMeasureTree.toMomentTree_spec hSr_v
        obtain ⟨_, hwin_lt_1, hn_lt_super⟩ := high_variance_window_bounds hlarge
        have hW_le_super : W ≤ Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ)) :=
          hW₁.trans (max_eq_right hn_lt_super.le).le
        let m_r := S_r.toMomentTree.mass
        have hmr_pos := BinMomentTree.mass_pos hsr_mv
        have hmr_le_exp : m_r ≤ Real.exp (Real.exp ((n : ℝ) / 128)) := by
          have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hmr_pos.le _) (hr_high.trans hW_le_super) n
          rwa [← Real.rpow_natCast, ← Real.rpow_mul hmr_pos.le,
            one_div_mul_cancel hn_pos.ne', Real.rpow_one, ← Real.exp_nat_mul,
            mul_div_cancel₀ _ hn_pos.ne'] at h1
        let B_max : ℕ := Nat.floor (Real.exp ((n : ℝ) / 128) / Real.log 2) + 1
        have hB_pos : 1 ≤ B_max := Nat.succ_pos _
        have hB_le : (B_max : ℝ) ≤ Real.exp ((n : ℝ) / 128) / Real.log 2 + 1 := by
          dsimp [B_max]; rw [Nat.cast_add, Nat.cast_one]
          linarith [Nat.floor_le (by positivity : 0 ≤ Real.exp ((n : ℝ) / 128) / Real.log 2)]
        have h2B_lt_1 : (2 : ℝ) ^ (-(B_max : ℝ)) * m_r < 1 := by
          have hgt_floor : Real.exp ((n : ℝ) / 128) / Real.log 2 < (B_max : ℝ) := by
            dsimp [B_max]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
          have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hexp_lt : Real.exp ((n : ℝ) / 128) < Real.log 2 * (B_max : ℝ) := by
            have := (div_lt_iff₀ hlog_pos).mp hgt_floor; linarith
          have h2B_gt : m_r < (2 : ℝ) ^ (B_max : ℝ) := by
            rw [Real.rpow_def_of_pos zero_lt_two]
            exact hmr_le_exp.trans_lt (Real.exp_lt_exp.mpr hexp_lt)
          rw [Real.rpow_neg zero_le_two, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos zero_lt_two _),
            mul_one]
          exact h2B_gt
        -- Combine `stopLow` and inactivity `< 1` into a single stop rule `stopHi` so active high-var
        -- nodes in `S_r.unstoppedNodesM stopLow` lie in `S_r.unstoppedNodesM stopHi`:
        let stopLow : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun w =>
          @decide (1 ≤ w.momentScale n ∧ w.variance ≤ (w.mass ^ (2 / (n : ℝ))) / 16)
            (Classical.propDecidable _)
        let stopHi : BinMomentTree (EuclideanSpace ℝ (Fin n)) → Bool := fun w =>
          stopLow w || @decide (w.momentScale n < 1) (Classical.propDecidable _)
        have hun_sub_hi : ∀ U ∈ S_r.unstoppedNodesM stopLow,
            1 ≤ U.toMomentTree.momentScale n → U ∈ S_r.unstoppedNodesM stopHi := by
          have haux : ∀ (S : BinMeasureTree (EuclideanSpace ℝ (Fin n))), S.Valid →
              ∀ U ∈ S.unstoppedNodesM stopLow,
                1 ≤ U.toMomentTree.momentScale n → U ∈ S.unstoppedNodesM stopHi := by
            intro S hSv
            induction S with
            | leaf ν =>
              intro U hU hU1
              dsimp [BinMeasureTree.unstoppedNodesM] at hU ⊢
              split_ifs at hU with hs
              · exact False.elim (List.not_mem_nil hU)
              · simp only [List.mem_singleton] at hU; subst hU
                have hs_f : stopLow ((BinMeasureTree.leaf ν).toMomentTree) = false :=
                  Bool.eq_false_iff.mpr hs
                have hhi_f : stopHi ((BinMeasureTree.leaf ν).toMomentTree) = false := by
                  simp [stopHi, hs_f, not_lt.mpr hU1]
                simp [hhi_f]
            | node L R ihL ihR =>
              intro U hU hU1
              have hS_mv := (BinMeasureTree.toMomentTree_spec hSv).2.2.2.1
              have hU_sub := (BinMeasureTree.mem_unstoppedNodesM_mem_allSubtrees stopLow _ hU).1
              have hU_v := (BinMeasureTree.allSubtrees_valid_and_le hSv hU_sub).1
              have hU_mv := (BinMeasureTree.toMomentTree_spec hU_v).2.2.2.1
              have hS1 : 1 ≤ (BinMeasureTree.node L R).toMomentTree.momentScale n := by
                have hmem : U.toMomentTree ∈ (BinMeasureTree.node L R).toMomentTree.allNodes := by
                  rw [BinMeasureTree.allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hU_sub
                exact hU1.trans (Real.rpow_le_rpow (BinMomentTree.mass_pos hU_mv).le
                  (BinMomentTree.allNodes_mass_le hS_mv _ hmem) (by positivity))
              dsimp [BinMeasureTree.unstoppedNodesM] at hU ⊢
              split_ifs at hU with hs
              · exact False.elim (List.not_mem_nil hU)
              · have hs_f : stopLow (BinMomentTree.node L.toMomentTree R.toMomentTree) = false :=
                  Bool.eq_false_iff.mpr hs
                have hhi_f : stopHi (BinMomentTree.node L.toMomentTree R.toMomentTree) = false := by
                  have hS1' : ¬((BinMomentTree.node L.toMomentTree R.toMomentTree).momentScale n < 1) :=
                    not_lt.mpr hS1
                  simp [stopHi, hs_f, hS1']
                simp only [hhi_f, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append] at hU ⊢
                rcases hU with rfl | hL | hR
                · left; rfl
                · right; left; exact ihL hSv.1 U hL hU1
                · right; right; exact ihR hSv.2 U hR hU1
          exact haux S_r hSr_v
        have hhi_props : ∀ U ∈ S_r.unstoppedNodesM stopHi,
            U.Valid ∧ 1 ≤ U.toMomentTree.mass ∧ U.toMomentTree.mass ≤ m_r ∧
            (U.toMomentTree.mass ^ (2 / (n : ℝ))) / 16 < U.toMomentTree.variance := by
          intro U hU
          obtain ⟨hU_sub, hs_f⟩ := BinMeasureTree.mem_unstoppedNodesM_mem_allSubtrees stopHi S_r hU
          have hU_v := (BinMeasureTree.allSubtrees_valid_and_le hSr_v hU_sub).1
          have hU_mv := (BinMeasureTree.toMomentTree_spec hU_v).2.2.2.1
          have hmu_pos := BinMomentTree.mass_pos hU_mv
          simp only [stopHi, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hs_f
          have hU1 := hs_f.2
          have hm1 : 1 ≤ U.toMomentTree.mass := by
            have hpow := pow_le_pow_left₀ zero_le_one hU1 n
            unfold BinMomentTree.momentScale at hpow
            rwa [one_pow, ← Real.rpow_natCast,
              ← Real.rpow_mul hmu_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one] at hpow
          have hm_le : U.toMomentTree.mass ≤ m_r := by
            have hmem : U.toMomentTree ∈ S_r.toMomentTree.allNodes := by
              rw [BinMeasureTree.allNodes_toMomentTree_eq_map]; exact List.mem_map_of_mem hU_sub
            exact BinMomentTree.allNodes_mass_le hsr_mv _ hmem
          have hlow_f := hs_f.1
          simp only [stopLow, decide_eq_false_iff_not, not_and, not_le] at hlow_f
          exact ⟨hU_v, hm1, hm_le, hlow_f hU1⟩
        let A_oct (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℝ)) * m_r
        have hcover_hi :
            (⋃ (U ∈ S_r.unstoppedNodesM stopLow)
              (_ : True ∧ 1 ≤ U.toMomentTree.momentScale n),
              U.toMomentTree.momentBall n) ⊆
            ⋃ k ∈ List.range B_max,
              ⋃ R_top ∈ S_r.octaveRootsM stopHi (A_oct k),
                ⋃ U ∈ R_top :: R_top.singleOctaveChainAux stopHi (A_oct k),
                  (momentBallMeasure n U.rootMeasure \ ∅) := by
          intro x hx
          simp only [mem_iUnion, sdiff_empty] at hx ⊢
          rcases hx with ⟨U, hUlow, ⟨_, hU1⟩, hxU⟩
          have hUhi := hun_sub_hi U hUlow hU1
          obtain ⟨hU_v, hm1, hm_le, _⟩ := hhi_props U hUhi
          rw [(BinMeasureTree.momentBall_toMomentTree_eq hU_v).1] at hxU
          rcases dyadic_shell_cover hB_pos hmr_pos (h2B_lt_1.trans_le hm1) hm_le with
            htop | ⟨k, hk_sub, hk0, hk1⟩
          · have hA0 : A_oct 0 = m_r := by simp [A_oct]
            obtain ⟨R_top, hR, hUR⟩ :=
              (BinMeasureTree.octaveRootsM_spec stopHi (A_oct 0) hSr_v).2.1 U hUhi
                (by rw [hA0]; exact htop.1) (by rw [hA0]; exact htop.2)
            exact ⟨0, List.mem_range.mpr hB_pos, R_top, hR, U, hUR, hxU⟩
          · have hk1_lt : k + 1 ∈ List.range B_max := by rw [List.mem_range] at hk_sub ⊢; omega
            have hdiv2 : A_oct (k + 1) / 2 = (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ))) * m_r := by
              dsimp [A_oct]
              have : (-(((k + 2 : ℕ) : ℝ))) = (-(((k + 1 : ℕ) : ℝ))) + (-1 : ℝ) := by
                push_cast; ring
              have h2inv : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
                rw [Real.rpow_neg zero_le_two, Real.rpow_one]; ring
              rw [this, Real.rpow_add zero_lt_two, h2inv]
              ring
            obtain ⟨R_top, hR, hUR⟩ :=
              (BinMeasureTree.octaveRootsM_spec stopHi (A_oct (k + 1)) hSr_v).2.1 U hUhi
                (by rwa [hdiv2]) hk1
            exact ⟨k + 1, hk1_lt, R_top, hR, U, hUR, hxU⟩
        let V1 := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        have hk_oct_bound : ∀ k ∈ List.range B_max,
            volume (⋃ R_top ∈ S_r.octaveRootsM stopHi (A_oct k),
              ⋃ U ∈ R_top :: R_top.singleOctaveChainAux stopHi (A_oct k),
                (momentBallMeasure n U.rootMeasure \ ∅)) ≤
            V1 * ENNReal.ofReal (((n : ℝ) + 1) * Real.exp (-((n : ℝ) - 2) / 64) * m_r) := by
          intro k _
          obtain ⟨hR_mem_spec, _, hR_sum_le⟩ :=
            BinMeasureTree.octaveRootsM_spec stopHi (A_oct k) hSr_v
          let e_hi := Real.exp (-((n : ℝ) - 2) / 64)
          have hR_each : ∀ R_top ∈ S_r.octaveRootsM stopHi (A_oct k),
              volume (⋃ U ∈ R_top :: R_top.singleOctaveChainAux stopHi (A_oct k),
                (momentBallMeasure n U.rootMeasure \ ∅)) ≤
              (V1 * ENNReal.ofReal (((n : ℝ) + 1) * e_hi)) *
                ENNReal.ofReal R_top.toMomentTree.mass := by
            intro R_top hR_top
            obtain ⟨hR_un, hR_low, hR_high⟩ := hR_mem_spec R_top hR_top
            have hR_v := (hhi_props R_top hR_un).1
            have hs_R := (BinMeasureTree.mem_unstoppedNodesM_mem_allSubtrees stopHi S_r hR_un).2
            have hch_R := BinMeasureTree.singleOctaveChainAux_spec stopHi hR_v hs_R hR_low hR_high
            have hChain_in_Sr : ∀ U ∈ R_top :: R_top.singleOctaveChainAux stopHi (A_oct k),
                U ∈ S_r.unstoppedNodesM stopHi ∧
                A_oct k / 2 < U.toMomentTree.mass ∧ U.toMomentTree.mass ≤ A_oct k := by
              intro U hU
              obtain ⟨hun_R, hlo, hhi⟩ := hch_R.1 U hU
              exact ⟨BinMeasureTree.unstoppedNodesM_trans stopHi hR_un hun_R, hlo, hhi⟩
            have htel_R := chain_momentBall_sdiff_union_le (n := n) ∅
              (B_init := e_hi) (B_flux := (n : ℝ) * e_hi)
              (by dsimp [e_hi]; positivity) (by dsimp [e_hi]; positivity)
              R_top (R_top.singleOctaveChainAux stopHi (A_oct k))
              (fun U hU => (hhi_props U (hChain_in_Sr U hU).1).1)
              hch_R.2.1
              (fun U hU => by
                rw [sdiff_empty]
                obtain ⟨hU_v, _, _, hV_gt⟩ := hhi_props U (hChain_in_Sr U hU).1
                obtain ⟨_, _, _, hu_mv, _, _, _⟩ :=
                  BinMeasureTree.toMomentTree_spec hU_v
                have hmu_pos := BinMomentTree.mass_pos hu_mv
                rw [← (BinMeasureTree.momentBall_toMomentTree_eq hU_v).1, mul_comm e_hi]
                unfold BinMomentTree.momentBall BinMomentTree.momentRadius
                rw [volume_ball_eq_V1_mul_pow hn _ (Real.sqrt_nonneg _)]
                exact mul_le_mul' le_rfl
                  (ENNReal.ofReal_le_ofReal
                    (high_var_single_ball_radius_pow_le (by omega : 2 ≤ n) hmu_pos hV_gt)))
              (fun U₁ h1 U₂ h2 hle_meas hlt_m => by
                rw [union_empty]
                obtain ⟨hun₁, _, hhi₁⟩ := hChain_in_Sr U₁ h1
                obtain ⟨hun₂, hlo₂, _⟩ := hChain_in_Sr U₂ h2
                obtain ⟨hU₁_v, _, _, _⟩ := hhi_props U₁ hun₁
                obtain ⟨hU₂_v, _, _, hV₂_gt⟩ := hhi_props U₂ hun₂
                obtain ⟨hfin₁, hne₁, h₂₁, _, hm₁_eq, _, hV₁_eq⟩ :=
                  BinMeasureTree.toMomentTree_spec hU₁_v
                obtain ⟨hfin₂, hne₂, h₂₂, _, hm₂_eq, _, hV₂_eq⟩ :=
                  BinMeasureTree.toMomentTree_spec hU₂_v
                have : IsFiniteMeasure U₁.rootMeasure := hfin₁
                have : IsFiniteMeasure U₂.rootMeasure := hfin₂
                have hm1_le_2m2 : U₁.toMomentTree.mass ≤ 2 * U₂.toMomentTree.mass := by linarith
                rw [hm₁_eq, hm₂_eq] at hlt_m ⊢
                refine hFlux.1 n (by omega) U₂.rootMeasure U₁.rootMeasure hne₂ hne₁ hle_meas
                  h₂₂ h₂₁ hlt_m ((n : ℝ) * e_hi) (by dsimp [e_hi]; positivity) ?_
                intro s hs
                dsimp only
                intro hVs_lt
                have hmom := interpMeasure_moments U₂.rootMeasure U₁.rootMeasure
                  hne₂ hne₁ h₂₂ h₂₁ hlt_m hs 0
                have hm₂_pos : 0 < U₂.toMomentTree.mass := by rw [hm₂_eq]; exact measure_univ_toReal_pos hne₂
                have hs_pos : 0 < s := lt_of_lt_of_le (by rwa [← hm₂_eq]) hs.1
                have hs_rp : 0 < s ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hs_pos _
                have hs_le_2m2 : s ≤ 2 * U₂.toMomentTree.mass :=
                  hs.2.trans (by rwa [← hm₁_eq])
                have h2_2n_le_2 : (2 : ℝ) ^ (2 / (n : ℝ)) ≤ 2 := by
                  calc
                    (2 : ℝ) ^ (2 / (n : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le one_le_two
                        ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 2 ≤ n)))
                    _ = 2 := Real.rpow_one 2
                have hs_rp_le : s ^ (2 / (n : ℝ)) ≤ 2 * U₂.toMomentTree.mass ^ (2 / (n : ℝ)) := by
                  calc
                    s ^ (2 / (n : ℝ)) ≤ (2 * U₂.toMomentTree.mass) ^ (2 / (n : ℝ)) :=
                      Real.rpow_le_rpow hs_pos.le hs_le_2m2 (by positivity)
                    _ = (2 : ℝ) ^ (2 / (n : ℝ)) * U₂.toMomentTree.mass ^ (2 / (n : ℝ)) :=
                      Real.mul_rpow zero_le_two hm₂_pos.le
                    _ ≤ 2 * U₂.toMomentTree.mass ^ (2 / (n : ℝ)) :=
                      mul_le_mul_of_nonneg_right h2_2n_le_2 (Real.rpow_nonneg hm₂_pos.le _)
                have hVs_lb : (U₂.toMomentTree.mass ^ (2 / (n : ℝ))) / 16 ≤
                    s⁻¹ * ∫ y, ‖y - (s⁻¹ • ∫ z, z ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s)‖ ^ 2
                      ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s := by
                  have hmin_ge : (U₂.toMomentTree.mass ^ (2 / (n : ℝ))) / 16 ≤
                      min U₂.toMomentTree.variance U₁.toMomentTree.variance := by
                    refine le_min hV₂_gt.le ?_
                    have hrp_le : U₂.toMomentTree.mass ^ (2 / (n : ℝ)) ≤
                        U₁.toMomentTree.mass ^ (2 / (n : ℝ)) :=
                      Real.rpow_le_rpow hm₂_pos.le (by rw [hm₂_eq, hm₁_eq]; exact hlt_m.le) (by positivity)
                    linarith
                  rw [hV₂_eq, hV₁_eq] at hmin_ge
                  exact hmin_ge.trans hmom.2.1
                let z_s := (s⁻¹ * ∫ y, ‖y - (s⁻¹ • ∫ z, z ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s)‖ ^ 2
                  ∂interpMeasure U₂.rootMeasure U₁.rootMeasure s) / s ^ (2 / (n : ℝ))
                have hz_ge : (1 / 32 : ℝ) ≤ z_s := by
                  dsimp [z_s]; rw [le_div_iff₀ hs_rp]; linarith
                exact (phaseA_high_var_F_n_bound (by omega : 2 ≤ n) hz_ge
                  ((div_lt_one hs_rp).mpr hVs_lt)).1)
            calc
              volume (⋃ U ∈ R_top :: R_top.singleOctaveChainAux stopHi (A_oct k),
                  (momentBallMeasure n U.rootMeasure \ ∅))
                  ≤ V1 * ENNReal.ofReal ((e_hi + (n : ℝ) * e_hi) * R_top.toMomentTree.mass) := htel_R
              _ = (V1 * ENNReal.ofReal (((n : ℝ) + 1) * e_hi)) *
                    ENNReal.ofReal R_top.toMomentTree.mass := by
                have heq : (e_hi + (n : ℝ) * e_hi) * R_top.toMomentTree.mass =
                    (((n : ℝ) + 1) * e_hi) * R_top.toMomentTree.mass := by ring
                rw [heq, ENNReal.ofReal_mul (by dsimp [e_hi]; positivity), ← mul_assoc]
          have h2 := list_map_ennreal_sum_le (S_r.octaveRootsM stopHi (A_oct k)) _
            (fun R_top => (V1 * ENNReal.ofReal (((n : ℝ) + 1) * e_hi)) *
              ENNReal.ofReal R_top.toMomentTree.mass) hR_each
          have hR_nn : ∀ R_top ∈ S_r.octaveRootsM stopHi (A_oct k),
              0 ≤ R_top.toMomentTree.mass :=
            fun R_top hR =>
              (BinMomentTree.mass_pos
                (BinMeasureTree.toMomentTree_spec
                  (hhi_props R_top (hR_mem_spec R_top hR).1).1).2.2.2.1).le
          rw [list_map_const_mul_ofReal_sum_le _ _ _ hR_nn] at h2
          calc
            volume (⋃ R_top ∈ S_r.octaveRootsM stopHi (A_oct k),
                ⋃ U ∈ R_top :: R_top.singleOctaveChainAux stopHi (A_oct k),
                  (momentBallMeasure n U.rootMeasure \ ∅))
                ≤ (V1 * ENNReal.ofReal (((n : ℝ) + 1) * e_hi)) *
                    ENNReal.ofReal (((S_r.octaveRootsM stopHi (A_oct k)).map
                      (fun R_top => R_top.toMomentTree.mass)).sum) :=
              (measure_biUnion_list_le volume (S_r.octaveRootsM stopHi (A_oct k)) _).trans h2
            _ ≤ (V1 * ENNReal.ofReal (((n : ℝ) + 1) * e_hi)) * ENNReal.ofReal m_r :=
              mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hR_sum_le)
            _ = V1 * ENNReal.ofReal (((n : ℝ) + 1) * e_hi * m_r) := by
              rw [mul_assoc, ← ENNReal.ofReal_mul (by dsimp [e_hi]; positivity)]
        have h1 := (measure_mono hcover_hi).trans
          (measure_biUnion_list_le volume (List.range B_max) _)
        have h2 := list_map_ennreal_sum_le (List.range B_max) _
          (fun _ => V1 * ENNReal.ofReal (((n : ℝ) + 1) * Real.exp (-((n : ℝ) - 2) / 64) * m_r))
          hk_oct_bound
        rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul] at h2
        have hB_cast : ((B_max : ℕ) : ℝ≥0∞) = ENNReal.ofReal (B_max : ℝ) := by simp
        have hprod_le_mr : (B_max : ℝ) * (((n : ℝ) + 1) * Real.exp (-((n : ℝ) - 2) / 64) * m_r) ≤
            m_r := by
          have hstep : (B_max : ℝ) * ((n : ℝ) + 1) * Real.exp (-((n : ℝ) - 2) / 64) ≤
              ((Real.exp ((n : ℝ) / 128) / Real.log 2) + 1) * ((n : ℝ) + 1) *
                Real.exp (-((n : ℝ) - 2) / 64) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hB_le (by positivity)) (Real.exp_pos _).le
          have hlt1 := hstep.trans_lt hwin_lt_1
          nlinarith
        calc
          volume (⋃ (U ∈ S_r.unstoppedNodesM stopLow)
              (_ : True ∧ 1 ≤ U.toMomentTree.momentScale n),
              U.toMomentTree.momentBall n)
              ≤ ((B_max : ℕ) : ℝ≥0∞) *
                  (V1 * ENNReal.ofReal (((n : ℝ) + 1) * Real.exp (-((n : ℝ) - 2) / 64) * m_r)) :=
            h1.trans h2
          _ = V1 * ENNReal.ofReal
                ((B_max : ℝ) * (((n : ℝ) + 1) * Real.exp (-((n : ℝ) - 2) / 64) * m_r)) := by
            rw [hB_cast, ← mul_left_comm V1, ← ENNReal.ofReal_mul (Nat.cast_nonneg B_max)]
          _ ≤ ENNReal.ofReal 1 * V1 * ENNReal.ofReal m_r := by
            rw [ENNReal.ofReal_one, one_mul]
            exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hprod_le_mr))

open Classical in
/-- **Explicit `57536000` Conditional Windowed Tree Bound:**
`MovingBallChainFluxHypothesis` implies the full unseparated windowed laminar moment-ball tree
inequality across all `n ≥ 1` with explicit dimension-free constant `57536000` (`= 20 * 290 * 9920`;
for `1 ≤ n ≤ 5`, proved unconditionally via `fixed_dim_momentBall_finset_le` with
`(4 / 3) * 6 ^ n ≤ 10368 ≤ 57536000`). -/
theorem movingBallChainFlux_windowed_tree_bound_57536000
    (hFlux : MovingBallChainFluxHypothesis) :
    ∀ (n : ℕ), 0 < n →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ],
    ∀ (R_min W : ℝ), 0 < R_min →
      1 ≤ W → W ≤ max (n : ℝ) (Real.exp (Real.exp ((n : ℝ) / 128) / (n : ℝ))) →
    ∀ (𝒯 : Set (Measure (EuclideanSpace ℝ (Fin n)))),
      (∀ ν ∈ 𝒯, ν ≠ 0 ∧ ν ≤ μ) →
      (∀ ν₁ ∈ 𝒯, ∀ ν₂ ∈ 𝒯, ¬(ν₁ ≤ ν₂) → ¬(ν₂ ≤ ν₁) → ν₁.MutuallySingular ν₂) →
      volume (⋃ (ν ∈ 𝒯)
        (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
             (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
        (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
        let m : ℝ := (ν univ).toReal
        let c : EuclideanSpace ℝ (Fin n) := m⁻¹ • ∫ y, y ∂ν
        let V : ℝ := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
        Metric.ball c (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V))))
      ≤ ENNReal.ofReal 57536000 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μ univ := by
  intro n hn μ _ R_min W hR hW₀ hW₁ 𝒯 h𝒯_sub h𝒯_lam
  have hgoal_eq :
      (⋃ (ν ∈ 𝒯)
        (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
             (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
        (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
        let m : ℝ := (ν univ).toReal
        let c : EuclideanSpace ℝ (Fin n) := m⁻¹ • ∫ y, y ∂ν
        let V : ℝ := m⁻¹ * ∫ y, ‖y - c‖ ^ 2 ∂ν
        Metric.ball c (Real.sqrt (max 0 (m ^ (2 / (n : ℝ)) - V)))) =
      ⋃ (ν ∈ 𝒯)
        (_ : R_min ≤ (ν univ).toReal ^ (1 / (n : ℝ)) ∧
             (ν univ).toReal ^ (1 / (n : ℝ)) ≤ W * R_min)
        (_ : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) ν),
        momentBallMeasure n ν := rfl
  rw [hgoal_eq]
  refine windowed_laminar_reduction_to_unit_roots hn (by norm_num) (fun _ => True)
    (by intros; trivial) (by intros; trivial) ?_ μ hR hW₀ hW₁ 𝒯 trivial h𝒯_sub h𝒯_lam
  clear hgoal_eq h𝒯_sub h𝒯_lam 𝒯 R_min hR W hW₀ hW₁
  intro W hW₀ hW₁ r hfin_r hr_ne hr1 hrW hr₂ 𝒲 _ _ h𝒲_props h𝒲_lam
  have : IsFiniteMeasure r := hfin_r
  rcases lt_or_ge n 6 with hn_low | hn_ge6
  · have h6n_le : (4 / 3 : ℝ) * (6 : ℝ) ^ n ≤ 57536000 := by
      have hp : (6 : ℝ) ^ n ≤ (6 : ℝ) ^ 5 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hp ⊢; linarith
    have hvit := fixed_dim_momentBall_finset_le hn r 𝒲
      (fun ν hν =>
        let h := h𝒲_props ν hν
        ⟨h.1, h.2.1, h.2.2.2.2⟩)
    exact hvit.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal h6n_le) le_rfl) le_rfl)
  · obtain ⟨T_meas, hT_valid, hT_root, hT_mem⟩ := BinMeasureTree.binarize_laminar_finset r hr_ne hr₂ 𝒲
      (fun ν hν => ⟨(h𝒲_props ν hν).1, (h𝒲_props ν hν).2.1⟩) h𝒲_lam
    have hT_low : 1 ≤ T_meas.toMomentTree.momentScale n := by
      rw [(BinMeasureTree.momentBall_toMomentTree_eq hT_valid).2, hT_root]; exact hr1
    have hT_high : T_meas.toMomentTree.momentScale n ≤ W := by
      rw [(BinMeasureTree.momentBall_toMomentTree_eq hT_valid).2, hT_root]; exact hrW
    have hcover_W :
        (⋃ ν ∈ 𝒲, momentBallMeasure n ν) ⊆
          ⋃ (U ∈ T_meas.allSubtrees)
            (_ : True ∧ 1 ≤ U.toMomentTree.momentScale n ∧ U.toMomentTree.momentScale n ≤ W),
            U.toMomentTree.momentBall n := by
      intro x hx
      simp only [mem_iUnion] at hx ⊢
      rcases hx with ⟨ν, hνW, hxν⟩
      have hν_node := hT_mem ν hνW
      rw [BinMeasureTree.nodeMeasures_eq_map_allSubtrees] at hν_node
      rcases List.mem_map.mp hν_node with ⟨U, hUT, hU_rm⟩
      have hU_v := (BinMeasureTree.allSubtrees_valid_and_le hT_valid hUT).1
      obtain ⟨hmb_eq, hsc_eq⟩ := BinMeasureTree.momentBall_toMomentTree_eq hU_v
      obtain ⟨_, _, hν1, hνW_hi, _⟩ := h𝒲_props ν hνW
      refine ⟨U, hUT, ⟨trivial, ?_, ?_⟩, ?_⟩
      · rw [hsc_eq, hU_rm]; exact hν1
      · rw [hsc_eq, hU_rm]; exact hνW_hi
      · rw [hmb_eq, hU_rm]; exact hxν
    have htree_bound := marked_two_phase_tree_induction hn hT_valid (fun _ => True)
      hW₀ hW₁ hT_low hT_high (C_block := 2876800) (δ_n := 1) (by norm_num) zero_le_one le_rfl
      (flux_single_block_bound hn_ge6 hFlux hT_valid)
      (flux_high_var_bound hn hFlux hT_valid hW₁)
    have hm_root_eq : ENNReal.ofReal T_meas.toMomentTree.mass = r univ := by
      rw [(BinMeasureTree.toMomentTree_spec hT_valid).2.2.2.2.1, hT_root,
        ENNReal.ofReal_toReal (measure_ne_top r univ)]
    have h20 : (20 : ℝ) * 2876800 = 57536000 := by norm_num
    rw [h20, hm_root_eq] at htree_bound
    exact (measure_mono hcover_W).trans htree_bound

/-- **Conditional Full Windowed Tree Reduction:**
`MovingBallChainFluxHypothesis` implies `UnconditionalWindowedTreeLemma` (existential `C_win > 0`
form, witnessed by `C_win = 57536000`). -/
theorem movingBallChainFlux_implies_unconditionalWindowedTreeLemma
    (hFlux : MovingBallChainFluxHypothesis) :
    UnconditionalWindowedTreeLemma :=
  ⟨57536000, by norm_num, movingBallChainFlux_windowed_tree_bound_57536000 hFlux⟩

end OctaveSeparatedAndHeadlineTreeLemma

end EuclideanMaximal

