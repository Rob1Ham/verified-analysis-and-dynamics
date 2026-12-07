/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Moment-Ball Identities, Flag-Complex Nerve Theorem, Minty–Brenier Ray Contraction, and Star-Cones

This file formalizes four unconditional geometric and convex-analytic pillars of the
quadratic-cap / Aurenhammer power-diagram theory for the Stein–Strömberg centered maximal problem
in standard Mathlib4 types (`Real`, `MeasureTheory`, `InnerProductSpace`, `EuclideanSpace`,
`Finset`, `Set`):

1. **Moment-Ball / Aurenhammer Parallel-Axis Identities:**
   Both the general Bochner-integral / finite-positive-measure and probability-measure identities
   and the finite-sum weighted identities equating the variance-penalized Laguerre power value
   `‖x - c_i‖² - (s_i² - σ_i²)` (and `‖x - c_i‖² - r_i²` when `σ_i² ≤ s_i²` with
   `r_i = √(s_i² - σ_i²)`) to `(1 / m_i) ∫ ‖x - p‖² dν_i - s_i²`.
2. **Karamata Power Uncrossing, Arbitrary-Weight Ball-Cut Exclusion, and the Flag Nerve Theorem:**
   Strict 2-point Karamata majorization for `t ↦ t^{1 + 2/n}`, arbitrary-weight inner support and
   outer exclusion bounds (`‖x - p‖² < (1 + 2/n) R_S² + K_λ < ‖x - q‖²`), and empty intersection
   `F_{S₁} ∩ F_{S₂} = ∅` of incomparable unified Laguerre cells, active truncated cells, and outer
   spherical caps in `EuclideanSpace ℝ (Fin n)`.
3. **Coupled Minty–Brenier Ray-Contraction Inclusion `T_θ(U_q) ⊆ U_q` on `[0, 2]`:**
   Both single-ball / transport-map inclusion `(1 - θ) • x + θ • c_i ∈ U` for all `θ ∈ [0, 2]`
   (open and closed Euclidean balls) and multi-cell subdifferential convex-combination inclusion
   across Laguerre walls, ridges, and vertices, together with `(1 - θ)`-strong monotonicity and
   injectivity on `[0, 1)`.
4. **Universal Outer-Cap Star-Cone Disjointness `K_i ∩ K_j = ∅` and Ball-Union Inclusion:**
   Strict pairwise disjointness `Disjoint (K i) (K j)` (`i ≠ j`) and containment `⋃ i ∈ I, K_i ⊆ U`
   for exposed outer-cap radial cones `K_i = {c_i + s • (x - c_i): x ∈ F_i, s ∈ (0, 1)}` of any
   union of open Euclidean balls, even when `c_i` lies outside its own Laguerre cell, together with
   lexicographically tie-broken outer-boundary star-cones covering `frontier U`.

## Literature Credits
* E. M. Stein and J.-O. Strömberg, *Arkiv för Matematik* **21** (1983), no. 2, 259–269
  (Theorem 3, p. 264).
* F. Aurenhammer, *Discrete & Computational Geometry* **5** (1990), no. 3, 243–254 (Theorem 1,
  p. 245); B. Csikós, *Discrete & Computational Geometry* **20** (1998), no. 4, 449–461 (p. 454);
  F. Chazal, D. Cohen-Steiner, and Q. Mérigot, *Foundations of Computational Mathematics* **11**
  (2011), no. 6, 733–751 (Proposition 3.3, pp. 740–741).
-/
import EuclideanMaximal.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set MeasureTheory Real
open scoped ENNReal InnerProductSpace BigOperators

namespace EuclideanMaximal

/-! ## 1. Moment-Ball / Aurenhammer Power-Diagram Parallel-Axis Identities -/

section ParallelAxis

/-- Pointwise inner-product expansion `‖x - p‖² = ‖x - c‖² - 2⟪x - c, p - c⟫ + ‖p - c‖²`
around any reference point `c` in a real inner product space. -/
theorem norm_sub_sq_decomp {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x c p : E) :
    ‖x - p‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, p - c⟫_ℝ + ‖p - c‖ ^ 2 := by
  have h : x - p = (x - c) - (p - c) := by abel
  rw [h, @norm_sub_sq_real E _ _ (x - c) (p - c)]

/-- Finite-sum weighted parallel-axis identity on any real inner product space:
`∑ i ∈ S, w_i ‖x - p_i‖² = m (‖x - c‖² + σ²)` when `m = ∑ i ∈ S, w_i ≠ 0`,
`c = (1 / m) • ∑ i ∈ S, w_i • p_i`, and `σ² = (1 / m) * ∑ i ∈ S, w_i ‖p_i - c‖²`. -/
theorem weighted_sum_parallel_axis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (p : ι → E)
    (hm : (∑ i ∈ S, w i) ≠ 0) (x : E) :
    let m : ℝ := ∑ i ∈ S, w i
    let c : E := (1 / m) • ∑ i ∈ S, w i • p i
    let σSq : ℝ := (1 / m) * ∑ i ∈ S, w i * ‖p i - c‖ ^ 2
    ∑ i ∈ S, w i * ‖x - p i‖ ^ 2 = m * (‖x - c‖ ^ 2 + σSq) := by
  intro m c σSq
  have hcenter : ∑ i ∈ S, w i • (p i - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hmc : m • c = ∑ i ∈ S, w i • p i := by
      dsimp [c]
      rw [smul_smul, mul_one_div_cancel hm, one_smul]
    rw [show (∑ i ∈ S, w i) = m from rfl, hmc, sub_self]
  have hinner : ∑ i ∈ S, w i * ⟪x - c, p i - c⟫_ℝ = 0 := by
    have h1 : ∀ i ∈ S, w i * ⟪x - c, p i - c⟫_ℝ = ⟪x - c, w i • (p i - c)⟫_ℝ := by
      intro i _
      rw [real_inner_smul_right]
    rw [Finset.sum_congr rfl h1, ← inner_sum, hcenter, inner_zero_right]
  have hstep : ∀ i ∈ S,
      w i * ‖x - p i‖ ^ 2 =
        w i * ‖x - c‖ ^ 2 - 2 * (w i * ⟪x - c, p i - c⟫_ℝ) + w i * ‖p i - c‖ ^ 2 := by
    intro i _
    rw [norm_sub_sq_decomp x c (p i)]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hinner]
  dsimp [m, σSq]
  field_simp [hm]
  ring

/-- Finite-sum weighted moment-ball / Aurenhammer power identity in weight form (`w = s² - σ²`,
no square root needed):
`‖x - c‖² - (s² - σ²) = (1 / m) * (∑ i ∈ S, w_i ‖x - p_i‖²) - s²`. -/
theorem weighted_sum_moment_ball_power_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (p : ι → E)
    (hm : (∑ i ∈ S, w i) ≠ 0) (s : ℝ) (x : E) :
    let m : ℝ := ∑ i ∈ S, w i
    let c : E := (1 / m) • ∑ i ∈ S, w i • p i
    let σSq : ℝ := (1 / m) * ∑ i ∈ S, w i * ‖p i - c‖ ^ 2
    ‖x - c‖ ^ 2 - (s ^ 2 - σSq) = (1 / m) * (∑ i ∈ S, w i * ‖x - p i‖ ^ 2) - s ^ 2 := by
  intro m c σSq
  have hm' : m ≠ 0 := hm
  have hpa := weighted_sum_parallel_axis S w p hm x
  dsimp only at hpa
  rw [show (∑ i ∈ S, w i * ‖x - p i‖ ^ 2) = m * (‖x - c‖ ^ 2 + σSq) from hpa,
    one_div, inv_mul_cancel_left₀ hm']
  ring

/-- Finite-sum weighted moment-ball power identity directly on `Finset (EuclideanSpace ℝ (Fin n))`
(weight form `w = s² - σ²`, no square root needed):
`‖x - c‖² - (s² - σ²) = (1 / m) * (∑ p ∈ S, w_p ‖x - p‖²) - s²`. -/
theorem finset_moment_ball_power_identity {n : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hm : (∑ p ∈ S, w p) ≠ 0) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let m : ℝ := ∑ p ∈ S, w p
    let c : EuclideanSpace ℝ (Fin n) := (1 / m) • ∑ p ∈ S, w p • p
    let σSq : ℝ := (1 / m) * ∑ p ∈ S, w p * ‖p - c‖ ^ 2
    ‖x - c‖ ^ 2 - (s ^ 2 - σSq) = (1 / m) * (∑ p ∈ S, w p * ‖x - p‖ ^ 2) - s ^ 2 :=
  weighted_sum_moment_ball_power_identity S w id hm s x

/-- Finite-sum weighted moment-ball identity on `EuclideanSpace ℝ (Fin n)` with active radius
`r = √(s² - σ²)` when `σ² ≤ s²`:
`‖x - c‖² - r² = (1 / m) * (∑ p ∈ S, w_p ‖x - p‖²) - s²`. -/
theorem finset_moment_ball_sqrt_identity {n : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hm : (∑ p ∈ S, w p) ≠ 0) (s : ℝ)
    (hσ : (1 / (∑ p ∈ S, w p)) *
        (∑ p ∈ S, w p * ‖p - ((1 / (∑ q ∈ S, w q)) • ∑ q ∈ S, w q • q)‖ ^ 2) ≤ s ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    let m : ℝ := ∑ p ∈ S, w p
    let c : EuclideanSpace ℝ (Fin n) := (1 / m) • ∑ p ∈ S, w p • p
    let σSq : ℝ := (1 / m) * ∑ p ∈ S, w p * ‖p - c‖ ^ 2
    let r : ℝ := Real.sqrt (s ^ 2 - σSq)
    ‖x - c‖ ^ 2 - r ^ 2 = (1 / m) * (∑ p ∈ S, w p * ‖x - p‖ ^ 2) - s ^ 2 := by
  intro m c σSq r
  have hr : r ^ 2 = s ^ 2 - σSq := Real.sq_sqrt (sub_nonneg.mpr hσ)
  rw [hr]
  exact weighted_sum_moment_ball_power_identity S w id hm s x

/-- Any measure `ν` with `0 < (ν Set.univ).toReal` is automatically a finite measure
(`ν Set.univ < ⊤`, since `⊤.toReal = 0`). -/
theorem isFiniteMeasure_of_toReal_univ_pos {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (hm : 0 < (ν Set.univ).toReal) : IsFiniteMeasure ν := by
  refine ⟨lt_top_iff_ne_top.mpr ?_⟩
  intro htop
  rw [htop, ENNReal.toReal_top] at hm
  exact lt_irrefl 0 hm

private lemma integrable_id_of_integrable_norm_sq {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (hmeas : AEStronglyMeasurable (id : E → E) ν)
    (hsq : Integrable (fun p : E => ‖p‖ ^ 2) ν) :
    Integrable (fun p : E => p) ν := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq) hmeas ?_
  filter_upwards with p
  simp only [Pi.add_apply]
  have h0 : 0 ≤ (‖p‖ - 1) ^ 2 := sq_nonneg (‖p‖ - 1)
  nlinarith [norm_nonneg p]

private lemma integrable_norm_sub_sq_of_integrable_norm_sq {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (hmeas : AEStronglyMeasurable (id : E → E) ν)
    (hsq : Integrable (fun p : E => ‖p‖ ^ 2) ν) (z : E) :
    Integrable (fun p : E => ‖p - z‖ ^ 2) ν := by
  have hsub : AEStronglyMeasurable (fun p : E => ‖p - z‖ ^ 2) ν :=
    ((continuous_pow 2).comp_aestronglyMeasurable (hmeas.sub aestronglyMeasurable_const).norm)
  refine Integrable.mono' ((integrable_const (2 * ‖z‖ ^ 2)).add (hsq.const_mul 2)) hsub ?_
  filter_upwards with p
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖p - z‖ ≤ ‖p‖ + ‖z‖ := norm_sub_le p z
  have hdiff : 0 ≤ (‖p‖ - ‖z‖) ^ 2 := sq_nonneg (‖p‖ - ‖z‖)
  nlinarith [norm_nonneg (p - z), norm_nonneg p, norm_nonneg z]

/-- General Bochner-integral parallel-axis identity on any complete real inner product space:
for a measure `ν` with finite positive mass `m = (ν Set.univ).toReal > 0`, a.e.-strongly measurable
identity, and finite second moment `∫ ‖p‖² dν < ∞`,
`∫ p, ‖x - p‖² dν = m * (‖x - c‖² + σ²)`. -/
theorem bochner_parallel_axis_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (ν : Measure E)
    (hm : 0 < (ν Set.univ).toReal)
    (hmeas : AEStronglyMeasurable (id : E → E) ν)
    (hsq : Integrable (fun p : E => ‖p‖ ^ 2) ν) (x : E) :
    let m : ℝ := (ν Set.univ).toReal
    let c : E := (1 / m) • ∫ p, p ∂ν
    let σSq : ℝ := (1 / m) * ∫ p, ‖p - c‖ ^ 2 ∂ν
    ∫ p, ‖x - p‖ ^ 2 ∂ν = m * (‖x - c‖ ^ 2 + σSq) := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_toReal_univ_pos ν hm
  intro m c σSq
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hp_int : Integrable (fun p : E => p) ν :=
    integrable_id_of_integrable_norm_sq ν hmeas hsq
  have hpc_int : Integrable (fun p : E => p - c) ν := hp_int.sub (integrable_const c)
  have hsq_c : Integrable (fun p : E => ‖p - c‖ ^ 2) ν :=
    integrable_norm_sub_sq_of_integrable_norm_sq ν hmeas hsq c
  have hinner_int : Integrable (fun p : E => ⟪x - c, p - c⟫_ℝ) ν :=
    (innerSL ℝ (x - c)).integrable_comp hpc_int
  have hcenter : ∫ p, (p - c) ∂ν = 0 := by
    rw [integral_sub hp_int (integrable_const c), integral_const]
    have hmc : (ν.real Set.univ) • c = ∫ p, p ∂ν := by
      change m • ((1 / m) • ∫ p, p ∂ν) = ∫ p, p ∂ν
      rw [smul_smul, mul_one_div_cancel hm_ne, one_smul]
    rw [hmc, sub_self]
  have hinner_zero : ∫ p, ⟪x - c, p - c⟫_ℝ ∂ν = 0 := by
    have hcomm := (innerSL ℝ (x - c)).integral_comp_comm hpc_int
    change ∫ p, ⟪x - c, p - c⟫_ℝ ∂ν = ⟪x - c, ∫ p, (p - c) ∂ν⟫_ℝ at hcomm
    rw [hcomm, hcenter, inner_zero_right]
  have h1_int : Integrable (fun p : E => ‖x - c‖ ^ 2 - 2 * ⟪x - c, p - c⟫_ℝ) ν :=
    Integrable.sub (integrable_const (‖x - c‖ ^ 2)) (hinner_int.const_mul 2)
  have hfun : (fun p : E => ‖x - p‖ ^ 2) =
      fun p : E => (‖x - c‖ ^ 2 - 2 * ⟪x - c, p - c⟫_ℝ) + ‖p - c‖ ^ 2 := by
    ext p
    exact norm_sub_sq_decomp x c p
  rw [hfun, integral_add h1_int hsq_c,
    integral_sub (integrable_const (‖x - c‖ ^ 2)) (hinner_int.const_mul 2),
    integral_const_mul, hinner_zero, mul_zero, sub_zero, integral_const]
  change (m • ‖x - c‖ ^ 2) + ∫ p, ‖p - c‖ ^ 2 ∂ν = m * (‖x - c‖ ^ 2 + σSq)
  rw [smul_eq_mul]
  dsimp [σSq]
  field_simp [hm_ne]

/-- **Moment-Ball / Aurenhammer Parallel-Axis Identity (Weight Form, Bochner Integral)**:
On `EuclideanSpace ℝ (Fin n)`, for any Borel measure `ν` with finite positive mass
`m = (ν Set.univ).toReal > 0`, finite second moment `∫ ‖p‖² dν < ∞`, barycenter
`c = (1 / m) • ∫ p, p ∂ν`, variance `σ² = (1 / m) * ∫ p, ‖p - c‖² dν`, and any scalar `s: ℝ`
(no square root needed when written with power weight `w = s² - σ²`),
`‖x - c‖² - (s² - σ²) = (1 / m) * (∫ p, ‖x - p‖² dν) - s²`. -/
theorem moment_ball_power_identity {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (hm : 0 < (ν Set.univ).toReal)
    (hsq : Integrable (fun p : EuclideanSpace ℝ (Fin n) => ‖p‖ ^ 2) ν)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let m : ℝ := (ν Set.univ).toReal
    let c : EuclideanSpace ℝ (Fin n) := (1 / m) • ∫ p, p ∂ν
    let σSq : ℝ := (1 / m) * ∫ p, ‖p - c‖ ^ 2 ∂ν
    ‖x - c‖ ^ 2 - (s ^ 2 - σSq) = (1 / m) * (∫ p, ‖x - p‖ ^ 2 ∂ν) - s ^ 2 := by
  intro m c σSq
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hpa := bochner_parallel_axis_innerProductSpace ν hm measurable_id.aestronglyMeasurable hsq x
  dsimp only at hpa
  rw [show (∫ p, ‖x - p‖ ^ 2 ∂ν) = m * (‖x - c‖ ^ 2 + σSq) from hpa]
  field_simp [hm_ne]
  ring

/-- `powerValue` formulation of `moment_ball_power_identity`:
`powerValue c (s² - σ²) x = (1 / m) * (∫ p, ‖x - p‖² dν) - s²`. -/
theorem moment_ball_powerValue_identity {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (hm : 0 < (ν Set.univ).toReal)
    (hsq : Integrable (fun p : EuclideanSpace ℝ (Fin n) => ‖p‖ ^ 2) ν)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let m : ℝ := (ν Set.univ).toReal
    let c : EuclideanSpace ℝ (Fin n) := (1 / m) • ∫ p, p ∂ν
    let σSq : ℝ := (1 / m) * ∫ p, ‖p - c‖ ^ 2 ∂ν
    powerValue c (s ^ 2 - σSq) x = (1 / m) * (∫ p, ‖x - p‖ ^ 2 ∂ν) - s ^ 2 := by
  simpa [powerValue] using moment_ball_power_identity ν hm hsq s x

/-- **Moment-Ball / Aurenhammer Parallel-Axis Identity (Active-Radius `r²` Form)**:
When `σ² ≤ s²` and `r = Real.sqrt (s² - σ²)`, for every `x ∈ ℝⁿ`,
`‖x - c‖² - r² = (1 / m) * (∫ p, ‖x - p‖² dν) - s²`. -/
theorem moment_ball_sqrt_identity {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (hm : 0 < (ν Set.univ).toReal)
    (hsq : Integrable (fun p : EuclideanSpace ℝ (Fin n) => ‖p‖ ^ 2) ν)
    (s : ℝ)
    (hσ : (1 / (ν Set.univ).toReal) *
        (∫ p, ‖p - ((1 / (ν Set.univ).toReal) • ∫ q, q ∂ν)‖ ^ 2 ∂ν) ≤ s ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    let m : ℝ := (ν Set.univ).toReal
    let c : EuclideanSpace ℝ (Fin n) := (1 / m) • ∫ p, p ∂ν
    let σSq : ℝ := (1 / m) * ∫ p, ‖p - c‖ ^ 2 ∂ν
    let r : ℝ := Real.sqrt (s ^ 2 - σSq)
    ‖x - c‖ ^ 2 - r ^ 2 = (1 / m) * (∫ p, ‖x - p‖ ^ 2 ∂ν) - s ^ 2 := by
  intro m c σSq r
  have hr : r ^ 2 = s ^ 2 - σSq := Real.sq_sqrt (sub_nonneg.mpr hσ)
  rw [hr]
  exact moment_ball_power_identity ν hm hsq s x

/-- **Probability-Measure Moment-Ball Parallel-Axis Identity (Weight Form):**
For any Borel probability measure `ℙ` on `EuclideanSpace ℝ (Fin n)` with finite second moment,
barycenter `c = ∫ p, p ∂ℙ`, variance `σ² = ∫ p, ‖p - c‖² ∂ℙ`, and scalar `s: ℝ`,
`‖x - c‖² - (s² - σ²) = (∫ p, ‖x - p‖² ∂ℙ) - s²`. -/
theorem prob_moment_ball_power_identity {n : ℕ}
    (ℙ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ℙ]
    (hsq : Integrable (fun p : EuclideanSpace ℝ (Fin n) => ‖p‖ ^ 2) ℙ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let c : EuclideanSpace ℝ (Fin n) := ∫ p, p ∂ℙ
    let σSq : ℝ := ∫ p, ‖p - c‖ ^ 2 ∂ℙ
    ‖x - c‖ ^ 2 - (s ^ 2 - σSq) = (∫ p, ‖x - p‖ ^ 2 ∂ℙ) - s ^ 2 := by
  have hm1 : (ℙ Set.univ).toReal = 1 := by simp
  have hm : 0 < (ℙ Set.univ).toReal := by rw [hm1]; exact one_pos
  have h := moment_ball_power_identity ℙ hm hsq s x
  simpa [hm1] using h

/-- **Probability-Measure Moment-Ball Parallel-Axis Identity (Active-Radius `r²` Form):**
When `σ² = ∫ p, ‖p - c‖² ∂ℙ ≤ s²` and `r = Real.sqrt (s² - σ²)`,
`‖x - c‖² - r² = (∫ p, ‖x - p‖² ∂ℙ) - s²`. -/
theorem prob_moment_ball_sqrt_identity {n : ℕ}
    (ℙ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ℙ]
    (hsq : Integrable (fun p : EuclideanSpace ℝ (Fin n) => ‖p‖ ^ 2) ℙ)
    (s : ℝ)
    (hσ : (∫ p, ‖p - (∫ q, q ∂ℙ)‖ ^ 2 ∂ℙ) ≤ s ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    let c : EuclideanSpace ℝ (Fin n) := ∫ p, p ∂ℙ
    let σSq : ℝ := ∫ p, ‖p - c‖ ^ 2 ∂ℙ
    let r : ℝ := Real.sqrt (s ^ 2 - σSq)
    ‖x - c‖ ^ 2 - r ^ 2 = (∫ p, ‖x - p‖ ^ 2 ∂ℙ) - s ^ 2 := by
  intro c σSq r
  have hr : r ^ 2 = s ^ 2 - σSq := Real.sq_sqrt (sub_nonneg.mpr hσ)
  rw [hr]
  exact prob_moment_ball_power_identity ℙ hsq s x

end ParallelAxis

/-! ## 2. Karamata Power Uncrossing, Ball-Cut Exclusion, and the Flag-Complex Nerve Theorem -/

section FlagNerveAndBallCuts

/-- Strict 2-point Karamata majorization inequality for `t ↦ t ^ α` (`α > 1`): whenever `0 ≤ u < m₁ < v`, `u < m₂ < v`, and `u + v = m₁ + m₂` (covering both
`u = 0` disjoint-support uncrossing and `u > 0` overlapping uncrossing),
`m₁ ^ α + m₂ ^ α < u ^ α + v ^ α`. -/
theorem karamata_rpow_two_point_strict {α u m₁ m₂ v : ℝ}
    (hα : 1 < α) (hu : 0 ≤ u) (hm₁u : u < m₁) (hm₁v : m₁ < v)
    (hsum : u + v = m₁ + m₂) :
    m₁ ^ α + m₂ ^ α < u ^ α + v ^ α := by
  have hvu : 0 < v - u := sub_pos.mpr (hm₁u.trans hm₁v)
  have huv_ne : u ≠ v := ne_of_lt (hm₁u.trans hm₁v)
  have hv0 : 0 ≤ v := hu.trans (hm₁u.trans hm₁v).le
  let t : ℝ := (m₁ - u) / (v - u)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hm₁u) hvu
  have ht1 : 0 < 1 - t := by
    have h1 : 1 - t = (v - m₁) / (v - u) := by
      dsimp [t]
      field_simp [ne_of_gt hvu]
      ring
    rw [h1]
    exact div_pos (sub_pos.mpr hm₁v) hvu
  have hcomb1 : (1 - t) * u + t * v = m₁ := by
    dsimp [t]
    field_simp [ne_of_gt hvu]
    ring
  have hcomb2 : t * u + (1 - t) * v = m₂ := by
    linarith
  have hsc := strictConvexOn_rpow hα
  have hlt1 : m₁ ^ α < (1 - t) * u ^ α + t * v ^ α := by
    rw [← hcomb1]
    simpa [smul_eq_mul] using hsc.2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv0) huv_ne ht1 ht0
      (by ring)
  have hlt2 : m₂ ^ α < t * u ^ α + (1 - t) * v ^ α := by
    rw [← hcomb2]
    simpa [smul_eq_mul] using hsc.2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv0) huv_ne ht0 ht1
      (by ring)
  linarith

private lemma sum_pos_of_mem {α : Type*} (S : Finset α) (w : α → ℝ)
    (hS : S.Nonempty) (hw : ∀ p ∈ S, 0 < w p) :
    0 < ∑ p ∈ S, w p :=
  Finset.sum_pos hw hS

private lemma sum_union_gt_left_of_not_subset {α : Type*} [DecidableEq α]
    {S₁ S₂ P : Finset α} {w : α → ℝ}
    (hS₁ : S₁ ⊆ P) (hS₂ : S₂ ⊆ P) (hw : ∀ p ∈ P, 0 < w p) (hnot : ¬(S₂ ⊆ S₁)) :
    ∑ p ∈ S₁, w p < ∑ p ∈ S₁ ∪ S₂, w p := by
  obtain ⟨q, hq₂, hq₁⟩ := Finset.not_subset.mp hnot
  have hsub : S₁ ⊂ S₁ ∪ S₂ :=
    Finset.ssubset_iff_of_subset Finset.subset_union_left |>.mpr
      ⟨q, Finset.mem_union_right _ hq₂, hq₁⟩
  exact Finset.sum_lt_sum_of_subset hsub.subset (Finset.mem_union_right _ hq₂) hq₁
    (hw q (hS₂ hq₂)) (fun p hp _ => (hw p (Finset.union_subset hS₁ hS₂ hp)).le)

/-- **Strict Karamata Uncrossing for the Unified Laguerre Power Functional:**
For `n ≥ 1`, positive weights `w` on `P ⊂ ℝⁿ`, `c_lam > 0`, and incomparable subsets `S₁, S₂ ⊆ P`
(`¬(S₁ ⊆ S₂) ∧ ¬(S₂ ⊆ S₁)`), at every `x ∈ ℝⁿ`:
* if `(S₁ ∩ S₂).Nonempty`, then
  `m_{S₁ ∪ S₂} K(x; S₁ ∪ S₂) + m_{S₁ ∩ S₂} K(x; S₁ ∩ S₂) < m_{S₁} K(x; S₁) + m_{S₂} K(x; S₂)`;
* if `S₁ ∩ S₂ = ∅`, then
  `(m_{S₁} + m_{S₂}) K(x; S₁ ∪ S₂) < m_{S₁} K(x; S₁) + m_{S₂} K(x; S₂)`. -/
theorem laguerre_karamata_uncrossing_finset {n : ℕ} (hn : 0 < n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (c_lam : ℝ) (hc : 0 < c_lam)
    (S₁ S₂ : Finset (EuclideanSpace ℝ (Fin n)))
    (hS₁P : S₁ ⊆ P) (hS₂P : S₂ ⊆ P)
    (hinc₁ : ¬(S₁ ⊆ S₂)) (hinc₂ : ¬(S₂ ⊆ S₁))
    (x : EuclideanSpace ℝ (Fin n)) :
    let K (T : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
      (∑ p ∈ T, w p)⁻¹ * (∑ p ∈ T, w p * ‖x - p‖ ^ 2) -
        c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ))
    let m (T : Finset (EuclideanSpace ℝ (Fin n))) : ℝ := ∑ p ∈ T, w p
    ((S₁ ∩ S₂).Nonempty →
      m (S₁ ∪ S₂) * K (S₁ ∪ S₂) + m (S₁ ∩ S₂) * K (S₁ ∩ S₂) <
        m S₁ * K S₁ + m S₂ * K S₂) ∧
    (S₁ ∩ S₂ = ∅ →
      (m S₁ + m S₂) * K (S₁ ∪ S₂) < m S₁ * K S₁ + m S₂ * K S₂) := by
  classical
  intro K m
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let α : ℝ := 1 + 2 / (n : ℝ)
  have hα : 1 < α := by
    have hpos : 0 < 2 / (n : ℝ) := by positivity
    dsimp [α]
    linarith
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨p, hp, _⟩ := Finset.not_subset.mp hinc₁
    exact ⟨p, hp⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨q, hq, _⟩ := Finset.not_subset.mp hinc₂
    exact ⟨q, hq⟩
  have hm₁_pos : 0 < m S₁ := sum_pos_of_mem S₁ w hS₁_ne (fun p hp => hw p (hS₁P hp))
  have hm₂_pos : 0 < m S₂ := sum_pos_of_mem S₂ w hS₂_ne (fun p hp => hw p (hS₂P hp))
  have hmU_gt₁ : m S₁ < m (S₁ ∪ S₂) := sum_union_gt_left_of_not_subset hS₁P hS₂P hw hinc₂
  have hmU_gt₂ : m S₂ < m (S₁ ∪ S₂) := by
    rw [Finset.union_comm]
    exact sum_union_gt_left_of_not_subset hS₂P hS₁P hw hinc₁
  have hm_mod : m (S₁ ∪ S₂) + m (S₁ ∩ S₂) = m S₁ + m S₂ :=
    Finset.sum_union_inter
  have hmI_nonneg : 0 ≤ m (S₁ ∩ S₂) :=
    Finset.sum_nonneg (fun p hp => (hw p (hS₁P (Finset.mem_inter.mp hp).1)).le)
  have hmI_lt₁ : m (S₁ ∩ S₂) < m S₁ := by linarith
  have hmU_pos : 0 < m (S₁ ∪ S₂) := hm₁_pos.trans hmU_gt₁
  have hpow : m S₁ ^ α + m S₂ ^ α < m (S₁ ∩ S₂) ^ α + m (S₁ ∪ S₂) ^ α :=
    karamata_rpow_two_point_strict hα hmI_nonneg hmI_lt₁ hmU_gt₁ (by linarith)
  have hmom_mod :
      (∑ p ∈ S₁ ∪ S₂, w p * ‖x - p‖ ^ 2) + (∑ p ∈ S₁ ∩ S₂, w p * ‖x - p‖ ^ 2) =
        (∑ p ∈ S₁, w p * ‖x - p‖ ^ 2) + (∑ p ∈ S₂, w p * ‖x - p‖ ^ 2) :=
    Finset.sum_union_inter
  have hmK : ∀ T : Finset (EuclideanSpace ℝ (Fin n)), 0 < m T →
      m T * K T = (∑ p ∈ T, w p * ‖x - p‖ ^ 2) - c_lam * m T ^ α := by
    intro T hmT
    dsimp [K, α]
    have hmul : m T * (c_lam * m T ^ (2 / (n : ℝ))) = c_lam * m T ^ (1 + 2 / (n : ℝ)) := by
      rw [Real.rpow_add hmT, Real.rpow_one]
      ring
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hmT), one_mul, hmul]
  constructor
  · intro hI_ne
    have hmI_pos : 0 < m (S₁ ∩ S₂) :=
      sum_pos_of_mem (S₁ ∩ S₂) w hI_ne (fun p hp => hw p (hS₁P (Finset.mem_inter.mp hp).1))
    rw [hmK (S₁ ∪ S₂) hmU_pos, hmK (S₁ ∩ S₂) hmI_pos, hmK S₁ hm₁_pos, hmK S₂ hm₂_pos]
    nlinarith [mul_lt_mul_of_pos_left hpow hc]
  · intro hI_emp
    have hmI_zero : m (S₁ ∩ S₂) = 0 := by simp [m, hI_emp]
    have hmomI_zero : (∑ p ∈ S₁ ∩ S₂, w p * ‖x - p‖ ^ 2) = 0 := by simp [hI_emp]
    have hpow0 : m (S₁ ∩ S₂) ^ α = 0 := by
      rw [hmI_zero]
      exact Real.zero_rpow (by positivity)
    have hmU_eq : m S₁ + m S₂ = m (S₁ ∪ S₂) := by linarith
    rw [hmU_eq, hmK (S₁ ∪ S₂) hmU_pos, hmK S₁ hm₁_pos, hmK S₂ hm₂_pos]
    nlinarith [mul_lt_mul_of_pos_left hpow hc]

/-- **Unified Aurenhammer Flag Nerve Theorem:**
For `n ≥ 1`, any finite set `P ⊂ ℝⁿ` with positive weights `w p > 0` (`p ∈ P`), and `c_lam > 0`,
if two nonempty subsets `S₁, S₂ ⊆ P` share a point `x ∈ ℝⁿ` minimizing the unified Laguerre power
function `T ↦ (∑_{p∈T} w p)⁻¹ * (∑_{p∈T} w p * ‖x - p‖²) - c_lam * (∑_{p∈T} w p)^(2/n)` over all
nonempty `T ⊆ P`, then `S₁ ⊆ S₂` or `S₂ ⊆ S₁`. -/
theorem aurenhammer_flag_nerve_comparable {n : ℕ} (hn : 0 < n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p)
    (c_lam : ℝ) (hc : 0 < c_lam)
    (S₁ S₂ : Finset (EuclideanSpace ℝ (Fin n)))
    (hS₁ : S₁.Nonempty) (hS₁P : S₁ ⊆ P)
    (hS₂ : S₂.Nonempty) (hS₂P : S₂ ⊆ P)
    (hx : ∃ x : EuclideanSpace ℝ (Fin n),
      (let K (T : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
         (∑ p ∈ T, w p)⁻¹ * (∑ p ∈ T, w p * ‖x - p‖ ^ 2) -
           c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ))
       (∀ T : Finset (EuclideanSpace ℝ (Fin n)), T.Nonempty → T ⊆ P → K S₁ ≤ K T) ∧
       (∀ T : Finset (EuclideanSpace ℝ (Fin n)), T.Nonempty → T ⊆ P → K S₂ ≤ K T))) :
    S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hinc₁, hinc₂⟩
  rcases hx with ⟨x, hmin₁, hmin₂⟩
  have huncross := laguerre_karamata_uncrossing_finset hn P w hw c_lam hc S₁ S₂ hS₁P hS₂P
    hinc₁ hinc₂ x
  let K (T : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
    (∑ p ∈ T, w p)⁻¹ * (∑ p ∈ T, w p * ‖x - p‖ ^ 2) -
      c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ))
  let m (T : Finset (EuclideanSpace ℝ (Fin n))) : ℝ := ∑ p ∈ T, w p
  have hm₁_pos : 0 < m S₁ := sum_pos_of_mem S₁ w hS₁ (fun p hp => hw p (hS₁P hp))
  have hm₂_pos : 0 < m S₂ := sum_pos_of_mem S₂ w hS₂ (fun p hp => hw p (hS₂P hp))
  have hmU_pos : 0 < m (S₁ ∪ S₂) :=
    sum_pos_of_mem (S₁ ∪ S₂) w (hS₁.mono Finset.subset_union_left)
      (fun p hp => hw p (Finset.union_subset hS₁P hS₂P hp))
  have hKS_eq : K S₂ = K S₁ :=
    le_antisymm (hmin₂ S₁ hS₁ hS₁P) (hmin₁ S₂ hS₂ hS₂P)
  have hKU : K S₁ ≤ K (S₁ ∪ S₂) :=
    hmin₁ (S₁ ∪ S₂) (hS₁.mono Finset.subset_union_left) (Finset.union_subset hS₁P hS₂P)
  by_cases hI : (S₁ ∩ S₂).Nonempty
  · have hlt := huncross.1 hI
    have hmI_pos : 0 < m (S₁ ∩ S₂) :=
      sum_pos_of_mem (S₁ ∩ S₂) w hI (fun p hp => hw p (hS₁P (Finset.mem_inter.mp hp).1))
    have hKI : K S₁ ≤ K (S₁ ∩ S₂) :=
      hmin₁ (S₁ ∩ S₂) hI (Finset.inter_subset_left.trans hS₁P)
    have hm_mod : m (S₁ ∪ S₂) + m (S₁ ∩ S₂) = m S₁ + m S₂ := Finset.sum_union_inter
    have hge1 : m (S₁ ∪ S₂) * K S₁ ≤ m (S₁ ∪ S₂) * K (S₁ ∪ S₂) :=
      mul_le_mul_of_nonneg_left hKU hmU_pos.le
    have hge2 : m (S₁ ∩ S₂) * K S₁ ≤ m (S₁ ∩ S₂) * K (S₁ ∩ S₂) :=
      mul_le_mul_of_nonneg_left hKI hmI_pos.le
    have hmodK : m (S₁ ∪ S₂) * K S₁ + m (S₁ ∩ S₂) * K S₁ = m S₁ * K S₁ + m S₂ * K S₁ := by
      linear_combination hm_mod * K S₁
    change m (S₁ ∪ S₂) * K (S₁ ∪ S₂) + m (S₁ ∩ S₂) * K (S₁ ∩ S₂) <
      m S₁ * K S₁ + m S₂ * K S₂ at hlt
    rw [hKS_eq] at hlt
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hlt := huncross.2 hI
    change (m S₁ + m S₂) * K (S₁ ∪ S₂) < m S₁ * K S₁ + m S₂ * K S₂ at hlt
    rw [hKS_eq] at hlt
    have hge : (m S₁ + m S₂) * K S₁ ≤ (m S₁ + m S₂) * K (S₁ ∪ S₂) :=
      mul_le_mul_of_nonneg_left hKU (add_pos hm₁_pos hm₂_pos).le
    linarith

/-- **Flag-Complex Nerve Theorem (Empty Intersection of Incomparable Power Cells in `ℝⁿ`):**
In `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), for any finite site set `P`, positive weights `w p > 0`
(`p ∈ P`), `c_lam > 0`, and incomparable subsets `S₁, S₂ ⊆ P` (`¬(S₁ ⊆ S₂) ∧ ¬(S₂ ⊆ S₁)`),
their unified Laguerre power cells `F_{S₁}` and `F_{S₂}` (written directly via barycenters `c_T`
and variance-penalized squared radii `R_T² - σ_T²`, where `R_T² = c_lam * m_T^(2/n)`) satisfy
`F_{S₁} ∩ F_{S₂} = ∅`! -/
theorem incomparable_laguerre_power_cells_empty_inter {n : ℕ} (hn : 0 < n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (c_lam : ℝ) (hc : 0 < c_lam)
    (S₁ S₂ : Finset (EuclideanSpace ℝ (Fin n)))
    (hS₁P : S₁ ⊆ P) (hS₂P : S₂ ⊆ P)
    (hinc : ¬(S₁ ⊆ S₂) ∧ ¬(S₂ ⊆ S₁)) :
    let m (T : Finset (EuclideanSpace ℝ (Fin n))) : ℝ := ∑ p ∈ T, w p
    let c (T : Finset (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
      (1 / m T) • ∑ p ∈ T, w p • p
    let σSq (T : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
      (1 / m T) * ∑ p ∈ T, w p * ‖p - c T‖ ^ 2
    let laguerrePower (T : Finset (EuclideanSpace ℝ (Fin n)))
        (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
      ‖x - c T‖ ^ 2 - (c_lam * m T ^ (2 / (n : ℝ)) - σSq T)
    let C (S : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | ∀ T : Finset (EuclideanSpace ℝ (Fin n)), T.Nonempty → T ⊆ P →
        laguerrePower S x ≤ laguerrePower T x}
    C S₁ ∩ C S₂ = ∅ := by
  intro m c σSq laguerrePower C
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨p, hp, _⟩ := Finset.not_subset.mp hinc.1
    exact ⟨p, hp⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨q, hq, _⟩ := Finset.not_subset.mp hinc.2
    exact ⟨q, hq⟩
  have hK_eq : ∀ (T : Finset (EuclideanSpace ℝ (Fin n))), T.Nonempty → T ⊆ P →
      ∀ x : EuclideanSpace ℝ (Fin n),
        laguerrePower T x =
          (∑ p ∈ T, w p)⁻¹ * (∑ p ∈ T, w p * ‖x - p‖ ^ 2) -
            c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ)) := by
    intro T hT hTP x
    have hmT : (∑ p ∈ T, w p) ≠ 0 := ne_of_gt (sum_pos_of_mem T w hT (fun p hp => hw p (hTP hp)))
    have hmb := weighted_sum_moment_ball_power_identity T w id hmT
      (Real.sqrt (c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ)))) x
    have hpos : 0 ≤ c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ)) :=
      mul_nonneg hc.le (Real.rpow_nonneg
        (sum_pos_of_mem T w hT (fun p hp => hw p (hTP hp))).le _)
    dsimp only [id_eq] at hmb
    rw [Real.sq_sqrt hpos, one_div] at hmb
    simpa [laguerrePower, m, c, σSq] using hmb
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx₁ hx₂
  have hcomp := aurenhammer_flag_nerve_comparable hn P w hw c_lam hc S₁ S₂ hS₁_ne hS₁P hS₂_ne hS₂P
    ⟨x, ⟨fun T hT hTP => by
           dsimp only
           rw [← hK_eq S₁ hS₁_ne hS₁P x, ← hK_eq T hT hTP x]
           exact hx₁ T hT hTP,
         fun T hT hTP => by
           dsimp only
           rw [← hK_eq S₂ hS₂_ne hS₂P x, ← hK_eq T hT hTP x]
           exact hx₂ T hT hTP⟩⟩
  rcases hcomp with h12 | h21
  · exact hinc.1 h12
  · exact hinc.2 h21

/-- **Active Truncated Cells & Outer Spherical Caps of Incomparable Subsets Have Empty Intersection:**
For any subcells `F S ⊆ C S` (such as truncated cells `C_λ(S) ∩ closedBall c_S r_S`, open active
cells `C_λ(S) ∩ ball c_S r_S`, or exposed outer spherical caps `F_S(λ) = sphere c_S r_S ∩ int(C_λ(S))`),
if `¬(S₁ ⊆ S₂) ∧ ¬(S₂ ⊆ S₁)`, then `F S₁ ∩ F S₂ = ∅`. -/
theorem incomparable_active_subcells_empty_inter {n : ℕ} (hn : 0 < n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (c_lam : ℝ) (hc : 0 < c_lam)
    (F : Finset (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n)))
    (hF : ∀ S : Finset (EuclideanSpace ℝ (Fin n)), S.Nonempty → S ⊆ P →
      F S ⊆ {x | ∀ T : Finset (EuclideanSpace ℝ (Fin n)), T.Nonempty → T ⊆ P →
        (∑ p ∈ S, w p)⁻¹ * (∑ p ∈ S, w p * ‖x - p‖ ^ 2) -
          c_lam * (∑ p ∈ S, w p) ^ (2 / (n : ℝ)) ≤
        (∑ p ∈ T, w p)⁻¹ * (∑ p ∈ T, w p * ‖x - p‖ ^ 2) -
          c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ))})
    (S₁ S₂ : Finset (EuclideanSpace ℝ (Fin n)))
    (hS₁P : S₁ ⊆ P) (hS₂P : S₂ ⊆ P)
    (hinc : ¬(S₁ ⊆ S₂) ∧ ¬(S₂ ⊆ S₁)) :
    F S₁ ∩ F S₂ = ∅ := by
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨p, hp, _⟩ := Finset.not_subset.mp hinc.1
    exact ⟨p, hp⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨q, hq, _⟩ := Finset.not_subset.mp hinc.2
    exact ⟨q, hq⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx₁ hx₂
  have hcomp := aurenhammer_flag_nerve_comparable hn P w hw c_lam hc S₁ S₂ hS₁_ne hS₁P hS₂_ne hS₂P
    ⟨x, hF S₁ hS₁_ne hS₁P hx₁, hF S₂ hS₂_ne hS₂P hx₂⟩
  rcases hcomp with h12 | h21
  · exact hinc.1 h12
  · exact hinc.2 h21

/-- **Multi-Cell Flag-Chain Nerve Theorem:**
Any collection `ℱ` of nonempty subsets of `P` whose closed unified Laguerre cells share a common
point `x ∈ ⋂ S ∈ ℱ, C_λ(S)` is a nested chain `IsChain (· ⊆ ·) ℱ`! -/
theorem laguerre_nerve_is_chain {n : ℕ} (hn : 0 < n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (c_lam : ℝ) (hc : 0 < c_lam)
    (ℱ : Set (Finset (EuclideanSpace ℝ (Fin n))))
    (hℱ : ∀ S ∈ ℱ, S.Nonempty ∧ S ⊆ P)
    (hinter : (⋂ S ∈ ℱ,
      {x : EuclideanSpace ℝ (Fin n) | ∀ T : Finset (EuclideanSpace ℝ (Fin n)),
        T.Nonempty → T ⊆ P →
          (∑ p ∈ S, w p)⁻¹ * (∑ p ∈ S, w p * ‖x - p‖ ^ 2) -
            c_lam * (∑ p ∈ S, w p) ^ (2 / (n : ℝ)) ≤
          (∑ p ∈ T, w p)⁻¹ * (∑ p ∈ T, w p * ‖x - p‖ ^ 2) -
            c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ))}).Nonempty) :
    IsChain (· ⊆ ·) ℱ := by
  rcases hinter with ⟨x, hx⟩
  intro S₁ hS₁ S₂ hS₂ _
  exact aurenhammer_flag_nerve_comparable hn P w hw c_lam hc S₁ S₂
    (hℱ S₁ hS₁).1 (hℱ S₁ hS₁).2 (hℱ S₂ hS₂).1 (hℱ S₂ hS₂).2
    ⟨x, Set.mem_iInter₂.mp hx S₁ hS₁, Set.mem_iInter₂.mp hx S₂ hS₂⟩

private lemma bernoulli_rpow_one_sub_strict {α t : ℝ} (hα : 1 < α) (ht0 : 0 < t) (ht1 : t < 1) :
    1 - α * t < (1 - t) ^ α := by
  have hdiff : ∀ x ∈ Set.Ioo (1 - t) 1,
      HasDerivAt (fun x : ℝ => x ^ α - α * x) (α * x ^ (α - 1) - α) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun x : ℝ => x ^ α) (α * x ^ (α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have hd2 : HasDerivAt (fun x : ℝ => α * x) (α * 1) x :=
      (hasDerivAt_id x).const_mul α
    rw [mul_one] at hd2
    exact hd1.sub hd2
  have hcont : ContinuousOn (fun x : ℝ => x ^ α - α * x) (Set.Icc (1 - t) 1) := by
    refine (Continuous.continuousOn (Real.continuous_rpow_const (by linarith))).sub ?_
    exact continuousOn_const.mul continuousOn_id
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ α - α * x)
    (fun x : ℝ => α * x ^ (α - 1) - α) (by linarith) hcont (fun x hx => hdiff x hx)
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hξ_pow : ξ ^ (α - 1) < 1 := Real.rpow_lt_one hξ_pos.le hξ.2 (by linarith)
  have hderiv_neg : α * ξ ^ (α - 1) - α < 0 := by nlinarith
  rw [Real.one_rpow, mul_one] at hEq
  have hnum : (1 - α) - ((1 - t) ^ α - α * (1 - t)) < 0 := by
    have hdiv : ((1 - α) - ((1 - t) ^ α - α * (1 - t))) / (1 - (1 - t)) < 0 := by
      rw [← hEq]
      exact hderiv_neg
    have hden : 0 < 1 - (1 - t) := by linarith
    exact ((div_neg_iff.mp hdiv).resolve_left (fun h => absurd h.2 (not_lt_of_gt hden))).1
  linarith

private lemma bernoulli_rpow_one_add_strict {α t : ℝ} (hα : 1 < α) (ht : 0 < t) :
    1 + α * t < (1 + t) ^ α := by
  have hdiff : ∀ x ∈ Set.Ioo 1 (1 + t),
      HasDerivAt (fun x : ℝ => x ^ α - α * x) (α * x ^ (α - 1) - α) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun x : ℝ => x ^ α) (α * x ^ (α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have hd2 : HasDerivAt (fun x : ℝ => α * x) (α * 1) x :=
      (hasDerivAt_id x).const_mul α
    rw [mul_one] at hd2
    exact hd1.sub hd2
  have hcont : ContinuousOn (fun x : ℝ => x ^ α - α * x) (Set.Icc 1 (1 + t)) := by
    refine (Continuous.continuousOn (Real.continuous_rpow_const (by linarith))).sub ?_
    exact continuousOn_const.mul continuousOn_id
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ α - α * x)
    (fun x : ℝ => α * x ^ (α - 1) - α) (by linarith) hcont (fun x hx => hdiff x hx)
  have hξ_pow : 1 < ξ ^ (α - 1) := Real.one_lt_rpow hξ.1 (by linarith)
  have hderiv_pos : 0 < α * ξ ^ (α - 1) - α := by nlinarith
  rw [Real.one_rpow, mul_one] at hEq
  have hnum : 0 < ((1 + t) ^ α - α * (1 + t)) - (1 - α) := by
    have hdiv : 0 < (((1 + t) ^ α - α * (1 + t)) - (1 - α)) / ((1 + t) - 1) := by
      rw [← hEq]
      exact hderiv_pos
    have hden : 0 < (1 + t) - 1 := by linarith
    exact ((div_pos_iff.mp hdiv).resolve_right (fun h => absurd h.2 (not_lt_of_gt hden))).1
  linarith

/-- **Submeasure-Variation Ball-Cut Support & Exclusion Theorem:**
For arbitrary positive weights `w p > 0` on `P ⊂ ℝⁿ` (`n ≥ 1`), `c_lam > 0`, and any point
`x ∈ C_λ(S)` (`S.Nonempty`, `S ⊆ P`), putting `m_S = ∑ p ∈ S, w p` and `R_S² = c_lam * m_S^(2/n)`:
1. **(Inner Support Bound `(1.1)`):** Every `p ∈ S` satisfies
   `‖x - p‖² < (1 + 2 / n) * R_S² + K_λ(x; S)`;
2. **(Outer Exclusion Bound `(1.2)`):** Every `q ∈ P \ S` satisfies
   `(1 + 2 / n) * R_S² + K_λ(x; S) < ‖x - q‖²`;
3. **(Strict Voronoi Gap & Outer-Cap Ball Cut `(1.3)`):** Every `p ∈ S` and `q ∈ P \ S` satisfy
   `‖x - p‖ < ‖x - q‖`, and when `K_λ(x; S) = 0` (`s_S² = (1 + 2 / n) * R_S²`),
   `‖x - p‖² < s_S² < ‖x - q‖²`. -/
theorem laguerre_cell_ball_cut_support_and_exclusion {n : ℕ} (hn : 0 < n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (c_lam : ℝ) (hc : 0 < c_lam)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) (hSP : S ⊆ P)
    (x : EuclideanSpace ℝ (Fin n))
    (hx : ∀ T : Finset (EuclideanSpace ℝ (Fin n)), T.Nonempty → T ⊆ P →
      (∑ p ∈ S, w p)⁻¹ * (∑ p ∈ S, w p * ‖x - p‖ ^ 2) -
        c_lam * (∑ p ∈ S, w p) ^ (2 / (n : ℝ)) ≤
      (∑ p ∈ T, w p)⁻¹ * (∑ p ∈ T, w p * ‖x - p‖ ^ 2) -
        c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ))) :
    let mS : ℝ := ∑ p ∈ S, w p
    let RS_sq : ℝ := c_lam * mS ^ (2 / (n : ℝ))
    let KS : ℝ := mS⁻¹ * (∑ p ∈ S, w p * ‖x - p‖ ^ 2) - RS_sq
    (∀ p ∈ S, ‖x - p‖ ^ 2 < (1 + 2 / (n : ℝ)) * RS_sq + KS) ∧
    (∀ q ∈ P, q ∉ S → (1 + 2 / (n : ℝ)) * RS_sq + KS < ‖x - q‖ ^ 2) ∧
    (∀ p ∈ S, ∀ q ∈ P, q ∉ S → ‖x - p‖ < ‖x - q‖) := by
  classical
  intro mS RS_sq KS
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let α : ℝ := 1 + 2 / (n : ℝ)
  have hα : 1 < α := by
    have hpos : 0 < 2 / (n : ℝ) := by positivity
    dsimp [α]
    linarith
  have hmS_pos : 0 < mS := sum_pos_of_mem S w hS (fun p hp => hw p (hSP hp))
  have hRS_pos : 0 < RS_sq := mul_pos hc (Real.rpow_pos_of_pos hmS_pos _)
  have hsumS : ∑ s ∈ S, w s * ‖x - s‖ ^ 2 = mS * (RS_sq + KS) := by
    dsimp [KS]
    field_simp [ne_of_gt hmS_pos]
    ring
  have hinner : ∀ p ∈ S, ‖x - p‖ ^ 2 < α * RS_sq + KS := by
    intro p hp
    have hwp_pos : 0 < w p := hw p (hSP hp)
    by_cases hrem : (S.erase p).Nonempty
    · let T := S.erase p
      have hTP : T ⊆ P := (Finset.erase_subset p S).trans hSP
      have hmT_eq : ∑ s ∈ T, w s = mS - w p := Finset.sum_erase_eq_sub hp
      have hmT_pos : 0 < mS - w p := by
        rw [← hmT_eq]
        exact sum_pos_of_mem T w hrem (fun s hs => hw s (hTP hs))
      let θ : ℝ := w p / mS
      have hθ0 : 0 < θ := div_pos hwp_pos hmS_pos
      have hθ1 : θ < 1 := (div_lt_one hmS_pos).mpr (by linarith)
      have hmT_θ : ∑ s ∈ T, w s = mS * (1 - θ) := by
        rw [hmT_eq]
        dsimp [θ]
        field_simp [ne_of_gt hmS_pos]
      have hminT := hx T hrem hTP
      have hT_mom : mS * (1 - θ) * (c_lam * (mS * (1 - θ)) ^ (2 / (n : ℝ)) + KS) ≤
          ∑ s ∈ T, w s * ‖x - s‖ ^ 2 := by
        have hmT_pos' : 0 < ∑ s ∈ T, w s := by rw [hmT_eq]; exact hmT_pos
        have h1 : KS ≤ (∑ s ∈ T, w s)⁻¹ * (∑ s ∈ T, w s * ‖x - s‖ ^ 2) -
            c_lam * (∑ s ∈ T, w s) ^ (2 / (n : ℝ)) := hminT
        have h2 := mul_le_mul_of_nonneg_left h1 hmT_pos'.le
        have hrhs : (∑ s ∈ T, w s) *
            ((∑ s ∈ T, w s)⁻¹ * (∑ s ∈ T, w s * ‖x - s‖ ^ 2) -
              c_lam * (∑ s ∈ T, w s) ^ (2 / (n : ℝ))) =
            (∑ s ∈ T, w s * ‖x - s‖ ^ 2) -
              (∑ s ∈ T, w s) * (c_lam * (∑ s ∈ T, w s) ^ (2 / (n : ℝ))) := by
          rw [mul_sub, mul_inv_cancel_left₀ (ne_of_gt hmT_pos')]
        have h3 : (∑ s ∈ T, w s) * KS ≤
            (∑ s ∈ T, w s * ‖x - s‖ ^ 2) -
              (∑ s ∈ T, w s) * (c_lam * (∑ s ∈ T, w s) ^ (2 / (n : ℝ))) := by
          calc
            (∑ s ∈ T, w s) * KS ≤ _ := h2
            _ = _ := hrhs
        rw [hmT_θ] at h3
        linarith
      have hpow_split :
          mS * (1 - θ) * (c_lam * (mS * (1 - θ)) ^ (2 / (n : ℝ))) =
            mS * (1 - θ) ^ α * RS_sq := by
        dsimp [RS_sq, α]
        rw [Real.mul_rpow hmS_pos.le (sub_pos.mpr hθ1).le,
          Real.rpow_add (sub_pos.mpr hθ1), Real.rpow_one]
        ring
      have hsumT : ∑ s ∈ T, w s * ‖x - s‖ ^ 2 = (∑ s ∈ S, w s * ‖x - s‖ ^ 2) - w p * ‖x - p‖ ^ 2 :=
        Finset.sum_erase_eq_sub (f := fun s => w s * ‖x - s‖ ^ 2) hp
      have hbern : 1 - α * θ < (1 - θ) ^ α := bernoulli_rpow_one_sub_strict hα hθ0 hθ1
      have hwp_θ : w p = θ * mS := by dsimp [θ]; field_simp [ne_of_gt hmS_pos]
      have hineq1 : w p * ‖x - p‖ ^ 2 ≤ mS * (1 - (1 - θ) ^ α) * RS_sq + w p * KS := by
        have hmθ : mS * (1 - θ) = mS - w p := by rw [hwp_θ]; ring
        have hlin : mS * (1 - θ) * (c_lam * (mS * (1 - θ)) ^ (2 / (n : ℝ)) + KS) =
            mS * (1 - θ) ^ α * RS_sq + (mS - w p) * KS := by
          rw [mul_add, hpow_split, hmθ]
        have hrng : mS * (1 - (1 - θ) ^ α) * RS_sq = mS * RS_sq - mS * (1 - θ) ^ α * RS_sq := by
          ring
        linarith [hT_mom, hlin, hrng, hsumT, hsumS]
      have hineq2 : mS * (1 - (1 - θ) ^ α) * RS_sq < w p * α * RS_sq := by
        have hlt1 : 1 - (1 - θ) ^ α < θ * α := by linarith
        have hlt2 : mS * (1 - (1 - θ) ^ α) < mS * (θ * α) :=
          mul_lt_mul_of_pos_left hlt1 hmS_pos
        have hlt3 : mS * (1 - (1 - θ) ^ α) * RS_sq < mS * (θ * α) * RS_sq :=
          mul_lt_mul_of_pos_right hlt2 hRS_pos
        rw [hwp_θ]
        linarith
      nlinarith [hwp_pos]
    · rw [Finset.not_nonempty_iff_eq_empty] at hrem
      have hS_eq : S = {p} := by
        ext s
        constructor
        · intro hs
          rw [Finset.mem_singleton]
          by_contra hsp
          have : s ∈ S.erase p := Finset.mem_erase.mpr ⟨hsp, hs⟩
          rw [hrem] at this
          exact Finset.notMem_empty s this
        · intro hs
          rw [Finset.mem_singleton.mp hs]
          exact hp
      have hm_single : mS = w p := by simp [mS, hS_eq]
      have hmom_single : ∑ s ∈ S, w s * ‖x - s‖ ^ 2 = w p * ‖x - p‖ ^ 2 := by simp [hS_eq]
      have hxp : ‖x - p‖ ^ 2 = RS_sq + KS := by
        nlinarith [hsumS, hm_single, hmom_single, hwp_pos]
      nlinarith [hxp, hRS_pos, hα]
  have houter : ∀ q ∈ P, q ∉ S → α * RS_sq + KS < ‖x - q‖ ^ 2 := by
    intro q hqP hqS
    have hwq_pos : 0 < w q := hw q hqP
    let T := insert q S
    have hT_ne : T.Nonempty := Finset.insert_nonempty q S
    have hTP : T ⊆ P := Finset.insert_subset hqP hSP
    let θ : ℝ := w q / mS
    have hθ : 0 < θ := div_pos hwq_pos hmS_pos
    have hmT_eq : ∑ s ∈ T, w s = mS + w q := by
      rw [Finset.sum_insert hqS]
      ring
    have hmT_θ : ∑ s ∈ T, w s = mS * (1 + θ) := by
      rw [hmT_eq]
      dsimp [θ]
      field_simp [ne_of_gt hmS_pos]
    have hminT := hx T hT_ne hTP
    have hmT_pos : 0 < ∑ s ∈ T, w s := by rw [hmT_eq]; linarith
    have hT_mom : mS * (1 + θ) * (c_lam * (mS * (1 + θ)) ^ (2 / (n : ℝ)) + KS) ≤
        ∑ s ∈ T, w s * ‖x - s‖ ^ 2 := by
      have h1 : KS ≤ (∑ s ∈ T, w s)⁻¹ * (∑ s ∈ T, w s * ‖x - s‖ ^ 2) -
          c_lam * (∑ s ∈ T, w s) ^ (2 / (n : ℝ)) := hminT
      have h2 := mul_le_mul_of_nonneg_left h1 hmT_pos.le
      have hrhs : (∑ s ∈ T, w s) *
          ((∑ s ∈ T, w s)⁻¹ * (∑ s ∈ T, w s * ‖x - s‖ ^ 2) -
            c_lam * (∑ s ∈ T, w s) ^ (2 / (n : ℝ))) =
          (∑ s ∈ T, w s * ‖x - s‖ ^ 2) -
            (∑ s ∈ T, w s) * (c_lam * (∑ s ∈ T, w s) ^ (2 / (n : ℝ))) := by
        rw [mul_sub, mul_inv_cancel_left₀ (ne_of_gt hmT_pos)]
      have h3 : (∑ s ∈ T, w s) * KS ≤
          (∑ s ∈ T, w s * ‖x - s‖ ^ 2) -
            (∑ s ∈ T, w s) * (c_lam * (∑ s ∈ T, w s) ^ (2 / (n : ℝ))) := by
        calc
          (∑ s ∈ T, w s) * KS ≤ _ := h2
          _ = _ := hrhs
      rw [hmT_θ] at h3
      linarith
    have hpow_split :
        mS * (1 + θ) * (c_lam * (mS * (1 + θ)) ^ (2 / (n : ℝ))) =
          mS * (1 + θ) ^ α * RS_sq := by
      dsimp [RS_sq, α]
      rw [Real.mul_rpow hmS_pos.le (by linarith), Real.rpow_add (by linarith), Real.rpow_one]
      ring
    have hsumT : ∑ s ∈ T, w s * ‖x - s‖ ^ 2 = w q * ‖x - q‖ ^ 2 + ∑ s ∈ S, w s * ‖x - s‖ ^ 2 :=
      Finset.sum_insert hqS
    have hbern : 1 + α * θ < (1 + θ) ^ α := bernoulli_rpow_one_add_strict hα hθ
    have hwq_θ : w q = θ * mS := by dsimp [θ]; field_simp [ne_of_gt hmS_pos]
    have hineq1 : mS * ((1 + θ) ^ α - 1) * RS_sq + w q * KS ≤ w q * ‖x - q‖ ^ 2 := by
      have hmθ : mS * (1 + θ) = mS + w q := by rw [hwq_θ]; ring
      have hlin : mS * (1 + θ) * (c_lam * (mS * (1 + θ)) ^ (2 / (n : ℝ)) + KS) =
          mS * (1 + θ) ^ α * RS_sq + (mS + w q) * KS := by
        rw [mul_add, hpow_split, hmθ]
      have hrng : mS * ((1 + θ) ^ α - 1) * RS_sq = mS * (1 + θ) ^ α * RS_sq - mS * RS_sq := by
        ring
      linarith [hT_mom, hlin, hrng, hsumT, hsumS]
    have hineq2 : w q * α * RS_sq < mS * ((1 + θ) ^ α - 1) * RS_sq := by
      have hlt1 : θ * α < (1 + θ) ^ α - 1 := by linarith
      have hlt2 : mS * (θ * α) < mS * ((1 + θ) ^ α - 1) :=
        mul_lt_mul_of_pos_left hlt1 hmS_pos
      have hlt3 : mS * (θ * α) * RS_sq < mS * ((1 + θ) ^ α - 1) * RS_sq :=
        mul_lt_mul_of_pos_right hlt2 hRS_pos
      rw [hwq_θ]
      linarith
    nlinarith [hwq_pos]
  refine ⟨hinner, houter, ?_⟩
  intro p hp q hqP hqS
  have hsq_lt : ‖x - p‖ ^ 2 < ‖x - q‖ ^ 2 := (hinner p hp).trans (houter q hqP hqS)
  nlinarith [norm_nonneg (x - p), norm_nonneg (x - q)]

/-- **Exact Outer-Cap Ball-Cut Identity:**
At any point `x ∈ C_λ(S)` (`S.Nonempty`, `S ⊆ P`) on the zero-power sphere `K_λ(x; S) = 0`
(in particular at every exposed outer-cap closure point `x ∈ closure(F_S(λ))`), setting the
quadratic-cap cut radius `s_S = √((1 + 2 / n) * R_S²)`, every `p ∈ S` satisfies `‖x - p‖ < s_S`
and every `q ∈ P \ S` satisfies `s_S < ‖x - q‖`, so `S = P ∩ B(x, s_S) = P ∩ closedBall(x, s_S)`. -/
theorem outer_cap_exact_ball_cut {n : ℕ} (hn : 0 < n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (c_lam : ℝ) (hc : 0 < c_lam)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) (hSP : S ⊆ P)
    (x : EuclideanSpace ℝ (Fin n))
    (hx : ∀ T : Finset (EuclideanSpace ℝ (Fin n)), T.Nonempty → T ⊆ P →
      (∑ p ∈ S, w p)⁻¹ * (∑ p ∈ S, w p * ‖x - p‖ ^ 2) -
        c_lam * (∑ p ∈ S, w p) ^ (2 / (n : ℝ)) ≤
      (∑ p ∈ T, w p)⁻¹ * (∑ p ∈ T, w p * ‖x - p‖ ^ 2) -
        c_lam * (∑ p ∈ T, w p) ^ (2 / (n : ℝ)))
    (hK0 : (∑ p ∈ S, w p)⁻¹ * (∑ p ∈ S, w p * ‖x - p‖ ^ 2) -
      c_lam * (∑ p ∈ S, w p) ^ (2 / (n : ℝ)) = 0) :
    let RS_sq : ℝ := c_lam * (∑ p ∈ S, w p) ^ (2 / (n : ℝ))
    let sS : ℝ := Real.sqrt ((1 + 2 / (n : ℝ)) * RS_sq)
    (∀ p ∈ S, ‖x - p‖ < sS) ∧
    (∀ q ∈ P, q ∉ S → sS < ‖x - q‖) ∧
    S = P.filter (fun p => ‖x - p‖ < sS) ∧
    S = P.filter (fun p => ‖x - p‖ ≤ sS) := by
  classical
  intro RS_sq sS
  have hmain := laguerre_cell_ball_cut_support_and_exclusion hn P w hw c_lam hc S hS hSP x hx
  have hmS_pos : 0 < ∑ p ∈ S, w p := sum_pos_of_mem S w hS (fun p hp => hw p (hSP hp))
  have hRS_pos : 0 < RS_sq := mul_pos hc (Real.rpow_pos_of_pos hmS_pos _)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsS_sq_pos : 0 < (1 + 2 / (n : ℝ)) * RS_sq := by positivity
  have hsS_pos : 0 < sS := Real.sqrt_pos.mpr hsS_sq_pos
  have hsS_sq : sS ^ 2 = (1 + 2 / (n : ℝ)) * RS_sq := Real.sq_sqrt hsS_sq_pos.le
  have hin : ∀ p ∈ S, ‖x - p‖ < sS := by
    intro p hp
    have hlt := hmain.1 p hp
    rw [hK0, add_zero, ← hsS_sq] at hlt
    nlinarith [norm_nonneg (x - p), hsS_pos]
  have hout : ∀ q ∈ P, q ∉ S → sS < ‖x - q‖ := by
    intro q hqP hqS
    have hgt := hmain.2.1 q hqP hqS
    rw [hK0, add_zero, ← hsS_sq] at hgt
    nlinarith [norm_nonneg (x - q), hsS_pos]
  refine ⟨hin, hout, ?_, ?_⟩
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · intro hp
      exact ⟨hSP hp, hin p hp⟩
    · rintro ⟨hpP, hlt⟩
      by_contra hpS
      exact lt_asymm hlt (hout p hpP hpS)
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · intro hp
      exact ⟨hSP hp, (hin p hp).le⟩
    · rintro ⟨hpP, hle⟩
      by_contra hpS
      exact not_lt_of_ge hle (hout p hpP hpS)

/-- Purely metric ball-cut disjointness: any two incomparable subsets `S₁, S₂ ⊆ P` have empty
intersection on their strict spherical-separation regions
`{x | ∀ p ∈ S, ∀ q ∈ P, q ∉ S → ‖x - p‖ < ‖x - q‖}`! -/
theorem incomparable_ball_cut_cells_empty_inter {E : Type*} [SeminormedAddCommGroup E]
    (P S₁ S₂ : Finset E) (hS₁P : S₁ ⊆ P) (hS₂P : S₂ ⊆ P)
    (hinc : ¬(S₁ ⊆ S₂) ∧ ¬(S₂ ⊆ S₁)) :
    {x : E | ∀ p ∈ S₁, ∀ q ∈ P, q ∉ S₁ → ‖x - p‖ < ‖x - q‖} ∩
      {x : E | ∀ p ∈ S₂, ∀ q ∈ P, q ∉ S₂ → ‖x - p‖ < ‖x - q‖} = ∅ := by
  obtain ⟨p, hp₁, hp₂⟩ := Finset.not_subset.mp hinc.1
  obtain ⟨q, hq₂, hq₁⟩ := Finset.not_subset.mp hinc.2
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx₁ hx₂
  exact lt_asymm (hx₁ p hp₁ q (hS₂P hq₂) hq₁) (hx₂ q hq₂ p (hS₁P hp₁) hp₂)

end FlagNerveAndBallCuts

/-! ## 3. Minty–Brenier Subdifferential / Ray-Contraction Inclusion `T_θ(U_q) ⊆ U_q` on `[0, 2]` -/

section RayContraction

/-- Exact norm-scaling identity for the ray-contraction / reflection map
`T_θ(c, x) = (1 - θ) • x + θ • c = x + θ • (c - x)` around center `c`:
`‖((1 - θ) • x + θ • c) - c‖ = |1 - θ| * ‖x - c‖`. -/
theorem rayContraction_norm_sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c x : E) (θ : ℝ) :
    ‖((1 - θ) • x + θ • c) - c‖ = |1 - θ| * ‖x - c‖ := by
  have h : ((1 - θ) • x + θ • c) - c = (1 - θ) • (x - c) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [h, norm_smul, Real.norm_eq_abs]

/-- Equivalent `x + θ • (c - x)` form of the ray-contraction map. -/
theorem rayContraction_eq_add_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c x : E) (θ : ℝ) :
    (1 - θ) • x + θ • c = x + θ • (c - x) := by
  rw [sub_smul, smul_sub, one_smul]
  abel

/-- For every `θ ∈ [0, 2]`, `|1 - θ| ≤ 1`, so `‖((1 - θ) • x + θ • c) - c‖ ≤ ‖x - c‖`. -/
theorem rayContraction_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c x : E) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 2) :
    ‖((1 - θ) • x + θ • c) - c‖ ≤ ‖x - c‖ := by
  rw [rayContraction_norm_sub]
  have habs : |1 - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  nlinarith [norm_nonneg (x - c)]

/-- Single-ball open inclusion: if `x ∈ Metric.ball c r` and `θ ∈ [0, 2]`, then
`(1 - θ) • x + θ • c ∈ Metric.ball c r` (including `θ = 1` collapsing to `c` and `θ = 2`
reflecting `x` across `c` to `2 • c - x`). -/
theorem rayContraction_mem_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c x : E) (r : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 2)
    (hx : x ∈ Metric.ball c r) :
    (1 - θ) • x + θ • c ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
  exact (rayContraction_norm_sub_le c x hθ).trans_lt hx

/-- Single-ball closed inclusion: if `x ∈ Metric.closedBall c r` and `θ ∈ [0, 2]`, then
`(1 - θ) • x + θ • c ∈ Metric.closedBall c r`. -/
theorem rayContraction_mem_closedBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c x : E) (r : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 2)
    (hx : x ∈ Metric.closedBall c r) :
    (1 - θ) • x + θ • c ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  exact (rayContraction_norm_sub_le c x hθ).trans hx

/-- **Ray-Contraction Inclusion `T_θ(U) ⊆ U` for Any Open Ball Union:**
For any indexed family of open Euclidean balls `U = ⋃ i ∈ I, Metric.ball (c i) (r i)` in
`EuclideanSpace ℝ (Fin n)`, any `i ∈ I`, any `x ∈ Metric.ball (c i) (r i)`, and every
`θ ∈ Set.Icc (0: ℝ) 2`, both `(1 - θ) • x + θ • c i ∈ U` and `x + θ • (c i - x) ∈ U`. -/
theorem rayContraction_mem_biUnion_ball {n : ℕ} {ι : Type*}
    (I : Set ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    {i : ι} (hi : i ∈ I) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (c i) (r i))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 2) :
    (1 - θ) • x + θ • c i ∈ (⋃ j ∈ I, Metric.ball (c j) (r j)) ∧
      x + θ • (c i - x) ∈ (⋃ j ∈ I, Metric.ball (c j) (r j)) := by
  have hmem : (1 - θ) • x + θ • c i ∈ Metric.ball (c i) (r i) :=
    rayContraction_mem_ball (c i) x (r i) hθ hx
  refine ⟨Set.mem_biUnion hi hmem, ?_⟩
  rw [← rayContraction_eq_add_smul_sub]
  exact Set.mem_biUnion hi hmem

/-- Closed-ball union version of `rayContraction_mem_biUnion_ball` on `EuclideanSpace ℝ (Fin n)`
for `θ ∈ Set.Icc (0: ℝ) 2`. -/
theorem rayContraction_mem_biUnion_closedBall {n : ℕ} {ι : Type*}
    (I : Set ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    {i : ι} (hi : i ∈ I) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (c i) (r i))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 2) :
    (1 - θ) • x + θ • c i ∈ (⋃ j ∈ I, Metric.closedBall (c j) (r j)) ∧
      x + θ • (c i - x) ∈ (⋃ j ∈ I, Metric.closedBall (c j) (r j)) := by
  have hmem : (1 - θ) • x + θ • c i ∈ Metric.closedBall (c i) (r i) :=
    rayContraction_mem_closedBall (c i) x (r i) hθ hx
  refine ⟨Set.mem_biUnion hi hmem, ?_⟩
  rw [← rayContraction_eq_add_smul_sub]
  exact Set.mem_biUnion hi hmem

/-- **Laguerre Transport Selector Image Inclusion `T_θ '' U ⊆ U` on `[0, 2]`:**
For any ball union `U = ⋃ i ∈ I, Metric.ball (c i) (r i)` and any active-cell selector
`idx: ℝⁿ → ι` assigning to each `x ∈ U` an active index `idx x ∈ I` with
`x ∈ Metric.ball (c (idx x)) (r (idx x))`, the coupled ray map
`T_θ(x) = (1 - θ) • x + θ • c (idx x)` satisfies `T_θ '' U ⊆ U` for every `θ ∈ [0, 2]`. -/
theorem rayContraction_transport_image_subset {n : ℕ} {ι : Type*}
    (I : Set ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (idx : EuclideanSpace ℝ (Fin n) → ι)
    (hidx : ∀ x ∈ (⋃ i ∈ I, Metric.ball (c i) (r i)),
      idx x ∈ I ∧ x ∈ Metric.ball (c (idx x)) (r (idx x)))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 2) :
    (fun x : EuclideanSpace ℝ (Fin n) => (1 - θ) • x + θ • c (idx x)) ''
        (⋃ i ∈ I, Metric.ball (c i) (r i)) ⊆
      ⋃ i ∈ I, Metric.ball (c i) (r i) := by
  rintro y ⟨x, hxU, rfl⟩
  rcases hidx x hxU with ⟨hi, hxb⟩
  exact (rayContraction_mem_biUnion_ball I c r hi hxb hθ).1

/-- **Exact Quadratic Subdifferential Drop Identity:**
In any real inner product space, for any finite active set `σ`, centers `c: ι → E`, weights
`w: ι → ℝ`, affine weights `α: ι → ℝ` with `∑ i ∈ σ, α i = 1`, convex/affine combination
`v = ∑ i ∈ σ, α i • c i`, point `x: E`, and `θ: ℝ`,
`∑ i ∈ σ, α i * powerValue (c i) (w i) ((1 - θ) • x + θ • v)`
`= (∑ i ∈ σ, α i * powerValue (c i) (w i) x) - θ * (2 - θ) * ‖v - x‖²`. -/
theorem subdiff_rayContraction_powerValue_sum
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (σ : Finset ι) (c : ι → E) (w α : ι → ℝ)
    (hα_sum : ∑ i ∈ σ, α i = 1) (x : E) (θ : ℝ) :
    let v : E := ∑ i ∈ σ, α i • c i
    ∑ i ∈ σ, α i * powerValue (c i) (w i) ((1 - θ) • x + θ • v) =
      (∑ i ∈ σ, α i * powerValue (c i) (w i) x) - θ * (2 - θ) * ‖v - x‖ ^ 2 := by
  intro v
  have hshift : ∀ i ∈ σ,
      ((1 - θ) • x + θ • v) - c i = (x - c i) + θ • (v - x) := by
    intro i _
    rw [sub_smul, smul_sub, one_smul]
    abel
  have hexpand : ∀ i ∈ σ,
      α i * powerValue (c i) (w i) ((1 - θ) • x + θ • v) =
        α i * powerValue (c i) (w i) x +
          2 * θ * ⟪α i • (x - c i), v - x⟫_ℝ +
          α i * (θ ^ 2 * ‖v - x‖ ^ 2) := by
    intro i hi
    dsimp [powerValue]
    rw [hshift i hi, @norm_add_sq_real E _ _ (x - c i) (θ • (v - x)),
      real_inner_smul_right, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hsum_vec : ∑ i ∈ σ, α i • (x - c i) = x - v := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hα_sum, one_smul, v]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← sum_inner, hsum_vec, ← Finset.sum_mul, hα_sum, one_mul]
  have hinner_self : ⟪x - v, v - x⟫_ℝ = -‖v - x‖ ^ 2 := by
    have : x - v = -(v - x) := by abel
    rw [this, inner_neg_left, real_inner_self_eq_norm_sq]
  rw [hinner_self]
  ring

/-- **Universal Subdifferential Inclusion Across Laguerre Walls, Ridges, & Vertices:**
On `EuclideanSpace ℝ (Fin n)`, if `σ` is a nonempty finite set of active indices at `x` with
`∀ i ∈ σ, x ∈ Metric.ball (c i) (r i)` (e.g. the winning Laguerre chain `ℐ_λ(x)` at `x ∈ U_q`),
`v = ∑ i ∈ σ, α i • c i` is any convex combination (`α i ≥ 0`, `∑ i ∈ σ, α i = 1`), and
`θ ∈ [0, 2]`, then `(1 - θ) • x + θ • v ∈ ⋃ i ∈ σ, Metric.ball (c i) (r i)`. -/
theorem subdiff_rayContraction_mem_biUnion_ball {n : ℕ} {ι : Type*}
    (σ : Finset ι)
    (c : ι → EuclideanSpace ℝ (Fin n)) (r α : ι → ℝ)
    (hα_nonneg : ∀ i ∈ σ, 0 ≤ α i) (hα_sum : ∑ i ∈ σ, α i = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i ∈ σ, x ∈ Metric.ball (c i) (r i))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 2) :
    let v : EuclideanSpace ℝ (Fin n) := ∑ i ∈ σ, α i • c i
    (1 - θ) • x + θ • v ∈ ⋃ i ∈ σ, Metric.ball (c i) (r i) := by
  intro v
  have hr_pos : ∀ i ∈ σ, 0 < r i := by
    intro i hi
    have hdist : dist x (c i) < r i := Metric.mem_ball.mp (hx i hi)
    exact lt_of_le_of_lt dist_nonneg hdist
  have hpv_neg : ∀ i ∈ σ, powerValue (c i) (r i ^ 2) x < 0 := by
    intro i hi
    dsimp [powerValue]
    have hdist : ‖x - c i‖ < r i := by simpa [dist_eq_norm] using Metric.mem_ball.mp (hx i hi)
    have hr0 : 0 < r i := hr_pos i hi
    nlinarith [norm_nonneg (x - c i)]
  have hsum_x_neg : ∑ i ∈ σ, α i * powerValue (c i) (r i ^ 2) x < 0 := by
    by_contra hge
    push Not at hge
    have hall0 : ∀ i ∈ σ, α i * powerValue (c i) (r i ^ 2) x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos
        (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hα_nonneg i hi) (hpv_neg i hi).le)).mp
        (le_antisymm
          (Finset.sum_nonpos (fun i hi =>
            mul_nonpos_of_nonneg_of_nonpos (hα_nonneg i hi) (hpv_neg i hi).le))
          hge)
    have hα0 : ∀ i ∈ σ, α i = 0 := by
      intro i hi
      rcases mul_eq_zero.mp (hall0 i hi) with h0 | hpv0
      · exact h0
      · exact absurd hpv0 (ne_of_lt (hpv_neg i hi))
    have : (∑ i ∈ σ, α i) = 0 := Finset.sum_eq_zero hα0
    linarith
  have hdrop : θ * (2 - θ) * ‖v - x‖ ^ 2 ≥ 0 := by
    have h1 : 0 ≤ θ := hθ.1
    have h2 : 0 ≤ 2 - θ := by linarith [hθ.2]
    positivity
  have hsum_y_neg :
      ∑ i ∈ σ, α i * powerValue (c i) (r i ^ 2) ((1 - θ) • x + θ • v) < 0 := by
    rw [subdiff_rayContraction_powerValue_sum σ c (fun i => r i ^ 2) α hα_sum x θ]
    linarith
  have hex : ∃ i ∈ σ, powerValue (c i) (r i ^ 2) ((1 - θ) • x + θ • v) < 0 := by
    by_contra hall_ge
    push Not at hall_ge
    have hnonneg :
        0 ≤ ∑ i ∈ σ, α i * powerValue (c i) (r i ^ 2) ((1 - θ) • x + θ • v) :=
      Finset.sum_nonneg (fun i hi => mul_nonneg (hα_nonneg i hi) (hall_ge i hi))
    linarith
  rcases hex with ⟨i, hi, hpv_y⟩
  refine Set.mem_biUnion hi ?_
  rw [Metric.mem_ball, dist_eq_norm]
  dsimp [powerValue] at hpv_y
  have hr0 : 0 < r i := hr_pos i hi
  nlinarith [norm_nonneg (((1 - θ) • x + θ • v) - c i)]

/-- **`(1 - θ)`-Strong Monotonicity and Global Disjointness on `[0, 1)`:**
Whenever `v₁ = ∑ i ∈ σ₁, α₁ i • c i` and `v₂ = ∑ j ∈ σ₂, α₂ j • c j` are convex combinations of
Laguerre minimizers at `x₁` and `x₂` respectively, `⟪v₁ - v₂, x₁ - x₂⟫_ℝ ≥ 0`, and for every
`θ ∈ [0, 1)`:
`⟪((1 - θ) • x₁ + θ • v₁) - ((1 - θ) • x₂ + θ • v₂), x₁ - x₂⟫_ℝ ≥ (1 - θ) * ‖x₁ - x₂‖²`,
forcing `(1 - θ) • x₁ + θ • v₁ ≠ (1 - θ) • x₂ + θ • v₂` whenever `x₁ ≠ x₂`. -/
theorem subdiff_rayContraction_strong_monotone_and_injective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (σ₁ σ₂ : Finset ι) (c : ι → E) (w α₁ α₂ : ι → ℝ)
    (hα₁_nonneg : ∀ i ∈ σ₁, 0 ≤ α₁ i) (hα₁_sum : ∑ i ∈ σ₁, α₁ i = 1)
    (hα₂_nonneg : ∀ j ∈ σ₂, 0 ≤ α₂ j) (hα₂_sum : ∑ j ∈ σ₂, α₂ j = 1)
    {x₁ x₂ : E}
    (hmin₁ : ∀ i ∈ σ₁, ∀ j ∈ σ₂, powerValue (c i) (w i) x₁ ≤ powerValue (c j) (w j) x₁)
    (hmin₂ : ∀ j ∈ σ₂, ∀ i ∈ σ₁, powerValue (c j) (w j) x₂ ≤ powerValue (c i) (w i) x₂)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    let v₁ : E := ∑ i ∈ σ₁, α₁ i • c i
    let v₂ : E := ∑ j ∈ σ₂, α₂ j • c j
    0 ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ ∧
      (1 - θ) * ‖x₁ - x₂‖ ^ 2 ≤
        ⟪((1 - θ) • x₁ + θ • v₁) - ((1 - θ) • x₂ + θ • v₂), x₁ - x₂⟫_ℝ ∧
      (x₁ ≠ x₂ → (1 - θ) • x₁ + θ • v₁ ≠ (1 - θ) • x₂ + θ • v₂) := by
  intro v₁ v₂
  have hpair : ∀ i ∈ σ₁, ∀ j ∈ σ₂, 0 ≤ ⟪c i - c j, x₁ - x₂⟫_ℝ := by
    intro i hi j hj
    have h1 := hmin₁ i hi j hj
    have h2 := hmin₂ j hj i hi
    dsimp [powerValue] at h1 h2
    rw [@norm_sub_sq_real E _ _ x₁ (c i), @norm_sub_sq_real E _ _ x₁ (c j)] at h1
    rw [@norm_sub_sq_real E _ _ x₂ (c j), @norm_sub_sq_real E _ _ x₂ (c i)] at h2
    have h3 : 0 ≤ 2 * (⟪x₁, c i⟫_ℝ - ⟪x₁, c j⟫_ℝ - ⟪x₂, c i⟫_ℝ + ⟪x₂, c j⟫_ℝ) := by linarith
    have h4 : ⟪c i - c j, x₁ - x₂⟫_ℝ =
        ⟪x₁, c i⟫_ℝ - ⟪x₁, c j⟫_ℝ - ⟪x₂, c i⟫_ℝ + ⟪x₂, c j⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (c i) x₁,
        real_inner_comm (c i) x₂, real_inner_comm (c j) x₁, real_inner_comm (c j) x₂]
      ring
    linarith
  have hv_diff : v₁ - v₂ = ∑ i ∈ σ₁, ∑ j ∈ σ₂, (α₁ i * α₂ j) • (c i - c j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul,
      hα₁_sum, hα₂_sum, one_smul, v₁, v₂]
  have hmono : 0 ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ := by
    rw [hv_diff, sum_inner]
    refine Finset.sum_nonneg (fun i hi => ?_)
    rw [sum_inner]
    refine Finset.sum_nonneg (fun j hj => ?_)
    rw [real_inner_smul_left]
    exact mul_nonneg (mul_nonneg (hα₁_nonneg i hi) (hα₂_nonneg j hj)) (hpair i hi j hj)
  have hstrong :
      (1 - θ) * ‖x₁ - x₂‖ ^ 2 ≤
        ⟪((1 - θ) • x₁ + θ • v₁) - ((1 - θ) • x₂ + θ • v₂), x₁ - x₂⟫_ℝ := by
    have hdecomp :
        ((1 - θ) • x₁ + θ • v₁) - ((1 - θ) • x₂ + θ • v₂) =
          (1 - θ) • (x₁ - x₂) + θ • (v₁ - v₂) := by
      simp only [smul_sub]
      abel
    rw [hdecomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    nlinarith [hθ.1]
  refine ⟨hmono, hstrong, ?_⟩
  intro hne heq
  rw [heq, sub_self, inner_zero_left] at hstrong
  have hpos : 0 < (1 - θ) * ‖x₁ - x₂‖ ^ 2 :=
    mul_pos (sub_pos.mpr hθ.2) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith

end RayContraction

/-! ## 4. Universal Outer-Cap Star-Cone Disjointness `K_i ∩ K_j = ∅` -/

section OuterCapStarCones

/-- Core normed-space radial-ray non-crossing lemma (covering both strict and tie-broken outer caps):
if `‖x₁ - c₁‖ = r₁`, `‖x₂ - c₂‖ = r₂`, `r₂ ≤ ‖x₁ - c₂‖`, and `r₁ < ‖x₂ - c₁‖`, then for every
`s₁, s₂ ∈ (0, 1]`, `c₁ + s₁ • (x₁ - c₁) ≠ c₂ + s₂ • (x₂ - c₂)`. -/
theorem starCone_ray_ne_of_one_strict
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c₁ c₂ x₁ x₂ : E} {r₁ r₂ s₁ s₂ : ℝ}
    (hx₁ : ‖x₁ - c₁‖ = r₁) (hx₂ : ‖x₂ - c₂‖ = r₂)
    (hexp₁ : r₂ ≤ ‖x₁ - c₂‖) (hexp₂ : r₁ < ‖x₂ - c₁‖)
    (hs₁ : s₁ ∈ Set.Ioc (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioc (0 : ℝ) 1) :
    c₁ + s₁ • (x₁ - c₁) ≠ c₂ + s₂ • (x₂ - c₂) := by
  intro hy
  let y : E := c₁ + s₁ • (x₁ - c₁)
  have hy2 : y = c₂ + s₂ • (x₂ - c₂) := hy
  have hx₁y : x₁ - y = (1 - s₁) • (x₁ - c₁) := by
    dsimp [y]
    rw [sub_smul, one_smul]
    abel
  have hyc₂ : y - c₂ = s₂ • (x₂ - c₂) := by
    rw [hy2, add_sub_cancel_left]
  have hx₂y : x₂ - y = (1 - s₂) • (x₂ - c₂) := by
    rw [hy2, sub_smul, one_smul]
    abel
  have hyc₁ : y - c₁ = s₁ • (x₁ - c₁) := by
    dsimp [y]
    rw [add_sub_cancel_left]
  have h1 : r₂ ≤ (1 - s₁) * r₁ + s₂ * r₂ := by
    have hsplit : x₁ - c₂ = (x₁ - y) + (y - c₂) := by abel
    calc
      r₂ ≤ ‖x₁ - c₂‖ := hexp₁
      _ = ‖(x₁ - y) + (y - c₂)‖ := by rw [hsplit]
      _ ≤ ‖x₁ - y‖ + ‖y - c₂‖ := norm_add_le _ _
      _ = ‖(1 - s₁) • (x₁ - c₁)‖ + ‖s₂ • (x₂ - c₂)‖ := by rw [hx₁y, hyc₂]
      _ = |1 - s₁| * r₁ + |s₂| * r₂ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, hx₁, hx₂]
      _ = (1 - s₁) * r₁ + s₂ * r₂ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs₁.2), abs_of_nonneg hs₂.1.le]
  have h2 : r₁ < (1 - s₂) * r₂ + s₁ * r₁ := by
    have hsplit : x₂ - c₁ = (x₂ - y) + (y - c₁) := by abel
    calc
      r₁ < ‖x₂ - c₁‖ := hexp₂
      _ = ‖(x₂ - y) + (y - c₁)‖ := by rw [hsplit]
      _ ≤ ‖x₂ - y‖ + ‖y - c₁‖ := norm_add_le _ _
      _ = ‖(1 - s₂) • (x₂ - c₂)‖ + ‖s₁ • (x₁ - c₁)‖ := by rw [hx₂y, hyc₁]
      _ = |1 - s₂| * r₂ + |s₁| * r₁ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, hx₂, hx₁]
      _ = (1 - s₂) * r₂ + s₁ * r₁ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs₂.2), abs_of_nonneg hs₁.1.le]
  linarith

/-- Equivalence of the two affine ray parameterizations `c + s • (x - c)` and
`(1 - s) • c + s • x`. -/
theorem starCone_ray_eq_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c x : E) (s : ℝ) :
    c + s • (x - c) = (1 - s) • c + s • x := by
  rw [smul_sub, sub_smul, one_smul]
  abel

/-- **Universal Outer-Cap Star-Cone Disjointness and Ball-Union Containment:**
For any indexed family `I` (in particular any finite family `I: Finset ι`) of open Euclidean
balls `U = ⋃ i ∈ I, Metric.ball (c i) (r i)` in `EuclideanSpace ℝ (Fin n)` with positive radii
`r i > 0` (`i ∈ I`), let
`F i = Metric.sphere (c i) (r i) \ ⋃ (j ∈ I) (_: j ≠ i), Metric.closedBall (c j) (r j)`
be the strictly exposed outer spherical cap of ball `i`, and define the open radial sector cone
`K i = {y | ∃ x ∈ F i, ∃ s ∈ Set.Ioo (0: ℝ) 1, y = c i + s • (x - c i)}`
(`= {(1 - s) • c i + s • x: x ∈ F i, s ∈ (0, 1)}`).
Then — even when `c i` lies outside its own Laguerre cell so rays of `K i` cross internal walls —
1. `K i ⊆ Metric.ball (c i) (r i)` for every `i ∈ I`,
2. `(⋃ i ∈ I, K i) ⊆ ⋃ i ∈ I, Metric.ball (c i) (r i)`, and
3. for every `i ∈ I` and `j ∈ I` with `i ≠ j`, `Disjoint (K i) (K j)` and `K i ∩ K j = ∅`! -/
theorem outer_cap_star_cones_disjoint_and_subset {n : ℕ} {ι : Type*}
    (I : Set ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i ∈ I, Metric.ball (c i) (r i)
    let F (i : ι) : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.sphere (c i) (r i) \ ⋃ j ∈ I \ {i}, Metric.closedBall (c j) (r j)
    let K (i : ι) : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | ∃ x ∈ F i, ∃ s ∈ Set.Ioo (0 : ℝ) 1, y = c i + s • (x - c i)}
    (∀ i ∈ I, K i ⊆ Metric.ball (c i) (r i)) ∧
    (⋃ i ∈ I, K i) ⊆ U ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j) ∧ K i ∩ K j = ∅) := by
  intro U F K
  have hK_ball : ∀ i ∈ I, K i ⊆ Metric.ball (c i) (r i) := by
    rintro i hi y ⟨x, hxF, s, hs, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs.1]
    have hnorm : ‖x - c i‖ = r i := by simpa [dist_eq_norm] using hxF.1
    rw [hnorm]
    exact mul_lt_of_lt_one_left (hr i hi) hs.2
  have hK_union : (⋃ i ∈ I, K i) ⊆ U :=
    Set.iUnion₂_mono (fun i hi => hK_ball i hi)
  refine ⟨hK_ball, hK_union, ?_⟩
  intro i hi j hj hij
  have hinter : K i ∩ K j = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨x₁, hx₁F, s₁, hs₁, rfl⟩ ⟨x₂, hx₂F, s₂, hs₂, hy₂⟩
    have hx₁_sph : ‖x₁ - c i‖ = r i := by simpa [dist_eq_norm] using hx₁F.1
    have hx₂_sph : ‖x₂ - c j‖ = r j := by simpa [dist_eq_norm] using hx₂F.1
    have hx₁_not : x₁ ∉ Metric.closedBall (c j) (r j) := by
      intro hmem
      exact hx₁F.2 (Set.mem_biUnion ⟨hj, hij.symm⟩ hmem)
    have hx₂_not : x₂ ∉ Metric.closedBall (c i) (r i) := by
      intro hmem
      exact hx₂F.2 (Set.mem_biUnion ⟨hi, hij⟩ hmem)
    have hexp₁ : r j < ‖x₁ - c j‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx₁_not
    have hexp₂ : r i < ‖x₂ - c i‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx₂_not
    exact starCone_ray_ne_of_one_strict hx₁_sph hx₂_sph hexp₁.le hexp₂
      ⟨hs₁.1, hs₁.2.le⟩ ⟨hs₂.1, hs₂.2.le⟩ hy₂
  exact ⟨Set.disjoint_iff_inter_eq_empty.mpr hinter, hinter⟩

/-- Explicit `Finset`-indexed specialization of `outer_cap_star_cones_disjoint_and_subset`
using the `(1 - s) • c i + s • x` convex-combination cone presentation. -/
theorem finset_outer_cap_star_cones_disjoint_and_subset {n : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i ∈ I, Metric.ball (c i) (r i)
    let F (i : ι) : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.sphere (c i) (r i) \ ⋃ j ∈ I.erase i, Metric.closedBall (c j) (r j)
    let K (i : ι) : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | ∃ x ∈ F i, ∃ s ∈ Set.Ioo (0 : ℝ) 1, y = (1 - s) • c i + s • x}
    (∀ i ∈ I, K i ⊆ Metric.ball (c i) (r i)) ∧
    (⋃ i ∈ I, K i) ⊆ U ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j) ∧ K i ∩ K j = ∅) := by
  intro U F K
  have hmain := outer_cap_star_cones_disjoint_and_subset (I : Set ι) c r
    (fun i hi => hr i (Finset.mem_coe.mp hi))
  have hF_eq : ∀ i : ι,
      F i = Metric.sphere (c i) (r i) \
        ⋃ j ∈ (I : Set ι) \ {i}, Metric.closedBall (c j) (r j) := by
    intro i
    ext x
    simp [F, Finset.mem_erase, and_comm]
  have hK_eq : ∀ i : ι,
      K i = {y | ∃ x ∈ Metric.sphere (c i) (r i) \
        ⋃ j ∈ (I : Set ι) \ {i}, Metric.closedBall (c j) (r j),
        ∃ s ∈ Set.Ioo (0 : ℝ) 1, y = c i + s • (x - c i)} := by
    intro i
    ext y
    simp only [K, hF_eq i, Set.mem_ofPred_eq, starCone_ray_eq_convex_comb]
  refine ⟨fun i hi => by rw [hK_eq i]; exact hmain.1 i hi, ?_, ?_⟩
  · intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, hyi⟩
    rw [hK_eq i] at hyi
    exact hmain.2.1 (Set.mem_biUnion hi hyi)
  · intro i hi j hj hij
    rw [hK_eq i, hK_eq j]
    exact hmain.2.2 i hi j hj hij

/-- Identification of the exposed outer cap `F_i = ∂B(c_i, r_i) \ ⋃_{j ≠ i} closedBall(c_j, r_j)`
with the strict Aurenhammer power-cell boundary `{x ∈ ∂B(c_i, r_i) | ∀ j ∈ I \ {i}, π_i(x) < π_j(x)}`
whenever `r_j ≥ 0`. -/
theorem outer_cap_eq_strict_powerCell_sphere {E : Type*} [SeminormedAddCommGroup E]
    {ι : Type*} (I : Set ι) (c : ι → E) (r : ι → ℝ) (hr : ∀ j ∈ I, 0 ≤ r j) (i : ι) :
    Metric.sphere (c i) (r i) \ (⋃ j ∈ I \ {i}, Metric.closedBall (c j) (r j)) =
      {x ∈ Metric.sphere (c i) (r i) |
        ∀ j ∈ I, j ≠ i → powerValue (c i) (r i ^ 2) x < powerValue (c j) (r j ^ 2) x} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and,
    Set.mem_ofPred_eq, powerValue]
  refine and_congr_right (fun hx_sph => ?_)
  have hx_norm : ‖x - c i‖ = r i := by simpa [dist_eq_norm] using hx_sph
  constructor
  · intro hnot j hj hij
    have hnotin : x ∉ Metric.closedBall (c j) (r j) := hnot j ⟨hj, hij⟩
    have hgt : r j < ‖x - c j‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hnotin
    have hrj : 0 ≤ r j := hr j hj
    rw [hx_norm, sub_self]
    nlinarith [norm_nonneg (x - c j)]
  · intro hlt j ⟨hj, hij⟩ hmem
    have hle : ‖x - c j‖ ≤ r j := by simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    have hpv := hlt j hj hij
    rw [hx_norm, sub_self] at hpv
    nlinarith [norm_nonneg (x - c j), hr j hj]

/-- **Tie-Broken Outer-Boundary Star-Cones:**
For any finite linearly ordered index set `I: Finset ι` of open Euclidean balls
`U = ⋃ i ∈ I, Metric.ball (c i) (r i)` with `r i > 0`, breaking boundary sphere ties
`‖x - c_i‖ = r_i` and `‖x - c_j‖ = r_j` by `<` defines outer caps `F_tie i` that cover 100% of
`frontier U` (`frontier U ⊆ ⋃ i ∈ I, F_tie i`) while keeping the radial cones `K_tie i`
strictly pairwise disjoint (`K_tie i ∩ K_tie j = ∅` for `i ≠ j`) and contained in `U`! -/
theorem tie_broken_outer_cap_star_cones_disjoint_and_cover_frontier
    {n : ℕ} {ι : Type*} [LinearOrder ι]
    (I : Finset ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i ∈ I, Metric.ball (c i) (r i)
    let F_tie (i : ι) : Set (EuclideanSpace ℝ (Fin n)) :=
      {x ∈ Metric.sphere (c i) (r i) |
        (∀ j ∈ I, x ∉ Metric.ball (c j) (r j)) ∧
        (∀ j ∈ I, j < i → x ∉ Metric.closedBall (c j) (r j))}
    let K_tie (i : ι) : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | ∃ x ∈ F_tie i, ∃ s ∈ Set.Ioo (0 : ℝ) 1, y = (1 - s) • c i + s • x}
    frontier U ⊆ (⋃ i ∈ I, F_tie i) ∧
    (⋃ i ∈ I, K_tie i) ⊆ U ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K_tie i) (K_tie j) ∧ K_tie i ∩ K_tie j = ∅) := by
  classical
  intro U F_tie K_tie
  have hfront : frontier U ⊆ ⋃ i ∈ I, F_tie i := by
    intro x hx
    have hx_open : IsOpen U := isOpen_biUnion (fun i _ => Metric.isOpen_ball)
    rw [hx_open.frontier_eq] at hx
    rcases hx with ⟨hx_cl, hx_notU⟩
    have hcl_sub : closure U ⊆ ⋃ i ∈ I, Metric.closedBall (c i) (r i) := by
      have hclosed : IsClosed (⋃ i ∈ I, Metric.closedBall (c i) (r i)) :=
        I.finite_toSet.isClosed_biUnion (fun i _ => Metric.isClosed_closedBall)
      exact closure_minimal (Set.iUnion₂_mono (fun i _ => Metric.ball_subset_closedBall)) hclosed
    have hx_cb : x ∈ ⋃ i ∈ I, Metric.closedBall (c i) (r i) := hcl_sub hx_cl
    rcases Set.mem_iUnion₂.mp hx_cb with ⟨i₁, hi₁, hxi₁⟩
    let S : Finset ι := I.filter (fun j => x ∈ Metric.closedBall (c j) (r j))
    have hS_ne : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, hxi₁⟩⟩
    let i₀ : ι := S.min' hS_ne
    have hi₀S : i₀ ∈ S := Finset.min'_mem S hS_ne
    rcases Finset.mem_filter.mp hi₀S with ⟨hi₀I, hxi₀_cb⟩
    have hnot_ball : ∀ j ∈ I, x ∉ Metric.ball (c j) (r j) :=
      fun j hj hjb => hx_notU (Set.mem_biUnion hj hjb)
    have hxi₀_sph : x ∈ Metric.sphere (c i₀) (r i₀) := by
      rw [Metric.mem_sphere]
      exact le_antisymm (Metric.mem_closedBall.mp hxi₀_cb)
        (not_lt.mp (Metric.mem_ball.not.mp (hnot_ball i₀ hi₀I)))
    refine Set.mem_biUnion hi₀I ⟨hxi₀_sph, hnot_ball, ?_⟩
    intro j hjI hj_lt hj_cb
    exact not_le_of_gt hj_lt (Finset.min'_le S j (Finset.mem_filter.mpr ⟨hjI, hj_cb⟩))
  have hK_sub : (⋃ i ∈ I, K_tie i) ⊆ U := by
    rintro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, x, hxF, s, hs, rfl⟩
    refine Set.mem_biUnion hi ?_
    rw [← starCone_ray_eq_convex_comb, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    have hnorm : ‖x - c i‖ = r i := by simpa [dist_eq_norm] using hxF.1
    rw [hnorm]
    exact mul_lt_of_lt_one_left (hr i hi) hs.2
  refine ⟨hfront, hK_sub, ?_⟩
  intro i hi j hj hij
  have hinter : K_tie i ∩ K_tie j = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨x₁, hx₁F, s₁, hs₁, rfl⟩ ⟨x₂, hx₂F, s₂, hs₂, hy₂⟩
    rw [← starCone_ray_eq_convex_comb, ← starCone_ray_eq_convex_comb] at hy₂
    have hx₁_sph : ‖x₁ - c i‖ = r i := by simpa [dist_eq_norm] using hx₁F.1
    have hx₂_sph : ‖x₂ - c j‖ = r j := by simpa [dist_eq_norm] using hx₂F.1
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · have hexp₁ : r j ≤ ‖x₁ - c j‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx₁F.2.1 j hj
      have hexp₂ : r i < ‖x₂ - c i‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx₂F.2.2 i hi hij_lt
      exact starCone_ray_ne_of_one_strict hx₁_sph hx₂_sph hexp₁ hexp₂
        ⟨hs₁.1, hs₁.2.le⟩ ⟨hs₂.1, hs₂.2.le⟩ hy₂
    · have hexp₂ : r i ≤ ‖x₂ - c i‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx₂F.2.1 i hi
      have hexp₁ : r j < ‖x₁ - c j‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx₁F.2.2 j hj hji_lt
      exact starCone_ray_ne_of_one_strict hx₂_sph hx₁_sph hexp₂ hexp₁
        ⟨hs₂.1, hs₂.2.le⟩ ⟨hs₁.1, hs₁.2.le⟩ hy₂.symm
  exact ⟨Set.disjoint_iff_inter_eq_empty.mpr hinter, hinter⟩

end OuterCapStarCones

end EuclideanMaximal
