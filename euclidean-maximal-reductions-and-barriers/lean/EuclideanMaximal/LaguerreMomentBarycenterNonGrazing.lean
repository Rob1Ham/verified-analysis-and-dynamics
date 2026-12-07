/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Moment-Barycenter Paley–Zygmund Non-Grazing Bound & Multi-Scale Control on Active Laguerre Faces

This file formalizes the moment-barycenter inward-projection identity, the sign-immune un-divided
reverse-Markov (Paley–Zygmund) non-grazing mass lower bound, the 3-atom active exposed planar
counterexample to pre-division, subunion exposed-face monotonicity, dyadic positive-part layer-cake
sharpening on `1 - z_i ≥ δ_*`, and fixed-`k` thin-shell vanishing.

## Mathematical & Bibliographic Context

* **E. M. Stein and J.-O. Strömberg**, *"Behavior of maximal functions in `ℝⁿ` for large `n`"*,
  *Ark. Mat.* **21**(2) (1983), 259–269 (`doi:10.1007/BF02384314`, Theorem 3, p. 264).
* **L. A. Caffarelli and R. J. McCann**, *"Free boundaries in optimal transport and Monge–Ampère
  obstacle problems"*, *Ann. of Math.* (2) **171**(2) (2010), 673–730
  (`doi:10.4007/annals.2010.171.673`, Corollary 2.4, Lemma 5.1, Theorem 6.3, Corollary 7.15).

## Summary of Main Results

1. **Exact Moment-Barycenter Inward-Projection Identity:**
   Both for any finite Borel measure `ν_i` on `EuclideanSpace ℝ (Fin n)` and for any weighted
   finite family `(S_i, w, p)`,
   `(1 / m_i) * ∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i = ⟪c_i - x, n_in⟫_ℝ` and `⟪c_i - x, n_in⟫_ℝ = r_i`.
2. **Sign-Immune Un-divided Reverse-Markov Non-Grazing Bound:**
   With zero sign hypothesis on `⟪p - x, n_in⟫_ℝ`, for `0 < r_i < s_i`, `ρ_i = r_i / s_i`, and
   `0 < η < ρ_i`, the non-grazing set `A_η = {p | η ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ}` satisfies
   `(ν_i A_η).toReal / m_i ≥ (ρ_i - η) / (1 - η)`, and at `η = ρ_i / 2`,
   `(ν_i A_{ρ_i / 2}).toReal / m_i ≥ ρ_i / (2 - ρ_i) > (1 / 2) * ρ_i` (both measure and `Finset`
   versions).
3. **3-Atom Active Exposed Planar Counterexample to Pre-Division:**
   For `p₁ = (-3/5, √(8/25))`, `p₂ = (-3/5, -√(8/25))`, `p₃ = (√(41/25), 0)` at `x₀ = 0` in
   `EuclideanSpace ℝ (Fin 2)`, the un-divided mean equals `(-6/5 + √(41/25)) / 3 > 0`, every proper
   nonempty subset has strictly positive Laguerre power value `≥ 1 / 75 > 0`, the pre-divided
   cosine mean `(1/3) * (1 - (6/5) / √(17/25)) < 0` refutes pre-divided reverse-Markov, while the
   un-divided bound `1 / 3 ≥ ρ_S / (2 - ρ_S)` holds strictly.
4. **Subunion Exposed-Face Monotonicity & Universal Multi-Scale Bound:**
   Proves `J ⊆ I_full → F_i(I_full) ⊆ F_i(J)`, `(1 + 2 / n) ^ ((n - 1) / 2) < exp 1` for all
   `n ≥ 1`, strict logarithmic concavity bounds on `(0, 1 / 2)`, Tonelli/Fubini reciprocity under
   explicit ray transversality `HasRayTransversalityBound`, and the dimension-free bound with
   `288 * exp 1 / log (3 / 2)` for all `n ≥ 1` and `128 * exp 1 / log (3 / 2)` for all `n ≥ 2`.
5. **Dyadic Positive-Part Layer-Cake Sharpening (`δ_*^{-5/2} → δ_*^{-2}`):**
   Proves the positive-part cosine inequality `ρ_i m_i ≤ ∑_{a ∈ S_i} w_a (⟪p_a - x, n_in⟫_+ / ‖p_a - x‖)`,
   dyadic decomposition `(1 / 2) c̃_0 m_i ≤ ∑_{k=1}^{K_*} 2^{-k} μ(A_{i, 2^{-k}}(x))`, exact
   cancellation `2^{-k} * (4 / 2^{-k}) = 4`, and `< (64 e / log (3 / 2)) (1 + 2 / n)^{3/2} δ_*^{-2} log (2 W)`.
6. **Concavity Ball-Cut Inclusion, Linear-in-`N` Exposed `k`-Cell Count, & Fixed-`k` Thin-Shell
   Vanishing:**
   Proves `(k - 1)(R_k² - R_{k-1}²) ≤ (2 / n) R_{k-1}² < (2 / n) R_k²` (`n ≥ 2, k ≥ 2`), exact
   Hardy–Littlewood ball equality `S_i = P.filter (‖· - y_i‖ < s_k)`, `N`-independent local binomial
   cell bound `#I_k * k ≤ N * C(3^n k - 1, k - 1)`, and `(1 - z_i)^{(n-2)/2} → 0` for `n ≥ 3`.
-/
import EuclideanMaximal.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Hausdorff

open Set MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace EuclideanMaximal

/-! ## 1. Moment-Barycenter Inward-Projection Identity -/

/-- Continuous linear functional `v ↦ ⟪v, u⟫_ℝ` on a real inner product space. -/
private noncomputable def innerRightCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟪v, u⟫_ℝ
      map_add' := fun v₁ v₂ => inner_add_left v₁ v₂ u
      map_smul' := fun c v => by simp [real_inner_smul_left] }
    ‖u‖
    (fun v => by
      rw [Real.norm_eq_abs, mul_comm]
      exact abs_real_inner_le_norm v u)

@[simp]
private lemma innerRightCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : innerRightCLM u v = ⟪v, u⟫_ℝ :=
  rfl

/-- At any boundary point `x` with `r_i = ‖c_i - x‖ > 0`, the inward normal
`n_in = (1 / r_i) • (c_i - x)` has unit Euclidean norm `‖n_in‖ = 1`. -/
theorem norm_inwardNormal_eq_one {n : ℕ} (c_i x : EuclideanSpace ℝ (Fin n))
    {r_i : ℝ} (hr_i : r_i = ‖c_i - x‖) (hr_pos : 0 < r_i)
    {n_in : EuclideanSpace ℝ (Fin n)} (hn_in : n_in = (1 / r_i) • (c_i - x)) :
    ‖n_in‖ = 1 := by
  rw [hn_in, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr_pos), ← hr_i]
  exact one_div_mul_cancel hr_pos.ne'

/-- Exact inward-normal self-projection `⟪c_i - x, (1 / r_i) • (c_i - x)⟫_ℝ = r_i` (`eq. (6.1)`). -/
theorem inner_inwardNormal_eq_radius {n : ℕ} (c_i x : EuclideanSpace ℝ (Fin n))
    {r_i : ℝ} (hr_i : r_i = ‖c_i - x‖) (hr_pos : 0 < r_i)
    {n_in : EuclideanSpace ℝ (Fin n)} (hn_in : n_in = (1 / r_i) • (c_i - x)) :
    ⟪c_i - x, n_in⟫_ℝ = r_i := by
  rw [hn_in, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hr_i]
  field_simp [hr_pos.ne']

/-- **Exact Moment-Barycenter Inward-Projection Identity, Bochner-Integral Form**:
for any finite Borel measure `ν_i` on `EuclideanSpace ℝ (Fin n)` with positive total mass
`m_i = (ν_i Set.univ).toReal > 0`, integrable identity map, barycenter
`c_i = (1 / m_i) • ∫ p, p ∂ν_i`, boundary point `x` at distance `r_i = ‖c_i - x‖ > 0`, and inward
unit normal `n_in = (1 / r_i) • (c_i - x)`,
`(1 / m_i) * ∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i = ⟪c_i - x, n_in⟫_ℝ` and `⟪c_i - x, n_in⟫_ℝ = r_i`. -/
theorem moment_barycenter_inward_projection_measure {n : ℕ}
    (ν_i : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν_i]
    (hint : Integrable (fun p => p) ν_i)
    (x : EuclideanSpace ℝ (Fin n))
    {m_i : ℝ} (hm_i : m_i = (ν_i Set.univ).toReal) (hm_pos : 0 < m_i)
    {c_i : EuclideanSpace ℝ (Fin n)} (hc_i : c_i = (1 / m_i) • ∫ p, p ∂ν_i)
    {r_i : ℝ} (hr_i : r_i = ‖c_i - x‖) (hr_pos : 0 < r_i)
    {n_in : EuclideanSpace ℝ (Fin n)} (hn_in : n_in = (1 / r_i) • (c_i - x)) :
    ((1 / m_i) * ∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i = ⟪c_i - x, n_in⟫_ℝ) ∧
      ⟪c_i - x, n_in⟫_ℝ = r_i := by
  refine ⟨?_, inner_inwardNormal_eq_radius c_i x hr_i hr_pos hn_in⟩
  have hL_int : Integrable (fun p => ⟪p, n_in⟫_ℝ) ν_i :=
    (innerRightCLM n_in).integrable_comp hint
  have hL_comm : ∫ p, ⟪p, n_in⟫_ℝ ∂ν_i = ⟪∫ p, p ∂ν_i, n_in⟫_ℝ :=
    (innerRightCLM n_in).integral_comp_comm hint
  have hsub : (fun p => ⟪p - x, n_in⟫_ℝ) = fun p => ⟪p, n_in⟫_ℝ - ⟪x, n_in⟫_ℝ := by
    ext p
    exact inner_sub_left p x n_in
  rw [hsub, integral_sub hL_int (integrable_const _), hL_comm, integral_const, Measure.real,
    ← hm_i, smul_eq_mul, hc_i, inner_sub_left, real_inner_smul_left]
  field_simp [hm_pos.ne']

/-- **Exact Moment-Barycenter Inward-Projection Identity, Weighted `Finset` Form**:
for any finite index set `S_i: Finset α`, weights `w: α → ℝ` with `m_i = ∑ a ∈ S_i, w a > 0`,
atom positions `p: α → EuclideanSpace ℝ (Fin n)`, barycenter
`c_i = (1 / m_i) • ∑ a ∈ S_i, w a • p a`, boundary point `x` with `r_i = ‖c_i - x‖ > 0`, and
inward unit normal `n_in = (1 / r_i) • (c_i - x)`,
`(1 / m_i) * ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ = ⟪c_i - x, n_in⟫_ℝ` and
`⟪c_i - x, n_in⟫_ℝ = r_i`. -/
theorem moment_barycenter_inward_projection_finset {α : Type*} {n : ℕ}
    (S_i : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    {m_i : ℝ} (hm_i : m_i = ∑ a ∈ S_i, w a) (hm_pos : 0 < m_i)
    {c_i : EuclideanSpace ℝ (Fin n)} (hc_i : c_i = (1 / m_i) • ∑ a ∈ S_i, w a • p a)
    {r_i : ℝ} (hr_i : r_i = ‖c_i - x‖) (hr_pos : 0 < r_i)
    {n_in : EuclideanSpace ℝ (Fin n)} (hn_in : n_in = (1 / r_i) • (c_i - x)) :
    ((1 / m_i) * ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ = ⟪c_i - x, n_in⟫_ℝ) ∧
      ⟪c_i - x, n_in⟫_ℝ = r_i := by
  refine ⟨?_, inner_inwardNormal_eq_radius c_i x hr_i hr_pos hn_in⟩
  have hsum :
      ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ =
        ⟪∑ a ∈ S_i, w a • p a, n_in⟫_ℝ - (∑ a ∈ S_i, w a) * ⟪x, n_in⟫_ℝ := by
    calc
      ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ
          = ∑ a ∈ S_i, (⟪w a • p a, n_in⟫_ℝ - w a * ⟪x, n_in⟫_ℝ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [inner_sub_left, real_inner_smul_left]
            ring
      _ = (∑ a ∈ S_i, ⟪w a • p a, n_in⟫_ℝ) - ∑ a ∈ S_i, w a * ⟪x, n_in⟫_ℝ :=
            Finset.sum_sub_distrib _ _
      _ = ⟪∑ a ∈ S_i, w a • p a, n_in⟫_ℝ - (∑ a ∈ S_i, w a) * ⟪x, n_in⟫_ℝ := by
            rw [← sum_inner, ← Finset.sum_mul]
  rw [hsum, ← hm_i, hc_i, inner_sub_left, real_inner_smul_left]
  field_simp [hm_pos.ne']

/-! ## 2. Un-divided Reverse-Markov / Paley–Zygmund Non-Grazing Bound (`Theorem 6.1(1)`, eq. (6.2)) -/

/-- Measurability of the non-grazing set `{p | η ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ}`. -/
theorem measurableSet_nongrazing {n : ℕ} (x n_in : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin n) | η ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ} := by
  have hsub : Measurable fun p : EuclideanSpace ℝ (Fin n) => p - x :=
    (continuous_id.sub continuous_const).measurable
  have hscale : Measurable fun p : EuclideanSpace ℝ (Fin n) => (1 / ‖p - x‖) • (p - x) :=
    (measurable_const.div (continuous_norm.measurable.comp hsub)).smul hsub
  have hinner : Measurable fun p : EuclideanSpace ℝ (Fin n) =>
      ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ :=
    (Continuous.inner continuous_id continuous_const).measurable.comp hscale
  exact measurableSet_le measurable_const hinner

/-- Pointwise sign-immune upper bound: without assuming `0 ≤ ⟪p - x, n_in⟫_ℝ`, whenever `0 < ‖p - x‖ ≤ s_i`,
`‖n_in‖ ≤ 1`, and `0 < η`, the un-divided projection `⟪p - x, n_in⟫_ℝ` is bounded above by `s_i`
on the non-grazing set `η ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ` and by `η * s_i` on its complement. -/
theorem inner_le_nongrazing_piecewise {n : ℕ} {p x n_in : EuclideanSpace ℝ (Fin n)}
    {s_i η : ℝ} (hη_pos : 0 < η) (hn_norm : ‖n_in‖ ≤ 1)
    (hp_pos : 0 < ‖p - x‖) (hp_le : ‖p - x‖ ≤ s_i) :
    ⟪p - x, n_in⟫_ℝ ≤
      η * s_i +
        (1 - η) * s_i *
          ({q : EuclideanSpace ℝ (Fin n) | η ≤ ⟪(1 / ‖q - x‖) • (q - x), n_in⟫_ℝ}).indicator
            (fun _ => (1 : ℝ)) p := by
  by_cases hpA : p ∈ {q : EuclideanSpace ℝ (Fin n) | η ≤ ⟪(1 / ‖q - x‖) • (q - x), n_in⟫_ℝ}
  · rw [Set.indicator_of_mem hpA]
    have hs_nonneg : 0 ≤ s_i := hp_pos.le.trans hp_le
    calc
      ⟪p - x, n_in⟫_ℝ ≤ ‖p - x‖ * ‖n_in‖ := real_inner_le_norm (p - x) n_in
      _ ≤ s_i * 1 := mul_le_mul hp_le hn_norm (norm_nonneg _) hs_nonneg
      _ = η * s_i + (1 - η) * s_i * 1 := by ring
  · rw [Set.indicator_of_notMem hpA]
    simp only [Set.mem_ofPred_eq, not_le] at hpA
    rw [real_inner_smul_left, one_div_mul_eq_div, div_lt_iff₀ hp_pos] at hpA
    have hlt : ⟪p - x, n_in⟫_ℝ < η * s_i :=
      hpA.trans_le (mul_le_mul_of_nonneg_left hp_le hη_pos.le)
    linarith

/-- For `0 < ρ_i < 1`, the half-threshold Paley–Zygmund fraction satisfies
`ρ_i / (2 - ρ_i) > (1 / 2) * ρ_i`. -/
theorem half_mul_lt_div_two_sub {ρ_i : ℝ} (hρ_pos : 0 < ρ_i) (hρ_lt_one : ρ_i < 1) :
    (1 / 2 : ℝ) * ρ_i < ρ_i / (2 - ρ_i) := by
  have hden_pos : 0 < 2 - ρ_i := by linarith
  rw [one_div_mul_eq_div]
  exact div_lt_div_of_pos_left hρ_pos hden_pos (by linarith)

/-- **Un-divided Reverse-Markov / Paley–Zygmund Non-Grazing Lower Bound, Measure Form**:
proved unconditionally for any finite Borel measure `ν_i` on `EuclideanSpace ℝ (Fin n)` with NO
assumption that `⟪p - x, n_in⟫_ℝ ≥ 0`. -/
theorem undivided_reverse_markov_nongrazing_measure {n : ℕ}
    (ν_i : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν_i]
    (x n_in : EuclideanSpace ℝ (Fin n)) (hn_norm : ‖n_in‖ ≤ 1)
    {m_i r_i s_i ρ_i η : ℝ}
    (hm_i : m_i = (ν_i Set.univ).toReal) (hm_pos : 0 < m_i)
    (hr_pos : 0 < r_i) (hrs : r_i < s_i)
    (hρ_i : ρ_i = r_i / s_i)
    (hη_pos : 0 < η) (hη_lt : η < ρ_i)
    (hmean : (1 / m_i) * ∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i = r_i)
    (hsupp : ∀ᵐ p ∂ν_i, 0 < ‖p - x‖ ∧ ‖p - x‖ ≤ s_i) :
    ρ_i ∈ Set.Ioo (0 : ℝ) 1 ∧
      (ρ_i - η) / (1 - η) ≤
        (ν_i {p | η ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ}).toReal / m_i := by
  have hs_pos : 0 < s_i := hr_pos.trans hrs
  have hρ_pos : 0 < ρ_i := by
    rw [hρ_i]
    exact div_pos hr_pos hs_pos
  have hρ_lt_one : ρ_i < 1 := by
    rw [hρ_i, div_lt_one hs_pos]
    exact hrs
  refine ⟨⟨hρ_pos, hρ_lt_one⟩, ?_⟩
  set A_η : Set (EuclideanSpace ℝ (Fin n)) :=
    {p | η ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ}
  have hA_meas : MeasurableSet A_η := measurableSet_nongrazing x n_in η
  have hg_int : Integrable (fun p => ⟪p - x, n_in⟫_ℝ) ν_i := by
    refine (integrable_const s_i).mono' ?_ ?_
    · exact ((Continuous.inner (continuous_id.sub continuous_const)
        continuous_const).measurable).aestronglyMeasurable
    · filter_upwards [hsupp] with p hp
      rw [Real.norm_eq_abs]
      calc
        |⟪p - x, n_in⟫_ℝ| ≤ ‖p - x‖ * ‖n_in‖ := abs_real_inner_le_norm (p - x) n_in
        _ ≤ s_i * 1 := mul_le_mul hp.2 hn_norm (norm_nonneg _) hs_pos.le
        _ = s_i := mul_one s_i
  have hind_int : Integrable (A_η.indicator fun _ => (1 : ℝ)) ν_i :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have hB_int : Integrable
      (fun p => η * s_i + (1 - η) * s_i * A_η.indicator (fun _ => (1 : ℝ)) p) ν_i :=
    (integrable_const (η * s_i)).add (hind_int.const_mul ((1 - η) * s_i))
  have hae_le : (fun p => ⟪p - x, n_in⟫_ℝ) ≤ᵐ[ν_i]
      fun p => η * s_i + (1 - η) * s_i * A_η.indicator (fun _ => (1 : ℝ)) p := by
    filter_upwards [hsupp] with p hp
    exact inner_le_nongrazing_piecewise hη_pos hn_norm hp.1 hp.2
  have hint_le :
      (∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i) ≤
        ∫ p, (η * s_i + (1 - η) * s_i * A_η.indicator (fun _ => (1 : ℝ)) p) ∂ν_i :=
    integral_mono_ae hg_int hB_int hae_le
  rw [integral_add (integrable_const (η * s_i)) (hind_int.const_mul ((1 - η) * s_i)),
    integral_const, integral_const_mul, integral_indicator_const (1 : ℝ) hA_meas,
    Measure.real, Measure.real, ← hm_i, smul_eq_mul, smul_eq_mul, mul_one] at hint_le
  have hint_eq : ∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i = m_i * r_i := by
    have := congr_arg (fun t => m_i * t) hmean
    field_simp [hm_pos.ne'] at this
    linarith
  rw [hint_eq] at hint_le
  have h1η : 0 < 1 - η := by linarith
  rw [div_le_div_iff₀ h1η hm_pos]
  have hkey : (ρ_i - η) * m_i * s_i ≤ (ν_i A_η).toReal * (1 - η) * s_i := by
    have hρ_mul : ρ_i * s_i = r_i := by
      rw [hρ_i]
      exact div_mul_cancel₀ r_i hs_pos.ne'
    calc
      (ρ_i - η) * m_i * s_i = m_i * (ρ_i * s_i) - m_i * (η * s_i) := by ring
      _ = m_i * r_i - m_i * (η * s_i) := by rw [hρ_mul]
      _ ≤ (1 - η) * s_i * (ν_i A_η).toReal := by linarith
      _ = (ν_i A_η).toReal * (1 - η) * s_i := by ring
  exact le_of_mul_le_mul_right hkey hs_pos

/-- Specialization of `undivided_reverse_markov_nongrazing_measure` to `η = ρ_i / 2`, yielding both
`(ν_i A_{ρ_i / 2}).toReal / m_i ≥ ρ_i / (2 - ρ_i)` and `ρ_i / (2 - ρ_i) > (1 / 2) * ρ_i`. -/
theorem undivided_reverse_markov_nongrazing_measure_half {n : ℕ}
    (ν_i : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν_i]
    (x n_in : EuclideanSpace ℝ (Fin n)) (hn_norm : ‖n_in‖ ≤ 1)
    {m_i r_i s_i ρ_i : ℝ}
    (hm_i : m_i = (ν_i Set.univ).toReal) (hm_pos : 0 < m_i)
    (hr_pos : 0 < r_i) (hrs : r_i < s_i)
    (hρ_i : ρ_i = r_i / s_i)
    (hmean : (1 / m_i) * ∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i = r_i)
    (hsupp : ∀ᵐ p ∂ν_i, 0 < ‖p - x‖ ∧ ‖p - x‖ ≤ s_i) :
    (ρ_i / (2 - ρ_i) ≤
        (ν_i {p | ρ_i / 2 ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ}).toReal / m_i) ∧
      (1 / 2 : ℝ) * ρ_i < ρ_i / (2 - ρ_i) := by
  have hs_pos : 0 < s_i := hr_pos.trans hrs
  have hρ_pos : 0 < ρ_i := by rw [hρ_i]; exact div_pos hr_pos hs_pos
  have hρ_lt_one : ρ_i < 1 := by rw [hρ_i, div_lt_one hs_pos]; exact hrs
  have hmain := (undivided_reverse_markov_nongrazing_measure ν_i x n_in hn_norm hm_i hm_pos
    hr_pos hrs hρ_i (η := ρ_i / 2) (by linarith) (by linarith) hmean hsupp).2
  have hfrac : (ρ_i - ρ_i / 2) / (1 - ρ_i / 2) = ρ_i / (2 - ρ_i) := by
    have h1 : 1 - ρ_i / 2 ≠ 0 := by linarith
    have h2 : 2 - ρ_i ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  rw [hfrac] at hmain
  exact ⟨hmain, half_mul_lt_div_two_sub hρ_pos hρ_lt_one⟩

/-- Combined end-to-end reverse-Markov non-grazing theorem for a general finite
Borel measure `ν_i` supported in `B(x, s_i) \ {x}` (`∀ᵐ p ∂ν_i, 0 < ‖p - x‖ ∧ ‖p - x‖ < s_i`). -/
theorem moment_barycenter_nongrazing_measure {n : ℕ}
    (ν_i : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν_i]
    (hint : Integrable (fun p => p) ν_i)
    (x : EuclideanSpace ℝ (Fin n))
    {m_i s_i ρ_i η : ℝ} (hm_i : m_i = (ν_i Set.univ).toReal) (hm_pos : 0 < m_i)
    {c_i : EuclideanSpace ℝ (Fin n)} (hc_i : c_i = (1 / m_i) • ∫ p, p ∂ν_i)
    {r_i : ℝ} (hr_i : r_i = ‖c_i - x‖) (hr_pos : 0 < r_i) (hrs : r_i < s_i)
    {n_in : EuclideanSpace ℝ (Fin n)} (hn_in : n_in = (1 / r_i) • (c_i - x))
    (hρ_i : ρ_i = r_i / s_i) (hη_pos : 0 < η) (hη_lt : η < ρ_i)
    (hsupp : ∀ᵐ p ∂ν_i, 0 < ‖p - x‖ ∧ ‖p - x‖ < s_i) :
    ((1 / m_i) * ∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i = r_i) ∧
      (ρ_i - η) / (1 - η) ≤
        (ν_i {p | η ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ}).toReal / m_i := by
  have hproj := moment_barycenter_inward_projection_measure ν_i hint x hm_i hm_pos hc_i hr_i
    hr_pos hn_in
  have hmean : (1 / m_i) * ∫ p, ⟪p - x, n_in⟫_ℝ ∂ν_i = r_i := hproj.1.trans hproj.2
  have hn_norm : ‖n_in‖ ≤ 1 := (norm_inwardNormal_eq_one c_i x hr_i hr_pos hn_in).le
  have hsupp_le : ∀ᵐ p ∂ν_i, 0 < ‖p - x‖ ∧ ‖p - x‖ ≤ s_i :=
    hsupp.mono fun _ hp => ⟨hp.1, hp.2.le⟩
  exact ⟨hmean, (undivided_reverse_markov_nongrazing_measure ν_i x n_in hn_norm hm_i hm_pos
    hr_pos hrs hρ_i hη_pos hη_lt hmean hsupp_le).2⟩

/-- **Un-divided Reverse-Markov / Paley–Zygmund Non-Grazing Lower Bound, Weighted `Finset` Form**:
proved unconditionally for weighted finite sums with NO assumption that `⟪p a - x, n_in⟫_ℝ ≥ 0`. -/
theorem undivided_reverse_markov_nongrazing_finset {α : Type*} {n : ℕ}
    (S_i : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (x n_in : EuclideanSpace ℝ (Fin n)) (hn_norm : ‖n_in‖ ≤ 1)
    (hw_nonneg : ∀ a ∈ S_i, 0 ≤ w a)
    {m_i r_i s_i ρ_i η : ℝ}
    (hm_i : m_i = ∑ a ∈ S_i, w a) (hm_pos : 0 < m_i)
    (hr_pos : 0 < r_i) (hrs : r_i < s_i)
    (hρ_i : ρ_i = r_i / s_i)
    (hη_pos : 0 < η) (hη_lt : η < ρ_i)
    (hmean : (1 / m_i) * ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ = r_i)
    (hsupp : ∀ a ∈ S_i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ ≤ s_i) :
    ρ_i ∈ Set.Ioo (0 : ℝ) 1 ∧
      (ρ_i - η) / (1 - η) ≤
        (∑ a ∈ S_i.filter (fun a => η ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ), w a) / m_i := by
  classical
  have hs_pos : 0 < s_i := hr_pos.trans hrs
  have hρ_pos : 0 < ρ_i := by rw [hρ_i]; exact div_pos hr_pos hs_pos
  have hρ_lt_one : ρ_i < 1 := by rw [hρ_i, div_lt_one hs_pos]; exact hrs
  refine ⟨⟨hρ_pos, hρ_lt_one⟩, ?_⟩
  set F_η : Finset α := S_i.filter (fun a => η ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ)
  have hsum_le :
      ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ ≤
        ∑ a ∈ S_i, (w a * (η * s_i) + (1 - η) * s_i * (if a ∈ F_η then w a else 0)) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have hpt := inner_le_nongrazing_piecewise (p := p a) hη_pos hn_norm (hsupp a ha).1
      (hsupp a ha).2
    have hmul := mul_le_mul_of_nonneg_left hpt (hw_nonneg a ha)
    by_cases hcond : η ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ
    · have haF : a ∈ F_η := Finset.mem_filter.mpr ⟨ha, hcond⟩
      have haA : p a ∈
          {q : EuclideanSpace ℝ (Fin n) | η ≤ ⟪(1 / ‖q - x‖) • (q - x), n_in⟫_ℝ} := hcond
      rw [Set.indicator_of_mem haA] at hmul
      simp only [haF, ↓reduceIte]
      linarith
    · have haF : a ∉ F_η := fun h => hcond (Finset.mem_filter.mp h).2
      have haA : p a ∉
          {q : EuclideanSpace ℝ (Fin n) | η ≤ ⟪(1 / ‖q - x‖) • (q - x), n_in⟫_ℝ} := hcond
      rw [Set.indicator_of_notMem haA] at hmul
      simp only [haF, ↓reduceIte]
      linarith
  have hrhs_eq :
      ∑ a ∈ S_i, (w a * (η * s_i) + (1 - η) * s_i * (if a ∈ F_η then w a else 0)) =
        m_i * (η * s_i) + (1 - η) * s_i * ∑ a ∈ F_η, w a := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hm_i, ← Finset.mul_sum]
    congr 2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp [F_η]
  have hlhs_eq : ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ = m_i * r_i := by
    have := congr_arg (fun t => m_i * t) hmean
    field_simp [hm_pos.ne'] at this
    linarith
  rw [hlhs_eq, hrhs_eq] at hsum_le
  have h1η : 0 < 1 - η := by linarith
  rw [div_le_div_iff₀ h1η hm_pos]
  have hkey : (ρ_i - η) * m_i * s_i ≤ (∑ a ∈ F_η, w a) * (1 - η) * s_i := by
    have hρ_mul : ρ_i * s_i = r_i := by
      rw [hρ_i]
      exact div_mul_cancel₀ r_i hs_pos.ne'
    calc
      (ρ_i - η) * m_i * s_i = m_i * (ρ_i * s_i) - m_i * (η * s_i) := by ring
      _ = m_i * r_i - m_i * (η * s_i) := by rw [hρ_mul]
      _ ≤ (1 - η) * s_i * ∑ a ∈ F_η, w a := by linarith
      _ = (∑ a ∈ F_η, w a) * (1 - η) * s_i := by ring
  exact le_of_mul_le_mul_right hkey hs_pos

/-- Specialization of `undivided_reverse_markov_nongrazing_finset` to `η = ρ_i / 2`, yielding both
`(∑ a ∈ S_i.filter..., w a) / m_i ≥ ρ_i / (2 - ρ_i)` and `ρ_i / (2 - ρ_i) > (1 / 2) * ρ_i`. -/
theorem undivided_reverse_markov_nongrazing_finset_half {α : Type*} {n : ℕ}
    (S_i : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (x n_in : EuclideanSpace ℝ (Fin n)) (hn_norm : ‖n_in‖ ≤ 1)
    (hw_nonneg : ∀ a ∈ S_i, 0 ≤ w a)
    {m_i r_i s_i ρ_i : ℝ}
    (hm_i : m_i = ∑ a ∈ S_i, w a) (hm_pos : 0 < m_i)
    (hr_pos : 0 < r_i) (hrs : r_i < s_i)
    (hρ_i : ρ_i = r_i / s_i)
    (hmean : (1 / m_i) * ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ = r_i)
    (hsupp : ∀ a ∈ S_i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ ≤ s_i) :
    (ρ_i / (2 - ρ_i) ≤
        (∑ a ∈ S_i.filter (fun a => ρ_i / 2 ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ), w a) /
          m_i) ∧
      (1 / 2 : ℝ) * ρ_i < ρ_i / (2 - ρ_i) := by
  have hs_pos : 0 < s_i := hr_pos.trans hrs
  have hρ_pos : 0 < ρ_i := by rw [hρ_i]; exact div_pos hr_pos hs_pos
  have hρ_lt_one : ρ_i < 1 := by rw [hρ_i, div_lt_one hs_pos]; exact hrs
  have hmain := (undivided_reverse_markov_nongrazing_finset S_i w p x n_in hn_norm hw_nonneg
    hm_i hm_pos hr_pos hrs hρ_i (η := ρ_i / 2) (by linarith) (by linarith) hmean hsupp).2
  have hfrac : (ρ_i - ρ_i / 2) / (1 - ρ_i / 2) = ρ_i / (2 - ρ_i) := by
    have h1 : 1 - ρ_i / 2 ≠ 0 := by linarith
    have h2 : 2 - ρ_i ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  rw [hfrac] at hmain
  exact ⟨hmain, half_mul_lt_div_two_sub hρ_pos hρ_lt_one⟩

/-- Combined end-to-end reverse-Markov non-grazing theorem in weighted `Finset`
form with strict ball-cut support `0 < ‖p a - x‖ ∧ ‖p a - x‖ < s_i`. -/
theorem moment_barycenter_nongrazing_finset {α : Type*} {n : ℕ}
    (S_i : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ S_i, 0 ≤ w a)
    {m_i s_i ρ_i η : ℝ} (hm_i : m_i = ∑ a ∈ S_i, w a) (hm_pos : 0 < m_i)
    {c_i : EuclideanSpace ℝ (Fin n)} (hc_i : c_i = (1 / m_i) • ∑ a ∈ S_i, w a • p a)
    {r_i : ℝ} (hr_i : r_i = ‖c_i - x‖) (hr_pos : 0 < r_i) (hrs : r_i < s_i)
    {n_in : EuclideanSpace ℝ (Fin n)} (hn_in : n_in = (1 / r_i) • (c_i - x))
    (hρ_i : ρ_i = r_i / s_i) (hη_pos : 0 < η) (hη_lt : η < ρ_i)
    (hsupp : ∀ a ∈ S_i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ < s_i) :
    ((1 / m_i) * ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ = r_i) ∧
      (ρ_i - η) / (1 - η) ≤
        (∑ a ∈ S_i.filter (fun a => η ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ), w a) / m_i := by
  have hproj := moment_barycenter_inward_projection_finset S_i w p x hm_i hm_pos hc_i hr_i
    hr_pos hn_in
  have hmean : (1 / m_i) * ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ = r_i := hproj.1.trans hproj.2
  have hn_norm : ‖n_in‖ ≤ 1 := (norm_inwardNormal_eq_one c_i x hr_i hr_pos hn_in).le
  have hsupp_le : ∀ a ∈ S_i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ ≤ s_i :=
    fun a ha => ⟨(hsupp a ha).1, (hsupp a ha).2.le⟩
  exact ⟨hmean, (undivided_reverse_markov_nongrazing_finset S_i w p x n_in hn_norm hw_nonneg
    hm_i hm_pos hr_pos hrs hρ_i hη_pos hη_lt hmean hsupp_le).2⟩

/-! ## 3. Adversarial 3-Atom Planar Counterexample to Pre-Division -/

/-- The explicit 3-atom configuration in `EuclideanSpace ℝ (Fin 2)`:
`p 0 = (-3/5, √(8/25))`, `p 1 = (-3/5, -√(8/25))`, `p 2 = (√(41/25), 0)`. -/
noncomputable def planarThreeAtom (a : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match a with
  | 0 => !₂[(-3 / 5 : ℝ), Real.sqrt (8 / 25)]
  | 1 => !₂[(-3 / 5 : ℝ), -Real.sqrt (8 / 25)]
  | 2 => !₂[Real.sqrt (41 / 25), (0 : ℝ)]

lemma planarThreeAtom_norm_sq :
    ‖planarThreeAtom 0‖ ^ 2 = 17 / 25 ∧
      ‖planarThreeAtom 1‖ ^ 2 = 17 / 25 ∧
      ‖planarThreeAtom 2‖ ^ 2 = 41 / 25 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    dsimp [planarThreeAtom]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    dsimp [planarThreeAtom]
    rw [neg_sq, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    dsimp [planarThreeAtom]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num

lemma planarThreeAtom_norm :
    ‖planarThreeAtom 0‖ = Real.sqrt (17 / 25) ∧
      ‖planarThreeAtom 1‖ = Real.sqrt (17 / 25) ∧
      ‖planarThreeAtom 2‖ = Real.sqrt (41 / 25) := by
  obtain ⟨h0, h1, h2⟩ := planarThreeAtom_norm_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg _), h0]
  · rw [← Real.sqrt_sq (norm_nonneg _), h1]
  · rw [← Real.sqrt_sq (norm_nonneg _), h2]

/-- Exact algebraic equivalence between the moment-ball Laguerre power value
`‖x - c_T‖² - (R_T² - σ_T²)` and `((1 / m_T) * ∑ a ∈ T, w a * ‖p a - x‖²) - R_T²`. -/
theorem momentBall_powerValue_eq {α : Type*} {n : ℕ}
    (T : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    {m_T R_T_sq : ℝ} (hm_T : m_T = ∑ a ∈ T, w a) (hm_pos : 0 < m_T)
    {c_T : EuclideanSpace ℝ (Fin n)} (hc_T : c_T = (1 / m_T) • ∑ a ∈ T, w a • p a)
    {σ_T_sq : ℝ} (hσ_T : σ_T_sq = ((1 / m_T) * ∑ a ∈ T, w a * ‖p a - c_T‖ ^ 2)) :
    powerValue c_T (R_T_sq - σ_T_sq) x =
      ((1 / m_T) * ∑ a ∈ T, w a * ‖p a - x‖ ^ 2) - R_T_sq := by
  unfold powerValue
  have hvar :
      ∑ a ∈ T, w a * ‖p a - x‖ ^ 2 =
        (∑ a ∈ T, w a * ‖p a - c_T‖ ^ 2) + m_T * ‖x - c_T‖ ^ 2 := by
    have hpt : ∀ a ∈ T,
        w a * ‖p a - x‖ ^ 2 =
          w a * ‖p a - c_T‖ ^ 2 + 2 * ⟪w a • p a, c_T - x⟫_ℝ -
            w a * (2 * ⟪c_T, c_T - x⟫_ℝ) + w a * ‖c_T - x‖ ^ 2 := by
      intro a _
      have hdecomp : p a - x = (p a - c_T) + (c_T - x) := by abel
      rw [hdecomp, norm_add_sq_real, inner_sub_left, real_inner_smul_left]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, ← Finset.sum_mul, ← Finset.sum_mul,
      ← hm_T]
    have hsum_c : ∑ a ∈ T, w a • p a = m_T • c_T := by
      rw [hc_T, smul_smul, mul_one_div_cancel hm_pos.ne', one_smul]
    rw [hsum_c, real_inner_smul_left, norm_sub_rev c_T x]
    ring
  rw [hσ_T, hvar]
  field_simp [hm_pos.ne']
  ring

/-- **3-Atom Active Exposed Planar Counterexample to Pre-Division:**
For the three equal-weight (`w = 1/3`) planar atoms `p₀ = (-3/5, √(8/25))`,
`p₁ = (-3/5, -√(8/25))`, `p₂ = (√(41/25), 0)` at `x₀ = 0` in `EuclideanSpace ℝ (Fin 2)` (`m_S = 1`,
`R_S = 1`, `s_S = √2`):
1. Every atom satisfies `0 < ‖p a‖ ∧ ‖p a‖ < √2`, and `x₀ = 0` lies on `∂MB(S)` (`(1/3) ∑ ‖p a‖² = 1`),
   with barycenter `c_S = !₂[(-6/5 + √(41/25))/3, 0]`, radius `r_S = ‖c_S‖ = (-6/5 + √(41/25))/3 > 0`,
   and inward unit normal `n_in = (1 / r_S) • c_S = !₂[1, 0]`.
2. The un-divided inward-projection mean is strictly positive:
   `∑ a, (1/3) * ⟪p a, n_in⟫_ℝ = (-6/5 + √(41/25)) / 3 > 0`.
3. Every proper nonempty subset `T ⊂ Finset.univ` has strictly positive Laguerre value at `x₀ = 0`:
   `(1 / (T.card: ℝ)) * (∑ a ∈ T, ‖p a‖²) - (T.card: ℝ) / 3 ≥ 1 / 75 > 0` (`so x₀ = 0 is strictly
   exposed`).
4. The pre-divided cosine mean is strictly negative:
   `∑ a, (1/3) * (⟪p a, n_in⟫_ℝ / ‖p a‖) = (1/3) * (1 - (6/5) / √(17/25)) < 0` (`refuting any
   pre-divided reverse-Markov argument`).
5. Meanwhile, our un-divided reverse-Markov theorem holds at `η = ρ_S / 2` (`ρ_S = r_S / √2`):
   the non-grazing mass equals `1 / 3`, and `ρ_S / (2 - ρ_S) ≤ 1 / 3` (in fact `< 1 / 3`). -/
theorem planar_three_atom_predivision_counterexample :
    let p := planarThreeAtom
    let c_S : EuclideanSpace ℝ (Fin 2) :=
      (1 / (1 : ℝ)) • ∑ a : Fin 3, (1 / 3 : ℝ) • p a
    let r_S : ℝ := ‖c_S - 0‖
    let n_in : EuclideanSpace ℝ (Fin 2) := (1 / r_S) • (c_S - 0)
    let s_S : ℝ := Real.sqrt 2
    let ρ_S : ℝ := r_S / s_S
    -- (1) Strict ball-cut support in B(0, √2) \ {0}, boundary identity, r_S > 0, and n_in = !₂[1, 0]
    (∀ a : Fin 3, 0 < ‖p a - 0‖ ∧ ‖p a - 0‖ < s_S) ∧
    ((1 / 3 : ℝ) * (∑ a : Fin 3, ‖p a - 0‖ ^ 2) - 1 = 0) ∧
    (r_S = (-6 / 5 + Real.sqrt (41 / 25)) / 3 ∧ 0 < r_S ∧ n_in = !₂[(1 : ℝ), (0 : ℝ)]) ∧
    -- (2) Positive un-divided inward-projection mean
    (∑ a : Fin 3, (1 / 3 : ℝ) * ⟪p a - 0, n_in⟫_ℝ = (-6 / 5 + Real.sqrt (41 / 25)) / 3 ∧
      0 < ∑ a : Fin 3, (1 / 3 : ℝ) * ⟪p a - 0, n_in⟫_ℝ) ∧
    -- (3) Strictly positive Laguerre value (≥ 1/75 > 0) on every proper nonempty subset T
    (∀ T : Finset (Fin 3), T.Nonempty → T ⊂ Finset.univ →
      (1 / 75 : ℝ) ≤ (1 / (T.card : ℝ)) * (∑ a ∈ T, ‖p a - 0‖ ^ 2) - (T.card : ℝ) / 3) ∧
    -- (4) Strictly negative pre-divided cosine mean (< 0)
    (∑ a : Fin 3, (1 / 3 : ℝ) * (⟪p a - 0, n_in⟫_ℝ / ‖p a - 0‖) =
        (1 / 3 : ℝ) * (1 - (6 / 5 : ℝ) / Real.sqrt (17 / 25)) ∧
      ∑ a : Fin 3, (1 / 3 : ℝ) * (⟪p a - 0, n_in⟫_ℝ / ‖p a - 0‖) < 0) ∧
    -- (5) Exact non-grazing mass 1/3 and satisfaction of un-divided Paley–Zygmund bound
    ((∑ _a ∈ (Finset.univ : Finset (Fin 3)).filter
        (fun a => ρ_S / 2 ≤ ⟪(1 / ‖p a - 0‖) • (p a - 0), n_in⟫_ℝ), (1 / 3 : ℝ)) = 1 / 3 ∧
      ρ_S / (2 - ρ_S) ≤ 1 / 3) := by
  classical
  intro p c_S r_S n_in s_S ρ_S
  obtain ⟨hsq0, hsq1, hsq2⟩ := planarThreeAtom_norm_sq
  obtain ⟨hn0, hn1, hn2⟩ := planarThreeAtom_norm
  have hsqrt41_gt : (6 / 5 : ℝ) < Real.sqrt (41 / 25) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt41_lt : Real.sqrt (41 / 25) < 7 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt17_lt : Real.sqrt (17 / 25) < 6 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt17_pos : 0 < Real.sqrt (17 / 25) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt41_pos : 0 < Real.sqrt (41 / 25) := Real.sqrt_pos.mpr (by norm_num)
  have hc_eq : c_S = !₂[(-6 / 5 + Real.sqrt (41 / 25)) / 3, (0 : ℝ)] := by
    ext i
    dsimp [c_S, p]
    rw [Fin.sum_univ_three]
    (fin_cases i <;> simp [planarThreeAtom]); ring
  have hr_val : r_S = (-6 / 5 + Real.sqrt (41 / 25)) / 3 := by
    have hpos : 0 < (-6 / 5 + Real.sqrt (41 / 25)) / 3 := by linarith
    have hr_nonneg : 0 ≤ r_S := norm_nonneg (c_S - 0)
    have hr_sq : r_S ^ 2 = ((-6 / 5 + Real.sqrt (41 / 25)) / 3) ^ 2 := by
      dsimp [r_S]
      rw [sub_zero, hc_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    rw [← Real.sqrt_sq hr_nonneg, hr_sq, Real.sqrt_sq hpos.le]
  have hr_pos : 0 < r_S := by linarith
  have hn_val : n_in = !₂[(1 : ℝ), (0 : ℝ)] := by
    have hc_smul : c_S - 0 = r_S • !₂[(1 : ℝ), (0 : ℝ)] := by
      ext i
      rw [sub_zero, hc_eq, hr_val]
      fin_cases i <;> simp
    dsimp [n_in]
    rw [hc_smul, smul_smul, one_div_mul_cancel hr_pos.ne', one_smul]
  have hball : ∀ a : Fin 3, 0 < ‖p a - 0‖ ∧ ‖p a - 0‖ < s_S := by
    intro a
    rw [sub_zero]
    fin_cases a
    · dsimp [p, s_S]
      rw [hn0]
      exact ⟨hsqrt17_pos, Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩
    · dsimp [p, s_S]
      rw [hn1]
      exact ⟨hsqrt17_pos, Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩
    · dsimp [p, s_S]
      rw [hn2]
      exact ⟨hsqrt41_pos, Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩
  have hbdry : (1 / 3 : ℝ) * (∑ a : Fin 3, ‖p a - 0‖ ^ 2) - 1 = 0 := by
    rw [Fin.sum_univ_three]
    simp only [sub_zero, p, hsq0, hsq1, hsq2]
    norm_num
  have hundiv : ∑ a : Fin 3, (1 / 3 : ℝ) * ⟪p a - 0, n_in⟫_ℝ =
      (-6 / 5 + Real.sqrt (41 / 25)) / 3 := by
    rw [Fin.sum_univ_three]
    simp only [sub_zero, hn_val, PiLp.inner_apply, Fin.sum_univ_two, p, planarThreeAtom]
    simp
    ring
  have hlaguerre : ∀ T : Finset (Fin 3), T.Nonempty → T ⊂ Finset.univ →
      (1 / 75 : ℝ) ≤ (1 / (T.card : ℝ)) * (∑ a ∈ T, ‖p a - 0‖ ^ 2) - (T.card : ℝ) / 3 := by
    intro T hTne hTss
    have hcard_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hTne.card_pos
    have hcard_lt : T.card < 3 := by
      simpa using Finset.card_lt_card hTss
    have hcard_le : (T.card : ℝ) ≤ 2 := by
      exact_mod_cast Nat.lt_succ_iff.mp hcard_lt
    have hmin_sq : ∀ a ∈ T, (17 / 25 : ℝ) ≤ ‖p a - 0‖ ^ 2 := by
      intro a _
      rw [sub_zero]
      fin_cases a
      · dsimp [p]; rw [hsq0]
      · dsimp [p]; rw [hsq1]
      · dsimp [p]; rw [hsq2]; norm_num
    have hsum_ge : (T.card : ℝ) * (17 / 25 : ℝ) ≤ ∑ a ∈ T, ‖p a - 0‖ ^ 2 := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum T _ (17 / 25 : ℝ) hmin_sq
    have havg_ge : (17 / 25 : ℝ) ≤ (1 / (T.card : ℝ)) * ∑ a ∈ T, ‖p a - 0‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hcard_pos, mul_comm]
      exact hsum_ge
    linarith
  have hprediv :
      ∑ a : Fin 3, (1 / 3 : ℝ) * (⟪p a - 0, n_in⟫_ℝ / ‖p a - 0‖) =
        (1 / 3 : ℝ) * (1 - (6 / 5 : ℝ) / Real.sqrt (17 / 25)) := by
    rw [Fin.sum_univ_three]
    simp only [sub_zero, hn_val, PiLp.inner_apply, Fin.sum_univ_two, p, hn0, hn1, hn2]
    dsimp [planarThreeAtom]
    simp only [conj_trivial]
    field_simp [hsqrt41_pos.ne', hsqrt17_pos.ne']
    ring
  have hprediv_neg :
      ∑ a : Fin 3, (1 / 3 : ℝ) * (⟪p a - 0, n_in⟫_ℝ / ‖p a - 0‖) < 0 := by
    rw [hprediv]
    have hgt1 : 1 < (6 / 5 : ℝ) / Real.sqrt (17 / 25) := (one_lt_div hsqrt17_pos).mpr hsqrt17_lt
    linarith
  have hrs : r_S < s_S := by
    have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    dsimp [s_S]
    linarith
  have hρ_pos : 0 < ρ_S := div_pos hr_pos (hr_pos.trans hrs)
  have hρ_lt : ρ_S < 1 := (div_lt_one (hr_pos.trans hrs)).mpr hrs
  have hfilter_eq :
      (Finset.univ : Finset (Fin 3)).filter
        (fun a => ρ_S / 2 ≤ ⟪(1 / ‖p a - 0‖) • (p a - 0), n_in⟫_ℝ) = {2} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, sub_zero,
      hn_val, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, show (0 : Fin 3) = 2 ↔ False by decide, iff_false,
        not_le, p, hn0]
      dsimp [planarThreeAtom]
      simp only [conj_trivial]
      have hneg : 1 * (1 / Real.sqrt (17 / 25) * (-3 / 5)) + 0 * (1 / Real.sqrt (17 / 25) * √(8 / 25)) < 0 := by
        linarith [mul_neg_of_pos_of_neg (one_div_pos.mpr hsqrt17_pos) (by norm_num : (-3 / 5 : ℝ) < 0)]
      exact hneg.trans_le (by linarith)
    · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 3) = 2 ↔ False by decide, iff_false,
        not_le, p, hn1]
      dsimp [planarThreeAtom]
      simp only [conj_trivial]
      have hneg : 1 * (1 / Real.sqrt (17 / 25) * (-3 / 5)) + 0 * (1 / Real.sqrt (17 / 25) * -√(8 / 25)) < 0 := by
        linarith [mul_neg_of_pos_of_neg (one_div_pos.mpr hsqrt17_pos) (by norm_num : (-3 / 5 : ℝ) < 0)]
      exact hneg.trans_le (by linarith)
    · simp only [Fin.reduceFinMk, Fin.isValue, iff_true, p, hn2]
      dsimp [planarThreeAtom]
      simp only [conj_trivial, mul_zero, add_zero]
      rw [one_mul, one_div_mul_cancel hsqrt41_pos.ne']
      linarith
  have hmass_filter :
      (∑ _a ∈ (Finset.univ : Finset (Fin 3)).filter
        (fun a => ρ_S / 2 ≤ ⟪(1 / ‖p a - 0‖) • (p a - 0), n_in⟫_ℝ), (1 / 3 : ℝ)) = 1 / 3 := by
    rw [hfilter_eq, Finset.sum_singleton]
  have hpz_holds : ρ_S / (2 - ρ_S) ≤ 1 / 3 := by
    have hm_S : (1 : ℝ) = ∑ _a ∈ (Finset.univ : Finset (Fin 3)), (1 / 3 : ℝ) := by norm_num
    have hmean_S :
        (1 / (1 : ℝ)) * ∑ a ∈ (Finset.univ : Finset (Fin 3)),
          (1 / 3 : ℝ) * ⟪p a - 0, n_in⟫_ℝ = r_S := by
      rw [one_div_one, one_mul, hundiv, hr_val]
    have hn_norm : ‖n_in‖ ≤ 1 := (norm_inwardNormal_eq_one c_S 0 rfl hr_pos rfl).le
    have hsupp_le : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
        0 < ‖p a - 0‖ ∧ ‖p a - 0‖ ≤ s_S := fun a _ => ⟨(hball a).1, (hball a).2.le⟩
    have h := (undivided_reverse_markov_nongrazing_finset_half Finset.univ (fun _ => (1 / 3 : ℝ))
      p 0 n_in hn_norm (fun _ _ => by norm_num) hm_S zero_lt_one hr_pos hrs rfl hmean_S
      hsupp_le).1
    rwa [hmass_filter, div_one] at h
  exact ⟨hball, hbdry, ⟨hr_val, hr_pos, hn_val⟩, ⟨hundiv, by linarith⟩, hlaguerre,
    ⟨hprediv, hprediv_neg⟩, ⟨hmass_filter, hpz_holds⟩⟩

/-! ## 4. Subunion Exposed-Face Monotonicity & Multi-Scale Shell Bound (`eqs. (6.3)–(6.4)`) -/

/-- **Subunion Exposed-Face Inclusion:**
shrinking the active ball index set from `I_full` to any subcollection `J ⊆ I_full` can only
enlarge the exposed spherical face `∂B(c_i, r_i) \ ⋃_{j ∈ S \ {i}} closedBall(c_j, r_j)`. -/
theorem subunion_exposedFace_mono {E ι : Type*} [PseudoMetricSpace E] [DecidableEq ι]
    (c : ι → E) (r : ι → ℝ) {J I_full : Finset ι} (hJ : J ⊆ I_full) (i : ι) :
    Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j)) ⊆
      Metric.sphere (c i) (r i) \ (⋃ j ∈ J.erase i, Metric.closedBall (c j) (r j)) := by
  refine Set.sdiff_subset_sdiff_right ?_
  intro x hx
  simp only [Set.mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨j, hjJ, hxj⟩ := hx
  exact ⟨j, Finset.erase_subset_erase i hJ hjJ, hxj⟩

/-- Measurability of the exposed spherical face
`Metric.sphere (c i) (r i) \ ⋃ j ∈ S.erase i, Metric.closedBall (c j) (r j)`. -/
theorem measurableSet_exposedFace {n : ℕ} {ι : Type*} [DecidableEq ι]
    (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ) (S : Finset ι) (i : ι) :
    MeasurableSet
      (Metric.sphere (c i) (r i) \ (⋃ j ∈ S.erase i, Metric.closedBall (c j) (r j))) :=
  Metric.isClosed_sphere.measurableSet.diff
    (Finset.measurableSet_biUnion (S.erase i) fun _ _ => Metric.isClosed_closedBall.measurableSet)

/-- Measurability of the `η`-transverse subunion boundary slice
`{x ∈ F̃_i ∩ (B(q, s_i) \ {q}) | η ≤ |⟪(1 / ‖x - q‖) • (x - q), (1 / r_i) • (c_i - x)⟫_ℝ|}`. -/
theorem measurableSet_transverseSlice {n : ℕ} {ι : Type*} [DecidableEq ι]
    (c : ι → EuclideanSpace ℝ (Fin n)) (r s : ι → ℝ) (J : Finset ι) (i : ι)
    (q : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    MeasurableSet
      {x ∈ (Metric.sphere (c i) (r i) \ (⋃ j ∈ J.erase i, Metric.closedBall (c j) (r j))) ∩
          (Metric.ball q (s i) \ {q}) |
        η ≤ |⟪(1 / ‖x - q‖) • (x - q), (1 / r i) • (c i - x)⟫_ℝ|} := by
  have hdom : MeasurableSet
      ((Metric.sphere (c i) (r i) \ (⋃ j ∈ J.erase i, Metric.closedBall (c j) (r j))) ∩
        (Metric.ball q (s i) \ {q})) :=
    (measurableSet_exposedFace c r J i).inter
      (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton q))
  have hsub1 : Measurable fun x : EuclideanSpace ℝ (Fin n) => x - q :=
    (continuous_id.sub continuous_const).measurable
  have hu : Measurable fun x : EuclideanSpace ℝ (Fin n) => (1 / ‖x - q‖) • (x - q) :=
    (measurable_const.div (continuous_norm.measurable.comp hsub1)).smul hsub1
  have hn : Measurable fun x : EuclideanSpace ℝ (Fin n) => (1 / r i) • (c i - x) :=
    ((continuous_const.sub continuous_id).const_smul (1 / r i)).measurable
  have habs : Measurable fun x : EuclideanSpace ℝ (Fin n) =>
      |⟪(1 / ‖x - q‖) • (x - q), (1 / r i) • (c i - x)⟫_ℝ| :=
    continuous_abs.measurable.comp
      ((Continuous.inner continuous_fst continuous_snd).measurable.comp (hu.prodMk hn))
  exact hdom.inter (measurableSet_le measurable_const habs)

/-- Pointwise reciprocity: whenever `J ⊆ I_full`, `x` lies in the full
exposed face `F_i(I_full)`, `0 < ‖q - x‖ < s_i`, and `q` belongs to `A_{i,η}(x)`, `x` lies in the
`η`-transverse subunion face slice `F̃_i^{(η)}(q)`. -/
theorem mem_subunion_transverseSlice_of_nongrazing {n : ℕ} {ι : Type*} [DecidableEq ι]
    (c : ι → EuclideanSpace ℝ (Fin n)) (r s : ι → ℝ)
    {J I_full : Finset ι} (hJ : J ⊆ I_full) {i : ι}
    {x q : EuclideanSpace ℝ (Fin n)} {η : ℝ}
    (hxF : x ∈ Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j)))
    (hq_pos : 0 < ‖q - x‖) (hq_lt : ‖q - x‖ < s i)
    (hq_ng : η ≤ ⟪(1 / ‖q - x‖) • (q - x), (1 / r i) • (c i - x)⟫_ℝ) :
    x ∈ {y ∈ (Metric.sphere (c i) (r i) \ (⋃ j ∈ J.erase i, Metric.closedBall (c j) (r j))) ∩
          (Metric.ball q (s i) \ {q}) |
        η ≤ |⟪(1 / ‖y - q‖) • (y - q), (1 / r i) • (c i - y)⟫_ℝ|} := by
  refine ⟨⟨subunion_exposedFace_mono c r hJ i hxF, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      exact hq_lt
    · intro hxeq
      rw [Set.mem_singleton_iff] at hxeq
      subst hxeq
      simp at hq_pos
  · have hneg :
        ⟪(1 / ‖x - q‖) • (x - q), (1 / r i) • (c i - x)⟫_ℝ =
          -⟪(1 / ‖q - x‖) • (q - x), (1 / r i) • (c i - x)⟫_ℝ := by
      rw [norm_sub_rev x q, show x - q = -(q - x) by abel, smul_neg, inner_neg_left]
    rw [hneg, abs_neg]
    exact hq_ng.trans (le_abs_self _)

/-- Unconditional dimension-free Euler bound `(1 + 2 / n) ^ ((n - 1) / 2) < exp 1` for all `n ≥ 1`. -/
theorem one_add_two_div_nat_rpow_half_pred_lt_exp_one {n : ℕ} (hn : 1 ≤ n) :
    (1 + 2 / (n : ℝ)) ^ (((n - 1 : ℕ) : ℝ) / 2) < Real.exp 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase_pos : 0 < 1 + 2 / (n : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hbase_pos, Real.exp_lt_exp]
  have hexp_nonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) / 2 := by positivity
  have hlog_le : Real.log (1 + 2 / (n : ℝ)) ≤ 2 / (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hbase_pos]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
  calc
    Real.log (1 + 2 / (n : ℝ)) * (((n - 1 : ℕ) : ℝ) / 2)
        ≤ (2 / (n : ℝ)) * (((n - 1 : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hlog_le hexp_nonneg
    _ = ((n : ℝ) - 1) / (n : ℝ) := by
          rw [hcast]
          field_simp [hn_pos.ne']
    _ < 1 := by
          rw [div_lt_one hn_pos]
          linarith

/-- Concavity lower bound on `Real.log (1 + (1 / 2) * cTilde₀ ^ 2)` and scale-window dominance at
`c₀ = Real.sqrt δ_*`:
for every `n ≥ 1`, `δ_* ∈ Set.Ioc (0: ℝ) 1`, and `W ≥ 1`, setting
`c₀ = Real.sqrt δ_*` and `cTilde₀ = c₀ / Real.sqrt (1 + 2 / (n: ℝ))`, strict concavity of
`Real.log` on `(0, ∞)` yields
`Real.log (3 / 2: ℝ) * cTilde₀ ^ 2 < Real.log (1 + (1 / 2: ℝ) * cTilde₀ ^ 2)` and
`1 < Real.log (2 * W) / (Real.log (3 / 2: ℝ) * cTilde₀ ^ 2)`. -/
theorem log_concavity_and_window_bounds_at_sqrt_delta {n : ℕ} (hn : 1 ≤ n)
    {δ_star W c₀ cTilde₀ : ℝ} (hδ : δ_star ∈ Set.Ioc (0 : ℝ) 1) (hW : 1 ≤ W)
    (hc₀ : c₀ = Real.sqrt δ_star)
    (hcTilde₀ : cTilde₀ = c₀ / Real.sqrt (1 + 2 / (n : ℝ))) :
    Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2 < Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2) ∧
      1 < Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h12n_gt : 1 < 1 + 2 / (n : ℝ) := by
    have : 0 < 2 / (n : ℝ) := by positivity
    linarith
  have hcTilde_sq : cTilde₀ ^ 2 = δ_star / (1 + 2 / (n : ℝ)) := by
    rw [hcTilde₀, hc₀, div_pow, Real.sq_sqrt hδ.1.le, Real.sq_sqrt (by positivity)]
  have hcTilde_sq_pos : 0 < cTilde₀ ^ 2 := by
    rw [hcTilde_sq]
    exact div_pos hδ.1 (by positivity)
  have hcTilde_sq_lt_one : cTilde₀ ^ 2 < 1 := by
    rw [hcTilde_sq, div_lt_one (by positivity)]
    exact hδ.2.trans_lt h12n_gt
  have hconc := strictConcaveOn_log_Ioi.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (3 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (by norm_num)
    (show 0 < 1 - cTilde₀ ^ 2 by linarith)
    hcTilde_sq_pos (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have harg : (1 - cTilde₀ ^ 2) * 1 + cTilde₀ ^ 2 * (3 / 2 : ℝ) =
      1 + (1 / 2 : ℝ) * cTilde₀ ^ 2 := by ring
  rw [harg, mul_comm (cTilde₀ ^ 2)] at hconc
  refine ⟨hconc, ?_⟩
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hden_pos : 0 < Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2 := mul_pos hlog32_pos hcTilde_sq_pos
  rw [one_lt_div hden_pos]
  calc
    Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2 < Real.log (3 / 2 : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hcTilde_sq_lt_one hlog32_pos
    _ = Real.log (3 / 2 : ℝ) := mul_one _
    _ < Real.log (2 * W) := Real.log_lt_log (by norm_num) (by linarith)

/-- Explicit proposition predicate encoding the atom-centered multi-scale
ray-transversality bound for a
surface measure `σ` (such as `(n - 1)`-dimensional Hausdorff measure `μH[(n - 1: ℕ)]`) on a
ball subcollection `J`. -/
def HasRayTransversalityBound {n : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Measure (EuclideanSpace ℝ (Fin n)))
    (c : ι → EuclideanSpace ℝ (Fin n)) (r s : ι → ℝ) (J : Finset ι) : Prop :=
  ∀ (q : EuclideanSpace ℝ (Fin n)) (s_min W c_ratio η : ℝ),
    0 < s_min → 1 ≤ W → c_ratio ∈ Set.Ioc (0 : ℝ) 1 → η ∈ Set.Ioc (0 : ℝ) 1 →
    (∀ i ∈ J, s i ∈ Set.Icc s_min (W * s_min)) →
    (∀ i ∈ J, c_ratio * s i ≤ r i) →
    ∑ i ∈ J,
      (σ {x ∈ (Metric.sphere (c i) (r i) \ (⋃ j ∈ J.erase i, Metric.closedBall (c j) (r j))) ∩
            (Metric.ball q (s i) \ {q}) |
          η ≤ |⟪(1 / ‖x - q‖) • (x - q), (1 / r i) • (c i - x)⟫_ℝ|}).toReal /
        ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
      (4 / η) * (1 + Real.log (2 * W) / Real.log (1 + η * c_ratio))

/-- **Multi-Scale Moment-Barycenter Non-Grazing Bound:**
Given a finite atomic measure `(P, w, p)` of total mass `M = ∑ a ∈ P, w a > 0`, active Laguerre
cells `I_full` with active subsets `S i ⊆ P`, masses `m i = ∑ a ∈ S i, w a > 0`, barycenters
`c i = (1 / m i) • ∑ a ∈ S i, w a • p a`, radii `r i = R i * √(1 - z i)`, ball-cut radii
`s i = √(1 + 2 / n) * R i`, and the atom-centered ray-transversality bound on
`J_{c₀} = {i ∈ I_full: R i ∈ [R_min, W * R_min] ∧ c₀ ≤ √(1 - z i)}`, proves BOTH halves of
`(6.3)` unconditionally via `(6.2)`, subunion exposed-face monotonicity, and Tonelli/Fubini. -/
theorem multiscale_nongrazing_shell_bound_eq_6_3 {α ι : Type*} [DecidableEq ι] {n : ℕ}
    (hn : 1 ≤ n)
    (σ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ P, 0 ≤ w a)
    {M : ℝ} (hM : M = ∑ a ∈ P, w a) (hM_pos : 0 < M)
    (I_full : Finset ι) (S : ι → Finset α)
    (m R z r s : ι → ℝ) (c : ι → EuclideanSpace ℝ (Fin n))
    (hS_sub : ∀ i ∈ I_full, S i ⊆ P)
    (hm_def : ∀ i ∈ I_full, m i = ∑ a ∈ S i, w a)
    (hm_pos : ∀ i ∈ I_full, 0 < m i)
    (hc_def : ∀ i ∈ I_full, c i = (1 / m i) • ∑ a ∈ S i, w a • p a)
    (hR_pos : ∀ i ∈ I_full, 0 < R i)
    (hz_mem : ∀ i ∈ I_full, z i ∈ Set.Ico (0 : ℝ) 1)
    (hr_def : ∀ i ∈ I_full, r i = R i * Real.sqrt (1 - z i))
    (hs_def : ∀ i ∈ I_full, s i = Real.sqrt (1 + 2 / (n : ℝ)) * R i)
    (hball_cut : ∀ i ∈ I_full, ∀ x ∈
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j)),
      ∀ a ∈ S i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ < s i)
    (hσ_fin : ∀ i ∈ I_full, σ (Metric.sphere (c i) (r i)) ≠ ⊤)
    {R_min W c₀ cTilde₀ : ℝ} (_hR_min : 0 < R_min) (_hW : 1 ≤ W)
    (hc₀_mem : c₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hcTilde₀ : cTilde₀ = c₀ / Real.sqrt (1 + 2 / (n : ℝ)))
    {J_c₀ : Finset ι}
    (hJ_def : J_c₀ = I_full.filter
      (fun i => R i ∈ Set.Icc R_min (W * R_min) ∧ c₀ ≤ Real.sqrt (1 - z i)))
    (hray : ∀ a ∈ P,
      ∑ i ∈ J_c₀,
        (σ {x ∈ (Metric.sphere (c i) (r i) \ (⋃ j ∈ J_c₀.erase i, Metric.closedBall (c j) (r j))) ∩
              (Metric.ball (p a) (s i) \ {p a}) |
            (1 / 2 : ℝ) * cTilde₀ ≤
              |⟪(1 / ‖x - p a‖) • (x - p a), (1 / r i) • (c i - x)⟫_ℝ|}).toReal /
          ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
        (4 / ((1 / 2 : ℝ) * cTilde₀)) *
          (1 + Real.log (2 * W) / Real.log (1 + ((1 / 2 : ℝ) * cTilde₀) * cTilde₀))) :
    let F_i := fun i =>
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j))
    ((1 / M) * ∑ i ∈ J_c₀,
        m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
      (16 / cTilde₀ ^ 2) *
        (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2))) ∧
    ((1 / M) * ∑ i ∈ J_c₀,
        m i * (σ (F_i i)).toReal /
          ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i)) ≤
      (16 * Real.exp 1 / (c₀ * cTilde₀ ^ 2)) *
        (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2))) := by
  classical
  intro F_i
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have homega_pos : 0 < omega_n n := omega_n_pos n
  have h12n_pos : 0 < 1 + 2 / (n : ℝ) := by positivity
  have h12n_gt : 1 < 1 + 2 / (n : ℝ) := by
    have : 0 < 2 / (n : ℝ) := by positivity
    linarith
  have hsqrt12n_gt : 1 < Real.sqrt (1 + 2 / (n : ℝ)) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 2 / (n : ℝ)) := Real.sqrt_lt_sqrt zero_le_one h12n_gt
  have hsqrt12n_pos : 0 < Real.sqrt (1 + 2 / (n : ℝ)) := zero_lt_one.trans hsqrt12n_gt
  have hc₀_pos : 0 < c₀ := hc₀_mem.1
  have hcTilde_pos : 0 < cTilde₀ := by
    rw [hcTilde₀]
    exact div_pos hc₀_pos hsqrt12n_pos
  have hcTilde_lt_one : cTilde₀ < 1 := by
    rw [hcTilde₀, div_lt_one hsqrt12n_pos]
    exact hc₀_mem.2.trans_lt hsqrt12n_gt
  set η : ℝ := (1 / 2 : ℝ) * cTilde₀ with hη_def
  have hη_pos : 0 < η := by positivity
  have hJ_sub : J_c₀ ⊆ I_full := by
    rw [hJ_def]
    exact Finset.filter_subset _ _
  set Ftilde : ι → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) := fun i q =>
    {x ∈ (Metric.sphere (c i) (r i) \ (⋃ j ∈ J_c₀.erase i, Metric.closedBall (c j) (r j))) ∩
        (Metric.ball q (s i) \ {q}) |
      η ≤ |⟪(1 / ‖x - q‖) • (x - q), (1 / r i) • (c i - x)⟫_ℝ|}
  -- Step 1: Cellwise Tonelli/Fubini integrating (6.2) over x ∈ F_i(i) against surface measure σ.
  have hcell_fubini : ∀ i ∈ J_c₀,
      η * m i * (σ (F_i i)).toReal ≤ ∑ a ∈ P, w a * (σ (Ftilde i (p a))).toReal := by
    intro i hiJ
    have hi : i ∈ I_full := hJ_sub hiJ
    have hi_cond : R i ∈ Set.Icc R_min (W * R_min) ∧ c₀ ≤ Real.sqrt (1 - z i) := by
      rw [hJ_def, Finset.mem_filter] at hiJ
      exact hiJ.2
    have h1z_pos : 0 < 1 - z i := by linarith [(hz_mem i hi).2]
    have hsqrt1z_pos : 0 < Real.sqrt (1 - z i) := Real.sqrt_pos.mpr h1z_pos
    have hri_pos : 0 < r i := by
      rw [hr_def i hi]
      exact mul_pos (hR_pos i hi) hsqrt1z_pos
    have hsi_pos : 0 < s i := by
      rw [hs_def i hi]
      exact mul_pos hsqrt12n_pos (hR_pos i hi)
    have hri_lt_si : r i < s i := by
      rw [hr_def i hi, hs_def i hi, mul_comm (Real.sqrt _) (R i)]
      refine mul_lt_mul_of_pos_left ?_ (hR_pos i hi)
      have h1z_le : 1 - z i ≤ 1 := by linarith [(hz_mem i hi).1]
      exact (Real.sqrt_le_one.mpr h1z_le).trans_lt hsqrt12n_gt
    set ρ_i : ℝ := r i / s i
    have hρ_eq : ρ_i = Real.sqrt (1 - z i) / Real.sqrt (1 + 2 / (n : ℝ)) := by
      dsimp [ρ_i]
      rw [hr_def i hi, hs_def i hi]
      field_simp [(hR_pos i hi).ne', hsqrt12n_pos.ne']
    have hcTilde_le_ρ : cTilde₀ ≤ ρ_i := by
      rw [hcTilde₀, hρ_eq]
      exact div_le_div_of_nonneg_right hi_cond.2 hsqrt12n_pos.le
    have hη_lt_ρ : η < ρ_i := by linarith
    -- Pointwise inequality on F_i(i) from Theorem 6.1(1) + subunion reciprocity.
    have hpt_on_F : ∀ x ∈ F_i i,
        η * m i ≤ ∑ a ∈ P, w a * (Ftilde i (p a)).indicator (fun _ => (1 : ℝ)) x := by
      intro x hxF
      have hx_sphere : x ∈ Metric.sphere (c i) (r i) := hxF.1
      have hr_norm : r i = ‖c i - x‖ := by
        rw [Metric.mem_sphere, dist_eq_norm, norm_sub_rev] at hx_sphere
        exact hx_sphere.symm
      have hw_Si : ∀ a ∈ S i, 0 ≤ w a := fun a ha => hw_nonneg a (hS_sub i hi ha)
      have hpz := (moment_barycenter_nongrazing_finset (S i) w p x hw_Si (hm_def i hi)
        (hm_pos i hi) (hc_def i hi) hr_norm hri_pos hri_lt_si rfl rfl hη_pos hη_lt_ρ
        (hball_cut i hi x hxF)).2
      have hratio_ge : η ≤ (ρ_i - η) / (1 - η) := by
        have h1η : 0 < 1 - η := by linarith
        rw [le_div_iff₀ h1η]
        have : η * (1 - η) ≤ (cTilde₀ - η) := by
          dsimp [η]
          nlinarith
        linarith
      have hfilter_ge : η * m i ≤
          ∑ a ∈ (S i).filter
            (fun a => η ≤ ⟪(1 / ‖p a - x‖) • (p a - x), (1 / r i) • (c i - x)⟫_ℝ), w a := by
        exact (mul_le_mul_of_nonneg_right hratio_ge (hm_pos i hi).le).trans
          ((le_div_iff₀ (hm_pos i hi)).mp hpz)
      refine hfilter_ge.trans ?_
      calc
        ∑ a ∈ (S i).filter
            (fun a => η ≤ ⟪(1 / ‖p a - x‖) • (p a - x), (1 / r i) • (c i - x)⟫_ℝ), w a
            ≤ ∑ a ∈ (S i).filter
                (fun a => η ≤ ⟪(1 / ‖p a - x‖) • (p a - x), (1 / r i) • (c i - x)⟫_ℝ),
                w a * (Ftilde i (p a)).indicator (fun _ => (1 : ℝ)) x := by
              refine Finset.sum_le_sum fun a ha => ?_
              obtain ⟨haS, ha_ng⟩ := Finset.mem_filter.mp ha
              have hxFt : x ∈ Ftilde i (p a) :=
                mem_subunion_transverseSlice_of_nongrazing c r s hJ_sub hxF
                  (hball_cut i hi x hxF a haS).1 (hball_cut i hi x hxF a haS).2 ha_ng
              rw [Set.indicator_of_mem hxFt, mul_one]
        _ ≤ ∑ a ∈ P, w a * (Ftilde i (p a)).indicator (fun _ => (1 : ℝ)) x := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                ((Finset.filter_subset _ (S i)).trans (hS_sub i hi)) fun a haP _ => ?_
              exact mul_nonneg (hw_nonneg a haP)
                (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    -- Restrict σ to F_i(i): this restricted measure is finite because F_i(i) ⊆ sphere(c i, r i).
    have hFi_meas : MeasurableSet (F_i i) := measurableSet_exposedFace c r I_full i
    have hFi_lt_top : σ (F_i i) < ⊤ :=
      (measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr (hσ_fin i hi))
    let σ_i : Measure (EuclideanSpace ℝ (Fin n)) := σ.restrict (F_i i)
    have : IsFiniteMeasure σ_i := isFiniteMeasure_restrict.mpr hFi_lt_top.ne
    have hFt_meas : ∀ a, MeasurableSet (Ftilde i (p a)) :=
      fun a => measurableSet_transverseSlice c r s J_c₀ i (p a) η
    have hsum_int : Integrable
        (fun x => ∑ a ∈ P, w a * (Ftilde i (p a)).indicator (fun _ => (1 : ℝ)) x) σ_i :=
      integrable_finsetSum P fun a _ =>
        ((integrable_const (1 : ℝ)).indicator (hFt_meas a)).const_mul (w a)
    have hae_F : (fun _ => η * m i) ≤ᵐ[σ_i]
        fun x => ∑ a ∈ P, w a * (Ftilde i (p a)).indicator (fun _ => (1 : ℝ)) x :=
      (ae_restrict_iff' hFi_meas).mpr (Filter.Eventually.of_forall hpt_on_F)
    have hint_F := integral_mono_ae (integrable_const (η * m i)) hsum_int hae_F
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
      mul_comm ((σ (F_i i)).toReal), mul_assoc η, ← mul_assoc,
      integral_finsetSum P (fun a _ =>
        ((integrable_const (1 : ℝ)).indicator (hFt_meas a)).const_mul (w a))] at hint_F
    refine hint_F.trans ?_
    refine Finset.sum_le_sum fun a haP => ?_
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hFt_meas a), smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply (hFt_meas a)]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg a haP)
    have hFt_lt_top : σ (Ftilde i (p a)) < ⊤ := by
      have hsub_sph : Ftilde i (p a) ⊆ Metric.sphere (c i) (r i) :=
        fun x hx => hx.1.1.1
      exact (measure_mono hsub_sph).trans_lt (lt_top_iff_ne_top.mpr (hσ_fin i hi))
    exact ENNReal.toReal_mono hFt_lt_top.ne (measure_mono Set.inter_subset_left)
  -- Step 2: Normalize by n * omega_n n * s_i ^ (n - 1), sum over J_{c₀}, swap sums, apply (1.7).
  have hsum_scaled :
      η * ∑ i ∈ J_c₀, m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
        ∑ a ∈ P, w a *
          (∑ i ∈ J_c₀,
            (σ (Ftilde i (p a))).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ J_c₀, η * (m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)))
          ≤ ∑ i ∈ J_c₀,
              ∑ a ∈ P,
                w a * ((σ (Ftilde i (p a))).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
            refine Finset.sum_le_sum fun i hiJ => ?_
            have hi : i ∈ I_full := hJ_sub hiJ
            have hsi_pos : 0 < s i := by
              rw [hs_def i hi]
              exact mul_pos hsqrt12n_pos (hR_pos i hi)
            have hden_pos : 0 < (n : ℝ) * omega_n n * s i ^ (n - 1) := by positivity
            have hdiv := div_le_div_of_nonneg_right (hcell_fubini i hiJ) hden_pos.le
            rw [show η * m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)) =
              η * (m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) by ring] at hdiv
            refine hdiv.trans_eq ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
      _ = ∑ a ∈ P,
            ∑ i ∈ J_c₀,
              w a * ((σ (Ftilde i (p a))).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) :=
            Finset.sum_comm
      _ = ∑ a ∈ P, w a *
            (∑ i ∈ J_c₀,
              (σ (Ftilde i (p a))).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum]
  set B_ray : ℝ := (4 / η) * (1 + Real.log (2 * W) / Real.log (1 + η * cTilde₀))
  have hsum_ray :
      ∑ a ∈ P, w a *
          (∑ i ∈ J_c₀,
            (σ (Ftilde i (p a))).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) ≤
        M * B_ray := by
    calc
      ∑ a ∈ P, w a *
          (∑ i ∈ J_c₀,
            (σ (Ftilde i (p a))).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)))
          ≤ ∑ a ∈ P, w a * B_ray :=
            Finset.sum_le_sum fun a haP =>
              mul_le_mul_of_nonneg_left (hray a haP) (hw_nonneg a haP)
      _ = M * B_ray := by rw [← Finset.sum_mul, ← hM]
  have hleft_half :
      (1 / M) * ∑ i ∈ J_c₀,
          m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
        (16 / cTilde₀ ^ 2) *
          (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2)) := by
    have hcomb := hsum_scaled.trans hsum_ray
    have hdivM :
        (1 / M) * ∑ i ∈ J_c₀,
            m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
          B_ray / η := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ hM_pos hη_pos]
      linarith
    refine hdivM.trans_eq ?_
    dsimp [B_ray, η]
    field_simp [hcTilde_pos.ne']
    ring_nf
  refine ⟨hleft_half, ?_⟩
  -- Step 3: Right half of (6.3) using (1 + 2/n)^((n-1)/2) < exp 1 and c₀ ≤ √(1 - z i).
  have heuler : (Real.sqrt (1 + 2 / (n : ℝ))) ^ (n - 1) ≤ Real.exp 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h12n_pos.le]
    rw [show (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) / 2 by ring]
    exact (one_add_two_div_nat_rpow_half_pred_lt_exp_one hn).le
  have hpsi_le_scale :
      ∑ i ∈ J_c₀,
          m i * (σ (F_i i)).toReal /
            ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i)) ≤
        (Real.exp 1 / c₀) *
          ∑ i ∈ J_c₀, m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hiJ => ?_
    have hi : i ∈ I_full := hJ_sub hiJ
    have hi_c0 : c₀ ≤ Real.sqrt (1 - z i) := by
      rw [hJ_def, Finset.mem_filter] at hiJ
      exact hiJ.2.2
    have hRi_pos : 0 < R i := hR_pos i hi
    have hsqrt1z_pos : 0 < Real.sqrt (1 - z i) := hc₀_pos.trans_le hi_c0
    have hs_pow : s i ^ (n - 1) = (Real.sqrt (1 + 2 / (n : ℝ))) ^ (n - 1) * R i ^ (n - 1) := by
      rw [hs_def i hi, mul_pow]
    have hnum_nonneg : 0 ≤ m i * (σ (F_i i)).toReal :=
      mul_nonneg (hm_pos i hi).le ENNReal.toReal_nonneg
    have hratio :
        s i ^ (n - 1) / (R i ^ (n - 1) * Real.sqrt (1 - z i)) ≤ Real.exp 1 / c₀ := by
      rw [hs_pow, mul_comm ((Real.sqrt _) ^ (n - 1)), mul_div_mul_left _ _ (pow_ne_zero _ hRi_pos.ne')]
      exact div_le_div₀ (Real.exp_pos 1).le heuler hc₀_pos hi_c0
    calc
      m i * (σ (F_i i)).toReal /
          ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))
          = (s i ^ (n - 1) / (R i ^ (n - 1) * Real.sqrt (1 - z i))) *
              (m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
            have hspow_ne : s i ^ (n - 1) ≠ 0 := by
              rw [hs_pow]
              exact mul_ne_zero (pow_ne_zero _ hsqrt12n_pos.ne') (pow_ne_zero _ hRi_pos.ne')
            field_simp [hn_pos.ne', homega_pos.ne', (pow_ne_zero (n - 1) hRi_pos.ne'),
              hsqrt1z_pos.ne', hspow_ne]
      _ ≤ (Real.exp 1 / c₀) *
            (m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
            refine mul_le_mul_of_nonneg_right hratio ?_
            have hsi_pos : 0 < s i := by
              rw [hs_def i hi]
              exact mul_pos hsqrt12n_pos hRi_pos
            exact div_nonneg hnum_nonneg (by positivity)
  have hmul_M := mul_le_mul_of_nonneg_left hpsi_le_scale (one_div_nonneg.mpr hM_pos.le)
  calc
    (1 / M) * ∑ i ∈ J_c₀,
        m i * (σ (F_i i)).toReal /
          ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))
        ≤ (Real.exp 1 / c₀) *
            ((1 / M) * ∑ i ∈ J_c₀,
              m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
          linarith
    _ ≤ (Real.exp 1 / c₀) *
          ((16 / cTilde₀ ^ 2) *
            (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2))) :=
          mul_le_mul_of_nonneg_left hleft_half (div_nonneg (Real.exp_pos 1).le hc₀_pos.le)
    _ = (16 * Real.exp 1 / (c₀ * cTilde₀ ^ 2)) *
          (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2)) := by
          ring

/-- Convenience wrapper for `multiscale_nongrazing_shell_bound_eq_6_3` discharging all scale and
radius-ratio preconditions of `HasRayTransversalityBound`
automatically. -/
theorem multiscale_nongrazing_shell_bound_of_hasRayTransversality {α ι : Type*} [DecidableEq ι]
    {n : ℕ} (hn : 1 ≤ n)
    (σ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ P, 0 ≤ w a)
    {M : ℝ} (hM : M = ∑ a ∈ P, w a) (hM_pos : 0 < M)
    (I_full : Finset ι) (S : ι → Finset α)
    (m R z r s : ι → ℝ) (c : ι → EuclideanSpace ℝ (Fin n))
    (hS_sub : ∀ i ∈ I_full, S i ⊆ P)
    (hm_def : ∀ i ∈ I_full, m i = ∑ a ∈ S i, w a)
    (hm_pos : ∀ i ∈ I_full, 0 < m i)
    (hc_def : ∀ i ∈ I_full, c i = (1 / m i) • ∑ a ∈ S i, w a • p a)
    (hR_pos : ∀ i ∈ I_full, 0 < R i)
    (hz_mem : ∀ i ∈ I_full, z i ∈ Set.Ico (0 : ℝ) 1)
    (hr_def : ∀ i ∈ I_full, r i = R i * Real.sqrt (1 - z i))
    (hs_def : ∀ i ∈ I_full, s i = Real.sqrt (1 + 2 / (n : ℝ)) * R i)
    (hball_cut : ∀ i ∈ I_full, ∀ x ∈
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j)),
      ∀ a ∈ S i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ < s i)
    (hσ_fin : ∀ i ∈ I_full, σ (Metric.sphere (c i) (r i)) ≠ ⊤)
    {R_min W c₀ cTilde₀ : ℝ} (hR_min : 0 < R_min) (hW : 1 ≤ W)
    (hc₀_mem : c₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hcTilde₀ : cTilde₀ = c₀ / Real.sqrt (1 + 2 / (n : ℝ)))
    {J_c₀ : Finset ι}
    (hJ_def : J_c₀ = I_full.filter
      (fun i => R i ∈ Set.Icc R_min (W * R_min) ∧ c₀ ≤ Real.sqrt (1 - z i)))
    (hray_pred : HasRayTransversalityBound σ c r s J_c₀) :
    let F_i := fun i =>
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j))
    ((1 / M) * ∑ i ∈ J_c₀,
        m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
      (16 / cTilde₀ ^ 2) *
        (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2))) ∧
    ((1 / M) * ∑ i ∈ J_c₀,
        m i * (σ (F_i i)).toReal /
          ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i)) ≤
      (16 * Real.exp 1 / (c₀ * cTilde₀ ^ 2)) *
        (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h12n_gt : 1 < 1 + 2 / (n : ℝ) := by
    have : 0 < 2 / (n : ℝ) := by positivity
    linarith
  have hsqrt12n_gt : 1 < Real.sqrt (1 + 2 / (n : ℝ)) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 2 / (n : ℝ)) := Real.sqrt_lt_sqrt zero_le_one h12n_gt
  have hsqrt12n_pos : 0 < Real.sqrt (1 + 2 / (n : ℝ)) := zero_lt_one.trans hsqrt12n_gt
  have hcTilde_pos : 0 < cTilde₀ := by
    rw [hcTilde₀]
    exact div_pos hc₀_mem.1 hsqrt12n_pos
  have hcTilde_le_one : cTilde₀ ≤ 1 := by
    rw [hcTilde₀, div_le_one hsqrt12n_pos]
    exact hc₀_mem.2.trans hsqrt12n_gt.le
  refine multiscale_nongrazing_shell_bound_eq_6_3 hn σ P w p hw_nonneg hM hM_pos I_full S
    m R z r s c hS_sub hm_def hm_pos hc_def hR_pos hz_mem hr_def hs_def hball_cut hσ_fin
    hR_min hW hc₀_mem hcTilde₀ hJ_def ?_
  intro a _
  refine hray_pred (p a) (Real.sqrt (1 + 2 / (n : ℝ)) * R_min) W cTilde₀ ((1 / 2 : ℝ) * cTilde₀)
    (mul_pos hsqrt12n_pos hR_min) hW ⟨hcTilde_pos, hcTilde_le_one⟩
    ⟨by positivity, by linarith⟩ ?_ ?_
  · intro i hiJ
    rw [hJ_def, Finset.mem_filter] at hiJ
    rw [hs_def i hiJ.1]
    exact ⟨mul_le_mul_of_nonneg_left hiJ.2.1.1 hsqrt12n_pos.le,
      (mul_le_mul_of_nonneg_left hiJ.2.1.2 hsqrt12n_pos.le).trans_eq (by ring)⟩
  · intro i hiJ
    rw [hJ_def, Finset.mem_filter] at hiJ
    rw [hr_def i hiJ.1, hs_def i hiJ.1, hcTilde₀]
    have hcalc :
        (c₀ / Real.sqrt (1 + 2 / (n : ℝ))) * (Real.sqrt (1 + 2 / (n : ℝ)) * R i) =
          R i * c₀ := by
      field_simp [hsqrt12n_pos.ne']
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left hiJ.2.2 (hR_pos i hiJ.1).le

/-- Unconditional calculus core converting the right-hand side of `(6.3)` at `c₀ = Real.sqrt δ_*`
into the explicit dimension-free upper bounds `(288 * exp 1 / log (3 / 2)) * δ_* ^ (-5/2) * log(2W)`
for all `n ≥ 1` and `(128 * exp 1 / log (3 / 2)) * δ_* ^ (-5/2) * log(2W)` for all `n ≥ 2`. -/
theorem eq_6_3_rhs_lt_universal_delta_bound {n : ℕ} (hn : 1 ≤ n)
    {δ_star W c₀ cTilde₀ : ℝ} (hδ : δ_star ∈ Set.Ioc (0 : ℝ) 1) (hW : 1 ≤ W)
    (hc₀ : c₀ = Real.sqrt δ_star)
    (hcTilde₀ : cTilde₀ = c₀ / Real.sqrt (1 + 2 / (n : ℝ))) :
    ((16 * Real.exp 1 / (c₀ * cTilde₀ ^ 2)) *
        (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2)) <
      (288 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
        δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)) ∧
    (2 ≤ n →
      (16 * Real.exp 1 / (c₀ * cTilde₀ ^ 2)) *
          (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2)) <
        (128 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
          δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)) := by
  obtain ⟨hlog_conc, hone_lt⟩ :=
    log_concavity_and_window_bounds_at_sqrt_delta hn hδ hW hc₀ hcTilde₀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h12n_pos : 0 < 1 + 2 / (n : ℝ) := by positivity
  have hsqrt12n_pos : 0 < Real.sqrt (1 + 2 / (n : ℝ)) := Real.sqrt_pos.mpr h12n_pos
  have hc₀_pos : 0 < c₀ := by rw [hc₀]; exact Real.sqrt_pos.mpr hδ.1
  have hcTilde_pos : 0 < cTilde₀ := by rw [hcTilde₀]; exact div_pos hc₀_pos hsqrt12n_pos
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2W_pos : 0 < Real.log (2 * W) := Real.log_pos (by linarith)
  have hden_pos : 0 < Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2 := by positivity
  have hdiv_lt :
      Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2) <
        Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2) :=
    div_lt_div_of_pos_left hlog2W_pos hden_pos hlog_conc
  have hbracket_lt :
      1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2) <
        2 * (Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)) := by
    linarith
  have hpref_pos : 0 < 16 * Real.exp 1 / (c₀ * cTilde₀ ^ 2) := by positivity
  have hstep1 :
      (16 * Real.exp 1 / (c₀ * cTilde₀ ^ 2)) *
          (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) * cTilde₀ ^ 2)) <
        (32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
          (1 + 2 / (n : ℝ)) ^ 2 * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W) := by
    have hmul := mul_lt_mul_of_pos_left hbracket_lt hpref_pos
    refine hmul.trans_eq ?_
    have hcTilde_sq : cTilde₀ ^ 2 = δ_star / (1 + 2 / (n : ℝ)) := by
      rw [hcTilde₀, hc₀, div_pow, Real.sq_sqrt hδ.1.le, Real.sq_sqrt h12n_pos.le]
    have hδ_pow : (c₀ * (δ_star / (1 + 2 / (n : ℝ))) ^ 2)⁻¹ =
        (1 + 2 / (n : ℝ)) ^ 2 * δ_star ^ (-(5 / 2 : ℝ)) := by
      have hsqrt_mul : c₀ * δ_star ^ 2 = δ_star ^ (5 / 2 : ℝ) := by
        rw [hc₀, Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add hδ.1]
        norm_num
      rw [div_pow, ← mul_div_assoc, inv_div, hsqrt_mul, Real.rpow_neg hδ.1.le, div_eq_mul_inv]
    calc
      (16 * Real.exp 1 / (c₀ * cTilde₀ ^ 2)) *
          (2 * (Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)))
          = (32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
              (c₀ * (cTilde₀ ^ 2) ^ 2)⁻¹ * Real.log (2 * W) := by
            field_simp [hc₀_pos.ne', hcTilde_pos.ne', hlog32_pos.ne']
            ring
      _ = (32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
            (1 + 2 / (n : ℝ)) ^ 2 * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W) := by
            rw [hcTilde_sq, hδ_pow]
            ring
  have hδ_rpow_pos : 0 < δ_star ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos hδ.1 _
  refine ⟨?_, ?_⟩
  · refine hstep1.trans_le ?_
    have h12n_le_3 : 1 + 2 / (n : ℝ) ≤ 3 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : 2 / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hn_pos]
        linarith
      linarith
    have hsq_le_9 : (1 + 2 / (n : ℝ)) ^ 2 ≤ 9 := by nlinarith
    have hconst_pos : 0 ≤ (32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
        δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W) := by positivity
    calc
      (32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
          (1 + 2 / (n : ℝ)) ^ 2 * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)
          = ((1 + 2 / (n : ℝ)) ^ 2) *
              ((32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
                δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)) := by ring
      _ ≤ 9 *
            ((32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
              δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)) :=
            mul_le_mul_of_nonneg_right hsq_le_9 hconst_pos
      _ = (288 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
            δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W) := by ring
  · intro hn2
    refine hstep1.trans_le ?_
    have h12n_le_2 : 1 + 2 / (n : ℝ) ≤ 2 := by
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn2'
      linarith
    have hsq_le_4 : (1 + 2 / (n : ℝ)) ^ 2 ≤ 4 := by nlinarith
    have hconst_pos : 0 ≤ (32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
        δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W) := by positivity
    calc
      (32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
          (1 + 2 / (n : ℝ)) ^ 2 * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)
          = ((1 + 2 / (n : ℝ)) ^ 2) *
              ((32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
                δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)) := by ring
      _ ≤ 4 *
            ((32 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
              δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)) :=
            mul_le_mul_of_nonneg_right hsq_le_4 hconst_pos
      _ = (128 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
            δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W) := by ring

/-- **Universal Dimension-Free Non-Grazing Multi-Scale Bound on `1 - z_i ≥ δ_*`**:
direct evaluation of `(6.3)` at `c₀ = Real.sqrt δ_*` (`δ_* ∈ Set.Ioc (0: ℝ) 1`, `W ≥ 1`) covers
the entire upper tail `{i ∈ I_full: R i ∈ [R_min, W * R_min] ∧ δ_* ≤ 1 - z i}` (including
singleton cells `z i = 0`) and yields
`Psi_{1 - z_i ≥ δ_*} ≤ (288 * exp 1 / log (3 / 2)) * δ_* ^ (-5/2) * log (2 * W)` for ALL `n ≥ 1`,
and `≤ (128 * exp 1 / log (3 / 2)) * δ_* ^ (-5/2) * log (2 * W)` for ALL `n ≥ 2`. -/
theorem universal_nongrazing_psi_bound_eq_6_4 {α ι : Type*} [DecidableEq ι] {n : ℕ}
    (hn : 1 ≤ n)
    (σ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ P, 0 ≤ w a)
    {M : ℝ} (hM : M = ∑ a ∈ P, w a) (hM_pos : 0 < M)
    (I_full : Finset ι) (S : ι → Finset α)
    (m R z r s : ι → ℝ) (c : ι → EuclideanSpace ℝ (Fin n))
    (hS_sub : ∀ i ∈ I_full, S i ⊆ P)
    (hm_def : ∀ i ∈ I_full, m i = ∑ a ∈ S i, w a)
    (hm_pos : ∀ i ∈ I_full, 0 < m i)
    (hc_def : ∀ i ∈ I_full, c i = (1 / m i) • ∑ a ∈ S i, w a • p a)
    (hR_pos : ∀ i ∈ I_full, 0 < R i)
    (hz_mem : ∀ i ∈ I_full, z i ∈ Set.Ico (0 : ℝ) 1)
    (hr_def : ∀ i ∈ I_full, r i = R i * Real.sqrt (1 - z i))
    (hs_def : ∀ i ∈ I_full, s i = Real.sqrt (1 + 2 / (n : ℝ)) * R i)
    (hball_cut : ∀ i ∈ I_full, ∀ x ∈
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j)),
      ∀ a ∈ S i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ < s i)
    (hσ_fin : ∀ i ∈ I_full, σ (Metric.sphere (c i) (r i)) ≠ ⊤)
    {R_min W δ_star : ℝ} (hR_min : 0 < R_min) (hW : 1 ≤ W)
    (hδ : δ_star ∈ Set.Ioc (0 : ℝ) 1)
    {J_δ : Finset ι}
    (hJ_δ : J_δ = I_full.filter
      (fun i => R i ∈ Set.Icc R_min (W * R_min) ∧ δ_star ≤ 1 - z i))
    (hray_pred : HasRayTransversalityBound σ c r s J_δ) :
    let F_i := fun i =>
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j))
    let Psi_δ := (1 / M) * ∑ i ∈ J_δ,
      m i * (σ (F_i i)).toReal /
        ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))
    Psi_δ ≤
      (288 * Real.exp 1 / Real.log (3 / 2 : ℝ)) * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W) ∧
    (2 ≤ n →
      Psi_δ ≤
        (128 * Real.exp 1 / Real.log (3 / 2 : ℝ)) * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)) := by
  intro F_i Psi_δ
  set c₀ : ℝ := Real.sqrt δ_star
  set cTilde₀ : ℝ := c₀ / Real.sqrt (1 + 2 / (n : ℝ))
  have hc₀_mem : c₀ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hδ.1, Real.sqrt_le_one.mpr hδ.2⟩
  have hJ_eq : J_δ = I_full.filter
      (fun i => R i ∈ Set.Icc R_min (W * R_min) ∧ c₀ ≤ Real.sqrt (1 - z i)) := by
    rw [hJ_δ]
    refine Finset.filter_congr fun i hi => ?_
    have h1z_nonneg : 0 ≤ 1 - z i := by linarith [(hz_mem i hi).2]
    rw [show c₀ = Real.sqrt δ_star from rfl, Real.sqrt_le_sqrt_iff h1z_nonneg]
  have h63 := (multiscale_nongrazing_shell_bound_of_hasRayTransversality hn σ P w p hw_nonneg
    hM hM_pos I_full S m R z r s c hS_sub hm_def hm_pos hc_def hR_pos hz_mem hr_def hs_def
    hball_cut hσ_fin hR_min hW hc₀_mem rfl hJ_eq hray_pred).2
  obtain ⟨h288, h128⟩ := eq_6_3_rhs_lt_universal_delta_bound hn hδ hW rfl rfl
  exact ⟨h63.trans h288.le, fun hn2 => h63.trans (h128 hn2).le⟩

/-- Direct specialization of `universal_nongrazing_psi_bound_eq_6_4` to `(n - 1)`-dimensional
Hausdorff measure `μH[((n - 1: ℕ): ℝ)]` (`\mathcal{H}^{n-1}`). -/
theorem universal_nongrazing_psi_bound_hausdorff {α ι : Type*} [DecidableEq ι] {n : ℕ}
    (hn : 1 ≤ n)
    (P : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ P, 0 ≤ w a)
    {M : ℝ} (hM : M = ∑ a ∈ P, w a) (hM_pos : 0 < M)
    (I_full : Finset ι) (S : ι → Finset α)
    (m R z r s : ι → ℝ) (c : ι → EuclideanSpace ℝ (Fin n))
    (hS_sub : ∀ i ∈ I_full, S i ⊆ P)
    (hm_def : ∀ i ∈ I_full, m i = ∑ a ∈ S i, w a)
    (hm_pos : ∀ i ∈ I_full, 0 < m i)
    (hc_def : ∀ i ∈ I_full, c i = (1 / m i) • ∑ a ∈ S i, w a • p a)
    (hR_pos : ∀ i ∈ I_full, 0 < R i)
    (hz_mem : ∀ i ∈ I_full, z i ∈ Set.Ico (0 : ℝ) 1)
    (hr_def : ∀ i ∈ I_full, r i = R i * Real.sqrt (1 - z i))
    (hs_def : ∀ i ∈ I_full, s i = Real.sqrt (1 + 2 / (n : ℝ)) * R i)
    (hball_cut : ∀ i ∈ I_full, ∀ x ∈
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j)),
      ∀ a ∈ S i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ < s i)
    (hH_fin : ∀ i ∈ I_full,
      (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ) : Measure (EuclideanSpace ℝ (Fin n)))
        (Metric.sphere (c i) (r i)) ≠ ⊤)
    {R_min W δ_star : ℝ} (hR_min : 0 < R_min) (hW : 1 ≤ W)
    (hδ : δ_star ∈ Set.Ioc (0 : ℝ) 1)
    {J_δ : Finset ι}
    (hJ_δ : J_δ = I_full.filter
      (fun i => R i ∈ Set.Icc R_min (W * R_min) ∧ δ_star ≤ 1 - z i))
    (hray_pred : HasRayTransversalityBound
      (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)) c r s J_δ) :
    let σ_H : Measure (EuclideanSpace ℝ (Fin n)) := Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)
    let F_i := fun i =>
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j))
    let Psi_δ := (1 / M) * ∑ i ∈ J_δ,
      m i * (σ_H (F_i i)).toReal /
        ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))
    Psi_δ ≤
      (288 * Real.exp 1 / Real.log (3 / 2 : ℝ)) * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W) ∧
    (2 ≤ n →
      Psi_δ ≤
        (128 * Real.exp 1 / Real.log (3 / 2 : ℝ)) * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)) :=
  universal_nongrazing_psi_bound_eq_6_4 hn (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ))
    P w p hw_nonneg hM hM_pos I_full S m R z r s c hS_sub hm_def hm_pos hc_def hR_pos hz_mem
    hr_def hs_def hball_cut hH_fin hR_min hW hδ hJ_δ hray_pred

/-- Plain-Mathlib4 statement of `universal_nongrazing_psi_bound_eq_6_4`
taking the instantiated ray-transversality hypothesis directly without
custom predicates. -/
theorem universal_nongrazing_psi_bound_eq_6_4_plain {α ι : Type*} [DecidableEq ι] {n : ℕ}
    (hn : 1 ≤ n)
    (σ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ P, 0 ≤ w a)
    {M : ℝ} (hM : M = ∑ a ∈ P, w a) (hM_pos : 0 < M)
    (I_full : Finset ι) (S : ι → Finset α)
    (m R z r s : ι → ℝ) (c : ι → EuclideanSpace ℝ (Fin n))
    (hS_sub : ∀ i ∈ I_full, S i ⊆ P)
    (hm_def : ∀ i ∈ I_full, m i = ∑ a ∈ S i, w a)
    (hm_pos : ∀ i ∈ I_full, 0 < m i)
    (hc_def : ∀ i ∈ I_full, c i = (1 / m i) • ∑ a ∈ S i, w a • p a)
    (hR_pos : ∀ i ∈ I_full, 0 < R i)
    (hz_mem : ∀ i ∈ I_full, z i ∈ Set.Ico (0 : ℝ) 1)
    (hr_def : ∀ i ∈ I_full, r i = R i * Real.sqrt (1 - z i))
    (hs_def : ∀ i ∈ I_full, s i = Real.sqrt (1 + 2 / (n : ℝ)) * R i)
    (hball_cut : ∀ i ∈ I_full, ∀ x ∈
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j)),
      ∀ a ∈ S i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ < s i)
    (hσ_fin : ∀ i ∈ I_full, σ (Metric.sphere (c i) (r i)) ≠ ⊤)
    {R_min W δ_star cTilde₀ : ℝ} (hR_min : 0 < R_min) (hW : 1 ≤ W)
    (hδ : δ_star ∈ Set.Ioc (0 : ℝ) 1)
    (hcTilde₀ : cTilde₀ = Real.sqrt δ_star / Real.sqrt (1 + 2 / (n : ℝ)))
    {J_δ : Finset ι}
    (hJ_δ : J_δ = I_full.filter
      (fun i => R i ∈ Set.Icc R_min (W * R_min) ∧ δ_star ≤ 1 - z i))
    (hray : ∀ a ∈ P,
      ∑ i ∈ J_δ,
        (σ {x ∈ (Metric.sphere (c i) (r i) \ (⋃ j ∈ J_δ.erase i, Metric.closedBall (c j) (r j))) ∩
              (Metric.ball (p a) (s i) \ {p a}) |
            (1 / 2 : ℝ) * cTilde₀ ≤
              |⟪(1 / ‖x - p a‖) • (x - p a), (1 / r i) • (c i - x)⟫_ℝ|}).toReal /
          ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
        (4 / ((1 / 2 : ℝ) * cTilde₀)) *
          (1 + Real.log (2 * W) / Real.log (1 + ((1 / 2 : ℝ) * cTilde₀) * cTilde₀))) :
    let F_i := fun i =>
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j))
    let Psi_δ := (1 / M) * ∑ i ∈ J_δ,
      m i * (σ (F_i i)).toReal /
        ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))
    Psi_δ ≤
      (288 * Real.exp 1 / Real.log (3 / 2 : ℝ)) * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W) ∧
    (2 ≤ n →
      Psi_δ ≤
        (128 * Real.exp 1 / Real.log (3 / 2 : ℝ)) * δ_star ^ (-(5 / 2 : ℝ)) * Real.log (2 * W)) := by
  intro F_i Psi_δ
  have hc₀_mem : Real.sqrt δ_star ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hδ.1, Real.sqrt_le_one.mpr hδ.2⟩
  have hJ_eq : J_δ = I_full.filter
      (fun i => R i ∈ Set.Icc R_min (W * R_min) ∧ Real.sqrt δ_star ≤ Real.sqrt (1 - z i)) := by
    rw [hJ_δ]
    refine Finset.filter_congr fun i hi => ?_
    have h1z_nonneg : 0 ≤ 1 - z i := by linarith [(hz_mem i hi).2]
    rw [Real.sqrt_le_sqrt_iff h1z_nonneg]
  have h63 := (multiscale_nongrazing_shell_bound_eq_6_3 hn σ P w p hw_nonneg
    hM hM_pos I_full S m R z r s c hS_sub hm_def hm_pos hc_def hR_pos hz_mem hr_def hs_def
    hball_cut hσ_fin hR_min hW hc₀_mem hcTilde₀ hJ_eq hray).2
  obtain ⟨h288, h128⟩ := eq_6_3_rhs_lt_universal_delta_bound hn hδ hW rfl hcTilde₀
  exact ⟨h63.trans h288.le, fun hn2 => h63.trans (h128 hn2).le⟩

/-! ## 5. Dyadic Positive-Part Layer-Cake Sharpening `δ_*^{-5/2} → δ_*^{-2}` -/

/-- Pointwise sign-safe positive-part division:
taking `max · 0` *before* dividing by `‖p - x‖ ∈ (0, s_i]` avoids the negative-projection sign
reversal and satisfies `⟪p - x, n_in⟫_ℝ / s_i ≤ max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖ ≤ 1` whenever
`‖n_in‖ ≤ 1`. -/
theorem inner_div_le_posPart_cosine {n : ℕ} {p x n_in : EuclideanSpace ℝ (Fin n)} {s_i : ℝ}
    (hn_norm : ‖n_in‖ ≤ 1) (hp_pos : 0 < ‖p - x‖) (hp_le : ‖p - x‖ ≤ s_i) :
    ⟪p - x, n_in⟫_ℝ / s_i ≤ max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖ ∧
      0 ≤ max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖ ∧
      max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖ ≤ 1 := by
  have hs_pos : 0 < s_i := hp_pos.trans_le hp_le
  have h1 : ⟪p - x, n_in⟫_ℝ / s_i ≤ max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖ := by
    calc
      ⟪p - x, n_in⟫_ℝ / s_i ≤ max ⟪p - x, n_in⟫_ℝ 0 / s_i :=
        div_le_div_of_nonneg_right (le_max_left _ _) hs_pos.le
      _ ≤ max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖ := by
        by_cases h0 : max ⟪p - x, n_in⟫_ℝ 0 = 0
        · simp [h0]
        · have hpos : 0 < max ⟪p - x, n_in⟫_ℝ 0 :=
            lt_of_le_of_ne (le_max_right _ _) (Ne.symm h0)
          exact div_le_div_of_nonneg_left hpos.le hp_pos hp_le
  have h2 : 0 ≤ max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖ :=
    div_nonneg (le_max_right _ _) hp_pos.le
  have h3 : max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖ ≤ 1 := by
    rw [div_le_one hp_pos]
    refine max_le ?_ hp_pos.le
    calc
      ⟪p - x, n_in⟫_ℝ ≤ ‖p - x‖ * ‖n_in‖ := real_inner_le_norm (p - x) n_in
      _ ≤ ‖p - x‖ * 1 := mul_le_mul_of_nonneg_left hn_norm (norm_nonneg _)
      _ = ‖p - x‖ := mul_one _
  exact ⟨h1, h2, h3⟩

/-- **Weighted `Finset` Positive-Part Cosine Inequality:**
at every boundary point `x` with `r_i = ‖c_i - x‖ > 0` and `0 < ‖p a - x‖ ≤ s_i` on `S_i`,
`ρ_i * m_i ≤ ∑ a ∈ S_i, w a * (max ⟪p a - x, n_in⟫_ℝ 0 / ‖p a - x‖)`. -/
theorem positive_part_cosine_nongrazing_finset {α : Type*} {n : ℕ}
    (S_i : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ S_i, 0 ≤ w a)
    {m_i : ℝ} (hm_i : m_i = ∑ a ∈ S_i, w a) (hm_pos : 0 < m_i)
    {c_i : EuclideanSpace ℝ (Fin n)} (hc_i : c_i = (1 / m_i) • ∑ a ∈ S_i, w a • p a)
    {r_i s_i ρ_i : ℝ} (hr_i : r_i = ‖c_i - x‖) (hr_pos : 0 < r_i) (hrs : r_i < s_i)
    (hρ_i : ρ_i = r_i / s_i)
    {n_in : EuclideanSpace ℝ (Fin n)} (hn_in : n_in = (1 / r_i) • (c_i - x))
    (hsupp : ∀ a ∈ S_i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ ≤ s_i) :
    ρ_i * m_i ≤ ∑ a ∈ S_i, w a * (max ⟪p a - x, n_in⟫_ℝ 0 / ‖p a - x‖) := by
  have hs_pos : 0 < s_i := hr_pos.trans hrs
  have hn_norm : ‖n_in‖ ≤ 1 := (norm_inwardNormal_eq_one c_i x hr_i hr_pos hn_in).le
  obtain ⟨hproj, hrad⟩ :=
    moment_barycenter_inward_projection_finset S_i w p x hm_i hm_pos hc_i hr_i hr_pos hn_in
  have hsum_eq : ∑ a ∈ S_i, w a * (⟪p a - x, n_in⟫_ℝ / s_i) = ρ_i * m_i := by
    have hmean : ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ = r_i * m_i := by
      have h1 : (1 / m_i) * ∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ = r_i := hproj.trans hrad
      field_simp [hm_pos.ne'] at h1
      linarith
    calc
      ∑ a ∈ S_i, w a * (⟪p a - x, n_in⟫_ℝ / s_i)
          = (∑ a ∈ S_i, w a * ⟪p a - x, n_in⟫_ℝ) / s_i := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
      _ = (r_i * m_i) / s_i := by rw [hmean]
      _ = ρ_i * m_i := by
            rw [hρ_i]
            ring
  rw [← hsum_eq]
  refine Finset.sum_le_sum fun a ha => ?_
  exact mul_le_mul_of_nonneg_left
    (inner_div_le_posPart_cosine hn_norm (hsupp a ha).1 (hsupp a ha).2).1
    (hw_nonneg a ha)

/-- Discrete dyadic layer-cake bound on `(-∞, 1]`: for every `K: ℕ` and `u ≤ 1`,
`u ≤ (1 / 2)^K + ∑_{k ∈ Icc 1 K} (1 / 2)^k * 1_{(1 / 2)^k ≤ u}`. -/
theorem unit_le_dyadic_indicator_sum : ∀ (K : ℕ) {u : ℝ}, u ≤ 1 →
    u ≤ (1 / 2 : ℝ) ^ K +
      ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k * (if (1 / 2 : ℝ) ^ k ≤ u then (1 : ℝ) else 0)
  | 0, u, hu => by
      simp [hu]
  | K + 1, u, hu => by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K)]
      by_cases hge : (1 / 2 : ℝ) ^ (K + 1) ≤ u
      · simp only [hge, ↓reduceIte, mul_one]
        have hcollapse :
            (1 / 2 : ℝ) ^ (K + 1) +
              ((∑ k ∈ Finset.Icc 1 K,
                  (1 / 2 : ℝ) ^ k * (if (1 / 2 : ℝ) ^ k ≤ u then (1 : ℝ) else 0)) +
                (1 / 2 : ℝ) ^ (K + 1)) =
              (1 / 2 : ℝ) ^ K +
                ∑ k ∈ Finset.Icc 1 K,
                  (1 / 2 : ℝ) ^ k * (if (1 / 2 : ℝ) ^ k ≤ u then (1 : ℝ) else 0) := by
          ring
        rw [hcollapse]
        exact unit_le_dyadic_indicator_sum K hu
      · have hlt : u < (1 / 2 : ℝ) ^ (K + 1) := lt_of_not_ge hge
        simp only [hge, ↓reduceIte, mul_zero, add_zero]
        have hsum_nonneg : 0 ≤
            ∑ k ∈ Finset.Icc 1 K,
              (1 / 2 : ℝ) ^ k * (if (1 / 2 : ℝ) ^ k ≤ u then (1 : ℝ) else 0) := by
          refine Finset.sum_nonneg fun k _ => ?_
          split_ifs <;> positivity
        linarith

/-- Equivalence between `η ≤ max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖` and `p ∈ A_{i, η}(x)` for `η > 0`
and `‖p - x‖ > 0`. -/
private lemma le_posPart_div_iff_le_unit_inner {n : ℕ}
    {p x n_in : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hη : 0 < η) (hp : 0 < ‖p - x‖) :
    η ≤ max ⟪p - x, n_in⟫_ℝ 0 / ‖p - x‖ ↔
      η ≤ ⟪(1 / ‖p - x‖) • (p - x), n_in⟫_ℝ := by
  rw [le_div_iff₀ hp, real_inner_smul_left, one_div_mul_eq_div, le_div_iff₀ hp]
  constructor
  · intro h
    by_cases hneg : ⟪p - x, n_in⟫_ℝ ≤ 0
    · rw [max_eq_right hneg] at h
      linarith [mul_pos hη hp]
    · rw [max_eq_left (le_of_not_ge hneg)] at h
      exact h
  · intro h
    exact h.trans (le_max_left _ _)

/-- **Dyadic Layer-Cake Non-Grazing Inequality:**
whenever `c̃_0 ≤ ρ_i` and `(1 / 2)^K ≤ (1 / 2) * c̃_0`,
`(1 / 2) * c̃_0 * m_i ≤ ∑_{k ∈ Icc 1 K} 2^{-k} * ∑_{a ∈ A_{i, 2^{-k}}(x)} w a`. -/
theorem dyadic_nongrazing_layercake_finset {α : Type*} {n : ℕ}
    (S_i : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ S_i, 0 ≤ w a)
    {m_i : ℝ} (hm_i : m_i = ∑ a ∈ S_i, w a) (hm_pos : 0 < m_i)
    {c_i : EuclideanSpace ℝ (Fin n)} (hc_i : c_i = (1 / m_i) • ∑ a ∈ S_i, w a • p a)
    {r_i s_i ρ_i cTilde₀ : ℝ} {K : ℕ}
    (hr_i : r_i = ‖c_i - x‖) (hr_pos : 0 < r_i) (hrs : r_i < s_i)
    (hρ_i : ρ_i = r_i / s_i) (hcTilde_le : cTilde₀ ≤ ρ_i)
    (hK_pow : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) * cTilde₀)
    {n_in : EuclideanSpace ℝ (Fin n)} (hn_in : n_in = (1 / r_i) • (c_i - x))
    (hsupp : ∀ a ∈ S_i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ ≤ s_i) :
    (1 / 2 : ℝ) * cTilde₀ * m_i ≤
      ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k *
        ∑ a ∈ S_i.filter
          (fun a => (1 / 2 : ℝ) ^ k ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ), w a := by
  classical
  have hn_norm : ‖n_in‖ ≤ 1 := (norm_inwardNormal_eq_one c_i x hr_i hr_pos hn_in).le
  have h1_1 := positive_part_cosine_nongrazing_finset S_i w p x hw_nonneg hm_i hm_pos hc_i
    hr_i hr_pos hrs hρ_i hn_in hsupp
  have hcTilde_m : cTilde₀ * m_i ≤ ∑ a ∈ S_i, w a * (max ⟪p a - x, n_in⟫_ℝ 0 / ‖p a - x‖) :=
    (mul_le_mul_of_nonneg_right hcTilde_le hm_pos.le).trans h1_1
  have hpt : ∀ a ∈ S_i,
      w a * (max ⟪p a - x, n_in⟫_ℝ 0 / ‖p a - x‖) ≤
        w a * (1 / 2 : ℝ) ^ K +
          ∑ k ∈ Finset.Icc 1 K, w a * ((1 / 2 : ℝ) ^ k *
            (if (1 / 2 : ℝ) ^ k ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ then (1 : ℝ) else 0)) := by
    intro a ha
    have hu_le : max ⟪p a - x, n_in⟫_ℝ 0 / ‖p a - x‖ ≤ 1 :=
      (inner_div_le_posPart_cosine hn_norm (hsupp a ha).1 (hsupp a ha).2).2.2
    have hdyad := mul_le_mul_of_nonneg_left (unit_le_dyadic_indicator_sum K hu_le) (hw_nonneg a ha)
    rw [mul_add, Finset.mul_sum] at hdyad
    refine hdyad.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hiff := le_posPart_div_iff_le_unit_inner (n_in := n_in) hpow_pos (hsupp a ha).1
    simp_rw [hiff]
  have hsum_le :
      ∑ a ∈ S_i, w a * (max ⟪p a - x, n_in⟫_ℝ 0 / ‖p a - x‖) ≤
        (1 / 2 : ℝ) ^ K * m_i +
          ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k *
            ∑ a ∈ S_i.filter
              (fun a => (1 / 2 : ℝ) ^ k ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ), w a := by
    calc
      ∑ a ∈ S_i, w a * (max ⟪p a - x, n_in⟫_ℝ 0 / ‖p a - x‖)
          ≤ ∑ a ∈ S_i, (w a * (1 / 2 : ℝ) ^ K +
              ∑ k ∈ Finset.Icc 1 K, w a * ((1 / 2 : ℝ) ^ k *
                (if (1 / 2 : ℝ) ^ k ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ then (1 : ℝ)
                 else 0))) :=
            Finset.sum_le_sum hpt
      _ = (∑ a ∈ S_i, w a * (1 / 2 : ℝ) ^ K) +
            ∑ a ∈ S_i, ∑ k ∈ Finset.Icc 1 K, w a * ((1 / 2 : ℝ) ^ k *
              (if (1 / 2 : ℝ) ^ k ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ then (1 : ℝ)
               else 0)) :=
            Finset.sum_add_distrib
      _ = (1 / 2 : ℝ) ^ K * m_i +
            ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k *
              ∑ a ∈ S_i.filter
                (fun a => (1 / 2 : ℝ) ^ k ≤ ⟪(1 / ‖p a - x‖) • (p a - x), n_in⟫_ℝ), w a := by
            congr 1
            · rw [← Finset.sum_mul, ← hm_i, mul_comm]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              split_ifs <;> ring
  have htail : (1 / 2 : ℝ) ^ K * m_i ≤ (1 / 2 : ℝ) * cTilde₀ * m_i :=
    mul_le_mul_of_nonneg_right hK_pow hm_pos.le
  linarith

/-- Pure rational decay `(K: ℝ) * (1 / 4)^K ≤ 1 / 8` for all `K ≥ 2`. -/
private lemma nat_mul_quarter_pow_le_one_eighth :
    ∀ {K : ℕ}, 2 ≤ K → (K : ℝ) * (1 / 4 : ℝ) ^ K ≤ 1 / 8
  | 2, _ => by norm_num
  | K + 3, _ => by
      have ih := nat_mul_quarter_pow_le_one_eighth (K := K + 2) (by omega)
      push_cast at ih
      have hstep : ((K : ℝ) + 3) * (1 / 4 : ℝ) ^ (K + 3) ≤
          ((K : ℝ) + 2) * (1 / 4 : ℝ) ^ (K + 2) := by
        have hpow : (1 / 4 : ℝ) ^ (K + 3) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (K + 2) :=
          pow_succ' _ (K + 2)
        rw [hpow]
        have hle : ((K : ℝ) + 3) * (1 / 4 : ℝ) ≤ (K : ℝ) + 2 := by linarith
        exact (mul_assoc _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right hle (by positivity))
      push_cast
      exact hstep.trans ih

/-- Geometric tail sum `∑_{k ∈ Icc 1 K} (1 / 2)^(K - k) < 2` for all `K: ℕ`. -/
private lemma sum_Icc_half_pow_sub_lt_two :
    ∀ K : ℕ, (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (K - k)) < 2
  | 0 => by simp
  | K + 1 => by
      have ih := sum_Icc_half_pow_sub_lt_two K
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), Nat.sub_self, pow_zero]
      have hshift :
          (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (K + 1 - k)) =
            (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (K - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
        rw [Nat.succ_sub hk_le, pow_succ']
      linarith

/-- Dyadic summation calculus core: for `c̃_0 ∈ (0, 1)` and `W ≥ 1`,
choosing the minimal `K_*` with `(1 / 2)^{K_*} ≤ (1 / 2) c̃_0` satisfies `2 ≤ K_*`,
`(1 / 4) c̃_0 < (1 / 2)^{K_*} ≤ (1 / 2) c̃_0`, and bounds the dyadic sum strictly below
`8 * log (2 * W) / (log (3 / 2) * c̃_0²)`. -/
theorem exists_dyadic_cutoff_and_series_bound {cTilde₀ W : ℝ}
    (hc_pos : 0 < cTilde₀) (hc_lt : cTilde₀ < 1) (hW : 1 ≤ W) :
    ∃ K_star : ℕ,
      2 ≤ K_star ∧
      (1 / 4 : ℝ) * cTilde₀ < (1 / 2 : ℝ) ^ K_star ∧
      (1 / 2 : ℝ) ^ K_star ≤ (1 / 2 : ℝ) * cTilde₀ ∧
      (∑ k ∈ Finset.Icc 1 K_star,
          (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀))) <
        8 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2) := by
  classical
  have hex : ∃ K : ℕ, (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) * cTilde₀ := by
    have htend : Filter.Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ K) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds (by positivity : 0 < (1 / 2 : ℝ) * cTilde₀))).exists
    exact ⟨K, hK.le⟩
  set K_star : ℕ := Nat.find hex
  have hK_le : (1 / 2 : ℝ) ^ K_star ≤ (1 / 2 : ℝ) * cTilde₀ := Nat.find_spec hex
  have hK_ne0 : K_star ≠ 0 := by
    intro h0
    have hspec := hK_le
    rw [h0, pow_zero] at hspec
    linarith
  have hK_ne1 : K_star ≠ 1 := by
    intro h1
    have hspec := hK_le
    rw [h1, pow_one] at hspec
    linarith
  have hK_ge2 : 2 ≤ K_star := by omega
  have hK_gt : (1 / 4 : ℝ) * cTilde₀ < (1 / 2 : ℝ) ^ K_star := by
    have hmin : (1 / 2 : ℝ) * cTilde₀ < (1 / 2 : ℝ) ^ (K_star - 1) :=
      lt_of_not_ge (Nat.find_min hex (show K_star - 1 < K_star by omega))
    have hpow_pred : (1 / 2 : ℝ) ^ K_star = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (K_star - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ K_star by omega), pow_succ']
    linarith
  refine ⟨K_star, hK_ge2, hK_gt, hK_le, ?_⟩
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2W_pos : 0 < Real.log (2 * W) := Real.log_pos (by linarith)
  have hlog32_lt_2W : Real.log (3 / 2 : ℝ) < Real.log (2 * W) :=
    Real.log_lt_log (by norm_num) (by linarith)
  -- Part A: K_star < 4 * log (2 * W) / (log (3 / 2) * cTilde₀ ^ 2).
  have hK_term :
      (K_star : ℝ) < 4 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2) := by
    have hc_lt_pow : cTilde₀ < 4 * (1 / 2 : ℝ) ^ K_star := by linarith
    have hc_sq_lt : cTilde₀ ^ 2 < 16 * (1 / 4 : ℝ) ^ K_star := by
      calc
        cTilde₀ ^ 2 < (4 * (1 / 2 : ℝ) ^ K_star) ^ 2 :=
          pow_lt_pow_left₀ hc_lt_pow hc_pos.le (by norm_num)
        _ = 16 * ((1 / 2 : ℝ) ^ 2) ^ K_star := by
          rw [mul_pow, ← pow_mul, mul_comm K_star 2, pow_mul]
          norm_num
        _ = 16 * (1 / 4 : ℝ) ^ K_star := by norm_num
    have hK_pos : (0 : ℝ) < K_star := by exact_mod_cast (by omega : 0 < K_star)
    have hKc_lt_2 : (K_star : ℝ) * cTilde₀ ^ 2 < 2 := by
      calc
        (K_star : ℝ) * cTilde₀ ^ 2 < (K_star : ℝ) * (16 * (1 / 4 : ℝ) ^ K_star) :=
          mul_lt_mul_of_pos_left hc_sq_lt hK_pos
        _ = 16 * ((K_star : ℝ) * (1 / 4 : ℝ) ^ K_star) := by ring
        _ ≤ 16 * (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left (nat_mul_quarter_pow_le_one_eighth hK_ge2) (by norm_num)
        _ = 2 := by norm_num
    rw [lt_div_iff₀ (by positivity)]
    have h2_lt : 2 * Real.log (3 / 2 : ℝ) < 4 * Real.log (2 * W) := by linarith
    calc
      (K_star : ℝ) * (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)
          = ((K_star : ℝ) * cTilde₀ ^ 2) * Real.log (3 / 2 : ℝ) := by ring
      _ < 2 * Real.log (3 / 2 : ℝ) := mul_lt_mul_of_pos_right hKc_lt_2 hlog32_pos
      _ < 4 * Real.log (2 * W) := h2_lt
  -- Part B: ∑_{k ∈ Icc 1 K_star} log(2W) / log(1 + (1/2)^k * cTilde₀) < 4 * log(2W) / (log(3/2) * cTilde₀^2).
  have hlog_sum :
      (∑ k ∈ Finset.Icc 1 K_star,
          Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀)) <
        4 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2) := by
    have hterm_le : ∀ k ∈ Finset.Icc 1 K_star,
        Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀) ≤
          (2 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)) *
            (1 / 2 : ℝ) ^ (K_star - k) := by
      intro k hk
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      set t_k : ℝ := (1 / 2 : ℝ) ^ k * cTilde₀
      have hpow_le_half : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
        calc
          (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
          _ = 1 / 2 := pow_one _
      have htk_pos : 0 < t_k := by dsimp [t_k]; positivity
      have htk_lt_half : t_k < 1 / 2 := by
        dsimp [t_k]
        calc
          (1 / 2 : ℝ) ^ k * cTilde₀ < (1 / 2 : ℝ) ^ k * 1 :=
            mul_lt_mul_of_pos_left hc_lt (by positivity)
          _ ≤ 1 / 2 := by linarith
      have hconc := strictConcaveOn_log_Ioi.2
        (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (show (3 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (by norm_num)
        (show 0 < 1 - 2 * t_k by linarith)
        (show 0 < 2 * t_k by linarith)
        (by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
      have harg : (1 - 2 * t_k) * 1 + 2 * t_k * (3 / 2 : ℝ) = 1 + t_k := by ring
      rw [harg] at hconc
      have hpow_split : (1 / 2 : ℝ) ^ K_star = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (K_star - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkK]
      have htk_lower :
          (1 / 4 : ℝ) * cTilde₀ ^ 2 < t_k * (1 / 2 : ℝ) ^ (K_star - k) := by
        have hmul := mul_lt_mul_of_pos_right hK_gt hc_pos
        rw [hpow_split] at hmul
        dsimp [t_k]
        linarith
      have hden_lower :
          (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2) / (2 * (1 / 2 : ℝ) ^ (K_star - k)) <
            Real.log (1 + t_k) := by
        have hhalf_pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (K_star - k) := by positivity
        have h1 : (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2) / (2 * (1 / 2 : ℝ) ^ (K_star - k)) <
            2 * t_k * Real.log (3 / 2 : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [htk_lower, hlog32_pos]
        exact h1.trans hconc
      have hhalf_pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (K_star - k) := by positivity
      have hdiv := div_lt_div_of_pos_left hlog2W_pos (by positivity) hden_lower
      refine hdiv.le.trans_eq ?_
      field_simp [hlog32_pos.ne', hc_pos.ne', hhalf_pow_pos.ne']
    calc
      (∑ k ∈ Finset.Icc 1 K_star,
          Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀))
          ≤ ∑ k ∈ Finset.Icc 1 K_star,
              (2 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)) *
                (1 / 2 : ℝ) ^ (K_star - k) :=
            Finset.sum_le_sum hterm_le
      _ = (2 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)) *
            ∑ k ∈ Finset.Icc 1 K_star, (1 / 2 : ℝ) ^ (K_star - k) := by
            rw [← Finset.mul_sum]
      _ < (2 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)) * 2 :=
            mul_lt_mul_of_pos_left (sum_Icc_half_pow_sub_lt_two K_star) (by positivity)
      _ = 4 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2) := by ring
  have hsplit :
      (∑ k ∈ Finset.Icc 1 K_star,
          (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀))) =
        (K_star : ℝ) +
          ∑ k ∈ Finset.Icc 1 K_star,
            Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
  rw [hsplit]
  calc
    (K_star : ℝ) +
        ∑ k ∈ Finset.Icc 1 K_star,
          Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀)
        < (4 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)) +
            (4 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)) :=
          add_lt_add hK_term hlog_sum
    _ = 8 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2) := by ring

/-- **Unconditional Dyadic Layer-Cake Non-Grazing Shell Bound:**
Applying `HasRayTransversalityBound` at every dyadic level
`η_k = 2^{-k}` (`1 ≤ k ≤ K_*`) cancels `2^{-k} * (4 / 2^{-k}) = 4` identically across all dyadic
shells, sharpening the `δ_*`-dependence of `universal_nongrazing_psi_bound_eq_6_4` from
`δ_* ^ (-5/2)` to `δ_* ^ (-2)` with zero extra `log (1 / δ_*)` factor:
`Psi_δ < (64 * exp 1 / log (3 / 2)) * (1 + 2 / n) ^ (3 / 2) * δ_* ^ (-2) * log (2 * W)`. -/
theorem dyadic_nongrazing_psi_bound_eq_1_3 {α ι : Type*} [DecidableEq ι] {n : ℕ}
    (hn : 1 ≤ n)
    (σ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : Finset α) (w : α → ℝ) (p : α → EuclideanSpace ℝ (Fin n))
    (hw_nonneg : ∀ a ∈ P, 0 ≤ w a)
    {M : ℝ} (hM : M = ∑ a ∈ P, w a) (hM_pos : 0 < M)
    (I_full : Finset ι) (S : ι → Finset α)
    (m R z r s : ι → ℝ) (c : ι → EuclideanSpace ℝ (Fin n))
    (hS_sub : ∀ i ∈ I_full, S i ⊆ P)
    (hm_def : ∀ i ∈ I_full, m i = ∑ a ∈ S i, w a)
    (hm_pos : ∀ i ∈ I_full, 0 < m i)
    (hc_def : ∀ i ∈ I_full, c i = (1 / m i) • ∑ a ∈ S i, w a • p a)
    (hR_pos : ∀ i ∈ I_full, 0 < R i)
    (hz_mem : ∀ i ∈ I_full, z i ∈ Set.Ico (0 : ℝ) 1)
    (hr_def : ∀ i ∈ I_full, r i = R i * Real.sqrt (1 - z i))
    (hs_def : ∀ i ∈ I_full, s i = Real.sqrt (1 + 2 / (n : ℝ)) * R i)
    (hball_cut : ∀ i ∈ I_full, ∀ x ∈
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j)),
      ∀ a ∈ S i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ < s i)
    (hσ_fin : ∀ i ∈ I_full, σ (Metric.sphere (c i) (r i)) ≠ ⊤)
    {R_min W δ_star : ℝ} (hR_min : 0 < R_min) (hW : 1 ≤ W)
    (hδ : δ_star ∈ Set.Ioc (0 : ℝ) 1)
    {J_δ : Finset ι}
    (hJ_δ : J_δ = I_full.filter
      (fun i => R i ∈ Set.Icc R_min (W * R_min) ∧ δ_star ≤ 1 - z i))
    (hray_pred : HasRayTransversalityBound σ c r s J_δ) :
    let F_i := fun i =>
      Metric.sphere (c i) (r i) \ (⋃ j ∈ I_full.erase i, Metric.closedBall (c j) (r j))
    let Psi_δ := (1 / M) * ∑ i ∈ J_δ,
      m i * (σ (F_i i)).toReal /
        ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))
    Psi_δ <
      (64 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
        (1 + 2 / (n : ℝ)) ^ (3 / 2 : ℝ) * δ_star ^ (-2 : ℝ) * Real.log (2 * W) := by
  classical
  intro F_i Psi_δ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have homega_pos : 0 < omega_n n := omega_n_pos n
  have h12n_pos : 0 < 1 + 2 / (n : ℝ) := by positivity
  have h12n_gt : 1 < 1 + 2 / (n : ℝ) := by
    have : 0 < 2 / (n : ℝ) := by positivity
    linarith
  have hsqrt12n_gt : 1 < Real.sqrt (1 + 2 / (n : ℝ)) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 2 / (n : ℝ)) := Real.sqrt_lt_sqrt zero_le_one h12n_gt
  have hsqrt12n_pos : 0 < Real.sqrt (1 + 2 / (n : ℝ)) := zero_lt_one.trans hsqrt12n_gt
  set c₀ : ℝ := Real.sqrt δ_star
  set cTilde₀ : ℝ := c₀ / Real.sqrt (1 + 2 / (n : ℝ))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr hδ.1
  have hc₀_le1 : c₀ ≤ 1 := Real.sqrt_le_one.mpr hδ.2
  have hcTilde_pos : 0 < cTilde₀ := div_pos hc₀_pos hsqrt12n_pos
  have hcTilde_lt1 : cTilde₀ < 1 := (div_lt_one hsqrt12n_pos).mpr (hc₀_le1.trans_lt hsqrt12n_gt)
  obtain ⟨K_star, _, _, hK_le, hseries_lt⟩ :=
    exists_dyadic_cutoff_and_series_bound hcTilde_pos hcTilde_lt1 hW
  have hJ_sub : J_δ ⊆ I_full := by
    rw [hJ_δ]
    exact Finset.filter_subset _ _
  set Ftilde : ℕ → ι → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k i q =>
      {x ∈ (Metric.sphere (c i) (r i) \ (⋃ j ∈ J_δ.erase i, Metric.closedBall (c j) (r j))) ∩
          (Metric.ball q (s i) \ {q}) |
        (1 / 2 : ℝ) ^ k ≤ |⟪(1 / ‖x - q‖) • (x - q), (1 / r i) • (c i - x)⟫_ℝ|}
  -- Step 1: Cellwise Tonelli/Fubini integrating (1.2) over F_i(i).
  have hcell_fubini : ∀ i ∈ J_δ,
      (1 / 2 : ℝ) * cTilde₀ * m i * (σ (F_i i)).toReal ≤
        ∑ k ∈ Finset.Icc 1 K_star, (1 / 2 : ℝ) ^ k *
          ∑ a ∈ P, w a * (σ (Ftilde k i (p a))).toReal := by
    intro i hiJ
    have hi : i ∈ I_full := hJ_sub hiJ
    have hi_cond : R i ∈ Set.Icc R_min (W * R_min) ∧ δ_star ≤ 1 - z i := by
      rw [hJ_δ, Finset.mem_filter] at hiJ
      exact hiJ.2
    have h1z_pos : 0 < 1 - z i := hδ.1.trans_le hi_cond.2
    have hsqrt1z_pos : 0 < Real.sqrt (1 - z i) := Real.sqrt_pos.mpr h1z_pos
    have hri_pos : 0 < r i := by rw [hr_def i hi]; exact mul_pos (hR_pos i hi) hsqrt1z_pos
    have hsi_pos : 0 < s i := by rw [hs_def i hi]; exact mul_pos hsqrt12n_pos (hR_pos i hi)
    have hri_lt_si : r i < s i := by
      rw [hr_def i hi, hs_def i hi, mul_comm (Real.sqrt _) (R i)]
      refine mul_lt_mul_of_pos_left ?_ (hR_pos i hi)
      have h1z_le : 1 - z i ≤ 1 := by linarith [(hz_mem i hi).1]
      exact (Real.sqrt_le_one.mpr h1z_le).trans_lt hsqrt12n_gt
    set ρ_i : ℝ := r i / s i
    have hρ_eq : ρ_i = Real.sqrt (1 - z i) / Real.sqrt (1 + 2 / (n : ℝ)) := by
      dsimp [ρ_i]
      rw [hr_def i hi, hs_def i hi]
      field_simp [(hR_pos i hi).ne', hsqrt12n_pos.ne']
    have hcTilde_le_ρ : cTilde₀ ≤ ρ_i := by
      rw [hρ_eq]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hi_cond.2) hsqrt12n_pos.le
    have hpt_on_F : ∀ x ∈ F_i i,
        (1 / 2 : ℝ) * cTilde₀ * m i ≤
          ∑ k ∈ Finset.Icc 1 K_star, (1 / 2 : ℝ) ^ k *
            ∑ a ∈ P, w a * (Ftilde k i (p a)).indicator (fun _ => (1 : ℝ)) x := by
      intro x hxF
      have hr_norm : r i = ‖c i - x‖ := by
        have hxs := hxF.1
        rw [Metric.mem_sphere, dist_eq_norm, norm_sub_rev] at hxs
        exact hxs.symm
      have hw_Si : ∀ a ∈ S i, 0 ≤ w a := fun a ha => hw_nonneg a (hS_sub i hi ha)
      have hsupp_le : ∀ a ∈ S i, 0 < ‖p a - x‖ ∧ ‖p a - x‖ ≤ s i :=
        fun a ha => ⟨(hball_cut i hi x hxF a ha).1, (hball_cut i hi x hxF a ha).2.le⟩
      have h12 := dyadic_nongrazing_layercake_finset (S i) w p x hw_Si (hm_def i hi) (hm_pos i hi)
        (hc_def i hi) hr_norm hri_pos hri_lt_si rfl hcTilde_le_ρ hK_le rfl hsupp_le
      refine h12.trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc
        ∑ a ∈ (S i).filter
            (fun a => (1 / 2 : ℝ) ^ k ≤ ⟪(1 / ‖p a - x‖) • (p a - x), (1 / r i) • (c i - x)⟫_ℝ),
            w a
            ≤ ∑ a ∈ (S i).filter
                (fun a =>
                  (1 / 2 : ℝ) ^ k ≤ ⟪(1 / ‖p a - x‖) • (p a - x), (1 / r i) • (c i - x)⟫_ℝ),
                w a * (Ftilde k i (p a)).indicator (fun _ => (1 : ℝ)) x := by
              refine Finset.sum_le_sum fun a ha => ?_
              obtain ⟨haS, ha_ng⟩ := Finset.mem_filter.mp ha
              have hxFt : x ∈ Ftilde k i (p a) :=
                mem_subunion_transverseSlice_of_nongrazing c r s hJ_sub hxF
                  (hball_cut i hi x hxF a haS).1 (hball_cut i hi x hxF a haS).2 ha_ng
              rw [Set.indicator_of_mem hxFt, mul_one]
        _ ≤ ∑ a ∈ P, w a * (Ftilde k i (p a)).indicator (fun _ => (1 : ℝ)) x := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                ((Finset.filter_subset _ (S i)).trans (hS_sub i hi)) fun a haP _ => ?_
              exact mul_nonneg (hw_nonneg a haP)
                (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    have hFi_meas : MeasurableSet (F_i i) := measurableSet_exposedFace c r I_full i
    have hFi_lt_top : σ (F_i i) < ⊤ :=
      (measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr (hσ_fin i hi))
    let σ_i : Measure (EuclideanSpace ℝ (Fin n)) := σ.restrict (F_i i)
    have : IsFiniteMeasure σ_i := isFiniteMeasure_restrict.mpr hFi_lt_top.ne
    have hFt_meas : ∀ k a, MeasurableSet (Ftilde k i (p a)) :=
      fun k a => measurableSet_transverseSlice c r s J_δ i (p a) ((1 / 2 : ℝ) ^ k)
    have hinner_int : ∀ k, Integrable
        (fun x => ∑ a ∈ P, w a * (Ftilde k i (p a)).indicator (fun _ => (1 : ℝ)) x) σ_i :=
      fun k => integrable_finsetSum P fun a _ =>
        ((integrable_const (1 : ℝ)).indicator (hFt_meas k a)).const_mul (w a)
    have houter_int : Integrable
        (fun x => ∑ k ∈ Finset.Icc 1 K_star, (1 / 2 : ℝ) ^ k *
          ∑ a ∈ P, w a * (Ftilde k i (p a)).indicator (fun _ => (1 : ℝ)) x) σ_i :=
      integrable_finsetSum (Finset.Icc 1 K_star) fun k _ =>
        (hinner_int k).const_mul ((1 / 2 : ℝ) ^ k)
    have hae_F : (fun _ => (1 / 2 : ℝ) * cTilde₀ * m i) ≤ᵐ[σ_i]
        fun x => ∑ k ∈ Finset.Icc 1 K_star, (1 / 2 : ℝ) ^ k *
          ∑ a ∈ P, w a * (Ftilde k i (p a)).indicator (fun _ => (1 : ℝ)) x :=
      (ae_restrict_iff' hFi_meas).mpr (Filter.Eventually.of_forall hpt_on_F)
    have hint_F := integral_mono_ae (integrable_const ((1 / 2 : ℝ) * cTilde₀ * m i)) houter_int hae_F
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
      mul_comm ((σ (F_i i)).toReal),
      integral_finsetSum (Finset.Icc 1 K_star)
        (fun k _ => (hinner_int k).const_mul ((1 / 2 : ℝ) ^ k))] at hint_F
    refine hint_F.trans (Finset.sum_le_sum fun k _ => ?_)
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [integral_finsetSum P (fun a _ =>
      ((integrable_const (1 : ℝ)).indicator (hFt_meas k a)).const_mul (w a))]
    refine Finset.sum_le_sum fun a haP => ?_
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hFt_meas k a), smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply (hFt_meas k a)]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg a haP)
    have hFt_lt_top : σ (Ftilde k i (p a)) < ⊤ := by
      have hsub_sph : Ftilde k i (p a) ⊆ Metric.sphere (c i) (r i) := fun x hx => hx.1.1.1
      exact (measure_mono hsub_sph).trans_lt (lt_top_iff_ne_top.mpr (hσ_fin i hi))
    exact ENNReal.toReal_mono hFt_lt_top.ne (measure_mono Set.inter_subset_left)
  -- Step 2: Apply HasRayTransversalityBound at each η_k = (1 / 2)^k and cancel 2^{-k} * (4 / 2^{-k}) = 4.
  have hray_k : ∀ k ∈ Finset.Icc 1 K_star, ∀ a ∈ P,
      (1 / 2 : ℝ) ^ k *
          (∑ i ∈ J_δ,
            (σ (Ftilde k i (p a))).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) ≤
        4 * (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀)) := by
    intro k hk a _
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hpow_le1 : (1 / 2 : ℝ) ^ k ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hraw := hray_pred (p a) (Real.sqrt (1 + 2 / (n : ℝ)) * R_min) W cTilde₀
      ((1 / 2 : ℝ) ^ k) (mul_pos hsqrt12n_pos hR_min) hW ⟨hcTilde_pos, hcTilde_lt1.le⟩
      ⟨hpow_pos, hpow_le1⟩
      (fun i hiJ => by
        rw [hJ_δ, Finset.mem_filter] at hiJ
        rw [hs_def i hiJ.1]
        exact ⟨mul_le_mul_of_nonneg_left hiJ.2.1.1 hsqrt12n_pos.le,
          (mul_le_mul_of_nonneg_left hiJ.2.1.2 hsqrt12n_pos.le).trans_eq (by ring)⟩)
      (fun i hiJ => by
        rw [hJ_δ, Finset.mem_filter] at hiJ
        rw [hr_def i hiJ.1, hs_def i hiJ.1]
        have hcalc : cTilde₀ * (Real.sqrt (1 + 2 / (n : ℝ)) * R i) = R i * c₀ := by
          dsimp [cTilde₀]
          field_simp [hsqrt12n_pos.ne']
        rw [hcalc]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hiJ.2.2) (hR_pos i hiJ.1).le)
    have hmul := mul_le_mul_of_nonneg_left hraw hpow_pos.le
    refine hmul.trans_eq ?_
    field_simp [hpow_pos.ne']
  -- Step 3: Sum over i ∈ J_δ, swap sums, sum over a ∈ P and k ∈ Icc 1 K_star.
  have hsum_s :
      ((1 / 2 : ℝ) * cTilde₀) *
          ∑ i ∈ J_δ, m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
        4 * M *
          ∑ k ∈ Finset.Icc 1 K_star,
            (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀)) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ J_δ, ((1 / 2 : ℝ) * cTilde₀) *
          (m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)))
          ≤ ∑ i ∈ J_δ, ∑ k ∈ Finset.Icc 1 K_star, (1 / 2 : ℝ) ^ k *
              ∑ a ∈ P, w a * ((σ (Ftilde k i (p a))).toReal /
                ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
            refine Finset.sum_le_sum fun i hiJ => ?_
            have hi : i ∈ I_full := hJ_sub hiJ
            have hsi_pos : 0 < s i := by rw [hs_def i hi]; exact mul_pos hsqrt12n_pos (hR_pos i hi)
            have hden_pos : 0 < (n : ℝ) * omega_n n * s i ^ (n - 1) := by positivity
            have hdiv := div_le_div_of_nonneg_right (hcell_fubini i hiJ) hden_pos.le
            rw [show (1 / 2 : ℝ) * cTilde₀ * m i * (σ (F_i i)).toReal /
                  ((n : ℝ) * omega_n n * s i ^ (n - 1)) =
                ((1 / 2 : ℝ) * cTilde₀) *
                  (m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) by ring] at hdiv
            refine hdiv.trans_eq ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_div_assoc, Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
      _ = ∑ k ∈ Finset.Icc 1 K_star, ∑ a ∈ P, w a *
            ((1 / 2 : ℝ) ^ k *
              ∑ i ∈ J_δ, (σ (Ftilde k i (p a))).toReal /
                ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            calc
              ∑ i ∈ J_δ, (1 / 2 : ℝ) ^ k *
                  ∑ a ∈ P, w a * ((σ (Ftilde k i (p a))).toReal /
                    ((n : ℝ) * omega_n n * s i ^ (n - 1)))
                  = ∑ i ∈ J_δ, ∑ a ∈ P, w a * ((1 / 2 : ℝ) ^ k *
                      ((σ (Ftilde k i (p a))).toReal /
                        ((n : ℝ) * omega_n n * s i ^ (n - 1)))) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    ring
              _ = ∑ a ∈ P, ∑ i ∈ J_δ, w a * ((1 / 2 : ℝ) ^ k *
                    ((σ (Ftilde k i (p a))).toReal /
                      ((n : ℝ) * omega_n n * s i ^ (n - 1)))) := Finset.sum_comm
              _ = ∑ a ∈ P, w a * ((1 / 2 : ℝ) ^ k *
                    ∑ i ∈ J_δ, (σ (Ftilde k i (p a))).toReal /
                      ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc 1 K_star, ∑ a ∈ P, w a *
            (4 * (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀))) := by
            refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun a haP => ?_
            exact mul_le_mul_of_nonneg_left (hray_k k hk a haP) (hw_nonneg a haP)
      _ = 4 * M *
            ∑ k ∈ Finset.Icc 1 K_star,
              (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_mul, ← hM]
            ring
  -- Step 4: Convert s_i^(n-1) to R_i^(n-1) * √(1 - z_i) via (1 + 2/n)^((n-1)/2) < exp 1 and finish.
  have heuler : (Real.sqrt (1 + 2 / (n : ℝ))) ^ (n - 1) ≤ Real.exp 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h12n_pos.le]
    rw [show (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) / 2 by ring]
    exact (one_add_two_div_nat_rpow_half_pred_lt_exp_one hn).le
  have hpsi_le_scale :
      Psi_δ ≤ (Real.exp 1 / c₀) *
        ((1 / M) * ∑ i ∈ J_δ, m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
    dsimp [Psi_δ]
    rw [← mul_assoc, mul_comm (Real.exp 1 / c₀) (1 / M), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hM_pos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hiJ => ?_
    have hi : i ∈ I_full := hJ_sub hiJ
    have hi_c0 : c₀ ≤ Real.sqrt (1 - z i) := by
      rw [hJ_δ, Finset.mem_filter] at hiJ
      exact Real.sqrt_le_sqrt hiJ.2.2
    have hRi_pos : 0 < R i := hR_pos i hi
    have hsqrt1z_pos : 0 < Real.sqrt (1 - z i) := hc₀_pos.trans_le hi_c0
    have hs_pow : s i ^ (n - 1) = (Real.sqrt (1 + 2 / (n : ℝ))) ^ (n - 1) * R i ^ (n - 1) := by
      rw [hs_def i hi, mul_pow]
    have hratio : s i ^ (n - 1) / (R i ^ (n - 1) * Real.sqrt (1 - z i)) ≤ Real.exp 1 / c₀ := by
      rw [hs_pow, mul_comm ((Real.sqrt _) ^ (n - 1)), mul_div_mul_left _ _ (pow_ne_zero _ hRi_pos.ne')]
      exact div_le_div₀ (Real.exp_pos 1).le heuler hc₀_pos hi_c0
    have hspow_ne : s i ^ (n - 1) ≠ 0 := by
      rw [hs_pow]
      exact mul_ne_zero (pow_ne_zero _ hsqrt12n_pos.ne') (pow_ne_zero _ hRi_pos.ne')
    calc
      m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))
          = (s i ^ (n - 1) / (R i ^ (n - 1) * Real.sqrt (1 - z i))) *
              (m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
            field_simp [hn_pos.ne', homega_pos.ne', (pow_ne_zero (n - 1) hRi_pos.ne'),
              hsqrt1z_pos.ne', hspow_ne]
      _ ≤ (Real.exp 1 / c₀) *
            (m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1))) := by
            have hsi_pos : 0 < s i := by rw [hs_def i hi]; exact mul_pos hsqrt12n_pos hRi_pos
            exact mul_le_mul_of_nonneg_right hratio
              (div_nonneg (mul_nonneg (hm_pos i hi).le ENNReal.toReal_nonneg) (by positivity))
  have hs_norm_le :
      (1 / M) * ∑ i ∈ J_δ, m i * (σ (F_i i)).toReal / ((n : ℝ) * omega_n n * s i ^ (n - 1)) ≤
        (8 / cTilde₀) *
          ∑ k ∈ Finset.Icc 1 K_star,
            (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀)) := by
    rw [one_div_mul_eq_div,
      show (8 / cTilde₀) * ∑ k ∈ Finset.Icc 1 K_star,
            (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀)) =
          (8 * ∑ k ∈ Finset.Icc 1 K_star,
            (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀))) / cTilde₀ by ring,
      div_le_div_iff₀ hM_pos hcTilde_pos]
    linarith
  have hmid :
      Psi_δ ≤ (8 * Real.exp 1 / (c₀ * cTilde₀)) *
        ∑ k ∈ Finset.Icc 1 K_star,
          (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀)) := by
    calc
      Psi_δ ≤ (Real.exp 1 / c₀) *
            ((8 / cTilde₀) *
              ∑ k ∈ Finset.Icc 1 K_star,
                (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀))) :=
        hpsi_le_scale.trans (mul_le_mul_of_nonneg_left hs_norm_le (by positivity))
      _ = (8 * Real.exp 1 / (c₀ * cTilde₀)) *
            ∑ k ∈ Finset.Icc 1 K_star,
              (1 + Real.log (2 * W) / Real.log (1 + (1 / 2 : ℝ) ^ k * cTilde₀)) := by ring
  have hstrict :
      Psi_δ < (8 * Real.exp 1 / (c₀ * cTilde₀)) *
        (8 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2)) :=
    hmid.trans_lt (mul_lt_mul_of_pos_left hseries_lt (by positivity))
  refine hstrict.trans_eq ?_
  have hc0_ctilde3 :
      (c₀ * (cTilde₀ * cTilde₀ ^ 2))⁻¹ =
        (1 + 2 / (n : ℝ)) ^ (3 / 2 : ℝ) * δ_star ^ (-2 : ℝ) := by
    have hnum : c₀ * (cTilde₀ * cTilde₀ ^ 2) =
        δ_star ^ 2 / ((1 + 2 / (n : ℝ)) * Real.sqrt (1 + 2 / (n : ℝ))) := by
      set A : ℝ := 1 + 2 / (n : ℝ)
      have hsqrtA_pos : 0 < Real.sqrt A := hsqrt12n_pos
      have hcT_eq : cTilde₀ = c₀ / Real.sqrt A := rfl
      rw [hcT_eq]
      have hfrac : c₀ * (c₀ / Real.sqrt A * (c₀ / Real.sqrt A) ^ 2) =
          (c₀ ^ 2) ^ 2 / (Real.sqrt A ^ 2 * Real.sqrt A) := by
        field_simp [hsqrtA_pos.ne']
      have hc0_sq : c₀ ^ 2 = δ_star := Real.sq_sqrt hδ.1.le
      have hA_sq : Real.sqrt A ^ 2 = A := Real.sq_sqrt h12n_pos.le
      rw [hfrac, hc0_sq, hA_sq]
    have hrpow_n : (1 + 2 / (n : ℝ)) * Real.sqrt (1 + 2 / (n : ℝ)) =
        (1 + 2 / (n : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h12n_pos.le (by norm_num)]
      norm_num
    have hrpow_d : (δ_star ^ 2)⁻¹ = δ_star ^ (-2 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_neg hδ.1.le]
    rw [hnum, hrpow_n, inv_div, div_eq_mul_inv, hrpow_d]
  calc
    (8 * Real.exp 1 / (c₀ * cTilde₀)) *
        (8 * Real.log (2 * W) / (Real.log (3 / 2 : ℝ) * cTilde₀ ^ 2))
        = (64 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
            (c₀ * (cTilde₀ * cTilde₀ ^ 2))⁻¹ * Real.log (2 * W) := by
          field_simp [hc₀_pos.ne', hcTilde_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).ne']
          ring
    _ = (64 * Real.exp 1 / Real.log (3 / 2 : ℝ)) *
          (1 + 2 / (n : ℝ)) ^ (3 / 2 : ℝ) * δ_star ^ (-2 : ℝ) * Real.log (2 * W) := by
          rw [hc0_ctilde3]
          ring

/-! ## 6. Concavity Ball-Cut Inclusion, Linear-in-`N` Cell Count, & Fixed-`k` Thin-Shell Vanishing -/

/-- Bernoulli concavity inequality `(1 + x)^p ≤ 1 + p * x` for `x ≥ 0` and `p ∈ [0, 1]`,
derived directly from concavity of `Real.log` on `(0, ∞)`. -/
private lemma one_add_rpow_le_one_add_mul {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 + x) ^ p ≤ 1 + p * x := by
  have h1x_pos : 0 < 1 + x := by linarith
  have h1px_pos : 0 < 1 + p * x := by positivity
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 1 + x ∈ Set.Ioi 0 from h1x_pos)
    (sub_nonneg.mpr hp1) hp0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have harg : (1 - p) * 1 + p * (1 + x) = 1 + p * x := by ring
  rw [harg] at hconc
  rw [Real.rpow_def_of_pos h1x_pos, ← Real.exp_log h1px_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Concavity Moment-Radius Increment Bound:**
for `n ≥ 2`, `k ≥ 2`, `R₁ > 0`, and `R j = R₁ * j^(1 / n)`,
`(k - 1) * (R k ^ 2 - R (k - 1) ^ 2) ≤ (2 / n) * R (k - 1) ^ 2 < (2 / n) * R k ^ 2`. -/
theorem concavity_moment_radius_sq_diff {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {R₁ : ℝ} (hR₁ : 0 < R₁) :
    let R : ℕ → ℝ := fun j => R₁ * (j : ℝ) ^ (1 / (n : ℝ))
    ((k - 1 : ℕ) : ℝ) * (R k ^ 2 - R (k - 1) ^ 2) ≤ (2 / (n : ℝ)) * R (k - 1) ^ 2 ∧
      (2 / (n : ℝ)) * R (k - 1) ^ 2 < (2 / (n : ℝ)) * R k ^ 2 := by
  intro R
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hp0 : 0 ≤ 2 / (n : ℝ) := by positivity
  have hp1 : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge2
  have hR_sq : ∀ j : ℕ, R j ^ 2 = R₁ ^ 2 * (j : ℝ) ^ (2 / (n : ℝ)) := by
    intro j
    dsimp [R]
    rw [mul_pow, ← Real.rpow_natCast ((j : ℝ) ^ (1 / (n : ℝ))) 2,
      ← Real.rpow_mul (Nat.cast_nonneg j)]
    ring_nf
  have hcast_k : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  have hratio_eq : 1 + 1 / ((k - 1 : ℕ) : ℝ) = (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
    rw [hcast_k]
    field_simp [hkm1_pos.ne']
  have hbern := one_add_rpow_le_one_add_mul (x := 1 / ((k - 1 : ℕ) : ℝ))
    (by positivity) hp0 hp1
  rw [hratio_eq, Real.div_rpow hk_pos.le hkm1_pos.le] at hbern
  have hpow_km1_pos : 0 < ((k - 1 : ℕ) : ℝ) ^ (2 / (n : ℝ)) :=
    Real.rpow_pos_of_pos hkm1_pos _
  have hk_diff :
      ((k - 1 : ℕ) : ℝ) * ((k : ℝ) ^ (2 / (n : ℝ)) - ((k - 1 : ℕ) : ℝ) ^ (2 / (n : ℝ))) ≤
        (2 / (n : ℝ)) * ((k - 1 : ℕ) : ℝ) ^ (2 / (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hbern
      (mul_pos hkm1_pos hpow_km1_pos).le
    have hlhs :
        ((k : ℝ) ^ (2 / (n : ℝ)) / ((k - 1 : ℕ) : ℝ) ^ (2 / (n : ℝ))) *
            (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 / (n : ℝ))) =
          ((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ (2 / (n : ℝ)) := by
      field_simp [hpow_km1_pos.ne']
    have hrhs :
        (1 + 2 / (n : ℝ) * (1 / ((k - 1 : ℕ) : ℝ))) *
            (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 / (n : ℝ))) =
          ((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 / (n : ℝ)) +
            (2 / (n : ℝ)) * ((k - 1 : ℕ) : ℝ) ^ (2 / (n : ℝ)) := by
      field_simp [hkm1_pos.ne']
    linarith
  refine ⟨?_, ?_⟩
  · rw [hR_sq k, hR_sq (k - 1)]
    have hmul := mul_le_mul_of_nonneg_left hk_diff (sq_nonneg R₁)
    linarith
  · rw [hR_sq (k - 1), hR_sq k]
    have hrpow_lt : ((k - 1 : ℕ) : ℝ) ^ (2 / (n : ℝ)) < (k : ℝ) ^ (2 / (n : ℝ)) :=
      Real.rpow_lt_rpow hkm1_pos.le (by linarith [hcast_k]) (by positivity)
    have hR₁_sq_pos : 0 < R₁ ^ 2 := sq_pos_of_pos hR₁
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrpow_lt hR₁_sq_pos) (by positivity)

/-- **Exact Hardy–Littlewood Ball Inclusion & Equality at Outer Laguerre Boundary Witnesses:**
at any outer boundary witness `y_i ∈ cl(F_i(λ)) ∩ ∂U_q(μ, λ)` of an exposed `k`-atom cell `S_i ⊆ P`
(`n ≥ 2`, `k ≥ 1`), every atom `a ∈ S_i` satisfies `‖p a - y_i‖ < s_k = √(1 + 2 / n) * R k`, so
`S_i ⊆ P.filter (fun b => ‖p b - y_i‖ < s_k)`, and whenever `(P.filter (fun b => ‖p b - y_i‖ < s_k)).card ≤ k`
(`which holds at every y_i ∉ {M μ > λ}`), `S_i = P.filter (fun b => ‖p b - y_i‖ < s_k)` identically. -/
theorem laguerre_exposed_cell_ball_cut_inclusion_and_eq {α : Type*} [DecidableEq α]
    {n k : ℕ} (hn : 2 ≤ n) (hk_pos : 1 ≤ k)
    (P S_i : Finset α) (p : α → EuclideanSpace ℝ (Fin n))
    (y_i : EuclideanSpace ℝ (Fin n))
    {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hS_sub : S_i ⊆ P) (hS_card : S_i.card = k)
    (hbdry_eq : (∑ b ∈ S_i, ‖y_i - p b‖ ^ 2) = (k : ℝ) * (R₁ * (k : ℝ) ^ (1 / (n : ℝ))) ^ 2)
    (hsub_opt : 2 ≤ k → ∀ a ∈ S_i,
      ((k - 1 : ℕ) : ℝ) * (R₁ * ((k - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ 2 ≤
        ∑ b ∈ S_i.erase a, ‖y_i - p b‖ ^ 2) :
    let R : ℕ → ℝ := fun j => R₁ * (j : ℝ) ^ (1 / (n : ℝ))
    let s_k : ℝ := Real.sqrt (1 + 2 / (n : ℝ)) * R k
    (∀ a ∈ S_i, ‖y_i - p a‖ ^ 2 < s_k ^ 2 ∧ ‖p a - y_i‖ < s_k) ∧
      S_i ⊆ P.filter (fun b => ‖p b - y_i‖ < s_k) ∧
      ((P.filter (fun b => ‖p b - y_i‖ < s_k)).card ≤ k →
        S_i = P.filter (fun b => ‖p b - y_i‖ < s_k)) := by
  intro R s_k
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_real_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have h12n_pos : 0 < 1 + 2 / (n : ℝ) := by positivity
  have hRk_pos : 0 < R k := mul_pos hR₁ (Real.rpow_pos_of_pos hk_real_pos _)
  have hsk_pos : 0 < s_k := mul_pos (Real.sqrt_pos.mpr h12n_pos) hRk_pos
  have hsk_sq : s_k ^ 2 = (1 + 2 / (n : ℝ)) * R k ^ 2 := by
    dsimp [s_k]
    rw [mul_pow, Real.sq_sqrt h12n_pos.le]
  have hpt : ∀ a ∈ S_i, ‖y_i - p a‖ ^ 2 < s_k ^ 2 ∧ ‖p a - y_i‖ < s_k := by
    intro a ha
    have hsq_lt : ‖y_i - p a‖ ^ 2 < s_k ^ 2 := by
      rcases eq_or_lt_of_le hk_pos with rfl | hk_gt1
      · obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hS_card
        have hab₀ : a = b₀ := by
          rw [hb₀, Finset.mem_singleton] at ha
          exact ha
        have heq1 : ‖y_i - p a‖ ^ 2 = R 1 ^ 2 := by
          rw [hb₀] at hbdry_eq
          rw [hab₀]
          simpa [R] using hbdry_eq
        rw [heq1, hsk_sq]
        have : 0 < (2 / (n : ℝ)) * R 1 ^ 2 := by positivity
        linarith
      · have hk2 : 2 ≤ k := hk_gt1
        have herase_add : (∑ b ∈ S_i.erase a, ‖y_i - p b‖ ^ 2) + ‖y_i - p a‖ ^ 2 =
            (k : ℝ) * R k ^ 2 := by
          rw [Finset.sum_erase_add _ _ ha]
          exact hbdry_eq
        have hlower := hsub_opt hk2 a ha
        have hcast_k : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          ring
        have hdiff_le : ‖y_i - p a‖ ^ 2 ≤
            R k ^ 2 + ((k - 1 : ℕ) : ℝ) * (R k ^ 2 - R (k - 1) ^ 2) := by
          have : ‖y_i - p a‖ ^ 2 ≤ (k : ℝ) * R k ^ 2 - ((k - 1 : ℕ) : ℝ) * R (k - 1) ^ 2 := by
            linarith [herase_add, hlower]
          linarith [show (k : ℝ) * R k ^ 2 - ((k - 1 : ℕ) : ℝ) * R (k - 1) ^ 2 =
            R k ^ 2 + ((k - 1 : ℕ) : ℝ) * (R k ^ 2 - R (k - 1) ^ 2) by rw [hcast_k]; ring]
        obtain ⟨hconc1, hconc2⟩ := concavity_moment_radius_sq_diff hn hk2 hR₁
        rw [hsk_sq]
        linarith
    refine ⟨hsq_lt, ?_⟩
    rw [norm_sub_rev]
    nlinarith [norm_nonneg (y_i - p a), hsk_pos]
  have hsub_filt : S_i ⊆ P.filter (fun b => ‖p b - y_i‖ < s_k) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨hS_sub ha, (hpt a ha).2⟩
  refine ⟨hpt, hsub_filt, fun hcard_le => ?_⟩
  exact Finset.eq_of_subset_of_card_le hsub_filt (hcard_le.trans_eq hS_card.symm)

/-- **Linear-in-`N` Local Binomial Bound on Full-Boundary Exposed `k`-Cells:**
if every `i ∈ I_k` has distinct `k`-subset `S i ⊆ P` (`k ≥ 1`) contained in the local conflict
neighborhood `A a₀` of each `a₀ ∈ S i` with `(A a₀).card ≤ M_loc` (`here M_loc = 3^n * k`,
required ONLY for atoms `a₀` participating in at least one exposed `k`-cell `i ∈ I_k`, so buried
dense clusters in `P` outside `⋃_{i ∈ I_k} S i` are unrestricted), then
`I_k.card * k ≤ P.card * Nat.choose (M_loc - 1) (k - 1)`. -/
theorem exposed_k_cell_local_binomial_count {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {k M_loc : ℕ} (_hk : 1 ≤ k)
    (P : Finset α) (I_k : Finset ι) (S : ι → Finset α) (A : α → Finset α)
    (hinj : ∀ i ∈ I_k, ∀ j ∈ I_k, S i = S j → i = j)
    (hS_sub : ∀ i ∈ I_k, S i ⊆ P)
    (hS_card : ∀ i ∈ I_k, (S i).card = k)
    (hS_loc : ∀ i ∈ I_k, ∀ a₀ ∈ S i, S i ⊆ A a₀)
    (hA_card : ∀ i ∈ I_k, ∀ a₀ ∈ S i, (A a₀).card ≤ M_loc) :
    I_k.card * k ≤ P.card * Nat.choose (M_loc - 1) (k - 1) := by
  have hdouble :
      I_k.card * k = ∑ a₀ ∈ P, (I_k.filter (fun i => a₀ ∈ S i)).card := by
    calc
      I_k.card * k = ∑ i ∈ I_k, (S i).card := by
        rw [Finset.sum_congr rfl hS_card, Finset.sum_const, smul_eq_mul]
      _ = ∑ i ∈ I_k, ∑ a₀ ∈ P, (if a₀ ∈ S i then 1 else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hS_sub i hi)]
      _ = ∑ a₀ ∈ P, ∑ i ∈ I_k, (if a₀ ∈ S i then 1 else 0) := Finset.sum_comm
      _ = ∑ a₀ ∈ P, (I_k.filter (fun i => a₀ ∈ S i)).card := by
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        rw [Finset.card_filter]
  have hfiber : ∀ a₀ ∈ P,
      (I_k.filter (fun i => a₀ ∈ S i)).card ≤ Nat.choose (M_loc - 1) (k - 1) := by
    intro a₀ _ha₀P
    by_cases hemp : (I_k.filter (fun i => a₀ ∈ S i)) = ∅
    · simp [hemp]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨hi₀I, ha₀S⟩ := Finset.mem_filter.mp hi₀
      have ha₀A : a₀ ∈ A a₀ := hS_loc i₀ hi₀I a₀ ha₀S ha₀S
      have hmaps : Set.MapsTo (fun i => (S i).erase a₀)
          (↑(I_k.filter (fun i => a₀ ∈ S i)))
          (↑(((A a₀).erase a₀).powersetCard (k - 1))) := by
        intro i hi
        obtain ⟨hiI, haS⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase a₀ (hS_loc i hiI a₀ haS), ?_⟩
        rw [Finset.card_erase_of_mem haS, hS_card i hiI]
      have hinj_on : Set.InjOn (fun i => (S i).erase a₀)
          (↑(I_k.filter (fun i => a₀ ∈ S i))) := by
        intro i₁ hi₁ i₂ hi₂ heq
        dsimp only at heq
        obtain ⟨hi₁I, ha₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)
        obtain ⟨hi₂I, ha₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)
        apply hinj i₁ hi₁I i₂ hi₂I
        rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
      have hcard_le := Finset.card_le_card_of_injOn (fun i => (S i).erase a₀) hmaps hinj_on
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem ha₀A] at hcard_le
      exact hcard_le.trans
        (Nat.choose_le_choose (k - 1) (Nat.sub_le_sub_right (hA_card i₀ hi₀I a₀ ha₀S) 1))
  rw [hdouble]
  calc
    ∑ a₀ ∈ P, (I_k.filter (fun i => a₀ ∈ S i)).card
        ≤ ∑ _a₀ ∈ P, Nat.choose (M_loc - 1) (k - 1) := Finset.sum_le_sum hfiber
    _ = P.card * Nat.choose (M_loc - 1) (k - 1) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- **Single-Cell & Global Fixed-`k` Ultra-Thin Shell Flux Vanishing:**
for `n ≥ 2` and `k ≥ 1`, every exposed `k`-cell `i` has normalized boundary flux bounded by
`(k / N) * (1 - z i) ^ ((n - 2) / 2)`, summing over `{i ∈ I_k: 1 - z i ≤ δ}` with
`I_k.card * k ≤ N * Nat.choose (3^n * k - 1) (k - 1)` cancels `k / N` identically, and for every
`n ≥ 3` this upper bound tends to `0` as `δ → 0`. -/
theorem fixed_k_thin_shell_flux_bound_and_tendsto {ι : Type*} [DecidableEq ι]
    {n k N : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hN : 0 < N)
    (I_k : Finset ι) (z r area_Fi : ι → ℝ) {R_k δ : ℝ}
    (hRk : 0 < R_k) (hδ : 0 < δ)
    (hz_mem : ∀ i ∈ I_k, z i ∈ Set.Ico (0 : ℝ) 1)
    (hr_def : ∀ i ∈ I_k, r i = R_k * Real.sqrt (1 - z i))
    (harea_nonneg : ∀ i ∈ I_k, 0 ≤ area_Fi i)
    (harea_le : ∀ i ∈ I_k, area_Fi i ≤ (n : ℝ) * omega_n n * r i ^ (n - 1))
    (hcount : I_k.card * k ≤ N * Nat.choose (3 ^ n * k - 1) (k - 1)) :
    (∀ i ∈ I_k,
      (k : ℝ) * area_Fi i /
          ((N : ℝ) * (n : ℝ) * omega_n n * R_k ^ (n - 1) * Real.sqrt (1 - z i)) ≤
        ((k : ℝ) / (N : ℝ)) * (1 - z i) ^ (((n : ℝ) - 2) / 2)) ∧
    (∑ i ∈ I_k.filter (fun i => 1 - z i ≤ δ),
        (k : ℝ) * area_Fi i /
          ((N : ℝ) * (n : ℝ) * omega_n n * R_k ^ (n - 1) * Real.sqrt (1 - z i)) ≤
      (Nat.choose (3 ^ n * k - 1) (k - 1) : ℝ) * δ ^ (((n : ℝ) - 2) / 2)) ∧
    (3 ≤ n →
      Filter.Tendsto
        (fun d : ℝ => (Nat.choose (3 ^ n * k - 1) (k - 1) : ℝ) * d ^ (((n : ℝ) - 2) / 2))
        (nhds 0) (nhds 0)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have homega_pos : 0 < omega_n n := omega_n_pos n
  have hexp_nonneg : 0 ≤ ((n : ℝ) - 2) / 2 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcell : ∀ i ∈ I_k,
      (k : ℝ) * area_Fi i /
          ((N : ℝ) * (n : ℝ) * omega_n n * R_k ^ (n - 1) * Real.sqrt (1 - z i)) ≤
        ((k : ℝ) / (N : ℝ)) * (1 - z i) ^ (((n : ℝ) - 2) / 2) := by
    intro i hi
    have _ := harea_nonneg i hi
    have hu_pos : 0 < 1 - z i := sub_pos.mpr (hz_mem i hi).2
    have hsqrt_pos : 0 < Real.sqrt (1 - z i) := Real.sqrt_pos.mpr hu_pos
    have hden_pos : 0 < (N : ℝ) * (n : ℝ) * omega_n n * R_k ^ (n - 1) * Real.sqrt (1 - z i) := by
      positivity
    have hnum_le : (k : ℝ) * area_Fi i ≤
        (k : ℝ) * ((n : ℝ) * omega_n n * (R_k * Real.sqrt (1 - z i)) ^ (n - 1)) := by
      rw [← hr_def i hi]
      exact mul_le_mul_of_nonneg_left (harea_le i hi) (Nat.cast_nonneg k)
    have hdiv := div_le_div_of_nonneg_right hnum_le hden_pos.le
    refine hdiv.trans_eq ?_
    rw [mul_pow]
    have hrpow_eq :
        (Real.sqrt (1 - z i)) ^ (n - 1) / Real.sqrt (1 - z i) =
          (1 - z i) ^ (((n : ℝ) - 2) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 - z i) ^ (1 / 2 : ℝ)) (n - 1),
        ← Real.rpow_mul hu_pos.le, ← Real.rpow_sub hu_pos]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      ring
    calc
      (k : ℝ) * ((n : ℝ) * omega_n n * (R_k ^ (n - 1) * Real.sqrt (1 - z i) ^ (n - 1))) /
          ((N : ℝ) * (n : ℝ) * omega_n n * R_k ^ (n - 1) * Real.sqrt (1 - z i))
          = ((k : ℝ) / (N : ℝ)) *
              ((Real.sqrt (1 - z i)) ^ (n - 1) / Real.sqrt (1 - z i)) := by
            field_simp [hN_pos.ne', hn_pos.ne', homega_pos.ne',
              (pow_ne_zero (n - 1) hRk.ne'), hsqrt_pos.ne']
      _ = ((k : ℝ) / (N : ℝ)) * (1 - z i) ^ (((n : ℝ) - 2) / 2) := by rw [hrpow_eq]
  have hsum :
      ∑ i ∈ I_k.filter (fun i => 1 - z i ≤ δ),
          (k : ℝ) * area_Fi i /
            ((N : ℝ) * (n : ℝ) * omega_n n * R_k ^ (n - 1) * Real.sqrt (1 - z i)) ≤
        (Nat.choose (3 ^ n * k - 1) (k - 1) : ℝ) * δ ^ (((n : ℝ) - 2) / 2) := by
    have hstep1 :
        ∑ i ∈ I_k.filter (fun i => 1 - z i ≤ δ),
            (k : ℝ) * area_Fi i /
              ((N : ℝ) * (n : ℝ) * omega_n n * R_k ^ (n - 1) * Real.sqrt (1 - z i)) ≤
          ∑ _i ∈ I_k.filter (fun i => 1 - z i ≤ δ),
            ((k : ℝ) / (N : ℝ)) * δ ^ (((n : ℝ) - 2) / 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hiI, hiδ⟩ := Finset.mem_filter.mp hi
      have hu_nonneg : 0 ≤ 1 - z i := (sub_pos.mpr (hz_mem i hiI).2).le
      exact (hcell i hiI).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_nonneg hiδ hexp_nonneg) (by positivity))
    rw [Finset.sum_const, nsmul_eq_mul] at hstep1
    have hcard_filt : ((I_k.filter (fun i => 1 - z i ≤ δ)).card : ℝ) ≤ (I_k.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le I_k _
    have hcount_real : (I_k.card : ℝ) * ((k : ℝ) / (N : ℝ)) ≤
        (Nat.choose (3 ^ n * k - 1) (k - 1) : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hN_pos]
      have hcount_comm : I_k.card * k ≤ Nat.choose (3 ^ n * k - 1) (k - 1) * N := by
        linarith [hcount]
      exact_mod_cast hcount_comm
    have hδ_nonneg : 0 ≤ δ ^ (((n : ℝ) - 2) / 2) := Real.rpow_nonneg hδ.le _
    refine hstep1.trans ?_
    calc
      ((I_k.filter (fun i => 1 - z i ≤ δ)).card : ℝ) *
          (((k : ℝ) / (N : ℝ)) * δ ^ (((n : ℝ) - 2) / 2))
          ≤ (I_k.card : ℝ) * (((k : ℝ) / (N : ℝ)) * δ ^ (((n : ℝ) - 2) / 2)) :=
            mul_le_mul_of_nonneg_right hcard_filt (by positivity)
      _ = ((I_k.card : ℝ) * ((k : ℝ) / (N : ℝ))) * δ ^ (((n : ℝ) - 2) / 2) := by ring
      _ ≤ (Nat.choose (3 ^ n * k - 1) (k - 1) : ℝ) * δ ^ (((n : ℝ) - 2) / 2) :=
            mul_le_mul_of_nonneg_right hcount_real hδ_nonneg
  refine ⟨hcell, hsum, fun hn3 => ?_⟩
  have _ := hk
  have hexp_pos : 0 < ((n : ℝ) - 2) / 2 := by
    have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hrpow_tendsto : Filter.Tendsto (fun d : ℝ => d ^ (((n : ℝ) - 2) / 2)) (nhds 0) (nhds 0) := by
    have hcont := (Real.continuousAt_rpow_const 0 (((n : ℝ) - 2) / 2) (Or.inr hexp_pos.le)).tendsto
    rwa [Real.zero_rpow hexp_pos.ne'] at hcont
  simpa only [mul_zero] using
    hrpow_tendsto.const_mul (Nat.choose (3 ^ n * k - 1) (k - 1) : ℝ)

end EuclideanMaximal
