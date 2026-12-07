/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Spherical Abel-Layer Schur Bounds, Complex Gamma Multiplier, and Stage-2 Dyadic Mellin Synthesis

This file formalizes the algebraic, special-function, and dyadic-synthesis components of
the Stage-2 analysis (Sections 4 and 5 of the accompanying white paper):

* **Section 1 — Theorem 4.3 Algebraic & Spherical-Harmonic Schur Bounds (Unconditional):**
  * `abelLayerPoly_le_one`: for `N ≥ 1` and `a ∈ [0, 1]`, `0 ≤ N a^N (1 - a) ≤ 1` and
    `(N a^N (1 - a))² ≤ N a^N (1 - a)`.
  * `abelLayerPoly_low_le_two`: for `1 ≤ j < ⌈N / 2⌉` and `a ∈ [0, 1]`, `0 ≤ N a^{N-j} (1 - a) ≤ 2`.
  * `schurKernel_zero_mode`: exact vanishing `K_{N, 0}(s, t) = 0` on the constant harmonic mode `λ₀ = 0`.
  * `schurKernel_col_bound`: Schur column bound `∫_0^t K_{N, λ}(s, t) (ds / s) ≤ 1` (`λ > 0`, `t > 0`).
  * `schurKernel_row_bound`: Schur row bound `∫_s^∞ K_{N, λ}(s, t) (dt / t) ≤ 2` (`λ > 0`, `s > 0`).
* **Section 2 — Lemma 5.3 Complex Gamma Mellin Multiplier Lower Bound (Unconditional):**
  * `mellinGammaMultiplier_norm_sq_ge`: for `N ≥ 1` and `(2 π ξ)² ≤ N / 4`,
    `e^{-1/2} ≤ ‖Γ(N + 2 π i ξ) / Γ(N)‖²`, proved via `Complex.GammaSeq_tendsto_Gamma` and
    telescoping reciprocal-square bounds.
* **Section 3 — Stage-2 Conditional Synthesis (`SphericalStage2Estimates : Prop`, Unconditional
  Deductions):**
  * `SphericalStage2Estimates : Prop`: plain `Prop` (never asserted as an `axiom`) packaging
    the `d ≥ 3` Riemannian partial-balayage open set `(3.5)` and high/low Mellin residual bounds
    `(5.2)` & `(5.6)`.
  * `sphericalHeatMaximalWeakBound_of_stage2`: proves unconditionally via dyadic Mellin shell
    Cauchy–Schwarz synthesis `(5.7)`, compact low-threshold splitting `(3.3)`, and the
    unconditional `S¹`/`S²` bounds of `PointwiseComparison.lean` that
    `SphericalStage2Estimates → SphericalHeatMaximalWeakBound`.
  * `sphericalCapMaximalImproved_of_stage2`: combines `sphericalHeatMaximalWeakBound_of_stage2`
    with Corollary 4 (`sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound`) to prove
    `SphericalStage2Estimates → SphericalCapMaximalImproved`.
-/
import SphereOperators
import GlobalSupersolution
import PointwiseComparison
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities

set_option maxHeartbeats 800000
noncomputable section
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal NNReal Nat

namespace SphericalMaximal

private theorem integrable_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun z => ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun z => ∑ i ∈ s, f i z) μ :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact (ha_int.add hs_int).congr (ae_of_all _ fun z => (Finset.sum_insert ha).symm)

private theorem continuousOn_finset_sum_eq {α ι : Type*} [TopologicalSpace α] {A : Set α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun z => ∑ i ∈ s, f i z) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      have ha_c : ContinuousOn (f a) A := hf a (Finset.mem_insert_self a s)
      have hs_c : ContinuousOn (fun z => ∑ i ∈ s, f i z) A :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact (ha_c.add hs_c).congr fun z _ => Finset.sum_insert ha

private theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
      have hsg : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hag hsg hs0 (ha0.trans hag)

private theorem integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ z, ∑ i ∈ s, f i z ∂μ) = ∑ i ∈ s, ∫ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun z => ∑ i ∈ s, f i z) μ :=
        integrable_finset_sum_eq s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hcongr : (∫ z, ∑ i ∈ insert a s, f i z ∂μ) =
          ∫ z, (f a z + ∑ i ∈ s, f i z) ∂μ :=
        integral_congr_ae (ae_of_all _ fun z => Finset.sum_insert ha)
      rw [hcongr, integral_add ha_int hs_int, Finset.sum_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem lintegral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ z, ∑ i ∈ s, f i z ∂μ) = ∑ i ∈ s, ∫⁻ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_m : Measurable (f a) := hf a (Finset.mem_insert_self a s)
      have hcongr : (∫⁻ z, ∑ i ∈ insert a s, f i z ∂μ) =
          ∫⁻ z, (f a z + ∑ i ∈ s, f i z) ∂μ :=
        lintegral_congr fun z => Finset.sum_insert ha
      rw [hcongr, lintegral_add_left ha_m, Finset.sum_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem setLIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (E : ι → Set α) (g : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ s, E i, g x ∂μ) ≤ ∑ i ∈ s, ∫⁻ x in E i, g x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (lintegral_union_le g (E a) (⋃ i ∈ s, E i)).trans (add_le_add le_rfl ih)

/-! ## 1. Theorem 4.3: Abel-Layer Polynomials and Spherical-Harmonic Schur Bounds -/

/-- Layer polynomial `q_{N, m}(a) = N · a^m · (1 - a)` from Theorem 4.3. -/
def abelLayerPoly (N m : ℕ) (a : ℝ) : ℝ :=
  (N : ℝ) * a ^ m * (1 - a)

/-- Elementary sharp maximum of `a^m (1 - a)` on `[0, 1]`:
for every `m : ℕ` and `a ∈ [0, 1]`, `a^m * (1 - a) ≤ (m / (m + 1))^m * (1 / (m + 1))`. -/
theorem pow_mul_one_sub_le_max (m : ℕ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    a ^ m * (1 - a) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ m * (1 / ((m : ℝ) + 1)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_add, div_one]
    linarith [ha.1]
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let x₀ : ℝ := (m : ℝ) / ((m : ℝ) + 1)
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  have hx₀_mem : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [x₀]; positivity, by
    dsimp [x₀]; rw [div_le_one hm1_pos]; linarith⟩
  let f (x : ℝ) : ℝ := x ^ m - x ^ (m + 1)
  have hf_eq : ∀ x : ℝ, f x = x ^ m * (1 - x) := fun x => by dsimp [f]; ring
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (x ^ (m - 1) * ((m : ℝ) - ((m : ℝ) + 1) * x)) x := by
    intro x
    have d1 := hasDerivAt_pow m x
    have d2 := hasDerivAt_pow (m + 1) x
    refine (d1.sub d2).congr_deriv ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast; ring
  have h1_sub_x₀ : 1 - x₀ = 1 / ((m : ℝ) + 1) := by
    dsimp [x₀]; field_simp [hm1_pos.ne']; ring
  rw [← h1_sub_x₀, ← hf_eq x₀, ← hf_eq a]
  rcases le_total a x₀ with hle | hge
  · have hmono : MonotoneOn f (Icc 0 x₀) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
      (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hf_deriv x).deriv]
        have hlin : 0 ≤ (m : ℝ) - ((m : ℝ) + 1) * x := by
          have := (le_div_iff₀ hm1_pos).mp hx'.2
          linarith
        exact mul_nonneg (pow_nonneg hx'.1 _) hlin)
    exact hmono ⟨ha.1, hle⟩ ⟨hx₀_mem.1, le_rfl⟩ hle
  · have hanti : AntitoneOn f (Icc x₀ 1) := antitoneOn_of_deriv_nonpos (convex_Icc x₀ 1)
      (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hf_deriv x).deriv]
        have hlin : (m : ℝ) - ((m : ℝ) + 1) * x ≤ 0 := by
          have := (div_le_iff₀ hm1_pos).mp hx'.1
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hx₀_mem.1.trans hx'.1) _) hlin)
    exact hanti ⟨le_rfl, hx₀_mem.2⟩ ⟨hge, ha.2⟩ hge

/-- **Theorem 4.3 Zero-Layer Polynomial Bound (`q_N(a) ≤ 1` and `q_N(a)² ≤ q_N(a)`):** -/
theorem abelLayerPoly_le_one {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 ≤ abelLayerPoly N N a ∧ abelLayerPoly N N a ≤ 1 ∧
      (abelLayerPoly N N a) ^ 2 ≤ abelLayerPoly N N a := by
  have hnn : 0 ≤ abelLayerPoly N N a := by
    unfold abelLayerPoly
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg ha.1 N)) (sub_nonneg.mpr ha.2)
  have hle1 : abelLayerPoly N N a ≤ 1 := by
    unfold abelLayerPoly
    have hmax := pow_mul_one_sub_le_max N ha
    have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
    have hx0_le1 : ((N : ℝ) / ((N : ℝ) + 1)) ^ N ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hN1_pos).mpr (by linarith))
    calc (N : ℝ) * a ^ N * (1 - a)
        = (N : ℝ) * (a ^ N * (1 - a)) := by ring
      _ ≤ (N : ℝ) * (((N : ℝ) / ((N : ℝ) + 1)) ^ N * (1 / ((N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) * (1 * (1 / ((N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hx0_le1 (by positivity)) (Nat.cast_nonneg N)
      _ = (N : ℝ) / ((N : ℝ) + 1) := by ring
      _ ≤ 1 := (div_le_one hN1_pos).mpr (by linarith)
  refine ⟨hnn, hle1, ?_⟩
  nlinarith [mul_nonneg hnn (sub_nonneg.mpr hle1)]

/-- **Theorem 4.3 Low-Layer Polynomial Bound (`q_{N, N-j}(a) ≤ 2` for `1 ≤ j < (N + 1) / 2`):** -/
theorem abelLayerPoly_low_le_two {N j : ℕ} (_hj1 : 1 ≤ j) (hjJ : j < (N + 1) / 2)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 ≤ abelLayerPoly N (N - j) a ∧ abelLayerPoly N (N - j) a ≤ 2 := by
  let m := N - j
  have hm_ge : N ≤ 2 * (m + 1) := by dsimp [m]; omega
  have hnn : 0 ≤ abelLayerPoly N m a := by
    unfold abelLayerPoly
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg ha.1 m)) (sub_nonneg.mpr ha.2)
  refine ⟨hnn, ?_⟩
  unfold abelLayerPoly
  have hmax := pow_mul_one_sub_le_max m ha
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  have hx0_le1 : ((m : ℝ) / ((m : ℝ) + 1)) ^ m ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hm1_pos).mpr (by linarith))
  have hm_real : (N : ℝ) ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast hm_ge
  calc (N : ℝ) * a ^ m * (1 - a)
      = (N : ℝ) * (a ^ m * (1 - a)) := by ring
    _ ≤ (N : ℝ) * (((m : ℝ) / ((m : ℝ) + 1)) ^ m * (1 / ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * (1 * (1 / ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hx0_le1 (by positivity)) (Nat.cast_nonneg N)
    _ = (N : ℝ) / ((m : ℝ) + 1) := by ring
    _ ≤ 2 := (div_le_iff₀ hm1_pos).mpr hm_real

/-- Spectral Abel multiplier `a_{s, λ} = s / (s + λ)`. -/
def abelMultiplier (s lam : ℝ) : ℝ :=
  s / (s + lam)

/-- High-layer spherical-harmonic Schur kernel `K_{N, λ}(s, t)` from Theorem 4.3. -/
def schurKernel (N : ℕ) (lam s t : ℝ) : ℝ :=
  if 0 < s ∧ s < t then
    let J := (N + 1) / 2
    let a := abelMultiplier s lam
    (N : ℝ) * a * (1 - a) *
      ∑ j ∈ Finset.Ico J N,
        (Nat.choose (N - 1) j : ℝ) * (s / t) ^ j * (a * (1 - s / t)) ^ (N - 1 - j)
  else 0

/-- **Theorem 4.3 Constant-Mode Schur Vanishing (`λ₀ = 0 ⟹ K_{N, 0}(s, t) = 0`):** -/
theorem schurKernel_zero_mode (N : ℕ) (s t : ℝ) :
    schurKernel N 0 s t = 0 := by
  unfold schurKernel abelMultiplier
  split_ifs with h
  · dsimp only
    rw [add_zero, div_self h.1.ne', sub_self, mul_zero, zero_mul]
  · rfl

/-- Nonnegativity of `schurKernel` for `0 ≤ lam`. -/
theorem schurKernel_nonneg (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (s t : ℝ) :
    0 ≤ schurKernel N lam s t := by
  unfold schurKernel
  split_ifs with h
  · dsimp only
    have hs_pos : 0 < s := h.1
    have ht_pos : 0 < t := lt_trans h.1 h.2
    have ha0 : 0 ≤ abelMultiplier s lam := by unfold abelMultiplier; positivity
    have ha1 : abelMultiplier s lam ≤ 1 := by
      unfold abelMultiplier
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hst0 : 0 ≤ s / t := by positivity
    have hst1 : s / t ≤ 1 := (div_le_one ht_pos).mpr h.2.le
    refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) ha0) (sub_nonneg.mpr ha1)) ?_
    refine Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hst0 j)) (pow_nonneg (mul_nonneg ha0 (sub_nonneg.mpr hst1)) _)
  · exact le_rfl

/-- Exact rational identity `(s / t) + a_{s, λ} (1 - s / t) = a_{s, λ} / a_{t, λ}`. -/
theorem abelMultiplier_convex_comb {s t lam : ℝ} (hs : 0 < s) (ht : 0 < t) (hlam : 0 ≤ lam) :
    (s / t) + abelMultiplier s lam * (1 - s / t) =
      abelMultiplier s lam / abelMultiplier t lam := by
  unfold abelMultiplier
  have hs_lam : s + lam ≠ 0 := (by positivity : 0 < s + lam).ne'
  have ht_lam : t + lam ≠ 0 := (by positivity : 0 < t + lam).ne'
  field_simp [hs.ne', ht.ne', hs_lam, ht_lam]
  ring

/-- Pointwise binomial upper bound on `schurKernel N lam s t` for `0 < s < t` and `1 ≤ N`. -/
theorem schurKernel_binomial_le {N : ℕ} (hN : 1 ≤ N) {lam s t : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (hst : s < t) :
    schurKernel N lam s t ≤
      (N : ℝ) * (abelMultiplier s lam / abelMultiplier t lam) ^ (N - 1) *
        (abelMultiplier s lam * (1 - abelMultiplier s lam)) := by
  have ht : 0 < t := lt_trans hs hst
  have hcond : 0 < s ∧ s < t := ⟨hs, hst⟩
  unfold schurKernel
  rw [ite_eq_left_iff.mpr (fun hc => (hc hcond).elim)]
  dsimp only
  let a_s := abelMultiplier s lam
  let a_t := abelMultiplier t lam
  have ha_s0 : 0 ≤ a_s := by dsimp [a_s, abelMultiplier]; positivity
  have ha_s1 : a_s ≤ 1 := by
    dsimp [a_s, abelMultiplier]; exact (div_le_one (by positivity)).mpr (by linarith)
  have hst0 : 0 ≤ s / t := by positivity
  have hst1 : s / t ≤ 1 := (div_le_one ht).mpr hst.le
  have hsub : Finset.Ico ((N + 1) / 2) N ⊆ Finset.range ((N - 1) + 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  have hsum_le : (∑ j ∈ Finset.Ico ((N + 1) / 2) N,
        (Nat.choose (N - 1) j : ℝ) * (s / t) ^ j * (a_s * (1 - s / t)) ^ (N - 1 - j)) ≤
      (a_s / a_t) ^ (N - 1) := by
    calc (∑ j ∈ Finset.Ico ((N + 1) / 2) N,
          (Nat.choose (N - 1) j : ℝ) * (s / t) ^ j * (a_s * (1 - s / t)) ^ (N - 1 - j))
        ≤ ∑ j ∈ Finset.range ((N - 1) + 1),
          (Nat.choose (N - 1) j : ℝ) * (s / t) ^ j * (a_s * (1 - s / t)) ^ (N - 1 - j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hst0 _))
            (pow_nonneg (mul_nonneg ha_s0 (sub_nonneg.mpr hst1)) _)
      _ = ((s / t) + a_s * (1 - s / t)) ^ (N - 1) := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (a_s / a_t) ^ (N - 1) := by
          rw [abelMultiplier_convex_comb hs ht hlam.le]
  calc (N : ℝ) * a_s * (1 - a_s) *
        (∑ j ∈ Finset.Ico ((N + 1) / 2) N,
          (Nat.choose (N - 1) j : ℝ) * (s / t) ^ j * (a_s * (1 - s / t)) ^ (N - 1 - j))
      ≤ (N : ℝ) * a_s * (1 - a_s) * (a_s / a_t) ^ (N - 1) :=
        mul_le_mul_of_nonneg_left hsum_le
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) ha_s0) (sub_nonneg.mpr ha_s1))
    _ = (N : ℝ) * (a_s / a_t) ^ (N - 1) * (a_s * (1 - a_s)) := by ring

/-- **Theorem 4.3 Schur Column Bound (`∫_0^t K_{N, λ}(s, t) (ds / s) ≤ 1`):** -/
theorem schurKernel_col_bound {N : ℕ} (hN : 1 ≤ N) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    (∫ s in Ioo 0 t, schurKernel N lam s t / s) ≤ 1 := by
  let a_t := abelMultiplier t lam
  have hat_pos : 0 < a_t := by dsimp [a_t, abelMultiplier]; positivity
  have hat_le1 : a_t ≤ 1 := by
    dsimp [a_t, abelMultiplier]; exact (div_le_one (by positivity)).mpr (by linarith)
  let F (s : ℝ) : ℝ := a_t * (abelMultiplier s lam / a_t) ^ N
  let f' (s : ℝ) : ℝ :=
    (N : ℝ) * (abelMultiplier s lam / a_t) ^ (N - 1) * (lam / (s + lam) ^ 2)
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt F (f' s) s := by
    intro s hs_mem
    rw [uIcc_of_le ht.le] at hs_mem
    have hslam_pos : 0 < s + lam := by linarith [hs_mem.1]
    have ha_deriv : HasDerivAt (fun u => abelMultiplier u lam) (lam / (s + lam) ^ 2) s := by
      unfold abelMultiplier
      have hd1 : HasDerivAt (fun u : ℝ => u + lam) 1 s :=
        ((hasDerivAt_id s).add_const lam).congr_deriv (by ring)
      refine ((hasDerivAt_id s).div hd1 hslam_pos.ne').congr_deriv ?_
      dsimp only [id]; ring
    have hq_deriv : HasDerivAt (fun u => abelMultiplier u lam / a_t)
        ((lam / (s + lam) ^ 2) / a_t) s := ha_deriv.div_const a_t
    have hp := (hq_deriv.pow N).const_mul a_t
    refine (show HasDerivAt F _ s from hp).congr_deriv ?_
    dsimp [f']
    field_simp [hat_pos.ne']
  have hf'_cont : ContinuousOn f' (Icc 0 t) := by
    dsimp [f']; unfold abelMultiplier
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
    · refine ContinuousOn.pow (ContinuousOn.div_const ?_ a_t) (N - 1)
      exact ContinuousOn.div continuousOn_id (continuousOn_id.add continuousOn_const)
        fun s hs => (by linarith [hs.1] : 0 < s + lam).ne'
    · exact ContinuousOn.div continuousOn_const
        ((continuousOn_id.add continuousOn_const).pow 2)
        fun s hs => pow_ne_zero 2 (by linarith [hs.1] : 0 < s + lam).ne'
  have hf'_int_interval : IntervalIntegrable f' volume 0 t :=
    (hf'_cont.mono (by rw [uIcc_of_le ht.le])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf'_int_interval
  have hF0 : F 0 = 0 := by
    dsimp [F]; unfold abelMultiplier
    rw [zero_div, zero_div, zero_pow (by omega : N ≠ 0), mul_zero]
  have hFt : F t = a_t := by
    dsimp [F]; rw [div_self hat_pos.ne', one_pow, mul_one]
  rw [hF0, hFt, sub_zero, intervalIntegral.integral_of_le ht.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hftc
  have hf'_int_Ioo : IntegrableOn f' (Ioo 0 t) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hf'_int_interval
  have hK_meas : AEStronglyMeasurable (fun s => schurKernel N lam s t / s)
      (volume.restrict (Ioo 0 t)) := by
    have hcongr : EqOn (fun s => schurKernel N lam s t / s)
        (fun s => ((N : ℝ) * abelMultiplier s lam * (1 - abelMultiplier s lam) *
          ∑ j ∈ Finset.Ico ((N + 1) / 2) N,
            (Nat.choose (N - 1) j : ℝ) * (s / t) ^ j *
              (abelMultiplier s lam * (1 - s / t)) ^ (N - 1 - j)) / s) (Ioo 0 t) := by
      intro s hs_in
      dsimp only
      unfold schurKernel
      split_ifs with h
      · rfl
      · exact (h ⟨hs_in.1, hs_in.2⟩).elim
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo |>.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hcongr hs).symm)
    have hc_a : ContinuousOn (fun s : ℝ => abelMultiplier s lam) (Ioo 0 t) := by
      unfold abelMultiplier
      exact continuousOn_id.div (continuousOn_id.add continuousOn_const)
        fun s hs => (by linarith [hs.1] : 0 < s + lam).ne'
    refine ContinuousOn.div (ContinuousOn.mul
      (ContinuousOn.mul (ContinuousOn.mul continuousOn_const hc_a)
        (continuousOn_const.sub hc_a)) ?_) continuousOn_id (fun s hs => hs.1.ne')
    refine continuousOn_finset_sum_eq (Finset.Ico ((N + 1) / 2) N)
      (f := fun j s => (Nat.choose (N - 1) j : ℝ) * (s / t) ^ j *
        (abelMultiplier s lam * (1 - s / t)) ^ (N - 1 - j)) fun j _ => ?_
    exact ContinuousOn.mul
      (ContinuousOn.mul continuousOn_const ((continuousOn_id.div_const t).pow j))
      ((hc_a.mul (continuousOn_const.sub (continuousOn_id.div_const t))).pow _)
  have hpt_le : ∀ s ∈ Ioo 0 t, schurKernel N lam s t / s ≤ f' s := by
    intro s hs_in
    have hbin := schurKernel_binomial_le hN hlam hs_in.1 hs_in.2
    have hdiv := div_le_div_of_nonneg_right hbin hs_in.1.le
    refine hdiv.trans_eq ?_
    dsimp [f', a_t]
    have hfac : abelMultiplier s lam * (1 - abelMultiplier s lam) / s =
        lam / (s + lam) ^ 2 := by
      unfold abelMultiplier
      have hslam_ne : s + lam ≠ 0 := (by linarith [hs_in.1] : 0 < s + lam).ne'
      field_simp [hs_in.1.ne', hslam_ne]; ring
    rw [mul_div_assoc, hfac]
  have hK_int : IntegrableOn (fun s => schurKernel N lam s t / s) (Ioo 0 t) volume := by
    refine hf'_int_Ioo.mono' hK_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs_in
    rw [Real.norm_of_nonneg (div_nonneg (schurKernel_nonneg N hlam.le s t) hs_in.1.le)]
    exact hpt_le s hs_in
  exact (setIntegral_mono_on hK_int hf'_int_Ioo measurableSet_Ioo hpt_le).trans
    (hftc.le.trans hat_le1)

/-- Elementary Beta-binomial integral identity on `[0, 1]`:
for every `k : ℕ` and `j ≥ 1`, `∫ θ in 0..1, C(j + k, j) θ^{j - 1} (1 - θ)^k = 1 / j`. -/
theorem beta_binomial_integral_aux (k : ℕ) :
    ∀ j : ℕ, 1 ≤ j →
      (∫ θ in (0 : ℝ)..1,
        (Nat.choose (j + k) j : ℝ) * θ ^ (j - 1) * (1 - θ) ^ k) = 1 / (j : ℝ) := by
  induction k with
  | zero =>
    intro j hj
    simp only [add_zero, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one]
    have hpow := integral_pow (a := (0 : ℝ)) (b := 1) (j - 1)
    have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      exact_mod_cast (show j - 1 + 1 = j by omega)
    rw [show j - 1 + 1 = j by omega, one_pow, zero_pow (by omega : j ≠ 0), sub_zero, hcast] at hpow
    exact hpow
  | succ k ih =>
    intro j hj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
    let Q (θ : ℝ) : ℝ := θ ^ j * (1 - θ) ^ (k + 1)
    let q' (θ : ℝ) : ℝ :=
      (j : ℝ) * θ ^ (j - 1) * (1 - θ) ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * θ ^ j * (1 - θ) ^ k
    have hQ_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt Q (q' θ) θ := by
      intro θ _
      have d1 : HasDerivAt (fun x : ℝ => x ^ j) ((j : ℝ) * θ ^ (j - 1)) θ := hasDerivAt_pow j θ
      have d2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (k + 1))
          (-(((k + 1 : ℕ) : ℝ) * (1 - θ) ^ k)) θ := by
        have dl : HasDerivAt (fun x : ℝ => 1 - x) (-1) θ :=
          ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).congr_deriv (by ring)
        exact ((hasDerivAt_pow (k + 1) (1 - θ)).comp θ dl).congr_deriv
          (by simp only [Nat.add_sub_cancel]; ring)
      exact (d1.mul d2).congr_deriv (by dsimp [q']; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_deriv
      ((by dsimp [q']; fun_prop : Continuous q').intervalIntegrable _ _)
    have hQ0 : Q 0 = 0 := by dsimp [Q]; rw [zero_pow (by omega : j ≠ 0), zero_mul]
    have hQ1 : Q 1 = 0 := by dsimp [Q]; rw [sub_self, zero_pow (by omega), mul_zero]
    rw [hQ1, hQ0, sub_zero] at hftc
    have hsplit : (∫ θ in (0 : ℝ)..1, q' θ) =
        (j : ℝ) * (∫ θ in (0 : ℝ)..1, θ ^ (j - 1) * (1 - θ) ^ (k + 1)) -
        ((k + 1 : ℕ) : ℝ) * (∫ θ in (0 : ℝ)..1, θ ^ j * (1 - θ) ^ k) := by
      dsimp [q']
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hsplit] at hftc
    have hchoose_nat : (k + 1) * Nat.choose (j + (k + 1)) j =
        (j + 1) * Nat.choose ((j + 1) + k) (j + 1) := by
      have hfac_pos : 0 < j ! * k ! := mul_pos (Nat.factorial_pos j) (Nat.factorial_pos k)
      apply Nat.eq_of_mul_eq_mul_right hfac_pos
      have e1 := Nat.add_choose_mul_factorial_mul_factorial (k + 1) j
      have e2 := Nat.add_choose_mul_factorial_mul_factorial k (j + 1)
      have hL : (k + 1) * Nat.choose (j + (k + 1)) j * (j ! * k !) =
          Nat.choose ((k + 1) + j) j * (k + 1)! * j ! := by
        rw [show j + (k + 1) = (k + 1) + j by omega, Nat.factorial_succ]; ring
      have hR : (j + 1) * Nat.choose ((j + 1) + k) (j + 1) * (j ! * k !) =
          Nat.choose (k + (j + 1)) (j + 1) * k ! * (j + 1)! := by
        rw [show (j + 1) + k = k + (j + 1) by omega, Nat.factorial_succ]; ring
      rw [hL, hR, e1, e2, show (k + 1) + j = k + (j + 1) by omega]
    have hchoose : ((k + 1 : ℕ) : ℝ) * (Nat.choose (j + (k + 1)) j : ℝ) =
        ((j + 1 : ℕ) : ℝ) * (Nat.choose ((j + 1) + k) (j + 1) : ℝ) := by
      exact_mod_cast hchoose_nat
    have hih := ih (j + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hih
    have hih_mul : (Nat.choose ((j + 1) + k) (j + 1) : ℝ) *
        (∫ θ in (0 : ℝ)..1, θ ^ j * (1 - θ) ^ k) = 1 / ((j + 1 : ℕ) : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      simpa only [mul_assoc] using hih
    have hj_mul : (j : ℝ) * ((Nat.choose (j + (k + 1)) j : ℝ) *
        (∫ θ in (0 : ℝ)..1, θ ^ (j - 1) * (1 - θ) ^ (k + 1))) = 1 := by
      have h1 : (j : ℝ) * (∫ θ in (0 : ℝ)..1, θ ^ (j - 1) * (1 - θ) ^ (k + 1)) =
          ((k + 1 : ℕ) : ℝ) * (∫ θ in (0 : ℝ)..1, θ ^ j * (1 - θ) ^ k) := sub_eq_zero.mp hftc
      calc (j : ℝ) * ((Nat.choose (j + (k + 1)) j : ℝ) *
              (∫ θ in (0 : ℝ)..1, θ ^ (j - 1) * (1 - θ) ^ (k + 1)))
          = (Nat.choose (j + (k + 1)) j : ℝ) *
              ((j : ℝ) * (∫ θ in (0 : ℝ)..1, θ ^ (j - 1) * (1 - θ) ^ (k + 1))) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * (Nat.choose (j + (k + 1)) j : ℝ) *
              (∫ θ in (0 : ℝ)..1, θ ^ j * (1 - θ) ^ k) := by rw [h1]; ring
        _ = ((j + 1 : ℕ) : ℝ) * ((Nat.choose ((j + 1) + k) (j + 1) : ℝ) *
              (∫ θ in (0 : ℝ)..1, θ ^ j * (1 - θ) ^ k)) := by rw [hchoose]; ring
        _ = ((j + 1 : ℕ) : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) := by rw [hih_mul]
        _ = 1 := mul_one_div_cancel (by positivity)
    have hres : (Nat.choose (j + (k + 1)) j : ℝ) *
        (∫ θ in (0 : ℝ)..1, θ ^ (j - 1) * (1 - θ) ^ (k + 1)) = 1 / (j : ℝ) := by
      field_simp [hj_pos.ne']
      linarith
    rw [← hres, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by ring

/-- Improper integral on `(s, ∞)` of a single Beta-binomial Schur mode:
for `1 ≤ j ≤ m` and `0 < s`,
`∫ t in Ioi s, C(m, j) (s / t)^j (1 - s / t)^{m - j} / t = 1 / j` (and integrable on `Ioi s`). -/
theorem schur_mode_row_integral {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => (Nat.choose m j : ℝ) * (s / t) ^ j * (1 - s / t) ^ (m - j) / t)
      (Ioi s) volume ∧
    (∫ t in Ioi s, (Nat.choose m j : ℝ) * (s / t) ^ j * (1 - s / t) ^ (m - j) / t) =
      1 / (j : ℝ) := by
  let p (u : ℝ) : ℝ := (Nat.choose m j : ℝ) * u ^ (j - 1) * (1 - u) ^ (m - j)
  have hp_cont : Continuous p := by dsimp [p]; fun_prop
  let P (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, p v
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (p u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable 0 u)
      (hp_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hp_cont.continuousAt
  let g (t : ℝ) : ℝ := -P (s / t)
  let g' (t : ℝ) : ℝ := (Nat.choose m j : ℝ) * (s / t) ^ j * (1 - s / t) ^ (m - j) / t
  have hg_deriv : ∀ t ∈ Ici s, HasDerivAt g (g' t) t := by
    intro t ht_ge
    have ht_pos : 0 < t := lt_of_lt_of_le hs ht_ge
    have hdiv : HasDerivAt (fun x : ℝ => s / x) (-(s / t ^ 2)) t := by
      refine ((hasDerivAt_const t s).div (hasDerivAt_id t) ht_pos.ne').congr_deriv ?_
      dsimp only [id]; ring
    have hcomp := ((hP_deriv (s / t)).comp t hdiv).neg
    refine (show HasDerivAt g _ t from hcomp).congr_deriv ?_
    dsimp [p, g']
    have hpow_j : (s / t) ^ j = (s / t) ^ (j - 1) * (s / t) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    rw [hpow_j]
    field_simp [ht_pos.ne']
  have hg'_nn : ∀ t ∈ Ioi s, 0 ≤ g' t := by
    intro t ht_gt
    have ht_pos : 0 < t := lt_trans hs ht_gt
    have hst0 : 0 ≤ s / t := by positivity
    have hst1 : s / t ≤ 1 := (div_le_one ht_pos).mpr ht_gt.le
    dsimp [g']
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hst0 _))
      (pow_nonneg (sub_nonneg.mpr hst1) _)) ht_pos.le
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hP_cont : Continuous P :=
      intervalIntegral.continuous_primitive (fun a b => hp_cont.intervalIntegrable a b) 0
    have hst_lim : Tendsto (fun t : ℝ => s / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hP0 : -P 0 = 0 := by dsimp [P]; simp
    rw [← hP0]
    exact (hP_cont.tendsto 0).comp hst_lim |>.neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hg_deriv hg'_nn hg_lim
  have heval := integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv hg'_nn hg_lim
  have hgs : -g s = 1 / (j : ℝ) := by
    dsimp [g, P, p]
    rw [neg_neg, div_self hs.ne']
    have hm_split : m = j + (m - j) := by omega
    conv_lhs => rw [hm_split]
    simpa only [Nat.add_sub_cancel_left] using beta_binomial_integral_aux (m - j) j hj1
  rw [zero_sub] at heval
  exact ⟨hint, heval.trans hgs⟩

/-- **Theorem 4.3 Schur Row Bound (`∫_s^∞ K_{N, λ}(s, t) (dt / t) ≤ 2`):** -/
theorem schurKernel_row_bound {N : ℕ} (hN : 1 ≤ N) {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    (∫ t in Ioi s, schurKernel N lam s t / t) ≤ 2 := by
  let J := (N + 1) / 2
  have hJ_pos : 1 ≤ J := by dsimp [J]; omega
  let a := abelMultiplier s lam
  have ha_pos : 0 < a := by dsimp [a, abelMultiplier]; positivity
  have ha_lt1 : a < 1 := by
    dsimp [a, abelMultiplier]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have hcongr : EqOn (fun t : ℝ => schurKernel N lam s t / t)
      (fun t : ℝ => ∑ j ∈ Finset.Ico J N,
        ((N : ℝ) * (1 - a) * a ^ (N - j)) *
          ((Nat.choose (N - 1) j : ℝ) * (s / t) ^ j * (1 - s / t) ^ (N - 1 - j) / t))
      (Ioi s) := by
    intro t ht_gt
    dsimp only
    have hcond : 0 < s ∧ s < t := ⟨hs, ht_gt⟩
    unfold schurKernel
    rw [ite_eq_left_iff.mpr (fun hc => (hc hcond).elim)]
    dsimp only
    change ((N : ℝ) * a * (1 - a) * ∑ j ∈ Finset.Ico J N,
        (Nat.choose (N - 1) j : ℝ) * (s / t) ^ j * (a * (1 - s / t)) ^ (N - 1 - j)) / t = _
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [mul_pow, show a ^ (N - j) = a * a ^ (N - 1 - j) by
      rw [← pow_succ', show N - 1 - j + 1 = N - j by omega]]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hmode_int : ∀ j ∈ Finset.Ico J N,
      IntegrableOn (fun t : ℝ => ((N : ℝ) * (1 - a) * a ^ (N - j)) *
        ((Nat.choose (N - 1) j : ℝ) * (s / t) ^ j * (1 - s / t) ^ (N - 1 - j) / t))
        (Ioi s) volume := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact (schur_mode_row_integral (by omega : 1 ≤ j) (by omega : j ≤ N - 1) hs).1.const_mul _
  rw [integral_finset_sum_eq _ hmode_int]
  have hsum_eval : (∑ j ∈ Finset.Ico J N,
        ∫ t in Ioi s, ((N : ℝ) * (1 - a) * a ^ (N - j)) *
          ((Nat.choose (N - 1) j : ℝ) * (s / t) ^ j * (1 - s / t) ^ (N - 1 - j) / t)) =
      (N : ℝ) * (1 - a) * ∑ j ∈ Finset.Ico J N, a ^ (N - j) / (j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [integral_const_mul,
      (schur_mode_row_integral (by omega : 1 ≤ j) (by omega : j ≤ N - 1) hs).2]
    ring
  rw [hsum_eval]
  have hJ_real_pos : (0 : ℝ) < J := by exact_mod_cast hJ_pos
  have hsum_j_le : (∑ j ∈ Finset.Ico J N, a ^ (N - j) / (j : ℝ)) ≤
      (1 / (J : ℝ)) * ∑ j ∈ Finset.Ico J N, a ^ (N - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hj_ge : (J : ℝ) ≤ j := by exact_mod_cast hj.1
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hJ_real_pos hj_ge)
      (pow_nonneg ha_pos.le _)
  -- Geometric bound `(1 - a) * ∑_{j ∈ Ico J N} a^{N - j} ≤ a`:
  have hgeom_le : (1 - a) * (∑ j ∈ Finset.Ico J N, a ^ (N - j)) ≤ a := by
    have hlen : ∀ K : ℕ, J ≤ K →
        (1 - a) * (∑ j ∈ Finset.Ico J K, a ^ (K - j)) ≤ a := by
      intro K hJK
      obtain ⟨m, rfl⟩ : ∃ m, K = J + m := ⟨K - J, by omega⟩
      clear hJK
      induction m with
      | zero => simp [ha_pos.le]
      | succ m ih =>
        have hsplit : (∑ j ∈ Finset.Ico J (J + (m + 1)), a ^ (J + (m + 1) - j)) =
            a * (∑ j ∈ Finset.Ico J (J + m), a ^ (J + m - j)) + a := by
          rw [show J + (m + 1) = (J + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
            show J + m + 1 - (J + m) = 1 by omega, pow_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          rw [← pow_succ', show J + m - j + 1 = J + m + 1 - j by omega]
        rw [hsplit]
        nlinarith [ha_pos, ha_lt1]
    by_cases hJN : J ≤ N
    · exact hlen N hJN
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, mul_zero]
      exact ha_pos.le
  have hNJ_le2 : (N : ℝ) / (J : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hJ_real_pos]
    exact_mod_cast (show N ≤ 2 * J by dsimp [J]; omega)
  calc (N : ℝ) * (1 - a) * (∑ j ∈ Finset.Ico J N, a ^ (N - j) / (j : ℝ))
      ≤ (N : ℝ) * (1 - a) * ((1 / (J : ℝ)) * ∑ j ∈ Finset.Ico J N, a ^ (N - j)) :=
        mul_le_mul_of_nonneg_left hsum_j_le
          (mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr ha_lt1.le))
    _ = ((N : ℝ) / (J : ℝ)) * ((1 - a) * ∑ j ∈ Finset.Ico J N, a ^ (N - j)) := by ring
    _ ≤ ((N : ℝ) / (J : ℝ)) * a := mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    _ ≤ 2 * 1 := mul_le_mul hNJ_le2 ha_lt1.le ha_pos.le zero_le_two
    _ = 2 := mul_one 2

/-! ## 2. Lemma 5.3: Complex Gamma Mellin Multiplier Lower Bound -/

/-- Telescoping upper bound `∑_{k = 0}^m 1 / (N + k)² ≤ 2 / N` for all `N ≥ 1` and `m : ℕ`. -/
theorem sum_inv_nat_add_sq_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), 1 / ((N + k : ℕ) : ℝ) ^ 2) ≤ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  suffices htel : (∑ k ∈ Finset.range (m + 1), 1 / ((N + k : ℕ) : ℝ) ^ 2) ≤
      2 / (N : ℝ) - 1 / ((N + m : ℕ) : ℝ) by
    have : 0 ≤ 1 / ((N + m : ℕ) : ℝ) := by positivity
    linarith
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
    have h1 : (2 : ℝ) / (N : ℝ) - 1 / (N : ℝ) = 1 / (N : ℝ) := by ring
    rw [h1, one_div_le_one_div (sq_pos_of_pos hN_pos) hN_pos]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : 1 / ((N + (m + 1) : ℕ) : ℝ) ^ 2 ≤
        1 / ((N + m : ℕ) : ℝ) - 1 / ((N + (m + 1) : ℕ) : ℝ) := by
      have ha : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((N + (m + 1) : ℕ) : ℝ) := by positivity
      have hsub : 1 / ((N + m : ℕ) : ℝ) - 1 / ((N + (m + 1) : ℕ) : ℝ) =
          1 / (((N + m : ℕ) : ℝ) * ((N + (m + 1) : ℕ) : ℝ)) := by
        field_simp [ha.ne', hb.ne']
        push_cast; ring
      rw [hsub, one_div_le_one_div (sq_pos_of_pos hb) (mul_pos ha hb)]
      have hab : ((N + m : ℕ) : ℝ) ≤ ((N + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    linarith

/-- **Lemma 5.3 Complex Gamma Multiplier Lower Bound :**
For every integer `N ≥ 1` and every `ξ : ℝ` satisfying `(2 π ξ)² ≤ N / 4`,
`e^{-1/2} ≤ ‖Γ(N + 2 π i ξ) / Γ(N)‖²`. -/
theorem mellinGammaMultiplier_norm_sq_ge {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ}
    (hξ : (2 * π * ξ) ^ 2 ≤ (N : ℝ) / 4) :
    rexp (-(1 / 2 : ℝ)) ≤
      ‖Complex.Gamma ((N : ℂ) + (2 * π * ξ : ℝ) * Complex.I) /
        Complex.Gamma (N : ℂ)‖ ^ 2 := by
  let b : ℝ := 2 * π * ξ
  let z : ℂ := (N : ℂ) + (b : ℂ) * Complex.I
  have hGN_eq : Complex.Gamma (N : ℂ) = ((N - 1)! : ℂ) := by
    have hN_split : (N : ℂ) = ((N - 1 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (show N = (N - 1) + 1 by omega)
    rw [hN_split, Complex.Gamma_nat_eq_factorial]
  have hGN_ne : Complex.Gamma (N : ℂ) ≠ 0 := by
    rw [hGN_eq]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_pos (N - 1)).ne'
  have htend_div : Tendsto (fun m : ℕ => Complex.GammaSeq z m / Complex.GammaSeq (N : ℂ) m)
      atTop (𝓝 (Complex.Gamma z / Complex.Gamma (N : ℂ))) :=
    (Complex.GammaSeq_tendsto_Gamma z).div (Complex.GammaSeq_tendsto_Gamma (N : ℂ)) hGN_ne
  have htend_norm_sq : Tendsto
      (fun m : ℕ => ‖Complex.GammaSeq z m / Complex.GammaSeq (N : ℂ) m‖ ^ 2)
      atTop (𝓝 (‖Complex.Gamma z / Complex.Gamma (N : ℂ)‖ ^ 2)) :=
    (htend_div.norm).pow 2
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_norm_sq ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hz_re : z.re = (N : ℝ) := by
    dsimp [z]
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hN_re : ((N : ℂ)).re = (N : ℝ) := Complex.natCast_re N
  have hnum_z : ‖(m : ℂ) ^ z * (m ! : ℂ)‖ = (m : ℝ) ^ (N : ℝ) * (m ! : ℝ) := by
    rw [norm_mul, ← Complex.ofReal_natCast m, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos,
      hz_re, Complex.norm_natCast]
  have hnum_N : ‖(m : ℂ) ^ (N : ℂ) * (m ! : ℂ)‖ = (m : ℝ) ^ (N : ℝ) * (m ! : ℝ) := by
    rw [norm_mul, ← Complex.ofReal_natCast m, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos,
      hN_re, Complex.norm_natCast]
  have hnum_pos : 0 < (m : ℝ) ^ (N : ℝ) * (m ! : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hm_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have hprod_N_pos : 0 < ∏ k ∈ Finset.range (m + 1), ((N + k : ℕ) : ℝ) :=
    Finset.prod_pos fun k _ => Nat.cast_pos.mpr (by omega)
  have hden_N : ‖∏ k ∈ Finset.range (m + 1), ((N : ℂ) + (k : ℂ))‖ =
      ∏ k ∈ Finset.range (m + 1), ((N + k : ℕ) : ℝ) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Nat.cast_add, Complex.norm_natCast]
  have hden_z_sq : ‖∏ k ∈ Finset.range (m + 1), (z + (k : ℂ))‖ ^ 2 =
      ∏ k ∈ Finset.range (m + 1), (((N + k : ℕ) : ℝ) ^ 2 + b ^ 2) := by
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hzk : z + (k : ℂ) = (((N + k : ℕ) : ℝ) : ℂ) + (b : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring
    rw [hzk, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hden_z_pos : 0 < ∏ k ∈ Finset.range (m + 1), (((N + k : ℕ) : ℝ) ^ 2 + b ^ 2) :=
    Finset.prod_pos fun k _ => by
      have : (0 : ℝ) < ((N + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
  have hB_ne : ‖∏ j ∈ Finset.range (m + 1), (z + (j : ℂ))‖ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hden_z_sq
    linarith
  have hratio_sq : ‖Complex.GammaSeq z m / Complex.GammaSeq (N : ℂ) m‖ ^ 2 =
      (∏ k ∈ Finset.range (m + 1), ((N + k : ℕ) : ℝ) ^ 2) /
        (∏ k ∈ Finset.range (m + 1), (((N + k : ℕ) : ℝ) ^ 2 + b ^ 2)) := by
    unfold Complex.GammaSeq
    rw [norm_div, norm_div, norm_div, hnum_z, hnum_N, hden_N]
    have hdiv_eq : ((m : ℝ) ^ (N : ℝ) * (m ! : ℝ) /
          ‖∏ j ∈ Finset.range (m + 1), (z + (j : ℂ))‖) /
        ((m : ℝ) ^ (N : ℝ) * (m ! : ℝ) /
          ∏ k ∈ Finset.range (m + 1), ((N + k : ℕ) : ℝ)) =
        (∏ k ∈ Finset.range (m + 1), ((N + k : ℕ) : ℝ)) /
          ‖∏ j ∈ Finset.range (m + 1), (z + (j : ℂ))‖ := by
      field_simp [hnum_pos.ne', hprod_N_pos.ne', hB_ne]
    rw [hdiv_eq, div_pow, hden_z_sq, Finset.prod_pow]
  rw [hratio_sq, ← Finset.prod_div_distrib]
  have hprod_ge : rexp (-(b ^ 2 * ∑ k ∈ Finset.range (m + 1), 1 / ((N + k : ℕ) : ℝ) ^ 2)) ≤
      ∏ k ∈ Finset.range (m + 1),
        (((N + k : ℕ) : ℝ) ^ 2 / (((N + k : ℕ) : ℝ) ^ 2 + b ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine finset_prod_le_prod_real (Finset.range (m + 1))
      (fun k _ => (Real.exp_pos _).le) fun k _ => ?_
    have hNk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 1 + b ^ 2 / ((N + k : ℕ) : ℝ) ^ 2 ≤
        rexp (b ^ 2 / ((N + k : ℕ) : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (b ^ 2 / ((N + k : ℕ) : ℝ) ^ 2)]
    have heq : ((N + k : ℕ) : ℝ) ^ 2 / (((N + k : ℕ) : ℝ) ^ 2 + b ^ 2) =
        (1 + b ^ 2 / ((N + k : ℕ) : ℝ) ^ 2)⁻¹ := by
      field_simp [hNk_pos.ne']
    rw [heq, mul_one_div, Real.exp_neg]
    exact inv_anti₀ (by positivity) h1
  refine le_trans ?_ hprod_ge
  apply Real.exp_le_exp.mpr
  have hsum := sum_inv_nat_add_sq_le hN m
  have hb_mul : b ^ 2 * (∑ k ∈ Finset.range (m + 1), 1 / ((N + k : ℕ) : ℝ) ^ 2) ≤
      ((N : ℝ) / 4) * (2 / (N : ℝ)) :=
    mul_le_mul hξ hsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hsimp : ((N : ℝ) / 4) * (2 / (N : ℝ)) = 1 / 2 := by field_simp [hN_ne]; ring
  linarith

/-! ## 3. Stage-2 Hypothesis (`Prop`) and Unconditional Dyadic Mellin Synthesis -/

/-- **Stage-2 Riemannian Partial-Balayage & Complex-Time Contour-Shift Package:**
Defined as a plain `Prop` (never asserted as an `axiom`), adapting the
Spector–Stockdale (2026) partial-balayage framework to `S^d`. It packages the `d ≥ 3` high-threshold
Riemannian obstacle-problem partial balayage (`Proposition 3.2`), exterior Newton-shell bound
(`Proposition 3.3`), complex-time Davies contour-shift high-Mellin estimate (`Lemma 5.2`, eq. (5.2)),
and zero-mode-free derivative low-Mellin estimate (`Lemma 5.3`, eq. (5.6)). -/
def SphericalStage2Estimates : Prop :=
  ∃ (C_high C_low : ℝ), 0 < C_high ∧ 0 < C_low ∧
    ∀ (d : ℕ) (hd : 3 ≤ d),
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      let L_d : ℝ := Real.log (2 * rexp 1 * (d : ℝ))
      ∀ (f : S → ℂ), Integrable f σ →
        let m : ℝ := ∫ y, ‖f y‖ ∂σ
        0 < m →
        ∀ (α : ℝ), 4 * L_d * m / σ.real univ < α →
          let κ : ℝ := α / (2 * L_d)
          ∃ (Ω : Set S) (Fhat : S → ℝ → ℂ),
            MeasurableSet Ω ∧
            Measurable (Function.uncurry Fhat) ∧
            σ Ω ≤ ENNReal.ofReal (m / κ) ∧
            (∀ x ∈ Ωᶜ, ENNReal.ofReal α < sphericalHeatMaximal (by omega : 2 ≤ d + 1) f x →
              ENNReal.ofReal (α / 2) ≤
                (∫⁻ ξ in {ξ : ℝ | |ξ| ≤ 2 * (d : ℝ)},
                  ENNReal.ofReal (2 * π * |ξ| / √(1 + 4 * π ^ 2 * ξ ^ 2)) * ‖Fhat x ξ‖ₑ) +
                (∫⁻ ξ in {ξ : ℝ | 2 * (d : ℝ) < |ξ|}, ‖Fhat x ξ‖ₑ)) ∧
            (∫⁻ x in Ωᶜ, (∫⁻ ξ in {ξ : ℝ | 2 * (d : ℝ) < |ξ|}, ‖Fhat x ξ‖ₑ) ∂σ)
              ≤ ENNReal.ofReal (C_high * m) ∧
            (∀ B : ℝ, 1 ≤ B →
              (∫⁻ x in Ωᶜ, (∫⁻ ξ in {ξ : ℝ | |ξ| ≤ B},
                ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2) ∂σ)
                ≤ ENNReal.ofReal (C_low * B * κ * m))

/-- Elementary `ENNReal` inequality `2 x y ≤ x² + y²` (including `⊤`). -/
theorem ennreal_two_mul_le_add_sq (x y : ℝ≥0∞) :
    2 * x * y ≤ x ^ 2 + y ^ 2 := by
  by_cases hx : x = ⊤
  · subst hx; simp
  by_cases hy : y = ⊤
  · subst hy; simp
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((x : ℝ) - (y : ℝ))]

/-- Finite `ENNReal` Cauchy–Schwarz: `(∑ i ∈ s, g i)² ≤ s.card · ∑ i ∈ s, (g i)²`. -/
theorem ennreal_sq_sum_le_card_mul_sum_sq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ≥0∞) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, (g i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    let S := ∑ i ∈ s, g i
    let Q := ∑ i ∈ s, (g i) ^ 2
    have hcross : 2 * g a * S ≤ (s.card : ℝ≥0∞) * (g a) ^ 2 + Q := by
      calc 2 * g a * S
          = ∑ i ∈ s, 2 * g a * g i := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ s, ((g a) ^ 2 + (g i) ^ 2) :=
            Finset.sum_le_sum fun i _ => ennreal_two_mul_le_add_sq (g a) (g i)
        _ = (∑ _ ∈ s, (g a) ^ 2) + Q := Finset.sum_add_distrib
        _ = (s.card : ℝ≥0∞) * (g a) ^ 2 + Q := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc (g a + S) ^ 2
        = (g a) ^ 2 + 2 * g a * S + S ^ 2 := by ring
      _ ≤ (g a) ^ 2 + ((s.card : ℝ≥0∞) * (g a) ^ 2 + Q) + (s.card : ℝ≥0∞) * Q :=
          add_le_add (add_le_add le_rfl hcross) ih
      _ = ((s.card + 1 : ℕ) : ℝ≥0∞) * ((g a) ^ 2 + Q) := by push_cast; ring

/-- Squared `ENNReal` Cauchy–Schwarz for `lintegral`:
`(∫⁻ ξ, u ξ * v ξ ∂μ)² ≤ (∫⁻ ξ, u ξ ^ 2 ∂μ) * (∫⁻ ξ, v ξ ^ 2 ∂μ)`. -/
theorem ennreal_lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∫⁻ ξ, u ξ * v ξ ∂μ) ^ 2 ≤ (∫⁻ ξ, u ξ ^ 2 ∂μ) * (∫⁻ ξ, v ξ ^ 2 ∂μ) := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu hv
  have hpow := ENNReal.rpow_le_rpow hcs zero_le_two
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hpow
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
  have h12 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h12, ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_natCast] at hpow
  exact hpow

/-- Dyadic interval covering of `{ξ : ℝ | |ξ| ≤ B}` when `B ≤ 2^K`:
`{|ξ| ≤ B} ⊆ {|ξ| ≤ 1} ∪ ⋃ k ∈ Finset.Icc 1 K, {2^{k-1} < |ξ| ∧ |ξ| ≤ min (2^k) B}`. -/
theorem dyadic_freq_cover (K : ℕ) {B : ℝ} (hB : B ≤ (2 : ℝ) ^ K) :
    {ξ : ℝ | |ξ| ≤ B} ⊆
      {ξ : ℝ | |ξ| ≤ 1} ∪
        ⋃ k ∈ Finset.Icc 1 K,
          {ξ : ℝ | (2 : ℝ) ^ (k - 1) < |ξ| ∧ |ξ| ≤ min ((2 : ℝ) ^ k) B} := by
  induction K generalizing B with
  | zero =>
    intro ξ hξ
    simp only [pow_zero] at hB
    exact Or.inl (hξ.trans hB)
  | succ K ih =>
    intro ξ hξ
    change |ξ| ≤ B at hξ
    rcases le_or_gt |ξ| (min ((2 : ℝ) ^ K) B) with hle | hgt
    · have hm : min ((2 : ℝ) ^ K) B ≤ (2 : ℝ) ^ K := min_le_left _ _
      rcases ih hm hle with h0 | hk
      · exact Or.inl h0
      · refine Or.inr ?_
        simp only [mem_iUnion, Finset.mem_Icc] at hk ⊢
        obtain ⟨k, ⟨hk1, hkK⟩, hmem1, hmem2⟩ := hk
        refine ⟨k, ⟨hk1, by omega⟩, hmem1, hmem2.trans ?_⟩
        exact min_le_min_left ((2 : ℝ) ^ k) (min_le_right _ _)
    · have hgt_2K : (2 : ℝ) ^ K < |ξ| := by
        by_contra! hle2K
        exact not_le_of_gt hgt (le_min hle2K hξ)
      refine Or.inr ?_
      simp only [mem_iUnion, Finset.mem_Icc]
      exact ⟨K + 1, ⟨by omega, le_rfl⟩, by simpa using hgt_2K, le_min (hξ.trans hB) hξ⟩

/-- Logarithmic comparison `L_d = log(2 e d) ≤ 3 log(d + 1)` and `1 ≤ L_d` for all `d ≥ 3`. -/
theorem log_two_exp_mul_bounds {d : ℕ} (hd : 3 ≤ d) :
    1 ≤ Real.log (2 * rexp 1 * (d : ℝ)) ∧
    Real.log (2 * rexp 1 * (d : ℝ)) ≤ 3 * Real.log ((d + 1 : ℕ) : ℝ) := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he_pos : 0 < rexp 1 := Real.exp_pos 1
  have h1 : rexp 1 ≤ 2 * rexp 1 * (d : ℝ) := by nlinarith
  have hlo : 1 ≤ Real.log (2 * rexp 1 * (d : ℝ)) := by
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_le_log he_pos h1
  have he_lt3 : rexp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpoly : 2 * rexp 1 * (d : ℝ) ≤ (((d + 1 : ℕ) : ℝ)) ^ 3 := by
    push_cast
    have hd2 : (9 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hd3 : (27 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
    have hcube : ((d : ℝ) + 1) ^ 3 = (d : ℝ) ^ 3 + 3 * (d : ℝ) ^ 2 + 3 * (d : ℝ) + 1 := by ring
    rw [hcube]
    nlinarith
  have hhi : Real.log (2 * rexp 1 * (d : ℝ)) ≤ 3 * Real.log ((d + 1 : ℕ) : ℝ) := by
    have := Real.log_le_log (by positivity) hpoly
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  exact ⟨hlo, hhi⟩

/-- **Unconditional Stage-2 Synthesis :**
Given `SphericalStage2Estimates`, the unaveraged spherical heat maximal operator satisfies
`SphericalHeatMaximalWeakBound` (Theorem 3) across **all** ambient dimensions `n ≥ 2`. -/
theorem sphericalHeatMaximalWeakBound_of_stage2 (hStage2 : SphericalStage2Estimates) :
    SphericalHeatMaximalWeakBound := by
  obtain ⟨C_high, C_low, hCh_pos, hCl_pos, hEst⟩ := hStage2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let C_core : ℝ := 3 * (4 + 64 * C_low + 4 * C_high)
  have hCcore_pos : 0 < C_core := by dsimp [C_core]; positivity
  let C₀ : ℝ := max (max (5 / Real.log 2) (9 / Real.log 3)) C_core
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hCcore_pos (le_max_right _ _)
  refine ⟨C₀, hC₀_pos, fun n hn => ?_⟩
  intro S σ f hf
  -- Handle `n = 2` (`S¹`) and `n = 3` (`S²`) unconditionally via `PointwiseComparison.lean`!
  rcases le_or_gt n 3 with hn_low | hn4
  · interval_cases n
    · -- `n = 2` (`S¹`):
      have h2 := circle_heat_maximal_weak_bound f hf
      have h5 : (5 : ℝ) ≤ C₀ * Real.log (2 : ℝ) := by
        have hge : 5 / Real.log 2 ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
        calc (5 : ℝ) = (5 / Real.log 2) * Real.log 2 := (div_mul_cancel₀ 5 hlog2_pos.ne').symm
          _ ≤ C₀ * Real.log 2 := mul_le_mul_of_nonneg_right hge hlog2_pos.le
      exact h2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h5) zero_le)
    · -- `n = 3` (`S²`):
      have h3 := sphere2_heat_maximal_weak_bound f hf
      have h9 : (9 : ℝ) ≤ C₀ * Real.log (3 : ℝ) := by
        have hge : 9 / Real.log 3 ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
        calc (9 : ℝ) = (9 / Real.log 3) * Real.log 3 := (div_mul_cancel₀ 9 hlog3_pos.ne').symm
          _ ≤ C₀ * Real.log 3 := mul_le_mul_of_nonneg_right hge hlog3_pos.le
      exact h3.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h9) zero_le)
  -- High dimensions `n = d + 1 ≥ 4` (`d ≥ 3`):
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 3 ≤ d := by omega
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let L_d : ℝ := Real.log (2 * rexp 1 * (d : ℝ))
  obtain ⟨hLd_ge1, hLd_le3⟩ := log_two_exp_mul_bounds hd
  have hLd_pos : 0 < L_d := lt_of_lt_of_le zero_lt_one hLd_ge1
  let m : ℝ := ∫ y, ‖f y‖ ∂σ
  have hm_nn : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hm_lint : ENNReal.ofReal m = ∫⁻ y, ‖f y‖ₑ ∂σ := by
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm hf.norm
    have h2 : (∫ y, ‖‖f y‖‖ ∂σ) = m :=
      integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (norm_nonneg _))
    rw [← h2, h1]
    exact lintegral_congr fun y => by rw [Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
  -- If `m = 0`, `f = 0` `σ`-a.e., so `sphericalHeatMaximal hn f ≡ 0`:
  rcases hm_nn.eq_or_lt with hm_zero | hm_pos
  · have hlint0 : (∫⁻ y, ‖f y‖ₑ ∂σ) = 0 := by rw [← hm_lint, ← hm_zero, ENNReal.ofReal_zero]
    have hf_ae0 : (fun y => ‖f y‖ₑ) =ᵐ[σ] 0 :=
      (lintegral_eq_zero_iff' hf.aestronglyMeasurable.eNorm).mp hlint0
    have hmax0 : ∀ x : S, sphericalHeatMaximal hn f x = 0 := by
      intro x
      refine nonpos_iff_eq_zero.mp ((sphericalHeatMaximal_le_abs hn f x).trans ?_)
      unfold sphericalHeatMaximalAbs
      apply iSup₂_le
      intro t _
      have hae_prod : (fun y => ENNReal.ofReal (SphereZonal.density hn t (x, y)) * ‖f y‖ₑ) =ᵐ[σ] 0 := by
        filter_upwards [hf_ae0] with y hy
        simp [hy]
      rw [lintegral_congr_ae hae_prod]
      simp
    unfold weakL1
    apply iSup₂_le
    intro α hα
    have hemp : {x : S | ENNReal.ofReal α < sphericalHeatMaximal hn f x} = ∅ := by
      ext x; simp [hmax0 x]
    simp [hemp]
  -- Now `0 < m`: bound every threshold `α > 0`:
  have htot_pos : 0 < σ.real univ := by
    change 0 < (ClosedCaps.sigma (d + 1)).real univ
    rw [sigma_eq_mu]
    exact SpherePoisson.area_pos hn
  have hCcore_le : C_core ≤ C₀ := le_max_right _ _
  have hlog_nn : 0 ≤ Real.log ((d + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ d + 1 by omega))
  unfold weakL1
  apply iSup₂_le
  intro α hα
  -- Split into Low-Threshold (`α ≤ 4 L_d m / σ(S^d)`) and High-Threshold (`4 L_d m / σ(S^d) < α`):
  rcases le_or_gt α (4 * L_d * m / σ.real univ) with hlow_α | hhigh_α
  · -- Low-Threshold Regime (eq. (3.3)):
    have hmul_α : α * σ.real univ ≤ 4 * L_d * m := (le_div_iff₀ htot_pos).mp hlow_α
    have hcoef_le : 4 * L_d ≤ C₀ * Real.log ((d + 1 : ℕ) : ℝ) := by
      calc 4 * L_d ≤ (4 + 64 * C_low + 4 * C_high) * L_d :=
            mul_le_mul_of_nonneg_right
              (by linarith [mul_pos (by norm_num : (0 : ℝ) < 64) hCl_pos,
                mul_pos (by norm_num : (0 : ℝ) < 4) hCh_pos]) hLd_pos.le
        _ ≤ (4 + 64 * C_low + 4 * C_high) * (3 * Real.log ((d + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hLd_le3 (by positivity)
        _ = C_core * Real.log ((d + 1 : ℕ) : ℝ) := by dsimp [C_core]; ring
        _ ≤ C₀ * Real.log ((d + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hCcore_le hlog_nn
    calc ENNReal.ofReal α * σ {x : S | ENNReal.ofReal α < sphericalHeatMaximal hn f x}
        ≤ ENNReal.ofReal α * σ univ :=
          mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
      _ = ENNReal.ofReal (α * σ.real univ) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top σ univ), ← ENNReal.ofReal_mul hα.le]
          rfl
      _ ≤ ENNReal.ofReal (4 * L_d * m) := ENNReal.ofReal_le_ofReal hmul_α
      _ = ENNReal.ofReal (4 * L_d) * ENNReal.ofReal m :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (C₀ * Real.log ((d + 1 : ℕ) : ℝ)) * ∫⁻ y, ‖f y‖ₑ ∂σ := by
          rw [hm_lint]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef_le) zero_le
  · -- High-Threshold Regime (§5.4): invoke `SphericalStage2Estimates` and synthesize dyadic shells!
    let κ : ℝ := α / (2 * L_d)
    have hκ_pos : 0 < κ := div_pos hα (by positivity)
    obtain ⟨Ω, Fhat, hΩ_meas, hFhat_meas, hΩ_vol, hdom, hhigh_mellin, hlow_mellin⟩ :=
      hEst d hd f hf hm_pos α hhigh_α
    let r_w (ξ : ℝ) : ℝ := 2 * π * |ξ| / √(1 + 4 * π ^ 2 * ξ ^ 2)
    have hr_cont : Continuous r_w := by
      dsimp [r_w]
      refine Continuous.div (continuous_const.mul continuous_abs) ?_
        (fun ξ => (Real.sqrt_pos.mpr (by positivity)).ne')
      exact Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_pow 2)))
    let T_Λ (x : S) : ℝ≥0∞ :=
      ∫⁻ ξ in {ξ : ℝ | |ξ| ≤ 2 * (d : ℝ)}, ENNReal.ofReal (r_w ξ) * ‖Fhat x ξ‖ₑ
    let Q_Λ (x : S) : ℝ≥0∞ :=
      ∫⁻ ξ in {ξ : ℝ | 2 * (d : ℝ) < |ξ|}, ‖Fhat x ξ‖ₑ
    have hT_meas : Measurable T_Λ := by
      have hm_prod : Measurable (Function.uncurry fun (x : S) (ξ : ℝ) =>
          ENNReal.ofReal (r_w ξ) * ‖Fhat x ξ‖ₑ) :=
        (hr_cont.measurable.ennreal_ofReal.comp measurable_snd).mul hFhat_meas.eNorm
      exact hm_prod.lintegral_prod_right
    have hQ_meas : Measurable Q_Λ :=
      (hFhat_meas.eNorm).lintegral_prod_right
    -- Dyadic shell count `K := ⌊log(2d) / log 2⌋₊ + 1`:
    let K : ℕ := ⌊Real.log (2 * (d : ℝ)) / Real.log 2⌋₊ + 1
    have hlog2d_nn : 0 ≤ Real.log (2 * (d : ℝ)) :=
      Real.log_nonneg (by linarith)
    have h2d_le_2K : 2 * (d : ℝ) ≤ (2 : ℝ) ^ K := by
      have hlt : Real.log (2 * (d : ℝ)) / Real.log 2 < (K : ℝ) := by
        dsimp [K]; exact_mod_cast Nat.lt_floor_add_one (Real.log (2 * (d : ℝ)) / Real.log 2)
      have hmul : Real.log (2 * (d : ℝ)) < Real.log ((2 : ℝ) ^ K) := by
        rw [Real.log_pow]
        exact (div_lt_iff₀ hlog2_pos).mp hlt
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hmul |>.le
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * L_d := by
      have hfl : (⌊Real.log (2 * (d : ℝ)) / Real.log 2⌋₊ : ℝ) ≤
          Real.log (2 * (d : ℝ)) / Real.log 2 :=
        Nat.floor_le (div_nonneg hlog2d_nn hlog2_pos.le)
      have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
        have he_lt4 : rexp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h1 : 1 < Real.log ((2 : ℝ) ^ 2) := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) he_lt4
        rw [Real.log_pow] at h1
        push_cast at h1
        linarith
      have hdiv_le : Real.log (2 * (d : ℝ)) / Real.log 2 ≤ 2 * Real.log (2 * (d : ℝ)) := by
        rw [div_eq_mul_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hlog2d_nn
        rw [inv_eq_one_div]
        exact (div_le_iff₀ hlog2_pos).mpr (by linarith)
      have hLd_split : L_d = Real.log (2 * (d : ℝ)) + 1 := by
        dsimp [L_d]
        rw [show 2 * rexp 1 * (d : ℝ) = (2 * (d : ℝ)) * rexp 1 by ring,
          Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      dsimp [K]
      push_cast
      linarith
    -- Define the `K + 1` dyadic shells `S_shell k`:
    let S_shell (k : ℕ) : Set ℝ :=
      if k = 0 then {ξ : ℝ | |ξ| ≤ 1}
      else {ξ : ℝ | (2 : ℝ) ^ (k - 1) < |ξ| ∧ |ξ| ≤ min ((2 : ℝ) ^ k) (2 * (d : ℝ))}
    have hS_meas : ∀ k : ℕ, MeasurableSet (S_shell k) := by
      intro k; dsimp [S_shell]
      split_ifs
      · exact isClosed_le continuous_abs continuous_const |>.measurableSet
      · exact (isOpen_lt continuous_const continuous_abs).measurableSet.inter
          (isClosed_le continuous_abs continuous_const).measurableSet
    let T_shell (k : ℕ) (x : S) : ℝ≥0∞ :=
      ∫⁻ ξ in S_shell k, ENNReal.ofReal (r_w ξ) * ‖Fhat x ξ‖ₑ
    have hT_shell_meas : ∀ k : ℕ, Measurable (T_shell k) := by
      intro k
      have hm_prod : Measurable (Function.uncurry fun (x : S) (ξ : ℝ) =>
          ENNReal.ofReal (r_w ξ) * ‖Fhat x ξ‖ₑ) :=
        (hr_cont.measurable.ennreal_ofReal.comp measurable_snd).mul hFhat_meas.eNorm
      exact hm_prod.lintegral_prod_right
    -- Pointwise subadditivity `T_Λ x ≤ ∑ k ∈ Finset.range (K + 1), T_shell k x`:
    have hT_le_sum : ∀ x : S, T_Λ x ≤ ∑ k ∈ Finset.range (K + 1), T_shell k x := by
      intro x
      have hcov : {ξ : ℝ | |ξ| ≤ 2 * (d : ℝ)} ⊆ ⋃ k ∈ Finset.range (K + 1), S_shell k := by
        intro ξ hξ
        rcases dyadic_freq_cover K h2d_le_2K hξ with h0 | hk
        · refine mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          simpa [S_shell] using h0
        · simp only [mem_iUnion, Finset.mem_Icc] at hk
          obtain ⟨k, ⟨hk1, hkK⟩, hmem⟩ := hk
          refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
          have hkne : k ≠ 0 := by omega
          simpa [S_shell, hkne] using hmem
      calc T_Λ x
          ≤ ∫⁻ ξ in ⋃ k ∈ Finset.range (K + 1), S_shell k,
              ENNReal.ofReal (r_w ξ) * ‖Fhat x ξ‖ₑ := lintegral_mono_set hcov
        _ ≤ ∑ k ∈ Finset.range (K + 1), T_shell k x :=
            setLIntegral_biUnion_finset_le _ _ _
    -- Bound `∫⁻ x in Ωᶜ, (T_shell k x) ^ 2 ∂σ ≤ ENNReal.ofReal (2 * C_low * κ * m)` for every `k`:
    have hrad_pos : ∀ ξ : ℝ, 0 < 1 + 4 * π ^ 2 * ξ ^ 2 := fun ξ =>
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (sq_nonneg ξ))
    have hrad_ge1 : ∀ ξ : ℝ, 1 ≤ 1 + 4 * π ^ 2 * ξ ^ 2 := fun ξ => by
      linarith [mul_nonneg (show (0 : ℝ) ≤ 4 * π ^ 2 by positivity) (sq_nonneg ξ)]
    have hshell_sq : ∀ k ∈ Finset.range (K + 1),
        (∫⁻ x in Ωᶜ, (T_shell k x) ^ 2 ∂σ) ≤ ENNReal.ofReal (2 * C_low * κ * m) := by
      intro k _
      by_cases hk0 : k = 0
      · -- Base shell `k = 0`: `S_shell 0 = [-1, 1]`:
        subst hk0
        have hS0_eq : S_shell 0 = Icc (-1 : ℝ) 1 := by
          ext ξ; simp [S_shell, abs_le]
        have hpt_cs : ∀ x : S,
            (T_shell 0 x) ^ 2 ≤
              ENNReal.ofReal 2 *
                ∫⁻ ξ in {ξ : ℝ | |ξ| ≤ 1},
                  ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2 := by
          intro x
          have hfx_meas : Measurable (fun ξ => Fhat x ξ) :=
            hFhat_meas.comp (measurable_const.prodMk measurable_id)
          let u (ξ : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((√(1 + 4 * π ^ 2 * ξ ^ 2))⁻¹)
          let v (ξ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * π * |ξ|) * ‖Fhat x ξ‖ₑ
          have huv_eq : ∀ ξ, ENNReal.ofReal (r_w ξ) * ‖Fhat x ξ‖ₑ = u ξ * v ξ := by
            intro ξ
            dsimp [r_w, u, v]
            rw [div_eq_mul_inv, mul_comm (2 * π * |ξ|),
              ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
          have hu_meas : Measurable u := by
            dsimp [u]
            exact (Real.continuous_sqrt.comp
              (continuous_const.add (continuous_const.mul (continuous_pow 2)))).inv₀
              (fun ξ => (Real.sqrt_pos.mpr (hrad_pos ξ)).ne') |>.measurable.ennreal_ofReal
          have hv_meas : Measurable v :=
            ((continuous_const.mul continuous_abs).measurable.ennreal_ofReal).mul hfx_meas.eNorm
          have hu_int_le : (∫⁻ ξ in S_shell 0, u ξ ^ 2) ≤ ENNReal.ofReal 2 := by
            have hu_le1 : ∀ ξ : ℝ, u ξ ^ 2 ≤ 1 := by
              intro ξ
              dsimp [u]
              rw [← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
                Real.sq_sqrt (hrad_pos ξ).le, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (hrad_ge1 ξ))
            calc (∫⁻ ξ in S_shell 0, u ξ ^ 2)
                ≤ ∫⁻ _ in S_shell 0, (1 : ℝ≥0∞) := lintegral_mono hu_le1
              _ = volume (Icc (-1 : ℝ) 1) := by rw [setLIntegral_one, hS0_eq]
              _ = ENNReal.ofReal 2 := by rw [Real.volume_Icc]; norm_num
          have hv_sq_eq : ∀ ξ : ℝ, v ξ ^ 2 =
              ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2 := by
            intro ξ
            dsimp [v]
            rw [mul_pow, ← ENNReal.ofReal_pow (mul_nonneg (by positivity) (abs_nonneg ξ))]
            congr 2
            rw [mul_pow, sq_abs, ← mul_pow]
          calc (T_shell 0 x) ^ 2
              = (∫⁻ ξ in S_shell 0, u ξ * v ξ) ^ 2 := by simp_rw [T_shell, huv_eq]
            _ ≤ (∫⁻ ξ in S_shell 0, u ξ ^ 2) * (∫⁻ ξ in S_shell 0, v ξ ^ 2) :=
                ennreal_lintegral_mul_sq_le _ hu_meas.aemeasurable hv_meas.aemeasurable
            _ ≤ ENNReal.ofReal 2 *
                  ∫⁻ ξ in {ξ : ℝ | |ξ| ≤ 1},
                    ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2 := by
                simp_rw [hv_sq_eq]
                have hset : S_shell 0 = {ξ : ℝ | |ξ| ≤ 1} := by simp [S_shell]
                rw [hset] at hu_int_le ⊢
                exact mul_le_mul_of_nonneg_right hu_int_le zero_le
        have hlow1 := hlow_mellin 1 le_rfl
        have hm_prod_sq : Measurable (Function.uncurry fun (x : S) (ξ : ℝ) =>
            ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2) :=
          (((continuous_const.mul continuous_id).pow 2).measurable.ennreal_ofReal.comp
            measurable_snd).mul (hFhat_meas.eNorm.pow_const 2)
        calc (∫⁻ x in Ωᶜ, (T_shell 0 x) ^ 2 ∂σ)
            ≤ ∫⁻ x in Ωᶜ, ENNReal.ofReal 2 *
                (∫⁻ ξ in {ξ : ℝ | |ξ| ≤ 1},
                  ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2) ∂σ :=
              lintegral_mono hpt_cs
          _ = ENNReal.ofReal 2 *
                ∫⁻ x in Ωᶜ, (∫⁻ ξ in {ξ : ℝ | |ξ| ≤ 1},
                  ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2) ∂σ :=
              lintegral_const_mul _ hm_prod_sq.lintegral_prod_right
          _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (C_low * 1 * κ * m) :=
              mul_le_mul_of_nonneg_left hlow1 zero_le
          _ = ENNReal.ofReal (2 * C_low * κ * m) := by
              rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
      · -- Dyadic shell `1 ≤ k ≤ K`:
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        let B_k : ℝ := min ((2 : ℝ) ^ k) (2 * (d : ℝ))
        have hBk_ge1 : 1 ≤ B_k := le_min (one_le_pow₀ (by norm_num)) (by linarith)
        have hBk_le_2k : B_k ≤ (2 : ℝ) ^ k := min_le_left _ _
        have hSk_sub_Bk : S_shell k ⊆ {ξ : ℝ | |ξ| ≤ B_k} := by
          intro ξ hξ; simp only [S_shell, hk0, ↓reduceIte, mem_ofPred_eq] at hξ
          exact hξ.2
        have hSk_sub_Icc : S_shell k ⊆ Icc (-((2 : ℝ) ^ k)) ((2 : ℝ) ^ k) := by
          intro ξ hξ
          have h := (hSk_sub_Bk hξ).trans hBk_le_2k
          exact abs_le.mp h
        have hpt_cs : ∀ x : S,
            (T_shell k x) ^ 2 ≤
              ENNReal.ofReal (2 / (π ^ 2 * (2 : ℝ) ^ k)) *
                ∫⁻ ξ in {ξ : ℝ | |ξ| ≤ B_k},
                  ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2 := by
          intro x
          have hfx_meas : Measurable (fun ξ => Fhat x ξ) :=
            hFhat_meas.comp (measurable_const.prodMk measurable_id)
          let u (ξ : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((√(1 + 4 * π ^ 2 * ξ ^ 2))⁻¹)
          let v (ξ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * π * |ξ|) * ‖Fhat x ξ‖ₑ
          have huv_eq : ∀ ξ, ENNReal.ofReal (r_w ξ) * ‖Fhat x ξ‖ₑ = u ξ * v ξ := by
            intro ξ
            dsimp [r_w, u, v]
            rw [div_eq_mul_inv, mul_comm (2 * π * |ξ|),
              ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
          have hu_meas : Measurable u := by
            dsimp [u]
            exact (Real.continuous_sqrt.comp
              (continuous_const.add (continuous_const.mul (continuous_pow 2)))).inv₀
              (fun ξ => (Real.sqrt_pos.mpr (hrad_pos ξ)).ne') |>.measurable.ennreal_ofReal
          have hv_meas : Measurable v :=
            ((continuous_const.mul continuous_abs).measurable.ennreal_ofReal).mul hfx_meas.eNorm
          have hu_int_le : (∫⁻ ξ in S_shell k, u ξ ^ 2) ≤
              ENNReal.ofReal (2 / (π ^ 2 * (2 : ℝ) ^ k)) := by
            have hu_on_Sk : ∀ ξ ∈ S_shell k,
                u ξ ^ 2 ≤ ENNReal.ofReal ((π ^ 2 * (2 : ℝ) ^ (2 * k))⁻¹) := by
              intro ξ hξ
              simp only [S_shell, hk0, ↓reduceIte, mem_ofPred_eq] at hξ
              dsimp [u]
              rw [← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
                Real.sq_sqrt (hrad_pos ξ).le]
              apply ENNReal.ofReal_le_ofReal
              apply inv_anti₀ (by positivity)
              have hpow_sq : (4 : ℝ) * π ^ 2 * ((2 : ℝ) ^ (k - 1)) ^ 2 =
                  π ^ 2 * (2 : ℝ) ^ (2 * k) := by
                have h2k : (4 : ℝ) * ((2 : ℝ) ^ (k - 1)) ^ 2 = (2 : ℝ) ^ (2 * k) := by
                  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]
                  congr 1; omega
                linear_combination π ^ 2 * h2k
              have hξ_sq : ((2 : ℝ) ^ (k - 1)) ^ 2 ≤ ξ ^ 2 := by
                rw [← sq_abs ξ]
                exact pow_le_pow_left₀ (by positivity) hξ.1.le 2
              calc π ^ 2 * (2 : ℝ) ^ (2 * k)
                  = 4 * π ^ 2 * ((2 : ℝ) ^ (k - 1)) ^ 2 := hpow_sq.symm
                _ ≤ 4 * π ^ 2 * ξ ^ 2 := mul_le_mul_of_nonneg_left hξ_sq (by positivity)
                _ ≤ 1 + 4 * π ^ 2 * ξ ^ 2 := by linarith
            calc (∫⁻ ξ in S_shell k, u ξ ^ 2)
                ≤ ∫⁻ _ in S_shell k, ENNReal.ofReal ((π ^ 2 * (2 : ℝ) ^ (2 * k))⁻¹) :=
                  setLIntegral_mono' (hS_meas k) hu_on_Sk
              _ = ENNReal.ofReal ((π ^ 2 * (2 : ℝ) ^ (2 * k))⁻¹) * volume (S_shell k) := by
                  rw [setLIntegral_const]
              _ ≤ ENNReal.ofReal ((π ^ 2 * (2 : ℝ) ^ (2 * k))⁻¹) *
                    volume (Icc (-((2 : ℝ) ^ k)) ((2 : ℝ) ^ k)) :=
                  mul_le_mul_of_nonneg_left (measure_mono hSk_sub_Icc) zero_le
              _ = ENNReal.ofReal (2 / (π ^ 2 * (2 : ℝ) ^ k)) := by
                  rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [show (2 : ℝ) ^ k - -((2 : ℝ) ^ k) = 2 * (2 : ℝ) ^ k by ring,
                    show 2 * k = k + k by omega, pow_add]
                  have hp2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
                  field_simp [pi_pos.ne', hp2_ne]
          have hv_sq_eq : ∀ ξ : ℝ, v ξ ^ 2 =
              ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2 := by
            intro ξ
            dsimp [v]
            rw [mul_pow, ← ENNReal.ofReal_pow (mul_nonneg (by positivity) (abs_nonneg ξ))]
            congr 2
            rw [mul_pow, sq_abs, ← mul_pow]
          calc (T_shell k x) ^ 2
              = (∫⁻ ξ in S_shell k, u ξ * v ξ) ^ 2 := by simp_rw [T_shell, huv_eq]
            _ ≤ (∫⁻ ξ in S_shell k, u ξ ^ 2) * (∫⁻ ξ in S_shell k, v ξ ^ 2) :=
                ennreal_lintegral_mul_sq_le _ hu_meas.aemeasurable hv_meas.aemeasurable
            _ ≤ ENNReal.ofReal (2 / (π ^ 2 * (2 : ℝ) ^ k)) *
                  ∫⁻ ξ in {ξ : ℝ | |ξ| ≤ B_k},
                    ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2 := by
                simp_rw [hv_sq_eq]
                exact mul_le_mul hu_int_le (lintegral_mono_set hSk_sub_Bk) zero_le zero_le
        have hlow_Bk := hlow_mellin B_k hBk_ge1
        have hm_prod_sq : Measurable (Function.uncurry fun (x : S) (ξ : ℝ) =>
            ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2) :=
          (((continuous_const.mul continuous_id).pow 2).measurable.ennreal_ofReal.comp
            measurable_snd).mul (hFhat_meas.eNorm.pow_const 2)
        have hconst_le : (2 / (π ^ 2 * (2 : ℝ) ^ k)) * (C_low * B_k * κ * m) ≤
            2 * C_low * κ * m := by
          have hp2_pos : 0 < (2 : ℝ) ^ k := by positivity
          have hpi_sq_ge1 : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
          have hratio : (2 / (π ^ 2 * (2 : ℝ) ^ k)) * B_k ≤ 2 := by
            calc (2 / (π ^ 2 * (2 : ℝ) ^ k)) * B_k
                ≤ (2 / ((2 : ℝ) ^ k)) * (2 : ℝ) ^ k := by
                  refine mul_le_mul ?_ hBk_le_2k (by linarith [hBk_ge1]) (by positivity)
                  exact div_le_div_of_nonneg_left zero_le_two hp2_pos
                    (le_mul_of_one_le_left hp2_pos.le hpi_sq_ge1)
              _ = 2 := by field_simp [hp2_pos.ne']
          calc (2 / (π ^ 2 * (2 : ℝ) ^ k)) * (C_low * B_k * κ * m)
              = ((2 / (π ^ 2 * (2 : ℝ) ^ k)) * B_k) * (C_low * κ * m) := by ring
            _ ≤ 2 * (C_low * κ * m) :=
                mul_le_mul_of_nonneg_right hratio (by positivity)
            _ = 2 * C_low * κ * m := by ring
        calc (∫⁻ x in Ωᶜ, (T_shell k x) ^ 2 ∂σ)
            ≤ ∫⁻ x in Ωᶜ, ENNReal.ofReal (2 / (π ^ 2 * (2 : ℝ) ^ k)) *
                (∫⁻ ξ in {ξ : ℝ | |ξ| ≤ B_k},
                  ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2) ∂σ :=
              lintegral_mono hpt_cs
          _ = ENNReal.ofReal (2 / (π ^ 2 * (2 : ℝ) ^ k)) *
                ∫⁻ x in Ωᶜ, (∫⁻ ξ in {ξ : ℝ | |ξ| ≤ B_k},
                  ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2) ∂σ :=
              lintegral_const_mul _ hm_prod_sq.lintegral_prod_right
          _ ≤ ENNReal.ofReal (2 / (π ^ 2 * (2 : ℝ) ^ k)) *
                ENNReal.ofReal (C_low * B_k * κ * m) :=
              mul_le_mul_of_nonneg_left hlow_Bk zero_le
          _ = ENNReal.ofReal ((2 / (π ^ 2 * (2 : ℝ) ^ k)) * (C_low * B_k * κ * m)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (2 * C_low * κ * m) := ENNReal.ofReal_le_ofReal hconst_le
    -- Combine the `K + 1` shells via `ennreal_sq_sum_le_card_mul_sum_sq` (eq. (5.7)):
    have hT_Λ_sq : (∫⁻ x in Ωᶜ, (T_Λ x) ^ 2 ∂σ) ≤
        ENNReal.ofReal (8 * C_low * L_d ^ 2 * κ * m) := by
      have hpt_sum : ∀ x : S,
          (T_Λ x) ^ 2 ≤ ((K + 1 : ℕ) : ℝ≥0∞) * ∑ k ∈ Finset.range (K + 1), (T_shell k x) ^ 2 :=
        fun x => (pow_le_pow_left' (hT_le_sum x) 2).trans
          (by simpa [Finset.card_range] using
            ennreal_sq_sum_le_card_mul_sum_sq (Finset.range (K + 1)) fun k => T_shell k x)
      have hsum_meas : Measurable (fun x : S => ∑ k ∈ Finset.range (K + 1), (T_shell k x) ^ 2) :=
        Finset.measurable_sum _ fun k _ => (hT_shell_meas k).pow_const 2
      have hK_sq : (((K + 1 : ℕ) : ℝ)) ^ 2 * (2 * C_low * κ * m) ≤
          8 * C_low * L_d ^ 2 * κ * m := by
        have hsq : (((K + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * L_d) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hK1_le 2
        calc (((K + 1 : ℕ) : ℝ)) ^ 2 * (2 * C_low * κ * m)
            ≤ (2 * L_d) ^ 2 * (2 * C_low * κ * m) :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = 8 * C_low * L_d ^ 2 * κ * m := by ring
      calc (∫⁻ x in Ωᶜ, (T_Λ x) ^ 2 ∂σ)
          ≤ ∫⁻ x in Ωᶜ, ((K + 1 : ℕ) : ℝ≥0∞) *
              (∑ k ∈ Finset.range (K + 1), (T_shell k x) ^ 2) ∂σ := lintegral_mono hpt_sum
        _ = ((K + 1 : ℕ) : ℝ≥0∞) *
              ∫⁻ x in Ωᶜ, (∑ k ∈ Finset.range (K + 1), (T_shell k x) ^ 2) ∂σ :=
            lintegral_const_mul _ hsum_meas
        _ = ((K + 1 : ℕ) : ℝ≥0∞) *
              ∑ k ∈ Finset.range (K + 1), ∫⁻ x in Ωᶜ, (T_shell k x) ^ 2 ∂σ := by
            rw [lintegral_finset_sum_eq _ fun k _ => (hT_shell_meas k).pow_const 2]
        _ ≤ ((K + 1 : ℕ) : ℝ≥0∞) *
              ∑ _ ∈ Finset.range (K + 1), ENNReal.ofReal (2 * C_low * κ * m) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshell_sq) zero_le
        _ = ENNReal.ofReal ((((K + 1 : ℕ) : ℝ)) ^ 2 * (2 * C_low * κ * m)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul (by positivity), sq]
        _ ≤ ENNReal.ofReal (8 * C_low * L_d ^ 2 * κ * m) := ENNReal.ofReal_le_ofReal hK_sq
    -- Level-set decomposition and Chebyshev / Markov estimates:
    let E_T : Set S := Ωᶜ ∩ {x | ENNReal.ofReal (α / 4) ≤ T_Λ x}
    let E_Q : Set S := Ωᶜ ∩ {x | ENNReal.ofReal (α / 4) ≤ Q_Λ x}
    have hlevel_sub : {x : S | ENNReal.ofReal α < sphericalHeatMaximal hn f x} ⊆
        Ω ∪ E_T ∪ E_Q := by
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl (Or.inl hxΩ)
      · have hsum_ge : ENNReal.ofReal (α / 2) ≤ T_Λ x + Q_Λ x := hdom x hxΩ hx
        by_cases hT_ge : ENNReal.ofReal (α / 4) ≤ T_Λ x
        · exact Or.inl (Or.inr ⟨hxΩ, hT_ge⟩)
        · refine Or.inr ⟨hxΩ, ?_⟩
          change ENNReal.ofReal (α / 4) ≤ Q_Λ x
          by_contra! hQ_lt
          have hT_lt : T_Λ x < ENNReal.ofReal (α / 4) := lt_of_not_ge hT_ge
          have hadd_lt : T_Λ x + Q_Λ x < ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 4) :=
            ENNReal.add_lt_add hT_lt hQ_lt
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            show α / 4 + α / 4 = α / 2 by ring] at hadd_lt
          exact (not_lt_of_ge hsum_ge) hadd_lt
    -- Bound 1 (`Ω`):
    have hb_Ω : ENNReal.ofReal α * σ Ω ≤ ENNReal.ofReal (2 * L_d * m) := by
      calc ENNReal.ofReal α * σ Ω
          ≤ ENNReal.ofReal α * ENNReal.ofReal (m / κ) :=
            mul_le_mul_of_nonneg_left hΩ_vol zero_le
        _ = ENNReal.ofReal (2 * L_d * m) := by
            rw [← ENNReal.ofReal_mul hα.le]
            congr 1
            dsimp [κ]
            field_simp [hα.ne', hLd_pos.ne']
    -- Bound 2 (`E_T` via Chebyshev on `σ.restrict Ωᶜ`):
    have hb_ET : ENNReal.ofReal α * σ E_T ≤ ENNReal.ofReal (64 * C_low * L_d * m) := by
      have hET_eq : σ E_T =
          (σ.restrict Ωᶜ) {x | ENNReal.ofReal ((α / 4) ^ 2) ≤ (T_Λ x) ^ 2} := by
        rw [Measure.restrict_apply
          (measurableSet_le measurable_const (hT_meas.pow_const 2)), Set.inter_comm]
        dsimp [E_T]
        congr 1
        ext x
        simp only [mem_inter_iff]
        refine and_congr_right fun _ => ?_
        change ENNReal.ofReal (α / 4) ≤ T_Λ x ↔ ENNReal.ofReal ((α / 4) ^ 2) ≤ (T_Λ x) ^ 2
        rw [ENNReal.ofReal_pow (by positivity)]
        refine ⟨fun h => pow_le_pow_left' h 2, fun h => ?_⟩
        by_contra! hlt
        have hsq_lt : (T_Λ x) ^ 2 < (ENNReal.ofReal (α / 4)) ^ 2 := by
          rw [sq, sq]
          exact ENNReal.mul_lt_mul hlt hlt
        exact (not_lt_of_ge h) hsq_lt
      have hmarkov := mul_meas_ge_le_lintegral (μ := σ.restrict Ωᶜ)
        (hT_meas.pow_const 2) (ENNReal.ofReal ((α / 4) ^ 2))
      have ha4_sq_pos : 0 < (α / 4) ^ 2 := by positivity
      have h16 : ENNReal.ofReal α =
          ENNReal.ofReal (16 / α) * ENNReal.ofReal ((α / 4) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hα.ne']; ring
      rw [hET_eq, h16, mul_assoc]
      calc ENNReal.ofReal (16 / α) *
              (ENNReal.ofReal ((α / 4) ^ 2) *
                (σ.restrict Ωᶜ) {x | ENNReal.ofReal ((α / 4) ^ 2) ≤ (T_Λ x) ^ 2})
          ≤ ENNReal.ofReal (16 / α) * ∫⁻ x in Ωᶜ, (T_Λ x) ^ 2 ∂σ :=
            mul_le_mul_of_nonneg_left hmarkov zero_le
        _ ≤ ENNReal.ofReal (16 / α) * ENNReal.ofReal (8 * C_low * L_d ^ 2 * κ * m) :=
            mul_le_mul_of_nonneg_left hT_Λ_sq zero_le
        _ = ENNReal.ofReal (64 * C_low * L_d * m) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [κ]
            field_simp [hα.ne', hLd_pos.ne']; ring
    -- Bound 3 (`E_Q` via Markov on `σ.restrict Ωᶜ`):
    have hb_EQ : ENNReal.ofReal α * σ E_Q ≤ ENNReal.ofReal (4 * C_high * L_d * m) := by
      have hEQ_eq : σ E_Q =
          (σ.restrict Ωᶜ) {x | ENNReal.ofReal (α / 4) ≤ Q_Λ x} := by
        rw [Measure.restrict_apply (measurableSet_le measurable_const hQ_meas), Set.inter_comm]
      have hmarkov := mul_meas_ge_le_lintegral (μ := σ.restrict Ωᶜ)
        hQ_meas (ENNReal.ofReal (α / 4))
      have h4 : ENNReal.ofReal α = ENNReal.ofReal 4 * ENNReal.ofReal (α / 4) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      rw [hEQ_eq, h4, mul_assoc]
      calc ENNReal.ofReal 4 *
              (ENNReal.ofReal (α / 4) *
                (σ.restrict Ωᶜ) {x | ENNReal.ofReal (α / 4) ≤ Q_Λ x})
          ≤ ENNReal.ofReal 4 * ∫⁻ x in Ωᶜ, Q_Λ x ∂σ :=
            mul_le_mul_of_nonneg_left hmarkov zero_le
        _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (C_high * m) :=
            mul_le_mul_of_nonneg_left hhigh_mellin zero_le
        _ = ENNReal.ofReal (4 * C_high * m) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        _ ≤ ENNReal.ofReal (4 * C_high * L_d * m) := by
            apply ENNReal.ofReal_le_ofReal
            nlinarith [mul_nonneg hCh_pos.le hm_pos.le, hLd_ge1]
    -- Sum the three pieces and convert `L_d ≤ 3 log(d + 1)`:
    have hmeas_union : σ {x : S | ENNReal.ofReal α < sphericalHeatMaximal hn f x} ≤
        σ Ω + σ E_T + σ E_Q :=
      (measure_mono hlevel_sub).trans
        ((measure_union_le (Ω ∪ E_T) E_Q).trans
          (add_le_add (measure_union_le Ω E_T) le_rfl))
    have hsum_3 : 2 * L_d * m + 64 * C_low * L_d * m + 4 * C_high * L_d * m ≤
        (C₀ * Real.log ((d + 1 : ℕ) : ℝ)) * m := by
      have h1 : (2 + 64 * C_low + 4 * C_high) * L_d ≤ C₀ * Real.log ((d + 1 : ℕ) : ℝ) := by
        calc (2 + 64 * C_low + 4 * C_high) * L_d
            ≤ (4 + 64 * C_low + 4 * C_high) * L_d :=
              mul_le_mul_of_nonneg_right (by linarith) hLd_pos.le
          _ ≤ (4 + 64 * C_low + 4 * C_high) * (3 * Real.log ((d + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hLd_le3 (by positivity)
          _ = C_core * Real.log ((d + 1 : ℕ) : ℝ) := by dsimp [C_core]; ring
          _ ≤ C₀ * Real.log ((d + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hCcore_le hlog_nn
      calc 2 * L_d * m + 64 * C_low * L_d * m + 4 * C_high * L_d * m
          = ((2 + 64 * C_low + 4 * C_high) * L_d) * m := by ring
        _ ≤ (C₀ * Real.log ((d + 1 : ℕ) : ℝ)) * m :=
            mul_le_mul_of_nonneg_right h1 hm_pos.le
    calc ENNReal.ofReal α * σ {x : S | ENNReal.ofReal α < sphericalHeatMaximal hn f x}
        ≤ ENNReal.ofReal α * (σ Ω + σ E_T + σ E_Q) :=
          mul_le_mul_of_nonneg_left hmeas_union zero_le
      _ = ENNReal.ofReal α * σ Ω + ENNReal.ofReal α * σ E_T + ENNReal.ofReal α * σ E_Q := by
          rw [mul_add, mul_add]
      _ ≤ ENNReal.ofReal (2 * L_d * m) + ENNReal.ofReal (64 * C_low * L_d * m) +
            ENNReal.ofReal (4 * C_high * L_d * m) :=
          add_le_add (add_le_add hb_Ω hb_ET) hb_EQ
      _ = ENNReal.ofReal (2 * L_d * m + 64 * C_low * L_d * m + 4 * C_high * L_d * m) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((C₀ * Real.log ((d + 1 : ℕ) : ℝ)) * m) :=
          ENNReal.ofReal_le_ofReal hsum_3
      _ = ENNReal.ofReal (C₀ * Real.log ((d + 1 : ℕ) : ℝ)) * ∫⁻ y, ‖f y‖ₑ ∂σ := by
          rw [ENNReal.ofReal_mul (mul_nonneg hC₀_pos.le hlog_nn), hm_lint]

/-- **Conditional Synthesis of Theorem 1 :**
Combining `sphericalHeatMaximalWeakBound_of_stage2` with the unconditional Corollary 4 transfer
(`sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound`) yields `SphericalCapMaximalImproved`
across all ambient dimensions `n ≥ 2`. -/
theorem sphericalCapMaximalImproved_of_stage2 (hStage2 : SphericalStage2Estimates) :
    SphericalCapMaximalImproved :=
  sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound
    (sphericalHeatMaximalWeakBound_of_stage2 hStage2)

end SphericalMaximal
