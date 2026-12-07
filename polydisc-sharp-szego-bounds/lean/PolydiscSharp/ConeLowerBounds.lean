import PolydiscSharp.CornerDensity
import SharpLp
import SharpOperator
import SharpOrlicz
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# All-Dimension Cone `L^1`, `L^p`, Strong-`L^1`, and Weak-`L^1` Lower Bounds on `∂𝔻^n`

For every dimension `n ≥ 2`, combining `SchwingerKernel` (`Lemma 1.4`) and `CornerDensity`
(`P_s f_w = k_w`) yields unconditionally in Lean 4:
1. Cone `L^1(∂𝔻^n)` lower bound `‖P_s f_w‖_{L^1} ≥ (γ_n / (2 n)) (log(1 / (1 - r)))^n` (`eq. (1.19)`);
2. Matching `L^p(∂𝔻^n)` lower bound `‖P_s‖_{L^p → L^p} ≥ c_n / (p - 1)^n` across ALL `1 < p ≤ 2`
   (plus global extension of `BidiscSharp` `1 / (18432 e^3 (p - 1)^2)` to ALL `1 < p ≤ 2`);
3. Strong-`L^1` optimality at exponent `n`: unboundedness of `P_s` on `L ψ(L) → L^1(∂𝔻^n)` for every
   non-decreasing `ψ(t) = o((log⁺ t)^n)` and on `L(log⁺ L)^β(∂𝔻^n) → L^1(∂𝔻^n)` (`0 ≤ β < n`),
   in both modular and Luxemburg norm forms (`Theorem 1.1(3a)`);
4. Quantitative weak-`L^1` box-simplex lower bound `λ σ({‖P_s f_w‖ > λ}) ≥ c'_n L^{n-1}` (`eq. (1.23)`)
   proving unboundedness of `P_s` from `L(log⁺ L)^β(∂𝔻^n)` into `L^{1, ∞}(∂𝔻^n)` for all
   `0 ≤ β < n - 1`, and failure of weak-type `(1, 1)` at `β = 0` (`Theorem 1.1(3b)`).
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal Interval BigOperators

namespace PolydiscSharp
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection

/-! ## 1. Reusable 2D Disc-Sector Integrals (`1 / s^2` and `1`) -/

/-- Truncated sector indicator with weight `1 / (1 - Re ζ)^2` on `𝔻`. -/
def coneDiscFn (a b : ℝ) (ζ : ℂ) : ℝ :=
  if a ≤ 1 - ζ.re ∧ 1 - ζ.re ≤ b ∧ |ζ.im| ≤ 1 - ζ.re then 1 / (1 - ζ.re) ^ 2 else 0

/-- Truncated sector indicator with weight `1` on `𝔻`. -/
def fiberAreaFn (a b : ℝ) (ζ : ℂ) : ℝ :=
  if a ≤ 1 - ζ.re ∧ 1 - ζ.re ≤ b ∧ |ζ.im| ≤ 1 - ζ.re then 1 else 0

private theorem sector_mem_ball {ζ : ℂ} {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1 / 2)
    (h1 : a ≤ 1 - ζ.re) (h2 : 1 - ζ.re ≤ b) (h3 : |ζ.im| ≤ 1 - ζ.re) :
    ζ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have hs0 : 0 < 1 - ζ.re := lt_of_lt_of_le ha h1
  have hv2 : ζ.im ^ 2 ≤ (1 - ζ.re) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hs0])
  have hsq : ‖ζ‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg ζ]

private theorem measurableSet_sectorPair (a b : ℝ) :
    MeasurableSet {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1} := by
  have c1 : Continuous (fun q : ℝ × ℝ => 1 - q.1) := by fun_prop
  have c2 : Continuous (fun q : ℝ × ℝ => |q.2|) := by fun_prop
  exact ((isClosed_le continuous_const c1).inter
    ((isClosed_le c1 continuous_const).inter (isClosed_le c2 c1))).measurableSet

theorem measurable_coneDiscFn (a b : ℝ) : Measurable (coneDiscFn a b) := by
  have heq : coneDiscFn a b =
      (Complex.measurableEquivRealProd ⁻¹'
        {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1}).indicator
        (fun ζ : ℂ => 1 / (1 - ζ.re) ^ 2) := by
    funext ζ
    unfold coneDiscFn
    by_cases h : a ≤ 1 - ζ.re ∧ 1 - ζ.re ≤ b ∧ |ζ.im| ≤ 1 - ζ.re
    · have hm : ζ ∈ Complex.measurableEquivRealProd ⁻¹'
          {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1} := h
      rw [if_pos h, Set.indicator_of_mem hm]
    · have hm : ζ ∉ Complex.measurableEquivRealProd ⁻¹'
          {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1} := h
      rw [if_neg h, Set.indicator_of_notMem hm]
  rw [heq]
  exact Measurable.indicator (by fun_prop)
    (Complex.measurableEquivRealProd.measurable (measurableSet_sectorPair a b))

theorem measurable_fiberAreaFn (a b : ℝ) : Measurable (fiberAreaFn a b) := by
  have heq : fiberAreaFn a b =
      (Complex.measurableEquivRealProd ⁻¹'
        {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1}).indicator
        (fun _ : ℂ => (1 : ℝ)) := by
    funext ζ
    unfold fiberAreaFn
    by_cases h : a ≤ 1 - ζ.re ∧ 1 - ζ.re ≤ b ∧ |ζ.im| ≤ 1 - ζ.re
    · have hm : ζ ∈ Complex.measurableEquivRealProd ⁻¹'
          {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1} := h
      rw [if_pos h, Set.indicator_of_mem hm]
    · have hm : ζ ∉ Complex.measurableEquivRealProd ⁻¹'
          {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1} := h
      rw [if_neg h, Set.indicator_of_notMem hm]
  rw [heq]
  exact Measurable.indicator measurable_const
    (Complex.measurableEquivRealProd.measurable (measurableSet_sectorPair a b))

theorem coneDiscFn_bounds {a b : ℝ} (ha : 0 < a) (ζ : ℂ) :
    0 ≤ coneDiscFn a b ζ ∧ coneDiscFn a b ζ ≤ 1 / a ^ 2 := by
  unfold coneDiscFn
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    exact one_div_le_one_div_of_le (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le h.1 2)
  · exact ⟨le_rfl, by positivity⟩

theorem fiberAreaFn_bounds (a b : ℝ) (ζ : ℂ) :
    0 ≤ fiberAreaFn a b ζ ∧ fiberAreaFn a b ζ ≤ 1 := by
  unfold fiberAreaFn
  split_ifs <;> exact ⟨by norm_num, by norm_num⟩

theorem integrable_coneDiscFn {a b : ℝ} (ha : 0 < a) :
    Integrable (coneDiscFn a b) PolydiscMoments.disk :=
  MemLp.integrable (q := 1) le_rfl (MemLp.of_bound (measurable_coneDiscFn a b).aestronglyMeasurable
    (1 / a ^ 2) (Eventually.of_forall (fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (coneDiscFn_bounds ha ζ).1]
      exact (coneDiscFn_bounds ha ζ).2)))

theorem integrable_fiberAreaFn (a b : ℝ) :
    Integrable (fiberAreaFn a b) PolydiscMoments.disk :=
  MemLp.integrable (q := 1) le_rfl (MemLp.of_bound (measurable_fiberAreaFn a b).aestronglyMeasurable
    1 (Eventually.of_forall (fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fiberAreaFn_bounds a b ζ).1]
      exact (fiberAreaFn_bounds a b ζ).2)))

/-- Exact evaluation `∫_{𝔻} coneDiscFn a b ζ dA(ζ) = 2 log(b / a)` for `0 < a ≤ b ≤ 1 / 2`. -/
theorem integral_coneDiscFn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    (∫ ζ : ℂ, coneDiscFn a b ζ ∂PolydiscMoments.disk) = 2 * Real.log (b / a) := by
  have hlhs : ENNReal.ofReal (∫ ζ : ℂ, coneDiscFn a b ζ ∂PolydiscMoments.disk) =
      ∫⁻ ζ : ℂ, ENNReal.ofReal (coneDiscFn a b ζ) ∂PolydiscMoments.disk :=
    ofReal_integral_eq_lintegral_ofReal (integrable_coneDiscFn ha)
      (Eventually.of_forall (fun ζ => (coneDiscFn_bounds ha ζ).1))
  have hsupp : ∀ ζ : ℂ,
      (Metric.ball (0 : ℂ) 1).indicator (fun w => ENNReal.ofReal (coneDiscFn a b w)) ζ =
        ENNReal.ofReal (coneDiscFn a b ζ) := by
    intro ζ
    by_cases hsec : a ≤ 1 - ζ.re ∧ 1 - ζ.re ≤ b ∧ |ζ.im| ≤ 1 - ζ.re
    · rw [Set.indicator_of_mem (sector_mem_ball ha hb hsec.1 hsec.2.1 hsec.2.2)]
    · have h0 : coneDiscFn a b ζ = 0 := by unfold coneDiscFn; rw [if_neg hsec]
      by_cases hb0 : ζ ∈ Metric.ball (0 : ℂ) 1
      · rw [Set.indicator_of_mem hb0]
      · rw [Set.indicator_of_notMem hb0, h0, ENNReal.ofReal_zero]
  let pairFn : ℝ × ℝ → ℝ≥0∞ := fun q =>
    if a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1 then ENNReal.ofReal (1 / (1 - q.1) ^ 2) else 0
  have hp_meas : Measurable pairFn := by
    have heq : pairFn = {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1}.indicator
        (fun q : ℝ × ℝ => ENNReal.ofReal (1 / (1 - q.1) ^ 2)) := by
      funext q
      dsimp [pairFn]
      by_cases h : a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1
      · have hm : q ∈ {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1} := h
        rw [if_pos h, Set.indicator_of_mem hm]
      · have hm : q ∉ {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1} := h
        rw [if_neg h, Set.indicator_of_notMem hm]
    rw [heq]
    exact (Measurable.ennreal_ofReal (by fun_prop)).indicator (measurableSet_sectorPair a b)
  have hlin : (∫⁻ ζ : ℂ, ENNReal.ofReal (coneDiscFn a b ζ) ∂PolydiscMoments.disk) =
      ∫⁻ q : ℝ × ℝ, pairFn q := by
    rw [PolydiscMoments.disk, ← lintegral_indicator measurableSet_ball]
    simp_rw [hsupp]
    rw [← Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding pairFn]
    refine lintegral_congr (fun ζ => ?_)
    change ENNReal.ofReal (coneDiscFn a b ζ) = pairFn (ζ.re, ζ.im)
    dsimp [pairFn, coneDiscFn]
    split_ifs <;> simp
  have hprod : (∫⁻ q : ℝ × ℝ, pairFn q) = ENNReal.ofReal (2 * Real.log (b / a)) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hp_meas.aemeasurable]
    have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, pairFn (x, y)) =
        (Icc (1 - b) (1 - a)).indicator (fun x => ENNReal.ofReal (2 / (1 - x))) x := by
      intro x
      by_cases hx : x ∈ Icc (1 - b) (1 - a)
      · rw [Set.indicator_of_mem hx]
        have hs0 : 0 < 1 - x := by linarith [hx.2]
        have hy_eq : (fun y : ℝ => pairFn (x, y)) =
            (Icc (-(1 - x)) (1 - x)).indicator (fun _ => ENNReal.ofReal (1 / (1 - x) ^ 2)) := by
          funext y
          by_cases hy : y ∈ Icc (-(1 - x)) (1 - x)
          · have hm : a ≤ 1 - x ∧ 1 - x ≤ b ∧ |y| ≤ 1 - x :=
              ⟨by linarith [hx.2], by linarith [hx.1], abs_le.mpr hy⟩
            dsimp [pairFn]
            rw [if_pos hm, Set.indicator_of_mem hy]
          · have hnm : ¬(a ≤ 1 - x ∧ 1 - x ≤ b ∧ |y| ≤ 1 - x) :=
              fun hc => hy (abs_le.mp hc.2.2)
            dsimp [pairFn]
            rw [if_neg hnm, Set.indicator_of_notMem hy]
        rw [hy_eq, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hs0.ne']
        ring
      · rw [Set.indicator_of_notMem hx]
        have hy_zero : (fun y : ℝ => pairFn (x, y)) = fun _ => 0 := by
          funext y
          have hnm : ¬(a ≤ 1 - x ∧ 1 - x ≤ b ∧ |y| ≤ 1 - x) :=
            fun hc => hx ⟨by linarith [hc.2.1], by linarith [hc.1]⟩
          dsimp [pairFn]
          rw [if_neg hnm]
        rw [hy_zero, lintegral_zero]
    simp_rw [hinner]
    have hcont : ContinuousOn (fun x : ℝ => 2 / (1 - x)) (Icc (1 - b) (1 - a)) := by
      refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun x hx => ?_)
      have xp : (0 : ℝ) < 1 - x := by linarith [hx.2]
      exact xp.ne'
    rw [lintegral_indicator measurableSet_Icc,
      BidiscSharp.lintegral_Icc_ofReal (by linarith) hcont
        (fun x hx => div_nonneg zero_le_two (by linarith [hx.2]))]
    congr 1
    have hrew : ∀ x : ℝ, 2 / (1 - x) = 2 * (1 - x)⁻¹ := fun _ => div_eq_mul_inv _ _
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ => s⁻¹) 1,
      sub_sub_cancel, sub_sub_cancel, integral_inv_of_pos ha (ha.trans_le hab)]
  have heq_ofReal : ENNReal.ofReal (∫ ζ : ℂ, coneDiscFn a b ζ ∂PolydiscMoments.disk) =
      ENNReal.ofReal (2 * Real.log (b / a)) := hlhs.trans (hlin.trans hprod)
  have hnn_l : 0 ≤ ∫ ζ : ℂ, coneDiscFn a b ζ ∂PolydiscMoments.disk :=
    integral_nonneg (fun ζ => (coneDiscFn_bounds ha ζ).1)
  have hnn_r : 0 ≤ 2 * Real.log (b / a) :=
    mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div ha).mpr hab))
  calc (∫ ζ : ℂ, coneDiscFn a b ζ ∂PolydiscMoments.disk)
      = (ENNReal.ofReal (∫ ζ : ℂ, coneDiscFn a b ζ ∂PolydiscMoments.disk)).toReal :=
        (ENNReal.toReal_ofReal hnn_l).symm
    _ = (ENNReal.ofReal (2 * Real.log (b / a))).toReal := by rw [heq_ofReal]
    _ = 2 * Real.log (b / a) := ENNReal.toReal_ofReal hnn_r

/-- Exact evaluation `∫_{𝔻} fiberAreaFn a b ζ dA(ζ) = b^2 - a^2` for `0 < a ≤ b ≤ 1 / 2`. -/
theorem integral_fiberAreaFn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    (∫ ζ : ℂ, fiberAreaFn a b ζ ∂PolydiscMoments.disk) = b ^ 2 - a ^ 2 := by
  have hlhs : ENNReal.ofReal (∫ ζ : ℂ, fiberAreaFn a b ζ ∂PolydiscMoments.disk) =
      ∫⁻ ζ : ℂ, ENNReal.ofReal (fiberAreaFn a b ζ) ∂PolydiscMoments.disk :=
    ofReal_integral_eq_lintegral_ofReal (integrable_fiberAreaFn a b)
      (Eventually.of_forall (fun ζ => (fiberAreaFn_bounds a b ζ).1))
  have hsupp : ∀ ζ : ℂ,
      (Metric.ball (0 : ℂ) 1).indicator (fun w => ENNReal.ofReal (fiberAreaFn a b w)) ζ =
        ENNReal.ofReal (fiberAreaFn a b ζ) := by
    intro ζ
    by_cases hsec : a ≤ 1 - ζ.re ∧ 1 - ζ.re ≤ b ∧ |ζ.im| ≤ 1 - ζ.re
    · rw [Set.indicator_of_mem (sector_mem_ball ha hb hsec.1 hsec.2.1 hsec.2.2)]
    · have h0 : fiberAreaFn a b ζ = 0 := by unfold fiberAreaFn; rw [if_neg hsec]
      by_cases hb0 : ζ ∈ Metric.ball (0 : ℂ) 1
      · rw [Set.indicator_of_mem hb0]
      · rw [Set.indicator_of_notMem hb0, h0, ENNReal.ofReal_zero]
  let pairFn : ℝ × ℝ → ℝ≥0∞ := fun q =>
    if a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1 then 1 else 0
  have hp_meas : Measurable pairFn := by
    have heq : pairFn = {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1}.indicator
        (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) := by
      funext q
      dsimp [pairFn]
      by_cases h : a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1
      · have hm : q ∈ {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1} := h
        rw [if_pos h, Set.indicator_of_mem hm]
      · have hm : q ∉ {q : ℝ × ℝ | a ≤ 1 - q.1 ∧ 1 - q.1 ≤ b ∧ |q.2| ≤ 1 - q.1} := h
        rw [if_neg h, Set.indicator_of_notMem hm]
    rw [heq]
    exact measurable_const.indicator (measurableSet_sectorPair a b)
  have hlin : (∫⁻ ζ : ℂ, ENNReal.ofReal (fiberAreaFn a b ζ) ∂PolydiscMoments.disk) =
      ∫⁻ q : ℝ × ℝ, pairFn q := by
    rw [PolydiscMoments.disk, ← lintegral_indicator measurableSet_ball]
    simp_rw [hsupp]
    rw [← Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding pairFn]
    refine lintegral_congr (fun ζ => ?_)
    change ENNReal.ofReal (fiberAreaFn a b ζ) = pairFn (ζ.re, ζ.im)
    dsimp [pairFn, fiberAreaFn]
    split_ifs <;> simp
  have hprod : (∫⁻ q : ℝ × ℝ, pairFn q) = ENNReal.ofReal (b ^ 2 - a ^ 2) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hp_meas.aemeasurable]
    have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, pairFn (x, y)) =
        (Icc (1 - b) (1 - a)).indicator (fun x => ENNReal.ofReal (2 * (1 - x))) x := by
      intro x
      by_cases hx : x ∈ Icc (1 - b) (1 - a)
      · rw [Set.indicator_of_mem hx]
        have hs0 : 0 < 1 - x := by linarith [hx.2]
        have hy_eq : (fun y : ℝ => pairFn (x, y)) =
            (Icc (-(1 - x)) (1 - x)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext y
          by_cases hy : y ∈ Icc (-(1 - x)) (1 - x)
          · have hm : a ≤ 1 - x ∧ 1 - x ≤ b ∧ |y| ≤ 1 - x :=
              ⟨by linarith [hx.2], by linarith [hx.1], abs_le.mpr hy⟩
            dsimp [pairFn]
            rw [if_pos hm, Set.indicator_of_mem hy]
          · have hnm : ¬(a ≤ 1 - x ∧ 1 - x ≤ b ∧ |y| ≤ 1 - x) :=
              fun hc => hy (abs_le.mp hc.2.2)
            dsimp [pairFn]
            rw [if_neg hnm, Set.indicator_of_notMem hy]
        rw [hy_eq, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
        congr 1
        ring_nf
      · rw [Set.indicator_of_notMem hx]
        have hy_zero : (fun y : ℝ => pairFn (x, y)) = fun _ => 0 := by
          funext y
          have hnm : ¬(a ≤ 1 - x ∧ 1 - x ≤ b ∧ |y| ≤ 1 - x) :=
            fun hc => hx ⟨by linarith [hc.2.1], by linarith [hc.1]⟩
          dsimp [pairFn]
          rw [if_neg hnm]
        rw [hy_zero, lintegral_zero]
    simp_rw [hinner]
    have hcont : ContinuousOn (fun x : ℝ => 2 * (1 - x)) (Icc (1 - b) (1 - a)) := by fun_prop
    rw [lintegral_indicator measurableSet_Icc,
      BidiscSharp.lintegral_Icc_ofReal (by linarith) hcont (fun x hx => by linarith [hx.2])]
    congr 1
    have hftc : ∀ x ∈ uIcc (1 - b) (1 - a),
        HasDerivAt (fun t : ℝ => -(1 - t) ^ 2) (2 * (1 - x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      refine ((h1.pow 2).neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      (hcont.intervalIntegrable_of_Icc (by linarith))]
    ring
  have heq_ofReal : ENNReal.ofReal (∫ ζ : ℂ, fiberAreaFn a b ζ ∂PolydiscMoments.disk) =
      ENNReal.ofReal (b ^ 2 - a ^ 2) := hlhs.trans (hlin.trans hprod)
  have hnn_l : 0 ≤ ∫ ζ : ℂ, fiberAreaFn a b ζ ∂PolydiscMoments.disk :=
    integral_nonneg (fun ζ => (fiberAreaFn_bounds a b ζ).1)
  have hnn_r : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
  calc (∫ ζ : ℂ, fiberAreaFn a b ζ ∂PolydiscMoments.disk)
      = (ENNReal.ofReal (∫ ζ : ℂ, fiberAreaFn a b ζ ∂PolydiscMoments.disk)).toReal :=
        (ENNReal.toReal_ofReal hnn_l).symm
    _ = (ENNReal.ofReal (b ^ 2 - a ^ 2)).toReal := by rw [heq_ofReal]
    _ = b ^ 2 - a ^ 2 := ENNReal.toReal_ofReal hnn_r

/-! ## 2. Cone `L^1` Integral Lower Bound (`eq. (1.19)`) -/

private theorem integral_log_pow_div {δ η : ℝ} (n : ℕ) (hn : 1 ≤ n)
    (hδ : 0 < δ) (hδη : δ ≤ η) :
    (∫ θ in δ..η, (Real.log (η / θ)) ^ (n - 1) / θ) =
      (Real.log (η / δ)) ^ n / (n : ℝ) := by
  have hη : 0 < η := lt_of_lt_of_le hδ hδη
  have hd : ∀ θ ∈ uIcc δ η,
      HasDerivAt (fun t : ℝ => -(Real.log (η / t)) ^ n / (n : ℝ))
        ((Real.log (η / θ)) ^ (n - 1) / θ) θ := by
    intro θ hθ
    rw [uIcc_of_le hδη] at hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le hδ hθ.1
    have hdiv : HasDerivAt (fun t : ℝ => η / t) (-η / θ ^ 2) θ := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id θ).inv hθ0.ne').const_mul η
    have hlog := hdiv.log (div_pos hη hθ0).ne'
    have hpow := ((hlog.pow n).neg).div_const (n : ℝ)
    refine hpow.congr_deriv ?_
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hθ0.ne', hη.ne', hn_ne]
  have hcont : ContinuousOn (fun θ : ℝ => (Real.log (η / θ)) ^ (n - 1) / θ) (uIcc δ η) := by
    rw [uIcc_of_le hδη]
    intro θ hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le hδ hθ.1
    have hc_div : ContinuousAt (fun t : ℝ => η / t) θ :=
      continuousAt_const.div continuousAt_id hθ0.ne'
    exact (((hc_div.log (div_pos hη hθ0).ne').pow (n - 1)).div continuousAt_id hθ0.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
    div_self hη.ne', Real.log_one, zero_pow (by omega : n ≠ 0)]
  ring

private theorem face_zero_split {m : ℕ} :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0)
      (PolydiscMoments.face (0 : Fin (m + 1)))
      (PolydiscMoments.circle.prod (Measure.pi (fun _ : Fin m => PolydiscMoments.disk))) := by
  have hmp := measurePreserving_piFinSuccAbove (PolydiscMoments.axis (0 : Fin (m + 1))) 0
  have h0 : PolydiscMoments.axis (0 : Fin (m + 1)) 0 = PolydiscMoments.circle := by
    simp [PolydiscMoments.axis]
  have htail : (fun k : Fin m => PolydiscMoments.axis (0 : Fin (m + 1)) ((0 : Fin (m + 1)).succAbove k)) =
      (fun _ : Fin m => PolydiscMoments.disk) := by
    funext k
    simp [PolydiscMoments.axis]
  simpa only [PolydiscMoments.face, h0, htail] using hmp

/-- **Cone `L^1` Integral Lower Bound (`eq. (1.19)`):**
For every `n ≥ 2` and `3/4 ≤ r < 1` with `1 - r ≤ coneAngle n`,
`‖P_s f_w‖_{L^1(∂𝔻^n)} ≥ (coneGamma n * 2^{n-1} / n) * (log(coneAngle n / (1 - r)))^n`. -/
theorem cornerProjection_L1_lower_near {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 3 / 4 ≤ r) (hr1 : r < 1) (hsmall : 1 - r ≤ coneAngle n) :
    ENNReal.ofReal ((coneGamma n * 2 ^ (n - 1) / (n : ℝ)) *
        (Real.log (coneAngle n / (1 - r))) ^ n) ≤
      ∫⁻ z : Fin n → ℂ,
        ‖((SzegoSection.hardy n).starProjection
          (cornerDatum hn (by linarith : 0 ≤ r) hr1)) z‖ₑ
        ∂PolydiscMoments.surface n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  let N := m + 2
  have hδ : 0 < 1 - r := by linarith
  have hη : 0 < coneAngle N := coneAngle_pos hn
  have hM : 0 < coneSep N := coneSep_pos hn
  let proj := (SzegoSection.hardy N).starProjection (cornerDatum hn (by linarith) hr1)
  have hae_surf := cornerDatum_projection_norm_ae hn (by linarith : 0 ≤ r) hr1
  have hface_le : PolydiscMoments.face (0 : Fin N) ≤ PolydiscMoments.surface N :=
    Finset.single_le_sum (f := PolydiscMoments.face) (fun _ _ => Measure.zero_le _) (Finset.mem_univ _)
  have hae_face : (fun z : Fin N → ℂ => ‖proj z‖ₑ) =ᵐ[PolydiscMoments.face (0 : Fin N)]
      (fun z => ENNReal.ofReal ‖szegoSeries (fun i : Fin N => (r : ℂ) * conj (z i))‖) := by
    filter_upwards [hae_surf.filter_mono (ae_mono hface_le)] with z hz
    rw [← ofReal_norm, hz]
  -- Define lower-bound minorant on circle × 𝔻^{m+1} via angle chart
  let chart0 : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * I)
  have hchart_cont : Continuous chart0 := by unfold chart0; fun_prop
  let sliceFn : ℝ → (Fin (m + 1) → ℂ) → ℝ≥0∞ := fun θ w =>
    if 1 - r ≤ θ ∧ θ ≤ coneAngle N then
      ENNReal.ofReal ((coneGamma N / θ) *
        ∏ k : Fin (m + 1), coneDiscFn (coneSep N * θ) (1 / 2) (w k))
    else 0
  have hslice_meas : Measurable (Function.uncurry sliceFn) := by
    have hset : MeasurableSet {p : ℝ × (Fin (m + 1) → ℂ) | 1 - r ≤ p.1 ∧ p.1 ≤ coneAngle N} :=
      (isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const) |>.measurableSet
    have hfac_meas : ∀ k : Fin (m + 1),
        Measurable (fun p : ℝ × (Fin (m + 1) → ℂ) => coneDiscFn (coneSep N * p.1) (1 / 2) (p.2 k)) := by
      intro k
      have heq : (fun p : ℝ × (Fin (m + 1) → ℂ) => coneDiscFn (coneSep N * p.1) (1 / 2) (p.2 k)) =
          {p : ℝ × (Fin (m + 1) → ℂ) |
            coneSep N * p.1 ≤ 1 - (p.2 k).re ∧
            1 - (p.2 k).re ≤ 1 / 2 ∧
            |(p.2 k).im| ≤ 1 - (p.2 k).re}.indicator
          (fun p => 1 / (1 - (p.2 k).re) ^ 2) := by
        funext p
        unfold coneDiscFn
        by_cases h : coneSep N * p.1 ≤ 1 - (p.2 k).re ∧ 1 - (p.2 k).re ≤ 1 / 2 ∧
            |(p.2 k).im| ≤ 1 - (p.2 k).re
        · have hm : p ∈ {p : ℝ × (Fin (m + 1) → ℂ) |
              coneSep N * p.1 ≤ 1 - (p.2 k).re ∧ 1 - (p.2 k).re ≤ 1 / 2 ∧
                |(p.2 k).im| ≤ 1 - (p.2 k).re} := h
          rw [if_pos h, Set.indicator_of_mem hm]
        · have hm : p ∉ {p : ℝ × (Fin (m + 1) → ℂ) |
              coneSep N * p.1 ≤ 1 - (p.2 k).re ∧ 1 - (p.2 k).re ≤ 1 / 2 ∧
                |(p.2 k).im| ≤ 1 - (p.2 k).re} := h
          rw [if_neg h, Set.indicator_of_notMem hm]
      rw [heq]
      have hk_re : Continuous (fun p : ℝ × (Fin (m + 1) → ℂ) => (p.2 k).re) :=
        Complex.continuous_re.comp ((continuous_apply k).comp continuous_snd)
      have hk_im : Continuous (fun p : ℝ × (Fin (m + 1) → ℂ) => (p.2 k).im) :=
        Complex.continuous_im.comp ((continuous_apply k).comp continuous_snd)
      refine Measurable.indicator (measurable_const.div ((measurable_const.sub hk_re.measurable).pow_const 2)) ?_
      exact ((isClosed_le (continuous_const.mul continuous_fst) (continuous_const.sub hk_re)).inter
        ((isClosed_le (continuous_const.sub hk_re) continuous_const).inter
          (isClosed_le hk_im.abs (continuous_const.sub hk_re)))).measurableSet
    have hprod_meas : ∀ s : Finset (Fin (m + 1)),
        Measurable (fun p : ℝ × (Fin (m + 1) → ℂ) =>
          ∏ k ∈ s, coneDiscFn (coneSep N * p.1) (1 / 2) (p.2 k)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using measurable_const
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hfac_meas a).mul ih
    have hval : Measurable (fun p : ℝ × (Fin (m + 1) → ℂ) =>
        ENNReal.ofReal ((coneGamma N / p.1) *
          ∏ k : Fin (m + 1), coneDiscFn (coneSep N * p.1) (1 / 2) (p.2 k))) :=
      Measurable.ennreal_ofReal ((measurable_const.div measurable_fst).mul (hprod_meas Finset.univ))
    have hun : Function.uncurry sliceFn =
        {p : ℝ × (Fin (m + 1) → ℂ) | 1 - r ≤ p.1 ∧ p.1 ≤ coneAngle N}.indicator
          (fun p => ENNReal.ofReal ((coneGamma N / p.1) *
            ∏ k : Fin (m + 1), coneDiscFn (coneSep N * p.1) (1 / 2) (p.2 k))) := by
      funext p
      change sliceFn p.1 p.2 = _
      dsimp [sliceFn]
      by_cases h : 1 - r ≤ p.1 ∧ p.1 ≤ coneAngle N
      · have hm : p ∈ {p : ℝ × (Fin (m + 1) → ℂ) | 1 - r ≤ p.1 ∧ p.1 ≤ coneAngle N} := h
        rw [if_pos h, Set.indicator_of_mem hm]
      · have hm : p ∉ {p : ℝ × (Fin (m + 1) → ℂ) | 1 - r ≤ p.1 ∧ p.1 ≤ coneAngle N} := h
        rw [if_neg h, Set.indicator_of_notMem hm]
    rw [hun]
    exact hval.indicator hset
  -- Pointwise domination sliceFn θ w ≤ ‖szegoSeries ...‖ on (0, 2π] × 𝔻^{m+1}
  let kerPair : ℂ × (Fin (m + 1) → ℂ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ‖szegoSeries
      (fun i : Fin N => (r : ℂ) * conj ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin N => ℂ) 0).symm p i))‖
  have hkerPair_meas : Measurable kerPair := by
    have hser_meas : Measurable (szegoSeries (n := N)) := by
      unfold szegoSeries
      refine measurable_const.mul (Measurable.tsum (fun j => ?_))
      exact measurable_const.mul (Finset.univ.measurable_fun_prod
        (fun i _ => (measurable_pi_apply i).pow_const (j i)))
    refine Measurable.ennreal_ofReal (Measurable.norm (hser_meas.comp ?_))
    exact Measurable.of_eval (fun i => measurable_const.mul
      (continuous_conj.measurable.comp ((measurable_pi_apply i).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin N => ℂ) 0).symm.measurable)))
  have hdom : ∀ (θ : ℝ) (w : Fin (m + 1) → ℂ),
      sliceFn θ w ≤ kerPair (chart0 θ, w) := by
    intro θ w
    dsimp [sliceFn]
    split_ifs with hθ_mem
    · by_cases hall : ∀ k : Fin (m + 1),
          coneSep N * θ ≤ 1 - (w k).re ∧ 1 - (w k).re ≤ 1 / 2 ∧ |(w k).im| ≤ 1 - (w k).re
      · dsimp [kerPair]
        apply ENNReal.ofReal_le_ofReal
        let z : Fin N → ℂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin N => ℂ) 0).symm (chart0 θ, w)
        let s : Fin N → ℝ := fun i => 1 - (z i).re
        let v : Fin N → ℝ := fun i => (z i).im
        have hz0 : z ⟨0, by omega⟩ = chart0 θ := by
          simp [z]
        have hzk : ∀ k : Fin (m + 1), z k.succ = w k := by
          intro k
          simp [z]
        have hrest_mem : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            ∃ k : Fin (m + 1), i = k.succ := by
          intro i hi
          have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
          exact ⟨i.pred hne, (Fin.succ_pred i hne).symm⟩
        have hs_lo : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), coneSep N * θ ≤ s i := by
          intro i hi
          obtain ⟨k, rfl⟩ := hrest_mem i hi
          dsimp [s]
          rw [hzk k]
          exact (hall k).1
        have hs_hi : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), s i ≤ 1 / 2 := by
          intro i hi
          obtain ⟨k, rfl⟩ := hrest_mem i hi
          dsimp [s]
          rw [hzk k]
          exact (hall k).2.1
        have hv_bd : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), |v i| ≤ s i := by
          intro i hi
          obtain ⟨k, rfl⟩ := hrest_mem i hi
          dsimp [v, s]
          rw [hzk k]
          exact (hall k).2.2
        have hcone := (schwinger_cone_lower_bound hn hr hr1 hθ_mem.1 hθ_mem.2 hs_lo hs_hi hv_bd).2
        have hx_eq : (fun i : Fin N =>
            if i = ⟨0, by omega⟩ then (r : ℂ) * Complex.exp (-(θ : ℂ) * I)
            else (r : ℂ) * (((1 - s i : ℝ) : ℂ) - (v i : ℂ) * I)) =
            (fun i : Fin N => (r : ℂ) * conj (z i)) := by
          funext i
          by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0
            rw [if_pos rfl, hz0]
            dsimp [chart0]
            rw [← Complex.exp_conj]
            congr 2
            simp
          · rw [if_neg hi0]
            congr 1
            dsimp [s, v]
            apply Complex.ext <;> simp
        rw [hx_eq] at hcone
        have hprod_eq : (∏ k : Fin (m + 1), coneDiscFn (coneSep N * θ) (1 / 2) (w k)) =
            1 / ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (s i) ^ 2 := by
          have h1 : (∏ k : Fin (m + 1), coneDiscFn (coneSep N * θ) (1 / 2) (w k)) =
              ∏ k : Fin (m + 1), (1 / (1 - (w k).re) ^ 2) := by
            refine Finset.prod_congr rfl (fun k _ => ?_)
            unfold coneDiscFn
            rw [if_pos (hall k)]
          rw [h1]
          have her : Finset.univ.erase (0 : Fin N) =
              Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
            ext i
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
              true_and, Function.Embedding.coeFn_mk]
            exact ⟨fun hne => ⟨i.pred hne, Fin.succ_pred i hne⟩,
              fun ⟨k, hk⟩ => hk ▸ Fin.succ_ne_zero k⟩
          change _ = 1 / ∏ i ∈ Finset.univ.erase (0 : Fin N), (s i) ^ 2
          rw [her, Finset.prod_map, Finset.prod_div_distrib, Finset.prod_const_one]
          congr 1
        rw [hprod_eq, mul_one_div, div_div]
        exact hcone
      · obtain ⟨k, hk_bad⟩ := Classical.not_forall.mp hall
        have hk0 : coneDiscFn (coneSep N * θ) (1 / 2) (w k) = 0 := by
          unfold coneDiscFn
          rw [if_neg hk_bad]
        have hp0 : (∏ j : Fin (m + 1), coneDiscFn (coneSep N * θ) (1 / 2) (w j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) hk0
        rw [hp0, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
    · exact zero_le
  -- Integrate sliceFn over w ∈ 𝔻^{m+1} for fixed θ ∈ [1 - r, coneAngle N]
  let ν : Measure (Fin (m + 1) → ℂ) := Measure.pi (fun _ : Fin (m + 1) => PolydiscMoments.disk)
  have hslice_int : ∀ θ ∈ Icc (1 - r) (coneAngle N),
      ENNReal.ofReal ((coneGamma N * 2 ^ (m + 1) / θ) * (Real.log (coneAngle N / θ)) ^ (m + 1)) ≤
        ∫⁻ w : Fin (m + 1) → ℂ, sliceFn θ w ∂ν := by
    intro θ hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le hδ hθ.1
    have ha0 : 0 < coneSep N * θ := mul_pos hM hθ0
    have hab : coneSep N * θ ≤ 1 / 2 := by
      have h1 : coneSep N * θ ≤ coneSep N * coneAngle N :=
        mul_le_mul_of_nonneg_left hθ.2 hM.le
      unfold coneAngle at h1
      have h2 : coneSep N * (1 / (4 * coneSep N)) = 1 / 4 := by field_simp [hM.ne']
      linarith
    have hprod_int : (∫ w : Fin (m + 1) → ℂ,
        (∏ k : Fin (m + 1), coneDiscFn (coneSep N * θ) (1 / 2) (w k)) ∂ν) =
        (2 * Real.log ((1 / 2) / (coneSep N * θ))) ^ (m + 1) := by
      rw [integral_fintype_prod_eq_prod (fun _ ζ => coneDiscFn (coneSep N * θ) (1 / 2) ζ)]
      simp_rw [integral_coneDiscFn ha0 hab le_rfl]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_integrable : Integrable
        (fun w : Fin (m + 1) → ℂ => ∏ k : Fin (m + 1), coneDiscFn (coneSep N * θ) (1 / 2) (w k)) ν :=
      Integrable.fintype_prod_dep (f := fun _ ζ => coneDiscFn (coneSep N * θ) (1 / 2) ζ)
        (fun _ => integrable_coneDiscFn ha0)
    have heq_slice : (∫⁻ w : Fin (m + 1) → ℂ, sliceFn θ w ∂ν) =
        ENNReal.ofReal ((coneGamma N / θ) * (2 * Real.log ((1 / 2) / (coneSep N * θ))) ^ (m + 1)) := by
      have hs_eq : (fun w : Fin (m + 1) → ℂ => sliceFn θ w) =
          (fun w => ENNReal.ofReal ((coneGamma N / θ) *
            ∏ k : Fin (m + 1), coneDiscFn (coneSep N * θ) (1 / 2) (w k))) := by
        funext w
        dsimp [sliceFn]
        have hθ' : 1 - r ≤ θ ∧ θ ≤ coneAngle N := hθ
        rw [if_pos hθ']
      rw [hs_eq, ← ofReal_integral_eq_lintegral_ofReal (hprod_integrable.const_mul _)
        (Eventually.of_forall (fun w => mul_nonneg (div_nonneg (coneGamma_pos N).le hθ0.le)
          (Finset.prod_nonneg (fun _ _ => (coneDiscFn_bounds ha0 _).1)))),
        integral_const_mul, hprod_int]
    rw [heq_slice]
    apply ENNReal.ofReal_le_ofReal
    have hlog_ge : Real.log (coneAngle N / θ) ≤ Real.log ((1 / 2) / (coneSep N * θ)) := by
      apply Real.log_le_log (div_pos hη hθ0)
      unfold coneAngle
      rw [div_div, div_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log (coneAngle N / θ) :=
      Real.log_nonneg ((one_le_div hθ0).mpr hθ.2)
    have hpow_le : (2 * Real.log (coneAngle N / θ)) ^ (m + 1) ≤
        (2 * Real.log ((1 / 2) / (coneSep N * θ))) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (m + 1)
    calc (coneGamma N * 2 ^ (m + 1) / θ) * (Real.log (coneAngle N / θ)) ^ (m + 1)
        = (coneGamma N / θ) * (2 * Real.log (coneAngle N / θ)) ^ (m + 1) := by
          rw [mul_pow]; ring
      _ ≤ (coneGamma N / θ) * (2 * Real.log ((1 / 2) / (coneSep N * θ))) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hpow_le (div_nonneg (coneGamma_pos N).le hθ0.le)
  -- Integrate over θ ∈ [1 - r, coneAngle N] ⊆ (0, 2π]
  let angDens : ℝ → ℝ := fun θ =>
    (coneGamma N * 2 ^ (m + 1) / θ) * (Real.log (coneAngle N / θ)) ^ (m + 1)
  have hang_cont : ContinuousOn angDens (Icc (1 - r) (coneAngle N)) := by
    intro θ hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le hδ hθ.1
    dsimp [angDens]
    exact ((continuousAt_const.div continuousAt_id hθ0.ne').mul
      (((continuousAt_const.div continuousAt_id hθ0.ne').log
        (div_pos hη hθ0).ne').pow (m + 1))).continuousWithinAt
  have hang_nn : ∀ θ ∈ Icc (1 - r) (coneAngle N), 0 ≤ angDens θ := by
    intro θ hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le hδ hθ.1
    dsimp [angDens]
    exact mul_nonneg (div_nonneg (by positivity [coneGamma_pos N]) hθ0.le)
      (pow_nonneg (Real.log_nonneg ((one_le_div hθ0).mpr hθ.2)) _)
  have hang_int : (∫ θ in (1 - r)..(coneAngle N), angDens θ) =
      (coneGamma N * 2 ^ (N - 1) / (N : ℝ)) * (Real.log (coneAngle N / (1 - r))) ^ N := by
    have hrew : ∀ θ : ℝ, angDens θ =
        (coneGamma N * 2 ^ (m + 1)) * ((Real.log (coneAngle N / θ)) ^ (N - 1) / θ) := by
      intro θ
      dsimp [angDens, N]
      ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, integral_log_pow_div N (by omega) hδ hsmall]
    dsimp [N]
    ring
  have hsub_Ioc : Icc (1 - r) (coneAngle N) ⊆ Ioc (0 : ℝ) (2 * Real.pi) := by
    intro θ hθ
    have := coneAngle_lt_eighth hn
    exact ⟨lt_of_lt_of_le hδ hθ.1, by linarith [hθ.2, Real.pi_gt_three]⟩
  calc ENNReal.ofReal ((coneGamma N * 2 ^ (N - 1) / (N : ℝ)) *
          (Real.log (coneAngle N / (1 - r))) ^ N)
      = ∫⁻ θ in Icc (1 - r) (coneAngle N), ENNReal.ofReal (angDens θ) := by
        rw [BidiscSharp.lintegral_Icc_ofReal hsmall hang_cont hang_nn, hang_int]
    _ ≤ ∫⁻ θ in Icc (1 - r) (coneAngle N), ∫⁻ w : Fin (m + 1) → ℂ, sliceFn θ w ∂ν :=
        setLIntegral_mono' measurableSet_Icc hslice_int
    _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ w : Fin (m + 1) → ℂ, sliceFn θ w ∂ν :=
        lintegral_mono_set hsub_Ioc
    _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ w : Fin (m + 1) → ℂ, kerPair (chart0 θ, w) ∂ν :=
        setLIntegral_mono' measurableSet_Ioc (fun θ _ => lintegral_mono (hdom θ))
    _ = ∫⁻ p : ℂ × (Fin (m + 1) → ℂ), kerPair p ∂(PolydiscMoments.circle.prod ν) := by
        rw [lintegral_prod _ hkerPair_meas.aemeasurable, PolydiscMoments.circle,
          lintegral_map hkerPair_meas.lintegral_prod_right' hchart_cont.measurable]
    _ = ∫⁻ z : Fin N → ℂ,
          ENNReal.ofReal ‖szegoSeries (fun i : Fin N => (r : ℂ) * conj (z i))‖
          ∂PolydiscMoments.face (0 : Fin N) := by
        rw [← face_zero_split.lintegral_comp_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin N => ℂ) 0).measurableEmbedding kerPair]
        refine lintegral_congr (fun z => ?_)
        dsimp [kerPair]
        simp
    _ = ∫⁻ z : Fin N → ℂ, ‖proj z‖ₑ ∂PolydiscMoments.face (0 : Fin N) :=
        lintegral_congr_ae hae_face.symm
    _ ≤ ∫⁻ z : Fin N → ℂ, ‖proj z‖ₑ ∂PolydiscMoments.surface N :=
        lintegral_mono' hface_le le_rfl

/-- Clean `(γ_n / (2 n)) (log(1 / (1 - r)))^n` form of `(1.19)` for `1 - r ≤ (coneAngle n)^2`. -/
theorem cornerProjection_L1_lower {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 3 / 4 ≤ r) (hr1 : r < 1) (hsmall : 1 - r ≤ (coneAngle n) ^ 2) :
    ENNReal.ofReal ((coneGamma n / (2 * (n : ℝ))) * (Real.log (1 / (1 - r))) ^ n) ≤
      ∫⁻ z : Fin n → ℂ,
        ‖((SzegoSection.hardy n).starProjection
          (cornerDatum hn (by linarith : 0 ≤ r) hr1)) z‖ₑ
        ∂PolydiscMoments.surface n := by
  have hδ : 0 < 1 - r := by linarith
  have hη : 0 < coneAngle n := coneAngle_pos hn
  have hη1 : coneAngle n < 1 := lt_trans (coneAngle_lt_eighth hn) (by norm_num)
  have hδ_le_η : 1 - r ≤ coneAngle n := by nlinarith [sq_nonneg (coneAngle n)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (cornerProjection_L1_lower_near hn hr hr1 hδ_le_η)
  have hlog_half : (1 / 2) * Real.log (1 / (1 - r)) ≤ Real.log (coneAngle n / (1 - r)) := by
    have h1 : 1 / (coneAngle n) ^ 2 ≤ 1 / (1 - r) :=
      one_div_le_one_div_of_le hδ hsmall
    have h2 : Real.log (1 / (coneAngle n) ^ 2) ≤ Real.log (1 / (1 - r)) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (1 / (coneAngle n) ^ 2) = -2 * Real.log (coneAngle n) := by
      rw [one_div, Real.log_inv, Real.log_pow]
      ring
    have h4 : Real.log (coneAngle n / (1 - r)) =
        Real.log (coneAngle n) + Real.log (1 / (1 - r)) := by
      rw [div_eq_mul_one_div, Real.log_mul hη.ne' (by positivity)]
    linarith
  have hlog_nn : 0 ≤ (1 / 2) * Real.log (1 / (1 - r)) := by
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hpow : ((1 / 2) * Real.log (1 / (1 - r))) ^ n ≤ (Real.log (coneAngle n / (1 - r))) ^ n :=
    pow_le_pow_left₀ hlog_nn hlog_half n
  have h2pow : (2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) ^ n = 1 / 2 := by
    have hpow_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (by norm_num)
    have h2n : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [one_div_pow, h2n]
    field_simp [hpow_ne]
  calc (coneGamma n / (2 * (n : ℝ))) * (Real.log (1 / (1 - r))) ^ n
      = (coneGamma n / (n : ℝ)) * (1 / 2) * (Real.log (1 / (1 - r))) ^ n := by ring
    _ = (coneGamma n / (n : ℝ)) * ((2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) ^ n) *
          (Real.log (1 / (1 - r))) ^ n := by rw [h2pow]
    _ = (coneGamma n * 2 ^ (n - 1) / (n : ℝ)) * (((1 / 2) * Real.log (1 / (1 - r))) ^ n) := by
          rw [mul_pow]; ring
    _ ≤ (coneGamma n * 2 ^ (n - 1) / (n : ℝ)) * (Real.log (coneAngle n / (1 - r))) ^ n :=
        mul_le_mul_of_nonneg_left hpow (by positivity [coneGamma_pos n])

/-! ## 3. Unconditional `L^p(∂𝔻^n)` Lower Bounds Across ALL `1 < p ≤ 2` (`eq. (1.2)`) -/

/-- Threshold `L_0(n)` above which `δ = e^{-L} ≤ min(1/4, θ_n^2)`. -/
def cornerScaleThreshold (n : ℕ) : ℝ :=
  max 2 (2 * Real.log (4 * coneSep n))

theorem exp_neg_le_coneAngle_sq {n : ℕ} (hn : 2 ≤ n) {L : ℝ}
    (hL : cornerScaleThreshold n ≤ L) :
    Real.exp (-L) ≤ 1 / 4 ∧ Real.exp (-L) ≤ (coneAngle n) ^ 2 := by
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hL_log : 2 * Real.log (4 * coneSep n) ≤ L := (le_max_right _ _).trans hL
  constructor
  · have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      nlinarith
    calc Real.exp (-L) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) he2
  · have h4M : 0 < 4 * coneSep n := mul_pos (by norm_num) (coneSep_pos hn)
    have hexp : Real.exp (-2 * Real.log (4 * coneSep n)) = (coneAngle n) ^ 2 := by
      unfold coneAngle
      rw [show -2 * Real.log (4 * coneSep n) = -(2 * Real.log (4 * coneSep n)) by ring,
        Real.exp_neg, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log h4M]
      field_simp [h4M.ne']
    calc Real.exp (-L) ≤ Real.exp (-2 * Real.log (4 * coneSep n)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (coneAngle n) ^ 2 := hexp

/-- Explicit `L^p(∂𝔻^n)` lower-bound constant `c_n > 0` valid for ALL `1 < p ≤ 2`. -/
def polydiscLowerConst (n : ℕ) : ℝ :=
  min
    (coneGamma n / (4 * (n : ℝ) ^ 2 * Real.pi ^ n * 2 ^ (n - 1) * Real.exp (2 * (n : ℝ) - 1)))
    ((1 / cornerScaleThreshold n) ^ n)

theorem polydiscLowerConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < polydiscLowerConst n := by
  unfold polydiscLowerConst
  have hth_pos : 0 < cornerScaleThreshold n :=
    lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  exact lt_min (by positivity [coneGamma_pos n]) (by positivity)

/-- Constant `1` function in `H^2(∂𝔻^n)` (`monomial 0`), satisfying `P_s 1 = 1` and `‖1‖_p > 0`. -/
theorem constant_one_projection_witness {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) :
    let u0 : L2 n := HardyDensity.mode (fun _ : Fin n => 0)
    u0 ∈ SzegoSection.hardy n ∧
      (SzegoSection.hardy n).starProjection u0 = u0 ∧
      (∀ᵐ z : Fin n → ℂ ∂PolydiscMoments.surface n, ‖u0 z‖ ≤ 1) ∧
      0 < eLpNorm u0 (ENNReal.ofReal p) (PolydiscMoments.surface n) ∧
      eLpNorm u0 (ENNReal.ofReal p) (PolydiscMoments.surface n) < ⊤ := by
  intro u0
  have hmem : u0 ∈ SzegoSection.hardy n :=
    subset_closure (Submodule.subset_span (Set.mem_range_self _))
  have hproj : (SzegoSection.hardy n).starProjection u0 = u0 :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have hae1 : (u0 : (Fin n → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface n] (fun _ => (1 : ℂ)) := by
    refine (HardyDensity.mode_ae (fun _ : Fin n => 0)).trans ?_
    exact Eventually.of_forall (fun z => by simp [ProductCauchy.multi])
  have hbd : ∀ᵐ z : Fin n → ℂ ∂PolydiscMoments.surface n, ‖u0 z‖ ≤ 1 := by
    filter_upwards [hae1] with z hz
    simp [hz]
  have hp0 : 0 < p := by linarith
  have hmass_pos : (PolydiscMoments.surface n) univ ≠ 0 := by
    rw [surface_univ_eq]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hsurf_ne : PolydiscMoments.surface n ≠ 0 := fun h0 => hmass_pos (by simp [h0])
  have heq_norm : eLpNorm u0 (ENNReal.ofReal p) (PolydiscMoments.surface n) =
      eLpNorm (fun _ : Fin n → ℂ => (1 : ℂ)) (ENNReal.ofReal p) (PolydiscMoments.surface n) :=
    eLpNorm_congr_ae hae1
  rw [heq_norm, eLpNorm_const (1 : ℂ) (ENNReal.ofReal_pos.mpr hp0).ne' hsurf_ne]
  refine ⟨hmem, hproj, hbd, ?_, ?_⟩
  · simp only [enorm_one, one_mul]
    rw [surface_univ_eq]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
  · simp only [enorm_one, one_mul]
    rw [surface_univ_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-- **All-Dimension Explicit `L^p(∂𝔻^n)` Lower-Bound Witness (`1 < p ≤ 2`, `eq. (1.2)`):**
For every `n ≥ 2` and every `1 < p ≤ 2`, there is a bounded nonzero `f ∈ L^2(∂𝔻^n)` with
`‖P_s f‖_{L^p(∂𝔻^n)} ≥ (polydiscLowerConst n / (p - 1)^n) ‖f‖_{L^p(∂𝔻^n)}`. -/
theorem polydisc_Lp_lower_witness {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ f g : L2 n,
      g = (SzegoSection.hardy n).starProjection f ∧
      (∃ B : ℝ, ∀ᵐ z ∂PolydiscMoments.surface n, ‖f z‖ ≤ B) ∧
      0 < eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n) ∧
      eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n) < ⊤ ∧
      eLpNorm g (ENNReal.ofReal p) (PolydiscMoments.surface n) < ⊤ ∧
      ENNReal.ofReal (polydiscLowerConst n / (p - 1) ^ n) *
          eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n) ≤
        eLpNorm g (ENNReal.ofReal p) (PolydiscMoments.surface n) := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  have hq0 : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; linarith
  by_cases hnear : cornerScaleThreshold n ≤ 1 / (p - 1)
  · -- Near `p = 1`: corner representing density at `r = 1 - exp(-1 / (p - 1))`
    let L : ℝ := 1 / (p - 1)
    let r : ℝ := 1 - Real.exp (-L)
    obtain ⟨he4, he_ang⟩ := exp_neg_le_coneAngle_sq hn hnear
    have hr34 : 3 / 4 ≤ r := by dsimp [r]; linarith
    have hr0 : 0 ≤ r := by linarith
    have hr1 : r < 1 := by dsimp [r]; linarith [Real.exp_pos (-L)]
    have hδ : 1 - r = Real.exp (-L) := by dsimp [r]; ring
    let f : L2 n := cornerDatum hn hr0 hr1
    let g : L2 n := (SzegoSection.hardy n).starProjection f
    have hfae := cornerDatum_ae hn hr0 hr1
    have hen_f : eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n) =
        eLpNorm (cornerDensity hn r) (ENNReal.ofReal p) (PolydiscMoments.surface n) :=
      eLpNorm_congr_ae hfae
    have hle2 : ENNReal.ofReal p ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hp2
    have hg_lt : eLpNorm g (ENNReal.ofReal p) (PolydiscMoments.surface n) < ⊤ :=
      ((Lp.memLp g).mono_exponent hle2).eLpNorm_lt_top
    have hf_lt : eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n) < ⊤ :=
      ((Lp.memLp f).mono_exponent hle2).eLpNorm_lt_top
    have hone_le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp.le
    have hf_pos : 0 < eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n) := by
      rw [hen_f]
      have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hone_le_p
        (measurable_cornerDensity hn r).aestronglyMeasurable (μ := PolydiscMoments.surface n)
      rw [eLpNorm_one_eq_lintegral_eNorm (measurable_cornerDensity hn r).aestronglyMeasurable,
        (cornerDensity_integral_norm_eq_one hn hr0 hr1).2] at hH
      by_contra hzero
      have hz0 : eLpNorm (cornerDensity hn r) (ENNReal.ofReal p) (PolydiscMoments.surface n) = 0 :=
        nonpos_iff_eq_zero.mp (le_of_not_gt hzero)
      rw [hz0, zero_mul] at hH
      exact not_le_of_gt zero_lt_one hH
    refine ⟨f, g, rfl, ⟨2 ^ (n - 1) / (1 - r) ^ (2 * n - 1), ?_⟩, hf_pos, hf_lt, hg_lt, ?_⟩
    · filter_upwards [hfae] with z hz
      rw [hz]
      exact (cornerDensity_bounds hn hr0 hr1 z).2
    · -- Combine L^1 lower bound, Hölder on surface n, and L^1-L^∞ interpolation on f
      have hL1 := cornerProjection_L1_lower hn hr34 hr1 (by rwa [hδ])
      have hlog : Real.log (1 / (1 - r)) = 1 / (p - 1) := by
        rw [hδ, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      rw [hlog] at hL1
      have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hone_le_p
        (Lp.aestronglyMeasurable g) (μ := PolydiscMoments.surface n)
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g), surface_univ_eq,
        ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le, div_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0] at hH
      have hinterp := BidiscSharp.lp_of_bounded_unit
        (M := 2 ^ (n - 1) / (1 - r) ^ (2 * n - 1))
        (measurable_cornerDensity hn r).aestronglyMeasurable hp (by positivity)
        (Eventually.of_forall (fun z => (cornerDensity_bounds hn hr0 hr1 z).2))
        (cornerDensity_integral_norm_eq_one hn hr0 hr1).2.le
      rw [← hen_f] at hinterp
      -- Bound `(2^{n-1} / δ^{2n-1})^{1 - 1/p} ≤ 2^{n-1} * exp(2n - 1)`
      have hf_exp_ub : (2 ^ (n - 1) / (1 - r) ^ (2 * n - 1)) ^ (1 - 1 / p) ≤
          2 ^ (n - 1) * Real.exp (2 * (n : ℝ) - 1) := by
        have hexp_eq : (2 ^ (n - 1) / (1 - r) ^ (2 * n - 1) : ℝ) =
            2 ^ (n - 1) * Real.exp (((2 * n - 1 : ℕ) : ℝ) / (p - 1)) := by
          rw [hδ, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
          congr 2
          dsimp [L]
          ring
        rw [hexp_eq, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
        have h2_le : ((2 : ℝ) ^ (n - 1)) ^ (1 - 1 / p) ≤ 2 ^ (n - 1) := by
          calc ((2 : ℝ) ^ (n - 1)) ^ (1 - 1 / p)
              ≤ ((2 : ℝ) ^ (n - 1)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith [one_div_pos.mpr hp0])
            _ = 2 ^ (n - 1) := Real.rpow_one _
        have hexp_le : Real.exp ((((2 * n - 1 : ℕ) : ℝ) / (p - 1)) * (1 - 1 / p)) ≤
            Real.exp (2 * (n : ℝ) - 1) := by
          apply Real.exp_le_exp.mpr
          have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul]
            norm_num
          rw [hcast]
          have hsimp : ((2 * (n : ℝ) - 1) / (p - 1)) * (1 - 1 / p) = (2 * (n : ℝ) - 1) / p := by
            field_simp [hpm.ne', hp0.ne']
          rw [hsimp, div_le_iff₀ hp0]
          have hnn : 0 ≤ 2 * (n : ℝ) - 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          nlinarith
        exact mul_le_mul h2_le hexp_le (Real.exp_pos _).le (by positivity)
      -- Bound `(2 n π^n)^{1 - 1/p} ≤ 2 n π^n`
      have hsurf_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) * Real.pi ^ n := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hpi1 : (1 : ℝ) ≤ Real.pi ^ n := one_le_pow₀ (by linarith [Real.pi_gt_three])
        nlinarith
      have hsurf_rpow_le : (2 * (n : ℝ) * Real.pi ^ n) ^ (1 - 1 / p) ≤ 2 * (n : ℝ) * Real.pi ^ n := by
        calc (2 * (n : ℝ) * Real.pi ^ n) ^ (1 - 1 / p)
            ≤ (2 * (n : ℝ) * Real.pi ^ n) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hsurf_ge1 (by linarith [one_div_pos.mpr hp0])
          _ = 2 * (n : ℝ) * Real.pi ^ n := Real.rpow_one _
      have hc_le : polydiscLowerConst n ≤
          coneGamma n / (4 * (n : ℝ) ^ 2 * Real.pi ^ n * 2 ^ (n - 1) * Real.exp (2 * (n : ℝ) - 1)) :=
        min_le_left _ _
      have hreal_ineq :
          (polydiscLowerConst n / (p - 1) ^ n) *
            ((2 ^ (n - 1) / (1 - r) ^ (2 * n - 1)) ^ (1 - 1 / p)) *
            ((2 * (n : ℝ) * Real.pi ^ n) ^ (1 - 1 / p)) ≤
          (coneGamma n / (2 * (n : ℝ))) * (1 / (p - 1)) ^ n := by
        calc _ ≤ ((coneGamma n / (4 * (n : ℝ) ^ 2 * Real.pi ^ n * 2 ^ (n - 1) * Real.exp (2 * (n : ℝ) - 1))) /
                (p - 1) ^ n) *
              (2 ^ (n - 1) * Real.exp (2 * (n : ℝ) - 1)) *
              (2 * (n : ℝ) * Real.pi ^ n) := by
              refine mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hc_le (pow_nonneg hpm.le n))
                hf_exp_ub (by positivity) (by positivity [coneGamma_pos n]))
                hsurf_rpow_le (by positivity) (by positivity [coneGamma_pos n])
          _ = (coneGamma n / (2 * (n : ℝ))) * (1 / (p - 1)) ^ n := by
              have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
              have hpi_ne : (Real.pi : ℝ) ^ n ≠ 0 := pow_ne_zero n Real.pi_ne_zero
              rw [one_div_pow]
              field_simp [hn_ne, hpi_ne, hpm.ne']
              ring
      have hchain :
          ENNReal.ofReal (polydiscLowerConst n / (p - 1) ^ n) *
            eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n) *
            ENNReal.ofReal ((2 * (n : ℝ) * Real.pi ^ n) ^ (1 - 1 / p)) ≤
          eLpNorm g (ENNReal.ofReal p) (PolydiscMoments.surface n) *
            ENNReal.ofReal ((2 * (n : ℝ) * Real.pi ^ n) ^ (1 - 1 / p)) := by
        calc _ ≤ ENNReal.ofReal (polydiscLowerConst n / (p - 1) ^ n) *
                ENNReal.ofReal ((2 ^ (n - 1) / (1 - r) ^ (2 * n - 1)) ^ (1 - 1 / p)) *
                ENNReal.ofReal ((2 * (n : ℝ) * Real.pi ^ n) ^ (1 - 1 / p)) := by
                gcongr
          _ = ENNReal.ofReal ((polydiscLowerConst n / (p - 1) ^ n) *
                ((2 ^ (n - 1) / (1 - r) ^ (2 * n - 1)) ^ (1 - 1 / p)) *
                ((2 * (n : ℝ) * Real.pi ^ n) ^ (1 - 1 / p))) := by
                rw [← ENNReal.ofReal_mul (div_nonneg (polydiscLowerConst_pos hn).le (pow_nonneg hpm.le n)),
                  ← ENNReal.ofReal_mul (by positivity [polydiscLowerConst_pos hn])]
          _ ≤ ENNReal.ofReal ((coneGamma n / (2 * (n : ℝ))) * (1 / (p - 1)) ^ n) :=
                ENNReal.ofReal_le_ofReal hreal_ineq
          _ ≤ _ := hL1.trans hH
      have hfac_pos : ENNReal.ofReal ((2 * (n : ℝ) * Real.pi ^ n) ^ (1 - 1 / p)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      let fac := ENNReal.ofReal ((2 * (n : ℝ) * Real.pi ^ n) ^ (1 - 1 / p))
      calc ENNReal.ofReal (polydiscLowerConst n / (p - 1) ^ n) *
            eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n)
          = (ENNReal.ofReal (polydiscLowerConst n / (p - 1) ^ n) *
              eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n) * fac) * fac⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hfac_pos ENNReal.ofReal_ne_top, mul_one]
        _ ≤ (eLpNorm g (ENNReal.ofReal p) (PolydiscMoments.surface n) * fac) * fac⁻¹ :=
            mul_le_mul_of_nonneg_right hchain zero_le
        _ = eLpNorm g (ENNReal.ofReal p) (PolydiscMoments.surface n) := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hfac_pos ENNReal.ofReal_ne_top, mul_one]
  · -- Away from `p = 1` (`1 / (p - 1) < cornerScaleThreshold n`): constant witness `1`
    push_neg at hnear
    obtain ⟨hmem, hproj, hbd, hpos, hlt⟩ := constant_one_projection_witness (by omega : 1 ≤ n) hp
    let u0 : L2 n := HardyDensity.mode (fun _ : Fin n => 0)
    refine ⟨u0, u0, hproj.symm, ⟨1, hbd⟩, hpos, hlt, hlt, ?_⟩
    have hc_le : polydiscLowerConst n / (p - 1) ^ n ≤ 1 := by
      rw [div_le_one (pow_pos hpm n)]
      have h1 : polydiscLowerConst n ≤ (1 / cornerScaleThreshold n) ^ n := min_le_right _ _
      have hth_pos : 0 < cornerScaleThreshold n := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
      have h2 : 1 / cornerScaleThreshold n ≤ p - 1 := by
        have := one_div_lt_one_div_of_lt (one_div_pos.mpr hpm) hnear
        rw [one_div_one_div] at this
        exact this.le
      exact h1.trans (pow_le_pow_left₀ (by positivity) h2 n)
    calc ENNReal.ofReal (polydiscLowerConst n / (p - 1) ^ n) *
          eLpNorm u0 (ENNReal.ofReal p) (PolydiscMoments.surface n)
        ≤ 1 * eLpNorm u0 (ENNReal.ofReal p) (PolydiscMoments.surface n) := by
          gcongr
          simpa using ENNReal.ofReal_le_ofReal hc_le
      _ = eLpNorm u0 (ENNReal.ofReal p) (PolydiscMoments.surface n) := one_mul _

/-- **Operator-Norm Form of the All-Dimension `L^p(∂𝔻^n)` Lower Bound (`1 < p ≤ 2`):**
Every continuous linear operator `T` on `L^p(∂𝔻^n)` agreeing with `P_s` on `L^p ∩ L^2` satisfies
`polydiscLowerConst n / (p - 1)^n ≤ ‖T‖`. -/
theorem polydisc_extension_norm_lower {n : ℕ} (hn : 2 ≤ n) (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hp2 : p ≤ 2)
    (T : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface n) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface n))
    (hT : ∀ (x : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface n)) (f : L2 n),
      (x : (Fin n → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface n] f →
      (T x : (Fin n → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface n] (SzegoSection.hardy n).starProjection f) :
    polydiscLowerConst n / (p - 1) ^ n ≤ ‖T‖ := by
  obtain ⟨f, g, hgf, _, hf_pos, hf_lt, _, hineq⟩ := polydisc_Lp_lower_witness hn hp hp2
  have hle2 : ENNReal.ofReal p ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp2
  have hmem_p : MemLp f (ENNReal.ofReal p) (PolydiscMoments.surface n) :=
    (Lp.memLp f).mono_exponent hle2
  let x : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface n) := hmem_p.toLp f
  have hTx := hT x f hmem_p.coeFn_toLp
  rw [← hgf] at hTx
  have hnx : ‖x‖ = (eLpNorm f (ENNReal.ofReal p) (PolydiscMoments.surface n)).toReal :=
    Lp.norm_toLp _ hmem_p
  have hnTx : ‖T x‖ = (eLpNorm g (ENNReal.ofReal p) (PolydiscMoments.surface n)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hTx]
  have hg_ne_top : eLpNorm g (ENNReal.ofReal p) (PolydiscMoments.surface n) ≠ ⊤ := by
    rw [← eLpNorm_congr_ae hTx]
    exact Lp.eLpNorm_ne_top (T x)
  have hc0 : 0 ≤ polydiscLowerConst n / (p - 1) ^ n :=
    div_nonneg (polydiscLowerConst_pos hn).le (pow_nonneg (by linarith) n)
  have hreal := ENNReal.toReal_mono hg_ne_top hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ← hnx, ← hnTx] at hreal
  have hx_pos : 0 < ‖x‖ := by
    rw [hnx]
    exact ENNReal.toReal_pos hf_pos.ne' hf_lt.ne
  exact le_of_mul_le_mul_right (hreal.trans (T.le_opNorm x)) hx_pos

/-- **Global Bidisc (`n = 2`) `1 / (18432 e^3 (p - 1)^2)` Lower Bound Across ALL `1 < p ≤ 2`:**
Upgrades `BidiscSharp.extension_norm_lower` from `1 < p ≤ 1.06` to ALL `1 < p ≤ 2` using `T 1 = 1`
on `[1.06, 2]`, where `18432 e^3 (0.06)^2 > 1327 > 1`. -/
theorem bidisc_extension_norm_lower_all_le_two (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hp2 : p ≤ 2)
    (T : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface 2) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface 2))
    (hT : ∀ (x : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface 2)) (f : L2 2),
      (x : (Fin 2 → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface 2] f →
      (T x : (Fin 2 → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface 2] (SzegoSection.hardy 2).starProjection f) :
    1 / (18432 * Real.exp 3 * (p - 1) ^ 2) ≤ ‖T‖ := by
  by_cases hp106 : p ≤ 1.06
  · have h := BidiscSharp.extension_norm_lower p hp hp106 T hT
    unfold BidiscSharp.sharpConst at h
    rwa [div_div] at h
  · push_neg at hp106
    obtain ⟨_, hproj, _, hpos, hlt⟩ := constant_one_projection_witness (by decide : 1 ≤ 2) hp
    let u0 : L2 2 := HardyDensity.mode (fun _ : Fin 2 => 0)
    have hle2 : ENNReal.ofReal p ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hp2
    have hmem_p : MemLp u0 (ENNReal.ofReal p) (PolydiscMoments.surface 2) :=
      (Lp.memLp u0).mono_exponent hle2
    let x : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface 2) := hmem_p.toLp u0
    have hTx : (T x : (Fin 2 → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface 2] x := by
      refine (hT x u0 hmem_p.coeFn_toLp).trans ?_
      rw [hproj]
      exact hmem_p.coeFn_toLp.symm
    have hnorm_eq : ‖T x‖ = ‖x‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hTx]
    have hx_pos : 0 < ‖x‖ := by
      rw [Lp.norm_toLp _ hmem_p]
      exact ENNReal.toReal_pos hpos.ne' hlt.ne
    have hT_ge1 : 1 ≤ ‖T‖ := by
      have h := T.le_opNorm x
      rw [hnorm_eq] at h
      exact le_of_mul_le_mul_right (by linarith : 1 * ‖x‖ ≤ ‖T‖ * ‖x‖) hx_pos
    have hc_le1 : 1 / (18432 * Real.exp 3 * (p - 1) ^ 2) ≤ 1 := by
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        exact (show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) h1 3)
      have hp_sq : (0.06 : ℝ) ^ 2 ≤ (p - 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [div_le_one (by positivity)]
      nlinarith
    exact hc_le1.trans hT_ge1

/-! ## 4. Strong-`L^1` Optimality at Exponent `n` (`Theorem 1.1(3a)`, `eq. (1.20)`) -/

private theorem cornerDensity_psi_modular_le {n : ℕ} (hn : 2 ≤ n) {L : ℝ}
    (hLn : (n : ℝ) ≤ L)
    {ψ : ℝ → ℝ} (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t) (hψ_mono : MonotoneOn ψ (Ici 0)) :
    let r := 1 - Real.exp (-L)
    (∫⁻ z : Fin n → ℂ,
      ENNReal.ofReal (‖cornerDensity hn r z‖ * ψ ‖cornerDensity hn r z‖)
      ∂PolydiscMoments.surface n) ≤ ENNReal.ofReal (ψ (Real.exp (2 * (n : ℝ) * L))) := by
  intro r
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLn
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [Real.exp_le_one_iff.mpr (by linarith : -L ≤ 0)]
  have hr1 : r < 1 := by dsimp [r]; linarith [Real.exp_pos (-L)]
  have hδ : 1 - r = Real.exp (-L) := by dsimp [r]; ring
  have hub_exp : ∀ z : Fin n → ℂ, ‖cornerDensity hn r z‖ ≤ Real.exp (2 * (n : ℝ) * L) := by
    intro z
    have hb := (cornerDensity_bounds hn hr0 hr1 z).2
    rw [hδ, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg] at hb
    have h2_le : (2 : ℝ) ^ (n - 1) ≤ Real.exp L := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ^ (n - 1) ≤ (Real.exp 1) ^ (n - 1) :=
            pow_le_pow_left₀ zero_le_two he2 (n - 1)
        _ = Real.exp ((n - 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp L := by
            apply Real.exp_le_exp.mpr
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            linarith
    have hcast : -(((2 * n - 1 : ℕ) : ℝ) * -L) = (2 * (n : ℝ) - 1) * L := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    calc ‖cornerDensity hn r z‖
        ≤ 2 ^ (n - 1) * Real.exp (-(((2 * n - 1 : ℕ) : ℝ) * -L)) := hb
      _ ≤ Real.exp L * Real.exp ((2 * (n : ℝ) - 1) * L) := by
          rw [hcast]
          exact mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
      _ = Real.exp (2 * (n : ℝ) * L) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hpsi_top : 0 ≤ ψ (Real.exp (2 * (n : ℝ) * L)) := hψ_nn _ (Real.exp_pos _).le
  calc (∫⁻ z : Fin n → ℂ,
          ENNReal.ofReal (‖cornerDensity hn r z‖ * ψ ‖cornerDensity hn r z‖)
          ∂PolydiscMoments.surface n)
      ≤ ∫⁻ z : Fin n → ℂ,
          ENNReal.ofReal (ψ (Real.exp (2 * (n : ℝ) * L))) * ‖cornerDensity hn r z‖ₑ
          ∂PolydiscMoments.surface n := by
        refine lintegral_mono (fun z => ?_)
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hpsi_top, mul_comm]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right
          (hψ_mono (norm_nonneg _) (Real.exp_pos _).le (hub_exp z)) (norm_nonneg _)
    _ = ENNReal.ofReal (ψ (Real.exp (2 * (n : ℝ) * L))) *
          ∫⁻ z : Fin n → ℂ, ‖cornerDensity hn r z‖ₑ ∂PolydiscMoments.surface n :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (ψ (Real.exp (2 * (n : ℝ) * L))) := by
        rw [(cornerDensity_integral_norm_eq_one hn hr0 hr1).2, mul_one]

/-- **Theorem 1.1(3a) (Strong-`L^1` Optimality at Exponent `n` — General `ψ = o((log⁺ t)^n)`):**
For every `n ≥ 2`, every non-decreasing `ψ : ℝ → ℝ` with `ψ(t) ≥ 0` (`t ≥ 0`) and
`ψ(t) / (log⁺ t)^n → 0` as `t → ∞`, and every `C ≥ 0`, there exists a bounded function `f` on `∂𝔻^n`
whose Szegő projection `g = P_s f` satisfies `‖g‖_{L^1(∂𝔻^n)} > C (1 + ∫ ‖f‖ ψ(‖f‖) dσ)`. -/
theorem polydisc_strong_L1_psi_sharp {n : ℕ} (hn : 2 ≤ n)
    {ψ : ℝ → ℝ} (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t) (hψ_mono : MonotoneOn ψ (Ici 0))
    (hψ_sub : Tendsto (fun t : ℝ => ψ t / (Real.posLog t) ^ n) atTop (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ f g : L2 n,
      g = (SzegoSection.hardy n).starProjection f ∧
      (∃ B : ℝ, ∀ᵐ z ∂PolydiscMoments.surface n, ‖f z‖ ≤ B) ∧
      ENNReal.ofReal C *
          (1 + ∫⁻ z, ENNReal.ofReal (‖f z‖ * ψ ‖f z‖) ∂PolydiscMoments.surface n) <
        ∫⁻ z, ‖g z‖ₑ ∂PolydiscMoments.surface n := by
  let c_tilde : ℝ := coneGamma n / (2 * (n : ℝ))
  have hc_pos : 0 < c_tilde := by dsimp [c_tilde]; positivity [coneGamma_pos n]
  let eps : ℝ := c_tilde / (2 * (C + 1) * (2 * (n : ℝ)) ^ n)
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have hev := (Metric.tendsto_atTop.mp hψ_sub eps heps_pos)
  obtain ⟨T0, hT0⟩ := hev
  let L0 : ℝ := max (max (n : ℝ) (cornerScaleThreshold n))
    (max (Real.log (max 2 T0)) (((2 * (C + 1) / c_tilde) + 1)))
  have hL_n : (n : ℝ) ≤ L0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL_th : cornerScaleThreshold n ≤ L0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL_T0 : Real.log (max 2 T0) ≤ L0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_C : (2 * (C + 1) / c_tilde) + 1 ≤ L0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL1 : 1 ≤ L0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let t_test : ℝ := Real.exp (2 * (n : ℝ) * L0)
  have ht_ge_T0 : T0 ≤ t_test := by
    calc T0 ≤ max 2 T0 := le_max_right _ _
      _ = Real.exp (Real.log (max 2 T0)) := (Real.exp_log (lt_of_lt_of_le zero_lt_two (le_max_left _ _))).symm
      _ ≤ Real.exp L0 := Real.exp_le_exp.mpr hL_T0
      _ ≤ Real.exp (2 * (n : ℝ) * L0) := by
          apply Real.exp_le_exp.mpr
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
  have ht_ge1 : (1 : ℝ) ≤ |t_test| := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.one_le_exp (by positivity)
  have hposLog_t : Real.posLog t_test = 2 * (n : ℝ) * L0 := by
    rw [Real.posLog_eq_log ht_ge1, Real.log_exp]
  have hsmall_psi : ψ t_test < (c_tilde / (2 * (C + 1))) * L0 ^ n := by
    have hd := hT0 t_test ht_ge_T0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (hψ_nn _ (Real.exp_pos _).le) (pow_nonneg Real.posLog_nonneg n)),
      hposLog_t, mul_pow] at hd
    have hpos_den : 0 < (2 * (n : ℝ)) ^ n * L0 ^ n := by positivity
    have hlt := (div_lt_iff₀ hpos_den).mp hd
    dsimp [eps] at hlt
    have hne2n : ((2 * (n : ℝ)) ^ n : ℝ) ≠ 0 := by positivity
    have hrhs : c_tilde / (2 * (C + 1) * (2 * (n : ℝ)) ^ n) * ((2 * (n : ℝ)) ^ n * L0 ^ n) =
        (c_tilde / (2 * (C + 1))) * L0 ^ n := by
      field_simp [hne2n]
    linarith
  have hL_pow_ge : L0 ≤ L0 ^ n := by
    calc L0 = L0 ^ 1 := (pow_one L0).symm
      _ ≤ L0 ^ n := pow_le_pow_right₀ hL1 (by omega)
  have hC_lt : C * (1 + ψ t_test) < c_tilde * L0 ^ n := by
    have h1 : C * 1 < (c_tilde / 2) * L0 ^ n := by
      have h2 : 2 * C < c_tilde * L0 := by
        have h3 : 2 * (C + 1) < c_tilde * L0 := by
          have := (div_lt_iff₀ hc_pos).mp (by linarith : 2 * (C + 1) / c_tilde < L0)
          linarith
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hL_pow_ge hc_pos.le]
    have h2 : C * ψ t_test ≤ (c_tilde / 2) * L0 ^ n := by
      calc C * ψ t_test ≤ C * ((c_tilde / (2 * (C + 1))) * L0 ^ n) :=
            mul_le_mul_of_nonneg_left hsmall_psi.le hC
        _ ≤ (C + 1) * ((c_tilde / (2 * (C + 1))) * L0 ^ n) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (c_tilde / 2) * L0 ^ n := by
            have hne : (C + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    linarith
  let r : ℝ := 1 - Real.exp (-L0)
  obtain ⟨he4, he_ang⟩ := exp_neg_le_coneAngle_sq hn hL_th
  have hr34 : 3 / 4 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by dsimp [r]; linarith [Real.exp_pos (-L0)]
  have hδ : 1 - r = Real.exp (-L0) := by dsimp [r]; ring
  let f : L2 n := cornerDatum hn hr0 hr1
  let g : L2 n := (SzegoSection.hardy n).starProjection f
  have hfae := cornerDatum_ae hn hr0 hr1
  refine ⟨f, g, rfl, ⟨2 ^ (n - 1) / (1 - r) ^ (2 * n - 1), ?_⟩, ?_⟩
  · filter_upwards [hfae] with z hz
    rw [hz]
    exact (cornerDensity_bounds hn hr0 hr1 z).2
  · have hmod_eq : (∫⁻ z, ENNReal.ofReal (‖f z‖ * ψ ‖f z‖) ∂PolydiscMoments.surface n) =
        ∫⁻ z, ENNReal.ofReal (‖cornerDensity hn r z‖ * ψ ‖cornerDensity hn r z‖)
          ∂PolydiscMoments.surface n := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfae] with z hz
      rw [hz]
    have hmod := cornerDensity_psi_modular_le hn hL_n hψ_nn hψ_mono
    have hker := cornerProjection_L1_lower hn hr34 hr1 (by rwa [hδ])
    have hlog : Real.log (1 / (1 - r)) = L0 := by
      rw [hδ, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog] at hker
    rw [hmod_eq]
    calc ENNReal.ofReal C *
          (1 + ∫⁻ z, ENNReal.ofReal (‖cornerDensity hn r z‖ * ψ ‖cornerDensity hn r z‖)
            ∂PolydiscMoments.surface n)
        ≤ ENNReal.ofReal C * (1 + ENNReal.ofReal (ψ t_test)) := by gcongr
      _ = ENNReal.ofReal (C * (1 + ψ t_test)) := by
          rw [ENNReal.ofReal_mul hC,
            ENNReal.ofReal_add zero_le_one (hψ_nn _ (Real.exp_pos _).le), ENNReal.ofReal_one]
      _ < ENNReal.ofReal (c_tilde * L0 ^ n) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hC_lt
      _ ≤ ∫⁻ z, ‖g z‖ₑ ∂PolydiscMoments.surface n := hker

/-- **Corollary (`L(log⁺ L)^β` Strong-`L^1` Unboundedness for All `0 ≤ β < n`):**
Specializes `polydisc_strong_L1_psi_sharp` to `ψ(t) = (log⁺ t)^β` (`0 ≤ β < n`), yielding both
modular unboundedness and homogeneous Luxemburg norm unboundedness on `L(1 + log⁺ L)^β(∂𝔻^n)`. -/
theorem polydisc_log_exponent_sharp {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβn : β < (n : ℝ)) (C : ℝ) (hC : 0 ≤ C) :
    (∃ f g : L2 n,
      g = (SzegoSection.hardy n).starProjection f ∧
      (∃ B : ℝ, ∀ᵐ z ∂PolydiscMoments.surface n, ‖f z‖ ≤ B) ∧
      ENNReal.ofReal C *
          (1 + ∫⁻ z, ENNReal.ofReal (‖f z‖ * (Real.posLog ‖f z‖) ^ β)
            ∂PolydiscMoments.surface n) <
        ∫⁻ z, ‖g z‖ₑ ∂PolydiscMoments.surface n) ∧
    (∃ f g : L2 n,
      g = (SzegoSection.hardy n).starProjection f ∧
      (∃ B : ℝ, ∀ᵐ z ∂PolydiscMoments.surface n, ‖f z‖ ≤ B) ∧
      ENNReal.ofReal (C * sInf {lam : ℝ | 0 < lam ∧
          (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ β
            ∂PolydiscMoments.surface n) ≤ 1}) <
        ∫⁻ z, ‖g z‖ₑ ∂PolydiscMoments.surface n) := by
  let ψ : ℝ → ℝ := fun t => (Real.posLog t) ^ β
  have hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t := fun _ _ => Real.rpow_nonneg Real.posLog_nonneg β
  have hψ_mono : MonotoneOn ψ (Ici 0) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow Real.posLog_nonneg
      (Real.posLog_le_posLog (by linarith [mem_Ici.mp ha]) hab) hβ0
  have hψ_sub : Tendsto (fun t : ℝ => ψ t / (Real.posLog t) ^ n) atTop (𝓝 0) := by
    have hpow_neg : Tendsto (fun u : ℝ => u ^ (β - (n : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < (n : ℝ) - β)
        |>.congr (fun u => by congr 1; ring)
    have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hcomp := hpow_neg.comp hlog_top
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with t ht
    have ht1 : (1 : ℝ) ≤ |t| := by
      rw [abs_of_pos (lt_trans (Real.exp_pos 1) ht)]
      exact (Real.one_le_exp zero_le_one).trans ht.le
    have hlog_pos : 0 < Real.log t :=
      Real.log_pos (lt_trans (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1) ht)
    dsimp [ψ]
    rw [Real.posLog_eq_log ht1, ← Real.rpow_natCast, ← Real.rpow_sub hlog_pos]
  have hpart1 := polydisc_strong_L1_psi_sharp hn hψ_nn hψ_mono hψ_sub C hC
  refine ⟨hpart1, ?_⟩
  -- Deduce Luxemburg norm unboundedness from modular unboundedness with inflated constant
  let M0 : ℝ := 2 * (n : ℝ) * Real.pi ^ n
  let C_big : ℝ := C * ((2 : ℝ) ^ (n : ℝ) * (M0 * Real.exp 1 + 2)) + 1
  obtain ⟨f, g, hgf, ⟨B, hB⟩, hbig⟩ :=
    polydisc_strong_L1_psi_sharp hn hψ_nn hψ_mono hψ_sub C_big (by dsimp [C_big, M0]; positivity)
  refine ⟨f, g, hgf, ⟨B, hB⟩, ?_⟩
  -- Bound `sInf {lam > 0 | ∫ (‖f‖/lam) (1 + log⁺(‖f‖/lam))^β ≤ 1}` explicitly by `λ_0 ≥ 1`
  have hf_int_phi : Integrable
      (fun z : Fin n → ℂ => ‖f z‖ * (1 + Real.posLog ‖f z‖) ^ β) (PolydiscMoments.surface n) := by
    have hB0 : 0 ≤ max 1 B := le_trans zero_le_one (le_max_left _ _)
    have hc1 : Continuous (fun t : ℝ => t * (1 + Real.posLog t) ^ β) :=
      continuous_id.mul ((continuous_const.add Real.continuous_posLog).rpow_const (fun _ => Or.inr hβ0))
    refine MemLp.integrable (q := 1) le_rfl (MemLp.of_bound
      (hc1.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm)
      ((max 1 B) * (1 + Real.posLog (max 1 B)) ^ β) ?_)
    filter_upwards [hB] with z hz
    have hzb : ‖f z‖ ≤ max 1 B := hz.trans (le_max_right _ _)
    have hp1 : 0 ≤ 1 + Real.posLog ‖f z‖ := by linarith [Real.posLog_nonneg (x := ‖f z‖)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hp1 β))]
    exact mul_le_mul hzb
      (Real.rpow_le_rpow hp1
        (add_le_add_right (Real.posLog_le_posLog (by linarith [norm_nonneg (f z)]) hzb) 1) hβ0)
      (Real.rpow_nonneg hp1 β) hB0
  let I_phi : ℝ := ∫ z, ‖f z‖ * (1 + Real.posLog ‖f z‖) ^ β ∂PolydiscMoments.surface n
  let lam0 : ℝ := max 1 I_phi
  have hlam0_ge1 : 1 ≤ lam0 := le_max_left _ _
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le zero_lt_one hlam0_ge1
  have hlam0_mem : lam0 ∈ {lam : ℝ | 0 < lam ∧
      (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ β
        ∂PolydiscMoments.surface n) ≤ 1} := by
    refine ⟨hlam0_pos, ?_⟩
    have hpnt : ∀ z : Fin n → ℂ,
        (‖f z‖ / lam0) * (1 + Real.posLog (‖f z‖ / lam0)) ^ β ≤
          (‖f z‖ * (1 + Real.posLog ‖f z‖) ^ β) / lam0 := by
      intro z
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hlam0_pos.le
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hp1 : 0 ≤ 1 + Real.posLog (‖f z‖ / lam0) := by
        linarith [Real.posLog_nonneg (x := ‖f z‖ / lam0)]
      exact Real.rpow_le_rpow hp1
        (add_le_add_right (Real.posLog_le_posLog
          (by linarith [div_nonneg (norm_nonneg (f z)) hlam0_pos.le])
          (div_le_self (norm_nonneg _) hlam0_ge1)) 1) hβ0
    have hint_div : Integrable
        (fun z : Fin n → ℂ => (‖f z‖ / lam0) * (1 + Real.posLog (‖f z‖ / lam0)) ^ β)
        (PolydiscMoments.surface n) := by
      have hc_div : Continuous (fun t : ℝ => (t / lam0) * (1 + Real.posLog (t / lam0)) ^ β) :=
        (continuous_id.div_const lam0).mul
          ((continuous_const.add (Real.continuous_posLog.comp (continuous_id.div_const lam0))).rpow_const
            (fun _ => Or.inr hβ0))
      refine (hf_int_phi.div_const lam0).mono'
        (hc_div.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm) ?_
      exact Eventually.of_forall (fun z => by
        have hp1 : 0 ≤ 1 + Real.posLog (‖f z‖ / lam0) := by
          linarith [Real.posLog_nonneg (x := ‖f z‖ / lam0)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) hlam0_pos.le)
          (Real.rpow_nonneg hp1 β))]
        exact hpnt z)
    calc (∫ z, (‖f z‖ / lam0) * (1 + Real.posLog (‖f z‖ / lam0)) ^ β ∂PolydiscMoments.surface n)
        ≤ ∫ z, (‖f z‖ * (1 + Real.posLog ‖f z‖) ^ β) / lam0 ∂PolydiscMoments.surface n :=
          integral_mono hint_div (hf_int_phi.div_const lam0) hpnt
      _ = I_phi / lam0 := integral_div lam0 _
      _ ≤ 1 := (div_le_one hlam0_pos).mpr (le_max_right _ _)
  have hsInf_le : sInf {lam : ℝ | 0 < lam ∧
      (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ β
        ∂PolydiscMoments.surface n) ≤ 1} ≤ lam0 :=
    csInf_le ⟨0, fun _ h => h.1.le⟩ hlam0_mem
  -- Bound `I_phi ≤ 2^n * (M0 * e + 2 * ∫ ‖f‖ (log⁺ ‖f‖)^β)`
  have hf_int_mod : Integrable
      (fun z : Fin n → ℂ => ‖f z‖ * (Real.posLog ‖f z‖) ^ β) (PolydiscMoments.surface n) := by
    have hc_mod : Continuous (fun t : ℝ => t * (Real.posLog t) ^ β) :=
      continuous_id.mul (Real.continuous_posLog.rpow_const (fun _ => Or.inr hβ0))
    refine hf_int_phi.mono'
      (hc_mod.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm) ?_
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg Real.posLog_nonneg β))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow Real.posLog_nonneg (by linarith [Real.posLog_nonneg (x := ‖f z‖)]) hβ0)
        (norm_nonneg _))
  have hpnt_phi : ∀ t : ℝ, 0 ≤ t →
      t * (1 + Real.posLog t) ^ β ≤
        (2 : ℝ) ^ (n : ℝ) * (Real.exp 1 + 2 * (t * (Real.posLog t) ^ β)) := by
    intro t ht
    have h1 : (1 + Real.posLog t) ^ β ≤ (2 : ℝ) ^ β * (1 + (Real.posLog t) ^ β) := by
      have hm : 1 + Real.posLog t ≤ 2 * max 1 (Real.posLog t) := by
        rcases le_total 1 (Real.posLog t) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc (1 + Real.posLog t) ^ β
          ≤ (2 * max 1 (Real.posLog t)) ^ β :=
            Real.rpow_le_rpow (by linarith [Real.posLog_nonneg (x := t)]) hm hβ0
        _ = (2 : ℝ) ^ β * (max 1 (Real.posLog t)) ^ β :=
            Real.mul_rpow zero_le_two (le_trans zero_le_one (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ β * (1 + (Real.posLog t) ^ β) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 (Real.posLog t) with h | h
            · rw [max_eq_right h]
              exact le_add_of_nonneg_left zero_le_one
            · rw [max_eq_left h, Real.one_rpow]
              exact le_add_of_nonneg_right (Real.rpow_nonneg (Real.posLog_nonneg (x := t)) β)
    have h2b : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hβn.le
    have ht_le : t ≤ Real.exp 1 + t * (Real.posLog t) ^ β := by
      by_cases hte : t ≤ Real.exp 1
      · linarith [mul_nonneg ht (Real.rpow_nonneg (Real.posLog_nonneg (x := t)) β)]
      · push_neg at hte
        have hlog1 : 1 ≤ Real.posLog t := by
          rw [Real.posLog_eq_log (by rw [abs_of_nonneg ht]; exact (Real.one_le_exp zero_le_one).trans hte.le),
            ← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) hte.le
        have hrp1 : 1 ≤ (Real.posLog t) ^ β := Real.one_le_rpow hlog1 hβ0
        nlinarith [Real.exp_pos 1]
    calc t * (1 + Real.posLog t) ^ β
        ≤ t * ((2 : ℝ) ^ (n : ℝ) * (1 + (Real.posLog t) ^ β)) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_right h2b
              (by linarith [Real.rpow_nonneg (Real.posLog_nonneg (x := t)) β]))) ht
      _ = (2 : ℝ) ^ (n : ℝ) * (t + t * (Real.posLog t) ^ β) := by ring
      _ ≤ (2 : ℝ) ^ (n : ℝ) * (Real.exp 1 + 2 * (t * (Real.posLog t) ^ β)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  let I_mod : ℝ := ∫ z, ‖f z‖ * (Real.posLog ‖f z‖) ^ β ∂PolydiscMoments.surface n
  have hI_mod_nn : 0 ≤ I_mod :=
    integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg Real.posLog_nonneg β))
  have hI_phi_le : I_phi ≤ (2 : ℝ) ^ (n : ℝ) * (M0 * Real.exp 1 + 2 * I_mod) := by
    have hdom_int : Integrable
        (fun z : Fin n → ℂ => (2 : ℝ) ^ (n : ℝ) * (Real.exp 1 + 2 * (‖f z‖ * (Real.posLog ‖f z‖) ^ β)))
        (PolydiscMoments.surface n) :=
      ((integrable_const (Real.exp 1)).add (hf_int_mod.const_mul 2)).const_mul _
    have hm := integral_mono hf_int_phi hdom_int (fun z => hpnt_phi ‖f z‖ (norm_nonneg _))
    rw [integral_const_mul, integral_add (integrable_const _) (hf_int_mod.const_mul 2),
      integral_const, smul_eq_mul, surface_real_univ, integral_const_mul] at hm
    exact hm
  have hlam0_ub : C * lam0 < C_big * (1 + I_mod) := by
    have hM0_pos : 0 < M0 := by dsimp [M0]; positivity
    have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) :=
      Real.one_le_rpow one_le_two (by positivity)
    have hlam0_le : lam0 ≤ (2 : ℝ) ^ (n : ℝ) * (M0 * Real.exp 1 + 2) * (1 + I_mod) := by
      refine max_le ?_ ?_
      · have : (1 : ℝ) ≤ M0 * Real.exp 1 + 2 := by nlinarith [Real.exp_pos 1]
        nlinarith [mul_le_mul h2n_ge1 this zero_le_one (by positivity)]
      · have hstep : M0 * Real.exp 1 + 2 * I_mod ≤ (M0 * Real.exp 1 + 2) * (1 + I_mod) := by
          nlinarith [mul_nonneg hM0_pos.le (Real.exp_pos 1).le]
        calc I_phi
            ≤ (2 : ℝ) ^ (n : ℝ) * (M0 * Real.exp 1 + 2 * I_mod) := hI_phi_le
          _ ≤ (2 : ℝ) ^ (n : ℝ) * ((M0 * Real.exp 1 + 2) * (1 + I_mod)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (2 : ℝ) ^ (n : ℝ) * (M0 * Real.exp 1 + 2) * (1 + I_mod) := by ring
    dsimp [C_big]
    nlinarith [mul_le_mul_of_nonneg_left hlam0_le hC]
  have hlin_mod : (∫⁻ z, ENNReal.ofReal (‖f z‖ * (Real.posLog ‖f z‖) ^ β)
      ∂PolydiscMoments.surface n) = ENNReal.ofReal I_mod :=
    (ofReal_integral_eq_lintegral_ofReal hf_int_mod
      (Eventually.of_forall (fun _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg Real.posLog_nonneg β)))).symm
  rw [hlin_mod] at hbig
  calc ENNReal.ofReal (C * sInf {lam : ℝ | 0 < lam ∧
          (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ β
            ∂PolydiscMoments.surface n) ≤ 1})
      ≤ ENNReal.ofReal (C * lam0) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsInf_le hC)
    _ < ENNReal.ofReal (C_big * (1 + I_mod)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by dsimp [C_big, M0]; positivity)).mpr hlam0_ub
    _ = ENNReal.ofReal C_big * (1 + ENNReal.ofReal I_mod) := by
        rw [ENNReal.ofReal_mul (by dsimp [C_big, M0]; positivity),
          ENNReal.ofReal_add zero_le_one hI_mod_nn, ENNReal.ofReal_one]
    _ < ∫⁻ z, ‖g z‖ₑ ∂PolydiscMoments.surface n := hbig

/-! ## 5. Weak-`L^1` Box-Simplex Lower Bound (`eq. (1.23)`) & Weak-`L^1` Failure Below `n - 1` -/

/-- Threshold `L_weak(n)` ensuring all box-simplex constraints `(1.22)` hold simultaneously. -/
def weakBoxThreshold (n : ℕ) : ℝ :=
  max (32 * (n : ℝ)) (max (4 + 4 * Real.log (coneSep n)) (4 * Real.log (4 * coneSep n)))

private def faceZeroSplit2 (m : ℕ) :
    (Fin (m + 2) → ℂ) ≃ᵐ ℂ × (ℂ × (Fin m → ℂ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℂ) 0).trans
    ((MeasurableEquiv.refl ℂ).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0))

private theorem faceZeroSplit2_measurePreserving (m : ℕ) :
    MeasurePreserving (faceZeroSplit2 m)
      (PolydiscMoments.face (0 : Fin (m + 2)))
      (PolydiscMoments.circle.prod
        (PolydiscMoments.disk.prod (Measure.pi (fun _ : Fin m => PolydiscMoments.disk)))) := by
  unfold faceZeroSplit2
  exact ((MeasurePreserving.id PolydiscMoments.circle).prod
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => PolydiscMoments.disk) 0)).comp
      face_zero_split

private theorem faceZeroSplit2_symm_zero {m : ℕ} (w0 : ℂ) (q : ℂ × (Fin m → ℂ)) :
    (faceZeroSplit2 m).symm (w0, q) 0 = w0 := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℂ) 0).symm
    (w0, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm q) 0 = w0
  simp

private theorem faceZeroSplit2_symm_one {m : ℕ} (w0 : ℂ) (q : ℂ × (Fin m → ℂ)) :
    (faceZeroSplit2 m).symm (w0, q) 1 = q.1 := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℂ) 0).symm
    (w0, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm q)
      (0 : Fin (m + 1)).succ = q.1
  simp

private theorem faceZeroSplit2_symm_rest {m : ℕ} (w0 : ℂ) (q : ℂ × (Fin m → ℂ)) (j : Fin m) :
    (faceZeroSplit2 m).symm (w0, q) j.succ.succ = q.2 j := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℂ) 0).symm
    (w0, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm q) j.succ.succ = q.2 j
  simp

private theorem prod_erase_zero_eq {m : ℕ} (g : Fin (m + 2) → ℝ) :
    (∏ i ∈ Finset.univ.erase (0 : Fin (m + 2)), g i) =
      g 1 * ∏ j : Fin m, g j.succ.succ := by
  have her1 : Finset.univ.erase (0 : Fin (m + 2)) =
      Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun hne => ⟨i.pred hne, Fin.succ_pred i hne⟩,
      fun ⟨k, hk⟩ => hk ▸ Fin.succ_ne_zero k⟩
  rw [her1, Finset.prod_map]
  dsimp only [Function.Embedding.coeFn_mk]
  rw [Fin.prod_univ_succ]
  rfl

private def weakBoxP (m : ℕ) (θ : ℝ) (u : Fin m → ℂ) : ℝ :=
  θ * ∏ j : Fin m, (1 - (u j).re) ^ 2

private def weakBoxAFib (m : ℕ) (L θ : ℝ) (u : Fin m → ℂ) : ℝ :=
  Real.sqrt (((1 / 4 : ℝ) * Real.exp (-3 * L / 4)) / weakBoxP m θ u)

private def weakBoxBFib (m : ℕ) (L θ : ℝ) (u : Fin m → ℂ) : ℝ :=
  Real.sqrt (((3 / 4 : ℝ) * Real.exp (-3 * L / 4)) / weakBoxP m θ u)

private def weakBoxFn (m : ℕ) (L θ_lo θ_hi s_mid_lo s_mid_hi : ℝ)
    (θ : ℝ) (q : ℂ × (Fin m → ℂ)) : ℝ≥0∞ :=
  if θ ∈ Icc θ_lo θ_hi ∧
      (∀ j : Fin m, s_mid_lo ≤ 1 - (q.2 j).re ∧
        1 - (q.2 j).re ≤ s_mid_hi ∧ |(q.2 j).im| ≤ 1 - (q.2 j).re) then
    ENNReal.ofReal (fiberAreaFn (weakBoxAFib m L θ q.2) (weakBoxBFib m L θ q.2) q.1)
  else 0

private theorem measurable_uncurry_weakBoxFn (m : ℕ) (L θ_lo θ_hi s_mid_lo s_mid_hi : ℝ) :
    Measurable (Function.uncurry (weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi)) := by
  have hset1 : MeasurableSet {p : ℝ × (ℂ × (Fin m → ℂ)) | p.1 ∈ Icc θ_lo θ_hi ∧
      ∀ j : Fin m, s_mid_lo ≤ 1 - (p.2.2 j).re ∧
        1 - (p.2.2 j).re ≤ s_mid_hi ∧ |(p.2.2 j).im| ≤ 1 - (p.2.2 j).re} := by
    have hsub1 : MeasurableSet {p : ℝ × (ℂ × (Fin m → ℂ)) | p.1 ∈ Icc θ_lo θ_hi} :=
      (isClosed_Icc.preimage continuous_fst).measurableSet
    have hsub2 : MeasurableSet {p : ℝ × (ℂ × (Fin m → ℂ)) |
        ∀ j : Fin m, s_mid_lo ≤ 1 - (p.2.2 j).re ∧
          1 - (p.2.2 j).re ≤ s_mid_hi ∧ |(p.2.2 j).im| ≤ 1 - (p.2.2 j).re} := by
      have heq_i : {p : ℝ × (ℂ × (Fin m → ℂ)) |
          ∀ j : Fin m, s_mid_lo ≤ 1 - (p.2.2 j).re ∧
            1 - (p.2.2 j).re ≤ s_mid_hi ∧ |(p.2.2 j).im| ≤ 1 - (p.2.2 j).re} =
          ⋂ j : Fin m, {p | s_mid_lo ≤ 1 - (p.2.2 j).re ∧
            1 - (p.2.2 j).re ≤ s_mid_hi ∧ |(p.2.2 j).im| ≤ 1 - (p.2.2 j).re} := by
        ext p; simp
      rw [heq_i]
      refine MeasurableSet.iInter (fun j => ?_)
      have hj_re : Continuous (fun p : ℝ × (ℂ × (Fin m → ℂ)) => (p.2.2 j).re) :=
        Complex.continuous_re.comp ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
      have hj_im : Continuous (fun p : ℝ × (ℂ × (Fin m → ℂ)) => (p.2.2 j).im) :=
        Complex.continuous_im.comp ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
      exact ((isClosed_le continuous_const (continuous_const.sub hj_re)).inter
        ((isClosed_le (continuous_const.sub hj_re) continuous_const).inter
          (isClosed_le hj_im.abs (continuous_const.sub hj_re)))).measurableSet
    exact hsub1.inter hsub2
  have hP_cont : Continuous (fun p : ℝ × (ℂ × (Fin m → ℂ)) => weakBoxP m p.1 p.2.2) := by
    unfold weakBoxP
    have hprod_c : ∀ s : Finset (Fin m),
        Continuous (fun p : ℝ × (ℂ × (Fin m → ℂ)) => ∏ j ∈ s, (1 - (p.2.2 j).re) ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((continuous_const.sub (Complex.continuous_re.comp
          ((continuous_apply a).comp (continuous_snd.comp continuous_snd)))).pow 2).mul ih
    exact continuous_fst.mul (hprod_c Finset.univ)
  have ha_meas : Measurable (fun p : ℝ × (ℂ × (Fin m → ℂ)) => weakBoxAFib m L p.1 p.2.2) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.div hP_cont.measurable)
  have hb_meas : Measurable (fun p : ℝ × (ℂ × (Fin m → ℂ)) => weakBoxBFib m L p.1 p.2.2) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.div hP_cont.measurable)
  have hfib_re : Continuous (fun p : ℝ × (ℂ × (Fin m → ℂ)) => (p.2.1).re) :=
    Complex.continuous_re.comp (continuous_fst.comp continuous_snd)
  have hfib_im : Continuous (fun p : ℝ × (ℂ × (Fin m → ℂ)) => (p.2.1).im) :=
    Complex.continuous_im.comp (continuous_fst.comp continuous_snd)
  have hset2 : MeasurableSet {p : ℝ × (ℂ × (Fin m → ℂ)) |
      weakBoxAFib m L p.1 p.2.2 ≤ 1 - (p.2.1).re ∧
      1 - (p.2.1).re ≤ weakBoxBFib m L p.1 p.2.2 ∧
      |(p.2.1).im| ≤ 1 - (p.2.1).re} :=
    ((measurableSet_le ha_meas (measurable_const.sub hfib_re.measurable)).inter
      ((measurableSet_le (measurable_const.sub hfib_re.measurable) hb_meas).inter
        (measurableSet_le hfib_im.abs.measurable (measurable_const.sub hfib_re.measurable))))
  let S1 : Set (ℝ × (ℂ × (Fin m → ℂ))) := {p | p.1 ∈ Icc θ_lo θ_hi ∧
    ∀ j : Fin m, s_mid_lo ≤ 1 - (p.2.2 j).re ∧
      1 - (p.2.2 j).re ≤ s_mid_hi ∧ |(p.2.2 j).im| ≤ 1 - (p.2.2 j).re}
  let S2 : Set (ℝ × (ℂ × (Fin m → ℂ))) := {p |
    weakBoxAFib m L p.1 p.2.2 ≤ 1 - (p.2.1).re ∧
    1 - (p.2.1).re ≤ weakBoxBFib m L p.1 p.2.2 ∧
    |(p.2.1).im| ≤ 1 - (p.2.1).re}
  have hun : Function.uncurry (weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi) =
      (S1 ∩ S2).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    change weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi p.1 p.2 =
      (S1 ∩ S2).indicator (fun _ => (1 : ℝ≥0∞)) p
    unfold weakBoxFn fiberAreaFn
    by_cases h1 : p ∈ S1
    · by_cases h2 : p ∈ S2
      · have hm : p ∈ S1 ∩ S2 := ⟨h1, h2⟩
        rw [Set.indicator_of_mem hm]
        dsimp [S1, S2] at h1 h2
        rw [if_pos h1, if_pos h2, ENNReal.ofReal_one]
      · have hm : p ∉ S1 ∩ S2 := fun hc => h2 hc.2
        rw [Set.indicator_of_notMem hm]
        dsimp [S1, S2] at h1 h2
        rw [if_pos h1, if_neg h2, ENNReal.ofReal_zero]
    · have hm : p ∉ S1 ∩ S2 := fun hc => h1 hc.1
      rw [Set.indicator_of_notMem hm]
      dsimp [S1] at h1
      rw [if_neg h1]
  rw [hun]
  exact measurable_const.indicator (hset1.inter hset2)

private theorem weakBoxP_bounds {m : ℕ} {L : ℝ} (hn : 2 ≤ m + 2)
    (hL : weakBoxThreshold (m + 2) ≤ L) :
    let N := m + 2
    let Δ : ℝ := L / (16 * (N : ℝ))
    let θ_lo : ℝ := Real.exp (-(L / 2 + Δ))
    let θ_hi : ℝ := Real.exp (-(L / 2))
    let s_mid_lo : ℝ := Real.exp (-((L / (8 * (N : ℝ)) + Δ) / 2))
    let s_mid_hi : ℝ := Real.exp (-((L / (8 * (N : ℝ))) / 2))
    ∀ (θ : ℝ) (u : Fin m → ℂ),
      θ ∈ Icc θ_lo θ_hi →
      (∀ j : Fin m, s_mid_lo ≤ 1 - (u j).re ∧ 1 - (u j).re ≤ s_mid_hi ∧ |(u j).im| ≤ 1 - (u j).re) →
      Real.exp (-11 * L / 16) ≤ weakBoxP m θ u ∧
        weakBoxP m θ u ≤ Real.exp (-L / 2) ∧
        coneSep N * θ ≤ weakBoxAFib m L θ u ∧
        weakBoxAFib m L θ u ≤ weakBoxBFib m L θ u ∧
        weakBoxBFib m L θ u ≤ 1 / 2 := by
  intro N Δ θ_lo θ_hi s_mid_lo s_mid_hi θ u hθ hu
  have hL_32n : 32 * (N : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hL_ang : 4 * Real.log (4 * coneSep N) ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have hL_pos : 0 < L := by linarith
  have hs_mid_pos : 0 < s_mid_lo := Real.exp_pos _
  have hs_mid_half : s_mid_hi ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    have hL8N : 4 ≤ L / (8 * (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hexp1 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h4
    calc s_mid_hi = Real.exp (-(L / (8 * (N : ℝ))) / 2) := by dsimp [s_mid_hi]; ring_nf
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (Real.exp_pos _) hθ.1
  have hprod_lo : Real.exp (-(m : ℝ) * (L / (8 * (N : ℝ)) + Δ)) ≤
      ∏ j : Fin m, (1 - (u j).re) ^ 2 := by
    have hexp_sq : s_mid_lo ^ 2 = Real.exp (-(L / (8 * (N : ℝ)) + Δ)) := by
      dsimp [s_mid_lo]
      rw [← Real.exp_nat_mul]
      exact congrArg Real.exp (by ring)
    calc Real.exp (-(m : ℝ) * (L / (8 * (N : ℝ)) + Δ))
        = (Real.exp (-(L / (8 * (N : ℝ)) + Δ))) ^ m := by
          rw [← Real.exp_nat_mul]
          exact congrArg Real.exp (by ring)
      _ = ∏ _j : Fin m, s_mid_lo ^ 2 := by rw [← hexp_sq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin m, (1 - (u j).re) ^ 2 := by
          gcongr with j
          exact (hu j).1
  have hprod_le1 : (∏ j : Fin m, (1 - (u j).re) ^ 2) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun j _ => ?_)
    have h1 : 1 - (u j).re ≤ 1 / 2 := (hu j).2.1.trans hs_mid_half
    have h0 : 0 ≤ 1 - (u j).re := hs_mid_pos.le.trans (hu j).1
    nlinarith
  have hP_lo : Real.exp (-11 * L / 16) ≤ weakBoxP m θ u := by
    unfold weakBoxP
    have hmul := mul_le_mul hθ.1 hprod_lo (Real.exp_pos _).le hθ0.le
    rw [← Real.exp_add] at hmul
    refine le_trans ?_ hmul
    apply Real.exp_le_exp.mpr
    dsimp [Δ]
    have h3m1_le : 3 * (m : ℝ) + 1 ≤ 3 * (N : ℝ) := by
      have hmN : (N : ℝ) = (m : ℝ) + 2 := by dsimp [N]; push_cast; ring
      linarith
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hexp_id : -(L / 2 + L / (16 * (N : ℝ))) + -(m : ℝ) * (L / (8 * (N : ℝ)) + L / (16 * (N : ℝ))) =
        -(L / 2) - ((3 * (m : ℝ) + 1) * (L / (16 * (N : ℝ)))) := by ring
    have hstep : (3 * (m : ℝ) + 1) * (L / (16 * (N : ℝ))) ≤ 3 * L / 16 := by
      calc (3 * (m : ℝ) + 1) * (L / (16 * (N : ℝ)))
          ≤ (3 * (N : ℝ)) * (L / (16 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right h3m1_le (by positivity)
        _ = 3 * L / 16 := by field_simp [hN_ne]
    rw [hexp_id]
    linarith
  have hP_hi : weakBoxP m θ u ≤ Real.exp (-L / 2) := by
    unfold weakBoxP
    calc θ * ∏ j : Fin m, (1 - (u j).re) ^ 2
        ≤ θ_hi * 1 := mul_le_mul hθ.2 hprod_le1 (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (Real.exp_pos _).le
      _ = Real.exp (-L / 2) := by
          rw [mul_one]
          dsimp [θ_hi]
          exact congrArg Real.exp (by ring)
  have hP_pos : 0 < weakBoxP m θ u := lt_of_lt_of_le (Real.exp_pos _) hP_lo
  have ha_ge_Mθ : coneSep N * θ ≤ weakBoxAFib m L θ u := by
    unfold weakBoxAFib
    have hM_pos : 0 < coneSep N := coneSep_pos hn
    have hsq_goal : (coneSep N * θ) ^ 2 ≤ ((1 / 4 : ℝ) * Real.exp (-3 * L / 4)) / weakBoxP m θ u := by
      rw [le_div_iff₀ hP_pos]
      have hθ_sq : θ ^ 2 ≤ Real.exp (-L) := by
        calc θ ^ 2 ≤ θ_hi ^ 2 := pow_le_pow_left₀ hθ0.le hθ.2 2
          _ = Real.exp (-L) := by
              dsimp [θ_hi]
              rw [← Real.exp_nat_mul]
              exact congrArg Real.exp (by ring)
      have hlhs : (coneSep N * θ) ^ 2 * weakBoxP m θ u ≤ (coneSep N) ^ 2 * Real.exp (-3 * L / 2) := by
        calc (coneSep N * θ) ^ 2 * weakBoxP m θ u
            = (coneSep N) ^ 2 * (θ ^ 2 * weakBoxP m θ u) := by ring
          _ ≤ (coneSep N) ^ 2 * (Real.exp (-L) * Real.exp (-L / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hθ_sq hP_hi hP_pos.le (Real.exp_pos _).le) (sq_nonneg _)
          _ = (coneSep N) ^ 2 * Real.exp (-3 * L / 2) := by
              rw [← Real.exp_add]
              exact congrArg ((coneSep N) ^ 2 * Real.exp ·) (by ring)
      refine hlhs.trans ?_
      have h4M_sq : 4 * (coneSep N) ^ 2 ≤ Real.exp (3 * L / 4) := by
        have hM16 := coneSep_ge_sixteen hn
        have hcube : 4 * (coneSep N) ^ 2 ≤ (4 * coneSep N) ^ 3 := by nlinarith
        have hexp_cube : (4 * coneSep N) ^ 3 ≤ Real.exp (3 * L / 4) := by
          have h4M_pos : 0 < 4 * coneSep N := by positivity
          rw [← Real.exp_log (pow_pos h4M_pos 3), Real.log_pow]
          apply Real.exp_le_exp.mpr
          push_cast
          linarith [hL_ang]
        exact hcube.trans hexp_cube
      have hmul_e := mul_le_mul_of_nonneg_right h4M_sq (Real.exp_pos (-3 * L / 2)).le
      rw [← Real.exp_add] at hmul_e
      have hsum_e : 3 * L / 4 + -3 * L / 2 = -3 * L / 4 := by ring
      rw [hsum_e] at hmul_e
      linarith
    have hrt := Real.sqrt_le_sqrt hsq_goal
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hab_fib : weakBoxAFib m L θ u ≤ weakBoxBFib m L θ u := by
    unfold weakBoxAFib weakBoxBFib
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le) hP_pos.le)
  have hb_half : weakBoxBFib m L θ u ≤ 1 / 2 := by
    unfold weakBoxBFib
    have hsq_goal : ((3 / 4 : ℝ) * Real.exp (-3 * L / 4)) / weakBoxP m θ u ≤ (1 / 2) ^ 2 := by
      rw [div_le_iff₀ hP_pos]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; nlinarith
      have hL16 : 2 ≤ L / 16 := by linarith
      have hexp_diff : Real.exp (-3 * L / 4) ≤ Real.exp (-2) * Real.exp (-11 * L / 16) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      have hexp_m2 : Real.exp (-2) ≤ 1 / 4 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) he2
      calc (3 / 4 : ℝ) * Real.exp (-3 * L / 4)
          ≤ 1 * (Real.exp (-2) * Real.exp (-11 * L / 16)) := by
            nlinarith [Real.exp_pos (-3 * L / 4)]
        _ ≤ (1 / 4) * weakBoxP m θ u := by
            nlinarith [Real.exp_pos (-11 * L / 16)]
        _ = (1 / 2) ^ 2 * weakBoxP m θ u := by ring
    have hrt := Real.sqrt_le_sqrt hsq_goal
    rwa [Real.sqrt_sq (by norm_num)] at hrt
  exact ⟨hP_lo, hP_hi, ha_ge_Mθ, hab_fib, hb_half⟩

/-- **Quantitative Weak-`L^1` Box-Simplex Distribution Lower Bound (`eq. (1.23)`):**
For every `n ≥ 2` and `L ≥ weakBoxThreshold n`, setting `r = 1 - e^{-L}` and
`λ = coneGamma n * e^{3 L / 4}`, the corner representing witness `f_w` satisfies
`λ σ({z : λ < ‖(P_s f_w)(z)‖}) ≥ (coneGamma n / (2 * (16 n)^{n-1})) * L^{n-1}`. -/
theorem cornerProjection_weak_L1_lower {n : ℕ} (hn : 2 ≤ n) {L : ℝ}
    (hL : weakBoxThreshold n ≤ L) :
    let r : ℝ := 1 - Real.exp (-L)
    let lam : ℝ := coneGamma n * Real.exp (3 * L / 4)
    let proj := (SzegoSection.hardy n).starProjection
      (cornerDatum hn (r := 1 - Real.exp (-L))
        (by linarith [Real.exp_le_one_iff.mpr (by
          have : 32 * (n : ℝ) ≤ L := le_trans (le_max_left _ _) hL
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith : -L ≤ 0)])
        (by linarith [Real.exp_pos (-L)]))
    ENNReal.ofReal ((coneGamma n / (2 * (16 * (n : ℝ)) ^ (n - 1))) * L ^ (n - 1)) ≤
      ENNReal.ofReal lam *
        (PolydiscMoments.surface n) {z : Fin n → ℂ | lam < ‖proj z‖} := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  let N := m + 2
  have hL_32n : 32 * (N : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hL_sep : 4 + 4 * Real.log (coneSep N) ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hL_ang : 4 * Real.log (4 * coneSep N) ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have hL_pos : 0 < L := by linarith
  let r : ℝ := 1 - Real.exp (-L)
  let lam : ℝ := coneGamma N * Real.exp (3 * L / 4)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity [coneGamma_pos N]
  have hr34 : 3 / 4 ≤ r := by
    dsimp [r]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    have hexp_le : Real.exp (-L) ≤ 1 / 4 := by
      calc Real.exp (-L) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
        _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) he2
    linarith
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by dsimp [r]; linarith [Real.exp_pos (-L)]
  let proj := (SzegoSection.hardy N).starProjection (cornerDatum hn hr0 hr1)
  have hae_surf := cornerDatum_projection_norm_ae hn hr0 hr1
  have hface_le : PolydiscMoments.face (0 : Fin N) ≤ PolydiscMoments.surface N :=
    Finset.single_le_sum (f := PolydiscMoments.face) (fun _ _ => Measure.zero_le _) (Finset.mem_univ _)
  let kerSet : Set (Fin N → ℂ) :=
    {z : Fin N → ℂ | lam < ‖szegoSeries (fun i : Fin N => (r : ℂ) * conj (z i))‖}
  have hkerSet_meas : MeasurableSet kerSet := by
    have hser_meas : Measurable (szegoSeries (n := N)) := by
      unfold szegoSeries
      refine measurable_const.mul (Measurable.tsum (fun j => ?_))
      exact measurable_const.mul (Finset.univ.measurable_fun_prod
        (fun i _ => (measurable_pi_apply i).pow_const (j i)))
    refine measurableSet_lt measurable_const (Measurable.norm (hser_meas.comp ?_))
    exact Measurable.of_eval (fun i => measurable_const.mul
      (continuous_conj.measurable.comp (measurable_pi_apply i)))
  have hmeas_le : (PolydiscMoments.face (0 : Fin N)) kerSet ≤
      (PolydiscMoments.surface N) {z : Fin N → ℂ | lam < ‖proj z‖} := by
    have hae_eq : (kerSet : Set (Fin N → ℂ)) =ᵐ[PolydiscMoments.face (0 : Fin N)]
        {z : Fin N → ℂ | lam < ‖proj z‖} := by
      filter_upwards [hae_surf.filter_mono (ae_mono hface_le)] with z hz
      dsimp [kerSet]
      rw [hz]
    calc (PolydiscMoments.face (0 : Fin N)) kerSet
        = (PolydiscMoments.face (0 : Fin N)) {z : Fin N → ℂ | lam < ‖proj z‖} :=
          measure_congr hae_eq
      _ ≤ (PolydiscMoments.surface N) {z : Fin N → ℂ | lam < ‖proj z‖} :=
          hface_le _
  let ν_m : Measure (Fin m → ℂ) := Measure.pi (fun _ : Fin m => PolydiscMoments.disk)
  have hmp_tot : MeasurePreserving (faceZeroSplit2 m)
      (PolydiscMoments.face (0 : Fin N))
      (PolydiscMoments.circle.prod (PolydiscMoments.disk.prod ν_m)) :=
    faceZeroSplit2_measurePreserving m
  let Δ : ℝ := L / (16 * (N : ℝ))
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  let θ_lo : ℝ := Real.exp (-(L / 2 + Δ))
  let θ_hi : ℝ := Real.exp (-(L / 2))
  let s_mid_lo : ℝ := Real.exp (-((L / (8 * (N : ℝ)) + Δ) / 2))
  let s_mid_hi : ℝ := Real.exp (-((L / (8 * (N : ℝ))) / 2))
  have hs_mid_pos : 0 < s_mid_lo := Real.exp_pos _
  have hs_mid_le : s_mid_lo ≤ s_mid_hi := Real.exp_le_exp.mpr (by linarith)
  have hs_mid_half : s_mid_hi ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    have hL8N : 4 ≤ L / (8 * (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hexp1 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h4
    calc s_mid_hi = Real.exp (-(L / (8 * (N : ℝ))) / 2) := by dsimp [s_mid_hi]; ring_nf
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith
  let chart0 : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * I)
  have hchart_cont : Continuous chart0 := by unfold chart0; fun_prop
  have hbox_meas : Measurable (Function.uncurry (weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi)) :=
    measurable_uncurry_weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi
  have hP_bounds := weakBoxP_bounds hn hL
  let kerIndPair : ℂ × (ℂ × (Fin m → ℂ)) → ℝ≥0∞ :=
    ((faceZeroSplit2 m).symm ⁻¹' kerSet).indicator (fun _ => 1)
  have hkerInd_meas : Measurable kerIndPair :=
    measurable_const.indicator ((faceZeroSplit2 m).symm.measurable hkerSet_meas)
  have hbox_dom : ∀ (θ : ℝ) (q : ℂ × (Fin m → ℂ)),
      weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi θ q ≤ kerIndPair (chart0 θ, q) := by
    intro θ q
    unfold weakBoxFn
    split_ifs with hcond
    · unfold fiberAreaFn
      split_ifs with hfib
      · rw [ENNReal.ofReal_one]
        obtain ⟨hP_lo, hP_hi, ha_ge_Mθ, hab_fib, hb_half⟩ := hP_bounds θ q.2 hcond.1 hcond.2
        let z : Fin N → ℂ := (faceZeroSplit2 m).symm (chart0 θ, q)
        suffices hz_mem : z ∈ kerSet by
          dsimp [kerIndPair]
          have hp_mem : (chart0 θ, q) ∈ (faceZeroSplit2 m).symm ⁻¹' kerSet := hz_mem
          rw [Set.indicator_of_mem hp_mem]
        dsimp [kerSet]
        let s : Fin N → ℝ := fun i => 1 - (z i).re
        let v : Fin N → ℝ := fun i => (z i).im
        have hz0 : z 0 = chart0 θ := faceZeroSplit2_symm_zero (chart0 θ) q
        have hz1 : z 1 = q.1 := faceZeroSplit2_symm_one (chart0 θ) q
        have hzj : ∀ j : Fin m, z j.succ.succ = q.2 j :=
          faceZeroSplit2_symm_rest (chart0 θ) q
        have hδ_le_θ : 1 - r ≤ θ := by
          have : 1 - r = Real.exp (-L) := by dsimp [r]; ring
          rw [this]
          refine (Real.exp_le_exp.mpr ?_).trans hcond.1.1
          dsimp [Δ]
          have : L / (16 * (N : ℝ)) ≤ L / 4 :=
            div_le_div_of_nonneg_left hL_pos.le (by norm_num) (by linarith)
          linarith
        have hθ_le_ang : θ ≤ coneAngle N := by
          have h4M_pos : 0 < 4 * coneSep N := mul_pos (by norm_num) (coneSep_pos hn)
          have hang_eq : coneAngle N = Real.exp (-Real.log (4 * coneSep N)) := by
            unfold coneAngle
            rw [Real.exp_neg, Real.exp_log h4M_pos, one_div]
          rw [hang_eq]
          exact hcond.1.2.trans (Real.exp_le_exp.mpr (by linarith [hL_ang]))
        have hM_θ_le_mid : coneSep N * θ ≤ s_mid_lo := by
          have hM_pos : 0 < coneSep N := coneSep_pos hn
          have hθ_pos : 0 < θ := lt_of_lt_of_le (Real.exp_pos _) hcond.1.1
          rw [← Real.exp_log hM_pos, ← Real.exp_log hθ_pos, ← Real.exp_add]
          have hlog_θ : Real.log θ ≤ -(L / 2) := by
            have := Real.log_le_log hθ_pos hcond.1.2
            rwa [Real.log_exp] at this
          dsimp [s_mid_lo]
          apply Real.exp_le_exp.mpr
          dsimp [Δ]
          have hsmall_term : (L / (8 * (N : ℝ)) + L / (16 * (N : ℝ))) / 2 ≤ L / 4 := by
            have h1 : (L / (8 * (N : ℝ)) + L / (16 * (N : ℝ))) / 2 = (3 * L) / (32 * (N : ℝ)) := by ring
            have h2 : (3 * L) / (32 * (N : ℝ)) ≤ (3 * L) / 64 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
            linarith
          linarith [hL_sep, hlog_θ, hsmall_term]
        have hrest_cases : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            i = 1 ∨ ∃ j : Fin m, i = j.succ.succ := by
          intro i hi
          have hne0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          let k : Fin (m + 1) := i.pred hne0
          have hik : i = k.succ := (Fin.succ_pred i hne0).symm
          by_cases hk0 : k = 0
          · left; rw [hik, hk0]; rfl
          · right
            have hkj : k = (k.pred hk0).succ := (Fin.succ_pred k hk0).symm
            exact ⟨k.pred hk0, hik.trans (congrArg Fin.succ hkj)⟩
        have hs_lo : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), coneSep N * θ ≤ s i := by
          intro i hi
          rcases hrest_cases i hi with rfl | ⟨j, rfl⟩
          · dsimp [s]; rw [hz1]; exact ha_ge_Mθ.trans hfib.1
          · dsimp [s]; rw [hzj j]; exact hM_θ_le_mid.trans (hcond.2 j).1
        have hs_hi : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), s i ≤ 1 / 2 := by
          intro i hi
          rcases hrest_cases i hi with rfl | ⟨j, rfl⟩
          · dsimp [s]; rw [hz1]; exact hfib.2.1.trans hb_half
          · dsimp [s]; rw [hzj j]; exact (hcond.2 j).2.1.trans hs_mid_half
        have hv_bd : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), |v i| ≤ s i := by
          intro i hi
          rcases hrest_cases i hi with rfl | ⟨j, rfl⟩
          · dsimp [v, s]; rw [hz1]; exact hfib.2.2
          · dsimp [v, s]; rw [hzj j]; exact (hcond.2 j).2.2
        have hcone := (schwinger_cone_lower_bound hn hr34 hr1 hδ_le_θ hθ_le_ang hs_lo hs_hi hv_bd).2
        have hx_eq : (fun i : Fin N =>
            if i = ⟨0, by omega⟩ then (r : ℂ) * Complex.exp (-(θ : ℂ) * I)
            else (r : ℂ) * (((1 - s i : ℝ) : ℂ) - (v i : ℂ) * I)) =
            (fun i : Fin N => (r : ℂ) * conj (z i)) := by
          funext i
          by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0
            rw [if_pos rfl]
            change (r : ℂ) * Complex.exp (-(θ : ℂ) * I) = (r : ℂ) * conj (z 0)
            rw [hz0]
            dsimp [chart0]
            rw [← Complex.exp_conj]
            congr 2; simp
          · rw [if_neg hi0]
            congr 1; dsimp [s, v]; apply Complex.ext <;> simp
        rw [hx_eq] at hcone
        have hprod_s_eq : θ * (∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (s i) ^ 2) =
            weakBoxP m θ q.2 * (1 - q.1.re) ^ 2 := by
          change θ * (∏ i ∈ Finset.univ.erase (0 : Fin (m + 2)), (s i) ^ 2) = _
          rw [prod_erase_zero_eq (fun i : Fin (m + 2) => (s i) ^ 2)]
          have hs1 : s 1 = 1 - q.1.re := by dsimp [s]; rw [hz1]
          have hsj : (∏ j : Fin m, (s j.succ.succ) ^ 2) =
              ∏ j : Fin m, (1 - (q.2 j).re) ^ 2 := by
            refine Finset.prod_congr rfl (fun j _ => ?_)
            dsimp [s]; rw [hzj j]
          rw [hs1, hsj]
          unfold weakBoxP
          ring
        have hP_pos : 0 < weakBoxP m θ q.2 := lt_of_lt_of_le (Real.exp_pos _) hP_lo
        have hfib_pos : 0 < 1 - q.1.re :=
          lt_of_lt_of_le (mul_pos (coneSep_pos hn) (lt_of_lt_of_le (Real.exp_pos _) hcond.1.1))
            (ha_ge_Mθ.trans hfib.1)
        have hprod_lt : weakBoxP m θ q.2 * (1 - q.1.re) ^ 2 < Real.exp (-3 * L / 4) := by
          have hsq_le : (1 - q.1.re) ^ 2 ≤ ((3 / 4 : ℝ) * Real.exp (-3 * L / 4)) / weakBoxP m θ q.2 := by
            have := pow_le_pow_left₀ hfib_pos.le hfib.2.1 2
            unfold weakBoxBFib at this
            rwa [Real.sq_sqrt (by positivity)] at this
          calc weakBoxP m θ q.2 * (1 - q.1.re) ^ 2
              ≤ weakBoxP m θ q.2 * (((3 / 4 : ℝ) * Real.exp (-3 * L / 4)) / weakBoxP m θ q.2) :=
                mul_le_mul_of_nonneg_left hsq_le hP_pos.le
            _ = (3 / 4 : ℝ) * Real.exp (-3 * L / 4) := mul_div_cancel₀ _ hP_pos.ne'
            _ < Real.exp (-3 * L / 4) := by linarith [Real.exp_pos (-3 * L / 4)]
        have hlam_lt : lam < coneGamma N / (weakBoxP m θ q.2 * (1 - q.1.re) ^ 2) := by
          dsimp [lam]
          rw [lt_div_iff₀ (mul_pos hP_pos (sq_pos_of_pos hfib_pos)), mul_assoc]
          have hexp_inv : Real.exp (3 * L / 4) * Real.exp (-3 * L / 4) = 1 := by
            rw [← Real.exp_add, show 3 * L / 4 + -3 * L / 4 = 0 by ring, Real.exp_zero]
          have hlt := mul_lt_mul_of_pos_left hprod_lt (Real.exp_pos (3 * L / 4))
          rw [hexp_inv] at hlt
          nlinarith [coneGamma_pos N]
        rw [hprod_s_eq] at hcone
        exact hlam_lt.trans_le hcone
      · simp
    · exact zero_le
  have hinner_q : ∀ θ ∈ Icc θ_lo θ_hi,
      ENNReal.ofReal (((1 / 2 : ℝ) * Real.exp (-3 * L / 4) / θ) * Δ ^ m) ≤
        ∫⁻ q : ℂ × (Fin m → ℂ), weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi θ q
          ∂(PolydiscMoments.disk.prod ν_m) := by
    intro θ hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le (Real.exp_pos _) hθ.1
    have hmeas_q : Measurable (weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi θ) :=
      hbox_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod_symm _ hmeas_q.aemeasurable]
    let midProdFn : (Fin m → ℂ) → ℝ := fun u =>
      ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) / θ) *
        ∏ j : Fin m, coneDiscFn s_mid_lo s_mid_hi (u j)
    have hmid_int_each : ∀ u : Fin m → ℂ,
        ENNReal.ofReal (midProdFn u) ≤
          ∫⁻ ζ : ℂ, weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi θ (ζ, u) ∂PolydiscMoments.disk := by
      intro u
      by_cases hu : ∀ j : Fin m, s_mid_lo ≤ 1 - (u j).re ∧
          1 - (u j).re ≤ s_mid_hi ∧ |(u j).im| ≤ 1 - (u j).re
      · obtain ⟨hP_lo, _, ha_ge_Mθ, hab_fib, hb_half⟩ := hP_bounds θ u hθ hu
        have ha_pos : 0 < weakBoxAFib m L θ u :=
          lt_of_lt_of_le (mul_pos (coneSep_pos hn) hθ0) ha_ge_Mθ
        have hP_pos : 0 < weakBoxP m θ u := lt_of_lt_of_le (Real.exp_pos _) hP_lo
        have hzeta_eq : (fun ζ : ℂ => weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi θ (ζ, u)) =
            (fun ζ : ℂ => ENNReal.ofReal (fiberAreaFn (weakBoxAFib m L θ u) (weakBoxBFib m L θ u) ζ)) := by
          funext ζ
          unfold weakBoxFn
          rw [if_pos ⟨hθ, hu⟩]
        rw [hzeta_eq, ← ofReal_integral_eq_lintegral_ofReal (integrable_fiberAreaFn _ _)
          (Eventually.of_forall (fun ζ => (fiberAreaFn_bounds _ _ ζ).1)),
          integral_fiberAreaFn ha_pos hab_fib hb_half]
        apply ENNReal.ofReal_le_ofReal
        have hdiff_sq : (weakBoxBFib m L θ u) ^ 2 - (weakBoxAFib m L θ u) ^ 2 =
            ((1 / 2 : ℝ) * Real.exp (-3 * L / 4)) / weakBoxP m θ u := by
          unfold weakBoxAFib weakBoxBFib
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
        have hmid_eq : midProdFn u = ((1 / 2 : ℝ) * Real.exp (-3 * L / 4)) / weakBoxP m θ u := by
          dsimp [midProdFn]
          unfold weakBoxP
          have hp_eq : (∏ j : Fin m, coneDiscFn s_mid_lo s_mid_hi (u j)) =
              1 / ∏ j : Fin m, (1 - (u j).re) ^ 2 := by
            have h1 : (∏ j : Fin m, coneDiscFn s_mid_lo s_mid_hi (u j)) =
                ∏ j : Fin m, (1 / (1 - (u j).re) ^ 2) := by
              refine Finset.prod_congr rfl (fun j _ => ?_)
              unfold coneDiscFn; rw [if_pos (hu j)]
            rw [h1, Finset.prod_div_distrib, Finset.prod_const_one]
          rw [hp_eq]
          field_simp [hθ0.ne']
        rw [hdiff_sq, hmid_eq]
      · obtain ⟨j, hj_bad⟩ := Classical.not_forall.mp hu
        have hj0 : coneDiscFn s_mid_lo s_mid_hi (u j) = 0 := by
          unfold coneDiscFn; rw [if_neg hj_bad]
        have hp0 : midProdFn u = 0 := by
          dsimp [midProdFn]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, mul_zero]
        rw [hp0, ENNReal.ofReal_zero]
        exact zero_le
    have hmid_integrable : Integrable midProdFn ν_m :=
      (Integrable.fintype_prod_dep (f := fun _ ζ => coneDiscFn s_mid_lo s_mid_hi ζ)
        (fun _ => integrable_coneDiscFn hs_mid_pos)).const_mul _
    have hmid_eval : (∫ u : Fin m → ℂ, midProdFn u ∂ν_m) =
        ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) / θ) * Δ ^ m := by
      dsimp [midProdFn]
      rw [integral_const_mul,
        integral_fintype_prod_eq_prod (fun _ ζ => coneDiscFn s_mid_lo s_mid_hi ζ)]
      have hlog_mid : 2 * Real.log (s_mid_hi / s_mid_lo) = Δ := by
        dsimp [s_mid_hi, s_mid_lo]
        rw [← Real.exp_sub, Real.log_exp]
        ring
      simp_rw [integral_coneDiscFn hs_mid_pos hs_mid_le hs_mid_half, hlog_mid]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ENNReal.ofReal (((1 / 2 : ℝ) * Real.exp (-3 * L / 4) / θ) * Δ ^ m)
        = ENNReal.ofReal (∫ u : Fin m → ℂ, midProdFn u ∂ν_m) := by rw [hmid_eval]
      _ = ∫⁻ u : Fin m → ℂ, ENNReal.ofReal (midProdFn u) ∂ν_m :=
          ofReal_integral_eq_lintegral_ofReal hmid_integrable
            (Eventually.of_forall (fun u => mul_nonneg (by positivity)
              (Finset.prod_nonneg (fun _ _ => (coneDiscFn_bounds hs_mid_pos _).1))))
      _ ≤ ∫⁻ u : Fin m → ℂ,
            ∫⁻ ζ : ℂ, weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi θ (ζ, u) ∂PolydiscMoments.disk ∂ν_m :=
          lintegral_mono hmid_int_each
  have hθ_le : θ_lo ≤ θ_hi := Real.exp_le_exp.mpr (by linarith)
  have hθ_sub : Icc θ_lo θ_hi ⊆ Ioc (0 : ℝ) (2 * Real.pi) := by
    intro θ hθ
    have hhi_le1 : θ_hi ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨lt_of_lt_of_le (Real.exp_pos _) hθ.1, by linarith [hθ.2, Real.pi_gt_three]⟩
  have houter_int : (∫ θ in θ_lo..θ_hi, ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) * Δ ^ m) * θ⁻¹) =
      (1 / 2 : ℝ) * Real.exp (-3 * L / 4) * Δ ^ (N - 1) := by
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos (Real.exp_pos _) (Real.exp_pos _)]
    have hlog_θ : Real.log (θ_hi / θ_lo) = Δ := by
      dsimp [θ_hi, θ_lo]
      rw [← Real.exp_sub, Real.log_exp]
      ring
    rw [hlog_θ]
    dsimp [N]
    ring
  have houter_cont : ContinuousOn
      (fun θ : ℝ => ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) / θ) * Δ ^ m) (Icc θ_lo θ_hi) := by
    intro θ hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le (Real.exp_pos _) hθ.1
    exact ((continuousAt_const.div continuousAt_id hθ0.ne').mul continuousAt_const).continuousWithinAt
  have hface_vol : ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) * Δ ^ (N - 1)) ≤
      (PolydiscMoments.face (0 : Fin N)) kerSet := by
    calc ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) * Δ ^ (N - 1))
        = ENNReal.ofReal (∫ θ in θ_lo..θ_hi, ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) / θ) * Δ ^ m) := by
          rw [← houter_int]
          congr 1
          refine intervalIntegral.integral_congr (fun θ _ => by ring)
      _ = ∫⁻ θ in Icc θ_lo θ_hi,
            ENNReal.ofReal (((1 / 2 : ℝ) * Real.exp (-3 * L / 4) / θ) * Δ ^ m) :=
          (BidiscSharp.lintegral_Icc_ofReal hθ_le houter_cont (fun θ hθ =>
            by positivity [lt_of_lt_of_le (Real.exp_pos _) hθ.1])).symm
      _ ≤ ∫⁻ θ in Icc θ_lo θ_hi,
            ∫⁻ q : ℂ × (Fin m → ℂ), weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi θ q
              ∂(PolydiscMoments.disk.prod ν_m) :=
          setLIntegral_mono' measurableSet_Icc hinner_q
      _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ∫⁻ q : ℂ × (Fin m → ℂ), weakBoxFn m L θ_lo θ_hi s_mid_lo s_mid_hi θ q
              ∂(PolydiscMoments.disk.prod ν_m) :=
          lintegral_mono_set hθ_sub
      _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ∫⁻ q : ℂ × (Fin m → ℂ), kerIndPair (chart0 θ, q) ∂(PolydiscMoments.disk.prod ν_m) :=
          setLIntegral_mono' measurableSet_Ioc (fun θ _ => lintegral_mono (hbox_dom θ))
      _ = ∫⁻ p : ℂ × (ℂ × (Fin m → ℂ)), kerIndPair p
            ∂(PolydiscMoments.circle.prod (PolydiscMoments.disk.prod ν_m)) := by
          rw [lintegral_prod _ hkerInd_meas.aemeasurable, PolydiscMoments.circle,
            lintegral_map hkerInd_meas.lintegral_prod_right' hchart_cont.measurable]
      _ = ∫⁻ z : Fin N → ℂ, kerSet.indicator (fun _ => (1 : ℝ≥0∞)) z
            ∂PolydiscMoments.face (0 : Fin N) := by
          rw [← hmp_tot.lintegral_comp_emb (faceZeroSplit2 m).measurableEmbedding kerIndPair]
          refine lintegral_congr (fun z => ?_)
          dsimp [kerIndPair]
          have heq_z : (faceZeroSplit2 m).symm (faceZeroSplit2 m z) = z :=
            (faceZeroSplit2 m).symm_apply_apply z
          by_cases hz : z ∈ kerSet
          · have hm : faceZeroSplit2 m z ∈ (faceZeroSplit2 m).symm ⁻¹' kerSet := by
              simp only [mem_preimage, heq_z]
              exact hz
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hz]
          · have hm : faceZeroSplit2 m z ∉ (faceZeroSplit2 m).symm ⁻¹' kerSet := by
              simp only [mem_preimage, heq_z]
              exact hz
            rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hz]
      _ = (PolydiscMoments.face (0 : Fin N)) kerSet :=
          lintegral_indicator_one hkerSet_meas
  calc ENNReal.ofReal ((coneGamma N / (2 * (16 * (N : ℝ)) ^ (N - 1))) * L ^ (N - 1))
      = ENNReal.ofReal (lam * ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) * Δ ^ (N - 1))) := by
        congr 1
        dsimp [lam, Δ]
        rw [div_pow]
        have hexp_one : Real.exp (3 * L / 4) * Real.exp (-3 * L / 4) = 1 := by
          rw [← Real.exp_add, show 3 * L / 4 + -3 * L / 4 = 0 by ring, Real.exp_zero]
        calc (coneGamma N / (2 * (16 * (N : ℝ)) ^ (N - 1))) * L ^ (N - 1)
            = coneGamma N * 1 * ((1 / 2 : ℝ) * (L ^ (N - 1) / (16 * (N : ℝ)) ^ (N - 1))) := by ring
          _ = coneGamma N * (Real.exp (3 * L / 4) * Real.exp (-3 * L / 4)) *
                ((1 / 2 : ℝ) * (L ^ (N - 1) / (16 * (N : ℝ)) ^ (N - 1))) := by rw [hexp_one]
          _ = coneGamma N * Real.exp (3 * L / 4) *
                ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) * (L ^ (N - 1) / (16 * (N : ℝ)) ^ (N - 1))) := by ring
    _ = ENNReal.ofReal lam *
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-3 * L / 4) * Δ ^ (N - 1)) :=
        ENNReal.ofReal_mul hlam_pos.le
    _ ≤ ENNReal.ofReal lam * (PolydiscMoments.face (0 : Fin N)) kerSet :=
        mul_le_mul_of_nonneg_left hface_vol zero_le'
    _ ≤ ENNReal.ofReal lam * (PolydiscMoments.surface N) {z : Fin N → ℂ | lam < ‖proj z‖} :=
        mul_le_mul_of_nonneg_left hmeas_le zero_le'

/-- **Theorem 1.1(3b) (Weak-`L^1` Unboundedness Below Exponent `n - 1` & Weak-`(1,1)` Failure):**
For every `n ≥ 2`, every `0 ≤ β < n - 1`, and every `C ≥ 0`, there exist a bounded function `f` on
`∂𝔻^n` (`with ∫ ‖f‖ dσ = 1`) and a threshold `λ > 0` such that:
1. Modular weak-`L^1` failure: `C (1 + ∫ ‖f‖ (log⁺ ‖f‖)^β dσ) < λ σ({z : λ < ‖(P_s f)(z)‖})`;
2. Homogeneous weak-`(1, 1)` failure (`at β = 0`): `C ∫ ‖f‖ dσ < λ σ({z : λ < ‖(P_s f)(z)‖})`. -/
theorem polydisc_weak_L1_log_sharp {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβn : β < (n : ℝ) - 1) (C : ℝ) (hC : 0 ≤ C) :
    ∃ (f g : L2 n) (lam : ℝ),
      g = (SzegoSection.hardy n).starProjection f ∧
      0 < lam ∧
      (∃ B : ℝ, ∀ᵐ z ∂PolydiscMoments.surface n, ‖f z‖ ≤ B) ∧
      ENNReal.ofReal C *
          (1 + ∫⁻ z, ENNReal.ofReal (‖f z‖ * (Real.posLog ‖f z‖) ^ β)
            ∂PolydiscMoments.surface n) <
        ENNReal.ofReal lam *
          (PolydiscMoments.surface n) {z : Fin n → ℂ | lam < ‖g z‖} ∧
      ENNReal.ofReal C * (∫⁻ z, ‖f z‖ₑ ∂PolydiscMoments.surface n) <
        ENNReal.ofReal lam *
          (PolydiscMoments.surface n) {z : Fin n → ℂ | lam < ‖g z‖} := by
  let c_wk : ℝ := coneGamma n / (2 * (16 * (n : ℝ)) ^ (n - 1))
  have hc_pos : 0 < c_wk := by dsimp [c_wk]; positivity [coneGamma_pos n]
  have hexp_gap : 0 < ((n - 1 : ℕ) : ℝ) - β := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  let A : ℝ := ((C + 1) * (1 + (2 * (n : ℝ)) ^ (n : ℝ)) / c_wk) + 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let L0 : ℝ := max (max (n : ℝ) (weakBoxThreshold n)) (A ^ (1 / (((n - 1 : ℕ) : ℝ) - β)))
  have hL_n : (n : ℝ) ≤ L0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL_wk : weakBoxThreshold n ≤ L0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL_A : A ^ (1 / (((n - 1 : ℕ) : ℝ) - β)) ≤ L0 := le_max_right _ _
  have hL1 : 1 ≤ L0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hA_le_pow : A ≤ L0 ^ (((n - 1 : ℕ) : ℝ) - β) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hL_A hexp_gap.le
    rwa [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hexp_gap.ne', Real.rpow_one] at h
  let r : ℝ := 1 - Real.exp (-L0)
  let lam : ℝ := coneGamma n * Real.exp (3 * L0 / 4)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity [coneGamma_pos n]
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [Real.exp_le_one_iff.mpr (by linarith : -L0 ≤ 0)]
  have hr1 : r < 1 := by dsimp [r]; linarith [Real.exp_pos (-L0)]
  let f : L2 n := cornerDatum hn hr0 hr1
  let g : L2 n := (SzegoSection.hardy n).starProjection f
  have hfae := cornerDatum_ae hn hr0 hr1
  refine ⟨f, g, lam, rfl, hlam_pos, ⟨2 ^ (n - 1) / (1 - r) ^ (2 * n - 1), ?_⟩, ?_, ?_⟩
  · filter_upwards [hfae] with z hz
    rw [hz]
    exact (cornerDensity_bounds hn hr0 hr1 z).2
  · -- Modular weak-L^1 bound
    let ψ : ℝ → ℝ := fun t => (Real.posLog t) ^ β
    have hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t := fun t _ => Real.rpow_nonneg (Real.posLog_nonneg (x := t)) β
    have hψ_mono : MonotoneOn ψ (Ici 0) :=
      fun a ha b _ hab => Real.rpow_le_rpow (Real.posLog_nonneg (x := a))
        (Real.posLog_le_posLog (by linarith [mem_Ici.mp ha]) hab) hβ0
    have hmod := cornerDensity_psi_modular_le hn hL_n hψ_nn hψ_mono
    have hmod_eq : (∫⁻ z, ENNReal.ofReal (‖f z‖ * (Real.posLog ‖f z‖) ^ β)
        ∂PolydiscMoments.surface n) =
        ∫⁻ z, ENNReal.ofReal (‖cornerDensity hn r z‖ * ψ ‖cornerDensity hn r z‖)
          ∂PolydiscMoments.surface n := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfae] with z hz
      rw [hz]
    have hpsi_val : ψ (Real.exp (2 * (n : ℝ) * L0)) = (2 * (n : ℝ)) ^ β * L0 ^ β := by
      dsimp [ψ]
      have ht1 : (1 : ℝ) ≤ |Real.exp (2 * (n : ℝ) * L0)| := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.one_le_exp (by positivity)
      rw [Real.posLog_eq_log ht1, Real.log_exp, Real.mul_rpow (by positivity) (by linarith)]
    have h2n_le : (2 * (n : ℝ)) ^ β ≤ (2 * (n : ℝ)) ^ (n : ℝ) := by
      have hge1 : 1 ≤ 2 * (n : ℝ) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    have h1_le_Lb : 1 ≤ L0 ^ β := Real.one_le_rpow hL1 hβ0
    have hsplit : L0 ^ (n - 1) = L0 ^ β * L0 ^ (((n - 1 : ℕ) : ℝ) - β) := by
      rw [← Real.rpow_add (by linarith : 0 < L0), show β + (((n - 1 : ℕ) : ℝ) - β) = ((n - 1 : ℕ) : ℝ) by ring,
        Real.rpow_natCast]
    have hstrict : C * (1 + ψ (Real.exp (2 * (n : ℝ) * L0))) < c_wk * L0 ^ (n - 1) := by
      rw [hpsi_val, hsplit]
      have h1 : 1 + (2 * (n : ℝ)) ^ β * L0 ^ β ≤ (1 + (2 * (n : ℝ)) ^ (n : ℝ)) * L0 ^ β := by
        nlinarith [mul_le_mul_of_nonneg_right h2n_le (by positivity : 0 ≤ L0 ^ β)]
      have h2 : C * (1 + (2 * (n : ℝ)) ^ β * L0 ^ β) ≤
          (C + 1) * (1 + (2 * (n : ℝ)) ^ (n : ℝ)) * L0 ^ β := by
        calc C * (1 + (2 * (n : ℝ)) ^ β * L0 ^ β)
            ≤ C * ((1 + (2 * (n : ℝ)) ^ (n : ℝ)) * L0 ^ β) := mul_le_mul_of_nonneg_left h1 hC
          _ ≤ (C + 1) * ((1 + (2 * (n : ℝ)) ^ (n : ℝ)) * L0 ^ β) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      have h3 : (C + 1) * (1 + (2 * (n : ℝ)) ^ (n : ℝ)) < c_wk * L0 ^ (((n - 1 : ℕ) : ℝ) - β) := by
        have hlt_A : (C + 1) * (1 + (2 * (n : ℝ)) ^ (n : ℝ)) / c_wk < A := by dsimp [A]; linarith
        have hmul := (div_lt_iff₀ hc_pos).mp (hlt_A.trans_le hA_le_pow)
        linarith
      nlinarith [mul_lt_mul_of_pos_right h3 (by linarith : 0 < L0 ^ β)]
    rw [hmod_eq]
    calc ENNReal.ofReal C *
          (1 + ∫⁻ z, ENNReal.ofReal (‖cornerDensity hn r z‖ * ψ ‖cornerDensity hn r z‖)
            ∂PolydiscMoments.surface n)
        ≤ ENNReal.ofReal C * (1 + ENNReal.ofReal (ψ (Real.exp (2 * (n : ℝ) * L0)))) := by gcongr
      _ = ENNReal.ofReal (C * (1 + ψ (Real.exp (2 * (n : ℝ) * L0)))) := by
          rw [ENNReal.ofReal_mul hC,
            ENNReal.ofReal_add zero_le_one (hψ_nn _ (Real.exp_pos _).le), ENNReal.ofReal_one]
      _ < ENNReal.ofReal (c_wk * L0 ^ (n - 1)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict
      _ ≤ _ := cornerProjection_weak_L1_lower hn hL_wk
  · -- Homogeneous weak-(1, 1) bound (since `∫⁻ ‖f‖ₑ = 1 ≤ 1 + ...`)
    have hf_unit : (∫⁻ z, ‖f z‖ₑ ∂PolydiscMoments.surface n) = 1 := by
      have hcongr : (∫⁻ z, ‖f z‖ₑ ∂PolydiscMoments.surface n) =
          ∫⁻ z, ‖cornerDensity hn r z‖ₑ ∂PolydiscMoments.surface n := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfae] with z hz
        rw [hz]
      rw [hcongr, (cornerDensity_integral_norm_eq_one hn hr0 hr1).2]
    rw [hf_unit, mul_one]
    have hC_lt_wk : C < c_wk * L0 ^ (n - 1) := by
      have h1 : 1 ≤ L0 ^ (n - 1) := one_le_pow₀ hL1
      have h2 : C < c_wk * A := by
        have hlt_A : (C + 1) * (1 + (2 * (n : ℝ)) ^ (n : ℝ)) / c_wk < A := by dsimp [A]; linarith
        have := (div_lt_iff₀ hc_pos).mp hlt_A
        have hpos_2n : 0 ≤ (2 * (n : ℝ)) ^ (n : ℝ) := by positivity
        nlinarith
      have hA_le_Ln1 : A ≤ L0 ^ (n - 1) := by
        calc A ≤ L0 ^ (((n - 1 : ℕ) : ℝ) - β) := hA_le_pow
          _ ≤ L0 ^ (((n - 1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          _ = L0 ^ (n - 1) := Real.rpow_natCast _ _
      exact h2.trans_le (mul_le_mul_of_nonneg_left hA_le_Ln1 hc_pos.le)
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hC_lt_wk).trans_le
      (cornerProjection_weak_L1_lower hn hL_wk)

end PolydiscSharp


