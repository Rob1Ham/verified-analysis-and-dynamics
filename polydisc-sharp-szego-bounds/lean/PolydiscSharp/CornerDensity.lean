import PolydiscSharp.SchwingerKernel
import SzegoSection
import Reproducing
import RepresentingMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Positive Corner Representing Density on `∂𝔻^n`

For every `n ≥ 2` and `0 ≤ r < 1` (`δ = 1 - r`, `w = (r, ..., r) ∈ 𝔻^n`), this module constructs
the non-negative bounded density `cornerDensity hn r` on `(Fin n → ℂ, surface n)` (`eq. (1.18)`):
- Total boundary mass `(surface n) univ = ENNReal.ofReal (2 * n * π^n)`;
- Non-negativity, unit `L^1` mass `∫ ‖f_w‖ dσ = 1`, and `L^∞` bound `‖f_w‖ ≤ 2^{n-1} / (1 - r)^{2n - 1}`;
- Exact reproduction of every holomorphic monomial `z^j` at `w = (r, ..., r)`;
- Orthogonal projection identity `(hardy n).starProjection (cornerDatum hn hr hr1) = reprKernel`.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal BigOperators

namespace PolydiscSharp
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection

/-- Total mass of the `(2n - 1)`-dimensional topological-boundary measure `surface n` is `2 n π^n`. -/
theorem surface_univ_eq (n : ℕ) :
    (PolydiscMoments.surface n) univ = ENNReal.ofReal (2 * (n : ℝ) * Real.pi ^ n) := by
  by_cases hn : n = 0
  · subst hn
    have hempty : PolydiscMoments.surface 0 = 0 := by
      unfold PolydiscMoments.surface
      simp
    simp [hempty]
  · have hsq := PolydiscMoments.squared_norm (fun _ : Fin n => 0)
    have hmon : ∀ z : Fin n → ℂ, ‖PolydiscMoments.monomial (fun _ : Fin n => 0) z‖ ^ 2 = (1 : ℝ) := by
      intro z
      simp [PolydiscMoments.monomial]
    simp_rw [hmon] at hsq
    rw [integral_const, smul_eq_mul, mul_one] at hsq
    simp only [Nat.cast_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.prod_const_one, div_one] at hsq
    rw [Measure.real] at hsq
    have hfin : (PolydiscMoments.surface n) univ ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin, hsq]
    ring_nf

theorem surface_real_univ (n : ℕ) :
    (PolydiscMoments.surface n).real univ = 2 * (n : ℝ) * Real.pi ^ n := by
  rw [Measure.real, surface_univ_eq, ENNReal.toReal_ofReal (by positivity)]

/-- Interior corner point `w = (r, ..., r) ∈ 𝔻^n`. -/
def cornerPoint (n : ℕ) (r : ℝ) : Fin n → ℂ := fun _ => (r : ℂ)

theorem cornerPoint_inside {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (i : Fin n) :
    ‖cornerPoint n r i‖ < 1 := by
  rw [cornerPoint, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  exact hr1

/-- Small disc `|ζ - r| < (1 - r) / 2` inside `𝔻`. -/
def discPatch (r : ℝ) : Set ℂ := Metric.ball (r : ℂ) ((1 - r) / 2)

theorem discPatch_subset_ball {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    discPatch r ⊆ Metric.ball (0 : ℂ) 1 := by
  intro z hz
  change dist z (r : ℂ) < (1 - r) / 2 at hz
  have htri := dist_triangle z (r : ℂ) 0
  have hrn : dist (r : ℂ) 0 = r := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [hrn] at htri
  change dist z 0 < 1
  linarith

theorem volume_real_discPatch {r : ℝ} (hr1 : r < 1) :
    volume.real (discPatch r) = Real.pi * (1 - r) ^ 2 / 4 := by
  unfold discPatch
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith)]
  simp
  ring

/-- Coordinate factor of the corner representing density `f_w`. -/
def cornerFactor {n : ℕ} (hn : 2 ≤ n) (r : ℝ) (i : Fin n) (ζ : ℂ) : ℝ :=
  if i = ⟨0, by omega⟩ then
    (Metric.sphere (0 : ℂ) 1).indicator
      (fun w => (1 / (2 * Real.pi)) * poissonKernel 0 (r : ℂ) w) ζ
  else
    (discPatch r).indicator (fun _ => 4 / (Real.pi * (1 - r) ^ 2)) ζ

/-- Real-valued corner density `f_w(z)` on `Fin n → ℂ`. -/
def cornerDensityReal {n : ℕ} (hn : 2 ≤ n) (r : ℝ) (z : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, cornerFactor hn r i (z i)

/-- Complex-valued corner density `f_w(z)` on `Fin n → ℂ`. -/
def cornerDensity {n : ℕ} (hn : 2 ≤ n) (r : ℝ) (z : Fin n → ℂ) : ℂ :=
  (cornerDensityReal hn r z : ℂ)

theorem measurable_cornerFactor {n : ℕ} (hn : 2 ≤ n) (r : ℝ) (i : Fin n) :
    Measurable (cornerFactor hn r i) := by
  unfold cornerFactor
  split_ifs
  · refine Measurable.indicator ?_ isClosed_sphere.measurableSet
    unfold poissonKernel
    fun_prop
  · exact Measurable.indicator measurable_const measurableSet_ball

theorem measurable_cornerDensityReal {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    Measurable (cornerDensityReal hn r) :=
  Finset.univ.measurable_fun_prod (fun i _ => (measurable_cornerFactor hn r i).comp (measurable_pi_apply i))

theorem measurable_cornerDensity {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    Measurable (cornerDensity hn r) :=
  Complex.continuous_ofReal.measurable.comp (measurable_cornerDensityReal hn r)

theorem cornerFactor_bounds {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (i : Fin n) (ζ : ℂ) :
    0 ≤ cornerFactor hn r i ζ ∧
      cornerFactor hn r i ζ ≤
        if i = ⟨0, by omega⟩ then 1 / (1 - r) else 2 / (1 - r) ^ 2 := by
  have hδ : 0 < 1 - r := by linarith
  unfold cornerFactor
  split_ifs with hi
  · by_cases hsp : ζ ∈ Metric.sphere (0 : ℂ) 1
    · rw [Set.indicator_of_mem hsp]
      have hnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hsp
      have hr_norm : ‖(r : ℂ)‖ = r := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      have hsub : 1 - r ≤ ‖ζ - (r : ℂ)‖ := by
        have h := norm_sub_norm_le ζ (r : ℂ)
        rwa [hnorm, hr_norm] at h
      have hp_nn : 0 ≤ poissonKernel 0 (r : ℂ) ζ := by
        unfold poissonKernel
        simp only [sub_zero, hnorm, hr_norm, one_pow]
        have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
        positivity
      have hp_hi : (1 / (2 * Real.pi)) * poissonKernel 0 (r : ℂ) ζ ≤ 1 / (1 - r) := by
        unfold poissonKernel
        simp only [sub_zero, hnorm, hr_norm, one_pow]
        have hsq : (1 - r) ^ 2 ≤ ‖ζ - (r : ℂ)‖ ^ 2 :=
          pow_le_pow_left₀ hδ.le hsub 2
        have hdiv : (1 - r ^ 2) / ‖ζ - (r : ℂ)‖ ^ 2 ≤ (1 - r ^ 2) / (1 - r) ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos hδ) hsq
        have h1 : (1 - r ^ 2) / (1 - r) ^ 2 = (1 + r) / (1 - r) := by
          field_simp [hδ.ne']
          ring
        have hpi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        calc (1 / (2 * Real.pi)) * ((1 - r ^ 2) / ‖ζ - (r : ℂ)‖ ^ 2)
            ≤ (1 / (2 * Real.pi)) * ((1 + r) / (1 - r)) :=
              mul_le_mul_of_nonneg_left (hdiv.trans_eq h1) (by positivity)
          _ ≤ (1 / 2) * (2 / (1 - r)) :=
              mul_le_mul (one_div_le_one_div_of_le zero_lt_two hpi)
                (div_le_div_of_nonneg_right (by linarith) hδ.le) (by positivity) (by positivity)
          _ = 1 / (1 - r) := by ring
      exact ⟨mul_nonneg (by positivity) hp_nn, hp_hi⟩
    · rw [Set.indicator_of_notMem hsp]
      exact ⟨le_rfl, by positivity⟩
  · by_cases hdp : ζ ∈ discPatch r
    · rw [Set.indicator_of_mem hdp]
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [sq_pos_of_pos hδ]
    · rw [Set.indicator_of_notMem hdp]
      exact ⟨le_rfl, by positivity⟩

/-- Non-negativity and `2^{n-1} (1 - r)^{-(2n - 1)}` pointwise bound for `cornerDensity`. -/
theorem cornerDensity_bounds {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (z : Fin n → ℂ) :
    0 ≤ cornerDensityReal hn r z ∧
      ‖cornerDensity hn r z‖ ≤ 2 ^ (n - 1) / (1 - r) ^ (2 * n - 1) := by
  have hδ : 0 < 1 - r := by linarith
  let i₀ : Fin n := ⟨0, by omega⟩
  let rest : Finset (Fin n) := Finset.univ.erase i₀
  have hnn : 0 ≤ cornerDensityReal hn r z :=
    Finset.prod_nonneg (fun i _ => (cornerFactor_bounds hn hr hr1 i (z i)).1)
  refine ⟨hnn, ?_⟩
  rw [cornerDensity, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  unfold cornerDensityReal
  rw [← Finset.mul_prod_erase Finset.univ (fun i => cornerFactor hn r i (z i)) (Finset.mem_univ i₀)]
  have hb0 : cornerFactor hn r i₀ (z i₀) ≤ 1 / (1 - r) := by
    simpa [i₀] using (cornerFactor_bounds hn hr hr1 i₀ (z i₀)).2
  have hbrest : (∏ i ∈ rest, cornerFactor hn r i (z i)) ≤ (2 / (1 - r) ^ 2) ^ (n - 1) := by
    have hcard : rest.card = n - 1 := by
      dsimp [rest]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    calc (∏ i ∈ rest, cornerFactor hn r i (z i))
        ≤ ∏ _i ∈ rest, (2 / (1 - r) ^ 2) := by
          gcongr with i hi
          · exact fun j _ => (cornerFactor_bounds hn hr hr1 j (z j)).1
          · have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
            simpa [hne] using (cornerFactor_bounds hn hr hr1 i (z i)).2
      _ = (2 / (1 - r) ^ 2) ^ (n - 1) := by rw [Finset.prod_const, hcard]
  calc cornerFactor hn r i₀ (z i₀) * ∏ i ∈ rest, cornerFactor hn r i (z i)
      ≤ (1 / (1 - r)) * (2 / (1 - r) ^ 2) ^ (n - 1) :=
        mul_le_mul hb0 hbrest
          (Finset.prod_nonneg (fun i _ => (cornerFactor_bounds hn hr hr1 i (z i)).1))
          (by positivity)
    _ = 2 ^ (n - 1) / (1 - r) ^ (2 * n - 1) := by
        rw [div_pow, ← pow_mul, div_mul_div_comm, one_mul, ← pow_succ']
        congr 2
        omega

theorem cornerDensity_memLp {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (p : ℝ≥0∞) :
    MemLp (cornerDensity hn r) p (PolydiscMoments.surface n) :=
  MemLp.of_bound (measurable_cornerDensity hn r).aestronglyMeasurable
    (2 ^ (n - 1) / (1 - r) ^ (2 * n - 1))
    (Eventually.of_forall (fun z => (cornerDensity_bounds hn hr hr1 z).2))

/-- `L^2(surface n)` class of the corner representing density `f_w`. -/
def cornerDatum {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) : L2 n :=
  (cornerDensity_memLp hn hr hr1 2).toLp (cornerDensity hn r)

theorem cornerDatum_ae {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (cornerDatum hn hr hr1 : (Fin n → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface n] cornerDensity hn r :=
  MemLp.coeFn_toLp _

private theorem axis_cornerFactor_moment {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (i : Fin n) (k : ℕ) :
    (∫ ζ : ℂ, (cornerFactor hn r i ζ : ℂ) * ζ ^ k ∂PolydiscMoments.axis ⟨0, by omega⟩ i) =
      (r : ℂ) ^ k := by
  let i₀ : Fin n := ⟨0, by omega⟩
  by_cases hi : i = i₀
  · subst hi
    rw [PolydiscMoments.axis, if_pos rfl]
    have hchart : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * I)) := by fun_prop
    have hmeas : AEStronglyMeasurable
        (fun ζ : ℂ => (cornerFactor hn r i₀ ζ : ℂ) * ζ ^ k) PolydiscMoments.circle :=
      ((Complex.continuous_ofReal.measurable.comp (measurable_cornerFactor hn r i₀)).mul
        (by fun_prop)).aestronglyMeasurable
    rw [PolydiscMoments.circle, integral_map hchart.aemeasurable hmeas]
    have hcongr : ∀ t : ℝ,
        (cornerFactor hn r i₀ (Complex.exp ((t : ℂ) * I)) : ℂ) * (Complex.exp ((t : ℂ) * I)) ^ k =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ((poissonKernel 0 (r : ℂ) (Complex.exp ((t : ℂ) * I))) •
              (Complex.exp ((t : ℂ) * I)) ^ k) := by
      intro t
      have hsp : Complex.exp ((t : ℂ) * I) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact Complex.norm_exp_ofReal_mul_I t
      dsimp [i₀, cornerFactor]
      rw [Set.indicator_of_mem hsp]
      push_cast
      ring
    simp_rw [hcongr]
    rw [integral_const_mul, RepresentingMoments.arc_poisson hr hr1 k]
    simp only [Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  · rw [PolydiscMoments.axis, if_neg hi, PolydiscMoments.disk]
    have heq : (fun ζ : ℂ => (cornerFactor hn r i ζ : ℂ) * ζ ^ k) =
        (discPatch r).indicator (fun ζ : ℂ => ((4 / (Real.pi * (1 - r) ^ 2) : ℝ) : ℂ) * ζ ^ k) := by
      funext ζ
      unfold cornerFactor
      rw [if_neg hi]
      by_cases h : ζ ∈ discPatch r <;> simp [h]
    rw [heq, setIntegral_indicator (s := Metric.ball (0 : ℂ) 1) (t := discPatch r) measurableSet_ball,
      inter_eq_right.mpr (discPatch_subset_ball hr hr1)]
    rw [integral_const_mul]
    unfold discPatch
    rw [RepresentingMoments.disc_mean (r : ℂ) ((1 - r) / 2) k]
    simp only [Complex.real_smul]
    have hvol : volume.real (Metric.ball (r : ℂ) ((1 - r) / 2)) = Real.pi * (1 - r) ^ 2 / 4 :=
      volume_real_discPatch hr1
    rw [hvol]
    have hδ : (1 - r : ℝ) ≠ 0 := by linarith
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    rw [← mul_assoc, ← Complex.ofReal_mul]
    have hone : (4 / (Real.pi * (1 - r) ^ 2)) * (Real.pi * (1 - r) ^ 2 / 4) = (1 : ℝ) := by
      field_simp [hpi, hδ]
    rw [hone, Complex.ofReal_one, one_mul]

/-- **Exact Monomial Reproduction (`Lemma 3.1(c)` generalized to all `n ≥ 2`):**
`∫_{∂𝔻^n} z^j conj(f_w(z)) dσ(z) = r^{∑_i j_i}`. -/
theorem cornerDensity_monomial_moment {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (j : Fin n → ℕ) :
    (∫ z : Fin n → ℂ, PolydiscMoments.monomial j z * conj (cornerDensity hn r z)
        ∂PolydiscMoments.surface n) = (r : ℂ) ^ (∑ i : Fin n, j i) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let G : (Fin n → ℂ) → ℂ := fun z => PolydiscMoments.monomial j z * conj (cornerDensity hn r z)
  have hG_meas : Measurable G :=
    (show Continuous (PolydiscMoments.monomial j) by unfold PolydiscMoments.monomial; fun_prop).measurable.mul
      (continuous_conj.measurable.comp (measurable_cornerDensity hn r))
  have hG_int_surf : Integrable G (PolydiscMoments.surface n) := by
    refine MemLp.integrable (q := 1) le_rfl (MemLp.of_bound hG_meas.aestronglyMeasurable
      (2 ^ (n - 1) / (1 - r) ^ (2 * n - 1)) ?_)
    filter_upwards [PolydiscKernel.surface_support n] with z hz
    dsimp [G]
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PolydiscKernel.poly_bound hz j)).trans
      (cornerDensity_bounds hn hr hr1 z).2
  have hG_int_face : ∀ h : Fin n, Integrable G (PolydiscMoments.face h) := fun h =>
    hG_int_surf.mono_measure (Finset.single_le_sum
      (f := PolydiscMoments.face) (fun _ _ => Measure.zero_le _) (Finset.mem_univ h))
  rw [PolydiscMoments.surface, integral_finsetSum_measure (fun h _ => hG_int_face h)]
  rw [Finset.sum_eq_single i₀]
  · have hprod_fn : ∀ z : Fin n → ℂ, G z =
        ∏ i : Fin n, ((cornerFactor hn r i (z i) : ℂ) * z i ^ j i) := by
      intro z
      dsimp [G, PolydiscMoments.monomial, cornerDensity, cornerDensityReal]
      rw [Complex.conj_ofReal, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => mul_comm _ _)
    simp_rw [hprod_fn]
    rw [PolydiscMoments.face,
      integral_fintype_prod_eq_prod (fun i ζ => (cornerFactor hn r i ζ : ℂ) * ζ ^ j i)]
    refine (Finset.prod_congr rfl (fun i _ => axis_cornerFactor_moment hn hr hr1 i (j i))).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
  · intro h _ hne
    have hae_zero : G =ᵐ[PolydiscMoments.face h] (fun _ => (0 : ℂ)) := by
      filter_upwards [PolydiscKernel.face_support h h] with z hz
      simp only [if_true] at hz
      have hnot : z h ∉ discPatch r := by
        intro hmem
        have hlt := discPatch_subset_ball hr hr1 hmem
        rw [mem_ball_zero_iff, hz] at hlt
        exact lt_irrefl 1 hlt
      have hfac0 : cornerFactor hn r h (z h) = 0 := by
        unfold cornerFactor
        rw [if_neg hne, Set.indicator_of_notMem hnot]
      have hprod0 : cornerDensityReal hn r z = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h) hfac0
      simp [G, cornerDensity, hprod0]
    exact (integral_congr_ae hae_zero).trans (by simp)
  · simp

/-- Unit `L^1` normalization of `cornerDensity` on `∂𝔻^n`. -/
theorem cornerDensity_integral_norm_eq_one {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫ z : Fin n → ℂ, ‖cornerDensity hn r z‖ ∂PolydiscMoments.surface n) = 1 ∧
      (∫⁻ z : Fin n → ℂ, ‖cornerDensity hn r z‖ₑ ∂PolydiscMoments.surface n) = 1 := by
  have hm0 := cornerDensity_monomial_moment hn hr hr1 (fun _ => 0)
  simp only [Finset.sum_const_zero, pow_zero] at hm0
  have heq : (fun z : Fin n → ℂ => ((‖cornerDensity hn r z‖ : ℝ) : ℂ)) =
      (fun z : Fin n → ℂ => PolydiscMoments.monomial (fun _ => 0) z * conj (cornerDensity hn r z)) := by
    funext z
    have hnn := (cornerDensity_bounds hn hr hr1 z).1
    simp [PolydiscMoments.monomial, cornerDensity, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnn]
  have hint1 : (∫ z : Fin n → ℂ, ‖cornerDensity hn r z‖ ∂PolydiscMoments.surface n) = 1 := by
    have h := congrArg Complex.re (hm0.symm.trans (by rw [← heq, integral_complex_ofReal]))
    simpa using h.symm
  refine ⟨hint1, ?_⟩
  have hint_c : Integrable (cornerDensity hn r) (PolydiscMoments.surface n) :=
    (cornerDensity_memLp hn hr hr1 1).integrable le_rfl
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_c, hint1, ENNReal.ofReal_one]

/-- **Exact Projection Identity (`P_s f_w = k_w` on `∂𝔻^n` for all `n ≥ 2`):**
The orthogonal Szegő projection of `cornerDatum` onto `hardy n` equals `reprKernel` at `w = (r, ..., r)`. -/
theorem cornerDatum_projection_eq_reprKernel {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    (SzegoSection.hardy n).starProjection (cornerDatum hn hr hr1) =
      SzegoSection.reprKernel (by omega : 0 < n) (cornerPoint_inside (n := n) hr hr1) := by
  let kSec := SzegoSection.reprKernel (by omega : 0 < n) (cornerPoint_inside (n := n) hr hr1)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (SzegoSection.kernel_hardy (by omega) (cornerPoint_inside hr hr1))
  let d : L2 n := cornerDatum hn hr hr1 - kSec
  have hsub : SzegoSection.hardy n ≤ (ℂ ∙ d)ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    change ⟪HardyDensity.mode j, cornerDatum hn hr hr1 - kSec⟫_ℂ = 0
    rw [inner_sub_right]
    have hm_dat : ⟪HardyDensity.mode j, cornerDatum hn hr hr1⟫_ℂ =
        (r : ℂ) ^ (∑ i : Fin n, j i) := by
      have hswap : ⟪cornerDatum hn hr hr1, HardyDensity.mode j⟫_ℂ =
          (r : ℂ) ^ (∑ i : Fin n, j i) := by
        rw [MeasureTheory.L2.inner_def, ← cornerDensity_monomial_moment hn hr hr1 j]
        refine integral_congr_ae ?_
        filter_upwards [HardyDensity.mode_ae j, cornerDatum_ae hn hr hr1] with z hm hd
        rw [hm, hd]
        simp only [RCLike.inner_apply, ProductCauchy.multi, PolydiscMoments.monomial]
      rw [← inner_conj_symm, hswap, map_pow, Complex.conj_ofReal]
    have hm_ker : ⟪HardyDensity.mode j, kSec⟫_ℂ = (r : ℂ) ^ (∑ i : Fin n, j i) := by
      have hswap : ⟪kSec, HardyDensity.mode j⟫_ℂ = (r : ℂ) ^ (∑ i : Fin n, j i) := by
        rw [SzegoSection.evaluation]
        refine (integral_congr_ae ?_).trans
          ((PolydiscKernel.reproduces (by omega) (cornerPoint_inside hr hr1) j).trans ?_)
        · filter_upwards [HardyDensity.mode_ae j] with z hz
          rw [hz]
          rfl
        · simp [PolydiscMoments.monomial, cornerPoint, Finset.prod_pow_eq_pow_sum]
      rw [← inner_conj_symm, hswap, map_pow, Complex.conj_ofReal]
    rw [hm_dat, hm_ker, sub_self]
  exact fun w hw => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hsub hw)

/-- Almost everywhere on `surface n`, `‖(P_s f_w)(z)‖ = ‖S_n(r conj z_0, ..., r conj z_{n-1})‖`. -/
theorem cornerDatum_projection_norm_ae {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    ∀ᵐ z : Fin n → ℂ ∂PolydiscMoments.surface n,
      ‖((SzegoSection.hardy n).starProjection (cornerDatum hn hr hr1)) z‖ =
        ‖szegoSeries (fun i : Fin n => (r : ℂ) * conj (z i))‖ := by
  rw [cornerDatum_projection_eq_reprKernel hn hr hr1]
  filter_upwards [SzegoSection.repr_ae (by omega) (cornerPoint_inside (n := n) hr hr1)] with z hz
  rw [hz, norm_conj, kernel_eq_szegoSeries]
  rfl

end PolydiscSharp
