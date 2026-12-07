/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Laguerre Ball-Cut Separation, Reciprocal Ball-Surface Fubini, and Sharp Ball-Union Surface Dichotomy

This file formalizes Laguerre ball-cut separation, reciprocal ball-surface Fubini identities,
and the sharp dimension-free ball-union exposed surface-area dichotomy in `ℝⁿ`, building on the
centered maximal-operator framework of E. M. Stein and J.-O. Strömberg (*Ark. Mat.* **21**, 1983,
259–269, Theorem 3, p. 264):

1. **Strict Euclidean Bernoulli sphere-boundary exclusion & exact ball-cut separation:**
   * Strict real-exponent Bernoulli inequalities for `1 + 2 / n` (`n ≥ 1`), ruling out boundary
     ties on `∂B(x, s_S)` at outer moment-ball saddle points where `K_λ(x; S) = 0`.
   * Exact reciprocal ball-surface Fubini identity, surface-area elimination of the exponential
     `(1 - z_i)^{(n-2)/2}` weight, and micro-shell envelope bounds, including the exact dimension
     threshold `6 ≤ n` for `1 + 5 / n` alongside universal validity of `1 + 11 / n` and `< exp 2`
     across all `n ≥ 1`.
2. **Inward normal-collar disjointness & sharp dimension-free `4 max(1, S / r_min)` surface-area
   upper bound:**
   * Containment inside `B(c_α, r_α) ∩ B(p, S + τ)` and strict pairwise disjointness (`zero collar
     collisions`) of inward normal collars across arbitrary overlapping unequal-radius ball unions.
   * Radial Jacobian integral identity, radius monotonicity, and the exact master collar ratio bound
     `< 4 max(1, S / r_min)` (and `< 2 S / r_min` when `r_min ≤ ((log 2) / n) S`) at
     `τ = min(r_min, ((log 2) / n) S)` across all `n ≥ 1`.
   * Exact spherical-shell collar volume formula via `MeasureTheory.Measure.toSphere` across all
     `n ≥ 1` (plus explicit 1D counting-measure identification), yielding the unconditional
     dimension-free surface bound `∑ α ∈ J, area(F_α ∩ B(p, S)) ≤ 4 max(1, S / r_min) n ω_n S^{n-1}`.
3. **Slivnyak–Mecke `(1 / e) (S / r₀)` Boolean algebra vs. `(1 / n) (S / r₀)` equatorial-waist
   suppression:**
   * Exact Slivnyak–Mecke Poisson Boolean algebraic identity at `γ = (ω_n r₀^n)⁻¹`, parallel-slab
     Cavalieri identity, and `2 r₀`-spaced concentric-shell sum bound `≤ S / (2 n r₀)`.
-/
import EuclideanMaximal.Defs
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Set.Card

open Set MeasureTheory Real Filter
open scoped ENNReal Pointwise Interval

namespace EuclideanMaximal

/-!
## 1. Strict Bernoulli Sphere Exclusion, Reciprocal Ball-Surface Fubini, & Micro-Shell Envelope
-/

/-- Strict upper Bernoulli inequality for the Laguerre exponent `1 + 2 / n` (`n ≥ 1`, `u > 0`),
forbidding external sites from sitting on the critical sphere `∂B(x, s_S)`. -/
theorem bernoulli_sphere_exclusion_add {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    1 + (1 + 2 / (n : ℝ)) * u < (1 + u) ^ (1 + 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact one_add_mul_self_lt_rpow_one_add (by linarith) hu.ne'
    (lt_add_of_pos_right 1 (by positivity))

/-- Strict lower Bernoulli inequality for the Laguerre exponent `1 + 2 / n` (`n ≥ 1`, `0 < u ≤ 1`),
forbidding internal sites of `S` from sitting on `∂B(x, s_S)`. -/
theorem bernoulli_sphere_exclusion_sub {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 - (1 + 2 / (n : ℝ)) * u < (1 - u) ^ (1 + 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := one_add_mul_self_lt_rpow_one_add (s := -u) (by linarith) (neg_ne_zero.mpr hu0.ne')
    (p := 1 + 2 / (n : ℝ)) (lt_add_of_pos_right 1 (by positivity))
  simpa [sub_eq_add_neg, mul_neg] using h

/-- Inner ball-cut support bound on `EuclideanSpace ℝ (Fin n)`: at an outer-cap saddle point `x` where `S ⊆ P` satisfies `K_λ(x; S) = 0`
and minimizes `K_λ(x; T)` over nonempty `T ⊆ P`, every site `p ∈ S` lies strictly inside the open
Euclidean ball `Metric.ball x (√(1 + 2 / n) * R_S)`. -/
theorem laguerre_ball_cut_inner_lt {n : ℕ} (hn : 1 ≤ n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (S : Finset (EuclideanSpace ℝ (Fin n))) (hSP : S ⊆ P)
    {c_lam R_S : ℝ} (hR_pos : 0 < R_S)
    (hR_eq : R_S ^ 2 = c_lam * (∑ q ∈ S, w q) ^ (2 / (n : ℝ)))
    (x : EuclideanSpace ℝ (Fin n))
    (hK_zero : ∑ q ∈ S, w q * ‖x - q‖ ^ 2 = (∑ q ∈ S, w q) * R_S ^ 2)
    (hK_min : ∀ T ⊆ P, T.Nonempty →
      c_lam * (∑ q ∈ T, w q) ^ (1 + 2 / (n : ℝ)) ≤ ∑ q ∈ T, w q * ‖x - q‖ ^ 2)
    {p : EuclideanSpace ℝ (Fin n)} (hpS : p ∈ S) :
    ‖x - p‖ < Real.sqrt (1 + 2 / (n : ℝ)) * R_S := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hwp : 0 < w p := hw p (hSP hpS)
  have hmS_pos : 0 < ∑ q ∈ S, w q :=
    Finset.sum_pos (fun q hq => hw q (hSP hq)) ⟨p, hpS⟩
  set mS : ℝ := ∑ q ∈ S, w q
  have h12_pos : 0 < 1 + 2 / (n : ℝ) := by positivity
  have hs_sq : (Real.sqrt (1 + 2 / (n : ℝ)) * R_S) ^ 2 = (1 + 2 / (n : ℝ)) * R_S ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h12_pos.le]
  have hs_pos : 0 < Real.sqrt (1 + 2 / (n : ℝ)) * R_S := by positivity
  suffices hsq : ‖x - p‖ ^ 2 < (Real.sqrt (1 + 2 / (n : ℝ)) * R_S) ^ 2 by
    nlinarith [norm_nonneg (x - p)]
  rw [hs_sq]
  by_cases hErase : (S.erase p).Nonempty
  · set T := S.erase p
    have hTP : T ⊆ P := (Finset.erase_subset p S).trans hSP
    have hmT_eq : ∑ q ∈ T, w q = mS - w p := by
      have := Finset.add_sum_erase S w hpS
      linarith
    have hmT_pos : 0 < ∑ q ∈ T, w q :=
      Finset.sum_pos (fun q hq => hw q (hTP hq)) hErase
    set u : ℝ := w p / mS
    have hu0 : 0 < u := div_pos hwp hmS_pos
    have hu1 : u < 1 := by
      rw [div_lt_one hmS_pos]
      linarith
    have hmT_u : ∑ q ∈ T, w q = mS * (1 - u) := by
      rw [hmT_eq]
      dsimp [u]
      field_simp [hmS_pos.ne']
    have hsum_split : w p * ‖x - p‖ ^ 2 + ∑ q ∈ T, w q * ‖x - q‖ ^ 2 = mS * R_S ^ 2 := by
      rw [← hK_zero]
      exact Finset.add_sum_erase S (fun q => w q * ‖x - q‖ ^ 2) hpS
    have hminT := hK_min T hTP hErase
    have hrpow_T :
        c_lam * (∑ q ∈ T, w q) ^ (1 + 2 / (n : ℝ)) =
          mS * R_S ^ 2 * (1 - u) ^ (1 + 2 / (n : ℝ)) := by
      rw [hmT_u, Real.mul_rpow hmS_pos.le (by linarith)]
      have hmS_pow : mS ^ (1 + 2 / (n : ℝ)) = mS * mS ^ (2 / (n : ℝ)) := by
        rw [Real.rpow_add hmS_pos, Real.rpow_one]
      rw [hmS_pow]
      linear_combination (1 - u) ^ (1 + 2 / (n : ℝ)) * mS * hR_eq.symm
    have hbern := bernoulli_sphere_exclusion_sub hn hu0 hu1.le
    have hwp_bound : w p * ‖x - p‖ ^ 2 < w p * ((1 + 2 / (n : ℝ)) * R_S ^ 2) := by
      have h1 : w p * ‖x - p‖ ^ 2 ≤ mS * R_S ^ 2 * (1 - (1 - u) ^ (1 + 2 / (n : ℝ))) := by
        linarith
      have h2 : mS * R_S ^ 2 * (1 - (1 - u) ^ (1 + 2 / (n : ℝ))) <
          mS * R_S ^ 2 * ((1 + 2 / (n : ℝ)) * u) := by
        have hmR_pos : 0 < mS * R_S ^ 2 := by positivity
        nlinarith
      have h3 : mS * R_S ^ 2 * ((1 + 2 / (n : ℝ)) * u) = w p * ((1 + 2 / (n : ℝ)) * R_S ^ 2) := by
        dsimp [u]
        field_simp [hmS_pos.ne']
      linarith
    exact lt_of_mul_lt_mul_left hwp_bound hwp.le
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hErase
    have hS_single : S = {p} := hErase.resolve_left (Finset.ne_empty_of_mem hpS)
    subst hS_single
    simp only [Finset.sum_singleton, mS] at hK_zero
    have h_eq : ‖x - p‖ ^ 2 = R_S ^ 2 := mul_left_cancel₀ hwp.ne' hK_zero
    have h_two_div : 0 < 2 / (n : ℝ) := by positivity
    nlinarith [sq_pos_of_pos hR_pos]

/-- Outer ball-cut exclusion bound on `EuclideanSpace ℝ (Fin n)`: at an outer-cap saddle point `x` where nonempty `S ⊆ P` satisfies
`K_λ(x; S) = 0` and minimizes `K_λ(x; T)`, every external site `q ∈ P \ S` lies strictly outside
the closed Euclidean ball `Metric.closedBall x (√(1 + 2 / n) * R_S)`. -/
theorem laguerre_ball_cut_outer_gt {n : ℕ} (hn : 1 ≤ n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (S : Finset (EuclideanSpace ℝ (Fin n))) (hSP : S ⊆ P)
    (hS_ne : S.Nonempty) {c_lam R_S : ℝ} (hR_pos : 0 < R_S)
    (hR_eq : R_S ^ 2 = c_lam * (∑ p ∈ S, w p) ^ (2 / (n : ℝ)))
    (x : EuclideanSpace ℝ (Fin n))
    (hK_zero : ∑ p ∈ S, w p * ‖x - p‖ ^ 2 = (∑ p ∈ S, w p) * R_S ^ 2)
    (hK_min : ∀ T ⊆ P, T.Nonempty →
      c_lam * (∑ p ∈ T, w p) ^ (1 + 2 / (n : ℝ)) ≤ ∑ p ∈ T, w p * ‖x - p‖ ^ 2)
    {q : EuclideanSpace ℝ (Fin n)} (hqP : q ∈ P) (hqS : q ∉ S) :
    Real.sqrt (1 + 2 / (n : ℝ)) * R_S < ‖x - q‖ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hwq : 0 < w q := hw q hqP
  have hmS_pos : 0 < ∑ p ∈ S, w p :=
    Finset.sum_pos (fun p hp => hw p (hSP hp)) hS_ne
  set mS : ℝ := ∑ p ∈ S, w p
  set T := insert q S
  have hTP : T ⊆ P := Finset.insert_subset hqP hSP
  have hT_ne : T.Nonempty := Finset.insert_nonempty q S
  set u : ℝ := w q / mS
  have hu0 : 0 < u := div_pos hwq hmS_pos
  have hmT_u : ∑ p ∈ T, w p = mS * (1 + u) := by
    rw [Finset.sum_insert hqS]
    change w q + mS = mS * (1 + w q / mS)
    field_simp [hmS_pos.ne']
    ring
  have hsum_T : ∑ p ∈ T, w p * ‖x - p‖ ^ 2 = w q * ‖x - q‖ ^ 2 + mS * R_S ^ 2 := by
    rw [Finset.sum_insert hqS, hK_zero]
  have hminT := hK_min T hTP hT_ne
  have hrpow_T :
      c_lam * (∑ p ∈ T, w p) ^ (1 + 2 / (n : ℝ)) =
        mS * R_S ^ 2 * (1 + u) ^ (1 + 2 / (n : ℝ)) := by
    rw [hmT_u, Real.mul_rpow hmS_pos.le (by positivity)]
    have hmS_pow : mS ^ (1 + 2 / (n : ℝ)) = mS * mS ^ (2 / (n : ℝ)) := by
      rw [Real.rpow_add hmS_pos, Real.rpow_one]
    rw [hmS_pow]
    linear_combination (1 + u) ^ (1 + 2 / (n : ℝ)) * mS * hR_eq.symm
  have hbern := bernoulli_sphere_exclusion_add hn hu0
  have hwq_bound : w q * ((1 + 2 / (n : ℝ)) * R_S ^ 2) < w q * ‖x - q‖ ^ 2 := by
    have h1 : mS * R_S ^ 2 * ((1 + u) ^ (1 + 2 / (n : ℝ)) - 1) ≤ w q * ‖x - q‖ ^ 2 := by
      linarith
    have h2 : mS * R_S ^ 2 * ((1 + 2 / (n : ℝ)) * u) <
        mS * R_S ^ 2 * ((1 + u) ^ (1 + 2 / (n : ℝ)) - 1) := by
      have hmR_pos : 0 < mS * R_S ^ 2 := by positivity
      nlinarith
    have h3 : mS * R_S ^ 2 * ((1 + 2 / (n : ℝ)) * u) = w q * ((1 + 2 / (n : ℝ)) * R_S ^ 2) := by
      dsimp [u]
      field_simp [hmS_pos.ne']
    linarith
  have hsq : (Real.sqrt (1 + 2 / (n : ℝ)) * R_S) ^ 2 < ‖x - q‖ ^ 2 := by
    have h12_pos : 0 < 1 + 2 / (n : ℝ) := by positivity
    rw [mul_pow, Real.sq_sqrt h12_pos.le]
    exact lt_of_mul_lt_mul_left hwq_bound hwq.le
  have hs_pos : 0 < Real.sqrt (1 + 2 / (n : ℝ)) * R_S := by positivity
  nlinarith [norm_nonneg (x - q)]

/-- Exact sphere-boundary exclusion and open/closed ball-cut equality on `EuclideanSpace ℝ (Fin n)`: no site `p ∈ P` sits
on `Metric.sphere x s_S`, and both `Metric.ball x s_S` and `Metric.closedBall x s_S` cut out `S`
with exact total mass `∑ p ∈ S, w p`. -/
theorem laguerre_ball_cut_exact_separation {n : ℕ} (hn : 1 ≤ n)
    (P : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ p ∈ P, 0 < w p) (S : Finset (EuclideanSpace ℝ (Fin n))) (hSP : S ⊆ P)
    (hS_ne : S.Nonempty) {c_lam R_S : ℝ} (hR_pos : 0 < R_S)
    (hR_eq : R_S ^ 2 = c_lam * (∑ p ∈ S, w p) ^ (2 / (n : ℝ)))
    (x : EuclideanSpace ℝ (Fin n))
    (hK_zero : ∑ p ∈ S, w p * ‖x - p‖ ^ 2 = (∑ p ∈ S, w p) * R_S ^ 2)
    (hK_min : ∀ T ⊆ P, T.Nonempty →
      c_lam * (∑ p ∈ T, w p) ^ (1 + 2 / (n : ℝ)) ≤ ∑ p ∈ T, w p * ‖x - p‖ ^ 2) :
    let s_S := Real.sqrt (1 + 2 / (n : ℝ)) * R_S
    (∀ p ∈ P, p ∉ Metric.sphere x s_S) ∧
      (↑S : Set (EuclideanSpace ℝ (Fin n))) = (↑P : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x s_S ∧
      (↑S : Set (EuclideanSpace ℝ (Fin n))) = (↑P : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall x s_S ∧
      ∑ p ∈ P, (Metric.ball x s_S).indicator w p = ∑ p ∈ S, w p := by
  intro s_S
  have h_in : ∀ p ∈ S, dist p x < s_S := by
    intro p hpS
    rw [dist_comm, dist_eq_norm]
    exact laguerre_ball_cut_inner_lt hn P w hw S hSP hR_pos hR_eq x hK_zero hK_min hpS
  have h_out : ∀ q ∈ P, q ∉ S → s_S < dist q x := by
    intro q hqP hqS
    rw [dist_comm, dist_eq_norm]
    exact laguerre_ball_cut_outer_gt hn P w hw S hSP hS_ne hR_pos hR_eq x hK_zero hK_min hqP hqS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hpP hp_sph
    rw [Metric.mem_sphere] at hp_sph
    by_cases hpS : p ∈ S
    · exact (h_in p hpS).ne hp_sph
    · exact (h_out p hpP hpS).ne' hp_sph
  · ext p
    simp only [Set.mem_inter_iff, Finset.mem_coe, Metric.mem_ball]
    exact ⟨fun hpS => ⟨hSP hpS, h_in p hpS⟩,
      fun ⟨hpP, hd⟩ => by_contra fun hpS => by linarith [h_out p hpP hpS]⟩
  · ext p
    simp only [Set.mem_inter_iff, Finset.mem_coe, Metric.mem_closedBall]
    exact ⟨fun hpS => ⟨hSP hpS, (h_in p hpS).le⟩,
      fun ⟨hpP, hd⟩ => by_contra fun hpS => by linarith [h_out p hpP hpS]⟩
  · rw [← Finset.sum_subset hSP]
    · refine Finset.sum_congr rfl fun p hpS => ?_
      exact Set.indicator_of_mem (Metric.mem_ball.mpr (h_in p hpS)) w
    · intro q hqP hqS
      exact Set.indicator_of_notMem
        (fun hmem => by linarith [h_out q hqP hqS, Metric.mem_ball.mp hmem]) w

/-- Single-face Tonelli identity in `ℝ≥0∞` on `EuclideanSpace ℝ (Fin n)`: if `μ(B(x, s)) = ofReal m`
for every `x ∈ F`, then `ofReal m * σ(F) = ∫⁻ p, σ(F ∩ B(p, s)) ∂μ`. -/
theorem reciprocal_ball_surface_single_lintegral {n : ℕ}
    (μ σ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] [SFinite σ]
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : MeasurableSet F)
    (s m : ℝ) (hm : ∀ x ∈ F, μ (Metric.ball x s) = ENNReal.ofReal m) :
    ENNReal.ofReal m * σ F = ∫⁻ p, σ (F ∩ Metric.ball p s) ∂μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let S_rel : Set (E × E) := (F ×ˢ Set.univ) ∩ {q : E × E | dist q.1 q.2 < s}
  have hS_meas : MeasurableSet S_rel :=
    (hF.prod MeasurableSet.univ).inter (isOpen_lt continuous_dist continuous_const).measurableSet
  have h_f_meas : Measurable (fun q : E × E => S_rel.indicator (1 : E × E → ENNReal) q) :=
    measurable_const.indicator hS_meas
  have h_swap :
      (∫⁻ x, ∫⁻ p, S_rel.indicator (1 : E × E → ENNReal) (x, p) ∂μ ∂σ) =
        ∫⁻ p, ∫⁻ x, S_rel.indicator (1 : E × E → ENNReal) (x, p) ∂σ ∂μ :=
    lintegral_lintegral_swap h_f_meas.aemeasurable
  have h_lhs :
      (∫⁻ x, ∫⁻ p, S_rel.indicator (1 : E × E → ENNReal) (x, p) ∂μ ∂σ) =
        ENNReal.ofReal m * σ F := by
    have h_inner : ∀ x : E,
        (∫⁻ p, S_rel.indicator (1 : E × E → ENNReal) (x, p) ∂μ) =
          F.indicator (fun _ => ENNReal.ofReal m) x := by
      intro x
      by_cases hx : x ∈ F
      · have h_eq : (fun p : E => S_rel.indicator (1 : E × E → ENNReal) (x, p)) =
            (Metric.ball x s).indicator 1 := by
          ext p
          by_cases hp : dist x p < s
          · have hp1 : (x, p) ∈ S_rel := ⟨⟨hx, trivial⟩, hp⟩
            have hp2 : p ∈ Metric.ball x s := by simpa [Metric.mem_ball, dist_comm] using hp
            simp [hp1, hp2]
          · have hp1 : (x, p) ∉ S_rel := fun h => hp h.2
            have hp2 : p ∉ Metric.ball x s := by simpa [Metric.mem_ball, dist_comm] using hp
            simp [hp1, hp2]
        rw [h_eq, lintegral_indicator_one Metric.isOpen_ball.measurableSet, hm x hx,
          Set.indicator_of_mem hx]
      · have h_eq : (fun p : E => S_rel.indicator (1 : E × E → ENNReal) (x, p)) =
            fun _ => 0 := by
          ext p
          have hp1 : (x, p) ∉ S_rel := fun h => hx h.1.1
          simp [hp1]
        rw [h_eq, lintegral_zero, Set.indicator_of_notMem hx]
    simp_rw [h_inner]
    rw [lintegral_indicator hF, lintegral_const, Measure.restrict_apply_univ]
  have h_rhs :
      (∫⁻ p, ∫⁻ x, S_rel.indicator (1 : E × E → ENNReal) (x, p) ∂σ ∂μ) =
        ∫⁻ p, σ (F ∩ Metric.ball p s) ∂μ := by
    congr 1 with p
    have h_eq : (fun x : E => S_rel.indicator (1 : E × E → ENNReal) (x, p)) =
        (F ∩ Metric.ball p s).indicator 1 := by
      ext x
      by_cases hx : x ∈ F ∧ dist x p < s
      · have hx1 : (x, p) ∈ S_rel := ⟨⟨hx.1, trivial⟩, hx.2⟩
        have hx2 : x ∈ F ∩ Metric.ball p s := ⟨hx.1, hx.2⟩
        simp [hx1, hx2]
      · have hx1 : (x, p) ∉ S_rel := fun h => hx ⟨h.1.1, h.2⟩
        have hx2 : x ∉ F ∩ Metric.ball p s := fun h => hx ⟨h.1, h.2⟩
        simp [hx1, hx2]
    rw [h_eq, lintegral_indicator_one (hF.inter Metric.isOpen_ball.measurableSet)]
  rw [← h_lhs, h_swap, h_rhs]

/-- Single-face real Bochner integral reciprocal Fubini identity on `EuclideanSpace ℝ (Fin n)`. -/
theorem reciprocal_ball_surface_single {n : ℕ}
    (μ σ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] [SFinite σ]
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : MeasurableSet F) (hF_fin : σ F ≠ ⊤)
    (s m : ℝ) (hm_nn : 0 ≤ m)
    (hm : ∀ x ∈ F, μ (Metric.ball x s) = ENNReal.ofReal m) :
    Integrable (fun p => σ.real (F ∩ Metric.ball p s)) μ ∧
      m * σ.real F = ∫ p, σ.real (F ∩ Metric.ball p s) ∂μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let S_rel : Set (E × E) := (F ×ˢ Set.univ) ∩ {q : E × E | dist q.1 q.2 < s}
  have hS_meas : MeasurableSet S_rel :=
    (hF.prod MeasurableSet.univ).inter (isOpen_lt continuous_dist continuous_const).measurableSet
  have h_meas_enn : Measurable (fun p : E => σ (F ∩ Metric.ball p s)) := by
    have h_eq : (fun p : E => σ (F ∩ Metric.ball p s)) =
        fun p => ∫⁻ x, S_rel.indicator (1 : E × E → ENNReal) (x, p) ∂σ := by
      ext p
      have h_ind : (fun x : E => S_rel.indicator (1 : E × E → ENNReal) (x, p)) =
          (F ∩ Metric.ball p s).indicator 1 := by
        ext x
        by_cases hx : x ∈ F ∧ dist x p < s
        · have hx1 : (x, p) ∈ S_rel := ⟨⟨hx.1, trivial⟩, hx.2⟩
          have hx2 : x ∈ F ∩ Metric.ball p s := ⟨hx.1, hx.2⟩
          simp [hx1, hx2]
        · have hx1 : (x, p) ∉ S_rel := fun h => hx ⟨h.1.1, h.2⟩
          have hx2 : x ∉ F ∩ Metric.ball p s := fun h => hx ⟨h.1, h.2⟩
          simp [hx1, hx2]
      rw [h_ind, lintegral_indicator_one (hF.inter Metric.isOpen_ball.measurableSet)]
    rw [h_eq]
    exact (measurable_const.indicator hS_meas).lintegral_prod_left'
  have h_meas_real : Measurable (fun p : E => σ.real (F ∩ Metric.ball p s)) :=
    h_meas_enn.ennreal_toReal
  have h_lt_top : ∀ p : E, σ (F ∩ Metric.ball p s) < ⊤ := fun p =>
    (measure_mono Set.inter_subset_left).trans_lt hF_fin.lt_top
  have h_integrable : Integrable (fun p : E => σ.real (F ∩ Metric.ball p s)) μ := by
    refine Integrable.mono' (integrable_const (σ.real F)) h_meas_real.aestronglyMeasurable ?_
    refine ae_of_all μ fun p => ?_
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono Set.inter_subset_left hF_fin
  refine ⟨h_integrable, ?_⟩
  have h_toReal := congrArg ENNReal.toReal
    (reciprocal_ball_surface_single_lintegral μ σ hF s m hm)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm_nn] at h_toReal
  rw [Measure.real, h_toReal, ← integral_toReal h_meas_enn.aemeasurable
    (ae_of_all μ fun p => h_lt_top p)]
  rfl

/-- Exact reciprocal ball-surface Fubini identity:
for pairwise disjoint measurable faces `{F i}_{i ∈ J}` with finite `σ`-area and radii `s i`
satisfying `μ (Metric.ball x (s i)) = ENNReal.ofReal (m i)` on `F i`,
`∑ i ∈ J, m i * σ.real (F i) = ∫ p, σ.real (⋃ i ∈ J, F i ∩ Metric.ball p (s i)) ∂μ`. -/
theorem reciprocal_ball_surface_fubini {n : ℕ} {ι : Type*} (J : Finset ι)
    (μ σ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] [SFinite σ]
    (F : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hF_meas : ∀ i ∈ J, MeasurableSet (F i))
    (hF_fin : ∀ i ∈ J, σ (F i) ≠ ⊤)
    (hF_disj : (J : Set ι).PairwiseDisjoint F)
    (s m : ι → ℝ) (hm_nn : ∀ i ∈ J, 0 ≤ m i)
    (hm : ∀ i ∈ J, ∀ x ∈ F i, μ (Metric.ball x (s i)) = ENNReal.ofReal (m i)) :
    ∑ i ∈ J, m i * σ.real (F i) =
      ∫ p, σ.real (⋃ i ∈ J, F i ∩ Metric.ball p (s i)) ∂μ := by
  have h_single : ∀ i ∈ J,
      Integrable (fun p => σ.real (F i ∩ Metric.ball p (s i))) μ ∧
        m i * σ.real (F i) = ∫ p, σ.real (F i ∩ Metric.ball p (s i)) ∂μ :=
    fun i hi => reciprocal_ball_surface_single μ σ (hF_meas i hi) (hF_fin i hi)
      (s i) (m i) (hm_nn i hi) (hm i hi)
  calc
    ∑ i ∈ J, m i * σ.real (F i)
      = ∑ i ∈ J, ∫ p, σ.real (F i ∩ Metric.ball p (s i)) ∂μ :=
        Finset.sum_congr rfl fun i hi => (h_single i hi).2
    _ = ∫ p, (∑ i ∈ J, σ.real (F i ∩ Metric.ball p (s i))) ∂μ :=
        (integral_finsetSum J fun i hi => (h_single i hi).1).symm
    _ = ∫ p, σ.real (⋃ i ∈ J, F i ∩ Metric.ball p (s i)) ∂μ := by
        congr 1 with p
        have h_disj_p : (J : Set ι).PairwiseDisjoint (fun i => F i ∩ Metric.ball p (s i)) := by
          intro i hi j hj hij
          exact (hF_disj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
        have h_meas_p : ∀ i ∈ J, MeasurableSet (F i ∩ Metric.ball p (s i)) :=
          fun i hi => (hF_meas i hi).inter Metric.isOpen_ball.measurableSet
        have h_fin_p : ∀ i ∈ J, σ (F i ∩ Metric.ball p (s i)) ≠ ⊤ := fun i hi =>
          ((measure_mono Set.inter_subset_left).trans_lt (hF_fin i hi).lt_top).ne
        have h_union : σ (⋃ i ∈ J, F i ∩ Metric.ball p (s i)) =
            ∑ i ∈ J, σ (F i ∩ Metric.ball p (s i)) :=
          measure_biUnion_finset h_disj_p h_meas_p
        simp only [Measure.real, h_union]
        exact (ENNReal.toReal_sum fun i hi => h_fin_p i hi).symm

/-- Real-indicator-integral formulation of `reciprocal_ball_surface_fubini`:
assuming `∫ p, (Metric.ball x (s i)).indicator 1 p ∂μ = m i` for all `x ∈ F i`. -/
theorem reciprocal_ball_surface_fubini_indicator {n : ℕ} {ι : Type*} (J : Finset ι)
    (μ σ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] [SFinite σ]
    (F : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hF_meas : ∀ i ∈ J, MeasurableSet (F i))
    (hF_fin : ∀ i ∈ J, σ (F i) ≠ ⊤)
    (hF_disj : (J : Set ι).PairwiseDisjoint F)
    (s m : ι → ℝ)
    (hm : ∀ i ∈ J, ∀ x ∈ F i,
      ∫ p, (Metric.ball x (s i)).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) p ∂μ = m i) :
    ∑ i ∈ J, m i * σ.real (F i) =
      ∫ p, σ.real (⋃ i ∈ J, F i ∩ Metric.ball p (s i)) ∂μ := by
  classical
  let m' : ι → ℝ := fun i => if (F i).Nonempty then m i else 0
  have hm'_nn : ∀ i ∈ J, 0 ≤ m' i := by
    intro i hi
    dsimp [m']
    split_ifs with hne
    · obtain ⟨x, hx⟩ := hne
      rw [← hm i hi x hx]
      exact integral_nonneg fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) p
    · exact le_rfl
  have hm'_ball : ∀ i ∈ J, ∀ x ∈ F i, μ (Metric.ball x (s i)) = ENNReal.ofReal (m' i) := by
    intro i hi x hx
    have hne : (F i).Nonempty := ⟨x, hx⟩
    have h_ind : ∫ p, (Metric.ball x (s i)).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) p ∂μ =
        μ.real (Metric.ball x (s i)) := by
      rw [integral_indicator_one Metric.isOpen_ball.measurableSet]
    have h_eq : m' i = μ.real (Metric.ball x (s i)) := by
      dsimp [m']
      split_ifs
      rw [← hm i hi x hx, h_ind]
    rw [h_eq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have h_sum_eq : ∑ i ∈ J, m i * σ.real (F i) = ∑ i ∈ J, m' i * σ.real (F i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [m']
    split_ifs with hne
    · rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  rw [h_sum_eq]
  exact reciprocal_ball_surface_fubini J μ σ F hF_meas hF_fin hF_disj s m' hm'_nn hm'_ball

/-- Surface-area reduction of the Coarea–Laguerre functional `Ψ_J`, eliminating the exponential `(1 - z_i)^{(n-2)/2}` weight in favor of Euclidean
surface area and rewriting it as a reciprocal `μ`-integral. -/
theorem reciprocal_ball_surface_psi_reduction {n : ℕ} (hn : 1 ≤ n) {ι : Type*} (J : Finset ι)
    (μ σ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] [SFinite σ]
    (F : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hF_meas : ∀ i ∈ J, MeasurableSet (F i))
    (hF_fin : ∀ i ∈ J, σ (F i) ≠ ⊤)
    (s m R z Theta : ι → ℝ) (M : ℝ)
    (hm_nn : ∀ i ∈ J, 0 ≤ m i)
    (hm : ∀ i ∈ J, ∀ x ∈ F i, μ (Metric.ball x (s i)) = ENNReal.ofReal (m i))
    (hR : ∀ i ∈ J, 0 < R i) (hz : ∀ i ∈ J, z i < 1)
    (hArea : ∀ i ∈ J,
      σ.real (F i) =
        Theta i * ((n : ℝ) * omega_n n * R i ^ (n - 1) * (1 - z i) ^ (((n : ℝ) - 1) / 2))) :
    (1 / M) * ∑ i ∈ J, m i * (1 - z i) ^ (((n : ℝ) - 2) / 2) * Theta i =
      (1 / M) * ∑ i ∈ J,
        m i * σ.real (F i) / ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i)) ∧
    (1 / M) * ∑ i ∈ J,
        m i * σ.real (F i) / ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i)) =
      (1 / M) * ∫ p,
        (∑ i ∈ J, σ.real (F i ∩ Metric.ball p (s i)) /
          ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))) ∂μ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have homega : 0 < omega_n n := omega_n_pos n
  refine ⟨?_, ?_⟩
  · congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1z : 0 < 1 - z i := sub_pos.mpr (hz i hi)
    have hRi : 0 < R i ^ (n - 1) := pow_pos (hR i hi) _
    have hsqrt_pos : 0 < Real.sqrt (1 - z i) := Real.sqrt_pos.mpr h1z
    have hrpow_split :
        (1 - z i) ^ (((n : ℝ) - 1) / 2) =
          (1 - z i) ^ (((n : ℝ) - 2) / 2) * Real.sqrt (1 - z i) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1z]
      congr 1
      ring
    rw [hArea i hi, hrpow_split]
    have hden_ne : (n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i) ≠ 0 := by positivity
    field_simp [hden_ne]
  · congr 1
    have h_single : ∀ i ∈ J,
        Integrable (fun p => σ.real (F i ∩ Metric.ball p (s i)) /
          ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))) μ ∧
        m i * σ.real (F i) / ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i)) =
          ∫ p, σ.real (F i ∩ Metric.ball p (s i)) /
            ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i)) ∂μ := by
      intro i hi
      obtain ⟨hint, heq⟩ := reciprocal_ball_surface_single μ σ (hF_meas i hi) (hF_fin i hi)
        (s i) (m i) (hm_nn i hi) (hm i hi)
      refine ⟨hint.div_const _, ?_⟩
      rw [MeasureTheory.integral_div, ← heq]
    calc
      ∑ i ∈ J, m i * σ.real (F i) / ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))
        = ∑ i ∈ J, ∫ p, σ.real (F i ∩ Metric.ball p (s i)) /
            ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i)) ∂μ :=
          Finset.sum_congr rfl fun i hi => (h_single i hi).2
      _ = ∫ p, (∑ i ∈ J, σ.real (F i ∩ Metric.ball p (s i)) /
            ((n : ℝ) * omega_n n * R i ^ (n - 1) * Real.sqrt (1 - z i))) ∂μ :=
          (integral_finsetSum J fun i hi => (h_single i hi).1).symm

/-- Micro-shell reciprocal Fubini upper bound:
when `s i ≤ S_k` for all `i ∈ J`, enlarging each ball `B(p, s i)` to `B(p, S_k)` bounds
`∑ i ∈ J, m i * σ.real (F i)` by `∫ p, σ.real ((⋃ i ∈ J, F i) ∩ Metric.ball p S_k) ∂μ`. -/
theorem micro_shell_reciprocal_fubini_le {n : ℕ} {ι : Type*} (J : Finset ι)
    (μ σ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] [SFinite σ]
    (F : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hF_meas : ∀ i ∈ J, MeasurableSet (F i))
    (hF_fin : ∀ i ∈ J, σ (F i) ≠ ⊤)
    (hF_disj : (J : Set ι).PairwiseDisjoint F)
    (s m : ι → ℝ) (S_k : ℝ)
    (hm_nn : ∀ i ∈ J, 0 ≤ m i)
    (hm : ∀ i ∈ J, ∀ x ∈ F i, μ (Metric.ball x (s i)) = ENNReal.ofReal (m i))
    (hs_le : ∀ i ∈ J, s i ≤ S_k) :
    ∑ i ∈ J, m i * σ.real (F i) ≤
      ∫ p, σ.real ((⋃ i ∈ J, F i) ∩ Metric.ball p S_k) ∂μ := by
  rw [reciprocal_ball_surface_fubini J μ σ F hF_meas hF_fin hF_disj s m hm_nn hm]
  have hU_meas : MeasurableSet (⋃ i ∈ J, F i) :=
    Finset.measurableSet_biUnion J hF_meas
  have hU_fin : σ (⋃ i ∈ J, F i) ≠ ⊤ := by
    refine ((measure_biUnion_finset_le J F).trans_lt ?_).ne
    exact ENNReal.sum_lt_top.mpr fun i hi => (hF_fin i hi).lt_top
  have h_lhs_int : Integrable (fun p => σ.real (⋃ i ∈ J, F i ∩ Metric.ball p (s i))) μ := by
    have h_eq : (fun p => σ.real (⋃ i ∈ J, F i ∩ Metric.ball p (s i))) =
        fun p => ∑ i ∈ J, σ.real (F i ∩ Metric.ball p (s i)) := by
      ext p
      have h_disj_p : (J : Set ι).PairwiseDisjoint (fun i => F i ∩ Metric.ball p (s i)) :=
        fun i hi j hj hij => (hF_disj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
      have h_meas_p : ∀ i ∈ J, MeasurableSet (F i ∩ Metric.ball p (s i)) :=
        fun i hi => (hF_meas i hi).inter Metric.isOpen_ball.measurableSet
      have h_fin_p : ∀ i ∈ J, σ (F i ∩ Metric.ball p (s i)) ≠ ⊤ := fun i hi =>
        ((measure_mono Set.inter_subset_left).trans_lt (hF_fin i hi).lt_top).ne
      simp only [Measure.real, measure_biUnion_finset h_disj_p h_meas_p]
      exact ENNReal.toReal_sum fun i hi => h_fin_p i hi
    rw [h_eq]
    exact integrable_finsetSum J fun i hi =>
      (reciprocal_ball_surface_single μ σ (hF_meas i hi) (hF_fin i hi)
        (s i) (m i) (hm_nn i hi) (hm i hi)).1
  have h_rhs_int : Integrable (fun p => σ.real ((⋃ i ∈ J, F i) ∩ Metric.ball p S_k)) μ := by
    -- Rewrite as constant mass `m = 1` isn't assumed on `μ`, so prove measurability + boundedness directly!
    let E := EuclideanSpace ℝ (Fin n)
    let U := ⋃ i ∈ J, F i
    let S_rel : Set (E × E) := (U ×ˢ Set.univ) ∩ {q : E × E | dist q.1 q.2 < S_k}
    have hS_meas : MeasurableSet S_rel :=
      (hU_meas.prod MeasurableSet.univ).inter
        (isOpen_lt continuous_dist continuous_const).measurableSet
    have h_meas_enn : Measurable (fun p : E => σ (U ∩ Metric.ball p S_k)) := by
      have h_eq : (fun p : E => σ (U ∩ Metric.ball p S_k)) =
          fun p => ∫⁻ x, S_rel.indicator (1 : E × E → ENNReal) (x, p) ∂σ := by
        ext p
        have h_ind : (fun x : E => S_rel.indicator (1 : E × E → ENNReal) (x, p)) =
            (U ∩ Metric.ball p S_k).indicator 1 := by
          ext x
          by_cases hx : x ∈ U ∧ dist x p < S_k
          · simp [S_rel, hx, Metric.mem_ball]
          · have hx1 : (x, p) ∉ S_rel := fun h => hx ⟨h.1.1, h.2⟩
            have hx2 : x ∉ U ∩ Metric.ball p S_k := fun h => hx ⟨h.1, h.2⟩
            simp [hx1, hx2]
        rw [h_ind, lintegral_indicator_one (hU_meas.inter Metric.isOpen_ball.measurableSet)]
      rw [h_eq]
      exact (measurable_const.indicator hS_meas).lintegral_prod_left'
    refine Integrable.mono' (integrable_const (σ.real U)) h_meas_enn.ennreal_toReal.aestronglyMeasurable ?_
    refine ae_of_all μ fun p => ?_
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono Set.inter_subset_left hU_fin
  refine integral_mono h_lhs_int h_rhs_int fun p => ?_
  refine measureReal_mono ?_ ((measure_mono Set.inter_subset_left).trans_lt hU_fin.lt_top).ne
  rintro x hx
  simp only [Set.mem_iUnion, Set.mem_inter_iff] at hx ⊢
  obtain ⟨i, hi, hxF, hxB⟩ := hx
  exact ⟨⟨i, hi, hxF⟩, Metric.ball_subset_ball (hs_le i hi) hxB⟩

/-- Exact cubic expansion of `(S_k / R_*)² = (1 + 2 / n) * (1 + 1 / n)²`. -/
theorem micro_shell_ratio_sq_eq (n : ℕ) :
    (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2 =
      1 + 4 / (n : ℝ) + 5 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 3 := by
  ring

/-- Exact dimension threshold for the `1 + 5 / n` micro-shell envelope: for `1 ≤ n`, `(1 + 2 / n) * (1 + 1 / n)² ≤ 1 + 5 / n` holds
if and only if `6 ≤ n` (failing for `1 ≤ n ≤ 5`). -/
theorem micro_shell_le_one_add_five_div_iff {n : ℕ} (hn : 1 ≤ n) :
    (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2 ≤ 1 + 5 / (n : ℝ) ↔ 6 ≤ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3_pos : 0 < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  constructor
  · intro h
    have hmul : ((1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2) * (n : ℝ) ^ 3 ≤
        (1 + 5 / (n : ℝ)) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right h hn3_pos.le
    have hpoly : 5 * (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
      have hlhs : ((1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2) * (n : ℝ) ^ 3 =
          (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 2 := by
        field_simp [hn_pos.ne']
        ring
      have hrhs : (1 + 5 / (n : ℝ)) * (n : ℝ) ^ 3 = (n : ℝ) ^ 3 + 5 * (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
    have hnat : 5 * n + 2 ≤ n ^ 2 := by exact_mod_cast hpoly
    by_contra hlt
    push Not at hlt
    interval_cases n <;> omega
  · intro h6
    have h6_real : (6 : ℝ) ≤ n := by exact_mod_cast h6
    have hpoly : ((1 + 5 / (n : ℝ)) - (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2) * (n : ℝ) ^ 3 =
        ((n : ℝ) - 6) * ((n : ℝ) + 1) + 4 := by
      field_simp [hn_pos.ne']
      ring
    have hprod_nn : 0 ≤ ((1 + 5 / (n : ℝ)) - (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2) *
        (n : ℝ) ^ 3 := by
      rw [hpoly]
      nlinarith
    have hdiff_nn : 0 ≤ (1 + 5 / (n : ℝ)) - (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2 :=
      nonneg_of_mul_nonneg_left hprod_nn hn3_pos
    linarith

/-- Universal micro-shell quadratic upper bound `(1 + 2 / n) * (1 + 1 / n)² ≤ 1 + 11 / n` valid
for all `n ≥ 1`. -/
theorem micro_shell_le_one_add_eleven_div {n : ℕ} (hn : 1 ≤ n) :
    (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2 ≤ 1 + 11 / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3_pos : 0 < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  have hpoly : ((1 + 11 / (n : ℝ)) - (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2) * (n : ℝ) ^ 3 =
      ((n : ℝ) - 1) * (7 * (n : ℝ) + 2) := by
    field_simp [hn_pos.ne']
    ring
  have hprod_nn : 0 ≤ ((1 + 11 / (n : ℝ)) - (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2) *
      (n : ℝ) ^ 3 := by
    rw [hpoly]
    nlinarith
  have hdiff_nn : 0 ≤ (1 + 11 / (n : ℝ)) - (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ^ 2 :=
    nonneg_of_mul_nonneg_left hprod_nn hn3_pos
  linarith

/-- Universal exponential micro-shell bound:
for all `n ≥ 1`, `((1 + 2 / n)^{1/2} * (1 + 1 / n))^n < exp 2`. -/
theorem micro_shell_rpow_pow_lt_exp_two {n : ℕ} (hn : 1 ≤ n) :
    ((1 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 2) * (1 + 1 / (n : ℝ))) ^ n < Real.exp 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have h1 : 1 + 2 / (n : ℝ) < Real.exp (2 / (n : ℝ)) := by
    have := add_one_lt_exp (x := 2 / (n : ℝ)) (by positivity)
    linarith
  have h1_half : (1 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 2) < Real.exp (1 / (n : ℝ)) := by
    calc
      (1 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 2)
        < (Real.exp (2 / (n : ℝ))) ^ ((1 : ℝ) / 2) :=
          Real.rpow_lt_rpow (by positivity) h1 (by positivity)
      _ = Real.exp ((2 / (n : ℝ)) * ((1 : ℝ) / 2)) :=
          (Real.exp_mul (2 / (n : ℝ)) ((1 : ℝ) / 2)).symm
      _ = Real.exp (1 / (n : ℝ)) := by congr 1; ring
  have h2 : 1 + 1 / (n : ℝ) < Real.exp (1 / (n : ℝ)) := by
    have := add_one_lt_exp (x := 1 / (n : ℝ)) (by positivity)
    linarith
  have hprod :
      (1 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 2) * (1 + 1 / (n : ℝ)) < Real.exp (2 / (n : ℝ)) := by
    calc
      (1 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 2) * (1 + 1 / (n : ℝ))
        < Real.exp (1 / (n : ℝ)) * Real.exp (1 / (n : ℝ)) :=
          mul_lt_mul'' h1_half h2 (by positivity) (by positivity)
      _ = Real.exp (1 / (n : ℝ) + 1 / (n : ℝ)) := (Real.exp_add _ _).symm
      _ = Real.exp (2 / (n : ℝ)) := by congr 1; ring
  calc
    ((1 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 2) * (1 + 1 / (n : ℝ))) ^ n
      < (Real.exp (2 / (n : ℝ))) ^ n :=
        pow_lt_pow_left₀ hprod (by positivity) hn_ne
    _ = Real.exp ((n : ℝ) * (2 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp 2 := by
        congr 1
        field_simp [hn_pos.ne']

/-- Universal `(n - 1)`-power micro-shell envelope bound:
for all `n ≥ 1`, `((1 + 2 / n)^{1/2} * (1 + 1 / n))^{n - 1} < exp 2`. -/
theorem micro_shell_rpow_pow_pred_lt_exp_two {n : ℕ} (hn : 1 ≤ n) :
    ((1 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 2) * (1 + 1 / (n : ℝ))) ^ (n - 1) < Real.exp 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase_ge_one : 1 ≤ (1 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 2) * (1 + 1 / (n : ℝ)) := by
    have h1 : 1 ≤ (1 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [div_pos zero_lt_two hn_pos]) (by positivity)
    have h2 : 1 ≤ 1 + 1 / (n : ℝ) := by linarith [div_pos zero_lt_one hn_pos]
    nlinarith
  exact (pow_le_pow_right₀ hbase_ge_one (Nat.sub_le n 1)).trans_lt
    (micro_shell_rpow_pow_lt_exp_two hn)

/-!
## 2. Inward Normal-Collar Disjointness & Sharp Dimension-Free `4 max(1, S / r_min)` Surface Bound
-/

/-- Strictly exposed outer spherical face of ball `α ∈ I` inside a finite Euclidean ball union
`⋃ β ∈ I, B(c β, r β)`:
`F α = sphere (c α) (r α) \ ⋃ β ∈ I.erase α, closedBall (c β) (r β)`. -/
noncomputable def exposedBallFace {n : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ) (α : ι) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere (c α) (r α) \ ⋃ β ∈ I.erase α, Metric.closedBall (c β) (r β)

/-- Truncated inward-normal collar over `exposedBallFace I c r α ∩ Metric.ball p S` of radial
thickness `τ`. -/
noncomputable def inwardNormalCollar {n : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (α : ι) (τ : ℝ) (p : EuclideanSpace ℝ (Fin n)) (S : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ x ∈ exposedBallFace I c r α ∩ Metric.ball p S,
    ∃ t ∈ Set.Ioo (0 : ℝ) τ, y = x + (t / r α) • (c α - x)}

theorem measurableSet_exposedBallFace {n : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ) (α : ι) :
    MeasurableSet (exposedBallFace I c r α) :=
  Metric.isClosed_sphere.measurableSet.diff
    (Finset.measurableSet_biUnion (I.erase α) fun _ _ => Metric.isClosed_closedBall.measurableSet)

/-- Unconditional collar containment: for `0 < τ ≤ r_min ≤ r α`,
every point of the inward normal collar lies inside `Metric.ball (c α) (r α) ∩ Metric.ball p (S + τ)`. -/
theorem inwardNormalCollar_subset_ball_inter_ball {n : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (α : ι) {τ r_min S : ℝ} (p : EuclideanSpace ℝ (Fin n))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ r_min) (hr_le : r_min ≤ r α) :
    {y | ∃ x ∈ (Metric.sphere (c α) (r α) \ ⋃ β ∈ I.erase α, Metric.closedBall (c β) (r β)) ∩
        Metric.ball p S,
      ∃ t ∈ Set.Ioo (0 : ℝ) τ, y = x + (t / r α) • (c α - x)} ⊆
      Metric.ball (c α) (r α) ∩ Metric.ball p (S + τ) := by
  have hr_pos : 0 < r α := (hτ_pos.trans_le hτ_le).trans_le hr_le
  rintro y ⟨x, ⟨⟨hx_sph, _⟩, hx_ball⟩, t, ⟨ht0, htτ⟩, rfl⟩
  have hx_norm : ‖x - c α‖ = r α := by simpa [Metric.mem_sphere, dist_eq_norm] using hx_sph
  have hcx_norm : ‖c α - x‖ = r α := by rw [norm_sub_rev, hx_norm]
  have ht_le_r : t ≤ r α := htτ.le.trans (hτ_le.trans hr_le)
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have h_diff : x + (t / r α) • (c α - x) - c α = (1 - t / r α) • (x - c α) := by
      rw [sub_smul, one_smul, ← neg_sub x (c α), smul_neg]
      abel
    rw [h_diff, norm_smul, Real.norm_eq_abs, hx_norm]
    have h1 : 0 ≤ 1 - t / r α := sub_nonneg.mpr ((div_le_one hr_pos).mpr ht_le_r)
    rw [abs_of_nonneg h1]
    have h_eq : (1 - t / r α) * r α = r α - t := by field_simp [hr_pos.ne']
    linarith
  · rw [Metric.mem_ball, dist_eq_norm] at hx_ball ⊢
    have h_split : x + (t / r α) • (c α - x) - p = (x - p) + (t / r α) • (c α - x) := by abel
    rw [h_split]
    calc
      ‖(x - p) + (t / r α) • (c α - x)‖
        ≤ ‖x - p‖ + ‖(t / r α) • (c α - x)‖ := norm_add_le _ _
      _ = ‖x - p‖ + (t / r α) * r α := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht0 hr_pos), hcx_norm]
      _ = ‖x - p‖ + t := by field_simp [hr_pos.ne']
      _ < S + τ := add_lt_add hx_ball htτ

/-- Unconditional zero-collision disjointness of inward normal collars: for any `J ⊆ I` and distinct `α ≠ β` in `J`
with `0 < τ ≤ r_min` and `r α ≥ r_min`, `r β ≥ r_min`, the inward normal collars of `α` and `β`
are strictly disjoint. -/
theorem disjoint_inwardNormalCollar {n : ℕ} {ι : Type*} [DecidableEq ι]
    {I J : Finset ι} (hJI : J ⊆ I)
    (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    {τ r_min S : ℝ} (p : EuclideanSpace ℝ (Fin n))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ r_min)
    (hr : ∀ α ∈ J, r_min ≤ r α)
    {α β : ι} (hα : α ∈ J) (hβ : β ∈ J) (hαβ : α ≠ β) :
    Disjoint
      {y | ∃ x ∈ (Metric.sphere (c α) (r α) \ ⋃ γ ∈ I.erase α, Metric.closedBall (c γ) (r γ)) ∩
          Metric.ball p S,
        ∃ t ∈ Set.Ioo (0 : ℝ) τ, y = x + (t / r α) • (c α - x)}
      {y | ∃ x ∈ (Metric.sphere (c β) (r β) \ ⋃ γ ∈ I.erase β, Metric.closedBall (c γ) (r γ)) ∩
          Metric.ball p S,
        ∃ t ∈ Set.Ioo (0 : ℝ) τ, y = x + (t / r β) • (c β - x)} := by
  rw [Set.disjoint_left]
  rintro y ⟨xα, ⟨⟨hxα_sph, hxα_out⟩, _⟩, tα, ⟨htα0, htατ⟩, hyα⟩
    ⟨xβ, ⟨⟨hxβ_sph, hxβ_out⟩, _⟩, tβ, ⟨htβ0, htβτ⟩, hyβ⟩
  have hrα_pos : 0 < r α := (hτ_pos.trans_le hτ_le).trans_le (hr α hα)
  have hrβ_pos : 0 < r β := (hτ_pos.trans_le hτ_le).trans_le (hr β hβ)
  have htα_le : tα ≤ r α := htατ.le.trans (hτ_le.trans (hr α hα))
  have htβ_le : tβ ≤ r β := htβτ.le.trans (hτ_le.trans (hr β hβ))
  have hxα_norm : ‖xα - c α‖ = r α := by simpa [Metric.mem_sphere, dist_eq_norm] using hxα_sph
  have hxβ_norm : ‖xβ - c β‖ = r β := by simpa [Metric.mem_sphere, dist_eq_norm] using hxβ_sph
  -- Since `β ∈ I.erase α`, `xα ∉ closedBall (c β) (r β)`, so `r β < ‖xα - c β‖`.
  have hβ_mem_erase : β ∈ I.erase α := Finset.mem_erase.mpr ⟨hαβ.symm, hJI hβ⟩
  have hxα_not_β : xα ∉ Metric.closedBall (c β) (r β) := fun hmem =>
    hxα_out (Set.mem_biUnion hβ_mem_erase hmem)
  have hrβ_lt : r β < ‖xα - c β‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hxα_not_β
  -- Symmetrically, `α ∈ I.erase β`, so `r α < ‖xβ - c α‖`.
  have hα_mem_erase : α ∈ I.erase β := Finset.mem_erase.mpr ⟨hαβ, hJI hα⟩
  have hxβ_not_α : xβ ∉ Metric.closedBall (c α) (r α) := fun hmem =>
    hxβ_out (Set.mem_biUnion hα_mem_erase hmem)
  have hrα_lt : r α < ‖xβ - c α‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hxβ_not_α
  -- Compute `‖xα - y‖ = tα` and `‖y - c β‖ = r β - tβ`.
  have h_xα_y : ‖xα - y‖ = tα := by
    have h_sub : xα - y = (tα / r α) • (xα - c α) := by
      rw [hyα, ← neg_sub xα (c α), smul_neg]
      abel
    rw [h_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos htα0 hrα_pos), hxα_norm]
    field_simp [hrα_pos.ne']
  have h_y_cβ : ‖y - c β‖ = r β - tβ := by
    have h_sub : y - c β = (1 - tβ / r β) • (xβ - c β) := by
      rw [hyβ, sub_smul, one_smul, ← neg_sub xβ (c β), smul_neg]
      abel
    have h1 : 0 ≤ 1 - tβ / r β := sub_nonneg.mpr ((div_le_one hrβ_pos).mpr htβ_le)
    rw [h_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, hxβ_norm]
    field_simp [hrβ_pos.ne']
  -- Symmetrically compute `‖xβ - y‖ = tβ` and `‖y - c α‖ = r α - tα`.
  have h_xβ_y : ‖xβ - y‖ = tβ := by
    have h_sub : xβ - y = (tβ / r β) • (xβ - c β) := by
      rw [hyβ, ← neg_sub xβ (c β), smul_neg]
      abel
    rw [h_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos htβ0 hrβ_pos), hxβ_norm]
    field_simp [hrβ_pos.ne']
  have h_y_cα : ‖y - c α‖ = r α - tα := by
    have h_sub : y - c α = (1 - tα / r α) • (xα - c α) := by
      rw [hyα, sub_smul, one_smul, ← neg_sub xα (c α), smul_neg]
      abel
    have h1 : 0 ≤ 1 - tα / r α := sub_nonneg.mpr ((div_le_one hrα_pos).mpr htα_le)
    rw [h_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, hxα_norm]
    field_simp [hrα_pos.ne']
  -- Triangle inequalities yield `tβ < tα` and `tα < tβ`, contradiction.
  have h_tri1 : ‖xα - c β‖ ≤ tα + (r β - tβ) := by
    calc
      ‖xα - c β‖ = ‖(xα - y) + (y - c β)‖ := by congr 1; abel
      _ ≤ ‖xα - y‖ + ‖y - c β‖ := norm_add_le _ _
      _ = tα + (r β - tβ) := by rw [h_xα_y, h_y_cβ]
  have h_tri2 : ‖xβ - c α‖ ≤ tβ + (r α - tα) := by
    calc
      ‖xβ - c α‖ = ‖(xβ - y) + (y - c α)‖ := by congr 1; abel
      _ ≤ ‖xβ - y‖ + ‖y - c α‖ := norm_add_le _ _
      _ = tβ + (r α - tα) := by rw [h_xβ_y, h_y_cα]
  linarith

/-- Pointwise monotonicity of the spherical-collar radial Jacobian `(1 - t / r)^{n - 1}` in `r`. -/
theorem radial_jacobian_pow_mono (n : ℕ) {t τ r_min r_a : ℝ}
    (hr_min : 0 < r_min) (hr_le : r_min ≤ r_a)
    (ht : t ∈ Set.Icc (0 : ℝ) τ) (hτ : τ ≤ r_min) :
    (1 - t / r_min) ^ (n - 1) ≤ (1 - t / r_a) ^ (n - 1) := by
  have ht_le : t ≤ r_min := ht.2.trans hτ
  have hdiv : t / r_a ≤ t / r_min := div_le_div_of_nonneg_left ht.1 hr_min hr_le
  have hnn : 0 ≤ 1 - t / r_min := sub_nonneg.mpr ((div_le_one hr_min).mpr ht_le)
  exact pow_le_pow_left₀ hnn (by linarith) (n - 1)

/-- Exact radial Jacobian integral identity:
for `1 ≤ n` and `r_min ≠ 0`, `∫ t in 0..τ, (1 - t / r_min)^{n - 1} = (r_min / n) * (1 - (1 - τ / r_min)^n)`. -/
theorem integral_radial_jacobian_eq {n : ℕ} (hn : 1 ≤ n) {r_min : ℝ} (hr_min : r_min ≠ 0) (τ : ℝ) :
    ∫ t in (0 : ℝ)..τ, (1 - t / r_min) ^ (n - 1) =
      (r_min / (n : ℝ)) * (1 - (1 - τ / r_min) ^ n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let F : ℝ → ℝ := fun t => -(r_min / (n : ℝ)) * (1 - t / r_min) ^ n
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F ((1 - t / r_min) ^ (n - 1)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => 1 - s / r_min) (-(1 / r_min)) t := by
      simpa using ((hasDerivAt_id t).div_const r_min).const_sub 1
    have h2 := ((hasDerivAt_pow n (1 - t / r_min)).comp t h1).const_mul (-(r_min / (n : ℝ)))
    convert h2 using 1
    · rfl
    · field_simp [hr_min, hn_pos.ne']
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t / r_min) ^ (n - 1)) volume 0 τ :=
    ((continuous_const.sub (continuous_id.div_const r_min)).pow (n - 1)).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  simp only [zero_div, sub_zero, one_pow]
  ring

/-- Monotonicity of the integrated spherical-shell factor `(r / n) * (1 - (1 - τ / r)^n)` with
respect to radius `r ≥ r_min ≥ τ > 0`. -/
theorem collar_shell_factor_mono {n : ℕ} (hn : 1 ≤ n) {τ r_min r_a : ℝ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ r_min) (hr_le : r_min ≤ r_a) :
    (r_min / (n : ℝ)) * (1 - (1 - τ / r_min) ^ n) ≤
      (r_a / (n : ℝ)) * (1 - (1 - τ / r_a) ^ n) := by
  have hr_min_pos : 0 < r_min := hτ_pos.trans_le hτ_le
  have hr_a_pos : 0 < r_a := hr_min_pos.trans_le hr_le
  rw [← integral_radial_jacobian_eq hn hr_min_pos.ne' τ,
    ← integral_radial_jacobian_eq hn hr_a_pos.ne' τ]
  refine intervalIntegral.integral_mono_on hτ_pos.le
    (((continuous_const.sub (continuous_id.div_const r_min)).pow (n - 1)).intervalIntegrable 0 τ)
    (((continuous_const.sub (continuous_id.div_const r_a)).pow (n - 1)).intervalIntegrable 0 τ) ?_
  intro t ht
  exact radial_jacobian_pow_mono n hr_min_pos hr_le ht hτ_le

/-- Small-radius regime of the master collar ratio:
when `r_min ≤ ((log 2) / n) * S`, setting `τ = min r_min (((log 2) / n) * S) = r_min` yields
`(S * (1 + τ / S)^n) / (r_min * (1 - (1 - τ / r_min)^n)) < 2 * (S / r_min)`. -/
theorem master_collar_ratio_lt_two_div_of_le {n : ℕ} (hn : 1 ≤ n) {S r_min : ℝ}
    (hS : 0 < S) (hr_min : 0 < r_min)
    (hle : r_min ≤ (Real.log 2 / (n : ℝ)) * S) :
    let τ := min r_min ((Real.log 2 / (n : ℝ)) * S)
    (S * (1 + τ / S) ^ n) / (r_min * (1 - (1 - τ / r_min) ^ n)) < 2 * (S / r_min) := by
  intro τ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hτ_eq : τ = r_min := min_eq_left hle
  have hτ_div_S : τ / S ≤ Real.log 2 / (n : ℝ) := by
    rw [div_le_iff₀ hS]
    exact min_le_right _ _
  have h_num : (1 + τ / S) ^ n < 2 := by
    have h_step1 : (1 + τ / S) ^ n ≤ (1 + Real.log 2 / (n : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have h_step2 : (1 + Real.log 2 / (n : ℝ)) ^ n < (Real.exp (Real.log 2 / (n : ℝ))) ^ n := by
      refine pow_lt_pow_left₀ ?_ (by positivity) hn_ne
      have := add_one_lt_exp (x := Real.log 2 / (n : ℝ)) (by positivity)
      linarith
    have h_step3 : (Real.exp (Real.log 2 / (n : ℝ))) ^ n = 2 := by
      rw [← Real.exp_nat_mul]
      have : (n : ℝ) * (Real.log 2 / (n : ℝ)) = Real.log 2 := by field_simp [hn_pos.ne']
      rw [this, Real.exp_log (by norm_num)]
    exact (h_step1.trans_lt h_step2).trans_eq h_step3
  have h_den : 1 - (1 - τ / r_min) ^ n = 1 := by
    rw [hτ_eq, div_self hr_min.ne', sub_self, zero_pow hn_ne, sub_zero]
  rw [h_den, mul_one]
  calc
    (S * (1 + τ / S) ^ n) / r_min < (S * 2) / r_min :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h_num hS) hr_min
    _ = 2 * (S / r_min) := by ring

/-- Exact master collar inequality across all dimensions and radius ratios: for all `n ≥ 1`, `S > 0`, and `r_min > 0`, choosing
`τ = min r_min (((log 2) / n) * S)` gives `τ ∈ Ioc 0 r_min` and
`(S * (1 + τ / S)^n) / (r_min * (1 - (1 - τ / r_min)^n)) < 4 * max 1 (S / r_min)`. -/
theorem master_collar_ratio_lt_four_max {n : ℕ} (hn : 1 ≤ n) {S r_min : ℝ}
    (hS : 0 < S) (hr_min : 0 < r_min) :
    let τ := min r_min ((Real.log 2 / (n : ℝ)) * S)
    τ ∈ Set.Ioc (0 : ℝ) r_min ∧
      (S * (1 + τ / S) ^ n) / (r_min * (1 - (1 - τ / r_min) ^ n)) < 4 * max 1 (S / r_min) := by
  intro τ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hτ_pos : 0 < τ := lt_min hr_min (by positivity)
  have hτ_le_r : τ ≤ r_min := min_le_left _ _
  refine ⟨⟨hτ_pos, hτ_le_r⟩, ?_⟩
  by_cases h_small : r_min ≤ (Real.log 2 / (n : ℝ)) * S
  · have h2 := master_collar_ratio_lt_two_div_of_le hn hS hr_min h_small
    have hSR_pos : 0 < S / r_min := div_pos hS hr_min
    have hmax : S / r_min ≤ max 1 (S / r_min) := le_max_right _ _
    linarith
  · push Not at h_small
    have hτ_eq : τ = (Real.log 2 / (n : ℝ)) * S := min_eq_right h_small.le
    have h_num : S * (1 + τ / S) ^ n < 2 * S := by
      have h_ratio : τ / S = Real.log 2 / (n : ℝ) := by
        rw [hτ_eq, mul_div_cancel_right₀ _ hS.ne']
      rw [h_ratio]
      have h_lt : (1 + Real.log 2 / (n : ℝ)) ^ n < (Real.exp (Real.log 2 / (n : ℝ))) ^ n := by
        refine pow_lt_pow_left₀ ?_ (by positivity) hn_ne
        have := add_one_lt_exp (x := Real.log 2 / (n : ℝ)) (by positivity)
        linarith
      have h_exp : (Real.exp (Real.log 2 / (n : ℝ))) ^ n = 2 := by
        rw [← Real.exp_nat_mul]
        have : (n : ℝ) * (Real.log 2 / (n : ℝ)) = Real.log 2 := by field_simp [hn_pos.ne']
        rw [this, Real.exp_log (by norm_num)]
      nlinarith
    have h1_sub_nn : 0 ≤ 1 - τ / r_min := sub_nonneg.mpr ((div_le_one hr_min).mpr hτ_le_r)
    have h_pow_exp : (1 - τ / r_min) ^ n ≤ Real.exp (-((S / r_min) * Real.log 2)) := by
      calc
        (1 - τ / r_min) ^ n
          ≤ (Real.exp (-(τ / r_min))) ^ n := by
            refine pow_le_pow_left₀ h1_sub_nn ?_ n
            have := Real.add_one_le_exp (-(τ / r_min))
            linarith
        _ = Real.exp ((n : ℝ) * (-(τ / r_min))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-((S / r_min) * Real.log 2)) := by
            congr 1
            rw [hτ_eq]
            field_simp [hn_pos.ne', hr_min.ne']
    by_cases h_mid : r_min < S
    · -- Intermediate regime `((log 2) / n) * S < r_min < S`: `1 - (1 - τ / r_min)^n > 1 / 2`.
      have hSR_gt1 : 1 < S / r_min := (one_lt_div hr_min).mpr h_mid
      have h_exp_lt : Real.exp (-((S / r_min) * Real.log 2)) < 1 / 2 := by
        have h_arg : -((S / r_min) * Real.log 2) < -Real.log 2 := by nlinarith
        calc
          Real.exp (-((S / r_min) * Real.log 2))
            < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr h_arg
          _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg _
          _ = 1 / 2 := by rw [Real.exp_log (by norm_num)]; ring
      have h_den_gt : r_min / 2 < r_min * (1 - (1 - τ / r_min) ^ n) := by nlinarith
      calc
        (S * (1 + τ / S) ^ n) / (r_min * (1 - (1 - τ / r_min) ^ n))
          < (2 * S) / (r_min * (1 - (1 - τ / r_min) ^ n)) :=
            div_lt_div_of_pos_right h_num (by linarith)
        _ < (2 * S) / (r_min / 2) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) h_den_gt
        _ = 4 * (S / r_min) := by ring
        _ ≤ 4 * max 1 (S / r_min) := by
            gcongr
            exact le_max_right _ _
    · -- Large-radius regime `S ≤ r_min`: convexity of `exp` on `[ -log 2, 0 ]` gives `2^{-γ} ≤ 1 - γ/2`.
      push Not at h_mid
      set γ : ℝ := S / r_min
      have hγ_pos : 0 < γ := div_pos hS hr_min
      have hγ_le1 : γ ≤ 1 := (div_le_one hr_min).mpr h_mid
      have h_conv : Real.exp (-(γ * Real.log 2)) ≤ 1 - γ / 2 := by
        have h_comb := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
          (sub_nonneg.mpr hγ_le1) hγ_pos.le (sub_add_cancel 1 γ)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h_comb
        have h_exp_neg : Real.exp (-Real.log 2) = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]
          ring
        rw [h_exp_neg] at h_comb
        calc
          Real.exp (-(γ * Real.log 2)) = Real.exp (γ * -Real.log 2) := by ring_nf
          _ ≤ 1 - γ + γ * (1 / 2) := h_comb
          _ = 1 - γ / 2 := by ring
      have h_one_sub : S / (2 * r_min) ≤ 1 - (1 - τ / r_min) ^ n := by
        have hγ_half : γ / 2 = S / (2 * r_min) := by dsimp [γ]; ring
        linarith
      have h_den_ge : S / 2 ≤ r_min * (1 - (1 - τ / r_min) ^ n) := by
        calc
          S / 2 = r_min * (S / (2 * r_min)) := by field_simp [hr_min.ne']
          _ ≤ r_min * (1 - (1 - τ / r_min) ^ n) := mul_le_mul_of_nonneg_left h_one_sub hr_min.le
      calc
        (S * (1 + τ / S) ^ n) / (r_min * (1 - (1 - τ / r_min) ^ n))
          ≤ (S * (1 + τ / S) ^ n) / (S / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_den_ge
        _ < (2 * S) / (S / 2) := div_lt_div_of_pos_right h_num (by positivity)
        _ = 4 := by field_simp [hS.ne']; norm_num
        _ ≤ 4 * max 1 (S / r_min) := by
            have : (1 : ℝ) ≤ max 1 (S / r_min) := le_max_left _ _
            linarith

/-! ### Canonical Euclidean Sphere Surface Area Measure via `volume.toSphere` & Exact Collar Volume -/

/-- Canonical `(n - 1)`-dimensional Euclidean surface-area measure on `Metric.sphere c r` in `ℝⁿ`,
defined directly from Mathlib's `MeasureTheory.Measure.toSphere` scaled by `r ^ (n - 1)`. -/
noncomputable def sphereAreaMeasure (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ENNReal.ofReal (r ^ (n - 1)) •
    Measure.map
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        c + r • (u : EuclideanSpace ℝ (Fin n)))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Total surface area of `Metric.sphere c r` (`1 ≤ n`, `0 < r`):
`(sphereAreaMeasure n c r).real (Metric.sphere c r) = n * omega_n n * r ^ (n - 1)`. -/
theorem sphereAreaMeasure_real_sphere {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (sphereAreaMeasure n c r).real (Metric.sphere c r) =
      (n : ℝ) * omega_n n * r ^ (n - 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfin : Module.finrank ℝ E = n := by simp [E]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hcont : Continuous (fun u : Metric.sphere (0 : E) 1 => c + r • (u : E)) :=
    continuous_const.add (continuous_subtype_val.const_smul r)
  have hpre : (fun u : Metric.sphere (0 : E) 1 => c + r • (u : E)) ⁻¹' Metric.sphere c r =
      Set.univ := by
    ext u
    simp [norm_smul, abs_of_pos hr]
  rw [Measure.real, sphereAreaMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply hcont.measurable Metric.isClosed_sphere.measurableSet, hpre,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have huniv : (volume : Measure E).toSphere.real Set.univ = (n : ℝ) * omega_n n := by
    rw [Measure.toSphere_real_apply_univ, hfin, volume_real_ball_eq_omega_n hn 0 zero_lt_one,
      one_pow, mul_one]
  rw [← Measure.real, huniv]
  ring

/-- In 1D (`EuclideanSpace ℝ (Fin 1)`), `sphereAreaMeasure 1 c r` (`r > 0`) coincides with exact
counting measure `Set.ncard` on subsets of `Metric.sphere c r`. -/
theorem sphereAreaMeasure_one_real_eq_ncard (c : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 < r)
    {A : Set (EuclideanSpace ℝ (Fin 1))} (hA_sub : A ⊆ Metric.sphere c r) :
    (sphereAreaMeasure 1 c r).real A = (A.ncard : ℝ) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e0 : E := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0]
  let u_pos : Metric.sphere (0 : E) 1 := ⟨e0, by simp [he0_norm]⟩
  let u_neg : Metric.sphere (0 : E) 1 := ⟨-e0, by simp [he0_norm]⟩
  have hu_ne : u_pos ≠ u_neg := by
    intro h
    have h0 := congrArg (fun u : Metric.sphere (0 : E) 1 => (u : E).ofLp 0) h
    change (1 : ℝ) = -1 at h0
    norm_num at h0
  have h_unit_sphere : (Set.univ : Set (Metric.sphere (0 : E) 1)) = {u_pos, u_neg} := by
    ext u
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    have hu_norm : ‖(u : E)‖ = 1 := by simp
    have hu0_abs : |(u : E).ofLp 0| = 1 := by
      have h_eq : ‖(u : E)‖ = |(u : E).ofLp 0| := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs]
      linarith
    rcases abs_cases ((u : E).ofLp 0) with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hv : (u : E).ofLp 0 = 1 := by linarith
      left
      exact Subtype.ext (PiLp.ext fun i => by fin_cases i; exact hv)
    · have hv : (u : E).ofLp 0 = -1 := by linarith
      right
      exact Subtype.ext (PiLp.ext fun i => by fin_cases i; exact hv)
  -- Compute `volume.toSphere {u_pos} = 1` and `volume.toSphere {u_neg} = 1` by symmetry & sum = 2.
  have h_sum_two : (volume : Measure E).toSphere.real Set.univ = 2 := by
    have hfin : Module.finrank ℝ E = 1 := by simp [E]
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    have homega1 : omega_n 1 = 2 := by
      unfold omega_n
      have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * √π := by
        rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      rw [pow_one, Nat.cast_one, hG]
      have hsqrt_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsqrt_ne]
    rw [Measure.toSphere_real_apply_univ, hfin,
      volume_real_ball_eq_omega_n one_pos (0 : E) zero_lt_one, homega1]
    norm_num
  have h_pos_eq_neg :
      (volume : Measure E).toSphere.real {u_pos} = (volume : Measure E).toSphere.real {u_neg} := by
    rw [Measure.real, Measure.real,
      (volume : Measure E).toSphere_apply' (measurableSet_singleton _),
      (volume : Measure E).toSphere_apply' (measurableSet_singleton _),
      Set.image_singleton, Set.image_singleton]
    congr 2
    have h_neg_set : Set.Ioo (0 : ℝ) 1 • ({-e0} : Set E) = - (Set.Ioo (0 : ℝ) 1 • ({e0} : Set E)) := by
      ext z
      simp only [Set.mem_smul, Set.mem_singleton_iff, Set.mem_neg]
      constructor
      · rintro ⟨t, ht, _, rfl, rfl⟩
        exact ⟨t, ht, e0, rfl, by simp⟩
      · rintro ⟨t, ht, _, rfl, h⟩
        refine ⟨t, ht, -e0, rfl, ?_⟩
        rw [smul_neg, h, neg_neg]
    rw [h_neg_set, Measure.measure_neg]
  have h_u_pos_one : (volume : Measure E).toSphere.real {u_pos} = 1 := by
    have h_union : (volume : Measure E).toSphere.real {u_pos, u_neg} =
        (volume : Measure E).toSphere.real {u_pos} + (volume : Measure E).toSphere.real {u_neg} := by
      rw [Set.insert_eq, measureReal_union (Set.disjoint_singleton.mpr hu_ne)
        (measurableSet_singleton _)]
    rw [← h_unit_sphere, h_sum_two, h_pos_eq_neg] at h_union
    linarith
  have h_u_neg_one : (volume : Measure E).toSphere.real {u_neg} = 1 := by
    linarith
  -- The sphere `Metric.sphere c r` consists of the two distinct points `c + r • e0` and `c - r • e0`.
  let φ : Metric.sphere (0 : E) 1 → E := fun u => c + r • (u : E)
  have hφ_inj : Function.Injective φ := by
    intro u1 u2 h
    ext1
    exact smul_right_injective E hr.ne' (add_left_cancel h)
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_subtype_val.const_smul r)
  have h_sph_pair : Metric.sphere c r = {φ u_pos, φ u_neg} := by
    ext x
    simp only [Metric.mem_sphere, dist_eq_norm, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      let u : Metric.sphere (0 : E) 1 :=
        ⟨r⁻¹ • (x - c), by simp [norm_smul, abs_of_pos hr, hx, inv_mul_cancel₀ hr.ne']⟩
      have hφu : φ u = x := by simp [φ, u, smul_smul, mul_inv_cancel₀ hr.ne']
      have hu_mem : u ∈ ({u_pos, u_neg} : Set (Metric.sphere (0 : E) 1)) := by
        rw [← h_unit_sphere]; trivial
      rcases hu_mem with hu_eq | hu_eq
      · left; rw [← hφu, hu_eq]
      · right; rw [← hφu, hu_eq]
    · rintro (rfl | rfl) <;> simp [φ, u_pos, u_neg, norm_smul, abs_of_pos hr, he0_norm]
  have hA_finite : A.Finite := ((Set.finite_singleton _).insert _).subset (h_sph_pair ▸ hA_sub)
  have hA_meas : MeasurableSet A := hA_finite.measurableSet
  have hA_image : A = φ '' (φ ⁻¹' A) := by
    ext x
    constructor
    · intro hx
      have hx_sph := hA_sub hx
      rw [h_sph_pair] at hx_sph
      rcases hx_sph with rfl | rfl
      · exact ⟨u_pos, hx, rfl⟩
      · exact ⟨u_neg, hx, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact hu
  have h_lhs : (sphereAreaMeasure 1 c r).real A = (volume : Measure E).toSphere.real (φ ⁻¹' A) := by
    rw [measureReal_def, measureReal_def, sphereAreaMeasure, Nat.sub_self, pow_zero,
      ENNReal.ofReal_one, one_smul, Measure.map_apply hφ_cont.measurable hA_meas]
  rw [h_lhs]
  have hpre_sub : φ ⁻¹' A ⊆ {u_pos, u_neg} := by
    rw [← h_unit_sphere]; exact Set.subset_univ _
  by_cases h1 : u_pos ∈ φ ⁻¹' A <;> by_cases h2 : u_neg ∈ φ ⁻¹' A
  · have hpre_eq : φ ⁻¹' A = {u_pos, u_neg} := by
      ext u
      constructor
      · intro hu; exact hpre_sub hu
      · rintro (rfl | rfl) <;> assumption
    have hA_eq : A = {φ u_pos, φ u_neg} := by
      rw [hA_image, hpre_eq, Set.image_pair]
    rw [hpre_eq, ← h_unit_sphere, h_sum_two, hA_eq, Set.ncard_pair (hφ_inj.ne hu_ne)]
    norm_num
  · have hpre_eq : φ ⁻¹' A = {u_pos} := by
      ext u
      constructor
      · intro hu
        rcases hpre_sub hu with rfl | rfl
        · rfl
        · exact False.elim (h2 hu)
      · rintro rfl; exact h1
    have hA_eq : A = {φ u_pos} := by
      rw [hA_image, hpre_eq, Set.image_singleton]
    rw [hpre_eq, h_u_pos_one, hA_eq, Set.ncard_singleton]
    norm_num
  · have hpre_eq : φ ⁻¹' A = {u_neg} := by
      ext u
      constructor
      · intro hu
        rcases hpre_sub hu with rfl | rfl
        · exact False.elim (h1 hu)
        · rfl
      · rintro rfl; exact h2
    have hA_eq : A = {φ u_neg} := by
      rw [hA_image, hpre_eq, Set.image_singleton]
    rw [hpre_eq, h_u_neg_one, hA_eq, Set.ncard_singleton]
    norm_num
  · have hpre_eq : φ ⁻¹' A = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hu
      rcases hpre_sub hu with rfl | rfl
      · exact h1 hu
      · exact h2 hu
    have hA_eq : A = ∅ := by
      rw [hA_image, hpre_eq, Set.image_empty]
    rw [hpre_eq, measureReal_empty, hA_eq, Set.ncard_empty]
    norm_num

/-- Polar sector measurability & exact Lebesgue volume in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`):
for any measurable subset `U` of the unit sphere and `0 ≤ a < b`, the spherical shell sector
`Set.Ioo a b • ((↑) '' U)` is measurable and has volume `((b ^ n - a ^ n) / n) * volume.toSphere.real U`. -/
theorem volume_real_annular_sector_eq {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hU : MeasurableSet U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    MeasurableSet (Set.Ioo a b • ((↑) '' U : Set (EuclideanSpace ℝ (Fin n)))) ∧
      volume.real (Set.Ioo a b • ((↑) '' U : Set (EuclideanSpace ℝ (Fin n)))) =
        ((b ^ n - a ^ n) / (n : ℝ)) *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real U := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfin : Module.finrank ℝ E = n := by simp [E]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- Measurability for arbitrary `0 ≤ a < b` via `homeomorphUnitSphereProd`.
  have h_sector_meas : ∀ {p q : ℝ}, 0 ≤ p →
      MeasurableSet (Set.Ioo p q • ((↑) '' U : Set E)) := by
    intro p q hp
    let emb : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → E :=
      Subtype.val ∘ (homeomorphUnitSphereProd E).symm
    have hemb : MeasurableEmbedding emb :=
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comp
        (homeomorphUnitSphereProd E).symm.measurableEmbedding
    have h_eq : Set.Ioo p q • ((↑) '' U : Set E) =
        emb '' (U ×ˢ ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ⁻¹' Set.Ioo p q)) := by
      ext z
      simp only [Set.mem_smul, Set.mem_image, Subtype.exists, Set.mem_prod, Set.mem_preimage,
        Prod.exists, emb, Function.comp_apply, homeomorphUnitSphereProd_symm_apply_coe]
      constructor
      · rintro ⟨ρ, hρ, _, ⟨u, hu_sph, huU, rfl⟩, rfl⟩
        exact ⟨u, hu_sph, ρ, hp.trans_lt hρ.1, ⟨huU, hρ⟩, rfl⟩
      · rintro ⟨u, hu_sph, ρ, hρ_pos, ⟨huU, hρ⟩, rfl⟩
        exact ⟨ρ, hρ, u, ⟨u, hu_sph, huU, rfl⟩, rfl⟩
    rw [h_eq]
    exact hemb.measurableSet_image.mpr (hU.prod (measurable_subtype_coe measurableSet_Ioo))
  -- Full cone formula `Set.Ioo 0 r • ((↑) '' U)` for `r > 0`.
  have h_cone_vol : ∀ {r : ℝ}, 0 < r →
      volume.real (Set.Ioo (0 : ℝ) r • ((↑) '' U : Set E)) =
        (r ^ n / (n : ℝ)) * (volume : Measure E).toSphere.real U := by
    intro r hr
    have h_smul_Ioo : Set.Ioo (0 : ℝ) r = r • Set.Ioo (0 : ℝ) 1 := by
      simp [LinearOrderedField.smul_Ioo hr]
    have h_enn : (n : ENNReal) * volume (Set.Ioo (0 : ℝ) r • ((↑) '' U : Set E)) =
        ENNReal.ofReal (r ^ n) * (volume : Measure E).toSphere U := by
      rw [h_smul_Ioo, smul_assoc, Measure.addHaar_smul_of_nonneg volume hr.le, hfin,
        Measure.toSphere_apply' volume hU, hfin, mul_left_comm]
    have h_sub_ball : Set.Ioo (0 : ℝ) r • ((↑) '' U : Set E) ⊆ Metric.ball (0 : E) r := by
      rintro _ ⟨ρ, ⟨hρ0, hρr⟩, _, ⟨u, hu, rfl⟩, rfl⟩
      have hu1 : ‖(u : E)‖ = 1 := by simp
      simp [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos hρ0, hu1, hρr]
    have h_fin_vol : volume (Set.Ioo (0 : ℝ) r • ((↑) '' U : Set E)) ≠ ⊤ :=
      ((measure_mono h_sub_ball).trans_lt measure_ball_lt_top).ne
    have h_toReal := congrArg ENNReal.toReal h_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le n)] at h_toReal
    simp only [Measure.real] at h_toReal ⊢
    field_simp [hn_pos.ne']
    linarith
  refine ⟨h_sector_meas ha, ?_⟩
  have hb_pos : 0 < b := ha.trans_lt hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_pow (Nat.pos_iff_ne_zero.mp hn), sub_zero, h_cone_vol hb_pos]
  · -- Partition `Ioo 0 b • U` into `Ioo 0 a • U`, `{a} • U` (null on `sphere 0 a`), and `Ioo a b • U`.
    let S1 : Set E := Set.Ioo (0 : ℝ) a • ((↑) '' U : Set E)
    let S2 : Set E := Set.Ioo a b • ((↑) '' U : Set E)
    let S0 : Set E := ({a} : Set ℝ) • ((↑) '' U : Set E)
    have h_decomp : Set.Ioo (0 : ℝ) b • ((↑) '' U : Set E) = (S1 ∪ S2) ∪ S0 := by
      have h_Ioo : Set.Ioo (0 : ℝ) b = (Set.Ioo (0 : ℝ) a ∪ Set.Ioo a b) ∪ {a} := by
        ext t
        simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · intro ⟨ht0, htb⟩
          rcases lt_trichotomy t a with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨ht0, hlt⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hgt, htb⟩)
        · rintro ((⟨ht0, hta⟩ | ⟨hta, htb⟩) | rfl)
          · exact ⟨ht0, hta.trans hab⟩
          · exact ⟨ha_pos.trans hta, htb⟩
          · exact ⟨ha_pos, hab⟩
      rw [h_Ioo, Set.union_smul, Set.union_smul]
    have h_S0_null : volume S0 = 0 := by
      have h_sub_sph : S0 ⊆ Metric.sphere (0 : E) a := by
        rintro _ ⟨ρ, rfl, _, ⟨u, _, rfl⟩, rfl⟩
        have hu1 : ‖(u : E)‖ = 1 := by simp
        simp [norm_smul, abs_of_pos ha_pos, hu1]
      have h_sph_zero : volume (Metric.sphere (0 : E) a) = 0 := by
        have h_disj_bs : Disjoint (Metric.ball (0 : E) a) (Metric.sphere (0 : E) a) :=
          Set.disjoint_left.mpr fun x hx1 hx2 =>
            (Metric.mem_ball.mp hx1).ne (Metric.mem_sphere.mp hx2)
        have h_union : volume (Metric.ball (0 : E) a ∪ Metric.sphere (0 : E) a) =
            volume (Metric.ball (0 : E) a) + volume (Metric.sphere (0 : E) a) :=
          measure_union h_disj_bs Metric.isClosed_sphere.measurableSet
        have h_eq_cb : Metric.ball (0 : E) a ∪ Metric.sphere (0 : E) a =
            Metric.closedBall (0 : E) a :=
          Metric.ball_union_sphere
        rw [h_eq_cb, Measure.addHaar_closedBall_eq_addHaar_ball] at h_union
        have h_fin : volume (Metric.ball (0 : E) a) ≠ ⊤ := measure_ball_lt_top.ne
        exact (ENNReal.add_right_inj h_fin).mp (h_union.symm.trans (add_zero _).symm)
      exact measure_mono_null h_sub_sph h_sph_zero
    have h_disj : Disjoint S1 S2 := by
      rw [Set.disjoint_left]
      rintro z ⟨ρ1, ⟨hρ1_0, hρ1_a⟩, _, ⟨u1, _, rfl⟩, rfl⟩ ⟨ρ2, ⟨hρ2_a, _⟩, _, ⟨u2, _, rfl⟩, h_eq⟩
      have hu1_norm : ‖(u1 : E)‖ = 1 := by simp
      have hu2_norm : ‖(u2 : E)‖ = 1 := by simp
      have hnorm := congrArg norm h_eq
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hρ1_0, abs_of_pos (ha_pos.trans hρ2_a),
        hu1_norm, hu2_norm, mul_one] at hnorm
      linarith
    have h_sub_ball : ∀ {T : Set ℝ}, (∀ t ∈ T, 0 < t ∧ t < b) →
        volume (T • ((↑) '' U : Set E)) ≠ ⊤ := by
      intro T hT
      have hsub : T • ((↑) '' U : Set E) ⊆ Metric.ball (0 : E) b := by
        rintro _ ⟨ρ, hρ, _, ⟨u, _, rfl⟩, rfl⟩
        have hu1 : ‖(u : E)‖ = 1 := by simp
        simp [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos (hT ρ hρ).1, hu1, (hT ρ hρ).2]
      exact ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
    have hS1_fin : volume S1 ≠ ⊤ := h_sub_ball fun t ht => ⟨ht.1, ht.2.trans hab⟩
    have hS2_fin : volume S2 ≠ ⊤ := h_sub_ball fun t ht => ⟨ha_pos.trans ht.1, ht.2⟩
    have h_vol_b : volume.real (Set.Ioo (0 : ℝ) b • ((↑) '' U : Set E)) =
        volume.real S1 + volume.real S2 := by
      have h_drop_enn : volume ((S1 ∪ S2) ∪ S0) = volume (S1 ∪ S2) :=
        le_antisymm
          ((measure_union_le (S1 ∪ S2) S0).trans_eq (by rw [h_S0_null, add_zero]))
          (measure_mono Set.subset_union_left)
      have h_drop_S0 : volume.real (Set.Ioo (0 : ℝ) b • ((↑) '' U : Set E)) =
          volume.real (S1 ∪ S2) := by
        rw [measureReal_def, measureReal_def, h_decomp, h_drop_enn]
      rw [h_drop_S0, measureReal_union h_disj (h_sector_meas ha) hS1_fin hS2_fin]
    have h_b := h_cone_vol hb_pos
    have h_a := h_cone_vol ha_pos
    change volume.real S1 = _ at h_a
    change volume.real S2 = _
    linarith [show (b ^ n / (n : ℝ)) * (volume : Measure E).toSphere.real U -
        (a ^ n / (n : ℝ)) * (volume : Measure E).toSphere.real U =
        ((b ^ n - a ^ n) / (n : ℝ)) * (volume : Measure E).toSphere.real U by ring]

/-- Unconditional exact spherical-shell collar volume formula across all dimensions `n ≥ 1`: for any measurable subset `A ⊆ Metric.sphere c r` (`r > 0`)
and any collar thickness `0 < τ ≤ r`, the inward normal collar over `A` is measurable and has exact
Lebesgue volume `(r / n) * (1 - (1 - τ / r)^n) * (sphereAreaMeasure n c r).real A`. -/
theorem volume_real_collar_eq_sphereAreaMeasure {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ r)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Metric.sphere c r) :
    MeasurableSet {y | ∃ x ∈ A, ∃ t ∈ Set.Ioo (0 : ℝ) τ, y = x + (t / r) • (c - x)} ∧
      volume.real {y | ∃ x ∈ A, ∃ t ∈ Set.Ioo (0 : ℝ) τ, y = x + (t / r) • (c - x)} =
        (r / (n : ℝ)) * (1 - (1 - τ / r) ^ n) * (sphereAreaMeasure n c r).real A := by
  let E := EuclideanSpace ℝ (Fin n)
  have hr : 0 < r := hτ_pos.trans_le hτ_le
  let φ : Metric.sphere (0 : E) 1 → E := fun u => c + r • (u : E)
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_subtype_val.const_smul r)
  let U : Set (Metric.sphere (0 : E) 1) := φ ⁻¹' A
  have hU_meas : MeasurableSet U := hφ_cont.measurable hA_meas
  have h_collar_eq :
      {y : E | ∃ x ∈ A, ∃ t ∈ Set.Ioo (0 : ℝ) τ, y = x + (t / r) • (c - x)} =
        (c + ·) '' (Set.Ioo (r - τ) r • ((↑) '' U : Set E)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_smul]
    constructor
    · rintro ⟨x, hxA, t, ⟨ht0, htτ⟩, rfl⟩
      have hx_norm : ‖x - c‖ = r := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hA_sub hxA
      let u : Metric.sphere (0 : E) 1 :=
        ⟨r⁻¹ • (x - c), by
          simp [norm_smul, abs_of_pos hr, hx_norm, inv_mul_cancel₀ hr.ne']⟩
      have huU : u ∈ U := by
        show c + r • (u : E) ∈ A
        have h_cancel : r • (u : E) = x - c := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
        rw [h_cancel, add_sub_cancel]
        exact hxA
      refine ⟨(r - t) • (u : E), ⟨r - t, ⟨by linarith, by linarith⟩, (u : E), ⟨u, huU, rfl⟩, rfl⟩, ?_⟩
      have h_alg : c + (r - t) • (u : E) = x + (t / r) • (c - x) := by
        have h_rc : r • (u : E) = x - c := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
        have h_tc : t • (u : E) = (t / r) • (x - c) := by
          simp [u, smul_smul, div_eq_mul_inv]
        rw [sub_smul, h_rc, h_tc, ← neg_sub x c, smul_neg]
        abel
      exact h_alg
    · rintro ⟨_, ⟨ρ, ⟨hρ_low, hρ_high⟩, _, ⟨u, huU, rfl⟩, rfl⟩, rfl⟩
      refine ⟨φ u, huU, r - ρ, ⟨by linarith, by linarith⟩, ?_⟩
      have h_alg : c + ρ • (u : E) = (c + r • (u : E)) + ((r - ρ) / r) • (c - (c + r • (u : E))) := by
        have h_sub : c - (c + r • (u : E)) = -(r • (u : E)) := by abel
        rw [h_sub, smul_neg, smul_smul, div_mul_cancel₀ _ hr.ne', sub_smul]
        abel
      exact h_alg
  obtain ⟨hS_meas, hS_vol⟩ :=
    volume_real_annular_sector_eq hn hU_meas (sub_nonneg.mpr hτ_le) (sub_lt_self r hτ_pos)
  rw [h_collar_eq]
  refine ⟨(Homeomorph.addLeft c).measurableEmbedding.measurableSet_image.mpr hS_meas, ?_⟩
  have h_trans : volume.real ((c + ·) '' (Set.Ioo (r - τ) r • ((↑) '' U : Set E))) =
      volume.real (Set.Ioo (r - τ) r • ((↑) '' U : Set E)) := by
    have h_img : ((c + ·) '' (Set.Ioo (r - τ) r • ((↑) '' U : Set E))) =
        (fun x => -c + x) ⁻¹' (Set.Ioo (r - τ) r • ((↑) '' U : Set E)) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, hy⟩ => by rw [← hy, neg_add_cancel_left]; exact hz,
        fun hz => ⟨-c + y, hz, add_neg_cancel_left c y⟩⟩
    simp only [measureReal_def, h_img, measure_preimage_add]
  rw [h_trans, hS_vol]
  have h_area : (sphereAreaMeasure n c r).real A =
      r ^ (n - 1) * (volume : Measure E).toSphere.real U := by
    rw [measureReal_def, measureReal_def, sphereAreaMeasure, smul_apply, smul_eq_mul,
      Measure.map_apply hφ_cont.measurable hA_meas, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rw [h_area]
  have hr_pow : r ^ n - (r - τ) ^ n = r * r ^ (n - 1) * (1 - (1 - τ / r) ^ n) := by
    have h1 : r - τ = r * (1 - τ / r) := by field_simp [hr.ne']
    have h2 : r ^ n = r * r ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ']
    rw [h1, mul_pow, h2]
    ring
  rw [hr_pow]
  ring

/-- General collar-packing to surface-area reduction:
combining pairwise disjointness of `inwardNormalCollar` inside `Metric.ball p (S + τ)` with ANY
nonnegative face-area functional `area` obeying the spherical-shell volume lower bound yields
both `(1.4)` for every `τ ∈ Ioc 0 r_min` and `< 4 * max 1 (S / r_min) * (n * ω_n * S^{n-1})` at
`τ = min r_min (((log 2) / n) * S)` (plus `< 2 * (S / r_min) * (n * ω_n * S^{n-1})` when
`r_min ≤ ((log 2) / n) * S`). -/
theorem ball_union_surface_bound_of_shell_volume {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [DecidableEq ι] {I J : Finset ι} (hJI : J ⊆ I)
    (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) {S r_min : ℝ} (hS : 0 < S) (hr_min : 0 < r_min)
    (hr : ∀ α ∈ J, r_min ≤ r α)
    (area : ι → ℝ)
    (h_collar_meas : ∀ τ ∈ Set.Ioc (0 : ℝ) r_min, ∀ α ∈ J,
      MeasurableSet (inwardNormalCollar I c r α τ p S))
    (h_shell : ∀ τ ∈ Set.Ioc (0 : ℝ) r_min, ∀ α ∈ J,
      (r α / (n : ℝ)) * (1 - (1 - τ / r α) ^ n) * area α ≤
        volume.real (inwardNormalCollar I c r α τ p S))
    (h_area_nn : ∀ α ∈ J, 0 ≤ area α) :
    (∀ τ ∈ Set.Ioc (0 : ℝ) r_min,
      (∑ α ∈ J, area α) / ((n : ℝ) * omega_n n * S ^ (n - 1)) ≤
        (S * (1 + τ / S) ^ n) / (r_min * (1 - (1 - τ / r_min) ^ n))) ∧
    ∑ α ∈ J, area α <
      4 * max 1 (S / r_min) * ((n : ℝ) * omega_n n * S ^ (n - 1)) ∧
    ∑ α ∈ J, area α ≤
      4 * max 1 (S / r_min) * ((n : ℝ) * omega_n n * S ^ (n - 1)) ∧
    (r_min ≤ (Real.log 2 / (n : ℝ)) * S →
      ∑ α ∈ J, area α < 2 * (S / r_min) * ((n : ℝ) * omega_n n * S ^ (n - 1))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have homega : 0 < omega_n n := omega_n_pos n
  have h_surf_S_pos : 0 < (n : ℝ) * omega_n n * S ^ (n - 1) := by positivity
  have h_tau_bound : ∀ τ ∈ Set.Ioc (0 : ℝ) r_min,
      (∑ α ∈ J, area α) / ((n : ℝ) * omega_n n * S ^ (n - 1)) ≤
        (S * (1 + τ / S) ^ n) / (r_min * (1 - (1 - τ / r_min) ^ n)) := by
    intro τ ⟨hτ_pos, hτ_le⟩
    have h_disj : (J : Set ι).PairwiseDisjoint (fun α => inwardNormalCollar I c r α τ p S) :=
      fun α hα β hβ hαβ =>
        disjoint_inwardNormalCollar hJI c r p hτ_pos hτ_le hr hα hβ hαβ
    have h_sub : (⋃ α ∈ J, inwardNormalCollar I c r α τ p S) ⊆ Metric.ball p (S + τ) := by
      refine Set.iUnion₂_subset fun α hα => ?_
      exact (inwardNormalCollar_subset_ball_inter_ball I c r α p hτ_pos hτ_le (hr α hα)).trans
        Set.inter_subset_right
    have h_fin_α : ∀ α ∈ J, volume (inwardNormalCollar I c r α τ p S) ≠ ⊤ := fun α hα =>
      ((measure_mono ((inwardNormalCollar_subset_ball_inter_ball I c r α p hτ_pos hτ_le
        (hr α hα)).trans Set.inter_subset_right)).trans_lt measure_ball_lt_top).ne
    have h_vol_sum : ∑ α ∈ J, volume.real (inwardNormalCollar I c r α τ p S) ≤
        omega_n n * (S + τ) ^ n := by
      have h_union_eq : ∑ α ∈ J, volume.real (inwardNormalCollar I c r α τ p S) =
          volume.real (⋃ α ∈ J, inwardNormalCollar I c r α τ p S) := by
        simp only [Measure.real, measure_biUnion_finset h_disj (h_collar_meas τ ⟨hτ_pos, hτ_le⟩)]
        exact (ENNReal.toReal_sum fun α hα => h_fin_α α hα).symm
      rw [h_union_eq, ← volume_real_ball_eq_omega_n hn p (by positivity : 0 < S + τ)]
      exact measureReal_mono h_sub measure_ball_lt_top.ne
    have h_factor_pos : 0 < (r_min / (n : ℝ)) * (1 - (1 - τ / r_min) ^ n) := by
      have h1 : 1 - τ / r_min < 1 := sub_lt_self 1 (div_pos hτ_pos hr_min)
      have h0 : 0 ≤ 1 - τ / r_min := sub_nonneg.mpr ((div_le_one hr_min).mpr hτ_le)
      have hpow : (1 - τ / r_min) ^ n < 1 := pow_lt_one₀ h0 h1 hn_ne
      have hsub_pos : 0 < 1 - (1 - τ / r_min) ^ n := sub_pos.mpr hpow
      positivity
    have h_lower : ((r_min / (n : ℝ)) * (1 - (1 - τ / r_min) ^ n)) * ∑ α ∈ J, area α ≤
        ∑ α ∈ J, volume.real (inwardNormalCollar I c r α τ p S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun α hα => ?_
      calc
        (r_min / (n : ℝ)) * (1 - (1 - τ / r_min) ^ n) * area α
          ≤ (r α / (n : ℝ)) * (1 - (1 - τ / r α) ^ n) * area α :=
            mul_le_mul_of_nonneg_right (collar_shell_factor_mono hn hτ_pos hτ_le (hr α hα))
              (h_area_nn α hα)
        _ ≤ volume.real (inwardNormalCollar I c r α τ p S) :=
            h_shell τ ⟨hτ_pos, hτ_le⟩ α hα
    have h_combined := h_lower.trans h_vol_sum
    have h_S_pow : (S + τ) ^ n = S ^ (n - 1) * S * (1 + τ / S) ^ n := by
      have h1 : S + τ = S * (1 + τ / S) := by field_simp [hS.ne']
      have h2 : S ^ n = S ^ (n - 1) * S := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        rw [pow_succ]
      rw [h1, mul_pow, h2]
    have h_den_pos : 0 < r_min * (1 - (1 - τ / r_min) ^ n) := by
      have h1 : 1 - τ / r_min < 1 := sub_lt_self 1 (div_pos hτ_pos hr_min)
      have h0 : 0 ≤ 1 - τ / r_min := sub_nonneg.mpr ((div_le_one hr_min).mpr hτ_le)
      have hpow : (1 - τ / r_min) ^ n < 1 := pow_lt_one₀ h0 h1 hn_ne
      have hsub_pos : 0 < 1 - (1 - τ / r_min) ^ n := sub_pos.mpr hpow
      positivity
    rw [div_le_div_iff₀ h_surf_S_pos h_den_pos]
    have h_scale : (∑ α ∈ J, area α) * (r_min * (1 - (1 - τ / r_min) ^ n)) ≤
        (n : ℝ) * (omega_n n * (S + τ) ^ n) := by
      have := mul_le_mul_of_nonneg_left h_combined hn_pos.le
      have hlhs : (n : ℝ) * ((r_min / (n : ℝ)) * (1 - (1 - τ / r_min) ^ n) * ∑ α ∈ J, area α) =
          (∑ α ∈ J, area α) * (r_min * (1 - (1 - τ / r_min) ^ n)) := by
        field_simp [hn_pos.ne']
      linarith
    calc
      (∑ α ∈ J, area α) * (r_min * (1 - (1 - τ / r_min) ^ n))
        ≤ (n : ℝ) * (omega_n n * (S + τ) ^ n) := h_scale
      _ = S * (1 + τ / S) ^ n * ((n : ℝ) * omega_n n * S ^ (n - 1)) := by
          rw [h_S_pow]
          ring
  obtain ⟨hτ_mem, hτ_lt4⟩ := master_collar_ratio_lt_four_max hn hS hr_min
  have h_lt : ∑ α ∈ J, area α <
      4 * max 1 (S / r_min) * ((n : ℝ) * omega_n n * S ^ (n - 1)) := by
    rw [← div_lt_iff₀ h_surf_S_pos]
    exact (h_tau_bound _ hτ_mem).trans_lt hτ_lt4
  refine ⟨h_tau_bound, h_lt, h_lt.le, ?_⟩
  intro h_small
  rw [← div_lt_iff₀ h_surf_S_pos]
  exact (h_tau_bound _ hτ_mem).trans_lt (master_collar_ratio_lt_two_div_of_le hn hS hr_min h_small)

/-- **Unconditional Sharp Dimension-Free Ball-Union Surface-Area Upper Bound**: for any finite Euclidean ball family
`{Metric.ball (c α) (r α)}_{α ∈ I}` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) and any subcollection
`J ⊆ I` with `r α ≥ r_min > 0`, the exposed boundary faces
`F α = sphere (c α) (r α) \ ⋃ β ∈ I.erase α, closedBall (c β) (r β)` satisfy `(1.4)` for every
`τ ∈ Ioc 0 r_min` and the universal dimension-free bound
`∑ α ∈ J, (sphereAreaMeasure n (c α) (r α)).real (F α ∩ Metric.ball p S) ≤ 4 * max 1 (S / r_min) * (n * ω_n * S^{n-1})`
(with strict inequality `<`, and `< 2 * (S / r_min) * (n * ω_n * S^{n-1})` when `r_min ≤ ((log 2) / n) * S`). -/
theorem ball_union_surface_area_le_four_max {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [DecidableEq ι] {I J : Finset ι} (hJI : J ⊆ I)
    (c : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) {S r_min : ℝ} (hS : 0 < S) (hr_min : 0 < r_min)
    (hr : ∀ α ∈ J, r_min ≤ r α) :
    let F := fun α => Metric.sphere (c α) (r α) \ ⋃ β ∈ I.erase α, Metric.closedBall (c β) (r β)
    (∀ τ ∈ Set.Ioc (0 : ℝ) r_min,
      (∑ α ∈ J, (sphereAreaMeasure n (c α) (r α)).real (F α ∩ Metric.ball p S)) /
          ((n : ℝ) * omega_n n * S ^ (n - 1)) ≤
        (S * (1 + τ / S) ^ n) / (r_min * (1 - (1 - τ / r_min) ^ n))) ∧
    ∑ α ∈ J, (sphereAreaMeasure n (c α) (r α)).real (F α ∩ Metric.ball p S) <
      4 * max 1 (S / r_min) * ((n : ℝ) * omega_n n * S ^ (n - 1)) ∧
    ∑ α ∈ J, (sphereAreaMeasure n (c α) (r α)).real (F α ∩ Metric.ball p S) ≤
      4 * max 1 (S / r_min) * ((n : ℝ) * omega_n n * S ^ (n - 1)) ∧
    (r_min ≤ (Real.log 2 / (n : ℝ)) * S →
      ∑ α ∈ J, (sphereAreaMeasure n (c α) (r α)).real (F α ∩ Metric.ball p S) <
        2 * (S / r_min) * ((n : ℝ) * omega_n n * S ^ (n - 1))) := by
  intro F
  refine ball_union_surface_bound_of_shell_volume hn hJI c r p hS hr_min hr
    (fun α => (sphereAreaMeasure n (c α) (r α)).real (F α ∩ Metric.ball p S)) ?_ ?_
    (fun _ _ => measureReal_nonneg)
  · intro τ ⟨hτ_pos, hτ_le⟩ α hα
    exact (volume_real_collar_eq_sphereAreaMeasure hn (c α) hτ_pos (hτ_le.trans (hr α hα))
      ((measurableSet_exposedBallFace I c r α).inter Metric.isOpen_ball.measurableSet)
      (Set.inter_subset_left.trans Set.sdiff_subset)).1
  · intro τ ⟨hτ_pos, hτ_le⟩ α hα
    exact (volume_real_collar_eq_sphereAreaMeasure hn (c α) hτ_pos (hτ_le.trans (hr α hα))
      ((measurableSet_exposedBallFace I c r α).inter Metric.isOpen_ball.measurableSet)
      (Set.inter_subset_left.trans Set.sdiff_subset)).2.ge

/-- Explicit 1D counting-measure corollary (`n = 1`, `Set.ncard`): for any finite family of open
balls in `EuclideanSpace ℝ (Fin 1)` and `J ⊆ I` with `r α ≥ r_min > 0`,
`∑ α ∈ J, ((F α ∩ Metric.ball p S).ncard: ℝ) ≤ 4 * max 1 (S / r_min) * (1 * omega_n 1 * S ^ 0)`. -/
theorem ball_union_surface_area_one_ncard_le_four_max
    {ι : Type*} [DecidableEq ι] {I J : Finset ι} (hJI : J ⊆ I)
    (c : ι → EuclideanSpace ℝ (Fin 1)) (r : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 1)) {S r_min : ℝ} (hS : 0 < S) (hr_min : 0 < r_min)
    (hr : ∀ α ∈ J, r_min ≤ r α) :
    let F := fun α => Metric.sphere (c α) (r α) \ ⋃ β ∈ I.erase α, Metric.closedBall (c β) (r β)
    ∑ α ∈ J, ((F α ∩ Metric.ball p S).ncard : ℝ) ≤
      4 * max 1 (S / r_min) * ((1 : ℝ) * omega_n 1 * S ^ 0) := by
  intro F
  have h := (ball_union_surface_area_le_four_max le_rfl hJI c r p hS hr_min hr).2.2.1
  have h_eq : ∑ α ∈ J, ((F α ∩ Metric.ball p S).ncard : ℝ) =
      ∑ α ∈ J, (sphereAreaMeasure 1 (c α) (r α)).real (F α ∩ Metric.ball p S) :=
    Finset.sum_congr rfl fun α hα =>
      (sphereAreaMeasure_one_real_eq_ncard (c α) (hr_min.trans_le (hr α hα))
        (Set.inter_subset_left.trans Set.sdiff_subset)).symm
  rw [h_eq]
  have h_rhs : 4 * max 1 (S / r_min) * (((1 : ℕ) : ℝ) * omega_n 1 * S ^ (1 - 1)) =
      4 * max 1 (S / r_min) * ((1 : ℝ) * omega_n 1 * S ^ 0) := by norm_num
  exact h.trans_eq h_rhs

/-!
## 3. Slivnyak–Mecke `(1 / e) (S / r₀)` Boolean Algebra vs. `(1 / n) (S / r₀)` Concentric Suppression
-/

/-- Exact Slivnyak–Mecke Poisson Boolean surface-area expectation identity: at critical intensity `gamma = (omega_n n * r₀ ^ n)⁻¹` (`n ≥ 1`, `r₀ > 0`),
`gamma * exp (-gamma * ω_n * r₀^n) * (n * ω_n * r₀^{n-1}) * (ω_n * S^n) = (1 / e) * (S / r₀) * (n * ω_n * S^{n-1})`. -/
theorem slivnyak_mecke_boolean_surface_identity {n : ℕ} (hn : 1 ≤ n) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (S : ℝ) :
    let gamma := (omega_n n * r₀ ^ n)⁻¹
    gamma * Real.exp (-gamma * omega_n n * r₀ ^ n) *
        ((n : ℝ) * omega_n n * r₀ ^ (n - 1)) * (omega_n n * S ^ n) =
      (1 / Real.exp 1) * (S / r₀) * ((n : ℝ) * omega_n n * S ^ (n - 1)) := by
  intro gamma
  have homega : 0 < omega_n n := omega_n_pos n
  have hvol_pos : 0 < omega_n n * r₀ ^ n := mul_pos homega (pow_pos hr₀ n)
  have hexp_arg : -gamma * omega_n n * r₀ ^ n = -1 := by
    dsimp [gamma]
    field_simp [hvol_pos.ne']
  have hr_pow : r₀ ^ n = r₀ ^ (n - 1) * r₀ := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  have hS_pow : S ^ n = S ^ (n - 1) * S := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  rw [hexp_arg, Real.exp_neg, ← one_div]
  dsimp [gamma]
  rw [hr_pow, hS_pow]
  field_simp [homega.ne', hr₀.ne']

/-- Parallel stacked ball-slab Cavalieri identity:
`ω_n S^n / r₀ = (1 / n) * (S / r₀) * (n * ω_n * S^{n-1})`, exhibiting the `1 / n` equatorial-waist
suppression compared to the `(1 / e) * (S / r₀)` Slivnyak–Mecke Boolean rate. -/
theorem slab_cavalieri_surface_identity {n : ℕ} (hn : 1 ≤ n) {r₀ : ℝ} (hr₀ : 0 < r₀) (S : ℝ) :
    omega_n n * S ^ n / r₀ =
      (1 / (n : ℝ)) * (S / r₀) * ((n : ℝ) * omega_n n * S ^ (n - 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hS_pow : S ^ n = S ^ (n - 1) * S := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  rw [hS_pow]
  field_simp [hn_pos.ne', hr₀.ne']

/-- Concentric `2 r₀`-spaced shell sum bound:
for all `n ≥ 1`, `r₀ > 0`, `S > 0`, and any shell count `K: ℕ` with `2 * K * r₀ ≤ S`,
`∑ k ∈ Finset.Icc 1 K, (1 - 2 * k * r₀ / S)^{n - 1} ≤ S / (2 * n * r₀)`. -/
theorem concentric_shell_sum_le {n : ℕ} (hn : 1 ≤ n) {r₀ S : ℝ} (hr₀ : 0 < r₀) (hS : 0 < S)
    {K : ℕ} (hK : 2 * (K : ℝ) * r₀ ≤ S) :
    ∑ k ∈ Finset.Icc 1 K, (1 - 2 * (k : ℝ) * r₀ / S) ^ (n - 1) ≤
      S / (2 * (n : ℝ) * r₀) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ := 2 * r₀ / S
  have hh_pos : 0 < h := div_pos (by positivity) hS
  have hKh_le : (K : ℝ) * h ≤ 1 := by
    have h_eq : (K : ℝ) * h = (2 * (K : ℝ) * r₀) / S := by dsimp [h]; ring
    rw [h_eq, div_le_one hS]
    exact hK
  -- Stepwise algebraic telescoping bound: `n * h * (1 - (m + 1) * h)^{n-1} ≤ (1 - m * h)^n - (1 - (m + 1) * h)^n`.
  have h_step : ∀ m : ℕ, m < K →
      (n : ℝ) * h * (1 - ((m + 1 : ℕ) : ℝ) * h) ^ (n - 1) ≤
        (1 - (m : ℝ) * h) ^ n - (1 - ((m + 1 : ℕ) : ℝ) * h) ^ n := by
    intro m hm
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (Nat.succ_le_of_lt hm)
    set a : ℝ := 1 - ((m + 1 : ℕ) : ℝ) * h
    have ha_nn : 0 ≤ a := by
      dsimp [a]
      have : ((m + 1 : ℕ) : ℝ) * h ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_right hm1_le hh_pos.le
      linarith
    have h_add : h + a = 1 - (m : ℝ) * h := by
      dsimp [a]
      push_cast
      ring
    have h_geom := (Commute.all h a).geom_sum₂_mul_add n
    have h_sum_ge : (n : ℝ) * a ^ (n - 1) ≤ ∑ i ∈ Finset.range n, (h + a) ^ i * a ^ (n - 1 - i) := by
      rw [← geom_sum₂_self a n]
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ha_nn _)
      exact pow_le_pow_left₀ ha_nn (by linarith) i
    have h_mul := mul_le_mul_of_nonneg_right h_sum_ge hh_pos.le
    rw [← h_add]
    linarith
  -- Sum `m ∈ Finset.range K` and reindex `k = m + 1 ∈ Finset.Icc 1 K`.
  have h_range_sum :
      (n : ℝ) * h * ∑ m ∈ Finset.range K, (1 - ((m + 1 : ℕ) : ℝ) * h) ^ (n - 1) ≤
        1 - (1 - (K : ℝ) * h) ^ n := by
    rw [Finset.mul_sum]
    calc
      ∑ m ∈ Finset.range K, (n : ℝ) * h * (1 - ((m + 1 : ℕ) : ℝ) * h) ^ (n - 1)
        ≤ ∑ m ∈ Finset.range K,
            ((1 - (m : ℝ) * h) ^ n - (1 - ((m + 1 : ℕ) : ℝ) * h) ^ n) :=
          Finset.sum_le_sum fun m hm => h_step m (Finset.mem_range.mp hm)
      _ = (1 - ((0 : ℕ) : ℝ) * h) ^ n - (1 - (K : ℝ) * h) ^ n :=
          Finset.sum_range_sub' (fun m : ℕ => (1 - (m : ℝ) * h) ^ n) K
      _ = 1 - (1 - (K : ℝ) * h) ^ n := by simp
  have h_reindex :
      ∑ k ∈ Finset.Icc 1 K, (1 - 2 * (k : ℝ) * r₀ / S) ^ (n - 1) =
        ∑ m ∈ Finset.range K, (1 - ((m + 1 : ℕ) : ℝ) * h) ^ (n - 1) := by
    have hIcc : Finset.Icc 1 K = (Finset.range K).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨hk1, hkK⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        omega
    rw [hIcc, Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [h]
    congr 2
    ring
  have h_one_le : 1 - (1 - (K : ℝ) * h) ^ n ≤ 1 :=
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hKh_le) n)
  have h_nh_pos : 0 < (n : ℝ) * h := mul_pos hn_pos hh_pos
  rw [h_reindex]
  calc
    ∑ m ∈ Finset.range K, (1 - ((m + 1 : ℕ) : ℝ) * h) ^ (n - 1)
      ≤ 1 / ((n : ℝ) * h) := by
        rw [le_div_iff₀ h_nh_pos, mul_comm]
        exact h_range_sum.trans h_one_le
    _ = S / (2 * (n : ℝ) * r₀) := by
        dsimp [h]
        field_simp [hn_pos.ne', hr₀.ne', hS.ne']

/-- Maximal `2 r₀`-spaced concentric-shell sum inside `B(p, S)` (`K = ⌊S / (2 r₀)⌋₊`):
`∑ k ∈ Finset.Icc 1 ⌊S / (2 * r₀)⌋₊, (1 - 2 * k * r₀ / S)^{n - 1} ≤ S / (2 * n * r₀)`. -/
theorem concentric_shell_floor_sum_le {n : ℕ} (hn : 1 ≤ n) {r₀ S : ℝ} (hr₀ : 0 < r₀) (hS : 0 < S) :
    ∑ k ∈ Finset.Icc 1 ⌊S / (2 * r₀)⌋₊, (1 - 2 * (k : ℝ) * r₀ / S) ^ (n - 1) ≤
      S / (2 * (n : ℝ) * r₀) := by
  refine concentric_shell_sum_le hn hr₀ hS ?_
  have h_floor : (⌊S / (2 * r₀)⌋₊ : ℝ) ≤ S / (2 * r₀) :=
    Nat.floor_le (div_nonneg hS.le (by positivity))
  have h2r : (0 : ℝ) < 2 * r₀ := by positivity
  have := (le_div_iff₀ h2r).mp h_floor
  linarith

/-- Full `2 r₀`-thick concentric-annuli normalized surface area inside `B(p, S)`: summing both outer and inner sphere
boundaries of disjoint radius-`r₀` concentric shells gives `≤ 1 + (1 / n) * (S / r₀)`. -/
theorem concentric_annuli_total_normalized_area_le {n : ℕ} (hn : 1 ≤ n) {r₀ S : ℝ}
    (hr₀ : 0 < r₀) (hS : 0 < S) :
    1 + (∑ k ∈ Finset.Icc 1 ⌊S / (2 * r₀)⌋₊, (1 - 2 * (k : ℝ) * r₀ / S) ^ (n - 1)) +
        (∑ k ∈ Finset.Icc 1 ⌊(S - r₀) / (2 * r₀)⌋₊, (1 - 2 * (k : ℝ) * r₀ / S) ^ (n - 1)) ≤
      1 + (1 / (n : ℝ)) * (S / r₀) := by
  have h1 := concentric_shell_floor_sum_le hn hr₀ hS
  have h2 : ∑ k ∈ Finset.Icc 1 ⌊(S - r₀) / (2 * r₀)⌋₊, (1 - 2 * (k : ℝ) * r₀ / S) ^ (n - 1) ≤
      S / (2 * (n : ℝ) * r₀) := by
    refine concentric_shell_sum_le hn hr₀ hS ?_
    by_cases hSr : 0 ≤ S - r₀
    · have h2r : (0 : ℝ) < 2 * r₀ := by positivity
      have h_floor : (⌊(S - r₀) / (2 * r₀)⌋₊ : ℝ) ≤ (S - r₀) / (2 * r₀) :=
        Nat.floor_le (div_nonneg hSr h2r.le)
      have := (le_div_iff₀ h2r).mp h_floor
      linarith
    · push Not at hSr
      have h_zero : ⌊(S - r₀) / (2 * r₀)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr ((div_neg_of_neg_of_pos hSr (by positivity)).trans zero_lt_one)
      rw [h_zero]
      simp [hS.le]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_sum : S / (2 * (n : ℝ) * r₀) + S / (2 * (n : ℝ) * r₀) = (1 / (n : ℝ)) * (S / r₀) := by
    field_simp [hn_pos.ne', hr₀.ne']
    ring
  linarith

end EuclideanMaximal
