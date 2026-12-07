/-
# Orbit-Independent Asymptotic Floor `m_exact`, Spurious `M–m` Saddle `[g, 1/b]`, and Algebraic GAS

This module proves:
1. **Universal Orbit-Independent Asymptotic Floor & Direct Ceiling:**
   With `s_* = min(1, g/b)`, `r = 1 - b g / (b + 1)`, `θ = g / (b + 1) + (1 - g) / 2`, and
   `m_exact(g, b) = min(min(r s_* / (b + s_*), g s_* / b), θ) > 0`:
   * For every `σ < s_*`, every positive orbit satisfies `∃ N, ∀ n ≥ N, σ ≤ y_n + y_{n+1}`;
   * For every `m_0 < m_exact(g, b)`, every positive orbit satisfies `∃ N, ∀ n ≥ N, m_0 ≤ y_n`;
   * Whenever `0 < m_0 < m_exact(g, b)` and `g < (b + 1) m_0`, for every
     `U_0 > m_0 / ((b + 1) m_0 - g)`, `∃ N, ∀ n ≥ N, y_n ≤ U_0`.
2. **Exact Spurious One-Step `M–m` Saddle `[g, 1/b]`:**
   For `b ≠ 1`, a pair `(L, U)` with `0 < L < U` is a fixed point of the one-step fractional-linear
   interval operator `Φ` if and only if `b < 1 ∧ L = g ∧ U = 1 / b` (with `L < ȳ < U ⟺ b g < 1`).
3. **Closed-Form Algebraic Global Asymptotic Stability Theorem (`m_exact(g, b) > g`):**
   Whenever `0 < g < 1`, `b > 0`, and `m_exact(g, b) > g` (an explicit nonempty open 2D domain
   containing `(1/20, 1/10)`, `(1/10, 3/10)`, `(1/5, 2/5)`, `(1/4, 2/5)`, `(3/10, 1/2)`),
   `ȳ = (g + 1) / (b + 1)` is the unique positive equilibrium, is Lyapunov stable, and attracts
   every positive solution (in both normalized `(g, b)` and unnormalized `(γ, δ, B, D)` coordinates).
-/
import Case99Subcritical.Boundedness
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section

open Filter Set
open scoped Topology

namespace Case99Subcritical

/-! ## 1. Explicit Orbit-Independent Asymptotic Parameters -/

/-- Asymptotic adjacent-sum floor `s_* = min(1, g / b)`. -/
def sStar (g b : ℝ) : ℝ :=
  min 1 (g / b)

/-- Subcritical contraction gap `r = 1 - b g / (b + 1) > 0`. -/
def rParam (g b : ℝ) : ℝ :=
  1 - b * g / (b + 1)

/-- Midpoint parity warmup target `θ = g / (b + 1) + (1 - g) / 2`. -/
def thetaParam (g b : ℝ) : ℝ :=
  g / (b + 1) + (1 - g) / 2

/-- Universal orbit-independent asymptotic floor
`m_exact(g, b) = min(min(r s_* / (b + s_*), g s_* / b), θ)`. -/
def mExact (g b : ℝ) : ℝ :=
  min (min (rParam g b * sStar g b / (b + sStar g b)) (g * sStar g b / b)) (thetaParam g b)

theorem sStar_pos {g b : ℝ} (hg : 0 < g) (hb : 0 < b) : 0 < sStar g b :=
  lt_min zero_lt_one (div_pos hg hb)

theorem rParam_pos {g b : ℝ} (_hg : 0 < g) (hg1 : g ≤ 1) (hb : 0 < b) : 0 < rParam g b := by
  unfold rParam
  apply sub_pos.mpr ((div_lt_one (by linarith : 0 < b + 1)).2 ?_)
  nlinarith

theorem thetaParam_pos {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b) :
    0 < thetaParam g b := by
  unfold thetaParam
  have h1 : 0 < g / (b + 1) := div_pos hg (by linarith)
  have h2 : 0 < (1 - g) / 2 := by linarith
  linarith

theorem mExact_pos {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b) :
    0 < mExact g b := by
  unfold mExact
  have hs := sStar_pos hg hb
  have hr := rParam_pos hg hg1.le hb
  have ht := thetaParam_pos hg hg1 hb
  exact lt_min (lt_min (div_pos (mul_pos hr hs) (by linarith)) (div_pos (mul_pos hg hs) hb)) ht

/-! ## 2. Universal Orbit-Independent Asymptotic Floor & Ceilings -/

/-- **Eventual Adjacent-Sum Floor:**
For every `0 < g < 1`, `b > 0`, positive orbit `y`, and `σ < s_*(g, b)`, eventually `σ ≤ y_n + y_{n+1}`. -/
theorem eventual_adjacent_sum_ge {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b)
    {y : ℕ → ℝ} (hy_orb : IsPositiveCase99Orbit g b y)
    {σ : ℝ} (hσ : σ < sStar g b) :
    ∃ N : ℕ, ∀ n ≥ N, σ ≤ y n + y (n + 1) := by
  rcases le_or_gt σ 0 with hσ0 | hσ_pos
  · refine ⟨0, fun n _ => ?_⟩
    linarith [hy_orb.1 n, hy_orb.1 (n + 1)]
  · obtain ⟨m_orb, M_orb, hm_orb, hbounds⟩ := bounded_and_persists hg hg1 hb hy_orb
    have hσ1 : σ < 1 := lt_of_lt_of_le hσ (min_le_left _ _)
    have hσg : σ < g / b := lt_of_lt_of_le hσ (min_le_right _ _)
    have hbσ : b * σ < g := by
      have := (lt_div_iff₀ hb).mp hσg
      linarith
    -- Once `σ ≤ y k + y (k + 1)` at some `k`, `adjacent` propagates it forever.
    by_cases hex : ∃ k : ℕ, σ ≤ y (k + 1) + y (k + 2)
    · obtain ⟨k, hk⟩ := hex
      refine ⟨k + 1, fun n hn => ?_⟩
      obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      clear hn
      induction d with
      | zero => exact hk
      | succ d ih =>
        have ih' : σ ≤ y (k + d + 1) + y (k + d + 2) := by
          have := ih
          rwa [show k + 1 + d = k + d + 1 by omega,
            show k + d + 1 + 1 = k + d + 2 by omega] at this
        have hstep := adjacent hb hg (hy_orb.1 (k + d)) (hy_orb.1 (k + d + 1))
          (hy_orb.1 (k + d + 2)) hσ1.le hbσ.le ih'
        rw [← hy_orb.2 (k + d)] at hstep
        rw [show k + 1 + (d + 1) = k + d + 2 by omega, show k + d + 2 + 1 = k + d + 3 by omega]
        exact hstep
    · -- Otherwise `y n + y (n + 1) < σ` for every `n`, forcing constant positive drift `δ₀ > 0`.
      push Not at hex
      exfalso
      have hM_pos : 0 < M_orb := lt_of_lt_of_le hm_orb ((hbounds 0).1.trans (hbounds 0).2)
      let δ₀ := m_orb * (1 - σ) / (b * σ + M_orb)
      have hδ₀_pos : 0 < δ₀ := div_pos (mul_pos hm_orb (by linarith)) (by positivity)
      have hdrift : ∀ k : ℕ,
          (y (k + 1) + y (k + 2)) + δ₀ ≤ y (k + 2) + y (k + 3) := by
        intro k
        have hk_sum := hex k
        have hy0_pos := hy_orb.1 k
        have hy1_pos := hy_orb.1 (k + 1)
        have hy2_pos := hy_orb.1 (k + 2)
        have hy0_lo := (hbounds k).1
        have hy0_hi := (hbounds k).2
        have hy1_lt : y (k + 1) < σ := by linarith
        have hy2_lt : y (k + 2) < σ := by linarith
        have hden : 0 < b * y (k + 2) + y k := by positivity
        have hden_le : b * y (k + 2) + y k ≤ b * σ + M_orb := by nlinarith
        have hdiff_eq : (y (k + 2) + y (k + 3)) - (y (k + 1) + y (k + 2)) =
            (y k * (1 - y (k + 1)) + y (k + 1) * (g - b * y (k + 2))) /
              (b * y (k + 2) + y k) := by
          rw [hy_orb.2 k]
          unfold case99Step
          field_simp [hden.ne']
          ring
        have hnum_ge : m_orb * (1 - σ) ≤
            y k * (1 - y (k + 1)) + y (k + 1) * (g - b * y (k + 2)) := by
          have t1 : m_orb * (1 - σ) ≤ y k * (1 - y (k + 1)) :=
            mul_le_mul hy0_lo (by linarith) (by linarith) hy0_pos.le
          have t2 : 0 ≤ y (k + 1) * (g - b * y (k + 2)) :=
            mul_nonneg hy1_pos.le (by nlinarith)
          linarith
        have hstep_ge : δ₀ ≤ (y (k + 2) + y (k + 3)) - (y (k + 1) + y (k + 2)) := by
          rw [hdiff_eq]
          dsimp [δ₀]
          calc
            m_orb * (1 - σ) / (b * σ + M_orb)
              ≤ m_orb * (1 - σ) / (b * y (k + 2) + y k) :=
                div_le_div_of_nonneg_left (mul_pos hm_orb (by linarith)).le hden hden_le
            _ ≤ (y k * (1 - y (k + 1)) + y (k + 1) * (g - b * y (k + 2))) /
                  (b * y (k + 2) + y k) :=
                div_le_div_of_nonneg_right hnum_ge hden.le
        linarith
      have htel : ∀ K : ℕ, y 1 + y 2 + (K : ℝ) * δ₀ ≤ y (K + 1) + y (K + 2) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          have h1 := hdrift K
          push_cast
          linarith
      obtain ⟨K, hK⟩ := exists_nat_gt (σ / δ₀)
      have hK_gt : σ < (K : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hK
      have hsum_pos : 0 < y 1 + y 2 := add_pos (hy_orb.1 1) (hy_orb.1 2)
      have hcontra := htel K
      have hlt := hex K
      linarith

/-- Standalone algebraic ratchet inequality isolating the two-step denominator cancellation
from sequence and limit hypotheses so elaboration is instantaneous. -/
theorem ratchet_core_ineq {g b m_orb M_orb m₀ τ s lam η w a h z H' : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hm_orb : 0 < m_orb) (hM_pos : 0 < M_orb) (hm₀_pos : 0 < m₀)
    (hw_pos : 0 < w) (hw_hi : w ≤ m₀) (hτ_pos : 0 < τ)
    (hτ1 : τ ≤ rParam g b - m₀) (hτ2 : τ ≤ g) (hs_gt : b * m₀ ≤ τ * s)
    (hlam_def : lam = M_orb / (b * m_orb + M_orb))
    (hη_def : η = b * (1 - lam) * m₀ / ((b + 1) * M_orb))
    (ha_w : w ≤ a) (ha_hi : a ≤ M_orb) (hh_lo : m_orb ≤ h) (hh_hi : h ≤ M_orb)
    (hz_w : w ≤ z) (hz_lo : m_orb ≤ z) (hH'_pos : 0 < H') (hH'_hi : H' ≤ M_orb)
    (hadj : s ≤ h + z) (hH'_eq : H' = (g * h + a) / (b * z + a)) :
    min m₀ (w + η) ≤ (g * z + h) / (b * H' + h) := by
  have hh_pos : 0 < h := lt_of_lt_of_le hm_orb hh_lo
  have hz_pos : 0 < z := lt_of_lt_of_le hm_orb hz_lo
  have hden1 : 0 < b * z + a := add_pos (mul_pos hb hz_pos) (lt_of_lt_of_le hw_pos ha_w)
  have hden2 : 0 < b * H' + h := add_pos (mul_pos hb hH'_pos) hh_pos
  have hlam_nn : 0 ≤ lam := by rw [hlam_def]; positivity
  have hlam_lt1 : lam < 1 := by
    rw [hlam_def]; exact (div_lt_one (by positivity)).mpr (by linarith [mul_pos hb hm_orb])
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_lt1
  have hfrac_a : a / (b * z + a) ≤ lam := by
    rw [hlam_def, div_le_div_iff₀ hden1 (by positivity)]
    have : a * m_orb ≤ M_orb * z := mul_le_mul ha_hi hz_lo hm_orb.le hM_pos.le
    linarith [mul_le_mul_of_nonneg_left this hb.le]
  have hfrac_gh : w * (g * h / (b * z + a)) ≤ g * h / (b + 1) := by
    have hmin_den : (b + 1) * w ≤ b * z + a := by
      linarith [mul_le_mul_of_nonneg_left hz_w hb.le]
    have hgh_pos : 0 < g * h := mul_pos hg hh_pos
    rw [← mul_div_assoc, div_le_div_iff₀ hden1 (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hmin_den hgh_pos.le
    linarith [show g * h * ((b + 1) * w) = w * (g * h) * (b + 1) by ring]
  have hwH' : w * H' ≤ g * h / (b + 1) + lam * w := by
    rw [hH'_eq, add_div, mul_add]
    have hw_a : w * (a / (b * z + a)) ≤ w * lam := mul_le_mul_of_nonneg_left hfrac_a hw_pos.le
    linarith
  have hrem_strong : b * (1 - lam) * m₀ ≤ (h + g * z) - w * (b * H' + h) := by
    have hbH' : b * (w * H') ≤ b * (g * h / (b + 1)) + b * lam * w := by
      have := mul_le_mul_of_nonneg_left hwH' hb.le
      linarith
    have hr_id : rParam g b * h + b * (g * h / (b + 1)) = h := by unfold rParam; ring
    have hmin_tau : τ * (h + z) ≤ (rParam g b - m₀) * h + g * z := by
      have m1 := mul_le_mul_of_nonneg_right hτ1 hh_pos.le
      have m2 := mul_le_mul_of_nonneg_right hτ2 hz_pos.le
      linarith
    have hts : b * m₀ ≤ τ * (h + z) :=
      hs_gt.trans (mul_le_mul_of_nonneg_left hadj hτ_pos.le)
    have hrm_w : (rParam g b - m₀) * h ≤ (rParam g b - w) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
    have hbw_le : b * lam * w ≤ b * lam * m₀ :=
      mul_le_mul_of_nonneg_left hw_hi (mul_nonneg hb.le hlam_nn)
    linarith [show w * (b * H' + h) = b * (w * H') + w * h by ring]
  have hden2_le : b * H' + h ≤ (b + 1) * M_orb := by
    linarith [mul_le_mul_of_nonneg_left hH'_hi hb.le]
  have hη_mul : η * (b * H' + h) ≤ b * (1 - lam) * m₀ := by
    rw [hη_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hden2_le (mul_pos (mul_pos hb h1mlam) hm₀_pos).le
  rw [le_div_iff₀ hden2]
  have hmin_le : min m₀ (w + η) ≤ w + η := min_le_right _ _
  have hmul_min : min m₀ (w + η) * (b * H' + h) ≤ (w + η) * (b * H' + h) :=
    mul_le_mul_of_nonneg_right hmin_le hden2.le
  linarith [show (w + η) * (b * H' + h) = w * (b * H' + h) + η * (b * H' + h) by ring]

/-- **Eventual Individual Floor `m_exact(g, b)`:**
For every `0 < g < 1`, `b > 0`, positive orbit `y`, and `m₀ < m_exact(g, b)`, eventually `m₀ ≤ y_n`. -/
theorem eventual_lower_bound_mExact {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b)
    {y : ℕ → ℝ} (hy_orb : IsPositiveCase99Orbit g b y)
    {m₀ : ℝ} (hm₀ : m₀ < mExact g b) :
    ∃ N : ℕ, ∀ n ≥ N, m₀ ≤ y n := by
  rcases le_or_gt m₀ 0 with hm₀0 | hm₀_pos
  · exact ⟨0, fun n _ => hm₀0.trans (hy_orb.1 n).le⟩
  · obtain ⟨m_orb, M_orb, hm_orb, hbounds⟩ := bounded_and_persists hg hg1 hb hy_orb
    have hs_star := sStar_pos hg hb
    have hr_pos := rParam_pos hg hg1.le hb
    have hm_r : m₀ < rParam g b * sStar g b / (b + sStar g b) :=
      lt_of_lt_of_le hm₀ ((min_le_left _ _).trans (min_le_left _ _))
    have hm_g : m₀ < g * sStar g b / b :=
      lt_of_lt_of_le hm₀ ((min_le_left _ _).trans (min_le_right _ _))
    have hrm_mul : m₀ * (b + sStar g b) < rParam g b * sStar g b :=
      (lt_div_iff₀ (by linarith)).mp hm_r
    have hr_sub_pos : 0 < rParam g b - m₀ := by
      have h1 : (rParam g b - m₀) * sStar g b > b * m₀ := by linarith
      have h2 : 0 < b * m₀ := mul_pos hb hm₀_pos
      by_contra hneg
      push Not at hneg
      nlinarith [mul_le_mul_of_nonneg_right hneg hs_star.le]
    have hgs_mul : b * m₀ < g * sStar g b := by linarith [(lt_div_iff₀ hb).mp hm_g]
    let τ := min (rParam g b - m₀) g
    have hτ_pos : 0 < τ := lt_min hr_sub_pos hg
    have hτ_sstar : b * m₀ < τ * sStar g b := by
      dsimp [τ]
      rcases le_total (rParam g b - m₀) g with hle | hge
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hge]; linarith
    let s := (sStar g b + b * m₀ / τ) / 2
    have hs_lt : s < sStar g b := by
      dsimp [s]
      have : b * m₀ / τ < sStar g b := (div_lt_iff₀ hτ_pos).mpr (by linarith)
      linarith
    have hs_gt : b * m₀ < τ * s := by
      dsimp [s]
      have h1 : τ * (b * m₀ / τ) = b * m₀ := mul_div_cancel₀ _ hτ_pos.ne'
      nlinarith
    obtain ⟨N₁, hN₁⟩ := eventual_adjacent_sum_ge hg hg1 hb hy_orb hs_lt
    -- Constructive additive ratchet from `w₀ = min m₀ m_orb` to `m₀`
    have hM_pos : 0 < M_orb := lt_of_lt_of_le hm_orb ((hbounds 0).1.trans (hbounds 0).2)
    obtain ⟨lam, hlam_def⟩ : ∃ lam, lam = M_orb / (b * m_orb + M_orb) := ⟨_, rfl⟩
    have hlam_nn : 0 ≤ lam := by rw [hlam_def]; positivity
    have hlam_lt1 : lam < 1 := by
      rw [hlam_def]; exact (div_lt_one (by positivity)).mpr (by nlinarith)
    have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_lt1
    obtain ⟨η, hη_def⟩ : ∃ η, η = b * (1 - lam) * m₀ / ((b + 1) * M_orb) := ⟨_, rfl⟩
    have hη_pos : 0 < η := by
      rw [hη_def]; exact div_pos (mul_pos (mul_pos hb h1mlam) hm₀_pos) (by positivity)
    let w₀ := min m₀ m_orb
    have hw₀_pos : 0 < w₀ := lt_min hm₀_pos hm_orb
    -- Single ratchet step: if `w ∈ [w₀, m₀]` holds for all `n ≥ K` (`K ≥ N₁`),
    -- then `min m₀ (w + η)` holds for all `n ≥ K + 4`.
    have hratchet : ∀ {w : ℝ} {K : ℕ}, N₁ ≤ K → w₀ ≤ w → w ≤ m₀ →
        (∀ n ≥ K, w ≤ y n) → ∀ n ≥ K + 4, min m₀ (w + η) ≤ y n := by
      intro w K hKN₁ hw_lo hw_hi hw_tail n hn
      have hw_pos : 0 < w := lt_of_lt_of_le hw₀_pos hw_lo
      let k := n - 4
      have hkK : K ≤ k := by omega
      have hn_eq : n = (k + 1) + 3 := by omega
      rw [hn_eq, hy_orb.2 (k + 1)]
      exact ratchet_core_ineq hg hb hm_orb hM_pos hm₀_pos hw_pos hw_hi hτ_pos
        (min_le_left _ _) (min_le_right _ _) hs_gt.le hlam_def hη_def
        (hw_tail k hkK) (hbounds k).2 (hbounds (k + 1)).1 (hbounds (k + 1)).2
        (hw_tail (k + 2) (by omega)) (hbounds (k + 2)).1
        (hy_orb.1 (k + 3)) (hbounds (k + 3)).2 (hN₁ (k + 1) (by omega)) (hy_orb.2 k)
    -- Iterate the ratchet `j` times: `w_seq j = min m₀ (w₀ + j * η)`
    let w_seq : ℕ → ℝ := fun j => min m₀ (w₀ + (j : ℝ) * η)
    have hind : ∀ j : ℕ, ∀ n ≥ N₁ + 4 * j, w_seq j ≤ y n := by
      intro j
      induction j with
      | zero =>
        intro n _
        dsimp [w_seq, w₀]
        simp only [Nat.cast_zero, zero_mul, add_zero, min_le_iff]
        exact Or.inr (Or.inr (hbounds n).1)
      | succ j ih =>
        intro n hn
        have hprev := hratchet (w := w_seq j) (K := N₁ + 4 * j) (by omega)
          (by
            dsimp [w_seq]
            exact le_min (min_le_left _ _)
              (by linarith [mul_nonneg (Nat.cast_nonneg j) hη_pos.le]))
          (min_le_left _ _) ih n (by omega)
        have hstep_w : w_seq (j + 1) ≤ min m₀ (w_seq j + η) := by
          dsimp [w_seq]
          apply le_min (min_le_left _ _)
          rcases le_total m₀ (w₀ + (j : ℝ) * η) with hle | hge
          · rw [min_eq_left hle]
            exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right hge]
            refine (min_le_right _ _).trans ?_
            push_cast; linarith
        exact hstep_w.trans hprev
    obtain ⟨J, hJ⟩ := exists_nat_gt ((m₀ - w₀) / η)
    have hJ_ge : m₀ ≤ w₀ + (J : ℝ) * η := by
      have := (div_lt_iff₀ hη_pos).mp hJ
      linarith
    refine ⟨N₁ + 4 * J, fun n hn => ?_⟩
    have h1 := hind J n hn
    dsimp [w_seq] at h1
    rwa [min_eq_left hJ_ge] at h1

/-- **Direct Closed-Form Asymptotic Ceiling When `(b + 1) m₀ > g`:**
Whenever `0 < m₀ < m_exact(g, b)` and `g < (b + 1) m₀`, for every
`U₀ > m₀ / ((b + 1) m₀ - g)`, every positive orbit satisfies `∃ N, ∀ n ≥ N, y_n ≤ U₀`. -/
theorem eventual_upper_bound_direct {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b)
    {y : ℕ → ℝ} (hy_orb : IsPositiveCase99Orbit g b y)
    {m₀ U₀ : ℝ} (hm₀_pos : 0 < m₀) (hm₀ : m₀ < mExact g b)
    (hbm : g < (b + 1) * m₀) (hU₀ : m₀ / ((b + 1) * m₀ - g) < U₀) :
    ∃ N : ℕ, ∀ n ≥ N, y n ≤ U₀ := by
  obtain ⟨_, M_orb, _, hbounds⟩ := bounded_and_persists hg hg1 hb hy_orb
  obtain ⟨N_fl, hN_fl⟩ := eventual_lower_bound_mExact hg hg1 hb hy_orb hm₀
  have hs_le1 : sStar g b ≤ 1 := min_le_left _ _
  have hm_gs : m₀ < g * sStar g b / b :=
    lt_of_lt_of_le hm₀ ((min_le_left _ _).trans (min_le_right _ _))
  have hbm_lt_g : b * m₀ < g := by
    have := (lt_div_iff₀ hb).mp hm_gs
    nlinarith [mul_pos hg hm₀_pos]
  let U_star := m₀ / ((b + 1) * m₀ - g)
  have hden_u : 0 < (b + 1) * m₀ - g := by linarith
  have hU_star_gt1 : 1 < U_star := (one_lt_div hden_u).mpr (by linarith)
  let c₀ := g / ((b + 1) * m₀)
  have hc₀_pos : 0 < c₀ := div_pos hg (by positivity)
  have hc₀_lt1 : c₀ < 1 := (div_lt_one (by positivity)).mpr hbm
  have hfix : c₀ * U_star + 1 / (b + 1) = U_star := by
    dsimp [c₀, U_star]
    have hb1 : b + 1 ≠ 0 := by linarith
    field_simp [hb1, hm₀_pos.ne', hden_u.ne']
    ring
  -- One-step upper bound once `a, z ≥ m₀`
  have hstep_le : ∀ {a h z : ℝ}, m₀ ≤ a → 0 < h → m₀ ≤ z →
      case99Step g b a h z ≤ max 1 (c₀ * h + 1 / (b + 1)) := by
    intro a h z ha hh hz
    unfold case99Step
    have hden : 0 < b * z + a := by nlinarith
    rcases le_or_gt (g * h) (b * z) with hle | hgt
    · refine le_trans ?_ (le_max_left _ _)
      rw [div_le_one hden]; linarith
    · refine le_trans ?_ (le_max_right _ _)
      have hgt_m0 : b * m₀ < g * h := lt_of_le_of_lt (by nlinarith) hgt
      have h1 : (g * h + a) / (b * z + a) ≤ (g * h + a) / (b * m₀ + a) :=
        div_le_div_of_nonneg_left (by nlinarith) (by nlinarith) (by nlinarith)
      have h2 : (g * h + a) / (b * m₀ + a) ≤ (g * h + m₀) / ((b + 1) * m₀) := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      have h3 : (g * h + m₀) / ((b + 1) * m₀) = c₀ * h + 1 / (b + 1) := by
        dsimp [c₀]; field_simp [hm₀_pos.ne', (show b + 1 ≠ 0 by linarith)]
      linarith
  let D₀ := max 0 (M_orb - U_star)
  have hD₀_nn : 0 ≤ D₀ := le_max_left _ _
  have hind : ∀ k : ℕ, ∀ n ≥ N_fl + 3 * k, y n ≤ U_star + c₀ ^ k * D₀ := by
    intro k
    induction k with
    | zero =>
      intro n _
      simp only [pow_zero, one_mul]
      have h1 := (hbounds n).2
      have h2 : M_orb - U_star ≤ D₀ := le_max_right _ _
      linarith
    | succ k ih =>
      intro n hn
      let m := n - 3
      have hm_eq : n = m + 3 := by omega
      have ha : m₀ ≤ y m := hN_fl m (by omega)
      have hz : m₀ ≤ y (m + 2) := hN_fl (m + 2) (by omega)
      have hh_pos : 0 < y (m + 1) := hy_orb.1 (m + 1)
      have hh_ub : y (m + 1) ≤ U_star + c₀ ^ k * D₀ := ih (m + 1) (by omega)
      rw [hm_eq, hy_orb.2 m]
      apply (hstep_le ha hh_pos hz).trans
      have hB_gt1 : 1 ≤ U_star + c₀ ^ (k + 1) * D₀ := by
        nlinarith [pow_nonneg hc₀_pos.le (k + 1)]
      apply max_le hB_gt1
      calc
        c₀ * y (m + 1) + 1 / (b + 1)
          ≤ c₀ * (U_star + c₀ ^ k * D₀) + 1 / (b + 1) := by nlinarith
        _ = (c₀ * U_star + 1 / (b + 1)) + c₀ ^ (k + 1) * D₀ := by ring
        _ = U_star + c₀ ^ (k + 1) * D₀ := by rw [hfix]
  have hlim : Tendsto (fun k : ℕ => U_star + c₀ ^ k * D₀) atTop (𝓝 (U_star + 0 * D₀)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hc₀_pos.le hc₀_lt1).mul_const D₀)
  rw [zero_mul, add_zero] at hlim
  obtain ⟨K, hK⟩ := (tendsto_order.mp hlim).2 U₀ hU₀ |> eventually_atTop.mp
  refine ⟨N_fl + 3 * K, fun n hn => (hind K n hn).trans (hK K le_rfl).le⟩

/-! ## 3. One-Step `M–m` Operator, Spurious Saddle `[g, 1/b]`, & Closed-Form Algebraic GAS -/

/-- Lower one-step fractional-linear `M–m` map `Φ_-(L, U) = min((g+1)L/(bU+L), (gL+U)/((b+1)U))`. -/
def phiLo (g b L U : ℝ) : ℝ :=
  min ((g + 1) * L / (b * U + L)) ((g * L + U) / ((b + 1) * U))

/-- Upper one-step fractional-linear `M–m` map `Φ_+(L, U) = max((gU+L)/((b+1)L), (g+1)U/(bL+U))`. -/
def phiHi (g b L U : ℝ) : ℝ :=
  max ((g * U + L) / ((b + 1) * L)) ((g + 1) * U / (b * L + U))

/-- Monotonicity/endpoint enclosure of `case99Step g b` on `[L, U]³`. -/
theorem step_mem_phi_interval {g b L U a h z : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hL : 0 < L)
    (haL : L ≤ a) (haU : a ≤ U) (hhL : L ≤ h) (hhU : h ≤ U) (hzL : L ≤ z) (hzU : z ≤ U) :
    phiLo g b L U ≤ case99Step g b a h z ∧ case99Step g b a h z ≤ phiHi g b L U := by
  have hLU : L ≤ U := haL.trans haU
  have hU : 0 < U := lt_of_lt_of_le hL hLU
  have ha0 : 0 < a := lt_of_lt_of_le hL haL
  have hz0 : 0 < z := lt_of_lt_of_le hL hzL
  unfold case99Step phiLo phiHi
  have hden : 0 < b * z + a := by positivity
  have hdL1 : 0 < b * U + L := by positivity
  have hdL2 : 0 < (b + 1) * U := by positivity
  have hdU1 : 0 < (b + 1) * L := by positivity
  have hdU2 : 0 < b * L + U := by positivity
  constructor
  · -- Lower bound: `(g h + a) / (b z + a) ≥ (g L + a) / (b U + a) ≥ min_{a ∈ {L, U}}`
    have hh0 : 0 < h := lt_of_lt_of_le hL hhL
    have h1 : (g * L + a) / (b * U + a) ≤ (g * h + a) / (b * z + a) := by
      rw [div_le_div_iff₀ (by positivity) hden]
      have hgh : g * L ≤ g * h := mul_le_mul_of_nonneg_left hhL hg.le
      have hbz : b * z ≤ b * U := mul_le_mul_of_nonneg_left hzU hb.le
      exact mul_le_mul (by linarith) (by linarith) hden.le (by positivity)
    rcases le_total (g * L) (b * U) with hcmp | hcmp
    · apply le_trans (min_le_left _ _) (le_trans ?_ h1)
      rw [div_le_div_iff₀ hdL1 (by positivity)]
      nlinarith
    · apply le_trans (min_le_right _ _) (le_trans ?_ h1)
      rw [div_le_div_iff₀ hdL2 (by positivity)]
      nlinarith
  · -- Upper bound: `(g h + a) / (b z + a) ≤ (g U + a) / (b L + a) ≤ max_{a ∈ {L, U}}`
    have h1 : (g * h + a) / (b * z + a) ≤ (g * U + a) / (b * L + a) := by
      rw [div_le_div_iff₀ hden (by positivity)]
      have hgh : g * h ≤ g * U := mul_le_mul_of_nonneg_left hhU hg.le
      have hbz : b * L ≤ b * z := mul_le_mul_of_nonneg_left hzL hb.le
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rcases le_total (b * L) (g * U) with hcmp | hcmp
    · apply h1.trans (le_trans ?_ (le_max_left _ _))
      rw [div_le_div_iff₀ (by positivity) hdU1]
      nlinarith
    · apply h1.trans (le_trans ?_ (le_max_right _ _))
      rw [div_le_div_iff₀ (by positivity) hdU2]
      nlinarith

/-- **Exact Spurious `M–m` Saddle `[g, 1/b]`:**
For `0 < g < 1`, `b > 0`, `b ≠ 1`, a pair `(L, U)` with `0 < L < U` satisfies
`phiLo g b L U = L ∧ phiHi g b L U = U` if and only if `b < 1 ∧ L = g ∧ U = 1 / b`.
Moreover, `g < ȳ < 1 / b ↔ b * g < 1`. -/
theorem spurious_mm_saddle_iff {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b) :
    (b ≠ 1 → ∀ L U : ℝ, 0 < L → L < U →
      (phiLo g b L U = L ∧ phiHi g b L U = U ↔ b < 1 ∧ L = g ∧ U = 1 / b)) ∧
    ((g < case99Equilibrium g b ∧ case99Equilibrium g b < 1 / b) ↔ b * g < 1) := by
  refine ⟨?_, ?_⟩
  · intro hb1 L U hL hLU
    have hU : 0 < U := lt_trans hL hLU
    unfold phiLo phiHi
    constructor
    · rintro ⟨hlo, hhi⟩
      have hdL1 : 0 < b * U + L := by positivity
      have hdL2 : 0 < (b + 1) * U := by positivity
      have hdU1 : 0 < (b + 1) * L := by positivity
      have hdU2 : 0 < b * L + U := by positivity
      have hdiff_lo : (g + 1) * L / (b * U + L) - (g * L + U) / ((b + 1) * U) =
          (U - L) * (g * L - b * U) / ((b * U + L) * ((b + 1) * U)) := by
        field_simp [hdL1.ne', hdL2.ne']; ring
      have hdiff_hi : (g * U + L) / ((b + 1) * L) - (g + 1) * U / (b * L + U) =
          (U - L) * (g * U - b * L) / (((b + 1) * L) * (b * L + U)) := by
        field_simp [hdU1.ne', hdU2.ne']; ring
      rcases le_total (g * L) (b * U) with hcmp_lo | hcmp_lo
      · have hmin_eq : min ((g + 1) * L / (b * U + L)) ((g * L + U) / ((b + 1) * U)) =
            (g + 1) * L / (b * U + L) := by
          apply min_eq_left
          have : (g + 1) * L / (b * U + L) - (g * L + U) / ((b + 1) * U) ≤ 0 := by
            rw [hdiff_lo]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by positivity)
          linarith
        rw [hmin_eq, div_eq_iff hdL1.ne'] at hlo
        have hbUL : b * U + L = g + 1 := mul_left_cancel₀ hL.ne' (by linear_combination -hlo)
        rcases le_total (b * L) (g * U) with hcmp_hi | hcmp_hi
        · have hmax_eq : max ((g * U + L) / ((b + 1) * L)) ((g + 1) * U / (b * L + U)) =
              (g * U + L) / ((b + 1) * L) := by
            apply max_eq_left
            have : 0 ≤ (g * U + L) / ((b + 1) * L) - (g + 1) * U / (b * L + U) := by
              rw [hdiff_hi]
              exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
            linarith
          rw [hmax_eq, div_eq_iff hdU1.ne'] at hhi
          have hquad : (b * U - 1) * ((b + 1) * U - (g + 1)) = 0 := by
            linear_combination hhi + ((b + 1) * U - 1) * hbUL
          rcases mul_eq_zero.mp hquad with hbU1 | hybar_eq
          · have hU_eq : U = 1 / b := by
              rw [eq_div_iff hb.ne']; linarith
            have hL_eq : L = g := by nlinarith
            have hb_le1 : b ≤ 1 := by
              rw [hL_eq, hU_eq] at hcmp_hi
              have hb2 : b ^ 2 ≤ 1 := by
                have := le_of_mul_le_mul_left (by simpa [mul_comm] using hcmp_hi) hg
                have hmul := mul_le_mul_of_nonneg_right this hb.le
                have hcancel : (1 / b) * b = 1 := one_div_mul_cancel hb.ne'
                nlinarith
              nlinarith
            exact ⟨lt_of_le_of_ne hb_le1 hb1, hL_eq, hU_eq⟩
          · exfalso
            have : L = U := by linear_combination hbUL - hybar_eq
            exact hLU.ne this
        · exfalso
          have hmax_eq : max ((g * U + L) / ((b + 1) * L)) ((g + 1) * U / (b * L + U)) =
              (g + 1) * U / (b * L + U) := by
            apply max_eq_right
            have : (g * U + L) / ((b + 1) * L) - (g + 1) * U / (b * L + U) ≤ 0 := by
              rw [hdiff_hi]
              exact div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by positivity)
            linarith
          rw [hmax_eq, div_eq_iff hdU2.ne'] at hhi
          have hbLU : b * L + U = g + 1 := mul_left_cancel₀ hU.ne' (by linear_combination -hhi)
          have : (b - 1) * (U - L) = 0 := by linear_combination hbUL - hbLU
          rcases mul_eq_zero.mp this with hb_eq | hUL_eq
          · exact hb1 (sub_eq_zero.mp hb_eq)
          · exact hLU.ne (by linarith)
      · exfalso
        have hmin_eq : min ((g + 1) * L / (b * U + L)) ((g * L + U) / ((b + 1) * U)) =
            (g * L + U) / ((b + 1) * U) := by
          apply min_eq_right
          have : 0 ≤ (g + 1) * L / (b * U + L) - (g * L + U) / ((b + 1) * U) := by
            rw [hdiff_lo]
            exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
          linarith
        rw [hmin_eq, div_eq_iff hdL2.ne'] at hlo
        rcases le_total (b * L) (g * U) with hcmp_hi | hcmp_hi
        · have hmax_eq : max ((g * U + L) / ((b + 1) * L)) ((g + 1) * U / (b * L + U)) =
              (g * U + L) / ((b + 1) * L) := by
            apply max_eq_left
            have : 0 ≤ (g * U + L) / ((b + 1) * L) - (g + 1) * U / (b * L + U) := by
              rw [hdiff_hi]
              exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
            linarith
          rw [hmax_eq, div_eq_iff hdU1.ne'] at hhi
          have : (1 - g) * (U - L) = 0 := by linear_combination hlo - hhi
          nlinarith
        · nlinarith
    · rintro ⟨hb_lt1, hLg, hUb⟩
      rw [hLg, hUb]
      have hbg : b * g < 1 := by nlinarith
      have hd1 : b * (1 / b) + g = g + 1 := by field_simp [hb.ne']; ring
      constructor
      · apply le_antisymm
        · refine (min_le_left _ _).trans ?_
          rw [hd1, mul_div_cancel_left₀ _ (by linarith)]
        · apply le_min
          · rw [hd1, mul_div_cancel_left₀ _ (by linarith)]
          · rw [le_div_iff₀ (by positivity)]
            field_simp [hb.ne']
            nlinarith [mul_pos (show 0 < 1 - g by linarith) (show 0 < 1 - b * g by linarith)]
      · apply le_antisymm
        · apply max_le
          · rw [div_le_iff₀ (by positivity)]
            field_simp [hb.ne']
            linarith
          · rw [div_le_iff₀ (by positivity)]
            field_simp [hb.ne']
            nlinarith [mul_pos (show 0 < 1 - b by linarith) (show 0 < 1 - b * g by linarith)]
        · refine le_trans ?_ (le_max_left _ _)
          rw [le_div_iff₀ (by positivity)]
          field_simp [hb.ne']
          linarith
  · unfold case99Equilibrium
    have hb1 : 0 < b + 1 := by linarith
    rw [lt_div_iff₀ hb1, div_lt_iff₀ hb1]
    constructor
    · rintro ⟨h1, _⟩; linarith
    · intro hbg
      refine ⟨by linarith, ?_⟩
      rw [one_div_mul_eq_div, lt_div_iff₀ hb]
      nlinarith

/-- **Symmetric One-Step Forward-Invariant Box & Lyapunov Stability for `0 < g < 1, 0 < b ≤ 1`:**
For all `0 < g < 1` and `0 < b ≤ 1`, `[ȳ - δ, ȳ + δ]³` is strictly forward-invariant under one step
of Equation #99 whenever `0 < δ ≤ min (ȳ / 2) ((1 - g) / (b + 1))`, proving Lyapunov stability of `ȳ`. -/
theorem lyapunov_stable_of_b_le_one {g b : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hb : 0 < b) (hb1 : b ≤ 1) :
    let ybar := case99Equilibrium g b
    ∀ ε > 0, ∃ η > 0, ∀ y : ℕ → ℝ, IsPositiveCase99Orbit g b y →
      |y 0 - ybar| < η → |y 1 - ybar| < η → |y 2 - ybar| < η → ∀ n, |y n - ybar| < ε := by
  intro ybar ε hε
  have hybar : 0 < ybar := case99Equilibrium_pos hg hb
  have hb_add : 0 < b + 1 := by linarith
  have hybar_mul : (b + 1) * ybar = g + 1 := by
    dsimp [ybar, case99Equilibrium]; field_simp [hb_add.ne']
  let δ := min (ε / 2) (min (ybar / 2) ((1 - g) / (b + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hε) (lt_min (half_pos hybar) (div_pos (by linarith) hb_add))
  have hδ_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_yb : δ ≤ ybar / 2 :=
    le_trans (min_le_right (ε / 2) _) (min_le_left _ ((1 - g) / (b + 1)))
  have hδ_gap : (b + 1) * δ ≤ 1 - g := by
    have h1 : δ ≤ (1 - g) / (b + 1) :=
      le_trans (min_le_right (ε / 2) _) (min_le_right (ybar / 2) _)
    exact (le_div_iff₀' hb_add).mp h1
  let L := ybar - δ
  let U := ybar + δ
  have hL_pos : 0 < L := by dsimp [L]; linarith
  -- Verify `L ≤ phiLo g b L U` and `phiHi g b L U ≤ U`
  have hlo_inv : L ≤ phiLo g b L U := by
    unfold phiLo
    apply le_min
    · rw [le_div_iff₀ (by positivity)]
      dsimp [L, U]
      nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) hδ_pos.le]
    · rw [le_div_iff₀ (by positivity)]
      have hid : (g * L + U) - L * ((b + 1) * U) = (1 - g) * δ + (b + 1) * δ ^ 2 := by
        dsimp [L, U]; linear_combination -ybar * hybar_mul
      nlinarith [sq_nonneg δ]
  have hhi_inv : phiHi g b L U ≤ U := by
    unfold phiHi
    apply max_le
    · rw [div_le_iff₀ (by positivity)]
      have hid : U * ((b + 1) * L) - (g * U + L) = δ * ((1 - g) - (b + 1) * δ) := by
        dsimp [L, U]; linear_combination ybar * hybar_mul
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      dsimp [L, U]
      nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) hδ_pos.le]
  refine ⟨δ, hδ_pos, fun y hy d0 d1 d2 => ?_⟩
  have hin : ∀ n : ℕ, L ≤ y n ∧ y n ≤ U := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => have := abs_lt.mp d0; dsimp [L, U]; exact ⟨by linarith, by linarith⟩
      | 1 => have := abs_lt.mp d1; dsimp [L, U]; exact ⟨by linarith, by linarith⟩
      | 2 => have := abs_lt.mp d2; dsimp [L, U]; exact ⟨by linarith, by linarith⟩
      | k + 3 =>
        obtain ⟨a1, a2⟩ := ih k (by omega)
        obtain ⟨h1, h2⟩ := ih (k + 1) (by omega)
        obtain ⟨z1, z2⟩ := ih (k + 2) (by omega)
        obtain ⟨s1, s2⟩ := step_mem_phi_interval hg hb hL_pos a1 a2 h1 h2 z1 z2
        rw [hy.2 k]
        exact ⟨hlo_inv.trans s1, s2.trans hhi_inv⟩
  intro n
  obtain ⟨h1, h2⟩ := hin n
  dsimp [L, U] at h1 h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Sub-Solution Uniqueness Above `g` (`b < 1`):**
Whenever `0 < g < 1`, `0 < b < 1`, `g < L ≤ ȳ ≤ U`, `phiLo g b L U ≤ L`, and `U ≤ phiHi g b L U`,
necessarily `L = ȳ` and `U = ȳ`. -/
theorem mm_subsolution_eq_ybar {g b L U : ℝ}
    (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b) (hb1 : b < 1)
    (hLg : g < L) (hLy : L ≤ case99Equilibrium g b) (hyU : case99Equilibrium g b ≤ U)
    (hlo : phiLo g b L U ≤ L) (hhi : U ≤ phiHi g b L U) :
    L = case99Equilibrium g b ∧ U = case99Equilibrium g b := by
  let ybar := case99Equilibrium g b
  have hL : 0 < L := lt_trans hg hLg
  have hLU : L ≤ U := hLy.trans hyU
  have hU : 0 < U := lt_of_lt_of_le hL hLU
  have hb_add : 0 < b + 1 := by linarith
  have hybar_mul : (b + 1) * ybar = g + 1 := by
    dsimp [ybar, case99Equilibrium]; field_simp [hb_add.ne']
  have hLy_mul : (b + 1) * L ≤ g + 1 := by nlinarith
  unfold phiLo at hlo
  unfold phiHi at hhi
  have hdL1 : 0 < b * U + L := by positivity
  have hdL2 : 0 < (b + 1) * U := by positivity
  have hdU1 : 0 < (b + 1) * L := by positivity
  have hdU2 : 0 < b * L + U := by positivity
  have hlo_cases : g + 1 ≤ b * U + L ∨ g * L + U ≤ (b + 1) * L * U := by
    rcases min_le_iff.mp hlo with h1 | h2
    · rw [div_le_iff₀ hdL1] at h1
      exact Or.inl (le_of_mul_le_mul_right (by linarith) hL)
    · rw [div_le_iff₀ hdL2] at h2
      exact Or.inr (by linarith)
  have hhi_cases : (b + 1) * L * U ≤ g * U + L ∨ b * L + U ≤ g + 1 := by
    rcases le_max_iff.mp hhi with h1 | h2
    · rw [le_div_iff₀ hdU1] at h1
      exact Or.inl (by linarith)
    · rw [le_div_iff₀ hdU2] at h2
      exact Or.inr (le_of_mul_le_mul_right (by linarith) hU)
  rcases hlo_cases with c_lo1 | c_lo2 <;> rcases hhi_cases with c_hi1 | c_hi2
  · -- Case (1, 1): `g + 1 ≤ b U + L` and `(b + 1) L U ≤ g U + L`
    have hcoeff_pos : 0 < (b + 1) * L - g := by nlinarith
    have hU_mul : ((b + 1) * L - g) * U ≤ L := by linarith
    -- Multiply `0 ≤ b U + L - (g + 1)` by `(b + 1) L - g > 0`
    have hquad : 0 ≤ (L - g) * ((b + 1) * L - (g + 1)) := by
      have t1 : 0 ≤ ((b + 1) * L - g) * (b * U + L - (g + 1)) :=
        mul_nonneg hcoeff_pos.le (by linarith)
      have t2 : b * (((b + 1) * L - g) * U) ≤ b * L :=
        mul_le_mul_of_nonneg_left hU_mul hb.le
      have hid : (L - g) * ((b + 1) * L - (g + 1)) -
          ((b + 1) * L - g) * (b * U + L - (g + 1)) =
          b * L - b * (((b + 1) * L - g) * U) := by ring
      linarith
    have hLeq_mul : (b + 1) * L = g + 1 := by nlinarith
    have hLeq : L = ybar := mul_left_cancel₀ hb_add.ne' (by linarith)
    have hUeq : U = ybar := by
      rw [hLeq] at c_hi1
      have : (g + 1) * U ≤ g * U + ybar := by linear_combination c_hi1 - U * hybar_mul
      linarith
    exact ⟨hLeq, hUeq⟩
  · -- Case (1, 2): `b L + U ≤ g + 1 ≤ b U + L` implies `(1 - b)(U - L) ≤ 0`
    have : U ≤ L := by nlinarith
    have hEq : L = U := le_antisymm hLU this
    exact ⟨by linarith, by linarith⟩
  · -- Case (2, 1): `g L + U ≤ (b + 1) L U ≤ g U + L` implies `(1 - g)(U - L) ≤ 0`
    have : U ≤ L := by nlinarith
    have hEq : L = U := le_antisymm hLU this
    exact ⟨by linarith, by linarith⟩
  · -- Case (2, 2): `g L + U ≤ (b + 1) L U` and `b L + U ≤ g + 1`
    have hL1_pos : 0 < (b + 1) * L - 1 := by
      have : g * L ≤ ((b + 1) * L - 1) * U := by linarith
      exact pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hg hL) this) hU.le
    have hU_le : U ≤ g + 1 - b * L := by linarith
    have hbL_lt1 : b * L < 1 := by
      have : (b + 1) * (b * L) ≤ b * (g + 1) := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left hg1 hb]
    have hquad : 0 ≤ -(((b + 1) * L - (g + 1)) * (b * L - 1)) := by
      have t1 : ((b + 1) * L - 1) * U ≤ ((b + 1) * L - 1) * (g + 1 - b * L) :=
        mul_le_mul_of_nonneg_left hU_le hL1_pos.le
      have hid : -(((b + 1) * L - (g + 1)) * (b * L - 1)) =
          ((b + 1) * L - 1) * (g + 1 - b * L) - g * L := by ring
      linarith
    have hLeq_mul : (b + 1) * L = g + 1 := by nlinarith
    have hLeq : L = ybar := mul_left_cancel₀ hb_add.ne' (by linarith)
    have hUeq : U = ybar := by
      rw [hLeq] at c_hi2
      linarith
    exact ⟨hLeq, hUeq⟩

/-- Structural consequences of `g < m_exact(g, b)`: automatically `b < 1`, `(b + 1) m_exact > g`,
and `m_exact < ȳ`. -/
theorem mExact_gt_g_props {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b)
    (hm_gt : g < mExact g b) :
    b < 1 ∧ g < (b + 1) * mExact g b ∧ mExact g b < case99Equilibrium g b := by
  have hm_gs : g < g * sStar g b / b :=
    lt_of_lt_of_le hm_gt ((min_le_left _ _).trans (min_le_right _ _))
  have hbs : b < sStar g b := by
    have := (lt_div_iff₀ hb).mp hm_gs
    exact lt_of_mul_lt_mul_left (by linarith) hg.le
  have hs_le1 : sStar g b ≤ 1 := min_le_left _ _
  have hb1 : b < 1 := lt_of_lt_of_le hbs hs_le1
  have hbm : g < (b + 1) * mExact g b := by nlinarith
  have hm_th : mExact g b ≤ thetaParam g b := min_le_right _ _
  have hth_lt : thetaParam g b < case99Equilibrium g b := by
    unfold thetaParam case99Equilibrium
    have hb_add : 0 < b + 1 := by linarith
    rw [add_div]
    have : (1 - g) / 2 < 1 / (b + 1) := by
      rw [div_lt_div_iff₀ zero_lt_two hb_add]
      nlinarith
    linarith
  exact ⟨hb1, hbm, lt_of_le_of_lt hm_th hth_lt⟩

/-- Monotonicity of `(phiLo, phiHi)` with respect to nested intervals `[L₂, U₂] ⊆ [L₁, U₁]`. -/
theorem phi_nested_mono {g b L₁ U₁ L₂ U₂ : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hL₁ : 0 < L₁)
    (hLL : L₁ ≤ L₂) (hLU₂ : L₂ ≤ U₂) (hUU : U₂ ≤ U₁) :
    phiLo g b L₁ U₁ ≤ phiLo g b L₂ U₂ ∧ phiHi g b L₂ U₂ ≤ phiHi g b L₁ U₁ := by
  have s_lo1 := (step_mem_phi_interval hg hb hL₁ hLL (hLU₂.trans hUU) hLL (hLU₂.trans hUU)
    (hLL.trans hLU₂) hUU).1
  have s_lo2 := (step_mem_phi_interval hg hb hL₁ (hLL.trans hLU₂) hUU hLL (hLU₂.trans hUU)
    (hLL.trans hLU₂) hUU).1
  have s_hi1 := (step_mem_phi_interval hg hb hL₁ hLL (hLU₂.trans hUU) (hLL.trans hLU₂) hUU
    hLL (hLU₂.trans hUU)).2
  have s_hi2 := (step_mem_phi_interval hg hb hL₁ (hLL.trans hLU₂) hUU (hLL.trans hLU₂) hUU
    hLL (hLU₂.trans hUU)).2
  unfold case99Step at s_lo1 s_lo2 s_hi1 s_hi2
  have eq1 : (g * L₂ + L₂) / (b * U₂ + L₂) = (g + 1) * L₂ / (b * U₂ + L₂) := by ring
  have eq2 : (g * L₂ + U₂) / (b * U₂ + U₂) = (g * L₂ + U₂) / ((b + 1) * U₂) := by ring
  have eq3 : (g * U₂ + L₂) / (b * L₂ + L₂) = (g * U₂ + L₂) / ((b + 1) * L₂) := by ring
  have eq4 : (g * U₂ + U₂) / (b * L₂ + U₂) = (g + 1) * U₂ / (b * L₂ + U₂) := by ring
  rw [eq1] at s_lo1; rw [eq2] at s_lo2; rw [eq3] at s_hi1; rw [eq4] at s_hi2
  exact ⟨le_min s_lo1 s_lo2, max_le s_hi1 s_hi2⟩

/-- Clamped `M–m` iteration `(L_{k+1}, U_{k+1}) = (max L₀ (Φ_-(L_k, U_k)), min U₀ (Φ_+(L_k, U_k)))`. -/
def mmIterClamp (g b L₀ U₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (L₀, U₀)
  | k + 1 =>
      let (L, U) := mmIterClamp g b L₀ U₀ k
      (max L₀ (phiLo g b L U), min U₀ (phiHi g b L U))

/-- **Closed-Form Algebraic Global Asymptotic Stability Theorem:**
Whenever `0 < g < 1`, `b > 0`, and `g < m_exact(g, b)`, `ȳ = (g + 1) / (b + 1)` is the unique
positive equilibrium, is Lyapunov stable, and attracts every positive solution `y`. -/
theorem algebraic_gas_of_mExact_gt_g {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b)
    (hm_gt : g < mExact g b) :
    let ybar := case99Equilibrium g b
    (∀ c : ℝ, 0 < c → (c = (g * c + c) / (b * c + c) ↔ c = ybar)) ∧
    (∀ ε > 0, ∃ η > 0, ∀ y : ℕ → ℝ, IsPositiveCase99Orbit g b y →
      |y 0 - ybar| < η → |y 1 - ybar| < η → |y 2 - ybar| < η → ∀ n, |y n - ybar| < ε) ∧
    (∀ y : ℕ → ℝ, IsPositiveCase99Orbit g b y → Tendsto y atTop (𝓝 ybar)) := by
  intro ybar
  obtain ⟨hb1, _, hm_lt_yb⟩ := mExact_gt_g_props hg hg1 hb hm_gt
  refine ⟨fun c hc => case99Equilibrium_iff hg hb c hc,
    lyapunov_stable_of_b_le_one hg hg1 hb hb1.le, ?_⟩
  intro y hy_orb
  -- Choose initial tail box `[L₀, U₀]` with `g < L₀ < m_exact < ȳ < U₀` and `phiHi L₀ U₀ < U₀`
  let L₀ := (g + mExact g b) / 2
  have hL₀_gt_g : g < L₀ := by dsimp [L₀]; linarith
  have hL₀_lt_m : L₀ < mExact g b := by dsimp [L₀]; linarith
  have hL₀_pos : 0 < L₀ := lt_trans hg hL₀_gt_g
  have hL₀_lt_yb : L₀ < ybar := lt_trans hL₀_lt_m hm_lt_yb
  have hbL₀ : g < (b + 1) * L₀ := by nlinarith
  let U₀ := max (max (ybar + 1) (g + 2)) (L₀ / ((b + 1) * L₀ - g) + 1)
  have hyb_lt_U₀ : ybar < U₀ :=
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  have hg1_lt_U₀ : g + 1 < U₀ :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  have hceil_lt_U₀ : L₀ / ((b + 1) * L₀ - g) < U₀ :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hU₀_pos : 0 < U₀ := lt_trans (case99Equilibrium_pos hg hb) hyb_lt_U₀
  have hphiHi0_lt : phiHi g b L₀ U₀ < U₀ := by
    unfold phiHi
    apply max_lt
    · rw [div_lt_iff₀ (by positivity)]
      have hden_pos : 0 < (b + 1) * L₀ - g := by linarith
      have := (div_lt_iff₀ hden_pos).mp hceil_lt_U₀
      nlinarith
    · rw [div_lt_iff₀ (by positivity)]
      have hbl : g + 1 < b * L₀ + U₀ := by linarith [mul_pos hb hL₀_pos]
      nlinarith [mul_lt_mul_of_pos_right hbl hU₀_pos]
  obtain ⟨N_lo, hN_lo⟩ := eventual_lower_bound_mExact hg hg1 hb hy_orb hL₀_lt_m
  obtain ⟨N_hi, hN_hi⟩ := eventual_upper_bound_direct hg hg1 hb hy_orb hL₀_pos hL₀_lt_m hbL₀ hceil_lt_U₀
  let N₀ := max N_lo N_hi
  have hbox₀ : ∀ n ≥ N₀, L₀ ≤ y n ∧ y n ≤ U₀ := fun n hn =>
    ⟨hN_lo n ((le_max_left _ _).trans hn), hN_hi n ((le_max_right _ _).trans hn)⟩
  -- Define clamped nested interval sequences `(L_seq, U_seq)`
  let L_seq : ℕ → ℝ := fun k => (mmIterClamp g b L₀ U₀ k).1
  let U_seq : ℕ → ℝ := fun k => (mmIterClamp g b L₀ U₀ k).2
  have hybar_fix : ybar = case99Step g b ybar ybar ybar :=
    (case99Equilibrium_iff hg hb ybar (case99Equilibrium_pos hg hb)).mpr rfl
  have hbounds_k : ∀ k : ℕ,
      L₀ ≤ L_seq k ∧ L_seq k ≤ ybar ∧ ybar ≤ U_seq k ∧ U_seq k ≤ U₀ ∧
      (∀ n ≥ N₀ + 3 * k, L_seq k ≤ y n ∧ y n ≤ U_seq k) := by
    intro k
    induction k with
    | zero =>
      exact ⟨le_rfl, hL₀_lt_yb.le, hyb_lt_U₀.le, le_rfl, fun n hn => hbox₀ n (by omega)⟩
    | succ k ih =>
      obtain ⟨hL0_k, hLk_yb, hyb_Uk, hUk_U0, htail_k⟩ := ih
      have hLk_pos : 0 < L_seq k := lt_of_lt_of_le hL₀_pos hL0_k
      obtain ⟨hphi_lo_yb, hphi_hi_yb⟩ :=
        step_mem_phi_interval hg hb hLk_pos hLk_yb hyb_Uk hLk_yb hyb_Uk hLk_yb hyb_Uk
      rw [← hybar_fix] at hphi_lo_yb hphi_hi_yb
      refine ⟨le_max_left _ _, max_le hL₀_lt_yb.le hphi_lo_yb,
        le_min hyb_lt_U₀.le hphi_hi_yb, min_le_left _ _, fun n hn => ?_⟩
      let m := n - 3
      have hm_eq : n = m + 3 := by omega
      obtain ⟨a1, a2⟩ := htail_k m (by omega)
      obtain ⟨h1, h2⟩ := htail_k (m + 1) (by omega)
      obtain ⟨z1, z2⟩ := htail_k (m + 2) (by omega)
      obtain ⟨s1, s2⟩ := step_mem_phi_interval hg hb hLk_pos a1 a2 h1 h2 z1 z2
      obtain ⟨b_lo, b_hi⟩ := hbox₀ n (by omega)
      have hs_eq : y n = case99Step g b (y m) (y (m + 1)) (y (m + 2)) := by
        rw [hm_eq, hy_orb.2 m]
      rw [hs_eq] at b_lo b_hi ⊢
      exact ⟨max_le b_lo s1, le_min b_hi s2⟩
  have hmono_step : ∀ k : ℕ, L_seq k ≤ L_seq (k + 1) ∧ U_seq (k + 1) ≤ U_seq k := by
    intro k
    induction k with
    | zero =>
      exact ⟨le_max_left _ _, min_le_left _ _⟩
    | succ k ih =>
      obtain ⟨hL_le, hU_ge⟩ := ih
      obtain ⟨hL0_k, _, _, _, _⟩ := hbounds_k k
      obtain ⟨_, hLk1_yb, hyb_Uk1, _, _⟩ := hbounds_k (k + 1)
      have hLk_pos : 0 < L_seq k := lt_of_lt_of_le hL₀_pos hL0_k
      obtain ⟨hplo, hphi⟩ := phi_nested_mono hg hb hLk_pos hL_le (hLk1_yb.trans hyb_Uk1) hU_ge
      exact ⟨max_le_max le_rfl hplo, min_le_min le_rfl hphi⟩
  have hL_mono : Monotone L_seq := monotone_nat_of_le_succ fun k => (hmono_step k).1
  have hU_anti : Antitone U_seq := antitone_nat_of_succ_le fun k => (hmono_step k).2
  have hL_bdd : BddAbove (range L_seq) := ⟨ybar, by rintro _ ⟨k, rfl⟩; exact (hbounds_k k).2.1⟩
  have hU_bdd : BddBelow (range U_seq) := ⟨ybar, by rintro _ ⟨k, rfl⟩; exact (hbounds_k k).2.2.1⟩
  let L_inf := ⨆ k, L_seq k
  let U_inf := ⨅ k, U_seq k
  have hL_lim : Tendsto L_seq atTop (𝓝 L_inf) := tendsto_atTop_ciSup hL_mono hL_bdd
  have hU_lim : Tendsto U_seq atTop (𝓝 U_inf) := tendsto_atTop_ciInf hU_anti hU_bdd
  have hL0_le_inf : L₀ ≤ L_inf := le_ciSup hL_bdd 0
  have hL_inf_le_yb : L_inf ≤ ybar := ciSup_le fun k => (hbounds_k k).2.1
  have hyb_le_U_inf : ybar ≤ U_inf := le_ciInf fun k => (hbounds_k k).2.2.1
  have hU_inf_le_U1 : U_inf ≤ U_seq 1 := ciInf_le hU_bdd 1
  have hU1_lt_U0 : U_seq 1 < U₀ := by
    change min U₀ (phiHi g b L₀ U₀) < U₀
    rw [min_eq_right hphiHi0_lt.le]
    exact hphiHi0_lt
  have hU_inf_lt_U0 : U_inf < U₀ := lt_of_le_of_lt hU_inf_le_U1 hU1_lt_U0
  have hL_inf_pos : 0 < L_inf := lt_of_lt_of_le hL₀_pos hL0_le_inf
  have hU_inf_pos : 0 < U_inf := lt_of_lt_of_le (case99Equilibrium_pos hg hb) hyb_le_U_inf
  -- Pass `L_{k+1} = max L₀ (phiLo L_k U_k)` and `U_{k+1} = min U₀ (phiHi L_k U_k)` to the limit
  have hphiLo_lim : Tendsto (fun k => max L₀ (phiLo g b (L_seq k) (U_seq k))) atTop
      (𝓝 (max L₀ (phiLo g b L_inf U_inf))) := by
    unfold phiLo
    have hd1 : b * U_inf + L_inf ≠ 0 := (by positivity : 0 < b * U_inf + L_inf).ne'
    have hd2 : (b + 1) * U_inf ≠ 0 := (by positivity : 0 < (b + 1) * U_inf).ne'
    have t1 : Tendsto (fun k => (g + 1) * L_seq k / (b * U_seq k + L_seq k)) atTop
        (𝓝 ((g + 1) * L_inf / (b * U_inf + L_inf))) :=
      (hL_lim.const_mul (g + 1)).div ((hU_lim.const_mul b).add hL_lim) hd1
    have t2 : Tendsto (fun k => (g * L_seq k + U_seq k) / ((b + 1) * U_seq k)) atTop
        (𝓝 ((g * L_inf + U_inf) / ((b + 1) * U_inf))) :=
      ((hL_lim.const_mul g).add hU_lim).div (hU_lim.const_mul (b + 1)) hd2
    exact tendsto_const_nhds.max (t1.min t2)
  have hphiHi_lim : Tendsto (fun k => min U₀ (phiHi g b (L_seq k) (U_seq k))) atTop
      (𝓝 (min U₀ (phiHi g b L_inf U_inf))) := by
    unfold phiHi
    have hd1 : (b + 1) * L_inf ≠ 0 := (by positivity : 0 < (b + 1) * L_inf).ne'
    have hd2 : b * L_inf + U_inf ≠ 0 := (by positivity : 0 < b * L_inf + U_inf).ne'
    have t1 : Tendsto (fun k => (g * U_seq k + L_seq k) / ((b + 1) * L_seq k)) atTop
        (𝓝 ((g * U_inf + L_inf) / ((b + 1) * L_inf))) :=
      ((hU_lim.const_mul g).add hL_lim).div (hL_lim.const_mul (b + 1)) hd1
    have t2 : Tendsto (fun k => (g + 1) * U_seq k / (b * L_seq k + U_seq k)) atTop
        (𝓝 ((g + 1) * U_inf / (b * L_inf + U_inf))) :=
      (hU_lim.const_mul (g + 1)).div ((hL_lim.const_mul b).add hU_lim) hd2
    exact tendsto_const_nhds.min (t1.max t2)
  have hL_shift : Tendsto (fun k => L_seq (k + 1)) atTop (𝓝 L_inf) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL_lim
  have hU_shift : Tendsto (fun k => U_seq (k + 1)) atTop (𝓝 U_inf) :=
    (tendsto_add_atTop_iff_nat 1).mpr hU_lim
  have hL_fix : L_inf = max L₀ (phiLo g b L_inf U_inf) :=
    tendsto_nhds_unique hL_shift hphiLo_lim
  have hU_fix : U_inf = min U₀ (phiHi g b L_inf U_inf) :=
    tendsto_nhds_unique hU_shift hphiHi_lim
  have hphiLo_le : phiLo g b L_inf U_inf ≤ L_inf := by
    conv_rhs => rw [hL_fix]
    exact le_max_right _ _
  have hphiHi_ge : U_inf ≤ phiHi g b L_inf U_inf := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    have : min U₀ (phiHi g b L_inf U_inf) < U_inf :=
      min_lt_iff.mpr (Or.inr hlt)
    linarith [hU_fix]
  obtain ⟨hL_eq_yb, hU_eq_yb⟩ := mm_subsolution_eq_ybar hg hg1 hb hb1
    (lt_of_lt_of_le hL₀_gt_g hL0_le_inf) hL_inf_le_yb hyb_le_U_inf hphiLo_le hphiHi_ge
  -- Conclude `y_n → ybar` via metric epsilon-N squeeze
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [hL_eq_yb] at hL_lim
  rw [hU_eq_yb] at hU_lim
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hL_lim) ε hε
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hU_lim) ε hε
  let K := max K₁ K₂
  have hLK : ybar - ε < L_seq K := by
    have := hK₁ K (le_max_left _ _)
    rw [Real.dist_eq] at this
    exact (abs_lt.mp this).1 |> fun h => by linarith
  have hUK : U_seq K < ybar + ε := by
    have := hK₂ K (le_max_right _ _)
    rw [Real.dist_eq] at this
    exact (abs_lt.mp this).2 |> fun h => by linarith
  refine ⟨N₀ + 3 * K, fun n hn => ?_⟩
  obtain ⟨yn_lo, yn_hi⟩ := (hbounds_k K).2.2.2.2 n hn
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Four-Parameter Unnormalized Algebraic GAS Theorem:**
Whenever `0 < γ < δ`, `B > 0`, `D > 0`, and `γ / δ < m_exact(γ / δ, B / D)`,
`x̄ = (γ + δ) / (B + D)` is globally asymptotically stable. -/
theorem algebraic_gas_unnormalized {γ δ B D : ℝ}
    (hγ : 0 < γ) (hγδ : γ < δ) (hB : 0 < B) (hD : 0 < D)
    (hm_gt : γ / δ < mExact (γ / δ) (B / D)) :
    let xbar := (γ + δ) / (B + D)
    (∀ c : ℝ, 0 < c → (c = (γ * c + δ * c) / (B * c + D * c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ η > 0, ∀ x : ℕ → ℝ, IsPositiveOrigCase99Orbit γ δ B D x →
      |x 0 - xbar| < η → |x 1 - xbar| < η → |x 2 - xbar| < η → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, IsPositiveOrigCase99Orbit γ δ B D x → Tendsto x atTop (𝓝 xbar)) := by
  have hδ : 0 < δ := lt_trans hγ hγδ
  have hg : 0 < γ / δ := div_pos hγ hδ
  have hg1 : γ / δ < 1 := (div_lt_one hδ).mpr hγδ
  have hb : 0 < B / D := div_pos hB hD
  have hnorm := algebraic_gas_of_mExact_gt_g hg hg1 hb hm_gt
  exact (case99_unnormalized_gas_iff hγ hδ hB hD).mp hnorm

/-- Explicit sample points inside the open two-dimensional algebraic GAS domain `m_exact(g, b) > g`. -/
theorem algebraic_region_witnesses :
    (1 / 20 : ℝ) < mExact (1 / 20) (1 / 10) ∧
    (1 / 10 : ℝ) < mExact (1 / 10) (3 / 10) ∧
    (1 / 5 : ℝ) < mExact (1 / 5) (2 / 5) ∧
    (1 / 4 : ℝ) < mExact (1 / 4) (2 / 5) ∧
    (3 / 10 : ℝ) < mExact (3 / 10) (1 / 2) := by
  unfold mExact rParam sStar thetaParam
  norm_num

end Case99Subcritical

