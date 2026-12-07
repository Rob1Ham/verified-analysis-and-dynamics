/-
# Two-Step Error Contraction Inside `[9/10, 2]` on the Segment `C = 2, α = 2 - β`
-/
import Case176GlobalAttractor.AbsorbingBox

namespace Case176GlobalAttractor

open Filter
open scoped Topology

/-- Eliminating the middle error retains the cancellation lost in a one-step estimate:
for `x n, x (n+1), x (n+2) ≥ 9/10` and `0 < β ≤ 2`, the two-step error contracts by `640/729`. -/
theorem two_step_contraction {x : ℕ → ℝ} (β : ℝ) (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hx : IsPositiveCase176Orbit (2 - β) β 2 x)
    (N : ℕ) (floor' : ∀ i ≥ N, (9 / 10 : ℝ) ≤ x i) (n : ℕ) (hn : N ≤ n) :
    |x (n + 4) - 1| ≤ (640 / 729 : ℝ) * max |x (n + 2) - 1| |x (n + 1) - 1| := by
  let D := 2 * x (n + 1) + x n
  let E := 2 * x (n + 2) + x (n + 1)
  let M := max |x (n + 2) - 1| |x (n + 1) - 1|
  have d : (27 / 10 : ℝ) ≤ D := by dsimp [D]; linarith [floor' n hn, floor' (n + 1) (by omega)]
  have e : (27 / 10 : ℝ) ≤ E := by
    dsimp [E]; linarith [floor' (n + 1) (by omega), floor' (n + 2) (by omega)]
  have dp : 0 < D := by linarith
  have ep : 0 < E := by linarith
  have eqn (j : ℕ) : (x (j + 3) - 1) * (2 * x (j + 1) + x j) =
      β * (x (j + 2) - 1) - 2 * (x (j + 1) - 1) := by
    have hd : 0 < 2 * x (j + 1) + x j := by linarith [hx.1 (j + 1), hx.1 j]
    have h := hx.2 j
    simp only [case176Step] at h
    nlinarith only [(eq_div_iff hd.ne').mp h]
  have eq₁ : (x (n + 3) - 1) * D = β * (x (n + 2) - 1) - 2 * (x (n + 1) - 1) := eqn n
  have eq₂ : (x (n + 4) - 1) * E = β * (x (n + 3) - 1) - 2 * (x (n + 2) - 1) := eqn (n + 1)
  have elim : (x (n + 4) - 1) * (D * E) =
      (β ^ 2 - 2 * D) * (x (n + 2) - 1) - 2 * β * (x (n + 1) - 1) := by
    linear_combination D * eq₂ + β * eq₁
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left ..)
  have coeff : 2 * D + 1 ≤ (640 / 729 : ℝ) * (D * E) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr e) dp.le, d]
  have hsign : β ^ 2 - 2 * D ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ2) (show 0 ≤ 2 + β by linarith)]
  have habs := congrArg abs elim
  rw [abs_mul, abs_of_pos (mul_pos dp ep)] at habs
  apply le_of_mul_le_mul_right _ (mul_pos dp ep)
  calc
    |x (n + 4) - 1| * (D * E) = _ := habs
    _ ≤ |(β ^ 2 - 2 * D) * (x (n + 2) - 1)| + |(2 * β) * (x (n + 1) - 1)| := abs_sub ..
    _ ≤ (2 * D + 1) * M := by
      rw [abs_mul, abs_mul, abs_of_nonpos hsign, abs_of_pos (by positivity : 0 < 2 * β)]
      have hu : |x (n + 2) - 1| ≤ M := le_max_left ..
      have hv : |x (n + 1) - 1| ≤ M := le_max_right ..
      nlinarith only [mul_le_mul_of_nonneg_left hu (neg_nonneg.mpr hsign),
        mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * β),
        mul_nonneg (sq_nonneg (β - 1)) hM]
    _ ≤ ((640 / 729) * M) * (D * E) := by
      nlinarith only [mul_le_mul_of_nonneg_right coeff hM]

theorem convergence_of_tail_box {x : ℕ → ℝ} (β : ℝ) (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (N : ℕ)
    (box : ∀ n ≥ N, (9 / 10 : ℝ) ≤ x n ∧ x n ≤ 2) :
    Tendsto x atTop (𝓝 1) := by
  let q : ℝ := 640 / 729
  have q0 : 0 ≤ q := by norm_num [q]
  have q1 : q < 1 := by norm_num [q]
  have bound (j : ℕ) : ∀ n ≥ (N + 1) + 3 * j, |x n - 1| ≤ q ^ j * 2 := by
    induction j with
    | zero =>
      intro n hn
      obtain ⟨lo, hi⟩ := box n (by omega)
      norm_num at lo hi ⊢
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | succ j ih =>
      intro n hn
      let m := n - 4
      have hn' : n = m + 4 := by dsimp [m]; omega
      have h := two_step_contraction β hβ hβ2 hx N (fun i hi => (box i hi).1) m (by omega)
      rw [hn']
      calc
        _ ≤ q * max |x (m + 2) - 1| |x (m + 1) - 1| := h
        _ ≤ q * (q ^ j * 2) := by
          apply mul_le_mul_of_nonneg_left _ q0
          exact max_le (ih _ (by omega)) (ih _ (by omega))
        _ = q ^ (j + 1) * 2 := by ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const (2 : ℝ)
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨j, hj⟩ := hlim ε hε
  refine ⟨(N + 1) + 3 * j, fun n hn => ?_⟩
  have h := hj j le_rfl
  have hsmall : q ^ j * 2 < ε := by simpa [Real.dist_eq, abs_of_nonneg q0] using h
  exact (bound j n hn).trans_lt hsmall

end Case176GlobalAttractor
