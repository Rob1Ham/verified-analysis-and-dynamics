/-
Lyapunov stability of the equilibrium 1 for x_{n+3} = (2 - β + β x_{n+2} + x_n)/(2 x_{n+1} + x_n),
0 < β ≤ 2.  Together with global attractivity (`Entry.lean`) this is local asymptotic
stability.  The argument is the one-step and two-step error identities of `Results.lean`,
used locally instead of on a tail.
-/
import Case176GlobalAttractor.Entry

namespace Case176GlobalAttractor

variable {β : ℝ} {x : ℕ → ℝ}

theorem err_eq (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (n : ℕ) :
    (x (n + 3) - 1) * (2 * x (n + 1) + x n) = β * (x (n + 2) - 1) - 2 * (x (n + 1) - 1) := by
  have h := step_eq hx n
  linear_combination h

/-- One step: with `x n, x (n+1) ≥ 9/10`, `|x (n+3) - 1| ≤ (40/27) max |…|`. -/
theorem one_step_local (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 2) (n : ℕ) (h0 : 9 / 10 ≤ x n) (h1 : 9 / 10 ≤ x (n + 1)) {M : ℝ}
    (hM1 : |x (n + 1) - 1| ≤ M) (hM2 : |x (n + 2) - 1| ≤ M) :
    |x (n + 3) - 1| ≤ 40 / 27 * M := by
  have hD : 27 / 10 ≤ 2 * x (n + 1) + x n := by linarith
  have e := err_eq hx n
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM1
  have key : |x (n + 3) - 1| * (2 * x (n + 1) + x n) ≤ 4 * M := by
    rw [← abs_of_pos (by linarith : (0:ℝ) < 2 * x (n + 1) + x n), ← abs_mul, e]
    calc |β * (x (n + 2) - 1) - 2 * (x (n + 1) - 1)|
        ≤ |β * (x (n + 2) - 1)| + |2 * (x (n + 1) - 1)| := abs_sub _ _
      _ = β * |x (n + 2) - 1| + 2 * |x (n + 1) - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ 2 * M + 2 * M := by
          have := mul_le_mul hβ2 hM2 (abs_nonneg _) (by norm_num)
          linarith
      _ = 4 * M := by ring
  have ha := abs_nonneg (x (n + 3) - 1)
  have : |x (n + 3) - 1| * (27 / 10) ≤ 4 * M := by
    have := mul_le_mul_of_nonneg_left hD ha
    linarith
  linarith

/-- Two steps: with `x n, x (n+1), x (n+2) ≥ 9/10`, the error contracts by `640/729`. -/
theorem two_step_local (hx : IsPositiveCase176Orbit (2 - β) β 2 x) (hβ : 0 < β)
    (hβ2 : β ≤ 2) (n : ℕ) (h0 : 9 / 10 ≤ x n) (h1 : 9 / 10 ≤ x (n + 1))
    (h2 : 9 / 10 ≤ x (n + 2)) :
    |x (n + 4) - 1| ≤ (640 / 729 : ℝ) * max |x (n + 2) - 1| |x (n + 1) - 1| := by
  set D := 2 * x (n + 1) + x n
  set E := 2 * x (n + 2) + x (n + 1)
  set M := max |x (n + 2) - 1| |x (n + 1) - 1|
  have d : (27 / 10 : ℝ) ≤ D := by simp only [D]; linarith
  have e : (27 / 10 : ℝ) ≤ E := by simp only [E]; linarith
  have dp : 0 < D := by linarith
  have ep : 0 < E := by linarith
  have eq₁ : (x (n + 3) - 1) * D = β * (x (n + 2) - 1) - 2 * (x (n + 1) - 1) := err_eq hx n
  have eq₂ : (x (n + 4) - 1) * E = β * (x (n + 3) - 1) - 2 * (x (n + 2) - 1) := by
    have := err_eq hx (n + 1)
    simpa [show n + 1 + 3 = n + 4 by ring, show n + 1 + 1 = n + 2 by ring,
      show n + 1 + 2 = n + 3 by ring] using this
  have elim : (x (n + 4) - 1) * (D * E)
      = (β ^ 2 - 2 * D) * (x (n + 2) - 1) - 2 * β * (x (n + 1) - 1) := by
    linear_combination D * eq₂ + β * eq₁
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have coeff : 2 * D + 1 ≤ (640 / 729 : ℝ) * (D * E) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr e) dp.le, d]
  have hsign : β ^ 2 - 2 * D ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ2) (show 0 ≤ 2 + β by linarith)]
  have habs := congrArg abs elim
  rw [abs_mul, abs_of_pos (mul_pos dp ep)] at habs
  apply le_of_mul_le_mul_right _ (mul_pos dp ep)
  calc
    |x (n + 4) - 1| * (D * E) = _ := habs
    _ ≤ |(β ^ 2 - 2 * D) * (x (n + 2) - 1)| + |(2 * β) * (x (n + 1) - 1)| := abs_sub _ _
    _ ≤ (2 * D + 1) * M := by
      rw [abs_mul, abs_mul, abs_of_nonpos hsign, abs_of_pos (by positivity : 0 < 2 * β)]
      have hu : |x (n + 2) - 1| ≤ M := le_max_left _ _
      have hv : |x (n + 1) - 1| ≤ M := le_max_right _ _
      nlinarith only [mul_le_mul_of_nonneg_left hu (neg_nonneg.mpr hsign),
        mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * β), mul_nonneg (sq_nonneg (β - 1)) hM]
    _ ≤ ((640 / 729) * M) * (D * E) := by nlinarith only [mul_le_mul_of_nonneg_right coeff hM]

/-- Lyapunov stability of the equilibrium 1. -/
theorem stable (hβ : 0 < β) (hβ2 : β ≤ 2) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, IsPositiveCase176Orbit (2 - β) β 2 x →
      |x 0 - 1| < δ → |x 1 - 1| < δ → |x 2 - 1| < δ → ∀ n, |x n - 1| < ε := by
  intro ε hε
  refine ⟨min (1 / 15) (ε / 2), by positivity, ?_⟩
  intro x hx h0 h1 h2
  set M := max (max |x 0 - 1| |x 1 - 1|) |x 2 - 1| with hMdef
  have hMδ : M < min (1 / 15) (ε / 2) := max_lt (max_lt h0 h1) h2
  have hM15 : M < 1 / 15 := hMδ.trans_le (min_le_left _ _)
  have hMε : M < ε / 2 := hMδ.trans_le (min_le_right _ _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_right _ _)
  have b0 : |x 0 - 1| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have b1 : |x 1 - 1| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have b2 : |x 2 - 1| ≤ M := le_max_right _ _
  have floor_of : ∀ k, |x k - 1| ≤ 3 / 2 * M → 9 / 10 ≤ x k := by
    intro k hk
    have := (abs_le.mp hk).1
    linarith
  have claim : ∀ n, |x n - 1| ≤ 3 / 2 * M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => linarith
      | 1, _ => linarith
      | 2, _ => linarith
      | 3, _ =>
        have := one_step_local hx hβ.le hβ2 0 (floor_of 0 (by linarith))
          (floor_of 1 (by linarith)) b1 b2
        linarith
      | k + 4, ih =>
        have i0 := ih k (by omega)
        have i1 := ih (k + 1) (by omega)
        have i2 := ih (k + 2) (by omega)
        have := two_step_local hx hβ hβ2 k (floor_of k i0) (floor_of (k + 1) i1)
          (floor_of (k + 2) i2)
        have hmax : max |x (k + 2) - 1| |x (k + 1) - 1| ≤ 3 / 2 * M := max_le i2 i1
        have : |x (k + 4) - 1| ≤ (640 / 729 : ℝ) * (3 / 2 * M) :=
          this.trans (mul_le_mul_of_nonneg_left hmax (by norm_num))
        nlinarith
  intro n
  have := claim n
  linarith

end Case176GlobalAttractor
