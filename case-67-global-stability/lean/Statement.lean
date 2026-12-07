import Case67GlobalStability.Basic
import Case67GlobalStability.Jury
import Case67GlobalStability.SchwarzianCriteria
import Case67GlobalStability.ThompsonContraction
import Case67GlobalStability.Companion66

/-!
# Headline Statements: Global Asymptotic Stability, Exact Jury Domain, and Cone/SAGE Certificates
  for Rational Difference Equations #67 and #66

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Indexing Convention
- For Equation #67 (`Camouzis & Ladas 2008, §5.67, pp. 225–226`), a sequence `x : ℕ → ℝ`
  satisfying `x (n + 3) = (p + x (n + 2)) / (A + x n)` matches the monograph's initial-value
  indexing `(x_{-2}, x_{-1}, x_0)` via `(x 0, x 1, x 2) = (x_{-2}, x_{-1}, x_0)`.
- For Companion Equation #66 (`Camouzis & Ladas 2008, §5.66, p. 225`; global attractivity across
  all positive parameters settled by O. Merino, *J. Difference Equ. Appl.* **17** (2011), no. 1,
  33–41, `doi:10.1080/10236190902932718`, alongside Y. S. Huang & P. M. Knopf, *J. Difference Equ.
  Appl.* **17** (2011), no. 1, 85–102, Theorem 2, pp. 87–88), a sequence `x : ℕ → ℝ` satisfying
  `x (n + 2) = (a + b * x (n + 1)) / (A + x n)` matches `(x_{-1}, x_0)` via `(x 0, x 1) = (x_{-1}, x_0)`.
-/

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace Case67Statements

/-- **Theorem 1.1 (Orbit Existence Without `r / 0 = 0`, Equilibrium `x̄`, Two-Step Substitution,
and Universal Compact Absorbing Box for Equation #67):**
For all `p > 0` and `A > 0`:
1. Every nonnegative initial triple `(x₀, x₁, x₂)` generates a unique sequence `x : ℕ → ℝ`
   satisfying the cleared-denominator recurrence `(A + x n) * x (n + 3) = p + x (n + 2)` with
   strictly positive denominators `0 < A + x n` at every step (no `r / 0 = 0` convention);
2. Any sequence with `x 0, x 1, x 2 ≥ 0` satisfying `(A + x n) * x (n + 3) = p + x (n + 2)` obeys
   `0 ≤ x n` for all `n`, `0 < x n` for all `n ≥ 3`, the two-step numerator substitution identity
   for `x (n + 5)`, and enters the compact absorbing box `[L_min, M_max]` (`x n ≤ M_max` for `n ≥ 5`
   and `L_min ≤ x n` for `n ≥ 8`, with `0 < L_min < x̄ < M_max`);
3. `x̄ = (1 - A + √((1 - A)² + 4 p)) / 2 > 0` is the unique nonnegative equilibrium. -/
theorem case67_orbit_existence_and_absorbing_box
    (p A : ℝ) (hp : 0 < p) (hA : 0 < A) :
    let xbar := (1 - A + Real.sqrt ((1 - A) ^ 2 + 4 * p)) / 2
    let M_max := p / A + p / A ^ 2 + max 1 (p / A) / A ^ 2
    let L_min := p / (A + M_max)
    (∀ x₀ x₁ x₂ : ℝ, 0 ≤ x₀ → 0 ≤ x₁ → 0 ≤ x₂ →
      ∃! x : ℕ → ℝ, x 0 = x₀ ∧ x 1 = x₁ ∧ x 2 = x₂ ∧
        ∀ n, 0 < A + x n ∧ (A + x n) * x (n + 3) = p + x (n + 2)) ∧
    (0 < L_min ∧ L_min < xbar ∧ xbar < M_max) ∧
    (∀ c : ℝ, 0 ≤ c → (c = (p + c) / (A + c) ↔ c = xbar)) ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, (A + x n) * x (n + 3) = p + x (n + 2)) →
      (∀ n, 0 ≤ x n) ∧ (∀ n ≥ 3, 0 < x n) ∧
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) ∧
      (∀ n, x (n + 5) =
        p / (A + x (n + 2)) +
        p / ((A + x (n + 2)) * (A + x (n + 1))) +
        (p + x (n + 2)) / ((A + x (n + 2)) * (A + x (n + 1)) * (A + x n))) ∧
      (∀ n ≥ 5, x n ≤ M_max) ∧ (∀ n ≥ 8, L_min ≤ x n)) := by
  intro xbar M_max L_min
  refine ⟨fun x₀ x₁ x₂ hx₀ hx₁ hx₂ =>
      Case67GlobalStability.existsUnique_case67_orbit hp hA hx₀ hx₁ hx₂,
    Case67GlobalStability.case67Eq_mem_open_absorbing_box hp hA,
    fun c hc => Case67GlobalStability.case67Eq_iff hp hA hc,
    fun x hx₀ hx₁ hx₂ hmul => ?_⟩
  obtain ⟨hnn, _, hdiv, hpos3⟩ :=
    Case67GlobalStability.case67_seq_nonneg_and_pos hp hA hx₀ hx₁ hx₂ hmul
  obtain ⟨hU, hL⟩ := Case67GlobalStability.case67_absorbing_box hp hA hnn hdiv
  exact ⟨hnn, hpos3, hdiv,
    Case67GlobalStability.case67_two_step_subst hA hnn hdiv, hU, hL⟩

/-- **Theorem 1.2 (Four-Parameter Unnormalized Scaling Equivalence for Equation #67):**
For all `α, β, A, D, ybar > 0`, letting `p' = α D / β²`, `A' = A / β`, and `xbar = (β / D) ybar`,
`ybar` is the unique nonnegative equilibrium, Lyapunov stable, and globally attracting for all
nonnegative solutions of `y_{n+3} = (p' + y_{n+2}) / (A' + y_n)` if and only if `xbar` has the
same three properties for `x_{n+3} = (α + β x_{n+2}) / (A + D x_n)`. -/
theorem case67_unnormalized_gas_iff
    (α β A D ybar : ℝ)
    (_hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D) (_hybar : 0 < ybar) :
    let p' := α * D / β ^ 2
    let A' := A / β
    let xbar := (β / D) * ybar
    ((∀ c : ℝ, 0 ≤ c → (c = (p' + c) / (A' + c) ↔ c = ybar)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ y : ℕ → ℝ, 0 ≤ y 0 → 0 ≤ y 1 → 0 ≤ y 2 →
        (∀ n, y (n + 3) = (p' + y (n + 2)) / (A' + y n)) →
        |y 0 - ybar| < η → |y 1 - ybar| < η → |y 2 - ybar| < η → ∀ n, |y n - ybar| < ε) ∧
      (∀ y : ℕ → ℝ, 0 ≤ y 0 → 0 ≤ y 1 → 0 ≤ y 2 →
        (∀ n, y (n + 3) = (p' + y (n + 2)) / (A' + y n)) →
        Tendsto y atTop (𝓝 ybar))) ↔
    ((∀ c : ℝ, 0 ≤ c → (c = (α + β * c) / (A + D * c) ↔ c = xbar)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
        (∀ n, x (n + 3) = (α + β * x (n + 2)) / (A + D * x n)) →
        |x 0 - xbar| < η → |x 1 - xbar| < η → |x 2 - xbar| < η → ∀ n, |x n - xbar| < ε) ∧
      (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
        (∀ n, x (n + 3) = (α + β * x (n + 2)) / (A + D * x n)) →
        Tendsto x atTop (𝓝 xbar))) := by
  intro p' A' xbar
  have hscale : 0 < D / β := div_pos hD hβ
  have hinv : 0 < β / D := div_pos hβ hD
  have hβne : β ≠ 0 := hβ.ne'
  have hDne : D ≠ 0 := hD.ne'
  have hrec_x_to_y : ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (α + β * x (n + 2)) / (A + D * x n)) →
      ∀ n, (D / β) * x (n + 3) = (p' + (D / β) * x (n + 2)) / (A' + (D / β) * x n) := by
    intro x hx0 hx1 hx2 hrec
    have hx_nn : ∀ n, 0 ≤ x n := by
      intro n; induction' n using Nat.strong_induction_on with n ih
      match n with
      | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2
      | m + 3 =>
        rw [hrec m]; have := ih m (by omega); have := ih (m + 2) (by omega); positivity
    intro n
    have hxn := hx_nn n
    have hd1 : A + D * x n ≠ 0 := (by positivity : 0 < A + D * x n).ne'
    have hd2 : A' + (D / β) * x n ≠ 0 := by
      dsimp [A']
      have : 0 < A / β + (D / β) * x n := by positivity
      exact this.ne'
    rw [hrec n]
    dsimp [p', A']
    field_simp [hβne, hDne, hd1, hd2]
  have hrec_y_to_x : ∀ y : ℕ → ℝ, 0 ≤ y 0 → 0 ≤ y 1 → 0 ≤ y 2 →
      (∀ n, y (n + 3) = (p' + y (n + 2)) / (A' + y n)) →
      ∀ n, (β / D) * y (n + 3) =
        (α + β * ((β / D) * y (n + 2))) / (A + D * ((β / D) * y n)) := by
    intro y hy0 hy1 hy2 hyrec
    have hy_nn : ∀ n, 0 ≤ y n := by
      intro n; induction' n using Nat.strong_induction_on with n ih
      match n with
      | 0 => exact hy0 | 1 => exact hy1 | 2 => exact hy2
      | m + 3 =>
        rw [hyrec m]; dsimp [p', A']
        have := ih m (by omega); have := ih (m + 2) (by omega); positivity
    intro n
    have hyn := hy_nn n
    have hd1 : A' + y n ≠ 0 := by
      dsimp [A']
      exact (by positivity : 0 < A / β + y n).ne'
    have hd2 : A + D * ((β / D) * y n) ≠ 0 := (by positivity : 0 < A + D * ((β / D) * y n)).ne'
    rw [hyrec n]
    dsimp [p', A']
    field_simp [hβne, hDne, hd1, hd2]
  constructor
  · rintro ⟨heq_y, hstab_y, hattr_y⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have hcy : 0 ≤ (D / β) * c := mul_nonneg hscale.le hc
      have hiff := heq_y ((D / β) * c) hcy
      have hstep : ((D / β) * c = (p' + (D / β) * c) / (A' + (D / β) * c)) ↔
          c = (α + β * c) / (A + D * c) := by
        have hd1 : A + D * c ≠ 0 := (by positivity : 0 < A + D * c).ne'
        have hd2 : A' + (D / β) * c ≠ 0 := by
          dsimp [A']; exact (by positivity : 0 < A / β + (D / β) * c).ne'
        constructor <;> intro h
        · have key : (D / β) * c = (D / β) * ((α + β * c) / (A + D * c)) := by
            rw [h]; dsimp [p', A']; field_simp [hβne, hDne, hd1, hd2]
          exact mul_left_cancel₀ hscale.ne' key
        · conv_lhs => rw [h]
          dsimp [p', A']; field_simp [hβne, hDne, hd1, hd2]
      have hval : (D / β) * c = ybar ↔ c = xbar := by
        dsimp [xbar]
        constructor <;> intro h
        · calc c = (β / D) * ((D / β) * c) := by field_simp [hβne, hDne]
            _ = (β / D) * ybar := by rw [h]
        · rw [h]; field_simp [hβne, hDne]
      exact hstep.symm.trans (hiff.trans hval)
    · intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := hstab_y ((D / β) * ε) (mul_pos hscale hε)
      refine ⟨(β / D) * η, mul_pos hinv hη_pos, fun x hx0 hx1 hx2 hrec d0 d1 d2 n => ?_⟩
      have hyrec := hrec_x_to_y x hx0 hx1 hx2 hrec
      have hdist : ∀ k, |x k - xbar| < (β / D) * η → |(D / β) * x k - ybar| < η := by
        intro k hk
        have hid : (D / β) * x k - ybar = (D / β) * (x k - xbar) := by
          dsimp [xbar]; field_simp [hβne, hDne]
        rw [hid, abs_mul, abs_of_pos hscale]
        have := mul_lt_mul_of_pos_left hk hscale
        have h1 : (D / β) * ((β / D) * η) = η := by field_simp [hβne, hDne]
        rwa [h1] at this
      have hout := hη (fun k => (D / β) * x k)
        (mul_nonneg hscale.le hx0) (mul_nonneg hscale.le hx1) (mul_nonneg hscale.le hx2)
        hyrec (hdist 0 d0) (hdist 1 d1) (hdist 2 d2) n
      have hid : (D / β) * x n - ybar = (D / β) * (x n - xbar) := by
        dsimp [xbar]; field_simp [hβne, hDne]
      rw [hid, abs_mul, abs_of_pos hscale] at hout
      exact lt_of_mul_lt_mul_left hout hscale.le
    · intro x hx0 hx1 hx2 hrec
      have hyrec := hrec_x_to_y x hx0 hx1 hx2 hrec
      have ht := (hattr_y (fun n => (D / β) * x n)
        (mul_nonneg hscale.le hx0) (mul_nonneg hscale.le hx1) (mul_nonneg hscale.le hx2)
        hyrec).const_mul (β / D)
      have hEq : (fun n => (β / D) * ((D / β) * x n)) = x := by
        ext n; field_simp [hβne, hDne]
      rwa [hEq] at ht
  · rintro ⟨heq_x, hstab_x, hattr_x⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have hcx : 0 ≤ (β / D) * c := mul_nonneg hinv.le hc
      have hiff := heq_x ((β / D) * c) hcx
      have hstep : ((β / D) * c = (α + β * ((β / D) * c)) / (A + D * ((β / D) * c))) ↔
          c = (p' + c) / (A' + c) := by
        have hd1 : A + D * ((β / D) * c) ≠ 0 := (by positivity : 0 < A + D * ((β / D) * c)).ne'
        have hd2 : A' + c ≠ 0 := by dsimp [A']; exact (by positivity : 0 < A / β + c).ne'
        constructor <;> intro h
        · have key : (β / D) * c = (β / D) * ((p' + c) / (A' + c)) := by
            rw [h]; dsimp [p', A']; field_simp [hβne, hDne, hd1, hd2]
          exact mul_left_cancel₀ hinv.ne' key
        · conv_lhs => rw [h]
          dsimp [p', A']; field_simp [hβne, hDne, hd1, hd2]
      have hval : (β / D) * c = xbar ↔ c = ybar :=
        ⟨fun h => mul_left_cancel₀ hinv.ne' h, fun h => by rw [h]⟩
      exact hstep.symm.trans (hiff.trans hval)
    · intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := hstab_x ((β / D) * ε) (mul_pos hinv hε)
      refine ⟨(D / β) * η, mul_pos hscale hη_pos, fun y hy0 hy1 hy2 hyrec d0 d1 d2 n => ?_⟩
      have hxrec := hrec_y_to_x y hy0 hy1 hy2 hyrec
      have hdist : ∀ k, |y k - ybar| < (D / β) * η → |(β / D) * y k - xbar| < η := by
        intro k hk
        have hid : (β / D) * y k - xbar = (β / D) * (y k - ybar) := by dsimp [xbar]; ring
        rw [hid, abs_mul, abs_of_pos hinv]
        have := mul_lt_mul_of_pos_left hk hinv
        have h1 : (β / D) * ((D / β) * η) = η := by field_simp [hβne, hDne]
        rwa [h1] at this
      have hout := hη (fun k => (β / D) * y k)
        (mul_nonneg hinv.le hy0) (mul_nonneg hinv.le hy1) (mul_nonneg hinv.le hy2)
        hxrec (hdist 0 d0) (hdist 1 d1) (hdist 2 d2) n
      have hid : (β / D) * y n - xbar = (β / D) * (y n - ybar) := by dsimp [xbar]; ring
      rw [hid, abs_mul, abs_of_pos hinv] at hout
      exact lt_of_mul_lt_mul_left hout hinv.le
    · intro y hy0 hy1 hy2 hyrec
      have hxrec := hrec_y_to_x y hy0 hy1 hy2 hyrec
      have ht := (hattr_x (fun n => (β / D) * y n)
        (mul_nonneg hinv.le hy0) (mul_nonneg hinv.le hy1) (mul_nonneg hinv.le hy2)
        hxrec).const_mul (D / β)
      have hEq : (fun n => (D / β) * ((β / D) * y n)) = y := by
        ext n; field_simp [hβne, hDne]
      have hval : (D / β) * xbar = ybar := by dsimp [xbar]; field_simp [hβne, hDne]
      rwa [hEq, hval] at ht

/-- **Theorem 1.3 (Global Asymptotic Stability of Equation #67 for All `A ≥ 1, p > 0`):**
For every `p > 0` and `A ≥ 1`, `x̄ = (1 - A + √((1 - A)² + 4 p)) / 2` is the unique nonnegative
equilibrium of `x_{n+3} = (p + x_{n+2}) / (A + x_n)`, is Lyapunov stable, and attracts every
nonnegative solution (`x 0, x 1, x 2 ≥ 0`). -/
theorem case67_gas_A_ge_one (p A : ℝ) (hp : 0 < p) (hA1 : 1 ≤ A) :
    let xbar := (1 - A + Real.sqrt ((1 - A) ^ 2 + 4 * p)) / 2
    (∀ c : ℝ, 0 ≤ c → (c = (p + c) / (A + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      Tendsto x atTop (𝓝 xbar)) := by
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  obtain ⟨hattr, hstab⟩ := Case67GlobalStability.case67_gas_of_one_le_A hp hA1
  exact ⟨fun c hc => Case67GlobalStability.case67Eq_iff hp hA hc, hstab, hattr⟩

/-- **Theorem 1.4 (Exact Jury Local Asymptotic Stability Domain & Neimark–Sacker Trichotomy):**
For all `p > 0, A > 0`, let `x̄ = (1 - A + √((1 - A)² + 4 p)) / 2`, `A_gold = (3 - √5) / 2`
(`with 1/3 < A_gold < 1/2`), `p_NS = A² (-A² + 3 A - 1) / (1 - 2 A)²`, and
`P(z) = z³ - (1 / (A + x̄)) z² + x̄ / (A + x̄)` over `ℂ`:
1. All roots of `P` in `ℂ` satisfy `‖z‖ < 1` iff `(1 - 2 A) x̄ < A²` iff
   `1 / 2 ≤ A ∨ (A_gold < A ∧ A < 1 / 2 ∧ p < p_NS)`;
2. `P` has a root in `ℂ` of modulus `1 < ‖z‖` iff `A² < (1 - 2 A) x̄` iff
   `A ≤ A_gold ∨ (A_gold < A ∧ A < 1 / 2 ∧ p_NS < p)`;
3. `A² = (1 - 2 A) x̄` iff `A_gold < A ∧ A < 1 / 2 ∧ p = p_NS`, in which case all roots satisfy
   `‖z‖ ≤ 1` and `P` has a nonreal root on the unit circle `‖z‖ = 1`. -/
theorem case67_exact_jury_stability_domain (p A : ℝ) (hp : 0 < p) (hA : 0 < A) :
    let xbar := (1 - A + Real.sqrt ((1 - A) ^ 2 + 4 * p)) / 2
    let A_gold := (3 - Real.sqrt 5) / 2
    let p_NS := A ^ 2 * (-A ^ 2 + 3 * A - 1) / (1 - 2 * A) ^ 2
    let P : ℂ → ℂ := fun z =>
      z ^ 3 - ((1 / (A + xbar) : ℝ) : ℂ) * z ^ 2 + ((xbar / (A + xbar) : ℝ) : ℂ)
    (1 / 3 < A_gold ∧ A_gold < 1 / 2) ∧
    ((∀ z : ℂ, P z = 0 → ‖z‖ < 1) ↔ (1 - 2 * A) * xbar < A ^ 2) ∧
    (((1 - 2 * A) * xbar < A ^ 2) ↔
      (1 / 2 ≤ A ∨ (A_gold < A ∧ A < 1 / 2 ∧ p < p_NS))) ∧
    ((∃ z : ℂ, P z = 0 ∧ 1 < ‖z‖) ↔ A ^ 2 < (1 - 2 * A) * xbar) ∧
    ((A ^ 2 < (1 - 2 * A) * xbar) ↔
      (A ≤ A_gold ∨ (A_gold < A ∧ A < 1 / 2 ∧ p_NS < p))) ∧
    ((A ^ 2 = (1 - 2 * A) * xbar) ↔
      (A_gold < A ∧ A < 1 / 2 ∧ p = p_NS)) ∧
    (A ^ 2 = (1 - 2 * A) * xbar →
      (∃ z : ℂ, P z = 0 ∧ z.im ≠ 0 ∧ ‖z‖ = 1) ∧ (∀ z : ℂ, P z = 0 → ‖z‖ ≤ 1)) := by
  intro xbar A_gold p_NS P
  have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lt73 : Real.sqrt 5 < 7 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨hc1, hc2, hc3⟩ := Case67GlobalStability.case67_charPoly_trichotomy hp hA
  obtain ⟨hp1, hp2, hp3⟩ := Case67GlobalStability.case67_jury_param_trichotomy hp hA
  refine ⟨⟨by dsimp [A_gold]; linarith, by dsimp [A_gold]; linarith⟩,
    hc1, hp1, hc2, hp2, hp3, hc3⟩

/-- **Proposition 1.5 (Explicit Counterexample & Empty Slope Set Refuting Jin–Li–Sun 2025, Theorem 6):**
1. At `(A, p) = (1/5, 1/2)` (`0 < A < p`), `x̄ = (4 + √66) / 10` and the linearized characteristic
   polynomial `P(z) = z³ - (1 / (1/5 + x̄)) z² + x̄ / (1/5 + x̄)` has a complex root `z ∈ ℂ` (`z.im ≠ 0`)
   with `1 < ‖z‖`, refuting Theorem 6 of Jin, Li, & Sun (*Mathematics* **13** (2025), Art. 1148, p. 12);
2. For their auxiliary map `F_{A, p}(x) = (A + x̄)² (p + x) / (A + x)³`, at every `(A, p)` with
   `0 < A ≤ 1` and `A < p`, `F_{A, p}(x̄) = x̄`, `HasDerivAt F_{A, p} ((1 - 3 x̄) / (A + x̄)) x̄`,
   and `deriv F_{A, p} x̄ < -1`; in particular,
   `{(A, p) : ℝ × ℝ | 0 < A ∧ A ≤ 1 ∧ A < p ∧ -1 ≤ deriv F_{A, p} x̄} = ∅`. -/
theorem case67_jin_li_sun_refutation :
    (let xbar0 := (1 - (1 / 5 : ℝ) + Real.sqrt ((1 - (1 / 5 : ℝ)) ^ 2 + 4 * (1 / 2 : ℝ))) / 2
     (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 1 / 2 ∧ xbar0 = (4 + Real.sqrt 66) / 10 ∧
     ∃ z : ℂ,
       z ^ 3 - ((1 / ((1 / 5 : ℝ) + xbar0) : ℝ) : ℂ) * z ^ 2 +
         ((xbar0 / ((1 / 5 : ℝ) + xbar0) : ℝ) : ℂ) = 0 ∧
       z.im ≠ 0 ∧ 1 < ‖z‖) ∧
    (∀ A p : ℝ, 0 < A → A ≤ 1 → A < p →
      let xbar := (1 - A + Real.sqrt ((1 - A) ^ 2 + 4 * p)) / 2
      let F : ℝ → ℝ := fun x => (A + xbar) ^ 2 * (p + x) / (A + x) ^ 3
      F xbar = xbar ∧ HasDerivAt F ((1 - 3 * xbar) / (A + xbar)) xbar ∧ deriv F xbar < -1) ∧
    ({q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ 1 ∧ q.1 < q.2 ∧
      (let xbar := (1 - q.1 + Real.sqrt ((1 - q.1) ^ 2 + 4 * q.2)) / 2;
       -1 ≤ deriv (fun x => (q.1 + xbar) ^ 2 * (q.2 + x) / (q.1 + x) ^ 3) xbar)} = ∅) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, z, hz, him, hnorm⟩ := Case67GlobalStability.jin_li_sun_2025_thm6_counterexample
    have hx0 : (1 - (1 / 5 : ℝ) + Real.sqrt ((1 - (1 / 5 : ℝ)) ^ 2 + 4 * (1 / 2 : ℝ))) / 2 =
        (4 + Real.sqrt 66) / 10 := by
      have hrad : (1 - (1 / 5 : ℝ)) ^ 2 + 4 * (1 / 2 : ℝ) = 66 / 25 := by norm_num
      have hs25 : Real.sqrt 25 = 5 := by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hrad, Real.sqrt_div (by norm_num), hs25]; ring
    exact ⟨h1, h2, hx0, z, hz, him, hnorm⟩
  · intro A p hA0 hA1 hAp
    exact Case67GlobalStability.jin_li_sun_aux_map_obstruction hA0 hA1 hAp
  · ext ⟨A, p⟩
    constructor
    · rintro ⟨hA0, hA1, hAp, hge⟩
      have hlt := (Case67GlobalStability.jin_li_sun_aux_map_obstruction hA0 hA1 hAp).2.2
      exact absurd hge (not_le_of_gt hlt)
    · rintro ⟨⟩

/-- **Theorem 1.6(a) (Exact Sum-of-Squares Schwarzian Identity & Single-Map Negative-Schwarzian GAS):**
Let `p > 0, A > 0` (in particular `0 < A < 1`) with `p ≥ A / (A² + A + 1)`, and set
`x̄ = (1 - A + √((1 - A)² + 4 p)) / 2`, `u_* = A + x̄`,
`φ(u) = A + (p u² + (p + 1) u + (p - A)) / u³`, and `Q(u) = p u² + 2 (p + 1) u + 3 (p - A)`:
1. For every `u ≥ A`, `Q(u) > 0`, `deriv φ u = -Q(u) / u⁴ < 0`, and the Schwarzian derivative
   `Sφ(u) = deriv^[3] φ u / deriv φ u - (3/2) (deriv^[2] φ u / deriv φ u)²` satisfies the exact
   sum-of-squares identity
   `2 u² Q(u)² Sφ(u) = -12 [((p + 1) u + 2 (p - A))² + p (A - p) u² + 2 (p - A)²] < 0`;
2. Whenever `p u_*² + 2 (p + 1) u_* + 3 (p - A) ≤ u_*⁴` (`deriv φ u_* ≥ -1`), `x̄` is the unique
   nonnegative equilibrium, is Lyapunov stable, and attracts every nonnegative solution. -/
theorem case67_schwarzian_sum_of_squares_and_gas
    (p A : ℝ) (hp : 0 < p) (hA : 0 < A) (hp_lo : A / (A ^ 2 + A + 1) ≤ p) :
    let xbar := (1 - A + Real.sqrt ((1 - A) ^ 2 + 4 * p)) / 2
    let ustar := A + xbar
    let φ : ℝ → ℝ := fun u => A + (p * u ^ 2 + (p + 1) * u + (p - A)) / u ^ 3
    let Q : ℝ → ℝ := fun u => p * u ^ 2 + 2 * (p + 1) * u + 3 * (p - A)
    let Sφ : ℝ → ℝ := fun u =>
      deriv (deriv (deriv φ)) u / deriv φ u - (3 / 2 : ℝ) * (deriv (deriv φ) u / deriv φ u) ^ 2
    (∀ u ≥ A, 0 < Q u ∧ deriv φ u = -Q u / u ^ 4 ∧
      2 * u ^ 2 * (Q u) ^ 2 * Sφ u =
        -12 * (((p + 1) * u + 2 * (p - A)) ^ 2 + p * (A - p) * u ^ 2 + 2 * (p - A) ^ 2) ∧
      Sφ u < 0) ∧
    (p * ustar ^ 2 + 2 * (p + 1) * ustar + 3 * (p - A) ≤ ustar ^ 4 →
      (∀ c : ℝ, 0 ≤ c → (c = (p + c) / (A + c) ↔ c = xbar)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
        (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
        |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
      (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
        (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
        Tendsto x atTop (𝓝 xbar))) := by
  intro xbar ustar φ Q Sφ
  refine ⟨fun u hu => ?_, fun hslope => ?_⟩
  · have hu_pos : 0 < u := lt_of_lt_of_le hA hu
    have hQ : 0 < Case67GlobalStability.case67Q p A u :=
      Case67GlobalStability.case67Q_pos hp hA hp_lo hu
    have hd1 := Case67GlobalStability.deriv_case67Phi_eq_on_ne_zero p A hu_pos.ne'
    have hid := Case67GlobalStability.case67_schwarzian_identity hu_pos hQ.ne'
    have hneg := Case67GlobalStability.case67_schwarzian_neg hp hA hp_lo hu
    exact ⟨hQ, hd1, hid, hneg⟩
  · obtain ⟨hattr, hstab⟩ := Case67GlobalStability.case67_schwarzian_gas hp hA hp_lo hslope
    exact ⟨fun c hc => Case67GlobalStability.case67Eq_iff hp hA hc, hstab, hattr⟩

/-- **Theorem 1.6(b) (Three-Piece Quadratic Global Asymptotic Stability Criterion):**
Let `0 < p ≤ A` (in particular `0 < p ≤ A < 1`), and set `c₂ = A² (p + 1)`,
`c₁ = A p (p + 1) + A² (p - A) - (p + 1)²`, `c₀ = A (p + 1)²`. Whenever
`c₁² - 4 c₂ c₀ ≤ 0 ∨ -c₁ ≤ 2 c₂ A ∨ c₂ A² + c₁ A + c₀ ≤ 0`, the equilibrium
`x̄ = (1 - A + √((1 - A)² + 4 p)) / 2` is the unique nonnegative equilibrium, is Lyapunov stable,
and attracts every nonnegative solution. -/
theorem case67_three_piece_quadratic_gas
    (p A : ℝ) (hp : 0 < p) (hA : 0 < A) (hpA : p ≤ A)
    (hcond :
      let c₂ := A ^ 2 * (p + 1)
      let c₁ := A * p * (p + 1) + A ^ 2 * (p - A) - (p + 1) ^ 2
      let c₀ := A * (p + 1) ^ 2
      c₁ ^ 2 - 4 * c₂ * c₀ ≤ 0 ∨ -c₁ ≤ 2 * c₂ * A ∨ c₂ * A ^ 2 + c₁ * A + c₀ ≤ 0) :
    let xbar := (1 - A + Real.sqrt ((1 - A) ^ 2 + 4 * p)) / 2
    (∀ c : ℝ, 0 ≤ c → (c = (p + c) / (A + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      Tendsto x atTop (𝓝 xbar)) := by
  obtain ⟨hattr, hstab⟩ := Case67GlobalStability.case67_threePiece_quadratic_gas hp hA hpA hcond
  exact ⟨fun c hc => Case67GlobalStability.case67Eq_iff hp hA hc, hstab, hattr⟩

/-- **Theorem 1.7 (Eventual Convex Log-Box Contraction Principle on `(0, ∞)³`):**
For any `C¹` map `T : (0, ∞)³ → (0, ∞)³` with positive equilibrium `(x̄, x̄, x̄)` and
`0 < L < x̄ < U`, if every positive orbit eventually enters and remains in `[L, U]³` (**without**
requiring forward box invariance `T([L, U]³) ⊆ [L, U]³`) and `(T^[m])_log` satisfies
`sup_{u ∈ [ln L, ln U]³} max_i (∑_j |∂_j (T^[m])_log,i(u)| w_j) / w_i ≤ κ < 1`, then `(x̄, x̄, x̄)`
is globally attracting on `(0, ∞)³` at geometric rate `κ^{1/m}` and Lyapunov stable. -/
theorem case67_eventual_log_box_contraction_gas
    (T : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (xbar L U κ : ℝ) (m : ℕ) (w : Fin 3 → ℝ)
    (hL : 0 < L) (hLx : L < xbar) (hxU : xbar < U)
    (hm : 1 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hw : ∀ i, 0 < w i)
    (hpos : ∀ z, (∀ i, 0 < z i) → ∀ i, 0 < T z i)
    (hc1 : ContDiffOn ℝ 1 T {z | ∀ i, 0 < z i})
    (heq : T (fun _ => xbar) = fun _ => xbar)
    (habsorb : ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i : Fin 3, L ≤ (T^[n] z₀) i ∧ (T^[n] z₀) i ≤ U)
    (hjac : ∀ u : Fin 3 → ℝ, (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) → ∀ i : Fin 3,
      (∑ j : Fin 3,
        |(fderiv ℝ (fun y => Real.log ((T^[m] (fun k => Real.exp (y k))) i)) u)
          (Pi.single j 1)| * w j) / w i ≤ κ) :
    (∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      Tendsto (fun n => T^[n] z₀) atTop (𝓝 (fun _ => xbar)) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ i : Fin 3,
        |(T^[n] z₀) i - xbar| ≤ C₀ * (κ ^ ((1 : ℝ) / (m : ℝ))) ^ n) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      (∀ i, |z₀ i - xbar| < δ) → ∀ n : ℕ, ∀ i : Fin 3, |(T^[n] z₀) i - xbar| < ε) :=
  Case67GlobalStability.eventual_log_box_jacobian_gas
    hL hLx hxU hm hκ0 hκ1 hw hpos hc1 heq habsorb hjac

/-- **Theorem 1.8 (Certified `m = 8` Weighted Thompson Contraction & Unconditional GAS at
`(A, p) = (3/5, 3/5)` (`x̄ = 1`), Beyond Both Analytic Envelope Criteria):**
At `(A, p) = (3/5, 3/5)` in Equation #67 (`x_{n+3} = (3/5 + x_{n+2}) / (3/5 + x_n)`):
1. Both analytic criteria 1.6(a) (`(8/5)⁴ < (3/5)(8/5)² + 2(8/5)(8/5)`) and 1.6(b)
   (`c₁² - 4 c₂ c₀ > 0`, `2 c₂ A < -c₁`, and `c₂ A² + c₁ A + c₀ > 0`) fail strictly;
2. Every nonnegative solution eventually enters the tight rational box `[239/250, 261/250]`, on
   which `(T^[8])_log` satisfies `‖D(T^[8])_log(u)‖_{∞, (10, 8, 9)} ≤ 47/50 < 1`;
3. `1` is the unique nonnegative equilibrium, is Lyapunov stable, and attracts every nonnegative
   solution (`x 0, x 1, x 2 ≥ 0`) at asymptotic geometric rate `(47/50)^{1/8}`. -/
theorem case67_benchmark_3div5_thompson_gas :
    (let p : ℝ := 3 / 5
     let A : ℝ := 3 / 5
     let ustar : ℝ := A + 1
     let c₂ : ℝ := A ^ 2 * (p + 1)
     let c₁ : ℝ := A * p * (p + 1) + A ^ 2 * (p - A) - (p + 1) ^ 2
     let c₀ : ℝ := A * (p + 1) ^ 2
     ustar ^ 4 < p * ustar ^ 2 + 2 * (p + 1) * ustar + 3 * (p - A) ∧
     0 < c₁ ^ 2 - 4 * c₂ * c₀ ∧ 2 * c₂ * A < -c₁ ∧ 0 < c₂ * A ^ 2 + c₁ * A + c₀) ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = ((3 / 5 : ℝ) + x (n + 2)) / ((3 / 5 : ℝ) + x n)) →
      ∃ N', ∀ n ≥ N', (239 / 250 : ℝ) ≤ x n ∧ x n ≤ (261 / 250 : ℝ)) ∧
    (let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z => ![z 1, z 2, ((3 / 5 : ℝ) + z 2) / ((3 / 5 : ℝ) + z 0)]
     let w : Fin 3 → ℝ := ![10, 8, 9]
     ∀ u : Fin 3 → ℝ,
       (∀ i, Real.log (239 / 250 : ℝ) ≤ u i ∧ u i ≤ Real.log (261 / 250 : ℝ)) →
       ∀ i : Fin 3,
         (∑ j : Fin 3,
           |(fderiv ℝ (fun y => Real.log ((T^[8] (fun k => Real.exp (y k))) i)) u)
             (Pi.single j 1)| * w j) / w i ≤ (47 / 50 : ℝ)) ∧
    (∀ c : ℝ, 0 ≤ c → (c = ((3 / 5 : ℝ) + c) / ((3 / 5 : ℝ) + c) ↔ c = 1)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = ((3 / 5 : ℝ) + x (n + 2)) / ((3 / 5 : ℝ) + x n)) →
      |x 0 - 1| < δ → |x 1 - 1| < δ → |x 2 - 1| < δ → ∀ n, |x n - 1| < ε) ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = ((3 / 5 : ℝ) + x (n + 2)) / ((3 / 5 : ℝ) + x n)) →
      Tendsto x atTop (𝓝 1) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
        |x n - 1| ≤ C₀ * (((47 : ℝ) / 50) ^ ((1 : ℝ) / 8)) ^ n) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := Case67GlobalStability.case67_3div5_analytic_criteria_fail
  rw [Case67GlobalStability.case67Eq_3div5_val] at hf1
  obtain ⟨heq, hstab, hattr⟩ := Case67GlobalStability.case67_benchmark_3div5_gas
  have hjac := Case67GlobalStability.case67_log_jacobian_grid_sound
    (by norm_num : (0 : ℚ) < 3 / 5) (by norm_num : (0 : ℚ) < 3 / 5)
    (by norm_num : (0 : ℚ) < 239 / 250) (by norm_num : (239 / 250 : ℚ) ≤ 261 / 250)
    Case67GlobalStability.bm67_grid_ok
  refine ⟨⟨hf1, hf2, hf3, hf4⟩, ?_, ?_, heq, hstab, hattr⟩
  · intro x hx0 hx1 hx2 hrec
    have hx_nn : ∀ n, 0 ≤ x n := by
      intro n; induction' n using Nat.strong_induction_on with n ih
      match n with
      | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2
      | m + 3 =>
        rw [hrec m]; have := ih m (by omega); have := ih (m + 2) (by omega); positivity
    exact Case67GlobalStability.case67_3div5_tight_box hx_nn hrec
  · intro T w u hu i
    have hu' : ∀ r : Fin 3, Real.log ((239 / 250 : ℚ) : ℝ) ≤ u r ∧
        u r ≤ Real.log ((261 / 250 : ℚ) : ℝ) := by
      simpa using hu
    have hout := hjac u hu' i
    have hT : Case67GlobalStability.case67StateMap ((3 / 5 : ℚ) : ℝ) ((3 / 5 : ℚ) : ℝ) = T := by
      ext z r; fin_cases r <;> simp [Case67GlobalStability.case67StateMap, T]
    have hw : ∀ r : Fin 3, ((![10, 8, 9] : Fin 3 → ℤ) r : ℝ) = w r := by
      intro r; fin_cases r <;> simp [w]
    rw [hT] at hout
    simp only [hw] at hout
    exact le_trans hout (by norm_num)

/-- **Theorem 1.9 (Exact-Integer Level-0 SAGE / AM–GM Lyapunov Certificate & GAS on Companion #66
at `(a, b, A) = (29/5, 1/10, 1)`, Inside `a > 2 A (b + A)`):**
For Companion Equation #66 (`x_{n+2} = (a + b x_{n+1}) / (A + x_n)`, whose global attractivity for
all `a, b, A > 0` was proved by O. Merino, *J. Difference Equ. Appl.* **17** (2011), 33–41), at
`(a, b, A) = (29/5, 1/10, 1)` (`where 2 A (b + A) = 11/5 < 29/5 = a` and `x̄ = 2`):
1. For `φ(t) = t + t⁻¹ - 2` and `V(x, y) = φ(x / 2) + (5 / 4) φ(y / 2)`, clearing the positive
   denominator `u v (1/2 + u) (29/20 + v/20)` yields the exact integer SAGE decomposition
   `1600 u v (1/2 + u) (29/20 + v/20) (V(2u, 2v) - V(2v, (29/5 + (1/5) v)/(1 + 2u))) = P_AGE^(1)(u, v) + P_AGE^(2)(u, v)`
   with `0 ≤ P_AGE^(1)(u, v)` and `0 ≤ P_AGE^(2)(u, v)` on `(0, ∞)²`;
2. `2` is the unique nonnegative equilibrium, is Lyapunov stable, and attracts every nonnegative
   solution (`x 0, x 1 ≥ 0`). -/
theorem case66_sage_lyapunov_benchmark_gas :
    (2 * (1 : ℝ) * ((1 / 10 : ℝ) + 1) < (29 / 5 : ℝ)) ∧
    (let φ : ℝ → ℝ := fun t => t + t⁻¹ - 2
     let V : ℝ → ℝ := fun x => φ (x / 2)
     let P_AGE1 : ℝ → ℝ → ℝ := fun u v =>
       1060 * v + 40 * v ^ 2 + 290 * u + 80 * u * v ^ 2 + 5 * u * v ^ 3 +
         320 * u ^ 2 + 360 * u ^ 2 * v ^ 2 + 20 * u ^ 2 * v ^ 3 +
         120 * u ^ 3 * v + 80 * u ^ 3 * v ^ 2 - 2375 * u * v
     let P_AGE2 : ℝ → ℝ → ℝ := fun u v =>
       100 * v + 260 * u ^ 2 + 260 * u ^ 2 * v ^ 2 + 200 * u ^ 3 * v - 820 * u ^ 2 * v
     ∀ x y : ℝ, 0 < x → 0 < y →
       let u := x / 2
       let v := y / 2
       let z := ((29 / 5 : ℝ) + (1 / 10 : ℝ) * y) / (1 + x)
       1600 * (u * v * (1 / 2 + u) * (29 / 20 + (1 / 20) * v)) *
         ((V x + (5 / 4 : ℝ) * V y) - (V y + (5 / 4 : ℝ) * V z)) =
         P_AGE1 u v + P_AGE2 u v ∧
       0 ≤ P_AGE1 u v ∧ 0 ≤ P_AGE2 u v) ∧
    (∀ c : ℝ, 0 ≤ c → (c = ((29 / 5 : ℝ) + (1 / 10 : ℝ) * c) / (1 + c) ↔ c = 2)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = ((29 / 5 : ℝ) + (1 / 10 : ℝ) * x (n + 1)) / (1 + x n)) →
      |x 0 - 2| < δ → |x 1 - 2| < δ → ∀ n, |x n - 2| < ε) ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = ((29 / 5 : ℝ) + (1 / 10 : ℝ) * x (n + 1)) / (1 + x n)) →
      Tendsto x atTop (𝓝 2)) := by
  obtain ⟨heq, hstab, hattr⟩ := Case67GlobalStability.case66_sage_benchmark_gas
  refine ⟨by norm_num, ?_, heq, hstab, hattr⟩
  intro φ V P_AGE1 P_AGE2 x y hx hy u v z
  have hid := Case67GlobalStability.sage66_lyapunov_step_identity hx hy
  have hdec := Case67GlobalStability.sage66_decomp_identity u v
  have h1 := Case67GlobalStability.sage66AGE1_nonneg (half_pos hx) (half_pos hy)
  have h2 := Case67GlobalStability.sage66AGE2_nonneg (half_pos hx) (half_pos hy)
  refine ⟨?_, h1, h2⟩
  dsimp [V, φ, P_AGE1, P_AGE2, u, v, z]
  change 1600 * ((x / 2) * (y / 2) * (1 / 2 + x / 2) * (29 / 20 + 1 / 20 * (y / 2))) *
      ((Case67GlobalStability.klPhi (x / 2) + 5 / 4 * Case67GlobalStability.klPhi (y / 2)) -
        (Case67GlobalStability.klPhi (y / 2) +
          5 / 4 * Case67GlobalStability.klPhi (((29 / 5 + 1 / 10 * y) / (1 + x)) / 2))) =
    Case67GlobalStability.sage66AGE1 (x / 2) (y / 2) +
      Case67GlobalStability.sage66AGE2 (x / 2) (y / 2)
  linear_combination 1600 * hid + hdec

/-- **Proposition 1.10 (Newton-Polytope Necessary Condition `(r - q)² ≥ q` on Companion #66):**
For any `a, b, A > 0` with `x̄ = (b - A + √((b - A)² + 4 a)) / 2` and normalized parameters
`p = a / x̄²`, `q = b / x̄`, `r = A / x̄`, if `c₂ > 0` satisfies
`(u + u⁻¹ - 2) + c₂ (v + v⁻¹ - 2) ≥ (v + v⁻¹ - 2) + c₂ (w + w⁻¹ - 2)` (`w = (p + q v) / (r + u)`)
globally for all `u, v > 0`, then `q < r`, `r / (r - q) ≤ c₂`, `c₂ ≤ p`, and `q ≤ (r - q)²`. -/
theorem case66_newton_polytope_obstruction
    (a b A c₂ : ℝ) (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hc₂ : 0 < c₂) :
    let xbar := (b - A + Real.sqrt ((b - A) ^ 2 + 4 * a)) / 2
    let p := a / xbar ^ 2
    let q := b / xbar
    let r := A / xbar
    let φ : ℝ → ℝ := fun t => t + t⁻¹ - 2
    (∀ u v : ℝ, 0 < u → 0 < v →
      0 ≤ (φ u + c₂ * φ v) - (φ v + c₂ * φ ((p + q * v) / (r + u)))) →
    q < r ∧ r / (r - q) ≤ c₂ ∧ c₂ ≤ p ∧ q ≤ (r - q) ^ 2 :=
  Case67GlobalStability.case66_newton_polytope_necessary ha hb hA hc₂

/-- **Proposition 1.11 (Exact Log-Canonical Volume Contraction Determinants on #66 and #67):**
At every logarithmic state vector `u`, the logarithmic state maps of Equation #66 (`d = 2`,
`a, b, A > 0`) and Equation #67 (`d = 3`, `p, A > 0`) are differentiable and satisfy
`det (D T66_log(u)) = +e^{u_0} / (A + e^{u_0})`,
`det (D T67_log(u)) = -e^{u_0} / (A + e^{u_0})`, and
`|det (D T_log(u))| = e^{u_0} / (A + e^{u_0}) ∈ (0, 1)`. -/
theorem case66_and_case67_log_volume_determinants
    (a b p A : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hA : 0 < A)
    (u₂ : Fin 2 → ℝ) (u₃ : Fin 3 → ℝ) :
    let T66_log : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y =>
      ![y 1, Real.log ((a + b * Real.exp (y 1)) / (A + Real.exp (y 0)))]
    let T67_log : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y =>
      ![y 1, y 2, Real.log ((p + Real.exp (y 2)) / (A + Real.exp (y 0)))]
    let d₂ := Real.exp (u₂ 0) / (A + Real.exp (u₂ 0))
    let d₃ := Real.exp (u₃ 0) / (A + Real.exp (u₃ 0))
    (DifferentiableAt ℝ T66_log u₂ ∧
      LinearMap.det ((fderiv ℝ T66_log u₂).toLinearMap) = d₂ ∧
      |LinearMap.det ((fderiv ℝ T66_log u₂).toLinearMap)| = d₂ ∧
      0 < d₂ ∧ d₂ < 1) ∧
    (DifferentiableAt ℝ T67_log u₃ ∧
      LinearMap.det ((fderiv ℝ T67_log u₃).toLinearMap) = -d₃ ∧
      |LinearMap.det ((fderiv ℝ T67_log u₃).toLinearMap)| = d₃ ∧
      0 < d₃ ∧ d₃ < 1) :=
  ⟨Case67GlobalStability.case66_log_jacobian_det ha hb hA u₂,
   Case67GlobalStability.case67_log_jacobian_det hp hA u₃⟩

end Case67Statements
