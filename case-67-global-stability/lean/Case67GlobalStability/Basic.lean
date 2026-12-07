/-
# Equation #67: Orbit Existence, Scaling, Absorbing Box, and Envelope Stability Framework

This module develops the foundational theory for Equation #67 in the classification of
E. Camouzis and G. Ladas (*Dynamics of Third-Order Rational Difference Equations with Open
Problems and Conjectures*, Chapman & Hall/CRC, 2008, §5.67, pp. 225–226):
`x_{n+3} = (p + x_{n+2}) / (A + x_n)` (`p > 0`, `A > 0`), indexing `(x 0, x 1, x 2) = (x_{-2}, x_{-1}, x_0)`.

Main results in this file:
1. Junk-division-free existence, uniqueness, and strict eventual positivity (`∀ n ≥ 3, 0 < x n`)
   from arbitrary nonnegative initial conditions `x₀, x₁, x₂ ≥ 0` (`and ∀ n, 0 < x n` when `x₀, x₁, x₂ > 0`).
2. Unique nonnegative/positive equilibrium `x̄ = (1 - A + √((1 - A)² + 4 p)) / 2 > 0`.
3. Four-parameter unnormalized scaling equivalence `x_{n+3} = (α + β x_{n+2}) / (A + D x_n)`
   via `p' = α D / β²`, `A' = A / β`, and `x_n = (β / D) y_n`.
4. Two-step numerator substitution identity for `x (n + 5)` and explicit universal compact
   absorbing box `[p / (A + M_max), M_max]` (`x n ≤ M_max` for `n ≥ 5`, `p / (A + M_max) ≤ x n`
   for `n ≥ 8`, with `p / (A + M_max) < x̄ < M_max`).
5. Contracting invariant-interval meta-theorems (1-step for `x (n + 3)` and 2-step substituted
   for `x (n + 5)`, following Y. S. Huang & P. M. Knopf, *J. Difference Equ. Appl.* **17** (2011),
   no. 1, 85–102, Theorem 1, pp. 86–87) yielding both global attractivity and Lyapunov stability,
   together with classical global asymptotic stability for all `A > 1, p > 0`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic

noncomputable section

namespace Case67GlobalStability

open Filter Set
open scoped Topology

/-! ## 1. Junk-Division-Free Orbit Existence, Uniqueness, and Positivity -/

/-- Recursive orbit generator for `x (n + 3) = (p + x (n + 2)) / (A + x n)`. -/
def case67Orbit (p A x₀ x₁ x₂ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | n + 3 => (p + case67Orbit p A x₀ x₁ x₂ (n + 2)) / (A + case67Orbit p A x₀ x₁ x₂ n)

@[simp] theorem case67Orbit_zero (p A x₀ x₁ x₂ : ℝ) : case67Orbit p A x₀ x₁ x₂ 0 = x₀ := rfl
@[simp] theorem case67Orbit_one (p A x₀ x₁ x₂ : ℝ) : case67Orbit p A x₀ x₁ x₂ 1 = x₁ := rfl
@[simp] theorem case67Orbit_two (p A x₀ x₁ x₂ : ℝ) : case67Orbit p A x₀ x₁ x₂ 2 = x₂ := rfl
@[simp] theorem case67Orbit_step (p A x₀ x₁ x₂ : ℝ) (n : ℕ) :
    case67Orbit p A x₀ x₁ x₂ (n + 3) =
      (p + case67Orbit p A x₀ x₁ x₂ (n + 2)) / (A + case67Orbit p A x₀ x₁ x₂ n) := rfl

theorem case67Orbit_nonneg {p A x₀ x₁ x₂ : ℝ}
    (hp : 0 < p) (hA : 0 < A) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    ∀ n : ℕ, 0 ≤ case67Orbit p A x₀ x₁ x₂ n := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  match n with
  | 0 => exact hx₀
  | 1 => exact hx₁
  | 2 => exact hx₂
  | m + 3 =>
    rw [case67Orbit_step]
    have h0 : 0 ≤ case67Orbit p A x₀ x₁ x₂ m := ih m (by omega)
    have h2 : 0 ≤ case67Orbit p A x₀ x₁ x₂ (m + 2) := ih (m + 2) (by omega)
    positivity

theorem case67Orbit_pos_of_ge_three {p A x₀ x₁ x₂ : ℝ}
    (hp : 0 < p) (hA : 0 < A) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    ∀ n ≥ 3, 0 < case67Orbit p A x₀ x₁ x₂ n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  rw [case67Orbit_step]
  have h0 := case67Orbit_nonneg hp hA hx₀ hx₁ hx₂ m
  have h2 := case67Orbit_nonneg hp hA hx₀ hx₁ hx₂ (m + 2)
  positivity

theorem case67Orbit_pos_of_init_pos {p A x₀ x₁ x₂ : ℝ}
    (hp : 0 < p) (hA : 0 < A) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ∀ n : ℕ, 0 < case67Orbit p A x₀ x₁ x₂ n := by
  intro n
  match n with
  | 0 => exact hx₀
  | 1 => exact hx₁
  | 2 => exact hx₂
  | m + 3 => exact case67Orbit_pos_of_ge_three hp hA hx₀.le hx₁.le hx₂.le (m + 3) (by omega)

/-- Any sequence `x : ℕ → ℝ` with nonnegative initial values satisfying the cleared-denominator
recurrence `(A + x n) * x (n + 3) = p + x (n + 2)` (with no `r / 0 = 0` convention) has strictly
positive denominators at every step, is nonnegative everywhere, and is strictly positive for
`n ≥ 3`. -/
theorem case67_seq_nonneg_and_pos {p A : ℝ} (hp : 0 < p) (hA : 0 < A)
    {x : ℕ → ℝ} (hx₀ : 0 ≤ x 0) (hx₁ : 0 ≤ x 1) (hx₂ : 0 ≤ x 2)
    (hrec : ∀ n, (A + x n) * x (n + 3) = p + x (n + 2)) :
    (∀ n, 0 ≤ x n) ∧ (∀ n, 0 < A + x n) ∧
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) ∧ (∀ n ≥ 3, 0 < x n) := by
  have hnn : ∀ n, 0 ≤ x n := by
    intro n
    induction' n using Nat.strong_induction_on with n ih
    match n with
    | 0 => exact hx₀
    | 1 => exact hx₁
    | 2 => exact hx₂
    | m + 3 =>
      have hm0 : 0 ≤ x m := ih m (by omega)
      have hm2 : 0 ≤ x (m + 2) := ih (m + 2) (by omega)
      have hden : 0 < A + x m := by linarith
      have hnum : 0 < p + x (m + 2) := by linarith
      have heq := hrec m
      nlinarith
  have hden : ∀ n, 0 < A + x n := fun n => by linarith [hnn n]
  have hdiv : ∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n) := fun n => by
    rw [eq_div_iff (hden n).ne', mul_comm]
    exact hrec n
  refine ⟨hnn, hden, hdiv, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  rw [hdiv m]
  have hm2 := hnn (m + 2)
  have hd := hden m
  positivity

/-- Unique existence of a junk-division-free nonnegative/positive orbit for Equation #67. -/
theorem existsUnique_case67_orbit {p A x₀ x₁ x₂ : ℝ}
    (hp : 0 < p) (hA : 0 < A) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    ∃! x : ℕ → ℝ,
      x 0 = x₀ ∧ x 1 = x₁ ∧ x 2 = x₂ ∧
      (∀ n, 0 < A + x n ∧ (A + x n) * x (n + 3) = p + x (n + 2)) := by
  refine ⟨case67Orbit p A x₀ x₁ x₂, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, fun n => ?_⟩
    have h0 := case67Orbit_nonneg hp hA hx₀ hx₁ hx₂ n
    have hden : 0 < A + case67Orbit p A x₀ x₁ x₂ n := by linarith
    refine ⟨hden, ?_⟩
    rw [case67Orbit_step, mul_div_cancel₀ _ hden.ne']
  · intro y ⟨hy0, hy1, hy2, hyrec⟩
    ext n
    induction' n using Nat.strong_induction_on with n ih
    match n with
    | 0 => exact hy0
    | 1 => exact hy1
    | 2 => exact hy2
    | m + 3 =>
      have im0 : y m = case67Orbit p A x₀ x₁ x₂ m := ih m (by omega)
      have im2 : y (m + 2) = case67Orbit p A x₀ x₁ x₂ (m + 2) := ih (m + 2) (by omega)
      obtain ⟨hden, hmul⟩ := hyrec m
      rw [case67Orbit_step, ← im0, ← im2, eq_div_iff hden.ne', mul_comm]
      exact hmul

/-! ## 2. Unique Positive Equilibrium -/

/-- Unique positive equilibrium `x̄ = (1 - A + √((1 - A)² + 4 p)) / 2` of Equation #67. -/
def case67Eq (p A : ℝ) : ℝ :=
  (1 - A + Real.sqrt ((1 - A) ^ 2 + 4 * p)) / 2

theorem case67Eq_rad_pos {p : ℝ} (hp : 0 < p) (A : ℝ) :
    0 < (1 - A) ^ 2 + 4 * p := by positivity

theorem case67Eq_gt_sub {p : ℝ} (hp : 0 < p) (A : ℝ) :
    1 - A < case67Eq p A ∧ 0 < case67Eq p A := by
  unfold case67Eq
  have hsq1 : (1 - A) ^ 2 < (1 - A) ^ 2 + 4 * p := by linarith
  have hsq2 : (A - 1) ^ 2 < (1 - A) ^ 2 + 4 * p := by
    have : (A - 1) ^ 2 = (1 - A) ^ 2 := by ring
    linarith
  have habs1 : |1 - A| < Real.sqrt ((1 - A) ^ 2 + 4 * p) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq1
  have h1 : A - 1 < Real.sqrt ((1 - A) ^ 2 + 4 * p) :=
    (le_abs_self (A - 1)).trans_lt (by simpa [abs_sub_comm] using habs1)
  have h2 : 1 - A < Real.sqrt ((1 - A) ^ 2 + 4 * p) := (le_abs_self (1 - A)).trans_lt habs1
  constructor <;> linarith

theorem case67Eq_pos {p : ℝ} (hp : 0 < p) (A : ℝ) : 0 < case67Eq p A :=
  (case67Eq_gt_sub hp A).2

theorem case67Eq_quad {p : ℝ} (hp : 0 < p) (A : ℝ) :
    (case67Eq p A) ^ 2 + (A - 1) * case67Eq p A - p = 0 := by
  unfold case67Eq
  set S := Real.sqrt ((1 - A) ^ 2 + 4 * p)
  have hS : S ^ 2 = (1 - A) ^ 2 + 4 * p := Real.sq_sqrt (case67Eq_rad_pos hp A).le
  linear_combination (1 / 4 : ℝ) * hS

theorem case67Eq_fixed {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    (p + case67Eq p A) / (A + case67Eq p A) = case67Eq p A := by
  have hx : 0 < case67Eq p A := case67Eq_pos hp A
  have hden : A + case67Eq p A ≠ 0 := by positivity
  rw [div_eq_iff hden]
  linear_combination -(case67Eq_quad hp A)

theorem case67Eq_iff {p A : ℝ} (hp : 0 < p) (hA : 0 < A) {c : ℝ} (hc : 0 ≤ c) :
    c = (p + c) / (A + c) ↔ c = case67Eq p A := by
  have hden : 0 < A + c := by linarith
  constructor
  · intro h
    rw [eq_div_iff hden.ne'] at h
    have hq := case67Eq_quad hp A
    have hxpos := case67Eq_pos hp A
    have hfac : (c - case67Eq p A) * (c + case67Eq p A + A - 1) = 0 := by
      linear_combination h - hq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · -- Note `(case67Eq p A) + A - 1 > 0` by `case67Eq_gt_sub`!
      have hgt := (case67Eq_gt_sub hp A).1
      linarith
  · rintro rfl
    exact (case67Eq_fixed hp hA).symm

/-! ## 3. Unnormalized Four-Parameter Scaling (`α, β, A, D > 0`) -/

/-- Bijection between positive solutions of `x_{n+3} = (α + β x_{n+2}) / (A + D x_n)` and
normalized solutions `y_n = (D / β) x_n` of `y_{n+3} = (p' + y_{n+2}) / (A' + y_n)` with
`p' = α D / β²` and `A' = A / β`. -/
theorem case67_unnormalized_orbit_iff
    {α β A D : ℝ} (_hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D) (x : ℕ → ℝ) :
    let p' := α * D / β ^ 2
    let A' := A / β
    ((∀ n, 0 < x n) ∧ ∀ n, x (n + 3) = (α + β * x (n + 2)) / (A + D * x n)) ↔
    ((∀ n, 0 < (D / β) * x n) ∧
      ∀ n, (D / β) * x (n + 3) =
        (p' + (D / β) * x (n + 2)) / (A' + (D / β) * x n)) := by
  intro p' A'
  have hscale : 0 < D / β := div_pos hD hβ
  have hinv : 0 < β / D := div_pos hβ hD
  have hβne : β ≠ 0 := hβ.ne'
  have hDne : D ≠ 0 := hD.ne'
  constructor
  · rintro ⟨hpos, hrec⟩
    refine ⟨fun n => mul_pos hscale (hpos n), fun n => ?_⟩
    have hx0 := hpos n
    have hd1 : A + D * x n ≠ 0 := by positivity
    have hd2 : A' + (D / β) * x n ≠ 0 := by dsimp [A']; positivity
    rw [hrec n]
    dsimp [p', A']
    field_simp [hβne, hDne, hd1, hd2]
  · rintro ⟨hypos, hyrec⟩
    have hxpos : ∀ n, 0 < x n := fun n => by
      have := mul_pos hinv (hypos n)
      have heq : (β / D) * ((D / β) * x n) = x n := by field_simp [hβne, hDne]
      rwa [heq] at this
    refine ⟨hxpos, fun n => ?_⟩
    have hx0 := hxpos n
    have hd1 : A + D * x n ≠ 0 := by positivity
    have hd2 : A' + (D / β) * x n ≠ 0 := by dsimp [A']; positivity
    have hstep := hyrec n
    have key : (D / β) * x (n + 3) = (D / β) * ((α + β * x (n + 2)) / (A + D * x n)) := by
      rw [hstep]
      dsimp [p', A']
      field_simp [hβne, hDne, hd1, hd2]
    exact mul_left_cancel₀ hscale.ne' key

/-! ## 4. Two-Step Numerator Substitution & Universal Compact Absorbing Box -/

/-- Explicit upper ceiling `M_max = p / A + p / A² + max(1, p / A) / A²` for Equation #67. -/
def case67Mmax (p A : ℝ) : ℝ :=
  p / A + p / A ^ 2 + max 1 (p / A) / A ^ 2

/-- Explicit positive floor `L_min = p / (A + M_max)` for Equation #67. -/
def case67Lmin (p A : ℝ) : ℝ :=
  p / (A + case67Mmax p A)

/-- Two-step numerator substitution identity for Equation #67 (`Camouzis–Ladas #67`). -/
theorem case67_two_step_subst {p A : ℝ} (hA : 0 < A) {x : ℕ → ℝ}
    (hx_nn : ∀ n, 0 ≤ x n)
    (hrec : ∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) (n : ℕ) :
    x (n + 5) =
      p / (A + x (n + 2)) +
      p / ((A + x (n + 2)) * (A + x (n + 1))) +
      (p + x (n + 2)) / ((A + x (n + 2)) * (A + x (n + 1)) * (A + x n)) := by
  have hd0 : A + x n ≠ 0 := by linarith [hx_nn n]
  have hd1 : A + x (n + 1) ≠ 0 := by linarith [hx_nn (n + 1)]
  have hd2 : A + x (n + 2) ≠ 0 := by linarith [hx_nn (n + 2)]
  have h5 : x (n + 5) = (p + x (n + 4)) / (A + x (n + 2)) := hrec (n + 2)
  have h4 : x (n + 4) = (p + x (n + 3)) / (A + x (n + 1)) := hrec (n + 1)
  have h3 : x (n + 3) = (p + x (n + 2)) / (A + x n) := hrec n
  rw [h5, h4, h3]
  field_simp [hd0, hd1, hd2]
  ring

theorem frac_le_max_one_div {p A u : ℝ} (_hp : 0 < p) (hA : 0 < A) (hu : 0 ≤ u) :
    (p + u) / (A + u) ≤ max 1 (p / A) := by
  have hden : 0 < A + u := by linarith
  rw [div_le_iff₀ hden]
  have h1 : 1 ≤ max 1 (p / A) := le_max_left _ _
  have h2 : p / A ≤ max 1 (p / A) := le_max_right _ _
  have hpA : p ≤ max 1 (p / A) * A := (div_le_iff₀ hA).mp h2
  have hu1 : u ≤ max 1 (p / A) * u := by nlinarith
  linarith

/-- Universal compact absorbing box `[case67Lmin p A, case67Mmax p A]` for all nonnegative
solutions of Equation #67: `x n ≤ M_max` for all `n ≥ 5`, and `p / (A + M_max) ≤ x n` for
all `n ≥ 8`. -/
theorem case67_absorbing_box {p A : ℝ} (hp : 0 < p) (hA : 0 < A) {x : ℕ → ℝ}
    (hx_nn : ∀ n, 0 ≤ x n)
    (hrec : ∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) :
    (∀ n ≥ 5, x n ≤ case67Mmax p A) ∧
    (∀ n ≥ 8, case67Lmin p A ≤ x n) := by
  have hupper : ∀ n ≥ 5, x n ≤ case67Mmax p A := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, (Nat.sub_add_cancel hn).symm⟩
    rw [case67_two_step_subst hA hx_nn hrec m]
    have hm0 := hx_nn m
    have hm1 := hx_nn (m + 1)
    have hm2 := hx_nn (m + 2)
    have hd0 : A ≤ A + x m := by linarith
    have hd1 : A ≤ A + x (m + 1) := by linarith
    have hd2 : A ≤ A + x (m + 2) := by linarith
    have hprod12 : A ^ 2 ≤ (A + x (m + 2)) * (A + x (m + 1)) := by nlinarith
    have hprod01 : A ^ 2 ≤ (A + x (m + 1)) * (A + x m) := by nlinarith
    have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
    have t1 : p / (A + x (m + 2)) ≤ p / A := div_le_div_of_nonneg_left hp.le hA hd2
    have t2 : p / ((A + x (m + 2)) * (A + x (m + 1))) ≤ p / A ^ 2 :=
      div_le_div_of_nonneg_left hp.le hA2 hprod12
    have hrewrite : (p + x (m + 2)) / ((A + x (m + 2)) * (A + x (m + 1)) * (A + x m)) =
        ((p + x (m + 2)) / (A + x (m + 2))) / ((A + x (m + 1)) * (A + x m)) := by
      rw [div_div]
      congr 1; ring
    have hfrac := frac_le_max_one_div hp hA hm2
    have hmax_pos : 0 ≤ max 1 (p / A) := le_trans zero_le_one (le_max_left _ _)
    have t3 : (p + x (m + 2)) / ((A + x (m + 2)) * (A + x (m + 1)) * (A + x m)) ≤
        max 1 (p / A) / A ^ 2 := by
      rw [hrewrite]
      calc
        ((p + x (m + 2)) / (A + x (m + 2))) / ((A + x (m + 1)) * (A + x m))
          ≤ max 1 (p / A) / ((A + x (m + 1)) * (A + x m)) :=
            div_le_div_of_nonneg_right hfrac (by positivity)
        _ ≤ max 1 (p / A) / A ^ 2 :=
            div_le_div_of_nonneg_left hmax_pos hA2 hprod01
    unfold case67Mmax
    linarith
  refine ⟨hupper, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, (Nat.sub_add_cancel hn).symm⟩
  have hstep : x (m + 8) = (p + x (m + 7)) / (A + x (m + 5)) := hrec (m + 5)
  rw [hstep]
  have hm5_le : x (m + 5) ≤ case67Mmax p A := hupper (m + 5) (by omega)
  have hm5_nn : 0 ≤ x (m + 5) := hx_nn (m + 5)
  have hm7_nn : 0 ≤ x (m + 7) := hx_nn (m + 7)
  unfold case67Lmin
  calc
    p / (A + case67Mmax p A) ≤ p / (A + x (m + 5)) :=
      div_le_div_of_nonneg_left hp.le (by linarith) (by linarith)
    _ ≤ (p + x (m + 7)) / (A + x (m + 5)) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Strict interiority of the equilibrium inside `[case67Lmin p A, case67Mmax p A]`. -/
theorem case67Eq_mem_open_absorbing_box {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    0 < case67Lmin p A ∧ case67Lmin p A < case67Eq p A ∧ case67Eq p A < case67Mmax p A := by
  have hx : 0 < case67Eq p A := case67Eq_pos hp A
  have hM_pos : 0 < case67Mmax p A := by
    unfold case67Mmax
    have : 0 ≤ max 1 (p / A) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hL_pos : 0 < case67Lmin p A := by unfold case67Lmin; positivity
  -- Constant orbit `c n := case67Eq p A`
  let c : ℕ → ℝ := fun _ => case67Eq p A
  have hc_rec : ∀ n, c (n + 3) = (p + c (n + 2)) / (A + c n) := fun _ =>
    (case67Eq_fixed hp hA).symm
  have hsubst := case67_two_step_subst hA (fun _ => hx.le) hc_rec 0
  have hd : A < A + case67Eq p A := by linarith
  have t1 : p / (A + case67Eq p A) < p / A := div_lt_div_of_pos_left hp hA hd
  have t2 : p / ((A + case67Eq p A) * (A + case67Eq p A)) < p / A ^ 2 := by
    refine div_lt_div_of_pos_left hp (sq_pos_of_pos hA) ?_
    nlinarith
  have hfrac := frac_le_max_one_div hp hA hx.le
  have hmax_pos : 0 < max 1 (p / A) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have t3 : (p + case67Eq p A) / ((A + case67Eq p A) * (A + case67Eq p A) * (A + case67Eq p A)) <
      max 1 (p / A) / A ^ 2 := by
    have hrew : (p + case67Eq p A) /
        ((A + case67Eq p A) * (A + case67Eq p A) * (A + case67Eq p A)) =
        ((p + case67Eq p A) / (A + case67Eq p A)) /
          ((A + case67Eq p A) * (A + case67Eq p A)) := by
      rw [div_div]; congr 1; ring
    rw [hrew]
    calc
      ((p + case67Eq p A) / (A + case67Eq p A)) / ((A + case67Eq p A) * (A + case67Eq p A))
        ≤ max 1 (p / A) / ((A + case67Eq p A) * (A + case67Eq p A)) :=
          div_le_div_of_nonneg_right hfrac (by positivity)
      _ < max 1 (p / A) / A ^ 2 :=
          div_lt_div_of_pos_left hmax_pos (sq_pos_of_pos hA) (by nlinarith)
  have hx_lt_M : case67Eq p A < case67Mmax p A := by
    unfold case67Mmax
    linarith
  have hL_lt_x : case67Lmin p A < case67Eq p A := by
    unfold case67Lmin
    calc
      p / (A + case67Mmax p A) < p / (A + case67Eq p A) :=
        div_lt_div_of_pos_left hp (by positivity) (by linarith)
      _ < (p + case67Eq p A) / (A + case67Eq p A) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      _ = case67Eq p A := case67Eq_fixed hp hA
  exact ⟨hL_pos, hL_lt_x, hx_lt_M⟩

/-! ## 5. Contracting Invariant-Interval Envelope Principle & `A > 1` GAS -/

/-- Coupled lower/upper envelope iteration `(L_j, U_j)` starting from `(a, b)`. -/
def envelopeSeq (gL gU : ℝ → ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | j + 1 =>
      let q := envelopeSeq gL gU a b j
      (gL q.1 q.2, gU q.1 q.2)

/-- Inductive invariance of `[L, U]` for an order-`k` recurrence `x (n + k) = G (...)` once `k`
consecutive states enter `[L, U]`. -/
theorem invariant_interval_tail {k : ℕ} (_hk : 0 < k)
    (G : (Fin k → ℝ) → ℝ) {L U : ℝ}
    (hInv : ∀ v : Fin k → ℝ, (∀ i, L ≤ v i ∧ v i ≤ U) → L ≤ G v ∧ G v ≤ U)
    {x : ℕ → ℝ} (hSol : ∀ n, x (n + k) = G (fun i => x (n + i.val)))
    {N₀ : ℕ} (hInit : ∀ i : Fin k, L ≤ x (N₀ + i.val) ∧ x (N₀ + i.val) ≤ U) :
    ∀ n ≥ N₀, L ≤ x n ∧ x n ≤ U := by
  suffices h0 : ∀ m : ℕ, L ≤ x (N₀ + m) ∧ x (N₀ + m) ≤ U by
    intro n hn
    simpa [Nat.add_sub_of_le hn] using h0 (n - N₀)
  intro m
  induction' m using Nat.strong_induction_on with m ih
  by_cases hm : m < k
  · exact hInit ⟨m, hm⟩
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + k := ⟨m - k, (Nat.sub_add_cancel (Nat.le_of_not_lt hm)).symm⟩
    have hidx : N₀ + (r + k) = (N₀ + r) + k := by omega
    rw [hidx, hSol (N₀ + r)]
    apply hInv
    intro i
    have hidx2 : (N₀ + r) + i.val = N₀ + (r + i.val) := by omega
    rw [hidx2]
    exact ih (r + i.val) (Nat.add_lt_add_left i.isLt r)

/-- **Contracting Invariant-Interval Meta-Theorem (`Huang & Knopf 2011, Theorem 1`):**
Given an order-`k` substituted representation of Equation #67 on `[0, B]` (`0 < x̄ < B`) with
continuous envelopes `gL, gU` that map `[0, B]` into itself, preserve strict interiority
`gL m M < x̄ < gU m M` whenever `0 ≤ m < x̄ < M ≤ B`, and admit no distinct fixed pair `m < M`
in `[0, B]`, `x̄` attracts every nonnegative solution of Equation #67 and is Lyapunov stable. -/
theorem case67_envelope_gas {p A B : ℝ} (hp : 0 < p) (hA : 0 < A)
    {k : ℕ} (hk : 3 ≤ k)
    (G : (Fin k → ℝ) → ℝ) (gL gU : ℝ → ℝ → ℝ)
    (hxB : case67Eq p A < B) (hMmaxB : case67Mmax p A ≤ B)
    (hSolG : ∀ x : ℕ → ℝ, (∀ n, 0 ≤ x n) →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      ∀ n, x (n + k) = G (fun i => x (n + i.val)))
    (hBoundG : ∀ m M : ℝ, 0 ≤ m → m ≤ M → M ≤ B →
      ∀ v : Fin k → ℝ, (∀ i, m ≤ v i ∧ v i ≤ M) → gL m M ≤ G v ∧ G v ≤ gU m M)
    (hBaseL : 0 ≤ gL 0 B) (hBaseU : gU 0 B ≤ B)
    (hMonoL : ∀ m₁ m₂ M₁ M₂ : ℝ, 0 ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ M₂ → M₂ ≤ M₁ → M₁ ≤ B →
      gL m₁ M₁ ≤ gL m₂ M₂)
    (hMonoU : ∀ m₁ m₂ M₁ M₂ : ℝ, 0 ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ M₂ → M₂ ≤ M₁ → M₁ ≤ B →
      gU m₂ M₂ ≤ gU m₁ M₁)
    (hStrict : ∀ m M : ℝ, 0 ≤ m → m < case67Eq p A → case67Eq p A < M → M ≤ B →
      gL m M < case67Eq p A ∧ case67Eq p A < gU m M)
    (hContL : ContinuousOn (fun q : ℝ × ℝ => gL q.1 q.2) (Icc 0 B ×ˢ Icc 0 B))
    (hContU : ContinuousOn (fun q : ℝ × ℝ => gU q.1 q.2) (Icc 0 B ×ˢ Icc 0 B))
    (hUnique : ∀ m M : ℝ, 0 ≤ m → m ≤ M → M ≤ B → gL m M = m → gU m M = M → m = M) :
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      Tendsto x atTop (𝓝 (case67Eq p A))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      |x 0 - case67Eq p A| < δ → |x 1 - case67Eq p A| < δ → |x 2 - case67Eq p A| < δ →
      ∀ n, |x n - case67Eq p A| < ε) := by
  set xbar := case67Eq p A
  have hxbar_pos : 0 < xbar := case67Eq_pos hp A
  have h0B : (0 : ℝ) ≤ B := le_trans hxbar_pos.le hxB.le
  let Lseq : ℕ → ℝ := fun j => (envelopeSeq gL gU 0 B j).1
  let Useq : ℕ → ℝ := fun j => (envelopeSeq gL gU 0 B j).2
  have hStep : ∀ j : ℕ, 0 ≤ Lseq j ∧ Lseq j ≤ Lseq (j + 1) ∧
      Lseq (j + 1) < xbar ∧ xbar < Useq (j + 1) ∧
      Useq (j + 1) ≤ Useq j ∧ Useq j ≤ B := by
    intro j
    induction' j with j ih
    · have hs := hStrict 0 B le_rfl hxbar_pos hxB le_rfl
      exact ⟨le_rfl, hBaseL, hs.1, hs.2, hBaseU, le_rfl⟩
    · rcases ih with ⟨h0L, hLL, hLx, hxU, hUU, hUB⟩
      have h0L1 : 0 ≤ Lseq (j + 1) := le_trans h0L hLL
      have hU1B : Useq (j + 1) ≤ B := le_trans hUU hUB
      have hLU1 : Lseq (j + 1) ≤ Useq (j + 1) := (lt_trans hLx hxU).le
      have hs := hStrict (Lseq (j + 1)) (Useq (j + 1)) h0L1 hLx hxU hU1B
      refine ⟨h0L1, ?_, hs.1, hs.2, ?_, hU1B⟩
      · exact hMonoL (Lseq j) (Lseq (j + 1)) (Useq j) (Useq (j + 1)) h0L hLL hLU1 hUU hUB
      · exact hMonoU (Lseq j) (Lseq (j + 1)) (Useq j) (Useq (j + 1)) h0L hLL hLU1 hUU hUB
  have hLx_all : ∀ j : ℕ, Lseq j < xbar ∧ xbar < Useq j := by
    intro j
    cases j with
    | zero => exact ⟨hxbar_pos, hxB⟩
    | succ m => exact ⟨(hStep m).2.2.1, (hStep m).2.2.2.1⟩
  have hL_mono : Monotone Lseq := monotone_nat_of_le_succ fun j => (hStep j).2.1
  have hU_anti : Antitone Useq := antitone_nat_of_succ_le fun j => (hStep j).2.2.2.2.1
  have hL_bdd : BddAbove (range Lseq) := ⟨B, by rintro _ ⟨j, rfl⟩; linarith [(hLx_all j).1, hxB]⟩
  have hU_bdd : BddBelow (range Useq) := ⟨0, by rintro _ ⟨j, rfl⟩; linarith [(hLx_all j).2, hxbar_pos]⟩
  let m_star := ⨆ j, Lseq j
  let M_star := ⨅ j, Useq j
  have hTendL : Tendsto Lseq atTop (𝓝 m_star) := tendsto_atTop_ciSup hL_mono hL_bdd
  have hTendU : Tendsto Useq atTop (𝓝 M_star) := tendsto_atTop_ciInf hU_anti hU_bdd
  have hm_ge0 : 0 ≤ m_star := le_trans (hStep 0).1 (le_ciSup hL_bdd 0)
  have hm_le_x : m_star ≤ xbar := ciSup_le fun j => (hLx_all j).1.le
  have hx_le_M : xbar ≤ M_star := le_ciInf fun j => (hLx_all j).2.le
  have hM_leB : M_star ≤ B := le_trans (ciInf_le hU_bdd 0) (hStep 0).2.2.2.2.2
  have hm_le_M : m_star ≤ M_star := le_trans hm_le_x hx_le_M
  have hPair_mem : ∀ j, (Lseq j, Useq j) ∈ Icc 0 B ×ˢ Icc 0 B := fun j =>
    ⟨⟨(hStep j).1, (le_trans (hLx_all j).1.le hxB.le)⟩,
     ⟨le_trans hxbar_pos.le (hLx_all j).2.le, (hStep j).2.2.2.2.2⟩⟩
  have hStar_mem : (m_star, M_star) ∈ Icc 0 B ×ˢ Icc 0 B :=
    ⟨⟨hm_ge0, le_trans hm_le_x hxB.le⟩, ⟨le_trans hxbar_pos.le hx_le_M, hM_leB⟩⟩
  have hTendPairWithin :
      Tendsto (fun j => (Lseq j, Useq j)) atTop (𝓝[Icc 0 B ×ˢ Icc 0 B] (m_star, M_star)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hTendL.prodMk_nhds hTendU) (Eventually.of_forall hPair_mem)
  have hFixL : gL m_star M_star = m_star := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hTendL
    have h2 := (hContL (m_star, M_star) hStar_mem).tendsto.comp hTendPairWithin
    exact tendsto_nhds_unique h2 h1
  have hFixU : gU m_star M_star = M_star := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hTendU
    have h2 := (hContU (m_star, M_star) hStar_mem).tendsto.comp hTendPairWithin
    exact tendsto_nhds_unique h2 h1
  have hmM_eq : m_star = M_star := hUnique m_star M_star hm_ge0 hm_le_M hM_leB hFixL hFixU
  have hm_eq_x : m_star = xbar := le_antisymm hm_le_x (hmM_eq.symm ▸ hx_le_M)
  have hM_eq_x : M_star = xbar := le_antisymm (hmM_eq ▸ hm_le_x) hx_le_M
  rw [hm_eq_x] at hTendL
  rw [hM_eq_x] at hTendU
  -- Helper: every `[Lseq (j + 1), Useq (j + 1)]` is invariant for `G`
  have hInvJ : ∀ j : ℕ, ∀ v : Fin k → ℝ,
      (∀ i, Lseq (j + 1) ≤ v i ∧ v i ≤ Useq (j + 1)) →
      Lseq (j + 1) ≤ G v ∧ G v ≤ Useq (j + 1) := by
    intro j v hv
    have hs := hStep j
    have h0L1 : 0 ≤ Lseq (j + 1) := le_trans hs.1 hs.2.1
    have hLU1 : Lseq (j + 1) ≤ Useq (j + 1) := (lt_trans hs.2.2.1 hs.2.2.2.1).le
    have hU1B : Useq (j + 1) ≤ B := le_trans hs.2.2.2.2.1 hs.2.2.2.2.2
    have hb := hBoundG (Lseq (j + 1)) (Useq (j + 1)) h0L1 hLU1 hU1B v hv
    have hmL := hMonoL (Lseq j) (Lseq (j + 1)) (Useq j) (Useq (j + 1))
      hs.1 hs.2.1 hLU1 hs.2.2.2.2.1 hs.2.2.2.2.2
    have hmU := hMonoU (Lseq j) (Lseq (j + 1)) (Useq j) (Useq (j + 1))
      hs.1 hs.2.1 hLU1 hs.2.2.2.2.1 hs.2.2.2.2.2
    exact ⟨le_trans hmL hb.1, le_trans hb.2 hmU⟩
  refine ⟨?_, ?_⟩
  · -- Global attractivity for all nonnegative initial conditions
    intro x hx0 hx1 hx2 hrec
    have hx_nn : ∀ n, 0 ≤ x n := by
      intro n
      induction' n using Nat.strong_induction_on with n ih
      match n with
      | 0 => exact hx0
      | 1 => exact hx1
      | 2 => exact hx2
      | m + 3 =>
        rw [hrec m]
        have := ih m (by omega)
        have := ih (m + 2) (by omega)
        positivity
    have hbox5 := (case67_absorbing_box hp hA hx_nn hrec).1
    have hSol := hSolG x hx_nn hrec
    have hTrap : ∀ j : ℕ, ∀ n ≥ 5 + j * k, Lseq j ≤ x n ∧ x n ≤ Useq j := by
      intro j
      induction' j with j ih
      · intro n hn
        exact ⟨hx_nn n, (hbox5 n (by omega)).trans hMmaxB⟩
      · apply invariant_interval_tail (by omega) G (hInvJ j) hSol
        intro i
        have hidx : 5 + (j + 1) * k + i.val = (5 + j * k + i.val) + k := by ring
        rw [hidx, hSol (5 + j * k + i.val)]
        have hs := hStep j
        have hLUj : Lseq j ≤ Useq j := (lt_trans (hLx_all j).1 (hLx_all j).2).le
        apply hBoundG (Lseq j) (Useq j) hs.1 hLUj hs.2.2.2.2.2
        intro i'
        exact ih (5 + j * k + i.val + i'.val) (by omega)
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hTendL hTendU
    obtain ⟨J₁, hJ₁⟩ := hTendL (ε / 2) (half_pos hε)
    obtain ⟨J₂, hJ₂⟩ := hTendU (ε / 2) (half_pos hε)
    let J := max J₁ J₂
    refine ⟨5 + J * k, fun n hn => ?_⟩
    have hxn := hTrap J n hn
    have hLJ := hJ₁ J (le_max_left _ _)
    have hUJ := hJ₂ J (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at hLJ hUJ ⊢
    constructor <;> linarith [hxn.1, hxn.2]
  · -- Lyapunov stability
    intro ε hε
    rw [Metric.tendsto_atTop] at hTendL hTendU
    obtain ⟨J₁, hJ₁⟩ := hTendL ε hε
    obtain ⟨J₂, hJ₂⟩ := hTendU ε hε
    let J := max J₁ J₂ + 1
    have hLJ_close : |Lseq J - xbar| < ε := by
      simpa [Real.dist_eq] using hJ₁ J (by omega)
    have hUJ_close : |Useq J - xbar| < ε := by
      simpa [Real.dist_eq] using hJ₂ J (by omega)
    have hLJ_lt : Lseq J < xbar := (hLx_all J).1
    have hUJ_gt : xbar < Useq J := (hLx_all J).2
    let η := min (xbar - Lseq J) (Useq J - xbar)
    have hη_pos : 0 < η := lt_min (sub_pos.mpr hLJ_lt) (sub_pos.mpr hUJ_gt)
    -- Continuous `k`-tuple startup map from `(x 0, x 1, x 2)` using `case67Orbit p A`
    have hContOrb : ∀ m : ℕ, ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
        case67Orbit p A z.1 z.2.1 z.2.2 m) (xbar, (xbar, xbar)) := by
      intro m
      induction' m using Nat.strong_induction_on with m ih
      match m with
      | 0 => exact continuous_fst.continuousAt
      | 1 => exact (continuous_fst.comp continuous_snd).continuousAt
      | 2 => exact (continuous_snd.comp continuous_snd).continuousAt
      | r + 3 =>
        have hEqFixed : ∀ s, case67Orbit p A xbar xbar xbar s = xbar := by
          intro s
          induction' s using Nat.strong_induction_on with s ihs
          match s with
          | 0 | 1 | 2 => rfl
          | t + 3 =>
            rw [case67Orbit_step, ihs (t + 2) (by omega), ihs t (by omega)]
            exact case67Eq_fixed hp hA
        have hr0 := ih r (by omega)
        have hr2 := ih (r + 2) (by omega)
        have hden : A + case67Orbit p A xbar xbar xbar r ≠ 0 := by
          rw [hEqFixed r]; positivity
        exact (continuousAt_const.add hr2).div (continuousAt_const.add hr0) hden
    have hFixedOrb : ∀ m : ℕ, case67Orbit p A xbar xbar xbar m = xbar := by
      intro m
      induction' m using Nat.strong_induction_on with m ih
      match m with
      | 0 | 1 | 2 => rfl
      | r + 3 =>
        rw [case67Orbit_step, ih (r + 2) (by omega), ih r (by omega)]
        exact case67Eq_fixed hp hA
    -- Continuity of the finite tuple `Fin k → ℝ` at `(xbar, (xbar, xbar))`
    have hContTuple : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
        fun i : Fin k => case67Orbit p A z.1 z.2.1 z.2.2 i.val) (xbar, (xbar, xbar)) :=
      continuousAt_pi.mpr fun i => hContOrb i.val
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hContTuple η hη_pos
    refine ⟨δ, hδ_pos, fun x hx0 hx1 hx2 hrec d0 d1 d2 n => ?_⟩
    have hx_nn : ∀ r, 0 ≤ x r := by
      intro r
      induction' r using Nat.strong_induction_on with r ihr
      match r with
      | 0 => exact hx0
      | 1 => exact hx1
      | 2 => exact hx2
      | t + 3 =>
        rw [hrec t]
        have := ihr t (by omega); have := ihr (t + 2) (by omega); positivity
    have hx_eq_orb : ∀ r, x r = case67Orbit p A (x 0) (x 1) (x 2) r := by
      intro r
      induction' r using Nat.strong_induction_on with r ihr
      match r with
      | 0 | 1 | 2 => rfl
      | t + 3 =>
        rw [hrec t, case67Orbit_step, ← ihr t (by omega), ← ihr (t + 2) (by omega)]
    have hdist_z : dist (x 0, (x 1, x 2)) (xbar, (xbar, xbar)) < δ := by
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨d0, d1, d2⟩
    have hclose_k := hδ hdist_z
    rw [dist_pi_lt_iff hη_pos] at hclose_k
    have hInitJ : ∀ i : Fin k, Lseq J ≤ x (0 + i.val) ∧ x (0 + i.val) ≤ Useq J := by
      intro i
      have hi := hclose_k i
      rw [Real.dist_eq, ← hx_eq_orb i.val, hFixedOrb i.val, abs_lt] at hi
      have h1 : η ≤ xbar - Lseq J := min_le_left _ _
      have h2 : η ≤ Useq J - xbar := min_le_right _ _
      simp only [Nat.zero_add]
      exact ⟨by linarith, by linarith⟩
    have hInv_J : ∀ v : Fin k → ℝ, (∀ i, Lseq J ≤ v i ∧ v i ≤ Useq J) →
        Lseq J ≤ G v ∧ G v ≤ Useq J := by
      simpa [J] using hInvJ (max J₁ J₂)
    have hAll := invariant_interval_tail (by omega) G hInv_J (hSolG x hx_nn hrec) hInitJ n (Nat.zero_le n)
    rw [abs_lt] at hLJ_close hUJ_close ⊢
    exact ⟨by linarith [hAll.1], by linarith [hAll.2]⟩

/-- Classical global asymptotic stability of Equation #67 for all `A > 1, p > 0`
(Camouzis–Ladas Theorem 5.23.2, proved via 1-step contracting intervals). -/
theorem case67_gas_of_one_lt_A {p A : ℝ} (hp : 0 < p) (hA1 : 1 < A) :
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      Tendsto x atTop (𝓝 (case67Eq p A))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      |x 0 - case67Eq p A| < δ → |x 1 - case67Eq p A| < δ → |x 2 - case67Eq p A| < δ →
      ∀ n, |x n - case67Eq p A| < ε) := by
  have hA : 0 < A := lt_trans zero_lt_one hA1
  let B := max (case67Mmax p A) (p / (A - 1) + case67Eq p A + 1)
  have hxB : case67Eq p A < B := by
    have : case67Eq p A < p / (A - 1) + case67Eq p A + 1 := by
      have : 0 < p / (A - 1) := div_pos hp (by linarith)
      linarith
    exact this.trans_le (le_max_right _ _)
  have hMmaxB : case67Mmax p A ≤ B := le_max_left _ _
  let G : (Fin 3 → ℝ) → ℝ := fun v => (p + v 2) / (A + v 0)
  let gL : ℝ → ℝ → ℝ := fun m M => (p + m) / (A + M)
  let gU : ℝ → ℝ → ℝ := fun m M => (p + M) / (A + m)
  apply case67_envelope_gas hp hA (k := 3) le_rfl G gL gU hxB hMmaxB
  · intro x _ hrec n
    exact hrec n
  · intro m M hm _ _ v hv
    have hv0 := hv 0; have hv2 := hv 2
    dsimp [G, gL, gU]
    constructor
    · calc
        (p + m) / (A + M) ≤ (p + v 2) / (A + M) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ (p + v 2) / (A + v 0) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    · calc
        (p + v 2) / (A + v 0) ≤ (p + M) / (A + v 0) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ (p + M) / (A + m) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  · dsimp [gL]; have : 0 ≤ B := le_trans (case67Eq_pos hp A).le hxB.le; positivity
  · dsimp [gU]
    rw [add_zero, div_le_iff₀ hA]
    have hB_ge : p / (A - 1) ≤ B := by
      have : p / (A - 1) ≤ p / (A - 1) + case67Eq p A + 1 := by
        linarith [case67Eq_pos hp A]
      exact this.trans (le_max_right _ _)
    have hp_le : p ≤ B * (A - 1) := (div_le_iff₀ (by linarith)).mp hB_ge
    linarith
  · intro m₁ m₂ M₁ M₂ hm₁ hm₁₂ hm₂M₂ hM₂₁ _
    dsimp [gL]
    calc
      (p + m₁) / (A + M₁) ≤ (p + m₂) / (A + M₁) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (p + m₂) / (A + M₂) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  · intro m₁ m₂ M₁ M₂ hm₁ hm₁₂ hm₂M₂ hM₂₁ _
    dsimp [gU]
    calc
      (p + M₂) / (A + m₂) ≤ (p + M₁) / (A + m₂) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (p + M₁) / (A + m₁) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  · intro m M hm hmx hxM _
    dsimp [gL, gU]
    have hxfix := case67Eq_fixed hp hA
    have hxpos := case67Eq_pos hp A
    constructor
    · calc
        (p + m) / (A + M) < (p + case67Eq p A) / (A + M) :=
          div_lt_div_of_pos_right (by linarith) (by linarith)
        _ < (p + case67Eq p A) / (A + case67Eq p A) :=
          div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
        _ = case67Eq p A := hxfix
    · calc
        case67Eq p A = (p + case67Eq p A) / (A + case67Eq p A) := hxfix.symm
        _ < (p + M) / (A + case67Eq p A) :=
          div_lt_div_of_pos_right (by linarith) (by linarith)
        _ < (p + M) / (A + m) :=
          div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  · refine ContinuousOn.div (continuousOn_const.add continuous_fst.continuousOn)
      (continuousOn_const.add continuous_snd.continuousOn) fun q hq => ?_
    show A + q.2 ≠ 0
    have : 0 ≤ q.2 := hq.2.1; linarith
  · refine ContinuousOn.div (continuousOn_const.add continuous_snd.continuousOn)
      (continuousOn_const.add continuous_fst.continuousOn) fun q hq => ?_
    show A + q.1 ≠ 0
    have : 0 ≤ q.1 := hq.1.1; linarith
  · intro m M hm hmM _ hLm hUM
    dsimp [gL, gU] at hLm hUM
    have hdM : A + M ≠ 0 := by linarith
    have hdm : A + m ≠ 0 := by linarith
    rw [div_eq_iff hdM] at hLm
    rw [div_eq_iff hdm] at hUM
    have hsub : (A - 1) * (M - m) = 0 := by linear_combination hLm - hUM
    rcases mul_eq_zero.mp hsub with h1 | h2 <;> linarith

end Case67GlobalStability
