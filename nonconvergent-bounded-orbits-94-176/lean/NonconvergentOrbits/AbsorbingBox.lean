/-
Universal positive absorbing box for P. M. Knopf and Y. S. Huang,
"On the boundedness and local stability of x_{n+1} = (α + βx_n + x_{n-2})/(Cx_{n-1} + x_{n-2})",
J. Difference Equ. Appl. 13 (2007), no. 11, 1059–1063.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace NonconvergentOrbits.AbsorbingBox

/-- Third-order rational recurrence `F(u, v, w) = (α + β w + u) / (C v + u)` studied in
Knopf and Huang (2007), *J. Difference Equ. Appl.* 13 (2007), 1059–1063. -/
def step (α β C : ℝ) (x_nm2 x_nm1 x_n : ℝ) : ℝ :=
  (α + β * x_n + x_nm2) / (C * x_nm1 + x_nm2)

/-- Positive orbit predicate for `x_{n+3} = (α + β x_{n+2} + x_n) / (C x_{n+1} + x_n)`.
Here `(x 0, x 1, x 2)` corresponds to `(y_{-2}, y_{-1}, y_0)` in printed indexing, so `x (m + 7)`
(`n ≥ 7`) is the `(m + 5)`-th iterate `y_{m + 5}` (`k ≥ 5`). -/
def IsPositiveOrbit (α β C : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 < x n) ∧ ∀ n, x (n + 3) = step α β C (x n) (x (n + 1)) (x (n + 2))

/-- Universal denominator threshold `Dmin(β, C) = min (C / 2) (min (β / C²) 1) > 0`. -/
def dmin (β C : ℝ) : ℝ :=
  min (C / 2) (min (β / (C ^ 2)) 1)

/-- Universal initial-data-independent upper bound `U₀(α, β, C)` achieved from the 5th iterate onward. -/
def upperBound (α β C : ℝ) : ℝ :=
  let D := dmin β C
  1 + (α + β) / D + (α * β) / (D ^ 2) + (β ^ 2) / (C * D)

theorem dmin_pos {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    0 < dmin β C := by
  unfold dmin
  exact lt_min (by positivity) (lt_min (by positivity) zero_lt_one)

/-- Universal denominator lower bound from step 2 onward:
`dmin β C ≤ C * x (m + 4) + x (m + 3)` for every `m : ℕ`. -/
theorem denom_lower_bound
    {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) (m : ℕ) :
    dmin β C ≤ C * x (m + 4) + x (m + 3) := by
  rcases hx with ⟨hpos, hsol⟩
  have hx0 := hpos m
  have hx1 := hpos (m + 1)
  have hx2 := hpos (m + 2)
  have hx3 := hpos (m + 3)
  have hx4 := hpos (m + 4)
  by_cases hCase : C * x (m + 2) ≤ x (m + 1)
  · have h4 : x (m + 4) = step α β C (x (m + 1)) (x (m + 2)) (x (m + 3)) :=
      hsol (m + 1)
    unfold step at h4
    have hden_pos : 0 < C * x (m + 2) + x (m + 1) := by positivity
    have hden_le : C * x (m + 2) + x (m + 1) ≤ 2 * x (m + 1) := by linarith
    have hnum_ge : x (m + 1) ≤ α + β * x (m + 3) + x (m + 1) := by nlinarith
    have hx4_ge : (1 / 2 : ℝ) ≤ x (m + 4) := by
      rw [h4, le_div_iff₀ hden_pos]
      linarith
    calc
      dmin β C ≤ C / 2 := min_le_left _ _
      _ ≤ C * x (m + 4) := by nlinarith
      _ ≤ C * x (m + 4) + x (m + 3) := by linarith
  · have hCase' : x (m + 1) < C * x (m + 2) := lt_of_not_ge hCase
    have h3 : x (m + 3) = step α β C (x m) (x (m + 1)) (x (m + 2)) := hsol m
    unfold step at h3
    let κ := min (β / (C ^ 2)) 1
    have hκC : κ * C ≤ β / C := by
      have hle : κ ≤ β / (C ^ 2) := min_le_left _ _
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hC)
      have hId : (β / (C ^ 2)) * C = β / C := by field_simp [ne_of_gt hC]
      linarith
    have hκ1 : κ ≤ 1 := min_le_right _ _
    have hβx2 : (β / C) * x (m + 1) < β * x (m + 2) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
      nlinarith [hCase']
    have hden_pos : 0 < C * x (m + 1) + x m := by positivity
    have hx3_ge : κ ≤ x (m + 3) := by
      rw [h3, le_div_iff₀ hden_pos]
      have h1 : κ * C * x (m + 1) ≤ (β / C) * x (m + 1) :=
        mul_le_mul_of_nonneg_right hκC (le_of_lt hx1)
      have h2 : κ * x m ≤ 1 * x m := mul_le_mul_of_nonneg_right hκ1 (le_of_lt hx0)
      linarith
    calc
      dmin β C ≤ κ := min_le_right _ _
      _ ≤ x (m + 3) := hx3_ge
      _ ≤ C * x (m + 4) + x (m + 3) := by nlinarith

/-- Universal 5-step upper bound: for all `α ≥ 0, β > 0, C > 0`, every positive orbit `x`
satisfies `x n ≤ upperBound α β C` for all `n ≥ 7`. -/
theorem universal_upper_bound
    {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) :
    ∀ n ≥ 7, x n ≤ upperBound α β C := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, (Nat.sub_add_cancel hn).symm⟩
  let D := dmin β C
  have hD_pos : 0 < D := dmin_pos hβ hC
  have hDen1 : D ≤ C * x (m + 4) + x (m + 3) := denom_lower_bound hα hβ hC hx m
  have hDen2 : D ≤ C * x (m + 5) + x (m + 4) := by
    have := denom_lower_bound hα hβ hC hx (m + 1)
    have hEq1 : (m + 1) + 4 = m + 5 := by omega
    have hEq2 : (m + 1) + 3 = m + 4 := by omega
    rw [hEq1, hEq2] at this
    exact this
  rcases hx with ⟨hpos, hsol⟩
  have hx6_eq : x (m + 6) = step α β C (x (m + 3)) (x (m + 4)) (x (m + 5)) := by
    have hEq : m + 6 = (m + 3) + 3 := by omega
    rw [hEq, hsol (m + 3)]
  unfold step at hx6_eq
  have hDen1_pos : 0 < C * x (m + 4) + x (m + 3) := lt_of_lt_of_le hD_pos hDen1
  have hx6_le : x (m + 6) ≤ (α + β * x (m + 5)) / D + 1 := by
    rw [hx6_eq]
    have hSplit : (α + β * x (m + 5) + x (m + 3)) / (C * x (m + 4) + x (m + 3)) =
        (α + β * x (m + 5)) / (C * x (m + 4) + x (m + 3)) +
        x (m + 3) / (C * x (m + 4) + x (m + 3)) := add_div _ _ _
    rw [hSplit]
    have h1 : (α + β * x (m + 5)) / (C * x (m + 4) + x (m + 3)) ≤ (α + β * x (m + 5)) / D :=
      div_le_div_of_nonneg_left (by have := hpos (m + 5); positivity) hD_pos hDen1
    have h2 : x (m + 3) / (C * x (m + 4) + x (m + 3)) ≤ 1 := by
      rw [div_le_one hDen1_pos]
      have := hpos (m + 4)
      nlinarith
    linarith
  have hx7_eq : x (m + 7) = step α β C (x (m + 4)) (x (m + 5)) (x (m + 6)) := by
    have hEq : m + 7 = (m + 4) + 3 := by omega
    rw [hEq, hsol (m + 4)]
  unfold step at hx7_eq
  have hDen2_pos : 0 < C * x (m + 5) + x (m + 4) := lt_of_lt_of_le hD_pos hDen2
  have hRatio5 : x (m + 5) / (C * x (m + 5) + x (m + 4)) ≤ 1 / C := by
    rw [div_le_div_iff₀ hDen2_pos hC]
    have := hpos (m + 4)
    nlinarith
  have hRatio4 : x (m + 4) / (C * x (m + 5) + x (m + 4)) ≤ 1 := by
    rw [div_le_one hDen2_pos]
    have := hpos (m + 5)
    nlinarith
  have hInvDen2 : 1 / (C * x (m + 5) + x (m + 4)) ≤ 1 / D :=
    one_div_le_one_div_of_le hD_pos hDen2
  rw [hx7_eq]
  unfold upperBound
  dsimp only
  have hNumLe : α + β * x (m + 6) + x (m + 4) ≤
      (α + β + (α * β) / D) + (β ^ 2 / D) * x (m + 5) + x (m + 4) := by
    have hβx6 := mul_le_mul_of_nonneg_left hx6_le (le_of_lt hβ)
    have hExpand : α + β * ((α + β * x (m + 5)) / D + 1) + x (m + 4) =
        (α + β + (α * β) / D) + (β ^ 2 / D) * x (m + 5) + x (m + 4) := by
      field_simp [ne_of_gt hD_pos]
      ring
    linarith
  calc
    (α + β * x (m + 6) + x (m + 4)) / (C * x (m + 5) + x (m + 4))
      ≤ ((α + β + (α * β) / D) + (β ^ 2 / D) * x (m + 5) + x (m + 4)) /
          (C * x (m + 5) + x (m + 4)) :=
        div_le_div_of_nonneg_right hNumLe (le_of_lt hDen2_pos)
    _ = (α + β + (α * β) / D) * (1 / (C * x (m + 5) + x (m + 4))) +
        (β ^ 2 / D) * (x (m + 5) / (C * x (m + 5) + x (m + 4))) +
        x (m + 4) / (C * x (m + 5) + x (m + 4)) := by ring
    _ ≤ (α + β + (α * β) / D) * (1 / D) + (β ^ 2 / D) * (1 / C) + 1 := by
        have h1 : (α + β + (α * β) / D) * (1 / (C * x (m + 5) + x (m + 4))) ≤
            (α + β + (α * β) / D) * (1 / D) :=
          mul_le_mul_of_nonneg_left hInvDen2 (by positivity)
        have h2 : (β ^ 2 / D) * (x (m + 5) / (C * x (m + 5) + x (m + 4))) ≤
            (β ^ 2 / D) * (1 / C) :=
          mul_le_mul_of_nonneg_left hRatio5 (by positivity)
        linarith
    _ = 1 + (α + β) / D + (α * β) / (D ^ 2) + (β ^ 2) / (C * D) := by
        field_simp [ne_of_gt hD_pos, ne_of_gt hC]
        ring

/-- Universal positive lower bound `L₀(α, β, C) > 0` for the absorbing compact box. -/
def lowerBound (α β C : ℝ) : ℝ :=
  let U₀ := upperBound α β C
  min ((β ^ 2) / (C * (C + 1) * U₀)) 1

theorem lowerBound_pos {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) :
    0 < lowerBound α β C := by
  unfold lowerBound upperBound
  have hD := dmin_pos hβ hC
  have hU_pos : 0 < 1 + (α + β) / dmin β C +
      α * β / dmin β C ^ 2 + β ^ 2 / (C * dmin β C) := by positivity
  exact lt_min (by positivity) zero_lt_one

/-- Universal absorbing compact box theorem: every positive orbit enters
`[lowerBound α β C, upperBound α β C] ⊂ (0, ∞)` for all `n ≥ 11`. -/
theorem compact_absorbing_box
    {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) :
    ∀ n ≥ 11, lowerBound α β C ≤ x n ∧ x n ≤ upperBound α β C := by
  intro n hn
  have hUpper := universal_upper_bound hα hβ hC hx
  refine ⟨?_, hUpper n (by omega)⟩
  let U₀ := upperBound α β C
  have hU₀_ge1 : 1 ≤ U₀ := by
    unfold U₀ upperBound
    have hD := dmin_pos hβ hC
    have : 0 ≤ (α + β) / dmin β C + α * β / dmin β C ^ 2 +
        β ^ 2 / (C * dmin β C) := by positivity
    linarith
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le zero_lt_one hU₀_ge1
  rcases hx with ⟨hpos, hsol⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, (Nat.sub_add_cancel hn).symm⟩
  have hm7 : x (m + 7) ≤ U₀ := hUpper (m + 7) (by omega)
  have hm8 : x (m + 8) ≤ U₀ := hUpper (m + 8) (by omega)
  have hx10_eq : x (m + 10) = step α β C (x (m + 7)) (x (m + 8)) (x (m + 9)) := by
    have hEq : m + 10 = (m + 7) + 3 := by omega
    rw [hEq, hsol (m + 7)]
  unfold step at hx10_eq
  have hden10_le : C * x (m + 8) + x (m + 7) ≤ (C + 1) * U₀ := by nlinarith
  have hden10_pos : 0 < C * x (m + 8) + x (m + 7) := by have := hpos (m + 8); have := hpos (m + 7); positivity
  have hx10_ge : (β / ((C + 1) * U₀)) * x (m + 9) ≤ x (m + 10) := by
    rw [hx10_eq]
    calc
      (β / ((C + 1) * U₀)) * x (m + 9) = (β * x (m + 9)) / ((C + 1) * U₀) := by ring
      _ ≤ (β * x (m + 9)) / (C * x (m + 8) + x (m + 7)) :=
          div_le_div_of_nonneg_left (by have := hpos (m + 9); positivity) hden10_pos hden10_le
      _ ≤ (α + β * x (m + 9) + x (m + 7)) / (C * x (m + 8) + x (m + 7)) :=
          div_le_div_of_nonneg_right (by have := hpos (m + 7); linarith) (le_of_lt hden10_pos)
  have hx11_eq : x (m + 11) = step α β C (x (m + 8)) (x (m + 9)) (x (m + 10)) := by
    have hEq : m + 11 = (m + 8) + 3 := by omega
    rw [hEq, hsol (m + 8)]
  unfold step at hx11_eq
  let L₀ := lowerBound α β C
  have hL₀C : L₀ * C ≤ (β ^ 2) / ((C + 1) * U₀) := by
    have hle : L₀ ≤ (β ^ 2) / (C * (C + 1) * U₀) := min_le_left _ _
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hC)
    have hne : C + 1 ≠ 0 := by linarith
    have hId : ((β ^ 2) / (C * (C + 1) * U₀)) * C = (β ^ 2) / ((C + 1) * U₀) := by
      field_simp [ne_of_gt hC, hne, ne_of_gt hU₀_pos]
    linarith
  have hL₀1 : L₀ ≤ 1 := min_le_right _ _
  have hden11_pos : 0 < C * x (m + 9) + x (m + 8) := by have := hpos (m + 9); have := hpos (m + 8); positivity
  rw [hx11_eq, le_div_iff₀ hden11_pos]
  have hβx10 : ((β ^ 2) / ((C + 1) * U₀)) * x (m + 9) ≤ β * x (m + 10) := by
    have := mul_le_mul_of_nonneg_left hx10_ge (le_of_lt hβ)
    have hId : β * ((β / ((C + 1) * U₀)) * x (m + 9)) = ((β ^ 2) / ((C + 1) * U₀)) * x (m + 9) := by ring
    linarith
  have h1 : L₀ * C * x (m + 9) ≤ ((β ^ 2) / ((C + 1) * U₀)) * x (m + 9) :=
    mul_le_mul_of_nonneg_right hL₀C (le_of_lt (hpos (m + 9)))
  have h2 : L₀ * x (m + 8) ≤ 1 * x (m + 8) :=
    mul_le_mul_of_nonneg_right hL₀1 (le_of_lt (hpos (m + 8)))
  linarith

end NonconvergentOrbits.AbsorbingBox
