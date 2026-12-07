/-
# Recurrence, Absorbing Boxes, Equilibrium Uniqueness, and Unnormalized Scaling for Equation #176

This module formalizes:
1. The normalized third-order rational recurrence
   `x_{n+3} = (α + β x_{n+2} + x_n) / (C x_{n+1} + x_n)` (`α ≥ 0`, `β > 0`, `C > 0`),
   which is Camouzis–Ladas (2008, §5.176, p. 383) Equation #176 when `α > 0` and
   Camouzis–Ladas (2008, §5.94, p. 269) Equation #94 when `α = 0`.
2. **Both** the exact published absorbing-box constants of Knopf & Huang,
   *J. Difference Equ. Appl.* 13 (2007), no. 11, 1059–1063, Theorem 1, displays (3)–(6),
   pp. 1060–1061 (`journal_theorem_one`), **and** a compact rational variant
   (`variant_compact_absorbing_box`) used as the starting box for rational stage chains.
3. Existence and uniqueness of the positive equilibrium
   `x̄ = (β + 1 + √((β + 1)² + 4 (C + 1) α)) / (2 (C + 1))`.
4. Exact equivalence with the unnormalized five-parameter recurrence
   `x_{n+3} = (α + β x_{n+2} + δ x_n) / (C x_{n+1} + D x_n)` (`α ≥ 0`, `β, δ, C, D > 0`)
   under `y_n = (D / δ) x_n`.
5. The exact equilibrium 1-step `ℓ_∞` Lipschitz row-sum identity
   `(|1 - x̄| + C x̄ + β) / ((C + 1) x̄) = 1 + (β - 1) / ((C + 1) x̄) > 1`
   whenever `α + β ≥ C` and `β > 1`, explaining why naive 1-step `M`–`m` interval and
   unweighted 1-step Thompson contractions necessarily fail for `β > 1` on `x̄ ≥ 1`.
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
import Mathlib.Tactic.NormNum

noncomputable section

namespace Case176GlobalAttractor

open Filter
open scoped Topology

/-! ## 1. Normalized Recurrence & Compact Variant Absorbing Box -/

/-- Normalized third-order rational update `F(u, v, w) = (α + β w + u) / (C v + u)` studied in
Knopf & Huang (2007), *J. Difference Equ. Appl.* 13 (2007), no. 11, 1059–1063. -/
def case176Step (α β C : ℝ) (x_nm2 x_nm1 x_n : ℝ) : ℝ :=
  (α + β * x_n + x_nm2) / (C * x_nm1 + x_nm2)

/-- Positive orbit predicate for `x_{n+3} = (α + β x_{n+2} + x_n) / (C x_{n+1} + x_n)`.
Note: `(x 0, x 1, x 2)` corresponds to `(x_{-2}, x_{-1}, x_0)` in Camouzis–Ladas indexing,
so `n ≥ 7` (`x (m + 7)`) is `k ≥ 5` and `n ≥ 11` (`x (m + 11)`) is `k ≥ 9`. -/
def IsPositiveCase176Orbit (α β C : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 < x n) ∧ ∀ n, x (n + 3) = case176Step α β C (x n) (x (n + 1)) (x (n + 2))

/-- Variant denominator threshold `min (C / 2) (min (β / C²) 1) > 0`. -/
def variantDmin (β C : ℝ) : ℝ :=
  min (C / 2) (min (β / (C ^ 2)) 1)

/-- Variant initial-data-independent upper bound achieved from `n ≥ 7` (`k ≥ 5`). -/
def variantUpper (α β C : ℝ) : ℝ :=
  let D := variantDmin β C
  1 + (α + β) / D + (α * β) / (D ^ 2) + (β ^ 2) / (C * D)

/-- Variant initial-data-independent positive lower bound achieved from `n ≥ 11` (`k ≥ 9`). -/
def variantLower (α β C : ℝ) : ℝ :=
  let U₀ := variantUpper α β C
  min ((β ^ 2) / (C * (C + 1) * U₀)) 1

theorem variantDmin_pos {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    0 < variantDmin β C := by
  unfold variantDmin
  exact lt_min (by positivity) (lt_min (by positivity) zero_lt_one)

theorem variant_denom_lower_bound
    {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveCase176Orbit α β C x) (m : ℕ) :
    variantDmin β C ≤ C * x (m + 4) + x (m + 3) := by
  rcases hx with ⟨hpos, hsol⟩
  have hx0 := hpos m
  have hx1 := hpos (m + 1)
  have hx2 := hpos (m + 2)
  have hx3 := hpos (m + 3)
  have hx4 := hpos (m + 4)
  by_cases hCase : C * x (m + 2) ≤ x (m + 1)
  · have h4 : x (m + 4) = case176Step α β C (x (m + 1)) (x (m + 2)) (x (m + 3)) :=
      hsol (m + 1)
    unfold case176Step at h4
    have hden_pos : 0 < C * x (m + 2) + x (m + 1) := by positivity
    have hden_le : C * x (m + 2) + x (m + 1) ≤ 2 * x (m + 1) := by linarith
    have hnum_ge : x (m + 1) ≤ α + β * x (m + 3) + x (m + 1) := by nlinarith
    have hx4_ge : (1 / 2 : ℝ) ≤ x (m + 4) := by
      rw [h4, le_div_iff₀ hden_pos]
      linarith
    calc
      variantDmin β C ≤ C / 2 := min_le_left _ _
      _ ≤ C * x (m + 4) := by nlinarith
      _ ≤ C * x (m + 4) + x (m + 3) := by linarith
  · have hCase' : x (m + 1) < C * x (m + 2) := lt_of_not_ge hCase
    have h3 : x (m + 3) = case176Step α β C (x m) (x (m + 1)) (x (m + 2)) := hsol m
    unfold case176Step at h3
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
      variantDmin β C ≤ κ := min_le_right _ _
      _ ≤ x (m + 3) := hx3_ge
      _ ≤ C * x (m + 4) + x (m + 3) := by nlinarith

theorem variant_universal_upper_bound
    {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveCase176Orbit α β C x) :
    ∀ n ≥ 7, x n ≤ variantUpper α β C := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, (Nat.sub_add_cancel hn).symm⟩
  let D := variantDmin β C
  have hD_pos : 0 < D := variantDmin_pos hβ hC
  have hDen1 : D ≤ C * x (m + 4) + x (m + 3) := variant_denom_lower_bound hα hβ hC hx m
  have hDen2 : D ≤ C * x (m + 5) + x (m + 4) := by
    have := variant_denom_lower_bound hα hβ hC hx (m + 1)
    have hEq1 : (m + 1) + 4 = m + 5 := by omega
    have hEq2 : (m + 1) + 3 = m + 4 := by omega
    rw [hEq1, hEq2] at this
    exact this
  rcases hx with ⟨hpos, hsol⟩
  have hx6_eq : x (m + 6) = case176Step α β C (x (m + 3)) (x (m + 4)) (x (m + 5)) := by
    have hEq : m + 6 = (m + 3) + 3 := by omega
    rw [hEq, hsol (m + 3)]
  unfold case176Step at hx6_eq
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
  have hx7_eq : x (m + 7) = case176Step α β C (x (m + 4)) (x (m + 5)) (x (m + 6)) := by
    have hEq : m + 7 = (m + 4) + 3 := by omega
    rw [hEq, hsol (m + 4)]
  unfold case176Step at hx7_eq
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
  unfold variantUpper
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

theorem variantLower_pos {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) :
    0 < variantLower α β C := by
  unfold variantLower variantUpper
  have hD := variantDmin_pos hβ hC
  have hU_pos : 0 < 1 + (α + β) / variantDmin β C +
      α * β / variantDmin β C ^ 2 + β ^ 2 / (C * variantDmin β C) := by positivity
  exact lt_min (by positivity) zero_lt_one

/-- **Compact Variant Absorbing Box (after Knopf & Huang 2007, Theorem 1, p. 1060):**
For all `α ≥ 0`, `β > 0`, `C > 0`, every positive orbit enters `[variantLower α β C, variantUpper α β C]`
for all `n ≥ 11` (`k ≥ 9` in Camouzis–Ladas indexing). -/
theorem variant_compact_absorbing_box
    {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveCase176Orbit α β C x) :
    ∀ n ≥ 11, variantLower α β C ≤ x n ∧ x n ≤ variantUpper α β C := by
  intro n hn
  have hUpper := variant_universal_upper_bound hα hβ hC hx
  refine ⟨?_, hUpper n (by omega)⟩
  let U₀ := variantUpper α β C
  have hU₀_ge1 : 1 ≤ U₀ := by
    unfold U₀ variantUpper
    have hD := variantDmin_pos hβ hC
    have : 0 ≤ (α + β) / variantDmin β C + α * β / variantDmin β C ^ 2 +
        β ^ 2 / (C * variantDmin β C) := by positivity
    linarith
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le zero_lt_one hU₀_ge1
  rcases hx with ⟨hpos, hsol⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, (Nat.sub_add_cancel hn).symm⟩
  have hm7 : x (m + 7) ≤ U₀ := hUpper (m + 7) (by omega)
  have hm8 : x (m + 8) ≤ U₀ := hUpper (m + 8) (by omega)
  have hx10_eq : x (m + 10) = case176Step α β C (x (m + 7)) (x (m + 8)) (x (m + 9)) := by
    have hEq : m + 10 = (m + 7) + 3 := by omega
    rw [hEq, hsol (m + 7)]
  unfold case176Step at hx10_eq
  have hden10_le : C * x (m + 8) + x (m + 7) ≤ (C + 1) * U₀ := by nlinarith
  have hden10_pos : 0 < C * x (m + 8) + x (m + 7) := by
    have := hpos (m + 8); have := hpos (m + 7); positivity
  have hx10_ge : (β / ((C + 1) * U₀)) * x (m + 9) ≤ x (m + 10) := by
    rw [hx10_eq]
    calc
      (β / ((C + 1) * U₀)) * x (m + 9) = (β * x (m + 9)) / ((C + 1) * U₀) := by ring
      _ ≤ (β * x (m + 9)) / (C * x (m + 8) + x (m + 7)) :=
          div_le_div_of_nonneg_left (by have := hpos (m + 9); positivity) hden10_pos hden10_le
      _ ≤ (α + β * x (m + 9) + x (m + 7)) / (C * x (m + 8) + x (m + 7)) :=
          div_le_div_of_nonneg_right (by have := hpos (m + 7); linarith) (le_of_lt hden10_pos)
  have hx11_eq : x (m + 11) = case176Step α β C (x (m + 8)) (x (m + 9)) (x (m + 10)) := by
    have hEq : m + 11 = (m + 8) + 3 := by omega
    rw [hEq, hsol (m + 8)]
  unfold case176Step at hx11_eq
  let L₀ := variantLower α β C
  have hL₀C : L₀ * C ≤ (β ^ 2) / ((C + 1) * U₀) := by
    have hle : L₀ ≤ (β ^ 2) / (C * (C + 1) * U₀) := min_le_left _ _
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hC)
    have hne : C + 1 ≠ 0 := by linarith
    have hId : ((β ^ 2) / (C * (C + 1) * U₀)) * C = (β ^ 2) / ((C + 1) * U₀) := by
      field_simp [ne_of_gt hC, hne, ne_of_gt hU₀_pos]
    linarith
  have hL₀1 : L₀ ≤ 1 := min_le_right _ _
  have hden11_pos : 0 < C * x (m + 9) + x (m + 8) := by
    have := hpos (m + 9); have := hpos (m + 8); positivity
  rw [hx11_eq, le_div_iff₀ hden11_pos]
  have hβx10 : ((β ^ 2) / ((C + 1) * U₀)) * x (m + 9) ≤ β * x (m + 10) := by
    have := mul_le_mul_of_nonneg_left hx10_ge (le_of_lt hβ)
    have hId : β * ((β / ((C + 1) * U₀)) * x (m + 9)) =
        ((β ^ 2) / ((C + 1) * U₀)) * x (m + 9) := by ring
    linarith
  have h1 : L₀ * C * x (m + 9) ≤ ((β ^ 2) / ((C + 1) * U₀)) * x (m + 9) :=
    mul_le_mul_of_nonneg_right hL₀C (le_of_lt (hpos (m + 9)))
  have h2 : L₀ * x (m + 8) ≤ 1 * x (m + 8) :=
    mul_le_mul_of_nonneg_right hL₀1 (le_of_lt (hpos (m + 8)))
  linarith

/-! ## 2. Exact Published Journal Constants of Knopf & Huang (2007, Theorem 1, pp. 1060–1061) -/

/-- `K = min(β / C², C, 1)` of Knopf & Huang (2007), display (3), p. 1060. -/
def journalK (β C : ℝ) : ℝ := min (β / C ^ 2) (min C 1)

/-- `D = 2 α / K + 2` of Knopf & Huang (2007), display (4), p. 1060. -/
def journalD (α β C : ℝ) : ℝ := 2 * α / journalK β C + 2

/-- `E = 2 β / K` of Knopf & Huang (2007), display (4), p. 1060. -/
def journalE (β C : ℝ) : ℝ := 2 * β / journalK β C

/-- Upper bound `L = 2 max((α + β D)/K, β E / C, 1)` of Knopf & Huang (2007), display (5), p. 1060. -/
def journalUpper (α β C : ℝ) : ℝ :=
  2 * max ((α + β * journalD α β C) / journalK β C) (max (β * journalE β C / C) 1)

/-- Lower bound `min(β² / (L C (C + 1)), 1)` of Knopf & Huang (2007), display (6), p. 1061. -/
def journalLower (α β C : ℝ) : ℝ :=
  min (β ^ 2 / (journalUpper α β C * C * (C + 1))) 1

theorem journalK_pos {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) : 0 < journalK β C :=
  lt_min (by positivity) (lt_min hC one_pos)

theorem journalK_le {β C : ℝ} (hC : 0 < C) :
    journalK β C * C ^ 2 ≤ β ∧ journalK β C ≤ C ∧ journalK β C ≤ 1 := by
  refine ⟨?_, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  have h := min_le_left (β / C ^ 2) (min C 1)
  rwa [le_div_iff₀ (by positivity)] at h

theorem general_step_eq {α β C : ℝ} {x : ℕ → ℝ} (hC : 0 < C)
    (hx : IsPositiveCase176Orbit α β C x) (n : ℕ) :
    x (n + 3) * (C * x (n + 1) + x n) = α + β * x (n + 2) + x n := by
  have h := hx.2 n
  unfold case176Step at h
  have h0 := hx.1 n
  have h1 := hx.1 (n + 1)
  have hd : C * x (n + 1) + x n ≠ 0 := (by positivity : (0 : ℝ) < C * x (n + 1) + x n).ne'
  rw [h, div_mul_cancel₀ _ hd]

theorem journal_three {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveCase176Orbit α β C x) (m : ℕ) :
    journalK β C < C * x (m + 4) + x (m + 3) := by
  obtain ⟨k1, k2, k3⟩ := journalK_le (β := β) hC
  have hu := hx.1 m; have hv := hx.1 (m + 1); have hw := hx.1 (m + 2); have hp := hx.1 (m + 3)
  have h1 := general_step_eq hC hx m
  have h2 := general_step_eq hC hx (m + 1)
  rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 1 = m + 2 by omega,
    show m + 1 + 2 = m + 3 by omega] at h2
  have key : journalK β C * ((C * x (m + 1) + x m) * (C * x (m + 2) + x (m + 1))) <
      (C * x (m + 4) + x (m + 3)) * ((C * x (m + 1) + x m) * (C * x (m + 2) + x (m + 1))) := by
    have e : (C * x (m + 4) + x (m + 3)) * ((C * x (m + 1) + x m) * (C * x (m + 2) + x (m + 1))) =
        C * (α + β * x (m + 3) + x (m + 1)) * (C * x (m + 1) + x m) +
        (α + β * x (m + 2) + x m) * (C * x (m + 2) + x (m + 1)) := by
      linear_combination (C * x (m + 1) + x m) * C * h2 + (C * x (m + 2) + x (m + 1)) * h1
    rw [e]
    have t1 : journalK β C * C ^ 2 * (x (m + 1) * x (m + 2)) ≤ β * (x (m + 1) * x (m + 2)) :=
      mul_le_mul_of_nonneg_right k1 (by positivity)
    have t2 : journalK β C * (C * x (m + 1) ^ 2) ≤ C * (C * x (m + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right k2 (by positivity)
    have t3 : journalK β C * (C * x m * x (m + 2) + x m * x (m + 1)) ≤
        1 * (C * x m * x (m + 2) + x m * x (m + 1)) :=
      mul_le_mul_of_nonneg_right k3 (by positivity)
    have t4 : 0 < C * x m * x (m + 1) := by positivity
    have t5 : 0 ≤ C * α * (C * x (m + 1) + x m) + C * β * x (m + 3) * (C * x (m + 1) + x m) +
        α * (C * x (m + 2) + x (m + 1)) + β * C * x (m + 2) ^ 2 := by positivity
    nlinarith
  exact lt_of_mul_lt_mul_right key (by positivity)

theorem journal_four {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveCase176Orbit α β C x) (m : ℕ) :
    x (m + 6) ≤ journalD α β C + journalE β C * x (m + 5) := by
  have hk := journalK_pos hβ hC
  have hden := journal_three hα hβ hC hx m
  have h4 := hx.1 (m + 4); have h5 := hx.1 (m + 5)
  have e := general_step_eq hC hx (m + 3)
  rw [show m + 3 + 3 = m + 6 by omega, show m + 3 + 1 = m + 4 by omega,
    show m + 3 + 2 = m + 5 by omega] at e
  have hx3 : x (m + 3) ≤ C * x (m + 4) + x (m + 3) := by nlinarith
  have main : journalK β C * x (m + 6) ≤ α + journalK β C + β * x (m + 5) := by
    rcases le_or_gt (x (m + 6)) 1 with h | h
    · nlinarith [mul_pos hβ h5]
    · nlinarith [mul_le_mul_of_nonneg_left hden.le (sub_nonneg.mpr h.le), mul_pos hβ h5]
  unfold journalD journalE
  have e2 : 2 * α / journalK β C + 2 + 2 * β / journalK β C * x (m + 5) =
      (2 * α + 2 * journalK β C + 2 * β * x (m + 5)) / journalK β C := by
    field_simp [hk.ne']
  rw [e2, le_div_iff₀ hk]
  nlinarith

theorem journal_five {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveCase176Orbit α β C x) (m : ℕ) :
    x (m + 7) ≤ journalUpper α β C := by
  have hk := journalK_pos hβ hC
  have hden := journal_three hα hβ hC hx (m + 1)
  rw [show m + 1 + 4 = m + 5 by omega, show m + 1 + 3 = m + 4 by omega] at hden
  have h4 := journal_four hα hβ hC hx m
  have e := general_step_eq hC hx (m + 4)
  rw [show m + 4 + 3 = m + 7 by omega, show m + 4 + 1 = m + 5 by omega,
    show m + 4 + 2 = m + 6 by omega] at e
  have hx4 := hx.1 (m + 4); have hx5 := hx.1 (m + 5)
  unfold journalUpper
  set M := max ((α + β * journalD α β C) / journalK β C) (max (β * journalE β C / C) 1)
  have m1 : α + β * journalD α β C ≤ M * journalK β C := by
    have h := le_max_left ((α + β * journalD α β C) / journalK β C) (max (β * journalE β C / C) 1)
    rwa [div_le_iff₀ hk] at h
  have m2 : β * journalE β C ≤ M * C := by
    have h := (le_max_left (β * journalE β C / C) 1).trans
      (le_max_right ((α + β * journalD α β C) / journalK β C) _)
    rwa [div_le_iff₀ hC] at h
  have m3 : 1 ≤ M := (le_max_right (β * journalE β C / C) 1).trans (le_max_right _ _)
  have hd : 0 < C * x (m + 5) + x (m + 4) := by positivity
  have main : x (m + 7) * (C * x (m + 5) + x (m + 4)) ≤
      2 * M * (C * x (m + 5) + x (m + 4)) := by
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h4 hβ.le,
      mul_le_mul_of_nonneg_right m2 hx5.le,
      mul_le_mul_of_nonneg_right m3 hx4.le,
      mul_le_mul_of_nonneg_left hden.le (by linarith : (0 : ℝ) ≤ M)]
  exact le_of_mul_le_mul_right main hd

theorem journalUpper_ge_two (α β C : ℝ) : 2 ≤ journalUpper α β C := by
  unfold journalUpper
  have h1 := le_max_right ((α + β * journalD α β C) / journalK β C) (max (β * journalE β C / C) 1)
  have h2 := le_max_right (β * journalE β C / C) 1
  linarith

theorem journalLower_pos {α β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    0 < journalLower α β C := by
  have hU : 0 < journalUpper α β C := by linarith [journalUpper_ge_two α β C]
  exact lt_min (div_pos (pow_pos hβ 2) (mul_pos (mul_pos hU hC) (by linarith))) one_pos

/-- **Knopf & Huang (2007, Theorem 1, pp. 1060–1061) with the exact published constants:**
Every positive orbit satisfies `x n ≤ journalUpper α β C` for `n ≥ 7` (`k ≥ 5`) and
`journalLower α β C ≤ x n` for `n ≥ 11` (`k ≥ 9`). -/
theorem journal_theorem_one {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveCase176Orbit α β C x) :
    0 < journalLower α β C ∧
      (∀ n ≥ 7, x n ≤ journalUpper α β C) ∧
      (∀ n ≥ 11, journalLower α β C ≤ x n) := by
  have hup : ∀ n ≥ 7, x n ≤ journalUpper α β C := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, (Nat.sub_add_cancel hn).symm⟩
    exact journal_five hα hβ hC hx m
  refine ⟨journalLower_pos hβ hC, hup, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, (Nat.sub_add_cancel hn).symm⟩
  have hU : 0 < journalUpper α β C := by linarith [journalUpper_ge_two α β C]
  have j0 := journalLower_pos (α := α) hβ hC
  have j1 : journalLower α β C * (journalUpper α β C * C * (C + 1)) ≤ β ^ 2 := by
    have h := min_le_left (β ^ 2 / (journalUpper α β C * C * (C + 1))) 1
    rwa [le_div_iff₀ (mul_pos (mul_pos hU hC) (by linarith))] at h
  have j2 : journalLower α β C ≤ 1 := min_le_right _ _
  have h7_le := hup (m + 7) (by omega)
  have h8_le := hup (m + 8) (by omega)
  have h7 := hx.1 (m + 7); have h8 := hx.1 (m + 8)
  have h9 := hx.1 (m + 9); have h10 := hx.1 (m + 10)
  have e10 := general_step_eq hC hx (m + 7)
  rw [show m + 7 + 3 = m + 10 by omega, show m + 7 + 1 = m + 8 by omega,
    show m + 7 + 2 = m + 9 by omega] at e10
  have d : C * x (m + 8) + x (m + 7) ≤ journalUpper α β C * (C + 1) := by
    have := mul_le_mul_of_nonneg_left h8_le hC.le; linarith
  have s : β * x (m + 9) ≤ x (m + 10) * (journalUpper α β C * (C + 1)) := by
    have := mul_le_mul_of_nonneg_left d h10.le; linarith
  have e11 := general_step_eq hC hx (m + 8)
  rw [show m + 8 + 3 = m + 11 by omega, show m + 8 + 1 = m + 9 by omega,
    show m + 8 + 2 = m + 10 by omega] at e11
  have a1 : β * (journalLower α β C * (C * x (m + 9))) ≤ β * (β * x (m + 10)) := by
    have t1 := mul_le_mul_of_nonneg_left s (mul_pos j0 hC).le
    have t2 := mul_le_mul_of_nonneg_right j1 h10.le
    linarith
  have a2 : journalLower α β C * (C * x (m + 9)) ≤ β * x (m + 10) :=
    le_of_mul_le_mul_left a1 hβ
  have a3 := mul_le_mul_of_nonneg_right j2 h8.le
  have main : journalLower α β C * (C * x (m + 9) + x (m + 8)) ≤
      x (m + 11) * (C * x (m + 9) + x (m + 8)) := by
    rw [e11]; linarith
  exact le_of_mul_le_mul_right main (by positivity)

/-! ## 3. Unique Positive Equilibrium & Equilibrium 1-Step Lipschitz Obstruction -/

/-- Unique positive equilibrium `x̄ = (β + 1 + √((β + 1)² + 4 (C + 1) α)) / (2 (C + 1))`
of Knopf & Huang (2007), display (8), p. 1061. -/
def case176Equilibrium (α β C : ℝ) : ℝ :=
  (β + 1 + Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α)) / (2 * (C + 1))

theorem case176Equilibrium_pos {α β C : ℝ} (_hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) :
    0 < case176Equilibrium α β C := by
  unfold case176Equilibrium
  have hsqrt : 0 ≤ Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α) := Real.sqrt_nonneg _
  have hnum : 0 < β + 1 + Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α) := by linarith
  have hden : 0 < 2 * (C + 1) := by linarith
  exact div_pos hnum hden

theorem case176Equilibrium_quad {α β C : ℝ} (hα : 0 ≤ α) (_hβ : 0 < β) (hC : 0 < C) :
    (C + 1) * (case176Equilibrium α β C) ^ 2 - (β + 1) * case176Equilibrium α β C - α = 0 := by
  have hrad : 0 ≤ (β + 1) ^ 2 + 4 * (C + 1) * α := by positivity
  have hS2 : (Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α)) ^ 2 = (β + 1) ^ 2 + 4 * (C + 1) * α :=
    Real.sq_sqrt hrad
  have hEq : 2 * (C + 1) * case176Equilibrium α β C =
      β + 1 + Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α) := by
    unfold case176Equilibrium
    have hden : (2 * (C + 1) : ℝ) ≠ 0 := by linarith
    field_simp [hden]
  have hsq : 4 * (C + 1) * ((C + 1) * (case176Equilibrium α β C) ^ 2 -
      (β + 1) * case176Equilibrium α β C - α) = 0 := by
    have h1 : (2 * (C + 1) * case176Equilibrium α β C - (β + 1)) ^ 2 =
        (Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α)) ^ 2 := by
      have : 2 * (C + 1) * case176Equilibrium α β C - (β + 1) =
          Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α) := by linarith
      rw [this]
    rw [hS2] at h1
    linear_combination h1
  have hpos : (0 : ℝ) < 4 * (C + 1) := by linarith
  exact (mul_eq_zero.mp hsq).resolve_left hpos.ne'

theorem case176Equilibrium_iff {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    (c : ℝ) (hc : 0 < c) :
    c = (α + β * c + c) / (C * c + c) ↔ c = case176Equilibrium α β C := by
  have hden : 0 < C * c + c := by nlinarith
  have hxbar_pos := case176Equilibrium_pos hα hβ hC
  have hquad := case176Equilibrium_quad hα hβ hC
  let xbar := case176Equilibrium α β C
  change (C + 1) * xbar ^ 2 - (β + 1) * xbar - α = 0 at hquad
  constructor
  · intro h
    rw [eq_div_iff hden.ne'] at h
    have hdiff : (c - xbar) * ((C + 1) * (c + xbar) - (β + 1)) = 0 := by
      linear_combination h - hquad
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · exfalso
      have hrad : (β + 1) ^ 2 ≤ (β + 1) ^ 2 + 4 * (C + 1) * α := by
        have : 0 ≤ 4 * (C + 1) * α := by positivity
        linarith
      have hsqrt_ge : β + 1 ≤ Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α) := by
        calc
          β + 1 = Real.sqrt ((β + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α) := Real.sqrt_le_sqrt hrad
      have hEq : 2 * (C + 1) * xbar = β + 1 + Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α) := by
        dsimp [xbar, case176Equilibrium]
        have hd : (2 * (C + 1) : ℝ) ≠ 0 := by linarith
        field_simp [hd]
      have : 0 < (C + 1) * c := by positivity
      nlinarith
  · rintro rfl
    rw [eq_div_iff hden.ne']
    linear_combination hquad

theorem case176Equilibrium_ge_one_of_sum_ge {α β C : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) (hsum : C ≤ α + β) :
    1 ≤ case176Equilibrium α β C := by
  let x := case176Equilibrium α β C
  have hpos : 0 < x := case176Equilibrium_pos hα hβ hC
  have hq : (C + 1) * x ^ 2 - (β + 1) * x - α = 0 := case176Equilibrium_quad hα hβ hC
  by_contra hlt
  push Not at hlt
  have hid : (C + 1) * x ^ 2 - (β + 1) * x - α =
      (x - 1) * ((C + 1) * x + α) - (α + β - C) * x := by ring
  have hneg : (x - 1) * ((C + 1) * x + α) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by positivity)
  have hnn : 0 ≤ (α + β - C) * x := mul_nonneg (by linarith) hpos.le
  linarith

/-- **Equilibrium 1-Step `ℓ_∞` Lipschitz Obstruction (`β > 1` on `α + β ≥ C`):**
Whenever `α + β ≥ C` (so `x̄ ≥ 1`) and `β > 1`, the sum of absolute values of the equilibrium
partial derivatives (equivalently the unweighted 1-step Thompson / log-`ℓ_∞` row norm at `x̄`)
equals `1 + (β - 1) / ((C + 1) x̄) > 1`. -/
theorem one_step_lipschitz_obstruction {α β C : ℝ}
    (hα : 0 ≤ α) (hβ1 : 1 < β) (hC : 0 < C) (hsum : C ≤ α + β) :
    let xbar := case176Equilibrium α β C
    |(1 - xbar) / ((C + 1) * xbar)| + |-C / (C + 1)| + |β / ((C + 1) * xbar)| =
      1 + (β - 1) / ((C + 1) * xbar) ∧
    1 < 1 + (β - 1) / ((C + 1) * xbar) := by
  dsimp only
  set xbar := case176Equilibrium α β C
  have hβ : 0 < β := by linarith
  have hxbar_ge1 : 1 ≤ xbar := case176Equilibrium_ge_one_of_sum_ge hα hβ hC hsum
  have hxbar_pos : 0 < xbar := by linarith
  have hden_pos : 0 < (C + 1) * xbar := by positivity
  have h1 : (1 - xbar) / ((C + 1) * xbar) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
  have h2 : -C / (C + 1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have h3 : 0 < β / ((C + 1) * xbar) := div_pos hβ hden_pos
  rw [abs_of_nonpos h1, abs_of_neg h2, abs_of_pos h3]
  refine ⟨?_, ?_⟩
  · have hC1 : C + 1 ≠ 0 := by linarith
    field_simp [hC1, hxbar_pos.ne']
    ring
  · have : 0 < (β - 1) / ((C + 1) * xbar) := div_pos (by linarith) hden_pos
    linarith

/-! ## 4. Unnormalized 5-Parameter Scaling Equivalence (`y_n = (D / δ) x_n`) -/

theorem unnormalized_orbit_iff {α β δ C D : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hD : 0 < D) (x : ℕ → ℝ) :
    ((∀ n, 0 < x n) ∧
      ∀ n, x (n + 3) = (α + β * x (n + 2) + δ * x n) / (C * x (n + 1) + D * x n)) ↔
    IsPositiveCase176Orbit (α * D / δ ^ 2) (β / δ) (C / D) (fun n => (D / δ) * x n) := by
  have hscale : 0 < D / δ := div_pos hD hδ
  have hδne : δ ≠ 0 := hδ.ne'
  have hDne : D ≠ 0 := hD.ne'
  constructor
  · rintro ⟨hpos, hrec⟩
    refine ⟨fun n => mul_pos hscale (hpos n), fun n => ?_⟩
    unfold case176Step
    dsimp only
    rw [hrec n]
    have hx0 := hpos n
    have hx1 := hpos (n + 1)
    have hden1 : C * x (n + 1) + D * x n ≠ 0 := (by positivity : 0 < C * x (n + 1) + D * x n).ne'
    have hden2 : C / D * (D / δ * x (n + 1)) + D / δ * x n ≠ 0 :=
      (by positivity : 0 < C / D * (D / δ * x (n + 1)) + D / δ * x n).ne'
    field_simp [hδne, hDne, hden1, hden2]
  · rintro ⟨hypos, hyrec⟩
    have hpos : ∀ n, 0 < x n := by
      intro n
      have := hypos n
      exact pos_of_mul_pos_right this hscale.le
    refine ⟨hpos, fun n => ?_⟩
    have hn := hyrec n
    unfold case176Step at hn
    dsimp only at hn
    have hx0 := hpos n
    have hx1 := hpos (n + 1)
    have hden1 : C * x (n + 1) + D * x n ≠ 0 := (by positivity : 0 < C * x (n + 1) + D * x n).ne'
    have hden2 : C / D * (D / δ * x (n + 1)) + D / δ * x n ≠ 0 :=
      (by positivity : 0 < C / D * (D / δ * x (n + 1)) + D / δ * x n).ne'
    have key : D / δ * x (n + 3) =
        D / δ * ((α + β * x (n + 2) + δ * x n) / (C * x (n + 1) + D * x n)) := by
      rw [hn]
      field_simp [hδne, hDne, hden1, hden2]
    exact mul_left_cancel₀ hscale.ne' key

end Case176GlobalAttractor
