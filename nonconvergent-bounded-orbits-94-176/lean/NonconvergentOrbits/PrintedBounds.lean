/-
Formalization of Theorem 1, displays (3)–(6), of P. M. Knopf and Y. S. Huang,
"On the boundedness and local stability of x_{n+1} = (α + βx_n + x_{n-2})/(Cx_{n-1} + x_{n-2})",
J. Difference Equ. Appl. 13 (2007), no. 11, 1059–1063 (pp. 1060–1061).
-/
import NonconvergentOrbits.AbsorbingBox
import Mathlib.Tactic

/-!
Index convention inherited from `AbsorbingBox`: `x 0, x 1, x 2` are the printed
`x_{-2}, x_{-1}, x_0`, so the printed `x_j` is `x (j + 2)`, its fifth iterate (`j ≥ 5`) is
`x 7` (`n ≥ 7`), and its ninth iterate (`j ≥ 9`) is `x 11` (`n ≥ 11`).
-/

noncomputable section
namespace NonconvergentOrbits.PrintedBounds
open NonconvergentOrbits.AbsorbingBox

/-- `K` of display (3) in Knopf and Huang (2007), p. 1060. -/
def K (β C : ℝ) : ℝ := min (β / C ^ 2) (min C 1)
/-- `D` of display (4), p. 1060. -/
def Dc (α β C : ℝ) : ℝ := 2 * α / K β C + 2
/-- `E` of display (4), p. 1060. -/
def Ec (β C : ℝ) : ℝ := 2 * β / K β C
/-- The right side of display (5), p. 1060 (denoted `L` in the journal). -/
def U (α β C : ℝ) : ℝ := 2 * max ((α + β * Dc α β C) / K β C) (max (β * Ec β C / C) 1)

theorem K_pos {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) : 0 < K β C :=
  lt_min (by positivity) (lt_min hC one_pos)

theorem K_le {β C : ℝ} (hC : 0 < C) : K β C * C ^ 2 ≤ β ∧ K β C ≤ C ∧ K β C ≤ 1 := by
  refine ⟨?_, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have h := min_le_left (β / C ^ 2) (min C 1)
  rwa [le_div_iff₀ (by positivity)] at h

/-- The recurrence with the denominator cleared. -/
theorem step_eq {α β C : ℝ} {x : ℕ → ℝ} (hC : 0 < C)
    (hx : IsPositiveOrbit α β C x) (n : ℕ) :
    x (n + 3) * (C * x (n + 1) + x n) = α + β * x (n + 2) + x n := by
  have h := hx.2 n
  unfold step at h
  have h0 := hx.1 n
  have h1 := hx.1 (n + 1)
  have hd : C * x (n + 1) + x n ≠ 0 := (by positivity : (0:ℝ) < C * x (n + 1) + x n).ne'
  rw [h, div_mul_cancel₀ _ hd]

theorem three_core {α β C u v w p q : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hp : 0 < p)
    (h1 : p * (C * v + u) = α + β * w + u) (h2 : q * (C * w + v) = α + β * p + v) :
    K β C < C * q + p := by
  obtain ⟨k1, k2, k3⟩ := K_le (β := β) hC
  have key : K β C * ((C * v + u) * (C * w + v)) < (C * q + p) * ((C * v + u) * (C * w + v)) := by
    have e : (C * q + p) * ((C * v + u) * (C * w + v))
        = C * (α + β * p + v) * (C * v + u) + (α + β * w + u) * (C * w + v) := by
      rw [← h1, ← h2]; ring
    rw [e]
    have t1 : K β C * C ^ 2 * (v * w) ≤ β * (v * w) := mul_le_mul_of_nonneg_right k1 (by positivity)
    have t2 : K β C * (C * v ^ 2) ≤ C * (C * v ^ 2) := mul_le_mul_of_nonneg_right k2 (by positivity)
    have t3 : K β C * (C * u * w + u * v) ≤ 1 * (C * u * w + u * v) :=
      mul_le_mul_of_nonneg_right k3 (by positivity)
    have t4 : 0 < C * u * v := by positivity
    have t5 : 0 ≤ C * α * (C * v + u) + C * β * p * (C * v + u) + α * (C * w + v) + β * C * w ^ 2 := by
      positivity
    nlinarith
  exact lt_of_mul_lt_mul_right key (by positivity)

theorem four_core {α β k x1 x3 x4 den : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hk : 0 < k)
    (h3 : 0 < x3) (hden : k < den) (hx1 : x1 ≤ den)
    (e : x4 * den = α + β * x3 + x1) : x4 ≤ 2 * α / k + 2 + 2 * β / k * x3 := by
  have hb3 := mul_pos hβ h3
  have main : k * x4 ≤ α + k + β * x3 := by
    rcases le_or_gt x4 1 with h | h
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hden.le (sub_nonneg.mpr h.le)]
  have e2 : 2 * α / k + 2 + 2 * β / k * x3 = (2 * α + 2 * k + 2 * β * x3) / k := by
    field_simp
  rw [e2, le_div_iff₀ hk]
  nlinarith

theorem five_core {α β C k Dv Ev x2 x3 x4 x5 : ℝ} (hβ : 0 < β) (hC : 0 < C) (hk : 0 < k)
    (h2 : 0 < x2) (h3 : 0 < x3) (hden : k < C * x3 + x2) (h4 : x4 ≤ Dv + Ev * x3)
    (e : x5 * (C * x3 + x2) = α + β * x4 + x2) :
    x5 ≤ 2 * max ((α + β * Dv) / k) (max (β * Ev / C) 1) := by
  set M := max ((α + β * Dv) / k) (max (β * Ev / C) 1) with hM
  have m1 : α + β * Dv ≤ M * k := by
    have h := le_max_left ((α + β * Dv) / k) (max (β * Ev / C) 1)
    rwa [div_le_iff₀ hk] at h
  have m2 : β * Ev ≤ M * C := by
    have h := (le_max_left (β * Ev / C) 1).trans (le_max_right ((α + β * Dv) / k) _)
    rwa [div_le_iff₀ hC] at h
  have m3 : 1 ≤ M := (le_max_right (β * Ev / C) 1).trans (le_max_right _ _)
  have hd : 0 < C * x3 + x2 := by positivity
  have main : x5 * (C * x3 + x2) ≤ 2 * M * (C * x3 + x2) := by
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h4 hβ.le, mul_le_mul_of_nonneg_right m2 h3.le,
      mul_le_mul_of_nonneg_right m3 h2.le,
      mul_le_mul_of_nonneg_left hden.le (by linarith : (0:ℝ) ≤ M)]
  exact le_of_mul_le_mul_right main hd

/-- Display (3), p. 1060: `C x_{n+2} + x_{n+1} > K` for every `n ≥ 0`. -/
theorem printed_three {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) (m : ℕ) :
    K β C < C * x (m + 4) + x (m + 3) :=
  three_core hα hβ hC (hx.1 m) (hx.1 (m + 1)) (hx.1 (m + 2)) (hx.1 (m + 3))
    (step_eq hC hx m) (step_eq hC hx (m + 1))

/-- Display (4), p. 1060: `x_{n+4} ≤ D + E x_{n+3}` for every `n ≥ 0`. -/
theorem printed_four {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) (m : ℕ) :
    x (m + 6) ≤ Dc α β C + Ec β C * x (m + 5) := by
  have h4 := hx.1 (m + 4)
  exact four_core hα hβ (K_pos hβ hC) (hx.1 (m + 5)) (printed_three hα hβ hC hx m)
    (by nlinarith) (step_eq hC hx (m + 3))

/-- Display (5), p. 1060: `x_{n+5} ≤ 2 max((α+βD)/K, βE/C, 1)` for every `n ≥ 0`. -/
theorem printed_five {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) (m : ℕ) :
    x (m + 7) ≤ U α β C :=
  five_core hβ hC (K_pos hβ hC) (hx.1 (m + 4)) (hx.1 (m + 5))
    (printed_three hα hβ hC hx (m + 1)) (printed_four hα hβ hC hx m) (step_eq hC hx (m + 4))

/-- Upper bound of Theorem 1, p. 1060: `x_n ≤ U` for `n ≥ 5` (Lean index `≥ 7`). -/
theorem printed_upper {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) :
    ∀ n ≥ 7, x n ≤ U α β C := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, (Nat.sub_add_cancel hn).symm⟩
  exact printed_five hα hβ hC hx m

/-- The right side of display (6) in Knopf and Huang (2007), p. 1061:
`min(β²/(L C (C+1)), 1)` with `L = U`. -/
def journalLower (α β C : ℝ) : ℝ := min (β ^ 2 / (U α β C * C * (C + 1))) 1

theorem U_ge_two (α β C : ℝ) : 2 ≤ U α β C := by
  unfold U
  have h1 := le_max_right ((α + β * Dc α β C) / K β C) (max (β * Ec β C / C) 1)
  have h2 := le_max_right (β * Ec β C / C) 1
  linarith

theorem journalLower_pos {α β C : ℝ} (hβ : 0 < β) (hC : 0 < C) : 0 < journalLower α β C := by
  have hU : 0 < U α β C := by linarith [U_ge_two α β C]
  exact lt_min (div_pos (pow_pos hβ 2) (mul_pos (mul_pos hU hC) (by linarith))) one_pos

theorem journal_denominator {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) (m : ℕ) :
    C * x (m + 8) + x (m + 7) ≤ U α β C * (C + 1) := by
  have h1 : x (m + 7) ≤ U α β C := printed_five hα hβ hC hx m
  have h2 : x (m + 8) ≤ U α β C := printed_five hα hβ hC hx (m + 1)
  have h3 := mul_le_mul_of_nonneg_left h2 hC.le
  linarith

theorem journal_step {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) (m : ℕ) :
    β * x (m + 9) ≤ x (m + 10) * (U α β C * (C + 1)) := by
  have e : x (m + 10) * (C * x (m + 8) + x (m + 7)) = α + β * x (m + 9) + x (m + 7) :=
    step_eq hC hx (m + 7)
  have d := journal_denominator hα hβ hC hx m
  have h := mul_le_mul_of_nonneg_left d (hx.1 (m + 10)).le
  have h7 := hx.1 (m + 7)
  linarith

theorem journal_six {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) (m : ℕ) :
    journalLower α β C ≤ x (m + 11) := by
  have hU : 0 < U α β C := by linarith [U_ge_two α β C]
  have j0 := journalLower_pos (α := α) hβ hC
  have j1 : journalLower α β C * (U α β C * C * (C + 1)) ≤ β ^ 2 := by
    have h := min_le_left (β ^ 2 / (U α β C * C * (C + 1))) 1
    rwa [le_div_iff₀ (mul_pos (mul_pos hU hC) (by linarith))] at h
  have j2 : journalLower α β C ≤ 1 := min_le_right _ _
  have h8 := hx.1 (m + 8)
  have h9 := hx.1 (m + 9)
  have h10 := hx.1 (m + 10)
  have e : x (m + 11) * (C * x (m + 9) + x (m + 8)) = α + β * x (m + 10) + x (m + 8) :=
    step_eq hC hx (m + 8)
  have s := journal_step hα hβ hC hx m
  have a1 : β * (journalLower α β C * (C * x (m + 9))) ≤ β * (β * x (m + 10)) := by
    have t1 := mul_le_mul_of_nonneg_left s (mul_pos j0 hC).le
    have t2 := mul_le_mul_of_nonneg_right j1 h10.le
    linarith
  have a2 : journalLower α β C * (C * x (m + 9)) ≤ β * x (m + 10) := le_of_mul_le_mul_left a1 hβ
  have a3 := mul_le_mul_of_nonneg_right j2 h8.le
  have main : journalLower α β C * (C * x (m + 9) + x (m + 8))
      ≤ x (m + 11) * (C * x (m + 9) + x (m + 8)) := by
    rw [e]; linarith
  exact le_of_mul_le_mul_right main (by positivity)

/-- **Theorem 1 of Knopf and Huang (2007), pp. 1060–1061:** for every positive solution,
`x_n ≤ U` for all `n ≥ 5` (Lean index `≥ 7`) and `x_n ≥ journalLower > 0` for all `n ≥ 9`
(Lean index `≥ 11`). -/
theorem journal_theorem_one {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {x : ℕ → ℝ} (hx : IsPositiveOrbit α β C x) :
    0 < journalLower α β C ∧ (∀ n ≥ 7, x n ≤ U α β C) ∧ (∀ n ≥ 11, journalLower α β C ≤ x n) := by
  refine ⟨journalLower_pos hβ hC, printed_upper hα hβ hC hx, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, (Nat.sub_add_cancel hn).symm⟩
  exact journal_six hα hβ hC hx m

end NonconvergentOrbits.PrintedBounds
