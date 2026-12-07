/-
Equilibrium of `x_{n+1} = (β x_n + x_{n-2}) / (C x_{n-1} + x_{n-2})`
(equation #94 of Camouzis and Ladas, 2008, §5.94, p. 269).
-/
import Mathlib.Tactic

namespace NonconvergentOrbits.Case94

/-- On a positive constant sequence the right-hand side equals `(β+1)/(C+1)`. -/
theorem rhs_constant {β C x : ℝ} (hC : 0 < C) (hx : 0 < x) :
    (β * x + x) / (C * x + x) = (β + 1) / (C + 1) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- For `C > 0`, a positive number `x` is an equilibrium if and only if
`x = (β+1)/(C+1)`. -/
theorem equilibrium_iff {β C x : ℝ} (hC : 0 < C) (hx : 0 < x) :
    x = (β * x + x) / (C * x + x) ↔ x = (β + 1) / (C + 1) := by
  rw [rhs_constant hC hx]

/-- The equilibrium is positive when `β > 0` and `C > 0`. -/
theorem equilibrium_pos {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) : 0 < (β + 1) / (C + 1) := by
  positivity

/-- At `(β, C) = (5, 1/2)` the unique positive equilibrium is `4`. -/
theorem equilibrium_five_half {x : ℝ} (hx : 0 < x) :
    x = (5 * x + x) / ((1 / 2) * x + x) ↔ x = 4 := by
  rw [equilibrium_iff (by norm_num) hx]
  norm_num

/-- At `(β, C) = (5, 1/2)`, `(4, 4, 4)` is the unique fixed point of the 3D state map in `(0, ∞)³`. -/
theorem fixed_point_five_half {X : ℝ × ℝ × ℝ}
    (hX : 0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2) :
    (X.2.1, X.2.2, (5 * X.2.2 + X.1) / ((1 / 2) * X.2.1 + X.1)) = X ↔
      X = ((4 : ℝ), (4 : ℝ), (4 : ℝ)) := by
  rcases X with ⟨u, v, w⟩
  rcases hX with ⟨hu, _, _⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hvu, hwv, hf⟩
    have heq : (5 * u + u) / ((1 / 2) * u + u) = u := by
      rw [hwv, hvu] at hf
      exact hf
    have hu4 : u = 4 := (equilibrium_five_half hu).mp heq.symm
    exact ⟨hu4, hvu.trans hu4, hwv.trans (hvu.trans hu4)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- At `β = 5` and general `C > 0` the equilibrium is `6/(C+1)`. -/
theorem equilibrium_five {C x : ℝ} (hC : 0 < C) (hx : 0 < x) :
    x = (5 * x + x) / (C * x + x) ↔ x = 6 / (C + 1) := by
  rw [equilibrium_iff hC hx]
  norm_num

end NonconvergentOrbits.Case94
