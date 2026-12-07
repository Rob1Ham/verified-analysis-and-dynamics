import NonconvergentOrbits.Equilibrium
import NonconvergentOrbits.Linearization
import NonconvergentOrbits.Spectrum
import NonconvergentOrbits.Transversality
import NonconvergentOrbits.Lyapunov
import NonconvergentOrbits.PrintedBounds
import NonconvergentOrbits.Case176Exact
import NonconvergentOrbits.NonconvergenceDeduction

/-!
# Headline Statements: Nonconvergent Bounded Orbits in Rational Difference Equations `#94` and `#176`

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper occurs in any theorem signature below; `local notation` abbreviations
expand directly to pure Mathlib4 expressions.

## Summary of Main Theorems (Aligned with White-Paper Numbering)

1. **Shared Foundations (`§2`–`§3`):**
   * `uniform_eventual_absorbing_bounds` (`Theorem 2.1`; cf. Knopf and Huang 2007, Theorem 1, p. 1060):
     Every positive solution of `x_{n+1} = (α + β x_n + x_{n-2})/(C x_{n-1} + x_{n-2})`
     (`α ≥ 0, β > 0, C > 0`) enters a compact positive interval `[L, U] ⊂ (0, ∞)` depending only
     on `(α, β, C)` (`x_n ≤ U` from `n ≥ 5`, `L ≤ x_n` from `n ≥ 9` in printed indexing).
   * `shared_unit_circle_spectrum` (`Proposition 3.1`): The critical multipliers
     `λ, λ̄ = (2 ± i√5)/3 = e^{±i θ₀}` (`θ₀ = arccos(2/3)`) satisfy `‖λ‖ = ‖λ̄‖ = 1`,
     `λ^k ≠ 1` for `k = 1, 2, 3, 4` (and all `n ≥ 1`), and `Irrational (arccos(2/3)/(2π))`.
   * `herman_circle_lift_aperiodic` (`Lemma 2.7`, Herman 1979, Ch. II, Lemma 5.2, p. 24):
     Any degree-one circle lift `g : ℝ → ℝ` (`g(φ + 2π) = g(φ) + 2π`) whose rotation number `ρ`
     is irrational has no periodic point modulo `2πℤ`.

2. **Case `#94` (`α = 0`, `(β, C) = (5, 1/2)`, Camouzis–Ladas Conjecture 5.94.2, `§3` & `§5`):**
   * `equilibrium_and_boundary_case_94` (`Proposition 3.2`): Unique positive equilibrium
     `x̄(C) = 6/(C+1)` (`x̄(1/2) = 4`), unique 3D fixed point `(4, 4, 4) ∈ (0, ∞)³`, and
     stability boundary `Q(C) = 2(2C - 1)(C + 7)/(C + 1)²` (`Q < 0 ↔ C < 1/2`,
     `Q = 0 ↔ C = 1/2`).
   * `linearization_and_spectrum_case_94` (`Proposition 3.3`): Fréchet derivative
     `(-1/2, -1/3, 5/6)` at `(4, 4, 4)`, moving partials and characteristic polynomial,
     factorization `6z³ - 5z² + 2z + 3 = (2z + 1)(3z² - 4z + 3)`, and `‖-1/2‖ < 1`.
   * `transversality_case_94` (`Proposition 3.4`): `m(1/2) = 1`, `m'(1/2) = -40/207`,
     `ρ(1/2) = 1`, `ρ'(1/2) = -20/207`.
   * `taylor_and_lyapunov_case_94` (`Proposition 3.5`): Closed form `4 + ℓ/(1 + L)`, symmetric
     bilinear/trilinear Taylor forms, quartic remainder bound `≤ ‖h‖_∞⁴` on `|x|, |y| ≤ 1`,
     normalized eigenvectors, invertibility of `I - J₀` and `λ²I - J₀`, and Kuznetsov `(5.54)`
     first Lyapunov coefficient `d = -8291 / 1833192 < 0`.
   * `neimark_sacker_hypotheses_case_94` (`Theorem 1.1`): Complete bundled
     supercritical Neimark–Sacker hypothesis certificate for equation `#94` at `(β, C) = (5, 1/2)`.
   * `conjecture_5_94_2_conditional` (`Theorem 1.3`): Transparent conditional
     deduction proving 100% in Lean 4 that, granting the classical Marsden–McCracken (1976) /
     Herman (1979) supercritical invariant-curve and continuous-rotation-number existence
     principle on `(1/2 - δ, 1/2)`, for every `ε > 0` the set of `C ∈ (1/2 - ε, 1/2)` admitting
     positive bounded solutions converging neither to an equilibrium nor to any periodic sequence
     is **uncountable** (`¬ Set.Countable`).

3. **Case `#176` (`α > 0`, `(α, β, C) = (4/3, 11/3, 1/4)`, Camouzis–Ladas Conjecture 5.176.2, `§4`–`§5`):**
   * `equilibrium_and_boundary_case_176` (`Proposition 4.1`): Strictly positive `α = 4/3 > 0`,
     unique positive equilibrium `x̄(C) = (7 + √(61 + 12C))/(3(C + 1))` (`x̄(1/4) = 4`), unique
     3D fixed point `(4, 4, 4) ∈ (0, ∞)³`, and exact stability factorization
     `Q(C) = (4 - x̄(C))(x̄(C) + 1)` (`Q < 0 ↔ C < 1/4`, `Q = 0 ↔ C = 1/4`).
   * `linearization_and_spectrum_case_176` (`Proposition 4.2`): Fréchet derivative
     `(-3/5, -1/5, 11/15)` at `(4, 4, 4)`, moving partials and characteristic polynomial,
     factorization `15z³ - 11z² + 3z + 9 = (5z + 3)(3z² - 4z + 3)` sharing the exact same
     unit-circle pair `(2 ± i√5)/3`, and `‖-3/5‖ < 1`.
   * `transversality_case_176` (`Proposition 4.3`): `m(1/4) = 1`, `m'(1/4) = -5/18`,
     `ρ(1/4) = 1`, `ρ'(1/4) = -5/36`.
   * `taylor_and_lyapunov_case_176` (`Proposition 4.4`): Closed form `4 + ℓ₁/(1 + L₁)`, symmetric
     bilinear/trilinear Taylor forms, quartic remainder bound `≤ ‖h‖_∞⁴` on `|x|, |y| ≤ 1`,
     normalized eigenvectors, invertibility of `I - J₁` and `λ²I - J₁`, and Kuznetsov `(5.54)`
     first Lyapunov coefficient `d = -9587 / 2146176 < 0`.
   * `neimark_sacker_hypotheses_case_176` (`Theorem 1.2`): Complete bundled
     supercritical Neimark–Sacker hypothesis certificate for equation `#176` at
     `(α, β, C) = (4/3, 11/3, 1/4)`.
   * `conjecture_5_176_2_conditional` (`Theorem 1.3`): Transparent conditional
     deduction proving 100% in Lean 4 that, granting the classical Marsden–McCracken (1976) /
     Herman (1979) invariant-curve and continuous-rotation-number existence principle on
     `(1/4 - δ, 1/4)`, for every `ε > 0` the set of `C ∈ (1/4 - ε, 1/4)` admitting positive
     bounded solutions of `#176` at `(α, β) = (4/3, 11/3)` that converge neither to an
     equilibrium nor to any periodic sequence is **uncountable** (`¬ Set.Countable`).
-/

noncomputable section

open Matrix Set Filter Topology
open NonconvergentOrbits

/-- `i√5`. -/
local notation "s₀" => (Complex.I * ((Real.sqrt 5 : ℝ) : ℂ))

/-- The shared critical unit-circle multiplier `λ = (2 + i√5)/3`. -/
local notation "lam₀" => ((2 + Complex.I * ((Real.sqrt 5 : ℝ) : ℂ)) / 3)

/-- Its complex conjugate `λ̄ = (2 - i√5)/3`. -/
local notation "lamb₀" => ((2 - Complex.I * ((Real.sqrt 5 : ℝ) : ℂ)) / 3)

/-- Shared right eigenvector `q = (1, λ, λ²)`. -/
local notation "q₀" => (![1, lam₀, lam₀ ^ 2] : Fin 3 → ℂ)

/-- Jacobian of `F` at `(4, 4, 4)` for Case `#94` at `(β, C) = (5, 1/2)`. -/
local notation "J₉₄" => (!![0, 1, 0; 0, 0, 1; -1 / 2, -1 / 3, 5 / 6] : Matrix (Fin 3) (Fin 3) ℂ)

/-- Symmetric bilinear Taylor form of `f` at `(4, 4, 4)` for Case `#94` at `(β, C) = (5, 1/2)`. -/
local notation "B₉₄[" K "]" => (fun (x y : Fin 3 → K) =>
  (1 / 6 * x 0 * y 0 + 7 / 72 * (x 0 * y 1 + x 1 * y 0) - 5 / 36 * (x 0 * y 2 + x 2 * y 0)
    + 1 / 18 * x 1 * y 1 - 5 / 72 * (x 1 * y 2 + x 2 * y 1) : K))

/-- Symmetric trilinear Taylor form of `f` at `(4, 4, 4)` for Case `#94` at `(β, C) = (5, 1/2)`. -/
local notation "T₉₄[" K "]" => (fun (x y z : Fin 3 → K) =>
  (-(1 / 12) * x 0 * y 0 * z 0
    - 5 / 108 * (x 0 * y 0 * z 1 + x 0 * y 1 * z 0 + x 1 * y 0 * z 0)
    + 5 / 108 * (x 0 * y 0 * z 2 + x 0 * y 2 * z 0 + x 2 * y 0 * z 0)
    - 11 / 432 * (x 0 * y 1 * z 1 + x 1 * y 0 * z 1 + x 1 * y 1 * z 0)
    + 5 / 216 * (x 0 * y 1 * z 2 + x 0 * y 2 * z 1 + x 1 * y 0 * z 2 + x 1 * y 2 * z 0
        + x 2 * y 0 * z 1 + x 2 * y 1 * z 0)
    - 1 / 72 * x 1 * y 1 * z 1
    + 5 / 432 * (x 1 * y 1 * z 2 + x 1 * y 2 * z 1 + x 2 * y 1 * z 1) : K))

/-- Normalized adjoint eigenvector `p` for Case `#94` at `(β, C) = (5, 1/2)`. -/
local notation "p₉₄" =>
  (![11 / 46 - 2 / 115 * s₀, 8 / 23 + 13 / 230 * s₀, -6 / 23 + 21 / 115 * s₀] : Fin 3 → ℂ)

/-- Jacobian of `F` at `(4, 4, 4)` for Case `#176` at `(α, β, C) = (4/3, 11/3, 1/4)`. -/
local notation "J₁₇₆" => (!![0, 1, 0; 0, 0, 1; -3 / 5, -1 / 5, 11 / 15] : Matrix (Fin 3) (Fin 3) ℂ)

/-- Symmetric bilinear Taylor form of `f` at `(4, 4, 4)` for Case `#176` at `(4/3, 11/3, 1/4)`. -/
local notation "B₁₇₆[" K "]" => (fun (x y : Fin 3 → K) =>
  (6 / 25 * x 0 * y 0 + 7 / 100 * (x 0 * y 1 + x 1 * y 0) - 11 / 75 * (x 0 * y 2 + x 2 * y 0)
    + 1 / 50 * x 1 * y 1 - 11 / 300 * (x 1 * y 2 + x 2 * y 1) : K))

/-- Symmetric trilinear Taylor form of `f` at `(4, 4, 4)` for Case `#176` at `(4/3, 11/3, 1/4)`. -/
local notation "T₁₇₆[" K "]" => (fun (x y z : Fin 3 → K) =>
  (-(18 / 125) * x 0 * y 0 * z 0
    - 1 / 25 * (x 0 * y 0 * z 1 + x 0 * y 1 * z 0 + x 1 * y 0 * z 0)
    + 22 / 375 * (x 0 * y 0 * z 2 + x 0 * y 2 * z 0 + x 2 * y 0 * z 0)
    - 11 / 1000 * (x 0 * y 1 * z 1 + x 1 * y 0 * z 1 + x 1 * y 1 * z 0)
    + 11 / 750 * (x 0 * y 1 * z 2 + x 0 * y 2 * z 1 + x 1 * y 0 * z 2 + x 1 * y 2 * z 0
        + x 2 * y 0 * z 1 + x 2 * y 1 * z 0)
    - 3 / 1000 * x 1 * y 1 * z 1
    + 11 / 3000 * (x 1 * y 1 * z 2 + x 1 * y 2 * z 1 + x 2 * y 1 * z 1) : K))

/-- Normalized adjoint eigenvector `p` for Case `#176` at `(α, β, C) = (4/3, 11/3, 1/4)`. -/
local notation "p₁₇₆" =>
  (![29 / 108 - 13 / 540 * s₀, 25 / 81 + 53 / 810 * s₀, -25 / 108 + 19 / 108 * s₀] : Fin 3 → ℂ)

/-- Moving positive equilibrium `x̄(C) = (7 + √(61 + 12C))/(3(C + 1))` of `#176` at `(4/3, 11/3)`. -/
local notation "xbar₁₇₆[" C "]" => ((7 + Real.sqrt (61 + 12 * C)) / (3 * (C + 1)))

/-! ## 1. Shared Foundations -/

/-- **Theorem 2.1 (Uniform Eventual Absorbing Bounds; cf. Knopf and Huang 2007, Theorem 1, p. 1060):**
For every `α ≥ 0`, `β > 0`, `C > 0` there exist constants `0 < L` and `U` depending only on
`(α, β, C)` such that every positive solution of
`x_{n+1} = (α + β x_n + x_{n-2})/(C x_{n-1} + x_{n-2})` satisfies `x_n ≤ U` from printed index
`5` onward (`n ≥ 7`) and `L ≤ x_n` from printed index `9` onward (`n ≥ 11`). -/
theorem uniform_eventual_absorbing_bounds (α β C : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) :
    ∃ L U : ℝ, 0 < L ∧
      ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (∀ n, x (n + 3) = (α + β * x (n + 2) + x n) / (C * x (n + 1) + x n)) →
        (∀ n ≥ 7, x n ≤ U) ∧ (∀ n ≥ 11, L ≤ x n) := by
  refine ⟨PrintedBounds.journalLower α β C, PrintedBounds.U α β C,
    PrintedBounds.journalLower_pos hβ hC, ?_⟩
  intro x hpos hrec
  exact (PrintedBounds.journal_theorem_one hα hβ hC ⟨hpos, hrec⟩).2

/-- **Proposition 3.1 (Shared Unit-Circle Quadratic Spectrum `3z² - 4z + 3 = 0`):**
The complex conjugate roots `λ, λ̄ = (2 ± i√5)/3` have unit modulus, satisfy strong
non-resonance (`λ^k ≠ 1` for `k = 1, 2, 3, 4`) and `λ^n ≠ 1` for every `n ≥ 1`, and have
`λ = exp(i arccos(2/3))` with `Irrational (arccos(2/3)/(2π))`. -/
theorem shared_unit_circle_spectrum :
    (∀ z : ℂ, 3 * z ^ 2 - 4 * z + 3 = 3 * (z - lam₀) * (z - lamb₀)) ∧
    (‖(lam₀ : ℂ)‖ = 1 ∧ ‖(lamb₀ : ℂ)‖ = 1) ∧
    ((lam₀ : ℂ) ^ 1 ≠ 1 ∧ (lam₀ : ℂ) ^ 2 ≠ 1 ∧ (lam₀ : ℂ) ^ 3 ≠ 1 ∧ (lam₀ : ℂ) ^ 4 ≠ 1) ∧
    (∀ n : ℕ, 1 ≤ n → (lam₀ : ℂ) ^ n ≠ 1) ∧
    (lam₀ : ℂ) = Complex.exp ((Real.arccos (2 / 3) : ℝ) * Complex.I) ∧
    Irrational (Real.arccos (2 / 3) / (2 * Real.pi)) :=
  ⟨Case94.quadratic_factor, ⟨Case94.norm_lam, Case94.norm_lamb⟩, Case94.no_strong_resonance,
    Case94.lam_pow_ne_one, Case94.lam_eq_exp, Case94.irrational_angle⟩

/-- **Lemma 2.7 (Herman 1979, Ch. II, Lemma 5.2, p. 24 — Circle-Lift Aperiodicity):**
If a degree-one circle lift `g : ℝ → ℝ` (`g(φ + 2π) = g(φ) + 2π`) has irrational rotation limit
`ρ = lim_{n → ∞} (g^[n] φ - φ)/(2π n)`, then `g` has no periodic point modulo `2πℤ`. -/
theorem herman_circle_lift_aperiodic {g : ℝ → ℝ} {ρ : ℝ}
    (hper : ∀ φ : ℝ, g (φ + 2 * Real.pi) = g φ + 2 * Real.pi)
    (hrot : ∀ φ : ℝ, Tendsto (fun n : ℕ => (g^[n] φ - φ) / (2 * Real.pi * (n : ℝ))) atTop (𝓝 ρ))
    (hirr : Irrational ρ) :
    ∀ (φ : ℝ) (k : ℕ), 1 ≤ k → ∀ m : ℤ, g^[k] φ ≠ φ + 2 * Real.pi * (m : ℝ) :=
  fun φ k hk m => Deduction.lift_no_periodic_of_irrational hper hrot hirr φ k hk m

/-! ## 2. Case `#94` (`α = 0`, `(β, C) = (5, 1/2)`, Conjecture 5.94.2) -/

/-- **Proposition 3.2 (Equilibrium, 3D Fixed Point, and Stability Boundary for Case `#94`):**
For `β, C > 0`, the unique positive equilibrium of equation `#94` is `(β + 1)/(C + 1)`. At
`(β, C) = (5, 1/2)`, `(4, 4, 4)` is the unique fixed point of `F_C` in `(0, ∞)³`, and along
`β = 5` the linearized stability quantity (cf. Knopf and Huang 2007, Theorem 2) satisfies
`Q(C) = 2(2C - 1)(C + 7)/(C + 1)²`, which is negative iff `C < 1/2` and zero iff `C = 1/2`. -/
theorem equilibrium_and_boundary_case_94 :
    (∀ β C x : ℝ, 0 < C → 0 < x → (x = (β * x + x) / (C * x + x) ↔ x = (β + 1) / (C + 1))) ∧
    (∀ X : ℝ × ℝ × ℝ, (0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2) →
      ((X.2.1, X.2.2, (5 * X.2.2 + X.1) / ((1 / 2) * X.2.1 + X.1)) = X ↔
        X = ((4 : ℝ), (4 : ℝ), (4 : ℝ)))) ∧
    (∀ C : ℝ, 0 < C →
      C * (6 / (C + 1)) ^ 2 + (2 - 5) * (6 / (C + 1)) + 5 - 1
        = 2 * (2 * C - 1) * (C + 7) / (C + 1) ^ 2 ∧
      (C * (6 / (C + 1)) ^ 2 + (2 - 5) * (6 / (C + 1)) + 5 - 1 < 0 ↔ C < 1 / 2) ∧
      (C * (6 / (C + 1)) ^ 2 + (2 - 5) * (6 / (C + 1)) + 5 - 1 = 0 ↔ C = 1 / 2)) :=
  ⟨fun _ _ _ hC hx => Case94.equilibrium_iff hC hx,
    fun _ hX => Case94.fixed_point_five_half hX,
    fun _ hC => ⟨Case94.discriminant_quantity hC, Case94.discriminant_quantity_sign hC⟩⟩

/-- **Proposition 3.3 (Linearization and Characteristic Roots for Case `#94`):**
Fréchet derivative at `(4, 4, 4)`, moving linearization along `β = 5, C > 0`, characteristic
polynomial factorization `6z³ - 5z² + 2z + 3 = (2z + 1)(3z² - 4z + 3)`, roots `-1/2, λ, λ̄`,
and `‖-1/2‖ < 1`. -/
theorem linearization_and_spectrum_case_94 :
    (∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      (∀ x y z : ℝ, L (x, y, z) = -(1 / 2) * x - (1 / 3) * y + (5 / 6) * z) ∧
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => (5 * p.2.2 + p.1) / ((1 / 2) * p.2.1 + p.1)) L
        ((4 : ℝ), (4 : ℝ), (4 : ℝ))) ∧
    (∀ C : ℝ, 0 < C →
      (HasDerivAt (fun u : ℝ => (5 * (6 / (C + 1)) + u) / (C * (6 / (C + 1)) + u))
          ((C - 5) / (6 * (C + 1))) (6 / (C + 1)) ∧
        HasDerivAt (fun v : ℝ => (5 * (6 / (C + 1)) + 6 / (C + 1)) / (C * v + 6 / (C + 1)))
          (-C / (C + 1)) (6 / (C + 1)) ∧
        HasDerivAt (fun w : ℝ => (5 * w + 6 / (C + 1)) / (C * (6 / (C + 1)) + 6 / (C + 1)))
          (5 / 6) (6 / (C + 1))) ∧
      ∀ z : ℂ, (6 * (C + 1) : ℂ) * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          !![0, 1, 0; 0, 0, 1;
            (((C - 5) / (6 * (C + 1)) : ℝ) : ℂ), ((-C / (C + 1) : ℝ) : ℂ),
            ((5 / 6 : ℝ) : ℂ)]).det
        = 6 * (C + 1) * z ^ 3 - 5 * (C + 1) * z ^ 2 + 6 * C * z + (5 - C)) ∧
    (∀ z : ℂ, 6 * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄).det
      = 6 * z ^ 3 - 5 * z ^ 2 + 2 * z + 3) ∧
    (∀ z : ℂ, 6 * z ^ 3 - 5 * z ^ 2 + 2 * z + 3 = (2 * z + 1) * (3 * z ^ 2 - 4 * z + 3)) ∧
    (∀ z : ℂ, 6 * z ^ 3 - 5 * z ^ 2 + 2 * z + 3 = 0 ↔ z = -1 / 2 ∨ z = lam₀ ∨ z = lamb₀) ∧
    ‖(-1 / 2 : ℂ)‖ < 1 := by
  refine ⟨Case94.hasFDerivAt_rhs, fun C hC => ⟨?_, ?_⟩, Case94.charpoly_five_half,
    Case94.factorization, Case94.roots_iff, Case94.norm_real_root⟩
  · have h51 : (5 : ℝ) + 1 = 6 := by norm_num
    have h1 := Case94.hasDerivAt_u (β := 5) (C := C) (by norm_num) hC
    have h2 := Case94.hasDerivAt_v (β := 5) (C := C) (by norm_num) hC
    have h3 := Case94.hasDerivAt_w (β := 5) (C := C) (by norm_num) hC
    rw [h51] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · intro z
    have h51 : (5 : ℝ) + 1 = 6 := by norm_num
    have hz := Case94.charpoly_five_matrix hC z
    rw [h51] at hz
    exact hz

/-- **Proposition 3.4 (Transversality for Case `#94` at `C = 1/2`):**
Squared modulus `m(1/2) = 1`, `m'(1/2) = -40/207` and modulus `ρ(1/2) = 1`, `ρ'(1/2) = -20/207`
for the non-real characteristic roots near `C = 1/2`. -/
theorem transversality_case_94 :
    (∃ m : ℝ → ℝ,
      m (1 / 2) = 1 ∧ HasDerivAt m (-40 / 207) (1 / 2) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ),
        (∃ z : ℂ, z.im ≠ 0 ∧
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0 →
          Complex.normSq z = m C) ∧
    (∃ ρ : ℝ → ℝ,
      ρ (1 / 2) = 1 ∧ HasDerivAt ρ (-20 / 207) (1 / 2) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ),
        (∃ z : ℂ, z.im ≠ 0 ∧
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0 →
          ‖z‖ = ρ C) :=
  ⟨Case94.transversality_modulus, Case94.transversality_norm⟩

/-- **Proposition 3.5 (Taylor Expansion, Normalized Eigenvectors, and First Lyapunov Coefficient
for Case `#94` at `(β, C) = (5, 1/2)`):**
Closed form `4 + ℓ/(1 + L)`, symmetry of `B₉₄` and `T₉₄`, exact quartic remainder identity and
bound `≤ ‖h‖_∞⁴` on `|x|, |y| ≤ 1`, normalized eigenvectors `q₀, p₉₄`, non-vanishing resolvent
determinants, and Kuznetsov `(5.54)` value `d = -8291 / 1833192 < 0`. -/
theorem taylor_and_lyapunov_case_94 :
    (∀ x y z : ℝ, 6 + x + y / 2 ≠ 0 →
      (5 * (4 + z) + (4 + x)) / ((1 / 2) * (4 + y) + (4 + x))
        = 4 + (-(1 / 2) * x - (1 / 3) * y + (5 / 6) * z) / (1 + (2 * x + y) / 12)) ∧
    (∀ x y z : Fin 3 → ℂ,
      B₉₄[ℂ] x y = B₉₄[ℂ] y x ∧ T₉₄[ℂ] x y z = T₉₄[ℂ] y x z ∧ T₉₄[ℂ] x y z = T₉₄[ℂ] x z y) ∧
    (∀ x y z : ℝ, 6 + x + y / 2 ≠ 0 →
      (5 * (4 + z) + (4 + x)) / ((1 / 2) * (4 + y) + (4 + x))
        = 4 + (-(1 / 2) * x - (1 / 3) * y + (5 / 6) * z)
          + (1 / 2) * B₉₄[ℝ] ![x, y, z] ![x, y, z]
          + (1 / 6) * T₉₄[ℝ] ![x, y, z] ![x, y, z] ![x, y, z]
          + (x ^ 4 / 72 + 13 * x ^ 3 * y / 432 - 5 * x ^ 3 * z / 216 + 7 * x ^ 2 * y ^ 2 / 288
              - 5 * x ^ 2 * y * z / 144 + 5 * x * y ^ 3 / 576 - 5 * x * y ^ 2 * z / 288
              + y ^ 4 / 864 - 5 * y ^ 3 * z / 1728) / (6 + x + y / 2)) ∧
    (∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      |(x ^ 4 / 72 + 13 * x ^ 3 * y / 432 - 5 * x ^ 3 * z / 216 + 7 * x ^ 2 * y ^ 2 / 288
          - 5 * x ^ 2 * y * z / 144 + 5 * x * y ^ 3 / 576 - 5 * x * y ^ 2 * z / 288
          + y ^ 4 / 864 - 5 * y ^ 3 * z / 1728) / (6 + x + y / 2)|
        ≤ (max |x| (max |y| |z|)) ^ 4) ∧
    (J₉₄ *ᵥ q₀ = (lam₀ : ℂ) • q₀ ∧ J₉₄ᵀ *ᵥ p₉₄ = star (lam₀ : ℂ) • p₉₄ ∧ star p₉₄ ⬝ᵥ q₀ = 1) ∧
    (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄).det ≠ 0 ∧
      (((lam₀ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄).det ≠ 0) ∧
    ((1 / 2 : ℝ) * (star (lam₀ : ℂ) *
        (star p₉₄ ⬝ᵥ ![0, 0, T₉₄[ℂ] q₀ q₀ (star q₀)]
          + 2 * (star p₉₄ ⬝ᵥ ![0, 0, B₉₄[ℂ] q₀
              (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄)⁻¹ *ᵥ ![0, 0, B₉₄[ℂ] q₀ (star q₀)])])
          + star p₉₄ ⬝ᵥ ![0, 0, B₉₄[ℂ] (star q₀)
              ((((lam₀ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄)⁻¹
                *ᵥ ![0, 0, B₉₄[ℂ] q₀ q₀])])).re
      = -8291 / 1833192) := by
  refine ⟨Case94.rhs_closed_form,
    fun x y z => ⟨Case94.secondForm_comm x y, Case94.thirdForm_comm12 x y z,
      Case94.thirdForm_comm23 x y z⟩,
    Case94.taylor_identity, Case94.taylor_remainder_bound,
    ⟨Case94.A_mulVec_q, ?_, Case94.p_dot_q⟩,
    ⟨by rw [show ((1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄).det = 1 from Case94.det_one_sub_A];
        exact one_ne_zero, Case94.det_lam_sq_sub_A_ne⟩,
    Case94.lyapunov_coefficient⟩
  have h := Case94.At_mulVec_p
  rw [← Case94.star_lam] at h
  exact h

/-- **Theorem 1.1 (Complete Supercritical Neimark–Sacker Hypothesis Package for
Equation `#94` at `(β, C) = (5, 1/2)`):**
Unconditional machine-checked verification of all spectral, non-resonance, transversality
(`m'(1/2) = -40/207`), Taylor, eigenvector, supercritical Lyapunov (`d = -8291/1833192 < 0`),
and uniform positive boundedness hypotheses for equation `#94` at `(β, C) = (5, 1/2)`. -/
theorem neimark_sacker_hypotheses_case_94 :
    -- (a) unique 3D positive fixed point (4, 4, 4)
    (∀ X : ℝ × ℝ × ℝ, (0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2) →
      ((X.2.1, X.2.2, (5 * X.2.2 + X.1) / ((1 / 2) * X.2.1 + X.1)) = X ↔
        X = ((4 : ℝ), (4 : ℝ), (4 : ℝ)))) ∧
    -- (b) Fréchet derivative and characteristic polynomial
    (∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      (∀ x y z : ℝ, L (x, y, z) = -(1 / 2) * x - (1 / 3) * y + (5 / 6) * z) ∧
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => (5 * p.2.2 + p.1) / ((1 / 2) * p.2.1 + p.1)) L
        ((4 : ℝ), (4 : ℝ), (4 : ℝ))) ∧
    (∀ z : ℂ, 6 * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄).det
      = 6 * z ^ 3 - 5 * z ^ 2 + 2 * z + 3) ∧
    -- (c) roots, unit modulus, non-resonance, irrational rotation angle
    (∀ z : ℂ, 6 * z ^ 3 - 5 * z ^ 2 + 2 * z + 3 = 0 ↔ z = -1 / 2 ∨ z = lam₀ ∨ z = lamb₀) ∧
    (‖(lam₀ : ℂ)‖ = 1 ∧ ‖(lamb₀ : ℂ)‖ = 1) ∧
    ((lam₀ : ℂ) ^ 1 ≠ 1 ∧ (lam₀ : ℂ) ^ 2 ≠ 1 ∧ (lam₀ : ℂ) ^ 3 ≠ 1 ∧ (lam₀ : ℂ) ^ 4 ≠ 1) ∧
    ((lam₀ : ℂ) = Complex.exp ((Real.arccos (2 / 3) : ℝ) * Complex.I) ∧
      Irrational (Real.arccos (2 / 3) / (2 * Real.pi))) ∧
    -- (d) stable real multiplier
    ‖(-1 / 2 : ℂ)‖ < 1 ∧
    -- (e) transversality along C near 1/2
    (∃ m : ℝ → ℝ,
      m (1 / 2) = 1 ∧ HasDerivAt m (-40 / 207) (1 / 2) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ),
        (∃ z : ℂ, z.im ≠ 0 ∧
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0 →
          Complex.normSq z = m C) ∧
    -- (f) Taylor forms, quartic remainder bound, eigenvectors, invertibility, and d = -8291/1833192
    (∀ x y z : ℝ, 6 + x + y / 2 ≠ 0 →
      (5 * (4 + z) + (4 + x)) / ((1 / 2) * (4 + y) + (4 + x))
        = 4 + (-(1 / 2) * x - (1 / 3) * y + (5 / 6) * z)
          + (1 / 2) * B₉₄[ℝ] ![x, y, z] ![x, y, z]
          + (1 / 6) * T₉₄[ℝ] ![x, y, z] ![x, y, z] ![x, y, z]
          + (x ^ 4 / 72 + 13 * x ^ 3 * y / 432 - 5 * x ^ 3 * z / 216 + 7 * x ^ 2 * y ^ 2 / 288
              - 5 * x ^ 2 * y * z / 144 + 5 * x * y ^ 3 / 576 - 5 * x * y ^ 2 * z / 288
              + y ^ 4 / 864 - 5 * y ^ 3 * z / 1728) / (6 + x + y / 2)) ∧
    (∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      |(x ^ 4 / 72 + 13 * x ^ 3 * y / 432 - 5 * x ^ 3 * z / 216 + 7 * x ^ 2 * y ^ 2 / 288
          - 5 * x ^ 2 * y * z / 144 + 5 * x * y ^ 3 / 576 - 5 * x * y ^ 2 * z / 288
          + y ^ 4 / 864 - 5 * y ^ 3 * z / 1728) / (6 + x + y / 2)|
        ≤ (max |x| (max |y| |z|)) ^ 4) ∧
    (J₉₄ *ᵥ q₀ = (lam₀ : ℂ) • q₀ ∧ J₉₄ᵀ *ᵥ p₉₄ = star (lam₀ : ℂ) • p₉₄ ∧ star p₉₄ ⬝ᵥ q₀ = 1) ∧
    ((1 / 2 : ℝ) * (star (lam₀ : ℂ) *
        (star p₉₄ ⬝ᵥ ![0, 0, T₉₄[ℂ] q₀ q₀ (star q₀)]
          + 2 * (star p₉₄ ⬝ᵥ ![0, 0, B₉₄[ℂ] q₀
              (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄)⁻¹ *ᵥ ![0, 0, B₉₄[ℂ] q₀ (star q₀)])])
          + star p₉₄ ⬝ᵥ ![0, 0, B₉₄[ℂ] (star q₀)
              ((((lam₀ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄)⁻¹
                *ᵥ ![0, 0, B₉₄[ℂ] q₀ q₀])])).re
      = -8291 / 1833192) ∧
    (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄).det ≠ 0 ∧
      (((lam₀ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₉₄).det ≠ 0) ∧
    -- (g) moving equilibrium characteristic polynomial and uniform boundedness for all C > 0
    (∀ C : ℝ, 0 < C →
      (HasDerivAt (fun u : ℝ => (5 * (6 / (C + 1)) + u) / (C * (6 / (C + 1)) + u))
          ((C - 5) / (6 * (C + 1))) (6 / (C + 1)) ∧
        HasDerivAt (fun v : ℝ => (5 * (6 / (C + 1)) + 6 / (C + 1)) / (C * v + 6 / (C + 1)))
          (-C / (C + 1)) (6 / (C + 1)) ∧
        HasDerivAt (fun w : ℝ => (5 * w + 6 / (C + 1)) / (C * (6 / (C + 1)) + 6 / (C + 1)))
          (5 / 6) (6 / (C + 1))) ∧
      ∀ z : ℂ, (6 * (C + 1) : ℂ) * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          !![0, 1, 0; 0, 0, 1;
            (((C - 5) / (6 * (C + 1)) : ℝ) : ℂ), ((-C / (C + 1) : ℝ) : ℂ),
            ((5 / 6 : ℝ) : ℂ)]).det
        = 6 * (C + 1) * z ^ 3 - 5 * (C + 1) * z ^ 2 + 6 * C * z + (5 - C)) ∧
    (∀ C : ℝ, 0 < C → ∃ L U : ℝ, 0 < L ∧
      ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (∀ n, x (n + 3) = (5 * x (n + 2) + x n) / (C * x (n + 1) + x n)) →
        ∀ n ≥ 11, L ≤ x n ∧ x n ≤ U) := by
  refine ⟨equilibrium_and_boundary_case_94.2.1,
    linearization_and_spectrum_case_94.1,
    linearization_and_spectrum_case_94.2.2.1,
    linearization_and_spectrum_case_94.2.2.2.2.1,
    shared_unit_circle_spectrum.2.1,
    shared_unit_circle_spectrum.2.2.1,
    ⟨shared_unit_circle_spectrum.2.2.2.2.1, shared_unit_circle_spectrum.2.2.2.2.2⟩,
    linearization_and_spectrum_case_94.2.2.2.2.2,
    transversality_case_94.1,
    taylor_and_lyapunov_case_94.2.2.1,
    taylor_and_lyapunov_case_94.2.2.2.1,
    taylor_and_lyapunov_case_94.2.2.2.2.1,
    taylor_and_lyapunov_case_94.2.2.2.2.2.2,
    taylor_and_lyapunov_case_94.2.2.2.2.2.1,
    linearization_and_spectrum_case_94.2.1,
    ?_⟩
  intro C hC
  obtain ⟨L, U, hL, h⟩ := uniform_eventual_absorbing_bounds 0 5 C le_rfl (by norm_num) hC
  refine ⟨L, U, hL, fun x hpos hrec n hn => ?_⟩
  have h' := h x hpos (fun k => by rw [hrec k]; ring)
  exact ⟨h'.2 n hn, h'.1 n (by omega)⟩

/-- **Theorem 1.3 (Camouzis–Ladas Conjecture 5.94.2 — Conditional Resolution via
Invariant Curves and Irrational Rotation Numbers):**
Given (from Marsden and McCracken 1976, Theorems 2.1 & 6.2, and Herman 1979, Ch. II, Props. 2.3,
2.7, 5.3, applied to the verified hypotheses `neimark_sacker_hypotheses_case_94`) a half-open
interval `(1/2 - δ, 1/2]` (`δ > 0`) carrying nonempty compact forward-invariant subsets
`Γ C ⊆ (0, ∞)³` for `C ∈ (1/2 - δ, 1/2)` and a continuous rotation-number map `ρ : ℝ → ℝ` on
`(1/2 - δ, 1/2]` with `ρ(1/2) = arccos(2/3)/(2π)` such that `Irrational (ρ C)` implies `F_C` has
no periodic point on `Γ C`, for **every** `ε > 0` the set of parameters `C ∈ (1/2 - ε, 1/2)` for
which `x_{n+1} = (5 x_n + x_{n-2})/(C x_{n-1} + x_{n-2})` admits positive, uniformly bounded
solutions converging neither to a constant nor to any periodic sequence is **uncountable**. -/
theorem conjecture_5_94_2_conditional
    {δ : ℝ} (hδ : 0 < δ)
    {Γ : ℝ → Set (ℝ × ℝ × ℝ)} {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Ioc (1 / 2 - δ) (1 / 2)))
    (hρ_lim : ρ (1 / 2) = Real.arccos (2 / 3) / (2 * Real.pi))
    (hΓ : ∀ C ∈ Ioo (1 / 2 - δ) (1 / 2),
      (Γ C).Nonempty ∧ IsCompact (Γ C) ∧
      Γ C ⊆ {X : ℝ × ℝ × ℝ | 0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2} ∧
      (∀ X ∈ Γ C, (X.2.1, X.2.2, (5 * X.2.2 + X.1) / (C * X.2.1 + X.1)) ∈ Γ C) ∧
      (Irrational (ρ C) → ∀ X ∈ Γ C, ∀ k : ℕ, 1 ≤ k →
        (fun Y : ℝ × ℝ × ℝ => (Y.2.1, Y.2.2, (5 * Y.2.2 + Y.1) / (C * Y.2.1 + Y.1)))^[k] X ≠ X))
    (ε : ℝ) (hε : 0 < ε) :
    ¬ Set.Countable {C ∈ Ioo (1 / 2 - ε) (1 / 2) |
        ∃ x : ℕ → ℝ,
          (∀ n, 0 < x n) ∧
          (∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M) ∧
          (∀ n, x (n + 3) = (5 * x (n + 2) + x n) / (C * x (n + 1) + x n)) ∧
          (∀ c : ℝ, ¬ Tendsto x atTop (𝓝 c)) ∧
          (∀ p : ℕ → ℝ, (∃ k ≥ 1, Function.Periodic p k) →
            ¬ Tendsto (fun n => x n - p n) atTop (𝓝 0))} := by
  have hstep : ∀ C : ℝ,
      (fun Y : ℝ × ℝ × ℝ => (Y.2.1, Y.2.2, (5 * Y.2.2 + Y.1) / (C * Y.2.1 + Y.1))) =
        Deduction.stateMap 0 5 C := by
    intro C; funext Y; unfold Deduction.stateMap; ring_nf
  have hΓ' : ∀ C ∈ Ioo (1 / 2 - δ) (1 / 2),
      (Γ C).Nonempty ∧ IsCompact (Γ C) ∧ Γ C ⊆ Deduction.posOctant ∧
      (∀ X ∈ Γ C, Deduction.stateMap 0 5 C X ∈ Γ C) ∧
      (Irrational (ρ C) → ∀ X ∈ Γ C, ∀ k : ℕ, 1 ≤ k → (Deduction.stateMap 0 5 C)^[k] X ≠ X) := by
    intro C hC
    obtain ⟨hne, hcomp, hsub, hinv, hnoper⟩ := hΓ C hC
    refine ⟨hne, hcomp, hsub, ?_, ?_⟩
    · intro X hX; rw [← hstep C]; exact hinv X hX
    · intro hirr X hX k hk; rw [← hstep C]; exact hnoper hirr X hX k hk
  have hmain := Deduction.uncountable_nonconvergent_parameters
    (α := 0) (β := 5) (Cstar := 1 / 2) le_rfl (by norm_num) (by norm_num)
    hδ hρ_cont hρ_lim hΓ' ε hε
  intro hcnt
  apply hmain
  refine Countable.mono ?_ hcnt
  rintro C ⟨hC_Ioo, x, hpos, hbnd, hrec, hnoc, hnoper⟩
  refine ⟨hC_Ioo, x, hpos, hbnd, fun n => ?_, hnoc, hnoper⟩
  have hn := hrec n
  rw [zero_add] at hn
  exact hn

/-! ## 3. Case `#176` (`α > 0`, `(α, β, C) = (4/3, 11/3, 1/4)`, Conjecture 5.176.2) -/

/-- **Proposition 4.1 (Equilibrium, 3D Fixed Point, and Stability Factorization for Case `#176` at
`(α, β) = (4/3, 11/3)`):**
Strictly positive `α = 4/3 > 0`, unique positive equilibrium
`x̄(C) = (7 + √(61 + 12C))/(3(C + 1))` for `C > 0` (`x̄(1/4) = 4`), unique 3D fixed point
`(4, 4, 4) ∈ (0, ∞)³` at `C = 1/4`, and stability boundary quantity
`Q(C) = (4 - x̄(C))(x̄(C) + 1)` (`Q < 0 ↔ C < 1/4`, `Q = 0 ↔ C = 1/4`). -/
theorem equilibrium_and_boundary_case_176 :
    (0 : ℝ) < 4 / 3 ∧
    (∀ C x : ℝ, 0 < C → 0 < x →
      (x = (4 / 3 + (11 / 3) * x + x) / (C * x + x) ↔ x = xbar₁₇₆[C])) ∧
    xbar₁₇₆[(1 / 4 : ℝ)] = 4 ∧
    (∀ X : ℝ × ℝ × ℝ, (0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2) →
      ((X.2.1, X.2.2, (4 / 3 + (11 / 3) * X.2.2 + X.1) / ((1 / 4) * X.2.1 + X.1)) = X ↔
        X = ((4 : ℝ), (4 : ℝ), (4 : ℝ)))) ∧
    (∀ C : ℝ, 0 < C →
      C * (xbar₁₇₆[C]) ^ 2 + (2 - 11 / 3) * xbar₁₇₆[C] + (11 / 3 - 1)
        = (4 - xbar₁₇₆[C]) * (xbar₁₇₆[C] + 1) ∧
      (C * (xbar₁₇₆[C]) ^ 2 + (2 - 11 / 3) * xbar₁₇₆[C] + (11 / 3 - 1) < 0 ↔ C < 1 / 4) ∧
      (C * (xbar₁₇₆[C]) ^ 2 + (2 - 11 / 3) * xbar₁₇₆[C] + (11 / 3 - 1) = 0 ↔ C = 1 / 4)) :=
  ⟨by norm_num,
    fun _ _ hC hx => Case176.equilibrium_iff hC hx,
    Case176.xbar_at_quarter,
    fun _ hX => Case176.fixed_point_quarter hX,
    fun _ hC => ⟨Case176.discriminant_quantity hC, Case176.discriminant_quantity_sign hC⟩⟩

/-- **Proposition 4.2 (Linearization and Shared Unit-Circle Spectrum for Case `#176` at
`(α, β, C) = (4/3, 11/3, 1/4)`):**
Fréchet derivative `(-3/5, -1/5, 11/15)` at `(4, 4, 4)`, moving linearization along `C > 0`,
characteristic polynomial factorization `15z³ - 11z² + 3z + 9 = (5z + 3)(3z² - 4z + 3)` with
roots `-3/5, λ, λ̄`, and `‖-3/5‖ < 1`. -/
theorem linearization_and_spectrum_case_176 :
    (∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      (∀ x y z : ℝ, L (x, y, z) = -(3 / 5) * x - (1 / 5) * y + (11 / 15) * z) ∧
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => (4 / 3 + (11 / 3) * p.2.2 + p.1) / ((1 / 4) * p.2.1 + p.1)) L
        ((4 : ℝ), (4 : ℝ), (4 : ℝ))) ∧
    (∀ C : ℝ, 0 < C →
      (HasDerivAt (fun u : ℝ => (4 / 3 + (11 / 3) * xbar₁₇₆[C] + u) / (C * xbar₁₇₆[C] + u))
          ((1 - xbar₁₇₆[C]) / ((C + 1) * xbar₁₇₆[C])) xbar₁₇₆[C] ∧
        HasDerivAt (fun v : ℝ =>
            (4 / 3 + (11 / 3) * xbar₁₇₆[C] + xbar₁₇₆[C]) / (C * v + xbar₁₇₆[C]))
          (-C / (C + 1)) xbar₁₇₆[C] ∧
        HasDerivAt (fun w : ℝ =>
            (4 / 3 + (11 / 3) * w + xbar₁₇₆[C]) / (C * xbar₁₇₆[C] + xbar₁₇₆[C]))
          (11 / (3 * (C + 1) * xbar₁₇₆[C])) xbar₁₇₆[C]) ∧
      ∀ z : ℂ, ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          !![0, 1, 0; 0, 0, 1;
            (((1 - xbar₁₇₆[C]) / ((C + 1) * xbar₁₇₆[C]) : ℝ) : ℂ),
            ((-C / (C + 1) : ℝ) : ℂ),
            ((11 / (3 * (C + 1) * xbar₁₇₆[C]) : ℝ) : ℂ)]).det
        = ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
          + ((3 * C * xbar₁₇₆[C] : ℝ) : ℂ) * z + ((3 * (xbar₁₇₆[C] - 1) : ℝ) : ℂ)) ∧
    (∀ z : ℂ, 15 * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆).det
      = 15 * z ^ 3 - 11 * z ^ 2 + 3 * z + 9) ∧
    (∀ z : ℂ, 15 * z ^ 3 - 11 * z ^ 2 + 3 * z + 9 = (5 * z + 3) * (3 * z ^ 2 - 4 * z + 3)) ∧
    (∀ z : ℂ, 15 * z ^ 3 - 11 * z ^ 2 + 3 * z + 9 = 0 ↔ z = -3 / 5 ∨ z = lam₀ ∨ z = lamb₀) ∧
    ‖(-3 / 5 : ℂ)‖ < 1 :=
  ⟨Case176.hasFDerivAt_rhs,
    fun _ hC => ⟨Case176.partial_derivatives hC, Case176.charpoly_moving hC⟩,
    Case176.charpoly_quarter,
    Case176.factorization,
    Case176.roots_iff,
    Case176.norm_real_root⟩

/-- **Proposition 4.3 (Transversality for Case `#176` at `(α, β, C) = (4/3, 11/3, 1/4)`):**
Squared modulus `m(1/4) = 1`, `m'(1/4) = -5/18` and modulus `ρ(1/4) = 1`, `ρ'(1/4) = -5/36`
for the non-real characteristic roots near `C = 1/4`. -/
theorem transversality_case_176 :
    (∃ m : ℝ → ℝ,
      m (1 / 4) = 1 ∧ HasDerivAt m (-5 / 18) (1 / 4) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), 0 < C ∧
        (∃ z : ℂ, z.im ≠ 0 ∧
          ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar₁₇₆[C] : ℝ) : ℂ) * z + ((3 * (xbar₁₇₆[C] - 1) : ℝ) : ℂ) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar₁₇₆[C] : ℝ) : ℂ) * z + ((3 * (xbar₁₇₆[C] - 1) : ℝ) : ℂ) = 0 →
          Complex.normSq z = m C) ∧
    (∃ ρ : ℝ → ℝ,
      ρ (1 / 4) = 1 ∧ HasDerivAt ρ (-5 / 36) (1 / 4) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), 0 < C ∧
        (∃ z : ℂ, z.im ≠ 0 ∧
          ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar₁₇₆[C] : ℝ) : ℂ) * z + ((3 * (xbar₁₇₆[C] - 1) : ℝ) : ℂ) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar₁₇₆[C] : ℝ) : ℂ) * z + ((3 * (xbar₁₇₆[C] - 1) : ℝ) : ℂ) = 0 →
          ‖z‖ = ρ C) :=
  ⟨Case176.transversality_modulus, Case176.transversality_norm⟩

/-- **Proposition 4.4 (Taylor Expansion, Normalized Eigenvectors, and First Lyapunov Coefficient
for Case `#176` at `(α, β, C) = (4/3, 11/3, 1/4)`):**
Closed form `4 + ℓ₁/(1 + L₁)`, symmetry of `B₁₇₆` and `T₁₇₆`, exact quartic remainder identity
and bound `≤ ‖h‖_∞⁴` on `|x|, |y| ≤ 1`, normalized eigenvectors `q₀, p₁₇₆`, non-vanishing
resolvent determinants, and Kuznetsov `(5.54)` value `d = -9587 / 2146176 < 0`. -/
theorem taylor_and_lyapunov_case_176 :
    (∀ x y z : ℝ, 5 + x + y / 4 ≠ 0 →
      (4 / 3 + (11 / 3) * (4 + z) + (4 + x)) / ((1 / 4) * (4 + y) + (4 + x))
        = 4 + (-(3 / 5) * x - (1 / 5) * y + (11 / 15) * z) / (1 + (4 * x + y) / 20)) ∧
    (∀ x y z : Fin 3 → ℂ,
      B₁₇₆[ℂ] x y = B₁₇₆[ℂ] y x ∧ T₁₇₆[ℂ] x y z = T₁₇₆[ℂ] y x z ∧
        T₁₇₆[ℂ] x y z = T₁₇₆[ℂ] x z y) ∧
    (∀ x y z : ℝ, 5 + x + y / 4 ≠ 0 →
      (4 / 3 + (11 / 3) * (4 + z) + (4 + x)) / ((1 / 4) * (4 + y) + (4 + x))
        = 4 + (-(3 / 5) * x - (1 / 5) * y + (11 / 15) * z)
          + (1 / 2) * B₁₇₆[ℝ] ![x, y, z] ![x, y, z]
          + (1 / 6) * T₁₇₆[ℝ] ![x, y, z] ![x, y, z] ![x, y, z]
          + (3 * x ^ 4 / 125 + 13 * x ^ 3 * y / 500 - 11 * x ^ 3 * z / 375
              + 21 * x ^ 2 * y ^ 2 / 2000 - 11 * x ^ 2 * y * z / 500 + 3 * x * y ^ 3 / 1600
              - 11 * x * y ^ 2 * z / 2000 + y ^ 4 / 8000 - 11 * y ^ 3 * z / 24000) /
            (5 + x + y / 4)) ∧
    (∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      |(3 * x ^ 4 / 125 + 13 * x ^ 3 * y / 500 - 11 * x ^ 3 * z / 375
          + 21 * x ^ 2 * y ^ 2 / 2000 - 11 * x ^ 2 * y * z / 500 + 3 * x * y ^ 3 / 1600
          - 11 * x * y ^ 2 * z / 2000 + y ^ 4 / 8000 - 11 * y ^ 3 * z / 24000) /
        (5 + x + y / 4)|
        ≤ (max |x| (max |y| |z|)) ^ 4) ∧
    (J₁₇₆ *ᵥ q₀ = (lam₀ : ℂ) • q₀ ∧ J₁₇₆ᵀ *ᵥ p₁₇₆ = star (lam₀ : ℂ) • p₁₇₆ ∧
      star p₁₇₆ ⬝ᵥ q₀ = 1) ∧
    (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆).det ≠ 0 ∧
      (((lam₀ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆).det ≠ 0) ∧
    ((1 / 2 : ℝ) * (star (lam₀ : ℂ) *
        (star p₁₇₆ ⬝ᵥ ![0, 0, T₁₇₆[ℂ] q₀ q₀ (star q₀)]
          + 2 * (star p₁₇₆ ⬝ᵥ ![0, 0, B₁₇₆[ℂ] q₀
              (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆)⁻¹ *ᵥ ![0, 0, B₁₇₆[ℂ] q₀ (star q₀)])])
          + star p₁₇₆ ⬝ᵥ ![0, 0, B₁₇₆[ℂ] (star q₀)
              ((((lam₀ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆)⁻¹
                *ᵥ ![0, 0, B₁₇₆[ℂ] q₀ q₀])])).re
      = -9587 / 2146176) := by
  refine ⟨Case176.rhs_closed_form,
    fun x y z => ⟨Case176.secondForm_comm x y, Case176.thirdForm_comm12 x y z,
      Case176.thirdForm_comm23 x y z⟩,
    Case176.taylor_identity, Case176.taylor_remainder_bound,
    ⟨Case176.A_mulVec_q, ?_, Case176.p_dot_q⟩,
    ⟨Case176.det_one_sub_A_ne, Case176.det_lam_sq_sub_A_ne⟩,
    Case176.lyapunov_coefficient⟩
  have h := Case176.At_mulVec_p
  rw [← Case94.star_lam] at h
  exact h

/-- **Theorem 1.2 (Complete Supercritical Neimark–Sacker Hypothesis Package for
Equation `#176` at `(α, β, C) = (4/3, 11/3, 1/4)`):**
Unconditional machine-checked verification over `ℚ(i√5)` of all spectral, non-resonance,
transversality (`m'(1/4) = -5/18`), Taylor, eigenvector, supercritical Lyapunov
(`d = -9587/2146176 < 0`), and uniform positive boundedness hypotheses for equation
`#176` at the strictly positive parameter point `(α, β, C) = (4/3, 11/3, 1/4)`. -/
theorem neimark_sacker_hypotheses_case_176 :
    -- (a) strictly positive α = 4/3 > 0 and unique 3D positive fixed point (4, 4, 4)
    (0 : ℝ) < 4 / 3 ∧
    (∀ X : ℝ × ℝ × ℝ, (0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2) →
      ((X.2.1, X.2.2, (4 / 3 + (11 / 3) * X.2.2 + X.1) / ((1 / 4) * X.2.1 + X.1)) = X ↔
        X = ((4 : ℝ), (4 : ℝ), (4 : ℝ)))) ∧
    -- (b) Fréchet derivative and characteristic polynomial
    (∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      (∀ x y z : ℝ, L (x, y, z) = -(3 / 5) * x - (1 / 5) * y + (11 / 15) * z) ∧
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => (4 / 3 + (11 / 3) * p.2.2 + p.1) / ((1 / 4) * p.2.1 + p.1)) L
        ((4 : ℝ), (4 : ℝ), (4 : ℝ))) ∧
    (∀ z : ℂ, 15 * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆).det
      = 15 * z ^ 3 - 11 * z ^ 2 + 3 * z + 9) ∧
    -- (c) roots, unit modulus, non-resonance, irrational rotation angle
    (∀ z : ℂ, 15 * z ^ 3 - 11 * z ^ 2 + 3 * z + 9 = 0 ↔ z = -3 / 5 ∨ z = lam₀ ∨ z = lamb₀) ∧
    (‖(lam₀ : ℂ)‖ = 1 ∧ ‖(lamb₀ : ℂ)‖ = 1) ∧
    ((lam₀ : ℂ) ^ 1 ≠ 1 ∧ (lam₀ : ℂ) ^ 2 ≠ 1 ∧ (lam₀ : ℂ) ^ 3 ≠ 1 ∧ (lam₀ : ℂ) ^ 4 ≠ 1) ∧
    ((lam₀ : ℂ) = Complex.exp ((Real.arccos (2 / 3) : ℝ) * Complex.I) ∧
      Irrational (Real.arccos (2 / 3) / (2 * Real.pi))) ∧
    -- (d) stable real multiplier
    ‖(-3 / 5 : ℂ)‖ < 1 ∧
    -- (e) transversality along C near 1/4 at (α, β) = (4/3, 11/3)
    (∃ m : ℝ → ℝ,
      m (1 / 4) = 1 ∧ HasDerivAt m (-5 / 18) (1 / 4) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), 0 < C ∧
        (∃ z : ℂ, z.im ≠ 0 ∧
          ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar₁₇₆[C] : ℝ) : ℂ) * z + ((3 * (xbar₁₇₆[C] - 1) : ℝ) : ℂ) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar₁₇₆[C] : ℝ) : ℂ) * z + ((3 * (xbar₁₇₆[C] - 1) : ℝ) : ℂ) = 0 →
          Complex.normSq z = m C) ∧
    -- (f) Taylor forms, quartic remainder bound, eigenvectors, invertibility, and d = -9587/2146176
    (∀ x y z : ℝ, 5 + x + y / 4 ≠ 0 →
      (4 / 3 + (11 / 3) * (4 + z) + (4 + x)) / ((1 / 4) * (4 + y) + (4 + x))
        = 4 + (-(3 / 5) * x - (1 / 5) * y + (11 / 15) * z)
          + (1 / 2) * B₁₇₆[ℝ] ![x, y, z] ![x, y, z]
          + (1 / 6) * T₁₇₆[ℝ] ![x, y, z] ![x, y, z] ![x, y, z]
          + (3 * x ^ 4 / 125 + 13 * x ^ 3 * y / 500 - 11 * x ^ 3 * z / 375
              + 21 * x ^ 2 * y ^ 2 / 2000 - 11 * x ^ 2 * y * z / 500 + 3 * x * y ^ 3 / 1600
              - 11 * x * y ^ 2 * z / 2000 + y ^ 4 / 8000 - 11 * y ^ 3 * z / 24000) /
            (5 + x + y / 4)) ∧
    (∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      |(3 * x ^ 4 / 125 + 13 * x ^ 3 * y / 500 - 11 * x ^ 3 * z / 375
          + 21 * x ^ 2 * y ^ 2 / 2000 - 11 * x ^ 2 * y * z / 500 + 3 * x * y ^ 3 / 1600
          - 11 * x * y ^ 2 * z / 2000 + y ^ 4 / 8000 - 11 * y ^ 3 * z / 24000) /
        (5 + x + y / 4)|
        ≤ (max |x| (max |y| |z|)) ^ 4) ∧
    (J₁₇₆ *ᵥ q₀ = (lam₀ : ℂ) • q₀ ∧ J₁₇₆ᵀ *ᵥ p₁₇₆ = star (lam₀ : ℂ) • p₁₇₆ ∧
      star p₁₇₆ ⬝ᵥ q₀ = 1) ∧
    ((1 / 2 : ℝ) * (star (lam₀ : ℂ) *
        (star p₁₇₆ ⬝ᵥ ![0, 0, T₁₇₆[ℂ] q₀ q₀ (star q₀)]
          + 2 * (star p₁₇₆ ⬝ᵥ ![0, 0, B₁₇₆[ℂ] q₀
              (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆)⁻¹ *ᵥ ![0, 0, B₁₇₆[ℂ] q₀ (star q₀)])])
          + star p₁₇₆ ⬝ᵥ ![0, 0, B₁₇₆[ℂ] (star q₀)
              ((((lam₀ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆)⁻¹
                *ᵥ ![0, 0, B₁₇₆[ℂ] q₀ q₀])])).re
      = -9587 / 2146176) ∧
    (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆).det ≠ 0 ∧
      (((lam₀ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J₁₇₆).det ≠ 0) ∧
    -- (g) moving equilibrium characteristic polynomial and uniform boundedness for all C > 0
    (∀ C : ℝ, 0 < C →
      (HasDerivAt (fun u : ℝ => (4 / 3 + (11 / 3) * xbar₁₇₆[C] + u) / (C * xbar₁₇₆[C] + u))
          ((1 - xbar₁₇₆[C]) / ((C + 1) * xbar₁₇₆[C])) xbar₁₇₆[C] ∧
        HasDerivAt (fun v : ℝ =>
            (4 / 3 + (11 / 3) * xbar₁₇₆[C] + xbar₁₇₆[C]) / (C * v + xbar₁₇₆[C]))
          (-C / (C + 1)) xbar₁₇₆[C] ∧
        HasDerivAt (fun w : ℝ =>
            (4 / 3 + (11 / 3) * w + xbar₁₇₆[C]) / (C * xbar₁₇₆[C] + xbar₁₇₆[C]))
          (11 / (3 * (C + 1) * xbar₁₇₆[C])) xbar₁₇₆[C]) ∧
      ∀ z : ℂ, ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          !![0, 1, 0; 0, 0, 1;
            (((1 - xbar₁₇₆[C]) / ((C + 1) * xbar₁₇₆[C]) : ℝ) : ℂ),
            ((-C / (C + 1) : ℝ) : ℂ),
            ((11 / (3 * (C + 1) * xbar₁₇₆[C]) : ℝ) : ℂ)]).det
        = ((3 * (C + 1) * xbar₁₇₆[C] : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
          + ((3 * C * xbar₁₇₆[C] : ℝ) : ℂ) * z + ((3 * (xbar₁₇₆[C] - 1) : ℝ) : ℂ)) ∧
    (∀ C : ℝ, 0 < C → ∃ L U : ℝ, 0 < L ∧
      ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (∀ n, x (n + 3) = (4 / 3 + (11 / 3) * x (n + 2) + x n) / (C * x (n + 1) + x n)) →
        ∀ n ≥ 11, L ≤ x n ∧ x n ≤ U) := by
  refine ⟨equilibrium_and_boundary_case_176.1,
    equilibrium_and_boundary_case_176.2.2.2.1,
    linearization_and_spectrum_case_176.1,
    linearization_and_spectrum_case_176.2.2.1,
    linearization_and_spectrum_case_176.2.2.2.2.1,
    shared_unit_circle_spectrum.2.1,
    shared_unit_circle_spectrum.2.2.1,
    ⟨shared_unit_circle_spectrum.2.2.2.2.1, shared_unit_circle_spectrum.2.2.2.2.2⟩,
    linearization_and_spectrum_case_176.2.2.2.2.2,
    transversality_case_176.1,
    taylor_and_lyapunov_case_176.2.2.1,
    taylor_and_lyapunov_case_176.2.2.2.1,
    taylor_and_lyapunov_case_176.2.2.2.2.1,
    taylor_and_lyapunov_case_176.2.2.2.2.2.2,
    taylor_and_lyapunov_case_176.2.2.2.2.2.1,
    linearization_and_spectrum_case_176.2.1,
    ?_⟩
  intro C hC
  obtain ⟨L, U, hL, h⟩ := uniform_eventual_absorbing_bounds (4 / 3) (11 / 3) C (by norm_num) (by norm_num) hC
  exact ⟨L, U, hL, fun x hpos hrec n hn =>
    ⟨(h x hpos hrec).2 n hn, (h x hpos hrec).1 n (by omega)⟩⟩

/-- **Theorem 1.3 (Camouzis–Ladas Conjecture 5.176.2 — Conditional Resolution at
Explicit Strictly Positive `α = 4/3 > 0`, `β = 11/3`):**
Given (from Marsden and McCracken 1976, Theorems 2.1 & 6.2, and Herman 1979, Ch. II, Props. 2.3,
2.7, 5.3, applied to the verified hypotheses `neimark_sacker_hypotheses_case_176`) a half-open
interval `(1/4 - δ, 1/4]` (`δ > 0`) carrying nonempty compact forward-invariant subsets
`Γ C ⊆ (0, ∞)³` for `C ∈ (1/4 - δ, 1/4)` and a continuous rotation-number map `ρ : ℝ → ℝ` on
`(1/4 - δ, 1/4]` with `ρ(1/4) = arccos(2/3)/(2π)` such that `Irrational (ρ C)` implies `F_C` has
no periodic point on `Γ C`, for **every** `ε > 0` the set of parameters `C ∈ (1/4 - ε, 1/4)` for
which `x_{n+1} = (4/3 + (11/3) x_n + x_{n-2})/(C x_{n-1} + x_{n-2})` admits positive, uniformly
bounded solutions converging neither to a constant nor to any periodic sequence is **uncountable**. -/
theorem conjecture_5_176_2_conditional
    {δ : ℝ} (hδ : 0 < δ)
    {Γ : ℝ → Set (ℝ × ℝ × ℝ)} {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Ioc (1 / 4 - δ) (1 / 4)))
    (hρ_lim : ρ (1 / 4) = Real.arccos (2 / 3) / (2 * Real.pi))
    (hΓ : ∀ C ∈ Ioo (1 / 4 - δ) (1 / 4),
      (Γ C).Nonempty ∧ IsCompact (Γ C) ∧
      Γ C ⊆ {X : ℝ × ℝ × ℝ | 0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2} ∧
      (∀ X ∈ Γ C, (X.2.1, X.2.2, (4 / 3 + (11 / 3) * X.2.2 + X.1) / (C * X.2.1 + X.1)) ∈ Γ C) ∧
      (Irrational (ρ C) → ∀ X ∈ Γ C, ∀ k : ℕ, 1 ≤ k →
        (fun Y : ℝ × ℝ × ℝ =>
          (Y.2.1, Y.2.2, (4 / 3 + (11 / 3) * Y.2.2 + Y.1) / (C * Y.2.1 + Y.1)))^[k] X ≠ X))
    (ε : ℝ) (hε : 0 < ε) :
    ¬ Set.Countable {C ∈ Ioo (1 / 4 - ε) (1 / 4) |
        ∃ x : ℕ → ℝ,
          (∀ n, 0 < x n) ∧
          (∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M) ∧
          (∀ n, x (n + 3) = (4 / 3 + (11 / 3) * x (n + 2) + x n) / (C * x (n + 1) + x n)) ∧
          (∀ c : ℝ, ¬ Tendsto x atTop (𝓝 c)) ∧
          (∀ p : ℕ → ℝ, (∃ k ≥ 1, Function.Periodic p k) →
            ¬ Tendsto (fun n => x n - p n) atTop (𝓝 0))} :=
  Deduction.uncountable_nonconvergent_parameters
    (α := 4 / 3) (β := 11 / 3) (Cstar := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    hδ hρ_cont hρ_lim hΓ ε hε

end
