import Case99Subcritical.LogBoxContraction

/-!
# Headline Statements: Subcritical Equilibrium Dynamics and Thompson Contraction for Equation #99

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Indexing Convention
Throughout, a sequence `y : ℕ → ℝ` satisfying
`y (n + 3) = (g * y (n + 1) + y n) / (b * y (n + 2) + y n)`
(or unnormalized `x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)`)
matches the Camouzis–Ladas (2008, §5.99, pp. 279–280) initial-value indexing
initial-value indexing `(x_{-2}, x_{-1}, x_0)` via `(x 0, x 1, x 2) = (x_{-2}, x_{-1}, x_0)`
and `x k = x_{k - 2}`.
-/

noncomputable section

open Filter Set Polynomial Matrix
open scoped Topology BigOperators

namespace Case99SubcriticalStatements

/-- **Theorem 1.1(a) (Unique Positive Orbit Existence Without Division-by-Zero Conventions):**
For all `γ, δ, B, D > 0` and positive initial values `x₀, x₁, x₂ > 0`, there exists a unique
sequence `x : ℕ → ℝ` with `(x 0, x 1, x 2) = (x₀, x₁, x₂)` satisfying positivity, strictly
positive denominators `B x_{n+2} + D x_n > 0`, and the cleared-denominator recurrence
`(B x_{n+2} + D x_n) x_{n+3} = γ x_{n+1} + δ x_n`; moreover, this cleared-denominator form is
equivalent to the fractional recurrence `x_{n+3} = (γ x_{n+1} + δ x_n) / (B x_{n+2} + D x_n)`. -/
theorem case99_exists_unique_positive_orbit
    (γ δ B D x₀ x₁ x₂ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (∃! x : ℕ → ℝ,
      x 0 = x₀ ∧ x 1 = x₁ ∧ x 2 = x₂ ∧
      (∀ n, 0 < x n) ∧
      (∀ n, 0 < B * x (n + 2) + D * x n) ∧
      (∀ n, (B * x (n + 2) + D * x n) * x (n + 3) = γ * x (n + 1) + δ * x n)) ∧
    (∀ x : ℕ → ℝ,
      ((∀ n, 0 < x n) ∧
        (∀ n, 0 < B * x (n + 2) + D * x n) ∧
        (∀ n, (B * x (n + 2) + D * x n) * x (n + 3) = γ * x (n + 1) + δ * x n)) ↔
      ((∀ n, 0 < x n) ∧
        (∀ n, x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)))) :=
  ⟨Case99Subcritical.exists_unique_positive_orig_orbit hγ hδ hB hD x₀ x₁ x₂ hx₀ hx₁ hx₂,
    fun x => Case99Subcritical.isClearedOrigCase99Orbit_iff hB hD x⟩

/-- **Theorem 1.1(b) (Exact Four-Parameter Scaling Conjugacy):**
For all `γ, δ, B, D > 0`, letting `g = γ / δ`, `b = B / D`, `ȳ = (g + 1) / (b + 1)`, and
`x̄ = (γ + δ) / (B + D)`, global asymptotic stability (unique positive equilibrium, Lyapunov
stability, and global attractivity) of `ȳ` for `y_{n+3} = (g y_{n+1} + y_n) / (b y_{n+2} + y_n)`
holds if and only if `x̄` is globally asymptotically stable for
`x_{n+3} = (γ x_{n+1} + δ x_n) / (B x_{n+2} + D x_n)`. -/
theorem case99_unnormalized_gas_iff
    (γ δ B D : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D) :
    let g := γ / δ
    let b := B / D
    let ybar := (g + 1) / (b + 1)
    let xbar := (γ + δ) / (B + D)
    ((∀ c : ℝ, 0 < c → (c = (g * c + c) / (b * c + c) ↔ c = ybar)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
        (∀ n, y (n + 3) = (g * y (n + 1) + y n) / (b * y (n + 2) + y n)) →
        |y 0 - ybar| < η → |y 1 - ybar| < η → |y 2 - ybar| < η → ∀ n, |y n - ybar| < ε) ∧
      (∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
        (∀ n, y (n + 3) = (g * y (n + 1) + y n) / (b * y (n + 2) + y n)) →
        Tendsto y atTop (𝓝 ybar))) ↔
    ((∀ c : ℝ, 0 < c → (c = (γ * c + δ * c) / (B * c + D * c) ↔ c = xbar)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (∀ n, x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) →
        |x 0 - xbar| < η → |x 1 - xbar| < η → |x 2 - xbar| < η → ∀ n, |x n - xbar| < ε) ∧
      (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (∀ n, x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) →
        Tendsto x atTop (𝓝 xbar))) := by
  have h := Case99Subcritical.case99_unnormalized_gas_iff hγ hδ hB hD
  dsimp only at h ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hnorm :
        (∀ c : ℝ, 0 < c →
          (c = (γ / δ * c + c) / (B / D * c + c) ↔ c = (γ / δ + 1) / (B / D + 1))) ∧
        (∀ ε > 0, ∃ η > 0, ∀ y : ℕ → ℝ,
          Case99Subcritical.IsPositiveCase99Orbit (γ / δ) (B / D) y →
          |y 0 - (γ / δ + 1) / (B / D + 1)| < η →
          |y 1 - (γ / δ + 1) / (B / D + 1)| < η →
          |y 2 - (γ / δ + 1) / (B / D + 1)| < η →
          ∀ n, |y n - (γ / δ + 1) / (B / D + 1)| < ε) ∧
        (∀ y : ℕ → ℝ, Case99Subcritical.IsPositiveCase99Orbit (γ / δ) (B / D) y →
          Tendsto y atTop (𝓝 ((γ / δ + 1) / (B / D + 1)))) :=
      ⟨h1, fun ε hε => by
          obtain ⟨η, hη, hy⟩ := h2 ε hε
          exact ⟨η, hη, fun y hyo => hy y hyo.1 hyo.2⟩,
        fun y hyo => h3 y hyo.1 hyo.2⟩
    obtain ⟨u1, u2, u3⟩ := h.mp hnorm
    exact ⟨u1, fun ε hε => by
        obtain ⟨η, hη, hx⟩ := u2 ε hε
        exact ⟨η, hη, fun x hpos hrec => hx x ⟨hpos, hrec⟩⟩,
      fun x hpos hrec => u3 x ⟨hpos, hrec⟩⟩
  · rintro ⟨u1, u2, u3⟩
    have horig :
        (∀ c : ℝ, 0 < c →
          (c = (γ * c + δ * c) / (B * c + D * c) ↔ c = (γ + δ) / (B + D))) ∧
        (∀ ε > 0, ∃ η > 0, ∀ x : ℕ → ℝ,
          Case99Subcritical.IsPositiveOrigCase99Orbit γ δ B D x →
          |x 0 - (γ + δ) / (B + D)| < η →
          |x 1 - (γ + δ) / (B + D)| < η →
          |x 2 - (γ + δ) / (B + D)| < η →
          ∀ n, |x n - (γ + δ) / (B + D)| < ε) ∧
        (∀ x : ℕ → ℝ, Case99Subcritical.IsPositiveOrigCase99Orbit γ δ B D x →
          Tendsto x atTop (𝓝 ((γ + δ) / (B + D)))) :=
      ⟨u1, fun ε hε => by
          obtain ⟨η, hη, hx⟩ := u2 ε hε
          exact ⟨η, hη, fun x hxo => hx x hxo.1 hxo.2⟩,
        fun x hxo => u3 x hxo.1 hxo.2⟩
    obtain ⟨h1, h2, h3⟩ := h.mpr horig
    exact ⟨h1, fun ε hε => by
        obtain ⟨η, hη, hy⟩ := h2 ε hε
        exact ⟨η, hη, fun y hpos hrec => hy y ⟨hpos, hrec⟩⟩,
      fun y hpos hrec => h3 y ⟨hpos, hrec⟩⟩

/-- **Theorem 1.2 (Subcritical Persistence and Boundedness; cf. Huang & Knopf 2012, Theorem, p. 28):**
Every positive solution is uniformly bounded above and bounded away from zero across the entire
subcritical parameter domain `0 < g < 1, b > 0` (and `0 < γ < δ, B > 0, D > 0`). -/
theorem subcritical_persistence_and_boundedness :
    (∀ (g b : ℝ), 0 < g → g < 1 → 0 < b →
      ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
        (∀ n, y (n + 3) = (g * y (n + 1) + y n) / (b * y (n + 2) + y n)) →
        ∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ y n ∧ y n ≤ M) ∧
    (∀ (γ δ B D : ℝ), 0 < γ → γ < δ → 0 < B → 0 < D →
      ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (∀ n, x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) →
        ∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M) :=
  ⟨fun _ _ hg hg1 hb _ hpos hrec =>
      Case99Subcritical.bounded_and_persists hg hg1 hb ⟨hpos, hrec⟩,
    fun _ _ _ _ hγ hγδ hB hD _ hpos hrec =>
      Case99Subcritical.bounded_and_persists_unnormalized hγ hγδ hB hD ⟨hpos, hrec⟩⟩

/-- **Proposition 1.3(a) (Zero-Homogeneity Non-Projectivity Obstruction):**
Because `F(z) = (g z_1 + z_0) / (b z_2 + z_0)` is homogeneous of degree `0` rather than `+1`,
for every `0 < g`, `0 < b`, `0 < λ`, `λ ≠ 1`, and `z ∈ (0, ∞)³`, the companion state map
`T(z) = (z_1, z_2, F(z))` satisfies `F(λ z) = F(z)`, `T(λ • z) ≠ λ • T(z)`, consecutive ratios
scale by `λ⁻¹`, and `T(λ • z̄)` is not collinear with `T(z̄)` (`T` does not descend to `ℝP_+²`). -/
theorem case99_non_projectivity_obstruction
    (g b lam : ℝ) (z : Fin 3 → ℝ)
    (hg : 0 < g) (hb : 0 < b) (hlam : 0 < lam) (hlam1 : lam ≠ 1) (hz : ∀ i, 0 < z i) :
    let F : (Fin 3 → ℝ) → ℝ := fun w => (g * w 1 + w 0) / (b * w 2 + w 0)
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w => ![w 1, w 2, F w]
    let zbar : Fin 3 → ℝ := fun _ => (g + 1) / (b + 1)
    F (lam • z) = F z ∧
    T (lam • z) ≠ lam • T z ∧
    T (lam • z) 2 / T (lam • z) 1 = lam⁻¹ * (T z 2 / T z 1) ∧
    ¬ ∃ μ : ℝ, T (lam • zbar) = μ • T zbar :=
  Case99Subcritical.case99_non_projectivity hg hb hlam hlam1 hz

/-- **Proposition 1.3(b) (Simplex Log-Jacobian, Euler Row-Sum Zero, Exact `ℓ_1` Norm, and
Log-Volume Contraction):**
For `0 < g` and `0 < b`, the logarithmic conjugate `T_log = log ∘ T ∘ exp` is differentiable at
every `u : Fin 3 → ℝ` (putting `z_j = exp(u_j)`), satisfies `DT_log(u)(1, 1, 1) = (1, 1, 0)` and
`∑_j ∂_j (T_log)_2(u) = 0`, has exact bottom-row `ℓ_1` norm
`2 * max (g z_1 / (g z_1 + z_0)) (b z_2 / (b z_2 + z_0)) < 2`, and has log-Haar Jacobian
determinant `det(DT_log(u)) = z_0 / (g z_1 + z_0) - z_0 / (b z_2 + z_0) ∈ (-1, 1)`. -/
theorem case99_log_jacobian_simplex_and_volume
    (g b : ℝ) (hg : 0 < g) (hb : 0 < b) (u : Fin 3 → ℝ) :
    let z : Fin 3 → ℝ := fun j => Real.exp (u j)
    let T_log : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y =>
      ![y 1, y 2, Real.log ((g * Real.exp (y 1) + Real.exp (y 0)) /
        (b * Real.exp (y 2) + Real.exp (y 0)))]
    let J : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
      (fderiv ℝ (fun y => T_log y i) u) (Pi.single j 1)
    let p₁ := g * z 1 / (g * z 1 + z 0)
    let q₂ := b * z 2 / (b * z 2 + z 0)
    DifferentiableAt ℝ T_log u ∧
    J = !![0, 1, 0;
           0, 0, 1;
           z 0 / (g * z 1 + z 0) - z 0 / (b * z 2 + z 0), p₁, -q₂] ∧
    (fderiv ℝ T_log u) (fun _ => 1) = ![1, 1, 0] ∧
    (∑ j : Fin 3, J 2 j = 0) ∧
    (∑ j : Fin 3, |J 2 j| = 2 * max p₁ q₂) ∧
    2 * max p₁ q₂ < 2 ∧
    J.det = z 0 / (g * z 1 + z 0) - z 0 / (b * z 2 + z 0) ∧
    -1 < J.det ∧ J.det < 1 :=
  Case99Subcritical.case99_log_jacobian_identities hg hb u

/-- **Theorem 1.4 (Exact Linearization & Complete Complex Jury Stability Classification):**
1. At `ȳ = (g + 1) / (b + 1)`, both `T` at `(ȳ, ȳ, ȳ)` and `T_log` at `(ln ȳ, ln ȳ, ln ȳ)` have
   Fréchet derivative matrix `J_eq` with characteristic polynomial
   `X³ + C(b/(b+1)) X² - C(g/(g+1)) X - C(1/(g+1) - 1/(b+1))`.
2. For `0 < b ≤ 1 + √2` and `0 < g < 1`, every complex root satisfies `‖z‖ < 1`
   (explaining the universal threshold of Camouzis & Ladas Conjecture 5.99.1(a)).
3. For `b > 1 + √2`, the critical value
   `g_crit(b) = ((1 + b) √(12 b² + 16 b + 5) - (2 b² + 9 b + 3)) / (2 (2 b² + 5 b + 1))` lies in
   `(0, 1)`, and for every `0 < g < 1`: all roots satisfy `‖z‖ < 1` iff `g_crit(b) < g`
   (`(5.99.3)`, Conjecture 5.99.2), `g = g_crit(b)` yields a nonreal unit-circle root `‖z‖ = 1`,
   and `g < g_crit(b)` yields a strictly unstable root `1 < ‖z‖`. -/
theorem case99_equilibrium_linearization_and_jury :
    (∀ g b : ℝ, 0 < g → 0 < b →
      let ybar := (g + 1) / (b + 1)
      let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w =>
        ![w 1, w 2, (g * w 1 + w 0) / (b * w 2 + w 0)]
      let T_log : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y =>
        ![y 1, y 2, Real.log ((g * Real.exp (y 1) + Real.exp (y 0)) /
          (b * Real.exp (y 2) + Real.exp (y 0)))]
      let J_eq : Matrix (Fin 3) (Fin 3) ℝ :=
        !![0, 1, 0;
           0, 0, 1;
           1 / (g + 1) - 1 / (b + 1), g / (g + 1), -(b / (b + 1))]
      let L_eq : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
        LinearMap.toContinuousLinearMap (Matrix.toLin' J_eq)
      HasFDerivAt T L_eq (fun _ => ybar) ∧
      HasFDerivAt T_log L_eq (fun _ => Real.log ybar) ∧
      J_eq.charpoly =
        X ^ 3 + C (b / (b + 1)) * X ^ 2 - C (g / (g + 1)) * X -
          C (1 / (g + 1) - 1 / (b + 1))) ∧
    (∀ g b : ℝ, 0 < g → g < 1 → 0 < b → b ≤ 1 + Real.sqrt 2 →
      ∀ z : ℂ,
        z ^ 3 + ((b / (b + 1) : ℝ) : ℂ) * z ^ 2 -
          ((g / (g + 1) : ℝ) : ℂ) * z - ((1 / (g + 1) - 1 / (b + 1) : ℝ) : ℂ) = 0 →
        ‖z‖ < 1) ∧
    (∀ b : ℝ, 1 + Real.sqrt 2 < b →
      let g_crit := ((1 + b) * Real.sqrt (12 * b ^ 2 + 16 * b + 5) -
        (2 * b ^ 2 + 9 * b + 3)) / (2 * (2 * b ^ 2 + 5 * b + 1))
      0 < g_crit ∧ g_crit < 1 ∧
      ∀ g : ℝ, 0 < g → g < 1 →
        ((∀ z : ℂ,
            z ^ 3 + ((b / (b + 1) : ℝ) : ℂ) * z ^ 2 -
              ((g / (g + 1) : ℝ) : ℂ) * z - ((1 / (g + 1) - 1 / (b + 1) : ℝ) : ℂ) = 0 →
            ‖z‖ < 1) ↔ g_crit < g) ∧
        (g = g_crit → ∃ z : ℂ,
          z ^ 3 + ((b / (b + 1) : ℝ) : ℂ) * z ^ 2 -
            ((g / (g + 1) : ℝ) : ℂ) * z - ((1 / (g + 1) - 1 / (b + 1) : ℝ) : ℂ) = 0 ∧
          ‖z‖ = 1 ∧ z.im ≠ 0) ∧
        (g < g_crit → ∃ z : ℂ,
          z ^ 3 + ((b / (b + 1) : ℝ) : ℂ) * z ^ 2 -
            ((g / (g + 1) : ℝ) : ℂ) * z - ((1 / (g + 1) - 1 / (b + 1) : ℝ) : ℂ) = 0 ∧
          1 < ‖z‖)) := by
  obtain ⟨hlow, hhigh⟩ := Case99Subcritical.case99_jury_threshold_and_curve
  exact ⟨fun g b hg hb => Case99Subcritical.case99_equilibrium_linearization hg hb,
    fun g b hg hg1 hb hble => (hlow g b hg hg1 hb hble).2,
    fun b hbgt => hhigh b hbgt⟩

/-- **Theorem 1.5(a) (Universal Orbit-Independent Asymptotic Floor `m_exact` and Direct Ceiling):**
For all `0 < g < 1` and `b > 0`, put `s_* = min(1, g/b)`, `r = 1 - b g / (b + 1)`,
`θ = g / (b + 1) + (1 - g) / 2`, and `m_exact = min(min(r s_* / (b + s_*), g s_* / b), θ)`.
Then `0 < m_exact`, and for every positive solution `y`:
1. for every `σ < s_*`, eventually `σ ≤ y_n + y_{n+1}`;
2. for every `m₀ < m_exact`, eventually `m₀ ≤ y_n`;
3. whenever `0 < m₀ < m_exact` and `g < (b + 1) m₀`, for every `U₀ > m₀ / ((b + 1) m₀ - g)`,
   eventually `y_n ≤ U₀`. -/
theorem case99_orbit_independent_asymptotic_bounds
    (g b : ℝ) (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b) :
    let s_star := min 1 (g / b)
    let r := 1 - b * g / (b + 1)
    let θ := g / (b + 1) + (1 - g) / 2
    let m_exact := min (min (r * s_star / (b + s_star)) (g * s_star / b)) θ
    0 < m_exact ∧
    ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
      (∀ n, y (n + 3) = (g * y (n + 1) + y n) / (b * y (n + 2) + y n)) →
      (∀ σ < s_star, ∃ N : ℕ, ∀ n ≥ N, σ ≤ y n + y (n + 1)) ∧
      (∀ m₀ < m_exact, ∃ N : ℕ, ∀ n ≥ N, m₀ ≤ y n) ∧
      (∀ m₀ U₀ : ℝ, 0 < m₀ → m₀ < m_exact → g < (b + 1) * m₀ →
        m₀ / ((b + 1) * m₀ - g) < U₀ → ∃ N : ℕ, ∀ n ≥ N, y n ≤ U₀) :=
  ⟨Case99Subcritical.mExact_pos hg hg1 hb, fun _ hpos hrec =>
    ⟨fun _ hσ => Case99Subcritical.eventual_adjacent_sum_ge hg hg1 hb ⟨hpos, hrec⟩ hσ,
      fun _ hm₀ => Case99Subcritical.eventual_lower_bound_mExact hg hg1 hb ⟨hpos, hrec⟩ hm₀,
      fun _ _ hm₀_pos hm₀ hbm hU₀ =>
        Case99Subcritical.eventual_upper_bound_direct hg hg1 hb ⟨hpos, hrec⟩ hm₀_pos hm₀ hbm hU₀⟩⟩

/-- **Theorem 1.5(b) (Exact Spurious One-Step `M–m` Saddle `[g, 1/b]` & `b ≤ 1` Lyapunov
Stability):**
For `0 < g < 1` and `b > 0`:
1. If `b ≠ 1` and `0 < L < U`, `(L, U)` is a fixed point of the one-step fractional-linear
   interval map `(Φ_-, Φ_+)` if and only if `b < 1 ∧ L = g ∧ U = 1 / b` (and `g < ȳ < 1 / b ↔ b g < 1`);
2. Whenever `b ≤ 1`, `ȳ = (g + 1) / (b + 1)` is nonlinearly Lyapunov stable. -/
theorem case99_spurious_mm_saddle_characterization
    (g b : ℝ) (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b) :
    let ybar := (g + 1) / (b + 1)
    let phi_lo : ℝ → ℝ → ℝ := fun L U =>
      min ((g + 1) * L / (b * U + L)) ((g * L + U) / ((b + 1) * U))
    let phi_hi : ℝ → ℝ → ℝ := fun L U =>
      max ((g * U + L) / ((b + 1) * L)) ((g + 1) * U / (b * L + U))
    (b ≠ 1 → ∀ L U : ℝ, 0 < L → L < U →
      (phi_lo L U = L ∧ phi_hi L U = U ↔ b < 1 ∧ L = g ∧ U = 1 / b)) ∧
    ((g < ybar ∧ ybar < 1 / b) ↔ b * g < 1) ∧
    (b ≤ 1 → ∀ ε > 0, ∃ η > 0, ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
      (∀ n, y (n + 3) = (g * y (n + 1) + y n) / (b * y (n + 2) + y n)) →
      |y 0 - ybar| < η → |y 1 - ybar| < η → |y 2 - ybar| < η → ∀ n, |y n - ybar| < ε) := by
  obtain ⟨hsp, hord⟩ := Case99Subcritical.spurious_mm_saddle_iff hg hg1 hb
  refine ⟨hsp, hord, fun hb1 ε hε => ?_⟩
  obtain ⟨η, hη, hy⟩ := Case99Subcritical.lyapunov_stable_of_b_le_one hg hg1 hb hb1 ε hε
  exact ⟨η, hη, fun y hpos hrec => hy y ⟨hpos, hrec⟩⟩

/-- **Theorem 1.6(a) (Closed-Form Algebraic Global Asymptotic Stability Domain `m_exact(g, b) > g`):**
Whenever `0 < g < 1`, `b > 0`, and `g < m_exact(g, b)` (which holds on a nonempty open 2D domain
containing `(1/20, 1/10)`, `(1/10, 3/10)`, `(1/5, 2/5)`, `(1/4, 2/5)`, and `(3/10, 1/2)`),
automatically `b < 1`, and `ȳ = (g + 1) / (b + 1)` is the unique positive equilibrium, is Lyapunov
stable, and attracts every positive solution of `y_{n+3} = (g y_{n+1} + y_n) / (b y_{n+2} + y_n)`. -/
theorem case99_algebraic_gas_normalized :
    (let m_ex : ℝ → ℝ → ℝ := fun g b =>
      let s := min 1 (g / b)
      min (min ((1 - b * g / (b + 1)) * s / (b + s)) (g * s / b))
        (g / (b + 1) + (1 - g) / 2)
    ((1 / 20 : ℝ) < m_ex (1 / 20) (1 / 10) ∧
      (1 / 10 : ℝ) < m_ex (1 / 10) (3 / 10) ∧
      (1 / 5 : ℝ) < m_ex (1 / 5) (2 / 5) ∧
      (1 / 4 : ℝ) < m_ex (1 / 4) (2 / 5) ∧
      (3 / 10 : ℝ) < m_ex (3 / 10) (1 / 2)) ∧
    ∀ g b : ℝ, 0 < g → g < 1 → 0 < b → g < m_ex g b →
      let ybar := (g + 1) / (b + 1)
      b < 1 ∧
      (∀ c : ℝ, 0 < c → (c = (g * c + c) / (b * c + c) ↔ c = ybar)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
        (∀ n, y (n + 3) = (g * y (n + 1) + y n) / (b * y (n + 2) + y n)) →
        |y 0 - ybar| < η → |y 1 - ybar| < η → |y 2 - ybar| < η → ∀ n, |y n - ybar| < ε) ∧
      (∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
        (∀ n, y (n + 3) = (g * y (n + 1) + y n) / (b * y (n + 2) + y n)) →
        Tendsto y atTop (𝓝 ybar))) := by
  dsimp only
  refine ⟨Case99Subcritical.algebraic_region_witnesses, fun g b hg hg1 hb hm_gt => ?_⟩
  have hb1 := (Case99Subcritical.mExact_gt_g_props hg hg1 hb hm_gt).1
  obtain ⟨heq, hstab, hattr⟩ := Case99Subcritical.algebraic_gas_of_mExact_gt_g hg hg1 hb hm_gt
  exact ⟨hb1, heq, fun ε hε => by
      obtain ⟨η, hη, hy⟩ := hstab ε hε
      exact ⟨η, hη, fun y hpos hrec => hy y ⟨hpos, hrec⟩⟩,
    fun y hpos hrec => hattr y ⟨hpos, hrec⟩⟩

/-- **Theorem 1.6(b) (Four-Parameter Unnormalized Algebraic Global Asymptotic Stability):**
Whenever `0 < γ < δ`, `B > 0`, `D > 0`, and `γ / δ < m_exact(γ / δ, B / D)`, `x̄ = (γ + δ) / (B + D)`
is the unique positive equilibrium, is Lyapunov stable, and attracts every positive solution of
`x_{n+3} = (γ x_{n+1} + δ x_n) / (B x_{n+2} + D x_n)`. -/
theorem case99_algebraic_gas_unnormalized
    (γ δ B D : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) (hB : 0 < B) (hD : 0 < D)
    (hm_gt :
      let g := γ / δ
      let b := B / D
      let s := min 1 (g / b)
      g < min (min ((1 - b * g / (b + 1)) * s / (b + s)) (g * s / b))
            (g / (b + 1) + (1 - g) / 2)) :
    let xbar := (γ + δ) / (B + D)
    (∀ c : ℝ, 0 < c → (c = (γ * c + δ * c) / (B * c + D * c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ η > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) →
      |x 0 - xbar| < η → |x 1 - xbar| < η → |x 2 - xbar| < η → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) →
      Tendsto x atTop (𝓝 xbar)) := by
  obtain ⟨heq, hstab, hattr⟩ := Case99Subcritical.algebraic_gas_unnormalized hγ hγδ hB hD hm_gt
  exact ⟨heq, fun ε hε => by
      obtain ⟨η, hη, hx⟩ := hstab ε hε
      exact ⟨η, hη, fun x hpos hrec => hx x ⟨hpos, hrec⟩⟩,
    fun x hpos hrec => hattr x ⟨hpos, hrec⟩⟩

/-- **Theorem 1.7 (Eventual Convex Log-Box Contraction Principle — `C¹` Jacobian Form):**
For any `C¹` map `T : (0, ∞)³ → (0, ∞)³` with positive equilibrium `(x̄, x̄, x̄)` and
`0 < L < x̄ < U`, if every positive orbit eventually enters and stays in `[L, U]³` (without
requiring `T([L, U]³) ⊆ [L, U]³`) and
`sup_{u ∈ [ln L, ln U]³} max_i (∑_j |∂_j (T^[m])_log,i(u)| w_j) / w_i ≤ κ < 1`, then `(x̄, x̄, x̄)`
is globally attracting on `(0, ∞)³` at geometric rate `κ^{1/m}` and Lyapunov stable. -/
theorem eventual_log_box_jacobian_contraction_gas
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
  Case99Subcritical.eventual_log_box_jacobian_gas
    hL hLx hxU hm hκ0 hκ1 hw hpos hc1 heq habsorb hjac

/-- **Theorem 1.8(a) (Unconditional GAS Across the Spurious Saddle Boundary `(g, b) = (1/4, 1/2)`):**
At `(g, b) = (1/4, 1/2)`, `m_exact(1/4, 1/2) = 1/4 = g` meets the spurious one-step `M–m` fixed
pair `[1/4, 2]`, yet `ȳ = 5/6` is the unique positive equilibrium, is Lyapunov stable, and attracts
every positive solution of `y_{n+3} = ((1/4) y_{n+1} + y_n) / ((1/2) y_{n+2} + y_n)` at asymptotic
geometric rate `(1/5)^{1/6}`. -/
theorem case99_saddle_boundary_1div4_1div2_gas :
    (let g : ℝ := 1 / 4
     let b : ℝ := 1 / 2
     let s := min 1 (g / b)
     min (min ((1 - b * g / (b + 1)) * s / (b + s)) (g * s / b))
       (g / (b + 1) + (1 - g) / 2) = 1 / 4) ∧
    (∀ c : ℝ, 0 < c → (c = ((1 / 4 : ℝ) * c + c) / ((1 / 2 : ℝ) * c + c) ↔ c = 5 / 6)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
      (∀ n, y (n + 3) = ((1 / 4 : ℝ) * y (n + 1) + y n) / ((1 / 2 : ℝ) * y (n + 2) + y n)) →
      |y 0 - 5 / 6| < δ → |y 1 - 5 / 6| < δ → |y 2 - 5 / 6| < δ → ∀ n, |y n - 5 / 6| < ε) ∧
    (∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
      (∀ n, y (n + 3) = ((1 / 4 : ℝ) * y (n + 1) + y n) / ((1 / 2 : ℝ) * y (n + 2) + y n)) →
      Tendsto y atTop (𝓝 (5 / 6 : ℝ)) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
        |y n - 5 / 6| ≤ C₀ * (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ n) := by
  obtain ⟨hm, heq, hstab, hattr⟩ := Case99Subcritical.saddle_point_1div4_1div2_gas
  exact ⟨hm, heq, fun ε hε => by
      obtain ⟨δ, hδ, hy⟩ := hstab ε hε
      exact ⟨δ, hδ, fun y hpos hrec => hy y ⟨hpos, hrec⟩⟩,
    fun y hpos hrec => hattr y ⟨hpos, hrec⟩⟩

/-- **Theorem 1.8(b) (Unconditional GAS Strictly Below `m_exact = g` at `(g, b) = (2/5, 3/4)`):**
At `(g, b) = (2/5, 3/4)`, `m_exact(2/5, 3/4) = 64/225 < 2/5 = g` lies strictly below the spurious
one-step `M–m` fixed pair `[2/5, 4/3]`, yet `ȳ = 4/5` is the unique positive equilibrium, is
Lyapunov stable, and attracts every positive solution at asymptotic geometric rate `(1/5)^{1/6}`. -/
theorem case99_beyond_saddle_2div5_3div4_gas :
    (let g : ℝ := 2 / 5
     let b : ℝ := 3 / 4
     let s := min 1 (g / b)
     min (min ((1 - b * g / (b + 1)) * s / (b + s)) (g * s / b))
       (g / (b + 1) + (1 - g) / 2) = 64 / 225) ∧
    (64 / 225 : ℝ) < 2 / 5 ∧
    (∀ c : ℝ, 0 < c → (c = ((2 / 5 : ℝ) * c + c) / ((3 / 4 : ℝ) * c + c) ↔ c = 4 / 5)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
      (∀ n, y (n + 3) = ((2 / 5 : ℝ) * y (n + 1) + y n) / ((3 / 4 : ℝ) * y (n + 2) + y n)) →
      |y 0 - 4 / 5| < δ → |y 1 - 4 / 5| < δ → |y 2 - 4 / 5| < δ → ∀ n, |y n - 4 / 5| < ε) ∧
    (∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
      (∀ n, y (n + 3) = ((2 / 5 : ℝ) * y (n + 1) + y n) / ((3 / 4 : ℝ) * y (n + 2) + y n)) →
      Tendsto y atTop (𝓝 (4 / 5 : ℝ)) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
        |y n - 4 / 5| ≤ C₀ * (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ n) := by
  obtain ⟨hm, hlt, heq, hstab, hattr⟩ := Case99Subcritical.beyond_saddle_2div5_3div4_gas
  exact ⟨hm, hlt, heq, fun ε hε => by
      obtain ⟨δ, hδ, hy⟩ := hstab ε hε
      exact ⟨δ, hδ, fun y hpos hrec => hy y ⟨hpos, hrec⟩⟩,
    fun y hpos hrec => hattr y ⟨hpos, hrec⟩⟩

/-- **Theorem 1.9 (Certified Positive Thompson Basin & Lyapunov Stability Above `1 + √2`,
Conjecture 5.99.2 Regime `(5.99.3)` at `(g, b) = (1/2, 5/2)`):**
At `(g, b) = (1/2, 5/2)`, `b = 5/2 > 1 + √2` and `g = 1/2` exceeds the critical bifurcation value
`g_crit(5/2)`; `ȳ = 3/7` is the unique positive equilibrium and is nonlinearly Lyapunov stable,
and every positive solution initialized in `[8/21, 27/56]³` (`= [(3/7)/(9/8), (3/7)·(9/8)]³`)
satisfies `8/21 ≤ y_{8q+r} ≤ 27/56` and `|y_{8q+r} - 3/7| ≤ ((27/56) ln(9/8)) · (9/10)^q` for all
`q ≥ 0` and `r < 3`, and converges to `3/7` as `n → ∞`. -/
theorem case99_super_threshold_1div2_5div2_basin :
    1 + Real.sqrt 2 < (5 / 2 : ℝ) ∧
    (((1 + (5 / 2 : ℝ)) * Real.sqrt (12 * (5 / 2 : ℝ) ^ 2 + 16 * (5 / 2 : ℝ) + 5) -
        (2 * (5 / 2 : ℝ) ^ 2 + 9 * (5 / 2 : ℝ) + 3)) /
        (2 * (2 * (5 / 2 : ℝ) ^ 2 + 5 * (5 / 2 : ℝ) + 1)) < (1 / 2 : ℝ)) ∧
    (∀ c : ℝ, 0 < c → (c = ((1 / 2 : ℝ) * c + c) / ((5 / 2 : ℝ) * c + c) ↔ c = 3 / 7)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
      (∀ n, y (n + 3) = ((1 / 2 : ℝ) * y (n + 1) + y n) / ((5 / 2 : ℝ) * y (n + 2) + y n)) →
      |y 0 - 3 / 7| < δ → |y 1 - 3 / 7| < δ → |y 2 - 3 / 7| < δ → ∀ n, |y n - 3 / 7| < ε) ∧
    (∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
      (∀ n, y (n + 3) = ((1 / 2 : ℝ) * y (n + 1) + y n) / ((5 / 2 : ℝ) * y (n + 2) + y n)) →
      (8 / 21 : ℝ) ≤ y 0 ∧ y 0 ≤ (27 / 56 : ℝ) →
      (8 / 21 : ℝ) ≤ y 1 ∧ y 1 ≤ (27 / 56 : ℝ) →
      (8 / 21 : ℝ) ≤ y 2 ∧ y 2 ≤ (27 / 56 : ℝ) →
      (∀ q : ℕ, ∀ r < 3, (8 / 21 : ℝ) ≤ y (8 * q + r) ∧ y (8 * q + r) ≤ (27 / 56 : ℝ) ∧
        |y (8 * q + r) - 3 / 7| ≤ ((27 / 56 : ℝ) * Real.log (9 / 8)) * (9 / 10 : ℝ) ^ q) ∧
      Tendsto y atTop (𝓝 (3 / 7 : ℝ))) := by
  obtain ⟨hb_gt, hcrit, heq, hstab, hbasin⟩ := Case99Subcritical.super_threshold_1div2_5div2_basin
  exact ⟨hb_gt, hcrit, heq, fun ε hε => by
      obtain ⟨δ, hδ, hy⟩ := hstab ε hε
      exact ⟨δ, hδ, fun y hpos hrec => hy y ⟨hpos, hrec⟩⟩,
    fun y hpos hrec => hbasin y ⟨hpos, hrec⟩⟩

end Case99SubcriticalStatements
