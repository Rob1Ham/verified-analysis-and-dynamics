import CriticalPeriodTwo.Case181Parity
import CriticalPeriodTwo.PositiveRun
import CriticalPeriodTwo.Separation
import CriticalPeriodTwo.NormalHyperbolicity

/-!
# Headline Statements: Period-Two Convergence, Geometric Contraction, and Normal Hyperbolicity for Critical Cases 99 and 181

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Index Convention

In Camouzis and Ladas (2008), indices begin at `-2`. Here a solution is represented as a function
`x : ℕ → ℝ` with `x i = x_{i - 2}`, so `x 0, x 1, x 2` represent `x_{-2}, x_{-1}, x_0`, and the
recurrence at `n = 0, 1, …` is written `x (n + 3) = …` for all `n : ℕ`. Shifting by `2` preserves
parity: `x (2 * k)` enumerates the even-indexed terms and `x (2 * k + 1)` the odd-indexed terms.

## Summary of Main Theorems (Aligned with White-Paper Numbering)

1. **Theorem 1.1 — Unified Critical Period-Two Convergence and Boundedness (`α ≥ 0`):**
   * `solution_exists`: Non-vacuity of the recurrence for every initial triple `(a, b, c) ∈ ℝ³`.
   * `critical_case_alpha_nonneg` (`Theorem 1.1(a)`): Normalized critical convergence for all
     `α ≥ 0, B > 0` without assuming boundedness.
   * `critical_case_original_coefficients` (`Theorem 1.1(b)`): Unnormalized five-parameter
     convergence at `γ = δ > 0, α ≥ 0, B, D > 0` without assuming boundedness.
   * `bounded_and_persists_at_gamma_eq_delta` (`Theorem 1.1(c)`): Unconditional persistence and
     boundedness `0 < m ≤ x n ≤ M` at `γ = δ`.

2. **Theorem 1.2 — Camouzis–Ladas Equation `#99` (`α = 0`) and Subcritical/Critical Boundedness:**
   * `conjecture_5_99_3` and `conjecture_5_99_3_as_printed` (`Theorem 1.2(a)`): Conjecture `5.99.3`
     (Camouzis and Ladas 2008, p. 280).
   * `conjecture_5_99_1_b` (`Theorem 1.2(b)`): Conjecture `5.99.1(b)` (`0 < B ≤ 1 + √2`).
   * `case_99_original_coefficients` (`Theorem 1.2(c)`): Four-coefficient Case `#99`
     (Camouzis and Ladas 2008, §5.99, p. 279; cf. Huang and Knopf 2012, p. 27) at `γ = δ`.
   * `open_problem_5_99_1`, `subcritical_gamma_le_one_boundedness`,
     `subcritical_gamma_le_delta_boundedness` (`Theorem 1.2(d)`): Open Problem `5.99.1` and
     subcritical/critical boundedness (`γ ≤ δ`).

3. **Theorem 1.3 — Camouzis–Ladas Equation `#181` (`α > 0`) Without Boundedness:**
   * `conjecture_5_181_2` and `conjecture_5_181_2_as_printed` (`Theorem 1.3(a)`): Conjecture
     `5.181.2` (Camouzis and Ladas 2008, p. 391) for every positive solution.
   * `conjecture_5_181_2_original_coefficients` and `bounded_at_gamma_one` (`Theorem 1.3(b)`):
     Unnormalized five-coefficient form and unconditional persistence/boundedness.

4. **Theorem 1.4 — Explicit Three-Step Contraction and Geometric Convergence Rate:**
   * `energy_contraction` (`Theorem 1.4(a)`): Monotonicity `E (n + 1) ≤ E n` and explicit
     three-step contraction `E (n + 3) ≤ q * E n` (`q = 1 - η² δ₀ ∈ (0, 1)`).
   * `energy_geometric` (`Theorem 1.4(b)`): Explicit geometric decay `E n ≤ (E 0 / r²) * r ^ n`
     (`r = q^(1/3)`), summability `Summable (fun n => |X n|)`, and `∑' n, |X n| ≤ 3 E 0 / (1 - q)`.

5. **Theorem 1.5 — Period-Two Hyperbola Geometry and Non-Equilibrium Prime Two-Cycle Criteria:**
   * `two_cycle_hyperbola_characterization` (`Theorem 1.5(a)`): Complete parameterization of
     `(1 + B) U V = α + U + V` (`U, V > 1 / (1 + B)`) and unique equilibrium `(1 + √(1 + α(1+B)))/(1+B)`.
   * `prime_two_cycle_of_small_initial_energy` (`Theorem 1.5(b)`): Explicit log-limit enclosure and
     open-set prime period-two criterion `3 E 0 / (1 - q) < |log (x 1 / x 0)| → U ≠ V`.
   * `large_middle_prime_two_cycle` (`Theorem 1.5(c)`): Strict prime two-cycle `U < V` on the
     large-middle initial cone (`cf.` Huang and Knopf 2012, p. 28).
   * `case_99_limits_can_differ`, `case_181_limits_can_differ`, `equilibrium_limits_can_coincide`
     (`Theorem 1.5(d)`): Explicit prime two-cycle and equilibrium solutions.

6. **Theorem 1.6 — Exact Two-Step Jacobian and Strict Normal Hyperbolicity Along `𝓗_{α, B}`:**
   * `two_cycle_jacobian_charpoly` (`Theorem 1.6(a)`): Frechet differentiability of `G = T ∘ T` at
     `![U, V, U]`, tangent eigenvector with eigenvalue `1`, and exact characteristic polynomial
     `(X - 1) * (X^2 - C τ * X + C Δ)`.
   * `two_cycle_normal_hyperbolicity` (`Theorem 1.6(b)`): Strict Jury inequalities (`|Δ| < 1`,
     `1 + Δ - τ > 0`, `1 + Δ + τ > (1 - p)^2 + p^2 ≥ 1/2`), algebraic simplicity of `1`, and
     `‖z‖ < 1` for every complex root `z ∈ ℂ` of `z^2 - τ z + Δ = 0`.

7. **Theorem 1.7 — Discrete Gronwall Product and Iterated Jacobian Bounds (`Open Problems 4.3.1–4.3.3`):**
   * `discrete_gronwall_prod_le_exp` (`Theorem 1.7(a)`): `∏ k ∈ range m, (1 + C * r ^ k) ≤ exp (C / (1 - r))`.
   * `iterated_jacobian_gronwall_bound` (`Theorem 1.7(b)`): Noncommutative operator-product bound
     `‖P m‖ ≤ C₂ * exp (C₁ * C₂ * L / (1 - r ^ 2))` underlying quantitative Lipschitz continuity of `Φ_∞`.
-/

noncomputable section

open Filter Topology Polynomial Matrix

namespace CriticalPeriodTwoStatements

/-! ## 1. Unified Critical Convergence and Unconditional Boundedness (`α ≥ 0`) -/

/-- Non-vacuity: every triple `(a, b, c) ∈ ℝ³` generates a sequence satisfying the recurrence. -/
theorem solution_exists (α B a b c : ℝ) :
    ∃ x : ℕ → ℝ, x 0 = a ∧ x 1 = b ∧ x 2 = c ∧
      ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n) :=
  ⟨Case181Aux.solution α B a b c, rfl, rfl, rfl, fun n => by rw [Case181Aux.solution]⟩

/-- **Theorem 1.1(a) (Unified Normalized Critical Convergence, `α ≥ 0`):**
For every `α ≥ 0`, `B > 0`, and positive initial conditions `x 0, x 1, x 2 > 0`, the even- and
odd-indexed subsequences of `x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)` converge
to strictly positive limits `U` and `V` solving both cycle equations and `(1 + B) U V = α + U + V`
(without assuming boundedness). -/
theorem critical_case_alpha_nonneg (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V) ∧
      V = (α + V + U) / (B * U + U) ∧
      U = (α + U + V) / (B * V + V) ∧
      (1 + B) * U * V = α + U + V := by
  obtain ⟨U, V, hU, hV, he, ho, hprod⟩ :=
    Case181Parity.critical_limits hα one_pos hB one_pos h0 h1 h2
      (fun n => by simpa using hrec n)
  have hp' : (1 + B) * U * V = α + U + V := by linear_combination hprod
  refine ⟨U, V, hU, hV, he, ho, ?_, ?_, hp'⟩
  · apply (eq_div_iff (add_pos (mul_pos hB hU) hU).ne').2
    linear_combination hp'
  · apply (eq_div_iff (add_pos (mul_pos hB hV) hV).ne').2
    linear_combination hp'

/-- **Theorem 1.1(b) (Unified Original-Coefficients Critical Convergence, `γ = δ > 0`):**
For every `α ≥ 0`, `γ = δ > 0`, `B, D > 0`, and positive initial conditions, every solution of
`x (n + 3) = (α + γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)` converges along even and
odd indices to positive limits `U, V > 0` satisfying `(B + D) U V = α + δ (U + V)` and both
period-two equations. -/
theorem critical_case_original_coefficients (α γ δ B D : ℝ) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hB : 0 < B) (hD : 0 < D) (hγδ : γ = δ) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V) ∧
      V = (α + γ * V + δ * U) / (B * U + D * U) ∧
      U = (α + γ * U + δ * V) / (B * V + D * V) ∧
      (B + D) * U * V = α + δ * (U + V) := by
  subst hγδ
  obtain ⟨U, V, hU, hV, he, ho, hprod⟩ :=
    Case181Parity.critical_limits hα hδ hB hD h0 h1 h2 hrec
  refine ⟨U, V, hU, hV, he, ho, ?_, ?_, hprod⟩
  · apply (eq_div_iff (add_pos (mul_pos hB hU) (mul_pos hD hU)).ne').2
    linear_combination hprod
  · apply (eq_div_iff (add_pos (mul_pos hB hV) (mul_pos hD hV)).ne').2
    linear_combination hprod

/-- **Theorem 1.1(c) (Unconditional Persistence and Boundedness at `γ = δ`):**
For every `α ≥ 0`, `γ = δ > 0`, and `B, D > 0`, every positive solution lies between two strictly
positive constants `0 < m ≤ x n ≤ M`. -/
theorem bounded_and_persists_at_gamma_eq_delta (α γ δ B D : ℝ) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hB : 0 < B) (hD : 0 < D) (hγδ : γ = δ) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ x n ∧ x n ≤ M := by
  obtain ⟨U, V, hU, hV, he, ho, -, -, -⟩ :=
    critical_case_original_coefficients α γ δ B D hα hδ hB hD hγδ x h0 h1 h2 hrec
  exact Case181Aux.bounds_of_parity_limits
    (Case181Aux.pos_of_rec hα (hγδ ▸ hδ) hδ hB hD h0 h1 h2 hrec) hU hV he ho

/-! ## 2. Camouzis–Ladas Equation `#99` (`α = 0`) and Subcritical/Critical Boundedness -/

/-- **Theorem 1.2(a) (Camouzis and Ladas 2008, Conjecture `5.99.3`, p. 280):**
For every `B > 0` and every positive solution of `x (n + 3) = (x (n + 1) + x n) / (B * x (n + 2) + x n)`,
the even- and odd-indexed terms converge to positive limits `U, V > 0` forming a period-two
solution (without assuming boundedness). -/
theorem conjecture_5_99_3 (B : ℝ) (hB : 0 < B) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V) ∧
      V = (V + U) / (B * U + U) ∧
      U = (U + V) / (B * V + V) := by
  obtain ⟨U, V, hU, hV, he, ho, e1, e2, -⟩ :=
    critical_case_alpha_nonneg 0 B le_rfl hB x h0 h1 h2 (fun n => by simpa using hrec n)
  exact ⟨U, V, hU, hV, he, ho, by simpa using e1, by simpa using e2⟩

/-- **Theorem 1.2(a') (Conjecture `5.99.3` Word-for-Word Sequence Form):**
With the monograph's boundedness hypothesis retained and a period-two sequence `p` exhibited
explicitly (`p (n + 2) = p n` and `x n - p n → 0`). -/
theorem conjecture_5_99_3_as_printed (B : ℝ) (hB : 0 < B) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (x (n + 1) + x n) / (B * x (n + 2) + x n))
    (_hbounded : ∃ M : ℝ, ∀ n : ℕ, x n ≤ M) :
    ∃ p : ℕ → ℝ,
      (∀ n : ℕ, 0 < p n) ∧
      (∀ n : ℕ, p (n + 3) = (p (n + 1) + p n) / (B * p (n + 2) + p n)) ∧
      (∀ n : ℕ, p (n + 2) = p n) ∧
      Tendsto (fun n : ℕ => x n - p n) atTop (𝓝 0) := by
  obtain ⟨U, V, hU, hV, he, ho, e1, e2⟩ := conjecture_5_99_3 B hB x h0 h1 h2 hrec
  let p : ℕ → ℝ := fun n => if n % 2 = 0 then U else V
  have pe (n : ℕ) (h : n % 2 = 0) : p n = U := by simp [p, h]
  have po (n : ℕ) (h : n % 2 = 1) : p n = V := by simp [p, h]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [pe n h]; exact hU
    · rw [po n h]; exact hV
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [po (n + 3) (by omega), po (n + 1) (by omega), pe n h, pe (n + 2) (by omega)]
      exact e1
    · rw [pe (n + 3) (by omega), pe (n + 1) (by omega), po n h, po (n + 2) (by omega)]
      exact e2
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [pe n h, pe (n + 2) (by omega)]
    · rw [po n h, po (n + 2) (by omega)]
  · apply Case181Aux.tendsto_zero_of_parities
    · have : Tendsto (fun k : ℕ => x (2 * k) - U) atTop (𝓝 0) := by
        simpa using he.sub_const U
      exact this.congr (fun k => by rw [pe (2 * k) (by omega)])
    · have : Tendsto (fun k : ℕ => x (2 * k + 1) - V) atTop (𝓝 0) := by
        simpa using ho.sub_const V
      exact this.congr (fun k => by rw [po (2 * k + 1) (by omega)])

/-- **Theorem 1.2(b) (Camouzis and Ladas 2008, Conjecture `5.99.1(b)`, p. 280):**
Special case of Conjecture `5.99.3` under `0 < B ≤ 1 + √2`. -/
theorem conjecture_5_99_1_b (B : ℝ) (hB : 0 < B) (_hB' : B ≤ 1 + Real.sqrt 2) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V) ∧
      V = (V + U) / (B * U + U) ∧
      U = (U + V) / (B * V + V) :=
  conjecture_5_99_3 B hB x h0 h1 h2 hrec

/-- **Theorem 1.2(c) (Four-Coefficient Case `#99`, Camouzis & Ladas 2008, §5.99, p. 279):**
At `γ = δ > 0` and `B, D > 0`, every positive solution of
`x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)` converges along even and odd
indices to positive limits `U, V > 0` satisfying `(B + D) U V = δ (U + V)`. -/
theorem case_99_original_coefficients (γ δ B D : ℝ) (hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D)
    (hγδ : γ = δ) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V) ∧
      V = (γ * V + δ * U) / (B * U + D * U) ∧
      U = (γ * U + δ * V) / (B * V + D * V) ∧
      (B + D) * U * V = δ * (U + V) := by
  obtain ⟨U, V, hU, hV, he, ho, e1, e2, e3⟩ :=
    critical_case_original_coefficients 0 γ δ B D le_rfl hδ hB hD hγδ x h0 h1 h2
      (fun n => by simpa using hrec n)
  exact ⟨U, V, hU, hV, he, ho, by simpa using e1, by simpa using e2, by simpa using e3⟩

/-- **Theorem 1.2(d) (Camouzis and Ladas 2008, Open Problem `5.99.1`, p. 280):**
Every positive solution of `x (n + 3) = (x (n + 1) + x n) / (x (n + 2) + x n)` is bounded
(first settled by Huang and Knopf 2012, p. 28). -/
theorem open_problem_5_99_1 (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (x (n + 1) + x n) / (x (n + 2) + x n)) :
    ∃ M : ℝ, ∀ n : ℕ, 0 < x n ∧ x n ≤ M := by
  obtain ⟨m, M, hm, hM⟩ :=
    bounded_and_persists_at_gamma_eq_delta 0 1 1 1 1 le_rfl one_pos one_pos one_pos rfl x
      h0 h1 h2 (fun n => by simpa using hrec n)
  exact ⟨M, fun n => ⟨lt_of_lt_of_le hm (hM n).1, (hM n).2⟩⟩

/-- **Theorem 1.2(d') (Subcritical and Critical Boundedness, Normalized; cf. Huang and Knopf 2012, p. 28):**
For `0 < γ ≤ 1` and `B > 0`, every positive solution of
`x (n + 3) = (γ * x (n + 1) + x n) / (B * x (n + 2) + x n)` is bounded. -/
theorem subcritical_gamma_le_one_boundedness (γ B : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hB : 0 < B)
    (x : ℕ → ℝ) (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (γ * x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    ∃ M : ℝ, ∀ n : ℕ, 0 < x n ∧ x n ≤ M := by
  have hpos : ∀ n : ℕ, 0 < x n :=
    Case181Aux.pos_of_rec le_rfl hγ one_pos hB one_pos h0 h1 h2 (fun n => by simpa using hrec n)
  rcases lt_or_eq_of_le hγ1 with hlt | rfl
  · obtain ⟨M, hM⟩ := PositiveBounds.bounded_subcritical hB hγ hlt h0 h1 h2 hrec
    exact ⟨M, fun n => ⟨hpos n, hM (Set.mem_range_self n)⟩⟩
  · obtain ⟨_, M, -, hM⟩ :=
      bounded_and_persists_at_gamma_eq_delta 0 1 1 B 1 le_rfl one_pos hB one_pos rfl x
        h0 h1 h2 (fun n => by simpa using hrec n)
    exact ⟨M, fun n => ⟨hpos n, (hM n).2⟩⟩

/-- **Theorem 1.2(d'') (Subcritical and Critical Boundedness, Original Coefficients; cf. Huang and Knopf 2012, p. 27):**
Every positive solution of `x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)`
is bounded whenever `0 < γ ≤ δ`. -/
theorem subcritical_gamma_le_delta_boundedness (γ δ B D : ℝ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hB : 0 < B) (hD : 0 < D) (hγδ : γ ≤ δ) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) :
    ∃ M : ℝ, ∀ n : ℕ, 0 < x n ∧ x n ≤ M := by
  have hc : 0 < D / δ := div_pos hD hδ
  obtain ⟨M, hM⟩ := subcritical_gamma_le_one_boundedness (γ / δ) (B / D) (div_pos hγ hδ)
    ((div_le_one hδ).2 hγδ) (div_pos hB hD) (fun n => D / δ * x n)
    (mul_pos hc h0) (mul_pos hc h1) (mul_pos hc h2) (Case181Aux.normalize_case99 hδ hD hrec)
  refine ⟨M / (D / δ), fun n =>
    ⟨Case181Aux.pos_of_rec le_rfl hγ hδ hB hD h0 h1 h2 (fun k => by simpa using hrec k) n, ?_⟩⟩
  rw [le_div_iff₀ hc, mul_comm]
  exact (hM n).2

/-! ## 3. Camouzis–Ladas Equation `#181` (`α > 0`) Without Boundedness -/

/-- **Theorem 1.3(a) (Camouzis and Ladas 2008, Conjecture `5.181.2`, p. 391):**
For every `α > 0`, `B > 0`, and positive initial conditions, every solution of
`x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)` converges along even and odd indices
to positive limits `U, V > 0` forming a period-two solution (without assuming boundedness). -/
theorem conjecture_5_181_2 (α B : ℝ) (hα : 0 < α) (hB : 0 < B) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V) ∧
      V = (α + V + U) / (B * U + U) ∧
      U = (α + U + V) / (B * V + V) := by
  obtain ⟨U, V, hU, hV, he, ho, e1, e2, -⟩ :=
    critical_case_alpha_nonneg α B hα.le hB x h0 h1 h2 hrec
  exact ⟨U, V, hU, hV, he, ho, e1, e2⟩

/-- **Theorem 1.3(a') (Conjecture `5.181.2` Word-for-Word Sequence Form):**
With the monograph's boundedness hypothesis retained and a period-two sequence `p` exhibited
explicitly (`p (n + 2) = p n` and `x n - p n → 0`). -/
theorem conjecture_5_181_2_as_printed (α B : ℝ) (hα : 0 < α) (hB : 0 < B) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n))
    (_hbounded : ∃ M : ℝ, ∀ n : ℕ, x n ≤ M) :
    ∃ p : ℕ → ℝ,
      (∀ n : ℕ, 0 < p n) ∧
      (∀ n : ℕ, p (n + 3) = (α + p (n + 1) + p n) / (B * p (n + 2) + p n)) ∧
      (∀ n : ℕ, p (n + 2) = p n) ∧
      Tendsto (fun n : ℕ => x n - p n) atTop (𝓝 0) := by
  obtain ⟨U, V, hU, hV, he, ho, e1, e2⟩ := conjecture_5_181_2 α B hα hB x h0 h1 h2 hrec
  let p : ℕ → ℝ := fun n => if n % 2 = 0 then U else V
  have pe (n : ℕ) (h : n % 2 = 0) : p n = U := by simp [p, h]
  have po (n : ℕ) (h : n % 2 = 1) : p n = V := by simp [p, h]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [pe n h]; exact hU
    · rw [po n h]; exact hV
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [po (n + 3) (by omega), po (n + 1) (by omega), pe n h, pe (n + 2) (by omega)]
      exact e1
    · rw [pe (n + 3) (by omega), pe (n + 1) (by omega), po n h, po (n + 2) (by omega)]
      exact e2
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [pe n h, pe (n + 2) (by omega)]
    · rw [po n h, po (n + 2) (by omega)]
  · apply Case181Aux.tendsto_zero_of_parities
    · have : Tendsto (fun k : ℕ => x (2 * k) - U) atTop (𝓝 0) := by
        simpa using he.sub_const U
      exact this.congr (fun k => by rw [pe (2 * k) (by omega)])
    · have : Tendsto (fun k : ℕ => x (2 * k + 1) - V) atTop (𝓝 0) := by
        simpa using ho.sub_const V
      exact this.congr (fun k => by rw [po (2 * k + 1) (by omega)])

/-- **Theorem 1.3(b) (Five-Coefficient Equation `#181` at `γ = δ` Without Boundedness):**
For positive parameters `α, γ, δ, B, D > 0` with `γ = δ`, every positive solution converges along
even and odd indices to positive limits `U, V > 0` satisfying `(B + D) U V = α + δ (U + V)`. -/
theorem conjecture_5_181_2_original_coefficients (α γ δ B D : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (hB : 0 < B) (hD : 0 < D) (hγδ : γ = δ) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V) ∧
      V = (α + γ * V + δ * U) / (B * U + D * U) ∧
      U = (α + γ * U + δ * V) / (B * V + D * V) ∧
      (B + D) * U * V = α + δ * (U + V) :=
  critical_case_original_coefficients α γ δ B D hα.le hδ hB hD hγδ x h0 h1 h2 hrec

/-- **Theorem 1.3(b') (Unconditional Boundedness and Persistence for Equation `#181` at `γ = 1`):**
For every `α > 0` and `B > 0`, every positive solution of `x (n + 3) = (α + x (n + 1) + x n) /
(B * x (n + 2) + x n)` satisfies `0 < m ≤ x n ≤ M` for all `n`. -/
theorem bounded_at_gamma_one (α B : ℝ) (hα : 0 < α) (hB : 0 < B) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ x n ∧ x n ≤ M :=
  bounded_and_persists_at_gamma_eq_delta α 1 1 B 1 hα.le one_pos hB one_pos rfl x h0 h1 h2
    (fun n => by simpa using hrec n)

/-! ## 4. Explicit Three-Step Contraction and Geometric Convergence Rate -/

/-- **Theorem 1.4(a) (Explicit Energy Monotonicity and Three-Step Contraction):**
For every `α ≥ 0` and `B > 0`, the logarithmic chord energy
`E n = max (max |X n| |X (n + 1)|) |X (n + 1) - X n|` (`X n = log (x (n + 2) / x n)`) satisfies
`E (n + 1) ≤ E n` and `E (n + 3) ≤ q * E n` for all `n : ℕ` with explicit contraction factor
`q = 1 - η² δ₀ ∈ (0, 1)`. -/
theorem energy_contraction (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    let X : ℕ → ℝ := fun n => Real.log (x (n + 2) / x n)
    let E : ℕ → ℝ := fun n => max (max |X n| |X (n + 1)|) |X (n + 1) - X n|
    let p : ℝ := B / (1 + B)
    let η : ℝ := min (1 / 2)
      (min (p * Real.exp (-E 0) / ((1 - p) + p * Real.exp (E 0)))
        ((1 - p) / ((1 - p) + p * Real.exp (E 0))))
    let δ : ℝ := Real.exp (-E 0 / 2) / (Real.exp (-E 0 / 2) + Real.exp (E 0))
    let q : ℝ := 1 - η ^ 2 * δ
    0 < q ∧ q < 1 ∧ (∀ n : ℕ, E (n + 1) ≤ E n) ∧ (∀ n : ℕ, E (n + 3) ≤ q * E n) := by
  intro X E p η δ q
  have hc : 0 < 1 + B := by linarith
  have hx := Case181Aux.pos_of_rec_one hα hB h0 h1 h2 hrec
  have hp : 0 < p := div_pos hB hc
  have hs : 0 < 1 - p := by
    have : 1 - p = 1 / (1 + B) := by dsimp only [p]; field_simp; ring
    rw [this]; exact one_div_pos.mpr hc
  have hs0 : 0 ≤ (1 + B) * α := mul_nonneg hc.le hα
  let t : ℕ → ℝ := fun n => (1 + B) * x n
  have ht (n : ℕ) : 0 < t n := mul_pos hc (hx n)
  have horb : Case181Parity.Orbit ((1 + B) * α) p t := Case181Aux.normalized_orbit hB hx hrec
  have hX (n : ℕ) : Case99Parity.lr t n = X n := by
    dsimp only [Case99Parity.lr, t, X]
    rw [mul_div_mul_left _ _ hc.ne']
  have hE (n : ℕ) :
      Case99Parity.energy (Case99Parity.lr t n) (Case99Parity.lr t (n + 1)) = E n := by
    rw [hX, hX]; rfl
  have hq : Case181Parity.rate p (E 0) = q := rfl
  have mono := Case181Parity.energy_monotone hp hs hs0 ht horb
  refine ⟨hq ▸ Case181Parity.rate_pos hp hs, hq ▸ Case181Parity.rate_lt_one hp hs, ?_, ?_⟩
  · intro n
    have := mono (Nat.le_succ n)
    simp only [hE] at this
    exact this
  · intro n
    have := Case181Parity.triple_decay hp hs hs0 ht horb n
    simp only [hE] at this
    rw [hq] at this
    exact this

/-- **Theorem 1.4(b) (Explicit Geometric Decay and `ℓ¹` Increment Bound):**
With `X, E, p, η, δ, q` as in `energy_contraction` and `r = q ^ (1 / 3)`, we have `0 < r < 1`,
`|X n| ≤ E n ≤ E 0`, `E n ≤ (E 0 / r ^ 2) * r ^ n` for all `n : ℕ`, `Summable (fun n => |X n|)`,
and the explicit series bound `∑' n, |X n| ≤ 3 * E 0 / (1 - q)`. -/
theorem energy_geometric (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    let X : ℕ → ℝ := fun n => Real.log (x (n + 2) / x n)
    let E : ℕ → ℝ := fun n => max (max |X n| |X (n + 1)|) |X (n + 1) - X n|
    let p : ℝ := B / (1 + B)
    let η : ℝ := min (1 / 2)
      (min (p * Real.exp (-E 0) / ((1 - p) + p * Real.exp (E 0)))
        ((1 - p) / ((1 - p) + p * Real.exp (E 0))))
    let δ : ℝ := Real.exp (-E 0 / 2) / (Real.exp (-E 0 / 2) + Real.exp (E 0))
    let q : ℝ := 1 - η ^ 2 * δ
    let r : ℝ := q ^ ((3 : ℝ)⁻¹)
    0 < r ∧ r < 1 ∧
      (∀ n : ℕ, |X n| ≤ E n ∧ E n ≤ E 0 ∧ E n ≤ E 0 / r ^ 2 * r ^ n) ∧
      Summable (fun n : ℕ => |X n|) ∧
      (∑' n : ℕ, |X n|) ≤ 3 * E 0 / (1 - q) := by
  intro X E p η δ q r
  obtain ⟨hq0, hq1, hmono, hdec⟩ := energy_contraction α B hα hB x h0 h1 h2 hrec
  have hXE (n : ℕ) : |X n| ≤ E n :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hE0 (n : ℕ) : 0 ≤ E n := (abs_nonneg _).trans (hXE n)
  have hanti : Antitone E := antitone_nat_of_succ_le hmono
  have hg (n : ℕ) : 0 < r ∧ r < 1 ∧ E n ≤ E 0 / r ^ 2 * r ^ n :=
    Case181Parity.geometric_explicit hE0 hanti hq0 hq1 hdec n
  obtain ⟨hr0, hr1, -⟩ := hg 0
  have hsum : Summable (fun n : ℕ => |X n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _)
      (fun n => (hXE n).trans (hg n).2.2)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left _)
  have htsum : (∑' n : ℕ, |X n|) ≤ 3 * E 0 / (1 - q) :=
    hsum.tsum_le_of_sum_range_le (fun N =>
      Case181Parity.sum_range_le_three_div hXE (hE0 0) hanti hq0 hq1 hdec N)
  exact ⟨hr0, hr1, fun n => ⟨hXE n, hanti (Nat.zero_le n), (hg n).2.2⟩, hsum, htsum⟩

/-! ## 5. Period-Two Hyperbola Geometry and Non-Equilibrium Prime Two-Cycle Criteria -/

/-- **Theorem 1.5(a) (Characterization of the Period-Two Hyperbola and Unique Equilibrium):**
For `α ≥ 0` and `B > 0`, positive pairs `(U, V)` satisfying `(1 + B) U V = α + U + V` obey
`1 / (1 + B) < U`, `1 / (1 + B) < V`, and `V = (α + U) / ((1 + B) U - 1)`, with `U = V` if and
only if `U = (1 + √(1 + α * (1 + B))) / (1 + B)`; conversely, every `U > 1 / (1 + B)` generates
a positive two-cycle on the hyperbola. -/
theorem two_cycle_hyperbola_characterization (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) :
    (∀ U V : ℝ, 0 < U → 0 < V → (1 + B) * U * V = α + U + V →
      1 / (1 + B) < U ∧ 1 / (1 + B) < V ∧ V = (α + U) / ((1 + B) * U - 1) ∧
        (U = V ↔ U = (1 + Real.sqrt (1 + α * (1 + B))) / (1 + B))) ∧
    (∀ U : ℝ, 1 / (1 + B) < U →
      0 < (α + U) / ((1 + B) * U - 1) ∧
      (α + U) / ((1 + B) * U - 1) =
        (α + (α + U) / ((1 + B) * U - 1) + U) / (B * U + U) ∧
      U = (α + U + (α + U) / ((1 + B) * U - 1)) /
        (B * ((α + U) / ((1 + B) * U - 1)) + (α + U) / ((1 + B) * U - 1))) := by
  have hc : 0 < 1 + B := by linarith
  constructor
  · intro U V hU hV hcyc
    obtain ⟨hu, hv⟩ := NormalHyperbolicity.one_lt_scaled_cycle hα hB hU hV hcyc
    have hU_gt : 1 / (1 + B) < U := (div_lt_iff₀ hc).2 (by linarith)
    have hV_gt : 1 / (1 + B) < V := (div_lt_iff₀ hc).2 (by linarith)
    have hV_eq : V = (α + U) / ((1 + B) * U - 1) := by
      rw [eq_div_iff (by linarith)]
      linear_combination hcyc
    refine ⟨hU_gt, hV_gt, hV_eq, ?_⟩
    have hsq_rad : Real.sqrt (1 + α * (1 + B)) ^ 2 = 1 + α * (1 + B) :=
      Real.sq_sqrt (by positivity)
    have hrad_pos : 0 < Real.sqrt (1 + α * (1 + B)) :=
      Real.sqrt_pos.mpr (by positivity)
    constructor
    · intro hUV
      subst hUV
      have hquad : ((1 + B) * U - 1) ^ 2 = Real.sqrt (1 + α * (1 + B)) ^ 2 := by
        rw [hsq_rad]
        linear_combination (1 + B) * hcyc
      have hpos_lhs : 0 < (1 + B) * U - 1 := by linarith
      have heq_lin : (1 + B) * U - 1 = Real.sqrt (1 + α * (1 + B)) := by
        nlinarith [sq_nonneg ((1 + B) * U - 1 - Real.sqrt (1 + α * (1 + B)))]
      rw [eq_div_iff hc.ne']
      linarith
    · intro hU_bar
      have hU_mul : (1 + B) * U - 1 = Real.sqrt (1 + α * (1 + B)) := by
        rw [hU_bar]; field_simp [hc.ne']; ring
      have hprod1 : ((1 + B) * U - 1) * ((1 + B) * V - 1) = 1 + α * (1 + B) := by
        linear_combination (1 + B) * hcyc
      have hprod2 : ((1 + B) * U - 1) ^ 2 = 1 + α * (1 + B) := by
        rw [hU_mul, hsq_rad]
      have hV_mul : (1 + B) * V - 1 = (1 + B) * U - 1 := by
        nlinarith [hprod1, hprod2, hU_mul, hrad_pos]
      nlinarith [hc]
  · intro U hU
    have hu : 1 < (1 + B) * U := by
      have := (div_lt_iff₀ hc).1 hU; linarith
    have hU0 : 0 < U := lt_trans (by positivity) hU
    have hd : 0 < (1 + B) * U - 1 := by linarith
    have hV : 0 < (α + U) / ((1 + B) * U - 1) := div_pos (by linarith) hd
    set V := (α + U) / ((1 + B) * U - 1) with hVdef
    have hVeq : ((1 + B) * U - 1) * V = α + U := by
      rw [hVdef]; field_simp
    refine ⟨hV, ?_, ?_⟩
    · rw [eq_div_iff (by positivity)]
      linear_combination hVeq
    · rw [eq_div_iff (by positivity)]
      linear_combination hVeq

/-- **Theorem 1.5(b) (Quantitative Log-Limit Enclosure and Open-Set Prime Two-Cycle Criterion):**
For every `α ≥ 0`, `B > 0`, and positive solution `x`, the parity limits `(U, V)` satisfy
`|log (U / x 0)| + |log (V / x 1)| ≤ 3 * E 0 / (1 - q)`. Consequently, whenever the initial data
satisfy the open condition `3 * E 0 / (1 - q) < |log (x 1 / x 0)|`, the limiting orbit has
strict prime period two (`U ≠ V`). -/
theorem prime_two_cycle_of_small_initial_energy (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) :
    let X : ℕ → ℝ := fun n => Real.log (x (n + 2) / x n)
    let E : ℕ → ℝ := fun n => max (max |X n| |X (n + 1)|) |X (n + 1) - X n|
    let p : ℝ := B / (1 + B)
    let η : ℝ := min (1 / 2)
      (min (p * Real.exp (-E 0) / ((1 - p) + p * Real.exp (E 0)))
        ((1 - p) / ((1 - p) + p * Real.exp (E 0))))
    let δ : ℝ := Real.exp (-E 0 / 2) / (Real.exp (-E 0 / 2) + Real.exp (E 0))
    let q : ℝ := 1 - η ^ 2 * δ
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V) ∧
      (1 + B) * U * V = α + U + V ∧
      |Real.log (U / x 0)| + |Real.log (V / x 1)| ≤ 3 * E 0 / (1 - q) ∧
      (3 * E 0 / (1 - q) < |Real.log (x 1 / x 0)| → U ≠ V) := by
  intro X E p η δ q
  obtain ⟨U, V, hU, hV, he, ho, -, -, hcyc⟩ :=
    critical_case_alpha_nonneg α B hα hB x h0 h1 h2 hrec
  obtain ⟨hq0, hq1, hmono, hdec⟩ := energy_contraction α B hα hB x h0 h1 h2 hrec
  have hx := Case181Aux.pos_of_rec_one hα hB h0 h1 h2 hrec
  have hXE (n : ℕ) : |X n| ≤ E n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hE0 : 0 ≤ E 0 := (abs_nonneg _).trans (hXE 0)
  have hanti : Antitone E := antitone_nat_of_succ_le hmono
  have hfin (K : ℕ) :
      |Real.log (x (2 * K) / x 0)| + |Real.log (x (2 * K + 1) / x 1)| ≤
        3 * E 0 / (1 - q) :=
    (Case181Aux.abs_log_parities_le_sum hx K).trans
      (Case181Parity.sum_range_le_three_div hXE hE0 hanti hq0 hq1 hdec (2 * K))
  have hlim_e : Tendsto (fun K : ℕ => |Real.log (x (2 * K) / x 0)|) atTop
      (𝓝 |Real.log (U / x 0)|) :=
    ((Real.continuousAt_log (div_pos hU h0).ne').tendsto.comp (he.div_const (x 0))).abs
  have hlim_o : Tendsto (fun K : ℕ => |Real.log (x (2 * K + 1) / x 1)|) atTop
      (𝓝 |Real.log (V / x 1)|) :=
    ((Real.continuousAt_log (div_pos hV h1).ne').tendsto.comp (ho.div_const (x 1))).abs
  have hencl : |Real.log (U / x 0)| + |Real.log (V / x 1)| ≤ 3 * E 0 / (1 - q) :=
    le_of_tendsto (hlim_e.add hlim_o) (Eventually.of_forall hfin)
  refine ⟨U, V, hU, hV, he, ho, hcyc, hencl, ?_⟩
  intro hsep hUV
  subst hUV
  have hid : Real.log (x 1 / x 0) = Real.log (U / x 0) - Real.log (U / x 1) := by
    rw [Real.log_div h1.ne' h0.ne', Real.log_div hU.ne' h0.ne', Real.log_div hU.ne' h1.ne']
    ring
  have htri : |Real.log (x 1 / x 0)| ≤ |Real.log (U / x 0)| + |Real.log (U / x 1)| := by
    rw [hid]
    exact abs_sub _ _
  linarith

/-- **Theorem 1.5(c) (Large-Middle Prime Two-Cycle Cone; cf. Huang and Knopf 2012, p. 28):**
In Equation `#99` at `γ = 1`, if `x 1 ≥ M ≥ ρ ^ ρ` (`ρ = [2 max(1, B + 1, 1/B)]^30`) and
`x 0, x 2 ≤ x 1 ^ (1/3)`, then the limiting two-cycle satisfies `0 < U < V` (strict prime period two). -/
theorem large_middle_prime_two_cycle (B ρ M : ℝ) (hB : 0 < B)
    (hρ : ρ = (2 * max 1 (max (B + 1) (1 / B))) ^ 30) (hM : ρ ^ ρ ≤ M)
    (x : ℕ → ℝ) (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hrec : ∀ n : ℕ, x (n + 3) = (x (n + 1) + x n) / (B * x (n + 2) + x n))
    (hmid : M ≤ x 1)
    (hleft : x 0 ≤ x 1 ^ ((1 : ℝ) / 3)) (hright : x 2 ≤ x 1 ^ ((1 : ℝ) / 3)) :
    ∃ U V : ℝ, 0 < U ∧ U < V ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 U) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 V) ∧
      V = (V + U) / (B * U + U) ∧
      U = (U + V) / (B * V + V) := by
  obtain ⟨U, V, hU, -, he, ho, e1, e2⟩ := conjecture_5_99_3 B hB x h0 h1 h2 hrec
  have hx := Case181Aux.pos_of_rec_one le_rfl hB h0 h1 h2 (fun n => by simpa using hrec n)
  have hM' : (JournalSeparation.rho B) ^ (JournalSeparation.rho B) ≤ M := by
    have : JournalSeparation.rho B = ρ := by rw [hρ]; rfl
    rw [this]; exact hM
  rw [one_div] at hleft hright
  obtain ⟨n₀, hsep⟩ := JournalSeparation.eventually_separated hB hx hrec hM' hmid hleft hright
  have low : U ≤ JournalSeparation.T B :=
    le_of_tendsto he (eventually_atTop.2 ⟨n₀, fun n hn => (hsep n hn).1⟩)
  have high : JournalSeparation.V B ≤ V :=
    ge_of_tendsto ho (eventually_atTop.2 ⟨n₀, fun n hn => (hsep n hn).2⟩)
  exact ⟨U, V, hU,
    lt_of_le_of_lt low (lt_of_lt_of_le (JournalSeparation.basic hB).2.2.2.2.2.2.1 high),
    he, ho, e1, e2⟩

/-- **Theorem 1.5(d) (Explicit Prime Period-Two Orbit in Equation `#99`):**
For every `B > 0`, the alternating sequence `3 / (1 + B), 3 / (2 * (1 + B)), …` is a positive
prime period-two solution (`U ≠ V`). -/
theorem case_99_limits_can_differ (B : ℝ) (hB : 0 < B) :
    ∃ x : ℕ → ℝ,
      x 0 = 3 / (1 + B) ∧ x 1 = 3 / (2 * (1 + B)) ∧ x 2 = 3 / (1 + B) ∧
      (∀ n : ℕ, x (n + 3) = (x (n + 1) + x n) / (B * x (n + 2) + x n)) ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 (3 / (1 + B))) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 (3 / (2 * (1 + B)))) ∧
      3 / (1 + B) ≠ 3 / (2 * (1 + B)) := by
  have hc : 0 < 1 + B := by linarith
  let x : ℕ → ℝ := fun n => if n % 2 = 0 then 3 / (1 + B) else 3 / (2 * (1 + B))
  have xe (n : ℕ) (h : n % 2 = 0) : x n = 3 / (1 + B) := by simp [x, h]
  have xo (n : ℕ) (h : n % 2 = 1) : x n = 3 / (2 * (1 + B)) := by simp [x, h]
  refine ⟨x, xe 0 rfl, xo 1 rfl, xe 2 rfl, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [xo (n + 3) (by omega), xo (n + 1) (by omega), xe n h, xe (n + 2) (by omega)]
      field_simp; ring
    · rw [xe (n + 3) (by omega), xe (n + 1) (by omega), xo n h, xo (n + 2) (by omega)]
      field_simp; ring
  · exact tendsto_const_nhds.congr (fun k => (xe (2 * k) (by omega)).symm)
  · exact tendsto_const_nhds.congr (fun k => (xo (2 * k + 1) (by omega)).symm)
  · intro h
    field_simp at h
    linarith

/-- **Theorem 1.5(d') (Explicit Prime Period-Two Orbit in Equation `#181`):**
For every `α > 0` and `B > 0`, the alternating sequence `2 / (1 + B), α + 2 / (1 + B), …` is a
positive prime period-two solution (`U ≠ V`). -/
theorem case_181_limits_can_differ (α B : ℝ) (hα : 0 < α) (hB : 0 < B) :
    ∃ x : ℕ → ℝ,
      x 0 = 2 / (1 + B) ∧ x 1 = α + 2 / (1 + B) ∧ x 2 = 2 / (1 + B) ∧
      (∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop (𝓝 (2 / (1 + B))) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (𝓝 (α + 2 / (1 + B))) ∧
      2 / (1 + B) ≠ α + 2 / (1 + B) := by
  have hc : 0 < 1 + B := by linarith
  let x : ℕ → ℝ := fun n => if n % 2 = 0 then 2 / (1 + B) else α + 2 / (1 + B)
  have xe (n : ℕ) (h : n % 2 = 0) : x n = 2 / (1 + B) := by simp [x, h]
  have xo (n : ℕ) (h : n % 2 = 1) : x n = α + 2 / (1 + B) := by simp [x, h]
  refine ⟨x, xe 0 rfl, xo 1 rfl, xe 2 rfl, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [xo (n + 3) (by omega), xo (n + 1) (by omega), xe n h, xe (n + 2) (by omega)]
      field_simp; ring
    · rw [xe (n + 3) (by omega), xe (n + 1) (by omega), xo n h, xo (n + 2) (by omega)]
      have hden : 0 < B * (α + 2 / (1 + B)) + (α + 2 / (1 + B)) := by positivity
      rw [eq_div_iff hden.ne']
      field_simp; ring
  · exact tendsto_const_nhds.congr (fun k => (xe (2 * k) (by omega)).symm)
  · exact tendsto_const_nhds.congr (fun k => (xo (2 * k + 1) (by omega)).symm)
  · intro h
    linarith

/-- **Theorem 1.5(d'') (Constant Equilibrium Solution for All `α ≥ 0, B > 0`):**
For every `α ≥ 0` and `B > 0`, the constant sequence at `(1 + √(1 + α * (1 + B))) / (1 + B)`
solves the critical equation (`U = V`, explaining "not necessarily prime"). -/
theorem equilibrium_limits_can_coincide (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) :
    ∃ x : ℕ → ℝ,
      (∀ n : ℕ, x n = (1 + Real.sqrt (1 + α * (1 + B))) / (1 + B)) ∧
      (∀ n : ℕ, x (n + 3) = (α + x (n + 1) + x n) / (B * x (n + 2) + x n)) ∧
      Tendsto (fun k : ℕ => x (2 * k)) atTop
        (𝓝 ((1 + Real.sqrt (1 + α * (1 + B))) / (1 + B))) ∧
      Tendsto (fun k : ℕ => x (2 * k + 1)) atTop
        (𝓝 ((1 + Real.sqrt (1 + α * (1 + B))) / (1 + B))) := by
  have hc : 0 < 1 + B := by linarith
  have hr : Real.sqrt (1 + α * (1 + B)) ^ 2 = 1 + α * (1 + B) :=
    Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ Real.sqrt (1 + α * (1 + B)) := Real.sqrt_nonneg _
  refine ⟨fun _ => (1 + Real.sqrt (1 + α * (1 + B))) / (1 + B), fun _ => rfl, ?_,
    tendsto_const_nhds, tendsto_const_nhds⟩
  intro n
  dsimp only
  generalize Real.sqrt (1 + α * (1 + B)) = r at hr hr0
  have hden : 0 < B * ((1 + r) / (1 + B)) + (1 + r) / (1 + B) := by positivity
  rw [eq_div_iff hden.ne']
  field_simp
  linear_combination (1 + B) * hr

/-! ## 6. Exact Two-Step Jacobian and Strict Normal Hyperbolicity Along `𝓗_{α, B}` -/

/-- **Theorem 1.6(a) (Exact `3 × 3` Jacobian and Characteristic Polynomial of `G = T ∘ T`):**
At every point `(U, V) ∈ (0, ∞)²` on the period-two hyperbola `(1 + B) U V = α + U + V`
(`α ≥ 0, B > 0`), the two-step state map `G = T ∘ T` on `Fin 3 → ℝ` fixes `x₀ = ![U, V, U]`,
is Frechet differentiable at `x₀`, and its `3 × 3` Jacobian matrix
`J = LinearMap.toMatrix' (fderiv ℝ G x₀).toLinearMap` fixes the nonzero tangent vector
`![U - 1 / (1 + B), -(V - 1 / (1 + B)), U - 1 / (1 + B)]` and has characteristic polynomial
`(X - 1) * (X ^ 2 - C τ * X + C Δ)` with `τ = p^2 + 1 - (a_u + a_v)` and `Δ = (p - a_u)(p - a_v)`. -/
theorem two_cycle_jacobian_charpoly (α B U V : ℝ) (hα : 0 ≤ α) (hB : 0 < B)
    (hU : 0 < U) (hV : 0 < V) (hcyc : (1 + B) * U * V = α + U + V) :
    let p : ℝ := B / (1 + B)
    let u : ℝ := (1 + B) * U
    let v : ℝ := (1 + B) * V
    let a_u : ℝ := 1 - 1 / u
    let a_v : ℝ := 1 - 1 / v
    let τ : ℝ := p ^ 2 + 1 - (a_u + a_v)
    let Δ : ℝ := (p - a_u) * (p - a_v)
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun x => ![x 1, x 2, (α + x 1 + x 0) / (B * x 2 + x 0)]
    let G : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => T (T x)
    let x₀ : Fin 3 → ℝ := ![U, V, U]
    let w_tan : Fin 3 → ℝ := ![U - 1 / (1 + B), -(V - 1 / (1 + B)), U - 1 / (1 + B)]
    let J : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' (fderiv ℝ G x₀).toLinearMap
    G x₀ = x₀ ∧
      DifferentiableAt ℝ G x₀ ∧
      w_tan ≠ 0 ∧
      J.mulVec w_tan = w_tan ∧
      J.charpoly = (X - 1) * (X ^ 2 - C τ * X + C Δ) := by
  intro p u v a_u a_v τ Δ T G x₀ w_tan J
  have hc : 0 < 1 + B := by linarith
  obtain ⟨hu1, _⟩ := NormalHyperbolicity.one_lt_scaled_cycle hα hB hU hV hcyc
  have hU_gt : 1 / (1 + B) < U := (div_lt_iff₀ hc).2 (by linarith)
  have hG_eq : G = NormalHyperbolicity.twoStepMap α B := rfl
  have hderiv := NormalHyperbolicity.hasFDerivAt_twoStepMap hB hU hV hcyc
  have hJ_eq : J = NormalHyperbolicity.stepJac α B V U V *
      NormalHyperbolicity.stepJac α B U V U := by
    dsimp [J]
    rw [hG_eq, hderiv.fderiv, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']
  have hwtan_ne : w_tan ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero 0
    simp only [w_tan, Matrix.cons_val_zero, Pi.zero_apply] at h0
    linarith
  refine ⟨?_, ?_, hwtan_ne, ?_, ?_⟩
  · rw [hG_eq]
    exact NormalHyperbolicity.twoStepMap_fixed hB hU hV hcyc
  · rw [hG_eq]
    exact hderiv.differentiableAt
  · rw [hJ_eq]
    exact NormalHyperbolicity.twoStepJac_fixes_tangent hB hU hV hcyc
  · rw [hJ_eq]
    exact NormalHyperbolicity.charpoly_twoStepJac hB hU hV hcyc

/-- **Theorem 1.6(b) (Strict Jury Stability and Normal Hyperbolicity Along `𝓗_{α, B}`):**
At every point `(U, V) ∈ (0, ∞)²` on `(1 + B) U V = α + U + V` (`α ≥ 0, B > 0`), the transverse
quadratic `z^2 - τ z + Δ` satisfies all three Jury conditions strictly (`|Δ| < 1`,
`1 + Δ - τ = (1 - p)(a_u + a_v) + a_u a_v > 0`, and `1 + Δ + τ > (1 - p)^2 + p^2 ≥ 1/2`),
`1` is not a root of `z^2 - τ z + Δ` (algebraic simplicity of the tangent eigenvalue `1`), and
every complex root `z ∈ ℂ` of `z^2 - τ z + Δ = 0` satisfies `‖z‖ < 1`. -/
theorem two_cycle_normal_hyperbolicity (α B U V : ℝ) (hα : 0 ≤ α) (hB : 0 < B)
    (hU : 0 < U) (hV : 0 < V) (hcyc : (1 + B) * U * V = α + U + V) :
    let p : ℝ := B / (1 + B)
    let u : ℝ := (1 + B) * U
    let v : ℝ := (1 + B) * V
    let a_u : ℝ := 1 - 1 / u
    let a_v : ℝ := 1 - 1 / v
    let τ : ℝ := p ^ 2 + 1 - (a_u + a_v)
    let Δ : ℝ := (p - a_u) * (p - a_v)
    1 < u ∧ 1 < v ∧
      |Δ| < 1 ∧
      1 + Δ - τ = (1 - p) * (a_u + a_v) + a_u * a_v ∧
      0 < 1 + Δ - τ ∧
      (1 - p) ^ 2 + p ^ 2 < 1 + Δ + τ ∧
      (1 : ℝ) / 2 ≤ (1 - p) ^ 2 + p ^ 2 ∧
      (1 : ℝ) ^ 2 - τ * 1 + Δ ≠ 0 ∧
      (∀ z : ℂ, z ^ 2 - (τ : ℂ) * z + (Δ : ℂ) = 0 → ‖z‖ < 1) := by
  intro p u v a_u a_v τ Δ
  obtain ⟨hu1, hv1⟩ := NormalHyperbolicity.one_lt_scaled_cycle hα hB hU hV hcyc
  obtain ⟨hΔ, hid1, hpos1, hpos2, hhalf⟩ :=
    NormalHyperbolicity.jury_inequalities hα hB hU hV hcyc
  have h1_not_root : (1 : ℝ) ^ 2 - τ * 1 + Δ ≠ 0 := by linarith
  have hroots : ∀ z : ℂ, z ^ 2 - (τ : ℂ) * z + (Δ : ℂ) = 0 → ‖z‖ < 1 := by
    intro z hz
    exact NormalHyperbolicity.norm_lt_one_of_jury_quadratic
      (abs_lt.mp hΔ).2 hpos1 (by linarith) hz
  exact ⟨hu1, hv1, hΔ, hid1, hpos1, hpos2, hhalf, h1_not_root, hroots⟩

/-! ## 7. Discrete Gronwall Product and Iterated Jacobian Bounds (`Open Problems 4.3.1–4.3.3`) -/

/-- **Theorem 1.7(a) (Discrete Gronwall Product Inequality):**
For all `C ≥ 0`, `0 ≤ r < 1`, and `m : ℕ`,
`∏ k ∈ Finset.range m, (1 + C * r ^ k) ≤ Real.exp (C / (1 - r))`. -/
theorem discrete_gronwall_prod_le_exp (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m : ℕ) :
    ∏ k ∈ Finset.range m, (1 + C * r ^ k) ≤ Real.exp (C / (1 - r)) :=
  NormalHyperbolicity.discrete_gronwall_prod_le_exp hC hr0 hr1 m

/-- **Theorem 1.7(b) (Uniform Iterated Jacobian Bound for Cycle Selection):**
In any real normed space `E`, if `A : E →L[ℝ] E` is power-bounded (`∀ j, ‖A ^ j‖ ≤ C₂`) and the
perturbations `Err : ℕ → E →L[ℝ] E` decay geometrically (`‖Err k‖ ≤ C₁ * L * (r ^ 2) ^ k` with
`0 ≤ C₁, 0 ≤ L, 0 ≤ r < 1`), then the iterated linearizations `P : ℕ → E →L[ℝ] E` (`P 0 = id`,
`P (k + 1) = (A + Err k).comp (P k)`) satisfy the uniform Lipschitz bound
`‖P m‖ ≤ C₂ * Real.exp (C₁ * C₂ * L / (1 - r ^ 2))` for all `m : ℕ`. -/
theorem iterated_jacobian_gronwall_bound
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (Err : ℕ → E →L[ℝ] E) (P : ℕ → E →L[ℝ] E)
    (C₁ C₂ L r : ℝ) (hC₁ : 0 ≤ C₁) (hL : 0 ≤ L) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpow : ∀ j : ℕ, ‖A ^ j‖ ≤ C₂)
    (herr : ∀ k : ℕ, ‖Err k‖ ≤ C₁ * L * (r ^ 2) ^ k)
    (hP0 : P 0 = ContinuousLinearMap.id ℝ E)
    (hPstep : ∀ k : ℕ, P (k + 1) = (A + Err k).comp (P k))
    (m : ℕ) :
    ‖P m‖ ≤ C₂ * Real.exp (C₁ * C₂ * L / (1 - r ^ 2)) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have h := NormalHyperbolicity.perturbed_operator_prod_norm_le
    A Err P C₂ (C₁ * L) (r ^ 2) (mul_nonneg hC₁ hL) hr2_0 hr2_1 hpow herr hP0 hPstep m
  simpa [mul_assoc, mul_left_comm C₂ C₁ L] using h

end CriticalPeriodTwoStatements
