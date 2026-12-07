import Case176GlobalAttractor.Stability
import Case176GlobalAttractor.LogBoxContraction

/-!
# Headline Statements: Global Asymptotic Stability on and off the `C = 2` Segment of Equation #176

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Indexing Convention
Throughout, a sequence `x : ℕ → ℝ` satisfying
`x (n + 3) = (α + β * x (n + 2) + δ * x n) / (C * x (n + 1) + D * x n)`
matches the Camouzis–Ladas (2008, §5.176, p. 383) initial-value indexing `(x_{-2}, x_{-1}, x_0)`
via `(x 0, x 1, x 2) = (x_{-2}, x_{-1}, x_0)` and `x k = x_{k - 2}`.
-/

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace Case176Statements

/-- **Theorem 1.1 (Global Asymptotic Stability on the Segment `C = 2, α = 2 - β, 0 < β ≤ 2`):**
For every `0 < β ≤ 2`, in the normalized recurrence
`x_{n+3} = ((2 - β) + β x_{n+2} + x_n) / (2 x_{n+1} + x_n)`:
1. `1` is the unique positive equilibrium;
2. `1` is Lyapunov stable;
3. every positive solution converges to `1`.
This proves the implication (and the conclusion) of Camouzis–Ladas (2008, p. 383)
Conjecture 5.176.1 at every point `(2 - β, β, 2)` with `0 < β < 2`, as well as the boundary
endpoint `β = 2` (`α = 0`). -/
theorem case176_segment_C2 (β : ℝ) (hβ : 0 < β) (hβ2 : β ≤ 2) :
    (∀ c : ℝ, 0 < c → (c = ((2 - β) + β * c + c) / (2 * c + c) ↔ c = 1)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = ((2 - β) + β * x (n + 2) + x n) / (2 * x (n + 1) + x n)) →
      |x 0 - 1| < δ → |x 1 - 1| < δ → |x 2 - 1| < δ → ∀ n, |x n - 1| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = ((2 - β) + β * x (n + 2) + x n) / (2 * x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 1)) := by
  have orbit : ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = ((2 - β) + β * x (n + 2) + x n) / (2 * x (n + 1) + x n)) →
      Case176GlobalAttractor.IsPositiveCase176Orbit (2 - β) β 2 x :=
    fun x hpos hrec => ⟨hpos, fun n => by rw [hrec n]; rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    constructor
    · intro h
      have h3 : 0 < 2 * c + c := by linarith
      rw [eq_div_iff h3.ne'] at h
      have : (c - 1) * (3 * c + (2 - β)) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · linarith
      · nlinarith
    · rintro rfl
      field_simp
      ring
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := Case176GlobalAttractor.stable hβ hβ2 ε hε
    exact ⟨δ, hδ, fun x hpos hrec => h x (orbit x hpos hrec)⟩
  · intro x hpos hrec
    exact Case176GlobalAttractor.converges (orbit x hpos hrec) hβ hβ2

/-- **Corollary 1.2 (Case #94 Endpoint `(β, C) = (2, 2)`, `α = 0`):**
For Equation #94 (`x_{n+3} = (2 x_{n+2} + x_n) / (2 x_{n+1} + x_n)`), `1` is the unique positive
equilibrium, is Lyapunov stable, and attracts every positive solution, confirming
Camouzis–Ladas (2008, §5.94, p. 270) Conjecture 5.94.1 at `(β, C) = (2, 2)`. -/
theorem case94_endpoint_beta2_C2 :
    (∀ c : ℝ, 0 < c → (c = (2 * c + c) / (2 * c + c) ↔ c = 1)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 * x (n + 2) + x n) / (2 * x (n + 1) + x n)) →
      |x 0 - 1| < δ → |x 1 - 1| < δ → |x 2 - 1| < δ → ∀ n, |x n - 1| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 * x (n + 2) + x n) / (2 * x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 1)) := by
  have h := case176_segment_C2 2 (by norm_num) le_rfl
  simpa [sub_self, zero_add] using h

/-- **Theorem 1.3(a) (Unnormalized Five-Parameter Scaling Equivalence):**
For any `α ≥ 0` and `β, δ, C, D > 0`, letting `α' = α D / δ²`, `β' = β / δ`, `C' = C / D`,
global asymptotic stability of a positive equilibrium `ȳ` for the normalized recurrence
`y_{n+3} = (α' + β' y_{n+2} + y_n) / (C' y_{n+1} + y_n)` holds if and only if `(δ / D) ȳ` is
globally asymptotically stable for `x_{n+3} = (α + β x_{n+2} + δ x_n) / (C x_{n+1} + D x_n)`. -/
theorem case176_unnormalized_gas_iff
    {α β δ C D ybar : ℝ}
    (_hα : 0 ≤ α) (_hβ : 0 < β) (hδ : 0 < δ) (hC : 0 < C) (hD : 0 < D) (_hybar : 0 < ybar) :
    let α' := α * D / δ ^ 2
    let β' := β / δ
    let C' := C / D
    let xbar := (δ / D) * ybar
    ((∀ c : ℝ, 0 < c → (c = (α' + β' * c + c) / (C' * c + c) ↔ c = ybar)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
        (∀ n, y (n + 3) = (α' + β' * y (n + 2) + y n) / (C' * y (n + 1) + y n)) →
        |y 0 - ybar| < η → |y 1 - ybar| < η → |y 2 - ybar| < η → ∀ n, |y n - ybar| < ε) ∧
      (∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
        (∀ n, y (n + 3) = (α' + β' * y (n + 2) + y n) / (C' * y (n + 1) + y n)) →
        Tendsto y atTop (𝓝 ybar))) ↔
    ((∀ c : ℝ, 0 < c → (c = (α + β * c + δ * c) / (C * c + D * c) ↔ c = xbar)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (∀ n, x (n + 3) = (α + β * x (n + 2) + δ * x n) / (C * x (n + 1) + D * x n)) →
        |x 0 - xbar| < η → |x 1 - xbar| < η → |x 2 - xbar| < η → ∀ n, |x n - xbar| < ε) ∧
      (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (∀ n, x (n + 3) = (α + β * x (n + 2) + δ * x n) / (C * x (n + 1) + D * x n)) →
        Tendsto x atTop (𝓝 xbar))) := by
  intro α' β' C' xbar
  have hscale : 0 < D / δ := div_pos hD hδ
  have hinv : 0 < δ / D := div_pos hδ hD
  have hδne : δ ≠ 0 := hδ.ne'
  have hDne : D ≠ 0 := hD.ne'
  have horb_x_to_y : ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (α + β * x (n + 2) + δ * x n) / (C * x (n + 1) + D * x n)) →
      (∀ n, 0 < (D / δ) * x n) ∧
      (∀ n, (D / δ) * x (n + 3) =
        (α' + β' * ((D / δ) * x (n + 2)) + (D / δ) * x n) /
          (C' * ((D / δ) * x (n + 1)) + (D / δ) * x n)) := by
    intro x hpos hrec
    have h := (Case176GlobalAttractor.unnormalized_orbit_iff hδ hC hD x).mp ⟨hpos, hrec⟩
    exact ⟨h.1, fun n => h.2 n⟩
  have horb_y_to_x : ∀ y : ℕ → ℝ, (∀ n, 0 < y n) →
      (∀ n, y (n + 3) = (α' + β' * y (n + 2) + y n) / (C' * y (n + 1) + y n)) →
      (∀ n, 0 < (δ / D) * y n) ∧
      (∀ n, (δ / D) * y (n + 3) =
        (α + β * ((δ / D) * y (n + 2)) + δ * ((δ / D) * y n)) /
          (C * ((δ / D) * y (n + 1)) + D * ((δ / D) * y n))) := by
    intro y hypos hyrec
    let x : ℕ → ℝ := fun n => (δ / D) * y n
    have hxy : (fun n => (D / δ) * x n) = y := by
      ext n; dsimp [x]; field_simp [hδne, hDne]
    have horb : Case176GlobalAttractor.IsPositiveCase176Orbit α' β' C' (fun n => (D / δ) * x n) := by
      rw [hxy]; exact ⟨hypos, fun n => hyrec n⟩
    exact (Case176GlobalAttractor.unnormalized_orbit_iff hδ hC hD x).mpr horb
  constructor
  · rintro ⟨heq_y, hstab_y, hattr_y⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have hcy : 0 < (D / δ) * c := mul_pos hscale hc
      have hiff := heq_y ((D / δ) * c) hcy
      have hstep_eq : ((D / δ) * c =
          (α' + β' * ((D / δ) * c) + (D / δ) * c) / (C' * ((D / δ) * c) + (D / δ) * c)) ↔
          c = (α + β * c + δ * c) / (C * c + D * c) := by
        have hd1 : C * c + D * c ≠ 0 := (by positivity : 0 < C * c + D * c).ne'
        have hd2 : C' * ((D / δ) * c) + (D / δ) * c ≠ 0 := by
          dsimp [C']; positivity
        constructor <;> intro h
        · have key : (D / δ) * c = (D / δ) * ((α + β * c + δ * c) / (C * c + D * c)) := by
            rw [h]; dsimp [α', β', C']; field_simp [hδne, hDne, hd1, hd2]
          exact mul_left_cancel₀ hscale.ne' key
        · conv_lhs => rw [h]
          dsimp [α', β', C']; field_simp [hδne, hDne, hd1, hd2]
      have hval_eq : (D / δ) * c = ybar ↔ c = xbar := by
        dsimp [xbar]
        constructor <;> intro h
        · calc c = (δ / D) * ((D / δ) * c) := by field_simp [hδne, hDne]
            _ = (δ / D) * ybar := by rw [h]
        · rw [h]; field_simp [hδne, hDne]
      exact hstep_eq.symm.trans (hiff.trans hval_eq)
    · intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := hstab_y ((D / δ) * ε) (mul_pos hscale hε)
      refine ⟨(δ / D) * η, mul_pos hinv hη_pos, fun x hpos hrec d0 d1 d2 n => ?_⟩
      obtain ⟨hypos, hyrec⟩ := horb_x_to_y x hpos hrec
      have hdist : ∀ k, |x k - xbar| < (δ / D) * η → |(D / δ) * x k - ybar| < η := by
        intro k hk
        have hid : (D / δ) * x k - ybar = (D / δ) * (x k - xbar) := by
          dsimp [xbar]; field_simp [hδne, hDne]
        rw [hid, abs_mul, abs_of_pos hscale]
        have := mul_lt_mul_of_pos_left hk hscale
        have h1 : (D / δ) * ((δ / D) * η) = η := by field_simp [hδne, hDne]
        rwa [h1] at this
      have hout := hη (fun k => (D / δ) * x k) hypos hyrec (hdist 0 d0) (hdist 1 d1) (hdist 2 d2) n
      have hid : (D / δ) * x n - ybar = (D / δ) * (x n - xbar) := by
        dsimp [xbar]; field_simp [hδne, hDne]
      rw [hid, abs_mul, abs_of_pos hscale] at hout
      exact lt_of_mul_lt_mul_left hout hscale.le
    · intro x hpos hrec
      obtain ⟨hypos, hyrec⟩ := horb_x_to_y x hpos hrec
      have ht := (hattr_y (fun n => (D / δ) * x n) hypos hyrec).const_mul (δ / D)
      have hEq : (fun n => (δ / D) * ((D / δ) * x n)) = x := by
        ext n; field_simp [hδne, hDne]
      rwa [hEq] at ht
  · rintro ⟨heq_x, hstab_x, hattr_x⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have hcx : 0 < (δ / D) * c := mul_pos hinv hc
      have hiff := heq_x ((δ / D) * c) hcx
      have hstep_eq : ((δ / D) * c =
          (α + β * ((δ / D) * c) + δ * ((δ / D) * c)) /
            (C * ((δ / D) * c) + D * ((δ / D) * c))) ↔
          c = (α' + β' * c + c) / (C' * c + c) := by
        have hd1 : C * ((δ / D) * c) + D * ((δ / D) * c) ≠ 0 := by positivity
        have hd2 : C' * c + c ≠ 0 := by dsimp [C']; positivity
        constructor <;> intro h
        · have key : (δ / D) * c = (δ / D) * ((α' + β' * c + c) / (C' * c + c)) := by
            rw [h]; dsimp [α', β', C']; field_simp [hδne, hDne, hd1, hd2]
          exact mul_left_cancel₀ hinv.ne' key
        · conv_lhs => rw [h]
          dsimp [α', β', C']; field_simp [hδne, hDne, hd1, hd2]
      have hval_eq : (δ / D) * c = xbar ↔ c = ybar := by
        dsimp [xbar]
        exact ⟨fun h => mul_left_cancel₀ hinv.ne' h, fun h => by rw [h]⟩
      exact hstep_eq.symm.trans (hiff.trans hval_eq)
    · intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := hstab_x ((δ / D) * ε) (mul_pos hinv hε)
      refine ⟨(D / δ) * η, mul_pos hscale hη_pos, fun y hypos hyrec d0 d1 d2 n => ?_⟩
      obtain ⟨hxpos, hxrec⟩ := horb_y_to_x y hypos hyrec
      have hdist : ∀ k, |y k - ybar| < (D / δ) * η → |(δ / D) * y k - xbar| < η := by
        intro k hk
        have hid : (δ / D) * y k - xbar = (δ / D) * (y k - ybar) := by dsimp [xbar]; ring
        rw [hid, abs_mul, abs_of_pos hinv]
        have := mul_lt_mul_of_pos_left hk hinv
        have h1 : (δ / D) * ((D / δ) * η) = η := by field_simp [hδne, hDne]
        rwa [h1] at this
      have hout := hη (fun k => (δ / D) * y k) hxpos hxrec (hdist 0 d0) (hdist 1 d1) (hdist 2 d2) n
      have hid : (δ / D) * y n - xbar = (δ / D) * (y n - ybar) := by dsimp [xbar]; ring
      rw [hid, abs_mul, abs_of_pos hinv] at hout
      exact lt_of_mul_lt_mul_left hout hinv.le
    · intro y hypos hyrec
      obtain ⟨hxpos, hxrec⟩ := horb_y_to_x y hypos hyrec
      have ht := (hattr_x (fun n => (δ / D) * y n) hxpos hxrec).const_mul (D / δ)
      have hEq : (fun n => (D / δ) * ((δ / D) * y n)) = y := by
        ext n; field_simp [hδne, hDne]
      have hval : (D / δ) * xbar = ybar := by dsimp [xbar]; field_simp [hδne, hDne]
      rwa [hEq, hval] at ht

/-- **Theorem 1.3(b) (Unnormalized Five-Parameter Segment `C = 2 D, α D + β δ = 2 δ²`):**
For all `α ≥ 0` and `β, δ, C, D > 0` satisfying `C = 2 * D`, `β ≤ 2 * δ`, and
`α * D + β * δ = 2 * δ ^ 2`, the equilibrium `x̄ = δ / D` of
`x_{n+3} = (α + β x_{n+2} + δ x_n) / (C x_{n+1} + D x_n)` is the unique positive equilibrium,
is Lyapunov stable, and attracts every positive solution. -/
theorem case176_segment_unnormalized
    (α β δ C D : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : 0 < δ) (hC : 0 < C) (hD : 0 < D)
    (hC2 : C = 2 * D) (hβ2 : β ≤ 2 * δ) (hseg : α * D + β * δ = 2 * δ ^ 2) :
    let xbar := δ / D
    (∀ c : ℝ, 0 < c → (c = (α + β * c + δ * c) / (C * c + D * c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ η > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (α + β * x (n + 2) + δ * x n) / (C * x (n + 1) + D * x n)) →
      |x 0 - xbar| < η → |x 1 - xbar| < η → |x 2 - xbar| < η → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (α + β * x (n + 2) + δ * x n) / (C * x (n + 1) + D * x n)) →
      Tendsto x atTop (𝓝 xbar)) := by
  have hβ' : 0 < β / δ := div_pos hβ hδ
  have hβ'2 : β / δ ≤ 2 := (div_le_iff₀ hδ).mpr hβ2
  have hα' : α * D / δ ^ 2 = 2 - β / δ := by
    have hδne : δ ≠ 0 := hδ.ne'
    field_simp [hδne]
    linarith
  have hC' : C / D = 2 := by rw [hC2, mul_div_cancel_right₀ _ hD.ne']
  have hnorm := case176_segment_C2 (β / δ) hβ' hβ'2
  rw [← hα', ← hC'] at hnorm
  have hiff := (case176_unnormalized_gas_iff hα hβ hδ hC hD zero_lt_one).mp hnorm
  simpa [mul_one] using hiff

/-- **Proposition 1.4 (Uniform Compact Absorbing Box for Equation #176; Knopf & Huang 2007, Theorem 1, pp. 1060–1061):**
For all `α ≥ 0`, `β > 0`, `C > 0`, with `K = min(β/C², min C 1)`, `D_c = 2α/K + 2`,
`E_c = 2β/K`, `U = 2 max((α + β D_c)/K, max(β E_c / C, 1))`, and
`L = min(β² / (U C (C + 1)), 1) > 0`, every positive solution satisfies `x n ≤ U` for all `n ≥ 7`
(fifth iterate onward) and `L ≤ x n` for all `n ≥ 11` (ninth iterate onward). -/
theorem compact_absorbing_box_case176
    (α β C : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) :
    let K := min (β / C ^ 2) (min C 1)
    let Dc := 2 * α / K + 2
    let Ec := 2 * β / K
    let U := 2 * max ((α + β * Dc) / K) (max (β * Ec / C) 1)
    let L := min (β ^ 2 / (U * C * (C + 1))) 1
    0 < L ∧ ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (α + β * x (n + 2) + x n) / (C * x (n + 1) + x n)) →
      (∀ n ≥ 7, x n ≤ U) ∧ (∀ n ≥ 11, L ≤ x n) := by
  dsimp only
  refine ⟨Case176GlobalAttractor.journalLower_pos hβ hC, fun x hpos hrec => ?_⟩
  have h := Case176GlobalAttractor.journal_theorem_one hα hβ hC ⟨hpos, hrec⟩
  exact ⟨h.2.1, h.2.2⟩

/-- **Proposition 1.5 (Equilibrium One-Step `ℓ_∞` Lipschitz Obstruction for `β > 1`):**
Whenever `α ≥ 0`, `β > 1`, `C > 0`, and `C ≤ α + β`, at the unique positive equilibrium
`x̄ = (β + 1 + √((β + 1)² + 4 (C + 1) α)) / (2 (C + 1))`, both the Euclidean one-step update
`F(z) = (α + β z_2 + z_0) / (C z_1 + z_0)` at `(x̄, x̄, x̄)` and its logarithmic conjugate
`F_log(u) = log F(exp u)` at `(log x̄, log x̄, log x̄)` are differentiable with partial derivatives
`((1 - x̄) / ((C + 1) x̄), -C / (C + 1), β / ((C + 1) x̄))`, whose `ℓ_1` sum (the Euclidean and
unweighted logarithmic `ℓ_∞` derivative norms) equals `1 + (β - 1) / ((C + 1) x̄) > 1`. -/
theorem one_step_lipschitz_obstruction_gt_one
    (α β C : ℝ) (hα : 0 ≤ α) (hβ1 : 1 < β) (hC : 0 < C) (hsum : C ≤ α + β) :
    let xbar := (β + 1 + Real.sqrt ((β + 1) ^ 2 + 4 * (C + 1) * α)) / (2 * (C + 1))
    let F : (Fin 3 → ℝ) → ℝ := fun z => (α + β * z 2 + z 0) / (C * z 1 + z 0)
    let F_log : (Fin 3 → ℝ) → ℝ := fun u => Real.log (F (fun j => Real.exp (u j)))
    let zbar : Fin 3 → ℝ := fun _ => xbar
    let ubar : Fin 3 → ℝ := fun _ => Real.log xbar
    let r : Fin 3 → ℝ := ![(1 - xbar) / ((C + 1) * xbar), -C / (C + 1), β / ((C + 1) * xbar)]
    DifferentiableAt ℝ F zbar ∧
    DifferentiableAt ℝ F_log ubar ∧
    (∀ j : Fin 3, (fderiv ℝ F zbar) (Pi.single j 1) = r j) ∧
    (∀ j : Fin 3, (fderiv ℝ F_log ubar) (Pi.single j 1) = r j) ∧
    (∑ j : Fin 3, |(fderiv ℝ F zbar) (Pi.single j 1)| = 1 + (β - 1) / ((C + 1) * xbar)) ∧
    (∑ j : Fin 3, |(fderiv ℝ F_log ubar) (Pi.single j 1)| = 1 + (β - 1) / ((C + 1) * xbar)) ∧
    1 < 1 + (β - 1) / ((C + 1) * xbar) := by
  intro xbar F F_log zbar ubar r
  have hβ : 0 < β := lt_trans zero_lt_one hβ1
  have hxbar_pos : 0 < xbar := Case176GlobalAttractor.case176Equilibrium_pos hα hβ hC
  have hxbar_ne : xbar ≠ 0 := hxbar_pos.ne'
  have hC1_pos : 0 < C + 1 := by linarith
  have hC1_ne : C + 1 ≠ 0 := hC1_pos.ne'
  have hquad : (C + 1) * xbar ^ 2 - (β + 1) * xbar - α = 0 :=
    Case176GlobalAttractor.case176Equilibrium_quad hα hβ hC
  have hN_val : α + β * xbar + xbar = (C + 1) * xbar ^ 2 := by linear_combination -hquad
  have hD_val : C * xbar + xbar = (C + 1) * xbar := by ring
  -- 1. Logarithmic conjugate `F_log` derivative at `ubar`
  have hexp_ubar : ∀ j : Fin 3, Real.exp (ubar j) = xbar := fun _ => Real.exp_log hxbar_pos
  have hFlog_eq : F_log = fun u =>
      Real.log (α + 1 * Real.exp (u 0) + 0 * Real.exp (u 1) + β * Real.exp (u 2)) -
      Real.log (0 + 1 * Real.exp (u 0) + C * Real.exp (u 1) + 0 * Real.exp (u 2)) := by
    ext u
    dsimp [F_log, F]
    have hNu : 0 < α + β * Real.exp (u 2) + Real.exp (u 0) := by positivity
    have hDu : 0 < C * Real.exp (u 1) + Real.exp (u 0) := by positivity
    rw [Real.log_div hNu.ne' hDu.ne']
    congr 2 <;> ring
  have hNu_bar_pos : 0 < α + 1 * Real.exp (ubar 0) + 0 * Real.exp (ubar 1) + β * Real.exp (ubar 2) := by
    positivity
  have hDu_bar_pos : 0 < 0 + 1 * Real.exp (ubar 0) + C * Real.exp (ubar 1) + 0 * Real.exp (ubar 2) := by
    positivity
  have hdN_log := (Case176GlobalAttractor.hasFDerivAt_affine_exp α ![1, 0, β] ubar).log hNu_bar_pos.ne'
  have hdD_log := (Case176GlobalAttractor.hasFDerivAt_affine_exp 0 ![1, C, 0] ubar).log hDu_bar_pos.ne'
  have hdFlog : HasFDerivAt F_log (Case176GlobalAttractor.rowCLM r) ubar := by
    rw [hFlog_eq]
    refine (hdN_log.sub hdD_log).congr_fderiv ?_
    ext h
    simp [Case176GlobalAttractor.rowCLM_apply, Fin.sum_univ_three, smul_eq_mul, hexp_ubar, r]
    have hN_sub : α + xbar + β * xbar = (C + 1) * xbar ^ 2 := by linear_combination hN_val
    have hD_sub : xbar + C * xbar = (C + 1) * xbar := by ring
    rw [hN_sub, hD_sub]
    field_simp [hC1_ne, hxbar_ne]
    ring
  -- 2. Euclidean map `F` derivative at `zbar` via `exp (log fN - log fD)` on the open positive octant
  let fN : (Fin 3 → ℝ) → ℝ := fun z => α + β * z 2 + z 0
  let fD : (Fin 3 → ℝ) → ℝ := fun z => C * z 1 + z 0
  have hfN : HasFDerivAt fN (Case176GlobalAttractor.rowCLM ![1, 0, β]) zbar := by
    have p0 : HasFDerivAt (fun z : Fin 3 → ℝ => z 0) (Case176GlobalAttractor.projCLM 0) zbar :=
      (Case176GlobalAttractor.projCLM 0).hasFDerivAt
    have p2 : HasFDerivAt (fun z : Fin 3 → ℝ => β * z 2)
        (β • Case176GlobalAttractor.projCLM 2) zbar :=
      ((Case176GlobalAttractor.projCLM 2).hasFDerivAt (x := zbar)).const_mul β
    refine (((hasFDerivAt_const α zbar).add p2).add p0).congr_fderiv ?_
    ext h
    simp [Case176GlobalAttractor.rowCLM_apply, Fin.sum_univ_three, smul_eq_mul]
    ring
  have hfD : HasFDerivAt fD (Case176GlobalAttractor.rowCLM ![1, C, 0]) zbar := by
    have p0 : HasFDerivAt (fun z : Fin 3 → ℝ => z 0) (Case176GlobalAttractor.projCLM 0) zbar :=
      (Case176GlobalAttractor.projCLM 0).hasFDerivAt
    have p1 : HasFDerivAt (fun z : Fin 3 → ℝ => C * z 1)
        (C • Case176GlobalAttractor.projCLM 1) zbar :=
      ((Case176GlobalAttractor.projCLM 1).hasFDerivAt (x := zbar)).const_mul C
    refine (p1.add p0).congr_fderiv ?_
    ext h
    simp [Case176GlobalAttractor.rowCLM_apply, Fin.sum_univ_three, smul_eq_mul]
    ring
  have hfN_zbar : fN zbar = (C + 1) * xbar ^ 2 := hN_val
  have hfD_zbar : fD zbar = (C + 1) * xbar := hD_val
  have hfN_pos : 0 < fN zbar := by rw [hfN_zbar]; positivity
  have hfD_pos : 0 < fD zbar := by rw [hfD_zbar]; positivity
  have hlog_quot : HasFDerivAt (fun z => Real.log (fN z) - Real.log (fD z))
      ((fN zbar)⁻¹ • Case176GlobalAttractor.rowCLM ![1, 0, β] -
        (fD zbar)⁻¹ • Case176GlobalAttractor.rowCLM ![1, C, 0]) zbar :=
    (hfN.log hfN_pos.ne').sub (hfD.log hfD_pos.ne')
  let y0 := Real.log (fN zbar) - Real.log (fD zbar)
  have hexp_y0 : Real.exp y0 = xbar := by
    dsimp [y0]
    rw [Real.exp_sub, Real.exp_log hfN_pos, Real.exp_log hfD_pos, hfN_zbar, hfD_zbar]
    field_simp [hC1_ne, hxbar_ne]
  have hexp_comp : HasFDerivAt (Real.exp ∘ fun z => Real.log (fN z) - Real.log (fD z))
      (Real.exp y0 • ((fN zbar)⁻¹ • Case176GlobalAttractor.rowCLM ![1, 0, β] -
        (fD zbar)⁻¹ • Case176GlobalAttractor.rowCLM ![1, C, 0])) zbar :=
    (Real.hasDerivAt_exp y0).comp_hasFDerivAt zbar hlog_quot
  have hev : F =ᶠ[𝓝 zbar] (Real.exp ∘ fun z => Real.log (fN z) - Real.log (fD z)) := by
    refine Filter.eventuallyEq_of_mem
      (Case176GlobalAttractor.isOpen_pos_octant.mem_nhds fun _ => hxbar_pos) ?_
    intro z hz
    have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2
    have hNz : 0 < fN z := by dsimp [fN]; positivity
    have hDz : 0 < fD z := by dsimp [fD]; positivity
    dsimp [Function.comp_def, F, fN, fD]
    rw [Real.exp_sub, Real.exp_log hNz, Real.exp_log hDz]
  have hdF : HasFDerivAt F (Case176GlobalAttractor.rowCLM r) zbar := by
    refine (hexp_comp.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext h
    simp [Case176GlobalAttractor.rowCLM_apply, Fin.sum_univ_three, smul_eq_mul,
      hexp_y0, hfN_zbar, hfD_zbar, r]
    field_simp [hC1_ne, hxbar_ne]
    ring
  -- 3. Assemble differentiability, partial derivatives, and exact `ℓ_1` row sum `> 1`
  have hF_part : ∀ j : Fin 3, (fderiv ℝ F zbar) (Pi.single j 1) = r j := fun j => by
    rw [hdF.fderiv, Case176GlobalAttractor.rowCLM_single]
  have hFlog_part : ∀ j : Fin 3, (fderiv ℝ F_log ubar) (Pi.single j 1) = r j := fun j => by
    rw [hdFlog.fderiv, Case176GlobalAttractor.rowCLM_single]
  obtain ⟨hsum_eq, hgt1⟩ := Case176GlobalAttractor.one_step_lipschitz_obstruction hα hβ1 hC hsum
  have hr_sum : ∑ j : Fin 3, |r j| = 1 + (β - 1) / ((C + 1) * xbar) := by
    rw [Fin.sum_univ_three]
    dsimp [r]
    change |(1 - xbar) / ((C + 1) * xbar)| + |-C / (C + 1)| + |β / ((C + 1) * xbar)| =
        1 + (β - 1) / ((C + 1) * xbar) at hsum_eq
    linarith
  refine ⟨hdF.differentiableAt, hdFlog.differentiableAt, hF_part, hFlog_part, ?_, ?_, hgt1⟩
  · simp_rw [hF_part]; exact hr_sum
  · simp_rw [hFlog_part]; exact hr_sum

/-- **Proposition 2.1 (Universal Simplex-Difference Structure of Companion Log-Jacobians):**
For any third-order positive rational update `F(z) = (α + ∑ a_j z_j) / (A + ∑ b_j z_j)` with
nonnegative coefficients and positive numerator/denominator coefficient sums, its logarithmic
conjugate `T_log : (Fin 3 → ℝ) → (Fin 3 → ℝ)` is everywhere differentiable on `ℝ³` and its
bottom-row partial derivatives equal `p_j(e^u) - q_j(e^u)` with `p, q` in the sub-probability
simplex and `∑ |p_j - q_j| ≤ 2`. -/
theorem rational_companion_log_jacobian_simplex
    (α : ℝ) (a : Fin 3 → ℝ) (A : ℝ) (b : Fin 3 → ℝ)
    (hα : 0 ≤ α) (ha : ∀ j, 0 ≤ a j) (ha_sum : 0 < α + a 0 + a 1 + a 2)
    (hA : 0 ≤ A) (hb : ∀ j, 0 ≤ b j) (hb_sum : 0 < A + b 0 + b 1 + b 2)
    (u : Fin 3 → ℝ) :
    let z : Fin 3 → ℝ := fun j => Real.exp (u j)
    let Num : ℝ := α + a 0 * z 0 + a 1 * z 1 + a 2 * z 2
    let Den : ℝ := A + b 0 * z 0 + b 1 * z 1 + b 2 * z 2
    let p : Fin 3 → ℝ := fun j => a j * z j / Num
    let q : Fin 3 → ℝ := fun j => b j * z j / Den
    let T_log : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y =>
      ![y 1, y 2,
        Real.log ((α + a 0 * Real.exp (y 0) + a 1 * Real.exp (y 1) + a 2 * Real.exp (y 2)) /
          (A + b 0 * Real.exp (y 0) + b 1 * Real.exp (y 1) + b 2 * Real.exp (y 2)))]
    DifferentiableAt ℝ T_log u ∧
      (∀ j : Fin 3, (fderiv ℝ (fun y => T_log y 2) u) (Pi.single j 1) = p j - q j) ∧
      (∀ j : Fin 3, 0 ≤ p j) ∧ (∑ j : Fin 3, p j ≤ 1) ∧
      (∀ j : Fin 3, 0 ≤ q j) ∧ (∑ j : Fin 3, q j ≤ 1) ∧
      (∑ j : Fin 3, |p j - q j| ≤ 2) :=
  Case176GlobalAttractor.rational_companion_log_jacobian_simplex_core
    α a A b hα ha ha_sum hA hb hb_sum u

/-- **Theorem 1.6(a) (Eventual Convex Log-Box Contraction Principle — Weighted Lipschitz Form):**
For any continuous map `T : (0, ∞)³ → (0, ∞)³` with positive equilibrium `(x̄, x̄, x̄)` and
`0 < L < x̄ < U`, if every positive orbit eventually enters and stays in `[L, U]³` (without
requiring `T([L, U]³) ⊆ [L, U]³`) and `(T^[m])_log` is `κ`-Lipschitz (`0 ≤ κ < 1`) in the
weighted `ℓ_∞` norm `max_i |u_i| / w_i` on `[ln L, ln U]³`, then `(x̄, x̄, x̄)` is globally
attracting on `(0, ∞)³` at geometric rate `κ^{1/m}` and Lyapunov stable. -/
theorem eventual_log_box_lipschitz_contraction_gas
    (T : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (xbar L U κ : ℝ) (m : ℕ) (w : Fin 3 → ℝ)
    (hL : 0 < L) (hLx : L < xbar) (hxU : xbar < U)
    (hm : 1 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hw : ∀ i, 0 < w i)
    (hpos : ∀ z, (∀ i, 0 < z i) → ∀ i, 0 < T z i)
    (hcont : ContinuousOn T {z | ∀ i, 0 < z i})
    (heq : T (fun _ => xbar) = fun _ => xbar)
    (habsorb : ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i : Fin 3, L ≤ (T^[n] z₀) i ∧ (T^[n] z₀) i ≤ U)
    (hlip : ∀ u v : Fin 3 → ℝ,
      (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) →
      (∀ i, Real.log L ≤ v i ∧ v i ≤ Real.log U) →
      ∀ i : Fin 3,
        |Real.log ((T^[m] (fun j => Real.exp (u j))) i) -
            Real.log ((T^[m] (fun j => Real.exp (v j))) i)| / w i ≤
          κ * max (max (|u 0 - v 0| / w 0) (|u 1 - v 1| / w 1)) (|u 2 - v 2| / w 2)) :
    (∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      Tendsto (fun n => T^[n] z₀) atTop (𝓝 (fun _ => xbar)) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ i : Fin 3,
        |(T^[n] z₀) i - xbar| ≤ C₀ * (κ ^ ((1 : ℝ) / (m : ℝ))) ^ n) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      (∀ i, |z₀ i - xbar| < δ) → ∀ n : ℕ, ∀ i : Fin 3, |(T^[n] z₀) i - xbar| < ε) :=
  Case176GlobalAttractor.eventual_log_box_lipschitz_gas
    hL hLx hxU hm hκ0 hκ1 hw hpos hcont heq habsorb hlip

/-- **Theorem 1.6(b) (Eventual Convex Log-Box Contraction Principle — `C¹` Jacobian Form):**
For any `C¹` map `T : (0, ∞)³ → (0, ∞)³` (`ContDiffOn ℝ 1 T {z | ∀ i, 0 < z i}`) with positive
equilibrium `(x̄, x̄, x̄)` and `0 < L < x̄ < U`, if every positive orbit eventually enters and stays
in `[L, U]³` and `sup_{u ∈ [ln L, ln U]³} max_i (∑_j |∂_j (T^[m])_log,i(u)| w_j) / w_i ≤ κ < 1`,
then `(x̄, x̄, x̄)` is globally attracting on `(0, ∞)³` at geometric rate `κ^{1/m}` and Lyapunov
stable. -/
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
  Case176GlobalAttractor.eventual_log_box_jacobian_gas
    hL hLx hxU hm hκ0 hκ1 hw hpos hc1 heq habsorb hjac

/-- **Theorem 1.7(a) (Unconditional GAS at `(α, β, C) = (2, 6/5, 1)`):**
In `x_{n+3} = (2 + (6/5) x_{n+2} + x_n) / (x_{n+1} + x_n)` (`C = 1, β = 6/5 > 1`),
`x̄ = (11 + √521) / 20` is the unique positive equilibrium, is Lyapunov stable, and attracts every
positive solution at asymptotic geometric rate `(29/50)^{1/6}`. -/
theorem case176_benchmark_2_6div5_1 :
    let xbar := (11 + Real.sqrt 521) / 20
    (∀ c : ℝ, 0 < c → (c = (2 + (6 / 5 : ℝ) * c + c) / (c + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 + (6 / 5 : ℝ) * x (n + 2) + x n) / (x (n + 1) + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 + (6 / 5 : ℝ) * x (n + 2) + x n) / (x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 xbar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |x n - xbar| ≤ C₀ * (((29 : ℝ) / 50) ^ ((1 : ℝ) / 6)) ^ n) := by
  simpa [one_mul] using Case176GlobalAttractor.benchmark_2_6div5_1_gas

/-- **Theorem 1.7(b) (Unconditional GAS at `(α, β, C) = (1, 3/2, 1)`):**
In `x_{n+3} = (1 + (3/2) x_{n+2} + x_n) / (x_{n+1} + x_n)` (`C = 1, β = 3/2 > 1`),
`x̄ = (5 + √57) / 8` is the unique positive equilibrium, is Lyapunov stable, and attracts every
positive solution at asymptotic geometric rate `(17/25)^{1/6}`. -/
theorem case176_benchmark_1_3div2_1 :
    let xbar := (5 + Real.sqrt 57) / 8
    (∀ c : ℝ, 0 < c → (c = (1 + (3 / 2 : ℝ) * c + c) / (c + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (1 + (3 / 2 : ℝ) * x (n + 2) + x n) / (x (n + 1) + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (1 + (3 / 2 : ℝ) * x (n + 2) + x n) / (x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 xbar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |x n - xbar| ≤ C₀ * (((17 : ℝ) / 25) ^ ((1 : ℝ) / 6)) ^ n) := by
  simpa [one_mul] using Case176GlobalAttractor.benchmark_1_3div2_1_gas

/-- **Theorem 1.7(c) (Unconditional GAS at `(α, β, C) = (5, 3/2, 1)`):**
In `x_{n+3} = (5 + (3/2) x_{n+2} + x_n) / (x_{n+1} + x_n)` (`C = 1, β = 3/2 > 1`),
`x̄ = (5 + √185) / 8` is the unique positive equilibrium, is Lyapunov stable, and attracts every
positive solution at asymptotic geometric rate `(19/25)^{1/6}`. -/
theorem case176_benchmark_5_3div2_1 :
    let xbar := (5 + Real.sqrt 185) / 8
    (∀ c : ℝ, 0 < c → (c = (5 + (3 / 2 : ℝ) * c + c) / (c + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (5 + (3 / 2 : ℝ) * x (n + 2) + x n) / (x (n + 1) + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (5 + (3 / 2 : ℝ) * x (n + 2) + x n) / (x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 xbar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |x n - xbar| ≤ C₀ * (((19 : ℝ) / 25) ^ ((1 : ℝ) / 6)) ^ n) := by
  simpa [one_mul] using Case176GlobalAttractor.benchmark_5_3div2_1_gas

/-- **Theorem 1.7(d) (Unconditional GAS Off `α + β = C` at `(α, β, C) = (2, 2, 2)`):**
In `x_{n+3} = (2 + 2 x_{n+2} + x_n) / (2 x_{n+1} + x_n)` (`α + β = 4 ≠ C = 2`),
`x̄ = (3 + √33) / 6` is the unique positive equilibrium, is Lyapunov stable, and attracts every
positive solution at asymptotic geometric rate `(41/50)^{1/6}`. -/
theorem case176_benchmark_2_2_2 :
    let xbar := (3 + √33) / 6
    (∀ c : ℝ, 0 < c → (c = (2 + 2 * c + c) / (2 * c + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 + 2 * x (n + 2) + x n) / (2 * x (n + 1) + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 + 2 * x (n + 2) + x n) / (2 * x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 xbar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |x n - xbar| ≤ C₀ * (((41 : ℝ) / 50) ^ ((1 : ℝ) / 6)) ^ n) :=
  Case176GlobalAttractor.benchmark_2_2_2_gas

end Case176Statements
