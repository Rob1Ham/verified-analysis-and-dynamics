/-
# Existence, Scaling Equivalence, and Subcritical Boundedness for Equation #99

This module establishes for Equation #99 of Camouzis & Ladas (2008, §5.99, pp. 279–280),
`x_{n+3} = (γ x_{n+1} + δ x_n) / (B x_{n+2} + D x_n)` (`0 < γ < δ, B > 0, D > 0`),
and its two-parameter normalized form (Camouzis & Ladas 2008, eq. (5.99.1), p. 279;
cf. Huang & Knopf 2012, eqs. (1)–(2), pp. 27–28)
`y_{n+3} = (g y_{n+1} + y_n) / (b y_{n+2} + y_n)` (`y_n = (D/δ) x_n`, `g = γ/δ ∈ (0, 1)`, `b = B/D > 0`):

1. **Unique Positive Orbit Existence Without Division-by-Zero Junk:**
   Equivalence between cleared-denominator positive solutions (`0 < b y_{n+2} + y_n` and
   `(b y_{n+2} + y_n) y_{n+3} = g y_{n+1} + y_n`) and fractional solutions, together with unique
   global existence for every positive initial triple `(y_0, y_1, y_2) ∈ (0, ∞)³`.
2. **Unique Positive Equilibrium & Exact Four-Parameter Scaling Equivalence:**
   Unique positive equilibrium `ȳ = (g + 1) / (b + 1)` (`x̄ = (γ + δ) / (B + D)`) and exact
   equivalence of orbits, persistence/boundedness, Lyapunov stability, and global attractivity
   under `y_n = (D / δ) x_n`.
3. **Subcritical Persistence and Boundedness (Huang & Knopf 2012, Theorem, p. 28):**
   Every positive solution satisfies `∃ m M, 0 < m ∧ ∀ n, m ≤ y_n ∧ y_n ≤ M` whenever
   `0 < g < 1` and `b > 0` (and `0 < γ < δ, B > 0, D > 0` in four-parameter form).
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section

open Filter Set
open scoped Topology

namespace Case99Subcritical

/-! ## 1. Step Maps, Positive Orbits, and Non-Vanishing Denominators -/

/-- Normalized one-step rational update `F(a, h, z) = (g h + a) / (b z + a)` for Equation #99. -/
def case99Step (g b a h z : ℝ) : ℝ :=
  (g * h + a) / (b * z + a)

/-- Unnormalized four-parameter one-step update `(γ h + δ a) / (B z + D a)` for Equation #99. -/
def case99OrigStep (γ δ B D a h z : ℝ) : ℝ :=
  (γ * h + δ * a) / (B * z + D * a)

/-- Positive normalized orbit predicate `y_{n+3} = (g y_{n+1} + y_n) / (b y_{n+2} + y_n)`. -/
def IsPositiveCase99Orbit (g b : ℝ) (y : ℕ → ℝ) : Prop :=
  (∀ n, 0 < y n) ∧ ∀ n, y (n + 3) = case99Step g b (y n) (y (n + 1)) (y (n + 2))

/-- Cleared-denominator positive orbit predicate avoiding field-division-by-zero conventions. -/
def IsClearedCase99Orbit (g b : ℝ) (y : ℕ → ℝ) : Prop :=
  (∀ n, 0 < y n) ∧
  (∀ n, 0 < b * y (n + 2) + y n) ∧
  (∀ n, (b * y (n + 2) + y n) * y (n + 3) = g * y (n + 1) + y n)

/-- Positive unnormalized four-parameter orbit predicate. -/
def IsPositiveOrigCase99Orbit (γ δ B D : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 < x n) ∧ ∀ n, x (n + 3) = case99OrigStep γ δ B D (x n) (x (n + 1)) (x (n + 2))

/-- Cleared-denominator positive unnormalized orbit predicate. -/
def IsClearedOrigCase99Orbit (γ δ B D : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 < x n) ∧
  (∀ n, 0 < B * x (n + 2) + D * x n) ∧
  (∀ n, (B * x (n + 2) + D * x n) * x (n + 3) = γ * x (n + 1) + δ * x n)

theorem isClearedCase99Orbit_iff {g b : ℝ} (hb : 0 < b) (y : ℕ → ℝ) :
    IsClearedCase99Orbit g b y ↔ IsPositiveCase99Orbit g b y := by
  constructor
  · rintro ⟨hy, hden, hmul⟩
    refine ⟨hy, fun n => ?_⟩
    unfold case99Step
    exact eq_div_of_mul_eq (hden n).ne' (by rw [mul_comm]; exact hmul n)
  · rintro ⟨hy, hrec⟩
    have hden : ∀ n, 0 < b * y (n + 2) + y n := fun n =>
      add_pos (mul_pos hb (hy (n + 2))) (hy n)
    refine ⟨hy, hden, fun n => ?_⟩
    have h := hrec n
    unfold case99Step at h
    rw [h, mul_div_cancel₀ _ (hden n).ne']

theorem isClearedOrigCase99Orbit_iff {γ δ B D : ℝ} (hB : 0 < B) (hD : 0 < D) (x : ℕ → ℝ) :
    IsClearedOrigCase99Orbit γ δ B D x ↔ IsPositiveOrigCase99Orbit γ δ B D x := by
  constructor
  · rintro ⟨hx, hden, hmul⟩
    refine ⟨hx, fun n => ?_⟩
    unfold case99OrigStep
    exact eq_div_of_mul_eq (hden n).ne' (by rw [mul_comm]; exact hmul n)
  · rintro ⟨hx, hrec⟩
    have hden : ∀ n, 0 < B * x (n + 2) + D * x n := fun n =>
      add_pos (mul_pos hB (hx (n + 2))) (mul_pos hD (hx n))
    refine ⟨hx, hden, fun n => ?_⟩
    have h := hrec n
    unfold case99OrigStep at h
    rw [h, mul_div_cancel₀ _ (hden n).ne']

/-- Recursive state evolution `z ↦ (z_1, z_2, (γ z_1 + δ z_0) / (B z_2 + D z_0))` used to construct
the unique global orbit from arbitrary positive initial values `(x₀, x₁, x₂)`. -/
def origOrbitSeq (γ δ B D x₀ x₁ x₂ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (x₀, x₁, x₂)
  | n + 1 =>
      let (a, h, z) := origOrbitSeq γ δ B D x₀ x₁ x₂ n
      (h, z, case99OrigStep γ δ B D a h z)

theorem origOrbitSeq_pos {γ δ B D x₀ x₁ x₂ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ∀ n, 0 < (origOrbitSeq γ δ B D x₀ x₁ x₂ n).1 ∧
         0 < (origOrbitSeq γ δ B D x₀ x₁ x₂ n).2.1 ∧
         0 < (origOrbitSeq γ δ B D x₀ x₁ x₂ n).2.2
  | 0 => ⟨hx₀, hx₁, hx₂⟩
  | n + 1 => by
      obtain ⟨ha, hh, hz⟩ := origOrbitSeq_pos hγ hδ hB hD hx₀ hx₁ hx₂ n
      dsimp [origOrbitSeq, case99OrigStep]
      exact ⟨hh, hz, div_pos (by positivity) (by positivity)⟩

/-- **Unique Positive Orbit Existence (Four-Parameter Cleared-Denominator Form):**
For any `γ, δ, B, D > 0` and `x₀, x₁, x₂ > 0`, there exists a unique sequence `x : ℕ → ℝ`
matching `(x₀, x₁, x₂)` at `(0, 1, 2)` and satisfying positivity, strictly positive denominators,
and the cleared-denominator recurrence `(B x_{n+2} + D x_n) x_{n+3} = γ x_{n+1} + δ x_n`. -/
theorem exists_unique_positive_orig_orbit {γ δ B D : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D)
    (x₀ x₁ x₂ : ℝ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ∃! x : ℕ → ℝ,
      x 0 = x₀ ∧ x 1 = x₁ ∧ x 2 = x₂ ∧ IsClearedOrigCase99Orbit γ δ B D x := by
  let x : ℕ → ℝ := fun n => (origOrbitSeq γ δ B D x₀ x₁ x₂ n).1
  have h1 : ∀ n, x (n + 1) = (origOrbitSeq γ δ B D x₀ x₁ x₂ n).2.1 := fun n => rfl
  have h2 : ∀ n, x (n + 2) = (origOrbitSeq γ δ B D x₀ x₁ x₂ n).2.2 := fun n => rfl
  have h3 : ∀ n, x (n + 3) = case99OrigStep γ δ B D (x n) (x (n + 1)) (x (n + 2)) := fun n => rfl
  have hpos : ∀ n, 0 < x n := fun n => (origOrbitSeq_pos hγ hδ hB hD hx₀ hx₁ hx₂ n).1
  have hcl : IsClearedOrigCase99Orbit γ δ B D x :=
    (isClearedOrigCase99Orbit_iff hB hD x).mpr ⟨hpos, h3⟩
  refine ⟨x, ⟨rfl, rfl, rfl, hcl⟩, ?_⟩
  rintro y ⟨hy0, hy1, hy2, hycl⟩
  have hyorb := (isClearedOrigCase99Orbit_iff hB hD y).mp hycl
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact hy0
    | 1 => exact hy1
    | 2 => exact hy2
    | m + 3 =>
      rw [hyorb.2 m, h3 m, ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega)]

/-- **Unique Positive Orbit Existence (Normalized Cleared-Denominator Form):**
Specialization to `δ = D = 1` (`0 < g, 0 < b`). -/
theorem exists_unique_positive_orbit {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
    (y₀ y₁ y₂ : ℝ) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    ∃! y : ℕ → ℝ,
      y 0 = y₀ ∧ y 1 = y₁ ∧ y 2 = y₂ ∧ IsClearedCase99Orbit g b y := by
  obtain ⟨y, ⟨h0, h1, h2, hcl⟩, hunique⟩ :=
    exists_unique_positive_orig_orbit hg zero_lt_one hb zero_lt_one y₀ y₁ y₂ hy₀ hy₁ hy₂
  have hconv : ∀ z : ℕ → ℝ, IsClearedOrigCase99Orbit g 1 b 1 z ↔ IsClearedCase99Orbit g b z := by
    intro z
    simp [IsClearedOrigCase99Orbit, IsClearedCase99Orbit]
  refine ⟨y, ⟨h0, h1, h2, (hconv y).mp hcl⟩, fun z ⟨z0, z1, z2, zcl⟩ =>
    hunique z ⟨z0, z1, z2, (hconv z).mpr zcl⟩⟩

/-! ## 2. Unique Positive Equilibrium & Four-Parameter Scaling Equivalence -/

/-- Unique positive equilibrium `ȳ = (g + 1) / (b + 1)` of normalized Equation #99. -/
def case99Equilibrium (g b : ℝ) : ℝ :=
  (g + 1) / (b + 1)

/-- Unique positive equilibrium `x̄ = (γ + δ) / (B + D)` of unnormalized Equation #99. -/
def case99OrigEquilibrium (γ δ B D : ℝ) : ℝ :=
  (γ + δ) / (B + D)

theorem case99Equilibrium_pos {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    0 < case99Equilibrium g b := by
  unfold case99Equilibrium
  positivity

theorem case99Equilibrium_iff {g b : ℝ} (_hg : 0 < g) (hb : 0 < b) (c : ℝ) (hc : 0 < c) :
    c = (g * c + c) / (b * c + c) ↔ c = case99Equilibrium g b := by
  unfold case99Equilibrium
  have hden : 0 < b * c + c := by nlinarith
  have hb1 : 0 < b + 1 := by linarith
  rw [eq_div_iff hden.ne']
  constructor
  · intro h
    have hfac : c * ((b + 1) * c - (g + 1)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with hc0 | hlin
    · exfalso; exact hc.ne' hc0
    · rw [eq_div_iff hb1.ne']; linarith
  · intro h
    have hlin : c * (b + 1) = g + 1 := (eq_div_iff hb1.ne').mp h
    linear_combination c * hlin

theorem case99OrigEquilibrium_iff {γ δ B D : ℝ}
    (_hγ : 0 < γ) (_hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D) (c : ℝ) (hc : 0 < c) :
    c = (γ * c + δ * c) / (B * c + D * c) ↔ c = case99OrigEquilibrium γ δ B D := by
  unfold case99OrigEquilibrium
  have hden : 0 < B * c + D * c := by nlinarith
  have hBD : 0 < B + D := by linarith
  rw [eq_div_iff hden.ne']
  constructor
  · intro h
    have hfac : c * ((B + D) * c - (γ + δ)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with hc0 | hlin
    · exfalso; exact hc.ne' hc0
    · rw [eq_div_iff hBD.ne']; linarith
  · intro h
    have hlin : c * (B + D) = γ + δ := (eq_div_iff hBD.ne').mp h
    linear_combination c * hlin

/-- Exact orbit equivalence under the rescaling `y_n = (D / δ) x_n`,
`g = γ / δ`, `b = B / D`. -/
theorem unnormalized_orbit_iff {γ δ B D : ℝ}
    (hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D) (x : ℕ → ℝ) :
    IsPositiveOrigCase99Orbit γ δ B D x ↔
      IsPositiveCase99Orbit (γ / δ) (B / D) (fun n => (D / δ) * x n) := by
  have hscale : 0 < D / δ := div_pos hD hδ
  have hδne : δ ≠ 0 := hδ.ne'
  have hDne : D ≠ 0 := hD.ne'
  constructor
  · rintro ⟨hx, hrec⟩
    refine ⟨fun n => mul_pos hscale (hx n), fun n => ?_⟩
    show D / δ * x (n + 3) = _
    rw [hrec n]
    unfold case99OrigStep case99Step
    have hd1 : B * x (n + 2) + D * x n ≠ 0 :=
      (add_pos (mul_pos hB (hx (n + 2))) (mul_pos hD (hx n))).ne'
    have hd2 : B / D * (D / δ * x (n + 2)) + D / δ * x n ≠ 0 := by
      have hx0 := hx n; have hx2 := hx (n + 2)
      positivity
    field_simp [hδne, hDne, hd1, hd2]
  · rintro ⟨hy, hrec⟩
    have hx : ∀ n, 0 < x n := fun n => pos_of_mul_pos_right (hy n) hscale.le
    refine ⟨hx, fun n => ?_⟩
    have h := hrec n
    unfold case99Step at h
    unfold case99OrigStep
    have hd1 : B * x (n + 2) + D * x n ≠ 0 :=
      (add_pos (mul_pos hB (hx (n + 2))) (mul_pos hD (hx n))).ne'
    have hd2 : B / D * (D / δ * x (n + 2)) + D / δ * x n ≠ 0 := by
      have hx0 := hx n; have hx2 := hx (n + 2)
      positivity
    have key : (D / δ) * x (n + 3) =
        (D / δ) * ((γ * x (n + 1) + δ * x n) / (B * x (n + 2) + D * x n)) := by
      have h' : D / δ * x (n + 3) = case99Step (γ / δ) (B / D) (D / δ * x n) (D / δ * x (n + 1))
          (D / δ * x (n + 2)) := h
      rw [h']
      unfold case99Step
      field_simp [hδne, hDne, hd1, hd2]
    exact mul_left_cancel₀ hscale.ne' key

theorem origEquilibrium_eq_scaled {γ δ B D : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D) :
    case99OrigEquilibrium γ δ B D = (δ / D) * case99Equilibrium (γ / δ) (B / D) := by
  unfold case99OrigEquilibrium case99Equilibrium
  have hBD : B + D ≠ 0 := (add_pos hB hD).ne'
  have hb1 : B / D + 1 ≠ 0 := (add_pos (div_pos hB hD) zero_lt_one).ne'
  field_simp [hδ.ne', hD.ne', hBD, hb1]

/-- **Exact Four-Parameter Global Asymptotic Stability Equivalence:**
Global asymptotic stability (unique equilibrium + Lyapunov stability + global attractivity) of
`ȳ = (g + 1) / (b + 1)` for `(g, b) = (γ / δ, B / D)` holds if and only if
`x̄ = (γ + δ) / (B + D)` is globally asymptotically stable for `(γ, δ, B, D)`. -/
theorem case99_unnormalized_gas_iff {γ δ B D : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D) :
    let g := γ / δ
    let b := B / D
    let ybar := (g + 1) / (b + 1)
    let xbar := (γ + δ) / (B + D)
    ((∀ c : ℝ, 0 < c → (c = (g * c + c) / (b * c + c) ↔ c = ybar)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ y : ℕ → ℝ, IsPositiveCase99Orbit g b y →
        |y 0 - ybar| < η → |y 1 - ybar| < η → |y 2 - ybar| < η → ∀ n, |y n - ybar| < ε) ∧
      (∀ y : ℕ → ℝ, IsPositiveCase99Orbit g b y → Tendsto y atTop (𝓝 ybar))) ↔
    ((∀ c : ℝ, 0 < c → (c = (γ * c + δ * c) / (B * c + D * c) ↔ c = xbar)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ x : ℕ → ℝ, IsPositiveOrigCase99Orbit γ δ B D x →
        |x 0 - xbar| < η → |x 1 - xbar| < η → |x 2 - xbar| < η → ∀ n, |x n - xbar| < ε) ∧
      (∀ x : ℕ → ℝ, IsPositiveOrigCase99Orbit γ δ B D x → Tendsto x atTop (𝓝 xbar))) := by
  intro g b ybar xbar
  have hg : 0 < g := div_pos hγ hδ
  have hb : 0 < b := div_pos hB hD
  have hscale : 0 < D / δ := div_pos hD hδ
  have hinv : 0 < δ / D := div_pos hδ hD
  have hxbar_eq : xbar = (δ / D) * ybar := origEquilibrium_eq_scaled hδ hB hD
  have hybar_eq : ybar = (D / δ) * xbar := by
    rw [hxbar_eq]; field_simp [hδ.ne', hD.ne']
  constructor
  · rintro ⟨_, hstab_y, hattr_y⟩
    refine ⟨fun c hc => case99OrigEquilibrium_iff hγ hδ hB hD c hc, ?_, ?_⟩
    · intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := hstab_y ((D / δ) * ε) (mul_pos hscale hε)
      refine ⟨(δ / D) * η, mul_pos hinv hη_pos, fun x hx d0 d1 d2 n => ?_⟩
      have hy : IsPositiveCase99Orbit g b (fun k => (D / δ) * x k) :=
        (unnormalized_orbit_iff hδ hB hD x).mp hx
      have hdist : ∀ k, |x k - xbar| < (δ / D) * η → |(D / δ) * x k - ybar| < η := by
        intro k hk
        have hid : (D / δ) * x k - ybar = (D / δ) * (x k - xbar) := by
          rw [hybar_eq]; ring
        rw [hid, abs_mul, abs_of_pos hscale]
        have := mul_lt_mul_of_pos_left hk hscale
        have h1 : (D / δ) * ((δ / D) * η) = η := by field_simp [hδ.ne', hD.ne']
        rwa [h1] at this
      have hout := hη (fun k => (D / δ) * x k) hy (hdist 0 d0) (hdist 1 d1) (hdist 2 d2) n
      have hid : (D / δ) * x n - ybar = (D / δ) * (x n - xbar) := by
        rw [hybar_eq]; ring
      rw [hid, abs_mul, abs_of_pos hscale] at hout
      exact lt_of_mul_lt_mul_left hout hscale.le
    · intro x hx
      have hy := (unnormalized_orbit_iff hδ hB hD x).mp hx
      have ht := (hattr_y _ hy).const_mul (δ / D)
      have hEq : (fun n => (δ / D) * ((D / δ) * x n)) = x := by
        ext n; field_simp [hδ.ne', hD.ne']
      rwa [hEq, ← hxbar_eq] at ht
  · rintro ⟨_, hstab_x, hattr_x⟩
    refine ⟨fun c hc => case99Equilibrium_iff hg hb c hc, ?_, ?_⟩
    · intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := hstab_x ((δ / D) * ε) (mul_pos hinv hε)
      refine ⟨(D / δ) * η, mul_pos hscale hη_pos, fun y hy d0 d1 d2 n => ?_⟩
      let x : ℕ → ℝ := fun k => (δ / D) * y k
      have hxy : (fun k => (D / δ) * x k) = y := by
        ext k; dsimp [x]; field_simp [hδ.ne', hD.ne']
      have hx : IsPositiveOrigCase99Orbit γ δ B D x := by
        apply (unnormalized_orbit_iff hδ hB hD x).mpr
        rwa [hxy]
      have hdist : ∀ k, |y k - ybar| < (D / δ) * η → |x k - xbar| < η := by
        intro k hk
        have hid : x k - xbar = (δ / D) * (y k - ybar) := by
          dsimp [x]; rw [hxbar_eq]; ring
        rw [hid, abs_mul, abs_of_pos hinv]
        have := mul_lt_mul_of_pos_left hk hinv
        have h1 : (δ / D) * ((D / δ) * η) = η := by field_simp [hδ.ne', hD.ne']
        rwa [h1] at this
      have hout := hη x hx (hdist 0 d0) (hdist 1 d1) (hdist 2 d2) n
      have hid : x n - xbar = (δ / D) * (y n - ybar) := by
        dsimp [x]; rw [hxbar_eq]; ring
      rw [hid, abs_mul, abs_of_pos hinv] at hout
      exact lt_of_mul_lt_mul_left hout hinv.le
    · intro y hy
      let x : ℕ → ℝ := fun k => (δ / D) * y k
      have hxy : (fun k => (D / δ) * x k) = y := by
        ext k; dsimp [x]; field_simp [hδ.ne', hD.ne']
      have hx : IsPositiveOrigCase99Orbit γ δ B D x := by
        apply (unnormalized_orbit_iff hδ hB hD x).mpr
        rwa [hxy]
      have ht := (hattr_x x hx).const_mul (D / δ)
      rwa [hxy, ← hybar_eq] at ht

/-! ## 3. Subcritical Persistence and Boundedness (`0 < g < 1, b > 0`) -/

/-- Adjacent-sum invariant: if `s ≤ 1`, `b s ≤ g`, and `s ≤ h + z`, then `s ≤ z + F(a, h, z)`. -/
theorem adjacent {b g s a h z : ℝ} (hb : 0 < b) (hg : 0 < g)
    (ha : 0 < a) (hh : 0 < h) (hz : 0 < z) (hs : s ≤ 1) (hbs : b * s ≤ g) (hadj : s ≤ h + z) :
    s ≤ z + case99Step g b a h z := by
  have hden : 0 < b * z + a := by positivity
  by_cases hsz : s ≤ z
  · linarith only [hsz, show 0 < case99Step g b a h z from div_pos (by positivity) hden]
  · have hc : b * z ≤ g := le_trans (mul_le_mul_of_nonneg_left (le_of_not_ge hsz) hb.le) hbs
    have hdiff : 0 ≤ s - z := by linarith
    suffices hl : s - z ≤ case99Step g b a h z by linarith
    unfold case99Step
    apply (le_div_iff₀ hden).2
    nlinarith only [mul_le_mul_of_nonneg_right hc hdiff,
      mul_le_mul_of_nonneg_left (show s - z ≤ h by linarith) hg.le,
      mul_le_mul_of_nonneg_right (show s - z ≤ 1 by linarith) ha.le]

/-- Two-step floor persistence: if `a, z ≥ m` and `h + z ≥ s`, then `z' = F(h, z, F(a, h, z)) ≥ m`. -/
theorem persist_step {b g s m a h z : ℝ} (hb : 0 < b) (hg : 0 < g)
    (hm : 0 < m) (ha : m ≤ a) (hh : 0 < h) (hz : m ≤ z) (adj : s ≤ h + z)
    (hrm : m ≤ (1 - b * g / (b + 1)) / 2)
    (small : b * m ≤ s * min ((1 - b * g / (b + 1)) / 2) g) :
    m ≤ case99Step g b h z (case99Step g b a h z) := by
  let r := 1 - b * g / (b + 1)
  let t := min (r / 2) g
  have hta : t ≤ r / 2 := min_le_left _ _
  have htg : t ≤ g := min_le_right _ _
  have ht : 0 ≤ t := le_min (by change 0 ≤ (1 - b * g / (b + 1)) / 2; linarith) hg.le
  have hden : 0 < b * z + a := by nlinarith [mul_pos hb (lt_of_lt_of_le hm hz)]
  have hB : 0 < b + 1 := by linarith
  have hmin : (b + 1) * m ≤ b * z + a := by nlinarith only [mul_le_mul_of_nonneg_left hz hb.le, ha]
  have hfrac : m * case99Step g b a h z ≤ g * h / (b + 1) + m := by
    unfold case99Step; rw [mul_div_assoc']
    apply (div_le_iff₀ hden).2
    have h0 := mul_le_mul_of_nonneg_left hmin (div_nonneg (mul_nonneg hg.le hh.le) hB.le)
    have h1 : g * h / (b + 1) * ((b + 1) * m) = m * (g * h) := by field_simp
    have h2 := mul_nonneg (mul_nonneg hm.le hb.le) (lt_of_lt_of_le hm hz).le
    nlinarith only [h0, h1, h2]
  have hnew : 0 < case99Step g b a h z := div_pos (by linarith [mul_pos hg hh]) hden
  unfold case99Step at hnew ⊢
  apply (le_div_iff₀ (show 0 < b * ((g * h + a) / (b * z + a)) + h by positivity)).2
  have ht1 := mul_le_mul_of_nonneg_left adj ht
  have ht2 := mul_le_mul_of_nonneg_right (show t ≤ r - m by change m ≤ r / 2 at hrm; linarith) hh.le
  have ht3 := mul_le_mul_of_nonneg_right htg (lt_of_lt_of_le hm hz).le
  have hhF := mul_le_mul_of_nonneg_left hfrac hb.le
  have heq : r * h + b * (g * h / (b + 1)) = h := by dsimp [r]; ring
  change b * m ≤ s * t at small
  unfold case99Step at hhF
  nlinarith only [ht1, ht2, ht3, small, hhF, heq]

/-- Every positive solution for `0 < g ≤ 1, b > 0` admits a uniform positive lower bound `m > 0`. -/
theorem lower_bound {b g : ℝ} (hb : 0 < b) (hg : 0 < g) (hg1 : g ≤ 1)
    {y : ℕ → ℝ} (hy : ∀ n, 0 < y n)
    (orb : ∀ n, y (n + 3) = case99Step g b (y n) (y (n + 1)) (y (n + 2))) :
    ∃ m : ℝ, 0 < m ∧ ∀ n, m ≤ y n := by
  let s := min (min 1 (g / b)) (min (y 0 + y 1) (y 1 + y 2))
  have hs : 0 < s :=
    lt_min (lt_min zero_lt_one (div_pos hg hb))
      (lt_min (add_pos (hy 0) (hy 1)) (add_pos (hy 1) (hy 2)))
  have s1 : s ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have s2 : b * s ≤ g := by
    have h : s ≤ g / b := (min_le_left ..).trans (min_le_right ..)
    linarith only [(le_div_iff₀ hb).1 h]
  have sums (n : ℕ) : s ≤ y n + y (n + 1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact (min_le_right ..).trans (min_le_left ..)
      | 1 => exact (min_le_right ..).trans (min_le_right ..)
      | n + 2 =>
        rw [orb n]
        exact adjacent hb hg (hy n) (hy (n + 1)) (hy (n + 2)) s1 s2 (ih (n + 1) (by omega))
  let r := 1 - b * g / (b + 1)
  have hr : 0 < r := by
    apply sub_pos.mpr ((div_lt_one (by linarith : 0 < b + 1)).2 ?_)
    nlinarith only [mul_le_mul_of_nonneg_left hg1 hb.le]
  let t := min (r / 2) g
  have ht : 0 < t := lt_min (by positivity) hg
  let a := min (min (y 0) (y 1)) (min (y 2) (y 3))
  let m := min a (min (r / 2) (s * t / b))
  have ma : m ≤ a := min_le_left ..
  have mrest : m ≤ min (r / 2) (s * t / b) := min_le_right ..
  have hm : 0 < m :=
    lt_min (lt_min (lt_min (hy 0) (hy 1)) (lt_min (hy 2) (hy 3)))
      (lt_min (by positivity) (div_pos (mul_pos hs ht) hb))
  refine ⟨m, hm, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact (ma.trans (min_le_left ..)).trans (min_le_left ..)
    | 1 => exact (ma.trans (min_le_left ..)).trans (min_le_right ..)
    | 2 => exact (ma.trans (min_le_right ..)).trans (min_le_left ..)
    | 3 => exact (ma.trans (min_le_right ..)).trans (min_le_right ..)
    | n + 4 =>
      rw [show n + 4 = (n + 1) + 3 by omega, orb, orb n]
      apply persist_step hb hg hm (ih n (by omega)) (hy (n + 1)) (ih (n + 2) (by omega))
        (sums (n + 1)) (mrest.trans (min_le_left ..))
      linarith only [(le_div_iff₀ hb).1 (mrest.trans (min_le_right ..))]

/-- Low-parity floor improvement on a high-parity step `h ≥ R`. -/
theorem improvement {b g R w a h z : ℝ} (hb : 0 < b) (hg : 0 < g) (hR : 0 < R)
    (hw : 0 < w) (ha : w ≤ a) (hz : w ≤ z) (hH : R ≤ h) :
    (b + 1) * w / (b * g + (1 + b / R) * ((b + 1) * w)) ≤
      case99Step g b h z (case99Step g b a h z) := by
  let D := b * z + a
  have h0 : 0 < h := hR.trans_le hH
  have ha0 : 0 < a := hw.trans_le ha
  have hz0 : 0 < z := hw.trans_le hz
  have hd : 0 < D := add_pos (mul_pos hb hz0) ha0
  have hs : 0 < case99Step g b a h z := div_pos (add_pos (mul_pos hg h0) ha0) hd
  have hD : (b + 1) * w ≤ D := by dsimp [D]; nlinarith only [ha, mul_le_mul_of_nonneg_left hz hb.le]
  have hsmall : a / h ≤ D / R := by
    apply (div_le_div_iff₀ h0 hR).2
    have hA : a ≤ D := by dsimp [D]; linarith [mul_pos hb hz0]
    exact mul_le_mul hA hH hR.le hd.le
  calc
    _ ≤ D / (b * g + (1 + b / R) * D) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg hb.le hg.le)]
    _ ≤ D / (b * g + D + b * (a / h)) := by
      apply div_le_div_of_nonneg_left hd.le (by positivity)
      have hin := mul_le_mul_of_nonneg_left hsmall hb.le
      nlinarith only [hin, show b * (D / R) = b / R * D by ring]
    _ = h / (b * (case99Step g b a h z) + h) := by
      unfold case99Step
      change _ = h / (b * ((g * h + a) / D) + h)
      have hden : 0 < b * ((g * h + a) / D) + h := by positivity
      field_simp [hd.ne', h0.ne', hden.ne']; ring
    _ ≤ _ := by
      unfold case99Step
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [mul_pos hg hz0]

/-- After `2J` consecutive high-parity entries `H_{s+i} ≥ R`, both low-parity neighbors reach `θ`. -/
theorem finite_warmup {b g R θ m : ℝ} (hb : 0 < b) (hg : 0 < g) (hR : 0 < R)
    (ht : 0 < θ) (hm : 0 < m) (hmθ : m ≤ θ)
    (gap : b * g + (1 + b / R) * ((b + 1) * θ) < b + 1)
    {l H : ℕ → ℝ} (hl : ∀ n, m ≤ l n)
    (hH : ∀ n, H (n + 1) = case99Step g b (l n) (H n) (l (n + 1)))
    (hL : ∀ n, l (n + 2) = case99Step g b (H n) (l (n + 1)) (H (n + 1))) :
    ∃ J : ℕ, ∀ s : ℕ, (∀ i ≤ 2 * J, R ≤ H (s + i)) →
      θ ≤ l (s + 2 * J) ∧ θ ≤ l (s + 2 * J + 1) := by
  let D := b * g + (1 + b / R) * ((b + 1) * θ)
  have hD : 0 < D := by dsimp [D]; positivity
  let f := (b + 1) / D
  have hF : 1 < f := (one_lt_div hD).2 gap
  have powlim := tendsto_pow_atTop_atTop_of_one_lt hF
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (powlim.eventually_ge_atTop (θ / m))
  refine ⟨J, ?_⟩
  intro s high
  let w := fun j : ℕ => min θ (f ^ j * m)
  have hw (j : ℕ) : 0 < w j := lt_min ht (mul_pos (pow_pos (by linarith : 0 < f) j) hm)
  have hwt (j : ℕ) : w j ≤ θ := min_le_left ..
  have nxt (j : ℕ) : w (j + 1) ≤ f * w j := by
    rcases le_total θ (f ^ j * m) with hh | hh
    · rw [show w j = θ from min_eq_left hh]
      exact (hwt _).trans (by nlinarith only [mul_le_mul_of_nonneg_right hF.le ht.le])
    · rw [show w j = f ^ j * m from min_eq_right hh]
      have h := min_le_right θ (f ^ (j + 1) * m)
      unfold w; rw [pow_succ] at h ⊢; (convert h using 1; ring)
  have rise {i j : ℕ} (ha : w j ≤ l i) (hz : w j ≤ l (i + 1)) (hR' : R ≤ H i) :
      f * w j ≤ l (i + 2) := by
    rw [hL i, hH i]
    apply le_trans _ (improvement hb hg hR (hw j) ha hz hR')
    have hs : 0 < b * g + (1 + b / R) * ((b + 1) * w j) := by positivity [hw j]
    have hd : b * g + (1 + b / R) * ((b + 1) * w j) ≤ D := by
      dsimp [D]; gcongr; exact hwt j
    calc
      f * w j = ((b + 1) * w j) / D := by dsimp [f]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity [hw j]) hs hd
  have at_pair (j : ℕ) (hj : j ≤ J) : w j ≤ l (s + 2 * j) ∧ w j ≤ l (s + 2 * j + 1) := by
    induction j with
    | zero => simpa [w, min_eq_right hmθ] using And.intro (hl s) (hl (s + 1))
    | succ j ih =>
      obtain ⟨ha, hz⟩ := ih (by omega)
      have first := rise ha hz (high (2 * j) (by omega))
      have keep : w j ≤ f * w j := by nlinarith only [mul_le_mul_of_nonneg_right hF.le (hw j).le]
      have hh := high (2 * j + 1) (by omega)
      rw [← Nat.add_assoc] at hh
      have second := rise hz (keep.trans first) hh
      constructor
      · simpa only [Nat.mul_succ, Nat.add_assoc] using (nxt j).trans first
      · simpa only [Nat.mul_succ, Nat.add_assoc] using (nxt j).trans second
  have hj : θ ≤ f ^ J * m := (div_le_iff₀ hm).1 (hJ J le_rfl)
  simpa [w, min_eq_left hj] using at_pair J le_rfl

/-- Affine upper bound `F(a, h, z) ≤ 1 + (g / ((b + 1) w)) h` whenever `a, z ≥ w > 0`. -/
theorem high_upper {b g w a h z : ℝ} (hb : 0 < b) (hg : 0 < g) (hw : 0 < w)
    (ha : w ≤ a) (hz : w ≤ z) (hh : 0 < h) :
    case99Step g b a h z ≤ 1 + (g / ((b + 1) * w)) * h := by
  have hD : 0 < b * z + a := by nlinarith only [mul_pos hb (hw.trans_le hz), hw.trans_le ha]
  have hDW : (b + 1) * w ≤ b * z + a := by nlinarith only [mul_le_mul_of_nonneg_left hz hb.le, ha]
  have coeff : 0 ≤ g / ((b + 1) * w) * h := by positivity
  have heq : (g / ((b + 1) * w) * h) * ((b + 1) * w) = g * h := by field_simp
  unfold case99Step
  apply (div_le_iff₀ hD).2
  nlinarith only [mul_le_mul_of_nonneg_left hDW coeff, heq, mul_pos hb (hw.trans_le hz)]

/-- Window-contraction upper bound along a single parity subsequence. -/
theorem from_windows {R k c : ℝ} {J : ℕ} {H : ℕ → ℝ} (hR : 0 < R) (hk : 1 ≤ k)
    (hc0 : 0 ≤ c) (hc : c < 1) (hg : ∀ j, H (j + 1) ≤ k * H j) (init : 0 < H 0)
    (plateau : ∀ s, (∀ i ≤ J, R ≤ H (s + i)) → H (s + J + 1) ≤ 1 + c * H (s + J)) :
    ∀ n, H n ≤ max (1 / (1 - c)) ((max R (H 0)) * k ^ (J + 1)) := by
  have hk0 : 0 < k := by linarith
  have scale (s j : ℕ) : H (s + j) ≤ k ^ j * H s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := (hg (s + j)).trans (mul_le_mul_of_nonneg_left ih hk0.le)
      simpa [Nat.add_assoc, pow_succ, mul_comm, mul_left_comm, mul_assoc] using h
  let U := max (1 / (1 - c)) ((max R (H 0)) * k ^ (J + 1))
  have hc1 := sub_pos.mpr hc
  have base : 1 / (1 - c) ≤ U := le_max_left _ _
  have far : max R (H 0) * k ^ (J + 1) ≤ U := le_max_right _ _
  intro n
  change H n ≤ U
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hshort : n ≤ J + 1
    · have mH : H n ≤ k ^ n * H 0 := by simpa using scale 0 n
      exact mH.trans ((mul_le_mul (pow_le_pow_right₀ hk hshort) (le_max_right R _) init.le
        (pow_nonneg hk0.le _)).trans (by simpa [mul_comm] using far))
    · let s := n - (J + 1)
      have ns : s + J + 1 = n := by dsimp [s]; omega
      by_cases whole : ∀ i ≤ J, R ≤ H (s + i)
      · have hweak := plateau s whole
        rw [ns] at hweak
        have hprev := ih (s + J) (by omega)
        have hfactor := (div_le_iff₀ hc1).1 base
        nlinarith only [hweak, hfactor, mul_le_mul_of_nonneg_left hprev hc0]
      · push Not at whole
        obtain ⟨i, hij, hbad⟩ := whole
        let d := J + 1 - i
        have h := scale (s + i) d
        rw [show s + i + d = n by dsimp [d]; omega] at h
        have hd : d ≤ J + 1 := Nat.sub_le ..
        have hb : H (s + i) ≤ max R (H 0) := hbad.le.trans (le_max_left _ _)
        have hM : 0 ≤ max R (H 0) := hR.le.trans (le_max_left _ _)
        apply h.trans
        apply le_trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hk0.le _))
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hd) hM).trans
          (by simpa [mul_comm] using far)

/-- **Subcritical Boundedness and Persistence (`0 < g < 1, b > 0`; cf. Huang & Knopf 2012, p. 28):**
For all `0 < g < 1` and `b > 0`, every positive solution of `y_{n+3} = (g y_{n+1} + y_n) / (b y_{n+2} + y_n)`
satisfies `∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ y n ∧ y n ≤ M`. -/
theorem bounded_and_persists {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b)
    {y : ℕ → ℝ} (hy_orb : IsPositiveCase99Orbit g b y) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ y n ∧ y n ≤ M := by
  rcases hy_orb with ⟨hy, orb⟩
  obtain ⟨m0, hm0, hlower⟩ := lower_bound hb hg hg1.le hy orb
  let a := g / (b + 1)
  let θ := a + (1 - g) / 2
  have hD : 0 < b + 1 := by linarith
  have ha : 0 < a := div_pos hg hD
  have hat : a < θ := by dsimp [θ]; linarith
  have ht : 0 < θ := ha.trans hat
  let R := 1 + 2 * b * θ / (1 - g)
  have hgap0 : 0 < 1 - g := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hRatio : b / R * θ < (1 - g) / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
    dsimp [R]; field_simp; linarith only [hgap0]
  have hgap : b * g + (1 + b / R) * ((b + 1) * θ) < b + 1 := by
    have hA : (b + 1) * a = g := by dsimp [a]; field_simp
    have hh := mul_lt_mul_of_pos_left hRatio hD
    change _ < _ at hh
    have hT : (b + 1) * θ = g + (b + 1) * (1 - g) / 2 := by dsimp [θ]; nlinarith only [hA]
    nlinarith only [hT, hh]
  let m := min m0 θ
  have hm : 0 < m := lt_min hm0 ht
  have hl (n : ℕ) : m ≤ y n := (min_le_left ..).trans (hlower n)
  let c := g / ((b + 1) * θ)
  have hc0 : 0 < c := div_pos hg (mul_pos hD ht)
  have hc : c < 1 := (div_lt_one (mul_pos hD ht)).2 (by
    have h := (div_lt_iff₀ hD).1 hat; linarith only [h])
  let k := 1 + 1 / m + g / ((b + 1) * m)
  have hk : 1 ≤ k := by dsimp [k]; linarith [one_div_pos.mpr hm, div_pos hg (mul_pos hD hm)]
  have phase (i : ℕ) : ∃ U : ℝ, ∀ n, y (2 * n + i + 1) ≤ U := by
    let L := fun n => y (2 * n + i)
    let H := fun n => y (2 * n + i + 1)
    have hL (n : ℕ) : L (n + 2) = case99Step g b (H n) (L (n + 1)) (H (n + 1)) := by
      dsimp [L, H]
      rw [show 2 * (n + 2) + i = (2 * n + i + 1) + 3 by omega, orb]
      rw [show 2 * (n + 1) + i = 2 * n + i + 1 + 1 by omega,
        show 2 * n + i + 1 + 1 + 1 = 2 * n + i + 1 + 2 by omega]
    have hH (n : ℕ) : H (n + 1) = case99Step g b (L n) (H n) (L (n + 1)) := by
      dsimp [L, H]
      rw [show 2 * (n + 1) + i + 1 = (2 * n + i) + 3 by omega, orb,
        show 2 * (n + 1) + i = 2 * n + i + 2 by omega]
    have hL0 (n : ℕ) : m ≤ L n := hl _
    have hH0 (n : ℕ) : m ≤ H n := hl _
    have hHpos (n : ℕ) : 0 < H n := hy _
    obtain ⟨J, hJ⟩ := finite_warmup hb hg hR ht hm (min_le_right ..) hgap hL0 hH hL
    refine ⟨max (1 / (1 - c)) ((max R (H 0)) * k ^ (2 * J + 1)), ?_⟩
    apply from_windows (J := 2 * J) hR hk hc0.le hc _ (hHpos 0)
    · intro s high
      obtain ⟨hx, hz⟩ := hJ s high
      rw [hH]
      exact high_upper hb hg ht hx hz (hHpos _)
    · intro n
      rw [hH]
      apply (high_upper hb hg hm (hL0 n) (hL0 (n + 1)) (hHpos n)).trans
      have hn : 1 ≤ H n / m := (one_le_div hm).2 (hH0 n)
      dsimp [k]; nlinarith only [hn, (hHpos n).le, show H n / m = (1 / m) * H n by ring]
  obtain ⟨U, hu⟩ := phase 0
  obtain ⟨W, hw⟩ := phase 1
  refine ⟨m0, max (y 0) (max U W), hm0, fun n => ⟨hlower n, ?_⟩⟩
  rcases n with _ | j
  · exact le_max_left ..
  · rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have hx := hu (j / 2)
      rw [show 2 * (j / 2) + 0 + 1 = j + 1 by omega] at hx
      exact hx.trans ((le_max_left U W).trans (le_max_right ..))
    · have hx := hw (j / 2)
      rw [show 2 * (j / 2) + 1 + 1 = j + 1 by omega] at hx
      exact hx.trans ((le_max_right U W).trans (le_max_right ..))

/-- **Four-Parameter Unnormalized Boundedness and Persistence (`0 < γ < δ, B > 0, D > 0`):**
Every positive solution `x` of `x_{n+3} = (γ x_{n+1} + δ x_n) / (B x_{n+2} + D x_n)` satisfies
`∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M`. -/
theorem bounded_and_persists_unnormalized {γ δ B D : ℝ}
    (hγ : 0 < γ) (hγδ : γ < δ) (hB : 0 < B) (hD : 0 < D)
    {x : ℕ → ℝ} (hx_orb : IsPositiveOrigCase99Orbit γ δ B D x) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M := by
  have hδ : 0 < δ := lt_trans hγ hγδ
  have hg : 0 < γ / δ := div_pos hγ hδ
  have hg1 : γ / δ < 1 := (div_lt_one hδ).mpr hγδ
  have hb : 0 < B / D := div_pos hB hD
  have hy_orb := (unnormalized_orbit_iff hδ hB hD x).mp hx_orb
  obtain ⟨my, My, hmy, hbounds⟩ := bounded_and_persists hg hg1 hb hy_orb
  have hinv : 0 < δ / D := div_pos hδ hD
  refine ⟨(δ / D) * my, (δ / D) * My, mul_pos hinv hmy, fun n => ?_⟩
  obtain ⟨hlo, hhi⟩ := hbounds n
  have hid : (δ / D) * ((D / δ) * x n) = x n := by field_simp [hδ.ne', hD.ne']
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hinv.le
    rwa [hid] at this
  · have := mul_le_mul_of_nonneg_left hhi hinv.le
    rwa [hid] at this

end Case99Subcritical
