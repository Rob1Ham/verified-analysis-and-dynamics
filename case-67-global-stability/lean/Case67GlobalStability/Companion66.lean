/-
# Companion Equation #66: SAGE / AM–GM Lyapunov Certificate, Newton-Polytope Obstruction,
  and Log-Canonical Volume Determinants (`#66` and `#67`)

This module formalizes the companion results linking second-order Equation #66
(`x_{n+2} = (a + b x_{n+1}) / (A + x_n)`, `a, b, A > 0`, settled globally across all positive
parameters by O. Merino, *J. Difference Equ. Appl.* **17** (2011), no. 1, 33–41,
`doi:10.1080/10236190902932718`, alongside Y. S. Huang & P. M. Knopf, *J. Difference Equ. Appl.*
**17** (2011), no. 1, 85–102, Theorem 2, pp. 87–88) and third-order Equation #67:

1. **Exact-Integer Level-0 SAGE / AM–GM Lyapunov Certificate & Global Asymptotic Stability
   at `(a, b, A) = (29/5, 1/10, 1)` (`x̄ = 2`, inside `a > 2 A (b + A)`):**
   For `V(x, y) = φ(x / 2) + (5 / 4) φ(y / 2)` (`φ(t) = t + t⁻¹ - 2 = (t - 1)² / t`), clearing the
   positive denominator `u v (1/2 + u) (29/20 + v/20)` of `V(2u, 2v) - V(2v, 2w)` yields
   `1600 P(u, v) = P_AGE^(1)(u, v) + P_AGE^(2)(u, v)`, where both `P_AGE^(1) ≥ 0` and
   `P_AGE^(2) ≥ 0` are proved via elementary relative-entropy / exponential tangent inequalities
   (`Real.add_one_le_exp`), with strict quadratic dissipation forcing global convergence `x_n → 2`
   and Lyapunov stability for all nonnegative initial conditions `x₀, x₁ ≥ 0`.
2. **Exact Newton-Polytope Extremal-Ray Necessary Condition (`(r - q)² ≥ q`):**
   For any `a, b, A > 0` with `x̄ = (b - A + √((b - A)² + 4 a)) / 2` and normalized parameters
   `p = a / x̄²`, `q = b / x̄`, `r = A / x̄` (`p + q = r + 1`), if `c₂ > 0` satisfies
   `φ(u) + c₂ φ(v) - (φ(v) + c₂ φ((p + q v) / (r + u))) ≥ 0` for all `u, v > 0`, then
   `q < r`, `r / (r - q) ≤ c₂`, `c₂ ≤ p`, and `(r - q)² ≥ q`.
3. **Exact Log-Canonical Volume Determinants (`|det D T_log| = z_0 / (A + z_0) ∈ (0, 1)`):**
   For both Equation #66 on `ℝ²` (`det D T_log(u) = +e^{u_0} / (A + e^{u_0})`) and Equation #67
   on `ℝ³` (`det D T_log(u) = -e^{u_0} / (A + e^{u_0})`), `|LinearMap.det (fderiv ℝ T_log u)|`
   equals `e^{u_0} / (A + e^{u_0}) ∈ (0, 1)` everywhere.
-/
import Case67GlobalStability.ThompsonContraction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

namespace Case67GlobalStability

open Filter Set
open scoped Topology BigOperators

/-! ## 1. Equation #66 Equilibrium & Exact-Integer Level-0 SAGE Lyapunov Certificate -/

/-- Unique positive equilibrium `x̄ = (b - A + √((b - A)² + 4 a)) / 2` of Equation #66. -/
def case66Eq (a b A : ℝ) : ℝ :=
  (b - A + Real.sqrt ((b - A) ^ 2 + 4 * a)) / 2

theorem case66Eq_pos {a : ℝ} (ha : 0 < a) (b A : ℝ) : 0 < case66Eq a b A := by
  unfold case66Eq
  have hsq : (A - b) ^ 2 < (b - A) ^ 2 + 4 * a := by
    have : (A - b) ^ 2 = (b - A) ^ 2 := by ring
    linarith
  have habs : |A - b| < Real.sqrt ((b - A) ^ 2 + 4 * a) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hlt : A - b < Real.sqrt ((b - A) ^ 2 + 4 * a) := (le_abs_self _).trans_lt habs
  linarith

theorem case66Eq_quad {a : ℝ} (ha : 0 < a) (b A : ℝ) :
    (case66Eq a b A) ^ 2 + (A - b) * case66Eq a b A - a = 0 := by
  unfold case66Eq
  set S := Real.sqrt ((b - A) ^ 2 + 4 * a)
  have hS : S ^ 2 = (b - A) ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hS

theorem case66Eq_iff {a b A : ℝ} (ha : 0 < a) (_hb : 0 < b) (hA : 0 < A) {c : ℝ} (hc : 0 ≤ c) :
    c = (a + b * c) / (A + c) ↔ c = case66Eq a b A := by
  have hden : 0 < A + c := by linarith
  constructor
  · intro h
    rw [eq_div_iff hden.ne'] at h
    have hq := case66Eq_quad ha b A
    have hfac : (c - case66Eq a b A) * (c + case66Eq a b A + A - b) = 0 := by
      linear_combination h - hq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · unfold case66Eq at h2
      have hsq : (b - A) ^ 2 < (b - A) ^ 2 + 4 * a := by linarith
      have habs : |b - A| < Real.sqrt ((b - A) ^ 2 + 4 * a) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      have hlt : b - A < Real.sqrt ((b - A) ^ 2 + 4 * a) := (le_abs_self _).trans_lt habs
      linarith
  · rintro rfl
    rw [eq_div_iff hden.ne']
    linear_combination case66Eq_quad ha b A

/-- Kullback–Leibler / Kocić–Ladas scalar generator `φ(t) = t + t⁻¹ - 2`. -/
def klPhi (t : ℝ) : ℝ := t + t⁻¹ - 2

theorem klPhi_eq_sq_div {t : ℝ} (ht : 0 < t) :
    klPhi t = (t - 1) ^ 2 / t := by
  unfold klPhi
  field_simp [ht.ne']
  ring

theorem klPhi_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ klPhi t := by
  rw [klPhi_eq_sq_div ht]
  positivity

/-- First exact-integer AGE component `P_AGE^(1)(u, v)` at `(a, b, A) = (29/5, 1/10, 1)` (`c₂ = 5/4`),
with 10 positive weights summing to `2375` and exact exponent barycenter `(1, 1)`. -/
def sage66AGE1 (u v : ℝ) : ℝ :=
  1060 * v + 40 * v ^ 2 + 290 * u + 80 * u * v ^ 2 + 5 * u * v ^ 3 +
    320 * u ^ 2 + 360 * u ^ 2 * v ^ 2 + 20 * u ^ 2 * v ^ 3 +
    120 * u ^ 3 * v + 80 * u ^ 3 * v ^ 2 - 2375 * u * v

/-- Second exact-integer AGE component `P_AGE^(2)(u, v)` at `(a, b, A) = (29/5, 1/10, 1)` (`c₂ = 5/4`),
with 4 positive weights summing to `820` and exact exponent barycenter `(2, 1)`. -/
def sage66AGE2 (u v : ℝ) : ℝ :=
  100 * v + 260 * u ^ 2 + 260 * u ^ 2 * v ^ 2 + 200 * u ^ 3 * v - 820 * u ^ 2 * v

/-- Cleared-denominator Lyapunov dissipation polynomial `P(u, v)` at `(a, b, A) = (29/5, 1/10, 1)`. -/
def sage66Poly (u v : ℝ) : ℝ :=
  v * (1 / 2 + u) * (29 / 20 + (1 / 20) * v) * (u - 1) ^ 2 +
    (1 / 4) * u * (1 / 2 + u) * (29 / 20 + (1 / 20) * v) * (v - 1) ^ 2 -
    (5 / 4) * u * v * ((1 / 20) * (v - 1) - (u - 1)) ^ 2

/-- **Exact-Integer Level-0 SAGE Decomposition Identity:**
`1600 * P(u, v) = P_AGE^(1)(u, v) + P_AGE^(2)(u, v)`. -/
theorem sage66_decomp_identity (u v : ℝ) :
    1600 * sage66Poly u v = sage66AGE1 u v + sage66AGE2 u v := by
  unfold sage66Poly sage66AGE1 sage66AGE2
  ring

/-- Nonnegativity of `P_AGE^(1)(u, v)` on `(0, ∞)²` proved directly via the relative-entropy /
exponential tangent inequality `1 + δ ≤ exp δ` (`Real.add_one_le_exp`) at barycenter `(1, 1)`. -/
theorem sage66AGE1_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ sage66AGE1 u v := by
  let x := Real.log u
  let y := Real.log v
  have hux : Real.exp x = u := Real.exp_log hu
  have hvy : Real.exp y = v := Real.exp_log hv
  have huv_pos : 0 < u * v := mul_pos hu hv
  have m1 : 1 - x ≤ v / (u * v) := by
    calc 1 - x = -x + 1 := by ring
      _ ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
      _ = u⁻¹ := by rw [Real.exp_neg, hux]
      _ = v / (u * v) := by field_simp [hu.ne', hv.ne']
  have m2 : 1 - x + y ≤ v ^ 2 / (u * v) := by
    calc 1 - x + y = (-x + y) + 1 := by ring
      _ ≤ Real.exp (-x + y) := Real.add_one_le_exp (-x + y)
      _ = u⁻¹ * v := by rw [Real.exp_add, Real.exp_neg, hux, hvy]
      _ = v ^ 2 / (u * v) := by field_simp [hu.ne', hv.ne']
  have m3 : 1 - y ≤ u / (u * v) := by
    calc 1 - y = -y + 1 := by ring
      _ ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
      _ = v⁻¹ := by rw [Real.exp_neg, hvy]
      _ = u / (u * v) := by field_simp [hu.ne', hv.ne']
  have m4 : 1 + y ≤ (u * v ^ 2) / (u * v) := by
    calc 1 + y = y + 1 := by ring
      _ ≤ Real.exp y := Real.add_one_le_exp y
      _ = v := hvy
      _ = (u * v ^ 2) / (u * v) := by field_simp [hu.ne', hv.ne']
  have m5 : 1 + 2 * y ≤ (u * v ^ 3) / (u * v) := by
    calc 1 + 2 * y = (2 * y) + 1 := by ring
      _ ≤ Real.exp (2 * y) := Real.add_one_le_exp (2 * y)
      _ = v ^ 2 := by rw [show 2 * y = y + y by ring, Real.exp_add, hvy]; ring
      _ = (u * v ^ 3) / (u * v) := by field_simp [hu.ne', hv.ne']
  have m6 : 1 + x - y ≤ u ^ 2 / (u * v) := by
    calc 1 + x - y = (x - y) + 1 := by ring
      _ ≤ Real.exp (x - y) := Real.add_one_le_exp (x - y)
      _ = u / v := by rw [Real.exp_sub, hux, hvy]
      _ = u ^ 2 / (u * v) := by field_simp [hu.ne', hv.ne']
  have m7 : 1 + x + y ≤ (u ^ 2 * v ^ 2) / (u * v) := by
    calc 1 + x + y = (x + y) + 1 := by ring
      _ ≤ Real.exp (x + y) := Real.add_one_le_exp (x + y)
      _ = u * v := by rw [Real.exp_add, hux, hvy]
      _ = (u ^ 2 * v ^ 2) / (u * v) := by field_simp [hu.ne', hv.ne']
  have m8 : 1 + x + 2 * y ≤ (u ^ 2 * v ^ 3) / (u * v) := by
    calc 1 + x + 2 * y = (x + 2 * y) + 1 := by ring
      _ ≤ Real.exp (x + 2 * y) := Real.add_one_le_exp (x + 2 * y)
      _ = u * v ^ 2 := by
          rw [show x + 2 * y = x + (y + y) by ring, Real.exp_add, Real.exp_add, hux, hvy]; ring
      _ = (u ^ 2 * v ^ 3) / (u * v) := by field_simp [hu.ne', hv.ne']
  have m9 : 1 + 2 * x ≤ (u ^ 3 * v) / (u * v) := by
    calc 1 + 2 * x = (2 * x) + 1 := by ring
      _ ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)
      _ = u ^ 2 := by rw [show 2 * x = x + x by ring, Real.exp_add, hux]; ring
      _ = (u ^ 3 * v) / (u * v) := by field_simp [hu.ne', hv.ne']
  have m10 : 1 + 2 * x + y ≤ (u ^ 3 * v ^ 2) / (u * v) := by
    calc 1 + 2 * x + y = (2 * x + y) + 1 := by ring
      _ ≤ Real.exp (2 * x + y) := Real.add_one_le_exp (2 * x + y)
      _ = u ^ 2 * v := by
          rw [show 2 * x + y = (x + x) + y by ring, Real.exp_add, Real.exp_add, hux, hvy]; ring
      _ = (u ^ 3 * v ^ 2) / (u * v) := by field_simp [hu.ne', hv.ne']
  have hsum : 2375 ≤
      (1060 * v + 40 * v ^ 2 + 290 * u + 80 * u * v ^ 2 + 5 * u * v ^ 3 +
        320 * u ^ 2 + 360 * u ^ 2 * v ^ 2 + 20 * u ^ 2 * v ^ 3 +
        120 * u ^ 3 * v + 80 * u ^ 3 * v ^ 2) / (u * v) := by
    have hdiv_eq :
        1060 * (v / (u * v)) + 40 * (v ^ 2 / (u * v)) + 290 * (u / (u * v)) +
          80 * ((u * v ^ 2) / (u * v)) + 5 * ((u * v ^ 3) / (u * v)) +
          320 * (u ^ 2 / (u * v)) + 360 * ((u ^ 2 * v ^ 2) / (u * v)) +
          20 * ((u ^ 2 * v ^ 3) / (u * v)) + 120 * ((u ^ 3 * v) / (u * v)) +
          80 * ((u ^ 3 * v ^ 2) / (u * v)) =
        (1060 * v + 40 * v ^ 2 + 290 * u + 80 * u * v ^ 2 + 5 * u * v ^ 3 +
          320 * u ^ 2 + 360 * u ^ 2 * v ^ 2 + 20 * u ^ 2 * v ^ 3 +
          120 * u ^ 3 * v + 80 * u ^ 3 * v ^ 2) / (u * v) := by ring
    have hlin : 1060 * (1 - x) + 40 * (1 - x + y) + 290 * (1 - y) +
        80 * (1 + y) + 5 * (1 + 2 * y) + 320 * (1 + x - y) +
        360 * (1 + x + y) + 20 * (1 + x + 2 * y) + 120 * (1 + 2 * x) +
        80 * (1 + 2 * x + y) = 2375 := by ring
    linarith
  have hmul := (le_div_iff₀ huv_pos).mp hsum
  unfold sage66AGE1
  linarith

/-- Exact quadratic dissipation factorization of `P_AGE^(2)(u, v)` (which is simultaneously an
exact-integer 4-term AGE polynomial at barycenter `(2, 1)`):
`P_AGE^(2)(u, v) = 260 u² (v - 1)² + 100 v (2 u + 1) (u - 1)²`. -/
theorem sage66AGE2_eq_sos (u v : ℝ) :
    sage66AGE2 u v = 260 * u ^ 2 * (v - 1) ^ 2 + 100 * v * (2 * u + 1) * (u - 1) ^ 2 := by
  unfold sage66AGE2
  ring

theorem sage66AGE2_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ sage66AGE2 u v := by
  rw [sage66AGE2_eq_sos]
  positivity

/-- Exact Lyapunov one-step dissipation identity at `(a, b, A) = (29/5, 1/10, 1)` (`x̄ = 2`). -/
theorem sage66_lyapunov_step_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let u := x / 2
    let v := y / 2
    let z := ((29 / 5 : ℝ) + (1 / 10 : ℝ) * y) / (1 + x)
    let w := z / 2
    u * v * (1 / 2 + u) * (29 / 20 + (1 / 20) * v) *
      ((klPhi u + (5 / 4 : ℝ) * klPhi v) - (klPhi v + (5 / 4 : ℝ) * klPhi w)) =
    sage66Poly u v := by
  intro u v z w
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w, z]; positivity
  have hw_eq : w = (29 / 20 + (1 / 20) * v) / (1 / 2 + u) := by
    dsimp [w, z, u, v]
    have hd1 : 1 + x ≠ 0 := by positivity
    have hd2 : (1 / 2 : ℝ) + x / 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  rw [klPhi_eq_sq_div hu, klPhi_eq_sq_div hv, klPhi_eq_sq_div hw, hw_eq]
  unfold sage66Poly
  have hd_ru : (1 / 2 : ℝ) + u ≠ 0 := by positivity
  have hd_pqv : (29 / 20 : ℝ) + (1 / 20 : ℝ) * v ≠ 0 := by positivity
  field_simp [hu.ne', hv.ne', hd_ru, hd_pqv]
  ring

/-- **Global Asymptotic Stability of Equation #66 at `(a, b, A) = (29/5, 1/10, 1)` (`x̄ = 2`) via
Exact-Integer Level-0 SAGE Lyapunov Function:**
For all nonnegative initial conditions `x₀, x₁ ≥ 0`, `2` is the unique nonnegative equilibrium,
is Lyapunov stable, and attracts every nonnegative solution. -/
theorem case66_sage_benchmark_gas :
    (∀ c : ℝ, 0 ≤ c → (c = ((29 / 5 : ℝ) + (1 / 10 : ℝ) * c) / (1 + c) ↔ c = 2)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = ((29 / 5 : ℝ) + (1 / 10 : ℝ) * x (n + 1)) / (1 + x n)) →
      |x 0 - 2| < δ → |x 1 - 2| < δ → ∀ n, |x n - 2| < ε) ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = ((29 / 5 : ℝ) + (1 / 10 : ℝ) * x (n + 1)) / (1 + x n)) →
      Tendsto x atTop (𝓝 2)) := by
  have heq_val : case66Eq (29 / 5 : ℝ) (1 / 10 : ℝ) 1 = 2 := by
    unfold case66Eq
    have hrad : ((1 / 10 : ℝ) - 1) ^ 2 + 4 * (29 / 5 : ℝ) = (49 / 10 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  -- Helper on strictly positive orbits `y : ℕ → ℝ`
  let V : ℝ → ℝ → ℝ := fun x y => klPhi (x / 2) + (5 / 4 : ℝ) * klPhi (y / 2)
  have hV_step : ∀ {x y : ℝ}, 0 < x → 0 < y →
      let z := ((29 / 5 : ℝ) + (1 / 10 : ℝ) * y) / (1 + x)
      1600 * ((x / 2) * (y / 2) * (1 / 2 + x / 2) * (29 / 20 + (1 / 20) * (y / 2))) *
        (V x y - V y z) =
      sage66AGE1 (x / 2) (y / 2) + sage66AGE2 (x / 2) (y / 2) := by
    intro x y hx hy z
    have hid := sage66_lyapunov_step_identity hx hy
    have hdec := sage66_decomp_identity (x / 2) (y / 2)
    dsimp [V]
    linear_combination 1600 * hid + hdec
  have hV_dec : ∀ {y : ℕ → ℝ}, (∀ n, 0 < y n) →
      (∀ n, y (n + 2) = ((29 / 5 : ℝ) + (1 / 10 : ℝ) * y (n + 1)) / (1 + y n)) →
      ∀ n, V (y (n + 1)) (y (n + 2)) ≤ V (y n) (y (n + 1)) := by
    intro y hy_pos hy_rec n
    have hx := hy_pos n
    have hy1 := hy_pos (n + 1)
    have hst := hV_step hx hy1
    dsimp only at hst
    rw [← hy_rec n] at hst
    have h1 := sage66AGE1_nonneg (by positivity : 0 < y n / 2) (by positivity : 0 < y (n + 1) / 2)
    have h2 := sage66AGE2_nonneg (by positivity : 0 < y n / 2) (by positivity : 0 < y (n + 1) / 2)
    have hden_pos : 0 < 1600 * ((y n / 2) * (y (n + 1) / 2) *
        (1 / 2 + y n / 2) * (29 / 20 + (1 / 20) * (y (n + 1) / 2))) := by positivity
    have hprod_nn : 0 ≤ 1600 * ((y n / 2) * (y (n + 1) / 2) *
        (1 / 2 + y n / 2) * (29 / 20 + (1 / 20) * (y (n + 1) / 2))) *
        (V (y n) (y (n + 1)) - V (y (n + 1)) (y (n + 2))) := by linarith
    have hdiff_nn := nonneg_of_mul_nonneg_right hprod_nn hden_pos
    linarith
  -- Sublevel compact enclosure from `klPhi (t / 2) ≤ M`: `2 / (M + 2) ≤ t ≤ 2 * (M + 2)`
  have hsublevel : ∀ {t M : ℝ}, 0 < t → 0 ≤ M → klPhi (t / 2) ≤ M →
      2 / (M + 2) ≤ t ∧ t ≤ 2 * (M + 2) := by
    intro t M ht hM hphi
    unfold klPhi at hphi
    have ht2 : 0 < t / 2 := by linarith
    have h1 : t / 2 ≤ M + 2 := by
      have : 0 < (t / 2)⁻¹ := inv_pos.mpr ht2
      linarith
    have h2 : (t / 2)⁻¹ ≤ M + 2 := by linarith
    have h3 : 2 / (M + 2) ≤ t := by
      rw [div_le_iff₀ (by linarith)]
      have hm := mul_le_mul_of_nonneg_left h2 ht.le
      have hcancel : t * (t / 2)⁻¹ = 2 := by field_simp [ht.ne']
      linarith
    exact ⟨h3, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [case66Eq_iff (by norm_num) (by norm_num) (by norm_num) hc, heq_val]
  · -- Lyapunov stability via `V` sublevel invariance
    intro ε hε
    let ε₁ := min ε 1
    have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
    have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
    have hε₁_leε : ε₁ ≤ ε := min_le_left _ _
    -- Choose `M_tol = ε₁² / 16 > 0`: if `0 < t` and `klPhi (t / 2) < M_tol`, then `|t - 2| < ε₁ ≤ ε`!
    let M_tol := ε₁ ^ 2 / 16
    have hM_tol_pos : 0 < M_tol := by positivity
    let δ := min 1 (Real.sqrt (M_tol / 3))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
    refine ⟨δ, hδ_pos, fun x _ _ hrec d0 d1 n => ?_⟩
    have d0_1 : |x 0 - 2| < 1 := lt_of_lt_of_le d0 (min_le_left _ _)
    have d1_1 : |x 1 - 2| < 1 := lt_of_lt_of_le d1 (min_le_left _ _)
    have hx0_gt1 : 1 < x 0 := by linarith [(abs_lt.mp d0_1).1]
    have hx1_gt1 : 1 < x 1 := by linarith [(abs_lt.mp d1_1).1]
    have hx_pos : ∀ k, 0 < x k := by
      intro k
      induction' k using Nat.strong_induction_on with k ih
      match k with
      | 0 => linarith
      | 1 => linarith
      | r + 2 =>
        rw [hrec r]
        have := ih r (by omega); have := ih (r + 1) (by omega); positivity
    have hphi_init : ∀ {t : ℝ}, 1 < t → |t - 2| < δ → klPhi (t / 2) < M_tol / 3 := by
      intro t ht1 htd
      rw [klPhi_eq_sq_div (by linarith)]
      have hsq_lt : (t - 2) ^ 2 < M_tol / 3 := by
        have hlt_sq : |t - 2| < Real.sqrt (M_tol / 3) := lt_of_lt_of_le htd (min_le_right _ _)
        have hm := mul_lt_mul'' hlt_sq hlt_sq (abs_nonneg _) (abs_nonneg _)
        rwa [← sq, ← sq, sq_abs, Real.sq_sqrt (div_nonneg hM_tol_pos.le (by norm_num))] at hm
      have hrew : (t / 2 - 1) ^ 2 / (t / 2) = (t - 2) ^ 2 / (2 * t) := by
        field_simp [(by linarith : t ≠ 0)]
      rw [hrew, div_lt_iff₀ (by linarith)]
      nlinarith
    have hV0_lt : V (x 0) (x 1) < M_tol := by
      dsimp [V]
      have p0 := hphi_init hx0_gt1 d0
      have p1 := hphi_init hx1_gt1 d1
      linarith
    have hVn_le : ∀ k, V (x k) (x (k + 1)) ≤ V (x 0) (x 1) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact le_trans (hV_dec hx_pos hrec k) ih
    have hxn_pos : 0 < x n := hx_pos n
    have hxn1_pos : 0 < x (n + 1) := hx_pos (n + 1)
    have hphin_lt : klPhi (x n / 2) < M_tol := by
      have hle : V (x n) (x (n + 1)) < M_tol := lt_of_le_of_lt (hVn_le n) hV0_lt
      have hnn := klPhi_nonneg (half_pos hxn1_pos)
      dsimp [V] at hle
      linarith only [hle, hnn]
    have hbnd := hsublevel hxn_pos hM_tol_pos.le hphin_lt.le
    have ht_le : x n ≤ 4 * (M_tol + 2) := by linarith [hbnd.2]
    have hM_le : M_tol ≤ 1 / 16 := by
      dsimp [M_tol]; nlinarith [hε₁_pos]
    have hxn_lt8 : x n < 8 := by linarith [hbnd.2]
    rw [klPhi_eq_sq_div (half_pos hxn_pos)] at hphin_lt
    have hrew : (x n / 2 - 1) ^ 2 / (x n / 2) = (x n - 2) ^ 2 / (2 * x n) := by
      field_simp [hxn_pos.ne']
    rw [hrew, div_lt_iff₀ (mul_pos two_pos hxn_pos)] at hphin_lt
    have hsq_eps : (x n - 2) ^ 2 < ε₁ ^ 2 := by
      dsimp [M_tol] at hphin_lt
      nlinarith [hx_pos n]
    have habs_lt : |x n - 2| < ε₁ := by
      rw [← sq_abs] at hsq_eps
      nlinarith [abs_nonneg (x n - 2)]
    exact lt_of_lt_of_le habs_lt hε₁_leε
  · -- Global attractivity for all nonnegative starts via shift by 2 + quadratic dissipation
    intro x hx0 hx1 hrec
    have hx_nn : ∀ k, 0 ≤ x k := by
      intro k
      induction' k using Nat.strong_induction_on with k ih
      match k with
      | 0 => exact hx0
      | 1 => exact hx1
      | r + 2 =>
        rw [hrec r]
        have := ih r (by omega); have := ih (r + 1) (by omega); positivity
    have hx_pos2 : ∀ k ≥ 2, 0 < x k := by
      intro k hk
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      rw [hrec r]
      have := hx_nn r; have := hx_nn (r + 1); positivity
    let y : ℕ → ℝ := fun n => x (n + 2)
    have hy_pos : ∀ n, 0 < y n := fun n => hx_pos2 (n + 2) (by omega)
    have hy_rec : ∀ n, y (n + 2) = ((29 / 5 : ℝ) + (1 / 10 : ℝ) * y (n + 1)) / (1 + y n) :=
      fun n => hrec (n + 2)
    let Vseq : ℕ → ℝ := fun n => V (y n) (y (n + 1))
    have hV_anti : Antitone Vseq := antitone_nat_of_succ_le fun n => hV_dec hy_pos hy_rec n
    have hV_nonneg : ∀ n, 0 ≤ Vseq n := fun n => by
      dsimp [Vseq, V]
      exact add_nonneg (klPhi_nonneg (half_pos (hy_pos n)))
        (mul_nonneg (by norm_num) (klPhi_nonneg (half_pos (hy_pos (n + 1)))))
    have hV_bdd : BddBelow (range Vseq) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hV_nonneg n⟩
    have hV_tend : Tendsto Vseq atTop (𝓝 (⨅ n, Vseq n)) := tendsto_atTop_ciInf hV_anti hV_bdd
    have hdiff_tend : Tendsto (fun n => Vseq n - Vseq (n + 1)) atTop (𝓝 0) := by
      simpa [sub_self] using hV_tend.sub ((tendsto_add_atTop_iff_nat 1).mpr hV_tend)
    -- Uniform positive box `[L, U]` along `y` from `Vseq n ≤ Vseq 0`
    let M₀ := Vseq 0
    have hM₀_nn : 0 ≤ M₀ := hV_nonneg 0
    let L := 2 / (M₀ + 2)
    let U := 2 * (M₀ + 2)
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hU_pos : 0 < U := by dsimp [U]; positivity
    have hy_box : ∀ n, L ≤ y n ∧ y n ≤ U := by
      intro n
      have hle : Vseq n ≤ M₀ := hV_anti (Nat.zero_le n)
      have hphi_le : klPhi (y n / 2) ≤ M₀ := by
        have hnn := klPhi_nonneg (half_pos (hy_pos (n + 1)))
        dsimp [Vseq, V] at hle
        linarith
      exact hsublevel (hy_pos n) hM₀_nn hphi_le
    -- Explicit positive constant `κ_diss > 0` such that `κ_diss * (y n - 2)² ≤ Vseq n - Vseq (n + 1)`
    let D_max := 1600 * ((U / 2) * (U / 2) * (1 / 2 + U / 2) * (29 / 20 + (1 / 20) * (U / 2)))
    have hD_max_pos : 0 < D_max := by dsimp [D_max]; positivity
    let c_low := 25 * (L / 2) * (L + 1)
    have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
    have hdiss_bound : ∀ n, (c_low / D_max) * (y n - 2) ^ 2 ≤ Vseq n - Vseq (n + 1) := by
      intro n
      have hyn_pos : 0 < y n := hy_pos n
      have hyn1_pos : 0 < y (n + 1) := hy_pos (n + 1)
      have hst := hV_step hyn_pos hyn1_pos
      dsimp only at hst
      rw [← hy_rec n] at hst
      have hage1 := sage66AGE1_nonneg (half_pos hyn_pos) (half_pos hyn1_pos)
      have hage2_eq := sage66AGE2_eq_sos (y n / 2) (y (n + 1) / 2)
      obtain ⟨ynL, ynU⟩ := hy_box n
      obtain ⟨yn1L, yn1U⟩ := hy_box (n + 1)
      have hlow_term : c_low * (y n - 2) ^ 2 ≤ sage66AGE2 (y n / 2) (y (n + 1) / 2) := by
        rw [hage2_eq]
        have t1 : 0 ≤ 260 * (y n / 2) ^ 2 * (y (n + 1) / 2 - 1) ^ 2 := by positivity
        have hrew : 100 * (y (n + 1) / 2) * (2 * (y n / 2) + 1) * (y n / 2 - 1) ^ 2 =
            25 * (y (n + 1) / 2) * (y n + 1) * (y n - 2) ^ 2 := by ring
        rw [hrew]
        have hcoef : c_low ≤ 25 * (y (n + 1) / 2) * (y n + 1) := by
          dsimp [c_low]
          have p1 : L / 2 ≤ y (n + 1) / 2 := by linarith
          have p2 : L + 1 ≤ y n + 1 := by linarith
          nlinarith [hL_pos]
        nlinarith [sq_nonneg (y n - 2)]
      let D_n := 1600 * ((y n / 2) * (y (n + 1) / 2) *
        (1 / 2 + y n / 2) * (29 / 20 + (1 / 20) * (y (n + 1) / 2)))
      have hDn_le : D_n ≤ D_max := by
        dsimp [D_n, D_max]
        have f1 : y n / 2 ≤ U / 2 := by linarith
        have f2 : y (n + 1) / 2 ≤ U / 2 := by linarith
        have f3 : 1 / 2 + y n / 2 ≤ 1 / 2 + U / 2 := by linarith
        have f4 : 29 / 20 + (1 / 20) * (y (n + 1) / 2) ≤ 29 / 20 + (1 / 20) * (U / 2) := by linarith
        have p12 : (y n / 2) * (y (n + 1) / 2) ≤ (U / 2) * (U / 2) :=
          mul_le_mul f1 f2 (half_pos hyn1_pos).le (half_pos hU_pos).le
        have p34 : (1 / 2 + y n / 2) * (29 / 20 + (1 / 20) * (y (n + 1) / 2)) ≤
            (1 / 2 + U / 2) * (29 / 20 + (1 / 20) * (U / 2)) :=
          mul_le_mul f3 f4 (by linarith) (by linarith)
        have p1234 := mul_le_mul p12 p34
          (mul_nonneg (by linarith only [hyn_pos]) (by linarith only [hyn1_pos]))
          (mul_nonneg (half_pos hU_pos).le (half_pos hU_pos).le)
        rw [← mul_assoc, ← mul_assoc] at p1234
        exact mul_le_mul_of_nonneg_left p1234 (by norm_num)
      have hdiff_nn : 0 ≤ Vseq n - Vseq (n + 1) := hV_dec hy_pos hy_rec n |> sub_nonneg.mpr
      have hchain : c_low * (y n - 2) ^ 2 ≤ D_max * (Vseq n - Vseq (n + 1)) := by
        calc
          c_low * (y n - 2) ^ 2 ≤ sage66AGE1 (y n / 2) (y (n + 1) / 2) +
              sage66AGE2 (y n / 2) (y (n + 1) / 2) := le_add_of_nonneg_of_le hage1 hlow_term
          _ = D_n * (Vseq n - Vseq (n + 1)) := by
              dsimp [D_n, Vseq]; exact hst.symm
          _ ≤ D_max * (Vseq n - Vseq (n + 1)) :=
              mul_le_mul_of_nonneg_right hDn_le hdiff_nn
      rw [div_mul_eq_mul_div, div_le_iff₀ hD_max_pos, mul_comm (Vseq n - Vseq (n + 1)) D_max]
      exact hchain
    -- Squeeze `(y n - 2)² → 0`, hence `y n → 2`, hence `x n → 2`!
    have hy_tend : Tendsto y atTop (𝓝 2) := by
      rw [Metric.tendsto_atTop] at hdiff_tend ⊢
      intro ε hε
      let κ := c_low / D_max
      have hκ_pos : 0 < κ := div_pos hc_low_pos hD_max_pos
      obtain ⟨N, hN⟩ := hdiff_tend (κ * ε ^ 2) (mul_pos hκ_pos (sq_pos_of_pos hε))
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      have hdiff_nn : 0 ≤ Vseq n - Vseq (n + 1) := sub_nonneg.mpr (hV_dec hy_pos hy_rec n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn] at h1
      have hsq_lt : κ * (y n - 2) ^ 2 < κ * ε ^ 2 := lt_of_le_of_lt (hdiss_bound n) h1
      have hsq' : |y n - 2| ^ 2 < ε ^ 2 := by
        rw [sq_abs]
        exact lt_of_mul_lt_mul_left hsq_lt hκ_pos.le
      rw [Real.dist_eq]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq'
    exact (tendsto_add_atTop_iff_nat 2).mp hy_tend

/-! ## 2. Exact Newton-Polytope Necessary Condition `(r - q)² ≥ q` on Equation #66 -/

theorem lead_coeff_deg7_nonneg {a₇ a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℝ}
    (h : ∀ t : ℝ, 0 < t →
      0 ≤ a₇ * t ^ 7 + a₆ * t ^ 6 + a₅ * t ^ 5 + a₄ * t ^ 4 +
          a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) :
    0 ≤ a₇ := by
  by_contra hneg
  have ha7_neg : a₇ < 0 := lt_of_not_ge hneg
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = |a₆| + |a₅| + |a₄| + |a₃| + |a₂| + |a₁| + |a₀| := ⟨_, rfl⟩
  have hB_nn : 0 ≤ B := by rw [hB_def]; positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = 1 + (B + 1) / (-a₇) := ⟨_, rfl⟩
  have ht_ge1 : 1 ≤ t := by
    rw [ht_def]
    have hdiv : 0 ≤ (B + 1) / (-a₇) := div_nonneg (by linarith only [hB_nn]) (by linarith only [ha7_neg])
    linarith only [hdiv]
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hp6 : 0 < t ^ 6 := pow_pos ht_pos 6
  have pow_le6 : ∀ k ≤ 6, t ^ k ≤ t ^ 6 := fun k hk => pow_le_pow_right₀ ht_ge1 hk
  have t6 : a₆ * t ^ 6 ≤ |a₆| * t ^ 6 := mul_le_mul_of_nonneg_right (le_abs_self a₆) hp6.le
  have t5 : a₅ * t ^ 5 ≤ |a₅| * t ^ 6 :=
    (mul_le_mul_of_nonneg_right (le_abs_self a₅) (pow_nonneg ht_pos.le 5)).trans
      (mul_le_mul_of_nonneg_left (pow_le6 5 (by omega)) (abs_nonneg a₅))
  have t4 : a₄ * t ^ 4 ≤ |a₄| * t ^ 6 :=
    (mul_le_mul_of_nonneg_right (le_abs_self a₄) (pow_nonneg ht_pos.le 4)).trans
      (mul_le_mul_of_nonneg_left (pow_le6 4 (by omega)) (abs_nonneg a₄))
  have t3 : a₃ * t ^ 3 ≤ |a₃| * t ^ 6 :=
    (mul_le_mul_of_nonneg_right (le_abs_self a₃) (pow_nonneg ht_pos.le 3)).trans
      (mul_le_mul_of_nonneg_left (pow_le6 3 (by omega)) (abs_nonneg a₃))
  have t2 : a₂ * t ^ 2 ≤ |a₂| * t ^ 6 :=
    (mul_le_mul_of_nonneg_right (le_abs_self a₂) (pow_nonneg ht_pos.le 2)).trans
      (mul_le_mul_of_nonneg_left (pow_le6 2 (by omega)) (abs_nonneg a₂))
  have t1 : a₁ * t ≤ |a₁| * t ^ 6 := by
    have h16 : t ≤ t ^ 6 := by simpa using pow_le6 1 (by omega)
    exact (mul_le_mul_of_nonneg_right (le_abs_self a₁) ht_pos.le).trans
      (mul_le_mul_of_nonneg_left h16 (abs_nonneg a₁))
  have t0 : a₀ ≤ |a₀| * t ^ 6 := by
    have h1 : (1 : ℝ) ≤ t ^ 6 := by simpa using pow_le6 0 (by omega)
    calc a₀ ≤ |a₀| * 1 := by rw [mul_one]; exact le_abs_self a₀
      _ ≤ |a₀| * t ^ 6 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a₀)
  have hlow_sum : a₆ * t ^ 6 + a₅ * t ^ 5 + a₄ * t ^ 4 + a₃ * t ^ 3 +
      a₂ * t ^ 2 + a₁ * t + a₀ ≤ B * t ^ 6 := by
    have hring : B * t ^ 6 =
        |a₆| * t ^ 6 + |a₅| * t ^ 6 + |a₄| * t ^ 6 + |a₃| * t ^ 6 +
        |a₂| * t ^ 6 + |a₁| * t ^ 6 + |a₀| * t ^ 6 := by
      rw [hB_def]; ring
    rw [hring]
    linarith only [t6, t5, t4, t3, t2, t1, t0]
  have ha7t : a₇ * t + B < 0 := by
    have ht_eq : a₇ * t = a₇ - B - 1 := by
      rw [ht_def]
      have ha7_ne : a₇ ≠ 0 := ha7_neg.ne
      field_simp [ha7_ne]
      ring
    linarith only [ht_eq, ha7_neg]
  have hpoly_neg : a₇ * t ^ 7 + a₆ * t ^ 6 + a₅ * t ^ 5 + a₄ * t ^ 4 +
      a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀ < 0 := by
    have htop : a₇ * t ^ 7 + B * t ^ 6 = (a₇ * t + B) * t ^ 6 := by ring
    have hneg_prod : (a₇ * t + B) * t ^ 6 < 0 := mul_neg_of_neg_of_pos ha7t hp6
    linarith only [hlow_sum, htop, hneg_prod]
  have hval := h t ht_pos
  linarith only [hpoly_neg, hval]

theorem case66_newton_polytope_core
    {p q r c₂ : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hc₂ : 0 < c₂)
    (hpqr : p + q = r + 1)
    (hglobal : ∀ u v : ℝ, 0 < u → 0 < v →
      0 ≤ (klPhi u + c₂ * klPhi v) - (klPhi v + c₂ * klPhi ((p + q * v) / (r + u)))) :
    q < r ∧ r / (r - q) ≤ c₂ ∧ c₂ ≤ p ∧ q ≤ (r - q) ^ 2 := by
  let P : ℝ → ℝ → ℝ := fun u v =>
    v * (r + u) * (p + q * v) * (u - 1) ^ 2 +
      (c₂ - 1) * u * (r + u) * (p + q * v) * (v - 1) ^ 2 -
      c₂ * u * v * (q * (v - 1) - (u - 1)) ^ 2
  have hP_nn : ∀ u v : ℝ, 0 < u → 0 < v → 0 ≤ P u v := by
    intro u v hu hv
    have hg := hglobal u v hu hv
    have hru_pos : 0 < r + u := add_pos hr hu
    have hpqv_pos : 0 < p + q * v := add_pos hp (mul_pos hq hv)
    have hw : 0 < (p + q * v) / (r + u) := div_pos hpqv_pos hru_pos
    have hmul := mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hu.le hv.le) hru_pos.le) hpqv_pos.le) hg
    have hw_sub : (p + q * v) / (r + u) - 1 = (q * (v - 1) - (u - 1)) / (r + u) := by
      rw [div_sub_one hru_pos.ne']
      congr 1
      linear_combination hpqr
    have hid : u * v * (r + u) * (p + q * v) *
        ((klPhi u + c₂ * klPhi v) - (klPhi v + c₂ * klPhi ((p + q * v) / (r + u)))) = P u v := by
      rw [klPhi_eq_sq_div hu, klPhi_eq_sq_div hv, klPhi_eq_sq_div hw, hw_sub]
      dsimp [P]
      field_simp [hu.ne', hv.ne', hru_pos.ne', hpqv_pos.ne']
      ring
    rwa [hid] at hmul
  -- Ray 1: `u = t⁻¹, v = t²` (`t > 0`), multiplied by `t² > 0` -> degree 7 with leading coeff `(c₂ - 1) r q - c₂ q²`
  have hray1 : 0 ≤ (c₂ - 1) * r * q - c₂ * q ^ 2 := by
    apply lead_coeff_deg7_nonneg
      (a₆ := r * q + (c₂ - 1) * q)
      (a₅ := (c₂ - 1) * r * p - 2 * c₂ * r * q + q - 2 * c₂ * q + 2 * c₂ * q ^ 2)
      (a₄ := r * p + r * q + (c₂ - 1) * p)
      (a₃ := -2 * c₂ * r * p + (c₂ - 1) * r * q + p + q + 2 * c₂ * q - c₂ * q ^ 2 - c₂)
      (a₂ := r * p - 2 * c₂ * p - q - c₂ * q + 2 * c₂)
      (a₁ := (c₂ - 1) * r * p + p - c₂)
      (a₀ := (c₂ - 1) * p)
    intro t ht
    have hnn := mul_nonneg (sq_nonneg t) (hP_nn t⁻¹ (t ^ 2) (inv_pos.mpr ht) (sq_pos_of_pos ht))
    have heq : t ^ 2 * P t⁻¹ (t ^ 2) =
        ((c₂ - 1) * r * q - c₂ * q ^ 2) * t ^ 7 +
        (r * q + (c₂ - 1) * q) * t ^ 6 +
        ((c₂ - 1) * r * p - 2 * c₂ * r * q + q - 2 * c₂ * q + 2 * c₂ * q ^ 2) * t ^ 5 +
        (r * p + r * q + (c₂ - 1) * p) * t ^ 4 +
        (-2 * c₂ * r * p + (c₂ - 1) * r * q + p + q + 2 * c₂ * q - c₂ * q ^ 2 - c₂) * t ^ 3 +
        (r * p - 2 * c₂ * p - q - c₂ * q + 2 * c₂) * t ^ 2 +
        ((c₂ - 1) * r * p + p - c₂) * t +
        ((c₂ - 1) * p) := by
      dsimp [P]; field_simp [ht.ne']; ring
    rwa [heq] at hnn
  -- Ray 2: `u = t², v = t⁻¹` (`t > 0`), multiplied by `t² > 0` -> degree 7 with leading coeff `p - c₂`
  have hray2 : 0 ≤ p - c₂ := by
    apply lead_coeff_deg7_nonneg
      (a₆ := (c₂ - 1) * p + q)
      (a₅ := r * p - 2 * c₂ * p - q - c₂ * q + 2 * c₂)
      (a₄ := (c₂ - 1) * r * p + r * q + (c₂ - 1) * p)
      (a₃ := -2 * c₂ * r * p + (c₂ - 1) * r * q + p - q + 3 * c₂ * q - c₂ * q ^ 2 - c₂)
      (a₂ := (c₂ - 1) * r * p - 2 * c₂ * r * q + q - 2 * c₂ * q + 2 * c₂ * q ^ 2)
      (a₁ := r * p + (c₂ - 1) * r * q - c₂ * q ^ 2)
      (a₀ := r * q)
    intro t ht
    have hnn := mul_nonneg (sq_nonneg t) (hP_nn (t ^ 2) t⁻¹ (sq_pos_of_pos ht) (inv_pos.mpr ht))
    have heq : t ^ 2 * P (t ^ 2) t⁻¹ =
        (p - c₂) * t ^ 7 +
        ((c₂ - 1) * p + q) * t ^ 6 +
        (r * p - 2 * c₂ * p - q - c₂ * q + 2 * c₂) * t ^ 5 +
        ((c₂ - 1) * r * p + r * q + (c₂ - 1) * p) * t ^ 4 +
        (-2 * c₂ * r * p + (c₂ - 1) * r * q + p - q + 3 * c₂ * q - c₂ * q ^ 2 - c₂) * t ^ 3 +
        ((c₂ - 1) * r * p - 2 * c₂ * r * q + q - 2 * c₂ * q + 2 * c₂ * q ^ 2) * t ^ 2 +
        (r * p + (c₂ - 1) * r * q - c₂ * q ^ 2) * t +
        (r * q) := by
      dsimp [P]; field_simp [ht.ne']; ring
    rwa [heq] at hnn
  have hdiv_q : r ≤ c₂ * (r - q) := by
    have h1 : 0 ≤ q * (c₂ * (r - q) - r) := by
      have hid : q * (c₂ * (r - q) - r) = (c₂ - 1) * r * q - c₂ * q ^ 2 := by ring
      linarith
    have h2 := nonneg_of_mul_nonneg_right h1 hq
    linarith
  have hqr : q < r := by
    by_contra hle
    have : c₂ * (r - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₂.le (by linarith)
    linarith
  have hc₂_lo : r / (r - q) ≤ c₂ := (div_le_iff₀ (by linarith)).mpr hdiv_q
  have hc₂_hi : c₂ ≤ p := by linarith
  have hcone : q ≤ (r - q) ^ 2 := by
    have hle_p : r ≤ p * (r - q) := le_trans hdiv_q (mul_le_mul_of_nonneg_right hc₂_hi (by linarith))
    have hp_eq : p = r - q + 1 := by linear_combination hpqr
    rw [hp_eq] at hle_p
    nlinarith
  exact ⟨hqr, hc₂_lo, hc₂_hi, hcone⟩

/-- **Newton-Polytope Extremal-Ray Necessary Condition on Equation #66:**
For any `a, b, A > 0` with normalized parameters `p = a / x̄²`, `q = b / x̄`, `r = A / x̄`, if
`c₂ > 0` makes `V(u, v) = φ(u) + c₂ φ(v)` nonincreasing globally on `(0, ∞)²`, then
`q < r`, `r / (r - q) ≤ c₂`, `c₂ ≤ p`, and `(r - q)² ≥ q`. -/
theorem case66_newton_polytope_necessary
    {a b A c₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hc₂ : 0 < c₂) :
    let xbar := case66Eq a b A
    let p := a / xbar ^ 2
    let q := b / xbar
    let r := A / xbar
    (∀ u v : ℝ, 0 < u → 0 < v →
      let w := (p + q * v) / (r + u)
      0 ≤ (klPhi u + c₂ * klPhi v) - (klPhi v + c₂ * klPhi w)) →
    q < r ∧ r / (r - q) ≤ c₂ ∧ c₂ ≤ p ∧ q ≤ (r - q) ^ 2 := by
  intro xbar p q r hglobal
  have hx : 0 < xbar := case66Eq_pos ha b A
  have hp : 0 < p := div_pos ha (sq_pos_of_pos hx)
  have hq : 0 < q := div_pos hb hx
  have hr : 0 < r := div_pos hA hx
  have hquad := case66Eq_quad ha b A
  have hpqr : p + q = r + 1 := by
    dsimp [p, q, r]
    field_simp [hx.ne']
    linear_combination -hquad
  exact case66_newton_polytope_core hp hq hr hc₂ hpqr hglobal

/-! ## 3. Exact Log-Canonical Volume Determinants (`#66` on `ℝ²` and `#67` on `ℝ³`) -/

/-- Exact Fréchet derivative and Jacobian determinant `det (D T_log(u)) = +e^{u_0} / (A + e^{u_0})`
of Equation #66 in logarithmic coordinates on `ℝ²`. -/
theorem case66_log_jacobian_det {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A)
    (u : Fin 2 → ℝ) :
    let T66_log : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y =>
      ![y 1, Real.log ((a + b * Real.exp (y 1)) / (A + Real.exp (y 0)))]
    let d := Real.exp (u 0) / (A + Real.exp (u 0))
    DifferentiableAt ℝ T66_log u ∧
    LinearMap.det ((fderiv ℝ T66_log u).toLinearMap) = d ∧
    |LinearMap.det ((fderiv ℝ T66_log u).toLinearMap)| = d ∧
    0 < d ∧ d < 1 := by
  intro T66_log d
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hz0 : 0 < Real.exp (u 0) := Real.exp_pos (u 0)
  have hz1 : 0 < Real.exp (u 1) := Real.exp_pos (u 1)
  have hNum : 0 < a + b * Real.exp (u 1) := by positivity
  have hDen : 0 < A + Real.exp (u 0) := by positivity
  have hd_exp0 : HasFDerivAt (fun y : Fin 2 → ℝ => Real.exp (y 0)) (Real.exp (u 0) • p0) u := by
    have h1 : HasFDerivAt p0 p0 u := p0.hasFDerivAt
    have h2 : HasDerivAt Real.exp (Real.exp (p0 u)) (p0 u) := Real.hasDerivAt_exp (u 0)
    exact h2.comp_hasFDerivAt u h1
  have hd_exp1 : HasFDerivAt (fun y : Fin 2 → ℝ => Real.exp (y 1)) (Real.exp (u 1) • p1) u := by
    have h1 : HasFDerivAt p1 p1 u := p1.hasFDerivAt
    have h2 : HasDerivAt Real.exp (Real.exp (p1 u)) (p1 u) := Real.hasDerivAt_exp (u 1)
    exact h2.comp_hasFDerivAt u h1
  have hdN := ((hasFDerivAt_const a u).add (hd_exp1.const_mul b)).log hNum.ne'
  have hdD := ((hasFDerivAt_const A u).add hd_exp0).log hDen.ne'
  have hEq1 : (fun y => T66_log y 1) =
      fun y : Fin 2 → ℝ => Real.log (a + b * Real.exp (y 1)) - Real.log (A + Real.exp (y 0)) := by
    ext y
    have hy0 := Real.exp_pos (y 0); have hy1 := Real.exp_pos (y 1)
    dsimp [T66_log]
    exact Real.log_div (by positivity) (by positivity)
  let r1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (-(Real.exp (u 0) / (A + Real.exp (u 0)))) • p0 +
      (b * Real.exp (u 1) / (a + b * Real.exp (u 1))) • p1
  have hrow1 : HasFDerivAt (fun y => T66_log y 1) r1 u := by
    rw [hEq1]
    refine (hdN.sub hdD).congr_fderiv ?_
    ext h
    simp [r1, p0, p1, smul_eq_mul, div_eq_inv_mul]
    ring
  have hrow0 : HasFDerivAt (fun y => T66_log y 0) p1 u := p1.hasFDerivAt
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![p1, r1]
  have hT : HasFDerivAt T66_log L u := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hrow0
    · exact hrow1
  have hdet : LinearMap.det L.toLinearMap = d := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
    let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) L.toLinearMap
    change M.det = d
    rw [Matrix.det_fin_two]
    have m00 : M 0 0 = 0 := by simp [M, L, p1]
    have m01 : M 0 1 = 1 := by simp [M, L, p1]
    have m10 : M 1 0 = -d := by simp [M, L, r1, p0, p1, d]
    rw [m00, m01, m10]
    ring
  have hd_pos : 0 < d := div_pos hz0 hDen
  have hd_lt1 : d < 1 := (div_lt_one hDen).mpr (by linarith)
  rw [hT.fderiv]
  exact ⟨hT.differentiableAt, hdet, by rw [hdet, abs_of_pos hd_pos], hd_pos, hd_lt1⟩

/-- Exact Fréchet derivative and Jacobian determinant `det (D T_log(u)) = -e^{u_0} / (A + e^{u_0})`
of Equation #67 in logarithmic coordinates on `ℝ³`, with `|det (D T_log(u))| = e^{u_0} / (A + e^{u_0}) ∈ (0, 1)`. -/
theorem case67_log_jacobian_det {p A : ℝ} (hp : 0 < p) (hA : 0 < A)
    (u : Fin 3 → ℝ) :
    let T67_log : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y =>
      ![y 1, y 2, Real.log ((p + Real.exp (y 2)) / (A + Real.exp (y 0)))]
    let d := Real.exp (u 0) / (A + Real.exp (u 0))
    DifferentiableAt ℝ T67_log u ∧
    LinearMap.det ((fderiv ℝ T67_log u).toLinearMap) = -d ∧
    |LinearMap.det ((fderiv ℝ T67_log u).toLinearMap)| = d ∧
    0 < d ∧ d < 1 := by
  intro T67_log d
  have hz0 : 0 < Real.exp (u 0) := Real.exp_pos (u 0)
  have hDen : 0 < A + Real.exp (u 0) := by positivity
  have hEq : T67_log = fun y : Fin 3 → ℝ =>
      fun i => Real.log (((case67StateMap p A)^[1] (fun k => Real.exp (y k))) i) := by
    ext y i
    fin_cases i <;> simp [T67_log, case67StateMap, Real.log_exp]
  have hiter := hasFDerivAt_case67_log_iterate hp hA 1 u
  let J := case67LogJacMat p A 1 (fun k => Real.exp (u k))
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i => rowCLM (J i)
  have hT : HasFDerivAt T67_log L u := by
    rw [hEq]
    exact hasFDerivAt_pi.mpr hiter
  have hdet : LinearMap.det L.toLinearMap = -d := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
    let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) L.toLinearMap
    change M.det = -d
    have hM_entry : ∀ i j : Fin 3, M i j = J i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [M, L, Fin.sum_univ_three]
    rw [Matrix.det_fin_three]
    simp only [hM_entry]
    dsimp [J, case67LogJacMat, case67LogJacRow, d]
    ring
  have hd_pos : 0 < d := div_pos hz0 hDen
  have hd_lt1 : d < 1 := (div_lt_one hDen).mpr (by linarith)
  rw [hT.fderiv]
  exact ⟨hT.differentiableAt, hdet, by rw [hdet, abs_neg, abs_of_pos hd_pos], hd_pos, hd_lt1⟩

end Case67GlobalStability
