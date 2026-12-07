/-
# Analytic Negative-Schwarzian and Three-Piece Quadratic GAS Criteria & `A ≥ 1` Completion

Applying monotone and mixed contracting-interval envelopes (cf. Y. S. Huang and P. M. Knopf,
*J. Difference Equ. Appl.* **17** (2011), no. 1, 85–102, Theorems 1 & 3, pp. 86–90, and
D. Singer, *SIAM J. Appl. Math.* **35** (1978), 260–267) to the two-step numerator-substituted
representation of Equation #67,
`x_{n+5} = p / (A + x_{n+2}) + p / ((A + x_{n+2})(A + x_{n+1})) + (p + x_{n+2}) / ((A + x_{n+2})(A + x_{n+1})(A + x_n))`,
this module establishes:
1. **Single-Map Negative-Schwarzian GAS Criterion (`0 < A ≤ 1`, and in fact all `A > 0`):**
   - Exact sum-of-squares Schwarzian identity
     `2 u² Q(u)² Sφ(u) = -12 [((p + 1) u + 2 (p - A))² + p (A - p) u² + 2 (p - A)²] < 0` on `[A, ∞)`;
   - Strict convexity of `|φ'|^{-1/2}` on `[A, ∞)` (`and |ψ'|^{-1/2}` on `[0, ∞)`) and Singer's 1D
     negative-Schwarzian uniqueness of period-2 points via Mathlib calculus;
   - Unconditional global attractivity and Lyapunov stability whenever `p ≥ A / (A² + A + 1)` and
     `p u_*² + 2 (p + 1) u_* + 3 (p - A) ≤ u_*⁴` (`u_* = A + x̄`).
2. **Three-Piece Quadratic GAS Criterion (`0 < p ≤ A`):**
   - Exact factorization `(v - u)(A u v - (p + 1)) = 0` and reduction to `c₂ u² + c₁ u + c₀ = 0`,
     proving global attractivity and Lyapunov stability whenever
     `c₁² - 4 c₂ c₀ ≤ 0 ∨ -c₁ ≤ 2 c₂ A ∨ c₂ A² + c₁ A + c₀ ≤ 0` (and hence `< 0`).
3. **Full Classical GAS for all `A ≥ 1, p > 0`:** combining `A > 1` (`Basic.lean`) with `A = 1`
   covered seamlessly by `0 < p ≤ 1` (criterion 2) and `p > 1 ≥ 1/3` (criterion 1).
-/
import Case67GlobalStability.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv

noncomputable section

namespace Case67GlobalStability

open Filter Set
open scoped Topology

/-! ## 1. Substituted 3-Variable Map, Shifted Map `φ`, and Quadratic `Q` -/

/-- Two-step substituted 3-variable map `g(x, y, z)`. -/
def case67SubstMap (p A x y z : ℝ) : ℝ :=
  p / (A + z) + p / ((A + z) * (A + y)) + (p + z) / ((A + z) * (A + y) * (A + x))

/-- Diagonal 1D map `ψ(x) = g(x, x, x)` on `[0, ∞)`. -/
def case67Psi (p A x : ℝ) : ℝ :=
  (p * (A + x) ^ 2 + (p + 1) * (A + x) + (p - A)) / (A + x) ^ 3

/-- Shifted 1D map `φ(u) = A + ψ(u - A) = A + (p u² + (p + 1) u + (p - A)) / u³` on `[A, ∞)`. -/
def case67Phi (p A u : ℝ) : ℝ :=
  A + (p * u ^ 2 + (p + 1) * u + (p - A)) / u ^ 3

/-- Positive quadratic numerator `Q(u) = p u² + 2 (p + 1) u + 3 (p - A)` of `-u⁴ φ'(u)`. -/
def case67Q (p A u : ℝ) : ℝ :=
  p * u ^ 2 + 2 * (p + 1) * u + 3 * (p - A)

/-- Classical Schwarzian derivative `Sf(u) = f'''(u) / f'(u) - (3 / 2) (f''(u) / f'(u))²`. -/
def schwarzian (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv (deriv (deriv f)) u / deriv f u - (3 / 2 : ℝ) * (deriv (deriv f) u / deriv f u) ^ 2

theorem case67SubstMap_diag {p A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) :
    case67SubstMap p A x x x = case67Psi p A x := by
  unfold case67SubstMap case67Psi
  have hd : A + x ≠ 0 := by linarith
  field_simp [hd]
  ring

theorem case67Psi_eq_phi {p A x : ℝ} :
    case67Psi p A x = case67Phi p A (A + x) - A := by
  unfold case67Psi case67Phi
  ring

theorem case67Phi_fixed {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    case67Phi p A (A + case67Eq p A) = A + case67Eq p A := by
  set xbar := case67Eq p A
  have hx : 0 < xbar := case67Eq_pos hp A
  have hu : A + xbar ≠ 0 := by linarith
  have hq : xbar ^ 2 + (A - 1) * xbar - p = 0 := case67Eq_quad hp A
  unfold case67Phi
  suffices hfrac : (p * (A + xbar) ^ 2 + (p + 1) * (A + xbar) + (p - A)) / (A + xbar) ^ 3 = xbar by
    rw [hfrac]
  rw [div_eq_iff (pow_ne_zero 3 hu)]
  linear_combination -((A + xbar) ^ 2 + (A + xbar) + 1) * hq

theorem case67Psi_fixed {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    case67Psi p A (case67Eq p A) = case67Eq p A := by
  rw [case67Psi_eq_phi, case67Phi_fixed hp hA]
  ring

theorem case67Phi_gt_A {p A u : ℝ} (hp : 0 < p) (hA : 0 < A)
    (hp_lo : A / (A ^ 2 + A + 1) ≤ p) (hu : A ≤ u) :
    A < case67Phi p A u := by
  have hu_pos : 0 < u := lt_of_lt_of_le hA hu
  have hden : 0 < A ^ 2 + A + 1 := by positivity
  have hpA : A ≤ p * (A ^ 2 + A + 1) := (div_le_iff₀ hden).mp hp_lo
  have hsq : A ^ 2 ≤ u ^ 2 := by nlinarith
  have hm1 : p * A ^ 2 ≤ p * u ^ 2 := mul_le_mul_of_nonneg_left hsq hp.le
  have hm2 : (p + 1) * A ≤ (p + 1) * u := mul_le_mul_of_nonneg_left hu (by linarith)
  have hnum : 0 < p * u ^ 2 + (p + 1) * u + (p - A) := by linarith
  unfold case67Phi
  linarith [div_pos hnum (pow_pos hu_pos 3)]

theorem case67Q_pos {p A u : ℝ} (hp : 0 < p) (hA : 0 < A)
    (hp_lo : A / (A ^ 2 + A + 1) ≤ p) (hu : A ≤ u) :
    0 < case67Q p A u := by
  have hden : 0 < A ^ 2 + A + 1 := by positivity
  have hpA : A ≤ p * (A ^ 2 + A + 1) := (div_le_iff₀ hden).mp hp_lo
  have hsq : A ^ 2 ≤ u ^ 2 := by nlinarith
  have hm1 : p * A ^ 2 ≤ p * u ^ 2 := mul_le_mul_of_nonneg_left hsq hp.le
  have hm2 : 2 * (p + 1) * A ≤ 2 * (p + 1) * u := mul_le_mul_of_nonneg_left hu (by linarith)
  have hextra : 0 < p * (A + 2) := mul_pos hp (by linarith)
  unfold case67Q
  linarith

/-! ## 2. Exact Derivatives, Sum-of-Squares Schwarzian Identity, & Convexity of `|ψ'|^{-1/2}` -/

/-- Exact sum-of-squares Schwarzian bracket
`B(u) := ((p + 1) u + 2 (p - A))² + p (A - p) u² + 2 (p - A)²`
`= ((2 + A) p + 1) u² + 4 (p + 1)(p - A) u + 6 (p - A)² > 0` for all `p, A, u > 0`. -/
def case67SchwarzBracket (p A u : ℝ) : ℝ :=
  ((p + 1) * u + 2 * (p - A)) ^ 2 + p * (A - p) * u ^ 2 + 2 * (p - A) ^ 2

theorem case67SchwarzBracket_pos {p A u : ℝ}
    (hp : 0 < p) (hA0 : 0 < A) (hu : 0 < u) :
    0 < case67SchwarzBracket p A u := by
  unfold case67SchwarzBracket
  rcases le_or_gt p A with hpA | hAp
  · -- `p ≤ A`: sum of nonnegative squares, with either `p = A` (`((p+1)u)² > 0`) or `p < A` (`2(p-A)² > 0`)!
    have h2 : 0 ≤ p * (A - p) * u ^ 2 :=
      mul_nonneg (mul_nonneg hp.le (by linarith)) (sq_nonneg u)
    rcases eq_or_lt_of_le hpA with rfl | hlt
    · have h1 : 0 < ((p + 1) * u + 2 * (p - p)) ^ 2 := sq_pos_of_pos (by positivity)
      linarith
    · have h1 : 0 ≤ ((p + 1) * u + 2 * (p - A)) ^ 2 := sq_nonneg _
      have h3 : 0 < 2 * (p - A) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))
      linarith
  · -- `p > A`: expand to `((2 + A) p + 1) u² + 4 (p + 1)(p - A) u + 6 (p - A)² > 0`!
    have hid : ((p + 1) * u + 2 * (p - A)) ^ 2 + p * (A - p) * u ^ 2 + 2 * (p - A) ^ 2 =
        ((2 + A) * p + 1) * u ^ 2 + 4 * (p + 1) * (p - A) * u + 6 * (p - A) ^ 2 := by ring
    rw [hid]
    have t1 : 0 < ((2 + A) * p + 1) * u ^ 2 := mul_pos (by positivity) (sq_pos_of_pos hu)
    have t2 : 0 < 4 * (p + 1) * (p - A) * u :=
      mul_pos (mul_pos (by linarith) (by linarith)) hu
    have t3 : 0 ≤ 6 * (p - A) ^ 2 := by positivity
    linarith

theorem hasDerivAt_case67Phi_one {p A u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (case67Phi p A) (-case67Q p A u / u ^ 4) u := by
  have heq : case67Phi p A =ᶠ[𝓝 u]
      fun t => A + p * t⁻¹ + (p + 1) * (t ^ 2)⁻¹ + (p - A) * (t ^ 3)⁻¹ := by
    refine Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hu) fun t ht => ?_
    change t ≠ 0 at ht
    unfold case67Phi
    field_simp [ht]
    ring
  have d1 : HasDerivAt (fun t : ℝ => p * t⁻¹) (p * (-(u ^ 2)⁻¹)) u :=
    (hasDerivAt_inv hu).const_mul p
  have d2 : HasDerivAt (fun t : ℝ => (p + 1) * (t ^ 2)⁻¹)
      ((p + 1) * (-(2 * u ^ (2 - 1) * 1) / (u ^ 2) ^ 2)) u :=
    (((hasDerivAt_id u).pow 2).inv (pow_ne_zero 2 hu)).const_mul (p + 1)
  have d3 : HasDerivAt (fun t : ℝ => (p - A) * (t ^ 3)⁻¹)
      ((p - A) * (-(3 * u ^ (3 - 1) * 1) / (u ^ 3) ^ 2)) u :=
    (((hasDerivAt_id u).pow 3).inv (pow_ne_zero 3 hu)).const_mul (p - A)
  have dsum := (((hasDerivAt_const u A).add d1).add d2).add d3
  refine (dsum.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold case67Q
  field_simp [hu]
  ring

theorem deriv_case67Phi_eq_on_ne_zero (p A : ℝ) {u : ℝ} (hu : u ≠ 0) :
    deriv (case67Phi p A) u = -case67Q p A u / u ^ 4 :=
  (hasDerivAt_case67Phi_one hu).deriv

theorem hasDerivAt_case67Phi_two {p A u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (deriv (case67Phi p A))
      ((2 * p * u ^ 2 + 6 * (p + 1) * u + 12 * (p - A)) / u ^ 5) u := by
  have heq : deriv (case67Phi p A) =ᶠ[𝓝 u]
      fun t => -(p * (t ^ 2)⁻¹ + 2 * (p + 1) * (t ^ 3)⁻¹ + 3 * (p - A) * (t ^ 4)⁻¹) := by
    refine Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hu) fun t ht => ?_
    change t ≠ 0 at ht
    rw [deriv_case67Phi_eq_on_ne_zero p A ht]
    unfold case67Q
    field_simp [ht]
  have d1 : HasDerivAt (fun t : ℝ => p * (t ^ 2)⁻¹)
      (p * (-(2 * u ^ (2 - 1) * 1) / (u ^ 2) ^ 2)) u :=
    (((hasDerivAt_id u).pow 2).inv (pow_ne_zero 2 hu)).const_mul p
  have d2 : HasDerivAt (fun t : ℝ => 2 * (p + 1) * (t ^ 3)⁻¹)
      (2 * (p + 1) * (-(3 * u ^ (3 - 1) * 1) / (u ^ 3) ^ 2)) u :=
    (((hasDerivAt_id u).pow 3).inv (pow_ne_zero 3 hu)).const_mul (2 * (p + 1))
  have d3 : HasDerivAt (fun t : ℝ => 3 * (p - A) * (t ^ 4)⁻¹)
      (3 * (p - A) * (-(4 * u ^ (4 - 1) * 1) / (u ^ 4) ^ 2)) u :=
    (((hasDerivAt_id u).pow 4).inv (pow_ne_zero 4 hu)).const_mul (3 * (p - A))
  have dneg := ((d1.add d2).add d3).neg
  refine (dneg.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hu]
  ring

theorem hasDerivAt_case67Phi_three {p A u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (deriv (deriv (case67Phi p A)))
      (-(6 * p * u ^ 2 + 24 * (p + 1) * u + 60 * (p - A)) / u ^ 6) u := by
  have heq : deriv (deriv (case67Phi p A)) =ᶠ[𝓝 u]
      fun t => 2 * p * (t ^ 3)⁻¹ + 6 * (p + 1) * (t ^ 4)⁻¹ + 12 * (p - A) * (t ^ 5)⁻¹ := by
    refine Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hu) fun t ht => ?_
    change t ≠ 0 at ht
    rw [(hasDerivAt_case67Phi_two ht).deriv]
    field_simp [ht]
  have d1 : HasDerivAt (fun t : ℝ => 2 * p * (t ^ 3)⁻¹)
      (2 * p * (-(3 * u ^ (3 - 1) * 1) / (u ^ 3) ^ 2)) u :=
    (((hasDerivAt_id u).pow 3).inv (pow_ne_zero 3 hu)).const_mul (2 * p)
  have d2 : HasDerivAt (fun t : ℝ => 6 * (p + 1) * (t ^ 4)⁻¹)
      (6 * (p + 1) * (-(4 * u ^ (4 - 1) * 1) / (u ^ 4) ^ 2)) u :=
    (((hasDerivAt_id u).pow 4).inv (pow_ne_zero 4 hu)).const_mul (6 * (p + 1))
  have d3 : HasDerivAt (fun t : ℝ => 12 * (p - A) * (t ^ 5)⁻¹)
      (12 * (p - A) * (-(5 * u ^ (5 - 1) * 1) / (u ^ 5) ^ 2)) u :=
    (((hasDerivAt_id u).pow 5).inv (pow_ne_zero 5 hu)).const_mul (12 * (p - A))
  have dsum := (d1.add d2).add d3
  refine (dsum.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hu]
  ring

/-- **Exact Sum-of-Squares Schwarzian Identity:**
`2 u² Q(u)² Sφ(u) = -12 [((p + 1) u + 2 (p - A))² + p (A - p) u² + 2 (p - A)²] < 0` on `[A, ∞)`. -/
theorem case67_schwarzian_identity {p A u : ℝ} (hu : 0 < u) (hQ : case67Q p A u ≠ 0) :
    2 * u ^ 2 * (case67Q p A u) ^ 2 * schwarzian (case67Phi p A) u =
      -12 * case67SchwarzBracket p A u := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hd1 := (hasDerivAt_case67Phi_one (p := p) (A := A) hu_ne).deriv
  have hd2 := (hasDerivAt_case67Phi_two (p := p) (A := A) hu_ne).deriv
  have hd3 := (hasDerivAt_case67Phi_three (p := p) (A := A) hu_ne).deriv
  unfold schwarzian case67SchwarzBracket
  rw [hd1, hd2, hd3]
  have hd1_ne : -case67Q p A u / u ^ 4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hQ) (pow_ne_zero 4 hu_ne)
  field_simp [hu_ne, hQ, hd1_ne]
  unfold case67Q
  ring

theorem case67_schwarzian_neg {p A u : ℝ}
    (hp : 0 < p) (hA0 : 0 < A)
    (hp_lo : A / (A ^ 2 + A + 1) ≤ p) (hu : A ≤ u) :
    schwarzian (case67Phi p A) u < 0 := by
  have hu_pos : 0 < u := lt_of_lt_of_le hA0 hu
  have hQ_pos : 0 < case67Q p A u := case67Q_pos hp hA0 hp_lo hu
  have hid := case67_schwarzian_identity hu_pos hQ_pos.ne'
  have hbr := case67SchwarzBracket_pos hp hA0 hu_pos
  have hcoef : 0 < 2 * u ^ 2 * (case67Q p A u) ^ 2 := by positivity
  have hprod_neg : 2 * u ^ 2 * (case67Q p A u) ^ 2 * schwarzian (case67Phi p A) u < 0 := by
    rw [hid]; linarith
  exact neg_of_mul_neg_right hprod_neg hcoef.le

/-! ## 3. Singer's Negative-Schwarzian Period-2 Uniqueness via Convexity of `|φ'|^{-1/2}` -/

section SingerConvexity

/-- Singer gauge `h(u) = (-φ'(u))^{-1/2} = u² / √(Q(u))` on `[A, ∞)`. -/
def case67SingerH (p A u : ℝ) : ℝ :=
  u ^ 2 / Real.sqrt (case67Q p A u)

theorem case67SingerH_eq_rpow {p A u : ℝ}
    (hp : 0 < p) (hA0 : 0 < A) (hp_lo : A / (A ^ 2 + A + 1) ≤ p) (hu : A ≤ u) :
    case67SingerH p A u = |deriv (case67Phi p A) u| ^ (-(1 / 2 : ℝ)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le hA0 hu
  have hQ_pos : 0 < case67Q p A u := case67Q_pos hp hA0 hp_lo hu
  rw [(hasDerivAt_case67Phi_one hu_pos.ne').deriv]
  have hneg : -case67Q p A u / u ^ 4 < 0 := div_neg_of_neg_of_pos (by linarith) (pow_pos hu_pos 4)
  rw [abs_of_neg hneg, neg_div, neg_neg, Real.div_rpow hQ_pos.le (pow_nonneg hu_pos.le 4),
    Real.rpow_neg hQ_pos.le, ← Real.sqrt_eq_rpow]
  have hu4 : (u ^ 4) ^ (-(1 / 2 : ℝ)) = (u ^ 2)⁻¹ := by
    have h4 : u ^ 4 = u ^ ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul hu_pos.le]
    have hmul : ((4 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -2 := by norm_num
    rw [hmul, Real.rpow_neg hu_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hu4, div_inv_eq_mul, mul_comm]
  unfold case67SingerH
  rw [div_eq_mul_inv]

theorem hasDerivAt_case67Q (p A u : ℝ) :
    HasDerivAt (case67Q p A) (2 * p * u + 2 * (p + 1)) u := by
  unfold case67Q
  have d1 : HasDerivAt (fun t : ℝ => p * t ^ 2) (p * (2 * u ^ (2 - 1) * 1)) u :=
    ((hasDerivAt_id u).pow 2).const_mul p
  have d2 : HasDerivAt (fun t : ℝ => 2 * (p + 1) * t) (2 * (p + 1) * 1) u :=
    (hasDerivAt_id u).const_mul (2 * (p + 1))
  refine ((d1.add d2).add (hasDerivAt_const u (3 * (p - A)))).congr_deriv ?_
  ring

theorem hasDerivAt_case67SingerH_one {p A u : ℝ} (hQ_pos : 0 < case67Q p A u) :
    HasDerivAt (case67SingerH p A)
      ((4 * u * case67Q p A u - u ^ 2 * (2 * p * u + 2 * (p + 1))) /
        (2 * case67Q p A u * Real.sqrt (case67Q p A u))) u := by
  unfold case67SingerH
  have hsQ_pos : 0 < Real.sqrt (case67Q p A u) := Real.sqrt_pos.mpr hQ_pos
  have hsQ_sq : (Real.sqrt (case67Q p A u)) ^ 2 = case67Q p A u := Real.sq_sqrt hQ_pos.le
  have hd_u2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u ^ (2 - 1) * 1) u := (hasDerivAt_id u).pow 2
  have hd_sQ : HasDerivAt (fun t => Real.sqrt (case67Q p A t))
      ((2 * p * u + 2 * (p + 1)) / (2 * Real.sqrt (case67Q p A u))) u :=
    (hasDerivAt_case67Q p A u).sqrt hQ_pos.ne'
  refine (hd_u2.div hd_sQ hsQ_pos.ne').congr_deriv ?_
  have hQ_ne : case67Q p A u ≠ 0 := hQ_pos.ne'
  have hsQ_ne : Real.sqrt (case67Q p A u) ≠ 0 := hsQ_pos.ne'
  field_simp [hQ_ne, hsQ_ne]
  rw [hsQ_sq]
  ring

theorem hasDerivAt_case67SingerH_two {p A u : ℝ}
    (hp : 0 < p) (hA0 : 0 < A) (hp_lo : A / (A ^ 2 + A + 1) ≤ p) (hu : A ≤ u) :
    HasDerivAt (deriv (case67SingerH p A))
      (3 * case67SchwarzBracket p A u /
        ((case67Q p A u) ^ 2 * Real.sqrt (case67Q p A u))) u := by
  have hQ_u : 0 < case67Q p A u := case67Q_pos hp hA0 hp_lo hu
  have hOpenQ : IsOpen {t : ℝ | 0 < case67Q p A t} :=
    isOpen_lt continuous_const (by unfold case67Q; fun_prop)
  have heq : deriv (case67SingerH p A) =ᶠ[𝓝 u]
      fun t => (4 * t * case67Q p A t - t ^ 2 * (2 * p * t + 2 * (p + 1))) /
        (2 * case67Q p A t * Real.sqrt (case67Q p A t)) := by
    refine Filter.eventuallyEq_of_mem (hOpenQ.mem_nhds hQ_u) fun t ht => ?_
    exact (hasDerivAt_case67SingerH_one ht).deriv
  let N : ℝ → ℝ := fun t => 2 * p * t ^ 3 + 6 * (p + 1) * t ^ 2 + 12 * (p - A) * t
  let D : ℝ → ℝ := fun t => 2 * case67Q p A t * Real.sqrt (case67Q p A t)
  have heq' : deriv (case67SingerH p A) =ᶠ[𝓝 u] fun t => N t / D t := by
    refine heq.trans (Eventually.of_forall fun t => ?_)
    dsimp [N, D, case67Q]; congr 1; ring
  have hsQ_pos : 0 < Real.sqrt (case67Q p A u) := Real.sqrt_pos.mpr hQ_u
  have hsQ_sq : (Real.sqrt (case67Q p A u)) ^ 2 = case67Q p A u := Real.sq_sqrt hQ_u.le
  have hdN : HasDerivAt N (6 * p * u ^ 2 + 12 * (p + 1) * u + 12 * (p - A)) u := by
    dsimp [N]
    have d1 := ((hasDerivAt_id u).pow 3).const_mul (2 * p)
    have d2 := ((hasDerivAt_id u).pow 2).const_mul (6 * (p + 1))
    have d3 := (hasDerivAt_id u).const_mul (12 * (p - A))
    refine ((d1.add d2).add d3).congr_deriv ?_
    simp only [id_eq]; ring
  have hdQ := hasDerivAt_case67Q p A u
  have hd_sQ : HasDerivAt (fun t => Real.sqrt (case67Q p A t))
      ((2 * p * u + 2 * (p + 1)) / (2 * Real.sqrt (case67Q p A u))) u := hdQ.sqrt hQ_u.ne'
  have hdD : HasDerivAt D (3 * (2 * p * u + 2 * (p + 1)) * Real.sqrt (case67Q p A u)) u := by
    have hprod := (hdQ.const_mul 2).mul hd_sQ
    refine hprod.congr_deriv ?_
    have hsQ_ne : Real.sqrt (case67Q p A u) ≠ 0 := hsQ_pos.ne'
    field_simp [hsQ_ne]
    rw [hsQ_sq]
    ring
  have hDu_ne : D u ≠ 0 := by dsimp [D]; positivity
  have hquot := hdN.div hdD hDu_ne
  refine (hquot.congr_of_eventuallyEq heq').congr_deriv ?_
  dsimp [N, D]
  have hQ_ne : case67Q p A u ≠ 0 := hQ_u.ne'
  have hsQ_ne : Real.sqrt (case67Q p A u) ≠ 0 := hsQ_pos.ne'
  field_simp [hQ_ne, hsQ_ne]
  unfold case67SchwarzBracket case67Q
  ring

/-- Strict convexity of `|φ'|^{-1/2}` on `[A, ∞)` (`via Mathlib's strictConvexOn_of_deriv2_pos`). -/
theorem strictConvexOn_case67SingerH {p A : ℝ}
    (hp : 0 < p) (hA0 : 0 < A) (hp_lo : A / (A ^ 2 + A + 1) ≤ p) :
    StrictConvexOn ℝ (Ici A) (case67SingerH p A) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici A)
  · intro u hu
    exact (hasDerivAt_case67SingerH_one (case67Q_pos hp hA0 hp_lo hu)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    change A < u at hu
    have hu_pos : 0 < u := lt_trans hA0 hu
    have hQ_pos : 0 < case67Q p A u := case67Q_pos hp hA0 hp_lo hu.le
    have hbr_pos : 0 < case67SchwarzBracket p A u := case67SchwarzBracket_pos hp hA0 hu_pos
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      (hasDerivAt_case67SingerH_two hp hA0 hp_lo hu.le).deriv]
    positivity

/-- **Singer's Negative-Schwarzian Period-2 Uniqueness Theorem for `case67Phi`:**
Under `p, A > 0`, `p ≥ A / (A² + A + 1)`, and `Q(u_*) ≤ u_*⁴` (`u_* = A + x̄`),
any pair `A ≤ u₁ ≤ u₂` satisfying `φ(u₁) = u₂` and `φ(u₂) = u₁` must satisfy `u₁ = u₂`. -/
theorem case67Phi_no_distinct_two_cycle {p A : ℝ}
    (hp : 0 < p) (hA0 : 0 < A)
    (hp_lo : A / (A ^ 2 + A + 1) ≤ p)
    (hderiv_le1 : case67Q p A (A + case67Eq p A) ≤ (A + case67Eq p A) ^ 4)
    {u₁ u₂ : ℝ} (hu₁ : A ≤ u₁) (hu₁₂ : u₁ ≤ u₂)
    (h12 : case67Phi p A u₁ = u₂) (h21 : case67Phi p A u₂ = u₁) :
    u₁ = u₂ := by
  by_contra hne
  have hlt : u₁ < u₂ := lt_of_le_of_ne hu₁₂ hne
  set ustar := A + case67Eq p A
  have hustar_gt_A : A < ustar := by dsimp [ustar]; linarith [case67Eq_pos hp A]
  have hphi_fix : case67Phi p A ustar = ustar := case67Phi_fixed hp hA0
  have hu₂_ge : A ≤ u₂ := le_trans hu₁ hu₁₂
  have hu₁_gt_A : A < u₁ := by rw [← h21]; exact case67Phi_gt_A hp hA0 hp_lo hu₂_ge
  have hphi_anti : StrictAntiOn (case67Phi p A) (Ici A) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici A)
    · intro t ht
      exact (hasDerivAt_case67Phi_one (lt_of_lt_of_le hA0 ht).ne').continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans hA0 ht
      have hQ_pos : 0 < case67Q p A t := case67Q_pos hp hA0 hp_lo ht.le
      rw [(hasDerivAt_case67Phi_one ht_pos.ne').deriv]
      exact div_neg_of_neg_of_pos (by linarith) (pow_pos ht_pos 4)
  have hu₁_lt_ustar : u₁ < ustar := by
    by_contra hge
    have hle : ustar ≤ u₁ := not_lt.mp hge
    have : case67Phi p A u₁ ≤ case67Phi p A ustar :=
      hphi_anti.antitoneOn hustar_gt_A.le hu₁ hle
    rw [h12, hphi_fix] at this
    linarith
  have hustar_lt_u₂ : ustar < u₂ := by
    by_contra hge
    have hle : u₂ ≤ ustar := not_lt.mp hge
    have : case67Phi p A ustar ≤ case67Phi p A u₂ :=
      hphi_anti.antitoneOn hu₂_ge hustar_gt_A.le hle
    rw [hphi_fix, h21] at this
    linarith
  let Φ : ℝ → ℝ := fun t => case67Phi p A (case67Phi p A t)
  let h : ℝ → ℝ := case67SingerH p A
  let K : ℝ → ℝ := fun t => h (case67Phi p A t) * h t
  have h_pos_on : ∀ t ≥ A, 0 < h t := fun t ht => by
    dsimp [h, case67SingerH]
    have ht_pos : 0 < t := lt_of_lt_of_le hA0 ht
    have hQ := case67Q_pos hp hA0 hp_lo ht
    positivity
  have hphi_deriv_inv : ∀ t ≥ A, deriv (case67Phi p A) t = -1 / (h t) ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hA0 ht
    have hQ := case67Q_pos hp hA0 hp_lo ht
    rw [(hasDerivAt_case67Phi_one ht_pos.ne').deriv]
    dsimp [h, case67SingerH]
    have hsQ_pos : 0 < Real.sqrt (case67Q p A t) := Real.sqrt_pos.mpr hQ
    have hsQ_sq : (Real.sqrt (case67Q p A t)) ^ 2 = case67Q p A t := Real.sq_sqrt hQ.le
    field_simp [ht_pos.ne', hsQ_pos.ne']
    rw [hsQ_sq]
  have hdΦ : ∀ t ≥ A, HasDerivAt Φ (1 / (K t) ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hA0 ht
    have hpt_gt : A < case67Phi p A t := case67Phi_gt_A hp hA0 hp_lo ht
    have hpt_pos : 0 < case67Phi p A t := lt_trans hA0 hpt_gt
    have d_in := hasDerivAt_case67Phi_one (p := p) (A := A) ht_pos.ne'
    have d_out := hasDerivAt_case67Phi_one (p := p) (A := A) hpt_pos.ne'
    have d_comp := d_out.comp t d_in
    refine d_comp.congr_deriv ?_
    have e1 := hphi_deriv_inv t ht
    have e2 := hphi_deriv_inv (case67Phi p A t) hpt_gt.le
    rw [(hasDerivAt_case67Phi_one ht_pos.ne').deriv] at e1
    rw [(hasDerivAt_case67Phi_one hpt_pos.ne').deriv] at e2
    have h1_ne : h t ≠ 0 := (h_pos_on t ht).ne'
    have h2_ne : h (case67Phi p A t) ≠ 0 := (h_pos_on _ hpt_gt.le).ne'
    dsimp [K]
    rw [e1, e2]
    field_simp [h1_ne, h2_ne]
  have hΦ_u₁ : Φ u₁ = u₁ := by dsimp [Φ]; rw [h12, h21]
  have hΦ_ustar : Φ ustar = ustar := by dsimp [Φ]; rw [hphi_fix, hphi_fix]
  have hΦ_u₂ : Φ u₂ = u₂ := by dsimp [Φ]; rw [h21, h12]
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_deriv_eq_slope Φ hu₁_lt_ustar
    (fun t ht => (hdΦ t (le_trans hu₁ ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hdΦ t (le_trans hu₁ ht.1.le)).differentiableAt.differentiableWithinAt)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_deriv_eq_slope Φ hustar_lt_u₂
    (fun t ht => (hdΦ t (le_trans hustar_gt_A.le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hdΦ t (le_trans hustar_gt_A.le ht.1.le)).differentiableAt.differentiableWithinAt)
  have hc₁_ge : A < c₁ := lt_trans hu₁_gt_A hc₁_mem.1
  have hc₂_ge : A < c₂ := lt_trans hustar_gt_A hc₂_mem.1
  rw [(hdΦ c₁ hc₁_ge.le).deriv, hΦ_ustar, hΦ_u₁, div_self (sub_ne_zero.mpr hu₁_lt_ustar.ne')] at hc₁_eq
  rw [(hdΦ c₂ hc₂_ge.le).deriv, hΦ_u₂, hΦ_ustar, div_self (sub_ne_zero.mpr hustar_lt_u₂.ne')] at hc₂_eq
  have hK_pos : ∀ t ≥ A, 0 < K t := fun t ht =>
    mul_pos (h_pos_on _ (case67Phi_gt_A hp hA0 hp_lo ht).le) (h_pos_on t ht)
  have hKc₁ : K c₁ = 1 := by
    have hkp := hK_pos c₁ hc₁_ge.le
    rw [div_eq_iff (pow_ne_zero 2 hkp.ne')] at hc₁_eq
    nlinarith
  have hKc₂ : K c₂ = 1 := by
    have hkp := hK_pos c₂ hc₂_ge.le
    rw [div_eq_iff (pow_ne_zero 2 hkp.ne')] at hc₂_eq
    nlinarith
  have hK_ustar : 1 ≤ K ustar := by
    dsimp [K, h, case67SingerH]
    rw [hphi_fix]
    have hQ_star := case67Q_pos hp hA0 hp_lo hustar_gt_A.le
    have hsQ_sq : (Real.sqrt (case67Q p A ustar)) ^ 2 = case67Q p A ustar := Real.sq_sqrt hQ_star.le
    rw [div_mul_div_comm, Real.mul_self_sqrt hQ_star.le, one_le_div hQ_star]
    have h4 : ustar ^ 2 * ustar ^ 2 = ustar ^ 4 := by ring
    linarith [hderiv_le1]
  let K' : ℝ → ℝ := fun t => h (case67Phi p A t) * deriv h t - deriv h (case67Phi p A t) / h t
  have hdK : ∀ t > A, HasDerivAt K (K' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hA0 ht
    have hpt_gt : A < case67Phi p A t := case67Phi_gt_A hp hA0 hp_lo ht.le
    have hQ_t := case67Q_pos hp hA0 hp_lo ht.le
    have hQ_pt := case67Q_pos hp hA0 hp_lo hpt_gt.le
    have dh_t : HasDerivAt h (deriv h t) t := (hasDerivAt_case67SingerH_one hQ_t).differentiableAt.hasDerivAt
    have dh_pt : HasDerivAt h (deriv h (case67Phi p A t)) (case67Phi p A t) :=
      (hasDerivAt_case67SingerH_one hQ_pt).differentiableAt.hasDerivAt
    have dphi : HasDerivAt (case67Phi p A) (-1 / (h t) ^ 2) t := by
      have d0 := hasDerivAt_case67Phi_one (p := p) (A := A) ht_pos.ne'
      have e0 := hphi_deriv_inv t ht.le
      rw [d0.deriv] at e0
      exact d0.congr_deriv e0
    have dcomp := dh_pt.comp t dphi
    refine (dcomp.mul dh_t).congr_deriv ?_
    have ht_ne : h t ≠ 0 := (h_pos_on t ht.le).ne'
    dsimp [K']
    field_simp [ht_ne]
    ring
  have hdK' : ∀ t > A, HasDerivAt K'
      (deriv (deriv h) (case67Phi p A t) / (h t) ^ 3 + h (case67Phi p A t) * deriv (deriv h) t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hA0 ht
    have hpt_gt : A < case67Phi p A t := case67Phi_gt_A hp hA0 hp_lo ht.le
    have hQ_t := case67Q_pos hp hA0 hp_lo ht.le
    have hQ_pt := case67Q_pos hp hA0 hp_lo hpt_gt.le
    have dh_t : HasDerivAt h (deriv h t) t :=
      (hasDerivAt_case67SingerH_one hQ_t).differentiableAt.hasDerivAt
    have dh_pt : HasDerivAt h (deriv h (case67Phi p A t)) (case67Phi p A t) :=
      (hasDerivAt_case67SingerH_one hQ_pt).differentiableAt.hasDerivAt
    have d2h_t : HasDerivAt (deriv h) (deriv (deriv h) t) t :=
      (hasDerivAt_case67SingerH_two hp hA0 hp_lo ht.le).differentiableAt.hasDerivAt
    have d2h_pt : HasDerivAt (deriv h) (deriv (deriv h) (case67Phi p A t)) (case67Phi p A t) :=
      (hasDerivAt_case67SingerH_two hp hA0 hp_lo hpt_gt.le).differentiableAt.hasDerivAt
    have dphi : HasDerivAt (case67Phi p A) (-1 / (h t) ^ 2) t := by
      have d0 := hasDerivAt_case67Phi_one (p := p) (A := A) ht_pos.ne'
      have e0 := hphi_deriv_inv t ht.le
      rw [d0.deriv] at e0
      exact d0.congr_deriv e0
    have ht_ne : h t ≠ 0 := (h_pos_on t ht.le).ne'
    have term1 := (dh_pt.comp t dphi).mul d2h_t
    have term2 := (d2h_pt.comp t dphi).div dh_t ht_ne
    refine (term1.sub term2).congr_deriv ?_
    dsimp only [Function.comp_apply]
    field_simp [ht_ne]
    ring
  obtain ⟨d₁, hd₁_mem, hd₁_eq⟩ := exists_deriv_eq_slope K hc₁_mem.2
    (fun t ht => (hdK t (lt_of_lt_of_le hc₁_ge ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hdK t (lt_trans hc₁_ge ht.1)).differentiableAt.differentiableWithinAt)
  obtain ⟨d₂, hd₂_mem, hd₂_eq⟩ := exists_deriv_eq_slope K hc₂_mem.1
    (fun t ht => (hdK t (lt_of_lt_of_le hustar_gt_A ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hdK t (lt_trans hustar_gt_A ht.1)).differentiableAt.differentiableWithinAt)
  have hd₁_gt : A < d₁ := lt_trans hc₁_ge hd₁_mem.1
  have hd₂_gt : A < d₂ := lt_trans hustar_gt_A hd₂_mem.1
  have hd₁_lt_d₂ : d₁ < d₂ := lt_trans hd₁_mem.2 hd₂_mem.1
  rw [(hdK d₁ hd₁_gt).deriv, hKc₁] at hd₁_eq
  rw [(hdK d₂ hd₂_gt).deriv, hKc₂] at hd₂_eq
  have hK'₁_nonneg : 0 ≤ K' d₁ := by
    rw [hd₁_eq]; exact div_nonneg (by linarith) (sub_nonneg.mpr hc₁_mem.2.le)
  have hK'₂_nonpos : K' d₂ ≤ 0 := by
    rw [hd₂_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hc₂_mem.1.le)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope K' hd₁_lt_d₂
    (fun t ht => (hdK' t (lt_of_lt_of_le hd₁_gt ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hdK' t (lt_trans hd₁_gt ht.1)).differentiableAt.differentiableWithinAt)
  have hξ_gt : A < ξ := lt_trans hd₁_gt hξ_mem.1
  have hpξ_gt : A < case67Phi p A ξ := case67Phi_gt_A hp hA0 hp_lo hξ_gt.le
  rw [(hdK' ξ hξ_gt).deriv] at hξ_eq
  have h2_ξ_pos : 0 < deriv (deriv h) ξ := by
    rw [(hasDerivAt_case67SingerH_two hp hA0 hp_lo hξ_gt.le).deriv]
    have := case67Q_pos hp hA0 hp_lo hξ_gt.le
    have := case67SchwarzBracket_pos hp hA0 (lt_trans hA0 hξ_gt)
    positivity
  have h2_pξ_pos : 0 < deriv (deriv h) (case67Phi p A ξ) := by
    rw [(hasDerivAt_case67SingerH_two hp hA0 hp_lo hpξ_gt.le).deriv]
    have := case67Q_pos hp hA0 hp_lo hpξ_gt.le
    have := case67SchwarzBracket_pos hp hA0 (lt_trans hA0 hpξ_gt)
    positivity
  have hlhs_pos : 0 < deriv (deriv h) (case67Phi p A ξ) / (h ξ) ^ 3 +
      h (case67Phi p A ξ) * deriv (deriv h) ξ := by
    have := h_pos_on ξ hξ_gt.le
    have := h_pos_on (case67Phi p A ξ) hpξ_gt.le
    positivity
  have hrhs_nonpos : (K' d₂ - K' d₁) / (d₂ - d₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hd₁_lt_d₂.le)
  linarith

end SingerConvexity

/-! ## 4. Theorem 3(a): Single-Map Negative-Schwarzian Global Asymptotic Stability -/

theorem case67SubstMap_antitone_all {p A : ℝ} (hp : 0 < p) (hA : 0 < A)
    (hp_lo : A / (A ^ 2 + A + 1) ≤ p)
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hz₁ : 0 ≤ z₁)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    case67SubstMap p A x₂ y₂ z₂ ≤ case67SubstMap p A x₁ y₁ z₁ := by
  have hden_A : 0 < A ^ 2 + A + 1 := by positivity
  have hpA : A ≤ p * (A ^ 2 + A + 1) := (div_le_iff₀ hden_A).mp hp_lo
  have hrew : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      case67SubstMap p A x y z =
        1 / ((A + y) * (A + x)) +
        (p * ((A + y) * (A + x)) + p * (A + x) + (p - A)) / ((A + z) * ((A + y) * (A + x))) := by
    intro x y z hx0 hy0 hz0
    unfold case67SubstMap
    have dx : A + x ≠ 0 := by linarith
    have dy : A + y ≠ 0 := by linarith
    have dz : A + z ≠ 0 := by linarith
    field_simp [dx, dy, dz]
    ring
  have step_z : case67SubstMap p A x₁ y₁ z₂ ≤ case67SubstMap p A x₁ y₁ z₁ := by
    rw [hrew x₁ y₁ z₂ hx₁ hy₁ (le_trans hz₁ hz), hrew x₁ y₁ z₁ hx₁ hy₁ hz₁]
    have hprod_A : A ^ 2 ≤ (A + y₁) * (A + x₁) := by nlinarith
    have hm1 : p * A ^ 2 ≤ p * ((A + y₁) * (A + x₁)) := mul_le_mul_of_nonneg_left hprod_A hp.le
    have hm2 : p * A ≤ p * (A + x₁) := mul_le_mul_of_nonneg_left (by linarith) hp.le
    have hnum_nn : 0 ≤ p * ((A + y₁) * (A + x₁)) + p * (A + x₁) + (p - A) := by linarith
    have hd_pos : 0 < (A + z₁) * ((A + y₁) * (A + x₁)) := by positivity
    have hd_le : (A + z₁) * ((A + y₁) * (A + x₁)) ≤ (A + z₂) * ((A + y₁) * (A + x₁)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [div_le_div_of_nonneg_left hnum_nn hd_pos hd_le]
  have step_xy : case67SubstMap p A x₂ y₂ z₂ ≤ case67SubstMap p A x₁ y₁ z₂ := by
    unfold case67SubstMap
    have hz₂ : 0 ≤ z₂ := le_trans hz₁ hz
    have hy₂ : 0 ≤ y₂ := le_trans hy₁ hy
    have hx₂ : 0 ≤ x₂ := le_trans hx₁ hx
    have t2 : p / ((A + z₂) * (A + y₂)) ≤ p / ((A + z₂) * (A + y₁)) :=
      div_le_div_of_nonneg_left hp.le (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have t3 : (p + z₂) / ((A + z₂) * (A + y₂) * (A + x₂)) ≤
        (p + z₂) / ((A + z₂) * (A + y₁) * (A + x₁)) := by
      refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
      have p1 : (A + z₂) * (A + y₁) ≤ (A + z₂) * (A + y₂) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact mul_le_mul p1 (by linarith) (by linarith) (by positivity)
    linarith
  exact le_trans step_xy step_z

/-- **Theorem 3(a) (Single-Map Negative-Schwarzian Global Asymptotic Stability):**
Assume `p > 0`, `A > 0` (in particular `0 < A ≤ 1`), `p ≥ A / (A² + A + 1)`, and
`p u_*² + 2 (p + 1) u_* + 3 (p - A) ≤ u_*⁴` (`u_* = A + x̄`). Then `x̄` attracts every nonnegative
solution of Equation #67 and is Lyapunov stable. -/
theorem case67_schwarzian_gas {p A : ℝ}
    (hp : 0 < p) (hA0 : 0 < A)
    (hp_lo : A / (A ^ 2 + A + 1) ≤ p)
    (hderiv_le1 : p * (A + case67Eq p A) ^ 2 + 2 * (p + 1) * (A + case67Eq p A) + 3 * (p - A) ≤
      (A + case67Eq p A) ^ 4) :
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      Tendsto x atTop (𝓝 (case67Eq p A))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      |x 0 - case67Eq p A| < δ → |x 1 - case67Eq p A| < δ → |x 2 - case67Eq p A| < δ →
      ∀ n, |x n - case67Eq p A| < ε) := by
  let B := max (case67Mmax p A) (case67Psi p A 0 + case67Eq p A + 1)
  have hxpos : 0 < case67Eq p A := case67Eq_pos hp A
  have hpsi0_pos : 0 < case67Psi p A 0 := by
    rw [case67Psi_eq_phi, add_zero]
    linarith [case67Phi_gt_A hp hA0 hp_lo le_rfl]
  have hxB : case67Eq p A < B :=
    (by linarith : case67Eq p A < case67Psi p A 0 + case67Eq p A + 1).trans_le (le_max_right _ _)
  have hMmaxB : case67Mmax p A ≤ B := le_max_left _ _
  let G : (Fin 5 → ℝ) → ℝ := fun v => case67SubstMap p A (v 0) (v 1) (v 2)
  let gL : ℝ → ℝ → ℝ := fun _ M => case67Psi p A M
  let gU : ℝ → ℝ → ℝ := fun m _ => case67Psi p A m
  have hpsi_strict_anti : ∀ {s t : ℝ}, 0 ≤ s → s < t → case67Psi p A t < case67Psi p A s := by
    intro s t hs hst
    rw [case67Psi_eq_phi, case67Psi_eq_phi]
    have hphi_anti : StrictAntiOn (case67Phi p A) (Ici A) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici A)
      · intro u hu
        exact (hasDerivAt_case67Phi_one (lt_of_lt_of_le hA0 hu).ne').continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu_pos : 0 < u := lt_trans hA0 hu
        rw [(hasDerivAt_case67Phi_one hu_pos.ne').deriv]
        exact div_neg_of_neg_of_pos (by linarith [case67Q_pos hp hA0 hp_lo hu.le]) (pow_pos hu_pos 4)
    have hlt : case67Phi p A (A + t) < case67Phi p A (A + s) :=
      hphi_anti (by change A ≤ A + s; linarith) (by change A ≤ A + t; linarith) (by linarith)
    linarith
  have hcont_psi : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → (∀ q ∈ Icc (0 : ℝ) B ×ˢ Icc (0 : ℝ) B, 0 ≤ f q) →
      ContinuousOn (fun q : ℝ × ℝ => case67Psi p A (f q)) (Icc 0 B ×ˢ Icc 0 B) := by
    intro f hf hnn
    unfold case67Psi
    have hu : Continuous fun q : ℝ × ℝ => A + f q := continuous_const.add hf
    have hnum : Continuous fun q : ℝ × ℝ =>
        p * (A + f q) ^ 2 + (p + 1) * (A + f q) + (p - A) :=
      ((continuous_const.mul (hu.pow 2)).add (continuous_const.mul hu)).add continuous_const
    exact hnum.continuousOn.div (hu.pow 3).continuousOn fun q hq => by
      have := hnn q hq; positivity
  apply case67_envelope_gas hp hA0 (k := 5) (by omega) G gL gU hxB hMmaxB
  · intro x hx_nn hrec n
    exact case67_two_step_subst hA0 hx_nn hrec n
  · intro m M hm hmM _ v hv
    have hM_nn : 0 ≤ M := le_trans hm hmM
    dsimp [G, gL, gU]
    rw [← case67SubstMap_diag hA0 hM_nn, ← case67SubstMap_diag hA0 hm]
    have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2
    exact ⟨case67SubstMap_antitone_all hp hA0 hp_lo (le_trans hm hv0.1) (le_trans hm hv1.1)
             (le_trans hm hv2.1) hv0.2 hv1.2 hv2.2,
           case67SubstMap_antitone_all hp hA0 hp_lo hm hm hm hv0.1 hv1.1 hv2.1⟩
  · dsimp [gL]
    rw [case67Psi_eq_phi]
    have h0B : 0 ≤ B := le_trans hxpos.le hxB.le
    linarith [case67Phi_gt_A hp hA0 hp_lo (by linarith : A ≤ A + B)]
  · dsimp [gU]
    have : case67Psi p A 0 ≤ case67Psi p A 0 + case67Eq p A + 1 := by linarith
    exact this.trans (le_max_right _ _)
  · intro m₁ m₂ M₁ M₂ hm₁ hm₁₂ hm₂M₂ hM₂₁ _
    dsimp [gL]
    rcases eq_or_lt_of_le hM₂₁ with rfl | hlt
    · exact le_rfl
    · exact (hpsi_strict_anti (by linarith) hlt).le
  · intro m₁ m₂ M₁ M₂ hm₁ hm₁₂ _ _ _
    dsimp [gU]
    rcases eq_or_lt_of_le hm₁₂ with rfl | hlt
    · exact le_rfl
    · exact (hpsi_strict_anti hm₁ hlt).le
  · intro m M hm hmx hxM _
    dsimp [gL, gU]
    have hfix := case67Psi_fixed hp hA0
    exact ⟨(hpsi_strict_anti hxpos.le hxM).trans_eq hfix,
           hfix.symm.trans_lt (hpsi_strict_anti hm hmx)⟩
  · exact hcont_psi continuous_snd fun q hq => hq.2.1
  · exact hcont_psi continuous_fst fun q hq => hq.1.1
  · intro m M hm hmM _ hLm hUM
    dsimp [gL, gU] at hLm hUM
    rw [case67Psi_eq_phi] at hLm hUM
    have h12 : case67Phi p A (A + m) = A + M := by linarith
    have h21 : case67Phi p A (A + M) = A + m := by linarith
    have heq := case67Phi_no_distinct_two_cycle hp hA0 hp_lo
      (by simpa [case67Q] using hderiv_le1)
      (by linarith) (by linarith) h12 h21
    linarith

/-! ## 5. Theorem 3(b): Three-Piece Quadratic GAS Criterion (`0 < p ≤ A`) -/

def case67ThreePieceLower (p A m M : ℝ) : ℝ :=
  p / (A + M) + p / (A + M) ^ 2 + (p + m) / ((A + m) * (A + M) ^ 2)

def case67ThreePieceUpper (p A m M : ℝ) : ℝ :=
  p / (A + m) + p / (A + m) ^ 2 + (p + M) / ((A + M) * (A + m) ^ 2)

theorem frac_mono_of_p_le_A {p A z₁ z₂ : ℝ} (hA : 0 < A) (hpA : p ≤ A)
    (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) :
    (p + z₁) / (A + z₁) ≤ (p + z₂) / (A + z₂) := by
  have hd₁ : 0 < A + z₁ := by linarith
  have hd₂ : 0 < A + z₂ := by linarith
  rw [div_le_div_iff₀ hd₁ hd₂]
  nlinarith

theorem case67ThreePiece_unique_fixed {p A : ℝ} (hp : 0 < p) (hA : 0 < A)
    (hcond :
      let c₂ := A ^ 2 * (p + 1)
      let c₁ := A * p * (p + 1) + A ^ 2 * (p - A) - (p + 1) ^ 2
      let c₀ := A * (p + 1) ^ 2
      c₁ ^ 2 - 4 * c₂ * c₀ ≤ 0 ∨ -c₁ ≤ 2 * c₂ * A ∨ c₂ * A ^ 2 + c₁ * A + c₀ ≤ 0)
    {m M : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M)
    (hL : case67ThreePieceLower p A m M = m) (hU : case67ThreePieceUpper p A m M = M) :
    m = M := by
  by_contra hne
  have hlt : m < M := lt_of_le_of_ne hmM hne
  set u := A + m
  set v := A + M
  have hu_ge : A ≤ u := by dsimp [u]; linarith
  have hu_lt_v : u < v := by dsimp [u, v]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hA hu_ge
  have hv_pos : 0 < v := lt_trans hu_pos hu_lt_v
  unfold case67ThreePieceLower at hL
  unfold case67ThreePieceUpper at hU
  have hP1 : u ^ 2 * v ^ 2 - A * u * v ^ 2 - p * u * v - (p + 1) * u - (p - A) = 0 := by
    have hd1 : v ≠ 0 := hv_pos.ne'
    have hd2 : u ≠ 0 := hu_pos.ne'
    have hL' : p / v + p / v ^ 2 + (p + (u - A)) / (u * v ^ 2) = u - A := by
      simpa [u, v] using hL
    field_simp [hd1, hd2] at hL'
    linear_combination -hL'
  have hP2 : u ^ 2 * v ^ 2 - A * u ^ 2 * v - p * u * v - (p + 1) * v - (p - A) = 0 := by
    have hd1 : u ≠ 0 := hu_pos.ne'
    have hd2 : v ≠ 0 := hv_pos.ne'
    have hU' : p / u + p / u ^ 2 + (p + (v - A)) / (v * u ^ 2) = v - A := by
      simpa [u, v] using hU
    field_simp [hd1, hd2] at hU'
    linear_combination -hU'
  have hsub : (v - u) * (A * u * v - (p + 1)) = 0 := by linear_combination hP2 - hP1
  have hprod_uv : A * u * v = p + 1 := by
    rcases mul_eq_zero.mp hsub with hbad | hok <;> linarith
  set c₂ := A ^ 2 * (p + 1)
  set c₁ := A * p * (p + 1) + A ^ 2 * (p - A) - (p + 1) ^ 2
  set c₀ := A * (p + 1) ^ 2
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hQu : c₂ * u ^ 2 + c₁ * u + c₀ = 0 := by
    dsimp [c₂, c₁, c₀]
    have hv_eq : v = (p + 1) / (A * u) := by
      rw [eq_div_iff (mul_pos hA hu_pos).ne']
      linarith [hprod_uv]
    rw [hv_eq] at hP1
    have hA_ne : A ≠ 0 := hA.ne'
    have hu_ne : u ≠ 0 := hu_pos.ne'
    field_simp [hA_ne, hu_ne] at hP1
    linear_combination -hP1
  have hQv : c₂ * v ^ 2 + c₁ * v + c₀ = 0 := by
    dsimp [c₂, c₁, c₀]
    have hu_eq : u = (p + 1) / (A * v) := by
      rw [eq_div_iff (mul_pos hA hv_pos).ne']
      linarith [hprod_uv]
    rw [hu_eq] at hP2
    have hA_ne : A ≠ 0 := hA.ne'
    have hv_ne : v ≠ 0 := hv_pos.ne'
    field_simp [hA_ne, hv_ne] at hP2
    linear_combination -hP2
  have hsum_vieta : c₂ * (u + v) + c₁ = 0 := by
    have : (v - u) * (c₂ * (u + v) + c₁) = 0 := by linear_combination hQv - hQu
    rcases mul_eq_zero.mp this with hbad | hok <;> linarith
  have hdisc_id : c₁ ^ 2 - 4 * c₂ * c₀ = c₂ ^ 2 * (v - u) ^ 2 := by
    linear_combination (c₁ + c₂ * (u + v)) * hsum_vieta - 2 * c₂ * (hQu + hQv)
  have hQA_id : c₂ * A ^ 2 + c₁ * A + c₀ = A ^ 2 * p * (A ^ 2 + A + p + 1) := by
    dsimp [c₂, c₁, c₀]; ring
  dsimp only at hcond
  rcases hcond with hdisc_le | hsum_le | hQA_le
  · have : 0 < c₂ ^ 2 * (v - u) ^ 2 := mul_pos (sq_pos_of_pos hc₂_pos) (sq_pos_of_pos (by linarith))
    linarith [hdisc_id]
  · have huv_gt : 2 * A < u + v := by linarith
    have hm_gt : 2 * c₂ * A < c₂ * (u + v) := by
      have := mul_lt_mul_of_pos_left huv_gt hc₂_pos
      linarith
    linarith [hsum_vieta]
  · have : 0 < A ^ 2 * p * (A ^ 2 + A + p + 1) := by positivity
    linarith [hQA_id]

theorem case67_threePiece_quadratic_gas {p A : ℝ}
    (hp : 0 < p) (hA : 0 < A) (hpA : p ≤ A)
    (hcond :
      let c₂ := A ^ 2 * (p + 1)
      let c₁ := A * p * (p + 1) + A ^ 2 * (p - A) - (p + 1) ^ 2
      let c₀ := A * (p + 1) ^ 2
      c₁ ^ 2 - 4 * c₂ * c₀ ≤ 0 ∨ -c₁ ≤ 2 * c₂ * A ∨ c₂ * A ^ 2 + c₁ * A + c₀ ≤ 0) :
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      Tendsto x atTop (𝓝 (case67Eq p A))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      |x 0 - case67Eq p A| < δ → |x 1 - case67Eq p A| < δ → |x 2 - case67Eq p A| < δ →
      ∀ n, |x n - case67Eq p A| < ε) := by
  let B := max (case67Mmax p A) (p / A + p / A ^ 2 + 1 / A ^ 2 + case67Eq p A + 1)
  have hxpos : 0 < case67Eq p A := case67Eq_pos hp A
  have hxB : case67Eq p A < B := by
    have : case67Eq p A < p / A + p / A ^ 2 + 1 / A ^ 2 + case67Eq p A + 1 := by
      have : 0 < p / A + p / A ^ 2 + 1 / A ^ 2 := by positivity
      linarith
    exact this.trans_le (le_max_right _ _)
  have hMmaxB : case67Mmax p A ≤ B := le_max_left _ _
  let G : (Fin 5 → ℝ) → ℝ := fun v => case67SubstMap p A (v 0) (v 1) (v 2)
  let gL := case67ThreePieceLower p A
  let gU := case67ThreePieceUpper p A
  have hrew3 : ∀ x y z : ℝ,
      (p + z) / ((A + z) * (A + y) * (A + x)) =
        ((p + z) / (A + z)) / ((A + y) * (A + x)) := fun x y z => by
    rw [div_div]; congr 1; ring
  have hrew3' : ∀ z w : ℝ,
      (p + z) / ((A + z) * w) = ((p + z) / (A + z)) / w := fun z w => (div_div _ _ _).symm
  have hcont_env : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, Continuous f₁ → Continuous f₂ →
      (∀ q ∈ Icc (0 : ℝ) B ×ˢ Icc (0 : ℝ) B, 0 ≤ f₁ q ∧ 0 ≤ f₂ q) →
      ContinuousOn (fun q : ℝ × ℝ =>
        p / (A + f₂ q) + p / (A + f₂ q) ^ 2 + (p + f₁ q) / ((A + f₁ q) * (A + f₂ q) ^ 2))
        (Icc 0 B ×ˢ Icc 0 B) := by
    intro f₁ f₂ hf₁ hf₂ hnn
    have c1 : Continuous fun q => A + f₁ q := continuous_const.add hf₁
    have c2 : Continuous fun q => A + f₂ q := continuous_const.add hf₂
    have t1 : ContinuousOn (fun q => p / (A + f₂ q)) (Icc 0 B ×ˢ Icc 0 B) :=
      continuousOn_const.div c2.continuousOn fun q hq => by
        have h2 : 0 ≤ f₂ q := (hnn q hq).2
        show A + f₂ q ≠ 0
        exact (by linarith : (0 : ℝ) < A + f₂ q).ne'
    have t2 : ContinuousOn (fun q => p / (A + f₂ q) ^ 2) (Icc 0 B ×ˢ Icc 0 B) :=
      continuousOn_const.div (c2.pow 2).continuousOn fun q hq => by
        have h2 : 0 ≤ f₂ q := (hnn q hq).2
        show (A + f₂ q) ^ 2 ≠ 0
        exact pow_ne_zero 2 (by linarith : (0 : ℝ) < A + f₂ q).ne'
    have t3 : ContinuousOn (fun q => (p + f₁ q) / ((A + f₁ q) * (A + f₂ q) ^ 2)) (Icc 0 B ×ˢ Icc 0 B) :=
      (continuous_const.add hf₁).continuousOn.div (c1.mul (c2.pow 2)).continuousOn fun q hq => by
        have h1 : 0 ≤ f₁ q := (hnn q hq).1
        have h2 : 0 ≤ f₂ q := (hnn q hq).2
        show (A + f₁ q) * (A + f₂ q) ^ 2 ≠ 0
        exact mul_ne_zero (by linarith : (0 : ℝ) < A + f₁ q).ne'
          (pow_ne_zero 2 (by linarith : (0 : ℝ) < A + f₂ q).ne')
    exact (t1.add t2).add t3
  apply case67_envelope_gas hp hA (k := 5) (by omega) G gL gU hxB hMmaxB
  · intro x hx_nn hrec n
    exact case67_two_step_subst hA hx_nn hrec n
  · intro m M hm hmM _ v hv
    have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2
    have hv0' : 0 ≤ v 0 := le_trans hm hv0.1
    have hv1' : 0 ≤ v 1 := le_trans hm hv1.1
    have hv2' : 0 ≤ v 2 := le_trans hm hv2.1
    have hM' : 0 ≤ M := le_trans hm hmM
    dsimp [G, gL, gU, case67SubstMap, case67ThreePieceLower, case67ThreePieceUpper]
    constructor
    · have t1 : p / (A + M) ≤ p / (A + v 2) :=
        div_le_div_of_nonneg_left hp.le (by linarith) (by linarith)
      have t2 : p / (A + M) ^ 2 ≤ p / ((A + v 2) * (A + v 1)) :=
        div_le_div_of_nonneg_left hp.le (by positivity) (by nlinarith)
      have t3 : (p + m) / ((A + m) * (A + M) ^ 2) ≤
          (p + v 2) / ((A + v 2) * (A + v 1) * (A + v 0)) := by
        rw [hrew3', hrew3]
        calc
          ((p + m) / (A + m)) / (A + M) ^ 2
            ≤ ((p + v 2) / (A + v 2)) / (A + M) ^ 2 :=
              div_le_div_of_nonneg_right (frac_mono_of_p_le_A hA hpA hm hv2.1) (by positivity)
          _ ≤ ((p + v 2) / (A + v 2)) / ((A + v 1) * (A + v 0)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      linarith
    · have t1 : p / (A + v 2) ≤ p / (A + m) :=
        div_le_div_of_nonneg_left hp.le (by linarith) (by linarith)
      have t2 : p / ((A + v 2) * (A + v 1)) ≤ p / (A + m) ^ 2 :=
        div_le_div_of_nonneg_left hp.le (by positivity) (by nlinarith)
      have t3 : (p + v 2) / ((A + v 2) * (A + v 1) * (A + v 0)) ≤
          (p + M) / ((A + M) * (A + m) ^ 2) := by
        rw [hrew3, hrew3']
        calc
          ((p + v 2) / (A + v 2)) / ((A + v 1) * (A + v 0))
            ≤ ((p + M) / (A + M)) / ((A + v 1) * (A + v 0)) :=
              div_le_div_of_nonneg_right
                (frac_mono_of_p_le_A hA hpA (le_trans hm hv2.1) hv2.2) (by positivity)
          _ ≤ ((p + M) / (A + M)) / (A + m) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      linarith
  · dsimp [gL, case67ThreePieceLower]
    have h0B : 0 ≤ B := le_trans hxpos.le hxB.le
    positivity
  · dsimp [gU, case67ThreePieceUpper]
    have h0B : 0 ≤ B := le_trans hxpos.le hxB.le
    have hfrac1 : (p + B) / ((A + B) * (A + 0) ^ 2) ≤ 1 / A ^ 2 := by
      rw [hrew3', add_zero]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [div_le_one (by linarith)]
      linarith
    have hbase : p / (A + 0) + p / (A + 0) ^ 2 + (p + B) / ((A + B) * (A + 0) ^ 2) ≤
        p / A + p / A ^ 2 + 1 / A ^ 2 + case67Eq p A + 1 := by
      have : p / (A + 0) + p / (A + 0) ^ 2 = p / A + p / A ^ 2 := by rw [add_zero]
      linarith
    exact hbase.trans (le_max_right _ _)
  · intro m₁ m₂ M₁ M₂ hm₁ hm₁₂ hm₂M₂ hM₂₁ _
    dsimp [gL, case67ThreePieceLower]
    have hm₂ : 0 ≤ m₂ := le_trans hm₁ hm₁₂
    have hM₂ : 0 ≤ M₂ := le_trans hm₂ hm₂M₂
    have hM₁ : 0 ≤ M₁ := le_trans hM₂ hM₂₁
    have t1 : p / (A + M₁) ≤ p / (A + M₂) :=
      div_le_div_of_nonneg_left hp.le (by linarith) (by linarith)
    have t2 : p / (A + M₁) ^ 2 ≤ p / (A + M₂) ^ 2 :=
      div_le_div_of_nonneg_left hp.le (by positivity) (by nlinarith)
    have t3 : (p + m₁) / ((A + m₁) * (A + M₁) ^ 2) ≤ (p + m₂) / ((A + m₂) * (A + M₂) ^ 2) := by
      rw [hrew3', hrew3']
      calc
        ((p + m₁) / (A + m₁)) / (A + M₁) ^ 2
          ≤ ((p + m₂) / (A + m₂)) / (A + M₁) ^ 2 :=
            div_le_div_of_nonneg_right (frac_mono_of_p_le_A hA hpA hm₁ hm₁₂) (by positivity)
        _ ≤ ((p + m₂) / (A + m₂)) / (A + M₂) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  · intro m₁ m₂ M₁ M₂ hm₁ hm₁₂ hm₂M₂ hM₂₁ _
    dsimp [gU, case67ThreePieceUpper]
    have hM₁ : 0 ≤ M₁ := by linarith
    have hm₂ : 0 ≤ m₂ := le_trans hm₁ hm₁₂
    have hM₂ : 0 ≤ M₂ := le_trans hm₂ hm₂M₂
    have t1 : p / (A + m₂) ≤ p / (A + m₁) :=
      div_le_div_of_nonneg_left hp.le (by linarith) (by linarith)
    have t2 : p / (A + m₂) ^ 2 ≤ p / (A + m₁) ^ 2 :=
      div_le_div_of_nonneg_left hp.le (by positivity) (by nlinarith)
    have t3 : (p + M₂) / ((A + M₂) * (A + m₂) ^ 2) ≤ (p + M₁) / ((A + M₁) * (A + m₁) ^ 2) := by
      rw [hrew3', hrew3']
      calc
        ((p + M₂) / (A + M₂)) / (A + m₂) ^ 2
          ≤ ((p + M₁) / (A + M₁)) / (A + m₂) ^ 2 :=
            div_le_div_of_nonneg_right
              (frac_mono_of_p_le_A hA hpA (by linarith) hM₂₁) (by positivity)
        _ ≤ ((p + M₁) / (A + M₁)) / (A + m₁) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  · intro m M hm hmx hxM _
    dsimp [gL, gU, case67ThreePieceLower, case67ThreePieceUpper]
    set xb := case67Eq p A
    have hM0 : 0 < M := by linarith
    have hdiag_eq : p / (A + xb) + p / (A + xb) ^ 2 + (p + xb) / ((A + xb) * (A + xb) ^ 2) = xb := by
      have h1 := case67SubstMap_diag (p := p) hA hxpos.le
      rw [case67Psi_fixed hp hA] at h1
      unfold case67SubstMap at h1
      have e2 : (A + xb) ^ 2 = (A + xb) * (A + xb) := by ring
      have e3 : (A + xb) * ((A + xb) * (A + xb)) = (A + xb) * (A + xb) * (A + xb) := by ring
      rw [e2, e3]
      exact h1
    constructor
    · have t1 : p / (A + M) < p / (A + xb) :=
        div_lt_div_of_pos_left hp (by linarith) (by linarith)
      have t2 : p / (A + M) ^ 2 < p / (A + xb) ^ 2 :=
        div_lt_div_of_pos_left hp (by positivity) (by nlinarith)
      have t3 : (p + m) / ((A + m) * (A + M) ^ 2) < (p + xb) / ((A + xb) * (A + xb) ^ 2) := by
        rw [hrew3', hrew3']
        calc
          ((p + m) / (A + m)) / (A + M) ^ 2
            ≤ ((p + xb) / (A + xb)) / (A + M) ^ 2 :=
              div_le_div_of_nonneg_right (frac_mono_of_p_le_A hA hpA hm hmx.le) (by positivity)
          _ < ((p + xb) / (A + xb)) / (A + xb) ^ 2 :=
              div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
      linarith
    · have t1 : p / (A + xb) < p / (A + m) :=
        div_lt_div_of_pos_left hp (by linarith) (by linarith)
      have t2 : p / (A + xb) ^ 2 < p / (A + m) ^ 2 :=
        div_lt_div_of_pos_left hp (by positivity) (by nlinarith)
      have t3 : (p + xb) / ((A + xb) * (A + xb) ^ 2) < (p + M) / ((A + M) * (A + m) ^ 2) := by
        rw [hrew3', hrew3']
        calc
          ((p + xb) / (A + xb)) / (A + xb) ^ 2
            ≤ ((p + M) / (A + M)) / (A + xb) ^ 2 :=
              div_le_div_of_nonneg_right (frac_mono_of_p_le_A hA hpA hxpos.le hxM.le) (by positivity)
          _ < ((p + M) / (A + M)) / (A + m) ^ 2 :=
              div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
      linarith
  · exact hcont_env continuous_fst continuous_snd fun q hq => ⟨hq.1.1, hq.2.1⟩
  · exact hcont_env continuous_snd continuous_fst fun q hq => ⟨hq.2.1, hq.1.1⟩
  · intro m M hm hmM _ hLm hUM
    exact case67ThreePiece_unique_fixed hp hA hcond hm hmM hLm hUM

/-! ## 6. Full Classical Global Asymptotic Stability for All `A ≥ 1, p > 0` -/

theorem case67_gas_of_one_le_A {p A : ℝ} (hp : 0 < p) (hA1 : 1 ≤ A) :
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      Tendsto x atTop (𝓝 (case67Eq p A))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) →
      |x 0 - case67Eq p A| < δ → |x 1 - case67Eq p A| < δ → |x 2 - case67Eq p A| < δ →
      ∀ n, |x n - case67Eq p A| < ε) := by
  rcases lt_or_eq_of_le hA1 with hgt | rfl
  · exact case67_gas_of_one_lt_A hp hgt
  · rcases le_or_gt p 1 with hp1 | hp1
    · apply case67_threePiece_quadratic_gas hp zero_lt_one hp1
      dsimp only
      left
      have hid : ((1 : ℝ) * p * (p + 1) + 1 ^ 2 * (p - 1) - (p + 1) ^ 2) ^ 2 -
          4 * (1 ^ 2 * (p + 1)) * (1 * (p + 1) ^ 2) = 4 - 4 * (p + 1) ^ 3 := by ring
      rw [hid]
      have : 1 < (p + 1) ^ 3 := by nlinarith
      linarith
    · apply case67_schwarzian_gas hp zero_lt_one (by norm_num; linarith)
      have hq := case67Eq_quad hp 1
      have hx : 0 < case67Eq p 1 := case67Eq_pos hp 1
      set u := 1 + case67Eq p 1
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hid : u ^ 4 - (p * u ^ 2 + 2 * (p + 1) * u + 3 * (p - 1)) =
          2 * u + (u ^ 2 + 2 * u + 3) * ((case67Eq p 1) ^ 2 + (1 - 1) * case67Eq p 1 - p) := by
        dsimp [u]; ring
      rw [hq, mul_zero, add_zero] at hid
      linarith

end Case67GlobalStability
