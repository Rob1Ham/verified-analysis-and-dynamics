import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Complete 5-Regime Classification and Stability of Positive Prime Two-Cycles for `x_{n+2} = x_n^2 + b x_{n+1}^6`

Establishes 100% in Lean 4 (with zero external symbolic scripts):
1. Positive existence of orbits for all `b, a, c > 0`.
2. Exact bijection between ordered positive prime two-cycles `(u, v)` (`0 < v < u`,
   `u = u^2 + b v^6`, `v = v^2 + b u^6`) and ratio roots `{w ∈ (0, 1) : f(w) = b}`, where
   `S_j(w) = ∑_{i < j} w^i`, `u(w) = S_7(w)/S_8(w)`, `v(w) = w S_7(w)/S_8(w)`,
   `f(w) = w S_8(w)^4 / S_7(w)^5`, and `f(1) = b_0 = 4096 / 16807`.
3. Exact derivative `f'(w) = (1 - w) S_8(w)^3 Q(w) / S_7(w)^6` (`HasDerivAt`), Descartes
   transformation `(1 + t)^{12} Q(t / (1 + t))` with a single sign change, unique fold root
   `w_* ∈ (0, 1)` of `Q(w) = 0`, certified rational brackets
   `0.5766279415 < w_* < 0.5766279416` and `0.25868852 < b_* < 0.25868854` (`b_* = f(w_*)`),
   and strict unimodality of `f` on `[0, 1]`.
4. Exact 5-regime count (`1, 1, 2, 1, 0`) of distinct positive prime two-cycles across all `b > 0`.
5. Complete Fréchet two-step Jacobian `DG_b(u, v)`, trace, determinant `4 u v > 0`, positive
   discriminant, characteristic-polynomial identity `P_w(1) = -(1 - w)^2 Q(w) / S_8(w)^2`,
   exact multiplier classification (`saddle`, `nonhyperbolic fold`, `repeller`), and nonlinear
   Lyapunov instability (super-exponential escape from arbitrarily close perturbations) across
   every positive prime two-cycle, including the nonhyperbolic fold at `b = b_*`.
-/

open Filter Topology Set Matrix Polynomial
noncomputable section

namespace PowerLaw26

/-! ## 1. Positive Orbit Existence -/

theorem positive_solution_exists {b a c : ℝ} (hb : 0 < b) (ha : 0 < a) (hc : 0 < c) :
    ∃ x : ℕ → ℝ, x 0 = a ∧ x 1 = c ∧
      (∀ n, 0 < x n) ∧
      (∀ n, x (n + 2) = x n ^ 2 + b * x (n + 1) ^ 6) := by
  let step : ℝ × ℝ → ℝ × ℝ := fun s => (s.2, s.1 ^ 2 + b * s.2 ^ 6)
  have hpos : ∀ n, 0 < (step^[n] (a, c)).1 ∧ 0 < (step^[n] (a, c)).2 := by
    intro n
    induction n with
    | zero => exact ⟨ha, hc⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      dsimp [step]
      have h1 := ih.1
      have h2 := ih.2
      exact ⟨h2, by positivity⟩
  let x : ℕ → ℝ := fun n => (step^[n] (a, c)).1
  have hx1 : ∀ n, x (n + 1) = (step^[n] (a, c)).2 := by
    intro n; simp only [x, Function.iterate_succ_apply', step]
  refine ⟨x, rfl, rfl, fun n => (hpos n).1, fun n => ?_⟩
  rw [show n + 2 = (n + 1) + 1 by omega, hx1 (n + 1), hx1 n]
  simp only [x, Function.iterate_succ_apply', step]

/-! ## 2. Polynomials `S_7`, `S_8`, `Q`, and Branch Function `f` -/

def S7 (w : ℝ) : ℝ := 1 + w + w^2 + w^3 + w^4 + w^5 + w^6

def S8 (w : ℝ) : ℝ := 1 + w + w^2 + w^3 + w^4 + w^5 + w^6 + w^7

def branchF (w : ℝ) : ℝ := w * S8 w ^ 4 / S7 w ^ 5

def uCoord (w : ℝ) : ℝ := S7 w / S8 w

def vCoord (w : ℝ) : ℝ := w * S7 w / S8 w

def b0 : ℝ := 4096 / 16807

def Q (w : ℝ) : ℝ :=
  w^12 + 2*w^11 + 2*w^10 - 5*w^8 - 14*w^7 - 28*w^6 - 14*w^5 - 5*w^4 + 2*w^2 + 2*w + 1

theorem one_le_S7 {w : ℝ} (hw : 0 ≤ w) : 1 ≤ S7 w := by
  unfold S7
  have p2 : 0 ≤ w^2 := by positivity
  have p3 : 0 ≤ w^3 := by positivity
  have p4 : 0 ≤ w^4 := by positivity
  have p5 : 0 ≤ w^5 := by positivity
  have p6 : 0 ≤ w^6 := by positivity
  linarith

theorem one_le_S8 {w : ℝ} (hw : 0 ≤ w) : 1 ≤ S8 w := by
  have h1 := one_le_S7 hw
  have hEq : S8 w = S7 w + w^7 := by unfold S8 S7; ring
  have p7 : 0 ≤ w^7 := by positivity
  linarith

theorem S7_pos {w : ℝ} (hw : 0 ≤ w) : 0 < S7 w := lt_of_lt_of_le zero_lt_one (one_le_S7 hw)

theorem S8_pos {w : ℝ} (hw : 0 ≤ w) : 0 < S8 w := lt_of_lt_of_le zero_lt_one (one_le_S8 hw)

theorem geom_S7 (w : ℝ) : (1 - w) * S7 w = 1 - w^7 := by unfold S7; ring

theorem geom_S8 (w : ℝ) : (1 - w) * S8 w = 1 - w^8 := by unfold S8; ring

theorem S8_sub_S7 (w : ℝ) : S8 w - S7 w = w^7 := by unfold S8 S7; ring

/-- Elimination from the two cycle equations, with `v = w * u`. -/
theorem ratio_identity {u w b : ℝ} (hu : 0 < u)
    (h1 : u = u^2 + b * (w * u)^6) (h2 : w * u = (w * u)^2 + b * u^6) :
    1 - u = w^7 * (1 - w * u) := by
  apply mul_left_cancel₀ (ne_of_gt hu)
  linear_combination h1 - w^6 * h2

/-- Forward parametrization: every `w ∈ (0, 1)` produces an ordered positive prime two-cycle
`0 < v(w) < u(w)` at `b = f(w) > 0`, with `2 u(w) > 1`. -/
theorem param_solves {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    0 < branchF w ∧
    0 < vCoord w ∧ vCoord w < uCoord w ∧
    1 / 2 < uCoord w ∧ uCoord w < 1 ∧
    uCoord w = uCoord w ^ 2 + branchF w * vCoord w ^ 6 ∧
    vCoord w = vCoord w ^ 2 + branchF w * uCoord w ^ 6 := by
  rcases hw with ⟨hw0, hw1⟩
  have hS7 := S7_pos hw0.le
  have hS8 := S8_pos hw0.le
  have hb : 0 < branchF w := by unfold branchF; positivity
  have hv : 0 < vCoord w := by unfold vCoord; positivity
  have hvu : vCoord w < uCoord w := by
    unfold vCoord uCoord
    have hu_pos : 0 < S7 w / S8 w := div_pos hS7 hS8
    have : w * S7 w / S8 w = w * (S7 w / S8 w) := by ring
    rw [this]
    nlinarith
  have hu_lt1 : uCoord w < 1 := by
    unfold uCoord
    rw [div_lt_one hS8]
    have : S8 w - S7 w = w^7 := S8_sub_S7 w
    have : 0 < w^7 := by positivity
    linarith
  have hu_gt_half : 1 / 2 < uCoord w := by
    unfold uCoord
    rw [div_lt_div_iff₀ (by norm_num) hS8]
    have hdiff : 1 * S8 w - 2 * S7 w = w^7 - S7 w := by
      have := S8_sub_S7 w; linarith
    have hw7 : w^7 < 1 := pow_lt_one₀ hw0.le hw1 (by norm_num)
    have h1S7 := one_le_S7 hw0.le
    linarith
  have heq1 : uCoord w = uCoord w ^ 2 + branchF w * vCoord w ^ 6 := by
    unfold uCoord vCoord branchF
    have hS8_eq : S8 w = S7 w + w^7 := by linarith [S8_sub_S7 w]
    field_simp [hS7.ne', hS8.ne']
    rw [hS8_eq]
  have heq2 : vCoord w = vCoord w ^ 2 + branchF w * uCoord w ^ 6 := by
    unfold uCoord vCoord branchF
    have hS8_eq : S8 w = S7 w + w^7 := by linarith [S8_sub_S7 w]
    field_simp [hS7.ne', hS8.ne']
    rw [hS8_eq]
    unfold S7
    ring
  exact ⟨hb, hv, hvu, hu_gt_half, hu_lt1, heq1, heq2⟩

/-- Converse parametrization: every ordered positive prime two-cycle `0 < v < u` for `b > 0`
has `w = v / u ∈ (0, 1)`, `u = uCoord w`, `v = vCoord w`, and `b = branchF w`. -/
theorem solves_imp_param {b u v : ℝ} (hv : 0 < v) (hvu : v < u)
    (h1 : u = u^2 + b * v^6) (h2 : v = v^2 + b * u^6) :
    let w := v / u
    w ∈ Ioo (0 : ℝ) 1 ∧ u = uCoord w ∧ v = vCoord w ∧ b = branchF w := by
  have hu : 0 < u := lt_trans hv hvu
  let w := v / u
  have hw0 : 0 < w := div_pos hv hu
  have hw1 : w < 1 := (div_lt_one hu).mpr hvu
  have hwu : w * u = v := div_mul_cancel₀ v hu.ne'
  have h1' : u = u^2 + b * (w * u)^6 := by rwa [hwu]
  have h2' : w * u = (w * u)^2 + b * u^6 := by rwa [hwu]
  have hrat := ratio_identity hu h1' h2'
  have hu_lin : u * (1 - w^8) = 1 - w^7 := by linear_combination -hrat
  have h1mw : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.ne'
  have hS7 := S7_pos hw0.le
  have hS8 := S8_pos hw0.le
  have hu_S : u * ((1 - w) * S8 w) = (1 - w) * S7 w := by
    rw [geom_S8, geom_S7]; exact hu_lin
  have hu_S' : u * S8 w = S7 w := mul_left_cancel₀ h1mw (by linear_combination hu_S)
  have hu_eq : u = uCoord w := by
    unfold uCoord
    exact (eq_div_iff hS8.ne').mpr hu_S'
  have hv_eq : v = vCoord w := by
    rw [← hwu, hu_eq]; unfold vCoord uCoord; ring
  have hb_eq : b = branchF w := by
    have hv6 : v ^ 6 ≠ 0 := pow_ne_zero 6 hv.ne'
    have hb_raw : b * v ^ 6 = u - u ^ 2 := by linarith [h1]
    have hb_div : b = (u - u ^ 2) / v ^ 6 := (eq_div_iff hv6).mpr hb_raw
    rw [hb_div, hu_eq, hv_eq]
    unfold uCoord vCoord branchF
    have hS8_eq : S8 w = S7 w + w^7 := by linarith [S8_sub_S7 w]
    field_simp [hw0.ne', hS7.ne', hS8.ne']
    rw [hS8_eq]; ring
  exact ⟨⟨hw0, hw1⟩, hu_eq, hv_eq, hb_eq⟩

/-- Injectivity of `w ↦ (uCoord w, vCoord w)` on `[0, ∞)`. -/
theorem param_injective {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁)
    (heq : (uCoord w₁, vCoord w₁) = (uCoord w₂, vCoord w₂)) : w₁ = w₂ := by
  injection heq with hu hv
  have hS7 := (S7_pos hw₁).ne'
  have hS8 := (S8_pos hw₁).ne'
  have hu_pos : uCoord w₁ ≠ 0 := div_ne_zero hS7 hS8
  have hw1 : vCoord w₁ / uCoord w₁ = w₁ := by
    unfold vCoord uCoord; field_simp [hS7, hS8]
  have hw2_pos : uCoord w₂ ≠ 0 := hu ▸ hu_pos
  have hw2 : vCoord w₂ / uCoord w₂ = w₂ := by
    unfold vCoord uCoord at hw2_pos ⊢
    have h7 : S7 w₂ ≠ 0 := fun h => hw2_pos (by simp [h])
    have h8 : S8 w₂ ≠ 0 := fun h => hw2_pos (by simp [h])
    field_simp [h7, h8]
  rw [← hw1, ← hw2, hu, hv]

theorem branchF_zero : branchF 0 = 0 := by norm_num [branchF, S7, S8]

theorem branchF_one : branchF 1 = b0 := by norm_num [branchF, S7, S8, b0]

/-- At `b = b_0 = 4096/16807`, the limiting pair `u(1) = v(1) = 7/8` is the positive equilibrium. -/
theorem b0_equilibrium_collision :
    uCoord 1 = 7 / 8 ∧ vCoord 1 = 7 / 8 ∧
    (7 / 8 : ℝ) = (7 / 8 : ℝ) ^ 2 + b0 * (7 / 8 : ℝ) ^ 6 := by
  norm_num [uCoord, vCoord, S7, S8, b0]

/-! ## 3. Exact Derivative `f'(w)`, Descartes Transform, Unique Fold Root `w_*`, and Unimodality -/

def dS7 (w : ℝ) : ℝ := 1 + 2*w + 3*w^2 + 4*w^3 + 5*w^4 + 6*w^5

def dS8 (w : ℝ) : ℝ := 1 + 2*w + 3*w^2 + 4*w^3 + 5*w^4 + 6*w^5 + 7*w^6

theorem hasDerivAt_S7 (w : ℝ) : HasDerivAt S7 (dS7 w) w := by
  unfold S7 dS7
  have h1 : HasDerivAt (fun x : ℝ => x) 1 w := hasDerivAt_id w
  have h2 : HasDerivAt (fun x : ℝ => x^2) (2 * w^(2-1)) w := hasDerivAt_pow 2 w
  have h3 : HasDerivAt (fun x : ℝ => x^3) (3 * w^(3-1)) w := hasDerivAt_pow 3 w
  have h4 : HasDerivAt (fun x : ℝ => x^4) (4 * w^(4-1)) w := hasDerivAt_pow 4 w
  have h5 : HasDerivAt (fun x : ℝ => x^5) (5 * w^(5-1)) w := hasDerivAt_pow 5 w
  have h6 : HasDerivAt (fun x : ℝ => x^6) (6 * w^(6-1)) w := hasDerivAt_pow 6 w
  have hsum := ((((((hasDerivAt_const w (1 : ℝ)).add h1).add h2).add h3).add h4).add h5).add h6
  refine hsum.congr_deriv ?_
  ring

theorem hasDerivAt_S8 (w : ℝ) : HasDerivAt S8 (dS8 w) w := by
  have hEq : S8 = fun x => S7 x + x^7 := by ext x; unfold S8 S7; ring
  rw [hEq]
  have h7 : HasDerivAt (fun x : ℝ => x^7) (7 * w^(7-1)) w := hasDerivAt_pow 7 w
  refine ((hasDerivAt_S7 w).add h7).congr_deriv ?_
  unfold dS8 dS7; ring

/-- Key polynomial identity behind `f'(w) = (1 - w) S_8(w)^3 Q(w) / S_7(w)^6`. -/
theorem branchF_deriv_numer_identity (w : ℝ) :
    (S8 w + 4 * w * dS8 w) * S7 w - 5 * w * S8 w * dS7 w = (1 - w) * Q w := by
  unfold S8 dS8 S7 dS7 Q
  ring

/-- **Exact derivative of `branchF`:** `f'(w) = (1 - w) S_8(w)^3 Q(w) / S_7(w)^6`. -/
theorem hasDerivAt_branchF {w : ℝ} (hS7 : S7 w ≠ 0) :
    HasDerivAt branchF ((1 - w) * S8 w ^ 3 * Q w / S7 w ^ 6) w := by
  unfold branchF
  have hw_id : HasDerivAt (fun x : ℝ => x) 1 w := hasDerivAt_id w
  have h8_pow : HasDerivAt (fun x : ℝ => S8 x ^ 4) (4 * S8 w ^ (4 - 1) * dS8 w) w :=
    (hasDerivAt_S8 w).pow 4
  have h7_pow : HasDerivAt (fun x : ℝ => S7 x ^ 5) (5 * S7 w ^ (5 - 1) * dS7 w) w :=
    (hasDerivAt_S7 w).pow 5
  have hnum := hw_id.mul h8_pow
  have h7_ne : S7 w ^ 5 ≠ 0 := pow_ne_zero 5 hS7
  have hdiv := hnum.div h7_pow h7_ne
  refine hdiv.congr_deriv ?_
  dsimp
  have hkey := branchF_deriv_numer_identity w
  have hcalc :
      ((1 * S8 w ^ 4 + w * (4 * S8 w ^ (4 - 1) * dS8 w)) * S7 w ^ 5 -
        w * S8 w ^ 4 * (5 * S7 w ^ (5 - 1) * dS7 w)) =
      S8 w ^ 3 * S7 w ^ 4 * ((S8 w + 4 * w * dS8 w) * S7 w - 5 * w * S8 w * dS7 w) := by ring
  rw [hcalc, hkey]
  field_simp [hS7]

/-- **Exact Descartes transformation of `Q` under `w = t / (1 + t)`:**
`(1 + t)^{12} Q(t / (1 + t))` has descending coefficients
`[-56, -336, -756, -700, 240, 1464, 2002, 1638, 910, 350, 90, 14, 1]` (one sign change). -/
theorem descartes_transform_Q {t : ℝ} (ht : 1 + t ≠ 0) :
    (1 + t)^12 * Q (t / (1 + t)) =
      -56*t^12 - 336*t^11 - 756*t^10 - 700*t^9 + 240*t^8 + 1464*t^7 +
      2002*t^6 + 1638*t^5 + 910*t^4 + 350*t^3 + 90*t^2 + 14*t + 1 := by
  unfold Q
  field_simp [ht]
  ring

private def rising (t : ℝ) : ℝ := 56*t^4 + 336*t^3 + 756*t^2 + 700*t

private def falling (t : ℝ) : ℝ :=
  240 + 1464*t + 2002*t^2 + 1638*t^3 + 910*t^4 + 350*t^5 + 90*t^6 + 14*t^7 + t^8

private theorem ratio_increasing {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    rising x - falling (x⁻¹) < rising y - falling (y⁻¹) := by
  have hy : 0 < y := lt_trans hx hxy
  have hyi : 0 ≤ y⁻¹ := inv_nonneg.mpr hy.le
  have hi : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx hxy.le
  have h1 : rising x < rising y := by unfold rising; gcongr
  have h2 : falling (y⁻¹) ≤ falling (x⁻¹) := by unfold falling; gcongr
  linarith

private theorem fold_transform {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    (rising (w / (1 - w)) - falling ((w / (1 - w))⁻¹)) * (w^8 * (1 - w)^4) = -Q w := by
  have h : 1 - w ≠ 0 := by linarith
  unfold rising falling Q
  field_simp [h, hw.ne']
  ring

private theorem at_most_one {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hxy : x < y) (hqx : Q x = 0) (hqy : Q y = 0) : False := by
  have transform_zero (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) (hz : Q w = 0) :
      rising (w / (1 - w)) - falling ((w / (1 - w))⁻¹) = 0 := by
    have h := fold_transform hw.1 hw.2
    rw [hz, neg_zero] at h
    apply (mul_eq_zero.mp h).resolve_right
    have := hw.1
    have : 0 < 1 - w := sub_pos.mpr hw.2
    positivity
  have hx0 := hx.1
  have dx : 0 < 1 - x := sub_pos.mpr hx.2
  have dy : 0 < 1 - y := sub_pos.mpr hy.2
  have hdiv : x / (1 - x) < y / (1 - y) := by
    rw [div_lt_div_iff₀ dx dy]
    nlinarith
  have hlt := ratio_increasing (by positivity : 0 < x / (1 - x)) hdiv
  rw [transform_zero x hx hqx, transform_zero y hy hqy] at hlt
  exact hlt.false

/-- **Unique interior fold root:** `Q` has a unique zero in `(0, 1)`. -/
theorem unique_fold_root : ∃! w : ℝ, w ∈ Ioo (0 : ℝ) 1 ∧ Q w = 0 := by
  have hc : Continuous Q := by unfold Q; fun_prop
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (Q 1) (Q 0) by constructor <;> norm_num [Q])
  have interior : x ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne hx.1 (by rintro rfl; norm_num [Q] at hz)
    · exact lt_of_le_of_ne hx.2 (by rintro rfl; norm_num [Q] at hz)
  refine ⟨x, ⟨interior, hz⟩, ?_⟩
  rintro y ⟨hy, hqy⟩
  exact le_antisymm (le_of_not_gt (fun h => at_most_one interior hy h hz hqy))
    (le_of_not_gt (fun h => at_most_one hy interior h hqy hz))

/-- The unique root `w_* ∈ (0, 1)` of `Q(w) = 0`. -/
def wStar : ℝ := Classical.choose unique_fold_root.exists

/-- The fold parameter value `b_* = f(w_*)`. -/
def bStar : ℝ := branchF wStar

theorem wStar_spec : wStar ∈ Ioo (0 : ℝ) 1 ∧ Q wStar = 0 :=
  Classical.choose_spec unique_fold_root.exists

theorem wStar_unique {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (hQ : Q w = 0) : w = wStar := by
  obtain ⟨x, hx, huniq⟩ := unique_fold_root
  exact (huniq w ⟨hw, hQ⟩).trans (huniq wStar wStar_spec).symm

/-- Exact sign profile of `Q` across `(0, 1)`: `Q > 0` on `(0, w_*)` and `Q < 0` on `(w_*, 1)`. -/
theorem Q_pos_of_lt_wStar {w : ℝ} (hw0 : 0 ≤ w) (hw : w < wStar) : 0 < Q w := by
  rcases eq_or_lt_of_le hw0 with rfl | hw_pos
  · norm_num [Q]
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with hzero | hneg
    · have heq := wStar_unique ⟨hw_pos, lt_trans hw wStar_spec.1.2⟩ hzero
      linarith
    · have hc : Continuous Q := by unfold Q; fun_prop
      obtain ⟨z, hz, hQz⟩ := intermediate_value_Icc' hw_pos.le hc.continuousOn
        (show (0 : ℝ) ∈ Icc (Q w) (Q 0) by refine ⟨hneg.le, ?_⟩; norm_num [Q])
      have hz0 : 0 < z := lt_of_le_of_ne hz.1 (by rintro rfl; norm_num [Q] at hQz)
      have hz1 : z < 1 := lt_of_le_of_lt hz.2 (lt_trans hw wStar_spec.1.2)
      have heq := wStar_unique ⟨hz0, hz1⟩ hQz
      linarith [hz.2]

theorem Q_neg_of_gt_wStar {w : ℝ} (hw : wStar < w) (hw1 : w ≤ 1) : Q w < 0 := by
  rcases eq_or_lt_of_le hw1 with rfl | hw_lt1
  · norm_num [Q]
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hzero | hpos
    · have heq := wStar_unique ⟨lt_trans wStar_spec.1.1 hw, hw_lt1⟩ hzero.symm
      linarith
    · have hc : Continuous Q := by unfold Q; fun_prop
      obtain ⟨z, hz, hQz⟩ := intermediate_value_Icc' hw_lt1.le hc.continuousOn
        (show (0 : ℝ) ∈ Icc (Q 1) (Q w) by refine ⟨?_, hpos.le⟩; norm_num [Q])
      have hz0 : 0 < z := lt_trans wStar_spec.1.1 (lt_of_lt_of_le hw hz.1)
      have hz1 : z < 1 := lt_of_le_of_ne hz.2 (by rintro rfl; norm_num [Q] at hQz)
      have heq := wStar_unique ⟨hz0, hz1⟩ hQz
      linarith [hz.1]

/-- **Certified 10-digit rational enclosure of `w_*` and 8-digit enclosure of `b_*`.** -/
theorem wStar_and_bStar_brackets :
    (5766279415 / 10000000000 : ℝ) < wStar ∧
    wStar < (5766279416 / 10000000000 : ℝ) ∧
    (25868852 / 100000000 : ℝ) < bStar ∧
    bStar < (25868854 / 100000000 : ℝ) := by
  set wL : ℝ := 5766279415 / 10000000000
  set wR : ℝ := 5766279416 / 10000000000
  have hQL : 0 < Q wL := by norm_num [Q, wL]
  have hQR : Q wR < 0 := by norm_num [Q, wR]
  have hwL_lt : wL < wStar := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have h0 := wStar_spec.2
      rw [heq] at h0
      linarith
    · linarith [Q_neg_of_gt_wStar hgt (by norm_num [wL])]
  have hwR_gt : wStar < wR := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 := wStar_spec.2
      rw [← heq] at h0
      linarith
    · linarith [Q_pos_of_lt_wStar (by norm_num [wR]) hlt]
  have hwL_pos : 0 < wL := by norm_num [wL]
  have hw_pos : 0 < wStar := wStar_spec.1.1
  have hS7L_le : S7 wL ≤ S7 wStar := by
    unfold S7; gcongr
  have hS7_leR : S7 wStar ≤ S7 wR := by
    unfold S7; gcongr
  have hS8L_le : S8 wL ≤ S8 wStar := by
    unfold S8; gcongr
  have hS8_leR : S8 wStar ≤ S8 wR := by
    unfold S8; gcongr
  have hS7L_pos : 0 < S7 wL := S7_pos hwL_pos.le
  have hS7_pos : 0 < S7 wStar := S7_pos hw_pos.le
  have hS7R_pos : 0 < S7 wR := S7_pos (by norm_num [wR])
  have hS8L_pos : 0 < S8 wL := S8_pos hwL_pos.le
  have hS8_pos : 0 < S8 wStar := S8_pos hw_pos.le
  have hb_lo : wL * S8 wL ^ 4 / S7 wR ^ 5 ≤ bStar := by
    unfold bStar branchF
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact mul_le_mul hwL_lt.le (pow_le_pow_left₀ hS8L_pos.le hS8L_le 4) (by positivity) hw_pos.le
    · exact pow_le_pow_left₀ hS7_pos.le hS7_leR 5
  have hb_hi : bStar ≤ wR * S8 wR ^ 4 / S7 wL ^ 5 := by
    unfold bStar branchF
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact mul_le_mul hwR_gt.le (pow_le_pow_left₀ hS8_pos.le hS8_leR 4) (by positivity) (by positivity)
    · exact pow_le_pow_left₀ hS7L_pos.le hS7L_le 5
  have hnum_lo : (25868852 / 100000000 : ℝ) < wL * S8 wL ^ 4 / S7 wR ^ 5 := by
    norm_num [wL, wR, S7, S8]
  have hnum_hi : wR * S8 wR ^ 4 / S7 wL ^ 5 < (25868854 / 100000000 : ℝ) := by
    norm_num [wL, wR, S7, S8]
  exact ⟨hwL_lt, hwR_gt, lt_of_lt_of_le hnum_lo hb_lo, lt_of_le_of_lt hb_hi hnum_hi⟩

theorem continuousOn_branchF_unit : ContinuousOn branchF (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_branchF (S7_pos hw.1).ne').continuousAt.continuousWithinAt

/-- **Strict unimodality of `branchF`:** strictly increasing on `[0, w_*]` and strictly decreasing
on `[w_*, 1]`. -/
theorem strictMonoOn_branchF_left : StrictMonoOn branchF (Icc 0 wStar) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 wStar)
  · exact continuousOn_branchF_unit.mono (Icc_subset_Icc_right wStar_spec.1.2.le)
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_branchF (S7_pos hw.1.le).ne').deriv]
    have h1mw : 0 < 1 - w := by linarith [hw.2, wStar_spec.1.2]
    have hS8 : 0 < S8 w := S8_pos hw.1.le
    have hS7 : 0 < S7 w := S7_pos hw.1.le
    have hQ : 0 < Q w := Q_pos_of_lt_wStar hw.1.le hw.2
    positivity

theorem strictAntiOn_branchF_right : StrictAntiOn branchF (Icc wStar 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc wStar 1)
  · exact continuousOn_branchF_unit.mono (Icc_subset_Icc_left wStar_spec.1.1.le)
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_branchF (S7_pos (lt_trans wStar_spec.1.1 hw.1).le).ne').deriv]
    have h1mw : 0 < 1 - w := sub_pos.mpr hw.2
    have hS8 : 0 < S8 w := S8_pos (lt_trans wStar_spec.1.1 hw.1).le
    have hS7 : 0 < S7 w := S7_pos (lt_trans wStar_spec.1.1 hw.1).le
    have hQ : Q w < 0 := Q_neg_of_gt_wStar hw.1 hw.2.le
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos h1mw (pow_pos hS8 3)) hQ)
      (pow_pos hS7 6)

theorem b0_lt_bStar : b0 < bStar := by
  rw [← branchF_one, show bStar = branchF wStar from rfl]
  exact strictAntiOn_branchF_right ⟨le_rfl, wStar_spec.1.2.le⟩ ⟨wStar_spec.1.2.le, le_rfl⟩ wStar_spec.1.2

/-! ## 4. Complete 5-Regime Classification of Positive Prime Two-Cycles (`1, 1, 2, 1, 0`) -/

/-- Set of ordered positive prime two-cycles `(u, v)` (`0 < v < u`) for parameter `b`. -/
def OrderedPrimeTwoCycles (b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 = p.1^2 + b * p.2^6 ∧ p.2 = p.2^2 + b * p.1^6}

/-- Root-finding helper on `(0, w_*)` for `0 < b < b_*`. -/
theorem exists_unique_left_branch {b : ℝ} (hb0 : 0 < b) (hb_lt : b < bStar) :
    ∃! w : ℝ, w ∈ Ioo 0 wStar ∧ branchF w = b := by
  have hwS_pos : 0 ≤ wStar := wStar_spec.1.1.le
  have hcont : ContinuousOn branchF (Icc 0 wStar) :=
    continuousOn_branchF_unit.mono (Icc_subset_Icc_right wStar_spec.1.2.le)
  obtain ⟨w, hw_mem, hfw⟩ := intermediate_value_Icc hwS_pos hcont
    (show b ∈ Icc (branchF 0) (branchF wStar) by
      rw [branchF_zero]; exact ⟨hb0.le, hb_lt.le⟩)
  have hw_gt0 : 0 < w := lt_of_le_of_ne hw_mem.1 (by rintro rfl; rw [branchF_zero] at hfw; linarith)
  have hw_ltS : w < wStar := lt_of_le_of_ne hw_mem.2 (by rintro rfl; exact hb_lt.ne hfw.symm)
  refine ⟨w, ⟨⟨hw_gt0, hw_ltS⟩, hfw⟩, ?_⟩
  rintro w' ⟨hw'_mem, hfw'⟩
  exact strictMonoOn_branchF_left.injOn ⟨hw'_mem.1.le, hw'_mem.2.le⟩ ⟨hw_gt0.le, hw_ltS.le⟩
    (hfw'.trans hfw.symm)

/-- Root-finding helper on `(w_*, 1)` for `b_0 < b < b_*`. -/
theorem exists_unique_right_branch {b : ℝ} (hb_gt : b0 < b) (hb_lt : b < bStar) :
    ∃! w : ℝ, w ∈ Ioo wStar 1 ∧ branchF w = b := by
  have hwS_le1 : wStar ≤ 1 := wStar_spec.1.2.le
  have hcont : ContinuousOn branchF (Icc wStar 1) :=
    continuousOn_branchF_unit.mono (Icc_subset_Icc_left wStar_spec.1.1.le)
  obtain ⟨w, hw_mem, hfw⟩ := intermediate_value_Icc' hwS_le1 hcont
    (show b ∈ Icc (branchF 1) (branchF wStar) by
      rw [branchF_one]; exact ⟨hb_gt.le, hb_lt.le⟩)
  have hw_gtS : wStar < w := lt_of_le_of_ne hw_mem.1 (by rintro rfl; exact hb_lt.ne hfw.symm)
  have hw_lt1 : w < 1 := lt_of_le_of_ne hw_mem.2 (by rintro rfl; rw [branchF_one] at hfw; linarith)
  refine ⟨w, ⟨⟨hw_gtS, hw_lt1⟩, hfw⟩, ?_⟩
  rintro w' ⟨hw'_mem, hfw'⟩
  exact strictAntiOn_branchF_right.injOn ⟨hw'_mem.1.le, hw'_mem.2.le⟩ ⟨hw_gtS.le, hw_lt1.le⟩
    (hfw'.trans hfw.symm)

/-- **Complete 5-Regime Count of Ordered Positive Prime Two-Cycles (`1, 1, 2, 1, 0`):**
1. `0 < b < b_0`: `1` cycle (`v / u ∈ (0, w_*)`),
2. `b = b_0`: `1` cycle (`v / u ∈ (0, w_*)`),
3. `b_0 < b < b_*`: `2` distinct cycles (`v₁ / u₁ < w_* < v₂ / u₂`),
4. `b = b_*`: `1` cycle (`v / u = w_*`),
5. `b > b_*`: `0` cycles. -/
theorem five_regime_classification :
    (∀ b : ℝ, 0 < b → b < b0 →
      (OrderedPrimeTwoCycles b).ncard = 1 ∧
      ∃ p, OrderedPrimeTwoCycles b = {p} ∧ p.2 / p.1 ∈ Ioo 0 wStar) ∧
    ((OrderedPrimeTwoCycles b0).ncard = 1 ∧
      ∃ p, OrderedPrimeTwoCycles b0 = {p} ∧ p.2 / p.1 ∈ Ioo 0 wStar) ∧
    (∀ b : ℝ, b0 < b → b < bStar →
      (OrderedPrimeTwoCycles b).ncard = 2 ∧
      ∃ p₁ p₂, p₁ ≠ p₂ ∧ p₁.2 / p₁.1 ∈ Ioo 0 wStar ∧ p₂.2 / p₂.1 ∈ Ioo wStar 1 ∧
        OrderedPrimeTwoCycles b = {p₁, p₂}) ∧
    ((OrderedPrimeTwoCycles bStar).ncard = 1 ∧
      OrderedPrimeTwoCycles bStar = {(uCoord wStar, vCoord wStar)}) ∧
    (∀ b : ℝ, bStar < b →
      (OrderedPrimeTwoCycles b).ncard = 0 ∧ OrderedPrimeTwoCycles b = ∅) := by
  have single_below_or_at_b0 : ∀ b : ℝ, 0 < b → b ≤ b0 →
      (OrderedPrimeTwoCycles b).ncard = 1 ∧
      ∃ p, OrderedPrimeTwoCycles b = {p} ∧ p.2 / p.1 ∈ Ioo 0 wStar := by
    intro b hb0 hble
    have hb_lt : b < bStar := lt_of_le_of_lt hble b0_lt_bStar
    obtain ⟨w, ⟨hw_mem, hfw⟩, hw_uniq⟩ := exists_unique_left_branch hb0 hb_lt
    let p₀ : ℝ × ℝ := (uCoord w, vCoord w)
    have hw_Ioo01 : w ∈ Ioo (0 : ℝ) 1 := ⟨hw_mem.1, lt_trans hw_mem.2 wStar_spec.1.2⟩
    obtain ⟨_, hv0, hvu, _, _, heq1, heq2⟩ := param_solves hw_Ioo01
    have hp₀_mem : p₀ ∈ OrderedPrimeTwoCycles b := by
      dsimp [OrderedPrimeTwoCycles, p₀]
      rw [← hfw]
      exact ⟨hv0, hvu, heq1, heq2⟩
    have hset : OrderedPrimeTwoCycles b = {p₀} := by
      ext p
      simp only [mem_singleton_iff]
      constructor
      · intro hp
        rcases hp with ⟨hp2, hp21, hp_eq1, hp_eq2⟩
        obtain ⟨hw', hu', hv', hb'⟩ := solves_imp_param hp2 hp21 hp_eq1 hp_eq2
        have hw'_lt : p.2 / p.1 < wStar := by
          by_contra hge
          push Not at hge
          have hb_gt : b0 < branchF (p.2 / p.1) := by
            rw [← branchF_one]
            exact strictAntiOn_branchF_right ⟨hge, hw'.2.le⟩ ⟨wStar_spec.1.2.le, le_rfl⟩ hw'.2
          linarith [hb']
        have hw_eq : p.2 / p.1 = w := hw_uniq (p.2 / p.1) ⟨⟨hw'.1, hw'_lt⟩, hb'.symm⟩
        rw [hw_eq] at hu' hv'
        exact Prod.ext hu' hv'
      · rintro rfl; exact hp₀_mem
    have hratio : p₀.2 / p₀.1 = w := by
      dsimp [p₀, uCoord, vCoord]
      have h7 := (S7_pos hw_mem.1.le).ne'
      have h8 := (S8_pos hw_mem.1.le).ne'
      field_simp [h7, h8]
    refine ⟨by rw [hset, Set.ncard_singleton], p₀, hset, ?_⟩
    rwa [hratio]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Regime 1: `0 < b < b_0`
    intro b hb0 hblt
    exact single_below_or_at_b0 b hb0 hblt.le
  · -- Regime 2: `b = b_0`
    exact single_below_or_at_b0 b0 (by norm_num [b0]) le_rfl
  · -- Regime 3: `b_0 < b < b_*`
    intro b hb_gt hb_lt
    have hb0_pos : 0 < b := lt_trans (by norm_num [b0]) hb_gt
    obtain ⟨w₁, ⟨hw₁_mem, hfw₁⟩, hw₁_uniq⟩ := exists_unique_left_branch hb0_pos hb_lt
    obtain ⟨w₂, ⟨hw₂_mem, hfw₂⟩, hw₂_uniq⟩ := exists_unique_right_branch hb_gt hb_lt
    let p₁ : ℝ × ℝ := (uCoord w₁, vCoord w₁)
    let p₂ : ℝ × ℝ := (uCoord w₂, vCoord w₂)
    have hw₁_01 : w₁ ∈ Ioo (0 : ℝ) 1 := ⟨hw₁_mem.1, lt_trans hw₁_mem.2 wStar_spec.1.2⟩
    have hw₂_01 : w₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans wStar_spec.1.1 hw₂_mem.1, hw₂_mem.2⟩
    have hp₁_mem : p₁ ∈ OrderedPrimeTwoCycles b := by
      obtain ⟨_, hv0, hvu, _, _, e1, e2⟩ := param_solves hw₁_01
      dsimp [OrderedPrimeTwoCycles, p₁]; rw [← hfw₁]; exact ⟨hv0, hvu, e1, e2⟩
    have hp₂_mem : p₂ ∈ OrderedPrimeTwoCycles b := by
      obtain ⟨_, hv0, hvu, _, _, e1, e2⟩ := param_solves hw₂_01
      dsimp [OrderedPrimeTwoCycles, p₂]; rw [← hfw₂]; exact ⟨hv0, hvu, e1, e2⟩
    have hp_ne : p₁ ≠ p₂ := by
      intro heq
      have hw_eq := param_injective hw₁_01.1.le heq
      linarith [hw₁_mem.2, hw₂_mem.1]
    have hset : OrderedPrimeTwoCycles b = {p₁, p₂} := by
      ext p
      simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hp2, hp21, e1, e2⟩
        obtain ⟨hw', hu', hv', hb'⟩ := solves_imp_param hp2 hp21 e1 e2
        rcases lt_trichotomy (p.2 / p.1) wStar with hlt | heq | hgt
        · left
          have hw_eq := hw₁_uniq (p.2 / p.1) ⟨⟨hw'.1, hlt⟩, hb'.symm⟩
          rw [hw_eq] at hu' hv'
          exact Prod.ext hu' hv'
        · exfalso
          rw [heq] at hb'
          exact hb_lt.ne hb'
        · right
          have hw_eq := hw₂_uniq (p.2 / p.1) ⟨⟨hgt, hw'.2⟩, hb'.symm⟩
          rw [hw_eq] at hu' hv'
          exact Prod.ext hu' hv'
      · rintro (rfl | rfl)
        · exact hp₁_mem
        · exact hp₂_mem
    have hr1 : p₁.2 / p₁.1 = w₁ := by
      dsimp [p₁, uCoord, vCoord]
      field_simp [(S7_pos hw₁_01.1.le).ne', (S8_pos hw₁_01.1.le).ne']
    have hr2 : p₂.2 / p₂.1 = w₂ := by
      dsimp [p₂, uCoord, vCoord]
      field_simp [(S7_pos hw₂_01.1.le).ne', (S8_pos hw₂_01.1.le).ne']
    have hncard : (OrderedPrimeTwoCycles b).ncard = 2 := by
      rw [hset, Set.ncard_pair hp_ne]
    exact ⟨hncard, p₁, p₂, hp_ne, hr1 ▸ hw₁_mem, hr2 ▸ hw₂_mem, hset⟩
  · -- Regime 4: `b = b_*`
    let pS : ℝ × ℝ := (uCoord wStar, vCoord wStar)
    obtain ⟨_, hv0, hvu, _, _, e1, e2⟩ := param_solves wStar_spec.1
    have hpS_mem : pS ∈ OrderedPrimeTwoCycles bStar := ⟨hv0, hvu, e1, e2⟩
    have hset : OrderedPrimeTwoCycles bStar = {pS} := by
      ext p
      simp only [mem_singleton_iff]
      constructor
      · rintro ⟨hp2, hp21, eq1, eq2⟩
        obtain ⟨hw', hu', hv', hb'⟩ := solves_imp_param hp2 hp21 eq1 eq2
        have hw_eq : p.2 / p.1 = wStar := by
          rcases lt_trichotomy (p.2 / p.1) wStar with hlt | heq | hgt
          · exfalso
            have := strictMonoOn_branchF_left ⟨hw'.1.le, hlt.le⟩ ⟨wStar_spec.1.1.le, le_rfl⟩ hlt
            linarith [hb', show bStar = branchF wStar from rfl]
          · exact heq
          · exfalso
            have := strictAntiOn_branchF_right ⟨le_rfl, wStar_spec.1.2.le⟩ ⟨hgt.le, hw'.2.le⟩ hgt
            linarith [hb', show bStar = branchF wStar from rfl]
        rw [hw_eq] at hu' hv'
        exact Prod.ext hu' hv'
      · rintro rfl; exact hpS_mem
    exact ⟨by rw [hset, Set.ncard_singleton], hset⟩
  · -- Regime 5: `b > b_*`
    intro b hb_gt
    have hset : OrderedPrimeTwoCycles b = ∅ := by
      ext p
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨hp2, hp21, eq1, eq2⟩
      obtain ⟨hw', _, _, hb'⟩ := solves_imp_param hp2 hp21 eq1 eq2
      rcases le_total (p.2 / p.1) wStar with hle | hge
      · have hle_max : branchF (p.2 / p.1) ≤ bStar :=
          strictMonoOn_branchF_left.monotoneOn ⟨hw'.1.le, hle⟩ ⟨wStar_spec.1.1.le, le_rfl⟩ hle
        linarith [hb']
      · have hle_max : branchF (p.2 / p.1) ≤ bStar :=
          strictAntiOn_branchF_right.antitoneOn ⟨le_rfl, wStar_spec.1.2.le⟩ ⟨hge, hw'.2.le⟩ hge
        linarith [hb']
    exact ⟨by rw [hset, Set.ncard_empty], hset⟩

/-! ## 5. Complete Two-Step Jacobian, Multiplier Classification, and Nonlinear Instability -/

/-- One-step planar map `F_b(x₀, x₁) = (x₁, x₀² + b x₁⁶)`. -/
def oneStepMap (b : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, x 0 ^ 2 + b * x 1 ^ 6]

/-- Second iterate `G_b = F_b ∘ F_b`: `G_b(x₀, x₁) = (x₀² + b x₁⁶, x₁² + b (x₀² + b x₁⁶)⁶)`. -/
def twoStepMap (b : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2 + b * x 1 ^ 6, x 1 ^ 2 + b * (x 0 ^ 2 + b * x 1 ^ 6) ^ 6]

theorem twoStepMap_eq_comp (b : ℝ) : twoStepMap b = oneStepMap b ∘ oneStepMap b := by
  ext x i
  fin_cases i <;> rfl

/-- Explicit `2 × 2` Jacobian matrix of `G_b` at a two-cycle `(u, v)` (`where u = u² + b v⁶`). -/
def twoStepJac (b u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * u, 6 * b * v ^ 5;
     12 * b * u ^ 6, 2 * v + 36 * b ^ 2 * (u * v) ^ 5]

abbrev proj2CLM (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j

/-- Explicit `2 × 2` Jacobian matrix of `oneStepMap b` at `x = (x₀, x₁)`. -/
def oneStepJac (b : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1;
     2 * x 0, 6 * b * (x 1) ^ 5]

theorem hasFDerivAt_sq_coord0 (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2) ((2 * x 0) • proj2CLM 0) x := by
  have h := (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x (proj2CLM 0).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]

theorem hasFDerivAt_pow6_coord1 (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ => y 1 ^ 6) ((6 * x 1 ^ 5) • proj2CLM 1) x := by
  have h := (hasDerivAt_pow 6 (x 1)).comp_hasFDerivAt x (proj2CLM 1).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]

theorem hasFDerivAt_oneStepMap (b : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (oneStepMap b)
      (Matrix.toLin' (oneStepJac b x)).toContinuousLinearMap x := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (Matrix.toLin' (oneStepJac b x)).toContinuousLinearMap
  have hrow1 := (hasFDerivAt_sq_coord0 x).add ((hasFDerivAt_pow6_coord1 x).const_mul b)
  change HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2 + b * y 1 ^ 6) _ x at hrow1
  have hpi : HasFDerivAt (fun y i => oneStepMap b y i)
      (ContinuousLinearMap.pi fun i => (proj2CLM i).comp L) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · refine ((proj2CLM 1).hasFDerivAt (x := x)).congr_fderiv ?_
      ext v
      simp [L, oneStepJac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    · dsimp [oneStepMap]
      refine hrow1.congr_fderiv ?_
      ext v
      simp [L, oneStepJac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, smul_eq_mul]
      ring
  exact hpi.congr_fderiv (by ext v i; rfl)

/-- Fréchet differentiability of `twoStepMap b` at any two-cycle `![u, v]` solving `u = u² + b v⁶`. -/
theorem hasFDerivAt_twoStepMap {b u v : ℝ} (h1 : u = u^2 + b * v^6) :
    HasFDerivAt (twoStepMap b)
      (Matrix.toLin' (twoStepJac b u v)).toContinuousLinearMap ![u, v] := by
  let x0 : Fin 2 → ℝ := ![u, v]
  let x1 : Fin 2 → ℝ := oneStepMap b x0
  have hx1_0 : x1 0 = v := rfl
  have hx1_1 : x1 1 = u := by dsimp [x1, x0, oneStepMap]; exact h1.symm
  have hcomp := (hasFDerivAt_oneStepMap b x1).comp x0 (hasFDerivAt_oneStepMap b x0)
  rw [← twoStepMap_eq_comp b] at hcomp
  refine hcomp.congr_fderiv ?_
  ext w i
  fin_cases i
  · simp [x0, hx1_0, hx1_1, oneStepJac, twoStepJac, Matrix.toLin'_apply,
      dotProduct, Fin.sum_univ_two]
  · simp [x0, hx1_0, hx1_1, oneStepJac, twoStepJac, Matrix.toLin'_apply,
      dotProduct, Fin.sum_univ_two]
    ring

theorem twoStepJac_trace_det (b u v : ℝ) :
    (twoStepJac b u v).trace = 2 * (u + v) + 36 * b ^ 2 * (u * v) ^ 5 ∧
    (twoStepJac b u v).det = 4 * u * v := by
  constructor
  · simp [twoStepJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  · simp [twoStepJac, Matrix.det_fin_two]; ring

theorem twoStepJac_charpoly (b u v : ℝ) :
    (twoStepJac b u v).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((twoStepJac b u v).trace) * Polynomial.X +
        Polynomial.C ((twoStepJac b u v).det) := by
  rw [Matrix.charpoly_fin_two]

/-- **Exact characteristic-polynomial identity at `μ = 1`:**
Along the prime two-cycle branch (`u = u(w), v = v(w), b = f(w)`, `w ∈ (0, 1)`),
`1 - trace(J) + det(J) = -(1 - w)^2 Q(w) / S_8(w)^2`. -/
theorem charpoly_at_one_identity {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    let u := uCoord w
    let v := vCoord w
    let b := branchF w
    let J := twoStepJac b u v
    1 - J.trace + J.det = -((1 - w) ^ 2 * Q w / S8 w ^ 2) := by
  intro u v b J
  obtain ⟨htr, hdet⟩ := twoStepJac_trace_det b u v
  rw [htr, hdet]
  have hS7 := (S7_pos hw.1.le).ne'
  have hS8 := (S8_pos hw.1.le).ne'
  -- Key cancellation: `b^2 * (u * v)^5 = w^7 / S8 w ^ 2`!
  have hcancel : b ^ 2 * (u * v) ^ 5 = w ^ 7 / S8 w ^ 2 := by
    dsimp [b, u, v, branchF, uCoord, vCoord]
    field_simp [hS7, hS8]
  have huv_sum : u + v = (1 + w) * S7 w / S8 w := by
    dsimp [u, v, uCoord, vCoord]; ring
  have huv_prod : u * v = w * S7 w ^ 2 / S8 w ^ 2 := by
    dsimp [u, v, uCoord, vCoord]; ring
  rw [mul_assoc 36, hcancel, huv_sum, mul_assoc 4, huv_prod]
  field_simp [hS8]
  unfold S7 S8 Q
  ring

/-- Complete two-step Jacobian eigenvalue classification across `(0, 1)`:
real distinct positive multipliers `0 < μ_small < μ_large` with `μ_large > 2 u(w) > 1`, satisfying
`0 < μ_small < 1` for `w ∈ (0, w_*)` (saddle), `μ_small = 1` at `w = w_*` (nonhyperbolic fold),
and `1 < μ_small` for `w ∈ (w_*, 1)` (repeller). -/
theorem branch_multiplier_classification {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    let u := uCoord w
    let v := vCoord w
    let b := branchF w
    let J := twoStepJac b u v
    ∃ μ_small μ_large : ℝ,
      J.charpoly = (Polynomial.X - Polynomial.C μ_small) * (Polynomial.X - Polynomial.C μ_large) ∧
      0 < μ_small ∧ μ_small < μ_large ∧
      1 < 2 * u ∧ 2 * u < μ_large ∧
      (w < wStar → μ_small < 1) ∧
      (w = wStar → μ_small = 1) ∧
      (wStar < w → 1 < μ_small) := by
  intro u v b J
  obtain ⟨hb, hv, hvu, hu_half, _, _, _⟩ := param_solves hw
  have hu : 0 < u := lt_trans hv hvu
  obtain ⟨htr, hdet⟩ := twoStepJac_trace_det b u v
  let τ := J.trace
  let Δ := J.det
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; rw [hdet]; positivity
  have hdisc_eq : τ ^ 2 - 4 * Δ =
      (2 * u - (2 * v + 36 * b ^ 2 * (u * v) ^ 5)) ^ 2 + 288 * b ^ 2 * u ^ 6 * v ^ 5 := by
    dsimp [τ, Δ]; rw [htr, hdet]; ring
  have hdisc_pos : 0 < τ ^ 2 - 4 * Δ := by
    rw [hdisc_eq]
    have hpos_term : 0 < 288 * b ^ 2 * u ^ 6 * v ^ 5 := by positivity
    linarith [sq_nonneg (2 * u - (2 * v + 36 * b ^ 2 * (u * v) ^ 5))]
  let s := Real.sqrt (τ ^ 2 - 4 * Δ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = τ ^ 2 - 4 * Δ := Real.sq_sqrt hdisc_pos.le
  let μ_small := (τ - s) / 2
  let μ_large := (τ + s) / 2
  have hsum : μ_small + μ_large = τ := by dsimp [μ_small, μ_large]; ring
  have hprod : μ_small * μ_large = Δ := by
    dsimp [μ_small, μ_large]
    have : (τ - s) * (τ + s) = τ ^ 2 - s ^ 2 := by ring
    linarith [hs_sq]
  have hlt : μ_small < μ_large := by dsimp [μ_small, μ_large]; linarith
  have hτ_pos : 0 < τ := by dsimp [τ]; rw [htr]; positivity
  have hs_lt_τ : s < τ := by
    have : s ^ 2 < τ ^ 2 := by linarith [hs_sq, hΔ_pos]
    nlinarith [hs_pos, hτ_pos]
  have hsmall_pos : 0 < μ_small := by dsimp [μ_small]; linarith
  -- Show `2 * u < μ_large` via `s > |2 * u - (2 * v + 36 * b^2 * (u * v)^5)|`
  have h2u_lt : 2 * u < μ_large := by
    let d := 2 * u - (2 * v + 36 * b ^ 2 * (u * v) ^ 5)
    have hd_lt : d ^ 2 < s ^ 2 := by
      rw [hs_sq, hdisc_eq]
      have : 0 < 288 * b ^ 2 * u ^ 6 * v ^ 5 := by positivity
      linarith
    have hd_lt_s : d < s := by nlinarith [hs_pos, sq_nonneg (s - d)]
    have hτ_d : τ + d = 4 * u := by dsimp [τ, d]; rw [htr]; ring
    dsimp [μ_large]
    linarith
  have h1_lt_2u : 1 < 2 * u := by linarith [hu_half]
  have h1_lt_large : 1 < μ_large := lt_trans h1_lt_2u h2u_lt
  have hP1 : (1 - μ_small) * (1 - μ_large) = -((1 - w) ^ 2 * Q w / S8 w ^ 2) := by
    have hexp : (1 - μ_small) * (1 - μ_large) = 1 - τ + Δ := by
      linear_combination -hsum + hprod
    rw [hexp]
    exact charpoly_at_one_identity hw
  have hchar : J.charpoly = (Polynomial.X - Polynomial.C μ_small) * (Polynomial.X - Polynomial.C μ_large) := by
    rw [twoStepJac_charpoly]
    change Polynomial.X ^ 2 - Polynomial.C τ * Polynomial.X + Polynomial.C Δ = _
    rw [← hsum, ← hprod]
    simp [map_add, map_mul]
    ring
  have hneg_large : 1 - μ_large < 0 := by linarith
  refine ⟨μ_small, μ_large, hchar, hsmall_pos, hlt, h1_lt_2u, h2u_lt, ?_, ?_, ?_⟩
  · intro hw_lt
    have hQ : 0 < Q w := Q_pos_of_lt_wStar hw.1.le hw_lt
    have hrhs_neg : -((1 - w) ^ 2 * Q w / S8 w ^ 2) < 0 := by
      have : 0 < (1 - w) ^ 2 * Q w / S8 w ^ 2 := by
        have : 0 < 1 - w := sub_pos.mpr hw.2
        have h8 := S8_pos hw.1.le
        positivity
      linarith
    rw [← hP1] at hrhs_neg
    rcases mul_neg_iff.mp hrhs_neg with ⟨h1s, _⟩ | ⟨_, h1l⟩
    · linarith
    · linarith
  · intro hw_eq
    subst hw_eq
    rw [wStar_spec.2, mul_zero, zero_div, neg_zero] at hP1
    rcases mul_eq_zero.mp hP1 with h1s | h1l
    · linarith
    · linarith
  · intro hw_gt
    have hQ : Q w < 0 := Q_neg_of_gt_wStar hw_gt hw.2.le
    have hrhs_pos : 0 < -((1 - w) ^ 2 * Q w / S8 w ^ 2) := by
      have h1w : 0 < (1 - w) ^ 2 := sq_pos_of_pos (sub_pos.mpr hw.2)
      have h8 : 0 < S8 w ^ 2 := sq_pos_of_pos (S8_pos hw.1.le)
      have : (1 - w) ^ 2 * Q w / S8 w ^ 2 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1w hQ) h8
      linarith
    rw [← hP1] at hrhs_pos
    rcases mul_pos_iff.mp hrhs_pos with ⟨_, h1l⟩ | ⟨h1s, _⟩
    · linarith
    · linarith

/-- **Nonlinear Lyapunov instability & super-exponential escape across all prime two-cycles**
(including at the nonhyperbolic fold `b = b_*` where `μ_small = 1`):
for every positive prime two-cycle `(u, v)` (`b > 0, u > 0, v > 0`) and every `δ > 0`, there is an
initial pair `(x₀, x₁)` within `δ` of `(u, v)` whose orbit under `twoStepMap b` escapes
super-exponentially to `+∞` in both coordinates. -/
theorem nonlinear_instability_all_prime_cycles {b u v : ℝ}
    (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (h1 : u = u^2 + b * v^6) (h2 : v = v^2 + b * u^6) :
    ∀ δ > 0, ∃ x₀ : Fin 2 → ℝ,
      0 < x₀ 0 ∧ 0 < x₀ 1 ∧
      |x₀ 0 - u| < δ ∧ |x₀ 1 - v| < δ ∧
      Tendsto (fun k : ℕ => ((twoStepMap b)^[k] x₀) 0) atTop atTop ∧
      Tendsto (fun k : ℕ => ((twoStepMap b)^[k] x₀) 1) atTop atTop := by
  intro δ hδ
  let ε := min (δ / (2 * max u v)) 1
  have huv_max : 0 < max u v := lt_max_of_lt_left hu
  have hε_pos : 0 < ε := lt_min (by positivity) zero_lt_one
  have hε_le : ε ≤ δ / (2 * max u v) := min_le_left _ _
  let x₀ : Fin 2 → ℝ := ![(1 + ε) * u, (1 + ε) * v]
  have hx₀_close0 : |x₀ 0 - u| < δ := by
    have hid : x₀ 0 - u = ε * u := by dsimp [x₀]; ring
    rw [hid, abs_of_pos (mul_pos hε_pos hu)]
    have h1' : ε * max u v ≤ δ / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * max u v)).mp hε_le
      linarith
    have h2' : ε * u ≤ ε * max u v := mul_le_mul_of_nonneg_left (le_max_left u v) hε_pos.le
    linarith
  have hx₀_close1 : |x₀ 1 - v| < δ := by
    have hid : x₀ 1 - v = ε * v := by dsimp [x₀]; ring
    rw [hid, abs_of_pos (mul_pos hε_pos hv)]
    have h1' : ε * max u v ≤ δ / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * max u v)).mp hε_le
      linarith
    have h2' : ε * v ≤ ε * max u v := mul_le_mul_of_nonneg_left (le_max_right u v) hε_pos.le
    linarith
  have hstep_grow : ∀ (t : ℝ) (x : Fin 2 → ℝ), 1 ≤ t →
      t * u ≤ x 0 → t * v ≤ x 1 →
      t ^ 2 * u ≤ twoStepMap b x 0 ∧ t ^ 2 * v ≤ twoStepMap b x 1 := by
    intro t x ht hxu hxv
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have ht2_le_t6 : t ^ 2 ≤ t ^ 6 := pow_le_pow_right₀ ht (by omega)
    have hc0 : t ^ 2 * u ≤ twoStepMap b x 0 := by
      dsimp [twoStepMap]
      have sq0 : (t * u) ^ 2 ≤ x 0 ^ 2 := pow_le_pow_left₀ (by positivity) hxu 2
      have p6_1 : (t * v) ^ 6 ≤ x 1 ^ 6 := pow_le_pow_left₀ (by positivity) hxv 6
      calc
        t ^ 2 * u = t ^ 2 * (u ^ 2 + b * v ^ 6) := by rw [← h1]
        _ ≤ t ^ 2 * u ^ 2 + t ^ 6 * (b * v ^ 6) := by
            nlinarith [mul_nonneg hb.le (pow_nonneg hv.le 6)]
        _ = (t * u) ^ 2 + b * (t * v) ^ 6 := by ring
        _ ≤ x 0 ^ 2 + b * x 1 ^ 6 := add_le_add sq0 (mul_le_mul_of_nonneg_left p6_1 hb.le)
    have hc0_t : t * u ≤ twoStepMap b x 0 := by
      have hprod : 0 ≤ (t - 1) * (t * u) := mul_nonneg (by linarith) (by positivity)
      have : t * u ≤ t ^ 2 * u := by linear_combination hprod
      exact this.trans hc0
    have hc1 : t ^ 2 * v ≤ twoStepMap b x 1 := by
      dsimp [twoStepMap]
      have sq1 : (t * v) ^ 2 ≤ x 1 ^ 2 := pow_le_pow_left₀ (by positivity) hxv 2
      have p6_0 : (t * u) ^ 6 ≤ (x 0 ^ 2 + b * x 1 ^ 6) ^ 6 :=
        pow_le_pow_left₀ (by positivity) hc0_t 6
      calc
        t ^ 2 * v = t ^ 2 * (v ^ 2 + b * u ^ 6) := by rw [← h2]
        _ ≤ t ^ 2 * v ^ 2 + t ^ 6 * (b * u ^ 6) := by
            nlinarith [mul_nonneg hb.le (pow_nonneg hu.le 6)]
        _ = (t * v) ^ 2 + b * (t * u) ^ 6 := by ring
        _ ≤ x 1 ^ 2 + b * (x 0 ^ 2 + b * x 1 ^ 6) ^ 6 :=
            add_le_add sq1 (mul_le_mul_of_nonneg_left p6_0 hb.le)
    exact ⟨hc0, hc1⟩
  have hind : ∀ k : ℕ,
      (1 + ε) ^ (2 ^ k) * u ≤ ((twoStepMap b)^[k] x₀) 0 ∧
      (1 + ε) ^ (2 ^ k) * v ≤ ((twoStepMap b)^[k] x₀) 1 := by
    intro k
    induction k with
    | zero => simp [x₀]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have ht1 : 1 ≤ (1 + ε) ^ (2 ^ k) := one_le_pow₀ (by linarith)
      obtain ⟨g0, g1⟩ := hstep_grow ((1 + ε) ^ (2 ^ k)) ((twoStepMap b)^[k] x₀) ht1 ih.1 ih.2
      have hpow_eq : ((1 + ε) ^ (2 ^ k)) ^ 2 = (1 + ε) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [hpow_eq] at g0 g1
      exact ⟨g0, g1⟩
  have h2k_ge : ∀ k : ℕ, k ≤ 2 ^ k := fun k => (Nat.lt_two_pow_self (n := k)).le
  have hpow_tendsto : Tendsto (fun k : ℕ => (1 + ε) ^ (2 ^ k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + ε)).comp
      (tendsto_atTop_atTop.mpr fun M => ⟨M, fun k hk => le_trans hk (h2k_ge k)⟩)
  have hx₀_pos0 : 0 < x₀ 0 := mul_pos (by linarith) hu
  have hx₀_pos1 : 0 < x₀ 1 := mul_pos (by linarith) hv
  refine ⟨x₀, hx₀_pos0, hx₀_pos1, hx₀_close0, hx₀_close1, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun k => (hind k).1) (hpow_tendsto.atTop_mul_const hu)
  · exact tendsto_atTop_mono (fun k => (hind k).2) (hpow_tendsto.atTop_mul_const hv)

end PowerLaw26
