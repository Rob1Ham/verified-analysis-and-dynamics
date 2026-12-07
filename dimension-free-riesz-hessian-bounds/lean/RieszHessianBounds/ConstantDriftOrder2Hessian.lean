/-
# Constant-Drift Order-2 Hessian Isometry and Dimension-Free Weak-(1, 1) Bounds

This module formalizes linear-drift Bakry-Émery flatness, ground-state Fourier symbol isometry, and
dimension- and drift-free weak-`(1, 1)` bounds for `H_v f = ∇²(-Δ - 2 v · ∇)⁻¹ f` on `(ℝⁿ, e^{2 v · x} dx)`
(extending Mukherjee, `arXiv:2609.21458v2`, 2026, from order-1 Riesz to order-2 Hessian transforms):
1. Exact Hessian vanishing `∇²(2⟪v, x⟫) = 0` and zero Bakry-Émery Ricci curvature `Ric_{ϕ_v} = 0`.
2. Ground-state conjugation calculus, conjugated Hilbert-Schmidt symbol
   `∑_{i,j} ‖(iξ_i - v_i)(iξ_j - v_j)‖² = (‖ξ‖² + ‖v‖²)²`, and 1D Blaschke multiplier unimodularity.
3. Dimension-free and drift-free real (`≤ 2`) and complex (`≤ 8 / π`) weak-`(1, 1)` bounds on `driftMeasure n v`.
-/
import RieszHessianBounds.ObstacleWeakOneOne
import RieszHessianBounds.ComplexEightOverPi
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Filter MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace RieszHessianBounds

/-!
## 1. Exact Linear-Drift Bakry–Émery Gradient & Hessian Flatness (`the accompanying exposition` eq. `(2.1)`)
-/

/-- Log-density vs. Bakry–Émery potential relation for constant drift (`the accompanying exposition` line 87):
`exp (2 * ⟪v, x⟫_ℝ) = exp (-ϕ_v(x))` with linear drift potential `ϕ_v(x) = -2 * ⟪v, x⟫_ℝ`. -/
theorem exp_two_mul_inner_eq_exp_neg_potential {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    rexp (2 * ⟪v, x⟫_ℝ) = rexp (-(-2 * ⟪v, x⟫_ℝ)) := by
  ring_nf

/-- Exact Fréchet derivative of `y ↦ c * ⟪v, y⟫_ℝ` on `EuclideanSpace ℝ (Fin n)` via the Riesz
isomorphism `InnerProductSpace.toDual`. -/
theorem hasFDerivAt_const_mul_inner {n : ℕ} (c : ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => c * ⟪v, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (c • v)) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) => c * ⟪v, y⟫_ℝ) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (c • v)) := by
    ext y
    simp
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (c • v)).hasFDerivAt

/-- Exact Hilbert gradient `HasGradientAt` of `y ↦ c * ⟪v, y⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasGradientAt_const_mul_inner {n : ℕ} (c : ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) => c * ⟪v, y⟫_ℝ) (c • v) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_const_mul_inner c v x)

/-- Exact Fréchet derivative evaluation `fderiv ℝ (fun y => c * ⟪v, y⟫_ℝ) x u = c * ⟪v, u⟫_ℝ`. -/
theorem fderiv_const_mul_inner_apply {n : ℕ} (c : ℝ) (v x u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => c * ⟪v, y⟫_ℝ) x u = c * ⟪v, u⟫_ℝ := by
  rw [(hasFDerivAt_const_mul_inner c v x).fderiv]
  simp

/-- Exact Hilbert gradient of `c * ⟪v, x⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_const_mul_inner {n : ℕ} (c : ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) => c * ⟪v, y⟫_ℝ) x = c • v :=
  (hasGradientAt_const_mul_inner c v x).gradient

/-- **Linear-Drift Log-Density Gradient (`the accompanying exposition` eq. `(2.1)`):**
`gradient (fun x => 2 * ⟪v, x⟫_ℝ) x = (2 : ℝ) • v`. -/
theorem gradient_two_mul_inner {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x : EuclideanSpace ℝ (Fin n) => 2 * ⟪v, x⟫_ℝ) x = (2 : ℝ) • v :=
  gradient_const_mul_inner 2 v x

/-- **Linear-Drift Bakry–Émery Potential Gradient (`the accompanying exposition` eq. `(2.1)`):**
`gradient (fun x => -2 * ⟪v, x⟫_ℝ) x = (-2 : ℝ) • v`. -/
theorem gradient_neg_two_mul_inner {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x : EuclideanSpace ℝ (Fin n) => -2 * ⟪v, x⟫_ℝ) x = (-2 : ℝ) • v :=
  gradient_const_mul_inner (-2) v x

/-- **Exact Fréchet Second-Derivative Hessian Vanishing (`the accompanying exposition` eq. `(2.1)`):**
`fderiv ℝ (fderiv ℝ (fun x => 2 * ⟪v, x⟫_ℝ)) x = 0`. -/
theorem fderiv_fderiv_two_mul_inner_eq_zero {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => 2 * ⟪v, x⟫_ℝ)) x = 0 := by
  have hconst : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => 2 * ⟪v, y⟫_ℝ) =
      fun _ => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • v) := by
    funext y
    exact (hasFDerivAt_const_mul_inner 2 v y).fderiv
  rw [hconst]
  exact fderiv_const_apply _

/-- **Exact Fréchet Second-Derivative Vanishing of the Drift Potential `ϕ_v(x) = -2 * ⟪v, x⟫_ℝ`
(`the accompanying exposition` eq. `(2.1)`):**
`fderiv ℝ (fderiv ℝ (fun x => -2 * ⟪v, x⟫_ℝ)) x = 0`. -/
theorem fderiv_fderiv_neg_two_mul_inner_eq_zero {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => -2 * ⟪v, x⟫_ℝ)) x = 0 := by
  have hconst : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => -2 * ⟪v, y⟫_ℝ) =
      fun _ => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((-2 : ℝ) • v) := by
    funext y
    exact (hasFDerivAt_const_mul_inner (-2) v y).fderiv
  rw [hconst]
  exact fderiv_const_apply _

/-- **Exact Hilbert-Gradient Hessian Vanishing for `ψ_v(x) = 2 * ⟪v, x⟫_ℝ` (`the accompanying exposition` eq. `(2.1)`):**
`fderiv ℝ (fun x => gradient (fun y => 2 * ⟪v, y⟫_ℝ) x) x = 0`. -/
theorem fderiv_gradient_two_mul_inner_eq_zero {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => gradient (fun y => 2 * ⟪v, y⟫_ℝ) x) x = 0 := by
  have hconst : (fun z : EuclideanSpace ℝ (Fin n) => gradient (fun y => 2 * ⟪v, y⟫_ℝ) z) =
      fun _ => (2 : ℝ) • v := by
    ext z
    rw [gradient_two_mul_inner]
  rw [hconst]
  exact fderiv_const_apply _

/-- **Exact Hilbert-Gradient Hessian Vanishing for `ϕ_v(x) = -2 * ⟪v, x⟫_ℝ` (`the accompanying exposition` eq. `(2.1)`):**
`fderiv ℝ (fun x => gradient (fun y => -2 * ⟪v, y⟫_ℝ) x) x = 0`. -/
theorem fderiv_gradient_neg_two_mul_inner_eq_zero {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => gradient (fun y => -2 * ⟪v, y⟫_ℝ) x) x = 0 := by
  have hconst : (fun z : EuclideanSpace ℝ (Fin n) => gradient (fun y => -2 * ⟪v, y⟫_ℝ) z) =
      fun _ => (-2 : ℝ) • v := by
    ext z
    rw [gradient_neg_two_mul_inner]
  rw [hconst]
  exact fderiv_const_apply _

/-- Order-1 coordinate partial derivative of `c * ⟪v, x⟫_ℝ` along `EuclideanSpace.single j 1`. -/
theorem coord_deriv_const_mul_inner {n : ℕ} (c : ℝ) (v x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    deriv (fun t : ℝ => c * ⟪v, x + t • EuclideanSpace.single j 1⟫_ℝ) 0 = c * v j := by
  have hfun : (fun t : ℝ => c * ⟪v, x + t • EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =
      fun t : ℝ => c * ⟪v, x⟫_ℝ + t * (c * v j) := by
    ext t
    rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
    simp
    ring
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ => c * ⟪v, x⟫_ℝ + t * (c * v j))
      (0 + 1 * (c * v j)) 0 :=
    (hasDerivAt_const (0 : ℝ) (c * ⟪v, x⟫_ℝ)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (c * v j))
  rw [hd.deriv]
  ring

/-- **Exact Coordinate Directional Second Derivative Vanishing for `ψ_v(x) = 2 * ⟪v, x⟫_ℝ`
(`the accompanying exposition` eq. `(2.1)`):**
for every `i j : Fin n`, `∂_i ∂_j (2 ⟪v, x⟫_ℝ) = 0`. -/
theorem coord_second_deriv_two_mul_inner_eq_zero {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    ∀ i j : Fin n,
      deriv (fun s : ℝ =>
        deriv (fun t : ℝ =>
          2 * ⟪v, (x + s • EuclideanSpace.single i 1) + t • EuclideanSpace.single j 1⟫_ℝ) 0) 0 =
        0 := by
  intro i j
  have hinner : (fun s : ℝ =>
      deriv (fun t : ℝ =>
        2 * ⟪v, (x + s • EuclideanSpace.single i 1) + t • EuclideanSpace.single j 1⟫_ℝ) 0) =
      fun _ : ℝ => 2 * v j := by
    ext s
    exact coord_deriv_const_mul_inner 2 v (x + s • EuclideanSpace.single i 1) j
  rw [hinner]
  exact deriv_const (0 : ℝ) (2 * v j)

/-- **Exact Coordinate Directional Second Derivative Vanishing for `ϕ_v(x) = -2 * ⟪v, x⟫_ℝ`
(`the accompanying exposition` eq. `(2.1)`):**
for every `i j : Fin n`, `∂_i ∂_j (-2 ⟪v, x⟫_ℝ) = 0`. -/
theorem coord_second_deriv_neg_two_mul_inner_eq_zero {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    ∀ i j : Fin n,
      deriv (fun s : ℝ =>
        deriv (fun t : ℝ =>
          -2 * ⟪v, (x + s • EuclideanSpace.single i 1) + t • EuclideanSpace.single j 1⟫_ℝ) 0) 0 =
        0 := by
  intro i j
  have hinner : (fun s : ℝ =>
      deriv (fun t : ℝ =>
        -2 * ⟪v, (x + s • EuclideanSpace.single i 1) + t • EuclideanSpace.single j 1⟫_ℝ) 0) =
      fun _ : ℝ => -2 * v j := by
    ext s
    exact coord_deriv_const_mul_inner (-2) v (x + s • EuclideanSpace.single i 1) j
  rw [hinner]
  exact deriv_const (0 : ℝ) (-2 * v j)

/-- **Bakry–Émery Ricci Tensor Vanishing & Zero-Curvature Lower Bound (`the accompanying exposition` eq. `(2.1)`):**
combining Euclidean Ricci flatness (`Ric_{ℝⁿ} = 0`) with `∇²ϕ_v(x) = 0` gives
`Ric_{ϕ_v}(x) = 0 + ∇²ϕ_v(x) = 0`, satisfying `⟪Ric_{ϕ_v}(x) w, w⟫_ℝ ≥ 0 * ‖w‖²` (`c = 0`). -/
theorem bakryEmery_linear_drift_ricci_flat {n : ℕ} (v x w : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) +
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => gradient (fun y => -2 * ⟪v, y⟫_ℝ) z) x = 0 ∧
      (0 : ℝ) * ‖w‖ ^ 2 ≤
        ⟪((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) +
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => gradient (fun y => -2 * ⟪v, y⟫_ℝ) z) x) w,
          w⟫_ℝ := by
  rw [fderiv_gradient_neg_two_mul_inner_eq_zero, add_zero]
  simp

/-!
## 2. Unweighted & `L²(μ_v)` Ground-State Conjugated Fourier Symbol Identities, 1D Blaschke
Multiplier, & Conjugation Calculus (`the accompanying exposition Theorem 2.1(2)`, eqs. `(2.2)` & `(2.4)`)
-/

/-- Squared Euclidean norm as sum of squared coordinates on `EuclideanSpace ℝ (Fin n)`. -/
theorem euclidean_norm_sq_eq_sum_sq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ ^ 2 = ∑ i : Fin n, ξ i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared complex modulus of `a + b I` for real scalars `a, b : ℝ`. -/
private lemma complex_norm_sq_ofReal_add_ofReal_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- **Unweighted Euclidean Hessian Symbol Numerator Identity:**
`(∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) ^ 2) = ‖ξ‖ ^ 4`. -/
theorem sum_sq_mul_coords_eq_norm_pow_four {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) ^ 2) = ‖ξ‖ ^ 4 := by
  calc
    (∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) ^ 2)
      = ∑ i : Fin n, ∑ j : Fin n, ξ i ^ 2 * ξ j ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i : Fin n, ξ i ^ 2) * (∑ j : Fin n, ξ j ^ 2) := (Finset.sum_mul_sum _ _ _ _).symm
    _ = (‖ξ‖ ^ 2) * (‖ξ‖ ^ 2) := by rw [euclidean_norm_sq_eq_sum_sq]
    _ = ‖ξ‖ ^ 4 := by ring

/-- **Unweighted Constant-Drift Symbol Denominator Identity:**
`‖((‖ξ‖ ^ 2 : ℂ) - 2 * Complex.I * (⟪v, ξ⟫_ℝ : ℂ))‖ ^ 2 = ‖ξ‖ ^ 4 + 4 * ⟪v, ξ⟫_ℝ ^ 2`. -/
theorem norm_sq_unweighted_drift_symbol {n : ℕ} (v ξ : EuclideanSpace ℝ (Fin n)) :
    ‖((‖ξ‖ ^ 2 : ℂ) - 2 * Complex.I * (⟪v, ξ⟫_ℝ : ℂ))‖ ^ 2 =
      ‖ξ‖ ^ 4 + 4 * ⟪v, ξ⟫_ℝ ^ 2 := by
  have hz : ((‖ξ‖ ^ 2 : ℂ) - 2 * Complex.I * (⟪v, ξ⟫_ℝ : ℂ)) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((-2 * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hz, complex_norm_sq_ofReal_add_ofReal_mul_I]
  ring

/-- Non-vanishing of the unweighted drift-Laplacian Fourier symbol `(‖ξ‖² : ℂ) - 2 I ⟪v, ξ⟫_ℝ`
is equivalent to `ξ ≠ 0`. -/
theorem unweighted_drift_symbol_ne_zero_iff {n : ℕ} (v ξ : EuclideanSpace ℝ (Fin n)) :
    ((‖ξ‖ ^ 2 : ℂ) - 2 * Complex.I * (⟪v, ξ⟫_ℝ : ℂ)) ≠ 0 ↔ ξ ≠ 0 := by
  constructor
  · intro hne hξ
    apply hne
    simp [hξ]
  · intro hξ hzero
    have hnorm0 : ‖((‖ξ‖ ^ 2 : ℂ) - 2 * Complex.I * (⟪v, ξ⟫_ℝ : ℂ))‖ ^ 2 = 0 := by
      simp [hzero]
    rw [norm_sq_unweighted_drift_symbol] at hnorm0
    have hpow0 : ‖ξ‖ ^ 4 = 0 := by
      nlinarith [pow_nonneg (norm_nonneg ξ) 4, sq_nonneg ⟪v, ξ⟫_ℝ]
    have hn0 : ‖ξ‖ = 0 := (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp hpow0
    exact hξ (norm_eq_zero.mp hn0)

/-- **Unweighted Euclidean Fourier Symbol Ratio Identity:**
`(∑ i, ∑ j, (ξ i * ξ j)²) / ‖(‖ξ‖² : ℂ) - 2 I ⟪v, ξ⟫_ℝ‖² = ‖ξ‖⁴ / (‖ξ‖⁴ + 4 ⟪v, ξ⟫_ℝ²)`
globally for all `v ξ : EuclideanSpace ℝ (Fin n)`. -/
theorem unweighted_drift_hessian_symbol_ratio_eq {n : ℕ} (v ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) ^ 2) /
        ‖((‖ξ‖ ^ 2 : ℂ) - 2 * Complex.I * (⟪v, ξ⟫_ℝ : ℂ))‖ ^ 2 =
      ‖ξ‖ ^ 4 / (‖ξ‖ ^ 4 + 4 * ⟪v, ξ⟫_ℝ ^ 2) := by
  rw [sum_sq_mul_coords_eq_norm_pow_four, norm_sq_unweighted_drift_symbol]

/-- **Unweighted Euclidean Fourier Symbol Contraction Bound (`≤ 1` Globally):**
for all `n : ℕ` and all `v ξ : EuclideanSpace ℝ (Fin n)` (including `ξ = 0`, where `0 / 0 = 0 ≤ 1`),
`‖ξ‖ ^ 4 / (‖ξ‖ ^ 4 + 4 * ⟪v, ξ⟫_ℝ ^ 2) ≤ 1`. -/
theorem unweighted_drift_hessian_symbol_le_one {n : ℕ} (v ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ ^ 4 / (‖ξ‖ ^ 4 + 4 * ⟪v, ξ⟫_ℝ ^ 2) ≤ 1 := by
  by_cases hden : ‖ξ‖ ^ 4 + 4 * ⟪v, ξ⟫_ℝ ^ 2 = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < ‖ξ‖ ^ 4 + 4 * ⟪v, ξ⟫_ℝ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [div_le_one hpos]
    linarith [sq_nonneg ⟪v, ξ⟫_ℝ]

/-- Combined unweighted Euclidean Fourier symbol contraction statement. -/
theorem unweighted_drift_hessian_symbol_contraction {n : ℕ} (v ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) ^ 2) /
        ‖((‖ξ‖ ^ 2 : ℂ) - 2 * Complex.I * (⟪v, ξ⟫_ℝ : ℂ))‖ ^ 2 ≤ 1 := by
  rw [unweighted_drift_hessian_symbol_ratio_eq]
  exact unweighted_drift_hessian_symbol_le_one v ξ

/-- Pointwise coordinate norm-squared identity `‖I ξ_i - v_i‖² = ξ_i² + v_i²`. -/
theorem norm_sq_I_mul_sub_ofReal (a b : ℝ) :
    ‖Complex.I * (a : ℂ) - (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hz : Complex.I * (a : ℂ) - (b : ℂ) =
      ((-b : ℝ) : ℂ) + ((a : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hz, complex_norm_sq_ofReal_add_ofReal_mul_I]
  ring

/-- **Ground-State Conjugated Exact Hilbert–Schmidt Symbol Identity (`the accompanying exposition` eq. `(2.4)`):**
for every `n : ℕ` and every `v ξ : EuclideanSpace ℝ (Fin n)`,
`∑ i, ∑ j, ‖(I ξ_i - v_i) * (I ξ_j - v_j)‖² = (‖ξ‖² + ‖v‖²)²`. -/
theorem conjugated_drift_hessian_hs_symbol_sq_eq {n : ℕ} (v ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
        ‖(Complex.I * (ξ i : ℂ) - (v i : ℂ)) * (Complex.I * (ξ j : ℂ) - (v j : ℂ))‖ ^ 2) =
      (‖ξ‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        ‖(Complex.I * (ξ i : ℂ) - (v i : ℂ)) * (Complex.I * (ξ j : ℂ) - (v j : ℂ))‖ ^ 2)
      = ∑ i : Fin n, ∑ j : Fin n,
          (ξ i ^ 2 + v i ^ 2) * (ξ j ^ 2 + v j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, mul_pow, norm_sq_I_mul_sub_ofReal, norm_sq_I_mul_sub_ofReal]
    _ = (∑ i : Fin n, (ξ i ^ 2 + v i ^ 2)) * (∑ j : Fin n, (ξ j ^ 2 + v j ^ 2)) :=
          (Finset.sum_mul_sum _ _ _ _).symm
    _ = ((∑ i : Fin n, ξ i ^ 2) + (∑ i : Fin n, v i ^ 2)) ^ 2 := by
          rw [Finset.sum_add_distrib, sq]
    _ = (‖ξ‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by
          rw [euclidean_norm_sq_eq_sum_sq ξ, euclidean_norm_sq_eq_sum_sq v]

/-- **Strict `L²(μ_v)` Spectral Gap & Exact Ground-State Conjugated Symbol Isometry (`the accompanying exposition`
Theorem 2.1(2), eqs. `(2.2)` & `(2.4)`):**
when `v ≠ 0`, `0 < ‖v‖² ≤ ‖ξ‖² + ‖v‖²` strictly everywhere without Tikhonov shift, and the squared
Hilbert–Schmidt Fourier symbol ratio equals `1` identically for all `ξ : EuclideanSpace ℝ (Fin n)`. -/
theorem conjugated_drift_hessian_symbol_isometry {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 < ‖v‖ ^ 2 ∧
      ‖v‖ ^ 2 ≤ ‖ξ‖ ^ 2 + ‖v‖ ^ 2 ∧
      0 < ‖ξ‖ ^ 2 + ‖v‖ ^ 2 ∧
      (∑ i : Fin n, ∑ j : Fin n,
          ‖(Complex.I * (ξ i : ℂ) - (v i : ℂ)) * (Complex.I * (ξ j : ℂ) - (v j : ℂ))‖ ^ 2) /
        (‖ξ‖ ^ 2 + ‖v‖ ^ 2) ^ 2 = 1 ∧
      (∑ i : Fin n, ∑ j : Fin n,
          ‖((Complex.I * (ξ i : ℂ) - (v i : ℂ)) * (Complex.I * (ξ j : ℂ) - (v j : ℂ))) /
            ((‖ξ‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ)‖ ^ 2) = 1 := by
  have hv_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  have hgap : ‖v‖ ^ 2 ≤ ‖ξ‖ ^ 2 + ‖v‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  have hden_pos : 0 < ‖ξ‖ ^ 2 + ‖v‖ ^ 2 := lt_of_lt_of_le hv_pos hgap
  have hsq_ne : (‖ξ‖ ^ 2 + ‖v‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
  refine ⟨hv_pos, hgap, hden_pos, ?_, ?_⟩
  · rw [conjugated_drift_hessian_hs_symbol_sq_eq, div_self hsq_ne]
  · have hentry : ∀ i j : Fin n,
        ‖((Complex.I * (ξ i : ℂ) - (v i : ℂ)) * (Complex.I * (ξ j : ℂ) - (v j : ℂ))) /
            ((‖ξ‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 =
          ‖(Complex.I * (ξ i : ℂ) - (v i : ℂ)) * (Complex.I * (ξ j : ℂ) - (v j : ℂ))‖ ^ 2 /
            (‖ξ‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by
      intro i j
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, div_pow]
    simp_rw [hentry, ← Finset.sum_div]
    rw [conjugated_drift_hessian_hs_symbol_sq_eq, div_self hsq_ne]

/-- **1D Blaschke Fourier Multiplier Algebraic Identity (`the accompanying exposition` lines 95 & 102;
`verification note accompanying exposition` §2.2, line 86):**
for `v, ξ : ℝ` with `v ≠ 0`, `-1 + 2v / (v + iξ) = (v - iξ) / (v + iξ)`. -/
theorem blaschke_drift_multiplier_eq {v : ℝ} (hv : v ≠ 0) (ξ : ℝ) :
    -1 + (2 * (v : ℂ)) / ((v : ℂ) + Complex.I * (ξ : ℂ)) =
      ((v : ℂ) - Complex.I * (ξ : ℂ)) / ((v : ℂ) + Complex.I * (ξ : ℂ)) := by
  have hden_ne : (v : ℂ) + Complex.I * (ξ : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    exact hv hre
  field_simp [hden_ne]
  ring

/-- **1D Blaschke Fourier Multiplier Unimodularity (`the accompanying exposition` line 95;
`verification note accompanying exposition` §2.2, line 86):**
for `v, ξ : ℝ` with `v ≠ 0`, `‖(v - iξ) / (v + iξ)‖ = 1` (and hence
`‖-1 + 2v / (v + iξ)‖ = 1`). -/
theorem blaschke_drift_multiplier_norm_eq_one {v : ℝ} (hv : v ≠ 0) (ξ : ℝ) :
    ‖((v : ℂ) - Complex.I * (ξ : ℂ)) / ((v : ℂ) + Complex.I * (ξ : ℂ))‖ = 1 := by
  have hnum_sq : ‖(v : ℂ) - Complex.I * (ξ : ℂ)‖ ^ 2 = v ^ 2 + ξ ^ 2 := by
    have hz : (v : ℂ) - Complex.I * (ξ : ℂ) = (v : ℂ) + ((-ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, complex_norm_sq_ofReal_add_ofReal_mul_I]
    ring
  have hden_sq : ‖(v : ℂ) + Complex.I * (ξ : ℂ)‖ ^ 2 = v ^ 2 + ξ ^ 2 := by
    have hz : (v : ℂ) + Complex.I * (ξ : ℂ) = (v : ℂ) + (ξ : ℂ) * Complex.I := by ring
    rw [hz, complex_norm_sq_ofReal_add_ofReal_mul_I]
  have hpos : 0 < v ^ 2 + ξ ^ 2 := by
    have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    linarith [sq_nonneg ξ]
  have hnum : ‖(v : ℂ) - Complex.I * (ξ : ℂ)‖ = √(v ^ 2 + ξ ^ 2) := by
    rw [← hnum_sq, Real.sqrt_sq (norm_nonneg _)]
  have hden : ‖(v : ℂ) + Complex.I * (ξ : ℂ)‖ = √(v ^ 2 + ξ ^ 2) := by
    rw [← hden_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_div, hnum, hden, div_self (Real.sqrt_pos.mpr hpos).ne']

/-- Combined 1D Blaschke Fourier multiplier identity and unimodular norm identity. -/
theorem blaschke_drift_multiplier_eq_and_norm {v : ℝ} (hv : v ≠ 0) (ξ : ℝ) :
    -1 + (2 * (v : ℂ)) / ((v : ℂ) + Complex.I * (ξ : ℂ)) =
        ((v : ℂ) - Complex.I * (ξ : ℂ)) / ((v : ℂ) + Complex.I * (ξ : ℂ)) ∧
      ‖-1 + (2 * (v : ℂ)) / ((v : ℂ) + Complex.I * (ξ : ℂ))‖ = 1 := by
  refine ⟨blaschke_drift_multiplier_eq hv ξ, ?_⟩
  rw [blaschke_drift_multiplier_eq hv ξ, blaschke_drift_multiplier_norm_eq_one hv ξ]

/-- Helper: exact derivative of `y ↦ exp (-v * y) * h y` on `ℝ`. -/
theorem deriv_exp_neg_mul_mul (v : ℝ) {h : ℝ → ℝ} (hh : Differentiable ℝ h) (y : ℝ) :
    deriv (fun z : ℝ => rexp (-v * z) * h z) y =
      rexp (-v * y) * (deriv h y - v * h y) := by
  have hexp : HasDerivAt (fun z : ℝ => rexp (-v * z)) (rexp (-v * y) * (-v * 1)) y :=
    ((hasDerivAt_id y).const_mul (-v)).exp
  have hprod : HasDerivAt (fun z : ℝ => rexp (-v * z) * h z)
      (rexp (-v * y) * (-v * 1) * h y + rexp (-v * y) * deriv h y) y :=
    hexp.mul (hh y).hasDerivAt
  rw [hprod.deriv]
  ring

/-- **1D Ground-State Order-1 Conjugation Identity:**
`rexp (v * x) * deriv (fun y => rexp (-v * y) * h y) x = deriv h x - v * h x`. -/
theorem groundState_conj_deriv_oneDim (v x : ℝ) {h : ℝ → ℝ} (hh : Differentiable ℝ h) :
    rexp (v * x) * deriv (fun y : ℝ => rexp (-v * y) * h y) x =
      deriv h x - v * h x := by
  rw [deriv_exp_neg_mul_mul v hh x, ← mul_assoc, ← Real.exp_add]
  have hzero : v * x + -v * x = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

/-- **1D Ground-State Order-2 Hessian Conjugation Identity (`the accompanying exposition` line 100):**
for twice-differentiable `h : ℝ → ℝ`,
`rexp (v * x) * deriv (deriv (fun y => rexp (-v * y) * h y)) x =
  deriv (deriv h) x - 2 * v * deriv h x + v ^ 2 * h x`. -/
theorem groundState_conj_second_deriv_oneDim (v x : ℝ) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hh' : DifferentiableAt ℝ (deriv h) x) :
    rexp (v * x) * deriv (deriv (fun y : ℝ => rexp (-v * y) * h y)) x =
      deriv (deriv h) x - 2 * v * deriv h x + v ^ 2 * h x := by
  have hd1 : deriv (fun y : ℝ => rexp (-v * y) * h y) =
      fun y : ℝ => rexp (-v * y) * (deriv h y - v * h y) := by
    ext y
    exact deriv_exp_neg_mul_mul v hh y
  rw [hd1]
  have hexp : HasDerivAt (fun y : ℝ => rexp (-v * y)) (rexp (-v * x) * (-v * 1)) x :=
    ((hasDerivAt_id x).const_mul (-v)).exp
  have hg : HasDerivAt (fun y : ℝ => deriv h y - v * h y)
      (deriv (deriv h) x - v * deriv h x) x :=
    hh'.hasDerivAt.sub ((hh x).hasDerivAt.const_mul v)
  have hprod : HasDerivAt (fun y : ℝ => rexp (-v * y) * (deriv h y - v * h y))
      (rexp (-v * x) * (-v * 1) * (deriv h x - v * h x) +
        rexp (-v * x) * (deriv (deriv h) x - v * deriv h x)) x :=
    hexp.mul hg
  rw [hprod.deriv]
  have hexp_cancel : rexp (v * x) * rexp (-v * x) = 1 := by
    rw [← Real.exp_add]
    have hzero : v * x + -v * x = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc
    rexp (v * x) *
        (rexp (-v * x) * (-v * 1) * (deriv h x - v * h x) +
          rexp (-v * x) * (deriv (deriv h) x - v * deriv h x))
      = (rexp (v * x) * rexp (-v * x)) *
          (deriv (deriv h) x - 2 * v * deriv h x + v ^ 2 * h x) := by ring
    _ = deriv (deriv h) x - 2 * v * deriv h x + v ^ 2 * h x := by rw [hexp_cancel, one_mul]

/-- **1D Ground-State Drift-Laplacian Conjugation Identity (`Mukherjee 2026` eq. `(2.2)`;
`the accompanying exposition` lines 82 & 102):**
for twice-differentiable `h : ℝ → ℝ`,
`-rexp (v * x) * (deriv (deriv (fun y => rexp (-v * y) * h y)) x +
    2 * v * deriv (fun y => rexp (-v * y) * h y) x) =
  -deriv (deriv h) x + v ^ 2 * h x`. -/
theorem groundState_conj_drift_laplacian_oneDim (v x : ℝ) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hh' : DifferentiableAt ℝ (deriv h) x) :
    -rexp (v * x) *
        (deriv (deriv (fun y : ℝ => rexp (-v * y) * h y)) x +
          2 * v * deriv (fun y : ℝ => rexp (-v * y) * h y) x) =
      -deriv (deriv h) x + v ^ 2 * h x := by
  have h1 := groundState_conj_deriv_oneDim v x hh
  have h2 := groundState_conj_second_deriv_oneDim v x hh hh'
  calc
    -rexp (v * x) *
        (deriv (deriv (fun y : ℝ => rexp (-v * y) * h y)) x +
          2 * v * deriv (fun y : ℝ => rexp (-v * y) * h y) x)
      = -(rexp (v * x) * deriv (deriv (fun y : ℝ => rexp (-v * y) * h y)) x +
          2 * v * (rexp (v * x) * deriv (fun y : ℝ => rexp (-v * y) * h y) x)) := by ring
    _ = -((deriv (deriv h) x - 2 * v * deriv h x + v ^ 2 * h x) +
          2 * v * (deriv h x - v * h x)) := by rw [h2, h1]
    _ = -deriv (deriv h) x + v ^ 2 * h x := by ring

/-- **`ℝⁿ` Ground-State Order-1 Directional Derivative & Gradient Conjugation Identity:**
for differentiable `h : EuclideanSpace ℝ (Fin n) → ℝ`,
`rexp ⟪v, x⟫_ℝ * fderiv ℝ (fun y => rexp (-⟪v, y⟫_ℝ) * h y) x u = fderiv ℝ h x u - ⟪v, u⟫_ℝ * h x`
and `rexp ⟪v, x⟫_ℝ • gradient (fun y => rexp (-⟪v, y⟫_ℝ) * h y) x = gradient h x - h x • v`. -/
theorem groundState_conj_fderiv_and_gradient_euclidean {n : ℕ}
    (v x u : EuclideanSpace ℝ (Fin n)) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : DifferentiableAt ℝ h x) :
    rexp ⟪v, x⟫_ℝ * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => rexp (-⟪v, y⟫_ℝ) * h y) x u =
        fderiv ℝ h x u - ⟪v, u⟫_ℝ * h x ∧
      rexp ⟪v, x⟫_ℝ • gradient (fun y : EuclideanSpace ℝ (Fin n) => rexp (-⟪v, y⟫_ℝ) * h y) x =
        gradient h x - h x • v := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => -⟪v, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((-1 : ℝ) • v)) x := by
    simpa using hasFDerivAt_const_mul_inner (-1) v x
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => rexp (-⟪v, y⟫_ℝ))
      (rexp (-⟪v, x⟫_ℝ) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((-1 : ℝ) • v)) x :=
    hlin.exp
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => rexp (-⟪v, y⟫_ℝ) * h y)
      (rexp (-⟪v, x⟫_ℝ) • fderiv ℝ h x +
        h x • (rexp (-⟪v, x⟫_ℝ) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((-1 : ℝ) • v))) x :=
    hexp.mul hh.hasFDerivAt
  have hcancel : rexp ⟪v, x⟫_ℝ * rexp (-⟪v, x⟫_ℝ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfderiv_all : ∀ w : EuclideanSpace ℝ (Fin n),
      rexp ⟪v, x⟫_ℝ * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => rexp (-⟪v, y⟫_ℝ) * h y) x w =
        fderiv ℝ h x w - ⟪v, w⟫_ℝ * h x := by
    intro w
    rw [hprod.fderiv]
    have happ :
        (rexp (-⟪v, x⟫_ℝ) • fderiv ℝ h x +
          h x • (rexp (-⟪v, x⟫_ℝ) •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((-1 : ℝ) • v))) w =
        rexp (-⟪v, x⟫_ℝ) * fderiv ℝ h x w + h x * (rexp (-⟪v, x⟫_ℝ) * (-⟪v, w⟫_ℝ)) := by
      simp
    rw [happ]
    calc
      rexp ⟪v, x⟫_ℝ *
          (rexp (-⟪v, x⟫_ℝ) * fderiv ℝ h x w + h x * (rexp (-⟪v, x⟫_ℝ) * (-⟪v, w⟫_ℝ)))
        = (rexp ⟪v, x⟫_ℝ * rexp (-⟪v, x⟫_ℝ)) * (fderiv ℝ h x w - ⟪v, w⟫_ℝ * h x) := by ring
      _ = fderiv ℝ h x w - ⟪v, w⟫_ℝ * h x := by rw [hcancel, one_mul]
  refine ⟨hfderiv_all u, ?_⟩
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  ext w
  have hlhs :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (rexp ⟪v, x⟫_ℝ • gradient (fun y : EuclideanSpace ℝ (Fin n) => rexp (-⟪v, y⟫_ℝ) * h y) x)) w =
      rexp ⟪v, x⟫_ℝ * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => rexp (-⟪v, y⟫_ℝ) * h y) x w := by
    simp
  have hrhs :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient h x - h x • v)) w =
      fderiv ℝ h x w - h x * ⟪v, w⟫_ℝ := by
    simp
  rw [hlhs, hrhs, hfderiv_all w]
  ring

/-- **`ℝⁿ` Ground-State Order-2 Mixed Hessian Conjugation Identity (`the accompanying exposition` line 100):**
for twice-differentiable `h : EuclideanSpace ℝ (Fin n) → ℝ` and directions `u₁, u₂`,
`e^{⟪v,x⟫} ∂_{u₁} ∂_{u₂} (e^{-⟪v,x⟫} h) =
  ∂_{u₁} ∂_{u₂} h - ⟪v, u₁⟫ ∂_{u₂} h - ⟪v, u₂⟫ ∂_{u₁} h + ⟪v, u₁⟫ ⟪v, u₂⟫ h`. -/
theorem groundState_conj_mixed_fderiv_euclidean {n : ℕ}
    (v x u₁ u₂ : EuclideanSpace ℝ (Fin n)) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Differentiable ℝ h) (hh₂ : DifferentiableAt ℝ (fderiv ℝ h) x) :
    rexp ⟪v, x⟫_ℝ *
        fderiv ℝ (fun y => fderiv ℝ (fun z => rexp (-⟪v, z⟫_ℝ) * h z) y u₂) x u₁ =
      fderiv ℝ (fun y => fderiv ℝ h y u₂) x u₁ -
        ⟪v, u₁⟫_ℝ * fderiv ℝ h x u₂ -
        ⟪v, u₂⟫_ℝ * fderiv ℝ h x u₁ +
        ⟪v, u₁⟫_ℝ * ⟪v, u₂⟫_ℝ * h x := by
  have hd1 : (fun y : EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ (fun z => rexp (-⟪v, z⟫_ℝ) * h z) y u₂) =
      fun y => rexp (-⟪v, y⟫_ℝ) * (fderiv ℝ h y u₂ - ⟪v, u₂⟫_ℝ * h y) := by
    ext y
    have hy := (groundState_conj_fderiv_and_gradient_euclidean v y u₂ (hh y)).1
    have hmul : rexp (-⟪v, y⟫_ℝ) *
        (rexp ⟪v, y⟫_ℝ * fderiv ℝ (fun z => rexp (-⟪v, z⟫_ℝ) * h z) y u₂) =
        fderiv ℝ (fun z => rexp (-⟪v, z⟫_ℝ) * h z) y u₂ := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [← hmul, hy]
  rw [hd1]
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u₂
  have hdu₂ : DifferentiableAt ℝ (fun y => fderiv ℝ h y u₂) x :=
    (ev.hasFDerivAt.comp x hh₂.hasFDerivAt).differentiableAt
  have hg_diff : DifferentiableAt ℝ (fun y => fderiv ℝ h y u₂ - ⟪v, u₂⟫_ℝ * h y) x :=
    hdu₂.sub ((hh x).const_mul ⟪v, u₂⟫_ℝ)
  have hstep := (groundState_conj_fderiv_and_gradient_euclidean v x u₁ hg_diff).1
  rw [hstep]
  have hfsub : fderiv ℝ (fun y => fderiv ℝ h y u₂ - ⟪v, u₂⟫_ℝ * h y) x u₁ =
      fderiv ℝ (fun y => fderiv ℝ h y u₂) x u₁ - ⟪v, u₂⟫_ℝ * fderiv ℝ h x u₁ := by
    have hsub : HasFDerivAt (fun y => fderiv ℝ h y u₂ - ⟪v, u₂⟫_ℝ * h y)
        (fderiv ℝ (fun y => fderiv ℝ h y u₂) x - ⟪v, u₂⟫_ℝ • fderiv ℝ h x) x :=
      hdu₂.hasFDerivAt.sub ((hh x).hasFDerivAt.const_mul ⟪v, u₂⟫_ℝ)
    rw [hsub.fderiv]
    simp
  rw [hfsub]
  ring

/-- **`ℝⁿ` Ground-State Drift-Laplacian Conjugation Identity (`Mukherjee 2026` eq. `(2.2)`;
`the accompanying exposition` lines 82 & 102):**
for twice-differentiable `h : EuclideanSpace ℝ (Fin n) → ℝ`, conjugating
`L_v w = -Δw - 2 ⟪v, ∇w⟫_ℝ` by `w(z) = exp(-⟪v, z⟫_ℝ) * h(z)` yields `(-Δ + ‖v‖²) h`:
`-rexp ⟪v, x⟫_ℝ * ((∑ i, ∂_{ii}² w(x)) + 2 * ⟪v, gradient w x⟫_ℝ) = -(∑ i, ∂_{ii}² h(x)) + ‖v‖² * h x`. -/
theorem groundState_conj_drift_laplacian_euclidean {n : ℕ}
    (v x : EuclideanSpace ℝ (Fin n)) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Differentiable ℝ h) (hh₂ : DifferentiableAt ℝ (fderiv ℝ h) x) :
    -rexp ⟪v, x⟫_ℝ *
        ((∑ i : Fin n,
            fderiv ℝ (fun y =>
              fderiv ℝ (fun z => rexp (-⟪v, z⟫_ℝ) * h z) y (EuclideanSpace.single i 1))
              x (EuclideanSpace.single i 1)) +
          2 * ⟪v, gradient (fun z => rexp (-⟪v, z⟫_ℝ) * h z) x⟫_ℝ) =
      -(∑ i : Fin n,
          fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1))
            x (EuclideanSpace.single i 1)) +
        ‖v‖ ^ 2 * h x := by
  have hdiag : ∀ i : Fin n,
      rexp ⟪v, x⟫_ℝ *
          fderiv ℝ (fun y =>
            fderiv ℝ (fun z => rexp (-⟪v, z⟫_ℝ) * h z) y (EuclideanSpace.single i 1))
            x (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1))
            x (EuclideanSpace.single i 1) -
          2 * (v i * (gradient h x) i) + v i ^ 2 * h x := by
    intro i
    rw [groundState_conj_mixed_fderiv_euclidean v x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) hh hh₂]
    have hvi : ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
      simp [EuclideanSpace.inner_single_right]
    have hgi : fderiv ℝ h x (EuclideanSpace.single i (1 : ℝ)) = (gradient h x) i := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp
    rw [hvi, hgi]
    ring
  have hlap :
      rexp ⟪v, x⟫_ℝ *
          (∑ i : Fin n,
            fderiv ℝ (fun y =>
              fderiv ℝ (fun z => rexp (-⟪v, z⟫_ℝ) * h z) y (EuclideanSpace.single i 1))
              x (EuclideanSpace.single i 1)) =
        (∑ i : Fin n,
          fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1))
            x (EuclideanSpace.single i 1)) -
          2 * ⟪v, gradient h x⟫_ℝ + ‖v‖ ^ 2 * h x := by
    rw [Finset.mul_sum]
    simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← euclidean_norm_sq_eq_sum_sq v]
    have hinner_eq : ∑ i : Fin n, v i * (gradient h x) i = ⟪v, gradient h x⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    rw [hinner_eq]
  have hgrad :
      rexp ⟪v, x⟫_ℝ * (2 * ⟪v, gradient (fun z => rexp (-⟪v, z⟫_ℝ) * h z) x⟫_ℝ) =
        2 * ⟪v, gradient h x⟫_ℝ - 2 * ‖v‖ ^ 2 * h x := by
    have hg := (groundState_conj_fderiv_and_gradient_euclidean v x 0 (hh x)).2
    calc
      rexp ⟪v, x⟫_ℝ * (2 * ⟪v, gradient (fun z => rexp (-⟪v, z⟫_ℝ) * h z) x⟫_ℝ)
        = 2 * ⟪v, rexp ⟪v, x⟫_ℝ • gradient (fun z => rexp (-⟪v, z⟫_ℝ) * h z) x⟫_ℝ := by
            rw [inner_smul_right]
            ring
      _ = 2 * ⟪v, gradient h x - h x • v⟫_ℝ := by rw [hg]
      _ = 2 * (⟪v, gradient h x⟫_ℝ - h x * ⟪v, v⟫_ℝ) := by
            rw [inner_sub_right, inner_smul_right]
      _ = 2 * ⟪v, gradient h x⟫_ℝ - 2 * ‖v‖ ^ 2 * h x := by
            rw [real_inner_self_eq_norm_sq]
            ring
  calc
    -rexp ⟪v, x⟫_ℝ *
        ((∑ i : Fin n,
            fderiv ℝ (fun y =>
              fderiv ℝ (fun z => rexp (-⟪v, z⟫_ℝ) * h z) y (EuclideanSpace.single i 1))
              x (EuclideanSpace.single i 1)) +
          2 * ⟪v, gradient (fun z => rexp (-⟪v, z⟫_ℝ) * h z) x⟫_ℝ)
      = -(rexp ⟪v, x⟫_ℝ *
            (∑ i : Fin n,
              fderiv ℝ (fun y =>
                fderiv ℝ (fun z => rexp (-⟪v, z⟫_ℝ) * h z) y (EuclideanSpace.single i 1))
                x (EuclideanSpace.single i 1)) +
          rexp ⟪v, x⟫_ℝ * (2 * ⟪v, gradient (fun z => rexp (-⟪v, z⟫_ℝ) * h z) x⟫_ℝ)) := by ring
    _ = -(((∑ i : Fin n,
            fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1))
              x (EuclideanSpace.single i 1)) -
            2 * ⟪v, gradient h x⟫_ℝ + ‖v‖ ^ 2 * h x) +
          (2 * ⟪v, gradient h x⟫_ℝ - 2 * ‖v‖ ^ 2 * h x)) := by rw [hlap, hgrad]
    _ = -(∑ i : Fin n,
            fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1))
              x (EuclideanSpace.single i 1)) +
          ‖v‖ ^ 2 * h x := by ring

/-!
## 3. Dimension-Free & Drift-Free Order-1 and Order-2 Constant-Drift Weak-`(1, 1)` Theorems
(`the accompanying exposition Theorem 2.1(1) & (3)`, eq. `(2.3)`)
-/

/-- Concrete constant-drift measure `dμ_v(x) = exp(2 * ⟪v, x⟫_ℝ) dx` on `EuclideanSpace ℝ (Fin n)`
(`Mukherjee 2026` §2.2; `the accompanying exposition` lines 81 & 91). -/
noncomputable def driftMeasure (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)))

/-- `driftMeasure n v` is automatically `σ`-finite for every `n : ℕ` and `v : EuclideanSpace ℝ (Fin n)`. -/
instance instSigmaFiniteDriftMeasure (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    SigmaFinite (driftMeasure n v) := by
  unfold driftMeasure
  infer_instance

/-- At zero drift `v = 0`, `driftMeasure n 0` coincides identically with Euclidean Lebesgue `volume`. -/
theorem driftMeasure_zero_eq_volume (n : ℕ) :
    driftMeasure n 0 = (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  unfold driftMeasure
  simp

/-- Explicit Lebesgue integral formula against `driftMeasure n v` for arbitrary `F : ℝⁿ → ℝ≥0∞`. -/
theorem lintegral_driftMeasure_eq {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ENNReal) :
    ∫⁻ x, F x ∂(driftMeasure n v) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ)) * F x ∂volume := by
  unfold driftMeasure
  have hd_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (Real.exp (2 * ⟪v, x⟫_ℝ))) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.exp (2 * ⟪v, x⟫_ℝ)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id))
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hd_meas.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- **Ground-State Multiplication `U g(x) = exp ⟪v, x⟫_ℝ • g(x)` Is an Exact `L²` Isometry
`L²(driftMeasure n v) → L²(volume)` (`Mukherjee 2026` §2.2, eq. `(2.2)`; `the accompanying exposition` line 82):**
for every normed group `H` and every `g : EuclideanSpace ℝ (Fin n) → H`,
`∫⁻ x, ‖Real.exp ⟪v, x⟫_ℝ • g x‖ₑ ^ 2 ∂volume = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂(driftMeasure n v)`. -/
theorem groundState_unitary_lintegral_sq_eq {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → H) :
    ∫⁻ x, ‖Real.exp ⟪v, x⟫_ℝ • g x‖ₑ ^ 2 ∂volume =
      ∫⁻ x, ‖g x‖ₑ ^ 2 ∂(driftMeasure n v) := by
  rw [lintegral_driftMeasure_eq]
  refine lintegral_congr fun x => ?_
  have hexp_pos : 0 ≤ Real.exp ⟪v, x⟫_ℝ := (Real.exp_pos _).le
  have hnorm : ‖Real.exp ⟪v, x⟫_ℝ • g x‖ = Real.exp ⟪v, x⟫_ℝ * ‖g x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hexp_pos]
  rw [← ofReal_norm, ← ofReal_norm, hnorm,
    ← ENNReal.ofReal_pow (mul_nonneg hexp_pos (norm_nonneg _)),
    ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- Bochner `L²` form of `groundState_unitary_lintegral_sq_eq` (`Mukherjee 2026` §2.2, eq. `(2.2)`):
for any `volume`-a.e. strongly measurable `g : EuclideanSpace ℝ (Fin n) → ℝ`,
`∫ x, (Real.exp ⟪v, x⟫_ℝ * g x) ^ 2 ∂volume = ∫ x, (g x) ^ 2 ∂(driftMeasure n v)`. -/
theorem groundState_unitary_integral_sq_eq {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    ∫ x, (Real.exp ⟪v, x⟫_ℝ * g x) ^ 2 ∂volume =
      ∫ x, (g x) ^ 2 ∂(driftMeasure n v) := by
  have hexp_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => Real.exp ⟪v, x⟫_ℝ) volume :=
    (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  have hlhs_meas : AEStronglyMeasurable
      (fun x => (Real.exp ⟪v, x⟫_ℝ * g x) ^ 2) volume :=
    (hexp_meas.mul hg).pow 2
  have hrhs_meas : AEStronglyMeasurable
      (fun x => (g x) ^ 2) (driftMeasure n v) :=
    (hg.mono_ac (withDensity_absolutelyContinuous volume _)).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hlhs_meas,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hrhs_meas]
  congr 1
  have hlhs_eq : ∫⁻ x, ENNReal.ofReal ((Real.exp ⟪v, x⟫_ℝ * g x) ^ 2) ∂volume =
      ∫⁻ x, ‖Real.exp ⟪v, x⟫_ℝ • g x‖ₑ ^ 2 ∂volume := by
    refine lintegral_congr fun x => ?_
    rw [smul_eq_mul, ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hrhs_eq : ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂(driftMeasure n v) =
      ∫⁻ x, ‖g x‖ₑ ^ 2 ∂(driftMeasure n v) := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlhs_eq, hrhs_eq]
  exact groundState_unitary_lintegral_sq_eq v g

/-- **(1) Order-1 Constant-Drift Riesz Transform Weak-`(1, 1)` Bound `≤ 2` (`the accompanying exposition`
Theorem 2.1(1), recovering `Mukherjee 2026` Theorem 1.1 across all `n` and all `v ∈ ℝⁿ`):**
direct specialization of `ObstacleWeakOneOne.order1_riesz_contraction_weakOneOne_le_two` to
`driftMeasure n v`. -/
theorem constant_drift_order1_riesz_weakOneOne_le_two {n : ℕ} {G₁ : Type*}
    [SeminormedAddCommGroup G₁] (v : EuclideanSpace ℝ (Fin n))
    (R_v : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → G₁)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : Integrable f (driftMeasure n v))
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable (fun x => (h x) ^ 2) (driftMeasure n v) →
        Integrable (fun x => ‖R_v h x‖ ^ 2) (driftMeasure n v) ∧
          ∫ x, ‖R_v h x‖ ^ 2 ∂(driftMeasure n v) ≤ ∫ x, (h x) ^ 2 ∂(driftMeasure n v))
    (hbal : HasSignedPartialBalayageAt (driftMeasure n v) R_v f lam) :
    ENNReal.ofReal lam * (driftMeasure n v) {x | lam < ‖R_v f x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v) :=
  order1_riesz_contraction_weakOneOne_le_two (driftMeasure n v) R_v hlam hf hL2 hbal

/-- Global `weakL1` form of `constant_drift_order1_riesz_weakOneOne_le_two`. -/
theorem constant_drift_order1_riesz_weakL1_le_two {n : ℕ} {G₁ : Type*}
    [SeminormedAddCommGroup G₁] (v : EuclideanSpace ℝ (Fin n))
    (R_v : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → G₁)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f (driftMeasure n v))
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable (fun x => (h x) ^ 2) (driftMeasure n v) →
        Integrable (fun x => ‖R_v h x‖ ^ 2) (driftMeasure n v) ∧
          ∫ x, ‖R_v h x‖ ^ 2 ∂(driftMeasure n v) ≤ ∫ x, (h x) ^ 2 ∂(driftMeasure n v))
    (hbal : ∀ lam : ℝ, 0 < lam → HasSignedPartialBalayageAt (driftMeasure n v) R_v f lam) :
    weakL1 (driftMeasure n v) (fun x => ‖R_v f x‖ₑ) ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v) :=
  weakL1_enorm_le_of_forall_pos (driftMeasure n v) (R_v f) _ 2 fun _ hlam =>
    constant_drift_order1_riesz_weakOneOne_le_two v R_v hlam hf hL2 (hbal _ hlam)

/-- **(2) Order-2 Constant-Drift Hessian Weak-`(1, 1)` Bound `≤ 2` via Integrated Bochner Isometry
at `c = 0` (`the accompanying exposition` Theorem 2.1(2)–(3), eqs. `(2.2)`–`(2.3)`):**
direct specialization of `ObstacleWeakOneOne.bochner_integrated_joint_hessian_grad_weakOneOne_le_two`
at curvature `c = 0` (`Ric_{ϕ_v} = 0`) on `driftMeasure n v`, using the exact constant-drift
Bochner–Plancherel `L²(driftMeasure n v)` isometry `∫ ‖Hess_op (Res h)‖² = ∫ (L_v (Res h))²`. -/
theorem constant_drift_bochner_order2_hessian_weakOneOne_le_two {n : ℕ} {G₂ G₁ : Type*}
    [SeminormedAddCommGroup G₂] [SeminormedAddCommGroup G₁]
    (v : EuclideanSpace ℝ (Fin n))
    (L_v Res : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Hess_op : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → G₂)
    (Grad_op : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → G₁)
    {f up um μp μm : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : Integrable f (driftMeasure n v))
    (hμp_int : Integrable μp (driftMeasure n v))
    (hμm_int : Integrable μm (driftMeasure n v))
    (hμp : ∀ᵐ x ∂(driftMeasure n v), 0 ≤ μp x ∧ μp x ≤ lam)
    (hμm : ∀ᵐ x ∂(driftMeasure n v), 0 ≤ μm x ∧ μm x ≤ lam)
    (hmass_p : ∫ x, μp x ∂(driftMeasure n v) ≤ ∫ x, max (f x) 0 ∂(driftMeasure n v))
    (hmass_m : ∫ x, μm x ∂(driftMeasure n v) ≤ ∫ x, max (-f x) 0 ∂(driftMeasure n v))
    (hact_p : ENNReal.ofReal lam * (driftMeasure n v) {x | 0 < up x} ≤
      ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂(driftMeasure n v))
    (hact_m : ENNReal.ofReal lam * (driftMeasure n v) {x | 0 < um x} ≤
      ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂(driftMeasure n v))
    (hloc : ∀ᵐ x ∂(driftMeasure n v), x ∉ ({y | 0 < up y} ∪ {y | 0 < um y}) →
      Hess_op (Res f) x = Hess_op (Res (fun y => μp y - μm y)) x ∧
      Grad_op (Res f) x = Grad_op (Res (fun y => μp y - μm y)) x)
    (hbochner_int : Integrable
      (fun x => ‖Hess_op (Res (fun y => μp y - μm y)) x‖ ^ 2) (driftMeasure n v))
    (hisom : ∫ x, ‖Hess_op (Res (fun y => μp y - μm y)) x‖ ^ 2 ∂(driftMeasure n v) =
      ∫ x, (L_v (Res (fun y => μp y - μm y)) x) ^ 2 ∂(driftMeasure n v))
    (hres : ∫ x, (L_v (Res (fun y => μp y - μm y)) x) ^ 2 ∂(driftMeasure n v) ≤
      ∫ x, (μp x - μm x) ^ 2 ∂(driftMeasure n v)) :
    ENNReal.ofReal lam * (driftMeasure n v) {x | lam < ‖Hess_op (Res f) x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v) := by
  have hbochner_int0 : Integrable
      (fun x => ‖Hess_op (Res (fun y => μp y - μm y)) x‖ ^ 2 +
        (0 : ℝ) * ‖Grad_op (Res (fun y => μp y - μm y)) x‖ ^ 2) (driftMeasure n v) := by
    simpa using hbochner_int
  have hbochner0 : ∫ x, (‖Hess_op (Res (fun y => μp y - μm y)) x‖ ^ 2 +
        (0 : ℝ) * ‖Grad_op (Res (fun y => μp y - μm y)) x‖ ^ 2) ∂(driftMeasure n v) ≤
      ∫ x, (L_v (Res (fun y => μp y - μm y)) x) ^ 2 ∂(driftMeasure n v) := by
    simpa using hisom.le
  have hpair := bochner_integrated_joint_hessian_grad_weakOneOne_le_two
    (driftMeasure n v) L_v Res Hess_op Grad_op (le_refl (0 : ℝ)) hlam hf
    hμp_int hμm_int hμp hμm hmass_p hmass_m hact_p hact_m hloc
    hbochner_int0 hbochner0 hres
  exact hpair.1.trans hpair.2

/-- **(3) Real-Valued Order-2 Constant-Drift Hessian Weak-`(1, 1)` Theorem `≤ 2` (`the accompanying exposition`
Theorem 2.1(3), eq. `(2.3)`, real case):**
for every `n : ℕ` (in particular every `n ≥ 1`), every `v : EuclideanSpace ℝ (Fin n)`, and every
signed real `f ∈ L¹(driftMeasure n v)`, under `HasSignedPartialBalayageAt (driftMeasure n v) H_v f lam`
and `L²(driftMeasure n v)` contraction/isometry, `H_v` satisfies weak-`(1, 1)` constant `≤ 2`. -/
theorem constant_drift_order2_hessian_weakOneOne_le_two {n : ℕ} {G₂ : Type*}
    [SeminormedAddCommGroup G₂] (v : EuclideanSpace ℝ (Fin n))
    (H_v : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → G₂)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : Integrable f (driftMeasure n v))
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable h (driftMeasure n v) →
      Integrable (fun x => (h x) ^ 2) (driftMeasure n v) →
        Integrable (fun x => ‖H_v h x‖ ^ 2) (driftMeasure n v) ∧
          ∫ x, ‖H_v h x‖ ^ 2 ∂(driftMeasure n v) ≤ ∫ x, (h x) ^ 2 ∂(driftMeasure n v))
    (hbal : HasSignedPartialBalayageAt (driftMeasure n v) H_v f lam) :
    ENNReal.ofReal lam * (driftMeasure n v) {x | lam < ‖H_v f x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v) := by
  rcases hbal with ⟨up, um, μp, μm, hμp_int, hμm_int, hμp, hμm, hmp, hmm, hap, ham, hloc⟩
  have hmeas : AEStronglyMeasurable (fun x => μp x - μm x) (driftMeasure n v) :=
    hμp_int.aestronglyMeasurable.sub hμm_int.aestronglyMeasurable
  have hsq_int : Integrable (fun x => (μp x - μm x) ^ 2) (driftMeasure n v) :=
    integrable_sq_signed_balayage hμp_int hμm_int hμp hμm
  rcases hL2 (fun x => μp x - μm x) hmeas hsq_int with ⟨hH_int, hH_le⟩
  exact signed_partial_balayage_weakOneOne_le_two (driftMeasure n v) H_v hlam hf
    hμp_int hμm_int hμp hμm hmp hmm hap ham hloc hH_int hH_le

/-- Exact `L²(driftMeasure n v)` isometry specialization (`eq. (2.2)` → `eq. (2.3)` real case)
for `n ≥ 1`. -/
theorem constant_drift_order2_hessian_isometry_weakOneOne_le_two {n : ℕ} (_hn : 1 ≤ n)
    {G₂ : Type*} [SeminormedAddCommGroup G₂] (v : EuclideanSpace ℝ (Fin n))
    (H_v : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → G₂)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : Integrable f (driftMeasure n v))
    (hisom : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable h (driftMeasure n v) →
      Integrable (fun x => (h x) ^ 2) (driftMeasure n v) →
        Integrable (fun x => ‖H_v h x‖ ^ 2) (driftMeasure n v) ∧
          ∫ x, ‖H_v h x‖ ^ 2 ∂(driftMeasure n v) = ∫ x, (h x) ^ 2 ∂(driftMeasure n v))
    (hbal : HasSignedPartialBalayageAt (driftMeasure n v) H_v f lam) :
    ENNReal.ofReal lam * (driftMeasure n v) {x | lam < ‖H_v f x‖} ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v) :=
  constant_drift_order2_hessian_weakOneOne_le_two v H_v hlam hf
    (fun h hm hh => ⟨(hisom h hm hh).1, (hisom h hm hh).2.le⟩) hbal

/-- Global `weakL1` quasinorm form of `constant_drift_order2_hessian_weakOneOne_le_two`
(`‖H_v f‖_{L^{1,∞}(μ_v)} ≤ 2 ‖f‖_{L¹(μ_v)}`). -/
theorem constant_drift_order2_hessian_weakL1_le_two {n : ℕ} {G₂ : Type*}
    [SeminormedAddCommGroup G₂] (v : EuclideanSpace ℝ (Fin n))
    (H_v : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → G₂)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f (driftMeasure n v))
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable h (driftMeasure n v) →
      Integrable (fun x => (h x) ^ 2) (driftMeasure n v) →
        Integrable (fun x => ‖H_v h x‖ ^ 2) (driftMeasure n v) ∧
          ∫ x, ‖H_v h x‖ ^ 2 ∂(driftMeasure n v) ≤ ∫ x, (h x) ^ 2 ∂(driftMeasure n v))
    (hbal : ∀ lam : ℝ, 0 < lam → HasSignedPartialBalayageAt (driftMeasure n v) H_v f lam) :
    weakL1 (driftMeasure n v) (fun x => ‖H_v f x‖ₑ) ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v) :=
  weakL1_enorm_le_of_forall_pos (driftMeasure n v) (H_v f) _ 2 fun _ hlam =>
    constant_drift_order2_hessian_weakOneOne_le_two v H_v hlam hf hL2 (hbal _ hlam)

/-- Predicate packaging the four-quadrant partial-balayage hypotheses (`the accompanying exposition` Theorem 1.1,
lines 69–72) at height `lam` for a complex-valued input `g : M → ℂ` relative to a complex-input
operator `H_op : (M → ℂ) → M → G`:
there exist partial-balayage pairs `(u₁p, μ₁p)` for `(Re g)⁺`, `(u₁m, μ₁m)` for `(Re g)⁻`,
`(u₂p, μ₂p)` for `(Im g)⁺`, and `(u₂m, μ₂m)` for `(Im g)⁻` obeying `(1.3)`–`(1.4)` such that
`‖H_op g‖ = ‖H_op ((μ₁p - μ₁m) + i (μ₂p - μ₂m))‖` `μ`-a.e. outside the four-quadrant active union. -/
def HasComplexFourQuadrantBalayageAt {M G : Type*} [MeasurableSpace M] (μ : Measure M)
    [SeminormedAddCommGroup G] (H_op : (M → ℂ) → M → G) (g : M → ℂ) (lam : ℝ) : Prop :=
  ∃ u₁p u₁m u₂p u₂m μ₁p μ₁m μ₂p μ₂m : M → ℝ,
    Integrable μ₁p μ ∧ Integrable μ₁m μ ∧ Integrable μ₂p μ ∧ Integrable μ₂m μ ∧
    (∀ᵐ x ∂μ, 0 ≤ μ₁p x ∧ μ₁p x ≤ lam) ∧
    (∀ᵐ x ∂μ, 0 ≤ μ₁m x ∧ μ₁m x ≤ lam) ∧
    (∀ᵐ x ∂μ, 0 ≤ μ₂p x ∧ μ₂p x ≤ lam) ∧
    (∀ᵐ x ∂μ, 0 ≤ μ₂m x ∧ μ₂m x ≤ lam) ∧
    (∫ x, μ₁p x ∂μ ≤ ∫ x, max (g x).re 0 ∂μ) ∧
    (∫ x, μ₁m x ∂μ ≤ ∫ x, max (-(g x).re) 0 ∂μ) ∧
    (∫ x, μ₂p x ∂μ ≤ ∫ x, max (g x).im 0 ∂μ) ∧
    (∫ x, μ₂m x ∂μ ≤ ∫ x, max (-(g x).im) 0 ∂μ) ∧
    (ENNReal.ofReal lam * μ {x | 0 < u₁p x} ≤ ∫⁻ x, ENNReal.ofReal (max (g x).re 0) ∂μ) ∧
    (ENNReal.ofReal lam * μ {x | 0 < u₁m x} ≤ ∫⁻ x, ENNReal.ofReal (max (-(g x).re) 0) ∂μ) ∧
    (ENNReal.ofReal lam * μ {x | 0 < u₂p x} ≤ ∫⁻ x, ENNReal.ofReal (max (g x).im 0) ∂μ) ∧
    (ENNReal.ofReal lam * μ {x | 0 < u₂m x} ≤ ∫⁻ x, ENNReal.ofReal (max (-(g x).im) 0) ∂μ) ∧
    (∀ᵐ x ∂μ,
      x ∉ ({y | 0 < u₁p y} ∪ {y | 0 < u₁m y} ∪ {y | 0 < u₂p y} ∪ {y | 0 < u₂m y}) →
        ‖H_op g x‖ = ‖H_op (fun y =>
          ((μ₁p y - μ₁m y : ℝ) : ℂ) + ((μ₂p y - μ₂m y : ℝ) : ℂ) * Complex.I) x‖)

/-- Pre-averaged four-quadrant weak bound `≤ 2 * ∫ (|Re g| + |Im g|) ∂μ` for any complex-input
operator that is `L²(μ; ℂ)`-contractive on `μ`-a.e. strongly measurable functions and obeys
`HasComplexFourQuadrantBalayageAt`. -/
theorem complex_fourQuadrant_pre_averaged_bound_ae {M G : Type*} [MeasurableSpace M] (μ : Measure M)
    [SeminormedAddCommGroup G] (H_op : (M → ℂ) → M → G)
    {g : M → ℂ} {lam : ℝ} (hlam : 0 < lam) (hg : Integrable g μ)
    (hL2 : ∀ h : M → ℂ, AEStronglyMeasurable h μ → Integrable (fun x => ‖h x‖ ^ 2) μ →
      Integrable (fun x => ‖H_op h x‖ ^ 2) μ ∧ ∫ x, ‖H_op h x‖ ^ 2 ∂μ ≤ ∫ x, ‖h x‖ ^ 2 ∂μ)
    (hbal : HasComplexFourQuadrantBalayageAt μ H_op g lam) :
    ENNReal.ofReal lam * μ {x | lam < ‖H_op g x‖} ≤
      ENNReal.ofReal (2 * ∫ x, (|(g x).re| + |(g x).im|) ∂μ) := by
  rcases hbal with ⟨u₁p, u₁m, u₂p, u₂m, μ₁p, μ₁m, μ₂p, μ₂m,
    hμ₁p_int, hμ₁m_int, hμ₂p_int, hμ₂m_int,
    hμ₁p, hμ₁m, hμ₂p, hμ₂m,
    hm₁p, hm₁m, hm₂p, hm₂m,
    ha₁p, ha₁m, ha₂p, ha₂m, hloc⟩
  have hg_re : Integrable (fun x => (g x).re) μ := Complex.reCLM.integrable_comp hg
  have hg_im : Integrable (fun x => (g x).im) μ := Complex.imCLM.integrable_comp hg
  let μc : M → ℂ := fun y =>
    ((μ₁p y - μ₁m y : ℝ) : ℂ) + ((μ₂p y - μ₂m y : ℝ) : ℂ) * Complex.I
  have hμc_meas : AEStronglyMeasurable μc μ := by
    have h1 : AEStronglyMeasurable (fun y => ((μ₁p y - μ₁m y : ℝ) : ℂ)) μ :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        (hμ₁p_int.sub hμ₁m_int).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun y => ((μ₂p y - μ₂m y : ℝ) : ℂ)) μ :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        (hμ₂p_int.sub hμ₂m_int).aestronglyMeasurable
    exact h1.add (h2.mul_const Complex.I)
  have hμc_norm_sq : (fun x => ‖μc x‖ ^ 2) =
      fun x => (μ₁p x - μ₁m x) ^ 2 + (μ₂p x - μ₂m x) ^ 2 := by
    ext x
    exact complex_norm_sq_ofReal_add_ofReal_mul_I (μ₁p x - μ₁m x) (μ₂p x - μ₂m x)
  have hsq₁_int : Integrable (fun x => (μ₁p x - μ₁m x) ^ 2) μ :=
    integrable_sq_signed_balayage hμ₁p_int hμ₁m_int hμ₁p hμ₁m
  have hsq₂_int : Integrable (fun x => (μ₂p x - μ₂m x) ^ 2) μ :=
    integrable_sq_signed_balayage hμ₂p_int hμ₂m_int hμ₂p hμ₂m
  have hμc_sq_int : Integrable (fun x => ‖μc x‖ ^ 2) μ := by
    rw [hμc_norm_sq]
    exact hsq₁_int.add hsq₂_int
  have hL2_1 := signed_balayage_L2_energy_le μ hlam.le hg_re hμ₁p_int hμ₁m_int hμ₁p hμ₁m hm₁p hm₁m
  have hL2_2 := signed_balayage_L2_energy_le μ hlam.le hg_im hμ₂p_int hμ₂m_int hμ₂p hμ₂m hm₂p hm₂m
  rcases hL2 μc hμc_meas hμc_sq_int with ⟨hH_int, hH_le⟩
  let S : ℝ := ∫ x, (|(g x).re| + |(g x).im|) ∂μ
  have hS_split : S = (∫ x, |(g x).re| ∂μ) + ∫ x, |(g x).im| ∂μ :=
    integral_add hg_re.abs hg_im.abs
  have hS_nn : 0 ≤ S := integral_nonneg fun _ => by positivity
  have hH_S : ∫ x, ‖H_op μc x‖ ^ 2 ∂μ ≤ lam * S := by
    calc
      ∫ x, ‖H_op μc x‖ ^ 2 ∂μ
        ≤ ∫ x, ‖μc x‖ ^ 2 ∂μ := hH_le
      _ = (∫ x, (μ₁p x - μ₁m x) ^ 2 ∂μ) + ∫ x, (μ₂p x - μ₂m x) ^ 2 ∂μ := by
          rw [hμc_norm_sq, integral_add hsq₁_int hsq₂_int]
      _ ≤ lam * ∫ x, |(g x).re| ∂μ + lam * ∫ x, |(g x).im| ∂μ := add_le_add hL2_1 hL2_2
      _ = lam * S := by rw [hS_split, mul_add]
  have hcheb : ENNReal.ofReal lam * μ {x | lam < ‖H_op μc x‖} ≤ ENNReal.ofReal S := by
    calc
      ENNReal.ofReal lam * μ {x | lam < ‖H_op μc x‖}
        ≤ ENNReal.ofReal ((lam * S) / lam) :=
          chebyshev_sq_le_ofReal_div μ (H_op μc) hlam hH_int hH_S
      _ = ENNReal.ofReal S := by rw [mul_div_cancel_left₀ _ hlam.ne']
  have hact₁ := signed_balayage_active_union_le μ hg_re.aemeasurable ha₁p ha₁m
  have hact₂ := signed_balayage_active_union_le μ hg_im.aemeasurable ha₂p ha₂m
  let Ω := {y | 0 < u₁p y} ∪ {y | 0 < u₁m y} ∪ {y | 0 < u₂p y} ∪ {y | 0 < u₂m y}
  have hΩ_eq : Ω = ({y | 0 < u₁p y} ∪ {y | 0 < u₁m y}) ∪
      ({y | 0 < u₂p y} ∪ {y | 0 < u₂m y}) := by
    ext y; simp [Ω, or_assoc]
  have hΩ_le : ENNReal.ofReal lam * μ Ω ≤ ENNReal.ofReal S := by
    calc
      ENNReal.ofReal lam * μ Ω
        ≤ ENNReal.ofReal lam *
            (μ ({y | 0 < u₁p y} ∪ {y | 0 < u₁m y}) +
             μ ({y | 0 < u₂p y} ∪ {y | 0 < u₂m y})) := by
          rw [hΩ_eq]
          gcongr
          exact measure_union_le _ _
      _ = ENNReal.ofReal lam * μ ({y | 0 < u₁p y} ∪ {y | 0 < u₁m y}) +
            ENNReal.ofReal lam * μ ({y | 0 < u₂p y} ∪ {y | 0 < u₂m y}) := mul_add _ _ _
      _ ≤ (∫⁻ x, ‖(g x).re‖ₑ ∂μ) + ∫⁻ x, ‖(g x).im‖ₑ ∂μ := add_le_add hact₁ hact₂
      _ = ENNReal.ofReal (∫ x, |(g x).re| ∂μ) + ENNReal.ofReal (∫ x, |(g x).im| ∂μ) := by
          rw [← ofReal_integral_abs_eq_lintegral_enorm μ hg_re,
              ← ofReal_integral_abs_eq_lintegral_enorm μ hg_im]
      _ = ENNReal.ofReal S := by
          rw [hS_split,
              ← ENNReal.ofReal_add (integral_nonneg fun _ => abs_nonneg _)
                (integral_nonneg fun _ => abs_nonneg _)]
  have hae : ({x | lam < ‖H_op g x‖} : Set M) ≤ᵐ[μ] (Ω ∪ {x | lam < ‖H_op μc x‖}) := by
    filter_upwards [hloc] with x hx hlt
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · right
      change lam < ‖H_op μc x‖
      rwa [← hx hxΩ]
  have hmeas : μ {x | lam < ‖H_op g x‖} ≤ μ Ω + μ {x | lam < ‖H_op μc x‖} :=
    (measure_mono_ae hae).trans (measure_union_le _ _)
  calc
    ENNReal.ofReal lam * μ {x | lam < ‖H_op g x‖}
      ≤ ENNReal.ofReal lam * (μ Ω + μ {x | lam < ‖H_op μc x‖}) := by gcongr
    _ = ENNReal.ofReal lam * μ Ω + ENNReal.ofReal lam * μ {x | lam < ‖H_op μc x‖} :=
        mul_add _ _ _
    _ ≤ ENNReal.ofReal S + ENNReal.ofReal S := add_le_add hΩ_le hcheb
    _ = ENNReal.ofReal (2 * S) := by
        rw [← ENNReal.ofReal_add hS_nn hS_nn]
        ring_nf

/-- Pre-averaged four-quadrant weak bound `≤ 2 * ∫ (|Re g| + |Im g|) ∂μ` for any complex-input
`L²(μ; ℂ)`-contractive operator obeying `HasComplexFourQuadrantBalayageAt`. -/
theorem complex_fourQuadrant_pre_averaged_bound {M G : Type*} [MeasurableSpace M] (μ : Measure M)
    [SeminormedAddCommGroup G] (H_op : (M → ℂ) → M → G)
    {g : M → ℂ} {lam : ℝ} (hlam : 0 < lam) (hg : Integrable g μ)
    (hL2 : ∀ h : M → ℂ, Integrable (fun x => ‖h x‖ ^ 2) μ →
      Integrable (fun x => ‖H_op h x‖ ^ 2) μ ∧ ∫ x, ‖H_op h x‖ ^ 2 ∂μ ≤ ∫ x, ‖h x‖ ^ 2 ∂μ)
    (hbal : HasComplexFourQuadrantBalayageAt μ H_op g lam) :
    ENNReal.ofReal lam * μ {x | lam < ‖H_op g x‖} ≤
      ENNReal.ofReal (2 * ∫ x, (|(g x).re| + |(g x).im|) ∂μ) :=
  complex_fourQuadrant_pre_averaged_bound_ae μ H_op hlam hg (fun h _ hh => hL2 h hh) hbal

/-- **(4) Complex-Valued Constant-Drift Order-1 & Order-2 Weak-`(1, 1)` Bound `≤ 8 / π`
(`the accompanying exposition` Theorem 2.1(1) & (3), eq. `(2.3)`, complex case):**
for every `n : ℕ` (in particular `n ≥ 1`), every `v : EuclideanSpace ℝ (Fin n)`, and every
`f : EuclideanSpace ℝ (Fin n) → ℂ` with `Integrable f (driftMeasure n v)`, under four-quadrant
balayage at `e^{iθ} f`, complex `L²(driftMeasure n v)` contraction/isometry, and `U(1)` phase
invariance `‖H_v (e^{iθ} f) x‖ = ‖H_v f x‖`, `H_v` satisfies the complex weak-`(1, 1)` bound
`ENNReal.ofReal lam * (driftMeasure n v) {x | lam < ‖H_v f x‖} ≤
  ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v)`. -/
theorem constant_drift_complex_weakOneOne_le_eight_div_pi {n : ℕ} {G : Type*}
    [SeminormedAddCommGroup G] (v : EuclideanSpace ℝ (Fin n))
    (H_v : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → G)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hf : Integrable f (driftMeasure n v))
    (hphase : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖H_v (fun y => Complex.exp (θ * Complex.I) * f y) x‖ = ‖H_v f x‖)
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℂ,
      Integrable (fun x => ‖h x‖ ^ 2) (driftMeasure n v) →
        Integrable (fun x => ‖H_v h x‖ ^ 2) (driftMeasure n v) ∧
          ∫ x, ‖H_v h x‖ ^ 2 ∂(driftMeasure n v) ≤ ∫ x, ‖h x‖ ^ 2 ∂(driftMeasure n v))
    (hbal : ∀ θ : ℝ, HasComplexFourQuadrantBalayageAt (driftMeasure n v) H_v
      (fun y => Complex.exp (θ * Complex.I) * f y) lam) :
    ENNReal.ofReal lam * (driftMeasure n v) {x | lam < ‖H_v f x‖} ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v) := by
  refine complex_eight_over_pi_upgrade (driftMeasure n v) (fun g x => ‖H_v g x‖)
    hf hlam hphase fun θ => ?_
  have hfθ : Integrable (fun y => Complex.exp (θ * Complex.I) * f y) (driftMeasure n v) :=
    hf.const_mul (Complex.exp (θ * Complex.I))
  exact complex_fourQuadrant_pre_averaged_bound (driftMeasure n v) H_v hlam hfθ hL2 (hbal θ)

/-- Global `weakL1` quasinorm form of `constant_drift_complex_weakOneOne_le_eight_div_pi`
(`‖H_v f‖_{L^{1,∞}(μ_v)} ≤ (8 / π) ‖f‖_{L¹(μ_v; ℂ)}`, matching `the accompanying exposition` eq. `(2.3)`). -/
theorem constant_drift_complex_weakL1_le_eight_div_pi {n : ℕ} {G : Type*}
    [SeminormedAddCommGroup G] (v : EuclideanSpace ℝ (Fin n))
    (H_v : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → G)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f (driftMeasure n v))
    (hphase : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖H_v (fun y => Complex.exp (θ * Complex.I) * f y) x‖ = ‖H_v f x‖)
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℂ,
      Integrable (fun x => ‖h x‖ ^ 2) (driftMeasure n v) →
        Integrable (fun x => ‖H_v h x‖ ^ 2) (driftMeasure n v) ∧
          ∫ x, ‖H_v h x‖ ^ 2 ∂(driftMeasure n v) ≤ ∫ x, ‖h x‖ ^ 2 ∂(driftMeasure n v))
    (hbal : ∀ (lam : ℝ), 0 < lam → ∀ θ : ℝ,
      HasComplexFourQuadrantBalayageAt (driftMeasure n v) H_v
        (fun y => Complex.exp (θ * Complex.I) * f y) lam) :
    weakL1 (driftMeasure n v) (fun x => ‖H_v f x‖ₑ) ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v) :=
  weakL1_enorm_le_of_forall_pos (driftMeasure n v) (H_v f) _ (8 / Real.pi) fun _ hlam =>
    constant_drift_complex_weakOneOne_le_eight_div_pi v H_v hlam hf hphase hL2 (hbal _ hlam)

/-- **Automatic Phase-Invariance Bridge for Real-Linear Constant-Drift Operators (`the accompanying exposition`
Theorem 1.1 & Theorem 2.1, eq. `(2.3)`):**
for any real-linear Hilbert-bundle operator `H_v_real : (ℝⁿ → ℝ) → ℝⁿ → H` (`InnerProductSpace ℝ H`)
that is `L²(driftMeasure n v)`-contractive and satisfies `ObstacleWeakOneOne.HasSignedPartialBalayageAt`
on the real and imaginary parts of `e^{iθ} f`, Hermitian cross-term cancellation proves `U(1)` phase
invariance automatically and yields the `8 / π` weak-`(1, 1)` bound with no separate phase hypothesis. -/
theorem constant_drift_realLinear_complex_weakOneOne_le_eight_div_pi {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : EuclideanSpace ℝ (Fin n))
    (H_v_real : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → H)
    (hlin_sub : ∀ (a b : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      H_v_real (fun y => a * g₁ y - b * g₂ y) x = a • H_v_real g₁ x - b • H_v_real g₂ x)
    (hlin_add : ∀ (a b : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      H_v_real (fun y => a * g₁ y + b * g₂ y) x = a • H_v_real g₁ x + b • H_v_real g₂ x)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hf : Integrable f (driftMeasure n v))
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable h (driftMeasure n v) →
      Integrable (fun x => (h x) ^ 2) (driftMeasure n v) →
        Integrable (fun x => ‖H_v_real h x‖ ^ 2) (driftMeasure n v) ∧
          ∫ x, ‖H_v_real h x‖ ^ 2 ∂(driftMeasure n v) ≤ ∫ x, (h x) ^ 2 ∂(driftMeasure n v))
    (hbal_re : ∀ θ : ℝ, HasSignedPartialBalayageAt (driftMeasure n v) H_v_real
      (fun y => (Complex.exp (θ * Complex.I) * f y).re) lam)
    (hbal_im : ∀ θ : ℝ, HasSignedPartialBalayageAt (driftMeasure n v) H_v_real
      (fun y => (Complex.exp (θ * Complex.I) * f y).im) lam) :
    ENNReal.ofReal lam *
        (driftMeasure n v) {x | lam <
          Real.sqrt (‖H_v_real (fun y => (f y).re) x‖ ^ 2 +
                     ‖H_v_real (fun y => (f y).im) x‖ ^ 2)} ≤
      ENNReal.ofReal (8 / Real.pi) * ∫⁻ x, ‖f x‖ₑ ∂(driftMeasure n v) := by
  let H_v_cplx : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun g x => Real.sqrt (‖H_v_real (fun y => (g y).re) x‖ ^ 2 +
                          ‖H_v_real (fun y => (g y).im) x‖ ^ 2)
  have hnorm_cplx : ∀ g x, ‖H_v_cplx g x‖ = H_v_cplx g x := fun g x => by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine complex_eight_over_pi_upgrade (driftMeasure n v) H_v_cplx hf hlam
    (fun θ x => ?_) (fun θ => ?_)
  · dsimp only [H_v_cplx]
    have hre : (fun y => (Complex.exp (θ * Complex.I) * f y).re) =
        fun y => Real.cos θ * (f y).re - Real.sin θ * (f y).im := by
      ext y
      rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have him : (fun y => (Complex.exp (θ * Complex.I) * f y).im) =
        fun y => Real.sin θ * (f y).re + Real.cos θ * (f y).im := by
      ext y
      rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    rw [hre, him, hlin_sub, hlin_add]
    exact phase_rotation_sqrt_norm_sq_add_eq _ _ θ
  · have hfθ : Integrable (fun y => Complex.exp (θ * Complex.I) * f y) (driftMeasure n v) :=
      hf.const_mul (Complex.exp (θ * Complex.I))
    have hsetθ : {x | lam < H_v_cplx (fun y => Complex.exp (θ * Complex.I) * f y) x} =
        {x | lam < ‖H_v_cplx (fun y => Complex.exp (θ * Complex.I) * f y) x‖} := by
      ext x; simp [hnorm_cplx]
    rw [hsetθ]
    refine complex_fourQuadrant_pre_averaged_bound_ae (driftMeasure n v) H_v_cplx hlam hfθ
      (fun h hh_meas hh_sq => ?_) ?_
    · have hre_sq : Integrable (fun x => ((h x).re) ^ 2) (driftMeasure n v) := by
        refine hh_sq.mono'
          ((Complex.reCLM.continuous.comp_aestronglyMeasurable hh_meas).pow 2)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linarith [sq_nonneg (h x).im]
      have him_sq : Integrable (fun x => ((h x).im) ^ 2) (driftMeasure n v) := by
        refine hh_sq.mono'
          ((Complex.imCLM.continuous.comp_aestronglyMeasurable hh_meas).pow 2)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linarith [sq_nonneg (h x).re]
      have hre_meas : AEStronglyMeasurable (fun y => (h y).re) (driftMeasure n v) :=
        Complex.reCLM.continuous.comp_aestronglyMeasurable hh_meas
      have him_meas : AEStronglyMeasurable (fun y => (h y).im) (driftMeasure n v) :=
        Complex.imCLM.continuous.comp_aestronglyMeasurable hh_meas
      rcases hL2 (fun y => (h y).re) hre_meas hre_sq with ⟨h₁_int, h₁_le⟩
      rcases hL2 (fun y => (h y).im) him_meas him_sq with ⟨h₂_int, h₂_le⟩
      have hsq_eq : (fun x => ‖H_v_cplx h x‖ ^ 2) =
          fun x => ‖H_v_real (fun y => (h y).re) x‖ ^ 2 +
                   ‖H_v_real (fun y => (h y).im) x‖ ^ 2 := by
        ext x
        rw [hnorm_cplx]
        exact Real.sq_sqrt (by positivity)
      have hnorm_split : (fun x => ‖h x‖ ^ 2) =
          fun x => ((h x).re) ^ 2 + ((h x).im) ^ 2 := by
        ext x
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [hsq_eq, hnorm_split]
      exact ⟨h₁_int.add h₂_int,
        (integral_add h₁_int h₂_int).le.trans
          ((add_le_add h₁_le h₂_le).trans (integral_add hre_sq him_sq).symm.le)⟩
    · rcases hbal_re θ with ⟨u₁p, u₁m, μ₁p, μ₁m,
        hμ₁p_int, hμ₁m_int, hμ₁p, hμ₁m, hm₁p, hm₁m, ha₁p, ha₁m, hloc₁⟩
      rcases hbal_im θ with ⟨u₂p, u₂m, μ₂p, μ₂m,
        hμ₂p_int, hμ₂m_int, hμ₂p, hμ₂m, hm₂p, hm₂m, ha₂p, ha₂m, hloc₂⟩
      refine ⟨u₁p, u₁m, u₂p, u₂m, μ₁p, μ₁m, μ₂p, μ₂m,
        hμ₁p_int, hμ₁m_int, hμ₂p_int, hμ₂m_int,
        hμ₁p, hμ₁m, hμ₂p, hμ₂m,
        hm₁p, hm₁m, hm₂p, hm₂m,
        ha₁p, ha₁m, ha₂p, ha₂m, ?_⟩
      filter_upwards [hloc₁, hloc₂] with x hx₁ hx₂ hnot
      have hnot₁ : x ∉ ({y | 0 < u₁p y} ∪ {y | 0 < u₁m y}) := fun h =>
        hnot (Or.inl (Or.inl h))
      have hnot₂ : x ∉ ({y | 0 < u₂p y} ∪ {y | 0 < u₂m y}) := by
        rintro (h | h)
        · exact hnot (Or.inl (Or.inr h))
        · exact hnot (Or.inr h)
      have hre_μ : (fun y => (((μ₁p y - μ₁m y : ℝ) : ℂ) +
            ((μ₂p y - μ₂m y : ℝ) : ℂ) * Complex.I).re) =
          fun y => μ₁p y - μ₁m y := by
        ext y; simp
      have him_μ : (fun y => (((μ₁p y - μ₁m y : ℝ) : ℂ) +
            ((μ₂p y - μ₂m y : ℝ) : ℂ) * Complex.I).im) =
          fun y => μ₂p y - μ₂m y := by
        ext y; simp
      rw [hnorm_cplx, hnorm_cplx]
      dsimp only [H_v_cplx]
      rw [hre_μ, him_μ, hx₁ hnot₁, hx₂ hnot₂]

end RieszHessianBounds
