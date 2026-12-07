/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Shared Definitions for Euclidean Maximal Reductions and Barriers

This file provides shared definitions in standard Mathlib4 types:
* `omega_n`: Euclidean unit-ball volume `π^{n/2} / Γ(n/2 + 1)`.
* `A_n`: Exact ball-to-heat comparison constant `Γ(n/2 + 1) (2e / n)^{n/2}`.
* `heatKernel`, `heatSemigroup`, `heatMaximal`, `heatMaximalAbs`, `hlMaximal`:
  Centered Euclidean heat and Hardy–Littlewood maximal operators on `EuclideanSpace ℝ (Fin n)`.
* `weakL1` and `HasWeakOneOneBound`: Standard `L^{1,∞}(μ)` quasinorm and distribution-bound predicate.
* `powerValue` and `powerCell`: Aurenhammer power-diagram (Laguerre cell) primitives.
* `IsSubMarkovianQuadratic`: Nonnegative quadratic energy obeying upper truncation `min(u, lam)`.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set MeasureTheory Real
open scoped ENNReal

namespace EuclideanMaximal

/-! ## 1. Unit-Ball Volume `ω_n` and Heat Comparison Factor `A_n` -/

/-- Volume of the unit Euclidean ball in `ℝⁿ`: `ω_n = √π^n / Γ(n/2 + 1) = π^{n/2} / Γ(n/2 + 1)`. -/
noncomputable def omega_n (n : ℕ) : ℝ :=
  √π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

theorem omega_n_pos (n : ℕ) : 0 < omega_n n := by
  unfold omega_n
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

theorem omega_n_eq_pi_rpow (n : ℕ) :
    omega_n n = π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  unfold omega_n
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
  ring_nf

/-- For `n ≥ 1` and `r > 0`, `volume.real (Metric.ball x r) = omega_n n * r ^ n`. -/
theorem volume_real_ball_eq_omega_n {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = omega_n n * r ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  unfold omega_n
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Exact single-time ball-to-heat comparison factor `A_n = Γ(n/2 + 1) (2e / n)^{n/2}` (`n ≥ 1`). -/
noncomputable def A_n (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + 1) * (2 * rexp 1 / (n : ℝ)) ^ ((n : ℝ) / 2)

theorem A_n_pos {n : ℕ} (hn : 0 < n) : 0 < A_n n := by
  unfold A_n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-! ## 2. Centered Euclidean Heat & Hardy–Littlewood Maximal Operators -/

/-- Centered Hardy–Littlewood maximal function over open Euclidean balls in `ℝⁿ`, valued in `ℝ≥0∞`. -/
noncomputable def hlMaximal (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ

/-- Euclidean heat kernel `h_t(y) = (4πt)^{-n/2} exp(-‖y‖² / (4t))` on `ℝⁿ`. -/
noncomputable def heatKernel (n : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * π * t) ^ (-((n : ℝ) / 2)) * rexp (-‖y‖ ^ 2 / (4 * t))

/-- Euclidean heat propagator `H_t f(x) = ∫ h_t(x - y) f(y) dy`. -/
noncomputable def heatSemigroup (n : ℕ) (t : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, heatKernel n t (x - y) * f y

/-- Unaveraged Euclidean heat maximal function `ℋ_* f(x) = sup_{t > 0} ‖H_t f(x)‖ₑ`. -/
noncomputable def heatMaximal (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ⨆ t : ℝ, ⨆ _ : 0 < t, ‖heatSemigroup n t f x‖ₑ

/-- Nonnegative Lebesgue-integral Euclidean heat maximal function `sup_{t > 0} ∫⁻ h_t(x - y) ‖f(y)‖ₑ dy`. -/
noncomputable def heatMaximalAbs (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ⨆ t : ℝ, ⨆ _ : 0 < t, ∫⁻ y, ENNReal.ofReal (heatKernel n t (x - y)) * ‖f y‖ₑ

/-! ## 3. Weak `(1, 1)` (`L^{1, ∞}`) Distribution Quasinorm & Predicate -/

/-- Weak-`L¹` quasinorm `‖F‖_{L^{1,∞}(μ)} = sup_{a > 0} a · μ {x: F(x) > a}`. -/
noncomputable def weakL1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ENNReal) : ENNReal :=
  ⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a * μ {x | ENNReal.ofReal a < F x}

/-- Explicit distribution-level weak-type `(1, 1)` bound predicate:
for every threshold `lam > 0`, `lam · μ {x: F(x) > lam} ≤ C · L1norm`. -/
def HasWeakOneOneBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ENNReal) (L1norm : ENNReal) (C : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < F x} ≤ ENNReal.ofReal C * L1norm

theorem weakL1_le_iff_hasWeakOneOneBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ENNReal) (L1norm : ENNReal) (C : ℝ) :
    weakL1 μ F ≤ ENNReal.ofReal C * L1norm ↔ HasWeakOneOneBound μ F L1norm C := by
  simp [weakL1, HasWeakOneOneBound]

/-! ## 4. Aurenhammer Power-Diagram / Moment-Ball Primitives -/

/-- Laguerre power function `π_{c, w}(x) = ‖x - c‖² - w` (with weight `w = r²` for a ball `B(c, r)`). -/
def powerValue {E : Type*} [SeminormedAddCommGroup E] (c : E) (w : ℝ) (x : E) : ℝ :=
  ‖x - c‖ ^ 2 - w

/-- Closed Aurenhammer power cell of index `i` inside an active finite family `s`:
`Vor(i; s) = {x: ∀ j ∈ s, ‖x - c_i‖² - w_i ≤ ‖x - c_j‖² - w_j}`. -/
def powerCell {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) (c : ι → E) (w : ι → ℝ) (i : ι) : Set E :=
  {x | ∀ j ∈ s, powerValue (c i) (w i) x ≤ powerValue (c j) (w j) x}

/-! ## 5. Symmetric Sub-Markovian Form / Truncation Predicates -/

/-- Upper level truncation `min(u, lam)` used in Dirichlet/Markovian obstacle arguments. -/
def truncAbove (lam : ℝ) (u : ℝ) : ℝ :=
  min u lam

/-- Predicate expressing that a nonnegative quadratic energy functional `Q: (X → ℝ) → ℝ` decreases
under upper truncation `g = min(u, lam)` for `lam ≥ 0` (the Beurling–Deny Markovian property). -/
def IsSubMarkovianQuadratic {X : Type*} (Q : (X → ℝ) → ℝ) : Prop :=
  (∀ u, 0 ≤ Q u) ∧ ∀ (u : X → ℝ) (lam : ℝ), 0 ≤ lam → Q (fun x => min (u x) lam) ≤ Q u

end EuclideanMaximal
