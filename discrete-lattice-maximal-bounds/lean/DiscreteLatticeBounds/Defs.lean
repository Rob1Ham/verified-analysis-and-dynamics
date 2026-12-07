/-
Shared Definitions for Discrete Lattice Maximal Bounds (`ℤ^d`)

This module defines minimal, transparent shared definitions in standard Mathlib4 types:
* `omega_n`: Euclidean unit-ball volume `π^{n/2} / Γ(n/2 + 1)`.
* `weakL1` and `HasWeakOneOneBound`: Standard `L^{1,∞}(μ)` quasinorm and distribution-bound predicate.

All headline theorems in `Statement.lean` state mathematical propositions directly in standard
Mathlib4 types (`Real`, `ENNReal`, `MeasureTheory`, `EuclideanSpace`, `Finset`) without referencing
any project-defined wrappers.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set MeasureTheory Real
open scoped ENNReal

namespace DiscreteLatticeBounds

/-! ## 1. Euclidean Unit-Ball Volume `ω_n` -/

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

/-! ## 2. Weak `(1, 1)` (`L^{1, ∞}`) Distribution Quasinorm & Predicate -/

/-- Weak-`L¹` quasinorm `‖F‖_{L^{1,∞}(μ)} = sup_{a > 0} a · μ {x : F(x) > a}`. -/
noncomputable def weakL1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ENNReal) : ENNReal :=
  ⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a * μ {x | ENNReal.ofReal a < F x}

/-- Explicit distribution-level weak-type `(1, 1)` bound predicate:
for every threshold `lam > 0`, `lam · μ {x : F(x) > lam} ≤ C · L1norm`. -/
def HasWeakOneOneBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ENNReal) (L1norm : ENNReal) (C : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < F x} ≤ ENNReal.ofReal C * L1norm

theorem weakL1_le_iff_hasWeakOneOneBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ENNReal) (L1norm : ENNReal) (C : ℝ) :
    weakL1 μ F ≤ ENNReal.ofReal C * L1norm ↔ HasWeakOneOneBound μ F L1norm C := by
  simp [weakL1, HasWeakOneOneBound]

end DiscreteLatticeBounds
