/-
# Shared Definitions for Dimension-Free Riesz, Hessian, and Subordinated Semigroup Bounds

Minimal, transparent definitions in standard Mathlib4 types:
* `weakL1` and `HasWeakOneOneBound`: Standard `L^{1,∞}(μ)` quasinorm and weak-type `(1,1)` predicate.
* `truncAbove` and `IsSubMarkovianQuadratic`: Upper level truncation `min(u, λ)` and Beurling-Deny
  sub-Markovian quadratic energy predicate.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set MeasureTheory Real
open scoped ENNReal

namespace RieszHessianBounds

/-! ## 1. Weak `(1, 1)` (`L^{1, ∞}`) Distribution Quasinorm & Predicate -/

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

/-! ## 2. Symmetric Sub-Markovian Form / Truncation Predicates -/

/-- Upper level truncation `min(u, lam)` used in Dirichlet/Markovian obstacle arguments. -/
def truncAbove (lam : ℝ) (u : ℝ) : ℝ :=
  min u lam

/-- Predicate expressing that a nonnegative quadratic energy functional `Q : V → ℝ` decreases
under upper truncation `g = min(u, lam)` for `lam ≥ 0` (the Beurling-Deny Markovian property). -/
def IsSubMarkovianQuadratic {X : Type*} (Q : (X → ℝ) → ℝ) : Prop :=
  (∀ u, 0 ≤ Q u) ∧ ∀ (u : X → ℝ) (lam : ℝ), 0 ≤ lam → Q (fun x => min (u x) lam) ≤ Q u

end RieszHessianBounds
