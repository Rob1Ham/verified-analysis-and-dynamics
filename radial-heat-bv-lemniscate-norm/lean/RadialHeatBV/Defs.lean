/-
# Shared Definitions for Radial Heat Maximal Variation and the Gauss-Lemniscate Norm

Minimal, transparent definitions in standard Mathlib4 types:
* `omega_d`: Euclidean unit-ball volume `π^{d/2} / Γ(d/2 + 1)`.
* `heatKernel`, `heatSemigroup`, `heatMaximal`: Centered Euclidean Gaussian heat semigroup and
  unaveraged heat maximal operator on `EuclideanSpace ℝ (Fin d)`.
* `gaussLemniscateConst`: Exact high-dimensional radial variation constant `Γ(1/4)² / (4 π √2)`.
* `funkHeckeDenom`, `funkHeckeNumer`, `funkHeckeRatio`: Compact `[0, π]` spherical Funk-Hecke
  integrals representing the modified-Bessel ratio `I_{d/2}(β) / I_{d/2 - 1}(β)`.
* `olverEta`, `olverPhase`, `z₀`: Olver's uniform Bessel exponent, radial heat-envelope saddle
  phase, and critical saddle point `z₀(r) = 2 r / (r² - 1)`.

All headline theorems in `Statement.lean` state mathematical propositions exclusively in terms of
Mathlib4 and Lean core constants (`#statement_constants` verified in `Audit.lean`).
-/

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set MeasureTheory Real intervalIntegral
open scoped ENNReal

namespace RadialHeatBV

/-! ## 1. Euclidean Unit-Ball Volume and Gaussian Heat Maximal Operator -/

/-- Volume of the unit Euclidean ball in `ℝ^d`: `ω_d = √π^d / Γ(d/2 + 1) = π^{d/2} / Γ(d/2 + 1)`. -/
noncomputable def omega_d (d : ℕ) : ℝ :=
  √π ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

theorem omega_d_pos (d : ℕ) : 0 < omega_d d := by
  unfold omega_d
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For `d ≥ 1` and `r > 0`, `volume.real (Metric.ball x r) = omega_d d * r ^ d`. -/
theorem volume_real_ball_eq_omega_d {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = omega_d d * r ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  unfold omega_d
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Euclidean heat kernel `h_t(y) = (4πt)^{-d/2} exp(-‖y‖² / (4t))` on `ℝ^d`. -/
noncomputable def heatKernel (d : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * π * t) ^ (-((d : ℝ) / 2)) * rexp (-‖y‖ ^ 2 / (4 * t))

/-- Euclidean heat propagator `H_t f(x) = ∫ h_t(x - y) f(y) dy`. -/
noncomputable def heatSemigroup (d : ℕ) (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, heatKernel d t (x - y) * f y

/-- Unaveraged Euclidean heat maximal function `ℋ_* f(x) = sup_{t > 0} ‖H_t f(x)‖ₑ`. -/
noncomputable def heatMaximal (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ENNReal :=
  ⨆ t : ℝ, ⨆ _ : 0 < t, ‖heatSemigroup d t f x‖ₑ

/-! ## 2. Gauss-Lemniscate Constant, Funk-Hecke Tilt Ratio, and Olver Saddle Phase -/

/-- The Gauss-lemniscate constant `c_* = Γ(1/4)² / (4 π √2) = ϖ / (2 √π) ≈ 0.739668779797`
governing the high-dimensional radial total variation of the Euclidean heat maximal operator. -/
noncomputable def gaussLemniscateConst : ℝ :=
  Real.Gamma (1 / 4 : ℝ) ^ 2 / (4 * Real.pi * Real.sqrt 2)

/-- Spherical Funk-Hecke partition integral `Z_p(β) = ∫_{0..π} exp(β cos θ) (sin θ)^p dθ`.
At `p = d - 2` (`d ≥ 2`), `Z_{d-2}(β)` is proportional to `β^{1 - d/2} I_{d/2 - 1}(β)`. -/
noncomputable def funkHeckeDenom (p : ℕ) (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p

/-- Spherical Funk-Hecke first-moment integral
`N_p(β) = ∫_{0..π} cos θ · exp(β cos θ) (sin θ)^p dθ`. -/
noncomputable def funkHeckeNumer (p : ℕ) (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (β * Real.cos θ) * (Real.sin θ) ^ p

/-- Spherical Funk-Hecke tilt expectation `m_p(β) = N_p(β) / Z_p(β)`.
At `p = d - 2` (`d ≥ 2`), `m_{d-2}(β) = I_{d/2}(β) / I_{d/2 - 1}(β)`. -/
noncomputable def funkHeckeRatio (p : ℕ) (β : ℝ) : ℝ :=
  funkHeckeNumer p β / funkHeckeDenom p β

/-- Olver's uniform Bessel exponent function `η(z) = √(1 + z²) - log((1 + √(1 + z²)) / z)`
(Olver 1974, Ch. 10, §7.3; DLMF 10.41.3). -/
noncomputable def olverEta (z : ℝ) : ℝ :=
  Real.sqrt (1 + z ^ 2) - Real.log ((1 + Real.sqrt (1 + z ^ 2)) / z)

/-- Radial heat-envelope saddle phase `Φ_r(z) = η(z) - ((r² + 1) / (2r)) z + log r`. -/
noncomputable def olverPhase (r z : ℝ) : ℝ :=
  olverEta z - ((r ^ 2 + 1) / (2 * r)) * z + Real.log r

/-- Critical saddle point `z₀(r) = 2r / (r² - 1)` for `r > 1`. -/
noncomputable def z₀ (r : ℝ) : ℝ :=
  2 * r / (r ^ 2 - 1)

end RadialHeatBV
