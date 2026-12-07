/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Pure-Mathlib4 Zonal Poisson–Taylor Representation of the Spherical Heat Kernel

Identifies `SphereZonal.density hn t (x, y)` on `S^{n-1} ⊂ ℝⁿ` (`n ≥ 2`, `t > 0`) with the
pure-Mathlib4 spherical-harmonic / Poisson–Taylor zonal heat series:

`p_t^{S^{n-1}}(x, y) = ∑' k : ℕ, exp(-k(k + n - 2)t) *`
`  (iteratedDeriv k (fun r : ℝ => (1 - r^2) / (σ.real univ * ‖r • x - y‖^n)) 0 / k!)`

and exports its pure-Mathlib4 kernel properties (nonnegativity, symmetry, unit mass, zonal
monotonicity, homogeneous harmonic eigenmode reproduction, and agreement of the heat semigroup
and heat maximal operators).
-/
import PointwiseComparison
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace Real
open scoped NNReal ENNReal Topology

namespace SphericalMaximal

/-- Pure-Mathlib4 formula for the spherical heat kernel `p_t^{S^{n-1}}(x, y)` (`n ≥ 2`, `t > 0`),
expressed via the Taylor `iteratedDeriv` coefficients at `r = 0` of the normalized unit-ball
Poisson kernel `(1 - r^2) / (σ.real univ * ‖r • x - y‖^n)` weighted by the Laplace–Beltrami
eigenmode multipliers `exp(-k(k + n - 2)t)`. -/
def pureHeatKernel (n : ℕ) (t : ℝ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) * t) *
    (iteratedDeriv k (fun r : ℝ =>
      (1 - r ^ 2) / (σ.real univ *
        ‖r • (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
      (Nat.factorial k : ℝ))

/-- Each zonal harmonic projection kernel `SphereZonal.zonal hn k (x, y)` equals the `k`-th
Taylor coefficient at `r = 0` of the normalized ball Poisson kernel. -/
theorem zonal_eq_iteratedDeriv {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SphereZonal.zonal hn k (x, y) =
      iteratedDeriv k (fun r : ℝ =>
        (1 - r ^ 2) /
          (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real univ *
            ‖r • (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
        (Nat.factorial k : ℝ) := by
  let ev : SphereZonal.KernelSpace n →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (x, y)
  let g : ℝ → ℝ := fun r => SphereZonal.generating n r (x, y)
  let p₁ : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun m => SphereZonal.zonal hn m (x, y))
  have hsum : ∀ᶠ r : ℝ in 𝓝 0, HasSum (fun m : ℕ => r ^ m • p₁.coeff m) (g (0 + r)) := by
    have hrep := (hasFPowerSeriesAt_iff.mp (SphereZonal.series_represents hn))
    filter_upwards [hrep] with r hr
    have hev := ev.hasSum hr
    simpa [ev, g, p₁, SphereZonal.zonal, FormalMultilinearSeries.coeff_ofScalars,
      ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] using hev
  have hp₁ : HasFPowerSeriesAt g p₁ 0 := hasFPowerSeriesAt_iff.mpr hsum
  have han : AnalyticAt ℝ g 0 := ⟨p₁, hp₁⟩
  have hp₂ := han.hasFPowerSeriesAt
  have heq : p₁ = FormalMultilinearSeries.ofScalars ℝ
      (fun m => iteratedDeriv m g 0 / (Nat.factorial m : ℝ)) :=
    hp₁.eq_formalMultilinearSeries hp₂
  have hcoeff : SphereZonal.zonal hn k (x, y) =
      iteratedDeriv k g 0 / (Nat.factorial k : ℝ) := by
    have hc := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q.coeff k) heq
    simpa [p₁, FormalMultilinearSeries.coeff_ofScalars] using hc
  have hgev : g =ᶠ[𝓝 0] (fun r : ℝ =>
      (1 - r ^ 2) /
        (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real univ *
          ‖r • (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) := by
    filter_upwards [SphereZonal.generating_geometric hn] with r hr
    exact hr x y
  rw [hcoeff, hgev.iteratedDeriv_eq]

/-- Exact equality between `SphereZonal.density hn t (x, y)` and `pureHeatKernel n t x y`
for all `n ≥ 2`, `t > 0`, and `x, y ∈ S^{n-1}`. -/
theorem density_eq_pureHeatKernel {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SphereZonal.density hn t (x, y) = pureHeatKernel n t x y := by
  let ev : SphereZonal.KernelSpace n →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (x, y)
  have hsum := ev.hasSum (SphereZonal.density_series hn ht)
  simp only [ev, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
    SphereZonal.multiplier, SphereZonal.eigenvalue] at hsum
  rw [← hsum.tsum_eq]
  unfold pureHeatKernel
  dsimp only
  congr 1
  ext k
  rw [zonal_eq_iteratedDeriv hn k x y]

/-- Fundamental properties of `pureHeatKernel` (`n ≥ 2`, `t > 0`):
nonnegativity, symmetry, unit surface mass, and zonal monotonicity in `⟪x, y⟫`. -/
theorem pureHeatKernel_properties {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    (∀ x y : S, 0 ≤ pureHeatKernel n t x y) ∧
    (∀ x y : S, pureHeatKernel n t x y = pureHeatKernel n t y x) ∧
    (∀ x : S, ∫ y, pureHeatKernel n t x y ∂σ = 1) ∧
    (∀ x y₁ y₂ : S,
      inner ℝ (x : EuclideanSpace ℝ (Fin n)) (y₂ : EuclideanSpace ℝ (Fin n)) ≤
        inner ℝ (x : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin n)) →
      pureHeatKernel n t x y₂ ≤ pureHeatKernel n t x y₁) := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      rw [← density_eq_pureHeatKernel hn ht x y]
      let tnn : ℝ≥0 := ⟨t, ht.le⟩
      have htnn : (0 : ℝ≥0) < tnn := by exact_mod_cast ht
      exact SphereZonal.density_nonnegative hm htnn x y
    · intro x y
      rw [← density_eq_pureHeatKernel hn ht x y, ← density_eq_pureHeatKernel hn ht y x]
      exact SphereZonal.density_symmetric hn ht x y
    · intro x
      have hcongr : (fun y => pureHeatKernel (m + 1) t x y) =
          fun y => SphereZonal.density hn t (x, y) := by
        ext y; exact (density_eq_pureHeatKernel hn ht x y).symm
      rw [hcongr]
      let tnn : ℝ≥0 := ⟨t, ht.le⟩
      have htnn : (0 : ℝ≥0) < tnn := by exact_mod_cast ht
      exact (SphereZonal.density_masses hm htnn x).1
    · intro x y₁ y₂ hinner
      rw [← density_eq_pureHeatKernel hn ht x y₂, ← density_eq_pureHeatKernel hn ht x y₁]
      exact density_zonal_monotone hn ht x y₁ y₂ hinner

/-- Spherical harmonic eigenmode reproduction for `pureHeatKernel`: every polynomial/function `h`
harmonic on a neighborhood of the open unit ball and homogeneous of degree `l` is an eigenfunction
of `y ↦ pureHeatKernel n t x y` with eigenvalue `exp(-l(l + n - 2)t)`. -/
theorem pureHeatKernel_reproduces_harmonic {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) (l : ℕ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : HarmonicOnNhd h (Metric.ball 0 1))
    (hom : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin n)), 0 ≤ r → h (r • x) = r ^ l * h x)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        pureHeatKernel n t x y * h y
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      Real.exp (-((l : ℝ) * ((l : ℝ) + (n : ℝ) - 2)) * t) * h x := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    have hcongr : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
        pureHeatKernel (m + 1) t x y * h y) =
        fun y => SphereZonal.density hn t (x, y) * h y := by
      ext y; rw [density_eq_pureHeatKernel hn ht x y]
    rw [hcongr]
    simpa [SphereZonal.multiplier, SphereZonal.eigenvalue, Nat.cast_add, Nat.cast_one] using
      SphereZonal.density_mode hm ht l hh hom x

theorem sphericalHeatSemigroup_eq_pure {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphericalHeatSemigroup hn t f x =
      ∫ y, (pureHeatKernel n t x y : ℂ) * f y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  unfold sphericalHeatSemigroup
  apply integral_congr_ae
  filter_upwards with y
  rw [density_eq_pureHeatKernel hn ht x y]

theorem sphericalHeatMaximal_eq_pure {n : ℕ} (hn : 2 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphericalHeatMaximal hn f x =
      ⨆ t : ℝ, ⨆ _ : 0 < t,
        ‖∫ y, (pureHeatKernel n t x y : ℂ) * f y
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere‖ₑ := by
  unfold sphericalHeatMaximal
  apply iSup_congr; intro t
  apply iSup_congr; intro ht
  rw [sphericalHeatSemigroup_eq_pure hn ht f x]

theorem sphericalHeatMaximalAbs_eq_pure {n : ℕ} (hn : 2 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphericalHeatMaximalAbs hn f x =
      ⨆ t : ℝ, ⨆ _ : 0 < t,
        ∫⁻ y, ENNReal.ofReal (pureHeatKernel n t x y) * ‖f y‖ₑ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  unfold sphericalHeatMaximalAbs
  apply iSup_congr; intro t
  apply iSup_congr; intro ht
  apply lintegral_congr
  intro y
  rw [density_eq_pureHeatKernel hn ht x y]

end SphericalMaximal
