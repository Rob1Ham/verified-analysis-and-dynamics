/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Plain Mathlib4 Statements for the Centered Spherical-Cap Maximal Operator on `S^{n-1}`

This file records the plain Mathlib4 definitions and propositions for the spherical-cap and
heat maximal operators on `S^{n-1}`:

* **Ambient Euclidean space & unit sphere:** `EuclideanSpace ℝ (Fin n)` (`n = d + 1 ≥ 2`)
  and `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, matching P. M. Knopf,
  *Maximal functions on the unit n-sphere*, Pacific J. Math. 129 (1987), 77–84, p. 77.
* **Surface measure:** `(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere` from
  `Mathlib.MeasureTheory.Constructions.HaarToSphere`.
* **Centered spherical-cap maximal operator (`chordalCapMaximal`):** closed chordal caps
  `{y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r}` for
  `r ∈ (0, 2]`, matching Knopf (1987), eq. (2), p. 78, with values in `ℝ≥0∞`.
* **`SphericalCapMaximalImproved` (Theorem 1, statement as a `Prop`):** weak-type `(1, 1)`
  bound `C √(n - 1) log n` across all `n ≥ 2` (`d = n - 1 ≥ 1`, so `log n = log(1 + d)`).
* **`SphericalHeatMaximalWeakBound` (Theorem 3, statement as a `Prop`):** weak-type `(1, 1)`
  bound `C₀ log n` for the unaveraged spherical heat supremum `ℋ*_{S^{n-1}}`, defined via
  the verified zonal heat kernel `SphereZonal.density` (`UniformHeat.lean`, `KernelDensity.lean`).
* **`SphericalPointwiseHeatComparison` (Theorem 2, proved unconditionally in `Results.lean`):**
  uniform pointwise majorization `ℳ_{S^{n-1}} f(x) ≤ C √(n - 1) ℋ*_{S^{n-1}} |f|(x)` for
  every `n ≥ 3` (`d ≥ 2`), every `f ∈ L¹(S^{n-1}, σ)`, and every `x ∈ S^{n-1}`.

Note: `SphericalCapMaximalImproved` and `SphericalHeatMaximalWeakBound` are defined as plain
`Prop` values (never asserted as axioms). Unconditional theorems proved in `Results.lean`
establish `SphericalPointwiseHeatComparison` (Theorem 2), the `S¹`/`S²` Vitali bounds
(Lemma 2.3), the unconditional operator-norm transfer
`SphericalHeatMaximalWeakBound → SphericalCapMaximalImproved` (Corollary 4), and the
Stage-2 conditional synthesis `SphericalStage2Estimates → SphericalCapMaximalImproved`.
-/
import KernelDensity

open Set MeasureTheory
open scoped ENNReal

namespace SphericalMaximal

/-- The weak-`L¹` quasinorm `‖F‖_{L^{1,∞}(μ)} = sup_{a > 0} a · μ {x : F(x) > a}`
of a function taking values in `[0, ∞]`. -/
noncomputable def weakL1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ENNReal) : ENNReal :=
  ⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a * μ {x | ENNReal.ofReal a < F x}

/-- The centered closed-chordal-cap maximal operator on `S^{n-1} ⊂ ℝⁿ`
(Knopf 1987, eq. (2), p. 78), written using only Mathlib4 notions in `[0, ∞]`:
`ℳ_{S^{n-1}} f(x) = sup_{0 < r ≤ 2} σ(S(x, r))⁻¹ ∫_{S(x, r)} ‖f(y)‖ dσ(y)`. -/
noncomputable def chordalCapMaximal (n : ℕ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ENNReal :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
    (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
      ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r},
        ‖f y‖ₑ ∂σ

/-- **Theorem 1:**
There exists an absolute constant `C > 0` such that for every ambient integer `n ≥ 2`
(`d = n - 1 ≥ 1`) and every `f ∈ L¹(S^{n-1}, σ)`,
`‖ℳ_{S^{n-1}} f‖_{L^{1,∞}(S^{n-1}, σ)} ≤ C √(n - 1) log n ‖f‖_{L¹(S^{n-1}, σ)}`. -/
def SphericalCapMaximalImproved : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      ∀ (f : S → ℂ), Integrable f σ →
        weakL1 σ (chordalCapMaximal n f)
          ≤ ENNReal.ofReal (C * Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) *
              ∫⁻ y, ‖f y‖ₑ ∂σ

/-- The spherical heat propagator `(H_t f)(x) = ∫_{S^{n-1}} p_t^{S^{n-1}}(x, y) f(y) dσ(y)`
for `n ≥ 2` and `t > 0`, integrated against the verified positive zonal heat kernel
`SphereZonal.density hn t` (`UniformHeat.lean`, `KernelDensity.lean`). -/
noncomputable def sphericalHeatSemigroup {n : ℕ} (hn : 2 ≤ n) (t : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℂ :=
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  ∫ y, (SphereZonal.density hn t (x, y) : ℂ) * f y ∂σ

/-- The unaveraged spherical heat maximal function: `ℋ*_{S^{n-1}} f(x) = sup_{t > 0} ‖(H_t f)(x)‖`. -/
noncomputable def sphericalHeatMaximal {n : ℕ} (hn : 2 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ENNReal :=
  ⨆ t : ℝ, ⨆ _ : 0 < t, ‖sphericalHeatSemigroup hn t f x‖ₑ

/-- The Lebesgue-integral spherical heat maximal function of `‖f‖`:
`sup_{t > 0} ∫_{S^{n-1}} p_t^{S^{n-1}}(x, y) ‖f(y)‖ dσ(y) ∈ [0, ∞]`. -/
noncomputable def sphericalHeatMaximalAbs {n : ℕ} (hn : 2 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ENNReal :=
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  ⨆ t : ℝ, ⨆ _ : 0 < t,
    ∫⁻ y, ENNReal.ofReal (SphereZonal.density hn t (x, y)) * ‖f y‖ₑ ∂σ

/-- **Theorem 3:**
There exists an absolute constant `C₀ > 0` such that for every `n ≥ 2` (`d = n - 1 ≥ 1`)
and every `f ∈ L¹(S^{n-1}, σ)`,
`‖ℋ*_{S^{n-1}} f‖_{L^{1,∞}(S^{n-1}, σ)} ≤ C₀ log n ‖f‖_{L¹(S^{n-1}, σ)}`. -/
def SphericalHeatMaximalWeakBound : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (n : ℕ) (hn : 2 ≤ n),
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      ∀ (f : S → ℂ), Integrable f σ →
        weakL1 σ (sphericalHeatMaximal hn f)
          ≤ ENNReal.ofReal (C₀ * Real.log (n : ℝ)) * ∫⁻ y, ‖f y‖ₑ ∂σ

/-- **Theorem 2 (proved unconditionally in
`PointwiseComparison.lean` and `Results.lean` with `C = 2 √(π e)`):**
There exists an absolute constant `C > 0` such that for every `n ≥ 3` (`d = n - 1 ≥ 2`),
every `f ∈ L¹(S^{n-1}, σ)`, and every `x ∈ S^{n-1}`,
`ℳ_{S^{n-1}} f(x) ≤ C √(n - 1) · sup_{t > 0} ∫_{S^{n-1}} p_t^{S^{n-1}}(x, y) ‖f(y)‖ dσ(y)`. -/
def SphericalPointwiseHeatComparison : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (hn : 3 ≤ n),
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      ∀ (f : S → ℂ), Integrable f σ → ∀ (x : S),
        chordalCapMaximal n f x
          ≤ ENNReal.ofReal (C * Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              sphericalHeatMaximalAbs (by omega : 2 ≤ n) f x

end SphericalMaximal
