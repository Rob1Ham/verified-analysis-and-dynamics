/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Headline Statements: Spherical-Cap, Heat, Zonal, Polar, Tangent-Hyperplane, Projective, and Erlang Maximal Bounds

Every theorem in this file is stated exclusively in terms of declarations from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper or custom constant appears in any theorem signature below.

## Scope & Hypothesis Transparency

* **Unconditional concrete theorems:**
  * `pure_spherical_heat_kernel_properties` (`Theorem 1.1(a)`): Nonnegativity, symmetry, unit
    surface mass, zonal monotonicity, and homogeneous harmonic eigenmode reproduction of the
    pure-Mathlib4 Poisson–Taylor spherical heat kernel `p_t` on `S^{n-1}` (`n ≥ 2`, `t > 0`).
  * `spherical_pointwise_cap_to_heat_and_vitali` (`Theorem 1.1(b)`): Ambient-Gaussian radial
    projection `q_τ` unit mass and subordination (`d ≥ 2`), sharp two-sided pointwise comparison
    `ℳ_{S^{n-1}} f(x) ≤ 2 √(π e) √(n - 1) ℋ*_{S^{n-1}} |f|(x)` (`n ≥ 3`) and
    `ℋ*_{S^{n-1}} f(x) ≤ ℳ_{S^{n-1}} f(x)` (`n ≥ 2`), and unconditional Vitali weak-`(1, 1)`
    bounds on `S¹` (`≤ 3 π / 2 ≤ 5`) and `S²` (`≤ 9`).
  * `abel_schur_mellin_and_supersolution_bounds` (`Theorem 1.1(c)`): Elementary Gamma and
    Poisson-weight Stirling bounds, Abel-layer polynomial bounds (`≤ 1` and `≤ 2`), high-layer
    Schur column (`≤ 1`) and row (`≤ 2`) bounds with zero-mode vanishing, complex Gamma Mellin
    multiplier lower bound `e^{-1/2} ≤ ‖Γ(N + 2 π i ξ) / Γ(N)‖²` (`(2 π ξ)² ≤ N / 4`), and
    short-time off-diagonal Gaussian decay of the spherical heat supersolution `W_d`.
  * `heat_to_cap_weak_one_one_transfer` (`Theorem 1.2(a)`): Unconditional operator-norm transfer
    from an `O(log n)` spherical heat maximal weak-`(1, 1)` bound to an `O(√(n - 1) log n)`
    centered spherical-cap maximal weak-`(1, 1)` bound across all `n ≥ 2`.
  * `zonal_spherical_cap_and_heat_weak_le_four` (`Theorem 1.3`): Unconditional dimension-free
    weak-`(1, 1)` bound `≤ 4` on all pole-zonal integrable functions `f ∈ L¹(S^{n-1}, σ)` across
    all `n ≥ 2` for both `ℳ_{S^{n-1}}` and `ℋ*_{S^{n-1}}`.
  * `ambient_sphere_surface_and_polar_factorization` (`Theorem 1.4`): Unconditional ambient
    Euclidean-ball weak-`(1, 1)` bound `≤ (535 / 100) σ(S^{n-1})` (`< 6 σ(S^{n-1})`) for spherical
    surface measure on `ℝⁿ` (`n ≥ 3`) and unconditional polar `L log L(S^{n-1}) → L^{1,∞}(ℝⁿ)`
    factorization.
  * `orthogonal_graph_metric_and_laplace_beltrami` (`Theorem 1.5(a)`) and
    `euclidean_to_spherical_weakL1_and_Lp_transfer` (`Theorem 1.5(b)`): Exact Sherman–Morrison
    metric inverse, determinant, coordinate Laplace–Beltrami divergence identity, `(1 + O(δ))`
    surface-measure sandwich, and unconditional constant-`1` weak-`(1, 1)` (`c_d(ℝ^d) ≤ ‖ℳ_{S^d}‖_{1→1,∞}`)
    and strong-`(p, p)` (`‖ℳ_{ℝ^d}‖_{p→p} ≤ ‖ℳ_{S^d}‖_{p→p}`) transfers (`d ≥ 1`).
  * `shifted_bernstein_and_antipodal_cap_Lp_witness` (`Theorem 1.6(a)`): Complete monotonicity and
    eigenvalue identity `Φ_n(l(l + n - 2)) = l` of the shifted Bernstein function, together with the
    unconditional antipodal-hole cap witness `≥ (1 + (1/p)(1 - 1/p)^{p-1})^{1/p} > 1`
    (`= √5 / 2` at `p = 2`) across all `n ≥ 2` and `1 < p < ∞`.
  * `real_and_hopf_projective_maximal_bounds` (`Theorem 1.7(a)`) and
    `erlang_maximal_and_windowed_gaussian_bounds` (`Theorem 1.7(b)`): Projective cap-pair dichotomy,
    pointwise constant-`1` `ℝP^{n-1}` maximal domination, zonal even `≤ 4` bound, exact normalized
    geodesic-ball volumes `(sin ψ)^{2m}` on `ℂP^m` and `(sin ψ)^{4m}(1 + 2m cos² ψ)` on `ℍP^m`,
    general constant-fiber quotient weak-`(1, 1)` transfer, unit mass and constant-`1 < √e`
    domination of `N`-fold Erlang mixtures, and micro-windowed Euclidean Gaussian bounds `< √e`
    and `< e`.
* **Explicit-hypothesis conditional theorems:**
  * `spherical_heat_and_cap_maximal_of_stage2` (`Theorem 1.2(b)`) takes the high-threshold `d ≥ 3`
    Riemannian partial-balayage open set and complex-time Mellin residual bounds
    (`SphericalStage2Estimates`, written inline as `hStage2`) as an explicit hypothesis in the
    theorem signature; full human-checkable proofs of these analytic estimates are given in
    Sections 3–5 of the accompanying white paper. (The corresponding Stage-2 and Hopf quotient
    corollaries `realProjective_sqrt_n_log_n_of_stage2`, `hopf_quotient_sqrt_n_log_n_of_stage2`, and
    `sphericalErlang_log_n_of_stage2` are proved in `ProjectiveSpacesAndErlang.lean` and audited in
    `Audit.lean`.)
  * `euclidean_to_spherical_heat_weakL1_transfer` (`Theorem 1.5(c)`) and
    `spherical_Lp_norm_dichotomy` (`Theorem 1.6(b)`) likewise take their external analytic inputs
    (`hBlowup`, the `S¹` Rising-Sun upper bound, and the Euclidean `L^p` lower bounds) explicitly
    in their theorem signatures.
-/
import Results
import PureHeatKernel
import PolarAmbientSphere
import ZonalMaximalBound
import TangentPlaneTransfer
import SphericalLpDichotomy
import ProjectiveSpacesAndErlang

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace Real NormedSpace
open scoped NNReal ENNReal Topology Nat RealInnerProductSpace Laplacian

namespace SphericalMaximalStatements

/-! ## Theorem 1.1 — Heat Kernel, Pointwise Cap-to-Heat Comparison, & Stage-2 Components -/

/-- **Theorem 1.1(a) (Pure-Mathlib4 Spherical Heat Kernel Properties; Unconditional):**
For every ambient dimension `n ≥ 2` and time `t > 0`, the Poisson–Taylor spherical heat kernel
`p_t(x, y)` on `S^{n-1} ⊂ ℝⁿ` is nonnegative, symmetric, has unit surface integral, is zonally
monotone in `⟪x, y⟫`, and reproduces every homogeneous harmonic polynomial/function `h` of degree
`l` with eigenvalue `exp(-l(l + n - 2)t)`. -/
theorem pure_spherical_heat_kernel_properties {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let p_t : S → S → ℝ := fun x y =>
      ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) * t) *
        (iteratedDeriv k (fun r : ℝ =>
          (1 - r ^ 2) / (σ.real univ *
            ‖r • (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
          (Nat.factorial k : ℝ))
    (∀ x y : S, 0 ≤ p_t x y) ∧
    (∀ x y : S, p_t x y = p_t y x) ∧
    (∀ x : S, ∫ y, p_t x y ∂σ = 1) ∧
    (∀ x y₁ y₂ : S,
      ⟪(x : EuclideanSpace ℝ (Fin n)), (y₂ : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y₁ : EuclideanSpace ℝ (Fin n))⟫_ℝ →
      p_t x y₂ ≤ p_t x y₁) ∧
    (∀ (l : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ),
      HarmonicOnNhd h (Metric.ball 0 1) →
      (∀ (r : ℝ) (z : EuclideanSpace ℝ (Fin n)), 0 ≤ r → h (r • z) = r ^ l * h z) →
      ∀ x : S, ∫ y : S, p_t x y * h y ∂σ =
        Real.exp (-((l : ℝ) * ((l : ℝ) + (n : ℝ) - 2)) * t) * h x) := by
  intro S σ p_t
  obtain ⟨hnn, hsym, hmass, hmono⟩ := SphericalMaximal.pureHeatKernel_properties hn ht
  refine ⟨hnn, hsym, hmass, hmono, fun l h hh hom x => ?_⟩
  exact SphericalMaximal.pureHeatKernel_reproduces_harmonic hn ht l hh hom x

/-- **Theorem 1.1(b) (Ambient-Gaussian Subordination, Two-Sided Pointwise Cap/Heat Comparison,
and Unconditional `S¹` / `S²` Vitali Weak-`(1, 1)` Bounds; Unconditional):** -/
theorem spherical_pointwise_cap_to_heat_and_vitali :
    -- (1) Unit mass and ambient-Gaussian subordination for `d ≥ 2` (`n = d + 1 ≥ 3`):
    (∀ (d : ℕ), 2 ≤ d → ∀ {τ : ℝ}, 0 < τ →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      (∀ ξ : S,
        (∫ η : S,
          (∫ r in Ioi (0 : ℝ),
            (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
              rexp (-‖r • (η : EuclideanSpace ℝ (Fin (d + 1))) -
                (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * τ)) * r ^ d) ∂σ) = 1) ∧
      (∀ (f : S → ℂ), Integrable f σ → ∀ ξ₀ : S,
        (∫⁻ η, ENNReal.ofReal
            (∫ r in Ioi (0 : ℝ),
              (4 * π * τ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
                rexp (-‖r • (η : EuclideanSpace ℝ (Fin (d + 1))) -
                  (ξ₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * τ)) * r ^ d) *
            ‖f η‖ₑ ∂σ) ≤
          ⨆ t : ℝ, ⨆ _ : 0 < t,
            ∫⁻ η, ENNReal.ofReal
              (∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)) * t) *
                (iteratedDeriv k (fun r : ℝ =>
                  (1 - r ^ 2) / (σ.real univ *
                    ‖r • (ξ₀ : EuclideanSpace ℝ (Fin (d + 1))) -
                      (η : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ (d + 1))) 0 /
                  (Nat.factorial k : ℝ))) * ‖f η‖ₑ ∂σ)) ∧
    -- (2) Pointwise cap-to-heat comparison `ℳ_{S^{n-1}} f ≤ 2 √(π e) √(n - 1) ℋ*_{S^{n-1}} |f|` (`n ≥ 3`):
    (∀ (n : ℕ), 3 ≤ n →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      ∀ (f : S → ℂ), Integrable f σ → ∀ x : S,
        (⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
          (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
            ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                (x : EuclideanSpace ℝ (Fin n))‖ ≤ r}, ‖f y‖ₑ ∂σ) ≤
          ENNReal.ofReal (2 * √(π * rexp 1) * √((n - 1 : ℕ) : ℝ)) *
            ⨆ t : ℝ, ⨆ _ : 0 < t,
              ∫⁻ y, ENNReal.ofReal
                (∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) * t) *
                  (iteratedDeriv k (fun r : ℝ =>
                    (1 - r ^ 2) / (σ.real univ *
                      ‖r • (x : EuclideanSpace ℝ (Fin n)) -
                        (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
                    (Nat.factorial k : ℝ))) * ‖f y‖ₑ ∂σ) ∧
    -- (3) Reverse pointwise domination `ℋ*_{S^{n-1}} f ≤ ℳ_{S^{n-1}} f` (`n ≥ 2`):
    (∀ (n : ℕ), 2 ≤ n →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      let p_t : ℝ → S → S → ℝ := fun t x y =>
        ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) * t) *
          (iteratedDeriv k (fun r : ℝ =>
            (1 - r ^ 2) / (σ.real univ *
              ‖r • (x : EuclideanSpace ℝ (Fin n)) -
                (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
            (Nat.factorial k : ℝ))
      ∀ (f : S → ℂ), Integrable f σ → ∀ x : S,
        (⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y, (p_t t x y : ℂ) * f y ∂σ‖ₑ) ≤
          ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
            (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
              ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                  (x : EuclideanSpace ℝ (Fin n))‖ ≤ r}, ‖f y‖ₑ ∂σ) ∧
    -- (4) Unconditional low-dimensional Vitali weak-`(1, 1)` bounds on `S¹` (`≤ 3π/2`) and `S²` (`≤ 9`):
    (let S₁ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
     let σ₁ : Measure S₁ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
     let S₂ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
     let σ₂ : Measure S₂ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
     (∀ (f : S₁ → ℂ), Integrable f σ₁ → ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * σ₁ {x : S₁ | ENNReal.ofReal a <
          ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
            (σ₁ {y : S₁ | ‖(y : EuclideanSpace ℝ (Fin 2)) -
                (x : EuclideanSpace ℝ (Fin 2))‖ ≤ r})⁻¹ *
              ∫⁻ y in {y : S₁ | ‖(y : EuclideanSpace ℝ (Fin 2)) -
                  (x : EuclideanSpace ℝ (Fin 2))‖ ≤ r}, ‖f y‖ₑ ∂σ₁} ≤
          ENNReal.ofReal (3 * π / 2) * ∫⁻ y, ‖f y‖ₑ ∂σ₁) ∧
     (∀ (f : S₂ → ℂ), Integrable f σ₂ → ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * σ₂ {x : S₂ | ENNReal.ofReal a <
          ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
            (σ₂ {y : S₂ | ‖(y : EuclideanSpace ℝ (Fin 3)) -
                (x : EuclideanSpace ℝ (Fin 3))‖ ≤ r})⁻¹ *
              ∫⁻ y in {y : S₂ | ‖(y : EuclideanSpace ℝ (Fin 3)) -
                  (x : EuclideanSpace ℝ (Fin 3))‖ ≤ r}, ‖f y‖ₑ ∂σ₂} ≤
          ENNReal.ofReal 9 * ∫⁻ y, ‖f y‖ₑ ∂σ₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd τ hτ S σ
    refine ⟨fun ξ => SphericalMaximal.q_tau_integral_eq_one d hτ ξ, fun f hf ξ₀ => ?_⟩
    have hsub := SphericalMaximal.ambient_gaussian_subordination hd hτ f hf ξ₀
    have hpure := SphericalMaximal.sphericalHeatMaximalAbs_eq_pure (by omega : 2 ≤ d + 1) f ξ₀
    exact hsub.trans_eq hpure
  · intro n hn S σ f hf x
    have hcmp := SphericalMaximal.spherical_pointwise_comparison hn f hf x
    have hpure := SphericalMaximal.sphericalHeatMaximalAbs_eq_pure (by omega : 2 ≤ n) f x
    exact hcmp.trans_eq (congrArg _ hpure)
  · intro n hn S σ p_t f hf x
    have hrev := SphericalMaximal.sphericalHeatMaximal_le_chordalCapMaximal hn f hf x
    have hpure := SphericalMaximal.sphericalHeatMaximal_eq_pure hn f x
    exact hpure.symm.trans_le hrev
  · refine ⟨fun f hf a ha => ?_, fun f hf a ha => ?_⟩
    · exact (le_iSup₂_of_le a ha le_rfl).trans (SphericalMaximal.circle_maximal_weak_bound f hf).1
    · exact (le_iSup₂_of_le a ha le_rfl).trans (SphericalMaximal.sphere2_maximal_weak_bound f hf)

/-- **Theorem 1.1(c) (Gamma/Poisson-Weight Bounds, Abel-Layer Schur Bounds, Complex Gamma Mellin
Multiplier Lower Bound, and Short-Time Spherical Heat Supersolution Decay; Unconditional):** -/
theorem abel_schur_mellin_and_supersolution_bounds :
    -- (1) Gamma half-integer upper bound & sharp Stirling Poisson-weight mode bound:
    (∀ m : ℕ, 0 < m →
      Real.Gamma ((m : ℝ) / 2 + 1) ≤
        √(π * rexp 1 / 2) * (√(m : ℝ) * ((m : ℝ) / (2 * rexp 1)) ^ ((m : ℝ) / 2))) ∧
    (∀ j : ℕ, 0 < j →
      rexp (-(j : ℝ)) * (j : ℝ) ^ j / (j ! : ℝ) ≤ 1 / √(2 * π * (j : ℝ))) ∧
    -- (2) Abel-layer polynomial bounds and high-layer Schur column (`≤ 1`) & row (`≤ 2`) bounds:
    (∀ (N : ℕ), 1 ≤ N → ∀ {a : ℝ}, a ∈ Icc (0 : ℝ) 1 →
      0 ≤ (N : ℝ) * a ^ N * (1 - a) ∧ (N : ℝ) * a ^ N * (1 - a) ≤ 1) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ {lam s t : ℝ}, 0 < lam → 0 < s → 0 < t →
      let K_fn : ℝ → ℝ → ℝ := fun u v =>
        if 0 < u ∧ u < v then
          let a_u := u / (u + lam)
          (N : ℝ) * a_u * (1 - a_u) *
            ∑ j ∈ Finset.Ico ((N + 1) / 2) N,
              (Nat.choose (N - 1) j : ℝ) * (u / v) ^ j * (a_u * (1 - u / v)) ^ (N - 1 - j)
        else 0
      (∫ u in Ioo 0 t, K_fn u t / u) ≤ 1 ∧
      (∫ v in Ioi s, K_fn s v / v) ≤ 2) ∧
    -- (3) Complex Gamma Mellin multiplier lower bound (`Lemma 5.3`):
    (∀ (N : ℕ), 1 ≤ N → ∀ {ξ : ℝ}, (2 * π * ξ) ^ 2 ≤ (N : ℝ) / 4 →
      rexp (-(1 / 2 : ℝ)) ≤
        ‖Complex.Gamma ((N : ℂ) + (2 * π * ξ : ℝ) * Complex.I) /
          Complex.Gamma (N : ℂ)‖ ^ 2) ∧
    -- (4) Short-time off-diagonal Gaussian decay of the spherical heat supersolution `W_d`:
    (∀ (d : ℕ), 0 < d → ∀ {t : ℝ}, 0 < t → t ≤ 1 / (d : ℝ) →
      ∀ ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ((d : ℝ) / (4 * π * (1 - rexp (-(d : ℝ) * t)))) ^ ((d : ℝ) / 2) *
          rexp (-((d : ℝ) / (2 * (rexp ((d : ℝ) * t) - 1))) *
            (1 - ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
              (η : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ)) ≤
        (2 * π * t) ^ (-((d : ℝ) / 2)) *
          rexp (-(InnerProductGeometry.angle
            (ξ : EuclideanSpace ℝ (Fin (d + 1))) (η : EuclideanSpace ℝ (Fin (d + 1)))) ^ 2 /
            (2 * π ^ 2 * t))) := by
  refine ⟨SphericalMaximal.gamma_half_upper, fun j hj => SphericalMaximal.poissonWeight_mode_le_inv_sqrt_two_pi hj,
    ?_, ?_, fun N hN {ξ} hξ => SphericalMaximal.mellinGammaMultiplier_norm_sq_ge hN hξ,
    fun d hd {t} ht ht_le ξ η => SphericalMaximal.W_d_short_time_bound hd ht ht_le ξ η⟩
  · intro N hN a ha
    obtain ⟨h1, h2, _⟩ := SphericalMaximal.abelLayerPoly_le_one hN ha
    exact ⟨h1, h2⟩
  · intro N hN lam s t hlam hs ht K_fn
    have hK_eq : ∀ u v : ℝ, K_fn u v = SphericalMaximal.schurKernel N lam u v := fun _ _ => rfl
    simp_rw [hK_eq]
    exact ⟨SphericalMaximal.schurKernel_col_bound hN hlam ht,
      SphericalMaximal.schurKernel_row_bound hN hlam hs⟩

/-! ## Theorem 1.2 — Heat-to-Cap Transfer & Conditional Stage-2 `O(√(n - 1) log n)` Synthesis -/

/-- **Theorem 1.2(a) (Unconditional Heat-to-Cap Weak-`(1, 1)` Operator-Norm Transfer):**
If the spherical heat maximal operator satisfies weak-`(1, 1)` bound `C₀ log n` across all `n ≥ 2`,
then the centered spherical-cap maximal operator satisfies weak-`(1, 1)` bound
`C √(n - 1) log n` across all `n ≥ 2`. -/
theorem heat_to_cap_weak_one_one_transfer
    (hHeat : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ), 2 ≤ n →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      let p_t : ℝ → S → S → ℝ := fun t x y =>
        ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) * t) *
          (iteratedDeriv k (fun r : ℝ =>
            (1 - r ^ 2) / (σ.real univ *
              ‖r • (x : EuclideanSpace ℝ (Fin n)) -
                (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
            (Nat.factorial k : ℝ))
      ∀ (f : S → ℂ), Integrable f σ → ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a <
            ⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y, (p_t t x y : ℂ) * f y ∂σ‖ₑ} ≤
          ENNReal.ofReal (C₀ * Real.log (n : ℝ)) * ∫⁻ y, ‖f y‖ₑ ∂σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      ∀ (f : S → ℂ), Integrable f σ → ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a <
            ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
              (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                  (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
                ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                    (x : EuclideanSpace ℝ (Fin n))‖ ≤ r}, ‖f y‖ₑ ∂σ} ≤
          ENNReal.ofReal (C * √((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) *
            ∫⁻ y, ‖f y‖ₑ ∂σ := by
  have hHeat_internal : SphericalMaximal.SphericalHeatMaximalWeakBound := by
    obtain ⟨C₀, hC₀, hB⟩ := hHeat
    refine ⟨C₀, hC₀, fun n hn => ?_⟩
    intro S σ f hf
    apply iSup₂_le
    intro a ha
    have hset : {x : S | ENNReal.ofReal a < SphericalMaximal.sphericalHeatMaximal hn f x} =
        {x : S | ENNReal.ofReal a <
          ⨆ t : ℝ, ⨆ _ : 0 < t,
            ‖∫ y, (SphericalMaximal.pureHeatKernel n t x y : ℂ) * f y ∂σ‖ₑ} := by
      ext x
      change ENNReal.ofReal a < SphericalMaximal.sphericalHeatMaximal hn f x ↔ _
      rw [SphericalMaximal.sphericalHeatMaximal_eq_pure hn f x]
      rfl
    rw [hset]
    exact hB n hn f hf a ha
  exact sphericalCapMaximalImproved_iff.mp
    (SphericalMaximal.sphericalCapMaximalImproved_of_sphericalHeatMaximalWeakBound hHeat_internal)

/-- **Theorem 1.2(b) (Conditional `O(log n)` Spherical Heat Maximal and `O(√(n - 1) log n)`
Centered Spherical-Cap Maximal Bounds under Explicit Stage-2 Hypotheses `hStage2`):** -/
theorem spherical_heat_and_cap_maximal_of_stage2
    (hStage2 : ∃ (C_high C_low : ℝ), 0 < C_high ∧ 0 < C_low ∧
      ∀ (d : ℕ), 3 ≤ d →
        let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
        let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
        let p_t : ℝ → S → S → ℝ := fun t x y =>
          ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)) * t) *
            (iteratedDeriv k (fun r : ℝ =>
              (1 - r ^ 2) / (σ.real univ *
                ‖r • (x : EuclideanSpace ℝ (Fin (d + 1))) -
                  (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ (d + 1))) 0 /
              (Nat.factorial k : ℝ))
        let L_d : ℝ := Real.log (2 * rexp 1 * (d : ℝ))
        ∀ (f : S → ℂ), Integrable f σ →
          let m : ℝ := ∫ y, ‖f y‖ ∂σ
          0 < m →
          ∀ (α : ℝ), 4 * L_d * m / σ.real univ < α →
            let κ : ℝ := α / (2 * L_d)
            ∃ (Ω : Set S) (Fhat : S → ℝ → ℂ),
              MeasurableSet Ω ∧
              Measurable (Function.uncurry Fhat) ∧
              σ Ω ≤ ENNReal.ofReal (m / κ) ∧
              (∀ x ∈ Ωᶜ, ENNReal.ofReal α <
                  (⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y, (p_t t x y : ℂ) * f y ∂σ‖ₑ) →
                ENNReal.ofReal (α / 2) ≤
                  (∫⁻ ξ in {ξ : ℝ | |ξ| ≤ 2 * (d : ℝ)},
                    ENNReal.ofReal (2 * π * |ξ| / √(1 + 4 * π ^ 2 * ξ ^ 2)) * ‖Fhat x ξ‖ₑ) +
                  (∫⁻ ξ in {ξ : ℝ | 2 * (d : ℝ) < |ξ|}, ‖Fhat x ξ‖ₑ)) ∧
              (∫⁻ x in Ωᶜ, (∫⁻ ξ in {ξ : ℝ | 2 * (d : ℝ) < |ξ|}, ‖Fhat x ξ‖ₑ) ∂σ)
                ≤ ENNReal.ofReal (C_high * m) ∧
              (∀ B : ℝ, 1 ≤ B →
                (∫⁻ x in Ωᶜ, (∫⁻ ξ in {ξ : ℝ | |ξ| ≤ B},
                  ENNReal.ofReal ((2 * π * ξ) ^ 2) * ‖Fhat x ξ‖ₑ ^ 2) ∂σ)
                  ≤ ENNReal.ofReal (C_low * B * κ * m))) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ), 2 ≤ n →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      let p_t : ℝ → S → S → ℝ := fun t x y =>
        ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) * t) *
          (iteratedDeriv k (fun r : ℝ =>
            (1 - r ^ 2) / (σ.real univ *
              ‖r • (x : EuclideanSpace ℝ (Fin n)) -
                (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
            (Nat.factorial k : ℝ))
      ∀ (f : S → ℂ), Integrable f σ → ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a <
            ⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y, (p_t t x y : ℂ) * f y ∂σ‖ₑ} ≤
          ENNReal.ofReal (C₀ * Real.log (n : ℝ)) * ∫⁻ y, ‖f y‖ₑ ∂σ) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      ∀ (f : S → ℂ), Integrable f σ → ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a <
            ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
              (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                  (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
                ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                    (x : EuclideanSpace ℝ (Fin n))‖ ≤ r}, ‖f y‖ₑ ∂σ} ≤
          ENNReal.ofReal (C * √((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) *
            ∫⁻ y, ‖f y‖ₑ ∂σ) := by
  have hS2 : SphericalMaximal.SphericalStage2Estimates := by
    obtain ⟨C_high, C_low, hCh, hCl, hE⟩ := hStage2
    refine ⟨C_high, C_low, hCh, hCl, fun d hd f hf hm α hα => ?_⟩
    obtain ⟨Ω, Fhat, hΩm, hFm, hvol, hdom, hhi, hlo⟩ := hE d hd f hf hm α hα
    refine ⟨Ω, Fhat, hΩm, hFm, hvol, fun x hxΩ hlt => hdom x hxΩ ?_, hhi, hlo⟩
    rwa [SphericalMaximal.sphericalHeatMaximal_eq_pure (by omega : 2 ≤ d + 1) f x] at hlt
  have hHeat_int := SphericalMaximal.sphericalHeatMaximalWeakBound_of_stage2 hS2
  have hHeat_pure : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ), 2 ≤ n →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      let p_t : ℝ → S → S → ℝ := fun t x y =>
        ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) * t) *
          (iteratedDeriv k (fun r : ℝ =>
            (1 - r ^ 2) / (σ.real univ *
              ‖r • (x : EuclideanSpace ℝ (Fin n)) -
                (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
            (Nat.factorial k : ℝ))
      ∀ (f : S → ℂ), Integrable f σ → ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a <
            ⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y, (p_t t x y : ℂ) * f y ∂σ‖ₑ} ≤
          ENNReal.ofReal (C₀ * Real.log (n : ℝ)) * ∫⁻ y, ‖f y‖ₑ ∂σ := by
    obtain ⟨C₀, hC₀, hB⟩ := hHeat_int
    refine ⟨C₀, hC₀, fun n hn => ?_⟩
    intro S σ p_t f hf a ha
    have hset : {x : S | ENNReal.ofReal a <
        ⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y, (p_t t x y : ℂ) * f y ∂σ‖ₑ} =
        {x : S | ENNReal.ofReal a < SphericalMaximal.sphericalHeatMaximal hn f x} := by
      ext x
      change _ ↔ ENNReal.ofReal a < SphericalMaximal.sphericalHeatMaximal hn f x
      rw [SphericalMaximal.sphericalHeatMaximal_eq_pure hn f x]
      rfl
    rw [hset]
    exact (le_iSup₂_of_le a ha le_rfl).trans (hB n hn f hf)
  exact ⟨hHeat_pure, heat_to_cap_weak_one_one_transfer hHeat_pure⟩

/-! ## Theorem 1.3 — Unconditional Dimension-Free Bound `≤ 4` on Zonal Functions -/

/-- **Theorem 1.3 (Unconditional Dimension-Free Weak-`(1, 1)` Bound `≤ 4` on Zonal Functions):**
For every ambient dimension `n ≥ 2`, every pole `p ∈ S^{n-1}`, and every `p`-zonal integrable
function `f ∈ L¹(S^{n-1}, σ)` (`⟪y₁, p⟫ = ⟪y₂, p⟫ → f y₁ = f y₂`), both the centered
spherical-cap maximal operator and the spherical heat maximal operator satisfy the dimension-free
weak-`(1, 1)` bound `≤ 4 ‖f‖_{L¹(S^{n-1}, σ)}`. -/
theorem zonal_spherical_cap_and_heat_weak_le_four (n : ℕ) (hn : 2 ≤ n)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ)
    (hf : Integrable f ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere))
    (hzonal : ∀ y₁ y₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪(y₁ : EuclideanSpace ℝ (Fin n)), (p : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        ⟪(y₂ : EuclideanSpace ℝ (Fin n)), (p : EuclideanSpace ℝ (Fin n))⟫_ℝ → f y₁ = f y₂) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let p_t : ℝ → S → S → ℝ := fun t x y =>
      ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) * t) *
        (iteratedDeriv k (fun r : ℝ =>
          (1 - r ^ 2) / (σ.real univ *
            ‖r • (x : EuclideanSpace ℝ (Fin n)) -
              (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
          (Nat.factorial k : ℝ))
    (∀ a : ℝ, 0 < a →
      ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a <
          ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
            (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
              ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) -
                  (x : EuclideanSpace ℝ (Fin n))‖ ≤ r}, ‖f y‖ₑ ∂σ} ≤
        ENNReal.ofReal 4 * ∫⁻ y, ‖f y‖ₑ ∂σ) ∧
    (∀ a : ℝ, 0 < a →
      ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a <
          ⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y, (p_t t x y : ℂ) * f y ∂σ‖ₑ} ≤
        ENNReal.ofReal 4 * ∫⁻ y, ‖f y‖ₑ ∂σ) := by
  intro S σ p_t
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact (le_iSup₂_of_le a ha le_rfl).trans
      (ZonalMaximal.zonal_chordalMaximal_weak_le_four n hn p f hf hzonal)
  · have hset : {x : S | ENNReal.ofReal a <
        ⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y, (p_t t x y : ℂ) * f y ∂σ‖ₑ} =
        {x : S | ENNReal.ofReal a < SphericalMaximal.sphericalHeatMaximal hn f x} := by
      ext x
      change _ ↔ ENNReal.ofReal a < SphericalMaximal.sphericalHeatMaximal hn f x
      rw [SphericalMaximal.sphericalHeatMaximal_eq_pure hn f x]
      rfl
    rw [hset]
    exact (le_iSup₂_of_le a ha le_rfl).trans
      (ZonalMaximal.zonal_sphericalHeatMaximal_weak_le_four n hn p f hf hzonal)

/-! ## Theorem 1.4 — Ambient Euclidean-Ball Bound `< 5.35` & Polar `L log L` Factorization -/

/-- **Theorem 1.4 (Unconditional Ambient Sphere Surface Bound `< 5.35` and Polar `L log L(S^{n-1})`
Factorization):**
For every ambient dimension `n ≥ 3`:
1. The Euclidean-ball maximal function on `ℝⁿ` of spherical surface measure `σ` satisfies the
   dimension-free weak-`(1, 1)` bound `≤ (535 / 100) σ(S^{n-1})`.
2. For every measurable `f : S^{n-1} → ℝ≥0∞` and `a > 0`, the ambient Euclidean-ball maximal
   function of `f dσ` satisfies `a · vol{x ∈ ℝⁿ : ℳ^{(n)}(f dσ)(x) > a} ≤ (535 / 100) ∫⁻ θ, ℳ_{S^{n-1}} f(θ) dσ(θ)`. -/
theorem ambient_sphere_surface_and_polar_factorization (n : ℕ) (hn : 3 ≤ n) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    (∀ (b : ℝ), 0 < b →
      ENNReal.ofReal b * volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal b < ⨆ r : ℝ, ⨆ _ : 0 < r,
            (volume (Metric.ball x r))⁻¹ *
              σ {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}}
        ≤ ENNReal.ofReal (535 / 100 : ℝ) * σ Set.univ) ∧
    (∀ (f : S → ℝ≥0∞), Measurable f → ∀ (a : ℝ), 0 < a →
      ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : 0 < r,
            (volume (Metric.ball x r))⁻¹ *
              ∫⁻ y in {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}, f y ∂σ}
        ≤ ENNReal.ofReal (535 / 100 : ℝ) *
            ∫⁻ θ : S, (⨆ h₀ : ℝ, ⨆ _ : h₀ < 1,
              (σ {η : S | h₀ <
                  ⟪(η : EuclideanSpace ℝ (Fin n)), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ})⁻¹ *
                ∫⁻ η in {η : S | h₀ <
                    ⟪(η : EuclideanSpace ℝ (Fin n)), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ},
                  f η ∂σ) ∂σ) :=
  ⟨PolarAmbientSphere.sphere_surface_ambient_weak_bound n hn,
   fun f hf a ha => PolarAmbientSphere.polar_llogl_weak_factorization_direct n hn f hf a ha⟩

/-! ## Theorem 1.5 — Orthogonal-Graph Metric, Laplace–Beltrami, & Euclidean Transfers -/

/-- **Theorem 1.5(a) (Sherman–Morrison Metric, Coordinate Laplace–Beltrami Identity, and
`(1 + O(δ))` Orthogonal-Graph Surface-Measure Sandwich; Unconditional):** -/
theorem orthogonal_graph_metric_and_laplace_beltrami :
    -- (1) Sherman–Morrison inverse, determinants, pullback metric, & Laplace–Beltrami (`‖w‖ < 1`):
    (∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d)), ‖w‖ < 1 →
      let g : Matrix (Fin d) (Fin d) ℝ :=
        1 + Matrix.of (fun i j => w.ofLp i * w.ofLp j / (1 - ‖w‖ ^ 2))
      let g_inv : Matrix (Fin d) (Fin d) ℝ :=
        1 - Matrix.of (fun i j => w.ofLp i * w.ofLp j)
      let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun u =>
        WithLp.toLp 2 (Fin.cases (Real.sqrt (1 - ‖u‖ ^ 2)) (fun i => u.ofLp i))
      (g * g_inv = 1 ∧ g_inv * g = 1) ∧
      Matrix.det g_inv = 1 - ‖w‖ ^ 2 ∧
      Matrix.det g = (1 - ‖w‖ ^ 2)⁻¹ ∧
      (∀ i j : Fin d,
        ⟪fderiv ℝ Φ w (EuclideanSpace.single i 1),
          fderiv ℝ Φ w (EuclideanSpace.single j 1)⟫_ℝ = g i j) ∧
      (∀ h : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffAt ℝ 2 h w →
        Real.sqrt (1 - ‖w‖ ^ 2) *
          (∑ i : Fin d,
            fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) =>
              (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ *
                ∑ j : Fin d,
                  ((1 - Matrix.of (fun r s => u.ofLp r * u.ofLp s)) i j) *
                    fderiv ℝ h u (EuclideanSpace.single j 1))
              w (EuclideanSpace.single i 1)) =
          Δ h w -
            (∑ i : Fin d, ∑ j : Fin d,
              w.ofLp i * w.ofLp j *
                iteratedFDeriv ℝ 2 h w ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) -
            (d : ℝ) * ∑ j : Fin d, w.ofLp j * fderiv ℝ h w (EuclideanSpace.single j 1))) ∧
    -- (2) Sharp `(1 + O(δ))` surface-measure sandwich on `closedBall 0 δ` (`d ≥ 1`, `0 ≤ δ ≤ 1/4`):
    (∀ (d : ℕ), 1 ≤ d → ∀ {A : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ},
      MeasurableSet A → 0 ≤ δ → δ ≤ 1 / 4 → A ⊆ Metric.closedBall 0 δ →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      let Patch : Set S := {η : S | 0 < (η : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 ∧
        WithLp.toLp 2 (fun i : Fin d => (η : EuclideanSpace ℝ (Fin (d + 1))).ofLp i.succ) ∈ A}
      ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1)) * volume A ≤ σ Patch ∧
        σ Patch ≤ ENNReal.ofReal ((1 + 4 * δ) ^ d) * volume A) := by
  refine ⟨?_, ?_⟩
  · intro d w hw g g_inv Φ
    refine ⟨TangentPlaneTransfer.sherman_morrison_metric_inv hw,
      TangentPlaneTransfer.det_graphInvMetric d w,
      (TangentPlaneTransfer.det_graphMetric hw).1,
      fun i j => TangentPlaneTransfer.fderiv_orthogonalGraphVec_inner hw i j,
      fun h hc => TangentPlaneTransfer.chartLaplaceBeltrami_eq_formula hw hc⟩
  · intro d hd A δ hA_meas hδ0 hδ hA_sub S σ Patch
    have hPatch : Patch = TangentPlaneTransfer.graphPatchSet d A := by
      ext η
      refine and_congr Iff.rfl ?_
      have hsnd : WithLp.toLp 2 (fun i : Fin d =>
          (η : EuclideanSpace ℝ (Fin (d + 1))).ofLp i.succ) =
          (CapCoordinates.split d (η : EuclideanSpace ℝ (Fin (d + 1)))).2 := by
        ext i; rfl
      rw [hsnd]
    rw [hPatch]
    exact TangentPlaneTransfer.orthogonal_graph_measure_sandwich hd hA_meas hδ0 hδ hA_sub

/-- **Theorem 1.5(b) (Unconditional Constant-`1` Euclidean-to-Sphere Weak-`(1, 1)` and
Strong-`(p, p)` Operator-Norm Transfers):**
For every dimension `d ≥ 1`:
1. `c_d(ℝ^d) ≤ ‖ℳ_{S^d}‖_{L¹(S^d) → L^{1,∞}(S^d)}` with constant `1`.
2. For every `1 ≤ p < ∞` and `0 ≤ C`, any strong-`(p, p)` bound `C` on `S^d` transfers with
   constant `1` to `ℝ^d`. -/
theorem euclidean_to_spherical_weakL1_and_Lp_transfer {d : ℕ} (hd : 1 ≤ d) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
    let M_euc : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun F x =>
      ⨆ r : ℝ, ⨆ _ : 0 < r,
        (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖F y‖ₑ ∂volume
    let M_sph : (S → ℂ) → S → ℝ≥0∞ := fun f x =>
      ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
        (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin (d + 1))) -
            (x : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ r})⁻¹ *
          ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin (d + 1))) -
              (x : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ r}, ‖f y‖ₑ ∂σ
    (sInf {M : ℝ≥0∞ | ∀ F : EuclideanSpace ℝ (Fin d) → ℂ, Integrable F volume →
        (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a * volume {x | ENNReal.ofReal a < M_euc F x}) ≤
          M * ∫⁻ x, ‖F x‖ₑ ∂volume} ≤
      sInf {M : ℝ≥0∞ | ∀ f : S → ℂ, Integrable f σ →
        (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a * σ {x | ENNReal.ofReal a < M_sph f x}) ≤
          M * ∫⁻ y, ‖f y‖ₑ ∂σ}) ∧
    (∀ {p C : ℝ}, 1 ≤ p → 0 ≤ C →
      (∀ f : S → ℂ, Integrable f σ →
        (∫⁻ η, (M_sph f η) ^ p ∂σ) ≤ ENNReal.ofReal (C ^ p) * ∫⁻ η, ‖f η‖ₑ ^ p ∂σ) →
      ∀ F : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable F volume →
        (∫⁻ x, ‖F x‖ₑ ^ p ∂volume) ≠ ⊤ →
        (∫⁻ x, (M_euc F x) ^ p ∂volume) ≤ ENNReal.ofReal (C ^ p) * ∫⁻ x, ‖F x‖ₑ ^ p ∂volume) :=
  ⟨TangentPlaneTransfer.c_d_le_spherical_weak_norm hd,
   fun hp hC hSph F hFm hFLp =>
     TangentPlaneTransfer.euclidean_Lp_le_spherical_Lp hd hp hC hSph F hFm hFLp⟩

/-- **Theorem 1.5(c) (Short-Time Heat Maximal Weak-`(1, 1)` Transfer under Explicit Blowup
Hypothesis `hBlowup`):** -/
theorem euclidean_to_spherical_heat_weakL1_transfer {d : ℕ} (hd : 1 ≤ d)
    (hBlowup :
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      let p_t : ℝ → S → S → ℝ := fun t z y =>
        ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)) * t) *
          (iteratedDeriv k (fun r : ℝ =>
            (1 - r ^ 2) / (σ.real univ *
              ‖r • (z : EuclideanSpace ℝ (Fin (d + 1))) -
                (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ (d + 1))) 0 /
            (Nat.factorial k : ℝ))
      ∀ (F : EuclideanSpace ℝ (Fin d) → ℂ), Integrable F volume →
        ∀ (lam η : ℝ), 0 < lam → 0 < η →
          ∃ (ε : ℝ) (f_ε : S → ℂ),
            0 < ε ∧ Integrable f_ε σ ∧
            (∫⁻ y, ‖f_ε y‖ₑ ∂σ) ≤ ENNReal.ofReal ((1 + η) * ε ^ d) * ∫⁻ x, ‖F x‖ₑ ∂volume ∧
            ENNReal.ofReal ((1 - η) * ε ^ d) *
              volume {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal lam <
                ⨆ t : ℝ, ⨆ _ : 0 < t,
                  ‖∫ y : EuclideanSpace ℝ (Fin d),
                    (((4 * π * t) ^ (-((d : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * t)) : ℝ) : ℂ) *
                      F y ∂volume‖ₑ} ≤
              σ {z : S | ENNReal.ofReal ((1 - η) * lam) <
                ⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y : S, (p_t t z y : ℂ) * f_ε y ∂σ‖ₑ})
    {M : ℝ≥0∞}
    (hSph :
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      let p_t : ℝ → S → S → ℝ := fun t z y =>
        ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)) * t) *
          (iteratedDeriv k (fun r : ℝ =>
            (1 - r ^ 2) / (σ.real univ *
              ‖r • (z : EuclideanSpace ℝ (Fin (d + 1))) -
                (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ (d + 1))) 0 /
            (Nat.factorial k : ℝ))
      ∀ f : S → ℂ, Integrable f σ →
        (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a * σ {z : S | ENNReal.ofReal a <
          ⨆ t : ℝ, ⨆ _ : 0 < t, ‖∫ y : S, (p_t t z y : ℂ) * f y ∂σ‖ₑ}) ≤
          M * ∫⁻ y, ‖f y‖ₑ ∂σ)
    (F : EuclideanSpace ℝ (Fin d) → ℂ) (hF : Integrable F volume) :
    (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a *
      volume {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal a <
        ⨆ t : ℝ, ⨆ _ : 0 < t,
          ‖∫ y : EuclideanSpace ℝ (Fin d),
            (((4 * π * t) ^ (-((d : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * t)) : ℝ) : ℂ) *
              F y ∂volume‖ₑ}) ≤
      M * ∫⁻ x, ‖F x‖ₑ ∂volume := by
  have hBlowup_int : TangentPlaneTransfer.SphericalEuclideanHeatBlowup d hd := by
    intro F' hF' lam η hlam hη
    obtain ⟨ε, f_ε, hε, hf_int, hf_L1, hvol⟩ := hBlowup F' hF' lam η hlam hη
    refine ⟨ε, f_ε, hε, hf_int, hf_L1, hvol.trans_eq ?_⟩
    congr 1; ext z
    change _ ↔ ENNReal.ofReal ((1 - η) * lam) < SphericalMaximal.sphericalHeatMaximal (by omega : 2 ≤ d + 1) f_ε z
    rw [SphericalMaximal.sphericalHeatMaximal_eq_pure (by omega : 2 ≤ d + 1) f_ε z]
    rfl
  have hSph_int : ∀ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ,
      Integrable f ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) →
      SphericalMaximal.weakL1 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
        (SphericalMaximal.sphericalHeatMaximal (by omega : 2 ≤ d + 1) f) ≤
        M * ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
    intro f hf
    refine (le_of_eq ?_).trans (hSph f hf)
    unfold SphericalMaximal.weakL1
    apply iSup_congr; intro a; apply iSup_congr; intro _
    congr 2; ext z
    change ENNReal.ofReal a < SphericalMaximal.sphericalHeatMaximal (by omega : 2 ≤ d + 1) f z ↔ _
    rw [SphericalMaximal.sphericalHeatMaximal_eq_pure (by omega : 2 ≤ d + 1) f z]
    rfl
  exact TangentPlaneTransfer.euclidean_heat_weakL1_le_spherical_of_blowup hd hBlowup_int hSph_int F hF

/-! ## Theorem 1.6 — Shifted Bernstein Subordination, Antipodal Witness, & `L^p` Dichotomy -/

/-- **Theorem 1.6(a) (Shifted Bernstein Spectral Function and Unconditional Dimension-Free
Antipodal-Hole Cap `L^p` Lower Bound; Unconditional):** -/
theorem shifted_bernstein_and_antipodal_cap_Lp_witness :
    -- (1) Shifted Bernstein spectral function `Φ_n(λ) = √(λ + ((n - 2)/2)²) - (n - 2)/2`:
    (∀ (n : ℕ), 2 ≤ n →
      let Φ_n : ℝ → ℝ := fun lam =>
        Real.sqrt (lam + (((n : ℝ) - 2) / 2) ^ 2) - ((n : ℝ) - 2) / 2
      Φ_n 0 = 0 ∧
      (∀ l : ℕ, Φ_n ((l : ℝ) * ((l : ℝ) + (n : ℝ) - 2)) = (l : ℝ)) ∧
      Tendsto Φ_n atTop atTop ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ {lam : ℝ}, 0 < lam →
        0 < (-1 : ℝ) ^ (k - 1) * iteratedDeriv k Φ_n lam)) ∧
    -- (2) Antipodal-hole `p = 2` value `= √5 / 2` and strict excess `> 1` for all `1 < p < ∞`:
    ((1 + (1 / (2 : ℝ)) * (1 - 1 / (2 : ℝ)) ^ ((2 : ℝ) - 1)) ^ (1 / (2 : ℝ)) =
      Real.sqrt 5 / 2) ∧
    (∀ {p : ℝ}, 1 < p → 1 < (1 + (1 / p) * (1 - 1 / p) ^ (p - 1)) ^ (1 / p)) ∧
    -- (3) Unconditional antipodal-hole cap witness and `L^p` lower bound across all `n ≥ 2`:
    (∀ (n : ℕ), 2 ≤ n → ∀ {p C : ℝ}, 1 < p → 0 ≤ C →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (∀ x : S, ∃ r ∈ Ioo (0 : ℝ) 2,
        σ.real {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r} =
          (1 - 1 / p) * σ.real univ) ∧
      ((∀ f : S → ℂ, Integrable f σ →
          (∫⁻ y, (⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
            (σ {z : S | ‖(z : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
              ∫⁻ z in {z : S | ‖(z : EuclideanSpace ℝ (Fin n)) -
                  (y : EuclideanSpace ℝ (Fin n))‖ ≤ r}, ‖f z‖ₑ ∂σ) ^ p ∂σ) ≤
            ENNReal.ofReal (C ^ p) * ∫⁻ y, ‖f y‖ₑ ^ p ∂σ) →
        (1 + (1 / p) * (1 - 1 / p) ^ (p - 1)) ^ (1 / p) ≤ C)) := by
  refine ⟨?_, SphericalLpDichotomy.antipodalCapFactor_at_two,
    fun hp => SphericalLpDichotomy.one_lt_antipodalCapFactor_rpow hp, ?_⟩
  · intro n hn
    exact ⟨SphericalLpDichotomy.bernsteinPhi_zero hn,
      SphericalLpDichotomy.bernsteinPhi_eigenvalue hn,
      SphericalLpDichotomy.bernsteinPhi_tendsto_atTop n,
      fun k hk {lam} hlam => SphericalLpDichotomy.bernsteinPhi_complete_monotone_deriv n hk hlam⟩
  · intro n hn p C hp hC S σ
    exact ⟨fun x => SphericalLpDichotomy.exists_closedCap_fractional_measure hn x hp,
      fun hSph => SphericalLpDichotomy.spherical_Lp_bound_ge_antipodalCapFactor hn hp hC hSph⟩

/-- **Theorem 1.6(b) (Spherical `L^p` Norm Dichotomy: `= p / (p - 1)` on `S¹` vs. `> p / (p - 1)`
on `S^{n-1}` for `n ≥ 3` under Explicit `S¹` Rising-Sun and Euclidean `L^p` Lower-Bound Hypotheses):** -/
theorem spherical_Lp_norm_dichotomy {p : ℝ} (hp : 1 < p) :
    let IsSphLp : ℕ → ℝ → Prop := fun n C =>
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      0 ≤ C ∧ ∀ f : S → ℂ, Integrable f σ →
        (∫⁻ y, (⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
          (σ {z : S | ‖(z : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
            ∫⁻ z in {z : S | ‖(z : EuclideanSpace ℝ (Fin n)) -
                (y : EuclideanSpace ℝ (Fin n))‖ ≤ r}, ‖f z‖ₑ ∂σ) ^ p ∂σ) ≤
          ENNReal.ofReal (C ^ p) * ∫⁻ y, ‖f y‖ₑ ^ p ∂σ
    let IsEucLp : ℕ → ℝ → Prop := fun d C =>
      0 ≤ C ∧ ∀ F : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable F volume →
        (∫⁻ x, ‖F x‖ₑ ^ p ∂volume) ≠ ⊤ →
        (∫⁻ x, (⨆ r : ℝ, ⨆ _ : 0 < r,
          (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖F y‖ₑ ∂volume) ^ p ∂volume) ≤
          ENNReal.ofReal (C ^ p) * ∫⁻ x, ‖F x‖ₑ ^ p ∂volume
    -- (1) Circle `S¹` (`n = 2`): exact norm `p / (p - 1)`
    (IsSphLp 2 (p / (p - 1)) →
      (∀ C : ℝ, IsEucLp 1 C → p / (p - 1) ≤ C) →
      IsSphLp 2 (p / (p - 1)) ∧ ∀ C : ℝ, IsSphLp 2 C → p / (p - 1) ≤ C) ∧
    -- (2) Higher spheres `S^{n-1}` (`n ≥ 3`): strict lower bound `> p / (p - 1)`
    (∀ n : ℕ, 3 ≤ n →
      (∃ c : ℝ, p / (p - 1) < c ∧ ∀ C : ℝ, IsEucLp (n - 1) C → c ≤ C) →
      ∃ c : ℝ, p / (p - 1) < c ∧ ∀ C : ℝ, IsSphLp n C → c ≤ C) :=
  SphericalLpDichotomy.spherical_Lp_norm_dichotomy hp

/-! ## Theorem 1.7 — Compact Rank-One Symmetric Spaces & `N`-Fold Erlang Kernel Bounds -/

/-- **Theorem 1.7(a) (`ℝP^{n-1}`, `ℂP^m`, `ℍP^m` Geodesic Volumes, Pointwise `ℝP^{n-1}` Domination,
Zonal Bound `≤ 4`, and Constant-Fiber Submersion Weak-`(1, 1)` Transfer; Unconditional):** -/
theorem real_and_hopf_projective_maximal_bounds :
    -- (1) Projective cap-pair dichotomy, constant-`1` `ℝP^{n-1}` domination, & zonal `≤ 4` bound:
    (∀ (n : ℕ), 2 ≤ n →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      let Pair : S → ℝ → Set S := fun x r =>
        {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r} ∪
        {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (-(x : EuclideanSpace ℝ (Fin n)))‖ ≤ r}
      let M_RP : (S → ℂ) → S → ℝ≥0∞ := fun f x =>
        ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2, (σ (Pair x r))⁻¹ * ∫⁻ y in Pair x r, ‖f y‖ₑ ∂σ
      (∀ (x : S) (r : ℝ),
        (r < Real.sqrt 2 →
          Disjoint
            {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r}
            {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (-(x : EuclideanSpace ℝ (Fin n)))‖ ≤ r}) ∧
        (Real.sqrt 2 ≤ r → Pair x r = univ)) ∧
      (∀ (f : S → ℂ), Integrable f σ → (∀ y : S, f (-y) = f y) → ∀ x : S,
        M_RP f x ≤ ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
          (σ {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r})⁻¹ *
            ∫⁻ y in {y : S | ‖(y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r},
              ‖f y‖ₑ ∂σ) ∧
      (∀ (p : S) (f : S → ℂ), Integrable f σ →
        (∀ y₁ y₂ : S,
          ⟪(y₁ : EuclideanSpace ℝ (Fin n)), (p : EuclideanSpace ℝ (Fin n))⟫_ℝ =
            ⟪(y₂ : EuclideanSpace ℝ (Fin n)), (p : EuclideanSpace ℝ (Fin n))⟫_ℝ → f y₁ = f y₂) →
        (∀ y : S, f (-y) = f y) →
        ∀ a : ℝ, 0 < a →
          ENNReal.ofReal a * σ {x : S | ENNReal.ofReal a < M_RP f x} ≤
            ENNReal.ofReal 4 * ∫⁻ y, ‖f y‖ₑ ∂σ)) ∧
    -- (2) Exact normalized geodesic-ball volumes on `ℂP^m` and `ℍP^m` (`m ≥ 1`):
    (∀ (m : ℕ), 1 ≤ m → ∀ ψ : ℝ,
      (∫ θ in (0 : ℝ)..ψ, (2 * (m : ℝ)) * (Real.sin θ) ^ (2 * m - 1) * Real.cos θ) =
        (Real.sin ψ) ^ (2 * m) ∧
      (∫ θ in (0 : ℝ)..ψ,
        (4 * (m : ℝ) * (2 * (m : ℝ) + 1)) * (Real.sin θ) ^ (4 * m - 1) * (Real.cos θ) ^ 3) =
        (Real.sin ψ) ^ (4 * m) * (1 + 2 * (m : ℝ) * (Real.cos ψ) ^ 2) ∧
      (Real.sin ψ) ^ (4 * m) ≤
        (Real.sin ψ) ^ (4 * m) * (1 + 2 * (m : ℝ) * (Real.cos ψ) ^ 2)) ∧
    -- (3) General constant-fiber Riemannian submersion weak-`(1, 1)` transfer:
    (∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
      (μ_X : Measure X) (μ_Y : Measure Y) (proj : X → Y) {c K : ℝ} {A : ℝ≥0∞},
      Measurable proj → 0 < c → 0 < K → μ_X.map proj = ENNReal.ofReal c • μ_Y →
      ∀ (M_X : (X → ℂ) → X → ℝ≥0∞) (M_Y : (Y → ℂ) → Y → ℝ≥0∞),
        (∀ f : Y → ℂ, Integrable f μ_Y → Measurable (M_Y f)) →
        (∀ f : Y → ℂ, Integrable f μ_Y → ∀ x : X,
          M_Y f (proj x) ≤ ENNReal.ofReal K * M_X (f ∘ proj) x) →
        (∀ F : X → ℂ, Integrable F μ_X →
          (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a * μ_X {x | ENNReal.ofReal a < M_X F x}) ≤
            A * ∫⁻ x, ‖F x‖ₑ ∂μ_X) →
        ∀ f : Y → ℂ, Integrable f μ_Y →
          (⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal a * μ_Y {y | ENNReal.ofReal a < M_Y f y}) ≤
            (ENNReal.ofReal K * A) * ∫⁻ y, ‖f y‖ₑ ∂μ_Y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn S σ Pair M_RP
    refine ⟨fun x r => ProjectiveSpacesAndErlang.projectiveCapPair_dichotomy x r,
      fun f hf heven x =>
        ProjectiveSpacesAndErlang.realProjectiveMaximal_le_chordalCapMaximal hn hf.1 heven x,
      fun p f hf hzonal heven a ha => ?_⟩
    exact (le_iSup₂_of_le a ha le_rfl).trans
      (ProjectiveSpacesAndErlang.zonal_realProjective_weak_le_four n hn p f hf hzonal heven)
  · intro m hm ψ
    obtain ⟨hq1, hq2⟩ := ProjectiveSpacesAndErlang.quaternionicProjective_ball_volume hm ψ
    exact ⟨ProjectiveSpacesAndErlang.complexProjective_ball_volume hm ψ, hq1, hq2⟩
  · intro X Y _ _ μ_X μ_Y proj c K A hproj hc hK hmap M_X M_Y hMY_meas hdom hWeakX f hf
    exact ProjectiveSpacesAndErlang.quotient_weakL1_transfer μ_X μ_Y proj hproj hc hK hmap
      M_X M_Y hMY_meas hdom hWeakX f hf

/-- **Theorem 1.7(b) (Unconditional `N`-Fold Erlang Iterated-Heat Maximal Domination `< √e` and
Micro-Windowed Euclidean Gaussian Kernel Bounds `< √e` / `< e`):** -/
theorem erlang_maximal_and_windowed_gaussian_bounds :
    -- (1) Exact unit mass of the `N`-fold Erlang density and constant-`1 < √e` mixture domination:
    (∀ {N : ℕ}, 1 ≤ N → ∀ {t : ℝ}, 0 < t →
      let erl : ℝ → ℝ := fun s =>
        ((N : ℝ) / t) ^ N / (Nat.factorial (N - 1) : ℝ) * s ^ (N - 1) *
          Real.exp (-((N : ℝ) / t) * s)
      (∫ s in Ioi (0 : ℝ), erl s) = 1 ∧
      (∀ (H : ℝ → ℂ) (M : ℝ), AEStronglyMeasurable H (volume.restrict (Ioi (0 : ℝ))) →
        (∀ s : ℝ, 0 < s → ‖H s‖ ≤ M) →
        ‖∫ s in Ioi (0 : ℝ), (erl s : ℂ) * H s‖ ≤ M)) ∧
    -- (2) Pointwise constant-`1` (`< √e`) domination of spherical `N`-fold Erlang maximal by `ℋ*`:
    ((1 : ℝ) < Real.sqrt (Real.exp 1)) ∧
    (∀ (n N : ℕ), 2 ≤ n → 1 ≤ N →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      let p_t : ℝ → S → S → ℝ := fun s x y =>
        ∑' k : ℕ, Real.exp (-((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) * s) *
          (iteratedDeriv k (fun r : ℝ =>
            (1 - r ^ 2) / (σ.real univ *
              ‖r • (x : EuclideanSpace ℝ (Fin n)) -
                (y : EuclideanSpace ℝ (Fin n))‖ ^ n)) 0 /
            (Nat.factorial k : ℝ))
      let H_sem : ℝ → (S → ℂ) → S → ℂ := fun s f x =>
        ∫ y, (p_t s x y : ℂ) * f y ∂σ
      ∀ (f : S → ℂ) (x : S),
        (⨆ t : ℝ, ⨆ _ : 0 < t,
          ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (((N : ℝ) / t) ^ N / (Nat.factorial (N - 1) : ℝ) * s ^ (N - 1) *
              Real.exp (-((N : ℝ) / t) * s)) * ‖H_sem s f x‖ₑ) ≤
          ⨆ s : ℝ, ⨆ _ : 0 < s, ‖H_sem s f x‖ₑ) ∧
    -- (3) Micro-windowed Euclidean Gaussian comparison & universal `< √e` / `< e` bounds:
    (∀ (n N : ℕ), 1 ≤ n → 1 ≤ N → ∀ {t β s : ℝ}, 0 < t → 0 < β →
      t ≤ s → s ≤ t * (1 + β / ((n : ℝ) * (N : ℝ))) ^ N →
      ∀ x : EuclideanSpace ℝ (Fin n),
        (4 * π * s) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / (4 * s)) ≤
          (1 + β / ((n : ℝ) * (N : ℝ))) ^ (((n : ℝ) * (N : ℝ)) / 2) *
            ((4 * π * (t * (1 + β / ((n : ℝ) * (N : ℝ))) ^ N)) ^ (-((n : ℝ) / 2)) *
              Real.exp (-‖x‖ ^ 2 / (4 * (t * (1 + β / ((n : ℝ) * (N : ℝ))) ^ N))))) ∧
    (∀ (n N : ℕ), 1 ≤ n → 1 ≤ N →
      (1 + 1 / ((n : ℝ) * (N : ℝ))) ^ (((n : ℝ) * (N : ℝ)) / 2) < Real.sqrt (Real.exp 1) ∧
      (1 + 2 / ((n : ℝ) * (N : ℝ))) ^ (((n : ℝ) * (N : ℝ)) / 4) < Real.sqrt (Real.exp 1) ∧
      (1 + 2 / ((n : ℝ) * (N : ℝ))) ^ (((n : ℝ) * (N : ℝ)) / 2) < Real.exp 1) ∧
    (Real.sqrt (Real.exp 1) < (1 + 2 / ((1 : ℝ) * (1 : ℝ))) ^ (((1 : ℝ) * (1 : ℝ)) / 2) ∧
      (1 + 2 / ((1 : ℝ) * (1 : ℝ))) ^ (((1 : ℝ) * (1 : ℝ)) / 2) = Real.sqrt 3) := by
  obtain ⟨hw1, hw2, hw3⟩ := ProjectiveSpacesAndErlang.erlang_windowed_heat_kernel_bounds
  refine ⟨?_, ProjectiveSpacesAndErlang.one_lt_sqrt_exp_one, ?_, hw1, hw2, hw3⟩
  · intro N hN t ht erl
    exact ⟨ProjectiveSpacesAndErlang.erlangDensity_integral_eq_one hN ht,
      fun H M hHm hM => ProjectiveSpacesAndErlang.erlang_mixture_le_sup hN ht H hHm hM⟩
  · intro n N hn hN S σ p_t H_sem f x
    have herl := (ProjectiveSpacesAndErlang.sphericalErlangMaximal_le_heatMaximal hn hN f x).1
    have hlhs : (⨆ t : ℝ, ⨆ _ : 0 < t,
        ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (ProjectiveSpacesAndErlang.erlangDensity N t s) * ‖H_sem s f x‖ₑ) =
        ProjectiveSpacesAndErlang.sphericalErlangMaximal hn N f x := by
      unfold ProjectiveSpacesAndErlang.sphericalErlangMaximal
      apply iSup_congr; intro t; apply iSup_congr; intro _
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
      rw [SphericalMaximal.sphericalHeatSemigroup_eq_pure hn hs f x]
      rfl
    have hrhs := (SphericalMaximal.sphericalHeatMaximal_eq_pure hn f x).symm
    exact (hlhs.trans_le herl).trans_eq hrhs.symm

end SphericalMaximalStatements
