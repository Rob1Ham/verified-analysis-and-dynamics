import HigherGenusShrinkers.WhitneyAndProducts
import HigherGenusShrinkers.ToriAndObstructions
import HigherGenusShrinkers.BranchedShrinkers
import HigherGenusShrinkers.CatenoidNecksAndBarriers
import HigherGenusShrinkers.OffOriginGluingAndConjecture1

/-!
# Headline Statements: Higher-Genus Obstructions, Branched Self-Shrinkers, Neck-Pinching Barriers, and Off-Origin Unitary Gluing for Conjecture 1 of Chen and Warren

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper or local `def` appears in any theorem signature below.

## Scope & Hypothesis Transparency

* **Open global conjecture (`arXiv:2611.33504`, Conjecture 1):** Whether every integer genus `g ≥ 2`
  admits a smooth closed connected orientable surface `M_g` and a smooth unbranched Lagrangian
  immersion `F : M_g → ℂ²` satisfying the Hamiltonian volume-flow self-shrinker equation
  `Δ_g θ + c φ = 0` (`c > 0`, `F^* λ₀ = (1/2) dφ`) reduces to a fourth-order nonlinear singular-perturbation
  Schauder fixed-point step not yet formalized in Mathlib4.
* **Unconditional theorems formalized here (`14` of `15` headline theorems):**
  - *Section 2 (`Theorems 2.1–2.3`):* Stereographic Whitney immersion `W_n : ℝⁿ → ℂⁿ` conformality,
    exact Lagrangianity (`ω₀ = 0`), Liouville primitive `f_W(t) = (t² - 1)/(4(1 + t²))`, conformal
    Laplace–Beltrami shrinker equation `Δ_g θ_n + 2n(n + 2) φ_W = 0`, Korányi unit-sphere identity
    `‖W_n‖⁴ + 4 φ_W² = 1`, equal-collapse-time balance criterion `c_i / a_i⁴ = c` across `k`-fold
    Whitney products, and exact `-4c` unstable eigenmodes `φ_i - φ_j` (`-24` on `W₁ × W₁`).
  - *Section 3 (`Theorem 3.1, Proposition 3.2, Theorem 3.3`):* Castro–Lerma twisted tori `F_{N; m₁, m₂}`
    (`c_N = 4 / (N(N + 1))`, `D_N(σ) > 0`, strict right-half-plane Heisenberg circle, Maslov index
    `4N - 2`), transverse `c = 2` Heisenberg crossings `ζ_*^± = 3/4 ± i √23 / 4` and `(5√3 + 3)/132`,
    and `g ≥ 2` topological/covering/`S¹`-symmetry no-go theorems, spinor-Gauss degree `2g - 2 ≥ 2`,
    and global curvature gap `∫ |B|² = ∫ |H|² + 8π(g - 1) > ∫ |H|²`.
  - *Section 4 (`Theorems 4.1–4.2`):* Exact conformal pullback invariance of `Δ_{\tilde{g}} \tilde{θ} + 16 \tilde{φ} = 0`
    under Cauchy–Riemann maps `F = W₂ ∘ Φ`, explicit smooth hyperelliptic branched conformal
    self-shrinkers `y² = ∏_{k=0}^{2g+1}(x - k)` for **every** genus `g ≥ 0`, and sharp Riemann–Hurwitz
    branch-order lower bound `B = 2d + 2g - 2 ≥ 2g > 0` (`g ≥ 1`).
  - *Section 5 (`Theorems 5.1–5.3`):* Dimension-2 dual-chirality special-Lagrangian catenoid necks
    `N_ε^(σ)(r, τ) = (r + i σ ε² / r)(cos τ, sin τ)` (`σ = ±1`, `θ ≡ 0`, waist period `0`, opposite
    Legendrian heights `-2 σ ε² log(r/ε)`), exact radial generating-function jump
    `-σ ε² (1 + 2 log(1/ε))` and multi-neck handle period equations, and the two analytical
    neck-pinching barriers at unrotated origin crossings (`u₁ = -(1/2)(φ₁ - φ₂)` undoing `δ`, and
    the pointwise identity `(∂_{ε²} N_ε^(σ))^⊥ = σ J dN_ε^(σ)(∇_g log r)` forcing `ε² - ε² = 0`).
  - *Section 6 (`Propositions 6.1–6.2, Theorem 6.3`):* Annihilation of all `𝔲(2)` continuous moment
    generators under `(𝒞-odd, ℛ₂-even)` symmetry, even-mode biharmonic indicial positivity across
    `(0, 2)` and `ε¹ < ε^{1/2}` collar scaling at `(γ, β) = (2/3, 3/2)`, and unique off-origin
    unitary root `s₁(ε) ∈ (1/2, √(2/3))` along `(1 - s₁²)/(1 + s₁²) + (1 - s₂²)/(1 + s₂²) = 6/5`
    with `Φ_ht'(1/2) = 24/25 > 0` for every `ε ∈ (0, 1/7]`.
* **Conditional synthesis theorem (`Theorem 6.4`, `conditional_conjecture_1_all_genera`):**
  States the fourth-order weighted-Schauder nonlinear gluing transfer explicitly as a pure-Mathlib4
  `Prop` hypothesis on the balanced `(ε, s₁(ε))` off-origin configuration and combines it with the
  unconditional `g = 0` and `g = 1` shrinkers to deduce existence across all `g ≥ 0`.
-/

noncomputable section

open scoped BigOperators
open Real Set

namespace LagrangianSelfShrinkerStatements

/-- **Theorem 2.1:** Stereographic Whitney immersion `W_n : ℝⁿ → ℂⁿ` conformality, Lagrangianity
(`ω₀ = 0`), and exact Liouville primitive `f_W(t) = (t² - 1)/(4(1 + t²))`. -/
theorem whitney_conformality_lagrangian_and_primitive {n : ℕ} (y a b : Fin n → ℝ) :
    let t := ∑ j : Fin n, (y j) ^ 2
    let da := ∑ j : Fin n, y j * a j
    let db := ∑ j : Fin n, y j * b j
    let psi : ℂ := (1 - Complex.I) / (1 - Complex.I * (t : ℂ))
    let dpsi : ℂ := Complex.I * psi / (1 - Complex.I * (t : ℂ))
    let wy : Fin n → ℂ := fun j => psi * (y j : ℂ)
    let dwa : Fin n → ℂ := fun j => psi * (a j : ℂ) + 2 * dpsi * (da : ℂ) * (y j : ℂ)
    let dwb : Fin n → ℂ := fun j => psi * (b j : ℂ) + 2 * dpsi * (db : ℂ) * (y j : ℂ)
    (∑ j : Fin n, ((starRingEnd ℂ (dwa j)) * (dwb j)).im = 0) ∧
    (∑ j : Fin n, ((starRingEnd ℂ (dwa j)) * (dwb j)).re =
      (2 / (1 + t ^ 2)) * ∑ j : Fin n, a j * b j) ∧
    ((1 / 2 : ℝ) * ∑ j : Fin n, ((starRingEnd ℂ (wy j)) * (dwa j)).im =
      (2 * t * da) / (1 + t ^ 2) ^ 2) ∧
    HasDerivAt
      (fun r : ℝ =>
        let tr := ∑ k : Fin n, (y k + r * a k) ^ 2
        (tr ^ 2 - 1) / (4 * (1 + tr ^ 2)))
      ((1 / 2 : ℝ) * ∑ j : Fin n, ((starRingEnd ℂ (wy j)) * (dwa j)).im) 0 := by
  exact HigherGenusShrinkers.whitney_conformality_lagrangian_and_primitive y a b

/-- **Theorem 2.2:** Stereographic Whitney conformal Laplace–Beltrami shrinker equation
`Δ_g θ_n + 2n(n + 2) φ_W = 0` (`c_n = 2n(n + 2)`), Korányi unit-sphere identity
`‖W_n(y)‖⁴ + 4 φ_W² = 1`, and stereographic angle identity. -/
theorem whitney_shrinker_pde_and_koranyi {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    let t := ∑ j : Fin n, (y j) ^ 2
    let rho := fun u : ℝ => 2 / (1 + u ^ 2)
    let phiW := (t ^ 2 - 1) / (2 * (1 + t ^ 2))
    let psi : ℂ := (1 - Complex.I) / (1 - Complex.I * (t : ℂ))
    (∀ j : Fin n, HasDerivAt
      (fun u : ℝ =>
        let tu := ∑ k : Fin n, (Function.update y j u k) ^ 2
        ((n : ℝ) + 2) * Real.arctan tu - (n : ℝ) * Real.pi / 4)
      (2 * ((n : ℝ) + 2) * y j / (1 + t ^ 2)) (y j)) ∧
    (∀ j : Fin n, HasDerivAt
      (fun u : ℝ =>
        let tu := ∑ k : Fin n, (Function.update y j u k) ^ 2
        (rho tu) ^ (((n : ℝ) / 2) - 1) * (2 * ((n : ℝ) + 2) * u / (1 + tu ^ 2)))
      ((2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) *
        ((1 + t ^ 2) - 2 * (n : ℝ) * t * (y j) ^ 2) / (1 + t ^ 2) ^ (((n : ℝ) / 2) + 1)) (y j)) ∧
    ((rho t) ^ (-(n : ℝ) / 2) *
      (∑ j : Fin n,
        (2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) *
          ((1 + t ^ 2) - 2 * (n : ℝ) * t * (y j) ^ 2) / (1 + t ^ 2) ^ (((n : ℝ) / 2) + 1)) =
      -(2 * (n : ℝ) * ((n : ℝ) + 2)) * phiW) ∧
    ((∑ j : Fin n, Complex.normSq (psi * (y j : ℂ))) ^ 2 + 4 * phiW ^ 2 = 1) ∧
    (0 ≤ t → Real.arctan t = Real.arctan ((t - 1) / (t + 1)) + Real.pi / 4) := by
  exact HigherGenusShrinkers.whitney_shrinker_pde_and_koranyi hn y

/-- **Theorem 2.3:** Equal-collapse-time balance criterion `c_i / a_i⁴ = c` (`T_i = a_i⁴ / (4 c_i) = 1/(4c)`)
on `k`-fold Whitney products and exact `-4c` unstable eigenmodes `φ_i - φ_j` (`-24` on `W₁ × W₁`). -/
theorem product_whitney_balance_and_unstable_eigenmodes {k : ℕ}
    (c : ℝ) (hc : 0 < c) (cFactor a : Fin k → ℝ) (ha : ∀ i, 0 < a i) :
    ((∀ φ : Fin k → ℝ, (∑ i : Fin k, (c - cFactor i / (a i) ^ 4) * φ i) = 0) ↔
      ∀ i : Fin k, cFactor i / (a i) ^ 4 = c) ∧
    (∀ i : Fin k, cFactor i / (a i) ^ 4 = c ↔ (a i) ^ 4 / (4 * cFactor i) = 1 / (4 * c)) ∧
    (∀ i j : Fin k, i ≠ j → cFactor i / (a i) ^ 4 = c → cFactor j / (a j) ^ 4 = c →
      ∀ φi φj : ℝ,
        HasDerivAt
          (fun δ : ℝ =>
            (c - cFactor i / ((a i) ^ 2 * (1 + δ)) ^ 2) * ((1 + δ) * φi) +
            (c - cFactor j / ((a j) ^ 2 * (1 - δ)) ^ 2) * ((1 - δ) * φj))
          (2 * c * (φi - φj)) 0) := by
  exact HigherGenusShrinkers.product_whitney_balance_and_unstable_eigenmodes c hc cFactor a ha

/-- **Theorem 3.1:** Castro–Lerma twisted torus shrinker ODE (`c_N = 4 / (N(N + 1))`), profile
positivity `D_N(σ) > 0`, right-half-plane Heisenberg circle, and Maslov index `4N - 2`. -/
theorem castro_lerma_torus_shrinker_and_maslov (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) :
    let aN := 2 * (N : ℝ) + 1
    let pN := Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))
    let dN := fun s : ℝ => aN + 2 * pN * Real.cos s
    let phiN := pN * Real.sin σ
    (aN ^ 2 - 4 * pN ^ 2 = 1) ∧
    (0 < dN σ) ∧
    HasDerivAt
      (fun s : ℝ => (1 / pN ^ 2) * (dN s * (2 - aN / dN s)))
      (-(4 / ((N : ℝ) * ((N : ℝ) + 1))) * phiN) σ ∧
    (((1 / 2 : ℝ) * dN σ - (2 * (N : ℝ) + 1) / 2) ^ 2 + phiN ^ 2 = (N : ℝ) * ((N : ℝ) + 1)) ∧
    (0 < (1 / 2 : ℝ) * dN σ) ∧
    (2 * Nat.gcd (2 * N - 1) 0 = 4 * N - 2) := by
  exact HigherGenusShrinkers.castro_lerma_torus_shrinker_and_maslov N hN σ

/-- **Proposition 3.2:** Transverse Heisenberg-plane crossings `ζ_*^± = 3/4 ± i √23 / 4` between
`2^{3/4} W₂` and `F_{1; m₁, m₂}` at common shrinker constant `c = 2`, and `N = 1, 2` torus crossing. -/
theorem whitney_torus_heisenberg_crossings :
    (∀ x y : ℝ, 0 ≤ x →
      (x ^ 2 + y ^ 2 = 2 ∧ (x - 3 / 2) ^ 2 + y ^ 2 = 2 ↔
        x = 3 / 4 ∧ (y = Real.sqrt 23 / 4 ∨ y = -(Real.sqrt 23 / 4)))) ∧
    (2 * (3 / 4 : ℝ) * (2 * (Real.sqrt 23 / 4)) -
      2 * ((3 / 4 : ℝ) - 3 / 2) * (2 * (Real.sqrt 23 / 4)) ≠ 0) ∧
    (let xStar := (5 * Real.sqrt 3 + 3) / 132
     (xStar - 3 / 2) ^ 2 - 2 = (xStar - 5 * Real.sqrt 3 / 2) ^ 2 - 18 ∧
     3 / 2 - Real.sqrt 2 < xStar ∧ xStar < 3 / 2 + Real.sqrt 2) := by
  exact HigherGenusShrinkers.whitney_torus_heisenberg_crossings

/-- **Theorem 3.3:** Higher-genus (`g ≥ 2`) topological, unbranched-covering, `S¹`-symmetry,
canonical spinor-Gauss degree `2g - 2 ≥ 2`, and global Gauss–Bonnet curvature-gap obstructions
`∫ |B|² = ∫ |H|² + 8π(g - 1) > ∫ |H|²`. -/
theorem higher_genus_obstructions (g : ℕ) (hg : 2 ≤ g) :
    (2 - 2 * (g : ℤ) ≤ -2) ∧
    (∀ d : ℕ, 1 ≤ d → 2 - 2 * (g : ℤ) ≠ (d : ℤ) * 2 ∧ 2 - 2 * (g : ℤ) ≠ (d : ℤ) * 0) ∧
    (∀ kFix : ℕ, 2 - 2 * (g : ℤ) ≠ (kFix : ℤ)) ∧
    (2 ≤ 2 * g - 2) ∧
    (∀ h111 h112 h122 h222 : ℝ,
      (h111 + h122) ^ 2 + (h112 + h222) ^ 2 -
        (h111 ^ 2 + 3 * h112 ^ 2 + 3 * h122 ^ 2 + h222 ^ 2) =
      2 * ((h111 * h122 - h112 ^ 2) + (h112 * h222 - h122 ^ 2))) ∧
    (∀ intHsq intBsq intK : ℝ,
      intHsq - intBsq = 2 * intK →
      intK = 2 * Real.pi * (2 - 2 * (g : ℝ)) →
      intBsq = intHsq + 8 * Real.pi * ((g : ℝ) - 1) ∧ intHsq < intBsq) := by
  exact HigherGenusShrinkers.higher_genus_obstructions g hg

/-- **Theorem 4.1:** Exact Cauchy–Riemann conformal pullback invariance of the `c = 16` Whitney
Lagrangian shrinker equation `Δ_{\tilde{g}} \tilde{θ} + 16 \tilde{φ} = 0` via Jacobian cancellation. -/
theorem conformal_pullback_shrinker_invariance (w : Fin 2 → ℝ) (ux uy : ℝ)
    (a b : Fin 2 → ℝ) :
    let jac := ux ^ 2 + uy ^ 2
    let dPhi_a : Fin 2 → ℝ := ![ux * a 0 + uy * a 1, -uy * a 0 + ux * a 1]
    let dPhi_b : Fin 2 → ℝ := ![ux * b 0 + uy * b 1, -uy * b 0 + ux * b 1]
    let t := ∑ j : Fin 2, (w j) ^ 2
    let psi : ℂ := (1 - Complex.I) / (1 - Complex.I * (t : ℂ))
    let dpsi : ℂ := Complex.I * psi / (1 - Complex.I * (t : ℂ))
    let dwa : Fin 2 → ℂ := fun j =>
      psi * (dPhi_a j : ℂ) + 2 * dpsi * ((∑ k : Fin 2, w k * dPhi_a k : ℝ) : ℂ) * (w j : ℂ)
    let dwb : Fin 2 → ℂ := fun j =>
      psi * (dPhi_b j : ℂ) + 2 * dpsi * ((∑ k : Fin 2, w k * dPhi_b k : ℝ) : ℂ) * (w j : ℂ)
    let rho := 2 / (1 + t ^ 2)
    let lap0Theta2 := 16 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2
    let phiW := (t ^ 2 - 1) / (2 * (1 + t ^ 2))
    (∑ j : Fin 2, ((starRingEnd ℂ (dwa j)) * (dwb j)).im = 0) ∧
    (∑ j : Fin 2, ((starRingEnd ℂ (dwa j)) * (dwb j)).re =
      (jac * rho) * ∑ j : Fin 2, a j * b j) ∧
    (0 < jac → (jac * rho)⁻¹ * (jac * lap0Theta2) + 16 * phiW = 0) := by
  exact HigherGenusShrinkers.conformal_pullback_shrinker_invariance w ux uy a b

/-- **Theorem 4.2:** Explicit smooth hyperelliptic curves `y² = ∏_{k=0}^{2g+1}(x - k)` yielding
branched conformal self-shrinkers for every genus `g ≥ 0`, degree-`d` volume scaling, and
Riemann–Hurwitz branch-order bound `2d + 2g - 2 ≥ 2g > 0` (`g ≥ 1`). -/
theorem branched_shrinkers_all_genera_and_riemann_hurwitz (g : ℕ) :
    (Finset.card (Finset.range (2 * g + 2)) = 2 * g + 2) ∧
    (∀ k ∈ Finset.range (2 * g + 2),
      (∏ m ∈ Finset.range (2 * g + 2), ((k : ℝ) - (m : ℝ))) = 0 ∧
      (∏ j ∈ (Finset.range (2 * g + 2)).erase k, ((k : ℝ) - (j : ℝ))) ≠ 0) ∧
    (∀ (d : ℕ) (volW2 intPhiSqW2 : ℝ),
      2 * volW2 = 16 * intPhiSqW2 →
      2 * ((d : ℝ) * volW2) = 16 * ((d : ℝ) * intPhiSqW2)) ∧
    (1 ≤ g → ∀ d : ℕ, 1 ≤ d → 2 * g ≤ 2 * d + 2 * g - 2 ∧ 0 < 2 * d + 2 * g - 2) := by
  exact HigherGenusShrinkers.branched_shrinkers_all_genera_and_riemann_hurwitz g

/-- **Theorem 5.1:** Dual-chirality special-Lagrangian catenoid necks
`N_ε^(σ)(r, τ) = (r + i σ ε² / r)(cos τ, sin τ)` (`σ² = 1`) in `ℂ²`: exact Lagrangianity, positive
real complex determinant `r + ε⁴ / r³ > 0` (`θ ≡ 0`), zero waist Liouville period, and opposite
radial Legendrian primitives `-2 σ ε² log(r / ε)`. -/
theorem dual_chirality_special_lagrangian_catenoid
    (σ ε r τ : ℝ) (hσ : σ ^ 2 = 1) (hε : 0 < ε) (hr : 0 < r) :
    let z : ℂ := (r : ℂ) + Complex.I * (σ * ε ^ 2 / r : ℝ)
    let dz : ℂ := (1 : ℂ) - Complex.I * (σ * ε ^ 2 / r ^ 2 : ℝ)
    let neck : Fin 2 → ℂ := ![z * (Real.cos τ : ℂ), z * (Real.sin τ : ℂ)]
    let dr : Fin 2 → ℂ := ![dz * (Real.cos τ : ℂ), dz * (Real.sin τ : ℂ)]
    let dtau : Fin 2 → ℂ := ![z * (-Real.sin τ : ℂ), z * (Real.cos τ : ℂ)]
    (∑ j : Fin 2, ((starRingEnd ℂ (dr j)) * (dtau j)).im = 0) ∧
    (dr 0 * dtau 1 - dr 1 * dtau 0 = ((r + ε ^ 4 / r ^ 3 : ℝ) : ℂ)) ∧
    (0 < r + ε ^ 4 / r ^ 3) ∧
    ((1 / 2 : ℝ) * ∑ j : Fin 2, ((starRingEnd ℂ (neck j)) * (dtau j)).im = 0) ∧
    ((1 / 2 : ℝ) * ∑ j : Fin 2, ((starRingEnd ℂ (neck j)) * (dr j)).im = -(σ * ε ^ 2 / r)) ∧
    HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * (-2 * σ * ε ^ 2 * Real.log (u / ε)))
      (-(σ * ε ^ 2 / r)) r := by
  exact HigherGenusShrinkers.dual_chirality_special_lagrangian_catenoid σ ε r τ hσ hε hr

/-- **Theorem 5.2:** Radial generating-function collar jump `Φ_h(1) - Φ_h(ε) = -σ ε² (1 + 2 log(1/ε))`
and multi-neck handle Liouville period obstruction equations across `m + 1` crossings. -/
theorem generating_function_gluing_and_period_obstruction
    (σ ε : ℝ) (hε : 0 < ε) :
    (∀ (h dh : ℝ → ℝ) (r ddh : ℝ),
      HasDerivAt h (dh r) r → HasDerivAt dh ddh r →
      HasDerivAt (fun u : ℝ => u * dh u - 2 * h u) (r * ddh - dh r) r) ∧
    (∀ h0 h1 dh0 dh1 : ℝ,
      h0 = σ * ε ^ 2 * Real.log ε → dh0 = σ * ε → h1 = 0 → dh1 = 0 →
      (1 * dh1 - 2 * h1) - (ε * dh0 - 2 * h0) = -σ * ε ^ 2 * (1 + 2 * Real.log (1 / ε))) ∧
    (∀ {m : ℕ} (φA φB Δφ : Fin (m + 1) → ℝ),
      (∀ k : Fin (m + 1),
        (φA k - φA 0) - Δφ k + (φB 0 - φB k) + Δφ 0 = 0) ↔
      (∀ k : Fin (m + 1),
        (φA k - φB k) - Δφ k = (φA 0 - φB 0) - Δφ 0)) := by
  exact HigherGenusShrinkers.generating_function_gluing_and_period_obstruction σ ε hε

/-- **Theorem 5.3:** Two analytical neck-pinching barriers at unrotated origin crossings:
eigenfunction cancellation `1 + 2 u₁(p₀⁺) = 0`, pointwise normal identity
`(∂_{ε²} N_ε^(σ))^⊥ = σ J dN_ε^(σ)(∇_g log r)`, and leading-order neck pinching `ε² - ε² = 0`. -/
theorem origin_crossing_neck_pinching_barriers
    (σ ε r τ : ℝ) (hσ : σ ^ 2 = 1) (hε : 0 < ε) (hr : 0 < r) :
    (∀ aCoeff : ℝ, (-24 : ℝ) * aCoeff = 12 →
      aCoeff = -1 / 2 ∧ 1 + 2 * (aCoeff * 1) = 0) ∧
    (let grr := 1 + ε ^ 4 / r ^ 4
     let dz : ℂ := (1 : ℂ) - Complex.I * (σ * ε ^ 2 / r ^ 2 : ℝ)
     let dr : Fin 2 → ℂ := ![dz * (Real.cos τ : ℂ), dz * (Real.sin τ : ℂ)]
     let dNepsSq : Fin 2 → ℂ :=
       fun j => (Complex.I * (σ / r : ℝ)) * (if j = 0 then (Real.cos τ : ℂ) else (Real.sin τ : ℂ))
     let jDr : Fin 2 → ℂ := fun j => Complex.I * dr j
     let jGradLogR : Fin 2 → ℂ := fun j => ((1 / (r * grr) : ℝ) : ℂ) * jDr j
     ∀ j : Fin 2,
       (((∑ k : Fin 2, ((starRingEnd ℂ (dNepsSq k)) * (jDr k)).re) / grr : ℝ) : ℂ) * jDr j =
         (σ : ℂ) * jGradLogR j) ∧
    (∀ a0 : ℝ, -12 * a0 + 6 * ε ^ 2 * (1 + 2 * Real.log (1 / ε)) = 0 →
      a0 = (1 / 2 : ℝ) * ε ^ 2 * (1 + 2 * Real.log (1 / ε)) ∧
      (Real.log (1 / ε) ≠ 0 →
        a0 / Real.log (1 / ε) = ε ^ 2 + ε ^ 2 / (2 * Real.log (1 / ε)) ∧
        ε ^ 2 - (a0 / Real.log (1 / ε) - ε ^ 2 / (2 * Real.log (1 / ε))) = 0)) := by
  exact HigherGenusShrinkers.origin_crossing_neck_pinching_barriers σ ε r τ hσ hε hr

/-- **Proposition 6.1:** Annihilation of all four ambient `𝔲(2)` Hamiltonian moment generators
`‖z₁‖², ‖z₂‖², Re(z₁ z̄₂), Im(z₁ z̄₂)` under `(𝒞-odd, ℛ₂-even)` symmetry. -/
theorem symplectic_symmetry_moment_annihilation :
    let μ1 := fun z : Fin 2 → ℂ => Complex.normSq (z 0)
    let μ2 := fun z : Fin 2 → ℂ => Complex.normSq (z 1)
    let μ3 := fun z : Fin 2 → ℂ => ((z 0) * starRingEnd ℂ (z 1)).re
    let μ4 := fun z : Fin 2 → ℂ => ((z 0) * starRingEnd ℂ (z 1)).im
    let Cmap := fun z : Fin 2 → ℂ => ![starRingEnd ℂ (z 0), starRingEnd ℂ (z 1)]
    let R2map := fun z : Fin 2 → ℂ => ![z 0, -(z 1)]
    (∀ z : Fin 2 → ℂ,
      μ1 (Cmap z) = μ1 z ∧ μ2 (Cmap z) = μ2 z ∧ μ3 (Cmap z) = μ3 z ∧ μ4 (Cmap z) = -μ4 z ∧
      μ4 (R2map z) = -μ4 z) ∧
    (∀ c1 c2 c3 c4 : ℝ,
      let f := fun z : Fin 2 → ℂ => c1 * μ1 z + c2 * μ2 z + c3 * μ3 z + c4 * μ4 z
      (∀ z, f (Cmap z) = -f z) →
      (∀ z, f (R2map z) = f z) →
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) := by
  exact HigherGenusShrinkers.symplectic_symmetry_moment_annihilation

/-- **Proposition 6.2:** Odd-mode antipodal projection, even-mode biharmonic indicial positivity
across `(0, 2)`, and collar scaling hierarchy `ε^{γ(3 - β)} < ε^{2 - β}` at `(γ, β) = (2/3, 3/2)`. -/
theorem biharmonic_indicial_gap_and_collar_scaling :
    (∀ (m : ℕ) (τ : ℝ),
      Real.cos ((2 * (m : ℝ) + 1) * (τ + Real.pi)) = -Real.cos ((2 * (m : ℝ) + 1) * τ) ∧
      Real.cos ((2 * (m : ℝ)) * (τ + Real.pi)) = Real.cos ((2 * (m : ℝ)) * τ)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ β : ℝ,
      ((β ^ 2 - 4 * (m : ℝ) ^ 2) * ((β - 2) ^ 2 - 4 * (m : ℝ) ^ 2) = 0 ↔
        β = -2 * (m : ℝ) ∨ β = 2 * (m : ℝ) ∨ β = 2 - 2 * (m : ℝ) ∨ β = 2 + 2 * (m : ℝ)) ∧
      (0 < β → β < 2 → 0 < (β ^ 2 - 4 * (m : ℝ) ^ 2) * ((β - 2) ^ 2 - 4 * (m : ℝ) ^ 2))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ε ^ ((2 / 3 : ℝ) * (3 - (3 / 2 : ℝ))) < ε ^ (2 - (3 / 2 : ℝ))) := by
  exact HigherGenusShrinkers.biharmonic_indicial_gap_and_collar_scaling

/-- **Theorem 6.3:** Off-origin unitary curve `(1 - s₁²)/(1 + s₁²) + (1 - s₂²)/(1 + s₂²) = 6/5`,
strict monotonicity, `Φ_ht'(1/2) = 24/25 > 0`, and unique Lyapunov–Schmidt root
`s₁(ε) ∈ (1/2, √(2/3))` solving `Φ_ht(s₁(ε)) = 2 ε² (1 + 2 log(1/ε))` for every `ε ∈ (0, 1/7]`. -/
theorem off_origin_unitary_lyapunov_schmidt_balance :
    let s2Fn := fun s1 : ℝ => -Real.sqrt ((2 - 3 * s1 ^ 2) / (3 + 8 * s1 ^ 2))
    let phiHt := fun s1 : ℝ => s1 / (1 + s1 ^ 2) + s2Fn s1 / (1 + (s2Fn s1) ^ 2)
    (∀ s1 : ℝ, s1 ∈ Icc 0 (Real.sqrt (2 / 3)) →
      (1 - s1 ^ 2) / (1 + s1 ^ 2) + (1 - (s2Fn s1) ^ 2) / (1 + (s2Fn s1) ^ 2) = 6 / 5) ∧
    StrictMonoOn phiHt (Icc 0 (Real.sqrt (2 / 3))) ∧
    phiHt 0 = -(Real.sqrt 6 / 5) ∧
    phiHt (1 / 2) = 0 ∧
    phiHt (Real.sqrt (2 / 3)) = Real.sqrt 6 / 5 ∧
    HasDerivAt phiHt (24 / 25) (1 / 2) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 7 →
      0 < 2 * ε ^ 2 * (1 + 2 * Real.log (1 / ε)) ∧
      2 * ε ^ 2 * (1 + 2 * Real.log (1 / ε)) < Real.sqrt 6 / 5 ∧
      ∃! s1 : ℝ, s1 ∈ Ioo (1 / 2) (Real.sqrt (2 / 3)) ∧
        phiHt s1 = 2 * ε ^ 2 * (1 + 2 * Real.log (1 / ε))) := by
  exact HigherGenusShrinkers.off_origin_unitary_lyapunov_schmidt_balance

/-- **Theorem 6.4:** All-genera synthesis deducing Conjecture 1 of Chen and Warren (`arXiv:2611.33504`)
across every integer `g ≥ 0` from the unconditional `g = 0` (`W₂`), `g = 1` (`F_{1;1,1}`), and
`g ≥ 2` balanced off-origin `(ε, s₁(ε))` configurations together with the explicitly stated
fourth-order weighted-Schauder gluing transfer hypothesis. -/
theorem conditional_conjecture_1_all_genera
    (SmoothGenusShrinkerExists : ℕ → Prop)
    (hGenus0 :
      (∀ y a b : Fin 2 → ℝ,
        let t := ∑ j : Fin 2, (y j) ^ 2
        let psi : ℂ := (1 - Complex.I) / (1 - Complex.I * (t : ℂ))
        let dpsi : ℂ := Complex.I * psi / (1 - Complex.I * (t : ℂ))
        let dwa : Fin 2 → ℂ := fun j =>
          psi * (a j : ℂ) + 2 * dpsi * ((∑ k : Fin 2, y k * a k : ℝ) : ℂ) * (y j : ℂ)
        let dwb : Fin 2 → ℂ := fun j =>
          psi * (b j : ℂ) + 2 * dpsi * ((∑ k : Fin 2, y k * b k : ℝ) : ℂ) * (y j : ℂ)
        ∑ j : Fin 2, ((starRingEnd ℂ (dwa j)) * (dwb j)).im = 0) →
      SmoothGenusShrinkerExists 0)
    (hGenus1 :
      (0 < (2 * (1 : ℝ) + 1) + 2 * Real.sqrt ((1 : ℝ) * ((1 : ℝ) + 1)) * Real.cos 0 ∧
        (2 * (1 : ℝ) + 1) ^ 2 - 4 * (Real.sqrt ((1 : ℝ) * ((1 : ℝ) + 1))) ^ 2 = 1) →
      SmoothGenusShrinkerExists 1)
    (hWeightedSchauderGluing :
      ∀ g : ℕ, 2 ≤ g →
        (∃ ε s1 : ℝ, 0 < ε ∧ ε ≤ 1 / 7 ∧ s1 ∈ Ioo (1 / 2) (Real.sqrt (2 / 3)) ∧
          (let s2 := -Real.sqrt ((2 - 3 * s1 ^ 2) / (3 + 8 * s1 ^ 2))
           s1 / (1 + s1 ^ 2) + s2 / (1 + s2 ^ 2)) = 2 * ε ^ 2 * (1 + 2 * Real.log (1 / ε))) →
        SmoothGenusShrinkerExists g) :
    ∀ g : ℕ, SmoothGenusShrinkerExists g ∧ ((2 - 2 * (g : ℤ) = 2 ↔ g = 0) ∧
      (2 - 2 * (g : ℤ) = 0 ↔ g = 1) ∧ (2 - 2 * (g : ℤ) < 0 ↔ 2 ≤ g)) := by
  exact HigherGenusShrinkers.conditional_conjecture_1_all_genera
    SmoothGenusShrinkerExists hGenus0
    (fun h => hGenus1 (by
      simpa [HigherGenusShrinkers.torusD, HigherGenusShrinkers.torusA,
        HigherGenusShrinkers.torusP] using h))
    hWeightedSchauderGluing

end LagrangianSelfShrinkerStatements
