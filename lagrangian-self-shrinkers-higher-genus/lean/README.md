# Lean 4 Formalization: `lagrangian-self-shrinkers-higher-genus`

Self-contained Lean 4 (`leanprover/lean4:v4.36.0` / Mathlib4) formalization of higher-genus Lagrangian self-shrinker geometry, chartwise fourth-order smooth manifold shrinker calculus (`J∇_g div_g(JH) = -c F^⊥`), concrete closed smooth oriented Schottky-double surfaces `M_g ⊂ ℝ³` for every integer genus `g ≥ 0` (`g + 1` disjoint embedded planar boundary circles), unconditional `g = 0` (`W₂` on `S²`, `c = 16`) and `g = 1` (`W₁ × W₁` on `T²`, `c = 6`) closed-manifold shrinker theorems, unconditional `(g - 1)`-sheeted smooth unbranched covering pullbacks `π_{g-1} : M_g → M₂` (`g ≥ 2`), half-dimensional shrinker criteria and homothetic collapse ODEs, branched conformal shrinkers, dual-chirality special-Lagrangian catenoids, origin neck-pinching barriers, Weinstein cotangent-graph immersions, closed-form hyperkähler Lawlor necks with `𝒞_swap` Kähler angle diagonalization and `4 × 4` `𝔲(2)` neck-jet Jacobian positivity, arclength 2D Gårding divergence calculus, full-spectrum non-antipodal biharmonic indicial bounds at `β = 3/2`, Banach-space Neumann-series spliced parametrix isomorphisms, and the Parametric Banach Implicit Function Theorem for Conjecture 1 of Chen and Warren (`arXiv:2611.33504`).

- `Statement.lean`: All `21` headline theorems stated purely in Mathlib4 and Lean 4 core types (`20` unconditional + `1` concrete closed smooth oriented 2-manifold synthesis across all `g ≥ 0` isolating only the single `g = 2` global weighted-Schauder realization on `M₂ ⊂ ℝ³`).
- `HigherGenusShrinkers/`: `11` modular proof files (`WhitneyAndProducts.lean`, `ToriAndObstructions.lean`, `BranchedShrinkers.lean`, `CatenoidNecksAndBarriers.lean`, `OffOriginGluingAndConjecture1.lean`, `LawlorWeinsteinAndBanachIFT.lean`, `ManifoldShrinkerCalculus.lean`, `RegularSurfaceManifolds.lean`, `WhitneyManifoldShrinkers.lean`, `ClosedGenusSurfacesAndCovers.lean`, `GenusTwoPDEAndMoserWeinstein.lean`).
- `Audit.lean`: Mechanical `#statement_constants` (`21`) and `#print axioms` (`62`) verification.

## Build & Audit

```sh
lake build
```
