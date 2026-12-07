# Lean 4 Formalization: `lagrangian-self-shrinkers-higher-genus`

Self-contained Lean 4 (`leanprover/lean4:v4.36.0` / Mathlib4) formalization of higher-genus Lagrangian self-shrinker geometry, half-dimensional shrinker criteria and homothetic collapse ODEs, branched conformal shrinkers, dual-chirality special-Lagrangian catenoids, origin neck-pinching barriers, Weinstein cotangent-graph immersions, closed-form hyperkähler Lawlor necks with $\mathcal{C}_{\mathrm{swap}}$ Kähler angle diagonalization and $4 \times 4$ $\mathfrak{u}(2)$ neck-jet Jacobian positivity, the Parametric Banach Implicit Function Theorem, and the $(g - 1)$-sheeted unbranched covering reduction for Conjecture 1 of Chen and Warren (`arXiv:2611.33504`).

- `Statement.lean`: All `20` headline theorems stated purely in Mathlib4 and Lean 4 core types (`19` unconditional + `1` transparent all-genera closed-surface assembly interface).
- `HigherGenusShrinkers/`: `6` modular proof files (`WhitneyAndProducts.lean`, `ToriAndObstructions.lean`, `BranchedShrinkers.lean`, `CatenoidNecksAndBarriers.lean`, `OffOriginGluingAndConjecture1.lean`, `LawlorWeinsteinAndBanachIFT.lean`).
- `Audit.lean`: Mechanical `#statement_constants` (`20`) and `#print axioms` (`43`) verification.

## Build & Audit

```sh
lake build
```
