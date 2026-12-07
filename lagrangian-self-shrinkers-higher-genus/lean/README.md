# Lean 4 Formalization: `lagrangian-self-shrinkers-higher-genus`

Self-contained Lean 4 (`leanprover/lean4:v4.36.0` / Mathlib4) formalization of higher-genus Lagrangian self-shrinker geometry, branched conformal shrinkers, dual-chirality special-Lagrangian catenoid necks, origin neck-pinching barriers, and the off-origin unitary plumbing reduction for Conjecture 1 of Chen and Warren (`arXiv:2611.33504`).

- `Statement.lean`: All 15 headline theorems stated purely in Mathlib4 and Lean 4 core types.
- `HigherGenusShrinkers/`: Modular proof files (`WhitneyAndProducts.lean`, `ToriAndObstructions.lean`, `BranchedShrinkers.lean`, `CatenoidNecksAndBarriers.lean`, `OffOriginGluingAndConjecture1.lean`).
- `Audit.lean`: Mechanical `#statement_constants` and `#print axioms` verification.

## Build & Audit

```sh
lake build
```
