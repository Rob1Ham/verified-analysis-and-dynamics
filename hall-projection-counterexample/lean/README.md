# Lean 4 Formalization (`hall-projection-counterexample`)

Standalone Lake project (`leanprover/lean4:v4.36.0`, Mathlib4 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalizing the counterexample to the high-dimensional Hall projection conjecture for harmonic measure (posed in P. M. Knopf, *Ark. Mat.* **24** (1986), no. 1, 103–118, p. 104).

## Key Entry Points

- `Statement.lean`: All 12 headline theorems stated purely in Mathlib4 types (`hall_projection_counterexample_riccati`, `quantitative_every_dimension_riccati`, `riccati_variational_optimality`, `hall_projection_counterexample`, `hall_projection_conjecture_fails_all_large_dimensions`, `quantitative_every_dimension`, `hitting_probability_all_large_dimensions`, `hall_projection_conjecture_fails`, `quantitative`, `hitting_probability_small`, `normalized_projection_area_eq_one`, `harmonicOnNhd_iff`).
- `Audit.lean`: Mechanical `#statement_constants` purity check and `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only; `0 sorry`, `0` custom `axiom`, `0 native_decide`).
- `RiccatiTree.lean`, `RiccatiPhases.lean`, `RiccatiHitBound.lean`, `RiccatiScales.lean`, `RiccatiOptimality.lean`: Sznitman-style filtration Riccati recursion (`d ≥ 2^96`, `u 0 ≤ 1955/2048` and `u 0 ≤ 152 log(log d) / log d`) and variational optimality (`log d ≥ (3 c_1 / (16 δ)) log(1 / (4 δ))`).
- `BrownianMotion/`: 26 unmodified modules from R. Degenne, D. Ledvinka, E. Marion, and P. Pfaffelhuber (*Formalization of Brownian motion in Lean*, `arXiv:2511.20118`, commit `8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`), under Apache License 2.0 (`BrownianMotion/LICENSE`, `BrownianMotion/SOURCES.tsv`).

## Build & Audit

```sh
lake build
```
