import Statement
import HallConjecture
import StandardTime
open Lean Elab Command

/-!
# Mechanical Audit (`hall-projection-counterexample`)

1. `#statement_constants T` verifies that the *statement* (type) of `T` uses exclusively constants
   declared in `Mathlib`, `Batteries`, or the Lean 4 core (`Init`, `Std`, `Lean`).
2. `#print axioms T` lists the foundational axioms on which the *proof* of `T` depends.
   Every theorem must depend only on `[propext, Classical.choice, Quot.sound]` (with zero `sorryAx`
   and zero custom axioms).
3. An `example` checks that the dimension/regime parameter `HallGrid.ExtraDimensions` has no global
   instance.
-/

/-- Fail unless every constant in the statement of the named theorem is declared in Mathlib,
Batteries or the Lean core (`Init`, `Std`, `Lean`). -/
elab "#statement_constants " id:ident : command => do
  let env ← getEnv
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some info := env.find? name | throwError "unknown declaration {name}"
  let consts := info.type.getUsedConstants
  let allowed : List Name := [`Mathlib, `Batteries, `Init, `Std, `Lean]
  let mut foreign : Array (Name × Name) := #[]
  let mut roots : Array Name := #[]
  for c in consts do
    match env.getModuleIdxFor? c with
    | some idx =>
      let module := env.header.moduleNames[idx.toNat]!
      let root := module.getRoot
      unless roots.contains root do roots := roots.push root
      unless allowed.contains root do foreign := foreign.push (c, module)
    | none => foreign := foreign.push (c, `Audit)
  unless foreign.isEmpty do
    throwError "the statement of '{name}' uses constants from outside Mathlib: {foreign}"
  logInfo m!"statement of '{name}': {consts.size} constants, all declared in {roots.toList}"

-- The parameter `HallGrid.ExtraDimensions` has no global instance: instance search fails.
-- Hence every theorem stated with `[HallGrid.ExtraDimensions]` is proved for all its values.
example : True := by
  fail_if_success (have : HallGrid.ExtraDimensions := inferInstance)
  trivial

-- 1. Statement-level purity check on all 12 headline theorems in `Statement.lean`
#statement_constants HallProjectionConjecture.hall_projection_counterexample_riccati
#statement_constants HallProjectionConjecture.quantitative_every_dimension_riccati
#statement_constants HallProjectionConjecture.riccati_variational_optimality
#statement_constants HallProjectionConjecture.hall_projection_counterexample
#statement_constants HallProjectionConjecture.hall_projection_conjecture_fails_all_large_dimensions
#statement_constants HallProjectionConjecture.quantitative_every_dimension
#statement_constants HallProjectionConjecture.hitting_probability_all_large_dimensions
#statement_constants HallProjectionConjecture.hall_projection_conjecture_fails
#statement_constants HallProjectionConjecture.quantitative
#statement_constants HallProjectionConjecture.hitting_probability_small
#statement_constants HallProjectionConjecture.normalized_projection_area_eq_one
#statement_constants HallProjectionConjecture.harmonicOnNhd_iff

-- 2. Axiom audit on all 12 headline theorems in `Statement.lean`
#print axioms HallProjectionConjecture.hall_projection_counterexample_riccati
#print axioms HallProjectionConjecture.quantitative_every_dimension_riccati
#print axioms HallProjectionConjecture.riccati_variational_optimality
#print axioms HallProjectionConjecture.hall_projection_counterexample
#print axioms HallProjectionConjecture.hall_projection_conjecture_fails_all_large_dimensions
#print axioms HallProjectionConjecture.quantitative_every_dimension
#print axioms HallProjectionConjecture.hitting_probability_all_large_dimensions
#print axioms HallProjectionConjecture.hall_projection_conjecture_fails
#print axioms HallProjectionConjecture.quantitative
#print axioms HallProjectionConjecture.hitting_probability_small
#print axioms HallProjectionConjecture.normalized_projection_area_eq_one
#print axioms HallProjectionConjecture.harmonicOnNhd_iff

-- 3. Axiom audit on key internal Riccati, probability, PDE, and geometry declarations
#print axioms HallTree.riccati_survival_bound
#print axioms HallTree.monotone_bernoulli_comparison
#print axioms HallTree.ordered_open_riccati
#print axioms HallTree.riccati_tree_phases
#print axioms HallTree.hit_inclusion_riccati
#print axioms HallTree.physical_hit_bound_riccati
#print axioms HallBrownian.killed_ball_hit_riccati
#print axioms HallScales.exists_depth_riccati
#print axioms HallScales.riccati_bound_le_1955_div_2048
#print axioms HallScales.riccati_log_log_bound
#print axioms HallScales.riccati_variational_optimality
#print axioms HallGrid.dimension_def
#print axioms HallGrid.dimension_def_riccati
#print axioms HallGrid.base_le_dimension
#print axioms HallGrid.one_lt_dimension
#print axioms HallGrid.dimension_ge_depth
#print axioms HallScales.base_radial_scale
#print axioms HallScales.radial_scale
#print axioms HallTree.physical_hit_bound
#print axioms HallScales.log_bound_below_next
#print axioms HallScales.exists_depth
#print axioms HallScales.rate_constant
#print axioms HallScales.old_constant
#print axioms HallBrownian.killed_ball_hit
#print axioms ProbabilityTheory.isBrownianReal_brownian
#print axioms HallGrid.constructed_full_projection
#print axioms HallGrid.obstacle_isCompact
#print axioms HallGrid.punctured_ball_pathConnected
#print axioms HallGrid.original_barrier_hypothesis
#print axioms HallBrownian.wiener_coordinates
#print axioms HallBrownian.standard_coordinates
#print axioms HallBrownian.standard_hit_probability
#print axioms HallBrownian.wiener_landing_probability
#print axioms HallBrownian.wiener_small_full_projection
#print axioms HallBrownian.wiener_log_bound
#print axioms HallBrownian.dirichlet_value
#print axioms HallBrownian.grid_solution_exists
#print axioms HallBrownian.grid_unique
#print axioms HallBrownian.harmonicMeasure_solution
#print axioms HallBrownian.harmonicMeasure_unique
#print axioms HallCaps.tree_survival_bound
#print axioms HallCaps.accessible_fraction
