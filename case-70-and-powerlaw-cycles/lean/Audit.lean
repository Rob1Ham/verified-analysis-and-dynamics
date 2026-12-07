import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`case-70-and-powerlaw-cycles`)

1. `#statement_constants T` verifies that the *statement* (type) of `T` uses exclusively constants
   declared in `Mathlib`, `Batteries`, or the Lean 4 core (`Init`, `Std`, `Lean`).
2. `#print axioms T` lists the foundational axioms on which the *proof* of `T` depends.
   Every theorem must depend only on `[propext, Classical.choice, Quot.sound]` (with zero `sorryAx`
   and zero custom axioms).
-/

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

-- 1. Statement-level purity check on all 25 headline theorems in `Statement.lean`
#statement_constants Case70AndPowerLawStatements.case70_positive_solution_exists
#statement_constants Case70AndPowerLawStatements.solution_exists
#statement_constants Case70AndPowerLawStatements.conjecture_5_70_1
#statement_constants Case70AndPowerLawStatements.conjecture_5_70_1_limits
#statement_constants Case70AndPowerLawStatements.conjecture_5_70_1_monotone
#statement_constants Case70AndPowerLawStatements.critical_limit_structure
#statement_constants Case70AndPowerLawStatements.critical_limit_enclosure
#statement_constants Case70AndPowerLawStatements.critical_constant_start
#statement_constants Case70AndPowerLawStatements.critical_periodic_solutions
#statement_constants Case70AndPowerLawStatements.critical_six_cycle_family
#statement_constants Case70AndPowerLawStatements.case70_equilibrium_and_log_volume_contraction
#statement_constants Case70AndPowerLawStatements.case70_compound_matrix_nonneg_and_primitive
#statement_constants Case70AndPowerLawStatements.case70_compound_equilibrium_threshold
#statement_constants Case70AndPowerLawStatements.case70_certified_local_thompson_basin
#statement_constants Case70AndPowerLawStatements.case70_one_step_corner_excursion
#statement_constants Case70AndPowerLawStatements.case70_general_m_corner_excursion
#statement_constants Case70AndPowerLawStatements.tropical_somos4_exists_unique
#statement_constants Case70AndPowerLawStatements.tropical_somos4_strict_periodic_quadratic
#statement_constants Case70AndPowerLawStatements.tropical_somos4_cluster_seed_quadratic
#statement_constants Case70AndPowerLawStatements.powerlaw_positive_solution_exists
#statement_constants Case70AndPowerLawStatements.powerlaw_prime_two_cycle_bijection
#statement_constants Case70AndPowerLawStatements.powerlaw_branch_derivative_and_descartes
#statement_constants Case70AndPowerLawStatements.powerlaw_unique_fold_and_unimodality
#statement_constants Case70AndPowerLawStatements.powerlaw_five_regime_count
#statement_constants Case70AndPowerLawStatements.powerlaw_two_step_stability_and_instability

-- 2. Axiom audit on all 25 headline theorems in `Statement.lean`
#print axioms Case70AndPowerLawStatements.case70_positive_solution_exists
#print axioms Case70AndPowerLawStatements.solution_exists
#print axioms Case70AndPowerLawStatements.conjecture_5_70_1
#print axioms Case70AndPowerLawStatements.conjecture_5_70_1_limits
#print axioms Case70AndPowerLawStatements.conjecture_5_70_1_monotone
#print axioms Case70AndPowerLawStatements.critical_limit_structure
#print axioms Case70AndPowerLawStatements.critical_limit_enclosure
#print axioms Case70AndPowerLawStatements.critical_constant_start
#print axioms Case70AndPowerLawStatements.critical_periodic_solutions
#print axioms Case70AndPowerLawStatements.critical_six_cycle_family
#print axioms Case70AndPowerLawStatements.case70_equilibrium_and_log_volume_contraction
#print axioms Case70AndPowerLawStatements.case70_compound_matrix_nonneg_and_primitive
#print axioms Case70AndPowerLawStatements.case70_compound_equilibrium_threshold
#print axioms Case70AndPowerLawStatements.case70_certified_local_thompson_basin
#print axioms Case70AndPowerLawStatements.case70_one_step_corner_excursion
#print axioms Case70AndPowerLawStatements.case70_general_m_corner_excursion
#print axioms Case70AndPowerLawStatements.tropical_somos4_exists_unique
#print axioms Case70AndPowerLawStatements.tropical_somos4_strict_periodic_quadratic
#print axioms Case70AndPowerLawStatements.tropical_somos4_cluster_seed_quadratic
#print axioms Case70AndPowerLawStatements.powerlaw_positive_solution_exists
#print axioms Case70AndPowerLawStatements.powerlaw_prime_two_cycle_bijection
#print axioms Case70AndPowerLawStatements.powerlaw_branch_derivative_and_descartes
#print axioms Case70AndPowerLawStatements.powerlaw_unique_fold_and_unimodality
#print axioms Case70AndPowerLawStatements.powerlaw_five_regime_count
#print axioms Case70AndPowerLawStatements.powerlaw_two_step_stability_and_instability

-- 3. Axiom audit on key internal structural theorems in `Case70PowerLaw`
#print axioms CriticalSix.critical_orbit
#print axioms CriticalSix.limit_between
#print axioms Orbit222.values
#print axioms Orbit222.enclosures
#print axioms Supercritical70.case70LogJac_det
#print axioms Supercritical70.case70Compound2_equilibrium_threshold
#print axioms Supercritical70.singleBox70_cert_20_1
#print axioms Supercritical70.certified_thompson_basin_20_1
#print axioms Supercritical70.general_m_excursion_obstruction
#print axioms TropicalSomos4.Pi8_sub_one_pow_three
#print axioms TropicalSomos4.strictSeq_pattern_period_eight
#print axioms PowerLaw26.hasDerivAt_branchF
#print axioms PowerLaw26.descartes_transform_Q
#print axioms PowerLaw26.five_regime_classification
#print axioms PowerLaw26.branch_multiplier_classification
#print axioms PowerLaw26.nonlinear_instability_all_prime_cycles
