import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`case-99-subcritical-equilibrium`)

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

-- 1. Statement-level purity check on all 14 headline theorems in `Statement.lean`
#statement_constants Case99SubcriticalStatements.case99_exists_unique_positive_orbit
#statement_constants Case99SubcriticalStatements.case99_unnormalized_gas_iff
#statement_constants Case99SubcriticalStatements.subcritical_persistence_and_boundedness
#statement_constants Case99SubcriticalStatements.case99_non_projectivity_obstruction
#statement_constants Case99SubcriticalStatements.case99_log_jacobian_simplex_and_volume
#statement_constants Case99SubcriticalStatements.case99_equilibrium_linearization_and_jury
#statement_constants Case99SubcriticalStatements.case99_orbit_independent_asymptotic_bounds
#statement_constants Case99SubcriticalStatements.case99_spurious_mm_saddle_characterization
#statement_constants Case99SubcriticalStatements.case99_algebraic_gas_normalized
#statement_constants Case99SubcriticalStatements.case99_algebraic_gas_unnormalized
#statement_constants Case99SubcriticalStatements.eventual_log_box_jacobian_contraction_gas
#statement_constants Case99SubcriticalStatements.case99_saddle_boundary_1div4_1div2_gas
#statement_constants Case99SubcriticalStatements.case99_beyond_saddle_2div5_3div4_gas
#statement_constants Case99SubcriticalStatements.case99_super_threshold_1div2_5div2_basin

-- 2. Axiom audit on all 14 headline theorems in `Statement.lean`
#print axioms Case99SubcriticalStatements.case99_exists_unique_positive_orbit
#print axioms Case99SubcriticalStatements.case99_unnormalized_gas_iff
#print axioms Case99SubcriticalStatements.subcritical_persistence_and_boundedness
#print axioms Case99SubcriticalStatements.case99_non_projectivity_obstruction
#print axioms Case99SubcriticalStatements.case99_log_jacobian_simplex_and_volume
#print axioms Case99SubcriticalStatements.case99_equilibrium_linearization_and_jury
#print axioms Case99SubcriticalStatements.case99_orbit_independent_asymptotic_bounds
#print axioms Case99SubcriticalStatements.case99_spurious_mm_saddle_characterization
#print axioms Case99SubcriticalStatements.case99_algebraic_gas_normalized
#print axioms Case99SubcriticalStatements.case99_algebraic_gas_unnormalized
#print axioms Case99SubcriticalStatements.eventual_log_box_jacobian_contraction_gas
#print axioms Case99SubcriticalStatements.case99_saddle_boundary_1div4_1div2_gas
#print axioms Case99SubcriticalStatements.case99_beyond_saddle_2div5_3div4_gas
#print axioms Case99SubcriticalStatements.case99_super_threshold_1div2_5div2_basin

-- 3. Axiom audit on key internal structural theorems in `Case99Subcritical`
#print axioms Case99Subcritical.exists_unique_positive_orig_orbit
#print axioms Case99Subcritical.bounded_and_persists
#print axioms Case99Subcritical.case99_non_projectivity
#print axioms Case99Subcritical.case99_log_jacobian_identities
#print axioms Case99Subcritical.case99_equilibrium_linearization
#print axioms Case99Subcritical.case99_charpoly_trichotomy
#print axioms Case99Subcritical.case99_jury_threshold_and_curve
#print axioms Case99Subcritical.eventual_adjacent_sum_ge
#print axioms Case99Subcritical.eventual_lower_bound_mExact
#print axioms Case99Subcritical.eventual_upper_bound_direct
#print axioms Case99Subcritical.spurious_mm_saddle_iff
#print axioms Case99Subcritical.algebraic_gas_of_mExact_gt_g
#print axioms Case99Subcritical.local_log_ball_jacobian_basin
#print axioms Case99Subcritical.box_tighten_chain_sound
#print axioms Case99Subcritical.log_jacobian_grid_sound
#print axioms Case99Subcritical.certified_case99_global_gas
