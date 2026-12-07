import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`case-67-global-stability`)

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

-- 1. Statement-level purity check on all 12 headline theorems in `Statement.lean`
#statement_constants Case67Statements.case67_orbit_existence_and_absorbing_box
#statement_constants Case67Statements.case67_unnormalized_gas_iff
#statement_constants Case67Statements.case67_gas_A_ge_one
#statement_constants Case67Statements.case67_exact_jury_stability_domain
#statement_constants Case67Statements.case67_jin_li_sun_refutation
#statement_constants Case67Statements.case67_schwarzian_sum_of_squares_and_gas
#statement_constants Case67Statements.case67_three_piece_quadratic_gas
#statement_constants Case67Statements.case67_eventual_log_box_contraction_gas
#statement_constants Case67Statements.case67_benchmark_3div5_thompson_gas
#statement_constants Case67Statements.case66_sage_lyapunov_benchmark_gas
#statement_constants Case67Statements.case66_newton_polytope_obstruction
#statement_constants Case67Statements.case66_and_case67_log_volume_determinants

-- 2. Axiom audit on all 12 headline theorems in `Statement.lean`
#print axioms Case67Statements.case67_orbit_existence_and_absorbing_box
#print axioms Case67Statements.case67_unnormalized_gas_iff
#print axioms Case67Statements.case67_gas_A_ge_one
#print axioms Case67Statements.case67_exact_jury_stability_domain
#print axioms Case67Statements.case67_jin_li_sun_refutation
#print axioms Case67Statements.case67_schwarzian_sum_of_squares_and_gas
#print axioms Case67Statements.case67_three_piece_quadratic_gas
#print axioms Case67Statements.case67_eventual_log_box_contraction_gas
#print axioms Case67Statements.case67_benchmark_3div5_thompson_gas
#print axioms Case67Statements.case66_sage_lyapunov_benchmark_gas
#print axioms Case67Statements.case66_newton_polytope_obstruction
#print axioms Case67Statements.case66_and_case67_log_volume_determinants

-- 3. Axiom audit on key internal structural theorems in `Case67GlobalStability`
#print axioms Case67GlobalStability.existsUnique_case67_orbit
#print axioms Case67GlobalStability.case67_absorbing_box
#print axioms Case67GlobalStability.case67_envelope_gas
#print axioms Case67GlobalStability.case67_charPoly_trichotomy
#print axioms Case67GlobalStability.case67_jury_param_trichotomy
#print axioms Case67GlobalStability.jin_li_sun_2025_thm6_counterexample
#print axioms Case67GlobalStability.jin_li_sun_aux_map_obstruction
#print axioms Case67GlobalStability.case67_schwarzian_identity
#print axioms Case67GlobalStability.case67Phi_no_distinct_two_cycle
#print axioms Case67GlobalStability.case67_schwarzian_gas
#print axioms Case67GlobalStability.case67_threePiece_quadratic_gas
#print axioms Case67GlobalStability.case67_gas_of_one_le_A
#print axioms Case67GlobalStability.iv67EucMVIter_sound
#print axioms Case67GlobalStability.case67_log_jacobian_grid_sound
#print axioms Case67GlobalStability.case67_benchmark_3div5_gas
#print axioms Case67GlobalStability.case66_sage_benchmark_gas
#print axioms Case67GlobalStability.case66_newton_polytope_necessary
#print axioms Case67GlobalStability.case66_log_jacobian_det
#print axioms Case67GlobalStability.case67_log_jacobian_det
