import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`case-176-global-attractor`)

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

-- 1. Statement-level purity check on all 13 headline theorems in `Statement.lean`
#statement_constants Case176Statements.case176_segment_C2
#statement_constants Case176Statements.case94_endpoint_beta2_C2
#statement_constants Case176Statements.case176_unnormalized_gas_iff
#statement_constants Case176Statements.case176_segment_unnormalized
#statement_constants Case176Statements.compact_absorbing_box_case176
#statement_constants Case176Statements.one_step_lipschitz_obstruction_gt_one
#statement_constants Case176Statements.rational_companion_log_jacobian_simplex
#statement_constants Case176Statements.eventual_log_box_lipschitz_contraction_gas
#statement_constants Case176Statements.eventual_log_box_jacobian_contraction_gas
#statement_constants Case176Statements.case176_benchmark_2_6div5_1
#statement_constants Case176Statements.case176_benchmark_1_3div2_1
#statement_constants Case176Statements.case176_benchmark_5_3div2_1
#statement_constants Case176Statements.case176_benchmark_2_2_2

-- 2. Axiom audit on all 13 headline theorems in `Statement.lean`
#print axioms Case176Statements.case176_segment_C2
#print axioms Case176Statements.case94_endpoint_beta2_C2
#print axioms Case176Statements.case176_unnormalized_gas_iff
#print axioms Case176Statements.case176_segment_unnormalized
#print axioms Case176Statements.compact_absorbing_box_case176
#print axioms Case176Statements.one_step_lipschitz_obstruction_gt_one
#print axioms Case176Statements.rational_companion_log_jacobian_simplex
#print axioms Case176Statements.eventual_log_box_lipschitz_contraction_gas
#print axioms Case176Statements.eventual_log_box_jacobian_contraction_gas
#print axioms Case176Statements.case176_benchmark_2_6div5_1
#print axioms Case176Statements.case176_benchmark_1_3div2_1
#print axioms Case176Statements.case176_benchmark_5_3div2_1
#print axioms Case176Statements.case176_benchmark_2_2_2

-- 3. Axiom audit on key internal structural theorems in `Case176GlobalAttractor`
#print axioms Case176GlobalAttractor.journal_theorem_one
#print axioms Case176GlobalAttractor.variant_compact_absorbing_box
#print axioms Case176GlobalAttractor.two_step_upper_poly
#print axioms Case176GlobalAttractor.small_core
#print axioms Case176GlobalAttractor.hardG_nonneg
#print axioms Case176GlobalAttractor.stage_core
#print axioms Case176GlobalAttractor.stages_chain
#print axioms Case176GlobalAttractor.entry_box
#print axioms Case176GlobalAttractor.converges
#print axioms Case176GlobalAttractor.stable
#print axioms Case176GlobalAttractor.convergence_of_tail_box
#print axioms Case176GlobalAttractor.three_step_eq_general
#print axioms Case176GlobalAttractor.stage_chain_sound
#print axioms Case176GlobalAttractor.log_jacobian_grid_sound
#print axioms Case176GlobalAttractor.certified_case176_gas
