import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`nonconvergent-bounded-orbits-94-176`)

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

-- 1. Statement-level purity check on all 15 headline theorems in `Statement.lean`
#statement_constants uniform_eventual_absorbing_bounds
#statement_constants shared_unit_circle_spectrum
#statement_constants herman_circle_lift_aperiodic
#statement_constants equilibrium_and_boundary_case_94
#statement_constants linearization_and_spectrum_case_94
#statement_constants transversality_case_94
#statement_constants taylor_and_lyapunov_case_94
#statement_constants neimark_sacker_hypotheses_case_94
#statement_constants conjecture_5_94_2_conditional
#statement_constants equilibrium_and_boundary_case_176
#statement_constants linearization_and_spectrum_case_176
#statement_constants transversality_case_176
#statement_constants taylor_and_lyapunov_case_176
#statement_constants neimark_sacker_hypotheses_case_176
#statement_constants conjecture_5_176_2_conditional

-- 2. Axiom audit on all 15 headline theorems in `Statement.lean`
#print axioms uniform_eventual_absorbing_bounds
#print axioms shared_unit_circle_spectrum
#print axioms herman_circle_lift_aperiodic
#print axioms equilibrium_and_boundary_case_94
#print axioms linearization_and_spectrum_case_94
#print axioms transversality_case_94
#print axioms taylor_and_lyapunov_case_94
#print axioms neimark_sacker_hypotheses_case_94
#print axioms conjecture_5_94_2_conditional
#print axioms equilibrium_and_boundary_case_176
#print axioms linearization_and_spectrum_case_176
#print axioms transversality_case_176
#print axioms taylor_and_lyapunov_case_176
#print axioms neimark_sacker_hypotheses_case_176
#print axioms conjecture_5_176_2_conditional

-- 3. Axiom audit on key internal structural theorems in `NonconvergentOrbits`
#print axioms NonconvergentOrbits.Case94.transversality_factor
#print axioms NonconvergentOrbits.Case94.lyapunov_bracket
#print axioms NonconvergentOrbits.Case176.transversality_factor
#print axioms NonconvergentOrbits.Case176.lyapunov_bracket
#print axioms NonconvergentOrbits.Deduction.not_countable_irrational_preimage_Ioo
#print axioms NonconvergentOrbits.Deduction.orbit_on_aperiodic_invariant_compact
#print axioms NonconvergentOrbits.Deduction.uncountable_nonconvergent_parameters
