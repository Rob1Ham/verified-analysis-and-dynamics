import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`hartogs-triangle-szego-parity`)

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
#statement_constants HartogsSzegoParityStatements.hartogs2d_surface_mass_moments_and_orthogonality
#statement_constants HartogsSzegoParityStatements.hartogs2d_rank_one_blowup_and_asymptotic_constants
#statement_constants HartogsSzegoParityStatements.hartogs2d_lorentz_identity_and_critical_orlicz_counterexample
#statement_constants HartogsSzegoParityStatements.hartogs2d_conditional_upper_bounds_and_lorentz_orlicz
#statement_constants HartogsSzegoParityStatements.iterated_hartogs_exponents_and_naive_refutation
#statement_constants HartogsSzegoParityStatements.iterated_hartogs_measures_moments_and_laurent_lattice
#statement_constants HartogsSzegoParityStatements.iterated_hartogs_unconditional_blowup_and_critical_orlicz
#statement_constants HartogsSzegoParityStatements.iterated_hartogs_conditional_upper_bounds
#statement_constants HartogsSzegoParityStatements.fat_hartogs_parity_alternation
#statement_constants HartogsSzegoParityStatements.fat_hartogs_measures_and_laurent_lattice
#statement_constants HartogsSzegoParityStatements.fat_hartogs_unconditional_blowup_and_critical_orlicz
#statement_constants HartogsSzegoParityStatements.fat_hartogs_conditional_upper_bounds
#statement_constants HartogsSzegoParityStatements.self_adjoint_duality_and_two_sided_marcinkiewicz
#statement_constants HartogsSzegoParityStatements.orlicz_to_lorentz_rearrangement_embedding

-- 2. Axiom audit on all 14 headline theorems in `Statement.lean`
#print axioms HartogsSzegoParityStatements.hartogs2d_surface_mass_moments_and_orthogonality
#print axioms HartogsSzegoParityStatements.hartogs2d_rank_one_blowup_and_asymptotic_constants
#print axioms HartogsSzegoParityStatements.hartogs2d_lorentz_identity_and_critical_orlicz_counterexample
#print axioms HartogsSzegoParityStatements.hartogs2d_conditional_upper_bounds_and_lorentz_orlicz
#print axioms HartogsSzegoParityStatements.iterated_hartogs_exponents_and_naive_refutation
#print axioms HartogsSzegoParityStatements.iterated_hartogs_measures_moments_and_laurent_lattice
#print axioms HartogsSzegoParityStatements.iterated_hartogs_unconditional_blowup_and_critical_orlicz
#print axioms HartogsSzegoParityStatements.iterated_hartogs_conditional_upper_bounds
#print axioms HartogsSzegoParityStatements.fat_hartogs_parity_alternation
#print axioms HartogsSzegoParityStatements.fat_hartogs_measures_and_laurent_lattice
#print axioms HartogsSzegoParityStatements.fat_hartogs_unconditional_blowup_and_critical_orlicz
#print axioms HartogsSzegoParityStatements.fat_hartogs_conditional_upper_bounds
#print axioms HartogsSzegoParityStatements.self_adjoint_duality_and_two_sided_marcinkiewicz
#print axioms HartogsSzegoParityStatements.orlicz_to_lorentz_rearrangement_embedding

-- 3. Axiom audit on key internal structural theorems in `HartogsSzegoParity`
#print axioms HartogsSzegoParity.selfAdjoint_marcinkiewicz_two_sided_upper
#print axioms HartogsSzegoParity.lorentz_duality_bound_of_weakType
#print axioms HartogsSzegoParity.orlicz_to_lorentz_integral_bound
#print axioms HartogsSzegoParity.general_radial_orlicz_counterexample
#print axioms HartogsSzegoParity.rankOneP0_exact_norm_and_outside_blowup
#print axioms HartogsSzegoParity.hartogs2d_orlicz_counterexample_fV
#print axioms HartogsSzegoParity.iteratedHartogs_laurent_lattice_and_orthogonality
#print axioms HartogsSzegoParity.iteratedRankOnePMin_unconditional_endpoints
#print axioms HartogsSzegoParity.fatHartogs_parity_alternation
#print axioms HartogsSzegoParity.fatRankOnePMin_unconditional_endpoints
