import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`lagrangian-self-shrinkers-higher-genus`)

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
#statement_constants LagrangianSelfShrinkerStatements.whitney_conformality_lagrangian_and_primitive
#statement_constants LagrangianSelfShrinkerStatements.whitney_shrinker_pde_and_koranyi
#statement_constants LagrangianSelfShrinkerStatements.product_whitney_balance_and_unstable_eigenmodes
#statement_constants LagrangianSelfShrinkerStatements.castro_lerma_torus_shrinker_and_maslov
#statement_constants LagrangianSelfShrinkerStatements.whitney_torus_heisenberg_crossings
#statement_constants LagrangianSelfShrinkerStatements.higher_genus_obstructions
#statement_constants LagrangianSelfShrinkerStatements.conformal_pullback_shrinker_invariance
#statement_constants LagrangianSelfShrinkerStatements.branched_shrinkers_all_genera_and_riemann_hurwitz
#statement_constants LagrangianSelfShrinkerStatements.dual_chirality_special_lagrangian_catenoid
#statement_constants LagrangianSelfShrinkerStatements.generating_function_gluing_and_period_obstruction
#statement_constants LagrangianSelfShrinkerStatements.origin_crossing_neck_pinching_barriers
#statement_constants LagrangianSelfShrinkerStatements.symplectic_symmetry_moment_annihilation
#statement_constants LagrangianSelfShrinkerStatements.biharmonic_indicial_gap_and_collar_scaling
#statement_constants LagrangianSelfShrinkerStatements.off_origin_unitary_lyapunov_schmidt_balance
#statement_constants LagrangianSelfShrinkerStatements.conditional_conjecture_1_all_genera

-- 2. Axiom audit on all 15 headline theorems in `Statement.lean`
#print axioms LagrangianSelfShrinkerStatements.whitney_conformality_lagrangian_and_primitive
#print axioms LagrangianSelfShrinkerStatements.whitney_shrinker_pde_and_koranyi
#print axioms LagrangianSelfShrinkerStatements.product_whitney_balance_and_unstable_eigenmodes
#print axioms LagrangianSelfShrinkerStatements.castro_lerma_torus_shrinker_and_maslov
#print axioms LagrangianSelfShrinkerStatements.whitney_torus_heisenberg_crossings
#print axioms LagrangianSelfShrinkerStatements.higher_genus_obstructions
#print axioms LagrangianSelfShrinkerStatements.conformal_pullback_shrinker_invariance
#print axioms LagrangianSelfShrinkerStatements.branched_shrinkers_all_genera_and_riemann_hurwitz
#print axioms LagrangianSelfShrinkerStatements.dual_chirality_special_lagrangian_catenoid
#print axioms LagrangianSelfShrinkerStatements.generating_function_gluing_and_period_obstruction
#print axioms LagrangianSelfShrinkerStatements.origin_crossing_neck_pinching_barriers
#print axioms LagrangianSelfShrinkerStatements.symplectic_symmetry_moment_annihilation
#print axioms LagrangianSelfShrinkerStatements.biharmonic_indicial_gap_and_collar_scaling
#print axioms LagrangianSelfShrinkerStatements.off_origin_unitary_lyapunov_schmidt_balance
#print axioms LagrangianSelfShrinkerStatements.conditional_conjecture_1_all_genera

-- 3. Axiom audit on all 17 core library theorems & lemmas across the 5 `HigherGenusShrinkers` modules
#print axioms HigherGenusShrinkers.hasDerivAt_whitneyMap_coord
#print axioms HigherGenusShrinkers.whitney_conformality_lagrangian_and_primitive
#print axioms HigherGenusShrinkers.whitney_shrinker_pde_and_koranyi
#print axioms HigherGenusShrinkers.product_whitney_balance_and_unstable_eigenmodes
#print axioms HigherGenusShrinkers.torusD_lower_bound
#print axioms HigherGenusShrinkers.castro_lerma_torus_shrinker_and_maslov
#print axioms HigherGenusShrinkers.whitney_torus_heisenberg_crossings
#print axioms HigherGenusShrinkers.higher_genus_obstructions
#print axioms HigherGenusShrinkers.conformal_pullback_shrinker_invariance
#print axioms HigherGenusShrinkers.branched_shrinkers_all_genera_and_riemann_hurwitz
#print axioms HigherGenusShrinkers.dual_chirality_special_lagrangian_catenoid
#print axioms HigherGenusShrinkers.generating_function_gluing_and_period_obstruction
#print axioms HigherGenusShrinkers.origin_crossing_neck_pinching_barriers
#print axioms HigherGenusShrinkers.symplectic_symmetry_moment_annihilation
#print axioms HigherGenusShrinkers.biharmonic_indicial_gap_and_collar_scaling
#print axioms HigherGenusShrinkers.off_origin_unitary_lyapunov_schmidt_balance
#print axioms HigherGenusShrinkers.conditional_conjecture_1_all_genera
