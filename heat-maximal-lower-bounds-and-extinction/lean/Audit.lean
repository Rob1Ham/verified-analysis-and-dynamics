import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`heat-maximal-lower-bounds-and-extinction`)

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
#statement_constants HeatMaximalStatements.heat_subordinated_to_hl_maximal
#statement_constants HeatMaximalStatements.one_le_heat_maximal_weak_constant
#statement_constants HeatMaximalStatements.heat_maximal_weak_constant_mono
#statement_constants HeatMaximalStatements.heat_maximal_lower_bound_dim_ge_two
#statement_constants HeatMaximalStatements.hl_maximal_lower_bound_dim_ge_two
#statement_constants HeatMaximalStatements.heat_maximal_lower_bound_dim_ge_three
#statement_constants HeatMaximalStatements.hl_maximal_lower_bound_dim_ge_three
#statement_constants HeatMaximalStatements.lin_exterior_heat_root_exists_unique
#statement_constants HeatMaximalStatements.lin_exterior_heat_strict_mono
#statement_constants HeatMaximalStatements.lin_exterior_heat_sub_two_iff
#statement_constants HeatMaximalStatements.lin_exterior_heat_gt_two_of_ge_27
#statement_constants HeatMaximalStatements.lin_exterior_heat_lt_sqrt
#statement_constants HeatMaximalStatements.exterior_above_two_kappa_extinction
#statement_constants HeatMaximalStatements.heat_semigroup_temporal_harnack

-- 2. Axiom audit on all 14 headline theorems in `Statement.lean`
#print axioms HeatMaximalStatements.heat_subordinated_to_hl_maximal
#print axioms HeatMaximalStatements.one_le_heat_maximal_weak_constant
#print axioms HeatMaximalStatements.heat_maximal_weak_constant_mono
#print axioms HeatMaximalStatements.heat_maximal_lower_bound_dim_ge_two
#print axioms HeatMaximalStatements.hl_maximal_lower_bound_dim_ge_two
#print axioms HeatMaximalStatements.heat_maximal_lower_bound_dim_ge_three
#print axioms HeatMaximalStatements.hl_maximal_lower_bound_dim_ge_three
#print axioms HeatMaximalStatements.lin_exterior_heat_root_exists_unique
#print axioms HeatMaximalStatements.lin_exterior_heat_strict_mono
#print axioms HeatMaximalStatements.lin_exterior_heat_sub_two_iff
#print axioms HeatMaximalStatements.lin_exterior_heat_gt_two_of_ge_27
#print axioms HeatMaximalStatements.lin_exterior_heat_lt_sqrt
#print axioms HeatMaximalStatements.exterior_above_two_kappa_extinction
#print axioms HeatMaximalStatements.heat_semigroup_temporal_harnack

-- 3. Axiom audit on key internal structural theorems in `HeatMaximalBounds`
#print axioms HeatMaximalBounds.heatMaximal_le_hlMaximal
#print axioms HeatMaximalBounds.cellLowerBoundQ_le_G_raw
#print axioms HeatMaximalBounds.lacunary_cell_cover_implies_heat_lower_bound
#print axioms HeatMaximalBounds.C_Delta_strictMono
#print axioms HeatMaximalBounds.C_Delta_26_lt_two
#print axioms HeatMaximalBounds.two_lt_C_Delta_27
#print axioms HeatMaximalBounds.jensen_temporal_harnack_pos_part_le
#print axioms HeatMaximalBounds.exterior_heatSemigroup_collar_bound
