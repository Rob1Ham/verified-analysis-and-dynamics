import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`polydisc-sharp-szego-bounds`)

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
#statement_constants PolydiscSharpStatements.bidisc_szego_extension_unique
#statement_constants PolydiscSharpStatements.bidisc_szego_sharp_Lp_bounds
#statement_constants PolydiscSharpStatements.bidisc_szego_orlicz_endpoint
#statement_constants PolydiscSharpStatements.bidisc_szego_endpoint_sharpness
#statement_constants PolydiscSharpStatements.polydisc_schwinger_kernel_identities
#statement_constants PolydiscSharpStatements.polydisc_schwinger_cone_lower_bound
#statement_constants PolydiscSharpStatements.polydisc_corner_density_and_cone_L1
#statement_constants PolydiscSharpStatements.polydisc_szego_Lp_lower_bounds_all_dim
#statement_constants PolydiscSharpStatements.polydisc_strong_and_weak_L1_sharpness
#statement_constants PolydiscSharpStatements.yano_extrapolation_modular_and_luxemburg
#statement_constants PolydiscSharpStatements.polydisc_modulation_and_wojciechowski_M1
#statement_constants PolydiscSharpStatements.polydisc_sharp_upper_and_orlicz_from_multiplier

-- 2. Axiom audit on all 12 headline theorems in `Statement.lean`
#print axioms PolydiscSharpStatements.bidisc_szego_extension_unique
#print axioms PolydiscSharpStatements.bidisc_szego_sharp_Lp_bounds
#print axioms PolydiscSharpStatements.bidisc_szego_orlicz_endpoint
#print axioms PolydiscSharpStatements.bidisc_szego_endpoint_sharpness
#print axioms PolydiscSharpStatements.polydisc_schwinger_kernel_identities
#print axioms PolydiscSharpStatements.polydisc_schwinger_cone_lower_bound
#print axioms PolydiscSharpStatements.polydisc_corner_density_and_cone_L1
#print axioms PolydiscSharpStatements.polydisc_szego_Lp_lower_bounds_all_dim
#print axioms PolydiscSharpStatements.polydisc_strong_and_weak_L1_sharpness
#print axioms PolydiscSharpStatements.yano_extrapolation_modular_and_luxemburg
#print axioms PolydiscSharpStatements.polydisc_modulation_and_wojciechowski_M1
#print axioms PolydiscSharpStatements.polydisc_sharp_upper_and_orlicz_from_multiplier

-- 3. Axiom audit on key internal structural theorems in `PolydiscSharp` and base modules
#print axioms PolydiscSharp.schwinger_integral_eq
#print axioms PolydiscSharp.schwinger_ibp_eq
#print axioms PolydiscSharp.schwinger_cone_lower_bound
#print axioms PolydiscSharp.cornerDensity_monomial_moment
#print axioms PolydiscSharp.cornerDatum_projection_eq_reprKernel
#print axioms PolydiscSharp.cornerProjection_L1_lower
#print axioms PolydiscSharp.polydisc_extension_norm_lower
#print axioms PolydiscSharp.polydisc_strong_L1_psi_sharp
#print axioms PolydiscSharp.cornerProjection_weak_L1_lower
#print axioms PolydiscSharp.polydisc_weak_L1_log_sharp
#print axioms PolydiscSharp.orthogonal_extension_norm_symm
#print axioms PolydiscSharp.polydisc_extension_norm_lower_ge_two
#print axioms PolydiscSharp.bidisc_szego_norm_all_exponents
#print axioms PolydiscSharp.yano_power_ineq
#print axioms PolydiscSharp.yano_extrapolation_finite_measure
#print axioms PolydiscSharp.bidisc_orlicz_endpoint_bounds
#print axioms PolydiscSharp.face_modulation_zero_remainder
#print axioms PolydiscSharp.modShiftOne_isometry_and_conjugation
#print axioms PolydiscSharp.wojciechowski_M1_symbol_bounds
#print axioms PolydiscSharp.polydisc_sharp_bounds_from_wojciechowski
#print axioms CauchyLp.bounded_szego_norm
#print axioms PolydiscBergman.disk_operator_bound
#print axioms PolydiscSurface.published_theorem
