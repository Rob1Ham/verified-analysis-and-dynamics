import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`radial-heat-bv-lemniscate-norm`)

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
#statement_constants RadialHeatBVStatements.euler_reflection_one_quarter
#statement_constants RadialHeatBVStatements.lemniscate_improper_integral
#statement_constants RadialHeatBVStatements.radial_coarea_layer_cake_identity
#statement_constants RadialHeatBVStatements.radial_improper_ibp_identity
#statement_constants RadialHeatBVStatements.amos_bessel_riccati_and_time_sandwich
#statement_constants RadialHeatBVStatements.funk_hecke_spherical_bessel_ratio_sandwich
#statement_constants RadialHeatBVStatements.funk_hecke_critical_time_exists_unique
#statement_constants RadialHeatBVStatements.olver_saddle_phase_cancellation_and_prefactor
#statement_constants RadialHeatBVStatements.olver_saddle_exponent_amos_bracket_bound
#statement_constants RadialHeatBVStatements.radial_heat_bv_lemniscate_asymptotic
#statement_constants RadialHeatBVStatements.radial_upward_variation_contractivity
#statement_constants RadialHeatBVStatements.signed_radial_bv_max_two_norm_bound

-- 2. Axiom audit on all 12 headline theorems in `Statement.lean`
#print axioms RadialHeatBVStatements.euler_reflection_one_quarter
#print axioms RadialHeatBVStatements.lemniscate_improper_integral
#print axioms RadialHeatBVStatements.radial_coarea_layer_cake_identity
#print axioms RadialHeatBVStatements.radial_improper_ibp_identity
#print axioms RadialHeatBVStatements.amos_bessel_riccati_and_time_sandwich
#print axioms RadialHeatBVStatements.funk_hecke_spherical_bessel_ratio_sandwich
#print axioms RadialHeatBVStatements.funk_hecke_critical_time_exists_unique
#print axioms RadialHeatBVStatements.olver_saddle_phase_cancellation_and_prefactor
#print axioms RadialHeatBVStatements.olver_saddle_exponent_amos_bracket_bound
#print axioms RadialHeatBVStatements.radial_heat_bv_lemniscate_asymptotic
#print axioms RadialHeatBVStatements.radial_upward_variation_contractivity
#print axioms RadialHeatBVStatements.signed_radial_bv_max_two_norm_bound

-- 3. Axiom audit on key internal structural theorems in `RadialHeatBV`
#print axioms RadialHeatBV.volume_real_ball_eq_omega_d
#print axioms RadialHeatBV.inv_sqrt_pi_mul_lemniscate_integral
#print axioms RadialHeatBV.radial_total_variation_improper_eq
#print axioms RadialHeatBV.radial_layer_cake_integral_Ioi
#print axioms RadialHeatBV.funkHecke_three_term_recurrence
#print axioms RadialHeatBV.funkHecke_riccati_strict_neg
#print axioms RadialHeatBV.existsUnique_funkHecke_critical_beta_and_time_sandwich
#print axioms RadialHeatBV.olverPhase_taylor_bound_on_amos_bracket
#print axioms RadialHeatBV.two_term_lemniscate_asymptotic_synthesis
#print axioms RadialHeatBV.radial_bv_integral_max_two_bound
