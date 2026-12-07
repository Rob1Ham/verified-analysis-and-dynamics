import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`dimension-free-riesz-hessian-bounds`)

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
#statement_constants RieszHessianStatements.real_tikhonov_riesz_weak_one_one_le_two
#statement_constants RieszHessianStatements.bochner_hessian_grad_real_weak_one_one_le_two
#statement_constants RieszHessianStatements.u1_phase_integral_eight_over_pi_identities
#statement_constants RieszHessianStatements.universal_complex_eight_over_pi_weak_bound
#statement_constants RieszHessianStatements.bochner_hessian_grad_complex_eight_over_pi
#statement_constants RieszHessianStatements.mean_sensitive_probability_weak_one_one
#statement_constants RieszHessianStatements.constant_drift_hessian_flatness_and_isometry_symbol
#statement_constants RieszHessianStatements.constant_drift_order2_real_and_complex_weak_bounds
#statement_constants RieszHessianStatements.drift_bellman_pointwise_and_sqrt_two_lt_inv_log_two
#statement_constants RieszHessianStatements.drift_bellman_integral_real_and_complex_upper_bound
#statement_constants RieszHessianStatements.hardy_minus_id_and_drift_hessian_weak_upper_bound_inv_log_two
#statement_constants RieszHessianStatements.hardy_minus_id_and_drift_hessian_weak_lower_bound_inv_log_two
#statement_constants RieszHessianStatements.dunkl_schrodinger_real_and_complex_halving
#statement_constants RieszHessianStatements.poincare_spherical_mehler_and_ou_chaos_bridge
#statement_constants RieszHessianStatements.subordinated_poisson_variation_and_weak_one_one

-- 2. Axiom audit on all 15 headline theorems in `Statement.lean`
#print axioms RieszHessianStatements.real_tikhonov_riesz_weak_one_one_le_two
#print axioms RieszHessianStatements.bochner_hessian_grad_real_weak_one_one_le_two
#print axioms RieszHessianStatements.u1_phase_integral_eight_over_pi_identities
#print axioms RieszHessianStatements.universal_complex_eight_over_pi_weak_bound
#print axioms RieszHessianStatements.bochner_hessian_grad_complex_eight_over_pi
#print axioms RieszHessianStatements.mean_sensitive_probability_weak_one_one
#print axioms RieszHessianStatements.constant_drift_hessian_flatness_and_isometry_symbol
#print axioms RieszHessianStatements.constant_drift_order2_real_and_complex_weak_bounds
#print axioms RieszHessianStatements.drift_bellman_pointwise_and_sqrt_two_lt_inv_log_two
#print axioms RieszHessianStatements.drift_bellman_integral_real_and_complex_upper_bound
#print axioms RieszHessianStatements.hardy_minus_id_and_drift_hessian_weak_upper_bound_inv_log_two
#print axioms RieszHessianStatements.hardy_minus_id_and_drift_hessian_weak_lower_bound_inv_log_two
#print axioms RieszHessianStatements.dunkl_schrodinger_real_and_complex_halving
#print axioms RieszHessianStatements.poincare_spherical_mehler_and_ou_chaos_bridge
#print axioms RieszHessianStatements.subordinated_poisson_variation_and_weak_one_one

-- 3. Axiom audit on key internal structural theorems in `RieszHessianBounds`
#print axioms RieszHessianBounds.signed_partial_balayage_weakOneOne_le_two
#print axioms RieszHessianBounds.complex_eight_over_pi_upgrade
#print axioms RieszHessianBounds.constant_drift_order2_hessian_weakOneOne_le_two
#print axioms RieszHessianBounds.driftBellmanPsi_pointwise_ineq
#print axioms RieszHessianBounds.drift_hessian_nonzero_complex_weak_one_one_le_inv_log_two
#print axioms RieszHessianBounds.one_div_log_two_le_drift_hessian_nonzero_real_and_complex_weak_const
#print axioms RieszHessianBounds.dunkl_schrodinger_real_hasWeakOneOneBound
#print axioms RieszHessianBounds.subordinated_poisson_variation_bounds
#print axioms RieszHessianBounds.subordinated_poisson_maximal_weak_one_one
