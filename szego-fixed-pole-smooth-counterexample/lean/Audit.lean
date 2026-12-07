import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`szego-fixed-pole-smooth-counterexample`)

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
#statement_constants SzegoFixedPoleStatements.smooth_abs_smoothing_exists
#statement_constants SzegoFixedPoleStatements.smooth_two_torus_domain_geometry
#statement_constants SzegoFixedPoleStatements.planar_projection_and_perturbation_localization
#statement_constants SzegoFixedPoleStatements.invariant_subspace_projection_and_torus_sup
#statement_constants SzegoFixedPoleStatements.holomorphic_disk_mean_value_and_compact_eval_bound
#statement_constants SzegoFixedPoleStatements.reproducing_kernel_perturbation_identity
#statement_constants SzegoFixedPoleStatements.mobius_cusp_and_lens_strip_ray
#statement_constants SzegoFixedPoleStatements.strip_laplace_weight_and_simple_pole
#statement_constants SzegoFixedPoleStatements.fixed_pole_noncancellation_at_ten_neg_twenty
#statement_constants SzegoFixedPoleStatements.fixed_pole_szego_blowup_in_dim_three
#statement_constants SzegoFixedPoleStatements.ball_cavity_szego_uniform_bound
#statement_constants SzegoFixedPoleStatements.circular_domain_mode_summability_and_bound
#statement_constants SzegoFixedPoleStatements.bidisc_topological_boundary_fixed_pole_bound

-- 2. Axiom audit on all 13 headline theorems in `Statement.lean`
#print axioms SzegoFixedPoleStatements.smooth_abs_smoothing_exists
#print axioms SzegoFixedPoleStatements.smooth_two_torus_domain_geometry
#print axioms SzegoFixedPoleStatements.planar_projection_and_perturbation_localization
#print axioms SzegoFixedPoleStatements.invariant_subspace_projection_and_torus_sup
#print axioms SzegoFixedPoleStatements.holomorphic_disk_mean_value_and_compact_eval_bound
#print axioms SzegoFixedPoleStatements.reproducing_kernel_perturbation_identity
#print axioms SzegoFixedPoleStatements.mobius_cusp_and_lens_strip_ray
#print axioms SzegoFixedPoleStatements.strip_laplace_weight_and_simple_pole
#print axioms SzegoFixedPoleStatements.fixed_pole_noncancellation_at_ten_neg_twenty
#print axioms SzegoFixedPoleStatements.fixed_pole_szego_blowup_in_dim_three
#print axioms SzegoFixedPoleStatements.ball_cavity_szego_uniform_bound
#print axioms SzegoFixedPoleStatements.circular_domain_mode_summability_and_bound
#print axioms SzegoFixedPoleStatements.bidisc_topological_boundary_fixed_pole_bound

-- 3. Axiom audit on key internal structural theorems in `SzegoFixedPoleSmooth`
#print axioms SzegoFixedPoleSmooth.smoothAbs_admissible
#print axioms SzegoFixedPoleSmooth.gradSmoothed_ne_zero_of_nonneg
#print axioms SzegoFixedPoleSmooth.isPathConnected_domainD
#print axioms SzegoFixedPoleSmooth.frontier_domainD_and_fderiv_ne_zero
#print axioms SzegoFixedPoleSmooth.planar_projection_eq_lensUnionG
#print axioms SzegoFixedPoleSmooth.holomorphic_disk_l2_mean_value
#print axioms SzegoFixedPoleSmooth.compact_evaluation_sup_bound
#print axioms SzegoFixedPoleSmooth.reproducing_kernel_perturbation
#print axioms SzegoFixedPoleSmooth.fixed_pole_noncancellation_theorem
#print axioms SzegoFixedPoleSmooth.fixed_pole_szego_blowup_synthesis
#print axioms SzegoFixedPoleSmooth.ball_cavity_szego_bound
#print axioms SzegoFixedPoleSmooth.circular_domain_mode_bound
