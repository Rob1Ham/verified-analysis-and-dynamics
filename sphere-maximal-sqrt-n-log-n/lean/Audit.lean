import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`sphere-maximal-sqrt-n-log-n`)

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
#statement_constants SphericalMaximalStatements.pure_spherical_heat_kernel_properties
#statement_constants SphericalMaximalStatements.spherical_pointwise_cap_to_heat_and_vitali
#statement_constants SphericalMaximalStatements.abel_schur_mellin_and_supersolution_bounds
#statement_constants SphericalMaximalStatements.heat_to_cap_weak_one_one_transfer
#statement_constants SphericalMaximalStatements.spherical_heat_and_cap_maximal_of_stage2
#statement_constants SphericalMaximalStatements.zonal_spherical_cap_and_heat_weak_le_four
#statement_constants SphericalMaximalStatements.ambient_sphere_surface_and_polar_factorization
#statement_constants SphericalMaximalStatements.orthogonal_graph_metric_and_laplace_beltrami
#statement_constants SphericalMaximalStatements.euclidean_to_spherical_weakL1_and_Lp_transfer
#statement_constants SphericalMaximalStatements.euclidean_to_spherical_heat_weakL1_transfer
#statement_constants SphericalMaximalStatements.shifted_bernstein_and_antipodal_cap_Lp_witness
#statement_constants SphericalMaximalStatements.spherical_Lp_norm_dichotomy
#statement_constants SphericalMaximalStatements.real_and_hopf_projective_maximal_bounds
#statement_constants SphericalMaximalStatements.erlang_maximal_and_windowed_gaussian_bounds

-- 2. Axiom audit on all 14 headline theorems in `Statement.lean`
#print axioms SphericalMaximalStatements.pure_spherical_heat_kernel_properties
#print axioms SphericalMaximalStatements.spherical_pointwise_cap_to_heat_and_vitali
#print axioms SphericalMaximalStatements.abel_schur_mellin_and_supersolution_bounds
#print axioms SphericalMaximalStatements.heat_to_cap_weak_one_one_transfer
#print axioms SphericalMaximalStatements.spherical_heat_and_cap_maximal_of_stage2
#print axioms SphericalMaximalStatements.zonal_spherical_cap_and_heat_weak_le_four
#print axioms SphericalMaximalStatements.ambient_sphere_surface_and_polar_factorization
#print axioms SphericalMaximalStatements.orthogonal_graph_metric_and_laplace_beltrami
#print axioms SphericalMaximalStatements.euclidean_to_spherical_weakL1_and_Lp_transfer
#print axioms SphericalMaximalStatements.euclidean_to_spherical_heat_weakL1_transfer
#print axioms SphericalMaximalStatements.shifted_bernstein_and_antipodal_cap_Lp_witness
#print axioms SphericalMaximalStatements.spherical_Lp_norm_dichotomy
#print axioms SphericalMaximalStatements.real_and_hopf_projective_maximal_bounds
#print axioms SphericalMaximalStatements.erlang_maximal_and_windowed_gaussian_bounds

-- 3. Axiom audit on key internal structural theorems across companion modules
#print axioms SphericalMaximal.density_eq_pureHeatKernel
#print axioms SphericalMaximal.global_heat_supersolution_pde
#print axioms SphericalMaximal.spherical_pointwise_comparison
#print axioms SphericalMaximal.sphericalCapMaximalImproved_of_stage2
#print axioms ZonalMaximal.zonal_chordalMaximal_weak_le_four
#print axioms PolarAmbientSphere.polar_llogl_weak_factorization_direct
#print axioms TangentPlaneTransfer.intrinsicLaplaceBeltrami_eq_formula
#print axioms TangentPlaneTransfer.c_d_le_spherical_weak_norm
#print axioms SphericalLpDichotomy.ballPoisson_subordinated_to_heat
#print axioms SphericalLpDichotomy.spherical_Lp_unconditional_lower_bounds
#print axioms ProjectiveSpacesAndErlang.realProjective_sqrt_n_log_n_of_stage2
#print axioms ProjectiveSpacesAndErlang.hopf_quotient_sqrt_n_log_n_of_stage2
#print axioms ProjectiveSpacesAndErlang.sphericalErlang_log_n_of_stage2
