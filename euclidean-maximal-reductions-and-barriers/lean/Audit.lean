import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`euclidean-maximal-reductions-and-barriers`)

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

-- 1. Statement-level purity check on all 28 headline theorems in `Statement.lean`
#statement_constants EuclideanMaximalStatements.spector_stockdale_pointwise_comparison_and_optimality
#statement_constants EuclideanMaximalStatements.heat_maximal_weak_bound_implies_ball_weak_bound
#statement_constants EuclideanMaximalStatements.euclidean_ball_microdoubling_and_cubic_tauberian
#statement_constants EuclideanMaximalStatements.windowed_heat_log_one_third_synthesis
#statement_constants EuclideanMaximalStatements.rellich_spatiotemporal_divergence_cancellation
#statement_constants EuclideanMaximalStatements.coupled_collar_quartic_absorption_and_volume_encroachment
#statement_constants EuclideanMaximalStatements.cutoff_free_rellich_poon_inhomogeneous_bound
#statement_constants EuclideanMaximalStatements.curl_free_hessian_null_lagrangian_and_miranda_nirenberg_nine
#statement_constants EuclideanMaximalStatements.sz_nagy_sharp_1d_constant_and_sub_lambda_spatial_square
#statement_constants EuclideanMaximalStatements.stopping_time_minimax_duality_and_finite_lp_farkas
#statement_constants EuclideanMaximalStatements.supercritical_heat_paraboloid_and_star_focal_bounds
#statement_constants EuclideanMaximalStatements.tangent_ball_sector_enclosure_and_radial_le_four
#statement_constants EuclideanMaximalStatements.deterministic_multiwindow_blossom_localization
#statement_constants EuclideanMaximalStatements.laguerre_flag_nerve_ray_inclusion_and_star_cones
#statement_constants EuclideanMaximalStatements.ball_union_surface_area_dichotomy
#statement_constants EuclideanMaximalStatements.moment_barycenter_undivided_nongrazing_and_predivision_counterexample
#statement_constants EuclideanMaximalStatements.dyadic_layercake_nongrazing_shell_sharpening
#statement_constants EuclideanMaximalStatements.concavity_ball_cut_and_fixed_k_thin_shell_vanishing
#statement_constants EuclideanMaximalStatements.unconditional_octave_separated_and_conditional_windowed_trees
#statement_constants EuclideanMaximalStatements.ambient_sphere_lt_535_and_spherical_polar_factorization
#statement_constants EuclideanMaximalStatements.unconditional_product_and_torus_bellman_cascades
#statement_constants EuclideanMaximalStatements.solid_ellipsoid_invariance_vs_surface_condition_number
#statement_constants EuclideanMaximalStatements.oblate_ellipsoid_trough_and_amplification
#statement_constants EuclideanMaximalStatements.pedestal_cloud_sqrt_dim_temporal_and_collar_obstruction
#statement_constants EuclideanMaximalStatements.unified_three_pow_half_dim_laguerre_and_rota_bridge_obstructions
#statement_constants EuclideanMaximalStatements.spherical_sagitta_three_sqrt_three_div_four_crowding_obstruction
#statement_constants EuclideanMaximalStatements.two_latitude_isotropic_code_and_star_cone_avoidance
#statement_constants EuclideanMaximalStatements.cesaro_cubic_thue_morse_and_parallel_disk_obstructions

-- 2. Axiom audit on all 28 headline theorems in `Statement.lean`
#print axioms EuclideanMaximalStatements.spector_stockdale_pointwise_comparison_and_optimality
#print axioms EuclideanMaximalStatements.heat_maximal_weak_bound_implies_ball_weak_bound
#print axioms EuclideanMaximalStatements.euclidean_ball_microdoubling_and_cubic_tauberian
#print axioms EuclideanMaximalStatements.windowed_heat_log_one_third_synthesis
#print axioms EuclideanMaximalStatements.rellich_spatiotemporal_divergence_cancellation
#print axioms EuclideanMaximalStatements.coupled_collar_quartic_absorption_and_volume_encroachment
#print axioms EuclideanMaximalStatements.cutoff_free_rellich_poon_inhomogeneous_bound
#print axioms EuclideanMaximalStatements.curl_free_hessian_null_lagrangian_and_miranda_nirenberg_nine
#print axioms EuclideanMaximalStatements.sz_nagy_sharp_1d_constant_and_sub_lambda_spatial_square
#print axioms EuclideanMaximalStatements.stopping_time_minimax_duality_and_finite_lp_farkas
#print axioms EuclideanMaximalStatements.supercritical_heat_paraboloid_and_star_focal_bounds
#print axioms EuclideanMaximalStatements.tangent_ball_sector_enclosure_and_radial_le_four
#print axioms EuclideanMaximalStatements.deterministic_multiwindow_blossom_localization
#print axioms EuclideanMaximalStatements.laguerre_flag_nerve_ray_inclusion_and_star_cones
#print axioms EuclideanMaximalStatements.ball_union_surface_area_dichotomy
#print axioms EuclideanMaximalStatements.moment_barycenter_undivided_nongrazing_and_predivision_counterexample
#print axioms EuclideanMaximalStatements.dyadic_layercake_nongrazing_shell_sharpening
#print axioms EuclideanMaximalStatements.concavity_ball_cut_and_fixed_k_thin_shell_vanishing
#print axioms EuclideanMaximalStatements.unconditional_octave_separated_and_conditional_windowed_trees
#print axioms EuclideanMaximalStatements.ambient_sphere_lt_535_and_spherical_polar_factorization
#print axioms EuclideanMaximalStatements.unconditional_product_and_torus_bellman_cascades
#print axioms EuclideanMaximalStatements.solid_ellipsoid_invariance_vs_surface_condition_number
#print axioms EuclideanMaximalStatements.oblate_ellipsoid_trough_and_amplification
#print axioms EuclideanMaximalStatements.pedestal_cloud_sqrt_dim_temporal_and_collar_obstruction
#print axioms EuclideanMaximalStatements.unified_three_pow_half_dim_laguerre_and_rota_bridge_obstructions
#print axioms EuclideanMaximalStatements.spherical_sagitta_three_sqrt_three_div_four_crowding_obstruction
#print axioms EuclideanMaximalStatements.two_latitude_isotropic_code_and_star_cone_avoidance
#print axioms EuclideanMaximalStatements.cesaro_cubic_thue_morse_and_parallel_disk_obstructions

-- 3. Axiom audit on key internal structural theorems across all 16 `EuclideanMaximal` modules
#print axioms EuclideanMaximal.hlMaximal_le_heatMaximalAbs
#print axioms EuclideanMaximal.quadratic_ramp_quartic_collar_absorption
#print axioms EuclideanMaximal.miranda_nirenberg_abstract_ibp
#print axioms EuclideanMaximal.miranda_nirenberg_compact_support_le_nine
#print axioms EuclideanMaximal.sz_nagy_1d_single_lobe_sharp_bound
#print axioms EuclideanMaximal.stopping_time_dual_weak_one_one_certification
#print axioms EuclideanMaximal.finite_lp_minimax_duality
#print axioms EuclideanMaximal.sharp_ball_focal_bound_le_exp_div_exp_sub_one
#print axioms EuclideanMaximal.radial_maximal_weak_bound_le_four
#print axioms EuclideanMaximal.blossom_excision_measure_and_copotential_bound
#print axioms EuclideanMaximal.deterministic_multiwindow_blossom_minimax_transfer
#print axioms EuclideanMaximal.octaveSeparated_windowed_tree_lemma
#print axioms EuclideanMaximal.sphere_surface_ambient_weak_bound
#print axioms EuclideanMaximal.pedestal_cloud_sqrt_dim_obstruction
#print axioms EuclideanMaximal.orthogonal_triangle_three_pow_half_dim_obstruction
#print axioms EuclideanMaximal.rota_brownian_bridge_three_pow_half_dim_obstruction
#print axioms EuclideanMaximal.spherical_sagitta_three_sqrt_three_div_four_obstruction
