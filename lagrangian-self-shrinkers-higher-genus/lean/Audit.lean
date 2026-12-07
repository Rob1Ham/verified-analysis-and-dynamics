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

-- 1. Statement-level purity check on all 21 headline theorems in `Statement.lean`
#statement_constants LagrangianSelfShrinkerStatements.whitney_conformality_lagrangian_and_primitive
#statement_constants LagrangianSelfShrinkerStatements.whitney_shrinker_pde_and_koranyi
#statement_constants LagrangianSelfShrinkerStatements.product_whitney_balance_and_unstable_eigenmodes
#statement_constants LagrangianSelfShrinkerStatements.lagrangian_shrinker_criterion_and_homothety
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
#statement_constants LagrangianSelfShrinkerStatements.unbranched_cover_genus_two_to_all_genera
#statement_constants LagrangianSelfShrinkerStatements.weinstein_graph_lagrangian_immersion
#statement_constants LagrangianSelfShrinkerStatements.hyperkahler_lawlor_neck_and_cswap_jacobian
#statement_constants LagrangianSelfShrinkerStatements.parametric_banach_ift_perturbation
#statement_constants LagrangianSelfShrinkerStatements.arclength_linearized_garding_and_spliced_parametrix
#statement_constants LagrangianSelfShrinkerStatements.conjecture_1_all_genera_via_genus_two_and_covers

-- 2. Axiom audit on all 21 headline theorems in `Statement.lean`
#print axioms LagrangianSelfShrinkerStatements.whitney_conformality_lagrangian_and_primitive
#print axioms LagrangianSelfShrinkerStatements.whitney_shrinker_pde_and_koranyi
#print axioms LagrangianSelfShrinkerStatements.product_whitney_balance_and_unstable_eigenmodes
#print axioms LagrangianSelfShrinkerStatements.lagrangian_shrinker_criterion_and_homothety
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
#print axioms LagrangianSelfShrinkerStatements.unbranched_cover_genus_two_to_all_genera
#print axioms LagrangianSelfShrinkerStatements.weinstein_graph_lagrangian_immersion
#print axioms LagrangianSelfShrinkerStatements.hyperkahler_lawlor_neck_and_cswap_jacobian
#print axioms LagrangianSelfShrinkerStatements.parametric_banach_ift_perturbation
#print axioms LagrangianSelfShrinkerStatements.arclength_linearized_garding_and_spliced_parametrix
#print axioms LagrangianSelfShrinkerStatements.conjecture_1_all_genera_via_genus_two_and_covers

-- 3. Axiom audit on all 41 core library theorems & lemmas across the 11 `HigherGenusShrinkers` modules
#print axioms HigherGenusShrinkers.hasDerivAt_whitneyMap_coord
#print axioms HigherGenusShrinkers.whitney_conformality_lagrangian_and_primitive
#print axioms HigherGenusShrinkers.whitney_shrinker_pde_and_koranyi
#print axioms HigherGenusShrinkers.product_whitney_balance_and_unstable_eigenmodes
#print axioms HigherGenusShrinkers.eq_zero_of_lagrangian_frame
#print axioms HigherGenusShrinkers.lagrangian_shrinker_criterion_and_homothety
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
#print axioms HigherGenusShrinkers.unbranched_cover_genus_two_to_all_genera
#print axioms HigherGenusShrinkers.weinstein_graph_lagrangian_immersion
#print axioms HigherGenusShrinkers.hyperkahler_lawlor_neck_and_cswap_jacobian
#print axioms HigherGenusShrinkers.parametric_banach_ift_perturbation
#print axioms HigherGenusShrinkers.conjecture_1_all_genera_via_genus_two_and_covers
#print axioms HigherGenusShrinkers.flowPot_comp
#print axioms HigherGenusShrinkers.isLagImmersion_and_isShrinker_of_param
#print axioms HigherGenusShrinkers.isLagImmersion_and_isShrinker_comp_localDiffeo
#print axioms HigherGenusShrinkers.instIsManifoldRegularSurface
#print axioms HigherGenusShrinkers.isOrientedManifold_regularSurface
#print axioms HigherGenusShrinkers.whitneyRad_lagImmersion_and_shrinker
#print axioms HigherGenusShrinkers.whitneySphere_manifold_shrinker
#print axioms HigherGenusShrinkers.productWhitneyTorus_manifold_shrinker
#print axioms HigherGenusShrinkers.instCompactSpaceGenusSurface
#print axioms HigherGenusShrinkers.instConnectedSpaceGenusSurface
#print axioms HigherGenusShrinkers.isOrientedManifold_genusSurface
#print axioms HigherGenusShrinkers.genusSurface_schottky_boundary_circles
#print axioms HigherGenusShrinkers.coverMap_smooth_and_localDiffeo
#print axioms HigherGenusShrinkers.coverMap_fiber_card_and_surjective
#print axioms HigherGenusShrinkers.genusSurface_unbranched_cover_pullback
#print axioms HigherGenusShrinkers.banach_spliced_parametrix_isomorphism
#print axioms HigherGenusShrinkers.arclength_linearized_garding_and_spliced_parametrix
#print axioms HigherGenusShrinkers.conjecture_1_all_genera_manifold_synthesis
