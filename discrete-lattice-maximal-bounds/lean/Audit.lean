import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`discrete-lattice-maximal-bounds`)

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
#statement_constants DiscreteLatticeStatements.resolvent_pde_factorization_and_normalization
#statement_constants DiscreteLatticeStatements.delannoy_symmetry_and_saddle_duality
#statement_constants DiscreteLatticeStatements.delannoy_volume_sandwich
#statement_constants DiscreteLatticeStatements.coordinate_fubini_lp_lift
#statement_constants DiscreteLatticeStatements.resolvent_maximal_lp_norm_le_conjugate
#statement_constants DiscreteLatticeStatements.cross_polytope_maximal_lp_bound
#statement_constants DiscreteLatticeStatements.cross_polytope_full_radius_weak_one_one
#statement_constants DiscreteLatticeStatements.cross_polytope_dyadic_weak_one_one
#statement_constants DiscreteLatticeStatements.discrete_obstacle_balayage_and_boundary_flux
#statement_constants DiscreteLatticeStatements.discrete_bessel_heat_unit_ball_and_corner
#statement_constants DiscreteLatticeStatements.discrete_euclid_ball_volume_and_bucket_l1
#statement_constants DiscreteLatticeStatements.discrete_euclid_ball_weak_one_one_bounds
#statement_constants DiscreteLatticeStatements.active_shell_freeze_and_continuum_jump
#statement_constants DiscreteLatticeStatements.delannoy_active_shell_microdoubling
#statement_constants DiscreteLatticeStatements.bipartite_shell_jump_and_minkowski_sum

-- 2. Axiom audit on all 15 headline theorems in `Statement.lean`
#print axioms DiscreteLatticeStatements.resolvent_pde_factorization_and_normalization
#print axioms DiscreteLatticeStatements.delannoy_symmetry_and_saddle_duality
#print axioms DiscreteLatticeStatements.delannoy_volume_sandwich
#print axioms DiscreteLatticeStatements.coordinate_fubini_lp_lift
#print axioms DiscreteLatticeStatements.resolvent_maximal_lp_norm_le_conjugate
#print axioms DiscreteLatticeStatements.cross_polytope_maximal_lp_bound
#print axioms DiscreteLatticeStatements.cross_polytope_full_radius_weak_one_one
#print axioms DiscreteLatticeStatements.cross_polytope_dyadic_weak_one_one
#print axioms DiscreteLatticeStatements.discrete_obstacle_balayage_and_boundary_flux
#print axioms DiscreteLatticeStatements.discrete_bessel_heat_unit_ball_and_corner
#print axioms DiscreteLatticeStatements.discrete_euclid_ball_volume_and_bucket_l1
#print axioms DiscreteLatticeStatements.discrete_euclid_ball_weak_one_one_bounds
#print axioms DiscreteLatticeStatements.active_shell_freeze_and_continuum_jump
#print axioms DiscreteLatticeStatements.delannoy_active_shell_microdoubling
#print axioms DiscreteLatticeStatements.bipartite_shell_jump_and_minkowski_sum

-- 3. Axiom audit on key internal structural theorems in `DiscreteLatticeBounds`
#print axioms DiscreteLatticeBounds.Lambda_res_symm
#print axioms DiscreteLatticeBounds.delannoy_volume_sandwich
#print axioms DiscreteLatticeBounds.gResolventMaximal_eLpNorm_le_of_mixture
#print axioms DiscreteLatticeBounds.crossPolytopeMaximalOn_eLpNorm_le
#print axioms DiscreteLatticeBounds.crossPolytopeMaximal_weakOneOne
#print axioms DiscreteLatticeBounds.dyadic_crossPolytopeMaximal_weakOneOne
#print axioms DiscreteLatticeBounds.axis_jump_riesz_divergence
#print axioms DiscreteLatticeBounds.full_discreteEuclidBall_weakOneOne
#print axioms DiscreteLatticeBounds.dyadic_discreteEuclidBall_weakOneOne
#print axioms DiscreteLatticeBounds.discreteEuclidBall_active_shell_freeze
#print axioms DiscreteLatticeBounds.bipartite_shell_jump_nat
#print axioms DiscreteLatticeBounds.cumulative_discreteEuclidBall_jump_gt
