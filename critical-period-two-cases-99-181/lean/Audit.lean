import Statement
open Lean Elab Command

/-!
# Mechanical Audit (`critical-period-two-cases-99-181`)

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

-- 1. Statement-level purity check on all 27 headline theorems in `Statement.lean`
#statement_constants CriticalPeriodTwoStatements.solution_exists
#statement_constants CriticalPeriodTwoStatements.critical_case_alpha_nonneg
#statement_constants CriticalPeriodTwoStatements.critical_case_original_coefficients
#statement_constants CriticalPeriodTwoStatements.bounded_and_persists_at_gamma_eq_delta
#statement_constants CriticalPeriodTwoStatements.conjecture_5_99_3
#statement_constants CriticalPeriodTwoStatements.conjecture_5_99_3_as_printed
#statement_constants CriticalPeriodTwoStatements.conjecture_5_99_1_b
#statement_constants CriticalPeriodTwoStatements.case_99_original_coefficients
#statement_constants CriticalPeriodTwoStatements.open_problem_5_99_1
#statement_constants CriticalPeriodTwoStatements.subcritical_gamma_le_one_boundedness
#statement_constants CriticalPeriodTwoStatements.subcritical_gamma_le_delta_boundedness
#statement_constants CriticalPeriodTwoStatements.conjecture_5_181_2
#statement_constants CriticalPeriodTwoStatements.conjecture_5_181_2_as_printed
#statement_constants CriticalPeriodTwoStatements.conjecture_5_181_2_original_coefficients
#statement_constants CriticalPeriodTwoStatements.bounded_at_gamma_one
#statement_constants CriticalPeriodTwoStatements.energy_contraction
#statement_constants CriticalPeriodTwoStatements.energy_geometric
#statement_constants CriticalPeriodTwoStatements.two_cycle_hyperbola_characterization
#statement_constants CriticalPeriodTwoStatements.prime_two_cycle_of_small_initial_energy
#statement_constants CriticalPeriodTwoStatements.large_middle_prime_two_cycle
#statement_constants CriticalPeriodTwoStatements.case_99_limits_can_differ
#statement_constants CriticalPeriodTwoStatements.case_181_limits_can_differ
#statement_constants CriticalPeriodTwoStatements.equilibrium_limits_can_coincide
#statement_constants CriticalPeriodTwoStatements.two_cycle_jacobian_charpoly
#statement_constants CriticalPeriodTwoStatements.two_cycle_normal_hyperbolicity
#statement_constants CriticalPeriodTwoStatements.discrete_gronwall_prod_le_exp
#statement_constants CriticalPeriodTwoStatements.iterated_jacobian_gronwall_bound

-- 2. Axiom audit on all 27 headline theorems in `Statement.lean`
#print axioms CriticalPeriodTwoStatements.solution_exists
#print axioms CriticalPeriodTwoStatements.critical_case_alpha_nonneg
#print axioms CriticalPeriodTwoStatements.critical_case_original_coefficients
#print axioms CriticalPeriodTwoStatements.bounded_and_persists_at_gamma_eq_delta
#print axioms CriticalPeriodTwoStatements.conjecture_5_99_3
#print axioms CriticalPeriodTwoStatements.conjecture_5_99_3_as_printed
#print axioms CriticalPeriodTwoStatements.conjecture_5_99_1_b
#print axioms CriticalPeriodTwoStatements.case_99_original_coefficients
#print axioms CriticalPeriodTwoStatements.open_problem_5_99_1
#print axioms CriticalPeriodTwoStatements.subcritical_gamma_le_one_boundedness
#print axioms CriticalPeriodTwoStatements.subcritical_gamma_le_delta_boundedness
#print axioms CriticalPeriodTwoStatements.conjecture_5_181_2
#print axioms CriticalPeriodTwoStatements.conjecture_5_181_2_as_printed
#print axioms CriticalPeriodTwoStatements.conjecture_5_181_2_original_coefficients
#print axioms CriticalPeriodTwoStatements.bounded_at_gamma_one
#print axioms CriticalPeriodTwoStatements.energy_contraction
#print axioms CriticalPeriodTwoStatements.energy_geometric
#print axioms CriticalPeriodTwoStatements.two_cycle_hyperbola_characterization
#print axioms CriticalPeriodTwoStatements.prime_two_cycle_of_small_initial_energy
#print axioms CriticalPeriodTwoStatements.large_middle_prime_two_cycle
#print axioms CriticalPeriodTwoStatements.case_99_limits_can_differ
#print axioms CriticalPeriodTwoStatements.case_181_limits_can_differ
#print axioms CriticalPeriodTwoStatements.equilibrium_limits_can_coincide
#print axioms CriticalPeriodTwoStatements.two_cycle_jacobian_charpoly
#print axioms CriticalPeriodTwoStatements.two_cycle_normal_hyperbolicity
#print axioms CriticalPeriodTwoStatements.discrete_gronwall_prod_le_exp
#print axioms CriticalPeriodTwoStatements.iterated_jacobian_gronwall_bound

-- 3. Axiom audit on key internal structural theorems in `CriticalPeriodTwo`
#print axioms Case181Parity.ratio_of_five
#print axioms Case181Parity.log_update
#print axioms Case181Parity.one_step
#print axioms Case181Parity.two_step_gain
#print axioms Case181Parity.triple_decay
#print axioms Case181Parity.geometric_explicit
#print axioms Case181Parity.sum_range_le_three_div
#print axioms Case181Parity.critical_limits
#print axioms PositiveBounds.bounded_subcritical
#print axioms JournalSeparation.eventually_separated
#print axioms NormalHyperbolicity.hasFDerivAt_twoStepMap
#print axioms NormalHyperbolicity.charpoly_twoStepJac
#print axioms NormalHyperbolicity.jury_inequalities
#print axioms NormalHyperbolicity.norm_lt_one_of_jury_quadratic
#print axioms NormalHyperbolicity.perturbed_operator_prod_norm_le
