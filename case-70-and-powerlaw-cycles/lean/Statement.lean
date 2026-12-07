import Case70PowerLaw.Critical
import Case70PowerLaw.Orbit222
import Case70PowerLaw.Supercritical70
import Case70PowerLaw.TropicalSomos4
import Case70PowerLaw.PowerLaw26

/-!
# Headline Statements: Critical and Supercritical Dynamics of Equation #70, Tropical Somos-4, and Prime Two-Cycles of `x_{n+2} = x_n^2 + b x_{n+1}^6`

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Organization (Aligned with White-Paper Numbering)

* **Part I — Critical Surface `α C² = 1` and Camouzis–Ladas Conjecture `5.70.1`:**
  `case70_positive_solution_exists`, `solution_exists`, `conjecture_5_70_1`,
  `conjecture_5_70_1_limits`, `conjecture_5_70_1_monotone`, `critical_limit_structure`,
  `critical_limit_enclosure`, `critical_constant_start`, `critical_periodic_solutions`,
  `critical_six_cycle_family`.
* **Part II — Supercritical Equation `#70` (`α C² > 1`, Conjecture `4.7.1(a)` Context):**
  `case70_equilibrium_and_log_volume_contraction`, `case70_compound_matrix_nonneg_and_primitive`,
  `case70_compound_equilibrium_threshold`, `case70_certified_local_thompson_basin`,
  `case70_one_step_corner_excursion`, `case70_general_m_corner_excursion`.
* **Part III — Tropical Somos-4 and Periodic Pattern Repetition at Unit Spectral Radius:**
  `tropical_somos4_exists_unique`, `tropical_somos4_strict_periodic_quadratic`,
  `tropical_somos4_cluster_seed_quadratic`.
* **Part IV — Complete 5-Regime Classification and Stability for `x_{n+2} = x_n^2 + b x_{n+1}^6`:**
  `powerlaw_positive_solution_exists`, `powerlaw_prime_two_cycle_bijection`,
  `powerlaw_branch_derivative_and_descartes`, `powerlaw_unique_fold_and_unimodality`,
  `powerlaw_five_regime_count`, `powerlaw_two_step_stability_and_instability`.
-/

open Filter Topology Set Matrix Polynomial
open scoped BigOperators
noncomputable section

namespace Case70AndPowerLawStatements

/-! ## Part I — Critical Surface `α C² = 1` and Camouzis–Ladas Conjecture `5.70.1` -/

/-- **Section 1 (Positive Orbit Existence for Equation `#70`):**
For all positive parameters `α, C > 0` and positive initial values `a, b, c > 0`, Equation `#70`
admits a strictly positive solution `z : ℕ → ℝ` with strictly positive denominators
`0 < C * z (n + 1) + z n` at every step. -/
theorem case70_positive_solution_exists (α C a b c : ℝ)
    (hα : 0 < α) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ z : ℕ → ℝ, z 0 = a ∧ z 1 = b ∧ z 2 = c ∧
      (∀ n, 0 < z n) ∧
      (∀ n, 0 < C * z (n + 1) + z n) ∧
      (∀ n, z (n + 3) = (α + z (n + 2)) / (C * z (n + 1) + z n)) :=
  CriticalSix.positive_solution_exists hα hC ha hb hc

/-- **Section 1 (Positive Non-Vacuity for Conjecture `5.70.1`):**
The initial triple `(2, 2, 2)` generates a strictly positive solution `x : ℕ → ℝ` of
`x (n + 3) = (1 + x (n + 2)) / (x (n + 1) + x n)` with strictly positive denominators
`0 < x (n + 1) + x n` at every step. -/
theorem solution_exists :
    ∃ x : ℕ → ℝ, x 0 = 2 ∧ x 1 = 2 ∧ x 2 = 2 ∧
      (∀ n, 0 < x n) ∧
      (∀ n, 0 < x (n + 1) + x n) ∧
      (∀ n, x (n + 3) = (1 + x (n + 2)) / (x (n + 1) + x n)) := by
  obtain ⟨z, h0, h1, h2, hz, hden, hrec⟩ :=
    CriticalSix.positive_solution_exists (α := 1) (C := 1) (a := 2) (b := 2) (c := 2)
      one_pos one_pos zero_lt_two zero_lt_two zero_lt_two
  exact ⟨z, h0, h1, h2, hz, fun n => by simpa using hden n, fun n => by simpa using hrec n⟩

/-- **Theorem 2.5(a) (Camouzis and Ladas 2008, Conjecture `5.70.1`, p. 229):**
The solution of `x (n + 3) = (1 + x (n + 2)) / (x (n + 1) + x n)` from `x 0 = x 1 = x 2 = 2`
converges to a positive solution `ℓ` of prime period six. -/
theorem conjecture_5_70_1 (x : ℕ → ℝ) (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 2)
    (rec : ∀ n, x (n + 3) = (1 + x (n + 2)) / (x (n + 1) + x n)) :
    ∃ ℓ : ℕ → ℝ,
      (∀ n, 0 < ℓ n) ∧
      (∀ n, ℓ (n + 3) = (1 + ℓ (n + 2)) / (ℓ (n + 1) + ℓ n)) ∧
      (∀ n, ℓ (n + 6) = ℓ n) ∧
      (∀ p : ℕ, 0 < p → p < 6 → ¬ ∀ n, ℓ (n + p) = ℓ n) ∧
      (∀ i, Tendsto (fun k : ℕ => x (6 * k + i)) atTop (𝓝 (ℓ i))) ∧
      Tendsto (fun n => x n - ℓ n) atTop (𝓝 0) := by
  have hx := Orbit222.pos h0 h1 h2 rec
  have hn := Orbit222.normal rec
  obtain ⟨L, pos, lim, per, recL⟩ := CriticalSix.normalized_orbit one_pos hx hn
  have hne : L 1 ≠ 1 := by
    have := (Orbit222.class_one_bounds h0 h1 h2 rec (lim 1)).1
    linarith
  exact ⟨L, pos, fun n => by simpa using recL n, per,
    CriticalSix.prime_of_ne_one one_pos pos per recL hne, lim,
    CriticalSix.tendsto_sub_periodic per lim⟩

/-- **Theorem 2.5(c) (Six-Decimal Enclosures and Amleh–Ladas Shape for `(2, 2, 2)`):**
The six residue-class limits `ℓ 0, …, ℓ 5` of the `(2, 2, 2)` orbit satisfy certified six-decimal
brackets and have the exact cycle structure `φ, ψ, ψ/φ, 1/φ, 1/ψ, φ/ψ`. -/
theorem conjecture_5_70_1_limits (x : ℕ → ℝ) (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 2)
    (rec : ∀ n, x (n + 3) = (1 + x (n + 2)) / (x (n + 1) + x n)) (ℓ : ℕ → ℝ)
    (lim : ∀ i, Tendsto (fun k : ℕ => x (6 * k + i)) atTop (𝓝 (ℓ i))) :
    (1.273929 ≤ ℓ 0 ∧ ℓ 0 ≤ 1.273949) ∧
    (2.381358 ≤ ℓ 1 ∧ ℓ 1 ≤ 2.381382) ∧
    (1.869293 ≤ ℓ 2 ∧ ℓ 2 ≤ 1.869302) ∧
    (0.784961 ≤ ℓ 3 ∧ ℓ 3 ≤ 0.784974) ∧
    (0.419924 ≤ ℓ 4 ∧ ℓ 4 ≤ 0.419929) ∧
    (0.534959 ≤ ℓ 5 ∧ ℓ 5 ≤ 0.534962) ∧
    ℓ 2 = ℓ 1 / ℓ 0 ∧ ℓ 3 = 1 / ℓ 0 ∧ ℓ 4 = 1 / ℓ 1 ∧ ℓ 5 = ℓ 0 / ℓ 1 := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := Orbit222.enclosures h0 h1 h2 rec lim
  obtain ⟨pos, -, -, sh⟩ := CriticalSix.limits_shape one_pos
    (Orbit222.pos h0 h1 h2 rec) (Orbit222.normal rec) lim
  have s0 := sh 0
  have s1 := sh 1
  have s2 := sh 2
  simp only [Nat.reduceAdd] at s0 s1 s2
  have p0 := pos 0
  have p1 := pos 1
  refine ⟨e0, e1, e2, e3, e4, e5, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff p0.ne', mul_comm]; exact s0.1
  · rw [s0.2, one_div]
  · rw [s1.2, one_div]
  · rw [s2.2, ← s0.1]; field_simp

/-- **Theorem 2.5(b) (Residue-Class Monotonicity for `(2, 2, 2)`):**
Along the `(2, 2, 2)` orbit, even residue classes mod `6` decrease and odd residue classes increase. -/
theorem conjecture_5_70_1_monotone (x : ℕ → ℝ) (h0 : x 0 = 2) (h1 : x 1 = 2) (h2 : x 2 = 2)
    (rec : ∀ n, x (n + 3) = (1 + x (n + 2)) / (x (n + 1) + x n)) :
    Antitone (fun k : ℕ => x (6 * k)) ∧ Monotone (fun k : ℕ => x (6 * k + 1)) ∧
    Antitone (fun k : ℕ => x (6 * k + 2)) ∧ Monotone (fun k : ℕ => x (6 * k + 3)) ∧
    Antitone (fun k : ℕ => x (6 * k + 4)) ∧ Monotone (fun k : ℕ => x (6 * k + 5)) :=
  Orbit222.classes_monotone h0 h1 h2 rec

/-- **Theorem 2.1 (Critical Convergence and Finite-Step Primality Criterion at `α C² = 1`):**
Every positive solution on `α C² = 1` converges mod `6` to a positive six-periodic solution `ℓ`
with `C ℓ_n ℓ_{n+2} = ℓ_{n+1}` and `ℓ_{n+3} = 1 / (C² ℓ_n)`, and `ℓ` has prime period `6` iff it
is nonconstant iff a finite index `n` satisfies the strict same-side test relative to `1 / C`. -/
theorem critical_limit_structure (α C : ℝ) (hC : 0 < C) (crit : α * C ^ 2 = 1) (z : ℕ → ℝ)
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : 0 < z 2)
    (orb : ∀ n, z (n + 3) = (α + z (n + 2)) / (C * z (n + 1) + z n)) :
    ∃ ℓ : ℕ → ℝ,
      (∀ n, 0 < ℓ n) ∧
      (∀ n, ℓ (n + 3) = (α + ℓ (n + 2)) / (C * ℓ (n + 1) + ℓ n)) ∧
      (∀ n, ℓ (n + 6) = ℓ n) ∧
      (∀ i, Tendsto (fun k : ℕ => z (6 * k + i)) atTop (𝓝 (ℓ i))) ∧
      Tendsto (fun n => z n - ℓ n) atTop (𝓝 0) ∧
      (∀ n, C * ℓ n * ℓ (n + 2) = ℓ (n + 1) ∧ ℓ (n + 3) = 1 / (C ^ 2 * ℓ n)) ∧
      ((∀ p : ℕ, 0 < p → p < 6 → ¬ ∀ n, ℓ (n + p) = ℓ n) ↔ ∃ n, ℓ n ≠ 1 / C) ∧
      ((∀ p : ℕ, 0 < p → p < 6 → ¬ ∀ n, ℓ (n + p) = ℓ n) ↔
        ∃ n, (1 / C < z n ∧ z (n + 2) < z (n + 1)) ∨ (z n < 1 / C ∧ z (n + 1) < z (n + 2))) :=
  CriticalSix.crit_structure hC crit h0 h1 h2 orb

/-- **Theorem 2.2 (Two-Number Limit Enclosure at `α C² = 1`):**
Every residue-class limit `l = lim_{k → ∞} z_{6k+n}` lies between `z_n` and `z_{n+1} / (C z_{n+2})`. -/
theorem critical_limit_enclosure (α C : ℝ) (hC : 0 < C) (crit : α * C ^ 2 = 1) (z : ℕ → ℝ)
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : 0 < z 2)
    (orb : ∀ n, z (n + 3) = (α + z (n + 2)) / (C * z (n + 1) + z n)) (n : ℕ) (l : ℝ)
    (hl : Tendsto (fun k : ℕ => z (6 * k + n)) atTop (𝓝 l)) :
    (z (n + 1) ≤ C * z n * z (n + 2) → z (n + 1) / (C * z (n + 2)) ≤ l ∧ l ≤ z n) ∧
    (C * z n * z (n + 2) ≤ z (n + 1) → z n ≤ l ∧ l ≤ z (n + 1) / (C * z (n + 2))) :=
  CriticalSix.crit_limit_between hC crit (CriticalSix.crit_pos hC crit h0 h1 h2 orb) orb n hl

/-- **Theorem 2.3 (Non-Equilibrium Constant Initial Data at `α C² = 1`):**
Every constant positive start `z 0 = z 1 = z 2 = t ≠ 1 / C` converges to a prime six-cycle. -/
theorem critical_constant_start (α C t : ℝ) (hC : 0 < C) (crit : α * C ^ 2 = 1)
    (ht : 0 < t) (hne : t ≠ 1 / C) (z : ℕ → ℝ) (h0 : z 0 = t) (h1 : z 1 = t) (h2 : z 2 = t)
    (orb : ∀ n, z (n + 3) = (α + z (n + 2)) / (C * z (n + 1) + z n)) :
    ∃ ℓ : ℕ → ℝ,
      (∀ n, 0 < ℓ n) ∧
      (∀ n, ℓ (n + 3) = (α + ℓ (n + 2)) / (C * ℓ (n + 1) + ℓ n)) ∧
      (∀ n, ℓ (n + 6) = ℓ n) ∧
      (∀ p : ℕ, 0 < p → p < 6 → ¬ ∀ n, ℓ (n + p) = ℓ n) ∧
      (∀ i, Tendsto (fun k : ℕ => z (6 * k + i)) atTop (𝓝 (ℓ i))) ∧
      Tendsto (fun n => z n - ℓ n) atTop (𝓝 0) := by
  obtain ⟨ℓ, pos, rec, per, lim, conv, -, -, test⟩ :=
    CriticalSix.crit_structure hC crit (h0 ▸ ht) (h1 ▸ ht) (h2 ▸ ht) orb
  exact ⟨ℓ, pos, rec, per,
    test.2 ⟨1, CriticalSix.crit_constant_test hC crit ht hne h0 h1 h2 orb⟩, lim, conv⟩

/-- **Theorem 2.4(a) (Classification of Positive Periodic Orbits at `α C² = 1`):**
Any positive periodic solution of any period `p ≥ 1` has period `6` and is either constant `1 / C`
or of prime period `6`. -/
theorem critical_periodic_solutions (α C : ℝ) (hC : 0 < C) (crit : α * C ^ 2 = 1) (z : ℕ → ℝ)
    (hz : ∀ n, 0 < z n) (orb : ∀ n, z (n + 3) = (α + z (n + 2)) / (C * z (n + 1) + z n))
    (p : ℕ) (hp : 0 < p) (per : ∀ n, z (n + p) = z n) :
    (∀ n, C * z n * z (n + 2) = z (n + 1) ∧ z (n + 3) = 1 / (C ^ 2 * z n)) ∧
    (∀ n, z (n + 6) = z n) ∧
    ((∀ n, z n = 1 / C) ∨ ∀ p' : ℕ, 0 < p' → p' < 6 → ¬ ∀ n, z (n + p') = z n) :=
  CriticalSix.crit_periodic hC crit hz orb hp per

/-- **Theorem 2.4(b) (Two-Parameter Family of Positive Six-Cycles at `α C² = 1`):**
For all `φ, ψ > 0`, `z (n + 2) = z (n + 1) / (C * z n)` from `(φ, ψ)` generates a positive
period-six solution of Equation `#70`. -/
theorem critical_six_cycle_family (α C φ ψ : ℝ) (hC : 0 < C) (crit : α * C ^ 2 = 1)
    (hφ : 0 < φ) (hψ : 0 < ψ) :
    ∃ z : ℕ → ℝ, z 0 = φ ∧ z 1 = ψ ∧ (∀ n, 0 < z n) ∧
      (∀ n, z (n + 2) = z (n + 1) / (C * z n)) ∧
      (∀ n, z (n + 6) = z n) ∧
      (∀ n, z (n + 3) = (α + z (n + 2)) / (C * z (n + 1) + z n)) :=
  CriticalSix.crit_family hC crit hφ hψ

/-! ## Part II — Supercritical Equation `#70` (`α C² > 1`, Conjecture `4.7.1(a)` Context) -/

/-- **Theorem 3.1 (Unique Positive Equilibrium and Universal Log-Volume Contraction):**
For all `α, C > 0`, `z̄ = (1 + √(1 + 4(C + 1)α)) / (2(C + 1))` is the unique positive equilibrium,
and at every `u ∈ ℝ³` (`z = exp u`), the logarithmic conjugate `T_log` is Fréchet differentiable
with explicit `3 × 3` Jacobian `DT_log(u)` satisfying `det DT_log(u) = -z_0 / (z_0 + C z_1) ∈ (-1, 0)`. -/
theorem case70_equilibrium_and_log_volume_contraction (α C : ℝ) (hα : 0 < α) (hC : 0 < C) :
    let zbar : ℝ := (1 + Real.sqrt (1 + 4 * (C + 1) * α)) / (2 * (C + 1))
    let T_log : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun u => ![u 1, u 2, Real.log ((α + Real.exp (u 2)) / (C * Real.exp (u 1) + Real.exp (u 0)))]
    0 < zbar ∧
    (∀ z : ℝ, 0 < z → (z = (α + z) / (C * z + z) ↔ z = zbar)) ∧
    (∀ u : Fin 3 → ℝ,
      let z : Fin 3 → ℝ := fun k => Real.exp (u k)
      let J_exp : Matrix (Fin 3) (Fin 3) ℝ :=
        !![0, 1, 0;
           0, 0, 1;
           -(z 0 / (z 0 + C * z 1)), -(C * z 1 / (z 0 + C * z 1)), z 2 / (α + z 2)]
      DifferentiableAt ℝ T_log u ∧
      LinearMap.toMatrix' (fderiv ℝ T_log u).toLinearMap = J_exp ∧
      J_exp.det = -(z 0 / (z 0 + C * z 1)) ∧
      -1 < J_exp.det ∧ J_exp.det < 0) := by
  intro zbar T_log
  have hzb_eq : zbar = Supercritical70.case70Equilibrium α C := rfl
  have hT_eq : T_log = Supercritical70.case70LogMap α C := rfl
  refine ⟨Supercritical70.case70Equilibrium_pos hα hC,
    fun z hz => Supercritical70.case70Equilibrium_iff hα hC hz, ?_⟩
  intro u z J_exp
  have hf := Supercritical70.hasFDerivAt_case70LogMap hα hC u
  have hJ_eq : J_exp = Supercritical70.case70LogJac α C z := rfl
  have hmat : LinearMap.toMatrix' (fderiv ℝ T_log u).toLinearMap = J_exp := by
    dsimp only at hf
    rw [hT_eq, hf.fderiv, hJ_eq]
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply]
    rfl
  obtain ⟨hd1, hd2, hd3⟩ := Supercritical70.case70LogJac_det (α := α) hC (fun k => Real.exp_pos (u k))
  rw [← hJ_eq] at hd1 hd2 hd3
  exact ⟨hT_eq ▸ hf.differentiableAt, hmat, hd1, hd2, hd3⟩

/-- **Theorem 3.2(a) (Second Multiplicative Compound Matrix `⋀² DT_log(u)`: Minors, Nonnegativity, Primitivity):**
At every `u ∈ ℝ³` (`z = exp u`), the `3 × 3` matrix `⋀² DT_log(u)` equals the exact matrix of
`2 × 2` minors of `DT_log(u)` (in the ordered basis `(0,1), (0,2), (1,2)`), intertwines the
exterior `2`-vector product, is entrywise nonnegative, and is 3-step primitive (`(⋀² DT_log(u))^3 > 0`). -/
theorem case70_compound_matrix_nonneg_and_primitive (α C : ℝ) (hα : 0 < α) (hC : 0 < C)
    (u : Fin 3 → ℝ) :
    let z : Fin 3 → ℝ := fun k => Real.exp (u k)
    let θ₂ : ℝ := C * z 1 / (z 0 + C * z 1)
    let θ₃ : ℝ := z 2 / (α + z 2)
    let J : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, 1, 0;
         0, 0, 1;
         -(z 0 / (z 0 + C * z 1)), -(C * z 1 / (z 0 + C * z 1)), z 2 / (α + z 2)]
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, 0, 1;
         1 - θ₂, 0, θ₃;
         0, 1 - θ₂, θ₂]
    let minorIdx : Fin 3 → Fin 2 → Fin 3 := Fin.cases ![0, 1] (Fin.cases ![0, 2] (fun _ => ![1, 2]))
    let wedge : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun x y => ![x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 1 * y 2 - x 2 * y 1]
    (∀ a b : Fin 3, M a b = (J.submatrix (minorIdx a) (minorIdx b)).det) ∧
    (∀ v w : Fin 3 → ℝ, wedge (J *ᵥ v) (J *ᵥ w) = M *ᵥ wedge v w) ∧
    (∀ i j : Fin 3, 0 ≤ M i j) ∧
    (∀ i j : Fin 3, 0 < (M ^ 3) i j) := by
  intro z θ₂ θ₃ J M minorIdx wedge
  have hz : ∀ i, 0 < z i := fun i => Real.exp_pos (u i)
  have hJ : J = Supercritical70.case70LogJac α C z := rfl
  have hM : M = Supercritical70.case70Compound2 α C z := rfl
  have hmin_eq : minorIdx = Supercritical70.minorPair := by
    ext a j; fin_cases a <;> rfl
  obtain ⟨hmin, hwed⟩ := Supercritical70.case70Compound2_minors_and_wedge (α := α) hC hz
  obtain ⟨hnn, hpos⟩ := Supercritical70.case70Compound2_nonneg_and_primitive hα hC hz
  rw [hJ, hM, hmin_eq]
  exact ⟨hmin, hwed, hnn, hpos⟩

/-- **Theorem 3.2(b) (Exact Equilibrium `ℓ_∞` and Complex-Eigenvalue Threshold of `(⋀² DT_log(ū))^3`):**
At the positive equilibrium `z̄`, `(⋀² DT_log(ū))^3` is strictly `ℓ_∞`-contractive iff
`θ_3(z̄) < θ_2(z̄)` iff `1 < C z̄` iff `1 < α C²` (with `= 1` iff `α C² = 1`), and whenever `1 < α C²`,
every complex eigenpair `(μ, v)` (`v ≠ 0`) of `⋀² DT_log(ū)` satisfies `‖μ‖ < 1`. -/
theorem case70_compound_equilibrium_threshold (α C : ℝ) (hα : 0 < α) (hC : 0 < C) :
    let zbar : ℝ := (1 + Real.sqrt (1 + 4 * (C + 1) * α)) / (2 * (C + 1))
    let θ₂ : ℝ := C * zbar / (zbar + C * zbar)
    let θ₃ : ℝ := zbar / (α + zbar)
    let Mbar : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, 0, 1;
         1 - θ₂, 0, θ₃;
         0, 1 - θ₂, θ₂]
    ((∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) < 1) ↔ θ₃ < θ₂) ∧
    ((∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) < 1) ↔ 1 < C * zbar) ∧
    ((∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) < 1) ↔ 1 < α * C ^ 2) ∧
    ((∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) = 1) ↔ α * C ^ 2 = 1) ∧
    (1 < α * C ^ 2 → ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
      (Mbar.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v → ‖μ‖ < 1) :=
  Supercritical70.case70Compound2_equilibrium_threshold hα hC

/-- **Theorem 3.3 (Certified Local Pure-Thompson Contraction Basin at `(α, C) = (20, 1)`):**
On `B = [67/20, 699/200]³` around `z̄ = (1 + √161) / 4`:
`T^[12](B) ⊆ B`, `sup_{u ∈ [ln(67/20), ln(699/200)]³} ‖D(T^[12])_log(u)‖_∞ ≤ 19/20 < 1`,
`T^[12]` is `(19/20)`-contractive in unweighted Thompson distance on `B`, and every orbit starting
in `B` converges exponentially to `z̄` at rate `(19/20)^{1/12} < 1`. -/
theorem case70_certified_local_thompson_basin :
    let zbar : ℝ := (1 + Real.sqrt 161) / 4
    let L : ℝ := 67 / 20
    let U : ℝ := 699 / 200
    let κ : ℝ := 19 / 20
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z => ![z 1, z 2, (20 + z 2) / (z 1 + z 0)]
    let supNorm : (Fin 3 → ℝ) → ℝ := fun u => max (max |u 0| |u 1|) |u 2|
    (L < zbar ∧ zbar < U) ∧
    (∀ z₀ : Fin 3 → ℝ, (∀ i, L ≤ z₀ i ∧ z₀ i ≤ U) →
      ∀ i, L ≤ (T^[12] z₀) i ∧ (T^[12] z₀) i ≤ U) ∧
    (∀ u : Fin 3 → ℝ, (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) →
      ∀ i : Fin 3,
        (∑ j : Fin 3,
          |(fderiv ℝ (fun y : Fin 3 → ℝ =>
            Real.log (((T^[12]) (fun k => Real.exp (y k))) i)) u)
            (Pi.single j 1)|) ≤ κ) ∧
    (∀ x y : Fin 3 → ℝ,
      (∀ i, L ≤ x i ∧ x i ≤ U) → (∀ i, L ≤ y i ∧ y i ≤ U) →
      supNorm (fun i => Real.log ((T^[12] x) i) - Real.log ((T^[12] y) i)) ≤
        κ * supNorm (fun i => Real.log (x i) - Real.log (y i))) ∧
    (∀ z : ℕ → ℝ,
      (L ≤ z 0 ∧ z 0 ≤ U) → (L ≤ z 1 ∧ z 1 ≤ U) → (L ≤ z 2 ∧ z 2 ≤ U) →
      (∀ n, z (n + 3) = (20 + z (n + 2)) / (z (n + 1) + z n)) →
      Tendsto z atTop (𝓝 zbar) ∧
      ∃ C₀ ≥ 0, ∀ n : ℕ, |z n - zbar| ≤ C₀ * (κ ^ ((1 : ℝ) / 12)) ^ n) := by
  intro zbar L U κ T supNorm
  have hzb : Supercritical70.case70Equilibrium 20 1 = zbar := by
    dsimp [Supercritical70.case70Equilibrium, zbar]; norm_num
  have hT : Supercritical70.case70StateMap 20 1 = T := by
    ext z i; fin_cases i <;> simp [Supercritical70.case70StateMap, Supercritical70.case70Step, T]
  have hcert := Supercritical70.certified_thompson_basin_20_1
  dsimp only at hcert
  rw [hzb, hT] at hcert
  exact hcert

/-- **Theorem 3.4(a) (Explicit One-Step Large-Box Corner Excursion, `m = 1`):**
For every `α, C > 0` and every `R > log((C + 1) z̄)` (`ρ = e^R`), the corner
`u_corner = (ū - R, ū - R, ū + R) ∈ Q_R := [ū - R, ū + R]³` jumps at step `1` to
`z_3 > ρ² / (C + 1) > ρ z̄`, forcing `T_log(u_corner) ∉ Q_R` and `‖DT_log(u_corner)‖_∞ > 1`. -/
theorem case70_one_step_corner_excursion (α C R : ℝ) (hα : 0 < α) (hC : 0 < C)
    (hR : Real.log ((C + 1) * ((1 + Real.sqrt (1 + 4 * (C + 1) * α)) / (2 * (C + 1)))) < R) :
    let zbar : ℝ := (1 + Real.sqrt (1 + 4 * (C + 1) * α)) / (2 * (C + 1))
    let ubar : ℝ := Real.log zbar
    let ρ : ℝ := Real.exp R
    let z_corner : Fin 3 → ℝ := ![zbar / ρ, zbar / ρ, ρ * zbar]
    let u_corner : Fin 3 → ℝ := ![ubar - R, ubar - R, ubar + R]
    let T_log : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun u => ![u 1, u 2, Real.log ((α + Real.exp (u 2)) / (C * Real.exp (u 1) + Real.exp (u 0)))]
    (∀ i : Fin 3, ubar - R ≤ u_corner i ∧ u_corner i ≤ ubar + R) ∧
    ρ ^ 2 / (C + 1) < (α + z_corner 2) / (C * z_corner 1 + z_corner 0) ∧
    ρ * zbar < ρ ^ 2 / (C + 1) ∧
    ubar + R < T_log u_corner 2 ∧
    1 < ∑ j : Fin 3, |(fderiv ℝ (fun y => T_log y 2) u_corner) (Pi.single j 1)| := by
  intro zbar ubar ρ z_corner u_corner T_log
  obtain ⟨hbox, hjump, hgt, hlog_gt, hjac_gt1⟩ :=
    Supercritical70.one_step_corner_excursion hα hC hR
  refine ⟨hbox, hjump, hgt, hlog_gt, ?_⟩
  have hf : HasFDerivAt T_log
      (Matrix.toLin' (Supercritical70.case70LogJac α C
        (fun k => Real.exp (u_corner k)))).toContinuousLinearMap u_corner :=
    Supercritical70.hasFDerivAt_case70LogMap hα hC u_corner
  have hf2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp
    u_corner hf
  change HasFDerivAt (fun y => T_log y 2) _ u_corner at hf2
  have hexp_uc : (fun k => Real.exp (u_corner k)) = z_corner := by
    have hz : 0 < zbar := Supercritical70.case70Equilibrium_pos hα hC
    ext k; fin_cases k
    · dsimp [u_corner, z_corner, ubar, ρ]; rw [Real.exp_sub, Real.exp_log hz]
    · dsimp [u_corner, z_corner, ubar, ρ]; rw [Real.exp_sub, Real.exp_log hz]
    · dsimp [u_corner, z_corner, ubar, ρ]; rw [Real.exp_add, Real.exp_log hz, mul_comm]
  have hrow_eq : ∀ j : Fin 3,
      (fderiv ℝ (fun y => T_log y 2) u_corner) (Pi.single j 1) =
        Supercritical70.case70LogJac α C z_corner 2 j := by
    intro j
    rw [hf2.fderiv, hexp_uc]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hrow_eq]
  exact hjac_gt1

/-- **Theorem 3.4(b) (General Fixed-`m` Logarithmic Excursion Obstruction, `∀ m ≥ 1`):**
For every `α, C > 0` and every `m ≥ 1`, there exists `R_max > 0` such that for all `R > R_max`,
the corner `u_corner = (ū - R, ū - R, ū + R) ∈ Q_R := [ū - R, ū + R]³` exits `Q_R` under
`T_log^[m]` (`∃ i, (3/2) R < |(T_log^[m] u_corner)_i - ū|`), and at some `p ∈ Q_R`,
`3/2 < ‖D(T^[m])_log(p)‖_∞`. -/
theorem case70_general_m_corner_excursion (α C : ℝ) (hα : 0 < α) (hC : 0 < C)
    (m : ℕ) (hm : 1 ≤ m) :
    let zbar : ℝ := (1 + Real.sqrt (1 + 4 * (C + 1) * α)) / (2 * (C + 1))
    let ubar : ℝ := Real.log zbar
    let T_log : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun u => ![u 1, u 2, Real.log ((α + Real.exp (u 2)) / (C * Real.exp (u 1) + Real.exp (u 0)))]
    ∃ R_max > 0, ∀ R > R_max,
      let Q_R : Set (Fin 3 → ℝ) := {u | ∀ j : Fin 3, ubar - R ≤ u j ∧ u j ≤ ubar + R}
      let u_corner : Fin 3 → ℝ := ![ubar - R, ubar - R, ubar + R]
      u_corner ∈ Q_R ∧
      (T_log^[m] u_corner) ∉ Q_R ∧
      (∃ i : Fin 3, (3 / 2 : ℝ) * R < |(T_log^[m] u_corner) i - ubar|) ∧
      (∃ p ∈ Q_R, ∃ i : Fin 3,
        (3 / 2 : ℝ) < ∑ j : Fin 3,
          |(fderiv ℝ (fun y : Fin 3 → ℝ => (T_log^[m] y) i) p) (Pi.single j 1)|) :=
  Supercritical70.general_m_excursion_obstruction hα hC hm

/-! ## Part III — Tropical Somos-4 and Periodic Pattern Repetition at Unit Spectral Radius -/

/-- **Section 4.1 (Existence and Uniqueness of Tropical Somos-4 Trajectories):**
Every initial quadruple `(a₀, a₁, a₂, a₃) ∈ ℝ⁴` generates a unique sequence `d : ℕ → ℝ` solving
`d (n + 4) + d n = max (d (n + 3) + d (n + 1)) (2 * d (n + 2))`. -/
theorem tropical_somos4_exists_unique (a₀ a₁ a₂ a₃ : ℝ) :
    ∃! d : ℕ → ℝ,
      d 0 = a₀ ∧ d 1 = a₁ ∧ d 2 = a₂ ∧ d 3 = a₃ ∧
      ∀ n : ℕ, d (n + 4) + d n = max (d (n + 3) + d (n + 1)) (2 * d (n + 2)) :=
  TropicalSomos4.solution_exists_unique a₀ a₁ a₂ a₃

/-- **Theorem 4.1 (Strict Period-8 Pattern Repetition, Unit Spectral Radius, Size-3 Jordan Nilpotency, and Quadratic Divergence):**
Along the tropical Somos-4 orbit starting at `(0, 2, 3, 7)`:
1. **Zero branch ties** ever occur (`2 d_{n+2} ≠ d_{n+3} + d_{n+1}` for all `n`);
2. The strict max-branch choice repeats `+ - + + - + - -` with **minimal period `8`**;
3. The 8-step companion product `Π = M₋ M₋ M₊ M₋ M₊ M₊ M₋ M₊` satisfies `charpoly(Π) = (X - 1)^4`,
   unit complex spectrum (`μ = 1 ∧ ‖μ‖ = 1`), and size-3 Jordan nilpotency `(Π - 1)^3 = 0` with
   `(Π - 1)^2 ≠ 0`;
4. `d_n ≥ n² / 8`, `d_n / n² → 1 / 8`, and `d_n → +∞` at unit spectral radius `ρ(Π) = 1`. -/
theorem tropical_somos4_strict_periodic_quadratic (d : ℕ → ℝ)
    (h0 : d 0 = 0) (h1 : d 1 = 2) (h2 : d 2 = 3) (h3 : d 3 = 7)
    (hrec : ∀ n : ℕ, d (n + 4) + d n = max (d (n + 3) + d (n + 1)) (2 * d (n + 2))) :
    let M_plus : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -1, 1, 0, 1]
    let M_minus : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 2, 0]
    let Pi_8 : Matrix (Fin 4) (Fin 4) ℝ :=
      M_minus * M_minus * M_plus * M_minus * M_plus * M_plus * M_minus * M_plus
    (∀ n : ℕ, 2 * d (n + 2) ≠ d (n + 3) + d (n + 1)) ∧
    (∀ n : ℕ, 2 * d (n + 2) < d (n + 3) + d (n + 1) ↔
      (n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5)) ∧
    (∀ p : ℕ, 0 < p → p < 8 →
      ¬ ∀ n : ℕ,
        (2 * d (n + p + 2) < d (n + p + 3) + d (n + p + 1)) ↔
        (2 * d (n + 2) < d (n + 3) + d (n + 1))) ∧
    (∀ k : ℕ,
      ![d (8 * (k + 1)), d (8 * (k + 1) + 1), d (8 * (k + 1) + 2), d (8 * (k + 1) + 3)] =
        Pi_8 *ᵥ ![d (8 * k), d (8 * k + 1), d (8 * k + 2), d (8 * k + 3)]) ∧
    Pi_8 = !![1, -3, -2, 5; 1, -3, -3, 6; 2, -5, -3, 7; 3, -6, -5, 9] ∧
    Pi_8.charpoly = (Polynomial.X - 1) ^ 4 ∧
    (∀ (μ : ℂ) (w : Fin 4 → ℂ), w ≠ 0 →
      (Pi_8.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w → μ = 1 ∧ ‖μ‖ = 1) ∧
    (Pi_8 - 1) ^ 3 = 0 ∧
    (Pi_8 - 1) ^ 2 ≠ 0 ∧
    (∀ n : ℕ, (n : ℝ) ^ 2 / 8 ≤ d n) ∧
    Tendsto (fun n : ℕ => d n / ((n : ℝ) ^ 2)) atTop (𝓝 (1 / 8 : ℝ)) ∧
    Tendsto d atTop atTop := by
  intro M_plus M_minus Pi_8
  have hd : d = TropicalSomos4.strictSeq :=
    TropicalSomos4.eq_strictSeq_of_rec h0 h1 h2 h3 hrec
  subst hd
  have hPi : Pi_8 = TropicalSomos4.Pi8 := rfl
  obtain ⟨htie, hiff, _, hmin⟩ := TropicalSomos4.strictSeq_pattern_period_eight
  rw [hPi]
  exact ⟨htie, hiff, hmin, TropicalSomos4.strictSeq_eight_step_companion,
    TropicalSomos4.Pi8_explicit, TropicalSomos4.Pi8_charpoly,
    TropicalSomos4.Pi8_complex_eigenvalue_eq_one,
    TropicalSomos4.Pi8_sub_one_pow_three, TropicalSomos4.Pi8_sub_one_sq_ne_zero,
    fun n => (TropicalSomos4.strictSeq_quadratic_bounds n).1,
    TropicalSomos4.strictSeq_div_sq_tendsto,
    TropicalSomos4.strictSeq_tendsto_atTop⟩

/-- **Theorem 4.2 (Fordy–Hone Canonical Cluster-Denominator Seed `(0, 0, 0, 1)`):**
The tropical Somos-4 trajectory from `(0, 0, 0, 1)` evolves across blocks of `8` steps by the same
Jordan-nilpotent companion product `Π`, satisfies `(n² - 4) / 16 ≤ d_n`, `d_n / n² → 1 / 16`,
and diverges to `+∞`. -/
theorem tropical_somos4_cluster_seed_quadratic (d : ℕ → ℝ)
    (h0 : d 0 = 0) (h1 : d 1 = 0) (h2 : d 2 = 0) (h3 : d 3 = 1)
    (hrec : ∀ n : ℕ, d (n + 4) + d n = max (d (n + 3) + d (n + 1)) (2 * d (n + 2))) :
    let Pi_8 : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, -3, -2, 5; 1, -3, -3, 6; 2, -5, -3, 7; 3, -6, -5, 9]
    (∀ k : ℕ,
      ![d (8 * (k + 1)), d (8 * (k + 1) + 1), d (8 * (k + 1) + 2), d (8 * (k + 1) + 3)] =
        Pi_8 *ᵥ ![d (8 * k), d (8 * k + 1), d (8 * k + 2), d (8 * k + 3)]) ∧
    (∀ n : ℕ, ((n : ℝ) ^ 2 - 4) / 16 ≤ d n) ∧
    Tendsto (fun n : ℕ => d n / ((n : ℝ) ^ 2)) atTop (𝓝 (1 / 16 : ℝ)) ∧
    Tendsto d atTop atTop := by
  intro Pi_8
  have hd : d = TropicalSomos4.clusterSeq :=
    TropicalSomos4.eq_clusterSeq_of_rec h0 h1 h2 h3 hrec
  subst hd
  have hcomp : ∀ k : ℕ,
      ![TropicalSomos4.clusterSeq (8 * (k + 1)), TropicalSomos4.clusterSeq (8 * (k + 1) + 1),
        TropicalSomos4.clusterSeq (8 * (k + 1) + 2), TropicalSomos4.clusterSeq (8 * (k + 1) + 3)] =
      Pi_8 *ᵥ ![TropicalSomos4.clusterSeq (8 * k), TropicalSomos4.clusterSeq (8 * k + 1),
        TropicalSomos4.clusterSeq (8 * k + 2), TropicalSomos4.clusterSeq (8 * k + 3)] := by
    intro k
    have := TropicalSomos4.clusterSeq_eight_step_companion k
    rwa [TropicalSomos4.Pi8_explicit] at this
  exact ⟨hcomp, fun n => (TropicalSomos4.clusterSeq_quadratic_bounds n).1,
    TropicalSomos4.clusterSeq_div_sq_tendsto, TropicalSomos4.clusterSeq_tendsto_atTop⟩

/-! ## Part IV — Complete 5-Regime Classification and Stability for `x_{n+2} = x_n^2 + b x_{n+1}^6` -/

/-- **Section 5.1 (Positive Orbit Existence for `x_{n+2} = x_n^2 + b x_{n+1}^6`):**
Every `b, a, c > 0` generates a strictly positive orbit `x : ℕ → ℝ`. -/
theorem powerlaw_positive_solution_exists (b a c : ℝ)
    (hb : 0 < b) (ha : 0 < a) (hc : 0 < c) :
    ∃ x : ℕ → ℝ, x 0 = a ∧ x 1 = c ∧
      (∀ n, 0 < x n) ∧
      (∀ n, x (n + 2) = x n ^ 2 + b * x (n + 1) ^ 6) :=
  PowerLaw26.positive_solution_exists hb ha hc

/-- **Theorem 5.1 (Exact Rational Ratio Bijection for Positive Prime Two-Cycles):**
Ordered positive prime two-cycles `(u, v)` (`0 < v < u`, `u = u² + b v⁶`, `v = v² + b u⁶`)
stand in exact bijection with `w = v / u ∈ (0, 1)` solving `f(w) = b`, where
`S_7(w) = ∑_{k=0}^6 w^k`, `S_8(w) = ∑_{k=0}^7 w^k`, `u(w) = S_7(w)/S_8(w)`,
`v(w) = w S_7(w)/S_8(w)`, `f(w) = w S_8(w)^4 / S_7(w)^5`, and `f(1) = 4096 / 16807`. -/
theorem powerlaw_prime_two_cycle_bijection :
    let S7 : ℝ → ℝ := fun w => 1 + w + w^2 + w^3 + w^4 + w^5 + w^6
    let S8 : ℝ → ℝ := fun w => 1 + w + w^2 + w^3 + w^4 + w^5 + w^6 + w^7
    let u_fn : ℝ → ℝ := fun w => S7 w / S8 w
    let v_fn : ℝ → ℝ := fun w => w * S7 w / S8 w
    let f : ℝ → ℝ := fun w => w * S8 w ^ 4 / S7 w ^ 5
    (∀ w ∈ Ioo (0 : ℝ) 1,
      0 < f w ∧ 0 < v_fn w ∧ v_fn w < u_fn w ∧ 1 / 2 < u_fn w ∧ u_fn w < 1 ∧
      u_fn w = u_fn w ^ 2 + f w * v_fn w ^ 6 ∧
      v_fn w = v_fn w ^ 2 + f w * u_fn w ^ 6) ∧
    (∀ b u v : ℝ, 0 < v → v < u → u = u ^ 2 + b * v ^ 6 → v = v ^ 2 + b * u ^ 6 →
      v / u ∈ Ioo (0 : ℝ) 1 ∧ u = u_fn (v / u) ∧ v = v_fn (v / u) ∧ b = f (v / u)) ∧
    (∀ w₁ w₂ : ℝ, 0 ≤ w₁ → (u_fn w₁, v_fn w₁) = (u_fn w₂, v_fn w₂) → w₁ = w₂) ∧
    f 0 = 0 ∧
    f 1 = 4096 / 16807 ∧
    u_fn 1 = 7 / 8 ∧ v_fn 1 = 7 / 8 ∧
    (7 / 8 : ℝ) = (7 / 8 : ℝ) ^ 2 + (4096 / 16807 : ℝ) * (7 / 8 : ℝ) ^ 6 := by
  intro S7 S8 u_fn v_fn f
  exact ⟨fun w hw => PowerLaw26.param_solves hw,
    fun b u v hv hvu h1 h2 => PowerLaw26.solves_imp_param hv hvu h1 h2,
    fun w₁ w₂ hw₁ heq => PowerLaw26.param_injective hw₁ heq,
    PowerLaw26.branchF_zero,
    PowerLaw26.branchF_one,
    PowerLaw26.b0_equilibrium_collision.1,
    PowerLaw26.b0_equilibrium_collision.2.1,
    PowerLaw26.b0_equilibrium_collision.2.2⟩

/-- **Theorem 5.2(a)–(b) (Exact Derivative `f'(w)` and Single-Sign-Change Descartes Transform of `Q`):**
For every `w ≥ 0`, `HasDerivAt f ((1 - w) S_8(w)^3 Q(w) / S_7(w)^6) w`, and for all `1 + t ≠ 0`,
`(1 + t)^{12} Q(t / (1 + t))` expands with exactly one coefficient sign change (`-700` to `+240`). -/
theorem powerlaw_branch_derivative_and_descartes :
    let S7 : ℝ → ℝ := fun w => 1 + w + w^2 + w^3 + w^4 + w^5 + w^6
    let S8 : ℝ → ℝ := fun w => 1 + w + w^2 + w^3 + w^4 + w^5 + w^6 + w^7
    let f : ℝ → ℝ := fun w => w * S8 w ^ 4 / S7 w ^ 5
    let Q : ℝ → ℝ := fun w =>
      w^12 + 2*w^11 + 2*w^10 - 5*w^8 - 14*w^7 - 28*w^6 - 14*w^5 - 5*w^4 + 2*w^2 + 2*w + 1
    (∀ w : ℝ, 0 ≤ w → HasDerivAt f ((1 - w) * S8 w ^ 3 * Q w / S7 w ^ 6) w) ∧
    (∀ t : ℝ, 1 + t ≠ 0 →
      (1 + t) ^ 12 * Q (t / (1 + t)) =
        -56*t^12 - 336*t^11 - 756*t^10 - 700*t^9 + 240*t^8 + 1464*t^7 +
        2002*t^6 + 1638*t^5 + 910*t^4 + 350*t^3 + 90*t^2 + 14*t + 1) := by
  intro S7 S8 f Q
  exact ⟨fun w hw => PowerLaw26.hasDerivAt_branchF (PowerLaw26.S7_pos hw).ne',
    fun t ht => PowerLaw26.descartes_transform_Q ht⟩

/-- **Theorem 5.2(c) (Unique Fold Root `w_* ∈ (0, 1)`, Certified Brackets, and Strict Unimodality of `f`):**
`Q` has a unique root `w_* ∈ (0, 1)`, enclosed by `0.5766279415 < w_* < 0.5766279416` with fold
value `0.25868852 < b_* = f(w_*) < 0.25868854` (`4096/16807 < b_*`), and `f` is strictly increasing
on `[0, w_*]` and strictly decreasing on `[w_*, 1]`. -/
theorem powerlaw_unique_fold_and_unimodality :
    let S7 : ℝ → ℝ := fun w => 1 + w + w^2 + w^3 + w^4 + w^5 + w^6
    let S8 : ℝ → ℝ := fun w => 1 + w + w^2 + w^3 + w^4 + w^5 + w^6 + w^7
    let f : ℝ → ℝ := fun w => w * S8 w ^ 4 / S7 w ^ 5
    let Q : ℝ → ℝ := fun w =>
      w^12 + 2*w^11 + 2*w^10 - 5*w^8 - 14*w^7 - 28*w^6 - 14*w^5 - 5*w^4 + 2*w^2 + 2*w + 1
    (∃! w_star : ℝ, w_star ∈ Ioo (0 : ℝ) 1 ∧ Q w_star = 0) ∧
    (∃ w_star ∈ Ioo (0 : ℝ) 1,
      Q w_star = 0 ∧
      (5766279415 / 10000000000 : ℝ) < w_star ∧
      w_star < (5766279416 / 10000000000 : ℝ) ∧
      (25868852 / 100000000 : ℝ) < f w_star ∧
      f w_star < (25868854 / 100000000 : ℝ) ∧
      (4096 / 16807 : ℝ) < f w_star ∧
      StrictMonoOn f (Icc 0 w_star) ∧
      StrictAntiOn f (Icc w_star 1)) := by
  intro S7 S8 f Q
  obtain ⟨b1, b2, b3, b4⟩ := PowerLaw26.wStar_and_bStar_brackets
  exact ⟨PowerLaw26.unique_fold_root, PowerLaw26.wStar, PowerLaw26.wStar_spec.1,
    PowerLaw26.wStar_spec.2, b1, b2, b3, b4, PowerLaw26.b0_lt_bStar,
    PowerLaw26.strictMonoOn_branchF_left, PowerLaw26.strictAntiOn_branchF_right⟩

/-- **Theorem 5.3 (Complete 5-Regime Count of Distinct Positive Prime Two-Cycles: `1, 1, 2, 1, 0`):**
Across all `b > 0`, letting `b_0 = 4096 / 16807` and `b_* = f(w_*)` (at the unique root `w_* ∈ (0, 1)`
of `Q(w_*) = 0`), the set `Cycles(b)` of ordered positive prime two-cycles `(u, v)` (`0 < v < u`)
has exact cardinality:
* `1` for `0 < b < b_0`,
* `1` for `b = b_0`,
* `2` for `b_0 < b < b_*`,
* `1` for `b = b_*`,
* `0` for `b > b_*`. -/
theorem powerlaw_five_regime_count :
    let S7 : ℝ → ℝ := fun w => 1 + w + w^2 + w^3 + w^4 + w^5 + w^6
    let S8 : ℝ → ℝ := fun w => 1 + w + w^2 + w^3 + w^4 + w^5 + w^6 + w^7
    let f : ℝ → ℝ := fun w => w * S8 w ^ 4 / S7 w ^ 5
    let Q : ℝ → ℝ := fun w =>
      w^12 + 2*w^11 + 2*w^10 - 5*w^8 - 14*w^7 - 28*w^6 - 14*w^5 - 5*w^4 + 2*w^2 + 2*w + 1
    let b0 : ℝ := 4096 / 16807
    let Cycles : ℝ → Set (ℝ × ℝ) :=
      fun b => {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧
        p.1 = p.1 ^ 2 + b * p.2 ^ 6 ∧ p.2 = p.2 ^ 2 + b * p.1 ^ 6}
    ∃ w_star ∈ Ioo (0 : ℝ) 1,
      Q w_star = 0 ∧
      let b_star : ℝ := f w_star
      b0 < b_star ∧
      (∀ b : ℝ, 0 < b → b < b0 →
        (Cycles b).ncard = 1 ∧ ∃ p, Cycles b = {p} ∧ p.2 / p.1 ∈ Ioo 0 w_star) ∧
      ((Cycles b0).ncard = 1 ∧ ∃ p, Cycles b0 = {p} ∧ p.2 / p.1 ∈ Ioo 0 w_star) ∧
      (∀ b : ℝ, b0 < b → b < b_star →
        (Cycles b).ncard = 2 ∧
        ∃ p₁ p₂, p₁ ≠ p₂ ∧ p₁.2 / p₁.1 ∈ Ioo 0 w_star ∧ p₂.2 / p₂.1 ∈ Ioo w_star 1 ∧
          Cycles b = {p₁, p₂}) ∧
      ((Cycles b_star).ncard = 1 ∧
        Cycles b_star = {(S7 w_star / S8 w_star, w_star * S7 w_star / S8 w_star)}) ∧
      (∀ b : ℝ, b_star < b → (Cycles b).ncard = 0 ∧ Cycles b = ∅) := by
  intro S7 S8 f Q b0 Cycles
  obtain ⟨r1, r2, r3, r4, r5⟩ := PowerLaw26.five_regime_classification
  exact ⟨PowerLaw26.wStar, PowerLaw26.wStar_spec.1, PowerLaw26.wStar_spec.2,
    PowerLaw26.b0_lt_bStar, r1, r2, r3, r4, r5⟩

/-- **Theorem 5.4 (Complete Two-Step Jacobian Eigenvalue Classification and Nonlinear Instability):**
At every ordered positive prime two-cycle `(u, v)` (`0 < v < u`, `u = u² + b v⁶`, `v = v² + b u⁶`,
`w = v / u ∈ (0, 1)`):
1. The two-step map `G_b(x₀, x₁) = (x₀² + b x₁⁶, x₁² + b(x₀² + b x₁⁶)⁶)` is Fréchet differentiable
   at `![u, v]` with `2 × 2` Jacobian `J = !![2u, 6b v⁵; 12b u⁶, 2v + 36b²(uv)⁵]`, `det J = 4 u v > 0`,
   and `1 - trace J + det J = -(1 - w)² Q(w) / S_8(w)²`;
2. `J.charpoly = (X - μ_small)(X - μ_large)` with real distinct positive multipliers
   `0 < μ_small < μ_large` and `1 < 2 u < μ_large`, classified into:
   * **Saddle** (`0 < μ_small < 1 < μ_large`) when `0 < Q(w)` (`w ∈ (0, w_*)`),
   * **Nonhyperbolic fold** (`1 = μ_small < μ_large`) when `Q(w) = 0` (`w = w_*`, `b = b_*`),
   * **Repeller** (`1 < μ_small < μ_large`) when `Q(w) < 0` (`w ∈ (w_*, 1)`);
3. **Nonlinear Lyapunov instability across all regimes** (including at `b = b_*`): every `δ > 0`
   admits a positive perturbation `x₀ ∈ (0, ∞)²` within `δ` of `(u, v)` whose two-step orbit
   diverges to `+∞` in both coordinates. -/
theorem powerlaw_two_step_stability_and_instability (b u v : ℝ)
    (hb : 0 < b) (hv : 0 < v) (hvu : v < u)
    (h1 : u = u ^ 2 + b * v ^ 6) (h2 : v = v ^ 2 + b * u ^ 6) :
    let w : ℝ := v / u
    let S8 : ℝ := 1 + w + w^2 + w^3 + w^4 + w^5 + w^6 + w^7
    let Qw : ℝ :=
      w^12 + 2*w^11 + 2*w^10 - 5*w^8 - 14*w^7 - 28*w^6 - 14*w^5 - 5*w^4 + 2*w^2 + 2*w + 1
    let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x => ![x 0 ^ 2 + b * x 1 ^ 6, x 1 ^ 2 + b * (x 0 ^ 2 + b * x 1 ^ 6) ^ 6]
    let J_exp : Matrix (Fin 2) (Fin 2) ℝ :=
      !![2 * u, 6 * b * v ^ 5;
         12 * b * u ^ 6, 2 * v + 36 * b ^ 2 * (u * v) ^ 5]
    DifferentiableAt ℝ G ![u, v] ∧
    LinearMap.toMatrix' (fderiv ℝ G ![u, v]).toLinearMap = J_exp ∧
    J_exp.trace = 2 * (u + v) + 36 * b ^ 2 * (u * v) ^ 5 ∧
    J_exp.det = 4 * u * v ∧
    1 - J_exp.trace + J_exp.det = -((1 - w) ^ 2 * Qw / S8 ^ 2) ∧
    (∃ μ_small μ_large : ℝ,
      J_exp.charpoly = (Polynomial.X - Polynomial.C μ_small) * (Polynomial.X - Polynomial.C μ_large) ∧
      0 < μ_small ∧ μ_small < μ_large ∧
      1 < 2 * u ∧ 2 * u < μ_large ∧
      (0 < Qw → μ_small < 1) ∧
      (Qw = 0 → μ_small = 1) ∧
      (Qw < 0 → 1 < μ_small)) ∧
    (∀ δ > 0, ∃ x₀ : Fin 2 → ℝ,
      0 < x₀ 0 ∧ 0 < x₀ 1 ∧
      |x₀ 0 - u| < δ ∧ |x₀ 1 - v| < δ ∧
      Tendsto (fun k : ℕ => ((G^[k]) x₀) 0) atTop atTop ∧
      Tendsto (fun k : ℕ => ((G^[k]) x₀) 1) atTop atTop) := by
  intro w S8 Qw G J_exp
  have hu : 0 < u := lt_trans hv hvu
  obtain ⟨hw_mem, hu_eq, hv_eq, hb_eq⟩ := PowerLaw26.solves_imp_param hv hvu h1 h2
  have hf := PowerLaw26.hasFDerivAt_twoStepMap h1
  have hG_eq : G = PowerLaw26.twoStepMap b := rfl
  have hJ_eq : J_exp = PowerLaw26.twoStepJac b u v := rfl
  have hmat : LinearMap.toMatrix' (fderiv ℝ G ![u, v]).toLinearMap = J_exp := by
    rw [hG_eq, hf.fderiv, hJ_eq]
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  obtain ⟨htr, hdet⟩ := PowerLaw26.twoStepJac_trace_det b u v
  have hJ_param : J_exp = PowerLaw26.twoStepJac (PowerLaw26.branchF w)
      (PowerLaw26.uCoord w) (PowerLaw26.vCoord w) := by
    rw [hJ_eq, ← hu_eq, ← hv_eq, ← hb_eq]
  have hP1 : 1 - J_exp.trace + J_exp.det = -((1 - w) ^ 2 * Qw / S8 ^ 2) := by
    rw [hJ_param]
    exact PowerLaw26.charpoly_at_one_identity hw_mem
  obtain ⟨μs, μl, hchar, hs_pos, hsl, h12u, h2ul, hlt_imp, heq_imp, hgt_imp⟩ :=
    PowerLaw26.branch_multiplier_classification hw_mem
  rw [← hJ_param] at hchar
  rw [← hu_eq] at h12u h2ul
  have hQw_eq : Qw = PowerLaw26.Q w := rfl
  refine ⟨hG_eq ▸ hf.differentiableAt, hmat, hJ_eq ▸ htr, hJ_eq ▸ hdet, hP1,
    ⟨μs, μl, hchar, hs_pos, hsl, h12u, h2ul, ?_, ?_, ?_⟩,
    PowerLaw26.nonlinear_instability_all_prime_cycles hb hu hv h1 h2⟩
  · intro hQpos
    apply hlt_imp
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have h0 := PowerLaw26.wStar_spec.2
      rw [heq, ← hQw_eq] at h0; linarith
    · have hneg := PowerLaw26.Q_neg_of_gt_wStar hgt hw_mem.2.le
      rw [← hQw_eq] at hneg; linarith
  · intro hQzero
    exact heq_imp (PowerLaw26.wStar_unique hw_mem hQzero)
  · intro hQneg
    apply hgt_imp
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 := PowerLaw26.wStar_spec.2
      rw [← heq, ← hQw_eq] at h0; linarith
    · have hpos := PowerLaw26.Q_pos_of_lt_wStar hw_mem.1.le hlt
      rw [← hQw_eq] at hpos; linarith

end Case70AndPowerLawStatements
