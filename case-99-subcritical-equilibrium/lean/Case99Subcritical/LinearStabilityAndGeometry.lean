/-
# Linearized Jury Stability, Non-Projectivity Obstruction, and Log-Canonical Geometry of #99

This module proves for normalized Equation #99 (`y_{n+3} = (g y_{n+1} + y_n) / (b y_{n+2} + y_n)`,
`0 < g < 1`, `b > 0`, positive equilibrium `ȳ = (g + 1) / (b + 1)`):

1. **Non-Projectivity Obstruction (`0`-Homogeneity vs. `ℝP_+²`):**
   `F(λ z) = F(z)` (`λ > 0`) is homogeneous of degree `0` rather than `+1`, so `T(λ z) ≠ λ T(z)`
   for `λ ≠ 1`, consecutive ratios carry explicit scale `λ⁻¹`, and `T` does not descend to `ℝP_+²`
   (`T(λ z̄)` is not collinear with `T(z̄)` whenever `λ ≠ 1`).
2. **Simplex Log-Jacobian, Euler Row-Sum Zero, Exact `ℓ_1` Row Norm, & Log-Volume Contraction:**
   `T_log = log ∘ T ∘ exp` is smooth on `ℝ³` with companion Fréchet derivative whose bottom row is
   `[p_0 - q_0, p_1, -q_2]`, satisfying `DT_log(u) · 1 = (1, 1, 0)ᵀ`, exact bottom-row `ℓ_1` norm
   `2 max(g z_1 / (g z_1 + z_0), b z_2 / (b z_2 + z_0))`, equilibrium `ℓ_1` row norm
   `2 max(g / (g + 1), b / (b + 1))` (`> 1 ⟺ b > 1`), and exact log-Haar Jacobian determinant
   `det DT_log(u) = z_0 / (g z_1 + z_0) - z_0 / (b z_2 + z_0) ∈ (-1, 1)` everywhere.
3. **Exact Characteristic Polynomial & Complete Complex Jury Stability Classification:**
   Both `DT(z̄)` and `DT_log(ū)` equal the companion matrix `J_eq` with characteristic polynomial
   `P(λ) = λ³ + (b/(b+1)) λ² - (g/(g+1)) λ - (1/(g+1) - 1/(b+1))`.
   * Universal local asymptotic stability for `0 < b ≤ 1 + √2` (explaining the threshold of
     Camouzis & Ladas Conjecture 5.99.1(a)): all complex roots satisfy `‖λ‖ < 1` for all `0 < g < 1`.
   * Exact stability/instability curve for `b > 1 + √2` (Camouzis & Ladas (5.99.3) & Conjecture 5.99.2):
     with `g_crit(b) = ((1 + b) √(12 b² + 16 b + 5) - (2 b² + 9 b + 3)) / (2 (2 b² + 5 b + 1)) ∈ (0, 1)`,
     `(∀ λ : ℂ, P(λ) = 0 → ‖λ‖ < 1) ↔ g_crit(b) < g`, `g = g_crit(b)` produces a nonreal unit-circle
     eigenvalue pair `‖λ‖ = 1`, and `0 < g < g_crit(b)` produces a strictly unstable eigenvalue `‖λ‖ > 1`.
-/
import Case99Subcritical.Boundedness
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

open Filter Set Polynomial Matrix
open scoped Topology BigOperators

namespace Case99Subcritical

/-! ## 1. State Map, Logarithmic Conjugate, and Linear Functional Helpers -/

/-- Coordinate projection `(Fin 3 → ℝ) →L[ℝ] ℝ`. -/
abbrev projCLM (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j

/-- Continuous linear functional `h ↦ ∑ j : Fin 3, r j * h j` represented by row vector `r`. -/
def rowCLM (r : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin 3, r j • projCLM j

@[simp]
theorem rowCLM_apply (r h : Fin 3 → ℝ) :
    rowCLM r h = ∑ j : Fin 3, r j * h j := by
  simp [rowCLM, smul_eq_mul]

theorem rowCLM_single (r : Fin 3 → ℝ) (j : Fin 3) :
    rowCLM r (Pi.single j 1) = r j := by
  rw [rowCLM_apply, Fin.sum_univ_three]
  fin_cases j <;> simp

theorem hasFDerivAt_exp_coord (j : Fin 3) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (y j))
      (Real.exp (u j) • projCLM j) u := by
  have h1 : HasFDerivAt (projCLM j) (projCLM j) u := (projCLM j).hasFDerivAt
  have h2 : HasDerivAt Real.exp (Real.exp (projCLM j u)) (projCLM j u) :=
    Real.hasDerivAt_exp (u j)
  exact h2.comp_hasFDerivAt u h1

theorem hasFDerivAt_affine_exp (c₀ : ℝ) (c : Fin 3 → ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt
      (fun y : Fin 3 → ℝ => c₀ + c 0 * Real.exp (y 0) + c 1 * Real.exp (y 1) + c 2 * Real.exp (y 2))
      (rowCLM fun j => c j * Real.exp (u j)) u := by
  have e0 := (hasFDerivAt_exp_coord 0 u).const_mul (c 0)
  have e1 := (hasFDerivAt_exp_coord 1 u).const_mul (c 1)
  have e2 := (hasFDerivAt_exp_coord 2 u).const_mul (c 2)
  have hc := (((hasFDerivAt_const (c₀ : ℝ) u).add e0).add e1).add e2
  refine hc.congr_fderiv ?_
  ext h
  simp [rowCLM_apply, Fin.sum_univ_three, smul_eq_mul]
  ring

theorem isOpen_pos_octant : IsOpen {z : Fin 3 → ℝ | ∀ i : Fin 3, 0 < z i} := by
  have hEq : {z : Fin 3 → ℝ | ∀ i : Fin 3, 0 < z i} =
      ⋂ i : Fin 3, (fun z : Fin 3 → ℝ => z i) ⁻¹' Ioi (0 : ℝ) := by
    ext z; simp
  rw [hEq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)

/-- Three-dimensional companion state map `T(z_0, z_1, z_2) = (z_1, z_2, (g z_1 + z_0) / (b z_2 + z_0))`. -/
def case99StateMap (g b : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 1, z 2, case99Step g b (z 0) (z 1) (z 2)]

/-- Logarithmic conjugate `T_log(u) = (u_1, u_2, log((g e^{u_1} + e^{u_0}) / (b e^{u_2} + e^{u_0})))`. -/
def case99LogMap (g b : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, u 2, Real.log (case99Step g b (Real.exp (u 0)) (Real.exp (u 1)) (Real.exp (u 2)))]

theorem case99StateMap_pos {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
    (z : Fin 3 → ℝ) (hz : ∀ i, 0 < z i) : ∀ i, 0 < case99StateMap g b z i := by
  intro i
  fin_cases i
  · exact hz 1
  · exact hz 2
  · dsimp [case99StateMap, case99Step]
    have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
    positivity

theorem case99StateMap_contDiffOn {g b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ 1 (case99StateMap g b) {z | ∀ i, 0 < z i} := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact (projCLM 1).contDiff.contDiffOn
  · exact (projCLM 2).contDiff.contDiffOn
  · dsimp [case99StateMap, case99Step]
    have hc0 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => z 0) {z | ∀ i, 0 < z i} :=
      (projCLM 0).contDiff.contDiffOn
    have hc1 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => z 1) {z | ∀ i, 0 < z i} :=
      (projCLM 1).contDiff.contDiffOn
    have hc2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => z 2) {z | ∀ i, 0 < z i} :=
      (projCLM 2).contDiff.contDiffOn
    have hnum : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => g * z 1 + z 0) {z | ∀ i, 0 < z i} :=
      (contDiffOn_const.mul hc1).add hc0
    have hden : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => b * z 2 + z 0) {z | ∀ i, 0 < z i} :=
      (contDiffOn_const.mul hc2).add hc0
    exact hnum.div hden fun z hz => by
      have h0 := hz 0; have h2 := hz 2
      exact (by positivity : 0 < b * z 2 + z 0).ne'

theorem case99StateMap_fixed {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    case99StateMap g b (fun _ => case99Equilibrium g b) =
      fun _ => case99Equilibrium g b := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · dsimp [case99StateMap, case99Step]
    exact ((case99Equilibrium_iff hg hb _ (case99Equilibrium_pos hg hb)).mpr rfl).symm

theorem case99StateMap_orbit_iterate {g b : ℝ} {y : ℕ → ℝ}
    (hy : IsPositiveCase99Orbit g b y) (n : ℕ) :
    (case99StateMap g b)^[n] ![y 0, y 1, y 2] = ![y n, y (n + 1), y (n + 2)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    fin_cases i
    · rfl
    · rfl
    · simp [case99StateMap, hy.2 n, Nat.add_assoc]

/-! ## 2. Non-Projectivity Obstruction (`0`-Homogeneity vs. `ℝP_+²`) -/

/-- **Non-Projectivity Obstruction:**
1. `F(λ z) = F(z)` for every `λ ≠ 0` (`0`-homogeneity);
2. `T(λ z) = ![λ z_1, λ z_2, F(z)] ≠ λ • T(z)` whenever `λ > 0`, `λ ≠ 1`, and `z ∈ (0, ∞)³`;
3. Consecutive ratios scale inversely with `λ`: `(T(λ z))_2 / (T(λ z))_1 = λ⁻¹ * ((T z)_2 / (T z)_1)`;
4. `T` fails to preserve rays (`ℝP_+²`): at `z̄ = (ȳ, ȳ, ȳ)` and any `λ > 0` with `λ ≠ 1`, there is no
   scalar `μ` such that `T(λ • z̄) = μ • T(z̄)`. -/
theorem case99_non_projectivity {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    {z : Fin 3 → ℝ} (hz : ∀ i, 0 < z i) :
    case99Step g b (lam * z 0) (lam * z 1) (lam * z 2) = case99Step g b (z 0) (z 1) (z 2) ∧
    case99StateMap g b (lam • z) ≠ lam • case99StateMap g b z ∧
    case99StateMap g b (lam • z) 2 / case99StateMap g b (lam • z) 1 =
      lam⁻¹ * (case99StateMap g b z 2 / case99StateMap g b z 1) ∧
    (¬ ∃ μ : ℝ, case99StateMap g b (lam • fun _ => case99Equilibrium g b) =
        μ • case99StateMap g b (fun _ => case99Equilibrium g b)) := by
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
  have hden : b * z 2 + z 0 ≠ 0 := (by positivity : 0 < b * z 2 + z 0).ne'
  have hF0 : case99Step g b (lam * z 0) (lam * z 1) (lam * z 2) =
      case99Step g b (z 0) (z 1) (z 2) := by
    unfold case99Step
    have hden_lam : b * (lam * z 2) + lam * z 0 = lam * (b * z 2 + z 0) := by ring
    have hnum_lam : g * (lam * z 1) + lam * z 0 = lam * (g * z 1 + z 0) := by ring
    rw [hnum_lam, hden_lam, mul_div_mul_left _ _ hlam.ne']
  have hF_pos : 0 < case99Step g b (z 0) (z 1) (z 2) := by
    unfold case99Step; positivity
  refine ⟨hF0, ?_, ?_, ?_⟩
  · intro heq
    have h2eq := congrFun heq 2
    dsimp [case99StateMap] at h2eq
    rw [hF0] at h2eq
    have : (lam - 1) * case99Step g b (z 0) (z 1) (z 2) = 0 := by linear_combination -h2eq
    rcases mul_eq_zero.mp this with h1' | h2'
    · exact hlam1 (sub_eq_zero.mp h1')
    · exact hF_pos.ne' h2'
  · dsimp [case99StateMap]
    rw [hF0]
    field_simp [hlam.ne', h1.ne']
  · rintro ⟨μ, hμ⟩
    let ybar := case99Equilibrium g b
    have hybar : 0 < ybar := case99Equilibrium_pos hg hb
    have hfix := case99StateMap_fixed hg hb
    have h0_eq := congrFun hμ 0
    have h2_eq := congrFun hμ 2
    rw [hfix] at h0_eq h2_eq
    dsimp [case99StateMap] at h0_eq h2_eq
    have hstep_bar : case99Step g b (lam * ybar) (lam * ybar) (lam * ybar) = ybar := by
      unfold case99Step
      have h1_bar := (case99Equilibrium_iff hg hb ybar hybar).mpr rfl
      have hden_b : b * (lam * ybar) + lam * ybar = lam * (b * ybar + ybar) := by ring
      have hnum_b : g * (lam * ybar) + lam * ybar = lam * (g * ybar + ybar) := by ring
      rw [hnum_b, hden_b, mul_div_mul_left _ _ hlam.ne', ← h1_bar]
    rw [hstep_bar] at h2_eq
    change lam * ybar = μ * ybar at h0_eq
    change ybar = μ * ybar at h2_eq
    have hμ1 : μ = 1 := mul_right_cancel₀ hybar.ne' (by linarith)
    have hlam_eq : lam = 1 := mul_right_cancel₀ hybar.ne' (by linarith)
    exact hlam1 hlam_eq

/-! ## 3. Simplex Log-Jacobian, Euler Row-Sum Zero, Exact `ℓ_1` Norm, & Log-Volume Contraction -/

/-- Exact bottom-row vector `[p_0 - q_0, p_1, -q_2]` of `D T_log(u)` evaluated at `z = exp u`. -/
def case99LogJacRow (g b : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let num := g * z 1 + z 0
  let den := b * z 2 + z 0
  ![z 0 / num - z 0 / den, g * z 1 / num, -(b * z 2 / den)]

/-- Explicit `3 × 3` matrix of `D T_log(u)` at `z = exp u`. -/
def case99LogJacMatrix (g b : ℝ) (z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := case99LogJacRow g b z
  !![0, 1, 0;
     0, 0, 1;
     r 0, r 1, r 2]

theorem hasFDerivAt_case99LogMap {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (u : Fin 3 → ℝ) :
    let z : Fin 3 → ℝ := fun j => Real.exp (u j)
    HasFDerivAt (case99LogMap g b)
      (ContinuousLinearMap.pi ![projCLM 1, projCLM 2, rowCLM (case99LogJacRow g b z)]) u := by
  intro z
  have hz : ∀ j, 0 < z j := fun j => Real.exp_pos (u j)
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
  have hNum : 0 < 0 + 1 * z 0 + g * z 1 + 0 * z 2 := by positivity
  have hDen : 0 < 0 + 1 * z 0 + 0 * z 1 + b * z 2 := by positivity
  have hdNum := (hasFDerivAt_affine_exp 0 ![1, g, 0] u).log hNum.ne'
  have hdDen := (hasFDerivAt_affine_exp 0 ![1, 0, b] u).log hDen.ne'
  have hEq2 : (fun y => case99LogMap g b y 2) =
      fun y : Fin 3 → ℝ =>
        Real.log (0 + 1 * Real.exp (y 0) + g * Real.exp (y 1) + 0 * Real.exp (y 2)) -
        Real.log (0 + 1 * Real.exp (y 0) + 0 * Real.exp (y 1) + b * Real.exp (y 2)) := by
    ext y
    dsimp [case99LogMap, case99Step]
    have hy0 := Real.exp_pos (y 0); have hy1 := Real.exp_pos (y 1); have hy2 := Real.exp_pos (y 2)
    rw [Real.log_div (by positivity) (by positivity)]
    congr 2 <;> ring
  have hrow2 : HasFDerivAt (fun y => case99LogMap g b y 2) (rowCLM (case99LogJacRow g b z)) u := by
    rw [hEq2]
    refine (hdNum.sub hdDen).congr_fderiv ?_
    ext h
    simp [rowCLM_apply, Fin.sum_univ_three, case99LogJacRow, z, div_eq_inv_mul]
    ring
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact (projCLM 1).hasFDerivAt
  · exact (projCLM 2).hasFDerivAt
  · exact hrow2

/-- Algebraic identity `|q - p| + p + q = 2 * max p q` for all `p, q : ℝ`. -/
theorem abs_sub_add_add_eq_two_max (p q : ℝ) :
    |q - p| + p + q = 2 * max p q := by
  rcases le_total p q with hpq | hqp
  · rw [abs_of_nonneg (by linarith), max_eq_right hpq]; ring
  · rw [abs_of_nonpos (by linarith), max_eq_left hqp]; ring

/-- **Euler Row-Sum Zero, Exact `ℓ_1` Simplex Norm, and Log-Volume Contraction:**
At every `u : Fin 3 → ℝ` (with `z_j = exp(u_j)`):
1. `T_log` is differentiable at `u` with Fréchet derivative matrix `case99LogJacMatrix g b z`;
2. Euler row-sum zero: `(fderiv ℝ (case99LogMap g b) u) (fun _ => 1) = ![1, 1, 0]` and
   `∑ j, ∂_j (T_log)_2(u) = 0`;
3. Exact `ℓ_1` row-3 norm: `∑ j, |∂_j (T_log)_2(u)| = 2 * max (g z_1 / (g z_1 + z_0)) (b z_2 / (b z_2 + z_0)) < 2`;
4. Exact log-volume determinant:
   `det (DT_log(u)) = z_0 / (g z_1 + z_0) - z_0 / (b z_2 + z_0) ∈ (-1, 1)`. -/
theorem case99_log_jacobian_identities {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (u : Fin 3 → ℝ) :
    let z : Fin 3 → ℝ := fun j => Real.exp (u j)
    let p₁ := g * z 1 / (g * z 1 + z 0)
    let q₂ := b * z 2 / (b * z 2 + z 0)
    let J : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
      (fderiv ℝ (fun y => case99LogMap g b y i) u) (Pi.single j 1)
    DifferentiableAt ℝ (case99LogMap g b) u ∧
    J = case99LogJacMatrix g b z ∧
    (fderiv ℝ (case99LogMap g b) u) (fun _ => 1) = ![1, 1, 0] ∧
    (∑ j : Fin 3, J 2 j = 0) ∧
    (∑ j : Fin 3, |J 2 j| = 2 * max p₁ q₂) ∧
    2 * max p₁ q₂ < 2 ∧
    J.det = z 0 / (g * z 1 + z 0) - z 0 / (b * z 2 + z 0) ∧
    -1 < J.det ∧ J.det < 1 := by
  intro z p₁ q₂ J
  have hz : ∀ j, 0 < z j := fun j => Real.exp_pos (u j)
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
  have hnum : 0 < g * z 1 + z 0 := by positivity
  have hden : 0 < b * z 2 + z 0 := by positivity
  have hd := hasFDerivAt_case99LogMap hg hb u
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun y => case99LogMap g b y i)
      (![projCLM 1, projCLM 2, rowCLM (case99LogJacRow g b z)] i) u :=
    hasFDerivAt_pi.mp hd
  have hJi : ∀ i j : Fin 3, J i j =
      (![projCLM 1, projCLM 2, rowCLM (case99LogJacRow g b z)] i) (Pi.single j 1) := by
    intro i j
    dsimp [J]
    rw [(hcoord i).fderiv]
  have hJ_eq : J = case99LogJacMatrix g b z := by
    ext i j
    rw [hJi]
    fin_cases i <;> fin_cases j <;> simp [case99LogJacMatrix, projCLM, Fin.sum_univ_three]
  have hp1_pos : 0 < p₁ := div_pos (by positivity) hnum
  have hq2_pos : 0 < q₂ := div_pos (by positivity) hden
  have hp1_lt1 : p₁ < 1 := (div_lt_one hnum).mpr (by linarith)
  have hq2_lt1 : q₂ < 1 := (div_lt_one hden).mpr (by linarith)
  have hp0_eq : z 0 / (g * z 1 + z 0) - z 0 / (b * z 2 + z 0) = q₂ - p₁ := by
    dsimp [p₁, q₂]
    field_simp [hnum.ne', hden.ne']
    ring
  have hrow_sum : ∑ j : Fin 3, J 2 j = 0 := by
    rw [hJ_eq, Fin.sum_univ_three]
    simp only [case99LogJacMatrix, case99LogJacRow, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    rw [hp0_eq]
    dsimp [p₁, q₂]
    ring
  have hfderiv_ones : (fderiv ℝ (case99LogMap g b) u) (fun _ => 1) = ![1, 1, 0] := by
    rw [hd.fderiv]
    ext i
    fin_cases i
    · simp [projCLM]
    · simp [projCLM]
    · simp [rowCLM_apply, Fin.sum_univ_three, case99LogJacRow]
      rw [hp0_eq]
      dsimp [p₁, q₂]
      ring
  have hl1_eq : ∑ j : Fin 3, |J 2 j| = 2 * max p₁ q₂ := by
    rw [hJ_eq, Fin.sum_univ_three]
    simp only [case99LogJacMatrix, case99LogJacRow, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    change |z 0 / (g * z 1 + z 0) - z 0 / (b * z 2 + z 0)| + |p₁| + |-q₂| = 2 * max p₁ q₂
    rw [hp0_eq, abs_neg, abs_of_pos hp1_pos, abs_of_pos hq2_pos]
    exact abs_sub_add_add_eq_two_max p₁ q₂
  have hmax_lt1 : 2 * max p₁ q₂ < 2 := by
    have : max p₁ q₂ < 1 := max_lt hp1_lt1 hq2_lt1
    linarith
  have hdet : J.det = z 0 / (g * z 1 + z 0) - z 0 / (b * z 2 + z 0) := by
    rw [hJ_eq, Matrix.det_fin_three]
    simp only [case99LogJacMatrix, case99LogJacRow, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    ring
  have hp0_0 : 0 < z 0 / (g * z 1 + z 0) := div_pos h0 hnum
  have hp0_1 : z 0 / (g * z 1 + z 0) < 1 := (div_lt_one hnum).mpr (by linarith [mul_pos hg h1])
  have hq0_0 : 0 < z 0 / (b * z 2 + z 0) := div_pos h0 hden
  have hq0_1 : z 0 / (b * z 2 + z 0) < 1 := (div_lt_one hden).mpr (by linarith [mul_pos hb h2])
  refine ⟨hd.differentiableAt, hJ_eq, hfderiv_ones, hrow_sum, hl1_eq, hmax_lt1, hdet, ?_, ?_⟩ <;>
    (rw [hdet]; linarith)

/-! ## 4. Equilibrium Linearization & Complete Complex Jury Stability Classification -/

/-- Explicit companion Jacobian matrix `J_eq(g, b)` at the positive equilibrium `ȳ = (g+1)/(b+1)`. -/
def case99EqJacMatrix (g b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     0, 0, 1;
     1 / (g + 1) - 1 / (b + 1), g / (g + 1), -(b / (b + 1))]

/-- Both the Euclidean state map `T` at `(ȳ, ȳ, ȳ)` and its logarithmic conjugate `T_log` at
`(ln ȳ, ln ȳ, ln ȳ)` have the exact same Fréchet derivative matrix `case99EqJacMatrix g b`, whose
characteristic polynomial is `X³ + (b/(b+1)) X² - (g/(g+1)) X - (1/(g+1) - 1/(b+1))`. -/
theorem case99_equilibrium_linearization {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    let ybar := case99Equilibrium g b
    let zbar : Fin 3 → ℝ := fun _ => ybar
    let ubar : Fin 3 → ℝ := fun _ => Real.log ybar
    let L_eq : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.toLin' (case99EqJacMatrix g b))
    HasFDerivAt (case99StateMap g b) L_eq zbar ∧
    HasFDerivAt (case99LogMap g b) L_eq ubar ∧
    (case99EqJacMatrix g b).charpoly =
      X ^ 3 + C (b / (b + 1)) * X ^ 2 - C (g / (g + 1)) * X -
        C (1 / (g + 1) - 1 / (b + 1)) := by
  intro ybar zbar ubar L_eq
  have hybar : 0 < ybar := case99Equilibrium_pos hg hb
  have hg1 : 0 < g + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hexp_ubar : (fun j : Fin 3 => Real.exp (ubar j)) = zbar := by
    ext j; exact Real.exp_log hybar
  let r_eq : Fin 3 → ℝ := ![1 / (g + 1) - 1 / (b + 1), g / (g + 1), -(b / (b + 1))]
  have hL_eq_pi : L_eq = ContinuousLinearMap.pi ![projCLM 1, projCLM 2, rowCLM r_eq] := by
    ext h i
    fin_cases i <;>
      simp [L_eq, r_eq, rowCLM_apply, case99EqJacMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hexp_pt : ∀ j : Fin 3, Real.exp (ubar j) = ybar := fun _ => Real.exp_log hybar
  -- 1. Logarithmic derivative at `ubar`
  have hd_log_raw := hasFDerivAt_case99LogMap hg hb ubar
  have hd_log : HasFDerivAt (case99LogMap g b) L_eq ubar := by
    rw [hL_eq_pi]
    refine hd_log_raw.congr_fderiv ?_
    ext h i
    fin_cases i
    · rfl
    · rfl
    · simp [rowCLM_apply, Fin.sum_univ_three, case99LogJacRow, hexp_pt, r_eq]
      field_simp [hybar.ne', hg1.ne', hb1.ne']
  -- 2. Euclidean derivative at `zbar` via `exp (log fN - log fD)` on the open positive octant
  have hd_euc : HasFDerivAt (case99StateMap g b) L_eq zbar := by
    rw [hL_eq_pi]
    let fN : (Fin 3 → ℝ) → ℝ := fun z => g * z 1 + z 0
    let fD : (Fin 3 → ℝ) → ℝ := fun z => b * z 2 + z 0
    have hfN : HasFDerivAt fN (rowCLM ![1, g, 0]) zbar := by
      have p0 : HasFDerivAt (fun z : Fin 3 → ℝ => z 0) (projCLM 0) zbar := (projCLM 0).hasFDerivAt
      have p1 : HasFDerivAt (fun z : Fin 3 → ℝ => g * z 1) (g • projCLM 1) zbar :=
        ((projCLM 1).hasFDerivAt (x := zbar)).const_mul g
      refine (p1.add p0).congr_fderiv ?_
      ext h; simp [rowCLM_apply, Fin.sum_univ_three, smul_eq_mul]; ring
    have hfD : HasFDerivAt fD (rowCLM ![1, 0, b]) zbar := by
      have p0 : HasFDerivAt (fun z : Fin 3 → ℝ => z 0) (projCLM 0) zbar := (projCLM 0).hasFDerivAt
      have p2 : HasFDerivAt (fun z : Fin 3 → ℝ => b * z 2) (b • projCLM 2) zbar :=
        ((projCLM 2).hasFDerivAt (x := zbar)).const_mul b
      refine (p2.add p0).congr_fderiv ?_
      ext h; simp [rowCLM_apply, Fin.sum_univ_three, smul_eq_mul]; ring
    have hfN_zbar : fN zbar = (g + 1) * ybar := by dsimp [fN, zbar]; ring
    have hfD_zbar : fD zbar = (b + 1) * ybar := by dsimp [fD, zbar]; ring
    have hfN_pos : 0 < fN zbar := by rw [hfN_zbar]; positivity
    have hfD_pos : 0 < fD zbar := by rw [hfD_zbar]; positivity
    have hlog_quot : HasFDerivAt (fun z => Real.log (fN z) - Real.log (fD z))
        ((fN zbar)⁻¹ • rowCLM ![1, g, 0] - (fD zbar)⁻¹ • rowCLM ![1, 0, b]) zbar :=
      (hfN.log hfN_pos.ne').sub (hfD.log hfD_pos.ne')
    let y0 := Real.log (fN zbar) - Real.log (fD zbar)
    have hexp_y0 : Real.exp y0 = ybar := by
      dsimp [y0]
      rw [Real.exp_sub, Real.exp_log hfN_pos, Real.exp_log hfD_pos, hfN_zbar, hfD_zbar]
      dsimp [ybar, case99Equilibrium]
      field_simp [hb1.ne', hybar.ne']
    have hexp_comp : HasFDerivAt (Real.exp ∘ fun z => Real.log (fN z) - Real.log (fD z))
        (Real.exp y0 • ((fN zbar)⁻¹ • rowCLM ![1, g, 0] - (fD zbar)⁻¹ • rowCLM ![1, 0, b])) zbar :=
      (Real.hasDerivAt_exp y0).comp_hasFDerivAt zbar hlog_quot
    have hev : (fun z => case99StateMap g b z 2) =ᶠ[𝓝 zbar]
        (Real.exp ∘ fun z => Real.log (fN z) - Real.log (fD z)) := by
      refine Filter.eventuallyEq_of_mem (isOpen_pos_octant.mem_nhds fun _ => hybar) ?_
      intro z hz
      have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2
      have hNz : 0 < fN z := by dsimp [fN]; positivity
      have hDz : 0 < fD z := by dsimp [fD]; positivity
      dsimp [Function.comp_def, case99StateMap, case99Step, fN, fD]
      rw [Real.exp_sub, Real.exp_log hNz, Real.exp_log hDz]
    have hd2 : HasFDerivAt (fun z => case99StateMap g b z 2) (rowCLM r_eq) zbar := by
      refine (hexp_comp.congr_of_eventuallyEq hev).congr_fderiv ?_
      ext h
      simp [rowCLM_apply, Fin.sum_univ_three, smul_eq_mul, hexp_y0, hfN_zbar, hfD_zbar, r_eq]
      field_simp [hg1.ne', hb1.ne', hybar.ne']
      ring
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact (projCLM 1).hasFDerivAt
    · exact (projCLM 2).hasFDerivAt
    · exact hd2
  -- 3. Characteristic polynomial
  refine ⟨hd_euc, hd_log, ?_⟩
  unfold Matrix.charpoly Matrix.charmatrix
  rw [Matrix.det_fin_three]
  simp only [case99EqJacMatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, ↓reduceIte, Fin.isValue,
    (show (0 : Fin 3) ≠ 1 by decide), (show (0 : Fin 3) ≠ 2 by decide),
    (show (1 : Fin 3) ≠ 0 by decide), (show (1 : Fin 3) ≠ 2 by decide),
    (show (2 : Fin 3) ≠ 0 by decide), (show (2 : Fin 3) ≠ 1 by decide),
    map_zero, map_one, map_neg, map_sub]
  ring

/-- Schur–Cohn / Jury lemma for real quadratics `z² + β z + γ = 0` over `ℂ`. -/
theorem norm_lt_one_of_quadratic_roots {β γ : ℝ}
    (hγ1 : γ < 1) (hp : 0 < 1 + β + γ) (hm : 0 < 1 - β + γ)
    {z : ℂ} (hz : z ^ 2 + (β : ℂ) * z + (γ : ℂ) = 0) :
    ‖z‖ < 1 := by
  have hre : z.re ^ 2 - z.im ^ 2 + β * z.re + γ = 0 := by
    have h := congrArg Complex.re hz
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re] at h
    linarith
  have him : (2 * z.re + β) * z.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im] at h
    linarith
  have hnsq : Complex.normSq z < 1 := by
    rw [Complex.normSq_apply]
    rcases mul_eq_zero.mp him with htwo | hy0
    · have hx : z.re = -β / 2 := by linarith
      have hsum : z.re * z.re + z.im * z.im = γ := by
        rw [hx] at hre ⊢; linarith
      linarith
    · rw [hy0] at hre ⊢
      have hx1 : z.re < 1 := by
        by_contra hge
        replace hge := not_lt.mp hge
        have hid : (z.re - 1) * (z.re - γ) + (1 + β + γ) * z.re =
            z.re ^ 2 - 0 ^ 2 + β * z.re + γ := by ring
        have hnn : 0 ≤ (z.re - 1) * (z.re - γ) := mul_nonneg (by linarith) (by linarith)
        have hpos : 0 < (1 + β + γ) * z.re := mul_pos hp (by linarith)
        linarith
      have hxm1 : -1 < z.re := by
        by_contra hle
        replace hle := not_lt.mp hle
        have hid : (z.re + 1) * (z.re + γ) - (1 - β + γ) * z.re =
            z.re ^ 2 - 0 ^ 2 + β * z.re + γ := by ring
        have hnn : 0 ≤ (z.re + 1) * (z.re + γ) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have hpos : 0 < -(1 - β + γ) * z.re := by nlinarith
        linarith
      nlinarith [mul_pos (show 0 < 1 - z.re by linarith) (show 0 < 1 + z.re by linarith)]
  have hsq : ‖z‖ ^ 2 < 1 := by rwa [← Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem quadratic_all_roots_lt_one_imp_gamma_lt_one {β γ : ℝ}
    (hall : ∀ z : ℂ, z ^ 2 + (β : ℂ) * z + (γ : ℂ) = 0 → ‖z‖ < 1) :
    γ < 1 := by
  by_cases hdisc : 0 ≤ β ^ 2 - 4 * γ
  · obtain ⟨d, hd_def⟩ : ∃ d, d = Real.sqrt (β ^ 2 - 4 * γ) := ⟨_, rfl⟩
    have hd_sq : d ^ 2 = β ^ 2 - 4 * γ := by rw [hd_def]; exact Real.sq_sqrt hdisc
    let r1 : ℝ := (-β + d) / 2
    let r2 : ℝ := (-β - d) / 2
    have hr1_real : r1 ^ 2 + β * r1 + γ = 0 := by dsimp [r1]; linear_combination hd_sq / 4
    have hr2_real : r2 ^ 2 + β * r2 + γ = 0 := by dsimp [r2]; linear_combination hd_sq / 4
    have hr1_root : (r1 : ℂ) ^ 2 + (β : ℂ) * (r1 : ℂ) + (γ : ℂ) = 0 := by exact_mod_cast hr1_real
    have hr2_root : (r2 : ℂ) ^ 2 + (β : ℂ) * (r2 : ℂ) + (γ : ℂ) = 0 := by exact_mod_cast hr2_real
    have hn1 : |r1| < 1 := by simpa using hall (r1 : ℂ) hr1_root
    have hn2 : |r2| < 1 := by simpa using hall (r2 : ℂ) hr2_root
    have hprod : r1 * r2 = γ := by dsimp [r1, r2]; linear_combination -hd_sq / 4
    have habs_γ : |γ| < 1 := by
      rw [← hprod, abs_mul]
      calc |r1| * |r2| < 1 * 1 := mul_lt_mul'' hn1 hn2 (abs_nonneg _) (abs_nonneg _)
        _ = 1 := mul_one 1
    exact (abs_lt.mp habs_γ).2
  · push Not at hdisc
    obtain ⟨y, hy_def⟩ : ∃ y, y = Real.sqrt (4 * γ - β ^ 2) / 2 := ⟨_, rfl⟩
    have hy_sq : y ^ 2 = γ - β ^ 2 / 4 := by
      rw [hy_def, div_pow, Real.sq_sqrt (by linarith)]
      ring
    let z0 : ℂ := ⟨-β / 2, y⟩
    have hz0_root : z0 ^ 2 + (β : ℂ) * z0 + (γ : ℂ) = 0 := by
      apply Complex.ext
      · simp [z0, sq, Complex.add_re, Complex.mul_re]; linear_combination -hy_sq
      · simp [z0, sq, Complex.add_im, Complex.mul_im]; ring
    have hn0 : ‖z0‖ < 1 := hall z0 hz0_root
    have hnsq : ‖z0‖ ^ 2 = γ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [z0]
      linear_combination hy_sq
    nlinarith [norm_nonneg z0]

theorem quadratic_unit_root_of_gamma_eq_one {β γ : ℝ}
    (hγ1 : γ = 1) (hp : 0 < 1 + β + γ) (hm : 0 < 1 - β + γ) :
    ∃ z : ℂ, z ^ 2 + (β : ℂ) * z + (γ : ℂ) = 0 ∧ ‖z‖ = 1 ∧ z.im ≠ 0 := by
  have hβ_lt : β ^ 2 < 4 * γ := by nlinarith
  obtain ⟨y, hy_def⟩ : ∃ y, y = Real.sqrt (4 * γ - β ^ 2) / 2 := ⟨_, rfl⟩
  have hy_pos : 0 < y := by
    rw [hy_def]; exact div_pos (Real.sqrt_pos.mpr (by linarith)) zero_lt_two
  have hy_sq : y ^ 2 = γ - β ^ 2 / 4 := by
    rw [hy_def, div_pow, Real.sq_sqrt (by linarith)]; ring
  let z0 : ℂ := ⟨-β / 2, y⟩
  have hz0_root : z0 ^ 2 + (β : ℂ) * z0 + (γ : ℂ) = 0 := by
    apply Complex.ext
    · simp [z0, sq, Complex.add_re, Complex.mul_re]; linear_combination -hy_sq
    · simp [z0, sq, Complex.add_im, Complex.mul_im]; ring
  have hnsq : ‖z0‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [z0]; rw [← hγ1]; linear_combination hy_sq
  have hnorm1 : ‖z0‖ = 1 := by nlinarith [norm_nonneg z0]
  exact ⟨z0, hz0_root, hnorm1, hy_pos.ne'⟩

theorem quadratic_unstable_root_of_one_lt_gamma {β γ : ℝ} (hγ : 1 < γ) :
    ∃ z : ℂ, z ^ 2 + (β : ℂ) * z + (γ : ℂ) = 0 ∧ 1 < ‖z‖ := by
  by_cases hdisc : 0 ≤ β ^ 2 - 4 * γ
  · obtain ⟨d, hd_def⟩ : ∃ d, d = Real.sqrt (β ^ 2 - 4 * γ) := ⟨_, rfl⟩
    have hd_sq : d ^ 2 = β ^ 2 - 4 * γ := by rw [hd_def]; exact Real.sq_sqrt hdisc
    let r1 : ℝ := (-β + d) / 2
    let r2 : ℝ := (-β - d) / 2
    have hr1_real : r1 ^ 2 + β * r1 + γ = 0 := by dsimp [r1]; linear_combination hd_sq / 4
    have hr2_real : r2 ^ 2 + β * r2 + γ = 0 := by dsimp [r2]; linear_combination hd_sq / 4
    have hr1_root : (r1 : ℂ) ^ 2 + (β : ℂ) * (r1 : ℂ) + (γ : ℂ) = 0 := by exact_mod_cast hr1_real
    have hr2_root : (r2 : ℂ) ^ 2 + (β : ℂ) * (r2 : ℂ) + (γ : ℂ) = 0 := by exact_mod_cast hr2_real
    have hprod : r1 * r2 = γ := by dsimp [r1, r2]; linear_combination -hd_sq / 4
    by_cases h1_gt : 1 < |r1|
    · exact ⟨(r1 : ℂ), hr1_root, by simpa using h1_gt⟩
    · replace h1_gt := not_lt.mp h1_gt
      have h2_gt : 1 < |r2| := by
        by_contra h2_le
        replace h2_le := not_lt.mp h2_le
        have habs : |r1 * r2| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg r1, abs_nonneg r2]
        rw [hprod] at habs
        linarith [le_abs_self γ]
      exact ⟨(r2 : ℂ), hr2_root, by simpa using h2_gt⟩
  · push Not at hdisc
    obtain ⟨y, hy_def⟩ : ∃ y, y = Real.sqrt (4 * γ - β ^ 2) / 2 := ⟨_, rfl⟩
    have hy_sq : y ^ 2 = γ - β ^ 2 / 4 := by
      rw [hy_def, div_pow, Real.sq_sqrt (by linarith)]; ring
    let z0 : ℂ := ⟨-β / 2, y⟩
    have hz0_root : z0 ^ 2 + (β : ℂ) * z0 + (γ : ℂ) = 0 := by
      apply Complex.ext
      · simp [z0, sq, Complex.add_re, Complex.mul_re]; linear_combination -hy_sq
      · simp [z0, sq, Complex.add_im, Complex.mul_im]; ring
    have hnsq : ‖z0‖ ^ 2 = γ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [z0]; linear_combination hy_sq
    have hgt1 : 1 < ‖z0‖ := by nlinarith [norm_nonneg z0]
    exact ⟨z0, hz0_root, hgt1⟩

/-- Cleared-denominator Jury `(J4)` polynomial
`N_{J4}(g, b) = (2 b² + 5 b + 1) g² + (2 b² + 9 b + 3) g + (1 + 2 b - b²)`. -/
def case99JuryPoly (g b : ℝ) : ℝ :=
  (2 * b ^ 2 + 5 * b + 1) * g ^ 2 + (2 * b ^ 2 + 9 * b + 3) * g + (1 + 2 * b - b ^ 2)

/-- Camouzis & Ladas (2008, eq. (5.99.3), p. 279) critical stability curve for `b > 1 + √2`. -/
def case99CritCurve (b : ℝ) : ℝ :=
  ((1 + b) * Real.sqrt (12 * b ^ 2 + 16 * b + 5) - (2 * b ^ 2 + 9 * b + 3)) /
    (2 * (2 * b ^ 2 + 5 * b + 1))

/-- Characteristic polynomial evaluation on `ℂ`. -/
def case99CharEvalC (g b : ℝ) (z : ℂ) : ℂ :=
  z ^ 3 + ((b / (b + 1) : ℝ) : ℂ) * z ^ 2 -
    ((g / (g + 1) : ℝ) : ℂ) * z - ((1 / (g + 1) - 1 / (b + 1) : ℝ) : ℂ)

/-- **Exact Complex Jury Trichotomy of `case99CharEvalC g b` via Discrete Orlando Factorization:**
For all `0 < g < 1` and `b > 0`:
1. `(∀ z : ℂ, case99CharEvalC g b z = 0 → ‖z‖ < 1) ↔ 0 < case99JuryPoly g b`;
2. If `case99JuryPoly g b = 0`, there exists a nonreal root `z : ℂ` with `‖z‖ = 1` and `z.im ≠ 0`;
3. If `case99JuryPoly g b < 0`, there exists a root `z : ℂ` with `1 < ‖z‖`. -/
theorem case99_charpoly_trichotomy {g b : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b) :
    ((∀ z : ℂ, case99CharEvalC g b z = 0 → ‖z‖ < 1) ↔ 0 < case99JuryPoly g b) ∧
    (case99JuryPoly g b = 0 → ∃ z : ℂ, case99CharEvalC g b z = 0 ∧ ‖z‖ = 1 ∧ z.im ≠ 0) ∧
    (case99JuryPoly g b < 0 → ∃ z : ℂ, case99CharEvalC g b z = 0 ∧ 1 < ‖z‖) := by
  let a1 := b / (b + 1)
  let a2 := -(g / (g + 1))
  let a3 := -(1 / (g + 1) - 1 / (b + 1))
  have hg1_pos : 0 < g + 1 := by linarith
  have hb1_pos : 0 < b + 1 := by linarith
  have hJ1 : 1 + a1 + a2 + a3 = 1 := by
    dsimp [a1, a2, a3]; field_simp [hg1_pos.ne', hb1_pos.ne']; ring
  have hJ2 : 1 - a1 + a2 - a3 = (1 - g) / (g + 1) := by
    dsimp [a1, a2, a3]; field_simp [hg1_pos.ne', hb1_pos.ne']; ring
  have hJ2_pos : 0 < 1 - a1 + a2 - a3 := by
    rw [hJ2]; exact div_pos (by linarith) hg1_pos
  have ha3_eq : a3 = (g - b) / ((g + 1) * (b + 1)) := by
    dsimp [a3]; field_simp [hg1_pos.ne', hb1_pos.ne']; ring
  have ha3_abs : |a3| < 1 := by
    rw [ha3_eq, abs_div, abs_of_pos (mul_pos hg1_pos hb1_pos), div_lt_one (mul_pos hg1_pos hb1_pos)]
    rw [abs_lt]
    constructor <;> nlinarith
  have hJ4_id : (g + 1) ^ 2 * (b + 1) ^ 2 * ((1 - a3 ^ 2) - (a2 - a1 * a3)) =
      case99JuryPoly g b := by
    dsimp [a1, a2, a3, case99JuryPoly]
    field_simp [hg1_pos.ne', hb1_pos.ne']
    ring
  -- Step 1: Real root `r ∈ (-1, 1)` by Intermediate Value Theorem on `[-1, 1]`
  let P_real : ℝ → ℝ := fun x => x ^ 3 + a1 * x ^ 2 + a2 * x + a3
  have hP_cont : ContinuousOn P_real (Icc (-1) 1) := by fun_prop
  have hPm1 : P_real (-1) = -(1 - a1 + a2 - a3) := by dsimp [P_real]; ring
  have hPp1 : P_real 1 = 1 + a1 + a2 + a3 := by dsimp [P_real]; ring
  have h0_mem : (0 : ℝ) ∈ Icc (P_real (-1)) (P_real 1) := by
    rw [hPm1, hPp1, hJ1]
    exact ⟨by linarith, zero_le_one⟩
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hP_cont h0_mem
  have hr_gt : -1 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with heq | hlt
    · exfalso; rw [← heq, hPm1] at hr_zero; linarith
    · exact hlt
  have hr_lt : r < 1 := by
    rcases eq_or_lt_of_le hr_mem.2 with heq | hlt
    · exfalso; rw [heq, hPp1, hJ1] at hr_zero; norm_num at hr_zero
    · exact hlt
  -- Step 2: Factor `P(z) = (z - r)(z² + β z + γ)` and apply Orlando identity
  obtain ⟨β, hβ_def⟩ : ∃ β, β = a1 + r := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ : ∃ γ, γ = a2 + a1 * r + r ^ 2 := ⟨_, rfl⟩
  have hrγ : -r * γ = a3 := by
    rw [hγ_def]; dsimp [P_real] at hr_zero; linear_combination -hr_zero
  have hr_zeroC :
      (r : ℂ) ^ 3 + ((b / (b + 1) : ℝ) : ℂ) * (r : ℂ) ^ 2 -
        ((g / (g + 1) : ℝ) : ℂ) * (r : ℂ) -
        ((1 / (g + 1) - 1 / (b + 1) : ℝ) : ℂ) = 0 := by
    have hreal :
        r ^ 3 + (b / (b + 1)) * r ^ 2 - (g / (g + 1)) * r -
          (1 / (g + 1) - 1 / (b + 1)) = 0 := by
      dsimp [P_real, a1, a2, a3] at hr_zero
      linarith
    exact_mod_cast hreal
  have hfacC : ∀ z : ℂ, case99CharEvalC g b z =
      (z - (r : ℂ)) * (z ^ 2 + (β : ℂ) * z + (γ : ℂ)) := by
    intro z
    unfold case99CharEvalC
    rw [hβ_def, hγ_def]
    dsimp [a1, a2]
    have hr_zeroC' := hr_zeroC
    push_cast at hr_zeroC' ⊢
    linear_combination hr_zeroC'
  have hp_quad : 0 < 1 + β + γ := by
    have hid : (1 - r) * (1 + β + γ) = 1 + a1 + a2 + a3 := by
      rw [hβ_def, hγ_def]; dsimp [P_real] at hr_zero; linear_combination -hr_zero
    rw [hJ1] at hid
    exact pos_of_mul_pos_right
      (show 0 < (1 - r) * (1 + β + γ) by linarith) (show 0 ≤ 1 - r by linarith)
  have hm_quad : 0 < 1 - β + γ := by
    have hid : (1 + r) * (1 - β + γ) = 1 - a1 + a2 - a3 := by
      rw [hβ_def, hγ_def]; dsimp [P_real] at hr_zero; linear_combination hr_zero
    exact pos_of_mul_pos_right
      (show 0 < (1 + r) * (1 - β + γ) by linarith) (show 0 ≤ 1 + r by linarith)
  have hrγ_lt1 : |r * γ| < 1 := by simpa [← hrγ] using ha3_abs
  have hrγ_bounds := abs_lt.mp hrγ_lt1
  have hpos_factor : 0 < 1 + r * β + r ^ 2 * γ := by
    rcases le_total 0 r with hr0 | hr0
    · have hid : 1 + r * β + r ^ 2 * γ = r * (1 + β + γ) + (1 - r) * (1 - r * γ) := by ring
      rw [hid]
      have t1 : 0 ≤ r * (1 + β + γ) := mul_nonneg hr0 hp_quad.le
      have t2 : 0 < (1 - r) * (1 - r * γ) := mul_pos (by linarith) (by linarith)
      linarith
    · have hid : 1 + r * β + r ^ 2 * γ = (-r) * (1 - β + γ) + (1 + r) * (1 + r * γ) := by ring
      rw [hid]
      have t1 : 0 ≤ (-r) * (1 - β + γ) := mul_nonneg (by linarith) hm_quad.le
      have t2 : 0 < (1 + r) * (1 + r * γ) := mul_pos (by linarith) (by linarith)
      linarith
  have horlando : (1 - a3 ^ 2) - (a2 - a1 * a3) = (1 - γ) * (1 + r * β + r ^ 2 * γ) := by
    rw [← hrγ]
    have ha1_eq : a1 = β - r := by rw [hβ_def]; ring
    have ha2_eq : a2 = γ - r * β := by rw [hβ_def, hγ_def]; ring
    rw [ha1_eq, ha2_eq]; ring
  have hsign_iff : 0 < case99JuryPoly g b ↔ γ < 1 := by
    rw [← hJ4_id]
    have hgb_pos : 0 < (g + 1) ^ 2 * (b + 1) ^ 2 := by positivity
    constructor
    · intro hpos
      have h1 : 0 < (1 - a3 ^ 2) - (a2 - a1 * a3) := pos_of_mul_pos_right hpos hgb_pos.le
      rw [horlando] at h1
      have : 0 < 1 - γ := pos_of_mul_pos_left h1 hpos_factor.le
      linarith
    · intro hγ1
      apply mul_pos hgb_pos
      rw [horlando]
      exact mul_pos (by linarith) hpos_factor
  refine ⟨?_, ?_, ?_⟩
  · rw [hsign_iff]
    constructor
    · intro hall
      exact quadratic_all_roots_lt_one_imp_gamma_lt_one fun z hzq =>
        hall z (by rw [hfacC, hzq, mul_zero])
    · intro hγ1 z hz
      rw [hfacC] at hz
      rcases mul_eq_zero.mp hz with hzr | hzq
      · have hzr' : z = (r : ℂ) := sub_eq_zero.mp hzr
        rw [hzr', Complex.norm_real, Real.norm_eq_abs]
        exact abs_lt.mpr ⟨hr_gt, hr_lt⟩
      · exact norm_lt_one_of_quadratic_roots hγ1 hp_quad hm_quad hzq
  · intro hzero
    have hgb_pos : 0 < (g + 1) ^ 2 * (b + 1) ^ 2 := by positivity
    have h1 : (1 - a3 ^ 2) - (a2 - a1 * a3) = 0 := by
      have := hJ4_id; rw [hzero] at this
      exact (mul_eq_zero.mp this).resolve_left hgb_pos.ne'
    rw [horlando] at h1
    have hγ_eq1 : γ = 1 := by
      have := (mul_eq_zero.mp h1).resolve_right hpos_factor.ne'
      linarith
    obtain ⟨z0, hz0_root, hnorm1, him⟩ :=
      quadratic_unit_root_of_gamma_eq_one hγ_eq1 hp_quad hm_quad
    exact ⟨z0, by rw [hfacC, hz0_root, mul_zero], hnorm1, him⟩
  · intro hneg
    have hgb_pos : 0 < (g + 1) ^ 2 * (b + 1) ^ 2 := by positivity
    have h1 : (1 - a3 ^ 2) - (a2 - a1 * a3) < 0 := by
      by_contra hnn
      replace hnn := not_lt.mp hnn
      have := mul_nonneg hgb_pos.le hnn
      linarith [hJ4_id]
    rw [horlando] at h1
    have hγ_gt1 : 1 < γ := by
      by_contra hle
      replace hle := not_lt.mp hle
      have := mul_nonneg (show 0 ≤ 1 - γ by linarith) hpos_factor.le
      linarith
    obtain ⟨z0, hz0_root, hgt1⟩ := quadratic_unstable_root_of_one_lt_gamma (β := β) hγ_gt1
    exact ⟨z0, by rw [hfacC, hz0_root, mul_zero], hgt1⟩

theorem quad_factor_of_sq {A B c0 S g : ℝ} (hA : A ≠ 0) (hS : S ^ 2 = B ^ 2 - 4 * A * c0) :
    A * g ^ 2 + B * g + c0 = A * (g - (S - B) / (2 * A)) * (g - (-S - B) / (2 * A)) := by
  have h1 : g - (S - B) / (2 * A) = (2 * A * g - S + B) / (2 * A) := by field_simp [hA]; ring
  have h2 : g - (-S - B) / (2 * A) = (2 * A * g + S + B) / (2 * A) := by field_simp [hA]; ring
  rw [h1, h2]
  field_simp [hA]
  calc
    A * (g * (A * g + B) + c0) * 2 ^ 2 = (A * g * 2 + B) ^ 2 - (B ^ 2 - 4 * A * c0) := by ring
    _ = (A * g * 2 + B) ^ 2 - S ^ 2 := by rw [← hS]
    _ = (A * g * 2 - S + B) * (A * g * 2 + S + B) := by ring

/-- **Universal Linear Stability Below `1 + √2` (`Conjecture 5.99.1(a)` Threshold) & Exact
Camouzis–Ladas Bifurcation Curve `(5.99.3)` Above `1 + √2` (`Conjecture 5.99.2`):**
1. Whenever `0 < b ≤ 1 + √2` and `0 < g < 1`, `0 < case99JuryPoly g b` and every complex eigenvalue
   satisfies `‖z‖ < 1`.
2. Whenever `b > 1 + √2`, `0 < case99CritCurve b < 1`, and for every `0 < g < 1`:
   * `0 < case99JuryPoly g b ↔ case99CritCurve b < g`,
   * `case99JuryPoly g b = 0 ↔ g = case99CritCurve b`,
   * `case99JuryPoly g b < 0 ↔ g < case99CritCurve b`. -/
theorem case99_jury_threshold_and_curve :
    (∀ g b : ℝ, 0 < g → g < 1 → 0 < b → b ≤ 1 + Real.sqrt 2 →
      0 < case99JuryPoly g b ∧ (∀ z : ℂ, case99CharEvalC g b z = 0 → ‖z‖ < 1)) ∧
    (∀ b : ℝ, 1 + Real.sqrt 2 < b →
      0 < case99CritCurve b ∧ case99CritCurve b < 1 ∧
      ∀ g : ℝ, 0 < g → g < 1 →
        ((∀ z : ℂ, case99CharEvalC g b z = 0 → ‖z‖ < 1) ↔ case99CritCurve b < g) ∧
        (g = case99CritCurve b → ∃ z : ℂ, case99CharEvalC g b z = 0 ∧ ‖z‖ = 1 ∧ z.im ≠ 0) ∧
        (g < case99CritCurve b → ∃ z : ℂ, case99CharEvalC g b z = 0 ∧ 1 < ‖z‖)) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · intro g b hg hg1 hb hb_le
    have hconst : 0 ≤ 1 + 2 * b - b ^ 2 := by
      have hgt1_sq2 : 1 < Real.sqrt 2 := by nlinarith [hsq2]
      have hbm1 : b - 1 ≤ Real.sqrt 2 := by linarith
      have hb_gt : -Real.sqrt 2 ≤ b - 1 := by linarith
      have hsq_le : (b - 1) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
        nlinarith
      nlinarith [hsq2]
    have hJpos : 0 < case99JuryPoly g b := by
      unfold case99JuryPoly
      have t1 : 0 < (2 * b ^ 2 + 5 * b + 1) * g ^ 2 := by positivity
      have t2 : 0 < (2 * b ^ 2 + 9 * b + 3) * g := by positivity
      linarith
    exact ⟨hJpos, (case99_charpoly_trichotomy hg hg1 hb).1.mpr hJpos⟩
  · intro b hb_gt
    have hb_pos : 0 < b := by linarith
    have hA_pos : 0 < 2 * b ^ 2 + 5 * b + 1 := by positivity
    have hB_pos : 0 < 2 * b ^ 2 + 9 * b + 3 := by positivity
    have hconst_neg : 1 + 2 * b - b ^ 2 < 0 := by
      have hbm1 : Real.sqrt 2 < b - 1 := by linarith
      have hsq_gt : Real.sqrt 2 ^ 2 < (b - 1) ^ 2 := by nlinarith
      nlinarith [hsq2]
    have hrad_pos : 0 < 12 * b ^ 2 + 16 * b + 5 := by positivity
    obtain ⟨S, hS_def⟩ : ∃ S, S = (1 + b) * Real.sqrt (12 * b ^ 2 + 16 * b + 5) := ⟨_, rfl⟩
    have hS_pos : 0 < S := by
      rw [hS_def]; exact mul_pos (by linarith) (Real.sqrt_pos.mpr hrad_pos)
    have hS_sq : S ^ 2 = (2 * b ^ 2 + 9 * b + 3) ^ 2 -
        4 * (2 * b ^ 2 + 5 * b + 1) * (1 + 2 * b - b ^ 2) := by
      rw [hS_def, mul_pow, Real.sq_sqrt hrad_pos.le]
      ring
    -- Factor `case99JuryPoly g b = A * (g - g_crit) * (g - g_neg)`
    let g_crit := case99CritCurve b
    let g_neg := (-S - (2 * b ^ 2 + 9 * b + 3)) / (2 * (2 * b ^ 2 + 5 * b + 1))
    have hg_crit_def : g_crit = (S - (2 * b ^ 2 + 9 * b + 3)) / (2 * (2 * b ^ 2 + 5 * b + 1)) := by
      dsimp [g_crit, case99CritCurve]; rw [← hS_def]
    have hg_crit_pos : 0 < g_crit := by
      rw [hg_crit_def]
      apply div_pos _ (by positivity)
      have hgt_sq : (2 * b ^ 2 + 9 * b + 3) ^ 2 < S ^ 2 := by
        rw [hS_sq]; nlinarith
      nlinarith
    have hg_crit_lt1 : g_crit < 1 := by
      rw [hg_crit_def, div_lt_one (by positivity)]
      have hlt_sq : S ^ 2 < (2 * (2 * b ^ 2 + 5 * b + 1) + (2 * b ^ 2 + 9 * b + 3)) ^ 2 := by
        rw [hS_sq]
        have : (2 * (2 * b ^ 2 + 5 * b + 1) + (2 * b ^ 2 + 9 * b + 3)) ^ 2 -
            ((2 * b ^ 2 + 9 * b + 3) ^ 2 - 4 * (2 * b ^ 2 + 5 * b + 1) * (1 + 2 * b - b ^ 2)) =
            4 * (2 * b ^ 2 + 5 * b + 1) * (3 * b ^ 2 + 16 * b + 5) := by ring
        nlinarith [show 0 < 3 * b ^ 2 + 16 * b + 5 by positivity]
      nlinarith
    have hg_neg_neg : g_neg < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hpoly_fac : ∀ g : ℝ,
        case99JuryPoly g b = (2 * b ^ 2 + 5 * b + 1) * (g - g_crit) * (g - g_neg) := by
      intro g
      unfold case99JuryPoly
      rw [hg_crit_def]
      exact quad_factor_of_sq hA_pos.ne' hS_sq
    refine ⟨hg_crit_pos, hg_crit_lt1, fun g hg hg1 => ?_⟩
    have htrich := case99_charpoly_trichotomy hg hg1 hb_pos
    have hfac_pos : 0 < g - g_neg := by linarith
    have hA_fac : 0 < (2 * b ^ 2 + 5 * b + 1) * (g - g_neg) := mul_pos hA_pos hfac_pos
    refine ⟨?_, ?_, ?_⟩
    · rw [htrich.1, hpoly_fac g]
      constructor
      · intro hp
        have : 0 < g - g_crit := pos_of_mul_pos_left (by linarith) hA_fac.le
        linarith
      · intro hgt
        have : 0 < g - g_crit := by linarith
        nlinarith
    · intro heq
      apply htrich.2.1
      rw [hpoly_fac g, heq, sub_self, mul_zero, zero_mul]
    · intro hlt
      apply htrich.2.2
      rw [hpoly_fac g]
      have : g - g_crit < 0 := by linarith
      nlinarith

end Case99Subcritical
