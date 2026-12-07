import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Supercritical Equation #70 (`α C² > 1`): Log-Volume Contraction, Compound Matrix Cone Geometry, Certified Local Thompson Contraction, and Large-Box Excursion Obstruction

For Camouzis–Ladas Equation #70 (`z_{n+3} = (α + z_{n+2}) / (C z_{n+1} + z_n)`, `α, C > 0`),
this module proves:
1. Unique positive equilibrium `z̄ = (1 + √(1 + 4(C + 1)α)) / (2(C + 1))` and exact threshold
   equivalences `θ_3(z̄) < θ_2(z̄) ↔ 1 < C z̄ ↔ 1 < α C²` (and `= ↔ α C² = 1`).
2. Exact logarithmic Fréchet Jacobian `DT_log(u)` and universal log-volume contraction
   `det DT_log(u) = -z_0 / (z_0 + C z_1) ∈ (-1, 0)` everywhere on `ℝ³`.
3. Exact second multiplicative compound matrix `⋀² DT_log(u)` (verified via all nine `2 × 2`
   minors and exterior `2`-vector action), its global entrywise nonnegativity `⋀² DT_log(u) ≥ 0`,
   its global 3-step primitivity `(⋀² DT_log(u))^3 > 0`, and the exact Perron–Frobenius /
   `ℓ_∞`-norm and complex-spectrum threshold `‖(⋀² DT_log(ū))^3‖_∞ < 1 ↔ α C² > 1`
   (with `= 1 ↔ α C² = 1`).
4. Certified local pure-Thompson contraction basin `B = [67/20, 699/200]³` (`[3.35, 3.495]³`) at
   `(α, C) = (20, 1)`: `sup_{u ∈ [ln L, ln U]³} ‖D(T^{12})_log(u)‖_∞ ≤ 19/20 < 1`, forward
   invariance `T^{12}(B) ⊆ B`, pure-Thompson Lipschitz contraction, and exponential convergence
   `|z_n - z̄| ≤ C₀ (19/20)^{n/12}` for every orbit starting in `B` (via global `2`-Lipschitz
   subhomogeneity `d_T(T(x), T(y)) ≤ 2 d_T(x, y)` on `(0, ∞)³`).
5. Large-box corner excursion obstruction for both `m = 1` (explicit threshold
   `R > ln((C + 1)z̄)`) and **every** fixed `m ≥ 1`: for all `R > R_max(m, α, C)`, the corner
   `(ū - R, ū - R, ū + R) ∈ Q_R` exits `Q_R` under `T_log^m` (`‖T_log^m(u_corner) - ū‖_∞ > 3R/2`),
   forcing `T_log^m(Q_R) ⊈ Q_R` and `∃ p ∈ Q_R, 3/2 < ‖D(T^m)_log(p)‖_∞`.
-/

open Filter Topology Set Matrix
open scoped BigOperators
noncomputable section

namespace Supercritical70

/-! ## 1. State Map, Unique Equilibrium `z̄`, and Supercritical Threshold Equivalences -/

def case70Step (α C u v w : ℝ) : ℝ := (α + w) / (C * v + u)

def case70StateMap (α C : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 1, z 2, case70Step α C (z 0) (z 1) (z 2)]

def case70Equilibrium (α C : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * (C + 1) * α)) / (2 * (C + 1))

theorem case70Equilibrium_pos {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    0 < case70Equilibrium α C := by
  unfold case70Equilibrium
  have hrad : 0 ≤ 1 + 4 * (C + 1) * α := by positivity
  have hs : 0 ≤ Real.sqrt (1 + 4 * (C + 1) * α) := Real.sqrt_nonneg _
  positivity

theorem case70Equilibrium_quad {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    let zbar := case70Equilibrium α C
    (C + 1) * zbar ^ 2 = zbar + α := by
  intro zbar
  have hC1 : 0 < C + 1 := by linarith
  have hdisc : 0 ≤ 1 + 4 * (C + 1) * α := by positivity
  set s := Real.sqrt (1 + 4 * (C + 1) * α)
  have hsq : s ^ 2 = 1 + 4 * (C + 1) * α := Real.sq_sqrt hdisc
  have hzbar : zbar = (1 + s) / (2 * (C + 1)) := rfl
  rw [hzbar]
  field_simp [hC1.ne']
  linear_combination hsq

theorem case70Equilibrium_iff {α C : ℝ} (hα : 0 < α) (hC : 0 < C) {z : ℝ} (hz : 0 < z) :
    z = (α + z) / (C * z + z) ↔ z = case70Equilibrium α C := by
  let zbar := case70Equilibrium α C
  have hzbar_pos : 0 < zbar := case70Equilibrium_pos hα hC
  have hquad : (C + 1) * zbar ^ 2 = zbar + α := case70Equilibrium_quad hα hC
  have hden : 0 < C * z + z := by positivity
  constructor
  · intro heq
    have hm : z * (C * z + z) = α + z := (eq_div_iff hden.ne').mp heq
    have hq1 : (C + 1) * z ^ 2 = z + α := by linarith
    have hdiff : (z - zbar) * ((C + 1) * (z + zbar) - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · exfalso
      have : (C + 1) * zbar < 1 := by nlinarith [hz, hC]
      nlinarith [hquad, hα, hzbar_pos]
  · rintro rfl
    rw [eq_div_iff hden.ne']
    linarith [hquad]

theorem case70StateMap_pos {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (z : Fin 3 → ℝ) (hz : ∀ i, 0 < z i) : ∀ i, 0 < case70StateMap α C z i := by
  intro i
  fin_cases i
  · exact hz 1
  · exact hz 2
  · dsimp [case70StateMap, case70Step]
    have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
    positivity

theorem iterate_case70StateMap_pos {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    ∀ (n : ℕ) (z : Fin 3 → ℝ), (∀ i, 0 < z i) → ∀ i, 0 < ((case70StateMap α C)^[n] z) i := by
  intro n
  induction n with
  | zero => intro z hz; exact hz
  | succ n ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    exact case70StateMap_pos hα hC _ (ih z hz)

theorem case70StateMap_fixed {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    case70StateMap α C (fun _ => case70Equilibrium α C) =
      fun _ => case70Equilibrium α C := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · dsimp [case70StateMap, case70Step]
    exact ((case70Equilibrium_iff hα hC (case70Equilibrium_pos hα hC)).mpr rfl).symm

/-- Weight ratios `θ_2(z) = C z_1 / (z_0 + C z_1)` and `θ_3(z) = z_2 / (α + z_2)`. -/
def theta2 (C : ℝ) (z : Fin 3 → ℝ) : ℝ := C * z 1 / (z 0 + C * z 1)

def theta3 (α : ℝ) (z : Fin 3 → ℝ) : ℝ := z 2 / (α + z 2)

theorem theta2_mem_Ioo {C : ℝ} (hC : 0 < C) {z : Fin 3 → ℝ} (hz : ∀ i, 0 < z i) :
    0 < theta2 C z ∧ theta2 C z < 1 := by
  unfold theta2
  have h0 := hz 0; have h1 := hz 1
  have hden : 0 < z 0 + C * z 1 := by positivity
  exact ⟨div_pos (mul_pos hC h1) hden, (div_lt_one hden).mpr (by linarith)⟩

theorem theta3_mem_Ioo {α : ℝ} (hα : 0 < α) {z : Fin 3 → ℝ} (hz : ∀ i, 0 < z i) :
    0 < theta3 α z ∧ theta3 α z < 1 := by
  unfold theta3
  have h2 := hz 2
  have hden : 0 < α + z 2 := by positivity
  exact ⟨div_pos h2 hden, (div_lt_one hden).mpr (by linarith)⟩

theorem theta_at_equilibrium {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    let zbar := case70Equilibrium α C
    theta2 C (fun _ => zbar) = C / (C + 1) ∧
    theta3 α (fun _ => zbar) = 1 / ((C + 1) * zbar) := by
  intro zbar
  have hz : 0 < zbar := case70Equilibrium_pos hα hC
  have hquad := case70Equilibrium_quad hα hC
  have hC1 : 0 < C + 1 := by linarith
  constructor
  · unfold theta2
    field_simp [hz.ne', hC1.ne']
    ring
  · unfold theta3
    have hden_eq : α + zbar = (C + 1) * zbar ^ 2 := by linarith [hquad]
    rw [hden_eq]
    field_simp [hz.ne', hC1.ne']

theorem supercritical_threshold_iff {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    let zbar := case70Equilibrium α C
    (theta3 α (fun _ => zbar) < theta2 C (fun _ => zbar) ↔ 1 < C * zbar) ∧
    (1 < C * zbar ↔ 1 < α * C ^ 2) ∧
    (theta3 α (fun _ => zbar) = theta2 C (fun _ => zbar) ↔ C * zbar = 1) ∧
    (C * zbar = 1 ↔ α * C ^ 2 = 1) := by
  intro zbar
  have hz : 0 < zbar := case70Equilibrium_pos hα hC
  have hC1 : 0 < C + 1 := by linarith
  have hquad := case70Equilibrium_quad hα hC
  obtain ⟨ht2, ht3⟩ := theta_at_equilibrium hα hC
  have hCz_quad : (C + 1) * (C * zbar) ^ 2 - C * (C * zbar) = α * C ^ 2 := by
    nlinarith [hquad]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht2, ht3, div_lt_div_iff₀ (mul_pos hC1 hz) hC1]
    constructor <;> intro h <;> nlinarith
  · constructor
    · intro hgt
      have : C + 1 - C < (C + 1) * (C * zbar) ^ 2 - C * (C * zbar) := by
        nlinarith [mul_pos hC (sub_pos.mpr hgt), sq_nonneg (C * zbar - 1)]
      linarith [hCz_quad]
    · intro hgt
      by_contra hle
      push Not at hle
      have hCz_pos : 0 < C * zbar := mul_pos hC hz
      have : (C + 1) * (C * zbar) ^ 2 - C * (C * zbar) ≤ 1 := by
        nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hle)]
      linarith [hCz_quad]
  · rw [ht2, ht3, div_eq_div_iff (mul_pos hC1 hz).ne' hC1.ne']
    constructor <;> intro h <;> nlinarith
  · constructor
    · intro heq
      rw [heq] at hCz_quad; linarith
    · intro heq
      have hfac : (C * zbar - 1) * ((C + 1) * (C * zbar) + 1) = 0 := by
        nlinarith [hCz_quad, heq]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · exfalso; nlinarith [mul_pos hC hz, hC1]

/-! ## 2. Logarithmic Conjugate `T_log`, Fréchet Jacobian, and Log-Volume Contraction -/

abbrev projCLM (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j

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
  have h := (Real.hasDerivAt_exp (u j)).comp_hasFDerivAt u (projCLM j).hasFDerivAt
  exact h

/-- Logarithmic conjugate `T_log(u_0, u_1, u_2) = (u_1, u_2, log((α + e^{u_2})/(C e^{u_1} + e^{u_0})))`. -/
def case70LogMap (α C : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, u 2, Real.log ((α + Real.exp (u 2)) / (C * Real.exp (u 1) + Real.exp (u 0)))]

/-- Bottom row `[-(1 - θ_2(z)), -θ_2(z), θ_3(z)]` of `DT_log`. -/
def case70LogJacRow (α C : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(z 0 / (z 0 + C * z 1)), -(C * z 1 / (z 0 + C * z 1)), z 2 / (α + z 2)]

/-- `3 × 3` Jacobian matrix `DT_log(u)` evaluated at `z = exp u`. -/
def case70LogJac (α C : ℝ) (z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     0, 0, 1;
     -(z 0 / (z 0 + C * z 1)), -(C * z 1 / (z 0 + C * z 1)), z 2 / (α + z 2)]

theorem hasFDerivAt_case70LogMap {α C : ℝ} (hα : 0 < α) (hC : 0 < C) (u : Fin 3 → ℝ) :
    let z : Fin 3 → ℝ := fun k => Real.exp (u k)
    HasFDerivAt (case70LogMap α C)
      (Matrix.toLin' (case70LogJac α C z)).toContinuousLinearMap u := by
  intro z
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (Matrix.toLin' (case70LogJac α C z)).toContinuousLinearMap
  have hnum_pos : 0 < α + Real.exp (u 2) := by positivity
  have hden_pos : 0 < C * Real.exp (u 1) + Real.exp (u 0) := by positivity
  have hd_num : HasFDerivAt (fun y : Fin 3 → ℝ => Real.log (α + Real.exp (y 2)))
      ((Real.exp (u 2) / (α + Real.exp (u 2))) • projCLM 2) u := by
    have h1 := (hasFDerivAt_const α u).add (hasFDerivAt_exp_coord 2 u)
    change HasFDerivAt (fun y : Fin 3 → ℝ => α + Real.exp (y 2)) _ u at h1
    refine (h1.log hnum_pos.ne').congr_fderiv ?_
    ext h; simp [div_eq_inv_mul]; ring
  have hd_den : HasFDerivAt (fun y : Fin 3 → ℝ => Real.log (C * Real.exp (y 1) + Real.exp (y 0)))
      (((C * Real.exp (u 1)) / (C * Real.exp (u 1) + Real.exp (u 0))) • projCLM 1 +
       (Real.exp (u 0) / (C * Real.exp (u 1) + Real.exp (u 0))) • projCLM 0) u := by
    have h1 := ((hasFDerivAt_exp_coord 1 u).const_mul C).add (hasFDerivAt_exp_coord 0 u)
    change HasFDerivAt (fun y : Fin 3 → ℝ => C * Real.exp (y 1) + Real.exp (y 0)) _ u at h1
    refine (h1.log hden_pos.ne').congr_fderiv ?_
    ext h; simp [div_eq_inv_mul]; ring
  have hd2 := hd_num.sub hd_den
  change HasFDerivAt (fun y : Fin 3 → ℝ =>
    Real.log (α + Real.exp (y 2)) - Real.log (C * Real.exp (y 1) + Real.exp (y 0))) _ u at hd2
  have hrow2_eq : (fun y : Fin 3 → ℝ =>
      Real.log ((α + Real.exp (y 2)) / (C * Real.exp (y 1) + Real.exp (y 0)))) =
      fun y => Real.log (α + Real.exp (y 2)) - Real.log (C * Real.exp (y 1) + Real.exp (y 0)) := by
    ext y; exact Real.log_div (by positivity) (by positivity)
  rw [← hrow2_eq] at hd2
  have hpi : HasFDerivAt (fun y i => case70LogMap α C y i)
      (ContinuousLinearMap.pi fun i => (projCLM i).comp L) u := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · refine ((projCLM 1).hasFDerivAt (x := u)).congr_fderiv ?_
      ext h
      simp [L, case70LogJac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    · refine ((projCLM 2).hasFDerivAt (x := u)).congr_fderiv ?_
      ext h
      simp [L, case70LogJac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    · dsimp [case70LogMap]
      refine hd2.congr_fderiv ?_
      ext h
      simp [L, case70LogJac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three,
        z, add_comm (Real.exp (u 0)) (C * Real.exp (u 1))]
      ring
  exact hpi.congr_fderiv (by ext h i; rfl)

/-- **Exact Log-Volume Contraction (`det DT_log ∈ (-1, 0)`):**
`det (case70LogJac α C z) = -z_0 / (z_0 + C z_1) ∈ (-1, 0)` everywhere on `(0, ∞)³`. -/
theorem case70LogJac_det {α C : ℝ} (hC : 0 < C) {z : Fin 3 → ℝ} (hz : ∀ i, 0 < z i) :
    (case70LogJac α C z).det = -(z 0 / (z 0 + C * z 1)) ∧
    -1 < (case70LogJac α C z).det ∧ (case70LogJac α C z).det < 0 := by
  have h0 := hz 0; have h1 := hz 1
  have hden : 0 < z 0 + C * z 1 := by positivity
  have hdet : (case70LogJac α C z).det = -(z 0 / (z 0 + C * z 1)) := by
    rw [Matrix.det_fin_three]
    simp [case70LogJac]
  rw [hdet]
  have hpos : 0 < z 0 / (z 0 + C * z 1) := div_pos h0 hden
  have hlt1 : z 0 / (z 0 + C * z 1) < 1 := (div_lt_one hden).mpr (by nlinarith)
  exact ⟨rfl, by linarith, by linarith⟩

/-! ## 3. Second Multiplicative Compound Matrix `⋀² DT_log(u)`, Primitivity, and Threshold -/

/-- Second multiplicative compound matrix `⋀² DT_log(u)` in the ordered basis
`(e_0 ∧ e_1, e_0 ∧ e_2, e_1 ∧ e_2)`. -/
def case70Compound2 (α C : ℝ) (z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1;
     1 - theta2 C z, 0, theta3 α z;
     0, 1 - theta2 C z, theta2 C z]

/-- Standard ordered index pairs `(0, 1), (0, 2), (1, 2)` for `2 × 2` minors of a `3 × 3` matrix. -/
def minorPair : Fin 3 → Fin 2 → Fin 3
  | 0 => ![0, 1]
  | 1 => ![0, 2]
  | 2 => ![1, 2]

/-- Exterior `2`-vector coordinates `(x_0 y_1 - x_1 y_0, x_0 y_2 - x_2 y_0, x_1 y_2 - x_2 y_1)`. -/
def wedge3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 1 * y 2 - x 2 * y 1]

/-- `case70Compound2` equals the exact `3 × 3` matrix of `2 × 2` submatrix determinants of
`case70LogJac` and represents the induced action on exterior `2`-vectors. -/
theorem case70Compound2_minors_and_wedge {α C : ℝ} (hC : 0 < C)
    {z : Fin 3 → ℝ} (hz : ∀ i, 0 < z i) :
    (∀ a b : Fin 3,
      case70Compound2 α C z a b =
        ((case70LogJac α C z).submatrix (minorPair a) (minorPair b)).det) ∧
    (∀ v w : Fin 3 → ℝ,
      wedge3 ((case70LogJac α C z) *ᵥ v) ((case70LogJac α C z) *ᵥ w) =
        (case70Compound2 α C z) *ᵥ wedge3 v w) := by
  have hden : z 0 + C * z 1 ≠ 0 := by have := hz 0; have := hz 1; positivity
  constructor
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [case70Compound2, case70LogJac, minorPair, Matrix.det_fin_two, Matrix.submatrix,
        theta2, theta3] <;>
      (field_simp [hden]; ring)
  · intro v w
    ext k
    fin_cases k <;>
      simp [wedge3, case70Compound2, case70LogJac, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        theta2, theta3] <;>
      (field_simp [hden]; ring)

/-- Global entrywise nonnegativity `⋀² DT_log(u) ≥ 0` and 3-step primitivity
`(⋀² DT_log(u))^3 > 0` at every positive state `z ∈ (0, ∞)³`. -/
theorem case70Compound2_nonneg_and_primitive {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    {z : Fin 3 → ℝ} (hz : ∀ i, 0 < z i) :
    (∀ i j : Fin 3, 0 ≤ case70Compound2 α C z i j) ∧
    (∀ i j : Fin 3, 0 < ((case70Compound2 α C z) ^ 3) i j) := by
  obtain ⟨ht2_0, ht2_1⟩ := theta2_mem_Ioo hC hz
  obtain ⟨ht3_0, _⟩ := theta3_mem_Ioo hα hz
  let a := 1 - theta2 C z
  let b := theta2 C z
  let c := theta3 α z
  have ha : 0 < a := sub_pos.mpr ht2_1
  have hb : 0 < b := ht2_0
  have hc : 0 < c := ht3_0
  have hM : case70Compound2 α C z = !![0, 0, 1; a, 0, c; 0, a, b] := rfl
  have hM3 : (case70Compound2 α C z) ^ 3 =
      !![a ^ 2, a * b, a * c + b ^ 2;
         a ^ 2 * c, a * (a + b * c), a * c ^ 2 + b * (a + b * c);
         a ^ 2 * b, a * (a * c + b ^ 2), a ^ 2 + a * b * c + b * (a * c + b ^ 2)] := by
    rw [hM, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  constructor
  · intro i j
    rw [hM]
    fin_cases i <;> fin_cases j <;> simp <;> positivity
  · intro i j
    rw [hM3]
    fin_cases i <;> fin_cases j <;> simp <;> positivity

/-- **Exact Equilibrium `ℓ_∞` and Complex-Eigenvalue Threshold:**
At `z̄ = case70Equilibrium α C`:
1. `(∀ i, ∑ j, ((⋀² DT_log(ū))^3)_{ij} < 1) ↔ θ_3(z̄) < θ_2(z̄) ↔ 1 < C z̄ ↔ 1 < α C²`,
2. `(∀ i, ∑ j, ((⋀² DT_log(ū))^3)_{ij} = 1) ↔ θ_3(z̄) = θ_2(z̄) ↔ C z̄ = 1 ↔ α C² = 1`,
3. When `1 < α C²`, every complex eigenpair `(μ, v)` (`v ≠ 0`) of `⋀² DT_log(ū)` satisfies `‖μ‖ < 1`. -/
theorem case70Compound2_equilibrium_threshold {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    let zbar := case70Equilibrium α C
    let Mbar := case70Compound2 α C (fun _ => zbar)
    ((∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) < 1) ↔
      theta3 α (fun _ => zbar) < theta2 C (fun _ => zbar)) ∧
    ((∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) < 1) ↔ 1 < C * zbar) ∧
    ((∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) < 1) ↔ 1 < α * C ^ 2) ∧
    ((∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) = 1) ↔ α * C ^ 2 = 1) ∧
    (1 < α * C ^ 2 → ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
      (Mbar.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v → ‖μ‖ < 1) := by
  intro zbar Mbar
  have hzbar : 0 < zbar := case70Equilibrium_pos hα hC
  obtain ⟨ht2_0, ht2_1⟩ := theta2_mem_Ioo hC (fun _ : Fin 3 => hzbar)
  obtain ⟨ht3_0, _⟩ := theta3_mem_Ioo hα (fun _ : Fin 3 => hzbar)
  obtain ⟨hiff_t, hiff_C, heq_t, heq_C⟩ := supercritical_threshold_iff hα hC
  let a := 1 - theta2 C (fun _ => zbar)
  let b := theta2 C (fun _ => zbar)
  let c := theta3 α (fun _ => zbar)
  have ha : 0 < a := sub_pos.mpr ht2_1
  have hb : 0 < b := ht2_0
  have hc : 0 < c := ht3_0
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hM : Mbar = !![0, 0, 1; a, 0, c; 0, a, b] := rfl
  have hM3 : Mbar ^ 3 =
      !![a ^ 2, a * b, a * c + b ^ 2;
         a ^ 2 * c, a * (a + b * c), a * c ^ 2 + b * (a + b * c);
         a ^ 2 * b, a * (a * c + b ^ 2), a ^ 2 + a * b * c + b * (a * c + b ^ 2)] := by
    rw [hM, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hr0 : (∑ j : Fin 3, (Mbar ^ 3) 0 j) = 1 - a * (b - c) := by
    rw [hM3, Fin.sum_univ_three]; simp; linear_combination (a + b + 1) * hab
  have hr1 : (∑ j : Fin 3, (Mbar ^ 3) 1 j) = 1 - (b - c) * (1 + a * c) := by
    rw [hM3, Fin.sum_univ_three]; simp; linear_combination (1 + a * c + b * c + a) * hab
  have hr2 : (∑ j : Fin 3, (Mbar ^ 3) 2 j) = 1 - a * (b - c) * (1 + b) := by
    rw [hM3, Fin.sum_univ_three]; simp; linear_combination (a ^ 2 + a * b + b ^ 2 + a + b + 1) * hab
  have hall_lt_iff : (∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) < 1) ↔ c < b := by
    constructor
    · intro h
      have h0 := h 0; rw [hr0] at h0
      have habc : 0 < a * (b - c) := by linarith
      have : 0 < b - c := pos_of_mul_pos_right habc ha.le
      linarith
    · intro hcb i
      have hd : 0 < b - c := sub_pos.mpr hcb
      fin_cases i
      · change (∑ j : Fin 3, (Mbar ^ 3) 0 j) < 1; rw [hr0]; nlinarith [mul_pos ha hd]
      · change (∑ j : Fin 3, (Mbar ^ 3) 1 j) < 1; rw [hr1]; nlinarith [mul_pos hd (by positivity : 0 < 1 + a * c)]
      · change (∑ j : Fin 3, (Mbar ^ 3) 2 j) < 1; rw [hr2]; nlinarith [mul_pos (mul_pos ha hd) (by positivity : 0 < 1 + b)]
  have hall_eq_iff : (∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) = 1) ↔ c = b := by
    constructor
    · intro h
      have h0 := h 0; rw [hr0] at h0
      have : a * (b - c) = 0 := by linarith
      rcases mul_eq_zero.mp this with ha0 | hbc0
      · linarith
      · linarith
    · intro hcb i
      have hd : b - c = 0 := by linarith
      fin_cases i
      · change (∑ j : Fin 3, (Mbar ^ 3) 0 j) = 1; rw [hr0, hd]; ring
      · change (∑ j : Fin 3, (Mbar ^ 3) 1 j) = 1; rw [hr1, hd]; ring
      · change (∑ j : Fin 3, (Mbar ^ 3) 2 j) = 1; rw [hr2, hd]; ring
  refine ⟨hall_lt_iff, hall_lt_iff.trans hiff_t, (hall_lt_iff.trans hiff_t).trans hiff_C,
    (hall_eq_iff.trans heq_t).trans heq_C, ?_⟩
  intro hsup μ v hv heig
  have hlt1 : ∀ i : Fin 3, (∑ j : Fin 3, (Mbar ^ 3) i j) < 1 :=
    ((hall_lt_iff.trans hiff_t).trans hiff_C).mpr hsup
  obtain ⟨_, hM3_pos⟩ := case70Compound2_nonneg_and_primitive hα hC (fun _ : Fin 3 => hzbar)
  let MC : Matrix (Fin 3) (Fin 3) ℂ := Mbar.map (algebraMap ℝ ℂ)
  have heig2 : (MC * MC) *ᵥ v = μ ^ 2 • v := by
    rw [← mulVec_mulVec, heig, mulVec_smul, heig, smul_smul, sq]
  have heig3 : (MC ^ 3) *ᵥ v = μ ^ 3 • v := by
    rw [pow_three, ← mulVec_mulVec, heig2, mulVec_smul, heig, smul_smul,
      show μ ^ 2 * μ = μ ^ 3 by ring]
  have hMC3 : MC ^ 3 = (Mbar ^ 3).map (algebraMap ℝ ℂ) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [MC, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
  -- Choose coordinate `i_max` maximizing `‖v i‖`
  let vmax := max (max ‖v 0‖ ‖v 1‖) ‖v 2‖
  have hvmax_pos : 0 < vmax := by
    obtain ⟨k, hvk⟩ := Function.ne_iff.mp hv
    have hk_pos : 0 < ‖v k‖ := norm_pos_iff.mpr hvk
    fin_cases k
    · exact hk_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
    · exact hk_pos.trans_le ((le_max_right _ _).trans (le_max_left _ _))
    · exact hk_pos.trans_le (le_max_right _ _)
  have hv_le : ∀ j : Fin 3, ‖v j‖ ≤ vmax := by
    intro j; fin_cases j
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hex_max : ∃ i : Fin 3, ‖v i‖ = vmax := by
    rcases le_total (max ‖v 0‖ ‖v 1‖) ‖v 2‖ with h2 | h01
    · exact ⟨2, (max_eq_right h2).symm⟩
    · rcases le_total ‖v 0‖ ‖v 1‖ with h1 | h0
      · refine ⟨1, ?_⟩; dsimp [vmax]; rw [max_eq_left h01, max_eq_right h1]
      · refine ⟨0, ?_⟩; dsimp [vmax]; rw [max_eq_left h01, max_eq_left h0]
  obtain ⟨i, hi_max⟩ := hex_max
  have hrow_eq : ((MC ^ 3) *ᵥ v) i = μ ^ 3 * v i := by
    have := congrFun heig3 i; simpa [Pi.smul_apply] using this
  have hnorm_lhs : ‖μ‖ ^ 3 * vmax ≤ (∑ j : Fin 3, (Mbar ^ 3) i j) * vmax := by
    calc
      ‖μ‖ ^ 3 * vmax = ‖μ ^ 3 * v i‖ := by rw [norm_mul, norm_pow, hi_max]
      _ = ‖((MC ^ 3) *ᵥ v) i‖ := by rw [hrow_eq]
      _ = ‖∑ j : Fin 3, ((Mbar ^ 3) i j : ℂ) * v j‖ := by
          rw [hMC3]; simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin 3, ‖((Mbar ^ 3) i j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, (Mbar ^ 3) i j * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hM3_pos i j)]
      _ ≤ ∑ j : Fin 3, (Mbar ^ 3) i j * vmax :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv_le j) (hM3_pos i j).le
      _ = (∑ j : Fin 3, (Mbar ^ 3) i j) * vmax := (Finset.sum_mul _ _ _).symm
  have hμ3_lt1 : ‖μ‖ ^ 3 < 1 := by
    have h1 : (∑ j : Fin 3, (Mbar ^ 3) i j) * vmax < 1 * vmax :=
      mul_lt_mul_of_pos_right (hlt1 i) hvmax_pos
    have h2 : ‖μ‖ ^ 3 * vmax < 1 * vmax := lt_of_le_of_lt hnorm_lhs h1
    exact lt_of_mul_lt_mul_right h2 hvmax_pos.le
  by_contra hge
  push Not at hge
  have : 1 ≤ ‖μ‖ ^ 3 := one_le_pow₀ hge
  linarith

/-! ## 4. Iterated Log-Jacobian Chain Rule, Global 2-Lipschitz Subhomogeneity, and Certified Basin -/

/-- Exact `m`-step log-Jacobian matrix `D(T^[m])_log(u)` computed along the positive orbit
starting at `z = exp u`. -/
def case70LogJacMat (α C : ℝ) : ℕ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ
  | 0, _ => fun i j => if i = j then 1 else 0
  | m + 1, z =>
      let zm := (case70StateMap α C)^[m] z
      let r := case70LogJacRow α C zm
      let J := case70LogJacMat α C m z
      ![J 1, J 2, fun c => r 0 * J 0 c + r 1 * J 1 c + r 2 * J 2 c]

theorem log_iterate_eq_case70LogMap_iterate {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    ∀ (m : ℕ) (u : Fin 3 → ℝ),
      (fun i : Fin 3 => Real.log (((case70StateMap α C)^[m] (fun k => Real.exp (u k))) i)) =
        (case70LogMap α C)^[m] u := by
  intro m
  induction m with
  | zero => intro u; ext i; simp [Real.log_exp]
  | succ m ih =>
    intro u
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih u]
    let zm := (case70StateMap α C)^[m] (fun k => Real.exp (u k))
    have hzm_pos : ∀ k, 0 < zm k :=
      iterate_case70StateMap_pos hα hC m _ fun k => Real.exp_pos (u k)
    ext i
    fin_cases i
    · rfl
    · rfl
    · dsimp [case70StateMap, case70Step, case70LogMap]
      rw [Real.exp_log (hzm_pos 2), Real.exp_log (hzm_pos 1), Real.exp_log (hzm_pos 0)]

theorem hasFDerivAt_case70_log_iterate {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (m : ℕ) (u : Fin 3 → ℝ) :
    let z0 : Fin 3 → ℝ := fun k => Real.exp (u k)
    let J := case70LogJacMat α C m z0
    ∀ i : Fin 3, HasFDerivAt
      (fun y : Fin 3 → ℝ => Real.log (((case70StateMap α C)^[m] (fun k => Real.exp (y k))) i))
      (rowCLM (J i)) u := by
  intro z0
  induction m with
  | zero =>
    intro J i
    have hEq : (fun y : Fin 3 → ℝ =>
        Real.log (((case70StateMap α C)^[0] (fun k => Real.exp (y k))) i)) =
        fun y : Fin 3 → ℝ => y i := by
      ext y; simp [Real.log_exp]
    rw [hEq]
    refine ((projCLM i).hasFDerivAt (x := u)).congr_fderiv ?_
    ext h; simp [J, case70LogJacMat, rowCLM_apply]
  | succ m ih =>
    intro J i
    let Gm : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y k =>
      Real.log (((case70StateMap α C)^[m] (fun r => Real.exp (y r))) k)
    let Jm := case70LogJacMat α C m z0
    have hGm_pi : HasFDerivAt Gm (ContinuousLinearMap.pi fun k => rowCLM (Jm k)) u :=
      hasFDerivAt_pi.mpr ih
    have hcomp_eq : ∀ y : Fin 3 → ℝ,
        (fun k => Real.log (((case70StateMap α C)^[m + 1] (fun r => Real.exp (y r))) k)) =
          case70LogMap α C (Gm y) := by
      intro y
      rw [log_iterate_eq_case70LogMap_iterate hα hC (m + 1) y, Function.iterate_succ_apply']
      dsimp [Gm]
      rw [log_iterate_eq_case70LogMap_iterate hα hC m y]
    have hwm_exp : (fun k => Real.exp (Gm u k)) = (case70StateMap α C)^[m] z0 := by
      ext k
      exact Real.exp_log (iterate_case70StateMap_pos hα hC m z0 (fun r => Real.exp_pos (u r)) k)
    have hd1 := (hasFDerivAt_case70LogMap hα hC (Gm u)).comp u hGm_pi
    have hd1_coord := ((projCLM i).hasFDerivAt (x := case70LogMap α C (Gm u))).comp u hd1
    have hfun_eq : (fun y : Fin 3 → ℝ =>
        Real.log (((case70StateMap α C)^[m + 1] (fun k => Real.exp (y k))) i)) =
        ((projCLM i) ∘ (case70LogMap α C ∘ Gm)) := by
      ext y; exact congrFun (hcomp_eq y) i
    rw [hfun_eq]
    refine hd1_coord.congr_fderiv ?_
    ext h
    have hw0 : Real.exp (Gm u 0) = ((case70StateMap α C)^[m] z0) 0 := congrFun hwm_exp 0
    have hw1 : Real.exp (Gm u 1) = ((case70StateMap α C)^[m] z0) 1 := congrFun hwm_exp 1
    have hw2 : Real.exp (Gm u 2) = ((case70StateMap α C)^[m] z0) 2 := congrFun hwm_exp 2
    (fin_cases i <;>
      simp [J, case70LogJacMat, Jm, case70LogJac, case70LogJacRow, Matrix.toLin'_apply,
        dotProduct, Fin.sum_univ_three, rowCLM_apply, hw0, hw1, hw2])
    ring

theorem fderiv_case70_log_iterate_single {α C : ℝ}
    (hα : 0 < α) (hC : 0 < C) (m : ℕ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    (fderiv ℝ
      (fun y : Fin 3 → ℝ => Real.log (((case70StateMap α C)^[m] (fun k => Real.exp (y k))) i)) u)
      (Pi.single j 1) =
    case70LogJacMat α C m (fun k => Real.exp (u k)) i j := by
  rw [(hasFDerivAt_case70_log_iterate hα hC m u i).fderiv, rowCLM_single]

/-- Unweighted Thompson / `ℓ_∞` norm `max(|u 0|, |u 1|, |u 2|)`. -/
def infNorm3 (u : Fin 3 → ℝ) : ℝ :=
  max (max |u 0| |u 1|) |u 2|

theorem abs_le_infNorm3 (u : Fin 3 → ℝ) (i : Fin 3) : |u i| ≤ infNorm3 u := by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem infNorm3_nonneg (u : Fin 3 → ℝ) : 0 ≤ infNorm3 u :=
  (abs_nonneg (u 2)).trans (le_max_right _ _)

theorem infNorm3_le_iff (u : Fin 3 → ℝ) (B : ℝ) :
    infNorm3 u ≤ B ↔ ∀ i : Fin 3, |u i| ≤ B :=
  ⟨fun h i => (abs_le_infNorm3 u i).trans h, fun h => max_le (max_le (h 0) (h 1)) (h 2)⟩

/-- **Global 2-Lipschitz Subhomogeneity of `case70LogMap` on `ℝ³`:**
`‖T_log(u) - T_log(v)‖_∞ ≤ 2 ‖u - v‖_∞` everywhere on `ℝ³`. -/
theorem case70LogMap_two_lipschitz {α C : ℝ} (hα : 0 < α) (hC : 0 < C) (u v : Fin 3 → ℝ) :
    infNorm3 (case70LogMap α C u - case70LogMap α C v) ≤ 2 * infNorm3 (u - v) := by
  let R := infNorm3 (u - v)
  have hR_nn : 0 ≤ R := infNorm3_nonneg (u - v)
  have hcoord : ∀ j : Fin 3,
      Real.exp (-R) * Real.exp (v j) ≤ Real.exp (u j) ∧
      Real.exp (u j) ≤ Real.exp R * Real.exp (v j) := by
    intro j
    have hj := abs_le.mp (abs_le_infNorm3 (u - v) j)
    constructor
    · rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [Pi.sub_apply] at hj; linarith)
    · rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [Pi.sub_apply] at hj; linarith)
  rw [infNorm3_le_iff]
  intro i
  fin_cases i
  · dsimp [case70LogMap]
    have h1 : |u 1 - v 1| ≤ R := abs_le_infNorm3 (u - v) 1
    linarith
  · dsimp [case70LogMap]
    have h2 : |u 2 - v 2| ≤ R := abs_le_infNorm3 (u - v) 2
    linarith
  · dsimp [case70LogMap]
    have hemR_le1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1_le_eR : 1 ≤ Real.exp R := Real.one_le_exp hR_nn
    obtain ⟨c0_lo, c0_hi⟩ := hcoord 0
    obtain ⟨c1_lo, c1_hi⟩ := hcoord 1
    obtain ⟨c2_lo, c2_hi⟩ := hcoord 2
    have hnum_u : 0 < α + Real.exp (u 2) := by positivity
    have hnum_v : 0 < α + Real.exp (v 2) := by positivity
    have hden_u : 0 < C * Real.exp (u 1) + Real.exp (u 0) := by positivity
    have hden_v : 0 < C * Real.exp (v 1) + Real.exp (v 0) := by positivity
    have hnum_lo : Real.exp (-R) * (α + Real.exp (v 2)) ≤ α + Real.exp (u 2) := by
      nlinarith [hemR_le1, hα]
    have hnum_hi : α + Real.exp (u 2) ≤ Real.exp R * (α + Real.exp (v 2)) := by
      nlinarith [h1_le_eR, hα]
    have hden_lo : Real.exp (-R) * (C * Real.exp (v 1) + Real.exp (v 0)) ≤
        C * Real.exp (u 1) + Real.exp (u 0) := by
      nlinarith [hC]
    have hden_hi : C * Real.exp (u 1) + Real.exp (u 0) ≤
        Real.exp R * (C * Real.exp (v 1) + Real.exp (v 0)) := by
      nlinarith [hC]
    have hquot_lo : Real.exp (-2 * R) * ((α + Real.exp (v 2)) / (C * Real.exp (v 1) + Real.exp (v 0))) ≤
        (α + Real.exp (u 2)) / (C * Real.exp (u 1) + Real.exp (u 0)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hden_v hden_u]
      have hexpR_inv : Real.exp (-2 * R) * Real.exp R = Real.exp (-R) := by
        rw [← Real.exp_add]; ring_nf
      calc
        Real.exp (-2 * R) * (α + Real.exp (v 2)) * (C * Real.exp (u 1) + Real.exp (u 0))
          ≤ Real.exp (-2 * R) * (α + Real.exp (v 2)) * (Real.exp R * (C * Real.exp (v 1) + Real.exp (v 0))) :=
            mul_le_mul_of_nonneg_left hden_hi (by positivity)
        _ = (Real.exp (-2 * R) * Real.exp R) * (α + Real.exp (v 2)) *
              (C * Real.exp (v 1) + Real.exp (v 0)) := by ring
        _ = Real.exp (-R) * (α + Real.exp (v 2)) * (C * Real.exp (v 1) + Real.exp (v 0)) := by
            rw [hexpR_inv]
        _ ≤ (α + Real.exp (u 2)) * (C * Real.exp (v 1) + Real.exp (v 0)) :=
            mul_le_mul_of_nonneg_right hnum_lo hden_v.le
    have hquot_hi : (α + Real.exp (u 2)) / (C * Real.exp (u 1) + Real.exp (u 0)) ≤
        Real.exp (2 * R) * ((α + Real.exp (v 2)) / (C * Real.exp (v 1) + Real.exp (v 0))) := by
      rw [mul_div_assoc', div_le_div_iff₀ hden_u hden_v]
      have hexpR_prod : Real.exp (2 * R) * Real.exp (-R) = Real.exp R := by
        rw [← Real.exp_add]; ring_nf
      calc
        (α + Real.exp (u 2)) * (C * Real.exp (v 1) + Real.exp (v 0))
          ≤ Real.exp R * (α + Real.exp (v 2)) * (C * Real.exp (v 1) + Real.exp (v 0)) :=
            mul_le_mul_of_nonneg_right hnum_hi hden_v.le
        _ = (Real.exp (2 * R) * Real.exp (-R)) * (α + Real.exp (v 2)) *
              (C * Real.exp (v 1) + Real.exp (v 0)) := by rw [hexpR_prod]
        _ = Real.exp (2 * R) * (α + Real.exp (v 2)) *
              (Real.exp (-R) * (C * Real.exp (v 1) + Real.exp (v 0))) := by ring
        _ ≤ Real.exp (2 * R) * (α + Real.exp (v 2)) * (C * Real.exp (u 1) + Real.exp (u 0)) :=
            mul_le_mul_of_nonneg_left hden_lo (by positivity)
    have hlog_lo := Real.log_le_log (by positivity) hquot_lo
    have hlog_hi := Real.log_le_log (div_pos hnum_u hden_u) hquot_hi
    rw [Real.log_mul (Real.exp_ne_zero _) (div_pos hnum_v hden_v).ne', Real.log_exp] at hlog_lo hlog_hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem case70LogMap_iterate_lipschitz {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (r : ℕ) (u v : Fin 3 → ℝ) :
    infNorm3 ((case70LogMap α C)^[r] u - (case70LogMap α C)^[r] v) ≤
      (2 : ℝ) ^ r * infNorm3 (u - v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc
      infNorm3 (case70LogMap α C ((case70LogMap α C)^[r] u) -
          case70LogMap α C ((case70LogMap α C)^[r] v))
        ≤ 2 * infNorm3 ((case70LogMap α C)^[r] u - (case70LogMap α C)^[r] v) :=
          case70LogMap_two_lipschitz hα hC _ _
      _ ≤ 2 * ((2 : ℝ) ^ r * infNorm3 (u - v)) := mul_le_mul_of_nonneg_left ih zero_le_two
      _ = 2 * (2 : ℝ) ^ r * infNorm3 (u - v) := by ring

/-- 1D Mean-Value Lipschitz bridge in unweighted `infNorm3` on `[a, b]³`. -/
theorem infNorm3_lipschitz_of_fderiv_bound
    {G : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {a b κ : ℝ}
    (hdiff : ∀ p : Fin 3 → ℝ, DifferentiableAt ℝ G p)
    (hjac : ∀ p : Fin 3 → ℝ, (∀ i, a ≤ p i ∧ p i ≤ b) → ∀ i : Fin 3,
      ∑ j : Fin 3, |(fderiv ℝ (fun y => G y i) p) (Pi.single j 1)| ≤ κ) :
    ∀ u v : Fin 3 → ℝ,
      (∀ i, a ≤ u i ∧ u i ≤ b) →
      (∀ i, a ≤ v i ∧ v i ≤ b) →
      infNorm3 (G u - G v) ≤ κ * infNorm3 (u - v) := by
  intro u v hu hv
  rw [infNorm3_le_iff]
  intro i
  let γ : ℝ → Fin 3 → ℝ := fun t j => v j + t * (u j - v j)
  have hγ_box : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin 3, a ≤ γ t j ∧ γ t j ≤ b := by
    intro t ⟨ht0, ht1⟩ j
    obtain ⟨u1, u2⟩ := hu j; obtain ⟨v1, v2⟩ := hv j
    dsimp [γ]; constructor <;> nlinarith
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (u - v) t := by
    intro t; rw [hasDerivAt_pi]; intro j; dsimp [γ]
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id t).mul_const (u j - v j)
  have hcomp_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => G (γ s) i) ((fderiv ℝ (fun y => G y i) (γ t)) (u - v)) t := by
    intro t
    exact ((projCLM i).differentiableAt.comp (γ t) (hdiff (γ t))).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv t)
  have hcont : ContinuousOn (fun s => G (γ s) i) (Icc 0 1) :=
    fun t _ => (hcomp_deriv t).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s => G (γ s) i)
    (fun t => (fderiv ℝ (fun y => G y i) (γ t)) (u - v)) zero_lt_one
    hcont (fun t _ => hcomp_deriv t)
  have hγ1 : γ 1 = u := by ext j; dsimp [γ]; ring
  have hγ0 : γ 0 = v := by ext j; dsimp [γ]; ring
  rw [hγ1, hγ0, sub_zero, div_one] at hc_eq
  let L := fderiv ℝ (fun y => G y i) (γ c)
  have huv_decomp : u - v = ∑ j : Fin 3, (u j - v j) • Pi.single j (1 : ℝ) := by
    ext k; rw [Finset.sum_apply, Fin.sum_univ_three]; fin_cases k <;> simp
  have hL_eval : G u i - G v i = ∑ j : Fin 3, (u j - v j) * L (Pi.single j 1) := by
    rw [← hc_eq]
    change L (u - v) = _
    conv_lhs => rw [huv_decomp]
    simp [map_sum, map_smul, smul_eq_mul]
  have hrow := hjac (γ c) (hγ_box c ⟨hc_mem.1.le, hc_mem.2.le⟩) i
  calc
    |(G u - G v) i| = |∑ j : Fin 3, (u j - v j) * L (Pi.single j 1)| := by
        change |G u i - G v i| = _; rw [hL_eval]
    _ ≤ ∑ j : Fin 3, |(u j - v j) * L (Pi.single j 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, |L (Pi.single j 1)| * infNorm3 (u - v) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (abs_le_infNorm3 (u - v) j) (abs_nonneg _)
    _ = (∑ j : Fin 3, |L (Pi.single j 1)|) * infNorm3 (u - v) := (Finset.sum_mul _ _ _).symm
    _ ≤ κ * infNorm3 (u - v) := mul_le_mul_of_nonneg_right hrow (infNorm3_nonneg _)

/-! ### Integer-Scaled Outward-Rounded Interval Certifier for `(α, C) = (20, 1)` -/

def ivScale : ℤ := 1000000

abbrev Iv := ℤ × ℤ

def inIv (I : Iv) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ (ivScale : ℝ) * x ∧ (ivScale : ℝ) * x ≤ (I.2 : ℝ)

def cdivZ (a b : ℤ) : ℤ := -((-a) / b)

theorem mul_ediv_le_int (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((b * (a / b) : ℤ) : ℝ) ≤ (a : ℝ) := by
  have h1 := Int.mul_ediv_add_emod a b
  have h2 := Int.emod_nonneg a hb.ne'
  have hle : b * (a / b) ≤ a := by linarith
  exact_mod_cast hle

theorem le_mul_cdivZ (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) ≤ ((b * cdivZ a b : ℤ) : ℝ) := by
  unfold cdivZ
  have h1 := Int.mul_ediv_add_emod (-a) b
  have h2 := Int.emod_nonneg (-a) hb.ne'
  have hle : a ≤ b * -((-a) / b) := by linarith
  exact_mod_cast hle

def ivAdd (I J : Iv) : Iv := (I.1 + J.1, I.2 + J.2)

def ivNeg (I : Iv) : Iv := (-I.2, -I.1)

def ivMul (I J : Iv) : Iv :=
  let p1 := I.1 * J.1
  let p2 := I.1 * J.2
  let p3 := I.2 * J.1
  let p4 := I.2 * J.2
  (min (min p1 p2) (min p3 p4) / ivScale,
   cdivZ (max (max p1 p2) (max p3 p4)) ivScale)

def ivRatioSelf (xI AI : Iv) : Iv :=
  ((ivScale * xI.1) / (AI.2 + xI.1), cdivZ (ivScale * xI.2) (AI.1 + xI.2))

def ivStep70 (aI CI uI vI wI : Iv) : Iv :=
  let num_lo := aI.1 + wI.1
  let num_hi := aI.2 + wI.2
  let CvI := ivMul CI vI
  let den_lo := CvI.1 + uI.1
  let den_hi := CvI.2 + uI.2
  ((ivScale * num_lo) / den_hi, cdivZ (ivScale * num_hi) den_lo)

def ivAbsHi (I : Iv) : ℤ := max (Int.natAbs I.1 : ℤ) (Int.natAbs I.2 : ℤ)

theorem inIv_add {I J : Iv} {x y : ℝ} (hx : inIv I x) (hy : inIv J y) :
    inIv (ivAdd I J) (x + y) := by
  unfold inIv ivAdd at *; push_cast; constructor <;> linarith

theorem inIv_neg {I : Iv} {x : ℝ} (hx : inIv I x) :
    inIv (ivNeg I) (-x) := by
  unfold inIv ivNeg at *; push_cast; constructor <;> linarith

theorem inIv_abs_le {I : Iv} {x : ℝ} (hx : inIv I x) :
    (ivScale : ℝ) * |x| ≤ (ivAbsHi I : ℝ) := by
  have hS : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
  have habs_mul : (ivScale : ℝ) * |x| = |(ivScale : ℝ) * x| := by
    rw [abs_mul, abs_of_pos hS]
  rw [habs_mul]
  unfold inIv at hx
  have hlo_z : -ivAbsHi I ≤ I.1 := by unfold ivAbsHi; omega
  have hhi_z : I.2 ≤ ivAbsHi I := by unfold ivAbsHi; omega
  have hlo : -(ivAbsHi I : ℝ) ≤ (I.1 : ℝ) := by exact_mod_cast hlo_z
  have hhi : (I.2 : ℝ) ≤ (ivAbsHi I : ℝ) := by exact_mod_cast hhi_z
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem rect_product_bounds {a₁ a₂ b₁ b₂ x y : ℝ}
    (hx1 : a₁ ≤ x) (hx2 : x ≤ a₂) (hy1 : b₁ ≤ y) (hy2 : y ≤ b₂) :
    min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ x * y ∧
    x * y ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
  rcases le_total 0 x with hx0 | hx0
  · have hlo : min (x * b₁) (x * b₂) ≤ x * y := by
      have : x * b₁ ≤ x * y := mul_le_mul_of_nonneg_left hy1 hx0
      exact (min_le_left _ _).trans this
    have hhi : x * y ≤ max (x * b₁) (x * b₂) := by
      have : x * y ≤ x * b₂ := mul_le_mul_of_nonneg_left hy2 hx0
      exact this.trans (le_max_right _ _)
    have xb1_lo : min (a₁ * b₁) (a₂ * b₁) ≤ x * b₁ := by
      rcases le_total 0 b₁ with hb1 | hb1
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hb1)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hb1)
    have xb2_lo : min (a₁ * b₂) (a₂ * b₂) ≤ x * b₂ := by
      rcases le_total 0 b₂ with hb2 | hb2
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hb2)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hb2)
    have xb1_hi : x * b₁ ≤ max (a₁ * b₁) (a₂ * b₁) := by
      rcases le_total 0 b₁ with hb1 | hb1
      · exact (mul_le_mul_of_nonneg_right hx2 hb1).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx1 hb1).trans (le_max_left _ _)
    have xb2_hi : x * b₂ ≤ max (a₁ * b₂) (a₂ * b₂) := by
      rcases le_total 0 b₂ with hb2 | hb2
      · exact (mul_le_mul_of_nonneg_right hx2 hb2).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx1 hb2).trans (le_max_left _ _)
    constructor
    · have : min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ min (x * b₁) (x * b₂) := by
        refine le_min ?_ ?_
        · exact (le_min ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_right _ _).trans (min_le_left _ _))).trans xb1_lo
        · exact (le_min ((min_le_left _ _).trans (min_le_right _ _))
            ((min_le_right _ _).trans (min_le_right _ _))).trans xb2_lo
      exact this.trans hlo
    · have : max (x * b₁) (x * b₂) ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
        refine max_le ?_ ?_
        · exact xb1_hi.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
            ((le_max_left _ _).trans (le_max_right _ _)))
        · exact xb2_hi.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
            ((le_max_right _ _).trans (le_max_right _ _)))
      exact hhi.trans this
  · have hlo : x * b₂ ≤ x * y := mul_le_mul_of_nonpos_left hy2 hx0
    have hhi : x * y ≤ x * b₁ := mul_le_mul_of_nonpos_left hy1 hx0
    have xb2_lo : min (a₁ * b₂) (a₂ * b₂) ≤ x * b₂ := by
      rcases le_total 0 b₂ with hb2 | hb2
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hb2)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hb2)
    have xb1_hi : x * b₁ ≤ max (a₁ * b₁) (a₂ * b₁) := by
      rcases le_total 0 b₁ with hb1 | hb1
      · exact (mul_le_mul_of_nonneg_right hx2 hb1).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx1 hb1).trans (le_max_left _ _)
    constructor
    · exact ((le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))).trans xb2_lo).trans hlo
    · exact hhi.trans (xb1_hi.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))))

theorem inIv_mul {I J : Iv} {x y : ℝ} (hx : inIv I x) (hy : inIv J y) :
    inIv (ivMul I J) (x * y) := by
  unfold inIv ivMul at *
  have hS_int : (0 : ℤ) < ivScale := by decide
  have hS : (0 : ℝ) < (ivScale : ℝ) := by exact_mod_cast hS_int
  obtain ⟨hlo, hhi⟩ := rect_product_bounds hx.1 hx.2 hy.1 hy.2
  have hprod_eq : ((ivScale : ℝ) * x) * ((ivScale : ℝ) * y) =
      (ivScale : ℝ) * ((ivScale : ℝ) * (x * y)) := by ring
  rw [hprod_eq] at hlo hhi
  have h1 := mul_ediv_le_int
    (min (min (I.1 * J.1) (I.1 * J.2)) (min (I.2 * J.1) (I.2 * J.2))) hS_int
  have h2 := le_mul_cdivZ
    (max (max (I.1 * J.1) (I.1 * J.2)) (max (I.2 * J.1) (I.2 * J.2))) hS_int
  push_cast at h1 h2
  exact ⟨le_of_mul_le_mul_left (h1.trans hlo) hS, le_of_mul_le_mul_left (hhi.trans h2) hS⟩

theorem inIv_ratioSelf {xI AI : Iv} {x A : ℝ}
    (hx0 : 0 ≤ xI.1) (hA0 : 0 ≤ AI.1) (hsum : 0 < AI.1 + xI.1)
    (hx : inIv xI x) (hA : inIv AI A) :
    inIv (ivRatioSelf xI AI) (x / (A + x)) := by
  unfold inIv ivRatioSelf at *
  have hS_int : (0 : ℤ) < ivScale := by decide
  have hS : (0 : ℝ) < (ivScale : ℝ) := by exact_mod_cast hS_int
  have hxI_le : xI.1 ≤ xI.2 := by exact_mod_cast (hx.1.trans hx.2)
  have hAI_le : AI.1 ≤ AI.2 := by exact_mod_cast (hA.1.trans hA.2)
  have hd1_pos : 0 < AI.2 + xI.1 := by omega
  have hd2_pos : 0 < AI.1 + xI.2 := by omega
  have hAx_pos : 0 < A + x := by
    have h1 : (0 : ℝ) < (AI.1 : ℝ) + (xI.1 : ℝ) := by exact_mod_cast hsum
    have h2 : (AI.1 : ℝ) + (xI.1 : ℝ) ≤ (ivScale : ℝ) * (A + x) := by linarith
    exact pos_of_mul_pos_right (lt_of_lt_of_le h1 h2) hS.le
  have hxR0 : (0 : ℝ) ≤ (xI.1 : ℝ) := by exact_mod_cast hx0
  have hAR0 : (0 : ℝ) ≤ (AI.1 : ℝ) := by exact_mod_cast hA0
  constructor
  · have h1 := mul_ediv_le_int (ivScale * xI.1) hd1_pos
    have hd1R : (0 : ℝ) < ((AI.2 + xI.1 : ℤ) : ℝ) := by exact_mod_cast hd1_pos
    have h2 : ((AI.2 + xI.1 : ℤ) : ℝ) *
        ((((ivScale * xI.1) / (AI.2 + xI.1) : ℤ) : ℝ) * (A + x)) ≤
        ((AI.2 + xI.1 : ℤ) : ℝ) * ((ivScale : ℝ) * x) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hAx_pos.le
      have hcross : ((ivScale * xI.1 : ℤ) : ℝ) * (A + x) ≤
          ((AI.2 + xI.1 : ℤ) : ℝ) * ((ivScale : ℝ) * x) := by
        push_cast
        have hx_nn : 0 ≤ x := by nlinarith [hx.1]
        have hA_nn : 0 ≤ A := by nlinarith [hA.1]
        nlinarith [hx.1, hA.2, mul_nonneg hxR0 hA_nn]
      push_cast at hmul hcross ⊢
      linarith
    have h3 := le_of_mul_le_mul_left h2 hd1R
    dsimp only
    rw [← mul_div_assoc, le_div_iff₀ hAx_pos]
    exact h3
  · have h1 := le_mul_cdivZ (ivScale * xI.2) hd2_pos
    have hd2R : (0 : ℝ) < ((AI.1 + xI.2 : ℤ) : ℝ) := by exact_mod_cast hd2_pos
    have h2 : ((AI.1 + xI.2 : ℤ) : ℝ) * ((ivScale : ℝ) * x) ≤
        ((AI.1 + xI.2 : ℤ) : ℝ) *
          ((cdivZ (ivScale * xI.2) (AI.1 + xI.2) : ℝ) * (A + x)) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hAx_pos.le
      have hcross : ((AI.1 + xI.2 : ℤ) : ℝ) * ((ivScale : ℝ) * x) ≤
          ((ivScale * xI.2 : ℤ) : ℝ) * (A + x) := by
        push_cast
        have hx_nn : 0 ≤ x := by nlinarith [hx.1]
        nlinarith [hx.2, hA.1, mul_nonneg hAR0 hx_nn]
      push_cast at hmul hcross ⊢
      linarith
    have h3 := le_of_mul_le_mul_left h2 hd2R
    dsimp only
    rw [← mul_div_assoc, div_le_iff₀ hAx_pos]
    exact h3

theorem inIv_step70 {aI CI uI vI wI : Iv} {α C u v w : ℝ}
    (hn0 : 0 ≤ aI.1 + wI.1) (hd0 : 0 < (ivMul CI vI).1 + uI.1)
    (ha : inIv aI α) (hC : inIv CI C) (hu : inIv uI u) (hv : inIv vI v) (hw : inIv wI w) :
    inIv (ivStep70 aI CI uI vI wI) (case70Step α C u v w) := by
  have hCv : inIv (ivMul CI vI) (C * v) := inIv_mul hC hv
  have hnum : inIv (ivAdd aI wI) (α + w) := inIv_add ha hw
  have hden : inIv (ivAdd (ivMul CI vI) uI) (C * v + u) := inIv_add hCv hu
  unfold ivStep70 case70Step
  unfold inIv ivAdd at hnum hden
  unfold inIv
  have hS_int : (0 : ℤ) < ivScale := by decide
  have hS : (0 : ℝ) < (ivScale : ℝ) := by exact_mod_cast hS_int
  have hden_le : (ivMul CI vI).1 + uI.1 ≤ (ivMul CI vI).2 + uI.2 := by
    exact_mod_cast (hden.1.trans hden.2)
  have hd_hi_pos : 0 < (ivMul CI vI).2 + uI.2 := by omega
  have hden_pos : 0 < C * v + u := by
    have h1 : (0 : ℝ) < (((ivMul CI vI).1 + uI.1 : ℤ) : ℝ) := by exact_mod_cast hd0
    exact pos_of_mul_pos_right (lt_of_lt_of_le h1 hden.1) hS.le
  have hn_pos : 0 ≤ α + w := by
    have h1 : (0 : ℝ) ≤ ((aI.1 + wI.1 : ℤ) : ℝ) := by exact_mod_cast hn0
    exact nonneg_of_mul_nonneg_right (h1.trans hnum.1) hS
  have hnR0 : (0 : ℝ) ≤ ((aI.1 + wI.1 : ℤ) : ℝ) := by exact_mod_cast hn0
  constructor
  · have hb := mul_ediv_le_int (ivScale * (aI.1 + wI.1)) hd_hi_pos
    have hd_hiR : (0 : ℝ) < (((ivMul CI vI).2 + uI.2 : ℤ) : ℝ) := by exact_mod_cast hd_hi_pos
    have h2 : (((ivMul CI vI).2 + uI.2 : ℤ) : ℝ) *
        ((((ivScale * (aI.1 + wI.1)) / ((ivMul CI vI).2 + uI.2) : ℤ) : ℝ) * (C * v + u)) ≤
        (((ivMul CI vI).2 + uI.2 : ℤ) : ℝ) * ((ivScale : ℝ) * (α + w)) := by
      have hmul := mul_le_mul_of_nonneg_right hb hden_pos.le
      have hcross : ((ivScale * (aI.1 + wI.1) : ℤ) : ℝ) * (C * v + u) ≤
          (((ivMul CI vI).2 + uI.2 : ℤ) : ℝ) * ((ivScale : ℝ) * (α + w)) := by
        push_cast at hnum hden hnR0 ⊢
        have hprod := mul_le_mul hnum.1 hden.2 (mul_nonneg hS.le hden_pos.le)
          (hnR0.trans hnum.1)
        linarith
      push_cast at hmul hcross ⊢
      linarith
    have h3 := le_of_mul_le_mul_left h2 hd_hiR
    dsimp only
    rw [← mul_div_assoc, le_div_iff₀ hden_pos]
    exact h3
  · have hb := le_mul_cdivZ (ivScale * (aI.2 + wI.2)) hd0
    have hd_loR : (0 : ℝ) < (((ivMul CI vI).1 + uI.1 : ℤ) : ℝ) := by exact_mod_cast hd0
    have h2' : (((ivMul CI vI).1 + uI.1 : ℤ) : ℝ) * ((ivScale : ℝ) * (α + w)) ≤
        (((ivMul CI vI).1 + uI.1 : ℤ) : ℝ) *
          (((cdivZ (ivScale * (aI.2 + wI.2)) ((ivMul CI vI).1 + uI.1) : ℤ) : ℝ) * (C * v + u)) := by
      have hmul := mul_le_mul_of_nonneg_right hb hden_pos.le
      have hcross : (((ivMul CI vI).1 + uI.1 : ℤ) : ℝ) * ((ivScale : ℝ) * (α + w)) ≤
          ((ivScale * (aI.2 + wI.2) : ℤ) : ℝ) * (C * v + u) := by
        have hd_loR' : (0 : ℝ) ≤ ((ivMul CI vI).1 : ℝ) + (uI.1 : ℝ) := by
          exact_mod_cast hd0.le
        push_cast at hnum hden ⊢
        have hprod := mul_le_mul hden.1 hnum.2 (mul_nonneg hS.le hn_pos)
          (hd_loR'.trans hden.1)
        linarith
      push_cast at hmul hcross ⊢
      linarith
    have h3 := le_of_mul_le_mul_left h2' hd_loR
    dsimp only
    rw [← mul_div_assoc, div_le_iff₀ hden_pos]
    exact h3

abbrev IvVec3 := Iv × Iv × Iv
abbrev IvMat3 := IvVec3 × IvVec3 × IvVec3

def ivVecGet (v : IvVec3) : Fin 3 → Iv
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

def ivMatGet (M : IvMat3) : Fin 3 → Fin 3 → Iv
  | 0, c => ivVecGet M.1 c
  | 1, c => ivVecGet M.2.1 c
  | 2, c => ivVecGet M.2.2 c

def ivRowComb (r0 r1 r2 : Iv) (M : IvMat3) : IvVec3 :=
  (ivAdd (ivAdd (ivMul r0 M.1.1) (ivMul r1 M.2.1.1)) (ivMul r2 M.2.2.1),
   ivAdd (ivAdd (ivMul r0 M.1.2.1) (ivMul r1 M.2.1.2.1)) (ivMul r2 M.2.2.2.1),
   ivAdd (ivAdd (ivMul r0 M.1.2.2) (ivMul r1 M.2.1.2.2)) (ivMul r2 M.2.2.2.2))

def ivStateJacStep70 (aI CI : Iv) (st : IvVec3 × IvMat3) : Option (IvVec3 × IvMat3) :=
  let (uI, vI, wI) := st.1
  let JI := st.2
  let CvI := ivMul CI vI
  if 0 < uI.1 ∧ 0 ≤ CvI.1 ∧ 0 ≤ wI.1 ∧ 0 < aI.1 then
    let r0 := ivNeg (ivRatioSelf uI CvI)
    let r1 := ivNeg (ivRatioSelf CvI uI)
    let r2 := ivRatioSelf wI aI
    let nrow := ivRowComb r0 r1 r2 JI
    let nxtZ := ivStep70 aI CI uI vI wI
    some ((vI, wI, nxtZ), (JI.2.1, JI.2.2, nrow))
  else
    none

def ivStateJacIter70 (aI CI : Iv) : ℕ → IvVec3 → Option (IvVec3 × IvMat3)
  | 0, zI₀ =>
      let z : Iv := (0, 0)
      let o : Iv := (ivScale, ivScale)
      some (zI₀, ((o, z, z), (z, o, z), (z, z, o)))
  | m + 1, zI₀ =>
      match ivStateJacIter70 aI CI m zI₀ with
      | none => none
      | some st => ivStateJacStep70 aI CI st

theorem ivStateJacIter70_sound {aI CI : Iv} {α C : ℝ}
    (ha : inIv aI α) (hC : inIv CI C) :
    ∀ (m : ℕ) (zI₀ : IvVec3) (z₀ : Fin 3 → ℝ) (zI_m : IvVec3) (JI_m : IvMat3),
      (∀ i, inIv (ivVecGet zI₀ i) (z₀ i)) →
      ivStateJacIter70 aI CI m zI₀ = some (zI_m, JI_m) →
      (∀ i, inIv (ivVecGet zI_m i) (((case70StateMap α C)^[m] z₀) i)) ∧
      (∀ i j, inIv (ivMatGet JI_m i j) (case70LogJacMat α C m z₀ i j))
  | 0, zI₀, z₀, zI_m, JI_m, hz₀, hiter => by
      simp only [ivStateJacIter70, Option.some.injEq, Prod.mk.injEq] at hiter
      rcases hiter with ⟨rfl, rfl⟩
      refine ⟨hz₀, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [ivMatGet, ivVecGet, case70LogJacMat, inIv]
  | m + 1, zI₀, z₀, zI_m, JI_m, hz₀, hiter => by
      simp only [ivStateJacIter70] at hiter
      cases hm_eq : ivStateJacIter70 aI CI m zI₀ with
      | none => rw [hm_eq] at hiter; simp at hiter
      | some st =>
        rw [hm_eq] at hiter
        obtain ⟨hz_m, hJ_m⟩ := ivStateJacIter70_sound ha hC m zI₀ z₀ st.1 st.2 hz₀ hm_eq
        rcases st with ⟨⟨uI, vI, wI⟩, JI⟩
        dsimp only [ivStateJacStep70] at hiter
        split_ifs at hiter with hguard
        simp only [Option.some.injEq, Prod.mk.injEq] at hiter
        rcases hiter with ⟨rfl, rfl⟩
        rcases hguard with ⟨hu0, hCv0, hw0, ha0⟩
        let zm := (case70StateMap α C)^[m] z₀
        have huI : inIv uI (zm 0) := hz_m 0
        have hvI : inIv vI (zm 1) := hz_m 1
        have hwI : inIv wI (zm 2) := hz_m 2
        have hCvI : inIv (ivMul CI vI) (C * zm 1) := inIv_mul hC hvI
        have hr0 : inIv (ivNeg (ivRatioSelf uI (ivMul CI vI)))
            (case70LogJacRow α C zm 0) := by
          have hq1 := inIv_ratioSelf hu0.le hCv0 (by omega) huI hCvI
          rw [add_comm (C * zm 1) (zm 0)] at hq1
          simpa [case70LogJacRow] using inIv_neg hq1
        have hr1 : inIv (ivNeg (ivRatioSelf (ivMul CI vI) uI))
            (case70LogJacRow α C zm 1) := by
          have hq2 := inIv_ratioSelf hCv0 hu0.le (by omega) hCvI huI
          simpa [case70LogJacRow] using inIv_neg hq2
        have hr2 : inIv (ivRatioSelf wI aI) (case70LogJacRow α C zm 2) := by
          simpa [case70LogJacRow] using inIv_ratioSelf hw0 ha0.le (by omega) hwI ha
        have hnxt : inIv (ivStep70 aI CI uI vI wI)
            (case70Step α C (zm 0) (zm 1) (zm 2)) :=
          inIv_step70 (by omega) (by omega) ha hC huI hvI hwI
        refine ⟨?_, ?_⟩
        · intro i; rw [Function.iterate_succ_apply']; fin_cases i
          · exact hvI
          · exact hwI
          · exact hnxt
        · intro i c; fin_cases i
          · exact hJ_m 1 c
          · exact hJ_m 2 c
          · fin_cases c <;>
            · dsimp [ivMatGet, ivVecGet, ivRowComb, case70LogJacMat]
              exact inIv_add (inIv_add (inIv_mul hr0 (hJ_m 0 _)) (inIv_mul hr1 (hJ_m 1 _)))
                (inIv_mul hr2 (hJ_m 2 _))

def ratToIv (q : ℚ) : Iv :=
  ((ivScale * q.num) / q.den, cdivZ (ivScale * q.num) q.den)

theorem inIv_ratToIv (q : ℚ) : inIv (ratToIv q) (q : ℝ) := by
  unfold inIv ratToIv
  dsimp only
  have hden_pos : (0 : ℤ) < q.den := Nat.cast_pos.mpr q.pos
  have hdenR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have h1 := mul_ediv_le_int (ivScale * q.num) hden_pos
  have h2 := le_mul_cdivZ (ivScale * q.num) hden_pos
  rw [Rat.cast_def q, ← mul_div_assoc]
  exact ⟨(le_div_iff₀' hdenR).mpr (by exact_mod_cast h1),
    (div_le_iff₀' hdenR).mpr (by exact_mod_cast h2)⟩

def checkRowAbsLe (r : IvVec3) (κ : ℚ) : Prop :=
  (((ivAbsHi r.1 + ivAbsHi r.2.1 + ivAbsHi r.2.2 : ℤ) : ℚ) / (ivScale : ℚ)) ≤ κ

instance (r : IvVec3) (κ : ℚ) : Decidable (checkRowAbsLe r κ) := by
  unfold checkRowAbsLe; infer_instance

def checkSingleBox70 (α C L U : ℚ) (m : ℕ) (κ : ℚ) : Bool :=
  let aI := ratToIv α
  let CI := ratToIv C
  let bI : Iv := ((ivScale * L.num) / (L.den : ℤ), cdivZ (ivScale * U.num) (U.den : ℤ))
  match ivStateJacIter70 aI CI m (bI, bI, bI) with
  | none => false
  | some (_, JI) =>
      decide (checkRowAbsLe JI.1 κ ∧ checkRowAbsLe JI.2.1 κ ∧ checkRowAbsLe JI.2.2 κ)

theorem singleBox70_sound {α C L U : ℚ} {m : ℕ} {κ : ℚ}
    (hα : 0 < α) (hC : 0 < C) (hL : 0 < L) (hLU : L ≤ U)
    (hchk : checkSingleBox70 α C L U m κ = true) :
    ∀ u : Fin 3 → ℝ, (∀ i, Real.log (L : ℝ) ≤ u i ∧ u i ≤ Real.log (U : ℝ)) →
      ∀ i : Fin 3,
        (∑ j : Fin 3,
          |(fderiv ℝ
            (fun y : Fin 3 → ℝ =>
              Real.log (((case70StateMap (α : ℝ) (C : ℝ))^[m]
                (fun k => Real.exp (y k))) i)) u)
            (Pi.single j 1)|) ≤ (κ : ℝ) := by
  unfold checkSingleBox70 at hchk
  dsimp only at hchk
  let bI : Iv := ((ivScale * L.num) / (L.den : ℤ), cdivZ (ivScale * U.num) (U.den : ℤ))
  cases hiter : ivStateJacIter70 (ratToIv α) (ratToIv C) m (bI, bI, bI) with
  | none =>
    rw [hiter] at hchk; simp at hchk
  | some st =>
    rw [hiter] at hchk
    obtain ⟨hr0, hr1, hr2⟩ := of_decide_eq_true hchk
    intro u hu i
    let z₀ : Fin 3 → ℝ := fun r => Real.exp (u r)
    have hS_pos : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
    have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hUR : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le hLR (by exact_mod_cast hLU)
    have hz₀_bI : ∀ r : Fin 3, inIv (ivVecGet (bI, bI, bI) r) (z₀ r) := by
      intro r
      obtain ⟨h1, h2⟩ := hu r
      have hzL : (L : ℝ) ≤ z₀ r := by simpa [z₀, Real.exp_log hLR] using Real.exp_le_exp.mpr h1
      have hzU : z₀ r ≤ (U : ℝ) := by simpa [z₀, Real.exp_log hUR] using Real.exp_le_exp.mpr h2
      have hb_lo : (bI.1 : ℝ) ≤ (ivScale : ℝ) * z₀ r :=
        (inIv_ratToIv L).1.trans (mul_le_mul_of_nonneg_left hzL hS_pos.le)
      have hb_hi : (ivScale : ℝ) * z₀ r ≤ (bI.2 : ℝ) :=
        (mul_le_mul_of_nonneg_left hzU hS_pos.le).trans (inIv_ratToIv U).2
      fin_cases r <;> exact ⟨hb_lo, hb_hi⟩
    obtain ⟨_, hJI_m⟩ := ivStateJacIter70_sound (inIv_ratToIv α) (inIv_ratToIv C)
      m (bI, bI, bI) z₀ st.1 st.2 hz₀_bI hiter
    have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
    have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    have hfderiv : ∀ j : Fin 3,
        (fderiv ℝ (fun y : Fin 3 → ℝ =>
          Real.log (((case70StateMap (α : ℝ) (C : ℝ))^[m]
            (fun k => Real.exp (y k))) i)) u) (Pi.single j 1) =
        case70LogJacMat (α : ℝ) (C : ℝ) m z₀ i j :=
      fun j => fderiv_case70_log_iterate_single hαR hCR m u i j
    simp_rw [hfderiv]
    unfold checkRowAbsLe at hr0 hr1 hr2
    fin_cases i
    · change (∑ j : Fin 3, |case70LogJacMat (α : ℝ) (C : ℝ) m z₀ 0 j|) ≤ (κ : ℝ)
      rw [Fin.sum_univ_three]
      have habs0 := inIv_abs_le (hJI_m 0 0)
      have habs1 := inIv_abs_le (hJI_m 0 1)
      have habs2 := inIv_abs_le (hJI_m 0 2)
      have hR : (((ivAbsHi st.2.1.1 + ivAbsHi st.2.1.2.1 + ivAbsHi st.2.1.2.2 : ℤ) : ℝ) /
          (ivScale : ℝ)) ≤ (κ : ℝ) := by exact_mod_cast hr0
      push_cast at hR
      dsimp [ivMatGet, ivVecGet] at habs0 habs1 habs2
      exact ((le_div_iff₀' hS_pos).mpr (by linarith)).trans hR
    · change (∑ j : Fin 3, |case70LogJacMat (α : ℝ) (C : ℝ) m z₀ 1 j|) ≤ (κ : ℝ)
      rw [Fin.sum_univ_three]
      have habs0 := inIv_abs_le (hJI_m 1 0)
      have habs1 := inIv_abs_le (hJI_m 1 1)
      have habs2 := inIv_abs_le (hJI_m 1 2)
      have hR : (((ivAbsHi st.2.2.1.1 + ivAbsHi st.2.2.1.2.1 + ivAbsHi st.2.2.1.2.2 : ℤ) : ℝ) /
          (ivScale : ℝ)) ≤ (κ : ℝ) := by exact_mod_cast hr1
      push_cast at hR
      dsimp [ivMatGet, ivVecGet] at habs0 habs1 habs2
      exact ((le_div_iff₀' hS_pos).mpr (by linarith)).trans hR
    · change (∑ j : Fin 3, |case70LogJacMat (α : ℝ) (C : ℝ) m z₀ 2 j|) ≤ (κ : ℝ)
      rw [Fin.sum_univ_three]
      have habs0 := inIv_abs_le (hJI_m 2 0)
      have habs1 := inIv_abs_le (hJI_m 2 1)
      have habs2 := inIv_abs_le (hJI_m 2 2)
      have hR : (((ivAbsHi st.2.2.2.1 + ivAbsHi st.2.2.2.2.1 + ivAbsHi st.2.2.2.2.2 : ℤ) : ℝ) /
          (ivScale : ℝ)) ≤ (κ : ℝ) := by exact_mod_cast hr2
      push_cast at hR
      dsimp [ivMatGet, ivVecGet] at habs0 habs1 habs2
      exact ((le_div_iff₀' hS_pos).mpr (by linarith)).trans hR

/-- Kernel-checked single-box certificate on `B = [67/20, 699/200]³` (`[3.35, 3.495]³`) around
`z̄ = (1 + √161) / 4 ≈ 3.422144` at `(α, C) = (20, 1)` with `m = 12` and `κ = 19 / 20 < 1`. -/
theorem singleBox70_cert_20_1 :
    checkSingleBox70 20 1 (67 / 20) (699 / 200) 12 (19 / 20) = true := by
  decide +kernel

/-- Elementary upper Lipschitz bound for `exp` on `(-∞, ln U]`:
for `0 < x ≤ U` and `0 < y ≤ U`, `|x - y| ≤ U * |log x - log y|`. -/
theorem abs_sub_le_mul_abs_log_sub {U x y : ℝ}
    (hx0 : 0 < x) (hxU : x ≤ U) (hy0 : 0 < y) (hyU : y ≤ U) :
    |x - y| ≤ U * |Real.log x - Real.log y| := by
  rcases le_total x y with hxy | hyx
  · have hexp := Real.add_one_le_exp (Real.log x - Real.log y)
    rw [Real.exp_sub, Real.exp_log hx0, Real.exp_log hy0, le_div_iff₀ hy0] at hexp
    have hdiff : y - x ≤ y * (Real.log y - Real.log x) := by nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [Real.log_le_log hx0 hxy])]
    nlinarith
  · have hexp := Real.add_one_le_exp (Real.log y - Real.log x)
    rw [Real.exp_sub, Real.exp_log hy0, Real.exp_log hx0, le_div_iff₀ hx0] at hexp
    have hdiff : x - y ≤ x * (Real.log x - Real.log y) := by nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [Real.log_le_log hy0 hyx])]
    nlinarith

theorem log_le_sub_one_pos {t : ℝ} (ht : 0 < t) : Real.log t ≤ t - 1 := by
  have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  simpa [Real.log_exp] using Real.log_le_log ht h1

/-- **Certified Local Pure-Thompson Contraction Basin at `(α, C) = (20, 1)` (`B = [67/20, 699/200]³`):**
1. `67/20 < z̄ < 699/200` (`z̄ = (1 + √161)/4`),
2. `T^[12](B) ⊆ B`,
3. `sup_{u ∈ [ln(67/20), ln(699/200)]³} ‖D(T^[12])_log(u)‖_∞ ≤ 19/20 < 1`,
4. Pure-Thompson Lipschitz contraction `d_T(T^[12](x), T^[12](y)) ≤ (19/20) d_T(x, y)` on `B`,
5. Every orbit starting in `B` converges exponentially to `z̄` at rate `(19/20)^{1/12} < 1`. -/
theorem certified_thompson_basin_20_1 :
    let zbar := case70Equilibrium 20 1
    let L : ℝ := 67 / 20
    let U : ℝ := 699 / 200
    let κ : ℝ := 19 / 20
    (L < zbar ∧ zbar < U) ∧
    (∀ z₀ : Fin 3 → ℝ, (∀ i, L ≤ z₀ i ∧ z₀ i ≤ U) →
      ∀ i, L ≤ ((case70StateMap 20 1)^[12] z₀) i ∧ ((case70StateMap 20 1)^[12] z₀) i ≤ U) ∧
    (∀ u : Fin 3 → ℝ, (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) →
      ∀ i : Fin 3,
        (∑ j : Fin 3,
          |(fderiv ℝ (fun y : Fin 3 → ℝ =>
            Real.log (((case70StateMap 20 1)^[12] (fun k => Real.exp (y k))) i)) u)
            (Pi.single j 1)|) ≤ κ) ∧
    (∀ x y : Fin 3 → ℝ,
      (∀ i, L ≤ x i ∧ x i ≤ U) → (∀ i, L ≤ y i ∧ y i ≤ U) →
      infNorm3 (fun i => Real.log (((case70StateMap 20 1)^[12] x) i) -
                         Real.log (((case70StateMap 20 1)^[12] y) i)) ≤
        κ * infNorm3 (fun i => Real.log (x i) - Real.log (y i))) ∧
    (∀ z : ℕ → ℝ,
      (L ≤ z 0 ∧ z 0 ≤ U) → (L ≤ z 1 ∧ z 1 ≤ U) → (L ≤ z 2 ∧ z 2 ≤ U) →
      (∀ n, z (n + 3) = (20 + z (n + 2)) / (z (n + 1) + z n)) →
      Tendsto z atTop (𝓝 zbar) ∧
      ∃ C₀ ≥ 0, ∀ n : ℕ, |z n - zbar| ≤ C₀ * (κ ^ ((1 : ℝ) / 12)) ^ n) := by
  intro zbar L U κ
  have hα : (0 : ℝ) < 20 := by norm_num
  have hC : (0 : ℝ) < 1 := by norm_num
  have hL_pos : 0 < L := by norm_num [L]
  have hU_pos : 0 < U := by norm_num [U]
  -- Sharp 6-digit bounds on `√161`: `1268857 / 100000 < √161 < 1268858 / 100000`
  have hsqrt_bounds : (1268857 / 100000 : ℝ) < Real.sqrt 161 ∧
      Real.sqrt 161 < (1268858 / 100000 : ℝ) := by
    constructor
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1268857 / 100000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1268858 / 100000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hzbar_eq : zbar = (1 + Real.sqrt 161) / 4 := by
    dsimp [zbar, case70Equilibrium]; norm_num
  have hz_bounds : L < zbar ∧ zbar < U := by
    rw [hzbar_eq]; dsimp [L, U]; constructor <;> linarith [hsqrt_bounds.1, hsqrt_bounds.2]
  have hzbar_pos : 0 < zbar := lt_trans hL_pos hz_bounds.1
  have hjac := singleBox70_sound (by norm_num : (0 : ℚ) < 20) (by norm_num : (0 : ℚ) < 1)
    (by norm_num : (0 : ℚ) < 67 / 20) (by norm_num : (67 / 20 : ℚ) ≤ 699 / 200) singleBox70_cert_20_1
  norm_num at hjac
  let G : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u i =>
    Real.log (((case70StateMap 20 1)^[12] (fun k => Real.exp (u k))) i)
  have hdiffG : ∀ p : Fin 3 → ℝ, DifferentiableAt ℝ G p := by
    intro p; rw [differentiableAt_pi]; intro i
    exact (hasFDerivAt_case70_log_iterate hα hC 12 p i).differentiableAt
  have hlipG := infNorm3_lipschitz_of_fderiv_bound hdiffG hjac
  have hlip_xy : ∀ x y : Fin 3 → ℝ,
      (∀ i, L ≤ x i ∧ x i ≤ U) → (∀ i, L ≤ y i ∧ y i ≤ U) →
      infNorm3 (fun i => Real.log (((case70StateMap 20 1)^[12] x) i) -
                         Real.log (((case70StateMap 20 1)^[12] y) i)) ≤
        κ * infNorm3 (fun i => Real.log (x i) - Real.log (y i)) := by
    intro x y hx hy
    let ux : Fin 3 → ℝ := fun k => Real.log (x k)
    let uy : Fin 3 → ℝ := fun k => Real.log (y k)
    have hux : ∀ i, Real.log L ≤ ux i ∧ ux i ≤ Real.log U := fun i =>
      ⟨Real.log_le_log hL_pos (hx i).1, Real.log_le_log (lt_of_lt_of_le hL_pos (hx i).1) (hx i).2⟩
    have huy : ∀ i, Real.log L ≤ uy i ∧ uy i ≤ Real.log U := fun i =>
      ⟨Real.log_le_log hL_pos (hy i).1, Real.log_le_log (lt_of_lt_of_le hL_pos (hy i).1) (hy i).2⟩
    have hexpx : (fun k => Real.exp (ux k)) = x := by
      ext k; exact Real.exp_log (lt_of_lt_of_le hL_pos (hx k).1)
    have hexpy : (fun k => Real.exp (uy k)) = y := by
      ext k; exact Real.exp_log (lt_of_lt_of_le hL_pos (hy k).1)
    have h1 := hlipG ux uy hux huy
    dsimp [G, ux, uy, κ] at h1 ⊢
    rw [hexpx, hexpy] at h1
    exact h1
  -- Deduce forward box invariance `T^[12](B) ⊆ B` from `hlip_xy` and `log` slope bounds!
  let zbar_v : Fin 3 → ℝ := fun _ => zbar
  have hzbar_box : ∀ i, L ≤ zbar_v i ∧ zbar_v i ≤ U := fun _ => ⟨hz_bounds.1.le, hz_bounds.2.le⟩
  have hzbar_fix : ∀ n, (case70StateMap 20 1)^[n] zbar_v = zbar_v :=
    Function.IsFixedPt.iterate (case70StateMap_fixed hα hC)
  have hinv : ∀ z₀ : Fin 3 → ℝ, (∀ i, L ≤ z₀ i ∧ z₀ i ≤ U) →
      ∀ i, L ≤ ((case70StateMap 20 1)^[12] z₀) i ∧ ((case70StateMap 20 1)^[12] z₀) i ≤ U := by
    have hm1 : κ * (U - zbar) ≤ zbar - L := by
      rw [hzbar_eq]; dsimp [κ, L, U]; linarith [hsqrt_bounds.1]
    have hm2 : κ * U * (zbar - L) ≤ L * (U - zbar) := by
      rw [hzbar_eq]; dsimp [κ, L, U]; linarith [hsqrt_bounds.2]
    have hlogU_hi : Real.log U - Real.log zbar ≤ (U - zbar) / zbar := by
      rw [← Real.log_div hU_pos.ne' hzbar_pos.ne']
      have := log_le_sub_one_pos (div_pos hU_pos hzbar_pos)
      have heq : U / zbar - 1 = (U - zbar) / zbar := by field_simp [hzbar_pos.ne']
      linarith
    have hlogL_lo : (zbar - L) / zbar ≤ Real.log zbar - Real.log L := by
      have h1 : Real.log L - Real.log zbar ≤ (L - zbar) / zbar := by
        rw [← Real.log_div hL_pos.ne' hzbar_pos.ne']
        have := log_le_sub_one_pos (div_pos hL_pos hzbar_pos)
        have heq : L / zbar - 1 = (L - zbar) / zbar := by field_simp [hzbar_pos.ne']
        linarith
      have heq2 : -((L - zbar) / zbar) = (zbar - L) / zbar := by ring
      linarith
    have hlogL_hi : Real.log zbar - Real.log L ≤ (zbar - L) / L := by
      rw [← Real.log_div hzbar_pos.ne' hL_pos.ne']
      have := log_le_sub_one_pos (div_pos hzbar_pos hL_pos)
      have heq : zbar / L - 1 = (zbar - L) / L := by field_simp [hL_pos.ne']
      linarith
    have hlogU_lo : (U - zbar) / U ≤ Real.log U - Real.log zbar := by
      have h1 : Real.log zbar - Real.log U ≤ (zbar - U) / U := by
        rw [← Real.log_div hzbar_pos.ne' hU_pos.ne']
        have := log_le_sub_one_pos (div_pos hzbar_pos hU_pos)
        have heq : zbar / U - 1 = (zbar - U) / U := by field_simp [hU_pos.ne']
        linarith
      have heq2 : -((zbar - U) / U) = (U - zbar) / U := by ring
      linarith
    have hκ_pos : 0 < κ := by norm_num [κ]
    have hκ_le1 : κ ≤ 1 := by norm_num [κ]
    have hr1 : κ * (Real.log U - Real.log zbar) ≤ Real.log zbar - Real.log L := by
      calc
        κ * (Real.log U - Real.log zbar) ≤ κ * ((U - zbar) / zbar) :=
            mul_le_mul_of_nonneg_left hlogU_hi hκ_pos.le
        _ = (κ * (U - zbar)) / zbar := (mul_div_assoc κ _ _).symm
        _ ≤ (zbar - L) / zbar := div_le_div_of_nonneg_right hm1 hzbar_pos.le
        _ ≤ Real.log zbar - Real.log L := hlogL_lo
    have hr2 : κ * (Real.log zbar - Real.log L) ≤ Real.log U - Real.log zbar := by
      have hdiv : κ * ((zbar - L) / L) ≤ (U - zbar) / U := by
        rw [← mul_div_assoc, div_le_div_iff₀ hL_pos hU_pos]
        linarith [hm2]
      calc
        κ * (Real.log zbar - Real.log L) ≤ κ * ((zbar - L) / L) :=
            mul_le_mul_of_nonneg_left hlogL_hi hκ_pos.le
        _ ≤ (U - zbar) / U := hdiv
        _ ≤ Real.log U - Real.log zbar := hlogU_lo
    let dL := Real.log zbar - Real.log L
    let dU := Real.log U - Real.log zbar
    have hdL_pos : 0 < dL := sub_pos.mpr (Real.log_lt_log hL_pos hz_bounds.1)
    have hdU_pos : 0 < dU := sub_pos.mpr (Real.log_lt_log hzbar_pos hz_bounds.2)
    have hrmax_min : κ * max dL dU ≤ min dL dU := by
      rcases le_total dL dU with hle | hge
      · rw [max_eq_right hle, min_eq_left hle]; exact hr1
      · rw [max_eq_left hge, min_eq_right hge]; exact hr2
    intro z₀ hz₀ i
    have hnorm_in : infNorm3 (fun k => Real.log (z₀ k) - Real.log zbar) ≤ max dL dU := by
      rw [infNorm3_le_iff]; intro k
      have hkL := Real.log_le_log hL_pos (hz₀ k).1
      have hkU := Real.log_le_log (lt_of_lt_of_le hL_pos (hz₀ k).1) (hz₀ k).2
      exact abs_le.mpr ⟨by linarith [le_max_left dL dU], by linarith [le_max_right dL dU]⟩
    have hout := hlip_xy z₀ zbar_v hz₀ hzbar_box
    rw [hzbar_fix 12] at hout
    have hcoord := (abs_le_infNorm3 _ i).trans
      (hout.trans ((mul_le_mul_of_nonneg_left hnorm_in hκ_pos.le).trans hrmax_min))
    dsimp [zbar_v] at hcoord
    obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp hcoord
    have hzi_pos : 0 < ((case70StateMap 20 1)^[12] z₀) i :=
      iterate_case70StateMap_pos hα hC 12 z₀ (fun k => lt_of_lt_of_le hL_pos (hz₀ k).1) i
    have hlog_ge_L : Real.log L ≤ Real.log (((case70StateMap 20 1)^[12] z₀) i) := by
      have : -min dL dU ≤ Real.log (((case70StateMap 20 1)^[12] z₀) i) - Real.log zbar := hc_lo
      have : min dL dU ≤ dL := min_le_left dL dU
      dsimp [dL] at *; linarith
    have hlog_le_U : Real.log (((case70StateMap 20 1)^[12] z₀) i) ≤ Real.log U := by
      have : Real.log (((case70StateMap 20 1)^[12] z₀) i) - Real.log zbar ≤ min dL dU := hc_hi
      have : min dL dU ≤ dU := min_le_right dL dU
      dsimp [dU] at *; linarith
    exact ⟨(Real.log_le_log_iff hL_pos hzi_pos).mp hlog_ge_L,
      (Real.log_le_log_iff hzi_pos hU_pos).mp hlog_le_U⟩
  refine ⟨hz_bounds, hinv, hjac, hlip_xy, ?_⟩
  -- Part 5: Exponential convergence for every orbit starting in `B`
  intro z hz0 hz1 hz2 hrec
  let z₀ : Fin 3 → ℝ := ![z 0, z 1, z 2]
  have hz₀_box : ∀ i, L ≤ z₀ i ∧ z₀ i ≤ U := by
    intro i; fin_cases i
    · exact hz0
    · exact hz1
    · exact hz2
  have horb : ∀ n : ℕ, (case70StateMap 20 1)^[n] z₀ = ![z n, z (n + 1), z (n + 2)] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext i; fin_cases i
      · rfl
      · rfl
      · dsimp [case70StateMap, case70Step]
        rw [one_mul, ← hrec n, show n + 3 = n + 2 + 1 by omega]
  have hz_pos : ∀ n : ℕ, 0 < z n := by
    intro n
    have := iterate_case70StateMap_pos hα hC n z₀
      (fun i => lt_of_lt_of_le hL_pos (hz₀_box i).1) 0
    rwa [horb n] at this
  -- Induction on `q`: `(T^[12 * q] z₀) ∈ B` and `d_T(T^[12 * q] z₀, zbar_v) ≤ κ^q * D₀`
  let D₀ := infNorm3 (fun i => Real.log (z₀ i) - Real.log zbar)
  have hD₀_nn : 0 ≤ D₀ := infNorm3_nonneg _
  have hκ_pos : 0 < κ := by norm_num [κ]
  have hκ_lt1 : κ < 1 := by norm_num [κ]
  have hblock : ∀ q : ℕ,
      (∀ i, L ≤ ((case70StateMap 20 1)^[12 * q] z₀) i ∧ ((case70StateMap 20 1)^[12 * q] z₀) i ≤ U) ∧
      infNorm3 (fun i => Real.log (((case70StateMap 20 1)^[12 * q] z₀) i) - Real.log zbar) ≤
        κ ^ q * D₀ := by
    intro q
    induction q with
    | zero => simp [hz₀_box, D₀]
    | succ q ih =>
      have hidx : 12 * (q + 1) = 12 + 12 * q := by ring
      rw [hidx, Function.iterate_add_apply]
      have hbox_next := hinv _ ih.1
      have hlip_next := hlip_xy _ zbar_v ih.1 hzbar_box
      rw [hzbar_fix 12] at hlip_next
      refine ⟨hbox_next, ?_⟩
      calc
        infNorm3 (fun i => Real.log (((case70StateMap 20 1)^[12]
            ((case70StateMap 20 1)^[12 * q] z₀)) i) - Real.log zbar)
          ≤ κ * infNorm3 (fun i => Real.log (((case70StateMap 20 1)^[12 * q] z₀) i) - Real.log zbar) :=
            hlip_next
        _ ≤ κ * (κ ^ q * D₀) := mul_le_mul_of_nonneg_left ih.2 hκ_pos.le
        _ = κ ^ (q + 1) * D₀ := by ring
  -- Combine with global `2^r`-Lipschitz bound on `r = n % 12`!
  let ρ : ℝ := κ ^ ((1 : ℝ) / 12)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hκ_pos _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hκ_pos.le hκ_lt1 (by positivity)
  have hρ12 : ρ ^ 12 = κ := by
    dsimp [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ_pos.le]
    norm_num
  let ubar_v : Fin 3 → ℝ := fun _ => Real.log zbar
  have hubar_fix : ∀ r, (case70LogMap 20 1)^[r] ubar_v = ubar_v := by
    intro r
    rw [← log_iterate_eq_case70LogMap_iterate hα hC r ubar_v]
    have hexp_ubar : (fun k : Fin 3 => Real.exp (ubar_v k)) = zbar_v := by
      ext k; exact Real.exp_log hzbar_pos
    rw [hexp_ubar, hzbar_fix r]
  let C_log := (2 : ℝ) ^ 11 * D₀ * (ρ ^ 12)⁻¹
  let U_max := zbar * Real.exp (C_log + 1)
  have hU_max_pos : 0 < U_max := by positivity
  let C₀ := U_max * C_log
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hbound_all : ∀ n : ℕ, |z n - zbar| ≤ C₀ * ρ ^ n := by
    intro n
    let q := n / 12
    let r := n % 12
    have hr_lt : r < 12 := Nat.mod_lt n (by omega)
    have hn_eq : n = r + 12 * q := by
      have := Nat.div_add_mod n 12; omega
    let wq := (case70StateMap 20 1)^[12 * q] z₀
    let uq : Fin 3 → ℝ := fun k => Real.log (wq k)
    have hwq_pos : ∀ k, 0 < wq k :=
      iterate_case70StateMap_pos hα hC (12 * q) z₀ fun k => lt_of_lt_of_le hL_pos (hz₀_box k).1
    have hexp_uq : (fun k => Real.exp (uq k)) = wq := by
      ext k; exact Real.exp_log (hwq_pos k)
    have hlog_n : Real.log (z n) = ((case70LogMap 20 1)^[r] uq) 0 := by
      rw [← log_iterate_eq_case70LogMap_iterate hα hC r uq, hexp_uq]
      dsimp [wq]
      rw [← Function.iterate_add_apply, ← hn_eq, horb n]
      rfl
    have h2r : infNorm3 ((case70LogMap 20 1)^[r] uq - ubar_v) ≤ (2 : ℝ) ^ r * (κ ^ q * D₀) := by
      have h1 := case70LogMap_iterate_lipschitz hα hC r uq ubar_v
      rw [hubar_fix r] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hblock q).2 (by positivity))
    have hpow2 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ 11 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_ρ : κ ^ q ≤ (ρ ^ 12)⁻¹ * ρ ^ n := by
      have h1 : ρ ^ 12 ≤ ρ ^ r := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
      have h2 : κ ^ q = ρ ^ (12 * q) := by rw [← hρ12, ← pow_mul]
      have h3 : ρ ^ 12 * κ ^ q ≤ ρ ^ n := by
        calc
          ρ ^ 12 * κ ^ q = ρ ^ 12 * ρ ^ (12 * q) := by rw [h2]
          _ ≤ ρ ^ r * ρ ^ (12 * q) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ_pos.le _)
          _ = ρ ^ (r + 12 * q) := (pow_add ρ r (12 * q)).symm
          _ = ρ ^ n := by rw [← hn_eq]
      rwa [le_inv_mul_iff₀ (pow_pos hρ_pos 12)]
    have hlog_diff : |Real.log (z n) - Real.log zbar| ≤ C_log * ρ ^ n := by
      have hc0 := (abs_le_infNorm3 ((case70LogMap 20 1)^[r] uq - ubar_v) 0).trans h2r
      dsimp [Pi.sub_apply, ubar_v] at hc0
      rw [← hlog_n] at hc0
      calc
        |Real.log (z n) - Real.log zbar| ≤ (2 : ℝ) ^ r * (κ ^ q * D₀) := hc0
        _ ≤ (2 : ℝ) ^ 11 * (κ ^ q * D₀) := mul_le_mul_of_nonneg_right hpow2 (by positivity)
        _ = (2 : ℝ) ^ 11 * D₀ * κ ^ q := by ring
        _ ≤ (2 : ℝ) ^ 11 * D₀ * ((ρ ^ 12)⁻¹ * ρ ^ n) :=
            mul_le_mul_of_nonneg_left hpow_ρ (by positivity)
        _ = C_log * ρ ^ n := by dsimp [C_log]; ring
    have hρn_le1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
    have hzn_le_Umax : z n ≤ U_max := by
      have h1 : Real.log (z n) ≤ Real.log zbar + (C_log + 1) := by
        have := (abs_le.mp hlog_diff).2
        have hC_nn : 0 ≤ C_log := by positivity
        nlinarith
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (hz_pos n), Real.exp_add, Real.exp_log hzbar_pos] at h2
    have hzbar_le_Umax : zbar ≤ U_max := by
      dsimp [U_max]
      have hC_nn : 0 ≤ C_log := by positivity
      have : 1 ≤ Real.exp (C_log + 1) := Real.one_le_exp (by linarith)
      nlinarith
    calc
      |z n - zbar| ≤ U_max * |Real.log (z n) - Real.log zbar| :=
          abs_sub_le_mul_abs_log_sub (hz_pos n) hzn_le_Umax hzbar_pos hzbar_le_Umax
      _ ≤ U_max * (C_log * ρ ^ n) := mul_le_mul_of_nonneg_left hlog_diff hU_max_pos.le
      _ = C₀ * ρ ^ n := by dsimp [C₀]; ring
  refine ⟨?_, C₀, hC₀_nn, hbound_all⟩
  have hlim0 : Tendsto (fun n : ℕ => C₀ * ρ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).const_mul C₀
  rw [Metric.tendsto_atTop] at hlim0 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim0 ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hbound_all n
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₀_nn (pow_nonneg hρ_pos.le n))] at h2
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h1 h2

/-! ## 5. Large-Box Corner Excursion Obstruction for `m = 1` and All `m ≥ 1` -/

/-- **One-Step Explicit Corner Excursion (`m = 1`):**
For every `α, C > 0` and every `R > log((C + 1) z̄)` (`ρ = e^R > (C + 1) z̄`), the corner
`u_corner = (ū - R, ū - R, ū + R) ∈ Q_R := [ū - R, ū + R]³` jumps at step `1` to
`z_3 > ρ² / (C + 1) > ρ z̄`, so `T_log(u_corner) ∉ Q_R` and `‖DT_log(u_corner)‖_∞ > 1`. -/
theorem one_step_corner_excursion {α C R : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hR : Real.log ((C + 1) * case70Equilibrium α C) < R) :
    let zbar := case70Equilibrium α C
    let ubar := Real.log zbar
    let ρ := Real.exp R
    let z_corner : Fin 3 → ℝ := ![zbar / ρ, zbar / ρ, ρ * zbar]
    let u_corner : Fin 3 → ℝ := ![ubar - R, ubar - R, ubar + R]
    (∀ i : Fin 3, ubar - R ≤ u_corner i ∧ u_corner i ≤ ubar + R) ∧
    ρ ^ 2 / (C + 1) < case70StateMap α C z_corner 2 ∧
    ρ * zbar < ρ ^ 2 / (C + 1) ∧
    ubar + R < case70LogMap α C u_corner 2 ∧
    1 < ∑ j : Fin 3, |case70LogJac α C z_corner 2 j| := by
  intro zbar ubar ρ z_corner u_corner
  have hz : 0 < zbar := case70Equilibrium_pos hα hC
  have hC1 : 0 < C + 1 := by linarith
  have hρ_gt : (C + 1) * zbar < ρ := by
    have := Real.exp_lt_exp.mpr hR
    rwa [Real.exp_log (mul_pos hC1 hz)] at this
  have hρ_pos : 0 < ρ := Real.exp_pos R
  have hR_nn : 0 ≤ R := by
    by_contra hneg; push Not at hneg
    have hquad := case70Equilibrium_quad hα hC
    have hgt1 : 1 < (C + 1) * zbar := by
      by_contra hle; push Not at hle
      have : (C + 1) * zbar ^ 2 ≤ zbar := by nlinarith
      linarith [hquad, hα]
    have : 0 < Real.log ((C + 1) * zbar) := Real.log_pos hgt1
    linarith
  have hbox : ∀ i : Fin 3, ubar - R ≤ u_corner i ∧ u_corner i ≤ ubar + R := by
    intro i; fin_cases i <;> (dsimp [u_corner]; constructor <;> linarith)
  have hz3_eq : case70StateMap α C z_corner 2 =
      ρ * (α + ρ * zbar) / ((C + 1) * zbar) := by
    dsimp [case70StateMap, case70Step, z_corner]
    field_simp [hρ_pos.ne', hC1.ne', hz.ne']
  have hjump : ρ ^ 2 / (C + 1) < case70StateMap α C z_corner 2 := by
    rw [hz3_eq, div_lt_div_iff₀ hC1 (mul_pos hC1 hz)]
    nlinarith [mul_pos hρ_pos hα]
  have hgt_ρzbar : ρ * zbar < ρ ^ 2 / (C + 1) := by
    rw [lt_div_iff₀ hC1]
    nlinarith [hρ_gt, hρ_pos]
  have hexp_u : (fun k => Real.exp (u_corner k)) = z_corner := by
    ext k; fin_cases k
    · dsimp [u_corner, z_corner, ubar, ρ]; rw [Real.exp_sub, Real.exp_log hz]
    · dsimp [u_corner, z_corner, ubar, ρ]; rw [Real.exp_sub, Real.exp_log hz]
    · dsimp [u_corner, z_corner, ubar, ρ]; rw [Real.exp_add, Real.exp_log hz, mul_comm]
  have hlog_eq : case70LogMap α C u_corner 2 = Real.log (case70StateMap α C z_corner 2) := by
    have := congrFun (log_iterate_eq_case70LogMap_iterate hα hC 1 u_corner) 2
    simpa [hexp_u] using this.symm
  have hlog_gt : ubar + R < case70LogMap α C u_corner 2 := by
    rw [hlog_eq]
    have h1 : Real.exp (ubar + R) = ρ * zbar := by
      dsimp [ubar, ρ]; rw [Real.exp_add, Real.exp_log hz, mul_comm]
    rw [← Real.log_exp (ubar + R), h1]
    exact Real.log_lt_log (mul_pos hρ_pos hz) (lt_trans hgt_ρzbar hjump)
  have hjac_gt1 : 1 < ∑ j : Fin 3, |case70LogJac α C z_corner 2 j| := by
    rw [Fin.sum_univ_three]
    simp only [case70LogJac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val']
    have hzc : ∀ i, 0 < z_corner i := by
      intro i; fin_cases i <;> (dsimp [z_corner]; positivity)
    have hd := add_pos (hzc 0) (mul_pos hC (hzc 1))
    have ht0 : z_corner 0 / (z_corner 0 + C * z_corner 1) > 0 := div_pos (hzc 0) hd
    have ht1 : C * z_corner 1 / (z_corner 0 + C * z_corner 1) > 0 := div_pos (mul_pos hC (hzc 1)) hd
    have ht2 : z_corner 2 / (α + z_corner 2) > 0 := div_pos (hzc 2) (add_pos hα (hzc 2))
    rw [abs_neg, abs_neg, abs_of_pos ht0, abs_of_pos ht1, abs_of_pos ht2]
    have hsum1 : z_corner 0 / (z_corner 0 + C * z_corner 1) +
        C * z_corner 1 / (z_corner 0 + C * z_corner 1) = 1 := by
      field_simp [hd.ne']
    linarith
  exact ⟨hbox, hjump, hgt_ρzbar, hlog_gt, hjac_gt1⟩

/-! ### Tropical Scaling Limit & General Fixed-`m` (`∀ m ≥ 1`) Excursion Obstruction -/

def tropTriple : ℕ → ℤ × ℤ × ℤ
  | 0 => (-1, -1, 1)
  | n + 1 =>
      let (e0, e1, e2) := tropTriple n
      (e1, e2, max 0 e2 - max e1 e0)

theorem tropTriple_period_six (n : ℕ) (hn : 1 ≤ n) :
    tropTriple (n + 6) = tropTriple n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : k + 1 + 1 + 6 = (k + 1 + 6) + 1 := by omega
    rw [h1, tropTriple, ih (by omega), ← tropTriple]

theorem tropTriple_has_abs_two (m : ℕ) (hm : 1 ≤ m) :
    let (e0, e1, e2) := tropTriple m
    e0 = 2 ∨ e0 = -2 ∨ e1 = 2 ∨ e1 = -2 ∨ e2 = 2 ∨ e2 = -2 := by
  have hred : ∀ q r : ℕ, 1 ≤ r → r ≤ 6 → tropTriple (r + 6 * q) = tropTriple r := by
    intro q
    induction q with
    | zero => intro r _ _; simp
    | succ q ih =>
      intro r hr1 hr6
      rw [show r + 6 * (q + 1) = (r + 6 * q) + 6 by omega,
          tropTriple_period_six _ (by omega), ih r hr1 hr6]
  let r := (m - 1) % 6 + 1
  let q := (m - 1) / 6
  have hr1 : 1 ≤ r := by omega
  have hr6 : r ≤ 6 := by omega
  have hm_eq : m = r + 6 * q := by
    have := Nat.div_add_mod (m - 1) 6; omega
  rw [hm_eq, hred q r hr1 hr6]
  interval_cases r <;> decide

def tropPrefactor (α C zbar : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (zbar, zbar, zbar)
  | n + 1 =>
      let (e0, e1, e2) := tropTriple n
      let (a0, a1, a2) := tropPrefactor α C zbar n
      let en := max 0 e2
      let ed := max e1 e0
      let num := (if (0 : ℤ) = en then α else 0) + (if e2 = en then a2 else 0)
      let den := (if e1 = ed then C * a1 else 0) + (if e0 = ed then a0 else 0)
      (a1, a2, num / den)

theorem tropPrefactor_pos {α C zbar : ℝ} (hα : 0 < α) (hC : 0 < C) (hz : 0 < zbar) :
    ∀ n : ℕ,
      let (a0, a1, a2) := tropPrefactor α C zbar n
      0 < a0 ∧ 0 < a1 ∧ 0 < a2 := by
  intro n
  induction n with
  | zero => exact ⟨hz, hz, hz⟩
  | succ n ih =>
    rcases hp : tropPrefactor α C zbar n with ⟨a0, a1, a2⟩
    rw [hp] at ih
    rcases ih with ⟨ha0, ha1, ha2⟩
    rcases ht : tropTriple n with ⟨e0, e1, e2⟩
    simp only [tropPrefactor, ht, hp]
    refine ⟨ha1, ha2, div_pos ?_ ?_⟩
    · rcases le_total (0 : ℤ) e2 with h | h
      · have hm : max 0 e2 = e2 := max_eq_right h
        rw [hm]; split_ifs <;> first | contradiction | linarith
      · have hm : max 0 e2 = 0 := max_eq_left h
        rw [hm]; split_ifs <;> first | contradiction | linarith
    · rcases le_total e1 e0 with h | h
      · have hm : max e1 e0 = e0 := max_eq_right h
        rw [hm]; split_ifs <;> first | contradiction | nlinarith
      · have hm : max e1 e0 = e1 := max_eq_left h
        rw [hm]; split_ifs <;> first | contradiction | nlinarith

theorem tendsto_zpow_nonpos {k : ℤ} (hk : k ≤ 0) :
    Tendsto (fun ρ : ℝ => ρ ^ k) atTop (𝓝 (if k = 0 then (1 : ℝ) else 0)) := by
  rcases eq_or_lt_of_le hk with rfl | hneg
  · simp
  · have hne : k ≠ 0 := hneg.ne
    simp only [hne, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p : ℕ, k = -((p + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [hp]
    have hpow : Tendsto (fun ρ : ℝ => ρ ^ (p + 1)) atTop atTop :=
      tendsto_pow_atTop (by omega)
    exact (tendsto_inv_atTop_zero.comp hpow).congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      dsimp only [Function.comp_apply]
      rw [zpow_neg, zpow_natCast]

theorem corner_orbit_tropical_limit {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    let zbar := case70Equilibrium α C
    ∀ n : ℕ,
      let (e0, e1, e2) := tropTriple n
      let (a0, a1, a2) := tropPrefactor α C zbar n
      let zn := fun ρ : ℝ => (case70StateMap α C)^[n] ![zbar / ρ, zbar / ρ, ρ * zbar]
      Tendsto (fun ρ : ℝ => ρ ^ (-e0) * zn ρ 0) atTop (𝓝 a0) ∧
      Tendsto (fun ρ : ℝ => ρ ^ (-e1) * zn ρ 1) atTop (𝓝 a1) ∧
      Tendsto (fun ρ : ℝ => ρ ^ (-e2) * zn ρ 2) atTop (𝓝 a2) := by
  intro zbar n
  have hz : 0 < zbar := case70Equilibrium_pos hα hC
  induction n with
  | zero =>
    simp only [tropTriple, tropPrefactor, Function.iterate_zero_apply]
    refine ⟨?_, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      simp [div_eq_inv_mul]; field_simp [hρ.ne']
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      simp [div_eq_inv_mul]; field_simp [hρ.ne']
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      simp; field_simp [hρ.ne']
  | succ n ih =>
    rcases ht : tropTriple n with ⟨e0, e1, e2⟩
    rcases hp : tropPrefactor α C zbar n with ⟨a0, a1, a2⟩
    have hpos := tropPrefactor_pos hα hC hz n
    rw [hp] at hpos ih
    rw [ht] at ih
    rcases ih with ⟨lim0, lim1, lim2⟩
    rcases hpos with ⟨ha0, ha1, ha2⟩
    simp only [tropTriple, tropPrefactor, ht, hp]
    let zn := fun ρ : ℝ => (case70StateMap α C)^[n] ![zbar / ρ, zbar / ρ, ρ * zbar]
    refine ⟨?_, ?_, ?_⟩
    · refine lim1.congr' ?_
      filter_upwards with ρ
      rw [Function.iterate_succ_apply']; rfl
    · refine lim2.congr' ?_
      filter_upwards with ρ
      rw [Function.iterate_succ_apply']; rfl
    · let en := max (0 : ℤ) e2
      let ed := max e1 e0
      have h0_le : 0 - en ≤ 0 := by dsimp [en]; omega
      have he2_le : e2 - en ≤ 0 := by dsimp [en]; omega
      have he1_le : e1 - ed ≤ 0 := by dsimp [ed]; omega
      have he0_le : e0 - ed ≤ 0 := by dsimp [ed]; omega
      have t_a : Tendsto (fun ρ : ℝ => α * ρ ^ (0 - en)) atTop
          (𝓝 (if (0 : ℤ) = en then α else 0)) := by
        have := (tendsto_zpow_nonpos h0_le).const_mul α
        have heq_if : α * (if (0 : ℤ) - en = 0 then (1 : ℝ) else 0) =
            (if (0 : ℤ) = en then α else 0) := by
          split_ifs <;> first | omega | ring
        rwa [heq_if] at this
      have t_2 : Tendsto (fun ρ : ℝ => ρ ^ (e2 - en) * (ρ ^ (-e2) * zn ρ 2)) atTop
          (𝓝 (if e2 = en then a2 else 0)) := by
        have := (tendsto_zpow_nonpos he2_le).mul lim2
        have heq_if : (if e2 - en = 0 then (1 : ℝ) else 0) * a2 =
            (if e2 = en then a2 else 0) := by
          split_ifs <;> first | omega | ring
        rwa [heq_if] at this
      have t_1 : Tendsto (fun ρ : ℝ => C * (ρ ^ (e1 - ed) * (ρ ^ (-e1) * zn ρ 1))) atTop
          (𝓝 (if e1 = ed then C * a1 else 0)) := by
        have := ((tendsto_zpow_nonpos he1_le).mul lim1).const_mul C
        have heq_if : C * ((if e1 - ed = 0 then (1 : ℝ) else 0) * a1) =
            (if e1 = ed then C * a1 else 0) := by
          split_ifs <;> first | omega | ring
        rwa [heq_if] at this
      have t_0 : Tendsto (fun ρ : ℝ => ρ ^ (e0 - ed) * (ρ ^ (-e0) * zn ρ 0)) atTop
          (𝓝 (if e0 = ed then a0 else 0)) := by
        have := (tendsto_zpow_nonpos he0_le).mul lim0
        have heq_if : (if e0 - ed = 0 then (1 : ℝ) else 0) * a0 =
            (if e0 = ed then a0 else 0) := by
          split_ifs <;> first | omega | ring
        rwa [heq_if] at this
      have hden_lim_pos : 0 < (if e1 = ed then C * a1 else 0) + (if e0 = ed then a0 else 0) := by
        rcases le_total e1 e0 with h | h
        · have hm : ed = e0 := max_eq_right h
          rw [hm]; split_ifs <;> first | contradiction | nlinarith
        · have hm : ed = e1 := max_eq_left h
          rw [hm]; split_ifs <;> first | contradiction | nlinarith
      have hquot := (t_a.add t_2).div (t_1.add t_0) hden_lim_pos.ne'
      refine hquot.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      have hzn_pos : ∀ k, 0 < zn ρ k :=
        iterate_case70StateMap_pos hα hC n _ fun k => by fin_cases k <;> dsimp <;> positivity
      have hden_ρ_ne : C * zn ρ 1 + zn ρ 0 ≠ 0 := by
        have := hzn_pos 0; have := hzn_pos 1; positivity
      rw [Function.iterate_succ_apply']
      dsimp [case70StateMap, case70Step]
      have hzpow1 : ρ ^ (0 - en) = ρ ^ (-en) := by simp
      have hzpow2 : ρ ^ (e2 - en) * (ρ ^ (-e2) * zn ρ 2) = ρ ^ (-en) * zn ρ 2 := by
        rw [← mul_assoc, ← zpow_add₀ hρ.ne']; congr 2; omega
      have hzpow3 : C * (ρ ^ (e1 - ed) * (ρ ^ (-e1) * zn ρ 1)) = ρ ^ (-ed) * (C * zn ρ 1) := by
        rw [← mul_assoc _ _ (zn ρ 1), ← zpow_add₀ hρ.ne', show e1 - ed + -e1 = -ed by omega]; ring
      have hzpow4 : ρ ^ (e0 - ed) * (ρ ^ (-e0) * zn ρ 0) = ρ ^ (-ed) * zn ρ 0 := by
        rw [← mul_assoc, ← zpow_add₀ hρ.ne']; congr 2; omega
      rw [hzpow1, hzpow2, hzpow3, hzpow4,
          show α * ρ ^ (-en) + ρ ^ (-en) * zn ρ 2 = ρ ^ (-en) * (α + zn ρ 2) by ring,
          show ρ ^ (-ed) * (C * zn ρ 1) + ρ ^ (-ed) * zn ρ 0 = ρ ^ (-ed) * (C * zn ρ 1 + zn ρ 0) by ring,
          mul_div_mul_comm, ← zpow_sub₀ hρ.ne', show -en - -ed = -(en - ed) by omega]

/-- **General Fixed-`m` Logarithmic Excursion Obstruction:**
For every `α, C > 0` and **every** `m ≥ 1`, there exists `R_max > 0` such that for all `R > R_max`:
1. The corner `u_corner = (ū - R, ū - R, ū + R) ∈ Q_R := [ū - R, ū + R]³` exits `Q_R` under
   `T_log^[m]` with `∃ i : Fin 3, (3 / 2) * R < |(T_log^[m] u_corner) i - ū|`
   (hence `(T_log^[m]) '' Q_R ⊈ Q_R`), and
2. `∃ p ∈ Q_R, ∃ i : Fin 3, 3 / 2 < ∑ j : Fin 3, |(fderiv ℝ (fun y => (T_log^[m] y) i) p) (Pi.single j 1)|`
   (in particular `1 < sup_{Q_R} ‖D(T^m)_log‖_∞`). -/
theorem general_m_excursion_obstruction {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    {m : ℕ} (hm : 1 ≤ m) :
    let zbar := case70Equilibrium α C
    let ubar := Real.log zbar
    ∃ R_max > 0, ∀ R > R_max,
      let Q_R : Set (Fin 3 → ℝ) := {u | ∀ j : Fin 3, ubar - R ≤ u j ∧ u j ≤ ubar + R}
      let u_corner : Fin 3 → ℝ := ![ubar - R, ubar - R, ubar + R]
      u_corner ∈ Q_R ∧
      ((case70LogMap α C)^[m] u_corner) ∉ Q_R ∧
      (∃ i : Fin 3, (3 / 2 : ℝ) * R < |((case70LogMap α C)^[m] u_corner) i - ubar|) ∧
      (∃ p ∈ Q_R, ∃ i : Fin 3,
        (3 / 2 : ℝ) < ∑ j : Fin 3,
          |(fderiv ℝ (fun y : Fin 3 → ℝ => ((case70LogMap α C)^[m] y) i) p) (Pi.single j 1)|) := by
  intro zbar ubar
  have hz : 0 < zbar := case70Equilibrium_pos hα hC
  have hex_two := tropTriple_has_abs_two m hm
  have hlims := corner_orbit_tropical_limit hα hC m
  have hpos := tropPrefactor_pos hα hC hz m
  rcases ht : tropTriple m with ⟨e0, e1, e2⟩
  rcases hp : tropPrefactor α C zbar m with ⟨a0, a1, a2⟩
  rw [ht] at hex_two hlims
  rw [hp] at hlims hpos
  let zn := fun ρ : ℝ => (case70StateMap α C)^[m] ![zbar / ρ, zbar / ρ, ρ * zbar]
  -- Extract coordinate `i₀ : Fin 3` with `(e = 2 ∨ e = -2)` and `Tendsto (ρ^(-e) * zn ρ i₀) atTop (𝓝 a)`
  have hex_coord : ∃ (i₀ : Fin 3) (e : ℤ) (a : ℝ),
      (e = 2 ∨ e = -2) ∧ 0 < a ∧
      Tendsto (fun ρ : ℝ => ρ ^ (-e) * zn ρ i₀) atTop (𝓝 a) := by
    rcases hex_two with h | h | h | h | h | h
    · exact ⟨0, e0, a0, Or.inl h, hpos.1, hlims.1⟩
    · exact ⟨0, e0, a0, Or.inr h, hpos.1, hlims.1⟩
    · exact ⟨1, e1, a1, Or.inl h, hpos.2.1, hlims.2.1⟩
    · exact ⟨1, e1, a1, Or.inr h, hpos.2.1, hlims.2.1⟩
    · exact ⟨2, e2, a2, Or.inl h, hpos.2.2, hlims.2.2⟩
    · exact ⟨2, e2, a2, Or.inr h, hpos.2.2, hlims.2.2⟩
  obtain ⟨i₀, e, a, he_two, ha_pos, hlim_i⟩ := hex_coord
  have hev_i : ∀ᶠ ρ : ℝ in atTop, a / 2 < ρ ^ (-e) * zn ρ i₀ ∧ ρ ^ (-e) * zn ρ i₀ < 2 * a := by
    have h1 := hlim_i.eventually (lt_mem_nhds (by linarith : a / 2 < a))
    have h2 := hlim_i.eventually (gt_mem_nhds (by linarith : a < 2 * a))
    exact h1.and h2
  rw [Filter.eventually_atTop] at hev_i
  obtain ⟨ρ₀, hρ₀⟩ := hev_i
  let R_max := max 1 (max (Real.log (max ρ₀ 1))
    (max (2 * |Real.log (a / (2 * zbar))| + 1) (2 * |Real.log (2 * a / zbar)| + 1)))
  have hR_max_pos : 0 < R_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R_max, hR_max_pos, fun R hR => ?_⟩
  let Q_R : Set (Fin 3 → ℝ) := {u | ∀ j : Fin 3, ubar - R ≤ u j ∧ u j ≤ ubar + R}
  let u_corner : Fin 3 → ℝ := ![ubar - R, ubar - R, ubar + R]
  have hR_pos : 0 < R := lt_trans hR_max_pos hR
  have hu_in : u_corner ∈ Q_R := by
    intro j; fin_cases j <;> (dsimp [u_corner]; constructor <;> linarith)
  let ρ := Real.exp R
  have hρ_pos : 0 < ρ := Real.exp_pos R
  have hρ_ge_ρ₀ : ρ₀ ≤ ρ := by
    have h1 : Real.log (max ρ₀ 1) < R :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hR
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right ρ₀ 1))] at h2
    exact (le_max_left ρ₀ 1).trans h2.le
  obtain ⟨hlo_a, hhi_a⟩ := hρ₀ ρ hρ_ge_ρ₀
  have hexp_uc : (fun k => Real.exp (u_corner k)) = ![zbar / ρ, zbar / ρ, ρ * zbar] := by
    ext k; fin_cases k
    · dsimp [u_corner, ubar, ρ]; rw [Real.exp_sub, Real.exp_log hz]
    · dsimp [u_corner, ubar, ρ]; rw [Real.exp_sub, Real.exp_log hz]
    · dsimp [u_corner, ubar, ρ]; rw [Real.exp_add, Real.exp_log hz, mul_comm]
  have hlog_iter : ((case70LogMap α C)^[m] u_corner) i₀ = Real.log (zn ρ i₀) := by
    have := congrFun (log_iterate_eq_case70LogMap_iterate hα hC m u_corner) i₀
    simpa [zn, hexp_uc] using this.symm
  have hzn_pos : 0 < zn ρ i₀ :=
    iterate_case70StateMap_pos hα hC m _ (fun k => by fin_cases k <;> dsimp <;> positivity) i₀
  have h32_gt : (3 / 2 : ℝ) * R < |((case70LogMap α C)^[m] u_corner) i₀ - ubar| := by
    rw [hlog_iter]
    rcases he_two with rfl | rfl
    · -- `e = 2`: `exp (-2 * R) * zn > a / 2` => `zn > (a / 2) * exp (2 * R)`
      have hexp2 : ρ ^ (-(2 : ℤ)) = Real.exp (-2 * R) := by
        dsimp [ρ]
        change (Real.exp R ^ (2 : ℕ))⁻¹ = Real.exp (-2 * R)
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        push_cast
        ring_nf
      rw [hexp2] at hlo_a
      have hzn_gt : (a / 2) * Real.exp (2 * R) < zn ρ i₀ := by
        have := mul_lt_mul_of_pos_left hlo_a (Real.exp_pos (2 * R))
        have hcan : Real.exp (2 * R) * (Real.exp (-2 * R) * zn ρ i₀) = zn ρ i₀ := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        rw [hcan] at this; linarith
      have hlog_gt := Real.log_lt_log (by positivity) hzn_gt
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlog_gt
      have hlog_diff_eq : Real.log (a / 2) - ubar = Real.log (a / (2 * zbar)) := by
        dsimp [ubar]
        rw [← Real.log_div (by positivity) hz.ne', div_div]
      have hR_bound : 2 * |Real.log (a / (2 * zbar))| + 1 < R :=
        lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hR
      have habs_low : -|Real.log (a / (2 * zbar))| ≤ Real.log (a / (2 * zbar)) := neg_abs_le _
      have hpos_diff : (3 / 2 : ℝ) * R < Real.log (zn ρ i₀) - ubar := by linarith
      exact lt_of_lt_of_le hpos_diff (le_abs_self _)
    · -- `e = -2`: `exp (2 * R) * zn < 2 * a` => `zn < 2 * a * exp (-2 * R)`
      have hexp2 : ρ ^ (-(-2 : ℤ)) = Real.exp (2 * R) := by
        dsimp [ρ]
        change Real.exp R ^ (2 : ℕ) = Real.exp (2 * R)
        rw [← Real.exp_nat_mul]
        push_cast
        rfl
      rw [hexp2] at hhi_a
      have hzn_lt : zn ρ i₀ < (2 * a) * Real.exp (-2 * R) := by
        have := mul_lt_mul_of_pos_left hhi_a (Real.exp_pos (-2 * R))
        have hcan : Real.exp (-2 * R) * (Real.exp (2 * R) * zn ρ i₀) = zn ρ i₀ := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        rw [hcan] at this; linarith
      have hlog_lt := Real.log_lt_log hzn_pos hzn_lt
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlog_lt
      have hlog_diff_eq : Real.log (2 * a) - ubar = Real.log (2 * a / zbar) := by
        dsimp [ubar]; rw [← Real.log_div (by positivity) hz.ne']
      have hR_bound : 2 * |Real.log (2 * a / zbar)| + 1 < R :=
        lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hR
      have habs_hi : Real.log (2 * a / zbar) ≤ |Real.log (2 * a / zbar)| := le_abs_self _
      have hneg_diff : (3 / 2 : ℝ) * R < ubar - Real.log (zn ρ i₀) := by linarith
      have : ubar - Real.log (zn ρ i₀) ≤ |Real.log (zn ρ i₀) - ubar| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact lt_of_lt_of_le hneg_diff this
  have hnot_in : ((case70LogMap α C)^[m] u_corner) ∉ Q_R := by
    intro hin
    have hi := hin i₀
    have habs : |((case70LogMap α C)^[m] u_corner) i₀ - ubar| ≤ R :=
      abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    linarith
  -- Deduce `∃ p ∈ Q_R, ∃ i, 3 / 2 < ∑ j, |fderiv ...|` by contrapositive of `infNorm3_lipschitz_of_fderiv_bound`!
  have hex_jac : ∃ p ∈ Q_R, ∃ i : Fin 3,
      (3 / 2 : ℝ) < ∑ j : Fin 3,
        |(fderiv ℝ (fun y : Fin 3 → ℝ => ((case70LogMap α C)^[m] y) i) p) (Pi.single j 1)| := by
    by_contra hall
    push Not at hall
    let G := (case70LogMap α C)^[m]
    have hG_eq : G = fun y i => Real.log (((case70StateMap α C)^[m] (fun k => Real.exp (y k))) i) := by
      ext y i; exact (congrFun (log_iterate_eq_case70LogMap_iterate hα hC m y) i).symm
    have hdiffG : ∀ p : Fin 3 → ℝ, DifferentiableAt ℝ G p := by
      intro p; rw [hG_eq, differentiableAt_pi]; intro i
      exact (hasFDerivAt_case70_log_iterate hα hC m p i).differentiableAt
    have hlip := infNorm3_lipschitz_of_fderiv_bound (G := G)
      (a := ubar - R) (b := ubar + R) (κ := 3 / 2) hdiffG hall
    let ubar_v : Fin 3 → ℝ := fun _ => ubar
    have hubar_in : ubar_v ∈ Q_R := fun _ => ⟨by linarith, by linarith⟩
    have hubar_fix : G ubar_v = ubar_v := by
      rw [hG_eq]; ext i; dsimp only
      have hexp : (fun k : Fin 3 => Real.exp (ubar_v k)) = fun _ => zbar := by
        ext k; exact Real.exp_log hz
      rw [hexp, Function.IsFixedPt.iterate (case70StateMap_fixed hα hC) m]
    have hle := hlip u_corner ubar_v hu_in hubar_in
    rw [hubar_fix] at hle
    have hnorm_uc : infNorm3 (u_corner - ubar_v) ≤ R := by
      rw [infNorm3_le_iff]; intro j; fin_cases j <;>
        (dsimp [u_corner, ubar_v]; rw [abs_le]; constructor <;> linarith)
    have hcoord_le : |G u_corner i₀ - ubar| ≤ (3 / 2 : ℝ) * R := by
      calc
        |G u_corner i₀ - ubar| ≤ infNorm3 (G u_corner - ubar_v) :=
          abs_le_infNorm3 (G u_corner - ubar_v) i₀
        _ ≤ (3 / 2 : ℝ) * infNorm3 (u_corner - ubar_v) := hle
        _ ≤ (3 / 2 : ℝ) * R := mul_le_mul_of_nonneg_left hnorm_uc (by positivity)
    dsimp [G] at hcoord_le
    linarith
  exact ⟨hu_in, hnot_in, ⟨i₀, h32_gt⟩, hex_jac⟩

end Supercritical70
