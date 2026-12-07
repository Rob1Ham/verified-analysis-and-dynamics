import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Strict Normal Hyperbolicity Along the Two-Cycle Hyperbola and Discrete Gronwall Bounds

For `α ≥ 0` and `B > 0`, let `T : (Fin 3 → ℝ) → (Fin 3 → ℝ)` denote the one-step state map

    T(x₀, x₁, x₂) = (x₁, x₂, (α + x₁ + x₀) / (B x₂ + x₀))

and `G = T ∘ T` the two-step map. At every point `(U, V) ∈ (0, ∞)²` on the period-two hyperbola
`(1 + B) U V = α + U + V` (putting `p = B / (1 + B)`, `u = (1 + B) U > 1`, `v = (1 + B) V > 1`,
`a_u = 1 - 1 / u`, `a_v = 1 - 1 / v`), we prove:
1. Exact Frechet differentiability of `G` at `![U, V, U]` and identification of its `3 × 3`
   Jacobian matrix `J = LinearMap.toMatrix' (fderiv ℝ G ![U, V, U]).toLinearMap`;
2. Exact characteristic polynomial `J.charpoly = (X - 1) * (X^2 - C τ * X + C Δ)` with
   `τ = p^2 + 1 - (a_u + a_v)` and `Δ = (p - a_u) * (p - a_v)`, plus the tangent eigenvector;
3. Strict Jury stability inequalities `|Δ| < 1`, `1 + Δ - τ > 0`, `1 + Δ + τ > (1 - p)^2 + p^2 ≥ 1/2`,
   implying `‖z‖ < 1` for every complex root `z ∈ ℂ` of `z^2 - τ z + Δ = 0` and simplicity of
   the tangent eigenvalue `1`;
4. Scalar and noncommutative operator-product discrete Gronwall bounds underlying quantitative
   compact-box Lipschitz continuity of the limiting cycle-selection map `Φ_∞`.
-/

noncomputable section

open Polynomial Matrix

namespace NormalHyperbolicity

/-- One-step state map `T(x₀, x₁, x₂) = ![x₁, x₂, (α + x₁ + x₀) / (B * x₂ + x₀)]`. -/
def stepMap (α B : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1, x 2, (α + x 1 + x 0) / (B * x 2 + x 0)]

/-- Two-step state map `G = T ∘ T`. -/
def twoStepMap (α B : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  stepMap α B (stepMap α B x)

/-- Explicit `3 × 3` Jacobian matrix of `stepMap α B` at a point `(a, b, c)` with `B c + a > 0`. -/
def stepJac (α B a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     0, 0, 1;
     (B * c - α - b) / (B * c + a) ^ 2, 1 / (B * c + a), -B * (α + b + a) / (B * c + a) ^ 2]

/-- Logarithmic-coordinate two-step companion-product matrix `M` at `(u, v)`. -/
def logTwoStepMat (p a_u a_v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1;
     p - a_v, 1 - a_u, -p;
     -p * (p - a_v), (p - a_u) - p * (1 - a_u), (1 - a_v) + p ^ 2]

/-- Positive two-cycles `(U, V)` on `(1 + B) U V = α + U + V` satisfy `1 < (1 + B) U`
and `1 < (1 + B) V`. -/
theorem one_lt_scaled_cycle {α B U V : ℝ} (hα : 0 ≤ α) (hB : 0 < B)
    (hU : 0 < U) (hV : 0 < V) (hcyc : (1 + B) * U * V = α + U + V) :
    1 < (1 + B) * U ∧ 1 < (1 + B) * V := by
  have hc : 0 < 1 + B := by linarith
  have hu : 0 < (1 + B) * U := mul_pos hc hU
  have hv : 0 < (1 + B) * V := mul_pos hc hV
  have hprod : ((1 + B) * U - 1) * ((1 + B) * V - 1) = 1 + (1 + B) * α := by
    linear_combination (1 + B) * hcyc
  have hs : 0 ≤ (1 + B) * α := mul_nonneg hc.le hα
  have huv : (1 + B) * U + (1 + B) * V ≤ ((1 + B) * U) * ((1 + B) * V) := by nlinarith
  constructor
  · by_contra h1
    replace h1 := not_lt.mp h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hv.le]
  · by_contra h1
    replace h1 := not_lt.mp h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]

/-- `stepMap α B` maps `![U, V, U]` to `![V, U, V]` on `(1 + B) U V = α + U + V`. -/
theorem stepMap_cycle {α B U V : ℝ} (hB : 0 < B) (hU : 0 < U)
    (hcyc : (1 + B) * U * V = α + U + V) :
    stepMap α B ![U, V, U] = ![V, U, V] := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · dsimp [stepMap]
    have hden : 0 < B * U + U := by positivity
    rw [div_eq_iff hden.ne']
    linear_combination -hcyc

/-- `twoStepMap α B` fixes `![U, V, U]` on `(1 + B) U V = α + U + V`. -/
theorem twoStepMap_fixed {α B U V : ℝ} (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hcyc : (1 + B) * U * V = α + U + V) :
    twoStepMap α B ![U, V, U] = ![U, V, U] := by
  unfold twoStepMap
  rw [stepMap_cycle hB hU hcyc]
  exact stepMap_cycle hB hV (by linear_combination hcyc)

/-- Frechet derivative of `stepMap α B` at `x = ![a, b, c]` when `B * c + a ≠ 0`. -/
theorem hasFDerivAt_stepMap {α B a b c : ℝ} (hden : B * c + a ≠ 0) :
    HasFDerivAt (stepMap α B)
      (Matrix.toLin' (stepJac α B a b c)).toContinuousLinearMap ![a, b, c] := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (Matrix.toLin' (stepJac α B a b c)).toContinuousLinearMap
  have hpi : HasFDerivAt (fun x i => stepMap α B x i)
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i).comp L) ![a, b, c] := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
        (x := ![a, b, c])
      refine h.congr_fderiv ?_
      ext y
      simp [L, stepJac, dotProduct, Fin.sum_univ_three]
    · have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
        (x := ![a, b, c])
      refine h.congr_fderiv ?_
      ext y
      simp [L, stepJac, dotProduct, Fin.sum_univ_three]
    · dsimp [stepMap]
      have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) (ContinuousLinearMap.proj 0) ![a, b, c] :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
      have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1) (ContinuousLinearMap.proj 1) ![a, b, c] :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
      have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ => y 2) (ContinuousLinearMap.proj 2) ![a, b, c] :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
      have hnum := ((hasFDerivAt_const α ![a, b, c]).add hp1).add hp0
      change HasFDerivAt (fun y : Fin 3 → ℝ => α + y 1 + y 0) _ ![a, b, c] at hnum
      have hden' := (hp2.const_mul B).add hp0
      change HasFDerivAt (fun y : Fin 3 → ℝ => B * y 2 + y 0) _ ![a, b, c] at hden'
      have hinv : HasFDerivAt (fun y : Fin 3 → ℝ => (B * y 2 + y 0)⁻¹) _ ![a, b, c] :=
        (hasFDerivAt_inv (x := B * c + a) hden).comp ![a, b, c] (by simpa using hden')
      have hmul := hnum.fun_mul hinv
      simp only [← div_eq_mul_inv] at hmul
      refine hmul.congr_fderiv ?_
      ext y
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        ContinuousLinearMap.toSpanSingleton_apply, add_apply,
        ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, zero_add]
      simp only [stepJac, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      field_simp [hden]
      ring
  exact hpi.congr_fderiv (by ext y i; rfl)

/-- Frechet derivative of `twoStepMap α B` at `![U, V, U]` on `(1 + B) U V = α + U + V`. -/
theorem hasFDerivAt_twoStepMap {α B U V : ℝ} (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hcyc : (1 + B) * U * V = α + U + V) :
    HasFDerivAt (twoStepMap α B)
      (Matrix.toLin' (stepJac α B V U V * stepJac α B U V U)).toContinuousLinearMap
      ![U, V, U] := by
  have hd1 : B * U + U ≠ 0 := (by positivity : 0 < B * U + U).ne'
  have hd2 : B * V + V ≠ 0 := (by positivity : 0 < B * V + V).ne'
  have h1 := hasFDerivAt_stepMap (α := α) (B := B) (a := U) (b := V) (c := U) hd1
  have h2 := hasFDerivAt_stepMap (α := α) (B := B) (a := V) (b := U) (c := V) hd2
  rw [← stepMap_cycle hB hU hcyc] at h2
  have hcomp := h2.comp ![U, V, U] h1
  refine hcomp.congr_fderiv ?_
  ext y
  simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]

/-- Similarity between the standard-coordinate two-step Jacobian `stepJac V U V * stepJac U V U`
and the logarithmic-coordinate matrix `logTwoStepMat p a_u a_v` via `diagonal ![U, V, U]`. -/
theorem twoStepJac_eq_conj_logMat {α B U V : ℝ} (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hcyc : (1 + B) * U * V = α + U + V) :
    let p := B / (1 + B)
    let u := (1 + B) * U
    let v := (1 + B) * V
    let a_u := 1 - 1 / u
    let a_v := 1 - 1 / v
    stepJac α B V U V * stepJac α B U V U =
      (Matrix.diagonal ![U, V, U] * logTwoStepMat p a_u a_v) *
        Matrix.diagonal ![U⁻¹, V⁻¹, U⁻¹] := by
  intro p u v a_u a_v
  have hc : 0 < 1 + B := by linarith
  have hu0 : 0 < u := mul_pos hc hU
  have hv0 : 0 < v := mul_pos hc hV
  have hdU : B * U + U = u := by dsimp [u]; ring
  have hdV : B * V + V = v := by dsimp [v]; ring
  have hnU : α + V + U = u * V := by dsimp [u]; linear_combination -hcyc
  have hnV : α + U + V = v * U := by dsimp [v]; linear_combination -hcyc
  have hbU : B * U - α - V = u * (1 - V) := by dsimp [u]; linear_combination hcyc
  have hbV : B * V - α - U = v * (1 - U) := by dsimp [v]; linear_combination hcyc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      stepJac, logTwoStepMat, hdU, hdV, hnU, hnV, hbU, hbV,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      (show (0 : Fin 3) ≠ 1 by decide), (show (0 : Fin 3) ≠ 2 by decide),
      (show (1 : Fin 3) ≠ 0 by decide), (show (1 : Fin 3) ≠ 2 by decide),
      (show (2 : Fin 3) ≠ 0 by decide), (show (2 : Fin 3) ≠ 1 by decide)] <;>
    dsimp [p, a_u, a_v, u, v] <;>
    field_simp [hc.ne', hU.ne', hV.ne', hu0.ne', hv0.ne'] <;>
    ring

/-- Characteristic polynomial of `logTwoStepMat p a_u a_v`. -/
theorem charpoly_logTwoStepMat (p a_u a_v : ℝ) :
    let τ := p ^ 2 + 1 - (a_u + a_v)
    let Δ := (p - a_u) * (p - a_v)
    (logTwoStepMat p a_u a_v).charpoly =
      (X - 1) * (X ^ 2 - C τ * X + C Δ) := by
  intro τ Δ
  unfold Matrix.charpoly Matrix.charmatrix
  rw [Matrix.det_fin_three]
  simp only [logTwoStepMat, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, ↓reduceIte, Fin.isValue,
    (show (0 : Fin 3) ≠ 1 by decide), (show (0 : Fin 3) ≠ 2 by decide),
    (show (1 : Fin 3) ≠ 0 by decide), (show (1 : Fin 3) ≠ 2 by decide),
    (show (2 : Fin 3) ≠ 0 by decide), (show (2 : Fin 3) ≠ 1 by decide),
    map_zero, map_one, map_neg, map_sub, map_add, map_mul, map_pow]
  dsimp [τ, Δ]
  simp only [map_sub, map_add, map_mul, map_one, map_pow]
  ring

/-- Characteristic polynomial of the genuine two-step Jacobian `stepJac V U V * stepJac U V U`. -/
theorem charpoly_twoStepJac {α B U V : ℝ} (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hcyc : (1 + B) * U * V = α + U + V) :
    let p := B / (1 + B)
    let u := (1 + B) * U
    let v := (1 + B) * V
    let a_u := 1 - 1 / u
    let a_v := 1 - 1 / v
    let τ := p ^ 2 + 1 - (a_u + a_v)
    let Δ := (p - a_u) * (p - a_v)
    (stepJac α B V U V * stepJac α B U V U).charpoly =
      (X - 1) * (X ^ 2 - C τ * X + C Δ) := by
  intro p u v a_u a_v τ Δ
  rw [twoStepJac_eq_conj_logMat hB hU hV hcyc, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  have hdiag : Matrix.diagonal ![U⁻¹, V⁻¹, U⁻¹] * Matrix.diagonal ![U, V, U] =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hU.ne', hV.ne']
  rw [hdiag, Matrix.one_mul]
  exact charpoly_logTwoStepMat p a_u a_v

/-- `logTwoStepMat p a_u a_v` fixes the logarithmic tangent vector `![a_u, -a_v, a_u]`. -/
theorem logTwoStepMat_fixes_tangent (p a_u a_v : ℝ) :
    (logTwoStepMat p a_u a_v).mulVec ![a_u, -a_v, a_u] = ![a_u, -a_v, a_u] := by
  ext i
  fin_cases i
  · change (logTwoStepMat p a_u a_v).mulVec ![a_u, -a_v, a_u] 0 = a_u
    simp [logTwoStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change (logTwoStepMat p a_u a_v).mulVec ![a_u, -a_v, a_u] 1 = -a_v
    simp [logTwoStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · change (logTwoStepMat p a_u a_v).mulVec ![a_u, -a_v, a_u] 2 = a_u
    simp [logTwoStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- The tangent vector `![U - 1/(1+B), -(V - 1/(1+B)), U - 1/(1+B)]` to the two-cycle
manifold is fixed by the two-step Jacobian at `![U, V, U]`. -/
theorem twoStepJac_fixes_tangent {α B U V : ℝ} (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hcyc : (1 + B) * U * V = α + U + V) :
    (stepJac α B V U V * stepJac α B U V U).mulVec
      ![U - 1 / (1 + B), -(V - 1 / (1 + B)), U - 1 / (1 + B)] =
      ![U - 1 / (1 + B), -(V - 1 / (1 + B)), U - 1 / (1 + B)] := by
  have hc : 0 < 1 + B := by linarith
  let p := B / (1 + B)
  let a_u := 1 - 1 / ((1 + B) * U)
  let a_v := 1 - 1 / ((1 + B) * V)
  let w_tan : Fin 3 → ℝ := ![U - 1 / (1 + B), -(V - 1 / (1 + B)), U - 1 / (1 + B)]
  let w_log : Fin 3 → ℝ := ![a_u, -a_v, a_u]
  have hd_inv : (Matrix.diagonal ![U⁻¹, V⁻¹, U⁻¹]).mulVec w_tan = w_log := by
    ext i
    fin_cases i
    · change (Matrix.diagonal ![U⁻¹, V⁻¹, U⁻¹]).mulVec w_tan 0 = w_log 0
      simp [Matrix.mulVec_diagonal, w_tan, w_log, a_u]
      field_simp [hc.ne', hU.ne']
    · change (Matrix.diagonal ![U⁻¹, V⁻¹, U⁻¹]).mulVec w_tan 1 = w_log 1
      simp [Matrix.mulVec_diagonal, w_tan, w_log, a_v]
      field_simp [hc.ne', hV.ne']
    · change (Matrix.diagonal ![U⁻¹, V⁻¹, U⁻¹]).mulVec w_tan 2 = w_log 2
      simp [Matrix.mulVec_diagonal, w_tan, w_log, a_u]
      field_simp [hc.ne', hU.ne']
  have hd_fwd : (Matrix.diagonal ![U, V, U]).mulVec w_log = w_tan := by
    ext i
    fin_cases i
    · change (Matrix.diagonal ![U, V, U]).mulVec w_log 0 = w_tan 0
      simp [Matrix.mulVec_diagonal, w_tan, w_log, a_u]
      field_simp [hc.ne', hU.ne']
    · change (Matrix.diagonal ![U, V, U]).mulVec w_log 1 = w_tan 1
      simp [Matrix.mulVec_diagonal, w_tan, w_log, a_v]
      field_simp [hc.ne', hV.ne']
    · change (Matrix.diagonal ![U, V, U]).mulVec w_log 2 = w_tan 2
      simp [Matrix.mulVec_diagonal, w_tan, w_log, a_u]
      field_simp [hc.ne', hU.ne']
  change (stepJac α B V U V * stepJac α B U V U).mulVec w_tan = w_tan
  rw [twoStepJac_eq_conj_logMat hB hU hV hcyc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (Matrix.diagonal ![U, V, U]).mulVec
    ((logTwoStepMat p a_u a_v).mulVec ((Matrix.diagonal ![U⁻¹, V⁻¹, U⁻¹]).mulVec w_tan)) = w_tan
  rw [hd_inv, logTwoStepMat_fixes_tangent, hd_fwd]

/-- Strict Jury stability inequalities for `(τ, Δ)` along the entire hyperbola `(1+B)UV = α + U + V`. -/
theorem jury_inequalities {α B U V : ℝ} (hα : 0 ≤ α) (hB : 0 < B)
    (hU : 0 < U) (hV : 0 < V) (hcyc : (1 + B) * U * V = α + U + V) :
    let p := B / (1 + B)
    let u := (1 + B) * U
    let v := (1 + B) * V
    let a_u := 1 - 1 / u
    let a_v := 1 - 1 / v
    let τ := p ^ 2 + 1 - (a_u + a_v)
    let Δ := (p - a_u) * (p - a_v)
    |Δ| < 1 ∧
      1 + Δ - τ = (1 - p) * (a_u + a_v) + a_u * a_v ∧
      0 < 1 + Δ - τ ∧
      (1 - p) ^ 2 + p ^ 2 < 1 + Δ + τ ∧
      (1 : ℝ) / 2 ≤ (1 - p) ^ 2 + p ^ 2 := by
  intro p u v a_u a_v τ Δ
  obtain ⟨hu1, hv1⟩ := one_lt_scaled_cycle hα hB hU hV hcyc
  have hc : 0 < 1 + B := by linarith
  have hp0 : 0 < p := div_pos hB hc
  have hp1 : p < 1 := (div_lt_one hc).2 (by linarith)
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hau0 : 0 < a_u := by
    dsimp [a_u]
    exact sub_pos.mpr ((div_lt_one hu0).2 hu1)
  have hau1 : a_u < 1 := by
    dsimp [a_u]
    linarith [one_div_pos.mpr hu0]
  have hav0 : 0 < a_v := by
    dsimp [a_v]
    exact sub_pos.mpr ((div_lt_one hv0).2 hv1)
  have hav1 : a_v < 1 := by
    dsimp [a_v]
    linarith [one_div_pos.mpr hv0]
  have habs_u : |p - a_u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have habs_v : |p - a_v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hΔ_abs : |Δ| < 1 := by
    dsimp [Δ]
    rw [abs_mul]
    calc |p - a_u| * |p - a_v| < 1 * 1 :=
          mul_lt_mul'' habs_u habs_v (abs_nonneg _) (abs_nonneg _)
      _ = 1 := mul_one 1
  have hid1 : 1 + Δ - τ = (1 - p) * (a_u + a_v) + a_u * a_v := by
    dsimp [τ, Δ]; ring
  have hpos1 : 0 < 1 + Δ - τ := by
    rw [hid1]
    have h1p : 0 < 1 - p := by linarith
    positivity
  have hid2 : 1 + Δ + τ - ((1 - p) ^ 2 + p ^ 2) =
      (1 - a_u) * (1 - a_v) + p * ((1 - a_u) + (1 - a_v)) := by
    dsimp [τ, Δ]; ring
  have hpos2 : (1 - p) ^ 2 + p ^ 2 < 1 + Δ + τ := by
    have h1au : 0 < 1 - a_u := by linarith
    have h1av : 0 < 1 - a_v := by linarith
    have : 0 < 1 + Δ + τ - ((1 - p) ^ 2 + p ^ 2) := by
      rw [hid2]; positivity
    linarith
  have hhalf : (1 : ℝ) / 2 ≤ (1 - p) ^ 2 + p ^ 2 := by
    nlinarith [sq_nonneg (p - 1 / 2)]
  exact ⟨hΔ_abs, hid1, hpos1, hpos2, hhalf⟩

/-- Schur-Cohn / Jury root theorem for real quadratics: if `Δ < 1`, `0 < 1 + Δ - τ`, and
`0 < 1 + Δ + τ`, then every complex root `z ∈ ℂ` of `z^2 - τ z + Δ = 0` satisfies `‖z‖ < 1`. -/
theorem norm_lt_one_of_jury_quadratic {τ Δ : ℝ}
    (hΔ1 : Δ < 1) (hm : 0 < 1 + Δ - τ) (hp : 0 < 1 + Δ + τ)
    {z : ℂ} (hz : z ^ 2 - (τ : ℂ) * z + (Δ : ℂ) = 0) :
    ‖z‖ < 1 := by
  have hre : z.re ^ 2 - z.im ^ 2 - τ * z.re + Δ = 0 := by
    have h := congrArg Complex.re hz
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h
    linarith
  have him : (2 * z.re - τ) * z.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at h
    linarith
  have hnsq : Complex.normSq z < 1 := by
    rw [Complex.normSq_apply]
    rcases mul_eq_zero.mp him with htwo | hy0
    · have hx : z.re = τ / 2 := by linarith
      have hsum : z.re * z.re + z.im * z.im = Δ := by
        rw [hx] at hre ⊢
        linarith
      linarith
    · rw [hy0] at hre ⊢
      have hx1 : z.re < 1 := by
        by_contra hge
        replace hge := not_lt.mp hge
        have hid : (z.re - 1) * (z.re - Δ) + (1 + Δ - τ) * z.re =
            z.re ^ 2 - 0 ^ 2 - τ * z.re + Δ := by ring
        have hnonneg : 0 ≤ (z.re - 1) * (z.re - Δ) :=
          mul_nonneg (by linarith) (by linarith)
        have hpos : 0 < (1 + Δ - τ) * z.re := mul_pos hm (by linarith)
        linarith
      have hxm1 : -1 < z.re := by
        by_contra hle
        replace hle := not_lt.mp hle
        have hid : (z.re + 1) * (z.re + Δ) - (1 + Δ + τ) * z.re =
            z.re ^ 2 - 0 ^ 2 - τ * z.re + Δ := by ring
        have hnonneg : 0 ≤ (z.re + 1) * (z.re + Δ) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have hpos : 0 < -(1 + Δ + τ) * z.re := by nlinarith
        linarith
      nlinarith [mul_pos (show 0 < 1 - z.re by linarith) (show 0 < 1 + z.re by linarith)]
  have hsq : ‖z‖ ^ 2 < 1 := by rwa [← Complex.normSq_eq_norm_sq]
  by_contra hge
  replace hge := not_lt.mp hge
  have : (1 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  linarith

/-- Monotonicity of finite real products with nonnegative factors. -/
theorem prod_range_le_prod_range {f g : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hfg : ∀ k, f k ≤ g k) (m : ℕ) :
    ∏ k ∈ Finset.range m, f k ≤ ∏ k ∈ Finset.range m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hfg m) (hf m) (Finset.prod_nonneg fun k _ => hg k)

/-- Scalar discrete Gronwall product bound:
`∏ k ∈ Finset.range m, (1 + C * r ^ k) ≤ Real.exp (C / (1 - r))` for `0 ≤ C` and `0 ≤ r < 1`. -/
theorem discrete_gronwall_prod_le_exp {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m : ℕ) :
    ∏ k ∈ Finset.range m, (1 + C * r ^ k) ≤ Real.exp (C / (1 - r)) := by
  have hterm (k : ℕ) : 1 + C * r ^ k ≤ Real.exp (C * r ^ k) := by
    linarith [Real.add_one_le_exp (C * r ^ k)]
  have hnonneg (k : ℕ) : 0 ≤ 1 + C * r ^ k := by
    have : 0 ≤ C * r ^ k := mul_nonneg hC (pow_nonneg hr0 k)
    linarith
  have hprod : ∏ k ∈ Finset.range m, (1 + C * r ^ k) ≤
      ∏ k ∈ Finset.range m, Real.exp (C * r ^ k) :=
    prod_range_le_prod_range hnonneg (fun k => (Real.exp_pos _).le) hterm m
  rw [← Real.exp_sum] at hprod
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hfrac : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
    have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
    field_simp [hne, h1r.ne']
    ring
  rw [hfrac]
  calc C * ((1 - r ^ m) / (1 - r))
      ≤ C * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) h1r.le) hC
    _ = C / (1 - r) := by ring

/-- Noncommutative operator-product discrete Gronwall bound in adapted finite-horizon norms:
if `∀ j, ‖A ^ j‖ ≤ C₂` and `∀ k, ‖Err k‖ ≤ M₁ * ρ ^ k` (`0 ≤ ρ < 1`), then any sequence
`P` satisfying `P 0 = id` and `P (k + 1) = (A + Err k).comp (P k)` obeys
`‖P m‖ ≤ C₂ * Real.exp (C₂ * M₁ / (1 - ρ))` for all `m`. -/
theorem perturbed_operator_prod_norm_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (Err : ℕ → E →L[ℝ] E) (P : ℕ → E →L[ℝ] E)
    (C₂ M₁ ρ : ℝ) (hM₁ : 0 ≤ M₁) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hpow : ∀ j : ℕ, ‖A ^ j‖ ≤ C₂)
    (herr : ∀ k : ℕ, ‖Err k‖ ≤ M₁ * ρ ^ k)
    (hP0 : P 0 = ContinuousLinearMap.id ℝ E)
    (hPstep : ∀ k : ℕ, P (k + 1) = (A + Err k).comp (P k))
    (m : ℕ) :
    ‖P m‖ ≤ C₂ * Real.exp (C₂ * M₁ / (1 - ρ)) := by
  have hC₂ : 0 ≤ C₂ := (norm_nonneg (A ^ 0)).trans (hpow 0)
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC₂ (Real.exp_pos _).le)
  intro v
  let Φ : ℕ → E → ℝ := fun N w =>
    (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun j => ‖(A ^ j) w‖)
  have hΦ_nonneg (N : ℕ) (w : E) : 0 ≤ Φ N w := by
    have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
    exact (norm_nonneg ((A ^ 0) w)).trans (Finset.le_sup' (fun j => ‖(A ^ j) w‖) h0)
  have hΦ_zero (w : E) : Φ 0 w = ‖w‖ := by
    dsimp [Φ]
    simp
  have hΦ_le_C₂ (N : ℕ) (w : E) : Φ N w ≤ C₂ * ‖w‖ := by
    apply Finset.sup'_le
    intro j _
    calc ‖(A ^ j) w‖ ≤ ‖A ^ j‖ * ‖w‖ := ContinuousLinearMap.le_opNorm (A ^ j) w
      _ ≤ C₂ * ‖w‖ := mul_le_mul_of_nonneg_right (hpow j) (norm_nonneg w)
  have hΦ_step (N k : ℕ) (w : E) :
      Φ N ((A + Err k) w) ≤ (1 + C₂ * ‖Err k‖) * Φ (N + 1) w := by
    apply Finset.sup'_le
    intro j hj
    have hj' : j + 1 ∈ Finset.range (N + 1 + 1) := by
      rw [Finset.mem_range] at hj ⊢; omega
    have h0' : 0 ∈ Finset.range (N + 1 + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have hle_j1 : ‖(A ^ (j + 1)) w‖ ≤ Φ (N + 1) w :=
      Finset.le_sup' (fun i => ‖(A ^ i) w‖) hj'
    have hle_0 : ‖w‖ ≤ Φ (N + 1) w := by
      simpa using Finset.le_sup' (fun i => ‖(A ^ i) w‖) h0'
    have hAj_add : (A ^ j) ((A + Err k) w) = (A ^ (j + 1)) w + (A ^ j) ((Err k) w) := by
      rw [add_apply, map_add, pow_succ]
      rfl
    calc ‖(A ^ j) ((A + Err k) w)‖
        = ‖(A ^ (j + 1)) w + (A ^ j) ((Err k) w)‖ := by rw [hAj_add]
      _ ≤ ‖(A ^ (j + 1)) w‖ + ‖(A ^ j) ((Err k) w)‖ := norm_add_le _ _
      _ ≤ ‖(A ^ (j + 1)) w‖ + ‖A ^ j‖ * ‖(Err k) w‖ :=
          add_le_add le_rfl (ContinuousLinearMap.le_opNorm (A ^ j) _)
      _ ≤ ‖(A ^ (j + 1)) w‖ + ‖A ^ j‖ * (‖Err k‖ * ‖w‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm (Err k) w) (norm_nonneg (A ^ j)))
      _ ≤ Φ (N + 1) w + C₂ * (‖Err k‖ * Φ (N + 1) w) := by
          apply add_le_add hle_j1
          calc ‖A ^ j‖ * (‖Err k‖ * ‖w‖)
              ≤ C₂ * (‖Err k‖ * ‖w‖) :=
                mul_le_mul_of_nonneg_right (hpow j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ ≤ C₂ * (‖Err k‖ * Φ (N + 1) w) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hle_0 (norm_nonneg _)) hC₂
      _ = (1 + C₂ * ‖Err k‖) * Φ (N + 1) w := by ring
  have hind (k : ℕ) (hk : k ≤ m) :
      Φ (m - k) ((P k) v) ≤ (∏ i ∈ Finset.range k, (1 + C₂ * ‖Err i‖)) * Φ m v := by
    induction k with
    | zero =>
      rw [Nat.sub_zero, hP0, Finset.prod_range_zero, one_mul]
      simp
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      rw [hPstep k, ContinuousLinearMap.comp_apply, Finset.prod_range_succ]
      calc Φ (m - (k + 1)) ((A + Err k) ((P k) v))
          ≤ (1 + C₂ * ‖Err k‖) * Φ (m - (k + 1) + 1) ((P k) v) := hΦ_step _ k _
        _ = (1 + C₂ * ‖Err k‖) * Φ (m - k) ((P k) v) := by rw [← hsub]
        _ ≤ (1 + C₂ * ‖Err k‖) * ((∏ i ∈ Finset.range k, (1 + C₂ * ‖Err i‖)) * Φ m v) :=
            mul_le_mul_of_nonneg_left (ih hk_lt.le)
              (by positivity [norm_nonneg (Err k)])
        _ = (∏ i ∈ Finset.range k, (1 + C₂ * ‖Err i‖)) * (1 + C₂ * ‖Err k‖) * Φ m v := by ring
  have hm_bound := hind m le_rfl
  rw [Nat.sub_self, hΦ_zero] at hm_bound
  have hg_nonneg (i : ℕ) : 0 ≤ 1 + (C₂ * M₁) * ρ ^ i := by
    have : 0 ≤ (C₂ * M₁) * ρ ^ i := mul_nonneg (mul_nonneg hC₂ hM₁) (pow_nonneg hρ0 i)
    linarith
  have hprod_le : ∏ i ∈ Finset.range m, (1 + C₂ * ‖Err i‖) ≤
      ∏ i ∈ Finset.range m, (1 + (C₂ * M₁) * ρ ^ i) :=
    prod_range_le_prod_range
      (fun i => by positivity [norm_nonneg (Err i)])
      hg_nonneg
      (fun i => by have := mul_le_mul_of_nonneg_left (herr i) hC₂; linarith)
      m
  have hgron := discrete_gronwall_prod_le_exp (mul_nonneg hC₂ hM₁) hρ0 hρ1 m
  calc ‖(P m) v‖
      ≤ (∏ i ∈ Finset.range m, (1 + C₂ * ‖Err i‖)) * Φ m v := hm_bound
    _ ≤ (∏ i ∈ Finset.range m, (1 + (C₂ * M₁) * ρ ^ i)) * (C₂ * ‖v‖) :=
        mul_le_mul hprod_le (hΦ_le_C₂ m v) (hΦ_nonneg m v)
          (Finset.prod_nonneg fun i _ => hg_nonneg i)
    _ ≤ Real.exp (C₂ * M₁ / (1 - ρ)) * (C₂ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hgron (mul_nonneg hC₂ (norm_nonneg v))
    _ = C₂ * Real.exp (C₂ * M₁ / (1 - ρ)) * ‖v‖ := by ring

end NormalHyperbolicity
