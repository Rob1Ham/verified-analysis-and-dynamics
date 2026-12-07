/-
Linearization of `f(u, v, w) = (β w + u) / (C v + u)` at the equilibrium `x̄ = (β+1)/(C+1)`
and characteristic polynomial of `(u, v, w) ↦ (v, w, f(u, v, w))` for Case #94.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace NonconvergentOrbits.Case94

/-- `∂f/∂u` at the equilibrium is `(C - β)/((β+1)(C+1))`. -/
theorem hasDerivAt_u {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    HasDerivAt (fun u : ℝ => (β * ((β + 1) / (C + 1)) + u) / (C * ((β + 1) / (C + 1)) + u))
      ((C - β) / ((β + 1) * (C + 1))) ((β + 1) / (C + 1)) := by
  have hne : C * ((β + 1) / (C + 1)) + (β + 1) / (C + 1) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun u : ℝ => β * ((β + 1) / (C + 1)) + u) 1 ((β + 1) / (C + 1)) :=
    (hasDerivAt_id _).const_add _
  have h2 : HasDerivAt (fun u : ℝ => C * ((β + 1) / (C + 1)) + u) 1 ((β + 1) / (C + 1)) :=
    (hasDerivAt_id _).const_add _
  have h := h1.div h2 hne
  convert h using 1
  have hb : β + 1 ≠ 0 := by positivity
  have hc : C + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `∂f/∂v` at the equilibrium is `-C/(C+1)`. -/
theorem hasDerivAt_v {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    HasDerivAt (fun v : ℝ => (β * ((β + 1) / (C + 1)) + (β + 1) / (C + 1)) / (C * v + (β + 1) / (C + 1)))
      (-C / (C + 1)) ((β + 1) / (C + 1)) := by
  have hne : C * ((β + 1) / (C + 1)) + (β + 1) / (C + 1) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun _ : ℝ => β * ((β + 1) / (C + 1)) + (β + 1) / (C + 1)) 0
      ((β + 1) / (C + 1)) := hasDerivAt_const _ _
  have h2 : HasDerivAt (fun v : ℝ => C * v + (β + 1) / (C + 1)) C ((β + 1) / (C + 1)) := by
    simpa using ((hasDerivAt_id ((β + 1) / (C + 1))).const_mul C).add_const ((β + 1) / (C + 1))
  have h := h1.div h2 hne
  convert h using 1
  have hb : β + 1 ≠ 0 := by positivity
  have hc : C + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `∂f/∂w` at the equilibrium is `β/(β+1)`. -/
theorem hasDerivAt_w {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    HasDerivAt (fun w : ℝ => (β * w + (β + 1) / (C + 1)) / (C * ((β + 1) / (C + 1)) + (β + 1) / (C + 1)))
      (β / (β + 1)) ((β + 1) / (C + 1)) := by
  have h2 : HasDerivAt (fun w : ℝ => β * w + (β + 1) / (C + 1)) β ((β + 1) / (C + 1)) := by
    simpa using ((hasDerivAt_id ((β + 1) / (C + 1))).const_mul β).add_const ((β + 1) / (C + 1))
  have h := h2.div_const (C * ((β + 1) / (C + 1)) + (β + 1) / (C + 1))
  convert h using 1
  have hb : β + 1 ≠ 0 := by positivity
  have hc : C + 1 ≠ 0 := by positivity
  field_simp

/-- General 3-variable Fréchet derivative of `f(u,v,w) = (β w + u)/(C v + u)` at `(x̄, x̄, x̄)`. -/
theorem hasFDerivAt_rhs_general {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    let e := (β + 1) / (C + 1)
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      (∀ x y z : ℝ, L (x, y, z) =
        ((C - β) / ((β + 1) * (C + 1))) * x + (-C / (C + 1)) * y + (β / (β + 1)) * z) ∧
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => (β * p.2.2 + p.1) / (C * p.2.1 + p.1)) L (e, e, e) := by
  intro e
  let pu : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let pv : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let pw : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let a : ℝ × ℝ × ℝ := (e, e, e)
  have he_pos : 0 < e := by unfold e; positivity
  have hnum : HasFDerivAt (fun p : ℝ × ℝ × ℝ => β * p.2.2 + p.1) (β • pw + pu) a :=
    (pw.hasFDerivAt.const_mul β).add pu.hasFDerivAt
  have hden : HasFDerivAt (fun p : ℝ × ℝ × ℝ => C * p.2.1 + p.1) (C • pv + pu) a :=
    (pv.hasFDerivAt.const_mul C).add pu.hasFDerivAt
  have hden0 : C * a.2.1 + a.1 ≠ 0 := by dsimp [a]; positivity
  have hinv : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (C * p.2.1 + p.1)⁻¹)
      ((-((C * a.2.1 + a.1) ^ 2)⁻¹) • (C • pv + pu)) a :=
    (hasDerivAt_inv hden0).comp_hasFDerivAt a hden
  have hmul := hnum.mul hinv
  refine ⟨(β * a.2.2 + a.1) • ((-((C * a.2.1 + a.1) ^ 2)⁻¹) • (C • pv + pu))
      + (C * a.2.1 + a.1)⁻¹ • (β • pw + pu), ?_, ?_⟩
  · intro x y z
    simp [pu, pv, pw, a, e]
    have hb : β + 1 ≠ 0 := by positivity
    have hc : C + 1 ≠ 0 := by positivity
    field_simp
    ring
  · have hfun : (fun p : ℝ × ℝ × ℝ => (β * p.2.2 + p.1) / (C * p.2.1 + p.1))
        = fun p : ℝ × ℝ × ℝ => (β * p.2.2 + p.1) * (C * p.2.1 + p.1)⁻¹ := by
      funext p
      rw [div_eq_mul_inv]
    rw [hfun]
    exact hmul

/-- The right-hand side `f(u,v,w) = (5w + u)/(v/2 + u)` is differentiable at `(4,4,4)` with
Fréchet derivative `(x, y, z) ↦ -x/2 - y/3 + 5z/6`. -/
theorem hasFDerivAt_rhs :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      (∀ x y z : ℝ, L (x, y, z) = -(1 / 2) * x - (1 / 3) * y + (5 / 6) * z) ∧
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => (5 * p.2.2 + p.1) / ((1 / 2) * p.2.1 + p.1)) L
        ((4 : ℝ), (4 : ℝ), (4 : ℝ)) := by
  obtain ⟨L, hL, hf⟩ := hasFDerivAt_rhs_general (β := 5) (C := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨L, fun x y z => ?_, ?_⟩
  · rw [hL x y z]; ring
  · convert hf using 1; norm_num

open Matrix in
/-- The characteristic polynomial of the companion matrix with last row `(c₀, c₁, c₂)`. -/
theorem companion_charpoly (c₀ c₁ c₂ z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - !![0, 1, 0; 0, 0, 1; c₀, c₁, c₂]).det
      = z ^ 3 - c₂ * z ^ 2 - c₁ * z - c₀ := by
  simp [Matrix.det_fin_three]
  ring

open Matrix in
theorem charpoly_five_half (z : ℂ) :
    6 * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - !![0, 1, 0; 0, 0, 1; -1 / 2, -1 / 3, 5 / 6]).det
      = 6 * z ^ 3 - 5 * z ^ 2 + 2 * z + 3 := by
  rw [companion_charpoly]
  ring

open Matrix in
theorem charpoly_general (β C : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        !![0, 1, 0; 0, 0, 1;
          (((C - β) / ((β + 1) * (C + 1)) : ℝ) : ℂ), ((-C / (C + 1) : ℝ) : ℂ),
          ((β / (β + 1) : ℝ) : ℂ)]).det
      = z ^ 3 - ((β / (β + 1) : ℝ) : ℂ) * z ^ 2 + ((C / (C + 1) : ℝ) : ℂ) * z
        + (((β - C) / ((β + 1) * (C + 1)) : ℝ) : ℂ) := by
  rw [companion_charpoly]
  push_cast
  ring

theorem charpoly_five {C : ℝ} (hC : 0 < C) (z : ℂ) :
    (6 * (C + 1) : ℂ) * (z ^ 3 - ((5 / (5 + 1) : ℝ) : ℂ) * z ^ 2 + ((C / (C + 1) : ℝ) : ℂ) * z
        + (((5 - C) / ((5 + 1) * (C + 1)) : ℝ) : ℂ))
      = 6 * (C + 1) * z ^ 3 - 5 * (C + 1) * z ^ 2 + 6 * C * z + (5 - C) := by
  have hc : (C : ℂ) + 1 ≠ 0 := by
    have : (C + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  push_cast
  field_simp
  ring

open Matrix in
theorem charpoly_five_matrix {C : ℝ} (hC : 0 < C) (z : ℂ) :
    (6 * (C + 1) : ℂ) * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        !![0, 1, 0; 0, 0, 1;
          (((C - 5) / ((5 + 1) * (C + 1)) : ℝ) : ℂ), ((-C / (C + 1) : ℝ) : ℂ),
          ((5 / (5 + 1) : ℝ) : ℂ)]).det
      = 6 * (C + 1) * z ^ 3 - 5 * (C + 1) * z ^ 2 + 6 * C * z + (5 - C) := by
  rw [charpoly_general 5 C z]
  exact charpoly_five hC z

/-- The linearized stability quantity `C x̄² + (2 - β) x̄ + β - 1` (cf. Knopf and Huang 2007,
Theorem 2, p. 1061) at `β = 5`, `x̄ = 6/(C+1)`. -/
theorem discriminant_quantity {C : ℝ} (hC : 0 < C) :
    C * (6 / (C + 1)) ^ 2 + (2 - 5) * (6 / (C + 1)) + 5 - 1
      = 2 * (2 * C - 1) * (C + 7) / (C + 1) ^ 2 := by
  have hc : C + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem discriminant_quantity_sign {C : ℝ} (hC : 0 < C) :
    (C * (6 / (C + 1)) ^ 2 + (2 - 5) * (6 / (C + 1)) + 5 - 1 < 0 ↔ C < 1 / 2) ∧
    (C * (6 / (C + 1)) ^ 2 + (2 - 5) * (6 / (C + 1)) + 5 - 1 = 0 ↔ C = 1 / 2) := by
  rw [discriminant_quantity hC]
  have h7 : 0 < C + 7 := by positivity
  have hsq : 0 < (C + 1) ^ 2 := by positivity
  constructor
  · constructor
    · intro h
      by_contra hge
      have h1 : 0 ≤ 2 * C - 1 := by linarith [not_lt.mp hge]
      have h2 : 0 ≤ 2 * (2 * C - 1) * (C + 7) / (C + 1) ^ 2 := by positivity
      linarith
    · intro h
      apply div_neg_of_neg_of_pos _ hsq
      have : 2 * C - 1 < 0 := by linarith
      nlinarith
  · rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · have : 2 * C - 1 = 0 := by
          rcases mul_eq_zero.mp h with h' | h'
          · rcases mul_eq_zero.mp h' with h'' | h''
            · norm_num at h''
            · exact h''
          · linarith
        linarith
      · exact absurd h hsq.ne'
    · intro h
      left
      rw [h]
      norm_num

end NonconvergentOrbits.Case94
