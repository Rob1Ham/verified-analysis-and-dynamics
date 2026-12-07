/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

noncomputable section
open Laplacian InnerProductSpace Real
open scoped RealInnerProductSpace

namespace SphereDimension
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Trace of the actual Fréchet Hessian in ambient Euclidean space. -/
theorem laplacian_norm_sq (n : ℕ) (x : E n) :
    Δ (fun y : E n => ‖y‖^2) x = 2*(n:ℝ) := by
  have hd : fderiv ℝ (fun y : E n => ‖y‖^2) = ⇑(2 • (innerSL ℝ (E := E n))) := by
    funext y
    exact fderiv_norm_sq_apply y
  have h := (2 • (innerSL ℝ (E := E n))).hasFDerivAt (x:=x) |>.fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply,hd,h]
  have one (i : Fin n) :
      (innerSL ℝ (E:=E n)) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 1 := by
    change ⟪(EuclideanSpace.single i 1 : E n),EuclideanSpace.single i 1⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq]
    simp [EuclideanSpace.single]
  simp [mul_comm]
  simp only [one,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- At r>0, r^(-k) (r^k (r²)')' = 2(k+1). -/
theorem radial_square (k : ℕ) {r : ℝ} (hr : 0<r) :
    deriv (fun s : ℝ => s^k * deriv (fun t : ℝ => t^2) s) r /r^k
      = 2*((k:ℝ)+1) := by
  have f : (fun s : ℝ => s^k * deriv (fun t : ℝ => t^2) s) = fun s => 2*s^(k+1) := by
    ext s; simp [pow_succ];ring
  rw [f,deriv_const_mul _ (differentiableAt_pow _)]
  rw [(hasDerivAt_pow (k+1) r).deriv]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

/-- A boundary linear form has a harmonic extension given by the same form. -/
theorem linear_harmonic {n : ℕ} (f : E n →L[ℝ] ℝ) :
    HarmonicOnNhd f Set.univ := by
  intro x _
  refine ⟨f.contDiff.contDiffAt,?_⟩
  filter_upwards with y
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  have hf : fderiv ℝ (⇑f) = fun _ => f := funext fun z => f.hasFDerivAt.fderiv
  simp [iteratedFDeriv_two_apply,hf]

def circle {n : ℕ} (x v : E n) (t : ℝ) : E n := Real.cos t • x + Real.sin t • v

theorem circle_on_sphere {n : ℕ} {x v : E n} (hx : ‖x‖=1) (hv : ‖v‖=1)
    (h : ⟪x,v⟫_ℝ=0) (t : ℝ) : ‖circle x v t‖=1 := by
  have hh : ‖circle x v t‖^2=1 := by
    rw [circle, norm_add_sq_real]
    simp only [real_inner_smul_left,real_inner_smul_right,h,mul_zero,add_zero,norm_smul,Real.norm_eq_abs,hx,hv,mul_one,sq_abs,zero_add]
    nlinarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (circle x v t)]

theorem circle_second {n : ℕ} (f : E n →L[ℝ] ℝ) (x v : E n) :
    deriv (deriv (fun t => f (circle x v t))) 0 = -f x := by
  have h1 : deriv (fun t => f (circle x v t)) =
      fun t => -Real.sin t * f x + Real.cos t * f v := by
    funext t
    simpa [circle] using (((Real.hasDerivAt_cos t).mul_const (f x)).add
      ((Real.hasDerivAt_sin t).mul_const (f v))).deriv
  rw [h1]
  simpa using (((Real.hasDerivAt_sin (0:ℝ)).neg.mul_const (f x)).add
    ((Real.hasDerivAt_cos (0:ℝ)).mul_const (f v))).deriv

/-- The trace of the angular Hessian on linear functions. Each tangent
basis vector supplies the unit-speed great circle with that initial velocity. -/
theorem first_mode {n : ℕ} (f : E n →L[ℝ] ℝ) (x : E n)
    (tangent : Fin (n-1) → E n) :
    ∑ i, deriv (deriv (fun t => f (circle x (tangent i) t))) 0 = -((n-1:ℕ):ℝ)*f x := by
  simp [circle_second]

/-- At every sphere point construct the full tangent basis used in the trace. -/
theorem tangent_basis_trace {m : ℕ} (x : E (m+1)) (hx : ‖x‖=1)
    (f : E (m+1) →L[ℝ] ℝ) :
    ∃ b : OrthonormalBasis (Fin m) ℝ (ℝ ∙ x)ᗮ,
      (∀ i t, ‖circle x ((b i : (ℝ ∙ x)ᗮ) : E (m+1)) t‖=1) ∧
      ∑ i, deriv (deriv (fun t => f (circle x ((b i : (ℝ ∙ x)ᗮ) : E (m+1)) t))) 0 =
        -(m:ℝ)*f x := by
  have hx0 : x≠0 := by intro h; simp [h] at hx
  letI : Fact (Module.finrank ℝ (E (m+1))=m+1) := ⟨by simp [E]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) m hx0
  refine ⟨b,fun i t => circle_on_sphere hx (b.norm_eq_one i)
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property) t,?_⟩
  simp [circle_second]

end SphereDimension
