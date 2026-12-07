import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic
noncomputable section
open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace HallRim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def normalCoord (R : ℝ) (x : E) := (‖x‖^2-R^2)/(2*R)
def tangentCoord (R a b : ℝ) (u x : E) := (a*R-inner ℝ u x+a*normalCoord R x)/b
def normalGrad (R : ℝ) (x : E) := R⁻¹ • x
def tangentGrad (R a b : ℝ) (u x : E) := b⁻¹ • (a • normalGrad R x-u)

/-- The cut of the two-dimensional model pulls back to the physical
spherical screen, including its edge. -/
theorem cut_iff {R a b : ℝ} (hR : 0<R) (hb : 0<b) (u x : E) :
    (normalCoord R x=0 ∧ tangentCoord R a b u x≤0) ↔
    (‖x‖=R ∧ a*R ≤ inner ℝ u x) := by
  have eq : normalCoord R x=0 ↔ ‖x‖=R := by
    dsimp [normalCoord];rw [div_eq_zero_iff,or_iff_left (by positivity),sub_eq_zero]
    constructor
    · intro h;nlinarith [norm_nonneg x]
    · intro h;rw [h]
  constructor
  · rintro ⟨t,s⟩;refine ⟨eq.mp t,?_⟩
    change (a*R-inner ℝ u x+a*normalCoord R x)/b≤0 at s
    have := (div_le_iff₀ hb).mp s;rw [t] at this;linarith
  · rintro ⟨xR,side⟩;refine ⟨eq.mpr xR,?_⟩
    dsimp only [tangentCoord];rw [eq.mpr xR];apply div_nonpos_of_nonpos_of_nonneg _ hb.le;linarith

theorem normal_derivative {R : ℝ} (hR : 0<R) (x : E) :
    HasFDerivAt (normalCoord R) (innerSL ℝ (normalGrad R x)) x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const (R^2)).const_smul ((2*R)⁻¹)
  convert! h using 1
  · funext y;change (‖y‖^2-R^2)/(2*R)=(2*R)⁻¹*(‖y‖^2-R^2);ring
  · ext y;simp [normalGrad,real_inner_smul_left] <;> field_simp [hR.ne'] <;> ring

theorem tangent_derivative {R a b : ℝ} (hR : 0<R) (u x : E) :
    HasFDerivAt (tangentCoord R a b u) (innerSL ℝ (tangentGrad R a b u x)) x := by
  have h := (((innerSL ℝ u).hasFDerivAt.const_sub (a*R)).add ((normal_derivative hR x).const_smul a)).const_smul b⁻¹
  convert! h using 1
  · funext y;dsimp [tangentCoord];simp [div_eq_mul_inv,mul_comm]
  · ext y;simp [tangentGrad,real_inner_smul_left,inner_sub_left] <;> ring

/-- All entries of the contraction matrix have errors linear in s and t.
The constants depend only on the fixed cap, even if x approaches another
point of its rim more closely than it approaches the chosen point p. -/
theorem gram {R a b : ℝ} (hR : 0<R) (hb : 0<b) (bsq : b^2=1-a^2)
    (u x : E) (hu : ‖u‖=1) :
    let s := tangentCoord R a b u x
    let t := normalCoord R x
    let S := tangentGrad R a b u x
    let T := normalGrad R x
    inner ℝ T T=1+2*t/R ∧ inner ℝ S T=s/R+a*t/(R*b) ∧ inner ℝ S S=1+2*a*s/(R*b) := by
  dsimp only
  let t := normalCoord R x
  let s := tangentCoord R a b u x
  let T := normalGrad R x
  let S := tangentGrad R a b u x
  have tt : inner ℝ T T=1+2*t/R := by
    dsimp only [T,t,normalGrad,normalCoord]
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp;ring
  have ut : inner ℝ u T=a+(a*t-b*s)/R := by
    dsimp [T,s,normalGrad,tangentCoord,t]
    rw [real_inner_smul_right];field_simp;ring
  have st : inner ℝ S T=s/R+a*t/(R*b) := by
    change inner ℝ (b⁻¹ • (a • T-u)) T=_
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,tt,ut]
    field_simp;ring
  refine ⟨tt,st,?_⟩
  change inner ℝ S (b⁻¹ • (a • T-u))=1+2*a*s/(R*b)
  rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,st]
  change b⁻¹*(a*(s/R+a*t/(R*b))-inner ℝ (b⁻¹ • (a • T-u)) u)=_
  rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_comm u T,ut,real_inner_self_eq_norm_sq,hu]
  field_simp [hR.ne',hb.ne']
  nlinarith only [congrArg (fun w : ℝ => R*w) bsq]

end HallRim
