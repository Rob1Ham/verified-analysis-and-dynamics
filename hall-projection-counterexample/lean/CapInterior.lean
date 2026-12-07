import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

noncomputable section
open NormedSpace
open scoped RealInnerProductSpace
namespace HallGeometry

/-- At a rim or interior point of a chordal cap, every sufficiently
small neighbourhood contains a full spherical subcap of comparable
chord radius. The constant may depend on the original cap. -/
theorem local_subcap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u x : E} (hu : ‖u‖=1) (hx : ‖x‖=1) {α t : ℝ} (ha : 0<α)
    (hA : α≤1) (ht : 0<t) (ht1 : t≤1) (hcap : ‖x-u‖≤α) :
    ∃ y : E, ‖y‖=1 ∧ ‖y-x‖≤t/2 ∧
      ∀ z : E, ‖z‖=1 → ‖z-y‖≤α^2*t/16 →
        ‖z-u‖≤α ∧ ‖z-x‖≤t := by
  let a := t/4
  let w := (1-a) • x + a • u
  have ha0 : 0≤a := by dsimp [a];linarith
  have ha1 : 0≤1-a := by dsimp [a];linarith
  have wnorm : ‖w‖≤1 := by
    have h := norm_add_le ((1-a) • x) (a • u)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha0,abs_of_nonneg ha1,hx,hu,mul_one] at h
    dsimp only [w];linarith
  have wx : w-x=a • (u-x) := by dsimp [w];rw [sub_smul,one_smul,smul_sub];abel
  have wd : ‖w-x‖≤a := by
    rw [wx,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha0,norm_sub_rev]
    calc _ ≤ a*α := mul_le_mul_of_nonneg_left hcap ha0
         _ ≤ a := by nlinarith [mul_le_mul_of_nonneg_left hA ha0]
  have wn : 0<‖w‖ := by
    have tri := norm_sub_norm_le x w
    rw [hx,norm_sub_rev] at tri;dsimp [a] at wd;linarith
  let y := normalize w
  have hY : ‖y‖=1 := norm_normalize (norm_pos_iff.mp wn)
  have wy : w=‖w‖ • y := (norm_smul_normalize _).symm
  have ydist : ‖y-w‖≤a := by
    calc
      _ = ‖(1-‖w‖) • y‖ := by congr 1;rw [sub_smul,one_smul,←wy]
      _ = 1-‖w‖ := by rw [norm_smul,hY,mul_one,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
      _ ≤ a := by have := norm_sub_norm_le x w;rw [hx,norm_sub_rev] at this;linarith
  have yx : ‖y-x‖≤t/2 := by
    have h := dist_triangle y w x; rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at h
    dsimp only [a] at ydist wd;linarith
  refine ⟨y,hY,yx,?_⟩
  intro z hZ hz
  have xp : 1-α^2/2≤⟪x,u⟫ := by
    have h := norm_sub_sq_real x u;rw [hu,hx] at h;nlinarith [pow_le_pow_left₀ (norm_nonneg _) hcap 2]
  have xip : 0≤⟪x,u⟫ := by nlinarith [mul_le_mul_of_nonneg_right hA ha.le]
  have expand : ⟪w,u⟫=(1-a)*⟪x,u⟫+a := by
    simp [w,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  have wpos : 0≤⟪w,u⟫ := by rw [expand];positivity
  have bound : ⟪w,u⟫≤⟪y,u⟫ := by
    have hi : ⟪w,u⟫=‖w‖*⟪y,u⟫ := by conv_lhs => rw [wy,real_inner_smul_left]
    have hn : 0≤⟪y,u⟫ := nonneg_of_mul_nonneg_right (hi ▸ wpos) wn
    nlinarith [mul_le_mul_of_nonneg_right wnorm hn]
  have yp : 1-α^2/2+a*α^2/2≤⟪y,u⟫ := by
    rw [expand] at bound;nlinarith [mul_le_mul_of_nonneg_left xp ha1]
  have zp : ⟪y,u⟫-⟪z,u⟫≤α^2*t/16 := by
    have h := real_inner_le_norm (y-z) u
    rw [inner_sub_left,hu,mul_one,norm_sub_rev] at h;exact h.trans hz
  constructor
  · have h := norm_sub_sq_real z u;rw [hZ,hu] at h
    dsimp only [a] at yp
    nlinarith [mul_nonneg (sq_nonneg α) ht.le,norm_nonneg (z-u)]
  · have tri := dist_triangle z y x; simp only [dist_eq_norm] at tri
    have hs : α^2≤1 := by nlinarith [mul_le_mul_of_nonneg_right hA ha.le]
    nlinarith [mul_le_mul_of_nonneg_right hs ht.le]

end HallGeometry
