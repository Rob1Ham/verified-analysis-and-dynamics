/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import ClosedCaps
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

noncomputable section
open Set MeasureTheory Metric Real InnerProductGeometry
open SphericalCapBounds ConeSurface CapCoordinates
namespace AngularCaps

/-- The open intrinsic ball in the unit sphere, using its central angle. -/
def ball {n:ℕ} (x:sphere (0:E n) 1) (θ:ℝ) :=
  {y : sphere (0:E n) 1 | angle (y:E n) (x:E n) < θ}

theorem radii {θ:ℝ} (hθ:θ∈Ioc 0 Real.pi) :
    2*Real.sin (θ/2)∈Ioc (0:ℝ) 2 := by
  have hs:=Real.sin_pos_of_pos_of_lt_pi (show 0<θ/2 by linarith [hθ.1])
    (show θ/2<Real.pi by linarith [hθ.2,Real.pi_pos])
  exact ⟨by positivity,by linarith [Real.sin_le_one (θ/2)]⟩

theorem open_ball_eq {n:ℕ} (x:sphere (0:E n) 1) {θ:ℝ} (hθ:θ∈Ioc 0 Real.pi) :
    ball x θ=cap x (2*Real.sin (θ/2)) := by
  ext y
  change angle (y:E n) (x:E n)<θ ↔ ‖(y:E n)-(x:E n)‖<2*Real.sin (θ/2)
  have ac:angle (y:E n) (x:E n)∈Icc 0 Real.pi:=⟨angle_nonneg _ _,angle_le_pi _ _⟩
  rw [←Real.strictAntiOn_cos.lt_iff_gt (show θ∈Icc 0 Real.pi from ⟨hθ.1.le,hθ.2⟩) ac,
      cos_angle,unit_norm,unit_norm,one_mul,div_one]
  have cn:=norm_sub_sq_real (y:E n) (x:E n)
  rw [unit_norm,unit_norm] at cn
  have cs:=Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at cs
  have trig:=Real.sin_sq_add_cos_sq (θ/2)
  have pos:0<2*Real.sin (θ/2):=(radii hθ).1
  exact (show Real.cos θ < inner ℝ (y:E n) (x:E n) ↔ ‖(y:E n)-(x:E n)‖^2<(2*Real.sin (θ/2))^2 by
    constructor <;> intro h <;> nlinarith only [cn,cs,trig,h]).trans
    (sq_lt_sq₀ (norm_nonneg _) pos.le)

theorem closed_ae {n:ℕ} (hn:2≤n) (x:sphere (0:E n) 1) {θ:ℝ} (hθ:θ∈Ioc 0 Real.pi) :
    ball x θ =ᵐ[ClosedCaps.sigma n] ClosedCaps.closed x (2*Real.sin (θ/2)) := by
  rw [open_ball_eq x hθ]
  exact (ClosedCaps.sphere_edge hn x _ (radii hθ).1.le (radii hθ).2).symm

end AngularCaps
