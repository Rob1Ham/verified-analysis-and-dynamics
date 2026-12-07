/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import WeakMaximum
import SphereSymmetry
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory
open scoped Topology
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem radial_harmonic_constant {f : E → ℝ} (radial : Function.IsRadial f)
    (harm : HarmonicOnNhd f (ball 0 1)) (x) (hx : x∈ball 0 1) : f x = f 0 := by
  by_cases zero : x=0
  · rw [zero]
  have pos := norm_pos_iff.mpr zero
  have small := mem_ball_zero_iff.mp hx
  let U := ball (0:E) ‖x‖
  have Uc : closure U⊆ball 0 1 := closure_ball_subset_closedBall.trans
    (closedBall_subset_ball small)
  have compact := (isCompact_closedBall (0:E) ‖x‖).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have edges (z) (hz : z∈frontier U) : f z=f x :=
    radial (mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz))
  have hi := (harm.sub (harmonicOnNhd_const (f x))).mono Uc
  have lo := ((harmonicOnNhd_const (f x)).sub harm).mono Uc
  have one := weak_maximum isOpen_ball compact hi.continuousOn (hi.mono subset_closure)
    (fun z hz => sub_nonpos.mpr (edges z hz).le) 0 (mem_ball_self pos)
  have two := weak_maximum isOpen_ball compact lo.continuousOn (lo.mono subset_closure)
    (fun z hz => sub_nonpos.mpr (edges z hz).ge) 0 (mem_ball_self pos)
  exact le_antisymm (sub_nonpos.mp two) (sub_nonpos.mp one)

end HallPoisson
