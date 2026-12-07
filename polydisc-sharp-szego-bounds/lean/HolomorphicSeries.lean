import HardyOrthogonal
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
open Set Metric Complex Filter MeasureTheory Topology
namespace HardySeries
open ProductCauchy HardyDensity PolydiscKernel

theorem unit_ball (n:ℕ) : unit n=ball 0 1 := by
  ext z
  rw [mem_ball_zero_iff,pi_norm_lt_iff zero_lt_one]
  rfl

/-- A locally geometrically majorized sum of polynomials is holomorphic on the open unit polydisc. -/
theorem differentiable_sum {n:ℕ} {ι:Type*} {P:ι→V n→ℂ}
    (diff:∀j,Differentiable ℂ (P j))
    (control:∀R∈Ioo (0:ℝ) 1,∃ B:ι→ℝ,Summable B ∧
      ∀j,∀z∈closedBall (0:V n) R,‖P j z‖≤B j) :
    DifferentiableOn ℂ (fun z=>∑' j,P j z) (unit n) := by
  intro z hz
  rw [unit_ball,mem_ball_zero_iff] at hz
  obtain ⟨r,zr,r1⟩:=exists_between hz
  obtain ⟨R,rR,R1⟩:=exists_between r1
  have rp:0<r:=(norm_nonneg z).trans_lt zr
  have Rp:0<R:=rp.trans rR
  have rad:0<R-r:=sub_pos.mpr rR
  obtain ⟨B,sB,bound⟩:=control R ⟨Rp,R1⟩
  let U (j:ι):=2*B j/(R-r)
  have su:Summable U:= (sB.mul_left 2).div_const _
  have normB (j:ι) (v:V n) (hv:‖v‖<R) := bound j v (mem_closedBall_zero_iff.mpr hv.le)
  have boundD (j:ι) (v:V n) (hv:v∈ball 0 r) :‖fderiv ℂ (P j) v‖≤U j:=by
    have vr:‖v‖<r:=mem_ball_zero_iff.mp hv
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball (diff j).differentiableOn _ rad
    intro w hw
    have wr:‖w‖<R:=by
      have d:dist w v<R-r:=mem_ball.mp hw
      have h:=dist_triangle w v 0
      rw [dist_zero_right,dist_zero_right] at h
      linarith
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [normB j v (vr.trans rR),normB j w wr])
  apply DifferentiableAt.differentiableWithinAt
  apply HasFDerivAt.differentiableAt
  apply hasFDerivAt_tsum_of_isPreconnected su isOpen_ball (convex_ball (0:V n) r).isPreconnected
    (fun j v _=>(diff j v).hasFDerivAt) boundD (x₀:=0) (mem_ball_self rp) _ (mem_ball_zero_iff.mpr zr)
  apply Summable.of_norm
  exact sB.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>normB j 0 (by simpa))

end HardySeries
