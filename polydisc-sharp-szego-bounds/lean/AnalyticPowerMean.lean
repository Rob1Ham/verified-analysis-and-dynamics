import RightHalfPlane
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
noncomputable section
open Set Complex Real MeasureTheory Metric
namespace CauchyLp

set_option maxHeartbeats 1200000 in
theorem analytic_power_mean {F:ℂ→ℂ}{p r:ℝ}(hp:1<p)(pu:p≤2)(rn:0≤r)
    (d:DifferentiableOn ℂ F (closedBall (0:ℂ) r))
    (pos:∀ z∈closedBall (0:ℂ) r,0<(F z).re)(at0:(F 0).im=0):
    Real.circleAverage (fun w=>‖F w‖^p) 0 r≤
       (8/(p-1))^p*Real.circleAverage (fun w=>(F w).re^p) 0 r:=by
  let Z(w:ℂ):=(F w)^(p:ℂ)
  let C:=8/(p-1)
  let B:=2/(p-1)
  have pp:0≤p:=by linarith
  have Cn:0≤C:=by dsimp [C];positivity
  have Bn:0≤B:=by dsimp [B];positivity
  have zd:DifferentiableOn ℂ Z (closedBall (0:ℂ) r):=by
    intro z hz;exact (d z hz).cpow_const (mem_slitPlane_iff.mpr (Or.inl (pos z hz)))
  have zcc:DiffContOnCl ℂ Z (ball (0:ℂ) |r|):=by
    rw [abs_of_nonneg rn];exact zd.diffContOnCl_ball (Subset.rfl)
  have fc:= d.continuousOn.mono (sphere_subset_closedBall (x:=(0:ℂ)) (ε:=r))
  have zc:= zd.continuousOn.mono (sphere_subset_closedBall (x:=(0:ℂ)) (ε:=r))
  have nc:ContinuousOn (fun z=>‖F z‖^p) (sphere (0:ℂ) r):=fc.norm.rpow_const (fun _ _=>Or.inr pp)
  have rc:ContinuousOn (fun z=>(F z).re^p) (sphere (0:ℂ) r):=(Complex.continuous_re.comp_continuousOn fc).rpow_const (fun _ _=>Or.inr pp)
  have zrc:ContinuousOn (fun z=>(Z z).re) (sphere (0:ℂ) r):=Complex.continuous_re.comp_continuousOn zc
  have fa:=Real.circleAverage_mono ((nc.add (continuousOn_const.mul zrc)).circleIntegrable rn)
      ((continuousOn_const.mul rc).circleIntegrable rn) (f₁:=fun w=>‖F w‖^p+B*(Z w).re)
      (f₂:=fun w=>C^p*(F w).re^p) (by
        intro w hw;rw [abs_of_nonneg rn] at hw
        have ppw:0<(F w).re:=pos w (sphere_subset_closedBall hw)
        simpa only [Z,C,B,Real.mul_rpow Cn ppw.le] using positive_power hp pu ppw.le)
  have bint:CircleIntegrable (fun z=>B*(Z z).re) 0 r:=(continuousOn_const.mul zrc).circleIntegrable rn
  rw [Real.circleAverage_fun_add (nc.circleIntegrable rn) bint] at fa
  have constmul (A:ℝ)(G:ℂ→ℝ):Real.circleAverage (fun z=>A*G z) 0 r=A*Real.circleAverage G 0 r:=by exact Real.circleAverage_fun_smul (a:=A) (f:=G) (c:=0) (R:=r)
  rw [constmul,constmul] at fa
  have mean:Real.circleAverage (fun w=>(Z w).re) 0 r=(Z 0).re:=by
    change Real.circleAverage (Complex.reCLM ∘ Z) 0 r=_
    rw [Complex.reCLM.circleAverage_comp_comm (zc.circleIntegrable rn),zcc.circleAverage]
    rfl
  have zero:0≤(Z 0).re:=by
    have re0:=pos 0 (mem_closedBall_self rn)
    have eq:F 0=((F 0).re:ℂ):=by apply Complex.ext <;> simp [at0]
    unfold Z;rw [eq,←Complex.ofReal_cpow re0.le];simp [Real.rpow_nonneg re0.le]
  rw [mean] at fa
  exact (le_add_of_nonneg_right (mul_nonneg Bn zero)).trans fa

end CauchyLp
