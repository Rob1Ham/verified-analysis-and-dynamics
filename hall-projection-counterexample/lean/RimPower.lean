import RimJet
import FourthRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
noncomputable section
open Real Complex InnerProductSpace Set Filter
open scoped Topology RealInnerProductSpace
namespace HallRim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def physicalQuarter (R a b : ℝ) (u x : E) := quarterReal (planeCoord R a b u x)

theorem plane_smooth (R a b : ℝ) (u : E) : ContDiff ℝ 2 (planeCoord R a b u) := by
  have h₁ : ContDiff ℝ 2 (normalCoord R : E → ℝ) := ((contDiff_norm_sq ℝ).sub contDiff_const).div_const _
  have h₂ : ContDiff ℝ 2 (tangentCoord R a b u) := ((contDiff_const.sub (innerSL ℝ u).contDiff).add (contDiff_const.mul h₁)).div_const _
  unfold planeCoord
  exact (Complex.ofRealCLM.contDiff.comp h₂).add ((Complex.ofRealCLM.contDiff.comp h₁).mul contDiff_const)

theorem quarter_smooth {R a b : ℝ} {u x : E} (inSlit : planeCoord R a b u x∈slitPlane) :
    ContDiffAt ℝ 2 (physicalQuarter R a b u) x := by
  let z := planeCoord R a b u x
  have h : AnalyticAt ℂ (cpower (1/4)) z :=
    analyticAt_id.cpow analyticAt_const inSlit
  have q : ContDiffAt ℝ 2 (cpower (1/4)) z := (h.restrictScalars (𝕜:=ℝ)).contDiffAt
  have g := q.comp x (plane_smooth R a b u).contDiffAt
  exact Complex.reCLM.contDiff.contDiffAt.comp x g

theorem quarter_line {R a b : ℝ} (rp : 0<R) (u x v : E) (h : planeCoord R a b u x∈slitPlane) :
    let z := planeCoord R a b u x
    let q := fun t : ℝ => physicalQuarter R a b u (x+t • v)
    let z' := planeDirectional R a b u x v
    deriv q 0=(dpower (1/4) z*z').re ∧
    deriv (deriv q) 0=(ddpower (1/4) z*z'^2+
      dpower (1/4) z*((a/(R*b)*‖v‖^2:ℝ)+(‖v‖^2/R:ℝ)*I)).re := by
  let p := fun t : ℝ => planeCoord R a b u (x+t • v)
  have h0 : p 0∈slitPlane := by simpa [p] using h
  have d := complex_real_jet (q:=p) (h:=cpower (1/4)) isOpen_slitPlane h0
    (fun z hz => (power_derivatives (1/4) hz).1) (power_derivatives (1/4) h0).2
    (coordinate_line rp u x v) (coordinate_second u x v)
  simpa [p,physicalQuarter,quarterReal] using d

theorem quarter_positive {R a b : ℝ} {u x : E} (h : planeCoord R a b u x∈slitPlane) :
    0<physicalQuarter R a b u x := by
  let z := planeCoord R a b u x
  have nz : 0<‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero h)
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos nz _)) (quarter_bounds z).1

end HallRim
