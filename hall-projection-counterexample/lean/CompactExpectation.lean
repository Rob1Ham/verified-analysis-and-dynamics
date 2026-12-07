import GridMoment
import GridMeasurable
import ExhaustLimit
import CanonicalPhases
import SmoothLocalization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open Real MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Laplacian Topology
namespace HallBrownian
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem measurable_gridMoment {B : Fin d → ℝ≥0 → WienerSamples d → ℝ}
    (hm : ∀ i t,Measurable (B i t)) (v : V → ℝ) (vm : Measurable v) (K : Set V) (km : MeasurableSet K)
    (T : ℝ) (N : ℕ) : Measurable (gridMoment T B K v N) := by
  let Y := fun j ω => curveReal B ω (gridTime T N j)
  have m (j) : Measurable (Y j) := measurable_ball_eval B hm _
  have sm := measurable_stopped_sample Y m K km (N+1)
  have eq : gridMoment T B K v N=fun ω => v (Y (stopIndex Y K ω (N+1)) ω)-v (ballPath B 0 ω) := by
    funext ω;unfold gridMoment gridStop
    change v (Y (stopIndex (fun j (_ : Unit) => Y j ω) K () (N+1)) ω)-_=_
    rw [frozen_index];simp [curveReal]
  rw [eq];exact (vm.comp sm).sub (vm.comp (measurable_ball_eval B hm 0))

theorem compact_stopped_expectation (hd : 0<d) (v : V → ℝ) (vc : ContDiff ℝ 2 v)
    (compact : HasCompactSupport v) (K : Set V) (kc : IsClosed K) (zero : ∀ x∈K,Δ v x=0)
    {T : ℝ} (tp : 0<T) :
    (∫ ω,let Y := curveReal (wienerCoord d) ω;v (Y (compactExit T Y K))-v (Y 0) ∂wienerProduct d)=0 := by
  let B := wienerCoord d
  let P := wienerProduct d
  let Y := curveReal B
  let f := fun ω => v (Y ω (compactExit T (Y ω) K))-v (Y ω 0)
  let g := gridMoment T B K v
  obtain ⟨M,Mb⟩ := vc.continuous.bounded_above_of_compact_support compact
  have cm (ω) : Continuous (Y ω) := (continuous_wienerPath d ω).comp continuous_real_toNNReal
  have gm (n) := measurable_gridMoment (measurable_wienerCoord d) v vc.continuous.measurable K kc.measurableSet T n
  have lim : Tendsto (fun n => ∫ ω,g n ω ∂P) atTop (𝓝 (∫ ω,f ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2*M) (fun n => (gm n).aestronglyMeasurable) (integrable_const _)
    · intro n;apply ae_of_all;intro ω
      change ‖v (Y ω _)-v (Y ω 0)‖≤2*M
      exact (norm_sub_le _ _).trans (by linarith [Mb (Y ω (gridStop T (Y ω) K n)),Mb (Y ω 0)])
    · apply ae_of_all;intro ω
      exact ((vc.continuous.comp (cm ω)).continuousAt.tendsto.comp (tendsto_gridStop tp (Y ω) (cm ω) K kc)).sub_const _
  have small (ε : ℝ) (ep : 0<ε) : |∫ ω,f ω ∂P|≤ε*T := by
    obtain ⟨C,_,bound⟩ := grid_moment_error hd B (wiener_coordinates d).1 (wiener_coordinates d).2
      (measurable_wienerCoord d) v vc compact K kc.measurableSet zero tp ep
    have err : Tendsto (fun n : ℕ => C*T^2/(n+1:ℕ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (C*T^2)
    have right : Tendsto (fun n : ℕ => ε*T+C*T^2/(n+1:ℕ)) atTop (𝓝 (ε*T)) := by simpa using err.const_add (ε*T)
    exact le_of_tendsto_of_tendsto' lim.abs right bound
  change (∫ ω,f ω ∂P)=0
  by_contra nonzero
  have pos := abs_pos.mpr nonzero
  have bound := small (|∫ ω,f ω ∂P|/(2*T)) (by positivity)
  field_simp at bound
  nlinarith only [mul_pos tp pos,bound]

end HallBrownian
