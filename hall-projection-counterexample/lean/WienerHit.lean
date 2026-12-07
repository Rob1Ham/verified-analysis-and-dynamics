import WienerLanding
import StandardTime
import PhysicalHitBound
import ConstructedDimensions
noncomputable section
open MeasureTheory ProbabilityTheory HallGrid HallTree HallBrownian HallExit HallScales NormedSpace
open HallCaps
open scoped NNReal
namespace HallBrownian
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

def wienerHit (n : ℕ) : ℝ :=
  (wienerProduct (dimension n)).real (beforeExitHit (wienerCoord (dimension n)))

theorem killed_ball_hit (hunion : ExtraDimensions.riccati = false) (n : ℕ) (hn : 0<n) :
    wienerHit n ≤ treeSurvival n+1/(2:ℝ)^(n+2) :=
  physical_hit_bound hunion hn (wiener_coordinates _).1 (wiener_coordinates _).2 (measurable_wienerCoord _)

/-- The hit probability in the standard Brownian clock agrees with the
normalized-clock probability on the very same sample space. -/
theorem standard_hit_probability (n : ℕ) :
    (wienerProduct (dimension n)).real {ω | ∃ t : ℝ≥0,standardPath (dimension n) t ω∈gridObstacle n ∧
      ∀ s≤t,‖standardPath (dimension n) s ω‖<1}=wienerHit n := by
  unfold wienerHit
  congr 1
  ext ω
  exact timechange_hit (fun t => ballPath (wienerCoord (dimension n)) t ω) (gridObstacle n)
    (by exact_mod_cast dimension_pos n : 0<(dimension n:ℝ≥0))

theorem wiener_landing_probability (n : ℕ) :
    (wienerProduct (dimension n)).real {ω | let Y := wienerCurve (dimension n) ω
      Y (firstExit Y (gridObstacle n))∈gridObstacle n}=wienerHit n := by
  apply measureReal_congr
  filter_upwards [wiener_first_exit n] with ω h
  exact h.2.2

/-- Full projection and a Brownian hitting probability smaller than any
prescribed positive number, for the spheres and caps of the actual grid. -/
theorem wiener_small_full_projection (hunion : ExtraDimensions.riccati = false) (c : ℝ) (hc : 0<c) :
    ∃ n≥1, NormedSpace.normalize '' gridObstacle n = {θ : Vec (dimension n) | ‖θ‖=1} ∧
      wienerHit n<c := by
  obtain ⟨n,hn,hit⟩ := full_projection_counterexample (hit:=wienerHit) (projection:=fun _ => 1)
    (fun _ _ => rfl) (fun n hn => by simpa [one_div] using killed_ball_hit hunion n hn) c hc
  exact ⟨n,hn,constructed_full_projection n,by simpa using hit⟩

/-- The rate in terms of the dimension, valid whenever the dimension is below the next base
dimension, that is, whenever `n` is the largest depth available in dimension `dimension n`. -/
theorem wiener_log_bound (hunion : ExtraDimensions.riccati = false) (n : ℕ) (hn : 1≤n)
    (upper : dimension n<2^(40*(n+1)^2+162*(n+1)+26)) :
    wienerHit n ≤ 5*Real.sqrt (40*Real.log 2)/Real.sqrt (Real.log (dimension n:ℝ)) := by
  apply (killed_ball_hit hunion n hn).trans
  have e : 1/(2:ℝ)^(n+2)=(2:ℝ)^(-(n:ℤ)-2) := by
    rw [show -(n:ℤ)-2= -((n+2:ℕ):ℤ) by push_cast;ring,zpow_neg,zpow_natCast,one_div]
  rw [e]
  exact (add_le_add (tree_survival_bound n).2 le_rfl).trans
    (log_bound_below_next n (one_lt_dimension n) upper)

end HallBrownian
