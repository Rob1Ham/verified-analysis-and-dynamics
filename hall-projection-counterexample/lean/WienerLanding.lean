import CanonicalPhases
import BrownianExit
import FirstExit
import HitMeasurable
noncomputable section
open MeasureTheory ProbabilityTheory HallGrid HallBrownian HallExit Set
open scoped NNReal
namespace HallBrownian
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

abbrev gridObstacle (n : ℕ) : Set (Vec (dimension n)) :=
  obstacle (mesh n) (capChord n) (shellRadius n)

def wienerCurve (d : ℕ) (ω : WienerSamples d) : C(ℝ≥0,Vec d) :=
  ⟨fun t => ballPath (wienerCoord d) t ω,continuous_wienerPath d ω⟩

omit [HallGrid.ExtraDimensions] in
theorem wiener_start_zero (d : ℕ) :
    ∀ᵐ ω ∂(wienerProduct d),wienerCurve d ω 0=0 := by
  have h := ae_all_iff.mpr (fun j : Fin d => ((wiener_coordinates d).1 j).toIsPreBrownianReal.eval_zero_ae_eq_zero)
  filter_upwards [h] with ω all
  ext j
  change (Real.sqrt d)⁻¹*wienerCoord d j 0 ω=0
  rw [all j,mul_zero]

theorem measurable_wiener_cap_hit (n : ℕ) :
    MeasurableSet {ω | ∃ t : ℝ≥0,wienerCurve (dimension n) ω t∈gridObstacle n ∧
      ∀ s≤t,‖wienerCurve (dimension n) ω s‖<1} :=
  measurable_hit_before_boundary (measurable_wienerPath _)
    (obstacle_isCompact (mesh n) (capChord n) (shellRadius n)).isClosed

/-- Almost surely, the first exit of the actual Brownian path from the
open perforated ball lands on either the constructed caps or the outer
sphere. The first alternative is exactly a visit before outer exit. -/
theorem wiener_first_exit (n : ℕ) :
    ∀ᵐ ω ∂(wienerProduct (dimension n)),
      let Y := wienerCurve (dimension n) ω
      let K := gridObstacle n
      let τ := firstExit Y K
      (Y τ∈K ∨ ‖Y τ‖=1) ∧ (∀ s<τ,Y s∉K ∧ ‖Y s‖<1) ∧
      (Y τ∈K ↔ ∃ t,Y t∈K ∧ ∀ s≤t,‖Y s‖<1) := by
  have ex := exits_almost_surely (dimension_pos n)
    (wienerCoord _) (wiener_coordinates _).1
  filter_upwards [ex,wiener_start_zero (dimension n)] with ω fin start
  apply first_exit_geometry (wienerCurve _ ω).continuous (by rw [start,norm_zero];norm_num)
    (obstacle_isCompact (mesh n) (capChord n) (shellRadius n)).isClosed _ fin
  rintro x ⟨k,hk,θ,one,_,rfl⟩
  rw [norm_smul,Real.norm_eq_abs,one,mul_one,abs_of_nonneg (show 0≤shellRadius n k by linarith [(radius_bounds hk).1])]
  linarith [(radius_bounds hk).2]

end HallBrownian
