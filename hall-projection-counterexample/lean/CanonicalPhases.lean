import ConcreteBrownian
import PhysicalPhases
noncomputable section
open MeasureTheory ProbabilityTheory HallGrid HallTree HallBrownian
open scoped NNReal
namespace HallBrownian
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

/-- The Hall sign bound on the concrete product Wiener space; the measure
and every coordinate process are constructed. -/
theorem wiener_accessible (n : ℕ) (hn : 0<n) :
    (wienerProduct (dimension n)).real {ω | ∃ v : Fin n → Bool,follows n
      (fun w => parityBit (amplitude n w*wienerCoord _ (level n w) (clock n w) ω)) v}
      ≤ HallCaps.treeSurvival n+(size n:ℝ)*(1/(scaleK n:ℝ)) :=
  physical_tree_phases hn (wiener_coordinates _).1 (wiener_coordinates _).2 (measurable_wienerCoord _)

omit [HallGrid.ExtraDimensions] in
theorem measurable_wienerPath (d : ℕ) (t : ℝ≥0) :
    Measurable (ballPath (wienerCoord d) t) := by
  unfold ballPath
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp (measurable_pi_lambda (fun i => measurable_wienerCoord d i t)) |>.const_smul ((Real.sqrt d)⁻¹)

omit [HallGrid.ExtraDimensions] in
theorem continuous_wienerPath (d : ℕ) (ω : WienerSamples d) :
    Continuous (fun t => ballPath (wienerCoord d) t ω) := by
  unfold ballPath
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi (fun i => continuous_wienerCoord d i ω)) |>.const_smul ((Real.sqrt d)⁻¹)

end HallBrownian
