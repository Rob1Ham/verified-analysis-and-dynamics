import EnvelopeBoundary
import HallConclusion
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory HallPoisson HallRim HallGrid HallPerron HallTree
open scoped Topology Classical
namespace HallBrownian
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

/-- The actual bounded domain, continuous harmonic solution and prescribed boundary data. -/
theorem grid_solution_exists (n : ℕ) : ∃ u : Vec (dimension n) → ℝ,gridSolution n u := by
  have dimpos : 0<dimension n := dimension_pos n
  letI : Nonempty (Fin (dimension n)) := ⟨⟨0,dimpos⟩⟩
  let D := gridDomain n
  let E := gridObstacle n
  have sub : D⊆ball 0 1 := diff_subset
  have closed : IsClosed E := (obstacle_isCompact ..).isClosed
  have op : IsOpen D := isOpen_ball.sdiff closed
  have inner (p) (hp : p∈E) : ‖p‖≤3/4 := by
    obtain ⟨k,hk,θ,unit,_,rfl⟩ := hp
    have pos : 0<shellRadius n k := by linarith [(radius_bounds hk).1]
    simpa [norm_smul,abs_of_pos pos,unit] using (radius_bounds hk).2.le
  have subset : closure D⊆closedBall 0 1 := closure_minimal (sub.trans ball_subset_closedBall) isClosed_closedBall
  have harm := envelope_harmonic op sub
  have cap (p) (hp : p∈E) (hc : p∈closure D) :=
    at_cap sub hc (inner p hp) (original_barrier_hypothesis n p (Or.inl hp))
  have outer (p : Vec (dimension n)) (hp : ‖p‖=1) (hc : p∈closure D) := at_outer sub hc hp
  have continuity : ContinuousOn (envelope D) (closure D) := by
    intro p hc
    by_cases inD : p∈D
    · exact (harm p inD).1.continuousAt.continuousWithinAt
    · by_cases inE : p∈E
      · exact (cap p inE hc).2
      · have norm : ‖p‖=1 := by
          apply le_antisymm
          · simpa [mem_closedBall,dist_zero_right] using subset hc
          · by_contra! low; exact inD ⟨mem_ball_zero_iff.mpr low,inE⟩
        exact (outer p norm hc).2
  let u := fun x : Vec (dimension n) => if x∈closure D then envelope D x else if x∈E then 1 else 0
  have agree : EqOn u (envelope D) (closure D) := fun x hx => by simp [u,hx]
  refine ⟨u,continuity.congr agree,?_,?_,?_⟩
  · intro x hx
    apply (harmonicAt_congr_nhds (f₁:=envelope D) ?_).mp (harm x hx)
    filter_upwards [op.mem_nhds hx] with y hy using (agree (subset_closure hy)).symm
  · intro p hp;by_cases hc : p∈closure D
    · exact (agree hc).trans (cap p hp hc).1
    · simp [u,hc,show p∈E from hp]
  · intro p hp;by_cases hc : p∈closure D
    · exact (agree hc).trans (outer p hp hc).1
    · have far : p∉E := fun h => by linarith [inner p h]
      simp [u,hc,far]
end HallBrownian
