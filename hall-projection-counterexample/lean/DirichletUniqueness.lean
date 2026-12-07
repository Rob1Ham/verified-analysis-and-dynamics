import WeakMaximum
import HallConclusion
import FullSphere
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory HallGrid HallExit
open scoped RealInnerProductSpace Laplacian Topology
namespace HallBrownian
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

theorem grid_unique (n : ℕ) (u v : Vec (dimension n) → ℝ) (hu : gridSolution n u) (hv : gridSolution n v) :
    EqOn u v (closure (gridDomain n)) := by
  have closed := (obstacle_isCompact (mesh n) (capChord n) (shellRadius n)).isClosed
  have op : IsOpen (gridDomain n) := isOpen_ball.sdiff closed
  have bounded : closure (gridDomain n)⊆closedBall 0 1 :=
    closure_minimal (diff_subset.trans ball_subset_closedBall) isClosed_closedBall
  have comp := (isCompact_closedBall (0 : Vec (dimension n)) 1).of_isClosed_subset isClosed_closure bounded
  have e (p) (hp : p∈frontier (gridDomain n)) : u p=v p := by
    by_cases sphere : ‖p‖=1
    · rw [hu.2.2.2 p sphere,hv.2.2.2 p sphere]
    · have inner : p∈ball 0 1 := by
        rw [mem_ball_zero_iff]
        apply lt_of_le_of_ne _ sphere
        simpa [mem_closedBall,dist_zero_right] using bounded (frontier_subset_closure hp)
      have outside : p∉gridDomain n := by rw [frontier,op.interior_eq] at hp;exact hp.2
      have obst : p∈gridObstacle n := by by_contra no;exact outside ⟨inner,no⟩
      rw [hu.2.2.1 p obst,hv.2.2.1 p obst]
  have dimpos : 0<dimension n := dimension_pos n
  letI : Nonempty (Fin (dimension n)) := ⟨⟨0,dimpos⟩⟩
  have uv := HallPoisson.weak_maximum op comp (hu.1.sub hv.1) (hu.2.1.sub hv.2.1)
    (fun p hp => sub_nonpos.mpr (e p hp).le)
  have vu := HallPoisson.weak_maximum op comp (hv.1.sub hu.1) (hv.2.1.sub hu.2.1)
    (fun p hp => sub_nonpos.mpr (e p hp).ge)
  intro p hp
  by_cases inside : p∈gridDomain n
  · exact le_antisymm (sub_nonpos.mp (uv p inside)) (sub_nonpos.mp (vu p inside))
  · apply e p
    rw [frontier,op.interior_eq]
    exact ⟨hp,inside⟩

end HallBrownian
