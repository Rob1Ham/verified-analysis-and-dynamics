import PhysicalRegularity
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology
namespace HallRim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Hayman and Kennedy's negative subharmonic barrier on D intersect a neighborhood:
a strict uniform negative upper bound outside every smaller ball and limit zero at p. -/
def hasSourceBarrier (D : Set E) (p : E) := ∃ (r : ℝ) (w : E → ℝ),0<r ∧ Continuous w ∧ w p=0 ∧
  Tendsto w (𝓝[D∩ball p r] p) (𝓝 0) ∧
  (∀ δ : ℝ,0<δ → ∃ m : ℝ,m<0 ∧ ∀ x∈D∩ball p r,δ≤dist x p → w x≤m) ∧
  ∀ (U : Set E),IsOpen U → IsCompact (closure U) → closure U⊆D∩ball p r →
  ∀ (g : E → ℝ),ContinuousOn g (closure U) → HarmonicOnNhd g U →
  (∀ y∈frontier U,w y≤g y) → ∀ y∈U,w y≤g y

theorem source_barrier {D : Set E} {p : E} (bar : hasLocalBarrier D p) : hasSourceBarrier D p := by
  obtain ⟨r,B,rp,C,zero,pos,comparison⟩ := bar
  refine ⟨r,fun x => -B x,rp,C.neg,by simp [zero],?_,?_,?_⟩
  · have tend : Tendsto (fun x => -B x) (𝓝[D∩ball p r] p) (𝓝 (-B p)) := (C.neg.continuousAt (x:=p)).continuousWithinAt
    simpa only [zero,neg_zero] using tend
  · intro δ dp
    let A := (closure D∩closedBall p r) \ ball p δ
    have compact : IsCompact A := ((isCompact_closedBall p r).inter_left isClosed_closure).diff isOpen_ball
    by_cases ne : A.Nonempty
    · obtain ⟨x,hx,min⟩ := compact.exists_isMinOn ne C.continuousOn
      have xne : x≠p := by rintro rfl;exact hx.2 (mem_ball_self dp)
      refine ⟨-B x,neg_lt_zero.mpr (pos _ hx.1 xne),?_⟩
      intro y hy away
      exact neg_le_neg (min ⟨⟨subset_closure hy.1,ball_subset_closedBall hy.2⟩,fun inside => away.not_gt inside⟩)
    · refine ⟨-1,by norm_num,?_⟩
      intro x hx away
      exact (ne ⟨x,⟨⟨subset_closure hx.1,ball_subset_closedBall hx.2⟩,fun inside => away.not_gt inside⟩⟩).elim
  · intro U ou cu sub g gc harm bd x hx
    have h := comparison U ou cu sub (-g) gc.neg harm.neg (fun y hy => by
      have := bd y hy;change -g y≤B y;linarith) x hx
    change -g x≤B x at h;linarith

end HallRim
namespace HallGrid
open HallRim
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [ExtraDimensions]

theorem original_barrier_hypothesis (n : ℕ) (p : Vec (dimension n))
    (point : p∈obstacle (mesh n) (capChord n) (shellRadius n) ∨ ‖p‖=1) :
    hasSourceBarrier (ball (0:Vec (dimension n)) 1 \ obstacle (mesh n) (capChord n) (shellRadius n)) p :=
  source_barrier (actual_boundary_regular n p point)
end HallGrid
