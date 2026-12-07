import GridMinorant
import BallReplacement
import LiftData
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory HallPoisson
open scoped Topology Classical
namespace HallPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
variable [MeasurableSpace E] [BorelSpace E]

theorem minorant_replacement {D : Set E} (a : E) {R : ℝ} (rp : 0<R) (inside : closedBall a R⊆D)
    {u : E → ℝ} (old : Minorant D u) :
    Minorant D (ballFill a R u) ∧ ∀ x∈ball a R,u x≤ballFill a R u x := by
  let B := ball a R
  let h := ballFill a R u
  have cl : closure B=closedBall a R := closure_ball a rp.ne'
  have bd := fun z (hz : z∈sphere a R) => (old.2.2 z (inside (sphere_subset_closedBall hz))).1
  obtain ⟨hc,hh,eq⟩ := ballFill_data rp a (old.1.mono (inside.trans subset_closure)) bd
  have Bc : IsCompact (closure B) := cl ▸ isCompact_closedBall a R
  have incl : closure B⊆D := cl ▸ inside
  have cont : ContinuousOn h (closure B) := cl ▸ hc
  have same : lift B u h=h := by
    funext z
    by_cases hz : z∈B <;> simp [lift,h,B,ballFill] at hz ⊢ <;> simp [hz]
  have majorB (x) (hx : x∈B) : h x≤major x :=
    HallRim.strict_comparison (D:=univ) major_smooth.continuous (fun _ _ => major_smooth.contDiffAt)
      (fun z _ => major_strict z) isOpen_ball Bc (subset_univ _) cont hh (fun z hz => by
        change ballFill a R u z≤major z
        rw [←eq hz]
        exact (old.2.2 z (incl (frontier_subset_closure hz))).2) x hx
  refine ⟨⟨?_,?_,?_⟩,fun x hx => subOn_compare old.2.1 isOpen_ball Bc incl cont hh eq x (subset_closure hx)⟩
  · change ContinuousOn h (closure D)
    rw [←same]
    exact lift_continuous old.1 cont eq
  · change subOn D h
    rw [←same]
    exact harmonic_lift old.2.1 isOpen_ball Bc incl cont hh eq
  · intro x hx
    by_cases xin : x∈B
    · exact ⟨lift_unit_range isOpen_ball Bc cont hh (fun z hz => bd z (frontier_ball_subset_sphere hz))
        eq x (subset_closure xin),majorB x xin⟩
    · simpa [h,ballFill,show x∉ball a R from xin] using old.2.2 x hx

end HallPerron
