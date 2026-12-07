import PerronClasses
noncomputable section
open Real InnerProductSpace Metric Set Filter
open scoped Topology
namespace HallPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
open scoped Classical

def lift (B : Set E) (u h : E → ℝ) (x : E) : ℝ := if x∈B then h x else u x

theorem harmonic_lift {D B : Set E} {u h : E → ℝ} (sub : subOn D u)
    (op : IsOpen B) (comp : IsCompact (closure B)) (inside : closure B⊆D)
    (hc : ContinuousOn h (closure B)) (harm : HarmonicOnNhd h B) (eq : EqOn u h (frontier B)) :
    subOn D (lift B u h) := by
  classical
  have up (z) : u z≤lift B u h z := by
    by_cases hz : z∈B
    · simpa [lift,hz] using subOn_compare sub op comp inside hc harm eq z (subset_closure hz)
    · simp [lift,hz]
  have same (z) (hz : z∈closure B) : lift B u h z=h z := by
    by_cases inner : z∈B
    · simp [lift,inner]
    · simpa [lift,inner] using eq (by rw [frontier,op.interior_eq];exact ⟨hz,inner⟩)
  intro V vo vc vD g gc gh edge x hx
  have ug := sub V vo vc vD g gc gh (fun z hz => (up z).trans (edge z hz))
  by_cases xin : x∈B
  · rw [same x (subset_closure xin)]
    let A := V∩B
    have ao : IsOpen A := vo.inter op
    have av : closure A⊆closure V := closure_mono inter_subset_left
    have ab : closure A⊆closure B := closure_mono inter_subset_right
    have ac := vc.of_isClosed_subset isClosed_closure av
    have boundary (z) (hz : z∈frontier A) : h z≤g z := by
      have hcl := frontier_subset_closure hz
      have out : z∉A := by rw [frontier,ao.interior_eq] at hz;exact hz.2
      by_cases vin : z∈V
      · have bout : z∉B := fun b => out ⟨vin,b⟩
        have be : z∈frontier B := by rw [frontier,op.interior_eq];exact ⟨ab hcl,bout⟩
        rw [←eq be];exact ug z vin
      · have ve : z∈frontier V := by rw [frontier,vo.interior_eq];exact ⟨av hcl,vin⟩
        rw [←same z (ab hcl)]
        exact edge z ve
    exact sub_nonpos.mp (HallPoisson.weak_maximum ao ac ((hc.mono ab).sub (gc.mono av))
      ((harm.mono inter_subset_right).sub (gh.mono inter_subset_left))
      (fun z hz => sub_nonpos.mpr (boundary z hz)) x ⟨hx,xin⟩)
  · simpa [lift,xin] using ug x hx

end HallPerron
