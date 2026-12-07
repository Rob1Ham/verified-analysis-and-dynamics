import PerronSolution
import CapMinorant
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory HallPoisson HallRim
open scoped Topology Classical
namespace HallPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
variable [MeasurableSpace E] [BorelSpace E]

theorem closed_minorant_bounds {D : Set E} {v : E → ℝ} (ok : Minorant D v) {x : E} (hx : x∈closure D) :
    0≤v x ∧ v x≤1 ∧ v x≤major x := by
  letI : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have V := (ok.1 x hx).tendsto.mono_left (nhdsWithin_mono x subset_closure)
  have M := ((major_smooth (E:=E)).continuous.continuousAt (x:=x)).continuousWithinAt (s:=D)
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds V (Filter.mem_of_superset self_mem_nhdsWithin
    (fun y hy => (ok.2.2 y hy).1.1)),
    le_of_tendsto V (Filter.mem_of_superset self_mem_nhdsWithin (fun y hy => (ok.2.2 y hy).1.2)),
    le_of_tendsto_of_tendsto V M (Filter.mem_of_superset self_mem_nhdsWithin (fun y hy => (ok.2.2 y hy).2))⟩

theorem closed_envelope_bounds {D : Set E} (Ds : D⊆ball 0 1) {x : E} (hx : x∈closure D) :
    0≤envelope D x ∧ envelope D x≤1 ∧ envelope D x≤major x ∧
      ∀ v : Family D,v.val x≤envelope D x := by
  let zero : Family D := ⟨_,zero_minorant Ds⟩
  letI : Nonempty (Family D) := ⟨zero⟩
  have b : BddAbove (range (fun v : Family D => v.val x)) :=
    ⟨1,by rintro _ ⟨v,rfl⟩;exact (closed_minorant_bounds v.2 hx).2.1⟩
  exact ⟨le_ciSup b zero,ciSup_le (fun v => (closed_minorant_bounds v.2 hx).2.1),
    ciSup_le (fun v => (closed_minorant_bounds v.2 hx).2.2),fun v => le_ciSup b v⟩

theorem at_cap {D : Set E} (Ds : D⊆ball 0 1) {p : E} (pc : p∈closure D)
    (pn : ‖p‖≤3/4) (bar : hasSourceBarrier D p) :
    envelope D p=1 ∧ ContinuousWithinAt (envelope D) (closure D) p := by
  obtain ⟨v,member,val⟩ := cap_minorant Ds pn bar
  have B := closed_envelope_bounds Ds pc
  have eq : envelope D p=1 := le_antisymm B.2.1 (val ▸ B.2.2.2 ⟨v,member⟩)
  refine ⟨eq,?_⟩
  change Tendsto _ _ (𝓝 (envelope D p))
  rw [eq]
  have low := (member.1 p pc).tendsto
  rw [val] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx using (closed_envelope_bounds Ds hx).2.2.2 ⟨v,member⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx using (closed_envelope_bounds Ds hx).2.1

theorem at_outer {D : Set E} (Ds : D⊆ball 0 1) {p : E} (pc : p∈closure D) (unit : ‖p‖=1) :
    envelope D p=0 ∧ ContinuousWithinAt (envelope D) (closure D) p := by
  have B := closed_envelope_bounds Ds pc
  have maj : major p=0 := by simp [major,unit]
  have eq : envelope D p=0 := le_antisymm (B.2.2.1.trans_eq maj) B.1
  refine ⟨eq,?_⟩
  change Tendsto _ _ (𝓝 (envelope D p))
  rw [eq]
  have high := ((major_smooth (E:=E)).continuous.continuousAt (x:=p)).continuousWithinAt (s:=closure D) |>.tendsto
  rw [maj] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
  · filter_upwards [self_mem_nhdsWithin] with x hx using (closed_envelope_bounds Ds hx).1
  · filter_upwards [self_mem_nhdsWithin] with x hx using (closed_envelope_bounds Ds hx).2.2.1
end HallPerron
