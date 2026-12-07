import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal Topology
namespace HallExit
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]

/-- A compact time interval avoids a closed spatial set exactly when the
continuous path carries it into the open complement, an open condition in
the compact-open topology. -/
theorem measurable_hit_by {Y : Ω → C(ℝ≥0,E)} (m : ∀ t,Measurable (fun ω => Y ω t))
    {K : Set E} (k : IsClosed K) (T : ℝ≥0) : MeasurableSet {ω | ∃ t≤T,Y ω t∈K} := by
  have ym : Measurable Y := ContinuousMap.measurable_iff_eval.mpr m
  have openAvoid : IsOpen {f : C(ℝ≥0,E) | MapsTo f (Iic T) Kᶜ} :=
    ContinuousMap.isOpen_setOfPred_mapsTo (by simpa only [Set.Icc_bot] using (isCompact_Icc : IsCompact (Icc (⊥:ℝ≥0) T))) k.isOpen_compl
  have eq : {ω | ∃ t≤T,Y ω t∈K}=(Y ⁻¹' {f : C(ℝ≥0,E) | MapsTo f (Iic T) Kᶜ})ᶜ := by
    ext ω;simp [MapsTo]
  rw [eq];exact (openAvoid.measurableSet.preimage ym).compl

theorem measurable_stays_by {Y : Ω → C(ℝ≥0,E)} (m : ∀ t,Measurable (fun ω => Y ω t))
    (T : ℝ≥0) : MeasurableSet {ω | ∀ t≤T,‖Y ω t‖<1} := by
  have ym : Measurable Y := ContinuousMap.measurable_iff_eval.mpr m
  have op : IsOpen {f : C(ℝ≥0,E) | MapsTo f (Iic T) (ball 0 1)} :=
    ContinuousMap.isOpen_setOfPred_mapsTo (by simpa only [Set.Icc_bot] using (isCompact_Icc : IsCompact (Icc (⊥:ℝ≥0) T))) isOpen_ball
  simpa [MapsTo,mem_ball,dist_zero_right,preimage] using op.measurableSet.preimage ym

/-- The event that a continuous path hits the physical obstacle before
leaving the open unit ball is a genuine measurable event. -/
theorem measurable_hit_before_boundary {Y : Ω → C(ℝ≥0,E)} (m : ∀ t,Measurable (fun ω => Y ω t))
    {K : Set E} (k : IsClosed K) :
    MeasurableSet {ω | ∃ t : ℝ≥0,Y ω t∈K ∧ ∀ s≤t,‖Y ω s‖<1} := by
  obtain ⟨e,de⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  let H := fun T : ℝ≥0 => {ω | ∃ t≤T,Y ω t∈K}∩{ω | ∀ t≤T,‖Y ω t‖<1}
  have eq : {ω | ∃ t : ℝ≥0,Y ω t∈K ∧ ∀ s≤t,‖Y ω s‖<1}=⋃ j,H (e j) := by
    ext ω;constructor
    · rintro ⟨t,hit,inside⟩
      let U := {s : ℝ≥0 | ‖Y ω s‖<1}
      have op : IsOpen U := isOpen_lt (Y ω).continuous.norm continuous_const
      obtain ⟨δ,δp,within⟩ := Metric.isOpen_iff.mp op t (inside t le_rfl)
      let b := t+⟨δ,δp.le⟩
      have gt : t<b := by dsimp [b];exact lt_add_of_pos_right _ (show (0:ℝ≥0)<⟨δ,δp.le⟩ from δp)
      obtain ⟨z,hz,j,rfl⟩ := (show Dense (range e) from de).inter_open_nonempty (Ioo t b) isOpen_Ioo (Set.nonempty_Ioo.mpr gt)
      apply mem_iUnion.mpr;refine ⟨j,⟨t,hz.1.le,hit⟩,?_⟩
      intro s hs;rcases le_or_gt s t with h|h
      · exact inside s h
      · apply within
        rw [mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ)≤s from h.le))]
        have hi : (s:ℝ)<t+δ := by exact_mod_cast (hs.trans_lt hz.2)
        linarith
    · intro h;obtain ⟨j,⟨t,le,hit⟩,inside⟩ := mem_iUnion.mp h
      exact ⟨t,hit,fun s hs => inside _ (hs.trans le)⟩
  rw [eq];exact MeasurableSet.iUnion (fun j => (measurable_hit_by m k _).inter (measurable_stays_by m _))

end HallExit
