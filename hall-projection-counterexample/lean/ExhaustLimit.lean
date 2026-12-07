import GridLimit
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Compactness.SigmaCompact
noncomputable section
open Set Filter Metric
open scoped Topology
namespace HallBrownian
variable {E : Type*} [MetricSpace E]

theorem compact_exit_range {T : ℝ} (tp : 0≤T) (Y : ℝ → E) (K : Set E) :
    compactExit T Y K∈Icc 0 T := by
  let A := insert T {s : ℝ | s∈Icc 0 T ∧ Y s∉K}
  have low : ∀ s∈A,0≤s := by rintro s (rfl|⟨h,_⟩);exact tp;exact h.1
  exact ⟨le_csInf (show A.Nonempty from ⟨T,Or.inl rfl⟩) low,csInf_le ⟨0,low⟩ (Or.inl rfl : T∈A)⟩

theorem compact_exit_before {T : ℝ} (tp : 0≤T) (Y : ℝ → E) (K : Set E) {s : ℝ}
    (inRange : 0≤s) (before : s<compactExit T Y K) : Y s∈K := by
  by_contra outside
  have bdd : BddBelow (insert T {s : ℝ | s∈Icc 0 T ∧ Y s∉K}) := ⟨0,by rintro z (rfl|⟨h,_⟩);exact tp;exact h.1⟩
  exact before.not_ge (csInf_le bdd (Or.inr ⟨⟨inRange,before.le.trans (compact_exit_range tp Y K).2⟩,outside⟩))

theorem compact_landing {T : ℝ} (tp : 0≤T) {Y : ℝ → E} (yc : Continuous Y) {K : Set E}
    (kc : IsClosed K) (start : Y 0∈K) : Y (compactExit T Y K)∈K := by
  let s := compactExit T Y K
  rcases (compact_exit_range tp Y K).1.eq_or_lt with eq|pos
  · rwa [←eq]
  · have sub : Ico 0 s⊆Y ⁻¹' K := fun t ht => compact_exit_before tp Y K ht.1 ht.2
    have contains := closure_minimal sub (kc.preimage yc)
    rw [closure_Ico pos.ne] at contains
    exact contains ⟨pos.le,le_rfl⟩

theorem compact_exit_mono {T : ℝ} (tp : 0≤T) (Y : ℝ → E) {K D : Set E} (sub : K⊆D) :
    compactExit T Y K≤compactExit T Y D := by
  let A := insert T {s : ℝ | s∈Icc 0 T ∧ Y s∉D}
  let B := insert T {s : ℝ | s∈Icc 0 T ∧ Y s∉K}
  apply le_csInf (show A.Nonempty from ⟨T,Or.inl rfl⟩)
  rintro s (rfl|⟨hr,hs⟩)
  · exact (compact_exit_range tp Y K).2
  · have bdd : BddBelow B := ⟨0,by rintro z (rfl|⟨h,_⟩);exact tp;exact h.1⟩
    apply csInf_le bdd
    exact Or.inr ⟨hr,fun inside => hs (sub inside)⟩

theorem exhaustion_exit {T : ℝ} (tp : 0≤T) {Y : ℝ → E} (yc : Continuous Y)
    (D : Set E) (K : ℕ → Set E) (sub : ∀ n,K n⊆D) (mono : Monotone K)
    (compactCover : ∀ F : Set E,IsCompact F → F⊆D → ∃ n,F⊆K n) :
    Tendsto (fun n => compactExit T Y (K n)) atTop (𝓝 (compactExit T Y D)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun b hi => Eventually.of_forall (fun n => (compact_exit_mono tp Y (sub n)).trans_lt hi)⟩
  intro a lo
  by_cases neg : a<0
  · exact Eventually.of_forall (fun n => neg.trans_le (compact_exit_range tp Y (K n)).1)
  obtain ⟨s,as,sτ⟩ := exists_between lo
  have ss : 0≤s := (le_of_not_gt neg).trans as.le
  obtain ⟨m,inc⟩ := compactCover (Y '' Icc 0 s) (isCompact_Icc.image yc) (by
    rintro _ ⟨t,ht,rfl⟩;exact compact_exit_before tp Y D ht.1 (ht.2.trans_lt sτ))
  filter_upwards [eventually_ge_atTop m] with n mn
  apply as.trans_le
  apply le_csInf (show (insert T {s : ℝ | s∈Icc 0 T ∧ Y s∉K n}).Nonempty from ⟨T,Or.inl rfl⟩)
  rintro t (rfl|⟨tRange,outside⟩)
  · exact sτ.le.trans (compact_exit_range tp Y D).2
  · by_contra! early
    exact outside (mono mn (inc ⟨t,⟨tRange.1,early.le⟩,rfl⟩))

end HallBrownian
