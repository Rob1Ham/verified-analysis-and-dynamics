import ExhaustLimit
noncomputable section
open Set Filter
namespace HallBrownian
variable {E : Type*} [MetricSpace E]

theorem capped_exit_first {T τ : ℝ} (tp : 0≤T) (time : 0≤τ) {Y : ℝ → E} {D : Set E}
    (before : ∀ s,0≤s → s<τ → Y s∈D) (outside : Y τ∉D) :
    compactExit T Y D=min T τ := by
  let A := insert T {s : ℝ | s∈Icc 0 T ∧ Y s∉D}
  have bdd : BddBelow A := ⟨0,by rintro s (rfl|⟨h,_⟩);exact tp;exact h.1⟩
  apply le_antisymm
  · apply le_min (compact_exit_range tp Y D).2
    by_cases early : τ≤T
    · exact csInf_le bdd (Or.inr ⟨⟨time,early⟩,outside⟩ : τ∈A)
    · exact (compact_exit_range tp Y D).2.trans (le_of_not_ge early)
  · apply le_csInf (show A.Nonempty from ⟨T,Or.inl rfl⟩)
    rintro s (rfl|⟨h,out⟩)
    · exact min_le_left _ _
    · apply (min_le_right T τ).trans
      exact le_of_not_gt (fun e => out (before s h.1 e))

theorem domain_landing_closure {T : ℝ} (tp : 0≤T) {Y : ℝ → E} (yc : Continuous Y)
    {D : Set E} (start : Y 0∈D) : Y (compactExit T Y D)∈closure D := by
  let s := compactExit T Y D
  rcases (compact_exit_range tp Y D).1.eq_or_lt with eq|pos
  · rw [←eq];exact subset_closure start
  · have sub : Ico 0 s⊆Y ⁻¹' closure D := fun t ht => subset_closure (compact_exit_before tp Y D ht.1 ht.2)
    have closed := closure_minimal sub (isClosed_closure.preimage yc)
    rw [closure_Ico pos.ne] at closed
    exact closed ⟨pos.le,le_rfl⟩

end HallBrownian
