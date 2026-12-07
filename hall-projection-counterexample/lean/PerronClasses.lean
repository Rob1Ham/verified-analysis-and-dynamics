import WeakMaximum
noncomputable section
open Real InnerProductSpace Metric Set Filter
open scoped Topology
namespace HallPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Harmonic comparison on every relatively compact open test set. -/
def subOn (D : Set E) (u : E → ℝ) : Prop :=
  ∀ U : Set E,IsOpen U → IsCompact (closure U) → closure U⊆D →
    ∀ h : E → ℝ,ContinuousOn h (closure U) → HarmonicOnNhd h U →
    (∀ x∈frontier U,u x≤h x) → ∀ x∈U,u x≤h x

theorem subOn_max {D : Set E} {u v : E → ℝ} (hu : subOn D u) (hv : subOn D v) :
    subOn D (fun x => max (u x) (v x)) := by
  intro A op c inside h hc hh edge x hx
  exact max_le (hu A op c inside h hc hh (fun z hz => (le_max_left ..).trans (edge z hz)) x hx)
    (hv A op c inside h hc hh (fun z hz => (le_max_right ..).trans (edge z hz)) x hx)

theorem subOn_of_harmonic {D : Set E} {u : E → ℝ} (harm : HarmonicOnNhd u D) : subOn D u := by
  intro A op c inside h hc hh edge x hx
  have H := (harm.mono inside).continuousOn
  exact sub_nonpos.mp (HallPoisson.weak_maximum op c (H.sub hc) ((harm.mono (subset_closure.trans inside)).sub hh)
    (fun z hz => sub_nonpos.mpr (edge z hz)) x hx)

theorem subOn_compare {D : Set E} {u h : E → ℝ} (sub : subOn D u)
    {B : Set E} (op : IsOpen B) (comp : IsCompact (closure B)) (inside : closure B⊆D)
    (hc : ContinuousOn h (closure B)) (harm : HarmonicOnNhd h B) (eq : EqOn u h (frontier B)) :
    ∀ x∈closure B,u x≤h x := by
  intro x hx
  by_cases inner : x∈B
  · exact sub B op comp inside h hc harm (fun z hz => (eq hz).le) x inner
  · exact (eq (by rw [frontier,op.interior_eq]; exact ⟨hx,inner⟩)).le

end HallPerron
