import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
noncomputable section
open Set Filter
open scoped Topology
namespace HallPerron

/-- A continuous family has a countable pointwise cofinal subfamily, obtained
by covering its strict hypograph in the product of space and height. -/
theorem countable_cofinal {X I : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (i₀ : I) (f : I → X → ℝ) (cont : ∀ i,Continuous (f i)) :
    ∃ a : ℕ → I,∀ x i t,t<f i x → ∃ n,t<f (a n) x := by
  let V := fun i => {p : X×ℝ | p.2 < f i p.1}
  have op i : IsOpen (V i) := isOpen_lt continuous_snd ((cont i).comp continuous_fst)
  obtain ⟨J,count,cover⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i,V i)).elim_countable_subcover V op Subset.rfl
  obtain ⟨a,range⟩ := (count.insert i₀).exists_eq_range (insert_nonempty i₀ J)
  refine ⟨a,?_⟩
  intro x i t high
  have mem : (x,t)∈⋃ i,V i := mem_iUnion.mpr ⟨i,high⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cover mem)
  obtain ⟨jmem,hx⟩ := mem_iUnion.mp hj
  have incl : j∈Set.range a := range ▸ Or.inr jmem
  obtain ⟨n,rfl⟩ := incl
  exact ⟨n,hx⟩

end HallPerron
