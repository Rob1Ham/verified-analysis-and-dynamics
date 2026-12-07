import PerronMonotone
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HallPerron

/-- At an interior point, integrate the boundary traces of the entire Perron family.
The inequalities are precisely comparison with, and closure under, ball replacement. -/
theorem envelope_integral {X I : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (i₀ : I) (f : I → X → ℝ) (cont : ∀ i,Continuous (f i)) (bounds : ∀ i x,f i x∈Icc 0 1)
    (value : I → ℝ) (ub : BddAbove (range value))
    (maximum : ∀ i j,∃ k,∀x,f k x=max (f i x) (f j x))
    (compare : ∀ i,value i≤∫ z,f i z ∂μ) (closed : ∀ i,∃ j,(∫ z,f i z ∂μ)≤value j) :
    (⨆ i,value i)=∫ z,(⨆ i,f i z) ∂μ := by
  classical
  letI : Nonempty I := ⟨i₀⟩
  have upper x : BddAbove (range (fun i => f i x)) := ⟨1,by rintro _ ⟨i,rfl⟩;exact (bounds i x).2⟩
  obtain ⟨w,mono,lim⟩ := increasing_family i₀ f cont upper maximum
  have le (i x) : f i x≤⨆ j,f j x := le_ciSup (upper x) i
  have bounded (i x) : ‖f i x‖≤1 := by simpa [Real.norm_eq_abs,abs_of_nonneg (bounds i x).1] using (bounds i x).2
  have dom := tendsto_integral_of_dominated_convergence (μ:=μ) (fun _ : X => (1:ℝ))
    (fun n => (cont (w n)).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (bounded (w n))) (.of_forall lim)
  apply le_antisymm
  · apply ciSup_le
    intro i
    have im : Integrable (fun z => ⨆ j,f j z) μ := by
      apply (integrable_const (1:ℝ)).mono'
      · exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => (cont (w n)).aestronglyMeasurable) (.of_forall lim)
      · apply Filter.Eventually.of_forall
        intro x
        rw [Real.norm_eq_abs,abs_of_nonneg ((bounds i₀ x).1.trans (le i₀ x))]
        exact ciSup_le (fun j => (bounds j x).2)
    have fi : Integrable (f i) μ := (integrable_const (1:ℝ)).mono' (cont i).aestronglyMeasurable
      (.of_forall (bounded i))
    exact (compare i).trans (integral_mono fi im (le i))
  · apply le_of_tendsto dom
    exact .of_forall (fun n => by obtain ⟨j,hj⟩ := closed (w n);exact hj.trans (le_ciSup ub j))

end HallPerron
