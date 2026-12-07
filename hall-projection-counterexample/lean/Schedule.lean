import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic
noncomputable section
open scoped NNReal
namespace HallTree

/-- Sort a finite family of observation times. Coincident times are
permitted and are broken by a finite enumeration. -/
theorem sorted_times {ι : Type*} [Fintype ι] (t : ι → ℝ≥0) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Monotone (t ∘ e) := by
  classical
  let key (x : ι) := toLex (t x,Fintype.equivFin ι x)
  have inj : Function.Injective key := by
    intro a b h
    exact (Fintype.equivFin ι).injective (congrArg (fun x => (ofLex x).2) h)
  letI := LinearOrder.lift' key inj
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  refine ⟨e.toEquiv,?_⟩
  intro a b hab
  have h : key (e a)≤key (e b) := e.monotone hab
  exact (Prod.Lex.toLex_le_toLex'.mp h).1

/-- A fixed fresh increment of length gap suffices at every observation;
one need not construct the random conditional law at a stopping time. -/
theorem fresh_time {ι κ : Type*} [Fintype ι] (t g : ι → ℝ≥0) (i : ι → κ)
    (separate : ∀ x y, x≠y → i x=i y → g y≤nndist (t x:ℝ) (t y:ℝ))
    (positive : ∀ x,0<g x) (fits : ∀ x,g x≤t x) :
    ∃ e : Fin (Fintype.card ι) ≃ ι,
      (∀ b,t (e b)-g (e b)<t (e b)) ∧
      (∀ a b,a<b → i (e a)=i (e b) → t (e a)≤t (e b)-g (e b)) ∧
      ∀ b, t (e b)-(t (e b)-g (e b))=g (e b) := by
  obtain ⟨e,mono⟩ := sorted_times t
  refine ⟨e,fun b => tsub_lt_self (lt_of_lt_of_le (positive _) (fits _)) (positive _),?_,?_⟩
  · intro a b lt same
    have before := mono lt.le
    have bound := separate (e a) (e b) (fun eq => lt.ne (e.injective eq)) same
    have td : (t (e a):ℝ)≤t (e b) := before
    have gap : (g (e b):ℝ)≤(t (e b):ℝ)-(t (e a):ℝ) := by
      change (g (e b):ℝ)≤(nndist (t (e a):ℝ) (t (e b):ℝ):ℝ) at bound
      simpa [coe_nndist,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr td)] using bound
    change (t (e a):ℝ)≤((t (e b)-g (e b):ℝ≥0):ℝ)
    rw [NNReal.coe_sub (fits _)]
    linarith
  · intro b;exact tsub_tsub_cancel_of_le (fits _)

end HallTree
