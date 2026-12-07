import PhysicalTensors
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscProduct

variable {n:ℕ} {I:Type*} {V:Fin (n+1)→Type*} [∀l,MeasurableSpace (V l)]
  (μ:∀l,Measure (V l)) [∀l,SigmaFinite (μ l)]

def separated {P:ℝ≥0∞} (s:Finset I) (c:I→ℂ) (f:∀l,I→Lp ℂ P (μ l)) (x:∀l,V l) :=
  ∑j∈s,c j*∏l,f l j (x l)

theorem one_axis {p:ℝ} (hp:0<p) [Fact (1≤ENNReal.ofReal p)] (i:Fin (n+1))
    (T:Lp ℂ (ENNReal.ofReal p) (μ i)→L[ℂ] Lp ℂ (ENNReal.ofReal p) (μ i))
    {C:ℝ} (hC:0≤C) (bound:∀v,‖T v‖≤C*‖v‖)
    (s:Finset I) (c:I→ℂ) (f g:∀l,I→Lp ℂ (ENNReal.ofReal p) (μ l))
    (same:∀l,l≠i→g l=f l) (at_i:∀j,g i j=T (f i j)) :
    eLpNorm (separated μ s c g) (ENNReal.ofReal p) (Measure.pi μ) ≤
      ENNReal.ofReal C*eLpNorm (separated μ s c f) (ENNReal.ofReal p) (Measure.pi μ) := by
  let W:=∀k:Fin n,V (i.succAbove k)
  let ν:=Measure.pi (fun k:Fin n=>μ (i.succAbove k))
  let E: (∀l,V l) → W × V i := fun x=>(fun k=>x (i.succAbove k),x i)
  have mp:MeasurePreserving E (Measure.pi μ) (ν.prod (μ i)) :=
    Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove μ i)
  let A(j:I)(w:W):=c j*∏k:Fin n,f (i.succAbove k) j (w k)
  have ma(j:I):Measurable (A j):=by
    unfold A;apply measurable_const.mul
    exact Finset.univ.measurable_fun_prod fun k _=>(Lp.stronglyMeasurable _).measurable.comp (measurable_pi_apply k)
  have entry (G:∀l,I→Lp ℂ (ENNReal.ofReal p) (μ l)) (eq:∀l,l≠i→G l=f l) :
      eLpNorm (separated μ s c G) (ENNReal.ofReal p) (Measure.pi μ)=
        eLpNorm (tensorSum s A (G i)) (ENNReal.ofReal p) (ν.prod (μ i)) := by
    have e:separated μ s c G = tensorSum s A (G i) ∘ E := by
      funext x;unfold separated tensorSum
      apply Finset.sum_congr rfl;intro j _
      rw [Fin.prod_univ_succAbove (fun l=>G l j (x l)) i]
      simp only [Function.comp_apply,tensorSum,E,A]
      simp_rw [fun k:Fin n=>eq (i.succAbove k) (i.succAbove_ne k)]
      ring
    rw [e]
    exact eLpNorm_comp_measurePreserving (tensor_meas s ma (G i)).aestronglyMeasurable mp
  rw [entry g same,entry f (by simp)]
  rw [show g i=fun j=>T (f i j) from funext at_i]
  exact product_bound hp T hC bound s ma (f i)

theorem all_axes {p:ℝ} (hp:0<p) [Fact (1≤ENNReal.ofReal p)]
    (T:∀l,Lp ℂ (ENNReal.ofReal p) (μ l) →L[ℂ] Lp ℂ (ENNReal.ofReal p) (μ l))
    (C:Fin (n+1)→ℝ) (hC:∀l,0≤C l) (bound:∀l v,‖T l v‖≤C l*‖v‖)
    (s:Finset I) (c:I→ℂ) (f:∀l,I→Lp ℂ (ENNReal.ofReal p) (μ l)) :
    eLpNorm (separated μ s c (fun l j=>T l (f l j))) (ENNReal.ofReal p) (Measure.pi μ) ≤
      (∏l,ENNReal.ofReal (C l))*eLpNorm (separated μ s c f) (ENNReal.ofReal p) (Measure.pi μ) := by
  classical
  let F(u:Finset (Fin (n+1)))(l:Fin (n+1))(j:I):=if l∈u then T l (f l j) else f l j
  have step(u:Finset (Fin (n+1))):
      eLpNorm (separated μ s c (F u)) (ENNReal.ofReal p) (Measure.pi μ) ≤
      (∏l∈u,ENNReal.ofReal (C l))*eLpNorm (separated μ s c f) (ENNReal.ofReal p) (Measure.pi μ) := by
    induction u using Finset.induction_on with
    | empty => simpa [F]
    | insert i u hi ih =>
      have a:=one_axis μ hp i (T i) (hC i) (bound i) s c (F u) (F (insert i u)) (by
        intro l hl;funext j;simp [F,hl]) (by intro j;simp [F,hi])
      rw [Finset.prod_insert hi,mul_assoc]
      exact a.trans (mul_le_mul_of_nonneg_left ih zero_le)
  simpa [F] using step Finset.univ
end PolydiscProduct
