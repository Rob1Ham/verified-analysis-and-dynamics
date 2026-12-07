import FiniteSigns
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Basic
noncomputable section
open MeasureTheory Set Finset
namespace HallSigns
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
def observations (X : ℕ → Ω → Bool) : (n : ℕ) → Ω → History n
  | 0 => fun _ i => Fin.elim0 i
  | n+1 => fun ω => Fin.cons (X n ω) (observations X n ω)

theorem observed_comparison (X : ℕ → Ω → Bool) (hX : ∀ n,Measurable (X n))
    (N : ℕ) (e : ℝ) (E : Finset (History N))
    (bias : ∀ n<N,∀ w : History n,
      |P.real {ω | observations X n ω=w ∧ X n ω=true} -
        P.real {ω | observations X n ω=w}/2| ≤ e*P.real {ω | observations X n ω=w}) :
    P.real {ω | observations X N ω∈E}≤E.card/(2:ℝ)^N+N*e := by
  classical
  let A (n : ℕ) (w : History n) : Set Ω := {ω | observations X n ω=w}
  have meas (n : ℕ) (w : History n) : MeasurableSet (A n w) := by
    have h (n : ℕ) : Measurable (observations X n) := by
      induction n with
      | zero => exact measurable_const
      | succ n ih =>
        apply Measurable.of_eval
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa [observations] using hX n
        · simpa [observations,Function.comp_def] using (measurable_pi_apply i).comp ih
    exact (measurableSet_singleton w).preimage (h n)
  have cons (n : ℕ) (i : Bool) (w : History n) :
      A (n+1) (Fin.cons i w)={ω | observations X n ω=w ∧ X n ω=i} := by
    ext ω;simp only [A,observations,mem_setOf_eq,Fin.cons_inj];tauto
  have split (n : ℕ) (w : History n) :
      P.real (A (n+1) (Fin.cons false w))+P.real (A (n+1) (Fin.cons true w))=P.real (A n w) := by
    have h : Disjoint (A (n+1) (Fin.cons false w)) (A (n+1) (Fin.cons true w)) := by
      rw [cons,cons];exact Set.disjoint_left.mpr (fun ω a b => by simp_all)
    rw [←measureReal_union h (meas _ _),cons,cons]
    congr 1;ext ω;cases e : X n ω <;> simp [A,e]
  have mass := fair_comparison (fun n w => P.real (A n w)) N e
    (by intro w;rw [show A 0 w=Set.univ from Set.eq_univ_of_forall (fun ω => Subsingleton.elim _ _),probReal_univ])
    (by intros;exact measureReal_nonneg)
    (fun n _ => split n)
    (by intro n hn w;rw [cons];exact bias n hn w) E
  have sets : {ω | observations X N ω∈E}=⋃ w∈E,A N w := by ext ω;simp [A]
  rw [sets,measureReal_biUnion_finset]
  · exact mass
  · intro i _ j _ ne;exact Set.disjoint_left.mpr (fun ω hi hj => ne (hi.symm.trans hj))
  · exact fun w _ => meas _ _

end HallSigns
