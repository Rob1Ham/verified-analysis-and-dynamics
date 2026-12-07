import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace HallBrownian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
variable (hB : ∀ i, IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P)

include hB hI

/-- Independence of the coordinate Brownian motions gives a single
joint Gaussian process indexed by coordinate and time. -/
theorem joint_gaussian : IsGaussianProcess (fun (p : Fin d × ℝ≥0) => B p.1 p.2) P where
  hasGaussianLaw I := by
    classical
    let J := I.image Prod.snd
    let W := fun (i : Fin d) ω => J.restrict (fun t => B i t ω)
    have hi : iIndepFun W P := hI.comp (fun _ x => J.restrict x) (by intro i;fun_prop)
    have hg : HasGaussianLaw (fun ω i => W i ω) P :=
      iIndepFun.hasGaussianLaw (fun i => (hB i).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw J) hi
    let L : (Fin d → J → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun := fun x p => x p.val.1 ⟨p.val.2,Finset.mem_image_of_mem _ p.property⟩
        map_add' := by intros;rfl
        map_smul' := by intros;rfl }
    exact hg.map L

/-- In a level-by-level reveal, other coordinates may have been examined
at times later than s. The new increment is still independent of this
entire enlarged history, provided its own coordinate was read only up to s. -/
theorem indep_revealed_history {J : Type*} (i : Fin d) (j : J → Fin d) (u : J → ℝ≥0)
    {s t : ℝ≥0} (hst : s≤t) (earlier : ∀ k, j k=i → u k≤s) :
    IndepFun (B i t-B i s) (fun ω k => B (j k) (u k) ω) P := by
  classical
  let D := fun (_ : Unit) => B i t-B i s
  let V := fun k => B (j k) (u k)
  have hg : IsGaussianProcess (Sum.elim D V) P := by
    apply (joint_gaussian hB hI).of_isGaussianProcess
    rintro (⟨⟩|k)
    · refine ⟨{(i,t),(i,s)},?_,?_⟩
      · exact {toFun := fun x => x ⟨(i,t),by simp⟩ - x ⟨(i,s),by simp⟩
               map_add' := by intros;simp;abel
               map_smul' := by intros;simp;ring}
      · intro ω;rfl
    · refine ⟨{(j k,u k)},?_,?_⟩
      · exact {toFun := fun x => x ⟨(j k,u k),by simp⟩
               map_add' := by intros;rfl
               map_smul' := by intros;rfl}
      · intro ω;rfl
  have mem (i : Fin d) (t : ℝ≥0) := ((hB i).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have indep : IndepFun (fun ω r => D r ω) (fun ω k => V k ω) P := by
    apply hg.indepFun_of_covariance_eq_zero
    · intro _;exact (mem i t).aemeasurable.sub (mem i s).aemeasurable
    · intro k;exact (mem (j k) (u k)).aemeasurable
    intro _ k
    change cov[B i t-B i s,B (j k) (u k);P]=0
    rw [covariance_sub_left (mem i t) (mem i s) (mem _ _)]
    by_cases e : j k=i
    · have hu := earlier k e
      rw [e,(hB i).toIsPreBrownianReal.covariance_eval,(hB i).toIsPreBrownianReal.covariance_eval,
        min_eq_right (hu.trans hst),min_eq_right hu,sub_self]
    · have z (r : ℝ≥0) : cov[B i r,B (j k) (u k); P]=0 :=
        ((hI.indepFun (Ne.symm e)).comp (measurable_pi_apply r) (measurable_pi_apply (u k))).covariance_eq_zero
          (mem i r) (mem _ _)
      rw [z,z,sub_zero]
  exact indep.comp (measurable_pi_apply ()) measurable_id

/-- An increment in any coordinate is independent of the complete
past of every coordinate, including its own. -/
theorem indep_joint_past (i : Fin d) {s t : ℝ≥0} (hst : s≤t) :
    IndepFun (B i t - B i s) (fun ω (p : Fin d × Iic s) => B p.1 p.2.val ω) P :=
  indep_revealed_history hB hI i (fun p : Fin d × Iic s => p.1)
    (fun p => p.2.val) hst (fun p _ => p.2.property)

end HallBrownian
