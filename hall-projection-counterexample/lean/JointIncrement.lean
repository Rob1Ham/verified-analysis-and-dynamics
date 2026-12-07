import BrownianHistory
import BrownianBall
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace HallBrownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
variable (hB : ∀ i,IsBrownianReal (B i) P) (hI : iIndepFun (fun i ω t => B i t ω) P)

include hB hI

/-- A whole future vector increment is independent of the trajectories in
every coordinate through time s. Independence of the coordinates of the
increment individually would not suffice for the stopped-path argument. -/
theorem vector_increment_past {s t : ℝ≥0} (hst : s≤t) :
    IndepFun (fun ω (i : Fin d) => B i t ω-B i s ω)
      (fun ω (p : Fin d × Iic s) => B p.1 p.2.val ω) P := by
  classical
  let D := fun (i : Fin d) => B i t-B i s
  let V := fun (k : Fin d × Iic s) => B k.1 k.2.val
  have hg : IsGaussianProcess (Sum.elim D V) P := by
    apply (joint_gaussian hB hI).of_isGaussianProcess
    rintro (i|k)
    · refine ⟨{(i,t),(i,s)},?_,?_⟩
      · exact {toFun := fun x => x ⟨(i,t),by simp⟩ - x ⟨(i,s),by simp⟩
               map_add' := by intros;simp;abel
               map_smul' := by intros;simp;ring}
      · intro ω;rfl
    · refine ⟨{(k.1,k.2.val)},?_,?_⟩
      · exact {toFun := fun x => x ⟨(k.1,k.2.val),by simp⟩
               map_add' := by intros;rfl
               map_smul' := by intros;rfl}
      · intro ω;rfl
  have mem (i : Fin d) (r : ℝ≥0) := ((hB i).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  apply hg.indepFun_of_covariance_eq_zero
  · intro i;exact (mem i t).aemeasurable.sub (mem i s).aemeasurable
  · intro k;exact (mem k.1 k.2.val).aemeasurable
  · intro i k
    have ind := (indep_joint_past hB hI i hst).comp measurable_id (measurable_pi_apply k)
    exact ind.covariance_eq_zero ((mem i t).sub (mem i s)) (mem k.1 k.2.val)

/-- A fresh independent vector increment has precisely the same product
Gaussian distribution as the vector started at zero and run for t−s. -/
theorem vector_increment_law {s t : ℝ≥0} (hst : s≤t) :
    HasLaw (fun ω (i : Fin d) => B i t ω-B i s ω) (Measure.pi (fun _ => gaussianReal 0 (t-s))) P ∧
    HasLaw (fun ω (i : Fin d) => B i (t-s) ω) (Measure.pi (fun _ => gaussianReal 0 (t-s))) P := by
  have dist : nndist (t:ℝ) (s:ℝ)=t-s := by
    ext;rw [coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤(t:ℝ) from hst)),NNReal.coe_sub hst]
  constructor
  · have ind := hI.comp (fun _ (p : ℝ≥0 → ℝ) => p t-p s) (by intro i;fun_prop)
    apply ind.hasLaw_pi
    intro i
    change HasLaw (B i t-B i s) (gaussianReal 0 (t-s)) P
    rw [←dist]
    exact (hB i).toIsPreBrownianReal.hasLaw_sub t s
  · have ind := hI.comp (fun _ (p : ℝ≥0 → ℝ) => p (t-s)) (by intro i;fun_prop)
    exact ind.hasLaw_pi (fun i => (hB i).toIsPreBrownianReal.hasLaw_eval _)

end HallBrownian
