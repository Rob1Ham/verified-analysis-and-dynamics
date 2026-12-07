import BrownianBall
import HessianExpectation
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace HallBrownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

theorem norm_moments (hd : 0<d) (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hI : iIndepFun (fun i ω t => B i t ω) P) (t : ℝ≥0) :
    Integrable (fun ω => ‖ballPath B t ω‖^2) P ∧ Integrable (fun ω => ‖ballPath B t ω‖^4) P ∧
    (∫ ω,‖ballPath B t ω‖^2 ∂P)=(t:ℝ) ∧ (∫ ω,‖ballPath B t ω‖^4 ∂P)=(1+2/(d:ℝ))*(t:ℝ)^2 := by
  let Q := fun ω => ‖ballPath B t ω‖^2
  let D := radialError B t
  have point (ω : Ω) : Q ω=D ω+(t:ℝ) := by linarith [norm_ballPath B t ω]
  have mem : MemLp D 2 P := radialError_memLp B hB t
  have qm : MemLp Q 2 P := (memLp_congr_ae (ae_of_all P (fun ω => point ω))).2 (mem.add (memLp_const (t:ℝ)))
  have iQ := qm.integrable (by norm_num)
  have iD := mem.integrable (by norm_num)
  have eQ : (∫ ω,Q ω ∂P)=t := by
    have eq : Q=fun ω => (d:ℝ)⁻¹*∑ j,(B j t ω)^2 := by
      funext ω;have := point ω;simpa [D,radialError] using this
    rw [eq,integral_const_mul,integral_finsetSum _ (fun j _ =>
      ((hB j).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable_sq)]
    simp [brownian_second (hB _) t,show (d:ℝ)≠0 by exact_mod_cast hd.ne']
  have eD : (∫ ω,D ω ∂P)=0 := by
    have eq : D=fun ω => Q ω-(t:ℝ) := by funext ω;linarith [point ω]
    rw [eq,integral_sub iQ (integrable_const _),eQ,integral_const];simp
  have four (ω : Ω) : ‖ballPath B t ω‖^4=(Q ω)^2 := by dsimp [Q];ring
  refine ⟨iQ,qm.integrable_sq.congr (ae_of_all P fun ω => (four ω).symm),eQ,?_⟩
  calc _ = ∫ ω,D ω^2+(2*(t:ℝ))*D ω+(t:ℝ)^2 ∂P := by
           apply integral_congr_ae
           exact ae_of_all P fun ω => by dsimp only;rw [four,point];ring
       _ = _ := by
           have a : Integrable (fun ω => D ω^2+(2*(t:ℝ))*D ω) P := mem.integrable_sq.add (iD.const_mul _)
           rw [integral_add a (integrable_const ((t:ℝ)^2)),
             integral_add mem.integrable_sq (iD.const_mul _),integral_const_mul,eD,
             show (∫ ω,D ω^2 ∂P)=2*(t:ℝ)^2/d from radialError_second hd B hB hI t,integral_const]
           simp;ring

/-- If the remainder is bounded by an arbitrarily small quadratic near zero
and a fixed quadratic everywhere, its expected value on a Brownian increment
is bounded by an arbitrarily small multiple of t plus O(t²), uniformly over
any Taylor centers sharing the same two bounds. -/
theorem gaussian_remainder (hd : 0<d) (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) (t : ℝ≥0) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (meas : AEStronglyMeasurable (fun ω => R (ballPath B t ω)) P)
    {δ ε C : ℝ} (dp : 0<δ) (e0 : 0≤ε) (c0 : 0≤C)
    (near : ∀ y,‖y‖≤δ → |R y|≤ε*‖y‖^2) (all : ∀ y,|R y|≤C*‖y‖^2) :
    |∫ ω,R (ballPath B t ω) ∂P| ≤ ε*(t:ℝ)+(C/δ^2)*(1+2/(d:ℝ))*(t:ℝ)^2 := by
  obtain ⟨i2,i4,e2,e4⟩ := norm_moments hd B hB hI t
  have point (y : EuclideanSpace ℝ (Fin d)) : |R y|≤ε*‖y‖^2+(C/δ^2)*‖y‖^4 := by
    rcases le_or_gt ‖y‖ δ with h|h
    · exact (near y h).trans (le_add_of_nonneg_right (by positivity))
    · apply (all y).trans
      have comp : C*‖y‖^2≤(C/δ^2)*‖y‖^4 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos dp)]
        calc _ ≤ C*‖y‖^2*‖y‖^2 := by gcongr
             _ = _ := by ring
      exact comp.trans (le_add_of_nonneg_left (by positivity))
  have ii : Integrable (fun ω => R (ballPath B t ω)) P :=
    (i2.const_mul C).mono' meas (ae_of_all P (fun ω => by simpa only [Real.norm_eq_abs] using all (ballPath B t ω)))
  calc _ ≤ ∫ ω,|R (ballPath B t ω)| ∂P := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => R (ballPath B t ω))
       _ ≤ ∫ ω,ε*‖ballPath B t ω‖^2+(C/δ^2)*‖ballPath B t ω‖^4 ∂P :=
         integral_mono_ae ii.abs ((i2.const_mul _).add (i4.const_mul _)) (ae_of_all P fun ω => point _)
       _ = _ := by rw [integral_add (i2.const_mul _) (i4.const_mul _),integral_const_mul,integral_const_mul,e2,e4];ring

end HallBrownian
