import BrownianHistory
import BrownianMoments
import BrownianContinuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace HallBrownian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {d : ℕ} (B : Fin d → ℝ≥0 → Ω → ℝ)
variable (hB : ∀ i, IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) (hM : ∀ i t, StronglyMeasurable (B i t))

private def jointFiltration (hM : ∀ i t, StronglyMeasurable (B i t)) : Filtration ℝ≥0 mΩ := Filtration.natural (fun t ω i => B i t ω)
  (fun t => (measurable_pi_lambda (fun i => (hM i t).measurable)).stronglyMeasurable)

private theorem coord_adapted (i : Fin d) : StronglyAdapted (jointFiltration B hM) (B i) := by
  let H : ∀ t, StronglyMeasurable (fun (ω : Ω) (j : Fin d) => B j t ω) :=
    fun t => (measurable_pi_lambda (fun j => (hM j t).measurable)).stronglyMeasurable
  intro t
  exact (continuous_apply i).comp_stronglyMeasurable (Filtration.stronglyAdapted_natural H t)

include hB hI in
private theorem coord_square_martingale (i : Fin d) :
    Martingale (fun t ω => (B i t ω)^2 - (t:ℝ)) (jointFiltration B hM) P := by
  let F := jointFiltration B hM
  let X := fun (t : ℝ≥0) ω => (B i t ω)^2 - (t:ℝ)
  have ha := coord_adapted B hM i
  have ad : StronglyAdapted F X := fun t => ((ha t).pow 2).sub stronglyMeasurable_const
  refine ⟨ad,?_⟩
  intro s t hst
  let D := B i t - B i s
  let G := B i s * D
  let D2 := fun ω => D ω^2
  let C := fun _ : Ω => (t:ℝ)-(s:ℝ)
  have hmD : Measurable D := ((hM i t).sub (hM i s)).measurable
  let M := MeasurableSpace.comap D inferInstance
  have ind : Indep M (F s) P := by
    change Indep M (Filtration.natural _ _ s) P
    rw [Filtration.natural_eq_comap,←IndepFun_iff_Indep]
    have full := indep_joint_past hB hI i hst
    exact full.comp measurable_id (show Measurable (fun p : Fin d × Iic s → ℝ =>
      fun (r : Iic s) (j : Fin d) => p (j,r)) by fun_prop)
  have mem (r : ℝ≥0) := ((hB i).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have mD : MemLp D 2 P := (mem t).sub (mem s)
  have iD : Integrable D P := mD.integrable (by norm_num)
  have iG : Integrable G P := (mem s).integrable_mul mD
  have iQ : Integrable D2 P := mD.integrable_sq
  have iX (r : ℝ≥0) : Integrable (X r) P := (mem r).integrable_sq.sub (integrable_const _)
  have old := condExp_of_stronglyMeasurable (F.le s) (ad s) (iX s)
  have e0 := condExp_indep_eq hmD.comap_le (F.le s) (comap_measurable D).stronglyMeasurable ind
  have ED : ∫ ω, D ω ∂P = 0 := by
    rw [show (∫ ω,D ω ∂P) = ∫ ω,(B i t ω - B i s ω) ∂P from rfl,
      integral_sub (mem t |>.integrable (by norm_num)) (mem s |>.integrable (by norm_num)),
      (hB i).toIsPreBrownianReal.integral_eval t,(hB i).toIsPreBrownianReal.integral_eval s,sub_zero]
  rw [ED] at e0
  have eG := condExp_mul_of_stronglyMeasurable_left (ha s) iG iD
  have e2 := condExp_indep_eq hmD.comap_le (F.le s) ((comap_measurable D).stronglyMeasurable.pow 2) ind
  have EQ : ∫ ω,D2 ω ∂P = (t:ℝ)-(s:ℝ) := by
    have hh := brownian_second ((hB i).shift s) (t-s)
    simpa [D2,D,Pi.sub_apply,add_tsub_cancel_of_le hst,NNReal.coe_sub hst] using hh
  change P[D2 | F s] =ᵐ[P] fun _ => ∫ ω,D2 ω ∂P at e2
  rw [EQ] at e2
  have ec := condExp_const (μ:=P) (F.le s) ((t:ℝ)-(s:ℝ))
  have decomp : X t = X s + (G+G) + D2 - C := by
    funext ω;dsimp [X,D,G,D2,C];ring
  change P[X t | F s] =ᵐ[P] X s
  rw [decomp]
  have s1 := condExp_add (m:=F s) iG iG
  have s2 := condExp_add (m:=F s) (iX s) (iG.add iG)
  have s3 := condExp_add (m:=F s) ((iX s).add (iG.add iG)) iQ
  have s4 := condExp_sub (m:=F s) (((iX s).add (iG.add iG)).add iQ) (integrable_const ((t:ℝ)-(s:ℝ)))
  filter_upwards [s1,s2,s3,s4,eG,e2,e0] with ω a b c e g q z
  change P[X s + (G+G) + D2 - C | F s] ω = X s ω
  change P[X s+(G+G)+D2-C | F s] ω=P[X s+(G+G)+D2 | F s] ω-P[C | F s] ω at e
  change P[G | F s] ω=B i s ω*P[D | F s] ω at g
  change P[D | F s] ω=0 at z
  simp only [Pi.add_apply] at a b c
  rw [e,c,b,a,old,g,z,q,show P[C | F s] = C from ec]
  dsimp only [C];ring

include hB hI in
theorem radial_martingale (hd : 0<d) :
    Martingale (radialError B) (jointFiltration B hM) P := by
  classical
  let X := fun (i : Fin d) (t : ℝ≥0) ω => B i t ω ^2 - (t:ℝ)
  have hs (s : Finset (Fin d)) : Martingale (∑ i∈s,X i) (jointFiltration B hM) P := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty];exact martingale_zero ℝ _ _
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (coord_square_martingale B hB hI hM i).add ih
  have hm := (hs Finset.univ).smul ((d:ℝ)⁻¹)
  have e : (d:ℝ)⁻¹ • (∑ i : Fin d,X i)=radialError B := by
    funext t ω
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,X,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,radialError]
    field_simp [show (d:ℝ)≠0 by exact_mod_cast hd.ne']
  exact e ▸ hm

include hB hI hM in
theorem radial_continuous_bound (hd : 0<d) (T u : ℝ≥0) :
    (u:ℝ≥0∞) * P {ω | ∃ t≤T, (u:ℝ)<(radialError B t ω)^2} ≤
      ENNReal.ofReal (2*(T:ℝ)^2/d) := by
  have hc : ∀ᵐ ω ∂P,Continuous (fun t => radialError B t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (hB i).cont)] with ω hw
    exact (continuous_const.mul (continuous_finsetSum _ (fun i _ => (hw i).pow 2))).sub NNReal.continuous_coe
  have h := continuous_maximal (radial_martingale B hB hI hM hd) (radialError_memLp B hB) hc T u
  simpa only [radialError_second hd B hB hI T] using h

end HallBrownian
