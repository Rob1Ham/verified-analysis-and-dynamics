import DiscMoment
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Set MeasureTheory Metric Complex
open scoped Interval ComplexConjugate
namespace BidiscOrthogonality
open BidiscNormalization

def mixed (j k : ℕ) (z : ℂ) : ℂ := z^j*conj (z^k)

theorem phase (j k : ℕ) (t : ℝ) : mixed j k (exp ((t:ℂ)*I))=
    exp ((((j:ℂ)-k)*I)*(t:ℂ)) := by
  unfold mixed
  rw [map_pow,←exp_conj,map_mul,conj_ofReal,conj_I,←exp_nat_mul,←exp_nat_mul,←exp_add]
  congr 1
  ring

theorem arc_zero {j k : ℕ} (h : j≠k) :
    (∫ t in Ioc 0 (2*Real.pi), mixed j k (exp ((t:ℂ)*I)))=0 := by
  have hdiff : (j:ℂ)-(k:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast h)
  simp_rw [phase]
  rw [←intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi),integral_exp_mul_complex (mul_ne_zero hdiff I_ne_zero)]
  have E := exp_int_mul_two_pi_mul_I ((j:ℤ)-(k:ℤ))
  push_cast at E ⊢
  rw [show (((j:ℂ)-k)*I)*(2*Real.pi)=((j:ℂ)-k)*(2*Real.pi*I) by ring,E]
  simp

theorem disc_zero {j k : ℕ} (diff : j≠k) :
    (∫ z in ball (0:ℂ) 1, mixed j k z)=0 := by
  have h : (j:ℝ)-(k:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast diff)
  have h' : (j:ℂ)-(k:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast diff)
  let t := Real.pi/((j:ℝ)-k)
  let a := Circle.exp t
  let R := rotation a
  have ident : R ⁻¹' ball (0:ℂ) 1=ball 0 1 := by
    ext z;change dist (R z) 0<1 ↔ dist z 0<1
    simp [dist_eq_norm]
  have integral_eq := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding (mixed j k) (ball (0:ℂ) 1)
  rw [ident] at integral_eq
  have factor : mixed j k a= -1 := by
    rw [show (a:ℂ)=exp ((t:ℂ)*I) from rfl,phase]
    convert exp_pi_mul_I using 2
    unfold t;push_cast;field_simp [h'] <;> ring
  have rotate (z : ℂ) : mixed j k (R z)= -(mixed j k z) := by
    calc mixed j k (R z)=mixed j k a*mixed j k z := by
           simp only [R,rotation_apply,mixed,mul_pow,map_mul];ring
         _= _ := by rw [factor,neg_one_mul]
  simp_rw [rotate] at integral_eq
  rw [integral_neg] at integral_eq
  linear_combination -(1/2:ℂ)*integral_eq

def mixedPair (j k m n : ℕ) (p : ℂ × ℂ) : ℂ := mixed j m p.1 * mixed k n p.2

theorem face_integrable (j k m n : ℕ) : Integrable (fun p => mixedPair j k m n (chart p)) faceMeasure := by
  have ang : Continuous (fun t:ℝ=>mixed j m (exp ((t:ℂ)*I))) := by unfold mixed;fun_prop
  have rad : Continuous (mixed k n) := by unfold mixed;fun_prop
  exact ((ang.continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=2*Real.pi))).mono_set Ioc_subset_Icc_self).mul_prod
    ((rad.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall)

theorem face_zero {j k m n : ℕ} (h : j≠m ∨ k≠n) :
    (∫ p, mixedPair j k m n (chart p) ∂faceMeasure)=0 := by
  change (∫ p : ℝ × ℂ, mixed j m (exp ((p.1:ℂ)*I))*mixed k n p.2
    ∂(volume.restrict (Ioc 0 (2*Real.pi))).prod (volume.restrict (ball 0 1)))=0
  rw [integral_prod_mul (fun t:ℝ => mixed j m (exp ((t:ℂ)*I))) (mixed k n)]
  rcases h with h|h
  · rw [arc_zero h,zero_mul]
  · rw [disc_zero h,mul_zero]

theorem off_diagonal {j k m n : ℕ} (h : j≠m ∨ k≠n) :
    (∫ z : ℂ × ℂ, (z.1^j*z.2^k)*conj (z.1^m*z.2^n) ∂surface)=0 := by
  have hf : Continuous (mixedPair j k m n) := by unfold mixedPair mixed;fun_prop
  have sw : Continuous (Prod.swap ∘ chart) := continuous_swap.comp chart_continuous
  have flip (p : ℝ × ℂ) : mixedPair j k m n ((Prod.swap ∘ chart) p)=mixedPair k j n m (chart p) := by
    unfold mixedPair;dsimp;ring
  have norm (z : ℂ × ℂ) : (z.1^j*z.2^k)*conj (z.1^m*z.2^n)=mixedPair j k m n z := by
    unfold mixedPair mixed;rw [map_mul];ring
  have a := (integrable_map_measure hf.aestronglyMeasurable chart_continuous.aemeasurable).2 (face_integrable j k m n)
  have b : Integrable (mixedPair j k m n) (faceMeasure.map (Prod.swap ∘ chart)) := by
    apply (integrable_map_measure hf.aestronglyMeasurable sw.aemeasurable).2
    change Integrable (fun p =>mixedPair j k m n ((Prod.swap ∘ chart) p)) faceMeasure
    simp_rw [flip]
    exact face_integrable k j n m
  simp_rw [norm]
  rw [surface,integral_add_measure a b,integral_map chart_continuous.aemeasurable hf.aestronglyMeasurable,
    integral_map sw.aemeasurable hf.aestronglyMeasurable]
  simp only [flip,face_zero h,face_zero (Or.symm h),add_zero]
end BidiscOrthogonality
