import FaceTransfer
import TensorRepresentatives
noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments PolydiscAngular CauchyLp PolydiscProduct
variable {I:Type*}{d:ℕ}
local instance (n:ℕ) : IsFiniteMeasure (remainingDisks n) := by unfold remainingDisks;infer_instance

def faceRaw {n:ℕ}(s:Finset I)(c:I→ℂ)(h:Fin n)(a b:I→J n) (z:Fin n→ℂ) :=
  ∑i∈s,c i*faceData h (a i) (b i) z

def productCoefficient (h:Fin 2)(a b:J 2)(A B:J d):ℂ :=
  faceAmplitude h a b * ∏l,diskAmplitude (A l) (B l)

theorem input_split (s:Finset I)(c:I→ℂ)(h:Fin 2)(a b:I→J 2)(A B:I→J (d+1)):
    inputProduct s c h a b A B ∘ splitCoords=
      faceRaw s c (Fin.castAdd (d+1) h) (fun i=>Fin.append (a i) (A i)) (fun i=>Fin.append (b i) (B i)) := by
  funext z
  unfold Function.comp inputProduct rawProduct faceRaw
  apply Finset.sum_congr rfl
  intro i _
  unfold faceData
  change (c i*_) * (if ‖z (Fin.castAdd (d+1) h)‖=1 then _ else 0)=c i*(if ‖z (Fin.castAdd (d+1) h)‖=1 then _ else 0)
  split_ifs
  · rw [append_mixed];ring
  · simp

theorem output_split (s:Finset I)(c:I→ℂ)(h:Fin 2)(a b:I→J 2)(A B:I→J (d+1)):
    outputProduct s c h a b A B ∘ splitCoords=
      physicalPoly s (fun i=>Fin.append (a i-b i) (A i-B i))
        (fun i=>c i*productCoefficient h (a i) (b i) (A i) (B i)) := by
  funext z
  unfold Function.comp outputProduct rawProduct physicalPoly
  apply Finset.sum_congr rfl
  intro i _
  rw [append_monomial]
  simp only [productCoefficient,Finset.prod_mul_distrib,PolydiscMoments.monomial,Pi.sub_apply]
  ring

theorem input_meas (s:Finset I)(c:I→ℂ)(h:Fin 2)(a b:I→J 2)(A B:I→J (d+1)):
    Measurable (inputProduct s c h a b A B) := by
  unfold inputProduct rawProduct
  apply s.measurable_fun_sum;intro i hi
  apply Measurable.mul _ ((data_meas h _ _).comp measurable_snd)
  apply measurable_const.mul
  exact Finset.univ.measurable_fun_prod (fun l _=>(PolydiscBergman.mixed_cont _ _).measurable.comp ((measurable_pi_apply l).comp measurable_fst))

theorem output_meas (s:Finset I)(c:I→ℂ)(h:Fin 2)(a b:I→J 2)(A B:I→J (d+1)):
    Measurable (outputProduct s c h a b A B) := by
  unfold outputProduct rawProduct PolydiscMoments.monomial
  fun_prop

theorem input_on_other_face (s:Finset I)(c:I→ℂ){h k:Fin 2}(ne:h≠k)(a b:I→J 2)(A B:I→J (d+1)):
    inputProduct s c h a b A B =ᵐ[(remainingDisks (d+1)).prod (face k)] 0 := by
  have good(i:I):∀ᵐ xy∂(remainingDisks (d+1)).prod (face k),faceData h (a i) (b i) xy.2=0 := by
    have hv:(faceData h (a i) (b i))=ᵐ[face k] (fun _=>0):=by simpa only [ite_eq_right ne] using data_faces h k (a i) (b i)
    exact (Measure.quasiMeasurePreserving_snd (μ:=remainingDisks (d+1)) (ν:=face k)).ae_eq_comp hv
  filter_upwards [s.eventually_all.mpr (fun i _=>good i)] with xy hxy
  unfold inputProduct rawProduct
  apply Finset.sum_eq_zero
  intro i hi
  dsimp only
  rw [hxy i hi,mul_zero]

theorem measure_face_input {p:ℝ}(hp:0<p)(s:Finset I)(c:I→ℂ)(h:Fin 2)(a b:I→J 2)(A B:I→J (d+1)):
    eLpNorm (inputProduct s c h a b A B) (ENNReal.ofReal p) (productMeasure d)=
    eLpNorm (inputProduct s c h a b A B) (ENNReal.ofReal p) ((remainingDisks (d+1)).prod (face h)) := by
  let F:=inputProduct s c h a b A B
  let μ(k:Fin 2):=(remainingDisks (d+1)).prod (face k)
  have pw (ν:Measure (M d)):eLpNorm F (ENNReal.ofReal p) ν ^p=∫⁻xy,‖F xy‖ₑ^p ∂ν:=exponent_power (input_meas s c h a b A B) hp
  have van(k:Fin 2)(ne:h≠k):(∫⁻xy,‖F xy‖ₑ^p ∂μ k)=0 := by
    apply (lintegral_eq_zero_iff ((input_meas s c h a b A B).eNorm.pow_const p)).mpr
    filter_upwards [input_on_other_face s c ne a b A B] with xy hx
    change F xy=0 at hx
    change ‖F xy‖ₑ^p=0
    rw [hx];simp [hp]
  apply (ENNReal.rpow_left_injective hp.ne')
  change eLpNorm F _ _ ^p=eLpNorm F _ _ ^p
  rw [pw,pw,productMeasure,pair_measure,lintegral_add_measure]
  change (∫⁻xy,‖F xy‖ₑ^p ∂μ 0)+(∫⁻xy,‖F xy‖ₑ^p ∂μ 1)=∫⁻xy,‖F xy‖ₑ^p ∂μ h
  fin_cases h
  · rw [van 1 (by decide),add_zero];rfl
  · rw [van 0 (by decide),zero_add];rfl

end PolydiscSurface
