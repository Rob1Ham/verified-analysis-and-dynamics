import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal
namespace HallBrownian

private theorem real_gaussian_integral (m : ℝ) {v : ℝ≥0} (hv : v≠0) (S : Set ℝ) :
    (gaussianReal m v).real S=∫ x in S,gaussianPDFReal m v x := by
  rw [measureReal_def,gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg m v))]

/-- Translating a real Gaussian by r changes the probability of any event
by at most the mass of a length-r interval at the peak density. -/
theorem gaussian_translation {m r : ℝ} {v : ℝ≥0} (hv : 0<v) (hr : 0≤r) {S : Set ℝ}
    (hs : MeasurableSet S) :
    |(gaussianReal m v).real S-(gaussianReal (m+r) v).real S|≤r*(Real.sqrt (2*π*v))⁻¹ := by
  let f := gaussianPDFReal m v
  let g := gaussianPDFReal (m+r) v
  let b := m+r/2
  let C := (Real.sqrt (2*π*v))⁻¹
  have hf := integrable_gaussianPDFReal m v
  have hg := integrable_gaussianPDFReal (m+r) v
  have hC : 0≤C := by dsimp [C];positivity
  have hV : 0<(v:ℝ) := by exact_mod_cast hv
  have left {x : ℝ} (h : x≤b) : g x≤f x := by
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [b] at h;nlinarith [mul_nonneg hr (show 0≤m+r/2-x by linarith)]
  have right {x : ℝ} (h : b≤x) : f x≤g x := by
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [b] at h;nlinarith [mul_nonneg hr (show 0≤x-(m+r/2) by linarith)]
  have peak (x) : f x≤C := by
    calc f x ≤ C*1 := by
           apply mul_le_mul_of_nonneg_left _ hC
           exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
         _ = _ := mul_one _
  have short : (gaussianReal m v).real (Ioc (b-r) b)≤r*C := by
    rw [real_gaussian_integral _ hv.ne']
    have h := setIntegral_mono_on (s:=Ioc (b-r) b) hf.integrableOn
      (g:=fun _ : ℝ => C) (integrableOn_const (by simp)) measurableSet_Ioc (fun x _ => peak x)
    apply h.trans
    rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,max_eq_left (by linarith)]
    ring_nf
    rfl
  have tail : (gaussianReal (m+r) v).real (Iic b)=(gaussianReal m v).real (Iic (b-r)) := by
    rw [←gaussianReal_map_add_const (μ:=m) (v:=v) r,map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1;ext x
    change x+r≤b ↔ x≤b-r
    constructor <;> intro h <;> linarith
  have mass : (gaussianReal m v).real (Iic b) =
      (gaussianReal m v).real (Iic (b-r))+(gaussianReal m v).real (Ioc (b-r) b) := by
    rw [←measureReal_union (by exact Set.disjoint_left.mpr (fun x a e => (not_lt_of_ge a) e.1))
      measurableSet_Ioc]
    congr 1;ext x
    simp only [mem_Iic,mem_union,mem_Ioc]
    constructor
    · intro h;by_cases a : x≤b-r
      · exact Or.inl a
      · exact Or.inr ⟨lt_of_not_ge a,h⟩
    · rintro (e|e)
      · linarith
      · exact e.2
  have one_side (A : Set ℝ) (hA : MeasurableSet A) :
      (gaussianReal m v).real A-(gaussianReal (m+r) v).real A≤r*C := by
    calc
      _ = ∫ x, A.indicator (fun y => f y-g y) x := by
        rw [integral_indicator hA, integral_sub hf.integrableOn hg.integrableOn,
          real_gaussian_integral _ hv.ne', real_gaussian_integral _ hv.ne']
      _ ≤ ∫ x, (Iic b).indicator (fun y => f y-g y) x := by
        apply integral_mono ((hf.sub hg).indicator hA) ((hf.sub hg).indicator measurableSet_Iic)
        intro x
        by_cases hA' : x∈A <;> by_cases hx : x∈Iic b <;>
          simp [hA',hx]
        · exact right (le_of_not_ge hx)
        · exact left hx
      _ = (gaussianReal m v).real (Iic b) - (gaussianReal (m+r) v).real (Iic b) := by
        rw [integral_indicator measurableSet_Iic,integral_sub hf.integrableOn hg.integrableOn,
          real_gaussian_integral _ hv.ne',real_gaussian_integral _ hv.ne']
      _ ≤ _ := by rw [mass,tail];linarith [short]
  change |(gaussianReal m v).real S-(gaussianReal (m+r) v).real S|≤r*C
  apply abs_le.mpr
  constructor
  · have a := measureReal_add_measureReal_compl (μ:=gaussianReal m v) hs
    have b' := measureReal_add_measureReal_compl (μ:=gaussianReal (m+r) v) hs
    simp only [probReal_univ] at a b'
    linarith [one_side Sᶜ hs.compl]
  · exact one_side S hs

end HallBrownian
