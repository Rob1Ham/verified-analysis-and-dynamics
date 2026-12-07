import BoundaryNormalization
import BoundaryDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Complex Set MeasureTheory Filter Topology Metric
open scoped ENNReal Interval
namespace SurfacePower
open BidiscNormalization

def χ (z:ℂ) : ℝ := ‖1-z‖^(-(3/2):ℝ)
def value (z:ℂ × ℂ) := χ (z.1*z.2)
def f (p:ℝ) (z:ℂ × ℂ) : ℂ := (1-z.1*z.2)^((-(3/(2*p)):ℝ):ℂ)
def circle (t:ℝ) : ℂ := exp ((t:ℂ)*I)
abbrev ang : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
def torusChart (q:ℝ × ℝ) := (circle q.1,circle q.2)
def torus : Measure (ℂ × ℂ) := (ang.prod ang).map torusChart

theorem measurable_value : Measurable value := by unfold value χ;fun_prop
theorem measurable_f (p:ℝ) : Measurable (f p) := by unfold f;fun_prop

theorem actual_power {p:ℝ} (hp:0<p) (z:ℂ × ℂ) : ‖f p z‖^p=value z := by
  unfold f value χ
  rw [norm_cpow_real,←Real.rpow_mul (norm_nonneg _)]
  congr 1;field_simp

theorem planar : IntegrableOn χ (ball (0:ℂ) 1) := by
  let K := fun z:ℂ=>‖z‖^(-(3/2):ℝ)
  have ik : IntegrableOn K (ball (0:ℂ) 2) := by
    apply integrableOn_ball_of_norm_le_rpow (C:=1) (α:=3/2) (by simp) (by norm_num)
    · refine Eventually.of_forall fun z=>?_
      simp only [K,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul,le_refl]
    · exact (measurable_norm.pow_const (-(3/2):ℝ)).aestronglyMeasurable
  let T := Homeomorph.addLeft (-1:ℂ)
  have mp : MeasurePreserving T volume volume := measurePreserving_add_left volume _
  have incl : ball (0:ℂ) 1 ⊆ T ⁻¹' ball 0 2 := by
    intro z hz
    change dist (-1+z) 0<2
    rw [dist_zero_right]
    have hz' : ‖z‖<1 := by simpa [mem_ball] using hz
    have tri := norm_add_le (-1:ℂ) z
    simp only [norm_neg,norm_one] at tri;linarith
  have h := (mp.integrableOn_comp_preimage T.measurableEmbedding).mpr ik
  apply (h.mono_set incl).congr_fun _ measurableSet_ball
  intro z _
  unfold χ K T
  change ‖-1+z‖^(-(3/2):ℝ)=‖1-z‖^(-(3/2):ℝ)
  rw [show -1+z=z-1 by ring,norm_sub_rev]

theorem rotated (t:ℝ) :
    IntegrableOn (fun z:ℂ=>χ (circle t*z)) (ball (0:ℂ) 1) ∧
    (∫ z in ball (0:ℂ) 1, χ (circle t*z))=∫ z in ball (0:ℂ) 1,χ z := by
  let a := Circle.exp t
  let R := rotation a
  have ident : R ⁻¹' ball (0:ℂ) 1=ball 0 1 := by ext z;simp [mem_ball,dist_eq_norm]
  have i := (R.measurePreserving.integrableOn_comp_preimage R.toHomeomorph.measurableEmbedding).mpr planar
  have eq := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding χ (ball (0:ℂ) 1)
  rw [ident] at i eq
  exact ⟨i,eq⟩

theorem face : Integrable (fun p=>value (chart p)) faceMeasure := by
  have m := (measurable_value.comp chart_continuous.measurable).aestronglyMeasurable (μ:=faceMeasure)
  apply (integrable_prod_iff m).mpr
  refine ⟨Eventually.of_forall (fun t=>(rotated t).1),?_⟩
  have eq (t:ℝ) : (∫ z in ball (0:ℂ) 1, ‖value (chart (t,z))‖)=∫ z in ball (0:ℂ) 1,χ z := by
    change (∫ z in ball (0:ℂ) 1, ‖χ (circle t*z)‖)=_
    have pos (z:ℂ) : 0≤χ z := Real.rpow_nonneg (norm_nonneg _) _
    simp only [Real.norm_eq_abs,abs_of_nonneg (pos _)]
    exact (rotated t).2
  change Integrable (fun t=>∫ z in ball (0:ℂ) 1, ‖value (chart (t,z))‖) ang
  simp_rw [eq];exact integrable_const _

theorem surface_power : Integrable value surface := by
  have sw := continuous_swap.comp chart_continuous
  apply integrable_add_measure.mpr
  constructor
  · exact (integrable_map_measure measurable_value.aestronglyMeasurable chart_continuous.aemeasurable).mpr face
  · apply (integrable_map_measure measurable_value.aestronglyMeasurable sw.aemeasurable).mpr
    convert face using 1
    funext p;unfold value;simp [Function.comp_def,mul_comm]

theorem surface_Lp {p:ℝ} (hp:0<p) : MemLp (f p) (ENNReal.ofReal p) surface := by
  apply (integrable_norm_rpow_iff (measurable_f p).aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp
  simp_rw [ENNReal.toReal_ofReal hp.le,actual_power hp]
  exact surface_power

end SurfacePower
