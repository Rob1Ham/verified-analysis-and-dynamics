import SurfaceSumEstimate
noncomputable section
open Set MeasureTheory Filter Complex Function Topology
open scoped ENNReal NNReal ComplexConjugate
namespace PolydiscSurface
open PolydiscMoments CauchyLp PositiveBidisc PolydiscAngular
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {I:Type*}

def circlePoint (t:Angle):Fin 1→ℂ:=fun _=>coordinate 1 t

theorem only_face : surface 1=face (0:Fin 1) := by simp [surface]

theorem circle_chart : MeasurePreserving circlePoint (arcScale • circleHaar) (surface 1) := by
  have eval:axis (0:Fin 1)=fun _=>circle:=by funext k;simp [axis,Subsingleton.elim k 0]
  have hc:MeasurePreserving (coordinate 1) (arcScale • circleHaar) circle:=by
    refine ⟨(coordinate_cont 1).measurable,?_⟩
    rw [physical_circle_measure,Measure.map_smul _ (coordinate_cont 1).measurable.aemeasurable]
  rw [only_face,face,eval]
  exact (measurePreserving_funUnique circle (Fin 1)).symm.comp hc

theorem one_monomial (a:J 1)(t:Angle):PolydiscMoments.monomial a (circlePoint t)=fourier (a 0:ℤ) t := by
  simp only [PolydiscMoments.monomial,Fintype.prod_unique,circlePoint,coordinate,Complex.ofReal_one,one_mul,character_power,mul_one]
  rfl

theorem one_mixed (a b:J 1)(t:Angle):mixed a b (circlePoint t)=fourier ((a 0:ℤ)-(b 0:ℤ)) t := by
  rw [mixed,one_monomial,one_monomial,←fourier_neg,←fourier_add,sub_eq_add_neg]

theorem one_amplitude (a b:J 1):faceAmplitude (0:Fin 1) a b=if b 0≤a 0 then 1 else 0 := by
  have eq: b≤a ↔ b 0≤a 0 := ⟨fun h=>h 0,fun h l=>by simpa [Subsingleton.elim l 0] using h⟩
  unfold faceAmplitude
  by_cases h:b 0≤a 0
  · rw [ite_eq_left (eq.mpr h),ite_eq_left h,coefficient_formula]
    simp only [productWeight,degree,Fintype.prod_unique,Fintype.sum_unique,Fin.default_eq_zero]
    rw [←Complex.ofReal_one]
    apply congrArg Complex.ofReal
    apply (div_eq_iff (by positivity)).mpr
    ring
  · rw [ite_eq_right (fun k=>h (eq.mp k)),ite_eq_right h]

theorem one_raw_chart (s:Finset I)(c:I→ℂ)(a b:I→J 1):
    rawMixed s c a b ∘ circlePoint = circlePoly s (fun i=>(a i 0:ℤ)-(b i 0:ℤ)) c := by
  funext t
  simp [Function.comp_def,rawMixed,one_mixed,circlePoly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

theorem one_output_chart (s:Finset I)(c:I→ℂ)(a b:I→J 1):
    sumProjected s c a b ∘ circlePoint = circlePoly s (fun i=>(a i 0:ℤ)-(b i 0:ℤ))
      (fun i=>if 0≤(a i 0:ℤ)-(b i 0:ℤ) then c i else 0) := by
  funext t
  simp only [sumProjected,Fintype.sum_unique,Fin.default_eq_zero,Function.comp_apply,projectedPoly,physicalPoly,
    circlePoly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl;intro i _
  rw [one_amplitude,one_monomial]
  by_cases sel:b i 0≤a i 0
  · have h0:0≤(a i 0:ℤ)-(b i 0:ℤ):=by exact_mod_cast (sub_nonneg.mpr (Nat.cast_le.mpr sel):0≤(a i 0:ℤ)-(b i 0:ℤ))
    simp [sel,h0,Nat.cast_sub sel]
  · have no:¬0≤(a i 0:ℤ)-(b i 0:ℤ):=by omega
    simp [sel,no]

theorem one_polynomial_bound {p:ℝ}(hp:1<p)(s:Finset I)(c:I→ℂ)(a b:I→J 1):
    eLpNorm (sumProjected s c a b) (ENNReal.ofReal p) (surface 1) ≤
      ENNReal.ofReal (32*exponentLoss p)*eLpNorm (rawMixed s c a b) (ENNReal.ofReal p) (surface 1) := by
  let F:=rawMixed s c a b
  let G:=sumProjected s c a b
  let P:=ENNReal.ofReal p
  have ms:Measurable G:=by simpa only [G,sumProjected,Fintype.sum_unique,Fin.default_eq_zero,projectedPoly] using physical_poly_meas s (fun i=>a i-b i) (fun i=>c i*faceAmplitude (0:Fin 1) (a i) (b i))
  have mf:Measurable F:=raw_mixed_meas _ _ _ _
  rw [←eLpNorm_comp_measurePreserving (p:=P) ms.aestronglyMeasurable circle_chart,
    ←eLpNorm_comp_measurePreserving (p:=P) mf.aestronglyMeasurable circle_chart]
  change eLpNorm (sumProjected s c a b ∘ circlePoint) _ _≤_*eLpNorm (rawMixed s c a b ∘ circlePoint) _ _
  rw [one_output_chart,one_raw_chart]
  have hh:=half_circle hp s (fun i=>(a i 0:ℤ)-(b i 0:ℤ)) c
  have scale (g:C(Angle,ℂ)):eLpNorm g P (arcScale • circleHaar)=(arcScale^P.toReal⁻¹:ℝ≥0) • eLpNorm g P circleHaar:=by
    have pos:0<arcScale:=by change 0<(2*Real.pi:ℝ);positivity
    exact eLpNorm_smul_measure_of_ne_zero' pos.ne' g P circleHaar
  rw [scale,scale]
  exact (smul_le_smul_of_nonneg_left hh (show (0:ℝ≥0)≤arcScale^P.toReal⁻¹ from zero_le)).trans_eq (mul_smul_comm _ _ _).symm

end PolydiscSurface
