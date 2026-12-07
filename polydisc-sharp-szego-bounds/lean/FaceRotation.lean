import PhysicalFaceMeasure
import RatioBound
import SurfaceMoments
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
noncomputable section
open Set MeasureTheory Filter Complex Function Metric
open scoped ENNReal ComplexConjugate
namespace PolydiscSurface
open CauchyLp PositiveBidisc PolydiscMoments

local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def rotate (t:Angle)(z:ℂ):ℂ:=fourier 1 t*z

theorem rotate_disk (t:Angle) : MeasurePreserving (rotate t) disk disk := by
  let R:=rotation (AddCircle.toCircle t)
  have e : rotate t=R := by funext z;simp [R,rotate,rotation_apply,fourier_apply]
  have pre:R ⁻¹' ball (0:ℂ) 1=ball 0 1 := by ext z;simp [mem_ball_zero_iff]
  have h:=R.measurePreserving.restrict_preimage (s:=ball (0:ℂ) 1) measurableSet_ball
  rw [pre] at h
  rw [e];exact h

theorem rotate_circle (t:Angle) : MeasurePreserving (rotate t) circle circle := by
  have m : Measurable (rotate t) := by unfold rotate;fun_prop
  have cm:Measurable (coordinate 1):=(coordinate_cont 1).measurable
  have a:=measurePreserving_add_left circleHaar t
  have eq:rotate t ∘ coordinate 1=coordinate 1 ∘ (t+·) := by
    funext v;simp [rotate,coordinate,fourier_apply,AddCircle.toCircle_add,Function.comp_def]
  refine ⟨m,?_⟩
  rw [physical_circle_measure,Measure.map_smul _ m.aemeasurable,Measure.map_map m cm,eq,←Measure.map_map cm a.measurable,a.map_eq]

def torusRotate {n:ℕ}(t:PolydiscAngular.AngularTorus (Fin n))(z:Fin n→ℂ) := fun i=>rotate (t i) (z i)

theorem rotate_face {n:ℕ} (h:Fin n) (t:PolydiscAngular.AngularTorus (Fin n)) :
    MeasurePreserving (torusRotate t) (face h) (face h) := by
  apply measurePreserving_pi (axis h) (axis h)
  intro i;unfold axis;split_ifs
  · exact rotate_circle (t i)
  · exact rotate_disk (t i)

theorem orbit_monomial {n:ℕ} (j:Fin n→ℕ) (t:PolydiscAngular.AngularTorus (Fin n)) (z:Fin n→ℂ) :
    monomial j (torusRotate t z)=monomial j z * PolydiscAngular.monomial (fun i=>(j i:ℤ)) t := by
  simp only [monomial,torusRotate,rotate,mul_pow,Finset.prod_mul_distrib,PolydiscAngular.monomial,
    ContinuousMap.coe_mk,PolydiscAngular.character_power,mul_one]
  ring

def physicalPoly {n:ℕ} {I:Type*} (s:Finset I) (k:I→Fin n→ℕ) (c:I→ℂ) (z:Fin n→ℂ):ℂ :=
  ∑ i ∈ s,c i*monomial (k i) z

theorem orbit_poly {n:ℕ} {I:Type*} (s:Finset I) (k:I→Fin n→ℕ) (c:I→ℂ) (z:Fin n→ℂ) (t:PolydiscAngular.AngularTorus (Fin n)) :
    physicalPoly s k c (torusRotate t z)=
      PolydiscAngular.polynomial s (fun i j=>(k i j:ℤ)) (fun i=>c i*monomial (k i) z) t := by
  simp [physicalPoly,orbit_monomial,PolydiscAngular.polynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,mul_assoc]

end PolydiscSurface
