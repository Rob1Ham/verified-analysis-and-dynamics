/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import ConeSurface
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open Set MeasureTheory Metric Real
open scoped Pointwise InnerProductSpace ENNReal
namespace CapCoordinates
set_option maxHeartbeats 1000000
open ConeSurface

abbrev E (n:ℕ) := EuclideanSpace ℝ (Fin n)

def pole (n:ℕ) : sphere (0:E (n+1)) 1 :=
  ⟨EuclideanSpace.single 0 1,by simp [mem_sphere,dist_zero_right,EuclideanSpace.single]⟩

def sector {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x:E) (c:ℝ) :=
  {z:E | 0<‖z‖ ∧ ‖z‖<1 ∧ c*‖z‖ < ⟪z,x⟫_ℝ}

theorem sector_open {n:ℕ} (x:E n) (c:ℝ) : IsOpen (sector x c) := by
  change IsOpen ({z : E n | (0:ℝ)<‖z‖} ∩ ({z : E n | ‖z‖<1} ∩ {z : E n | c*‖z‖<⟪z,x⟫_ℝ}))
  exact (isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_norm).inter
    ((isOpen_lt continuous_norm (continuous_const (y:=(1:ℝ)))).inter
      (isOpen_lt ((continuous_const (y:=c)).mul continuous_norm) (continuous_id.inner (continuous_const (y:=x)))))

theorem rotate {n:ℕ} (x y:sphere (0:E n) 1) (c:ℝ) :
    volume (sector (x:E n) c) = volume (sector (y:E n) c) := by
  let R : E n ≃ₗᵢ[ℝ] E n := Submodule.reflection (ℝ ∙ ((x:E n)-(y:E n)))ᗮ
  have rot : R x=y := Submodule.reflection_sub ((unit_norm x).trans (unit_norm y).symm)
  have pre : R ⁻¹' (sector (y:E n) c)=sector (x:E n) c := by
    ext z
    change (0<‖R z‖ ∧ ‖R z‖<1 ∧ _<⟪R z,(y:E n)⟫_ℝ) ↔ _
    rw [←rot,R.inner_map_map,R.norm_map];rfl
  rw [←pre]
  exact R.measurePreserving.measure_preimage (s:=sector (y:E n) c) (sector_open (y:E n) c).measurableSet.nullMeasurableSet

def split (n:ℕ) : E (n+1) ≃ᵐ ℝ × E n :=
  ((MeasurableEquiv.toLp 2 (Fin (n+1)→ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1) => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n→ℝ)))

theorem split_measure (n:ℕ) : MeasurePreserving (split n) := by
  apply ((MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin n))).comp
  exact (volume_preserving_piFinSuccAbove (fun _:Fin (n+1) => ℝ) 0).comp (PiLp.volume_preserving_ofLp (Fin (n+1)))

theorem split_norm {n:ℕ} (z:E (n+1)) :
    ‖z‖^2=((split n z).1)^2+‖(split n z).2‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  rfl

theorem split_inner {n:ℕ} (z:E (n+1)) : ⟪z,(pole n:E (n+1))⟫_ℝ=(split n z).1 := by
  change ⟪z,EuclideanSpace.single 0 (1:ℝ)⟫_ℝ=z 0
  simp [EuclideanSpace.inner_single_right]

def planar (c s r:ℝ) := 0<s^2+r^2 ∧ s^2+r^2<1 ∧ c*Real.sqrt (s^2+r^2)<s

theorem slice_volume {n:ℕ} (x:sphere (0:E (n+1)) 1) {t:ℝ} (tp:0<t) :
    (volume : Measure (E (n+1))).toSphere (cap x t) = (n+1) *
      (volume : Measure (ℝ × E n)) {p | planar (1-t^2/2) p.1 ‖p.2‖} := by
  rw [cap_volume tp,finrank_euclideanSpace,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  apply congrArg (fun k:ℝ≥0∞ ↦ ((n:ℝ≥0∞)+1)*k)
  rw [show {z:E (n+1) | _}=sector (x:E (n+1)) (1-t^2/2) from rfl,rotate x (pole n)]
  let S : Set (ℝ × E n) := {p | planar (1-t^2/2) p.1 ‖p.2‖}
  have meas : MeasurableSet S := by
    let L : ℝ × E n → ℝ := fun p ↦ p.1^2+‖p.2‖^2
    have c : Continuous L := by fun_prop
    change MeasurableSet ({p : ℝ × E n | (0:ℝ)<L p} ∩ ({p : ℝ × E n | L p<1} ∩
      {p : ℝ × E n | (1-t^2/2)*Real.sqrt (L p)<p.1}))
    exact ((isOpen_lt (continuous_const (y:=(0:ℝ))) c).inter ((isOpen_lt c (continuous_const (y:=(1:ℝ)))).inter
      (isOpen_lt ((continuous_const (y:=1-t^2/2)).mul c.sqrt) continuous_fst))).measurableSet
  have pre : (split n) ⁻¹' S=sector (pole n:E (n+1)) (1-t^2/2) := by
    ext z
    change (0<_ ∧ _<1 ∧ _<_) ↔ 0<‖z‖ ∧ ‖z‖<1 ∧ _<_
    rw [←split_norm,Real.sqrt_sq (norm_nonneg _),split_inner]
    constructor <;> rintro ⟨pos,b,angle⟩ <;> refine ⟨?_,?_,angle⟩ <;> nlinarith [norm_nonneg z]
  rw [←pre]
  exact (split_measure n).measure_preimage meas.nullMeasurableSet

end CapCoordinates
