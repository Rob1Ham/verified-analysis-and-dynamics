import PhysicalCoordinates
import PhysicalPolarArea
import TorusWeight

set_option maxHeartbeats 800000
noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal ComplexConjugate
namespace PolydiscBergman
open CauchyLp PositiveBidisc
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
abbrev Polar := ℝ × Angle
abbrev polarMeasure := radialArea.prod circleHaar

def absolute (z w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1/‖1-z*conj w‖^2)
def chartKernel (x y : Polar) := absolute (diskPolar x) (diskPolar y)

theorem chart_measurable : Measurable (uncurry chartKernel) := by
  have h : Continuous diskPolar := disk_polar_cont
  unfold uncurry chartKernel absolute
  fun_prop

theorem kernel_symmetry (x y : Polar) : chartKernel x y=chartKernel y x := by
  have eq : 1-diskPolar y*conj (diskPolar x)=conj (1-diskPolar x*conj (diskPolar y)) := by
    simp [mul_comm]
  unfold chartKernel absolute
  rw [eq,RCLike.norm_conj]

theorem angle_bound {t s : ℝ} (ht:t∈Ioc 0 1) (hs:s∈Ioc 0 1) (u:Angle) :
    (∫⁻ v,chartKernel (t,u) (s,v) ∂circleHaar)≤2*radialK t s := by
  let a:=(1-t)*(1-s)
  have an:0≤a:=mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2)
  have au:a<1:=(mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (by linarith [hs.1])).trans_lt (by linarith [ht.1])
  let g(v:Angle):=1/‖1-coordinate a (u-v)‖^2
  have ci:Continuous g:=by
    apply continuous_const.div ((continuous_const.sub ((coordinate_cont a).comp (continuous_const.sub continuous_id))).norm.pow 2)
    intro v;apply pow_ne_zero;apply norm_ne_zero_iff.mpr
    intro z
    change 1-coordinate a (u-v)=0 at z
    have q:=coordinate_norm an (u-v)
    rw [←sub_eq_zero.mp z,norm_one] at q
    linarith
  have eq(v:Angle):chartKernel (t,u) (s,v)=ENNReal.ofReal (g v):=by
    unfold chartKernel absolute diskPolar g a
    rw [coordinate_multiply]
  simp_rw [eq]
  rw [←ofReal_integral_eq_lintegral_ofReal (compact_circle_integrable ci)
    (ae_of_all _ (fun v=>show 0≤g v by unfold g;positivity))]
  have mass := same_face_mass ⟨ht.1.le,ht.2⟩ ⟨hs.1.le,hs.2⟩ (add_pos ht.1 hs.1) u
  apply (ENNReal.ofReal_le_ofReal mass).trans_eq
  simp only [radialK,show (2:ℝ)/(t+s)=2*(1/(t+s)) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]

theorem radial_support : ∀ᵐ t∂radialArea,t∈Ioc (0:ℝ) 1 := ae_mono area_le (ae_restrict_mem measurableSet_Ioc)

theorem radial_weight_meas (p q:ℝ) : Measurable (radialW p q) := by
  unfold radialW
  have m : Measurable (fun t:ℝ=>if 0<t then t else 1) :=
    measurable_id.ite measurableSet_Ioi measurable_const
  exact ENNReal.measurable_ofReal.comp (m.pow_const _)

theorem point_row {p q : ℝ} (x:Polar) (ht:x.1∈Ioc 0 1) :
    (∫⁻ y,chartKernel x y*(radialW p q y.1)^q ∂polarMeasure) ≤
      2*(∫⁻ s,radialK x.1 s*(radialW p q s)^q ∂radialArea) := by
  have mk : Measurable (chartKernel x) := by
    have h:=disk_polar_cont.measurable
    unfold chartKernel absolute; fun_prop
  have mr : Measurable (fun s=>(radialW p q s)^q) := (radial_weight_meas p q).pow_const q
  have mkr : Measurable (fun s=>radialK x.1 s*(radialW p q s)^q) :=
    (show Measurable (radialK x.1) by unfold radialK;fun_prop).mul mr
  rw [←lintegral_const_mul 2 mkr]
  rw [lintegral_prod (μ:=radialArea) (ν:=circleHaar) (fun y:Polar=>chartKernel x y*(radialW p q y.1)^q) (mk.mul (mr.comp measurable_fst)).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [radial_support] with s hs
  have ms:= mk.comp (show Measurable (fun v:Angle=>(s,v)) from measurable_const.prodMk measurable_id)
  change Measurable (fun v:Angle=>chartKernel x (s,v)) at ms
  change (∫⁻ v,chartKernel x (s,v)*(radialW p q s)^q ∂circleHaar) ≤ 2*(radialK x.1 s*(radialW p q s)^q)
  rw [lintegral_mul_const _ ms,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (angle_bound ht hs x.2) zero_le

theorem row {p q : ℝ} (pq:p.HolderConjugate q) :
    ∀ᵐ x∂polarMeasure,(∫⁻ y,chartKernel x y*(radialW p q y.1)^q ∂polarMeasure) ≤
      (2*ENNReal.ofReal (p+q))*(radialW p q x.1)^q := by
  have h := (Measure.quasiMeasurePreserving_fst (μ:=radialArea) (ν:=circleHaar)).ae (radial_support.and (area_test pq))
  filter_upwards [h] with x hx
  calc
    _ ≤ 2*(∫⁻ s,radialK x.1 s*(radialW p q s)^q ∂radialArea) := point_row x hx.1
    _ ≤ 2*(ENNReal.ofReal (p+q)*(radialW p q x.1)^q) := mul_le_mul_of_nonneg_left hx.2 zero_le
    _ = _ := (mul_assoc _ _ _).symm

theorem polar_schur_power {p q : ℝ} (pq:p.HolderConjugate q) (f : Polar→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ x,(∫⁻ y,chartKernel x y*f y ∂polarMeasure)^p ∂polarMeasure) ≤
      (2*ENNReal.ofReal (p+q))^p*(∫⁻ y,f y^p ∂polarMeasure) := by
  apply schur_power polarMeasure chartKernel chart_measurable (fun x=>radialW p q x.1) f
    ((radial_weight_meas p q).comp measurable_fst) hf (fun x=>(radialW_pos p q x.1).ne')
    (fun _=>ENNReal.ofReal_ne_top) pq _ (row pq)
  filter_upwards [row pq.symm] with y hy
  simpa only [kernel_symmetry _ y,radialW_symm q p,add_comm q p] using hy

end PolydiscBergman
