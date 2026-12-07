import TorusContinuity
import DiskPolarMeans
import SurfaceMoments
import WeightedStieltjes
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal Interval CompactlySupportedContinuousMap
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def diskPolar (s:ℝ × Angle):ℂ:=coordinate (1-s.1) s.2

theorem radial_area_integral {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](g:ℝ→E):
    (∫t,g t ∂radialArea)=∫t in (0:ℝ)..1,(1-t) • g t:=by
  unfold radialArea
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun t:ℝ=>ENNReal.ofReal (1-t)) (by fun_prop)
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)),intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht;dsimp only;rw [ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

theorem real_angle_integral (G:ℂ→ℝ)(r:ℝ):
    (∫t,G ((r:ℂ)*SurfacePower.circle t) ∂SurfacePower.ang)=(2*Real.pi)*(∫u,G (coordinate r u) ∂circleHaar):=by
  let T:=2*Real.pi
  have tp:0<T:=by dsimp [T];positivity
  have raw:=AddCircle.intervalIntegral_preimage T 0 (fun u:Angle=>G (coordinate r u))
  rw [zero_add] at raw
  have f(t:ℝ):coordinate r (t:Angle)=(r:ℂ)*SurfacePower.circle t:=by
    unfold coordinate SurfacePower.circle;rw [PositiveBidisc.real_mode 1];simp
  simp_rw [f] at raw
  rw [intervalIntegral.integral_of_le tp.le] at raw
  change (∫t in Ioc 0 T,G ((r:ℂ)*SurfacePower.circle t))=_
  rw [raw,AddCircle.integral_haarAddCircle]
  change _=T*(T⁻¹*(∫u:Angle,G (coordinate r u) ∂volume))
  rw [←mul_assoc,mul_inv_cancel₀ tp.ne',one_mul]

theorem disk_polar_formula {G:ℂ→ℝ}(cg:Continuous G):
    (∫z,G z ∂PolydiscMoments.disk)=(2*Real.pi)*(∫t,∫v,G (diskPolar (t,v)) ∂circleHaar ∂radialArea):=by
  rw [radial_area_integral]
  change (∫z in ball (0:ℂ) 1,G z)=_
  rw [DiskSobolev.polar_identity G cg]
  simp_rw [real_angle_integral]
  have switch:=intervalIntegral.integral_comp_sub_left (fun r:ℝ=>r*((2*Real.pi)*(∫u,G (coordinate r u) ∂circleHaar))) 1 (a:=0) (b:=1)
  simp only [sub_self,sub_zero] at switch
  rw [←switch]
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro t ht
  change (1-t)*((2*Real.pi)*(∫u,G (coordinate (1-t) u) ∂circleHaar))=(2*Real.pi)*((1-t)*(∫u,G (coordinate (1-t) u) ∂circleHaar));ring

def arcScale:ℝ≥0:=⟨2*Real.pi,by positivity⟩

theorem disk_polar_cont :Continuous diskPolar:=by
  unfold diskPolar coordinate
  exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul ((fourier 1).continuous.comp continuous_snd)

theorem physical_disk_measure :PolydiscMoments.disk=arcScale • (radialArea.prod circleHaar).map diskPolar:=by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  rw [integral_smul_nnreal_measure,integral_map_of_stronglyMeasurable (f:=fun z=>g z) disk_polar_cont.measurable g.continuous.stronglyMeasurable]
  have ic:Integrable (fun u:ℝ × Angle=>g (diskPolar u)) (radialArea.prod circleHaar):=by
    apply Integrable.of_bound ((g.continuous.comp disk_polar_cont).aestronglyMeasurable) ‖g.toBoundedContinuousFunction‖
    exact Eventually.of_forall (fun u=>g.toBoundedContinuousFunction.norm_coe_le_norm (diskPolar u))
  rw [integral_prod _ ic]
  exact disk_polar_formula g.continuous

end CauchyLp
