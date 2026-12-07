import RadialWeightGain
import Mathlib.MeasureTheory.Integral.CircleAverage
noncomputable section
open Set Real Complex MeasureTheory Topology Filter Metric
open scoped Interval
namespace DiskSobolev
open SurfacePower PolynomialMeans

theorem polar_identity (G:ℂ→ℝ)(cg:Continuous G):
    (∫z in ball (0:ℂ) 1,G z)=∫r in (0:ℝ)..1,r*(∫t,G ((r:ℂ)*circle t) ∂ang):=by
  let J := Ioo (-Real.pi) Real.pi
  let U := Ioo (0:ℝ) 1 ×ˢ J
  let F (z:ℝ × ℝ) := z.1*G ((z.1:ℂ)*circle z.2)
  have FC : Continuous F := by unfold F circle;fun_prop
  have FU : IntegrableOn F U (volume.prod volume) := by
    apply (FC.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc (a:= -Real.pi) (b:=Real.pi)))).mono_set
    exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have slice : (∫ z in ball (0:ℂ) 1,G z)=∫ r in Ioo (0:ℝ) 1,∫ t in J,F (r,t) := by
    rw [←integral_indicator measurableSet_ball,←Complex.integral_comp_polarCoord_symm,_root_.polarCoord_target]
    have conv : (∫ z in Ioi (0:ℝ) ×ˢ J,z.1 • (ball (0:ℂ) 1).indicator G (Complex.polarCoord.symm z))=
        ∫ z in Ioi (0:ℝ) ×ˢ J,U.indicator F z := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro z hz
      have rz : 0<z.1 := hz.1
      have zin : Complex.polarCoord.symm z∈ball (0:ℂ) 1 ↔ z.1<1 := by rw [mem_ball,dist_zero_right,norm_polarCoord_symm,abs_of_pos rz]
      have zu : z∈U ↔ z.1<1 := ⟨fun h=>h.1.2,fun h=>⟨⟨rz,h⟩,hz.2⟩⟩
      change z.1 • (ball (0:ℂ) 1).indicator G (Complex.polarCoord.symm z)=U.indicator F z
      by_cases h:z.1<1
      · rw [indicator_of_mem (zin.mpr h),indicator_of_mem (zu.mpr h)]
        simp [F,Complex.polarCoord_symm_apply,circle,exp_mul_I,real_smul]
      · rw [indicator_of_notMem (fun e=>h (zin.mp e)),indicator_of_notMem (fun e=>h (zu.mp e)),smul_zero]
    rw [conv,setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),inter_eq_right.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl)]
    exact setIntegral_prod F FU
  rw [slice,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  change (∫t in J,r*G ((r:ℂ)*circle t))=r*_
  rw [integral_const_mul]
  congr 1
  exact DiscMeans.full_period _ (fun t=>by simp only [period t])

theorem continuous_radial {P:ℂ→ℂ}(pc:Continuous P){p:ℝ}(pp:0<p):Continuous (radialMean P p):=by
  have same(r:ℝ):radialMean P p r=∫t in (0:ℝ)..(2*Real.pi),‖P ((r:ℂ)*circle t)‖^p:=by
    rw [intervalIntegral.integral_of_le (by positivity :0≤2*Real.pi)];rfl
  simp_rw [funext same]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((pc.comp ((Complex.continuous_ofReal.comp continuous_fst).mul (by unfold circle;fun_prop))).norm).rpow_const (fun _=>Or.inr pp.le)

theorem polynomial_unweight {ι:Type*}[DecidableEq ι](s:Finset ι)(c:ι→ℂ)(k:ι→ℕ)
    {p:ℝ}(hp:1<p):
    (∫z in ball (0:ℂ) 1,‖poly s c k z‖^p)≤(1+p/2)*(∫z in ball (0:ℂ) 1,‖z*poly s c k z‖^p):=by
  let P:=poly s c k
  have pc:Continuous P:=by unfold P poly;fun_prop
  have pp:0<p:=by linarith
  have h:=radial_weight pp (continuous_radial pc pp).continuousOn (fun u hu v hv uv=>polynomial_radial_mono s c k hp hu.1 uv)
  rw [polar_identity _ (pc.norm.rpow_const (fun _=>Or.inr pp.le)),
    polar_identity (fun z:ℂ=>‖z*P z‖^p) ((continuous_id.mul pc).norm.rpow_const (fun _=>Or.inr pp.le))]
  apply h.trans_eq
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr;rw [uIcc_of_le zero_le_one] at hr
  change r*r^p*radialMean P p r=r*(∫t,‖((r:ℂ)*circle t)*P ((r:ℂ)*circle t)‖^p ∂ang)
  have each(t:ℝ):‖((r:ℂ)*circle t)*P ((r:ℂ)*circle t)‖^p=r^p*‖P ((r:ℂ)*circle t)‖^p:=by
    rw [norm_mul,norm_mul,show ‖circle t‖=1 from Complex.norm_exp_ofReal_mul_I t,mul_one,
      Complex.norm_real,Real.norm_of_nonneg hr.1,Real.mul_rpow hr.1 (norm_nonneg _)]
  simp_rw [each,integral_const_mul];unfold radialMean;ring

end DiskSobolev
