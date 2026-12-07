import PolynomialMeans
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Complex Set MeasureTheory Filter Topology Metric
open scoped ENNReal Interval
namespace DiscMeans
open SurfacePower PolynomialMeans

theorem full_period (G:ℝ→ℝ) (h:Function.Periodic G (2*Real.pi)) :
    (∫ t in Ioo (-Real.pi) Real.pi,G t)=∫ t,G t ∂ang := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi)]
  change _=∫ t in Ioc 0 (2*Real.pi),G t
  rw [←intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)]
  simpa only [zero_add,show -Real.pi+2*Real.pi=Real.pi by ring] using h.intervalIntegral_add_eq (-Real.pi) 0

theorem disc_bound (G:ℂ→ℝ) (cg:Continuous G) (K:ℝ)
    (cut:∀ r∈Ioo (0:ℝ) 1,(∫ t,G ((r:ℂ)*circle t) ∂ang)≤K) :
    (∫ z in ball (0:ℂ) 1,G z)≤K/2 := by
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
  have fint := FU
  rw [IntegrableOn,←Measure.prod_restrict] at fint
  have right : IntegrableOn (fun r:ℝ=>r*K) (Ioo 0 1) := ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have compare : (∫ r in Ioo (0:ℝ) 1,∫ t in J,F (r,t)) ≤ ∫ r in Ioo (0:ℝ) 1,r*K := by
    apply setIntegral_mono_on fint.integral_prod_left right measurableSet_Ioo
    intro r hr
    unfold F;change (∫ t in J,r*G ((r:ℂ)*circle t))≤r*K
    rw [integral_const_mul,show (∫ t in J,G ((r:ℂ)*circle t))=∫ t,G ((r:ℂ)*circle t) ∂ang from full_period _ (fun t=>by simp only [period t])]
    exact mul_le_mul_of_nonneg_left (cut r hr) hr.1.le
  rw [slice]
  calc
    _ ≤ _ := compare
    _ = K/2 := by rw [integral_mul_const,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_id];ring

theorem polynomial {ι:Type*} [DecidableEq ι] {p:ℝ} (hp:1<p) (s:Finset ι) (c:ι→ℂ) (k:ι→ℕ) :
    (∫ z in ball (0:ℂ) 1, ‖poly s c k z‖^p)≤(∫ t,‖poly s c k (circle t)‖^p ∂ang)/2 := by
  apply disc_bound
  · apply Continuous.rpow_const
    · unfold poly;fun_prop
    · intro z;right;linarith
  · intro r hr;apply circle_contraction hp
    simpa [Real.norm_eq_abs,abs_of_pos hr.1] using hr.2.le

end DiscMeans
