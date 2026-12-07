import FaceApprox
import RationalLimits

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace NormalFace
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection HardySeries HardyDilation

def point {n:ℕ} (h:Fin n) (r:ℝ) (z:V n) : V n := fun i=>if i=h then (r:ℂ)*z i else z i
def outward {n:ℕ} (h:Fin n) (z:V n) : V n:=fun i=>if i=h then z i else 0
def regular {n:ℕ} (h:Fin n) (z:V n) : Prop := ∀i,if i=h then ‖z i‖=1 else ‖z i‖<1

theorem points_inside {n:ℕ} {h:Fin n} {r:ℝ} (hr:r∈Ioo 0 1) {z:V n} (hz:regular h z) :
    ∀i,‖point h r z i‖<1 := by
  intro i
  have zi:=hz i
  by_cases e:i=h
  · simp [point,e] at *
    simpa [norm_mul,zi,Real.norm_of_nonneg hr.1.le,abs_of_nonneg hr.1.le] using hr.2
  · simpa [point,e] using zi

theorem ae_regular {n:ℕ} (h:Fin n) : ∀ᵐ z ∂face h,regular h z := by
  exact ae_all_iff.mpr (face_support h)

theorem point_insert {n:ℕ} (h:Fin (n+1)) (a:Fin n→ℂ) (v:ℂ) (r:ℝ) :
    point h r (insert h a v)=insert h a ((r:ℂ)*v) := by
  funext i
  exact h.succAboveCases (α:=fun i=>point h r (insert h a v) i=insert h a ((r:ℂ)*v) i)
    (by simp [point,insert]) (fun j=>by simp [point,insert,Fin.succAbove_ne]) i

theorem extension_measurable {n:ℕ} (f:L2 n) : Measurable (extension f) := by
  unfold extension
  apply Measurable.tsum
  intro j
  exact ((multi_diff j).const_mul _).continuous.measurable

theorem point_ct {n:ℕ} (h:Fin n) (r:ℝ) : Continuous (point h r) := by
  apply continuous_pi
  intro i
  by_cases eq:i=h <;> simp [point,eq] <;> fun_prop

theorem face_limit {n:ℕ} (h:Fin (n+1)) (f:L2 (n+1)) :
    ∀ᵐ z ∂face h,Tendsto (fun r:ℝ=>extension f (point h r z)) (𝓝[<] 1)
      (𝓝 (((hardy (n+1)).starProjection f) z)) := by
  let g: L2 (n+1):=(hardy (n+1)).starProjection f
  have hg:g∈hardy (n+1):=((hardy (n+1)).orthogonalProjectionOnto f).property
  have hn:0<n+1:=Nat.zero_lt_succ n
  have equals {z:V (n+1)} (hz:∀i,‖z i‖<1) : extension g z=extension f z := by
    rw [integral_extension hn _ hz,integral_extension hn _ hz]
    exact (evaluates_projection hn hz f).symm
  let L (z:V (n+1)):=Tendsto (fun q:ℚ=>extension f (point h q z)) (𝓝[<] 1) (𝓝 (g z))
  have ml:MeasurableSet {z|L z}:=measurableSet_tendsto_fun
    (fun (q:ℚ)=>(extension_measurable f).comp (point_ct h q).measurable) (Lp.stronglyMeasurable g).measurable
  have mc:=chart_coordinates h
  have rational:∀ᵐ z ∂face h,L z := by
    rw [←mc.map_eq,ae_map_iff mc.aemeasurable ml]
    apply (Measure.ae_prod_iff_ae_ae (p:=fun p=>L (insert h p.1 p.2)) (ml.preimage mc.measurable)).mpr
    filter_upwards [slice_eval h hg,face_L1 h g,transverse_inside n] with a hs hi ha
    have arcNorm:∀ᵐ v ∂circle,‖v‖=1 := (arc_ae (fun v:ℂ=>‖v‖=1)).mpr (Eventually.of_forall (fun t=>(norm_circleMap_zero 1 t).trans abs_one))
    filter_upwards [disk_boundary hi,arcNorm] with v hv vn
    have full:Tendsto (fun r:ℝ=>extension f (point h r (insert h a v))) (𝓝[<] 1) (𝓝 (g (insert h a v))) :=by
      apply hv.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
      have w:‖(r:ℂ)*v‖<1:=by simp [norm_mul,vn,Real.norm_of_nonneg hr.1.le,hr.2]
      rw [point_insert,←equals (insert_inside h ha w),hs _ w]
    exact full.comp rational_inward
  filter_upwards [ae_regular h,rational] with z hz hzrat
  apply real_inward_of_rational _ hzrat
  apply (extension_holomorphic hn f).continuousOn.comp _ (fun r hr=>points_inside hr hz)
  apply Continuous.continuousOn
  apply continuous_pi
  intro i
  by_cases e:i=h <;> simp [point,e] <;> fun_prop

theorem eq_normal {n:ℕ} (h:Fin n) (z:V n) (e:ℝ) :
    point h (1-e) z=z-(e:ℂ) • outward h z := by
  ext i
  by_cases eq:i=h <;> simp [point,outward,eq,sub_mul]

theorem inward_kernel {n:ℕ} (h:Fin (n+1)) (f:L2 (n+1)) :
    ∀ᵐ z ∂face h,Tendsto (fun e:ℝ=>∫ v,kernel (z-(e:ℂ) • outward h z) v*f v ∂surface (n+1))
      (𝓝[>] 0) (𝓝 (((hardy (n+1)).starProjection f) z)) := by
  have inv:Tendsto (fun e:ℝ=>1-e) (𝓝[>] 0) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ct:Continuous (fun e:ℝ=>1-e):=by fun_prop
    refine ⟨by simpa using ct.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with e (he:0<e)
    change 1-e<1
    linarith
  filter_upwards [face_limit h f,ae_regular h] with z hz reg
  apply (hz.comp inv).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with e he
  have rr:1-e∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr he.2,sub_lt_self _ he.1⟩
  change extension f (point h (1-e) z)=_
  rw [integral_extension (Nat.zero_lt_succ n) _ (points_inside rr reg),eq_normal]

end NormalFace
