import DiskPoisson

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace NormalFace
open PolydiscMoments PoissonAverages

def kernelBound (w:ℂ) := (1+‖w‖)/(1-‖w‖)

theorem bounded_weight {w:ℂ} (hw:‖w‖<1) :
    ∀ᵐ v ∂circle,‖poissonKernel 0 w v‖≤kernelBound w := by
  apply (arc_ae _).mpr
  filter_upwards with t
  let v:=circleMap 0 1 t
  have vn:‖v‖=1 := by simp [v,norm_circleMap_zero]
  have pos:0≤poissonKernel 0 w v:=by
    rw [poissonKernel_def]
    simp only [sub_zero,vn,one_pow]
    exact div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hw.le) (show 0≤1+‖w‖ by positivity)]) (sq_nonneg _)
  rw [Real.norm_of_nonneg pos]
  have upper:=re_herglotzRieszKernel_le (c:=(0:ℂ)) (R:=(1:ℝ)) (z:=v) (w:=w)
    (by simpa [mem_sphere,dist_zero_right] using vn) (by simpa [mem_ball,dist_zero_right] using hw)
  simpa [kernelBound,poissonKernel_eq_re_herglotzRieszKernel,herglotzRieszKernel_def] using upper

theorem weighted_integrable {g:ℂ→ℂ} (hg:Integrable g circle) {w:ℂ} (hw:‖w‖<1) :
    Integrable (fun v=>poissonKernel 0 w v • g v) circle := by
  apply (hg.norm.const_mul (kernelBound w)).mono'
  · exact (show Measurable (poissonKernel 0 w) by unfold poissonKernel;fun_prop).aestronglyMeasurable.smul hg.aestronglyMeasurable
  · filter_upwards [bounded_weight hw] with v hv
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)

theorem disk_integral {g:ℂ→ℂ} (hg:Integrable g circle) {w:ℂ} (hw:‖w‖<1) :
    diskPoisson g w=(2*Real.pi)⁻¹ • ∫ v,poissonKernel 0 w v • g v ∂circle := by
  unfold diskPoisson Real.circleAverage
  rw [intervalIntegral.integral_of_le (by positivity)]
  congr 1
  have eq:=integral_map (arc_chart.aemeasurable)
    (arc_chart.map_eq.symm ▸ (weighted_integrable hg hw).aestronglyMeasurable)
  rw [arc_chart.map_eq] at eq
  exact eq.symm

theorem disk_lipschitz {g h:ℂ→ℂ} (hg:Integrable g circle) (hh:Integrable h circle) {w:ℂ} (hw:‖w‖<1) :
    ‖diskPoisson g w-diskPoisson h w‖≤(2*Real.pi)⁻¹*kernelBound w*(∫⁻ v,‖g v-h v‖ₑ ∂circle).toReal := by
  rw [disk_integral hg hw,disk_integral hh hw,←smul_sub,
    ←integral_sub (weighted_integrable hg hw) (weighted_integrable hh hw),norm_smul,Real.norm_of_nonneg (by positivity)]
  simp_rw [←smul_sub]
  rw [mul_assoc,←integral_norm_eq_lintegral_eNorm (f:=fun v=>g v-h v) (hg.sub hh).aestronglyMeasurable,←integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (weighted_integrable (hg.sub hh) hw).norm ((hg.sub hh).norm.const_mul _) ?_)
  filter_upwards [bounded_weight hw] with v hv
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)

theorem disk_l1_continuity {g:ℂ→ℂ} {p:ℕ→ℂ→ℂ} (hg:Integrable g circle) (hp:∀m,Integrable (p m) circle)
    (lim:Tendsto (fun m=>∫⁻ v,‖p m v-g v‖ₑ ∂circle) atTop (𝓝 0))
    {w:ℂ} (hw:‖w‖<1) : Tendsto (fun m=>diskPoisson (p m) w) atTop (𝓝 (diskPoisson g w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (fun m=>disk_lipschitz (hp m) hg hw)
  have l:=ENNReal.tendsto_toReal (show (0:ℝ≥0∞)≠∞ by simp) |>.comp lim
  simpa only [Function.comp_def,ENNReal.toReal_zero,mul_zero] using l.const_mul ((2*Real.pi)⁻¹*kernelBound w)

end NormalFace
