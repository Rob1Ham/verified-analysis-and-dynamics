import CircleWeights

noncomputable section
open MeasureTheory Set Filter Topology
namespace PoissonAverages

theorem poisson_angle (r φ θ:ℝ) :
    poissonKernel 0 (circleMap 0 r φ) (circleMap 0 1 θ)=weight r (θ-φ) := by
  simp [poissonKernel_def,weight,denominator,norm_circleMap_zero,norm_circleMap_sub_circleMap_sq]

theorem full_mass {r:ℝ} (hr:r∈Ico 0 1) :
    (∫ t in 0..2*Real.pi,weight r t)=2*Real.pi := by
  have inside : circleMap 0 r 0 ∈ Metric.ball (0:ℂ) 1 := by
    simpa [Metric.mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_nonneg hr.1] using hr.2
  have ave := (diffContOnCl_const (𝕜:=ℂ) (c:=(1:ℂ))).circleAverage_poissonKernel_smul inside
  change (2*Real.pi)⁻¹ • (∫ t in 0..2*Real.pi, poissonKernel 0 (circleMap 0 r 0) (circleMap 0 1 t) • (1:ℂ))=(1:ℂ) at ave
  simp only [poisson_angle,sub_zero,Complex.real_smul,
    mul_one,intervalIntegral.integral_ofReal,←Complex.ofReal_mul] at ave
  have real_eq := congrArg Complex.re ave
  simp only [Complex.ofReal_re,Complex.one_re] at real_eq
  field_simp [Real.pi_ne_zero] at real_eq
  linarith

theorem smooth_weight {r:ℝ} (hr:r∈Ico 0 1) : Continuous (weight r) :=
  continuous_iff_continuousAt.mpr (fun t=>(weight_deriv hr t).continuousAt)

theorem bounded_mass {r δ:ℝ} (hr:r∈Ico 0 1) (hd:δ∈Icc 0 Real.pi) :
    (∫ t in 0..δ,weight r t)≤2*Real.pi := by
  rw [←full_mass hr]
  apply intervalIntegral.integral_mono_interval _ hd.1 (by linarith [hd.2,Real.pi_pos])
    (Filter.Eventually.of_forall (fun t=>weight_nonneg hr t)) ((smooth_weight hr).intervalIntegrable ..)
  rfl

theorem distant_bound {r δ t:ℝ} (hr:r∈Ico (1/2:ℝ) 1)
    (hd:δ∈Ioc 0 Real.pi) (ht:t∈Icc δ Real.pi) :
    weight r t≤(1-r^2)/(1-Real.cos δ) := by
  have r0:0≤r:=by linarith [hr.1]
  have c:Real.cos δ<1 := by simpa using Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hd.1.le,hd.2⟩ hd.1
  have tc : Real.cos t≤Real.cos δ:=Real.antitoneOn_cos ⟨hd.1.le,hd.2⟩ ⟨hd.1.le.trans ht.1,ht.2⟩ ht.1
  unfold weight
  apply div_le_div_of_nonneg_left _ (sub_pos.mpr c)
  · unfold denominator
    nlinarith [sq_nonneg (1-r),mul_nonneg (show 0≤2*r-1 by linarith [hr.1]) (sub_nonneg.mpr tc),mul_nonneg (show 0≤2*r-1 by linarith [hr.1]) (sub_nonneg.mpr c.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2.le) (show 0≤1+r by linarith)]

end PoissonAverages
