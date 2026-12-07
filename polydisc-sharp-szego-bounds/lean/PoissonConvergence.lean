import PoissonMass

noncomputable section
open MeasureTheory Set Filter Topology
namespace PoissonAverages

theorem subinterval {g:ℝ→ℝ} {a b:ℝ} (hg:IntervalIntegrable g volume 0 Real.pi)
    (ha:0≤a) (hab:a≤b) (hb:b≤Real.pi) : IntervalIntegrable g volume a b := by
  apply hg.mono_set
  rw [uIcc_of_le hab,uIcc_of_le Real.pi_pos.le]
  exact Icc_subset_Icc ha hb

theorem local_estimate {g:ℝ→ℝ} {r δ e:ℝ} (hr:r∈Ico 0 1) (hd:δ∈Icc 0 Real.pi)
    (he:0≤e) (hg:IntervalIntegrable g volume 0 Real.pi)
    (havg:∀s∈Icc 0 δ,(∫ x in 0..s,g x)≤e*s) :
    (∫ t in 0..δ,weight r t*g t)≤e*(2*Real.pi) := by
  have gi:=subinterval hg le_rfl hd.1 hd.2
  have cond:∀s∈Icc 0 δ,(∫ x in 0..s,g x-e)≤0 := by
    intro s hs
    rw [intervalIntegral.integral_sub (subinterval hg le_rfl hs.1 (hs.2.trans hd.2)) intervalIntegrable_const]
    simpa [mul_comm] using sub_nonpos.mpr (havg s hs)
  have le:=weighted_local hr hd (gi.sub intervalIntegrable_const) cond
  simp_rw [mul_sub] at le
  rw [intervalIntegral.integral_sub (gi.continuousOn_mul (smooth_weight hr).continuousOn)
    (((smooth_weight hr).intervalIntegrable ..).mul_const e),intervalIntegral.integral_mul_const] at le
  calc _ ≤ (∫ t in 0..δ,weight r t)*e := by linarith
       _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right (bounded_mass hr hd) he

theorem angular_limit {g:ℝ→ℝ} (hg:IntervalIntegrable g volume 0 Real.pi)
    (gn:∀t∈Icc 0 Real.pi,0≤g t)
    (havg:∀e>0,∃δ∈Ioc 0 Real.pi,∀s∈Icc 0 δ,(∫ x in 0..s,g x)≤e*s) :
    Tendsto (fun r=>∫ t in 0..Real.pi,weight r t*g t) (𝓝[<] 1) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have ppos : 0<4*Real.pi := by positivity
  obtain ⟨δ,hd,hdavg⟩:=havg (ε/(4*Real.pi)) (div_pos ep ppos)
  have near:=subinterval hg le_rfl hd.1.le hd.2
  have far:=subinterval hg hd.1.le hd.2 le_rfl
  let m:=∫ t in δ..Real.pi,g t
  have c:Real.cos δ<1 := by simpa using Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hd.1.le,hd.2⟩ hd.1
  have decay:Tendsto (fun r:ℝ=>(1-r^2)/(1-Real.cos δ)*m) (𝓝[<] 1) (𝓝 0) := by
    have co:Continuous (fun r:ℝ=>(1-r^2)/(1-Real.cos δ)*m) := by fun_prop
    simpa using co.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1))
  filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ)<1 by norm_num),decay.eventually_lt_const (half_pos ep)] with r hr small
  have r0:r∈Ico (0:ℝ) 1:=⟨by linarith [hr.1],hr.2⟩
  have pos:0≤∫ t in 0..Real.pi,weight r t*g t :=
    intervalIntegral.integral_nonneg Real.pi_pos.le (fun t ht=>mul_nonneg (weight_nonneg r0 t) (gn t ht))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg pos,←intervalIntegral.integral_add_adjacent_intervals
    (near.continuousOn_mul (smooth_weight r0).continuousOn) (far.continuousOn_mul (smooth_weight r0).continuousOn)]
  have ne:=local_estimate r0 ⟨hd.1.le,hd.2⟩ (div_pos ep ppos).le hg hdavg
  have fa:(∫ t in δ..Real.pi,weight r t*g t)≤(1-r^2)/(1-Real.cos δ)*m := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hd.2 (far.continuousOn_mul (smooth_weight r0).continuousOn) (far.const_mul _)
    intro t ht
    exact mul_le_mul_of_nonneg_right (distant_bound ⟨hr.1.le,hr.2⟩ hd ht) (gn t ⟨hd.1.le.trans ht.1,ht.2⟩)
  have eq:ε/(4*Real.pi)*(2*Real.pi)=ε/2 := by field_simp;ring
  linarith
end PoissonAverages
