/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PrefixMeans
import UnimodalDensity
open Set Real Filter Topology MeasureTheory
noncomputable section
open scoped ENNReal
namespace SphericalLaplace

/-- The Poisson time weight of (8) acting on every nonnegative time profile, written
    first for a measure dominated on initial intervals by its maximal time-average K. -/
theorem time_mean_bound {a l:ℝ} (an:0≤a) (lp:0<l) {μ:Measure ℝ} {K:ℝ≥0∞}
    (massBound:∀r>0,μ (Ioc 0 r)≤K*ENNReal.ofReal r) :
    ∫⁻t in Ioi (0:ℝ), ENNReal.ofReal (density a l t) ∂μ ≤
      K*(1+ENNReal.ofReal ((4+2*sqrt (a*l))/(2*sqrt Real.pi))) := by
  let H:=(4+2*sqrt (a*l))/(2*sqrt Real.pi)
  obtain ⟨m,mp,_,inc,dec⟩:=peak lp a
  let w(t:ℝ):=density a l (max m t)
  have dm:Measurable (density a l):=by unfold density KernelHeight.height;fun_prop
  have wm:Measurable w:=dm.comp (measurable_const.max measurable_id)
  have wp(t:ℝ):0<w t:=positive_density lp (mp.trans_le (le_max_left _ _)) a
  have wd:AntitoneOn w (Ioi 0):=by
    intro x hx y hy xy
    exact dec (show m≤max m x from le_max_left _ _) (show m≤max m y from le_max_left _ _) (max_le_max_left _ xy)
  have upper(t:ℝ)(tp:0<t):density a l t≤w t:=by
    rcases le_total t m with low|high
    · simp only [w,max_eq_left low];exact inc ⟨tp,low⟩ ⟨mp,le_rfl⟩ low
    · simp [w,max_eq_right high]
  have tail:Tendsto w atTop (𝓝 0):=by
    apply tendsto_const_nhds.squeeze' (tendsto_const_nhds (x:=H) |>.div_atTop tendsto_id)
    · exact Eventually.of_forall (fun t=>(wp t).le)
    · filter_upwards [eventually_ge_atTop m] with t tm
      have h:=height_any an lp (mp.trans_le tm)
      change density a l (max m t)≤H/t
      rw [max_eq_right tm]
      apply (le_div_iff₀ (mp.trans_le tm)).2
      simpa [H,mul_comm] using h
  have mass':∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (density a l t)=1:=by
    have one:=all_mass an lp
    have int:=integrable_of_integral_eq_one one
    rw [← ofReal_integral_eq_lintegral_ofReal int,one];norm_num
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact (positive_density lp ht a).le
  have envelope:∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (w t) ≤ 1+ENNReal.ofReal H:=by
    have split:Ioi (0:ℝ)=Ioc 0 m ∪ Ioi m:=by ext t;simp only [mem_Ioi,mem_union,mem_Ioc];constructor <;> intro h <;> grind
    rw [split]
    apply (lintegral_union_le _ _ _).trans
    have first:∫⁻t in Ioc 0 m,ENNReal.ofReal (w t)=ENNReal.ofReal (m*density a l m):=by
      have h:=setLIntegral_congr_fun (μ:=volume) (s:=Ioc 0 m) measurableSet_Ioc (f:=fun t=>ENNReal.ofReal (w t))
        (g:=fun _=>ENNReal.ofReal (density a l m)) (fun t ht=>by simp [w,max_eq_left ht.2])
      rw [h,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.ofReal_mul mp.le,mul_comm]
    have second: ∫⁻t in Ioi m,ENNReal.ofReal (w t)≤1:=by
      rw [setLIntegral_congr_fun (μ:=volume) (s:=Ioi m) measurableSet_Ioi (f:=fun t=>ENNReal.ofReal (w t))
        (g:=fun t=>ENNReal.ofReal (density a l t)) (fun t ht=>by simp [w,max_eq_right (show m<t from ht).le])]
      rw [←mass'];exact lintegral_mono_set (Ioi_subset_Ioi mp.le)
    rw [first,add_comm]
    exact add_le_add second (ENNReal.ofReal_le_ofReal (height_any an lp mp))
  exact (setLIntegral_mono' (μ:=μ) (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun t ht=>ENNReal.ofReal_le_ofReal (upper t ht))).trans
    ((SphereTimeMeans.decreasing_weight massBound wm (fun t _=>(wp t).le) wd tail).trans
      (mul_le_mul_right envelope K))

def maximal_time_average (g:ℝ→ℝ≥0∞):ℝ≥0∞ :=
  ⨆r : {t:ℝ // 0<t},(∫⁻ u in Ioc 0 r.val,g u)/ENNReal.ofReal r.val

theorem profile_bound {a l:ℝ} (an:0≤a) (lp:0<l) {g:ℝ→ℝ≥0∞} (mg:Measurable g) :
    ∫⁻t in Ioi (0:ℝ), g t*ENNReal.ofReal (density a l t) ≤
      maximal_time_average g*(1+ENNReal.ofReal ((4+2*sqrt (a*l))/(2*sqrt Real.pi))) := by
  have dm:Measurable (density a l):=by unfold density KernelHeight.height;fun_prop
  have massBound(r:ℝ)(rp:0<r):(volume.withDensity g) (Ioc 0 r)≤maximal_time_average g*ENNReal.ofReal r:=by
    rw [withDensity_apply g measurableSet_Ioc]
    have h:=le_iSup (fun t:{t:ℝ//0<t}=>(∫⁻u in Ioc 0 t.val,g u)/ENNReal.ofReal t.val) ⟨r,rp⟩
    have c:=mul_le_mul_left h (ENNReal.ofReal r)
    dsimp at c
    rwa [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr rp).ne' ENNReal.ofReal_ne_top] at c
  have out:=time_mean_bound an lp massBound
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume mg dm.ennreal_ofReal measurableSet_Ioi] at out
  exact out

end SphericalLaplace
