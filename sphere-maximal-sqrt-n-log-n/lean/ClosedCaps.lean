/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import MeasuredEstimates

noncomputable section
open Set MeasureTheory Metric Real Filter Topology
open SphericalCapBounds CapCoordinates ConeSurface
namespace ClosedCaps

def closed {n:ℕ} (x:sphere (0:E n) 1) (t:ℝ) := {y : sphere (0:E n) 1 | ‖(y:E n)-(x:E n)‖≤t}
abbrev sigma (n:ℕ) : Measure (sphere (0:E n) 1) := (volume:Measure (E n)).toSphere
theorem subset {n:ℕ} (x:sphere (0:E n) 1) (t:ℝ) : cap x t⊆closed x t:=by
  intro y hy
  change ‖(y:E n)-(x:E n)‖<t at hy
  exact hy.le

theorem area_continuous (n:ℕ) : Continuous (sphericalCapMeasure n) := by
  have prim:Continuous (fun u:ℝ=>∫v in (0:ℝ)..u,(Real.sin v)^(n-2)):=
    intervalIntegral.continuous_primitive (fun a b=>(Real.continuous_sin.pow _).intervalIntegrable a b) 0
  exact continuous_const.mul (prim.comp (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const 2))))

theorem below_diameter {n:ℕ} (hn:2≤n) (x:sphere (0:E n) 1) {t:ℝ} (t0:0≤t) (t2:t<2) :
    (sigma n).real (closed x t)=sphericalCapMeasure n t := by
  have lim: Tendsto (sphericalCapMeasure n) (𝓝[>] t) (𝓝 (sphericalCapMeasure n t)):=(area_continuous n).continuousAt.continuousWithinAt.tendsto
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [Ioo_mem_nhdsGT t2] with u hi
    rw [←MeasuredEstimates.chordal_cap hn x (t0.trans hi.1.le) hi.2.le]
    exact measureReal_mono (fun y (hy:y∈closed x t)=>lt_of_le_of_lt hy hi.1)
  · rw [←MeasuredEstimates.chordal_cap hn x t0 t2.le];exact measureReal_mono (subset x t)

theorem singleton_zero {n:ℕ} (hn:2≤n) (x:sphere (0:E n) 1) : sigma n {x}=0 := by
  have zero:closed x 0={x}:=by ext y;simp [closed,Subtype.ext_iff,sub_eq_zero]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [←zero,below_diameter hn x (by norm_num) (by norm_num)]
  simp [sphericalCapMeasure]

theorem sphere_edge {n:ℕ} (hn:2≤n) (x:sphere (0:E n) 1) (t:ℝ) (t0:0≤t) (t2:t≤2) :
    closed x t =ᵐ[sigma n] cap x t := by
  have ms:MeasurableSet (cap x t):=(isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  apply ae_eq_set.mpr
  refine ⟨?_,by simp [Set.sdiff_eq_empty.mpr (subset x t)]⟩
  rcases t2.eq_or_lt with eq|lt
  · subst t
    let a:sphere (0:E n) 1:=⟨-(x:E n),by simpa [Metric.mem_sphere,dist_zero_right] using unit_norm x⟩
    apply measure_mono_null _ (singleton_zero hn a)
    intro y hy
    have dist:‖(y:E n)-(x:E n)‖=2:=le_antisymm hy.1 (le_of_not_gt hy.2)
    have minus:=norm_sub_sq_real (y:E n) (x:E n)
    have plus:=norm_add_sq_real (y:E n) (x:E n)
    rw [dist,unit_norm,unit_norm] at minus
    rw [unit_norm,unit_norm] at plus
    have neg:(y:E n)+(x:E n)=0:=norm_eq_zero.mp (by nlinarith [norm_nonneg ((y:E n)+(x:E n))])
    apply Subtype.ext
    exact eq_neg_of_add_eq_zero_left neg
  · apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [measureReal_sdiff (subset x t) ms,below_diameter hn x t0 lt]
    change sphericalCapMeasure n t-(volume:Measure (E n)).toSphere.real (cap x t)=0
    rw [MeasuredEstimates.chordal_cap hn x t0 t2,sub_self]

theorem formula {n:ℕ} (hn:2≤n) (x:sphere (0:E n) 1) {t:ℝ} (t0:0≤t) (t2:t≤2) :
    (sigma n).real (closed x t)=sphericalCapMeasure n t := by
  rw [Measure.real,measure_congr (sphere_edge hn x t t0 t2)]
  exact MeasuredEstimates.chordal_cap hn x t0 t2

theorem threshold {n:ℕ} (hn:2≤n) (x:sphere (0:E n) 1) {t:ℝ}
    (lo:Real.sqrt (2*(1-1/(n:ℝ)))≤t) (hi:t≤2) :
    (sigma n).real (closed x t)=(sigma n).real (cap x t) := by
  rw [Measure.real,Measure.real,measure_congr (sphere_edge hn x t ((Real.sqrt_nonneg _).trans lo) hi)]

end ClosedCaps
