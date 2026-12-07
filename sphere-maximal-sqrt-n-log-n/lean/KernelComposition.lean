/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import KernelDensity
import HeatSymmetry
noncomputable section
open Set Metric Filter MeasureTheory Real
open scoped NNReal ENNReal Topology
namespace SphereZonal
open SpherePoisson SphereExtension

private theorem eq_of_all_tests {m : ℕ} {u v : SpaceC m}
    (test : ∀ f : SpaceC m, (∫ z, u z*f z ∂μ (m+1)) = ∫ z, v z*f z ∂μ (m+1)) : u=v := by
  let w := u-v
  have eq := test w
  have ui : Integrable (fun z => u z*w z) (μ (m+1)) := (u.continuous.mul w.continuous).integrable_of_hasCompactSupport (μ:=μ (m+1)) (HasCompactSupport.of_compactSpace _)
  have vi : Integrable (fun z => v z*w z) (μ (m+1)) := (v.continuous.mul w.continuous).integrable_of_hasCompactSupport (μ:=μ (m+1)) (HasCompactSupport.of_compactSpace _)
  have sq (z : Surface m) : (w z)^2 = u z*w z - v z*w z := by
    change (u z-v z)^2 = u z*(u z-v z) - v z*(u z-v z)
    ring
  have null : (∫ z, (w z)^2 ∂μ (m+1)) = 0 := by simp only [sq,integral_sub ui vi,eq,sub_self]
  have ae := (integral_eq_zero_iff_of_nonneg (μ:=μ (m+1)) (fun z => sq_nonneg (w z))
    ((w.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp null
  have all := MeasureTheory.Measure.eq_of_ae_eq ae (w.continuous.pow 2) continuous_const
  ext y
  have h : (u y-v y)^2 = 0 := congrFun all y
  nlinarith [sq_nonneg (u y-v y)]

/-- The pointwise Chapman–Kolmogorov identity for the continuous surface density. -/
theorem density_compose {m : ℕ} (hm : 1≤m) {s t : ℝ≥0} (hs : 0<s) (ht : 0<t)
    (x y : Surface m) :
    density (show 2≤m+1 by omega) ((s+t:ℝ≥0):ℝ) (x,y) =
      ∫ z, density (show 2≤m+1 by omega) (s:ℝ) (x,z) *
        density (show 2≤m+1 by omega) (t:ℝ) (z,y) ∂μ (m+1) := by
  let u := row hm ((s+t:ℝ≥0):ℝ) x
  let v := row hm s x
  have eq : u = heatC hm t v := by
    apply eq_of_all_tests
    intro f
    rw [heatC_symmetric hm t v f]
    change (∫ z, row hm ((s+t:ℝ≥0):ℝ) x z * f z ∂μ (m+1)) =
      ∫ z, row hm (s:ℝ) x z * heatC hm t f z ∂μ (m+1)
    rw [←heatC_density hm (add_pos hs ht),←heatC_density hm hs,heatC_semigroup,add_comm t s]
  have value := congrArg (fun F : SpaceC m => F y) eq
  change _ = heatC hm t v y at value
  rw [heatC_density hm ht] at value
  apply value.trans
  apply integral_congr_ae
  filter_upwards with z
  change density (show 2≤m+1 by omega) (t:ℝ) (y,z) * v z =
    v z * density (show 2≤m+1 by omega) (t:ℝ) (z,y)
  rw [density_symmetric (show 2≤m+1 by omega) (t:=(t:ℝ)) ht y z,mul_comm]

/-- The delta initial value is tested on every continuous boundary datum at a fixed pole. -/
theorem density_delta_initial {m : ℕ} (hm : 1≤m) (x : Surface m) (f : SpaceC m) :
    Tendsto (fun t : ℝ≥0 => ∫ y, row hm (t:ℝ) x y*f y ∂μ (m+1)) (𝓝[>] 0) (𝓝 (f x)) := by
  have c : Continuous (fun t : ℝ≥0 => heatC hm t f x) :=
    (continuous_eval_const x).comp (heatC_strongly_continuous hm f)
  have h : Tendsto (fun t : ℝ≥0 => heatC hm t f x) (𝓝[>] 0) (𝓝 (f x)) := by
    simpa only [heatC_initial] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply h.congr'
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ≥0))] with t ht
    exact heatC_density hm ht x f

end SphereZonal
