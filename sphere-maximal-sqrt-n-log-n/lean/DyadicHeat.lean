/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import WindowSums
import DyadicExhaustion
import HopfPositive
import HeatMeans
noncomputable section
open Set Real MeasureTheory Metric SphereExtension DiffusionMaximal DiffusionSampling
open scoped NNReal Topology ENNReal
namespace SphericalHarmonics.FiniteHeatData
variable {m:ℕ} {ι:Type}

theorem partialSum_heat (hm:1≤m) (d:ℝ≥0) (B:Data m) (j:ℕ) :
    partialSum (heatC hm d).toLinearMap (observedC 0 B) j =
      ∑ i∈Finset.range j, observedC ((i:ℝ≥0)*d) B := by
  induction j with
  | zero => simp [partialSum]
  | succ j ih =>
    rw [partialSum,ih,map_sum,Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    change observedC 0 B + (∑ i∈Finset.range j,heatC hm d (observedC ((i:ℝ≥0)*d) B)) = _
    simp_rw [heatC_observed_orbit]
    exact add_comm _ _

/-- A discrete j-step mean for the actual heat operator acting on the
averaged datum is exactly the original continuous mean at time j*d. -/
theorem sampled_mean (hm:1≤m) (A:FiniteHeatData m ι) (d:ℝ≥0) (j:ℕ) (x:Surface m) :
    partialSum (heatC hm d).toLinearMap (observedC 0 ⟨ι,A.window d⟩) j x / j =
      A.timeMean ((j:ℝ)*(d:ℝ)) x := by
  rw [partialSum_heat]
  simpa only [ContinuousMap.sum_apply,observedC_apply,NNReal.coe_mul,NNReal.coe_natCast] using A.summed_windows (d:ℝ) j x

theorem finite_grid_weak (hm:1≤m) (A:FiniteHeatData m ι) (initial:∀x:Surface m,0≤A.temperature 0 x)
    {level:ℝ} (hp:0<level) (k N:ℕ) :
    level*(SpherePoisson.μ (m+1)).real (gridLevel A.timeMean level k N)≤
      ∫ x:Surface m,A.temperature 0 x ∂SpherePoisson.μ (m+1) := by
  let d : ℝ≥0 := ⟨step k,(step_pos k).le⟩
  let b : Data m := ⟨ι,A.window d⟩
  let g := observedC 0 b
  let T := (heatC hm d).toLinearMap
  have he : {x | ∃ j:ℕ,0<j ∧ j≤N ∧ level < partialSum T g j x / j}=gridLevel A.timeMean level k N := by
    ext x
    simp only [gridLevel,mem_ofPred_eq,T,g,b,sampled_mean]
    rfl
  have h := discrete_weak (SpherePoisson.μ (m+1)) T (fun _ _ h x => heatC_monotone hm d h x)
    (heatC_mass hm d) (heatC_constant hm d) g (A.window_nonnegative (step_pos k) initial) hp N
  rw [he] at h
  exact h.trans_eq (A.window_mass hm (step_pos k))

/-- Strict weak (1,1), constant one, for the actual heat averages at every
positive real time, on every nonnegative finite harmonic datum. -/
theorem heat_allTimes_weak (hm:1≤m) (A:FiniteHeatData m ι) (initial:∀x:Surface m,0≤A.temperature 0 x)
    {level:ℝ} (hp:0<level) :
    level*(SpherePoisson.μ (m+1)).real {x | ∃r:ℝ,0<r ∧ level<A.timeMean r x}≤
      ∫ x:Surface m,A.temperature 0 x ∂SpherePoisson.μ (m+1) := by
  let μ := SpherePoisson.μ (m+1)
  let mass := ∫ x:Surface m,A.temperature 0 x ∂μ
  have bounds (k N:ℕ) : μ (gridLevel A.timeMean level k N)≤ENNReal.ofReal (mass/level) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (gridLevel A.timeMean level k N))]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact A.finite_grid_weak hm initial hp k N
  have all := allTimes_measure_le μ A.timeMean level (ENNReal.ofReal (mass/level))
    (fun x _ hp => A.continuousAt_timeMean x hp) bounds
  have bound := ENNReal.toReal_mono (by simp) all
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg initial) hp.le)] at bound
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hp).mp bound)

/-- The same strict level in the ENNReal supremum notation used in the
Poisson-to-heat comparison. -/
theorem heatMaximal_weak (hm:1≤m) (A:FiniteHeatData m ι) (initial:∀x:Surface m,0≤A.temperature 0 x)
    {level:ℝ} (hp:0<level) :
    level*(SpherePoisson.μ (m+1)).real {x | ENNReal.ofReal level < A.heatMaximal x}≤
      ∫ x:Surface m,A.temperature 0 x ∂SpherePoisson.μ (m+1) := by
  have eq : {x | ENNReal.ofReal level < A.heatMaximal x}=
      {x | ∃r:ℝ,0<r ∧ level<A.timeMean r x} := by
    ext x
    have eqr (r:ℝ) (hr:0<r) : |∫ t in Ioc (0:ℝ) r,A.temperature t x| /r=A.timeMean r x := by
      rw [timeMean,←intervalIntegral.integral_of_le hr.le]
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hr.le (fun t ht => A.nonnegative initial ht.1 x))]
    simp only [heatMaximal,mem_ofPred_eq,lt_iSup_iff,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp.le]
    constructor
    · rintro ⟨⟨r,hr⟩,h⟩
      exact ⟨r,hr,(eqr r hr) ▸ h⟩
    · rintro ⟨r,hr,h⟩
      exact ⟨⟨r,hr⟩,(eqr r hr).symm ▸ h⟩
  rw [eq]
  exact A.heat_allTimes_weak hm initial hp

end SphericalHarmonics.FiniteHeatData
