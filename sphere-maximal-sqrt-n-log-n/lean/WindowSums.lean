/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import SampledHeat
noncomputable section
open Set Real MeasureTheory Metric SphereExtension
open scoped NNReal Topology
namespace SphericalHarmonics.FiniteHeatData
variable {m:ℕ} {ι:Type*}

def timeMean (A:FiniteHeatData m ι) (r:ℝ) (x:Surface m) : ℝ :=
  (∫ t in (0:ℝ)..r,A.temperature t x)/r

theorem continuousAt_timeMean (A:FiniteHeatData m ι) (x:Surface m) {r:ℝ} (hr:0<r) :
    ContinuousAt (fun s => A.timeMean s x) r := by
  have c : Continuous (fun t => A.temperature t x) := by unfold temperature;fun_prop
  exact (intervalIntegral.continuous_primitive c.intervalIntegrable 0).continuousAt.div continuousAt_id hr.ne'

/-- Integrating successive windows adds their unnormalized integrals exactly. -/
theorem summed_windows (A:FiniteHeatData m ι) (d:ℝ) (j:ℕ) (x:Surface m) :
    (∑ i∈Finset.range j,(A.window d).temperature ((i:ℝ)*d) x)/j=A.timeMean ((j:ℝ)*d) x := by
  have c : Continuous (fun t => A.temperature t x) := by unfold temperature;fun_prop
  have joined := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume)
    (f:=fun t => A.temperature t x) (a:=fun i:ℕ => (i:ℝ)*d) (n:=j) (fun i _ => c.intervalIntegrable _ _)
  simp only [Nat.cast_zero,zero_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at joined
  simp only [window_temperature,←Finset.sum_div,joined,timeMean]
  ring

theorem heatC_observed_orbit (hm:1≤m) (d s:ℝ≥0) (A:Data m) :
    heatC hm d (observedC s A)=observedC (s+d) A := by
  rw [←heatC_on_finite hm s,heatC_semigroup,heatC_on_finite]

end SphericalHarmonics.FiniteHeatData
