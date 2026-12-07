/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import SurfaceMassOrder
noncomputable section
open Set Real MeasureTheory Metric SphereExtension
open scoped NNReal Topology
namespace SphericalHarmonics.FiniteHeatData
variable {m:ℕ} {ι:Type*}

/-- Average of the degree k scalar heat multiplier on the first time interval. -/
def windowMultiplier (m k:ℕ) (d:ℝ) : ℝ :=
  (∫ u in (0:ℝ)..d, exp (-((k:ℝ)*(k+(m+1)-2))*u))/d

def window (A:FiniteHeatData m ι) (d:ℝ) : FiniteHeatData m ι where
  terms := A.terms
  degree := A.degree
  mode := fun i z => windowMultiplier m (A.degree i) d*A.mode i z
  harmonic := fun i hi => (A.harmonic i hi).const_smul (c:=windowMultiplier m (A.degree i) d)
  homogeneous := by
    intro i hi r z hr
    rw [A.homogeneous i hi r z hr]
    ring

/-- Its temperature at time s is the mean on the translated interval [s,s+d]. -/
theorem window_temperature (A:FiniteHeatData m ι) (d s:ℝ) (z:CapCoordinates.E (m+1)) :
    (A.window d).temperature s z=(∫ u in s..s+d,A.temperature u z)/d := by
  let e (i:ι) := -((A.degree i:ℝ)*(A.degree i+(m+1)-2))
  let f (i:ι) (u:ℝ) := exp (e i*u)*A.mode i z
  have integ (i:ι) (_:i∈A.terms) : IntervalIntegrable (f i) volume s (s+d) :=
    (by dsimp [f];fun_prop : Continuous (f i)).intervalIntegrable _ _
  change (∑ i∈A.terms,exp (e i*s)*(windowMultiplier m (A.degree i) d*A.mode i z))=
    (∫ u in s..s+d,∑ i∈A.terms,f i u)/d
  rw [intervalIntegral.integral_finsetSum integ,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have shift := intervalIntegral.integral_comp_add_left (f i) (a:=0) (b:=d) s
  rw [add_zero] at shift
  rw [←shift]
  have split (u:ℝ) : f i (s+u)=exp (e i*s)*(exp (e i*u)*A.mode i z) := by
    simp only [f,mul_add,Real.exp_add,mul_assoc]
  simp_rw [split]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
  unfold windowMultiplier
  dsimp only [e]
  ring

theorem window_nonnegative (A:FiniteHeatData m ι) {d:ℝ} (hd:0<d)
    (initial:∀ x:Surface m,0≤A.temperature 0 x) (x:Surface m) : 0≤(A.window d).temperature 0 x := by
  rw [window_temperature,zero_add]
  exact div_nonneg (intervalIntegral.integral_nonneg hd.le (fun u hu => A.nonnegative initial hu.1 x)) hd.le

theorem window_mass (hm:1≤m) (A:FiniteHeatData m ι) {d:ℝ} (hd:0<d) :
    (∫ x:Surface m,(A.window d).temperature 0 x ∂SpherePoisson.μ (m+1))=
      ∫ x:Surface m,A.temperature 0 x ∂SpherePoisson.μ (m+1) := by
  rw [(A.window d).temperature_mass_by_degree hm,A.temperature_mass_by_degree hm]
  change (∑ i∈A.terms,if A.degree i=0 then SpherePoisson.area (m+1)*(windowMultiplier m (A.degree i) d*A.mode i 0) else 0)=_
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : A.degree i=0 <;> simp [h,windowMultiplier,hd.ne']

end SphericalHarmonics.FiniteHeatData
