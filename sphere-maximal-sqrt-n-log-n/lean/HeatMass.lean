/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import HeatComparison

noncomputable section
open Set Metric Filter MeasureTheory InnerProductSpace Real
open CapCoordinates
namespace SphericalHarmonics

/-- At the ball center the physical Poisson kernel is the reciprocal of the
unnormalized surface area, independently of the boundary pole and variable. -/
theorem kernel_at_center {n:ℕ} (x y:SpherePoisson.S n) :
    SpherePoisson.kernel 0 x y=(SpherePoisson.area n)⁻¹ := by
  simp [SpherePoisson.kernel]

/-- The surface integral of a real harmonic function is its value at the
center times the total (unnormalized) surface area. -/
theorem harmonic_surface_mass {n:ℕ} (hn:2≤n) {h:E n → ℝ}
    (hc:ContinuousOn h (closedBall 0 1)) (hh:HarmonicOnNhd h (ball 0 1)) :
    (∫ y:SpherePoisson.S n, h y ∂SpherePoisson.μ n)=SpherePoisson.area n*h 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have avg := geometric_reproduction hn hc hh (r:=0) ⟨le_rfl,zero_lt_one⟩ (CapCoordinates.pole m)
    simp only [SpherePoisson.extension,kernel_at_center,integral_const_mul,zero_smul] at avg
    have ap := SpherePoisson.area_pos hn
    exact (eq_inv_mul_iff_mul_eq₀ ap.ne').mp avg.symm |>.symm

/-- A degree-zero homogeneous mode is constant on the sphere and in the
ambient space, because the dilation by zero fixes the degree-zero factor. -/
theorem zero_degree_constant {n:ℕ} {h:E n → ℝ}
    (hom:∀ (r:ℝ) (y:E n), 0≤r → h (r • y)=r^0*h y) (z:E n) : h z=h 0 := by
  simpa only [zero_smul,pow_zero,one_mul] using (hom 0 z le_rfl).symm

/-- The zero-mode heat evolution has exactly this total surface integral at
all times, without even requiring a separate harmonicity hypothesis. -/
theorem zero_degree_heat_mass {n:ℕ} {h:E n → ℝ}
    (hom:∀ (r:ℝ) (y:E n), 0≤r → h (r • y)=r^0*h y) (t:ℝ) :
    (∫ y:SpherePoisson.S n, exp (-(0:ℝ)*(0+n-2)*t)*h y ∂SpherePoisson.μ n) =
      SpherePoisson.area n*h 0 := by
  simp only [neg_zero,zero_mul,exp_zero,one_mul]
  simp_rw [zero_degree_constant hom]
  rw [integral_const,smul_eq_mul];rfl

/-- Positive-degree homogeneous data vanish at the center. -/
theorem positive_degree_at_center {n k:ℕ} (hk:0<k) {h:E n → ℝ}
    (hom:∀ (r:ℝ) (z:E n), 0≤r → h (r • z)=r^k*h z) : h 0=0 := by
  simpa only [zero_smul,zero_pow (Nat.ne_of_gt hk),zero_mul] using hom 0 0 le_rfl

/-- Every positive-degree harmonic mode has zero integral over the physical
sphere, before and after multiplication by its time exponential. -/
theorem positive_degree_heat_mass {n k:ℕ} (hn:2≤n) (hk:0<k) {h:E n → ℝ}
    (hh:HarmonicOnNhd h (ball 0 1)) (hom:∀ (r:ℝ) (z:E n), 0≤r → h (r • z)=r^k*h z) (t:ℝ) :
    (∫ y:SpherePoisson.S n,h y ∂SpherePoisson.μ n)=0 ∧
    (∫ y:SpherePoisson.S n,exp (-((k:ℝ)*(k+n-2))*t)*h y ∂SpherePoisson.μ n)=0 := by
  have hc : ContinuousOn h (closedBall 0 1) := (harmonic_from_ball k hh hom).continuousOn.mono (subset_univ _)
  have zeroMass : (∫ y:SpherePoisson.S n,h y ∂SpherePoisson.μ n)=0 := by
    rw [harmonic_surface_mass hn hc hh,positive_degree_at_center hk hom,mul_zero]
  exact ⟨zeroMass,by rw [integral_const_mul,zeroMass,mul_zero]⟩

namespace FiniteHeatData
variable {m:ℕ} {ι:Type*}

/-- All time slices are integrable for the same unnormalized surface measure. -/
theorem integrable_temperature (A:FiniteHeatData m ι) (t:ℝ) :
    Integrable (fun y:SpherePoisson.S (m+1) => A.temperature t y) (SpherePoisson.μ (m+1)) :=
  (A.continuous_temperature.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The integral of a finite harmonic expansion receives exactly the
contributions of its zero-degree terms, with their actual signs. -/
theorem temperature_mass_by_degree (hm:1≤m) (A:FiniteHeatData m ι) (t:ℝ) :
    (∫ y:SpherePoisson.S (m+1), A.temperature t y ∂SpherePoisson.μ (m+1)) =
      ∑ i∈A.terms, if A.degree i=0 then SpherePoisson.area (m+1)*A.mode i 0 else 0 := by
  have integ (i:ι) (hi:i∈A.terms) : Integrable (fun y:SpherePoisson.S (m+1) =>
      exp (-((A.degree i:ℝ)*(A.degree i+(m+1)-2))*t)*A.mode i y) (SpherePoisson.μ (m+1)) := by
    have c : Continuous (A.mode i) := continuousOn_univ.mp (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).continuousOn
    exact ((c.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  unfold temperature
  rw [integral_finsetSum A.terms integ]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases k0 : A.degree i=0
  · have hom := A.homogeneous i hi
    rw [k0] at hom
    simpa [k0] using zero_degree_heat_mass hom t
  · simp only [k0,ite_false]
    have h := positive_degree_heat_mass (n:=m+1) (by omega) (Nat.pos_of_ne_zero k0) (A.harmonic i hi) (A.homogeneous i hi) t
    simpa only [Nat.cast_add,Nat.cast_one] using h.2

/-- The finite heat semigroup preserves the integral of signed boundary data. -/
theorem surface_mass_preserving (hm:1≤m) (A:FiniteHeatData m ι) (t:ℝ) :
    (∫ y:SpherePoisson.S (m+1), A.temperature t y ∂SpherePoisson.μ (m+1)) =
      ∫ y:SpherePoisson.S (m+1), A.temperature 0 y ∂SpherePoisson.μ (m+1) :=
  (temperature_mass_by_degree hm A t).trans (temperature_mass_by_degree hm A 0).symm

/-- For nonnegative finite data the integral of the absolute value also
agrees at time zero and at every nonnegative time. -/
theorem nonnegative_L1_mass (hm:1≤m) (A:FiniteHeatData m ι)
    (initial:∀ y:SpherePoisson.S (m+1),0≤A.temperature 0 y) {t:ℝ} (tp:0≤t) :
    (∫ y:SpherePoisson.S (m+1), |A.temperature t y| ∂SpherePoisson.μ (m+1)) =
      ∫ y:SpherePoisson.S (m+1), |A.temperature 0 y| ∂SpherePoisson.μ (m+1) := by
  simpa only [abs_of_nonneg (A.nonnegative initial tp _),abs_of_nonneg (initial _)] using
    A.surface_mass_preserving hm t
end FiniteHeatData
end SphericalHarmonics
