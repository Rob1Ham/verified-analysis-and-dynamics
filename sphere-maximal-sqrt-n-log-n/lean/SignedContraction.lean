/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import HarmonicDensity
import HeatMass
noncomputable section
open Set Metric MeasureTheory Real CapCoordinates
namespace SphericalHarmonics.FiniteHeatData
variable {m:ℕ} {ι κ:Type*}

private theorem comparison_plus (A:FiniteHeatData m ι) (B:FiniteHeatData m κ) (δ:ℝ)
    (init:∀ x:SpherePoisson.S (m+1), A.temperature 0 x≤B.temperature 0 x+δ)
    {t:ℝ} (tp:0≤t) (x:SpherePoisson.S (m+1)) : A.temperature t x≤B.temperature t x+δ := by
  have h (y:SpherePoisson.S (m+1)) : (A.difference B).temperature 0 y≤(constant m δ).temperature 0 y := by
    rw [temperature_difference,temperature_constant]; linarith [init y]
  have r := comparison _ _ h tp x
  rw [temperature_difference,temperature_constant] at r
  linarith

/-- Contraction of the genuinely signed L¹ norm on all finite real spherical
harmonic expansions. The majorant of |f| comes from uniform density. -/
theorem signed_L1_contraction (hm:1≤m) (A:FiniteHeatData m ι) {t:ℝ} (tp:0≤t) :
    (∫ y:SpherePoisson.S (m+1), |A.temperature t y| ∂SpherePoisson.μ (m+1)) ≤
      ∫ y:SpherePoisson.S (m+1), |A.temperature 0 y| ∂SpherePoisson.μ (m+1) := by
  let σ := SpherePoisson.μ (m+1)
  let area := SpherePoisson.area (m+1)
  have ap : 0<area := SpherePoisson.area_pos (by omega)
  let f : C(SpherePoisson.S (m+1),ℝ) := ⟨fun y => |A.temperature 0 y|,
    (A.continuous_temperature.comp (continuous_const.prodMk continuous_id)).abs⟩
  apply le_of_forall_pos_le_add
  intro ε ep
  let δ := ε/(2*area)
  have dp : 0<δ := div_pos ep (by positivity)
  obtain ⟨κ,B,near⟩ := SpherePolynomial.uniform_harmonic_approximation hm f dp
  have approx (x:SpherePoisson.S (m+1)) := abs_lt.mp (near x)
  have dom0 (x:SpherePoisson.S (m+1)) : |A.temperature 0 x|≤B.temperature 0 x+δ := by
    have hh := (approx x).1;change -δ<B.temperature 0 x-|A.temperature 0 x| at hh;linarith
  have upper (x:SpherePoisson.S (m+1)) : A.temperature t x≤B.temperature t x+δ :=
    comparison_plus A B δ (fun y => (le_abs_self _).trans (dom0 y)) tp x
  let Z := constant m 0
  have lim (y:SpherePoisson.S (m+1)) : (Z.difference A).temperature 0 y≤B.temperature 0 y+δ := by
    simpa [Z,temperature_difference] using (neg_le_abs (A.temperature 0 y)).trans (dom0 y)
  have dom (y:SpherePoisson.S (m+1)) : |A.temperature t y|≤B.temperature t y+δ := by
    have low := comparison_plus (Z.difference A) B δ lim tp y
    simp only [Z,temperature_difference,temperature_constant,zero_sub] at low
    exact abs_le.mpr ⟨by linarith,upper y⟩
  have upper0 (y:SpherePoisson.S (m+1)) : B.temperature 0 y≤ |A.temperature 0 y|+δ := by
    have hh := (approx y).2;change B.temperature 0 y-|A.temperature 0 y|<δ at hh;linarith
  have mass := B.surface_mass_preserving hm t
  have integral1 := integral_mono (A.integrable_temperature t).abs ((B.integrable_temperature t).add (integrable_const δ)) dom
  have integral2 := integral_mono (B.integrable_temperature 0) ((A.integrable_temperature 0).abs.add (integrable_const δ)) upper0
  simp only [Pi.add_apply] at integral1 integral2
  rw [integral_add (B.integrable_temperature t) (integrable_const δ),integral_const,mass] at integral1
  rw [integral_add (A.integrable_temperature 0).abs (integrable_const δ),integral_const] at integral2
  change _≤(∫y:SpherePoisson.S (m+1),B.temperature 0 y ∂σ)+area*δ at integral1
  change _≤(∫y:SpherePoisson.S (m+1),|A.temperature 0 y| ∂σ)+area*δ at integral2
  have used : 2*(area*δ)=ε := by dsimp [δ];field_simp
  linarith only [integral1,integral2,used]

/-- The solution map on differently represented finite initial traces is
one-Lipschitz in the true surface L¹ distance. -/
theorem signed_L1_distance (hm:1≤m) (A:FiniteHeatData m ι) (B:FiniteHeatData m κ) {t:ℝ} (tp:0≤t) :
    (∫ y:SpherePoisson.S (m+1), |A.temperature t y-B.temperature t y| ∂SpherePoisson.μ (m+1)) ≤
      ∫ y:SpherePoisson.S (m+1), |A.temperature 0 y-B.temperature 0 y| ∂SpherePoisson.μ (m+1) := by
  simpa only [temperature_difference] using (A.difference B).signed_L1_contraction hm tp
end SphericalHarmonics.FiniteHeatData
