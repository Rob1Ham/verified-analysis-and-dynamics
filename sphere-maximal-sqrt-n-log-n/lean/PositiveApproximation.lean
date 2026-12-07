/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import SurfaceMassOrder
noncomputable section
open Set Real Filter MeasureTheory Metric SphericalHarmonics
open scoped NNReal Topology
namespace SphereExtension

/-- Distance from a continuous sphere trace to a prescribed integrable
representative, expressed in terms of the actual surface integral. -/
theorem distance_to_integrable {m:ℕ} (g:SpaceC m) {f:Surface m→ℝ}
    (hf:Integrable f (SpherePoisson.μ (m+1))) :
    dist (inclusion m g) (hf.toL1 f)=∫ x,|g x-f x| ∂SpherePoisson.μ (m+1) := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [inclusion_ae g,hf.coeFn_toL1] with x hx hy
  simp only [Real.dist_eq,hx,hy]

/-- A finite harmonic trace lying above zero everywhere can approximate each
nonnegative integrable sphere datum to any prescribed integrated error. -/
theorem positive_harmonic_approximation {m:ℕ} (hm:1≤m) {f:Surface m→ℝ}
    (hf:Integrable f (SpherePoisson.μ (m+1))) (pos:0≤ᵐ[SpherePoisson.μ (m+1)] f)
    {ε:ℝ} (hp:0<ε) :
    ∃ A:Data m,(∀x:Surface m,0≤A.2.temperature 0 x) ∧
      (∫x,|A.2.temperature 0 x-f x| ∂SpherePoisson.μ (m+1))<ε := by
  let μ := SpherePoisson.μ (m+1)
  let area := SpherePoisson.area (m+1)
  have areaPos : 0<area := SpherePoisson.area_pos (by omega)
  obtain ⟨B,close⟩ := Metric.denseRange_iff.mp (dense_orbitL1 hm) (hf.toL1 f) (ε/2) (half_pos hp)
  let b := observedC 0 B
  change dist (hf.toL1 f) (inclusion m b)<ε/2 at close
  rw [dist_comm,distance_to_integrable] at close
  let g : SpaceC m := ⟨fun x => |b x|, b.continuous.abs⟩
  have integ (u:SpaceC m) : Integrable (fun x => u x) μ :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have clip : (∫x,|g x-f x| ∂μ) ≤ ∫x,|b x-f x| ∂μ := by
    apply integral_mono_ae ((integ g).sub hf).abs ((integ b).sub hf).abs
    filter_upwards [pos] with x hx
    change abs (|b x| - f x) ≤ |b x-f x|
    calc
      _ = abs (|b x| - |f x|) := by rw [abs_of_nonneg hx]
      _ ≤ _ := abs_abs_sub_abs_le_abs_sub _ _
  let δ := ε/(4*area)
  have dp : 0<δ := div_pos hp (by positivity)
  obtain ⟨ι,D,near⟩ := SpherePolynomial.uniform_harmonic_approximation hm g dp
  let A : Data m := addData ⟨ι,D⟩ ⟨Unit,FiniteHeatData.constant m δ⟩
  have eq (x:Surface m) : A.2.temperature 0 x=D.temperature 0 x+δ := by
    change observedC 0 (addData ⟨ι,D⟩ ⟨Unit,FiniteHeatData.constant m δ⟩) x=_
    rw [observedC_add,ContinuousMap.add_apply]
    exact congrArg (D.temperature 0 x+·) (FiniteHeatData.temperature_constant δ 0 x)
  have zero (x:Surface m) : 0≤A.2.temperature 0 x := by
    have lower := (abs_lt.mp (near x)).1
    rw [eq]
    linarith [show 0≤g x from abs_nonneg _]
  refine ⟨A,zero,?_⟩
  have triangle (x:Surface m) : |A.2.temperature 0 x-f x| ≤ |g x-f x|+2*δ := by
    have e := abs_lt.mp (near x)
    have e' : |A.2.temperature 0 x-g x|≤2*δ := by
      rw [eq];exact abs_le.mpr ⟨by linarith [e.1],by linarith [e.2]⟩
    linarith only [abs_sub_le (A.2.temperature 0 x) (g x) (f x),e']
  have bound := integral_mono ((A.2.integrable_temperature 0).sub hf).abs
    (((integ g).sub hf).abs.add (integrable_const (2*δ))) triangle
  have split : (∫x,|g x-f x|+2*δ ∂μ)=(∫x,|g x-f x| ∂μ)+area*(2*δ) := by
    have z : Integrable (fun x => |g x-f x|) μ := ((integ g).sub hf).abs
    rw [integral_add z (integrable_const (2*δ)),integral_const]
    rfl
  have totalBound := bound.trans_eq split
  change (∫x,|A.2.temperature 0 x-f x| ∂μ)≤(∫x,|g x-f x| ∂μ)+area*(2*δ) at totalBound
  have cost : area*(2*δ)=ε/2 := by dsimp [δ];field_simp; norm_num
  change (∫x,|b x-f x| ∂μ)<ε/2 at close
  change (∫x,|A.2.temperature 0 x-f x| ∂μ)<ε
  linarith only [totalBound,clip,close,cost]

theorem positive_harmonic_L1_sequence {m:ℕ} (hm:1≤m) {f:Surface m→ℝ}
    (hf:Integrable f (SpherePoisson.μ (m+1))) (pos:0≤ᵐ[SpherePoisson.μ (m+1)] f) :
    ∃ A:ℕ → Data m,(∀j x,0≤(A j).2.temperature 0 (x:Surface m)) ∧
      Tendsto (fun j => ∫x,|(A j).2.temperature 0 x-f x| ∂SpherePoisson.μ (m+1)) atTop (𝓝 0) := by
  have approx (j:ℕ) := positive_harmonic_approximation hm hf pos (show 0<(1:ℝ)/(j+1) by positivity)
  choose A prop using approx
  refine ⟨A,fun j => (prop j).1,?_⟩
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun j => (prop j).2.le)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end SphereExtension
