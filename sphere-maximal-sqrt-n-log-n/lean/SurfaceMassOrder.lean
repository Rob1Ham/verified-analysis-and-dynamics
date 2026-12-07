/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import SurfaceSemigroup
noncomputable section
open Set Metric Filter MeasureTheory Real CapCoordinates SphericalHarmonics
open scoped Topology NNReal
namespace SphereExtension

/-- Integration against the area measure on the unit sphere. -/
def total {m:ℕ} : SpaceL1 m →L[ℝ] ℝ := L1.integralCLM

theorem total_eq {m:ℕ} (f:SpaceL1 m) :
    total f=∫ x,f x ∂SpherePoisson.μ (m+1) :=
  (L1.integral_eq f).symm.trans (L1.integral_eq_integral f)

theorem inclusion_total {m:ℕ} (f:SpaceC m) :
    total (inclusion m f)=∫ x,f x ∂SpherePoisson.μ (m+1) :=
  (total_eq _).trans (integral_congr_ae (inclusion_ae f))

private theorem total_invariant {m:ℕ} (hm:1≤m) (t:ℝ≥0) (f:SpaceL1 m) :
    total (heatL1 hm t f)=total f := by
  refine (dense_orbitL1 hm).induction_on (p:=fun f => total (heatL1 hm t f)=total f) f
    (isClosed_eq (total.continuous.comp (heatL1 hm t).continuous) total.continuous) ?_
  intro a
  rw [heatL1_on_finite]
  simp only [observedL1,inclusion_total,observedC_apply,NNReal.coe_zero]
  exact a.2.surface_mass_preserving hm t

/-- Every real integrable datum retains its signed surface integral. -/
theorem heatL1_mass {m:ℕ} (hm:1≤m) (t:ℝ≥0) (f:SpaceL1 m) :
    (∫ x,heatL1 hm t f x ∂SpherePoisson.μ (m+1))=∫ x,f x ∂SpherePoisson.μ (m+1) := by
  simpa only [total_eq] using total_invariant hm t f

theorem heatC_mass {m:ℕ} (hm:1≤m) (t:ℝ≥0) (f:SpaceC m) :
    (∫ x,heatC hm t f x ∂SpherePoisson.μ (m+1))=∫ x,f x ∂SpherePoisson.μ (m+1) := by
  rw [← inclusion_total,← inclusion_total,heat_compatibility,total_invariant]

theorem heatC_fix_one {m:ℕ} (hm:1≤m) (t:ℝ≥0) : heatC hm t (1:SpaceC m)=1 :=
  heatC_constant hm t 1

theorem heatL1_fix_one {m:ℕ} (hm:1≤m) (t:ℝ≥0) :
    heatL1 hm t (inclusion m 1)=inclusion m 1 := heatL1_constant hm t 1

theorem heatC_monotone {m:ℕ} (hm:1≤m) (t:ℝ≥0) {f g:SpaceC m} (h:∀x,f x≤g x) (x:Surface m) :
    heatC hm t f x≤heatC hm t g x := by
  have p := heatC_nonnegative hm t (f:=g-f) (fun y => sub_nonneg.mpr (h y)) x
  rw [map_sub,ContinuousMap.sub_apply] at p
  exact sub_nonneg.mp p

private theorem norm_eq_abs_integral {m:ℕ} (f:SpaceL1 m) :
    ‖f‖=∫x,|f x| ∂SpherePoisson.μ (m+1) := by
  simpa only [Real.norm_eq_abs] using L1.norm_eq_integral_norm f

/-- Positivity on L¹ is an almost everywhere assertion about the image
class. Conservation of mass and signed contraction force |Tf|=Tf a.e.
whenever f is nonnegative a.e. -/
theorem heatL1_nonnegative {m:ℕ} (hm:1≤m) (t:ℝ≥0) {f:SpaceL1 m}
    (pos:∀ᵐx ∂SpherePoisson.μ (m+1),0≤f x) :
    ∀ᵐx ∂SpherePoisson.μ (m+1),0≤heatL1 hm t f x := by
  let g := heatL1 hm t f
  have gi := L1.integrable_coeFn g
  have fnorm : ‖f‖=∫x,f x ∂SpherePoisson.μ (m+1) :=
    (norm_eq_abs_integral f).trans (integral_congr_ae (pos.mono (fun x h => abs_of_nonneg h)))
  have b : ‖g‖≤‖f‖ := ((heatL1 hm t).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right (heatL1_norm_le hm t) (norm_nonneg _)).trans (by simp))
  have ge (x:Surface m) : g x≤|g x| := le_abs_self _
  have eq : (∫x,g x ∂SpherePoisson.μ (m+1))=∫x,|g x| ∂SpherePoisson.μ (m+1) := by
    apply le_antisymm (integral_mono gi gi.abs ge)
    rw [←norm_eq_abs_integral]
    exact b.trans (fnorm.trans (heatL1_mass hm t f).symm).le
  have ae := (integral_eq_iff_of_ae_le gi gi.abs (Eventually.of_forall ge)).mp eq
  filter_upwards [ae] with x hx
  exact abs_eq_self.mp hx.symm

theorem heatL1_monotone {m:ℕ} (hm:1≤m) (t:ℝ≥0) {f g:SpaceL1 m}
    (h:∀ᵐx ∂SpherePoisson.μ (m+1),f x≤g x) :
    ∀ᵐx ∂SpherePoisson.μ (m+1),heatL1 hm t f x≤heatL1 hm t g x := by
  have p : ∀ᵐx ∂SpherePoisson.μ (m+1),0≤(g-f) x := by
    filter_upwards [h,Lp.coeFn_sub g f] with x hx he
    rw [he]
    exact sub_nonneg.mpr hx
  have q := heatL1_nonnegative hm t p
  rw [map_sub] at q
  filter_upwards [q,Lp.coeFn_sub (heatL1 hm t g) (heatL1 hm t f)] with x hx he
  rw [he] at hx
  exact sub_nonneg.mp hx

end SphereExtension
