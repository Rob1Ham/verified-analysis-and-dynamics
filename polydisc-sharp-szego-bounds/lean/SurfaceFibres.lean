import SurfaceProjection

noncomputable section
open Set MeasureTheory Filter Complex
open scoped ENNReal Topology
namespace PolydiscProduct
open CauchyLp PolydiscMoments
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1<p)

abbrev Fibres := Lp (SurfaceLp (ENNReal.ofReal p)) (ENNReal.ofReal p) μ

def fibreProjection : Fibres μ p →L[ℂ] Fibres μ p :=
  (boundedSzego p hp).compLpL (ENNReal.ofReal p) μ

theorem fibre_representative (f : Fibres μ p) :
    ∀ᵐ x ∂μ, fibreProjection μ p hp f x=boundedSzego p hp (f x) :=
  (boundedSzego p hp).coeFn_compLpL f

theorem fibre_bound (f : Fibres μ p) :
    ‖fibreProjection μ p hp f‖ ≤ (16384*(max p (p/(p-1)))^2)*‖f‖ := by
  have bound : ‖boundedSzego p hp‖ ≤ projectionCost p :=
    ContinuousLinearMap.opNorm_le_bound _ (projection_cost_nonneg hp) (bounded_szego_norm p hp)
  rw [←cost_as_max hp]
  exact ((boundedSzego p hp).norm_compLp_le f).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg f))

theorem fibre_idempotent (f : Fibres μ p) :
    fibreProjection μ p hp (fibreProjection μ p hp f)=fibreProjection μ p hp f := by
  apply Lp.ext
  filter_upwards [fibre_representative μ p hp (fibreProjection μ p hp f),fibre_representative μ p hp f] with x h1 h2
  rw [h1,h2,projection_idempotent]

def remainingDisks (n : ℕ) : Measure (Fin n → ℂ) := Measure.pi (fun _ => disk)

theorem disk_parameter_projection {n : ℕ} (f : Fibres (remainingDisks n) p) :
    ‖fibreProjection (remainingDisks n) p hp f‖ ≤ (16384*(max p (p/(p-1)))^2)*‖f‖ ∧
    ∀ᵐ z ∂remainingDisks n, fibreProjection (remainingDisks n) p hp f z=boundedSzego p hp (f z) :=
  ⟨fibre_bound _ p hp f,fibre_representative _ p hp f⟩

end PolydiscProduct
