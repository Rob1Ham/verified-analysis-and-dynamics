/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import FullSphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
noncomputable section
open Real Metric Set MeasureTheory
open scoped Pointwise ENNReal
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
abbrev Dir (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1

def onSphere (L : E ≃ₗᵢ[ℝ] E) (θ : Dir E) : Dir E :=
  ⟨L θ,mem_sphere_zero_iff_norm.mpr ((L.norm_map _).trans (mem_sphere_zero_iff_norm.mp θ.2))⟩

theorem sphere_rotation (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (onSphere L) (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  have meas : Measurable (onSphere L) := (L.continuous.comp continuous_subtype_val).measurable.subtype_mk
  refine ⟨meas,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply meas hS,Measure.toSphere_apply' _ (meas hS),Measure.toSphere_apply' _ hS]
  congr 1
  let cone := fun S : Set (Dir E) => Ioo (0:ℝ) 1 • ((↑) '' S : Set E)
  have cone_eq : cone ((onSphere L) ⁻¹' S) = L ⁻¹' cone S := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,rfl⟩
      exact ⟨r,hr,L θ,⟨onSphere L θ,hθ,rfl⟩,L.map_smul r θ |>.symm⟩
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,eq⟩
      refine ⟨r,hr,L.symm θ,⟨onSphere L.symm θ,?_,rfl⟩,?_⟩
      · change onSphere L (onSphere L.symm θ)∈S
        simpa [onSphere] using hθ
      · apply L.injective
        simpa using eq
  change volume (cone ((onSphere L) ⁻¹' S))=volume (cone S)
  rw [cone_eq]
  exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _

end HallPoisson
