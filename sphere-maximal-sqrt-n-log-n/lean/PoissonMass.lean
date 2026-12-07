/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import HarmonicIntegral
import RadialMass
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory
open scoped Topology
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def unitKernel (x z : E) : ℝ := kernel 1 (-(Module.finrank ℝ E:ℝ)/2) 0 z x

theorem kernel_sphere_integral (ν : Measure (Dir E)) [IsFiniteMeasure ν] :
    HarmonicOnNhd (fun x => ∫ θ,unitKernel x (θ:E) ∂ν) (ball 0 1) := by
  let f := fun θ : Dir E => (θ:E)
  let μ := ν.map f
  have H := poisson_integral_harmonic μ (R:=1) (0:E)
  have emb : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have e (x) : (∫ θ,unitKernel x (θ:E) ∂ν)=∫ z in sphere (0:E) 1,unitKernel x z ∂μ := by
    nth_rw 1 [←emb.comap_map ν]
    exact integral_subtype_comap isClosed_sphere.measurableSet _
  rw [funext e]
  exact H

theorem onSphere_embedding (L : E ≃ₗᵢ[ℝ] E) : MeasurableEmbedding (onSphere L) := by
  let h : Dir E ≃ₜ Dir E :=
    { toFun := onSphere L
      invFun := onSphere L.symm
      left_inv := fun z => Subtype.ext (L.symm_apply_apply z)
      right_inv := fun z => Subtype.ext (L.apply_symm_apply z)
      continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact h.measurableEmbedding

theorem kernel_unit_mass (x : E) (inside : x∈ball 0 1) :
    (∫ θ : Dir E,unitKernel x (θ:E) ∂(volume : Measure E).toSphere)=(volume : Measure E).toSphere.real univ := by
  let σ := (volume : Measure E).toSphere
  let f := fun x => ∫ θ : Dir E,unitKernel x (θ:E) ∂σ
  have H := kernel_sphere_integral σ
  have radial : Function.IsRadial f := by
    apply (Function.isRadial_iff_comp_linearIsometryEquiv f).mpr
    intro L
    funext x
    change (∫ θ : Dir E,unitKernel (L x) (θ:E) ∂σ)=_
    rw [←(sphere_rotation L).integral_comp (onSphere_embedding L) (fun θ : Dir E => unitKernel (L x) (θ:E))]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro θ
    change kernel 1 _ 0 (L (θ:E)) (L x)=kernel 1 _ 0 (θ:E) x
    simp only [kernel,sub_zero]
    rw [←L.map_sub x (θ:E),L.norm_map,L.norm_map]
  have z (θ : Dir E) : unitKernel 0 (θ:E)=1 := by
    simp [unitKernel,kernel,mem_sphere_zero_iff_norm.mp θ.2]
  rw [show (∫ θ : Dir E,unitKernel x (θ:E) ∂(volume : Measure E).toSphere)=f x from rfl,
    radial_harmonic_constant radial H x inside]
  simp [f,σ,z,Measure.real]

end HallPoisson
