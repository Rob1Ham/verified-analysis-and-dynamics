/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory
open scoped RealInnerProductSpace Laplacian Topology
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] {U K : Set E}
variable (μ : Measure E) [IsFiniteMeasure μ]

private theorem compact_integrable {A : Type*} [NormedAddCommGroup A] {h : E → A}
    (hc : ContinuousOn h K) (hk : IsCompact K) : IntegrableOn h K μ :=
  hc.integrableOn_compact hk

/-- Integration over a fixed compact set preserves harmonicity in the other variable. -/
theorem harmonic_setIntegral {F : E → E → ℝ} (op : IsOpen U) (compact : IsCompact K)
    (smooth : ContDiffOn ℝ 2 F.uncurry (U ×ˢ K))
    (harm : ∀ z∈K,HarmonicOnNhd (fun x => F x z) U) :
    HarmonicOnNhd (fun x => ∫ z in K,F x z ∂μ) U := by
  let F' := fun x z => fderiv ℝ (fun y => F y z) x
  let F'' := fun x z => fderiv ℝ (fun y => F' y z) x
  have c' : ContDiffOn ℝ 1 F'.uncurry (U ×ˢ K) := smooth.fderiv_left op
  have c'' : ContinuousOn F''.uncurry (U ×ˢ K) :=
    (c'.fderiv_left (n:=0) op).continuousOn
  have first (x) (hx : x∈U) : fderiv ℝ (fun y => ∫ z in K,F y z ∂μ) x=∫ z in K,F' x z ∂μ :=
    (hasFDerivAt_integral_of_contDiffOn (μ:=μ) (op.mem_nhds hx) compact (measure_ne_top μ K) Subset.rfl
      (smooth.of_le (by norm_num))).fderiv
  have second (x) (hx : x∈U) : fderiv ℝ (fun y => fderiv ℝ (fun v => ∫ z in K,F v z ∂μ) y) x=∫ z in K,F'' x z ∂μ := by
    have eq : fderiv ℝ (fun v => ∫ z in K,F v z ∂μ) =ᶠ[𝓝 x] fun y => ∫ z in K,F' y z ∂μ :=
      Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => first y hy)
    rw [eq.fderiv_eq]
    exact (hasFDerivAt_integral_of_contDiffOn (μ:=μ) (op.mem_nhds hx) compact (measure_ne_top μ K) Subset.rfl c').fderiv
  have smoothI : ContDiffOn ℝ 2 (fun x => ∫ z in K,F x z ∂μ) U :=
    smooth.parametric_integral op compact Subset.rfl (measure_ne_top μ K)
  intro x hx
  refine ⟨(smoothI x hx).contDiffAt (op.mem_nhds hx),?_⟩
  filter_upwards [op.mem_nhds hx] with y hy
  let e := stdOrthonormalBasis ℝ E
  have C : ContinuousOn (F'' y) K := c''.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz => ⟨hy,hz⟩)
  have intA := compact_integrable (A:=E →L[ℝ] E →L[ℝ] ℝ) μ C compact
  have contB (v : E) : ContinuousOn (fun z => (F'' y z) v) K := C.clm_apply continuousOn_const
  have intB (v : E) := compact_integrable μ (contB v) compact
  have intC (v : E) := compact_integrable μ ((contB v).clm_apply (continuousOn_const (c:=v))) compact
  have term (v : E) :
      iteratedFDeriv ℝ 2 (fun w => ∫ z in K,F w z ∂μ) y ![v,v] = ∫ z in K,((F'' y z) v) v ∂μ := by
    rw [iteratedFDeriv_two_apply,second y hy]
    change ((∫ z in K,F'' y z ∂μ) v) v=_
    rw [ContinuousLinearMap.integral_apply intA,ContinuousLinearMap.integral_apply (intB v)]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp_rw [term]
  rw [←integral_finsetSum _ (fun j _ => intC (e j))]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ:=μ) compact.measurableSet] with z hz
  have H := (harm z hz y hy).2.self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e] at H
  simpa [iteratedFDeriv_two_apply,F'',F'] using H

theorem poisson_integral_harmonic {R : ℝ} (a : E) :
    HarmonicOnNhd (fun x => ∫ z in sphere a R,kernel R (-(Module.finrank ℝ E:ℝ)/2) a z x ∂μ)
      (ball a R) := by
  let e := stdOrthonormalBasis ℝ E
  apply harmonic_setIntegral μ isOpen_ball (isCompact_sphere a R)
  · intro p hp
    have nz : p.1≠p.2 := by
      rintro eq
      have inner := hp.1
      rw [Metric.mem_ball,eq] at inner
      exact inner.ne (Metric.mem_sphere.mp hp.2)
    apply ContDiffAt.contDiffWithinAt
    have A : ContDiffAt ℝ 2 (fun v : E×E => ‖v.1-a‖^2) p :=
      (contDiff_norm_sq ℝ).contDiffAt.comp p (contDiffAt_fst.sub contDiffAt_const)
    have Q : ContDiffAt ℝ 2 (fun v : E×E => ‖v.1-v.2‖^2) p :=
      (contDiff_norm_sq ℝ).contDiffAt.comp p (contDiffAt_fst.sub contDiffAt_snd)
    exact (contDiffAt_const.sub A).mul (Q.rpow_const_of_ne (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr nz))))
  · intro z hz
    simpa [e] using kernel_harmonic a z (by simpa [Metric.mem_sphere,dist_eq_norm] using hz) e

end HallPoisson
