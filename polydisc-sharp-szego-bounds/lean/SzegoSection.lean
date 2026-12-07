import HardyOrthogonal
import PolynomialTrace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace SzegoSection
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel

theorem kernel_mem {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1) :
    MemLp (fun v=>conj (kernel z v)) 2 (surface n) := by
  have hm : Measurable (kernel z) := Measurable.tsum (fun j=>(show Continuous (term z j) by unfold term monomial;fun_prop).measurable)
  apply MemLp.of_bound ((continuous_conj.measurable.comp hm).aestronglyMeasurable) (∑' j,majorant z j)
  filter_upwards [surface_support n] with v hv
  change ‖conj (kernel z v)‖ ≤ _
  rw [norm_conj]
  exact (norm_tsum_le_tsum_norm (absolute hn hz hv)).trans ((absolute hn hz hv).tsum_le_tsum (fun j=>bound_term hn z j hv) (summable_majorant hz))

def reprKernel {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1) : L2 n :=
  (kernel_mem hn hz).toLp _

theorem repr_ae {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1) :
    (reprKernel hn hz:V n→ℂ)=ᵐ[surface n] (fun v=>conj (kernel z v)) := MemLp.coeFn_toLp _

theorem evaluation {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1) (f:L2 n) :
    ⟪reprKernel hn hz,f⟫_ℂ=∫ v,kernel z v*f v ∂surface n := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [repr_ae hn hz] with v hv
  rw [hv]
  change f v*conj (conj (kernel z v))=_
  simp [mul_comm]

def hardy (n:ℕ) : Submodule ℂ (L2 n) := (Submodule.span ℂ (range (mode (n:=n)))).topologicalClosure

theorem polys_le {n:ℕ} : polynomials n⊆(Submodule.span ℂ (range (mode (n:=n))) : Set (L2 n)) := by
  rintro f ⟨s,c,h⟩
  rw [show f=∑ j∈s,c j • mode j from Lp.ext (h.trans (polynomial_lift s c).symm)]
  exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j)))

theorem trace_mem {n:ℕ} {f:L2 n} (h:IsRadialTrace f) : f∈hardy n :=
  (closure_mono polys_le) (trace_dense h)

theorem kernel_hardy {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1) : reprKernel hn hz∈hardy n := by
  classical
  apply closure_mono polys_le
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  let C:=((surface n) univ ^ (1/(2:ℝ≥0∞).toReal)).toReal
  have C0:0≤C:=ENNReal.toReal_nonneg
  let δ:=ε/(1+C)
  have dp:0<δ:=by unfold δ;positivity
  have uni:=tendstoUniformlyOn_tsum (s:=box n 1) (summable_majorant hz) (fun j v hv=>bound_term hn z j hv)
  obtain ⟨s,h⟩:=(Metric.tendstoUniformlyOn_iff.mp uni δ dp).exists
  let c (j:Fin n→ℕ):=conj ((coefficient j:ℂ)*monomial j z)
  let w:L2 n:=∑ j∈s,c j • mode j
  have rep:=polynomial_lift s c
  refine ⟨w,⟨s,c,rep⟩,?_⟩
  have ae:∀ᵐ v ∂surface n,‖(reprKernel hn hz) v-w v‖≤δ := by
    filter_upwards [repr_ae hn hz,rep,surface_support n] with v hk hp hv
    change ‖(reprKernel hn hz) v-(∑ j∈s,c j • mode j) v‖≤δ
    rw [hk,hp]
    have eq : (∑ j∈s,c j*multi j v)=conj (∑ j∈s,term z j v) := by
      simp [c,term,map_sum,map_mul,multi,monomial]
    rw [eq,←map_sub,norm_conj]
    simpa [kernel,dist_eq_norm] using (h v hv).le
  rw [dist_eq_norm]
  apply (difference_bound _ _ dp.le ae).trans_lt
  change δ*C<ε
  have eq:δ*(1+C)=ε := by unfold δ;field_simp
  nlinarith

instance {n:ℕ} : CompleteSpace (hardy n) :=
  (isClosed_closure (s:=(Submodule.span ℂ (range (mode (n:=n))) : Set (L2 n)))).completeSpace_coe

theorem evaluates_projection {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1) (f:L2 n) :
    (∫ v,kernel z v*f v ∂surface n)=∫ v,kernel z v*((hardy n).starProjection f) v ∂surface n := by
  rw [←evaluation hn hz,←evaluation hn hz,←Submodule.inner_starProjection_left_eq_right]
  rw [Submodule.starProjection_eq_self_iff.mpr (kernel_hardy hn hz)]

end SzegoSection
