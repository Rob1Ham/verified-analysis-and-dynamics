import HolomorphicExtension
import RadialPolynomials

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace HardySeries
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection HardyDilation

def kernelCoeff {n:ℕ} (z:V n) (j:Fin n→ℕ):=conj ((coefficient j:ℂ)*monomial j z)

theorem section_limit {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1) :
    Tendsto (fun s:Finset (Fin n→ℕ)=>polyLift s (kernelCoeff z)) atTop (𝓝 (reprKernel hn hz)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let C:=factor n
  have C0:0≤C:=ENNReal.toReal_nonneg
  let δ:=ε/(1+C)
  have dp:0<δ:=by unfold δ;positivity
  have uni:=tendstoUniformlyOn_tsum (s:=box n 1) (summable_majorant hz) (fun j v hv=>bound_term hn z j hv)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uni δ dp] with s h
  let c:=kernelCoeff z
  have rep:=polynomial_lift s c
  have ae:∀ᵐ v ∂surface n,‖(reprKernel hn hz) v-(polyLift s c) v‖≤δ := by
    filter_upwards [repr_ae hn hz,rep,surface_support n] with v hk hp hv
    change ‖(reprKernel hn hz) v-(∑ j∈s,c j • mode j) v‖≤δ
    rw [hk,hp]
    have eq : (∑ j∈s,c j*multi j v)=conj (∑ j∈s,term z j v) := by
      simp [c,kernelCoeff,term,map_sum,map_mul,multi,monomial]
    rw [eq,←map_sub,norm_conj]
    simpa [kernel,dist_eq_norm] using (h v hv).le
  rw [dist_comm,dist_eq_norm]
  apply (difference_bound _ _ dp.le ae).trans_lt
  change δ*C<ε
  have eq:δ*(1+C)=ε := by unfold δ;field_simp
  nlinarith

theorem term_hasSum {n:ℕ} (hn:0<n) (f:L2 n) {z:V n} (hz:∀i,‖z i‖<1) :
    HasSum (fun j=>monomialTerm f j z) ⟪reprKernel hn hz,f⟫_ℂ := by
  have l: Tendsto (fun s=>⟪polyLift s (kernelCoeff z),f⟫_ℂ) atTop (𝓝 ⟪reprKernel hn hz,f⟫_ℂ) :=
    (section_limit hn hz).inner tendsto_const_nhds
  refine l.congr (fun s=>?_)
  rw [polyLift,sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left]
  simp [kernelCoeff,monomialTerm,moment,multi,monomial,mul_comm,mul_left_comm,mul_assoc]

theorem integral_extension {n:ℕ} (hn:0<n) (f:L2 n) {z:V n} (hz:∀i,‖z i‖<1) :
    extension f z=∫ v,kernel z v*f v ∂surface n :=
  (term_hasSum hn f hz).tsum_eq.trans (evaluation hn hz f)

end HardySeries
