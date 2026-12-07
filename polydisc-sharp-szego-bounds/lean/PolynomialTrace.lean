import Reproducing
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped ComplexConjugate ENNReal
namespace PolydiscKernel
open PolydiscMoments

theorem absolute {n:ℕ} (hn:0<n) {z v:Fin n→ℂ} (hz:∀ i,‖z i‖<1) (hv:∀ i,‖v i‖≤1) :
    Summable (fun j=>‖term z j v‖) := (summable_majorant hz).of_nonneg_of_le (fun _=>norm_nonneg _)
      (fun j=>bound_term hn z j hv)

theorem kernel_integrable {n:ℕ} (hn:0<n) {z:Fin n→ℂ} (hz:∀ i,‖z i‖<1) (k:Fin n→ℕ) :
    Integrable (fun v=>kernel z v*monomial k v) (surface n) := by
  have km : Measurable (kernel z) := Measurable.tsum (fun j=>(show Continuous (term z j) by unfold term monomial;fun_prop).measurable)
  apply Integrable.of_bound (km.mul (show Continuous (monomial k) by unfold monomial;fun_prop).measurable).aestronglyMeasurable (∑' j,majorant z j)
  filter_upwards [surface_support n] with v hv
  change ‖kernel z v*monomial k v‖ ≤ _
  rw [norm_mul]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (poly_bound hv k))
  exact (norm_tsum_le_tsum_norm (absolute hn hz hv)).trans ((absolute hn hz hv).tsum_le_tsum (fun j=>bound_term hn z j hv) (summable_majorant hz))

def polynomial {ι:Type*} {n:ℕ} (s:Finset ι) (c:ι→ℂ) (k:ι→Fin n→ℕ) (v:Fin n→ℂ) : ℂ :=
  ∑ a∈s,c a*monomial (k a) v

theorem polynomial_integral {ι:Type*} {n:ℕ} (hn:0<n) {z:Fin n→ℂ} (hz:∀ i,‖z i‖<1)
    (s:Finset ι) (c:ι→ℂ) (k:ι→Fin n→ℕ) :
    (∫ v,kernel z v*polynomial s c k v ∂surface n)=polynomial s c k z := by
  have expand (v:Fin n→ℂ) : kernel z v*polynomial s c k v=∑ a∈s,c a*(kernel z v*monomial (k a) v) := by
    unfold polynomial;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;ring
  simp_rw [expand]
  rw [integral_finsetSum s fun a _=>(kernel_integrable hn hz (k a)).const_mul (c a)]
  simp_rw [integral_const_mul,reproduces hn hz]
  rfl

def inward {n:ℕ} (h:Fin n) (v:Fin n→ℂ) (ε:ℝ) : Fin n→ℂ :=
  fun i=>if i=h then (1-(ε:ℂ))*v i else v i

theorem regular_normal_limit {ι:Type*} {n:ℕ} (h:Fin n) {v:Fin n→ℂ}
    (edge:‖v h‖=1) (inside:∀ i,i≠h→‖v i‖<1) (s:Finset ι) (c:ι→ℂ) (k:ι→Fin n→ℕ) :
    Tendsto (fun ε:ℝ=>∫ w,kernel (inward h v ε) w*polynomial s c k w ∂surface n)
       (𝓝[>] 0) (𝓝 (polynomial s c k v)) := by
  have continuous : Continuous (fun ε=>polynomial s c k (inward h v ε)) := by
    unfold polynomial monomial
    have each (i:Fin n) : Continuous (fun ε=>inward h v ε i) := by
      unfold inward
      split <;> fun_prop
    fun_prop
  have zero : inward h v 0=v := by funext i;simp [inward]
  have lim : Tendsto (fun ε=>polynomial s c k (inward h v ε)) (𝓝[>] (0:ℝ)) (𝓝 (polynomial s c k (inward h v 0))) := continuous.continuousWithinAt
  rw [zero] at lim
  apply lim.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with ε εI
  apply (polynomial_integral (Nat.pos_of_ne_zero (fun e=>by subst n;exact Fin.elim0 h)) _ s c k).symm
  intro i
  by_cases eq:i=h
  · subst i
    rw [inward,if_pos rfl,norm_mul,edge,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr εI.2.le)]
    linarith [εI.1]
  · simpa [inward,eq] using inside i eq

end PolydiscKernel
