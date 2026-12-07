import KernelBounds

noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped ComplexConjugate ENNReal
namespace PolydiscKernel
open PolydiscMoments

theorem reproduces {n:ℕ} (hn:0<n) {z:Fin n→ℂ} (hz:∀ i,‖z i‖<1) (k:Fin n→ℕ) :
    (∫ v,kernel z v*monomial k v ∂surface n) = monomial k z := by
  let F (j:Fin n→ℕ) (v:Fin n→ℂ) := term z j v*monomial k v
  have bound (j:Fin n→ℕ) :
      ∀ᵐ v ∂surface n, ‖F j v‖ ≤ majorant z j := by
    filter_upwards [surface_support n] with v hv
    change ‖term z j v*monomial k v‖≤_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (poly_bound hv k)).trans (bound_term hn z j hv)
  have int (j:Fin n→ℕ) : Integrable (F j) (surface n) :=
    Integrable.of_bound (show Continuous (F j) by unfold F term monomial;fun_prop).aestronglyMeasurable _ (bound j)
  let M := (surface n).real univ
  have series : Summable (fun j => ∫ v,‖F j v‖ ∂surface n) := by
    apply ((summable_majorant hz).mul_right M).of_nonneg_of_le (fun j=>integral_nonneg (fun _=>norm_nonneg _))
    intro j
    calc
      _ ≤ ∫ _,majorant z j ∂surface n := integral_mono_ae (int j).norm (integrable_const _) (bound j)
      _ = _ := by simp [M,mul_comm,smul_eq_mul]
  have res := (hasSum_integral_of_summable_integral_norm int series).tsum_eq
  have seriesEq : (fun v=>kernel z v*monomial k v) =ᵐ[surface n] (fun v => ∑' j,F j v) := by
    apply Eventually.of_forall
    intro v
    change (∑' j, term z j v)*monomial k v = ∑' j,term z j v*monomial k v
    rw [tsum_mul_right]
  rw [integral_congr_ae seriesEq,←res,tsum_eq_single k]
  · have eq : (fun v=>F k v)=(fun v=>(coefficient k:ℂ)*monomial k z*(↑(‖monomial k v‖^2):ℂ)) := by
      funext v
      unfold F term
      push_cast
      rw [←Complex.mul_conj' (monomial k v)]
      ring
    rw [eq,integral_const_mul,integral_complex_ofReal]
    have co : coefficient k = (∫ v,‖monomial k v‖^2 ∂surface n)⁻¹ := (reciprocal k).symm
    rw [co,Complex.ofReal_inv]
    have pos := squared_positive hn k
    field_simp [Complex.ofReal_ne_zero.mpr pos.ne']
  · intro j neq
    have eq : (fun v=>F j v)=(fun v=>(coefficient j:ℂ)*monomial j z*(monomial k v*conj (monomial j v))) := by
      funext v;unfold F term;ring
    rw [eq,integral_const_mul,orthogonal neq.symm,mul_zero]

end PolydiscKernel
