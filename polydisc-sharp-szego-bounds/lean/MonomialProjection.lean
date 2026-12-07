import OrthogonalMonomials
import BidiscInputs

noncomputable section
open Set MeasureTheory Metric Complex
open scoped ComplexConjugate ENNReal
namespace BidiscMonomialProjection
open BidiscNormalization BidiscOrthogonality BidiscSeries BidiscKernel

def trace (N : ℕ) (p : ℝ × ℂ) := (chart p).1^N*(chart p).2^N
def firstOperator (N : ℕ) (z w : ℂ) : ℂ :=
  ∫ p, kernel (z*conj (chart p).1) (w*conj (chart p).2) * trace N p ∂faceMeasure

theorem face_squared (N : ℕ) :
    (∫ p, ‖trace N p‖^2 ∂faceMeasure)=2*Real.pi^2/((N:ℝ)+1) := by
  have val (p : ℝ × ℂ) : ‖trace N p‖^2=‖p.2‖^(2*N) := by
    simp [trace,chart,norm_mul,norm_pow,Complex.norm_exp,←pow_mul,Nat.mul_comm]
  simp_rw [val]
  unfold faceMeasure
  rw [integral_fun_snd (fun z : ℂ=>‖z‖^(2*N)),BidiscMoments.disc_moment]
  simp [Measure.real,Real.volume_Ioc,Real.pi_pos.le];ring

theorem face_diagonal (N : ℕ) :
    (∫ p,mixedPair N N N N (chart p) ∂faceMeasure)=((2*Real.pi^2/((N:ℝ)+1):ℝ):ℂ) := by
  have v (p : ℝ × ℂ) : mixedPair N N N N (chart p)=((‖trace N p‖^2:ℝ):ℂ) := by
    calc _=trace N p*conj (trace N p) := by simp [mixedPair,mixed,trace,map_mul];ring
         _=_ := by simpa using mul_conj' (trace N p)
  simp_rw [v]
  rw [integral_complex_ofReal,face_squared]

def coefficient (z w : ℂ) (jk : ℕ × ℕ) :=
  (1/(2*(Real.pi:ℂ)^2))*((weighted z jk.1)*(weighted w jk.2)/((jk.1:ℂ)+jk.2+2))

def summand (N : ℕ) (z w : ℂ) (jk : ℕ × ℕ) (p : ℝ × ℂ) :=
  coefficient z w jk * mixedPair N N jk.1 jk.2 (chart p)

private theorem mixed_norm {t : ℂ} (h : ‖t‖≤1) (j k : ℕ) : ‖mixed j k t‖≤1 := by
  simp only [mixed,norm_mul,norm_conj,norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) h)

private theorem disc_ae : ∀ᵐ p : ℝ × ℂ ∂faceMeasure, ‖p.2‖<1 := by
  have disk : ∀ᵐ z : ℂ ∂volume.restrict (ball (0:ℂ) 1), z∈ball (0:ℂ) 1 := ae_restrict_mem measurableSet_ball
  have H := (Measure.quasiMeasurePreserving_snd (μ:=volume.restrict (Ioc 0 (2*Real.pi)))) |>.ae disk
  simpa [faceMeasure,mem_ball,dist_zero_right] using H

theorem summand_norm (N : ℕ) (z w : ℂ) (jk : ℕ × ℕ) :
    ∀ᵐ p ∂faceMeasure, ‖summand N z w jk p‖≤‖coefficient z w jk‖ := by
  filter_upwards [disc_ae] with p hp
  have hn : ‖(chart p).1‖=1 := norm_exp_ofReal_mul_I _
  rw [summand,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  unfold mixedPair
  rw [norm_mul]
  exact mul_le_one₀ (mixed_norm hn.le _ _) (norm_nonneg _) (mixed_norm hp.le _ _)

theorem series_norm {z w : ℂ} (hz : ‖z‖<1) (hw : ‖w‖<1) : Summable (fun jk=>‖coefficient z w jk‖) := by
  have sum (r : ℝ) (hr : 0≤r) (h1 : r<1) : Summable (bound r) := by
    have H := hasSum_choose_mul_geometric_of_norm_lt_one 1 (show ‖r‖<1 by simpa [Real.norm_of_nonneg hr])
    unfold bound;simpa using H.summable
  have pos (r : ℝ) (hr : 0≤r) (n : ℕ) : 0≤bound r n := by unfold bound;positivity
  have major := (sum _ (norm_nonneg _) hz).mul_of_nonneg (sum _ (norm_nonneg _) hw) (pos _ (norm_nonneg _)) (pos _ (norm_nonneg _))
  apply (major.mul_left ‖(1/(2*(Real.pi:ℂ)^2))‖).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro jk
  have normw (v : ℂ) (j : ℕ) : ‖weighted v j‖=bound ‖v‖ j := by
    unfold weighted bound
    rw [norm_mul,norm_pow,←Nat.cast_one (R:=ℂ),←Nat.cast_add,Complex.norm_natCast];push_cast;ring
  have D : (1:ℝ)≤‖(jk.1:ℂ)+jk.2+2‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp <;> linarith [Nat.cast_nonneg (α:=ℝ) jk.1,Nat.cast_nonneg (α:=ℝ) jk.2]
  unfold coefficient
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_div,norm_mul,normw,normw]
  exact div_le_self (mul_nonneg (pos _ (norm_nonneg _) _) (pos _ (norm_nonneg _) _)) D

theorem evaluate {z w : ℂ} (hz : ‖z‖<1) (hw : ‖w‖<1) (N : ℕ) :
    firstOperator N z w=(z^N*w^N)/2 := by
  letI finite : IsFiniteMeasure faceMeasure := ⟨by simp [faceMeasure,Measure.prod_apply];finiteness⟩
  have integ (jk : ℕ × ℕ) : Integrable (summand N z w jk) faceMeasure :=
    (face_integrable N N jk.1 jk.2).const_mul _
  have sumint : Summable (fun jk=>∫ p, ‖summand N z w jk p‖ ∂faceMeasure) := by
    apply ((series_norm hz hw).mul_left (faceMeasure.real univ)).of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _)
    intro jk
    have h := integral_mono_ae (integ jk).norm (integrable_const _) (summand_norm N z w jk)
    simpa [integral_const,smul_eq_mul] using h
  have allsum := hasSum_integral_of_summable_integral_norm integ sumint
  have evaluate_integral : (∫ p, ∑' jk : ℕ × ℕ,summand N z w jk p ∂faceMeasure)=firstOperator N z w := by
    apply integral_congr_ae
    filter_upwards [disc_ae] with p hp
    have u : ‖(chart p).1‖=1 := norm_exp_ofReal_mul_I _
    have z' : ‖z*conj (chart p).1‖<1 := by simp [norm_mul,u,hz]
    have w' : ‖w*conj (chart p).2‖<1 := by
      rw [norm_mul,norm_conj];exact (mul_le_of_le_one_right (norm_nonneg _) hp.le).trans_lt hw
    have h := (printed_series z' w').mul_right (trace N p)
    convert h.tsum_eq using 1
    apply tsum_congr
    intro jk
    simp only [summand,coefficient,mixedPair,mixed,weighted,mul_pow,map_pow,trace]
    ring
  rw [evaluate_integral] at allsum
  rw [←allsum.tsum_eq,tsum_eq_single (N,N)]
  · change (∫ p,coefficient z w (N,N)*mixedPair N N N N (chart p) ∂faceMeasure)=_
    rw [integral_const_mul,face_diagonal]
    unfold coefficient weighted
    push_cast
    have den : (N:ℂ)+N+2≠0 := by exact_mod_cast (by omega : N+N+2≠0)
    have den' : (N:ℂ)+1≠0 := by exact_mod_cast (by omega : N+1≠0)
    rw [show (N:ℂ)+N+2=2*((N:ℂ)+1) by ring]
    field_simp [Real.pi_pos.ne',den'] <;> ring
  · intro jk h
    have off : N≠jk.1 ∨ N≠jk.2 := by
      by_contra! eq
      exact h (Prod.ext eq.1.symm eq.2.symm)
    simp only [summand,integral_const_mul,face_zero off,mul_zero]
end BidiscMonomialProjection
