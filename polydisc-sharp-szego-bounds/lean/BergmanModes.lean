import DiskBergman
import OrthogonalMonomials
noncomputable section
open Set MeasureTheory Filter Complex Function Metric
open scoped ENNReal ComplexConjugate Topology
namespace PolydiscBergman
open PolydiscMoments BidiscOrthogonality

theorem disk_support : ∀ᵐ w∂disk,‖w‖<1 := by
  exact (ae_restrict_mem (μ:=volume) (s:=ball (0:ℂ) 1) measurableSet_ball).mono (fun _ h=>mem_ball_zero_iff.mp h)

theorem mixed_cont (a b:ℕ) : Continuous (mixed a b) := by unfold mixed;fun_prop

theorem mixed_size (a b:ℕ) {w:ℂ} (h:‖w‖≤1) : ‖mixed a b w‖≤1 := by
  simp only [mixed,norm_mul,RCLike.norm_conj,norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) h)

theorem mixed_moment (a b:ℕ) :
    (∫ w,mixed a b w ∂disk)=if a=b then (Real.pi:ℂ)/((a:ℂ)+1) else 0 := by
  split_ifs with h
  · subst b
    have eq(w:ℂ):mixed a a w = ((‖w‖^(2*a):ℝ):ℂ) := by
      unfold mixed
      rw [Complex.mul_conj,←Complex.sq_norm,norm_pow,←pow_mul,mul_comm a 2]
    simp_rw [eq]
    rw [integral_complex_ofReal]
    change ((∫ w:ℂ in ball 0 1,‖w‖^(2*a):ℝ):ℂ)=_
    rw [BidiscMoments.disc_moment];push_cast;rfl
  · exact disc_zero h

theorem bergman_mixed (a b:ℕ) {z:ℂ} (hz:‖z‖<1) :
    bergman (mixed a b) z = if b≤a then (((a-b+1:ℕ):ℂ)/((a:ℂ)+1))*z^(a-b) else 0 := by
  let c(k:ℕ):ℂ := (Real.pi:ℂ)⁻¹*(k+1:ℕ)*z^k
  let F(k:ℕ)(w:ℂ) := c k * mixed a (b+k) w
  have fi(k:ℕ):Integrable (F k) disk :=
    Integrable.of_bound ((continuous_const.mul (mixed_cont a (b+k))).aestronglyMeasurable) ‖c k‖
      (disk_support.mono (fun w hw=>by
        change ‖c k*mixed a (b+k) w‖≤‖c k‖
        rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (mixed_size _ _ hw.le)))
  have summand(k:ℕ):‖c k‖=Real.pi⁻¹*((k+1:ℕ):ℝ)*‖z‖^k:=by
    rw [show c k=(Real.pi:ℂ)⁻¹*((k+1:ℕ):ℂ)*z^k by rfl,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have si:Summable (fun k:ℕ=>∫ w,‖F k w‖ ∂disk):=by
    have g:=hasSum_choose_mul_geometric_of_norm_lt_one 1
      (r:=‖z‖) (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hz)
    have sum:Summable (fun k:ℕ=>Real.pi⁻¹*((k+1:ℕ):ℝ)*‖z‖^k*(disk.real univ)) := by
      simpa only [Nat.choose_one_right,mul_assoc] using (g.summable.mul_left Real.pi⁻¹).mul_right (disk.real univ)
    apply Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ sum
    intro k
    calc
      _ ≤ ∫ _w:ℂ,‖c k‖ ∂disk := by
        apply integral_mono_ae (fi k).norm (integrable_const _)
        filter_upwards [disk_support] with w hw
        change ‖c k*mixed a (b+k) w‖≤‖c k‖
        rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (mixed_size _ _ hw.le)
      _ = _ := by rw [integral_const,summand];simp only [smul_eq_mul];ring
  have hv:∀ᵐ w∂disk,HasSum (fun k=>F k w) (complexKernel z w*mixed a b w) := by
    filter_upwards [disk_support] with w hw
    have hwz:‖z*conj w‖<1 := by
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt hz
    have v:=(hasSum_choose_mul_geometric_of_norm_lt_one 1 hwz).mul_left ((Real.pi:ℂ)⁻¹*mixed a b w)
    convert v using 1
    · funext k
      simp only [F,c,mixed,Nat.choose_one_right,pow_add,map_mul,map_pow,mul_pow]
      ring
    · unfold complexKernel;ring
  have H:=hasSum_integral_of_summable_integral_norm fi si
  have L:(∫ w,∑' k,F k w ∂disk)=bergman (mixed a b) z :=
    integral_congr_ae (hv.mono (fun w hw=>hw.tsum_eq))
  rw [L] at H
  have term(k:ℕ):(∫ w,F k w ∂disk) = if a=b+k then c k*((Real.pi:ℂ)/((a:ℂ)+1)) else 0 := by
    change (∫ w,c k*mixed a (b+k) w ∂disk)=_
    rw [integral_const_mul,mixed_moment];split_ifs <;> simp
  simp only [term] at H
  split_ifs with ba
  · have kiv:a=b+(a-b):=by omega
    have sum:=hasSum_single (f:=fun k:ℕ=>if a=b+k then c k*((Real.pi:ℂ)/((a:ℂ)+1)) else 0) (a-b) (by
      intro k hk;apply ite_eq_right;omega)
    rw [ite_eq_left kiv] at sum
    rw [H.unique sum]
    unfold c
    field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_pos.ne']
  · have ident(k:ℕ):¬a=b+k:=by omega
    simp only [ite_eq_right (ident _)] at H
    exact H.unique hasSum_zero
end PolydiscBergman
