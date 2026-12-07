import BergmanSchur

noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal ComplexConjugate
namespace PolydiscBergman
open CauchyLp PositiveBidisc PolydiscMoments
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem disk_lintegral (f:ℂ→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ z,f z ∂disk)=(arcScale:ℝ≥0∞)*(∫⁻ u,f (diskPolar u) ∂polarMeasure) := by
  rw [physical_disk_measure,lintegral_smul_measure,lintegral_map hf disk_polar_cont.measurable]
  rfl

theorem absolute_meas : Measurable (uncurry absolute) := by unfold uncurry absolute;fun_prop

def diskPositive (f : ℂ→ℝ≥0∞) (z:ℂ) :=
  ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w,absolute z w * f w ∂disk

theorem positive_meas {f : ℂ→ℝ≥0∞} (hf:Measurable f) : Measurable (diskPositive f) :=
  measurable_const.mul ((absolute_meas.mul (hf.comp measurable_snd)).lintegral_prod_right')

theorem pi_scale : ENNReal.ofReal Real.pi⁻¹*(arcScale:ℝ≥0∞)=2 := by
  have e : (arcScale:ℝ≥0∞)=ENNReal.ofReal (2*Real.pi) := by
    exact (ENNReal.ofReal_toReal (ENNReal.coe_ne_top (r:=arcScale))).symm
  rw [e]
  rw [←ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),show Real.pi⁻¹*(2*Real.pi)=2 by field_simp]
  norm_num

theorem polar_positive (f:ℂ→ℝ≥0∞) (hf:Measurable f) (x:Polar) :
    diskPositive f (diskPolar x)=2*(∫⁻ y,chartKernel x y*f (diskPolar y) ∂polarMeasure) := by
  unfold diskPositive
  rw [disk_lintegral (fun w:ℂ=>absolute (diskPolar x) w*f w) ((absolute_meas.comp (show Measurable (fun w:ℂ=>(diskPolar x,w)) from measurable_const.prodMk measurable_id)).mul hf),←mul_assoc,pi_scale]
  rfl

theorem disk_positive_bound {p q : ℝ} (pq:p.HolderConjugate q) (f:ℂ→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ z,(diskPositive f z)^p ∂disk) ≤ (4*ENNReal.ofReal (p+q))^p*(∫⁻ z,f z^p ∂disk) := by
  let g (y:Polar):=f (diskPolar y)
  have mg:Measurable g:=hf.comp disk_polar_cont.measurable
  let S (x:Polar):=∫⁻ y,chartKernel x y*g y ∂polarMeasure
  have ms:Measurable S:=(chart_measurable.mul (mg.comp measurable_snd)).lintegral_prod_right'
  have b:=polar_schur_power pq g mg
  rw [disk_lintegral _ ((positive_meas hf).pow_const p),disk_lintegral _ (hf.pow_const p)]
  simp_rw [polar_positive f hf,ENNReal.mul_rpow_of_nonneg _ _ pq.nonneg]
  change (arcScale:ℝ≥0∞)*(∫⁻ x,2^p*(S x)^p ∂polarMeasure) ≤ _
  rw [lintegral_const_mul _ (ms.pow_const p)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (show 0≤(2:ℝ≥0∞)^p from zero_le)) zero_le).trans_eq
  simp only [ENNReal.mul_rpow_of_nonneg _ _ pq.nonneg]
  have four : (4:ℝ≥0∞)^p=2^p*2^p := by
    rw [←ENNReal.mul_rpow_of_nonneg _ _ pq.nonneg];norm_num
  rw [four];ac_rfl

def complexKernel (z w:ℂ):ℂ := (Real.pi:ℂ)⁻¹ * ((1-z*conj w)^2)⁻¹
def bergman (f:ℂ→ℂ) (z:ℂ) := ∫ w,complexKernel z w*f w ∂disk

theorem complex_kernel_meas : Measurable (uncurry complexKernel) := by
  unfold uncurry complexKernel;fun_prop

theorem bergman_meas {f:ℂ→ℂ} (hf:Measurable f) : Measurable (bergman f) :=
  ((complex_kernel_meas.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable

theorem kernel_norm (z w:ℂ) : ‖complexKernel z w‖ₑ=ENNReal.ofReal Real.pi⁻¹ * absolute z w := by
  rw [←ofReal_norm,complexKernel,norm_mul,norm_inv,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  simp [absolute,one_div]

theorem envelope {f:ℂ→ℂ} (hf:Measurable f) (z:ℂ) :
    ‖bergman f z‖ₑ ≤ diskPositive (fun w=>‖f w‖ₑ) z := by
  apply (eNorm_integral_le_lintegral_eNorm _).trans_eq
  simp only [eNorm_mul,kernel_norm,mul_assoc]
  exact lintegral_const_mul (f:=fun w:ℂ=>absolute z w*‖f w‖ₑ) _ ((absolute_meas.comp (show Measurable (fun w:ℂ=>(z,w)) from measurable_const.prodMk measurable_id)).mul hf.eNorm)

theorem physical_lp_bound {p:ℝ} (hp:1<p) {f:ℂ→ℂ} (hf:Measurable f) :
    eLpNorm (bergman f) (ENNReal.ofReal p) disk ≤
      (4*ENNReal.ofReal (p+p/(p-1)))*eLpNorm f (ENNReal.ofReal p) disk := by
  have pq:=Real.HolderConjugate.conjExponent hp
  have pos:=pq.pos
  have power := (lintegral_mono fun z => ENNReal.rpow_le_rpow (envelope hf z) pos.le).trans
    (disk_positive_bound pq (fun z=>‖f z‖ₑ) hf.eNorm)
  have b:=ENNReal.rpow_le_rpow power (one_div_nonneg.mpr pos.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top (bergman_meas hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal pos.le]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr pos.le),←ENNReal.rpow_mul,mul_one_div_cancel pos.ne',ENNReal.rpow_one] at b
  exact b
end PolydiscBergman
