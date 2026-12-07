import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Filter Function
open scoped ENNReal
namespace PositiveBidisc

/-- The weighted integral inequality in power form. The row and column estimates
are later evaluated at the concrete Stieltjes kernel with surface radial weights. -/
theorem schur_power {α:Type*}[MeasurableSpace α](μ:Measure α)[SFinite μ]
    (k:α→α→ℝ≥0∞)(joint:Measurable (uncurry k)) (w f:α→ℝ≥0∞)(hw:Measurable w)(hf:Measurable f)
    (nz:∀x,w x≠0)(fin:∀x,w x≠⊤){p q:ℝ}(pq:p.HolderConjugate q)(A:ℝ≥0∞)
    (row:∀ᵐ x∂μ,(∫⁻y,k x y*w y^q ∂μ)≤A*w x^q)
    (col:∀ᵐ y∂μ,(∫⁻x,k x y*w x^p ∂μ)≤A*w y^p):
    (∫⁻x,(∫⁻y,k x y*f y ∂μ)^p ∂μ)≤A^p*(∫⁻y,f y^p ∂μ):=by
  let g(x:α):=f x/w x
  have mg:Measurable g:=hf.div hw
  have mk(x:α):Measurable (k x):=joint.comp (measurable_const.prodMk measurable_id)
  have swap(y:α):Measurable (fun x=>k x y):=joint.comp (measurable_id.prodMk measurable_const)
  have cancel(x:α):g x*w x=f x:=by unfold g;rw [div_eq_mul_inv,mul_assoc,ENNReal.inv_mul_cancel (nz x) (fin x),mul_one]
  have win:0≤p/q:=div_nonneg pq.nonneg pq.symm.nonneg
  have expn:p/q+1=p:=by apply (eq_sub_iff_add_eq).mp;apply (div_eq_iff pq.symm.ne_zero).2;nlinarith only [pq.mul_eq_add]
  have factor(x:α):(A*w x^q)^(p/q)=A^(p/q)*w x^p:=by
    rw [ENNReal.mul_rpow_of_nonneg _ _ win,←ENNReal.rpow_mul,show q*(p/q)=p by field_simp [pq.symm.ne_zero]]
  have single:∀ᵐ x∂μ,(∫⁻y,k x y*f y ∂μ)^p≤A^(p/q)*(w x^p*(∫⁻y,k x y*g y^p ∂μ)):=by
    filter_upwards [row] with x r
    let ν:=μ.withDensity (k x)
    have z:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν pq (f:=g) (g:=w) mg.aemeasurable hw.aemeasurable
    have z':(∫⁻y,f y ∂ν)≤(∫⁻y,g y^p ∂ν)^(1/p)*(∫⁻y,w y^q ∂ν)^(1/q):=by simpa only [Pi.mul_apply,cancel] using z
    change (∫⁻y,f y ∂μ.withDensity (k x))≤_ at z'
    rw [lintegral_withDensity_eq_lintegral_mul μ (mk x) hf] at z'
    change _≤(∫⁻y,g y^p ∂μ.withDensity (k x))^(1/p)*(∫⁻y,w y^q ∂μ.withDensity (k x))^(1/q) at z'
    rw [lintegral_withDensity_eq_lintegral_mul μ (mk x) (mg.pow_const p),lintegral_withDensity_eq_lintegral_mul μ (mk x) (hw.pow_const q)] at z'
    have zpow:=ENNReal.rpow_le_rpow z' pq.nonneg
    rw [ENNReal.mul_rpow_of_nonneg _ _ pq.nonneg,←ENNReal.rpow_mul,←ENNReal.rpow_mul,one_div_mul_cancel pq.ne_zero,ENNReal.rpow_one,show (1/q)*p=p/q by ring] at zpow
    have a:=ENNReal.rpow_le_rpow r win
    rw [factor] at a
    exact zpow.trans ((mul_le_mul_of_nonneg_left a zero_le).trans_eq (by ac_rfl))
  let B(x y:α):=w x^p*k x y*g y^p
  have bm:Measurable (uncurry B):=((hw.comp measurable_fst).pow_const p |>.mul joint).mul ((mg.comp measurable_snd).pow_const p)
  have intmeas:Measurable (fun x=>∫⁻y,k x y*g y^p ∂μ):=(joint.mul ((mg.comp measurable_snd).pow_const p)).lintegral_prod_right'
  have outside:=lintegral_mono_ae single
  have wm:Measurable (fun x=>w x^p*(∫⁻y,k x y*g y^p ∂μ)):= (hw.pow_const p).mul intmeas
  rw [lintegral_const_mul _ wm] at outside
  have inner(x:α):w x^p*(∫⁻y,k x y*g y^p ∂μ)=∫⁻y,B x y ∂μ:=by
    have m:Measurable (fun y=>k x y*g y^p):=(mk x).mul (mg.pow_const p)
    rw [←lintegral_const_mul _ m];apply lintegral_congr;intro y;unfold B;ac_rfl
  have inner'(y:α):(∫⁻x,B x y ∂μ)=(∫⁻x,k x y*w x^p ∂μ)*g y^p:=by
    have m:Measurable (fun x=>k x y*w x^p):=(swap y).mul (hw.pow_const p)
    rw [←lintegral_mul_const _ m];apply lintegral_congr;intro x;unfold B;ac_rfl
  have exch:(∫⁻x,w x^p*(∫⁻y,k x y*g y^p ∂μ) ∂μ)=(∫⁻y,(∫⁻x,k x y*w x^p ∂μ)*g y^p ∂μ):=by
    simp_rw [inner];rw [lintegral_lintegral_swap bm.aemeasurable];simp_rw [inner']
  have bound:(∫⁻y,(∫⁻x,k x y*w x^p ∂μ)*g y^p ∂μ)≤∫⁻y,A*f y^p ∂μ:=by
    apply lintegral_mono_ae
    filter_upwards [col] with y h
    apply (mul_le_mul_of_nonneg_right h zero_le).trans_eq
    rw [mul_assoc,←ENNReal.mul_rpow_of_nonneg _ _ pq.nonneg,mul_comm (w y),cancel]
  rw [exch] at outside
  rw [lintegral_const_mul _ (hf.pow_const p)] at bound
  apply outside.trans ((mul_le_mul_of_nonneg_left bound zero_le).trans_eq ?_)
  have expA:A^(p/q)*A=A^p:=calc
    _=A^(p/q)*A^(1:ℝ):=by rw [ENNReal.rpow_one]
    _=A^(p/q+1):=(ENNReal.rpow_add_of_nonneg _ _ win zero_le_one).symm
    _=A^p:=by rw [expn]
  rw [←mul_assoc,expA]

end PositiveBidisc
