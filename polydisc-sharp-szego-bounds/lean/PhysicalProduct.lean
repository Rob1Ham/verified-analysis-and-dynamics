import ProductIteration
import BergmanProjection

noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscProduct
open CauchyLp PolydiscMoments PolydiscBergman
local instance (d:ℕ) : IsFiniteMeasure (remainingDisks d) := by unfold remainingDisks;infer_instance
variable {I:Type*} {d:ℕ} {p:ℝ}
abbrev M (d:ℕ) := (Fin (d+1) → ℂ) × BidiscPoint
abbrev productMeasure (d:ℕ) := (remainingDisks (d+1)).prod (surface 2)

def discAmplitude {P:ℝ≥0∞} (c:I→ℂ)(f:Fin (d+1)→I→DiskLp P)(i:I)(x:Fin (d+1)→ℂ) :=
  c i*∏ l,f l i (x l)
def productData {P:ℝ≥0∞} (s:Finset I) (c:I→ℂ) (f:Fin (d+1)→I→DiskLp P) (u:I→SurfaceLp P) :=
  tensorSum s (discAmplitude c f) u

theorem amplitude_meas {P:ℝ≥0∞} (c:I→ℂ) (f:Fin (d+1)→I→DiskLp P) (i:I) :
    Measurable (discAmplitude c f i) := by
  apply measurable_const.mul
  exact Finset.univ.measurable_fun_prod fun l _ => (Lp.stronglyMeasurable (f l i)).measurable.comp (measurable_pi_apply l)

theorem product_split {P:ℝ≥0∞} (s:Finset I) (c:I→ℂ) (f:Fin (d+1)→I→DiskLp P) (u:I→SurfaceLp P) (y:BidiscPoint) (x:Fin (d+1)→ℂ) :
    productData s c f u (x,y)=separated (fun _=>disk) s (fun i=>c i*u i y) f x := by
  unfold productData tensorSum discAmplitude separated
  apply Finset.sum_congr rfl;intro i _;ring

theorem exponent_power {X:Type*} [MeasurableSpace X] {μ:Measure X} {f:X→ℂ} (mf:Measurable f) (hp:0<p) :
    eLpNorm f (ENNReal.ofReal p) μ ^p = ∫⁻ x,‖f x‖ₑ^p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top mf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,←ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]

theorem physical_product_bound (hp:1<p) [Fact (1≤ENNReal.ofReal p)] (s:Finset I) (c:I→ℂ)
    (f:Fin (d+1)→I→DiskLp (ENNReal.ofReal p)) (u:I→SurfaceLp (ENNReal.ofReal p)) :
    eLpNorm (productData s c (fun l i=>diskOperator p hp (f l i)) (fun i=>boundedSzego p hp (u i))) (ENNReal.ofReal p) (productMeasure d) ≤
      (ENNReal.ofReal (16384*(max p (p/(p-1)))^2) * (ENNReal.ofReal (4*(p+p/(p-1))))^(d+1)) *
      eLpNorm (productData s c f u) (ENNReal.ofReal p) (productMeasure d) := by
  let F(l:Fin (d+1))(i:I):=diskOperator p hp (f l i)
  let D:=4*(p+p/(p-1))
  let K:ℝ≥0∞:=(ENNReal.ofReal D)^(d+1)
  let P:=ENNReal.ofReal p
  have pos:0<p:=zero_lt_one.trans hp
  have D0:0≤D:=mul_nonneg (by norm_num) (add_nonneg pos.le (div_nonneg pos.le (sub_nonneg.mpr hp.le)))
  have mm(v:Fin (d+1)→I→DiskLp P):Measurable (productData s c v u) := tensor_meas s (amplitude_meas c v) u
  have sv(y:BidiscPoint)(v:Fin (d+1)→I→DiskLp P):
    Measurable (separated (fun _=>disk) s (fun i=>c i*u i y) v):=by
    unfold separated
    exact s.measurable_fun_sum (fun i _=>measurable_const.mul (Finset.univ.measurable_fun_prod fun l _=>
      (Lp.stronglyMeasurable (v l i)).measurable.comp (measurable_pi_apply l)))
  have single(y:BidiscPoint):
       (∫⁻ x,‖productData s c F u (x,y)‖ₑ^p ∂remainingDisks (d+1)) ≤
       K^p*(∫⁻ x,‖productData s c f u (x,y)‖ₑ^p ∂remainingDisks (d+1)) := by
    have b:=all_axes (fun _:Fin (d+1)=>disk) pos (fun _=>diskOperator p hp) (fun _=>D)
      (fun _=>D0) (fun _=>disk_operator_bound hp) s (fun i=>c i*u i y) f
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at b
    have raised:=ENNReal.rpow_le_rpow b pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ pos.le,exponent_power (sv y F) pos,exponent_power (sv y f) pos] at raised
    simpa only [product_split,remainingDisks,K] using raised
  have integral_eq(v:Fin (d+1)→I→DiskLp P):
      (∫⁻ xy,‖productData s c v u xy‖ₑ^p ∂productMeasure d) =
      ∫⁻ y,(∫⁻ x,‖productData s c v u (x,y)‖ₑ^p ∂remainingDisks (d+1)) ∂surface 2 :=
    lintegral_prod_symm _ ((mm v).eNorm.pow_const p).aemeasurable
  have kfin:K^p≠∞ := (ENNReal.rpow_lt_top_of_nonneg pos.le (by dsimp [K];finiteness)).ne
  have whole:=lintegral_mono (μ:=surface 2) single
  rw [lintegral_const_mul' _ _ kfin,←integral_eq,←integral_eq] at whole
  rw [←exponent_power (mm F) pos,←exponent_power (mm f) pos,←ENNReal.mul_rpow_of_nonneg _ _ pos.le] at whole
  have diskBound: eLpNorm (productData s c F u) P (productMeasure d) ≤ K*eLpNorm (productData s c f u) P (productMeasure d) :=
    (ENNReal.rpow_le_rpow_iff pos).mp whole
  apply (product_surface_bound (d+1) hp s (amplitude_meas c F) u).trans
  exact (mul_le_mul_of_nonneg_left diskBound zero_le).trans_eq (mul_assoc _ _ _).symm
end PolydiscProduct
