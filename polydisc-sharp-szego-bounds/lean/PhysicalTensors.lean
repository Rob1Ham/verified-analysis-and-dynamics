import SurfaceFibres

noncomputable section
open Set MeasureTheory Filter Function Complex
open scoped ENNReal
namespace PolydiscProduct
open CauchyLp PolydiscMoments

variable {X Y Z I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {η : Measure Z}

def tensorSum {P : ℝ≥0∞} (s:Finset I) (a:I→X→ℂ) (f:I→Lp ℂ P ν) (xy:X × Y) :=
  ∑ i∈s,a i xy.1*f i xy.2

theorem tensor_meas {P : ℝ≥0∞} (s:Finset I) {a:I→X→ℂ} (ha:∀i,Measurable (a i)) (f:I→Lp ℂ P ν) :
    Measurable (tensorSum s a f) := by
  unfold tensorSum
  exact s.measurable_fun_sum (fun i _=>( (ha i).comp measurable_fst).mul ((Lp.stronglyMeasurable (f i)).measurable.comp measurable_snd))

theorem tensor_slice {P : ℝ≥0∞} [Fact (1≤P)] (s:Finset I) (a:I→X→ℂ) (f:I→Lp ℂ P ν) (x:X) :
    (fun y=>tensorSum s a f (x,y))=ᵐ[ν] (∑ i∈s,a i x • f i : Lp ℂ P ν) := by
  have h:=(Lp.coeFn_finsetSum s (fun i=>a i x • f i)).trans
    (eventuallyEq_sum (s:=s) (fun i _=>Lp.coeFn_smul (a i x) (f i)))
  filter_upwards [h] with y hy
  rw [hy]
  simp [tensorSum,Finset.sum_apply]

theorem slice_moment {p:ℝ} (hp:0<p) [Fact (1≤ENNReal.ofReal p)] (s:Finset I) (a:I→X→ℂ)
    (f:I→Lp ℂ (ENNReal.ofReal p) ν) (x:X) :
    (∫⁻ y, ‖tensorSum s a f (x,y)‖ₑ^p ∂ν)=‖(∑ i∈s,a i x • f i : Lp ℂ (ENNReal.ofReal p) ν)‖ₑ^p := by
  let F := (∑ i∈s,a i x • f i : Lp ℂ (ENNReal.ofReal p) ν)
  rw [Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable F),ENNReal.toReal_ofReal hp.le,←ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]
  apply lintegral_congr_ae
  filter_upwards [tensor_slice s a f x] with y hy
  rw [hy]

theorem product_bound [SFinite ν] [SFinite η] {p:ℝ} (hp:0<p) [Fact (1≤ENNReal.ofReal p)]
    (T:Lp ℂ (ENNReal.ofReal p) ν →L[ℂ] Lp ℂ (ENNReal.ofReal p) η) {C:ℝ} (hC:0≤C)
    (hT:∀u,‖T u‖≤C*‖u‖) (s:Finset I) {a:I→X→ℂ} (ha:∀i,Measurable (a i))
    (f:I→Lp ℂ (ENNReal.ofReal p) ν) :
    eLpNorm (tensorSum s a (fun i=>T (f i))) (ENNReal.ofReal p) (μ.prod η) ≤
      ENNReal.ofReal C*eLpNorm (tensorSum s a f) (ENNReal.ofReal p) (μ.prod ν) := by
  let g:=fun i=>T (f i)
  have mf:=tensor_meas s ha f
  have mg:=tensor_meas s ha g
  let F(x:X):=∑ i∈s,a i x • f i
  have norm(x:X):‖T (F x)‖ₑ≤ENNReal.ofReal C*‖F x‖ₑ:=by
    simpa only [←ofReal_norm,←ENNReal.ofReal_mul hC] using (ENNReal.ofReal_le_ofReal (hT (F x)))
  have powers(x:X):
      (∫⁻ y,‖tensorSum s a g (x,y)‖ₑ^p ∂η) ≤ (ENNReal.ofReal C)^p*(∫⁻ y,‖tensorSum s a f (x,y)‖ₑ^p ∂ν) := by
    rw [slice_moment hp,slice_moment hp]
    have val:T (F x)=∑ i∈s,a i x • g i:=by simp [F,g]
    rw [←val,←ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow (norm x) hp.le
  have full := lintegral_mono (μ:=μ) powers
  have m:Measurable (fun x:X=>∫⁻ y,‖tensorSum s a f (x,y)‖ₑ^p ∂ν) := (mf.eNorm.pow_const p).lintegral_prod_right'
  rw [lintegral_const_mul _ m,←lintegral_prod _ (mg.eNorm.pow_const p).aemeasurable,
    ←lintegral_prod _ (mf.eNorm.pow_const p).aemeasurable] at full
  have raised:=ENNReal.rpow_le_rpow full (one_div_nonneg.mpr hp.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top mg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top mf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),←ENNReal.rpow_mul,mul_one_div_cancel hp.ne',ENNReal.rpow_one] at raised
  exact raised

theorem product_surface_bound (n:ℕ) {p:ℝ} (hp:1<p) [Fact (1≤ENNReal.ofReal p)]
    (s:Finset I) {a:I→(Fin n→ℂ)→ℂ} (ha:∀i,Measurable (a i)) (f:I→SurfaceLp (ENNReal.ofReal p)) :
    eLpNorm (tensorSum s a (fun i=>boundedSzego p hp (f i))) (ENNReal.ofReal p) ((remainingDisks n).prod (surface 2)) ≤
    ENNReal.ofReal (16384*(max p (p/(p-1)))^2)*eLpNorm (tensorSum s a f) (ENNReal.ofReal p) ((remainingDisks n).prod (surface 2)) := by
  rw [←cost_as_max hp]
  exact product_bound (zero_lt_one.trans hp) (boundedSzego p hp) (projection_cost_nonneg hp) (bounded_szego_norm p hp) s ha f

end PolydiscProduct
