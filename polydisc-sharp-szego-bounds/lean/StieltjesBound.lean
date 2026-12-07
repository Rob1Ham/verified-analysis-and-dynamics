import PositiveSchur
import RadialWeights
noncomputable section
open Set Real MeasureTheory Filter Function Topology
open scoped ENNReal
namespace PositiveBidisc

def radialK(t u:ℝ):ℝ≥0∞:=ENNReal.ofReal (1/(t+u))
def radialW(p q t:ℝ):ℝ≥0∞:=ENNReal.ofReal ((if 0<t then t else 1)^(-1/(p*q)))

theorem radialW_pos(p q t:ℝ):0<radialW p q t:=by
  apply ENNReal.ofReal_pos.mpr;apply Real.rpow_pos_of_pos;split <;> positivity

theorem radialW_power {p q t:ℝ}(pq:p.HolderConjugate q)(tp:0<t):
    radialW p q t^q=ENNReal.ofReal (t^(-1/p)):=by
  unfold radialW;rw [if_pos tp,ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos tp _),←Real.rpow_mul tp.le]
  congr 2
  field_simp [pq.ne_zero,pq.symm.ne_zero]

theorem radialW_symm (p q t:ℝ):radialW p q t=radialW q p t:=by unfold radialW;rw [mul_comm p q]

theorem radial_row {p q:ℝ}(pq:p.HolderConjugate q):∀ᵐ t∂unitRadial,
    (∫⁻u,radialK t u*radialW p q u^q ∂unitRadial)≤ENNReal.ofReal (p+q)*radialW p q t^q:=by
  have support:∀ᵐ u∂unitRadial,u∈Ioc (0:ℝ) 1:=ae_restrict_mem measurableSet_Ioc
  filter_upwards [support] with t ht
  have ap:0<1/p:=one_div_pos.mpr pq.pos
  have au:1/p<1:=(div_lt_one pq.pos).2 pq.lt
  obtain ⟨integ,bound⟩:=weight_integral ht.1 ht.2 ap au
  have nn:0≤ᵐ[unitRadial] profile t (1/p):=by filter_upwards [support] with u hu;dsimp [profile];positivity [hu.1,ht.1]
  have integral:(∫⁻u,radialK t u*radialW p q u^q ∂unitRadial)=ENNReal.ofReal (∫u,profile t (1/p) u ∂unitRadial):=by
    rw [ofReal_integral_eq_lintegral_ofReal integ nn]
    apply lintegral_congr_ae
    filter_upwards [support] with u hu
    rw [radialW_power pq hu.1,radialK,←ENNReal.ofReal_mul (by positivity [ht.1,hu.1])]
    congr 1
    unfold profile
    rw [neg_div,div_eq_mul_one_div (u^(-(1/p)))];ring
  have coeff:1/(1-1/p)+1/(1/p)=p+q:=by simp only [one_div,pq.one_sub_inv,inv_inv];ring
  rw [integral,radialW_power pq ht.1,←ENNReal.ofReal_mul (by linarith only [pq.pos,pq.symm.pos])]
  apply ENNReal.ofReal_le_ofReal
  simpa only [coeff,neg_div] using bound

/-- The radial Stieltjes integral after angular integration, before the
factor (1-u) is inserted for disk area. -/
theorem stieltjes_power {p q:ℝ}(pq:p.HolderConjugate q)(f:ℝ→ℝ≥0∞)(mf:Measurable f):
   (∫⁻t,(∫⁻u,radialK t u*f u ∂unitRadial)^p ∂unitRadial)≤ENNReal.ofReal (p+q)^p*(∫⁻u,f u^p ∂unitRadial):=by
  have mk:Measurable (uncurry radialK):=by unfold uncurry radialK;fun_prop
  have mw:Measurable (radialW p q):=by
    have ii:Measurable (fun t:ℝ=>if 0<t then t else 1):=measurable_id.ite measurableSet_Ioi measurable_const
    exact ENNReal.measurable_ofReal.comp (ii.pow_const _)
  apply schur_power unitRadial radialK mk _ f mw mf (fun x=>(radialW_pos p q x).ne') (fun x=>ENNReal.ofReal_ne_top) pq _ (radial_row pq)
  have other:=radial_row pq.symm
  filter_upwards [other] with y hy
  simpa only [radialW_symm q p,radialK,add_comm y,add_comm q p] using hy

end PositiveBidisc
