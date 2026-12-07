import TorusSymmetry
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem radial_comparison {a t τ:ℝ}(ha:a∈Ico 0 1)(e:0<t+τ)(tbelow:t≤1-a)(τbelow:τ≤1-a):
    1/(1-a^2)≤2/(t+τ):=by
  apply (div_le_div_iff₀ (radial_gap ha) e).mpr
  nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2.le)]

theorem torus_level_estimate {r a t τ p:ℝ}(hr:r∈Ico 0 1)(ha:a∈Ico 0 1)(pos:0<t+τ)(hp:1<p)
    (gain:(t≤1-a ∧ τ≤1-a) ∨ (t≤1-r ∧ τ≤1-r)) {f:AnglePair→ℂ}(cf:Continuous f):
    eLpNorm (fixedTorus r a f) (ENNReal.ofReal p) (circleHaar.prod circleHaar)≤
      ENNReal.ofReal ((1024*exponentLoss p/Real.pi^2)/(t+τ))*
        eLpNorm f (ENNReal.ofReal p) (circleHaar.prod circleHaar):=by
  have factor:0≤512*exponentLoss p/Real.pi^2:=div_nonneg (mul_nonneg (by norm_num) (loss_pos hp).le) (sq_nonneg _)
  have conv{b:ℝ}(hb:b∈Ico 0 1)(g:t≤1-b ∧ τ≤1-b):
      512*exponentLoss p/(Real.pi^2*(1-b^2))≤(1024*exponentLoss p/Real.pi^2)/(t+τ):=by
    calc _=(512*exponentLoss p/Real.pi^2)*(1/(1-b^2)):=by field_simp [Real.pi_ne_zero,(radial_gap hb).ne']
         _≤(512*exponentLoss p/Real.pi^2)*(2/(t+τ)):=mul_le_mul_of_nonneg_left (radial_comparison hb pos g.1 g.2) factor
         _=_:=by ring
  rcases gain with ga|gr
  · exact (fixed_torus_norm hr ha hp cf).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (conv ha ga)) (by positivity))
  · exact (swapped_torus_norm hr ha hp cf).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (conv hr gr)) (by positivity))

theorem regular_same_face {ε t τ p:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)(hτ:τ∈Icc 0 1)(hp:1<p)
    {f:AnglePair→ℂ}(cf:Continuous f):
    eLpNorm (fixedTorus (1-ε) ((1-t)*(1-τ)) f) (ENNReal.ofReal p) (circleHaar.prod circleHaar)≤
      ENNReal.ofReal ((1024*exponentLoss p/Real.pi^2)/(t+τ))*
        eLpNorm f (ENNReal.ofReal p) (circleHaar.prod circleHaar):=by
  have r:1-ε∈Ico (0:ℝ) 1:=⟨sub_nonneg.mpr he.2,by linarith [he.1]⟩
  have g:(t≤1-(1-t)*(1-τ) ∧ τ≤1-(1-t)*(1-τ)):=⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.mpr ht.2)],by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hτ.2)]⟩
  have a:(1-t)*(1-τ)∈Ico (0:ℝ) 1:=⟨mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hτ.2),by linarith [ht.1,g.1]⟩
  exact torus_level_estimate r a (by linarith [ht.1,hτ.1]) hp (Or.inl g) cf

theorem regular_opposite_face {ε t τ p:ℝ}(he:ε∈Ioc 0 1)(ht:t∈Ioc 0 1)(hτ:τ∈Icc 0 1)(hp:1<p)
    {f:AnglePair→ℂ}(cf:Continuous f):
    eLpNorm (fixedTorus ((1-ε)*(1-τ)) (1-t) f) (ENNReal.ofReal p) (circleHaar.prod circleHaar)≤
      ENNReal.ofReal ((1024*exponentLoss p/Real.pi^2)/(t+τ))*
        eLpNorm f (ENNReal.ofReal p) (circleHaar.prod circleHaar):=by
  have d:(τ≤1-(1-ε)*(1-τ) ∧ ε≤1-(1-ε)*(1-τ)):=⟨by nlinarith [mul_nonneg he.1.le (sub_nonneg.mpr hτ.2)],by nlinarith [mul_nonneg hτ.1 (sub_nonneg.mpr he.2)]⟩
  have r:(1-ε)*(1-τ)∈Ico (0:ℝ) 1:=⟨mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr hτ.2),by linarith [he.1,d.2]⟩
  apply torus_level_estimate r ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩ (by linarith [ht.1,hτ.1]) hp _ cf
  rcases le_total τ t with s|s
  · left;simp [s]
  · right;exact ⟨s.trans d.1,d.1⟩

end CauchyLp
