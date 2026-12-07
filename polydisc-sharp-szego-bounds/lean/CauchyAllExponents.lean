import CircleDuality
noncomputable section
open Set Complex MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def exponentLoss (p:ℝ):ℝ:=max (1/(p-1)) (p-1)
theorem loss_pos {p:ℝ}(hp:1<p):0<exponentLoss p:=(sub_pos.mpr hp).trans_le (le_max_right ..)

theorem near_size {p r:ℝ}(hp:1<p)(pu:p≤2)(hr:r∈Ico 0 1)
    {f:Angle→ℂ}(hf:MemLp f (ENNReal.ofReal p) circleHaar):
    size p (smoothed r f)≤(32/(p-1))*size p f:=by
  have pp:0<p:=by linarith
  have pi:1≤ENNReal.ofReal p:=by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have c:=smoothed_continuous (hf.integrable pi) hr
  have m:MemLp (smoothed r f) (ENNReal.ofReal p) circleHaar:=c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bd:=complex_norm hp pu hr hf
  rw [size_eq pp m,size_eq pp hf] at bd
  have result:=ENNReal.toReal_mono (by finiteness) bd
  simp only [ENNReal.toReal_ofReal (size_nonneg ..),ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (show 0≤8/(p-1) by positivity)] at result
  exact result.trans_eq (by ring)

theorem smoothed_size {p r:ℝ}(hp:1<p)(hr:r∈Ico 0 1){f:Angle→ℂ}(hf:MemLp f (ENNReal.ofReal p) circleHaar):
    size p (smoothed r f)≤32*exponentLoss p*size p f:=by
  rcases le_total p 2 with pu|pl
  · apply (near_size hp pu hr hf).trans
    apply mul_le_mul_of_nonneg_right _ (size_nonneg ..)
    calc 32/(p-1)=32*(1/(p-1)):=by ring
         _ ≤ _:=by exact mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)
  let q:=p/(p-1)
  have hq:p.HolderConjugate q:=.conjExponent hp
  have ql:1<q:= (Real.holderConjugate_iff.mp hq.symm).1
  have qu:q≤2:=by unfold q;apply (div_le_iff₀ (sub_pos.mpr hp)).mpr;linarith
  have coeff:32/(q-1)=32*(p-1):=by dsimp [q];field_simp [ne_of_gt (sub_pos.mpr hp)];ring
  have pi:1≤ENNReal.ofReal p:=by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  refine dual_bound pl hq (mul_nonneg (by norm_num) (loss_pos hp).le) hf (smoothed_continuous (hf.integrable pi) hr) ?_
  intro h hc
  have hi:MemLp h (ENNReal.ofReal q) circleHaar:=hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have qi:1≤ENNReal.ofReal q:=by exact_mod_cast ENNReal.ofReal_le_ofReal ql.le
  have k:=smoothed_continuous (hi.integrable qi) hr
  refine ⟨smoothed r h,k.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),kernel_pairing (hf.integrable pi) (hi.integrable qi) hr,?_⟩
  apply (near_size ql qu hr hi).trans
  rw [coeff]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)) (size_nonneg ..)

theorem smoothed_all {p r:ℝ}(hp:1<p)(hr:r∈Ico 0 1){f:Angle→ℂ}(hf:MemLp f (ENNReal.ofReal p) circleHaar):
    eLpNorm (smoothed r f) (ENNReal.ofReal p) circleHaar≤ENNReal.ofReal (32*exponentLoss p)*eLpNorm f (ENNReal.ofReal p) circleHaar:=by
  have pi:1≤ENNReal.ofReal p:=by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have pp:0<p:=by linarith
  have c:=smoothed_continuous (hf.integrable pi) hr
  have m:MemLp (smoothed r f) (ENNReal.ofReal p) circleHaar:=c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [size_eq pp m,size_eq pp hf,←ENNReal.ofReal_mul (mul_nonneg (by norm_num) (loss_pos hp).le)]
  exact ENNReal.ofReal_le_ofReal (smoothed_size hp hr hf)

end CauchyLp
