import CauchyAdjoint
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def dualTest (p:ℝ)(z:ℂ):ℂ:=z*(‖z‖^(p-2):ℝ)
theorem test_cont {p:ℝ}(hp:2≤p):Continuous (dualTest p):=
  continuous_id.mul (Complex.continuous_ofReal.comp (continuous_norm.rpow_const (fun _=>Or.inr (by linarith))))
theorem test_norm {p:ℝ}(hp:2≤p)(z:ℂ):‖dualTest p z‖=‖z‖^(p-1):=by
  unfold dualTest;rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have eq:p-1=(p-2)+1:=by ring
  rw [eq,Real.rpow_add_of_nonneg (norm_nonneg z) (by linarith) (by norm_num),Real.rpow_one,mul_comm]
theorem test_pair {p:ℝ}(hp:2≤p)(z:ℂ):z*conj (dualTest p z)=((‖z‖^p:ℝ):ℂ):=by
  unfold dualTest;rw [map_mul,Complex.conj_ofReal,←mul_assoc,Complex.mul_conj',←ofReal_pow,←ofReal_mul];congr 1
  calc ‖z‖^2*‖z‖^(p-2)=‖z‖^((2:ℝ)+(p-2)):=by rw [Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by linarith),Real.rpow_two]
       _ = _:=by ring_nf

def size (p:ℝ)(f:Angle→ℂ):ℝ:=(∫v,‖f v‖^p ∂circleHaar)^p⁻¹
theorem size_nonneg (p:ℝ)(f:Angle→ℂ):0≤size p f:=Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _
theorem size_eq {p:ℝ}(hp:0<p){f:Angle→ℂ}(hi:MemLp f (ENNReal.ofReal p) circleHaar):
    eLpNorm f (ENNReal.ofReal p) circleHaar=ENNReal.ofReal (size p f):=by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hi,ENNReal.toReal_ofReal hp.le];rfl

theorem size_test {p q:ℝ}(hp:2≤p)(hq:p.HolderConjugate q)(G:Angle→ℂ):
    size q (fun u=>dualTest p (G u))=(size p G)^(p-1):=by
  have C:(p-1)*q=p:=by rw [←hq.div_conj_eq_sub_one];field_simp [hq.symm.ne_zero]
  have C':p⁻¹*(p-1)=q⁻¹:=by rw [←hq.div_conj_eq_sub_one];field_simp [hq.ne_zero,hq.symm.ne_zero]
  unfold size;simp_rw [test_norm hp,←Real.rpow_mul (norm_nonneg _),C]
  rw [←Real.rpow_mul (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)),C']

theorem dual_bound {p q C:ℝ}(hp:2≤p)(hq:p.HolderConjugate q)(cn:0≤C)
    {f G:Angle→ℂ}(fi:MemLp f (ENNReal.ofReal p) circleHaar)(gc:Continuous G)
    (paired:∀h:Angle→ℂ,Continuous h→∃k:Angle→ℂ, MemLp k (ENNReal.ofReal q) circleHaar ∧
       (∫u,G u*conj (h u) ∂circleHaar)=(∫u,f u*conj (k u) ∂circleHaar) ∧
       size q k≤C*size q h):
    size p G≤C*size p f:=by
  let h(u:Angle):=dualTest p (G u)
  obtain ⟨k,ki,pair,bound⟩:=paired h ((test_cont hp).comp gc)
  have t:‖∫u,G u*conj (h u) ∂circleHaar‖=∫u,‖G u‖^p ∂circleHaar:=by
    simp only [h,test_pair hp,integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun u=>Real.rpow_nonneg (norm_nonneg (G u)) p))]
  have rhs:=norm_integral_le_integral_norm (μ:=circleHaar) (fun u=>f u*conj (k u))
  simp only [norm_mul,RCLike.norm_conj] at rhs
  have holder: (∫u,‖f u‖*‖k u‖ ∂circleHaar)≤size p f*size q k:=by
    simpa only [size,one_div] using integral_mul_norm_le_Lp_mul_Lq hq fi ki
  rw [←pair,t] at rhs
  have mom:(size p G)^p=(∫u,‖G u‖^p ∂circleHaar):=Real.rpow_inv_rpow (integral_nonneg (fun u=>Real.rpow_nonneg (norm_nonneg _) _)) hq.ne_zero
  have comp: (size p G)^p≤(C*size p f)*(size p G)^(p-1):=by
    rw [mom,←size_test hp hq];exact (rhs.trans holder).trans ((mul_le_mul_of_nonneg_left bound (size_nonneg ..)).trans_eq (by dsimp [h];ring))
  rcases eq_or_lt_of_le (size_nonneg p G) with zero|pos
  · rw [←zero];exact mul_nonneg cn (size_nonneg ..)
  have split:(size p G)^p=size p G*(size p G)^(p-1):=by
    calc (size p G)^p=(size p G)^((p-1)+1):=congrArg ((size p G)^·) (by ring)
         _ = _:=by rw [Real.rpow_add pos,Real.rpow_one,mul_comm]
  rw [split] at comp
  exact (le_of_mul_le_mul_right comp (Real.rpow_pos_of_pos pos _))

end CauchyLp
