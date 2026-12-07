import PositiveCauchy
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal
namespace CauchyLp
set_option maxHeartbeats 1200000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def smoothed (r:ℝ)(f:Angle→ℂ)(u:Angle):ℂ:=integralAt f ((r:ℂ)*fourier 1 u)

theorem smoothed_continuous {f:Angle→ℂ}(fi:Integrable f circleHaar){r:ℝ}(hr:r∈Ico 0 1):
    Continuous (smoothed r f):=by
  apply (show ContinuousOn (integralAt f) (ball (0:ℂ) 1) from
    fun z hz=>(pole_analytic fi (mem_ball_zero_iff.mp hz)).continuousAt.continuousWithinAt).comp_continuous
  · exact continuous_const.mul (fourier 1).continuous
  · intro u;apply mem_ball_zero_iff.mpr;simpa [norm_mul,Circle.norm_coe,Real.norm_of_nonneg hr.1] using hr.2

theorem positive_norm {f:Angle→ℝ}{p r:ℝ}(hp:1<p)(pu:p≤2)(hr:r∈Ico 0 1)
    (hf:MemLp f (ENNReal.ofReal p) circleHaar)(fn:∀v,0≤f v):
    eLpNorm (smoothed r (fun v=>(f v:ℂ))) (ENNReal.ofReal p) circleHaar ≤
      ENNReal.ofReal (8/(p-1))*eLpNorm f (ENNReal.ofReal p) circleHaar:=by
  have pp:0<p:=by linarith
  have pi:1≤ENNReal.ofReal p:=by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have fi:=hf.integrable pi
  have eq(v:Angle):‖f v‖=f v:=Real.norm_of_nonneg (fn v)
  have fp:=hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr pp) ENNReal.ofReal_ne_top
  simp only [eq,ENNReal.toReal_ofReal pp.le] at fp
  have h:=positive_circle hp pu hr fi fp (Eventually.of_forall fn)
  have sc:=smoothed_continuous (Complex.ofRealCLM.integrable_comp fi) hr
  have mem:MemLp (smoothed r (fun v=>(f v:ℂ))) (ENNReal.ofReal p) circleHaar:=
    sc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr pp) ENNReal.ofReal_ne_top mem,
    MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr pp) ENNReal.ofReal_ne_top hf,
    ←ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.toReal_ofReal pp.le,eq]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ ((8/(p-1))^p*(∫v,f v^p ∂circleHaar))^p⁻¹:=Real.rpow_le_rpow
         (integral_nonneg (fun v=>Real.rpow_nonneg (norm_nonneg _) _)) h (inv_nonneg.mpr pp.le)
       _ = _:=by rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (integral_nonneg (fun v=>Real.rpow_nonneg (fn v) _)),
         ←Real.rpow_mul (by positivity),mul_inv_cancel₀ pp.ne',Real.rpow_one]

def parts (z:ℂ):Fin 4→ℝ:=![(‖z‖+z.re)/2,(‖z‖-z.re)/2,(‖z‖+z.im)/2,(‖z‖-z.im)/2]
def phases:Fin 4→ℂ:=![1,-1,I,-I]
theorem split_input (z:ℂ):∑i:Fin 4,phases i*(parts z i:ℂ)=z:=by
  rw [Fin.sum_univ_four];apply Complex.ext <;> simp [phases,parts] <;> ring
theorem part_bounds (z:ℂ)(i:Fin 4):0≤parts z i ∧ parts z i≤‖z‖:=by
  have lr:=neg_le_of_abs_le (Complex.abs_re_le_norm z)
  have li:=neg_le_of_abs_le (Complex.abs_im_le_norm z)
  have ur:=Complex.re_le_norm z
  have ui:=Complex.im_le_norm z
  fin_cases i <;> simp [parts] <;> constructor <;> linarith
theorem part_cont (i:Fin 4):Continuous (fun z:ℂ=>parts z i):=by
  fin_cases i <;> simp [parts] <;> fun_prop

theorem complex_norm {f:Angle→ℂ}{p r:ℝ}(hp:1<p)(pu:p≤2)(hr:r∈Ico 0 1)
    (hf:MemLp f (ENNReal.ofReal p) circleHaar):
    eLpNorm (smoothed r f) (ENNReal.ofReal p) circleHaar ≤
      4*ENNReal.ofReal (8/(p-1))*eLpNorm f (ENNReal.ofReal p) circleHaar:=by
  let P:=ENNReal.ofReal p
  let A:=ENNReal.ofReal (8/(p-1))
  let g(i:Fin 4)(v:Angle):=parts (f v) i
  let lift(i:Fin 4)(v:Angle):=(g i v:ℂ)
  have pi:1≤P:=by dsimp [P];exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have gm (i):AEStronglyMeasurable (g i) circleHaar:=(part_cont i).comp_aestronglyMeasurable hf.aestronglyMeasurable
  have gb(i)(v:Angle):‖g i v‖≤‖f v‖:=by rw [Real.norm_of_nonneg (part_bounds _ _).1];exact (part_bounds _ _).2
  have gmem(i):MemLp (g i) P circleHaar:=hf.of_le (gm i) (Eventually.of_forall (gb i))
  have li(i):Integrable (lift i) circleHaar:=Complex.ofRealCLM.integrable_comp ((gmem i).integrable pi)
  have split:smoothed r f=∑i:Fin 4,phases i • smoothed r (lift i):=by
    funext u
    have zu:‖(r:ℂ)*fourier (T:=2*Real.pi) 1 u‖<1:=by simpa [norm_mul,Circle.norm_coe,Real.norm_of_nonneg hr.1] using hr.2
    change (∫v,poleKernel _ v*f v ∂circleHaar)=_
    conv_lhs => enter [2,v];rw [←split_input (f v),Finset.mul_sum]
    rw [integral_finsetSum]
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl;intro i _
      rw [smoothed,integralAt,←integral_const_mul];apply integral_congr_ae;filter_upwards with v;dsimp [lift,g];ring
    · intro i _;convert (pole_integrable (li i) zu).const_mul (phases i) using 1
      funext v;dsimp [lift,g];ring
  rw [split]
  apply (eLpNorm_sum_le pi).trans
  calc (∑i:Fin 4,eLpNorm (phases i • smoothed r (lift i)) P circleHaar)
      ≤∑_:Fin 4,A*eLpNorm f P circleHaar:=by
        apply Finset.sum_le_sum;intro i _
        have unit:‖phases i‖ₑ=1:=by rw [←ofReal_norm];fin_cases i <;> simp [phases]
        rw [eLpNorm_const_smul,unit,one_mul]
        apply (positive_norm hp pu hr (gmem i) (fun v=>(part_bounds _ _).1)).trans
        exact mul_le_mul_of_nonneg_left (eLpNorm_mono_ae (gm i) (Eventually.of_forall (gb i))) (by positivity)
       _ = _:=by simp [A,P];ring

end CauchyLp
