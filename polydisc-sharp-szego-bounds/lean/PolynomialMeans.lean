import SurfacePower
import Mathlib.Analysis.Complex.AbsMax

noncomputable section
open Complex Set MeasureTheory Filter Topology Metric
open scoped ENNReal Interval
namespace PolynomialMeans
open SurfacePower

theorem shift_integral {G:ℝ→ℝ} (hG:Function.Periodic G (2*Real.pi)) (s:ℝ) :
    (∫ t,G (t+s) ∂ang)=∫ t,G t ∂ang := by
  change (∫ t in Ioc 0 (2*Real.pi),G (t+s))=∫ t in Ioc 0 (2*Real.pi),G t
  rw [←intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi),←intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi),
    intervalIntegral.integral_comp_add_right]
  simpa only [zero_add,add_comm s] using hG.intervalIntegral_add_eq s 0

theorem phase (s t:ℝ) : circle (s+t)=circle s*circle t := by unfold circle;push_cast;rw [add_mul,exp_add]
theorem period : Function.Periodic circle (2*Real.pi) := by
  intro s;rw [phase];simp [circle,exp_two_pi_mul_I]

variable {ι:Type*} [DecidableEq ι]
def poly (s:Finset ι) (c:ι→ℂ) (k:ι→ℕ) (z:ℂ) := ∑ i∈s,c i*z^(k i)
def mon (p:ℝ) (k:ℕ) : Lp ℂ (ENNReal.ofReal p) ang :=
  (MemLp.of_bound (f:=fun t:ℝ=>circle t^k) (by unfold circle;fun_prop) 1
    (Eventually.of_forall (fun t=>by rw [norm_pow,circle,norm_exp_ofReal_mul_I,one_pow]))).toLp _
def lift (p:ℝ) (s:Finset ι) (c:ι→ℂ) (k:ι→ℕ) (z:ℂ) := ∑ i∈s,(c i*z^(k i)) • mon p (k i)

theorem lift_ae (p:ℝ) (s:Finset ι) (c:ι→ℂ) (k:ι→ℕ) (z:ℂ) :
    (lift p s c k z : ℝ→ℂ) =ᵐ[ang] fun t=>poly s c k (z*circle t) := by
  have hs := Lp.coeFn_fun_finsetSum s (fun i=>(c i*z^k i) • mon p (k i))
  have A : ∀ᵐ t ∂ang,∀ i∈s,((c i*z^k i) • mon p (k i)) t=(c i*z^k i)*(circle t)^k i := by
    rw [Finset.eventually_all]
    intro i hi
    filter_upwards [Lp.coeFn_smul (c i*z^k i) (mon p (k i)),show (mon p (k i):ℝ→ℂ)=ᵐ[ang] (fun t=>circle t^k i) from MemLp.coeFn_toLp _] with t h1 h2
    rw [h1,Pi.smul_apply,smul_eq_mul,h2]
  filter_upwards [hs,A] with t ht all
  change (∑ i∈s,(c i*z^k i) • mon p (k i)) t=_
  rw [ht]
  apply Finset.sum_congr rfl
  intro i hi;rw [all i hi,mul_pow,mul_assoc]

theorem lift_norm {p:ℝ} (hp:0<p) (s:Finset ι) (c:ι→ℂ) (k:ι→ℕ) (z:ℂ) :
    ‖lift p s c k z‖=(∫ t,‖poly s c k (z*circle t)‖^p ∂ang)^(1/p) := by
  let P := ENNReal.ofReal p
  have eq := lift_ae p s c k z
  rw [Lp.norm_def,eLpNorm_congr_ae eq,MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    ((Lp.memLp _).ae_eq eq)]
  rw [ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun t=>Real.rpow_nonneg (norm_nonneg _) _)) _)]
  rw [one_div]

theorem circle_contraction {p:ℝ} (hp:1<p) (s:Finset ι) (c:ι→ℂ) (k:ι→ℕ) {w:ℂ} (hw:‖w‖≤1) :
    (∫ t,‖poly s c k (w*circle t)‖^p ∂ang)≤∫ t,‖poly s c k (circle t)‖^p ∂ang := by
  let P := ENNReal.ofReal p
  letI : Fact (1≤ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have pp : 0<p := by linarith
  let G := lift p s c k
  have diff : Differentiable ℂ G := by unfold G lift;fun_prop
  have edge (v:ℂ) (hv:v∈frontier (ball (0:ℂ) 1)) : ‖G v‖≤‖G 1‖ := by
    have hv1 : ‖v‖=1 := by simpa [frontier_ball (0:ℂ) (by norm_num : (1:ℝ)≠0),mem_sphere] using hv
    have veq : v=circle (arg v) := by simpa [circle,hv1] using (norm_mul_exp_arg_mul_I v).symm
    rw [show G v=lift p s c k v from rfl,show G 1=lift p s c k 1 from rfl,lift_norm pp,lift_norm pp]
    have per : Function.Periodic (fun t=>‖poly s c k (circle t)‖^p) (2*Real.pi) :=
      fun t=>by change ‖poly s c k (circle (t+2*Real.pi))‖^p=_;rw [period t]
    have zz (t:ℝ) : v*circle t=circle (t+arg v) := by rw [phase,←veq,mul_comm]
    simp_rw [zz,one_mul]
    exact (congrArg (fun q:ℝ=>q^(1/p)) (shift_integral per (arg v))).le
  have inh : w∈closure (ball (0:ℂ) 1) := by simpa [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0),mem_closedBall] using hw
  have main := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball : Bornology.IsBounded (ball (0:ℂ) 1)) diff.diffContOnCl edge inh
  change ‖lift p s c k w‖≤‖lift p s c k 1‖ at main
  rw [lift_norm pp,lift_norm pp] at main
  simp only [one_mul] at main
  exact (Real.rpow_le_rpow_iff (integral_nonneg (fun t=>Real.rpow_nonneg (norm_nonneg _) _))
    (integral_nonneg (fun t=>Real.rpow_nonneg (norm_nonneg _) _)) (one_div_pos.mpr pp)).mp main

end PolynomialMeans
