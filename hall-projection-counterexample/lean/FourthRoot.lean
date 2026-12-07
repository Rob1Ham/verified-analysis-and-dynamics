import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic
noncomputable section
open Real Complex Filter
open scoped Topology
namespace HallRim

def cpower (p : ℝ) (z : ℂ) := z^(p:ℂ)
def dpower (p : ℝ) (z : ℂ) := (p:ℂ)*cpower (p-1) z
def ddpower (p : ℝ) (z : ℂ) := ((p*(p-1):ℝ):ℂ)*cpower (p-2) z

theorem power_derivatives (p : ℝ) {z : ℂ} (hz : z∈slitPlane) :
    HasDerivAt (cpower p) (dpower p z) z ∧ HasDerivAt (dpower p) (ddpower p z) z := by
  have base (q : ℝ) : HasDerivAt (cpower q) (dpower q z) z := by
    unfold cpower dpower; simpa [cpower] using (hasDerivAt_id z).cpow_const (c:=(q:ℂ)) hz
  refine ⟨base p,?_⟩
  have H := (base (p-1)).const_mul (p:ℂ)
  convert! H using 1
  simp [dpower,ddpower,cpower,sub_sub,mul_assoc,show (1:ℂ)+1=2 by norm_num]

theorem power_derivative_norms (p : ℝ) (z : ℂ) :
    ‖dpower p z‖ = |p| * ‖z‖^(p-1) ∧ ‖ddpower p z‖ = |p*(p-1)| * ‖z‖^(p-2) := by
  simp only [dpower,ddpower,cpower,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_real,abs_mul,and_self,true_and]

def quarterReal (z : ℂ) : ℝ := (cpower (1/4) z).re

theorem quarter_bounds (z : ℂ) :
    (1/2:ℝ)*‖z‖^(1/4:ℝ)≤quarterReal z ∧ quarterReal z≤‖z‖^(1/4:ℝ) := by
  rw [quarterReal,cpower,Complex.cpow_ofReal_re]
  have arg := Complex.abs_arg_le_pi z
  have ang : |z.arg*(1/4:ℝ)| ≤Real.pi/3 := by rw [abs_mul];norm_num;linarith [Real.pi_pos]
  have low := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ang
  rw [Real.cos_pi_div_three,Real.cos_abs] at low
  have nonneg := Real.rpow_nonneg (norm_nonneg z) (1/4:ℝ)
  exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_left low nonneg,
    by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) nonneg⟩

/-- Positivity on the slit together with a continuous extension to the
two faces and their common edge. -/
theorem quarter_continuous : Continuous quarterReal := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases zero : z=0
  · subst z
    have q0 : quarterReal 0=0 := by norm_num [quarterReal,cpower]
    rw [ContinuousAt,q0]
    apply squeeze_zero' (Eventually.of_forall fun w => (show 0≤1/2*‖w‖^(1/4:ℝ) by positivity).trans (quarter_bounds w).1)
      (Eventually.of_forall fun w => (quarter_bounds w).2)
    have C : Continuous (fun w : ℂ => ‖w‖^(1/4:ℝ)) := by fun_prop (disch:=norm_num)
    have c := C.continuousAt (x:=(0:ℂ)).tendsto
    simpa [Real.zero_rpow (by norm_num : (1/4:ℝ)≠0)] using c
  · have formula (w : ℂ) (nz : w≠0) : quarterReal w=‖w‖^(1/4:ℝ)*Real.cos (Real.arccos (w.re/‖w‖)*(1/4:ℝ)) := by
      rw [quarterReal,cpower,Complex.cpow_ofReal_re,←Complex.cos_arg nz]
      have eq := Real.arccos_cos (abs_nonneg w.arg) (Complex.abs_arg_le_pi w)
      rw [Real.cos_abs] at eq
      rw [eq,← abs_of_pos (by norm_num : 0<(1/4:ℝ)),←abs_mul,Real.cos_abs]
      norm_num
    have eq : quarterReal =ᶠ[𝓝 z] fun w : ℂ => ‖w‖^(1/4:ℝ)*Real.cos (Real.arccos (w.re/‖w‖)*(1/4:ℝ)) := by
      filter_upwards [isOpen_ne.mem_nhds zero] with w hw using formula w hw
    apply ContinuousAt.congr_of_eventuallyEq _ eq
    have C₁ : Continuous (fun w : ℂ => ‖w‖^(1/4:ℝ)) :=
      (Real.continuous_rpow_const (by norm_num)).comp continuous_norm
    have C₂ : ContinuousAt (fun w : ℂ => w.re/‖w‖) z :=
      Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr zero)
    exact C₁.continuousAt.mul (Real.continuous_cos.continuousAt.comp
      ((Real.continuous_arccos.continuousAt.comp C₂).mul continuousAt_const))

end HallRim
