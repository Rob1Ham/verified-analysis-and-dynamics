import Mathlib.Analysis.Complex.ExponentialBounds
import GridProjection
import Results
noncomputable section
open HallGrid HallCaps Real
namespace HallScales

/-- The depth-`n` bound `4/(n+4) + 2^(-n-2)` is a function of `log d` in every dimension
`d` below the next base dimension `2^(40(n+1)²+162(n+1)+26)`: there
`log d < (40n²+242n+228) log 2 ≤ 40 (n+4)² log 2`, while the bound is at most `5/(n+4)`. -/
theorem log_bound_below_next (n : ℕ) {d : ℕ} (lower : 2≤d)
    (upper : d<2^(40*(n+1)^2+162*(n+1)+26)) :
    (4:ℝ)/(n+4)+(2:ℝ)^(-(n:ℤ)-2) ≤
      5*Real.sqrt (40*Real.log 2)/Real.sqrt (Real.log (d:ℝ)) := by
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have dr : (2:ℝ)≤d := by exact_mod_cast lower
  have ldp : 0<Real.log (d:ℝ) := Real.log_pos (by linarith)
  have ur : (d:ℝ)≤(2:ℝ)^(40*(n+1)^2+162*(n+1)+26) := by exact_mod_cast upper.le
  have logd : Real.log (d:ℝ)≤(40*((n:ℝ)+1)^2+162*((n:ℝ)+1)+26)*Real.log 2 := by
    have h := Real.log_le_log (by linarith : (0:ℝ)<d) ur
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have nn : (0:ℝ)≤n := by positivity
  have x : 40*((n:ℝ)+1)^2+162*((n:ℝ)+1)+26≤40*((n:ℝ)+4)^2 := by nlinarith only [nn]
  have ldb : Real.sqrt (Real.log (d:ℝ))≤((n:ℝ)+4)*Real.sqrt (40*Real.log 2) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right x lp.le,logd]
  have exponential : n+4≤2^(n+2) := by
    have h := n.lt_two_pow_self
    rw [pow_add]
    omega
  have z : -(n:ℤ)-2= -((n+2:ℕ):ℤ) := by push_cast;ring
  have error : (2:ℝ)^(-(n:ℤ)-2)≤1/((n:ℝ)+4) := by
    rw [z,zpow_neg,zpow_natCast,←one_div]
    gcongr;exact_mod_cast exponential
  have sum : (4:ℝ)/(n+4)+(2:ℝ)^(-(n:ℤ)-2)≤5/((n:ℝ)+4) := by
    linarith only [error,show (4:ℝ)/((n:ℝ)+4)+1/((n:ℝ)+4)=5/((n:ℝ)+4) by ring]
  apply sum.trans
  rw [div_le_div_iff₀ (by positivity : 0<(n:ℝ)+4) (Real.sqrt_pos.mpr ldp)]
  nlinarith only [ldb]

/-- Every `d ≥ 2^228` lies between two consecutive base dimensions: there is a depth `n ≥ 1`
with `2^(40n²+162n+26) ≤ d < 2^(40(n+1)²+162(n+1)+26)`. -/
theorem exists_depth {d : ℕ} (hd : 2^228≤d) :
    ∃ n : ℕ,1≤n ∧ 2^(40*n^2+162*n+26)≤d ∧ d<2^(40*(n+1)^2+162*(n+1)+26) := by
  classical
  let P : ℕ → Prop := fun m => 2^(40*m^2+162*m+26)≤d
  have P1 : P 1 := by
    have e : 40*1^2+162*1+26=228 := by norm_num
    change 2^(40*1^2+162*1+26)≤d
    rw [e];exact hd
  have d1 : 1≤d := le_trans Nat.one_le_two_pow hd
  refine ⟨Nat.findGreatest P d,Nat.le_findGreatest d1 P1,Nat.findGreatest_spec d1 P1,?_⟩
  by_contra h
  have next : P (Nat.findGreatest P d+1) := not_lt.mp h
  have small : Nat.findGreatest P d+1≤d :=
    le_trans (le_trans (by omega) (Nat.lt_two_pow_self).le) next
  have := Nat.le_findGreatest small next
  omega

/-- The constant `5 √(40 log 2)` is below `27`. -/
theorem rate_constant : 5*Real.sqrt (40*Real.log 2)≤27 := by
  have l := Real.log_two_lt_d9
  have s : Real.sqrt (40*Real.log 2)≤27/5 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by norm_num,?_⟩
    norm_num at l ⊢
    linarith only [l]
  linarith only [s]

/-- The constant of the original package dominates the present one. -/
theorem old_constant : 5*Real.sqrt (40*Real.log 2)≤5*Real.sqrt (228*Real.log 2) := by
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have := Real.sqrt_le_sqrt (show 40*Real.log 2≤228*Real.log 2 by nlinarith only [lp])
  linarith only [this]

end HallScales
