import ComplexKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Step (ii): a pointwise lower bound for the closed-form bidisc kernel

For `|x|,|y| < 1` with `a = |1-x| ≤ |1-y|/100 = b/100`, the kernel of Lemma 3.2 satisfies
`|S(x,y)| ≥ 1/(64 a b²)`.  The first term `x/((1-x)(x-y)²)` of the closed form dominates.
-/

noncomputable section
open Complex
namespace BidiscSharp

/-- `(a/b)·log(b/a) ≤ 1/5` when `b ≥ 100a`, through `log t ≤ t - 1` at `t = √(b/a)`. -/
theorem real_log_bound {a b:ℝ} (ha:0<a) (hb:100*a≤b) : a*Real.log (b/a) ≤ b/5 := by
  have hv : 100 ≤ b/a := (le_div_iff₀ ha).2 hb
  have hv0 : 0 ≤ b/a := by linarith
  set s := Real.sqrt (b/a) with hs
  have ss : s*s = b/a := Real.mul_self_sqrt hv0
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s10 : 10 ≤ s := by
    by_contra h
    have h' := not_le.mp h
    nlinarith
  have sp : 0 < s := by linarith
  have l1 : Real.log (b/a) = Real.log s + Real.log s := by
    rw [←ss,Real.log_mul sp.ne' sp.ne']
  have l2 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos sp
  have bb : b = a*(s*s) := by rw [ss];field_simp
  have h1 := mul_le_mul_of_nonneg_left l2 ha.le
  have h2 := mul_nonneg (mul_nonneg ha.le s0) (sub_nonneg.mpr s10)
  rw [l1]
  nlinarith

/-- The principal logarithm is bounded by the real logarithm of the modulus plus `π`. -/
theorem norm_log_le (z:ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  have h : Complex.log z = (Real.log ‖z‖:ℂ) + (Complex.arg z:ℂ)*I := rfl
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real,Real.norm_eq_abs]
  · rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact Complex.abs_arg_le_pi z

theorem norm_three (A B C:ℂ) : ‖A‖-‖B‖-‖C‖ ≤ ‖A+B+C‖ := by
  have e : A = (A+B+C)-B-C := by ring
  have h1 : ‖(A+B+C)-B-C‖ ≤ ‖(A+B+C)-B‖+‖C‖ := norm_sub_le _ _
  have h2 : ‖(A+B+C)-B‖ ≤ ‖A+B+C‖+‖B‖ := norm_sub_le _ _
  rw [←e] at h1
  linarith

/-- The real-variable inequality behind the pointwise bound: the first term of the closed form
is at least `0.96/(ab²)`, the second at most `0.011/(ab²)`, the logarithmic term at most
`0.48/(ab²)`, and `2π²/64 < 0.469`. -/
theorem real_core {a b D u v s l N:ℝ} (ha:0<a) (far:100*a≤b) (hD1:b-a≤D) (hD2:D≤b+a)
    (nx:0.98≤u) (hv:v≤1) (hs:s≤2) (hl0:0≤l) (hq:a*l≤b/5+a*Real.pi)
    (tri:u/(a*D^2)-v/(b*D^2)-s/D^3*l≤N) :
    1/(64*a*b^2) ≤ 1/(2*Real.pi^2)*N := by
  have hb : 0<b := by linarith
  have pi_lt := Real.pi_lt_d2
  have pi_pos := Real.pi_pos
  have hDlo : 0.99*b ≤ D := by linarith
  have hDhi : D ≤ 1.01*b := by linarith
  have hDpos : 0<D := by nlinarith
  have D2lo : (0.99*b)^2 ≤ D^2 := pow_le_pow_left₀ (by positivity) hDlo 2
  have D2hi : D^2 ≤ (1.01*b)^2 := pow_le_pow_left₀ hDpos.le hDhi 2
  have D3lo : (0.99*b)^3 ≤ D^3 := pow_le_pow_left₀ (by positivity) hDlo 3
  have ab2 : 0<a*b^2 := by positivity
  have h1 : 0.96/(a*b^2) ≤ u/(a*D^2) := by
    rw [div_le_div_iff₀ ab2 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left D2hi ha.le,mul_le_mul_of_nonneg_right nx ab2.le]
  have h2 : v/(b*D^2) ≤ 0.011/(a*b^2) := by
    rw [div_le_div_iff₀ (by positivity) ab2]
    nlinarith [mul_le_mul_of_nonneg_right hv ab2.le,mul_le_mul_of_nonneg_right far (sq_nonneg b),
      mul_le_mul_of_nonneg_left D2lo hb.le]
  have h3 : s/D^3*l ≤ 0.48/(a*b^2) := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) ab2]
    have t1 : s*l*(a*b^2) ≤ 2*l*(a*b^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hl0) ab2.le
    have t2 : (a*l)*b^2 ≤ (b/5+a*Real.pi)*b^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg b)
    have t3 : a*Real.pi ≤ 0.0315*b := by nlinarith [mul_le_mul_of_nonneg_left pi_lt.le ha.le]
    have t4 : (a*Real.pi)*b^2 ≤ 0.0315*b*b^2 := mul_le_mul_of_nonneg_right t3 (sq_nonneg b)
    nlinarith [D3lo]
  have key : 0.469/(a*b^2) ≤ N := by
    have e : (0.469:ℝ)/(a*b^2) = 0.96/(a*b^2)-0.011/(a*b^2)-0.48/(a*b^2) := by ring
    rw [e]
    linarith
  have p2 : Real.pi^2 ≤ 10 := by nlinarith
  calc 1/(64*a*b^2) ≤ 1/(2*Real.pi^2)*(0.469/(a*b^2)) := by
        rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right p2 ab2.le]
    _ ≤ 1/(2*Real.pi^2)*N := mul_le_mul_of_nonneg_left key (by positivity)

/-- **Step 3 of the proof.**  If `|x|,|y|<1` and `100·|1-x| ≤ |1-y|` then
`|S(x,y)| ≥ 1/(64·|1-x|·|1-y|²)`, where `S` is the closed-form bidisc Szegő kernel (Diaz 1986; cf. Knopf 1989, Lemma 3.2). -/
theorem kernel_lower {x y:ℂ} (hx:‖x‖<1) (hy:‖y‖<1) (far:100*‖1-x‖≤‖1-y‖) :
    1/(64*‖1-x‖*‖1-y‖^2) ≤ ‖BidiscKernel.kernel x y‖ := by
  have ha : 0<‖1-x‖ := by
    rw [norm_pos_iff,sub_ne_zero]
    rintro rfl
    simp at hx
  have hb : 0<‖1-y‖ := by linarith
  have hb2 : ‖1-y‖<2 := by
    have := norm_sub_le (1:ℂ) y
    rw [norm_one] at this
    linarith
  have hD1 : ‖1-y‖-‖1-x‖ ≤ ‖x-y‖ := by
    have := norm_sub_norm_le (1-y) (1-x)
    rwa [show (1-y)-(1-x) = x-y by ring] at this
  have hD2 : ‖x-y‖ ≤ ‖1-y‖+‖1-x‖ := by
    have := norm_sub_le (1-y) (1-x)
    rwa [show (1-y)-(1-x) = x-y by ring] at this
  have hDpos : 0<‖x-y‖ := by linarith
  have hxy : x≠y := by
    intro h
    rw [h,sub_self,norm_zero] at hDpos
    exact lt_irrefl _ hDpos
  have nx : 0.98 ≤ ‖x‖ := by
    have := norm_sub_norm_le (1:ℂ) x
    rw [norm_one] at this
    linarith
  have nxy : ‖x+y‖ ≤ 2 := (norm_add_le x y).trans (by linarith)
  have pi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  rw [BidiscKernel.published_off_diagonal hx hy hxy]
  generalize hL : Complex.log ((1-x)/(1-y)) = L
  have hq : ‖1-x‖*‖L‖ ≤ ‖1-y‖/5+‖1-x‖*Real.pi := by
    have h0 := norm_log_le ((1-x)/(1-y))
    rw [hL,norm_div] at h0
    have e : Real.log (‖1-x‖/‖1-y‖) = -Real.log (‖1-y‖/‖1-x‖) := by
      rw [←Real.log_inv,inv_div]
    have nn : 0 ≤ Real.log (‖1-y‖/‖1-x‖) :=
      Real.log_nonneg (by rw [le_div_iff₀ ha];linarith)
    rw [e,abs_neg,abs_of_nonneg nn] at h0
    have h1 := real_log_bound ha far
    have h2 := mul_le_mul_of_nonneg_left h0 ha.le
    linarith
  have e1 : ‖x/((1-x)*(x-y)^2)‖ = ‖x‖/(‖1-x‖*‖x-y‖^2) := by rw [norm_div,norm_mul,norm_pow]
  have e2 : ‖y/((1-y)*(x-y)^2)‖ = ‖y‖/(‖1-y‖*‖x-y‖^2) := by rw [norm_div,norm_mul,norm_pow]
  have e3 : ‖(x+y)/(x-y)^3*L‖ = ‖x+y‖/‖x-y‖^3*‖L‖ := by rw [norm_mul,norm_div,norm_pow]
  have tri := norm_three (x/((1-x)*(x-y)^2)) (y/((1-y)*(x-y)^2)) ((x+y)/(x-y)^3*L)
  rw [e1,e2,e3] at tri
  have nc : ‖(1/(2*(Real.pi:ℂ)^2))‖ = 1/(2*Real.pi^2) := by
    rw [norm_div,norm_one,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [norm_mul,nc]
  exact real_core ha far hD1 hD2 nx hy.le nxy (norm_nonneg L) hq tri

end BidiscSharp
