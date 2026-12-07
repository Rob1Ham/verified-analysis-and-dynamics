/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import ClosedCaps
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Set MeasureTheory Metric Real Filter
open SphericalCapBounds CapCoordinates ConeSurface
namespace SpherePoisson
abbrev S (n:ℕ):=sphere (0:E n) 1
abbrev μ (n:ℕ) : Measure (S n):=(volume:Measure (E n)).toSphere
def area (n:ℕ):=(μ n).real univ
def kernel {n:ℕ} (r:ℝ) (x y:S n) : ℝ:=(1-r^2)/(area n*‖r • (x:E n)-(y:E n)‖^n)
def extension {n:ℕ} (f:S n→ℝ) (r:ℝ) (x:S n):=∫y,kernel r x y*f y ∂μ n

theorem area_pos {n:ℕ} (hn:2≤n) : 0<area n := by
  have h:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  rw [area,total (by omega)]
  unfold unitSphereArea
  positivity [Real.Gamma_pos_of_pos (show 0<(n:ℝ)/2 by positivity)]

theorem denominator_bounds {n:ℕ} {r:ℝ} (r0:0≤r) (x y:S n) :
    1-r≤‖r • (x:E n)-(y:E n)‖ ∧ ‖r • (x:E n)-(y:E n)‖≤1+r := by
  have l:=norm_sub_norm_le (y:E n) (r • (x:E n))
  have u:=norm_sub_le (r • (x:E n)) (y:E n)
  rw [norm_sub_rev] at l
  simpa [norm_smul,unit_norm,Real.norm_eq_abs,abs_of_nonneg r0,add_comm] using And.intro l u

theorem radius {n:ℕ} (hn:2≤n) : 0<1/(n:ℝ) ∧ 1/(n:ℝ)≤1/2 := by
  have n2:(2:ℝ)≤n:=by exact_mod_cast hn
  constructor
  · positivity
  · gcongr

theorem lower_kernel {n:ℕ} (hn:2≤n) (x y:S n) :
    1≤(2*Real.exp 1*area n)*kernel (1/(n:ℝ)) x y := by
  let r:ℝ:=1/n
  have ⟨r0,rh⟩:=radius hn
  change 0<r at r0
  change r≤1/2 at rh
  have bounds:=denominator_bounds r0.le x y
  let v:=‖r • (x:E n)-(y:E n)‖
  have vp:0<v:=lt_of_lt_of_le (by linarith : 0<1-r) bounds.1
  have small:v^n≤Real.exp 1:=by
    calc v^n ≤ (1+r)^n := pow_le_pow_left₀ vp.le bounds.2 _
         _ ≤ (Real.exp r)^n := pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp r) _
         _ = Real.exp 1 := by
           rw [←Real.exp_nat_mul]
           congr 1
           have nz:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
           unfold r;field_simp
  have num:1/2≤1-r^2:=by nlinarith [mul_nonneg (show 0≤1/2-r by linarith) (show 0≤1/2+r by linarith)]
  have ar:=area_pos hn
  change 1≤(2*Real.exp 1*area n)*((1-r^2)/(area n*v^n))
  rw [←mul_div_assoc,le_div_iff₀ (mul_pos ar (pow_pos vp _))]
  nlinarith [mul_nonneg (sub_nonneg.mpr small) ar.le,
    mul_nonneg (mul_nonneg (Real.exp_pos 1).le ar.le) (sub_nonneg.mpr num)]

theorem kernel_continuous {n:ℕ} (hn:2≤n) (x:S n) : Continuous (kernel (1/(n:ℝ)) x) := by
  have ⟨r0,rh⟩:=radius hn
  unfold kernel
  apply Continuous.div continuous_const (continuous_const.mul (((continuous_const.sub continuous_subtype_val).norm).pow n))
  intro y
  have q:=denominator_bounds r0.le x y
  exact mul_ne_zero (area_pos hn).ne' (pow_ne_zero _ (lt_of_lt_of_le (by linarith : 0<1-1/(n:ℝ)) q.1).ne')

def fraction : ℝ := (1/(4*Real.pi*Real.exp 1))/4

theorem measured_fraction {n:ℕ} (hn:2≤n) (x:S n) {t:ℝ} (lo:Real.sqrt (2*(1-1/(n:ℝ)))≤t) (hi:t≤2) :
    fraction*area n≤(μ n).real (ClosedCaps.closed x t) := by
  change fraction*area n≤(ClosedCaps.sigma n).real (ClosedCaps.closed x t)
  rw [ClosedCaps.formula hn x ((Real.sqrt_nonneg _).trans lo) hi,area,ConeSurface.total (by omega)]
  exact explicit_large_cap_fraction n hn t lo hi

theorem numerical_bound : 2*Real.exp 1/fraction+1 < 1000 := by
  have e:=Real.exp_one_lt_three
  have e2:(Real.exp 1)^2<9:=by nlinarith [mul_pos (sub_pos.mpr e) (show 0<3+Real.exp 1 by positivity)]
  have b:=mul_lt_mul_of_pos_right Real.pi_lt_d2 (sq_pos_of_pos (Real.exp_pos 1))
  have id:2*Real.exp 1/fraction+1=32*Real.pi*(Real.exp 1)^2+1:=by
    unfold fraction;field_simp;ring
  rw [id]
  nlinarith only [b,e2]

theorem equation_six :
    ∃C:ℝ,0<C ∧ C<1000 ∧ ∀(n:ℕ) (_:2≤n) (x y:S n) (t:ℝ),
      Real.sqrt (2*(1-1/(n:ℝ)))≤t → t≤2 →
      1/((μ n).real (ClosedCaps.closed x t)*kernel (1/(n:ℝ)) x y)<C := by
  let c:=fraction
  have cp:0<c:=by dsimp [c,fraction];positivity
  refine ⟨2*Real.exp 1/c+1,by positivity,numerical_bound,?_⟩
  intro n hn x y t lo hi
  have a:=area_pos hn
  have v:c*area n≤(μ n).real (ClosedCaps.closed x t):=measured_fraction hn x lo hi
  have ap:0<(μ n).real (ClosedCaps.closed x t):=(mul_pos cp a).trans_le v
  have low:=lower_kernel hn x y
  have kp:0<kernel (1/(n:ℝ)) x y:=pos_of_mul_pos_right (zero_lt_one.trans_le low) (by positivity)
  have b:1/((μ n).real (ClosedCaps.closed x t)*kernel (1/(n:ℝ)) x y)≤2*Real.exp 1/c := by
    apply (div_le_iff₀ (mul_pos ap kp)).mpr
    apply low.trans
    calc _=(2*Real.exp 1/c)*((c*area n)*kernel (1/(n:ℝ)) x y) := by field_simp <;> ring
         _≤_ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v kp.le) (by positivity)
  linarith

theorem large_cap_bound :
    ∃C:ℝ,0<C ∧ ∀(n:ℕ) (_:2≤n) (x:S n) (t:ℝ),
      Real.sqrt (2*(1-1/(n:ℝ)))≤t → t≤2 → ∀ (f:S n→ℝ),
      Integrable f (μ n) → 0≤ᵐ[μ n] f →
      (∫ y in ClosedCaps.closed x t,f y ∂μ n)/(μ n).real (ClosedCaps.closed x t)≤C*extension f (1/(n:ℝ)) x := by
  let c:=fraction
  have cp:0<c:=by dsimp [c,fraction];positivity
  refine ⟨2*Real.exp 1/c,by positivity,?_⟩
  intro n hn x t lo hi f integ pos
  have a:=area_pos hn
  have v:c*area n≤(μ n).real (ClosedCaps.closed x t):=measured_fraction hn x lo hi
  have ap:0<(μ n).real (ClosedCaps.closed x t):=(mul_pos cp a).trans_le v
  let k:=kernel (1/(n:ℝ)) x
  have ck:Continuous k:=kernel_continuous hn x
  obtain ⟨B,bd⟩:=isCompact_univ.exists_bound_of_continuousOn ck.continuousOn
  have ik:Integrable (fun y=>k y*f y) (μ n):=integ.bdd_mul ck.aestronglyMeasurable (Eventually.of_forall (fun y=>bd y (mem_univ y)))
  let M:=2*Real.exp 1*area n
  have mp:0<M:=by dsimp [M];positivity
  have scaled: (∫y,f y ∂μ n) ≤ M*(∫y,k y*f y ∂μ n) := by
    rw [←integral_const_mul]
    apply integral_mono_ae integ (ik.const_mul M)
    filter_upwards [pos] with y good
    have b:=mul_le_mul_of_nonneg_right (lower_kernel hn x y) good
    simpa only [M,k,one_mul,mul_assoc] using b
  let U:=∫y,k y*f y ∂μ n
  have up:0≤U:=by
    have z:=integral_nonneg_of_ae pos
    exact nonneg_of_mul_nonneg_right (z.trans scaled) mp
  have icap: (∫ y in ClosedCaps.closed x t,f y ∂μ n)≤M*U:=(setIntegral_le_integral integ pos).trans scaled
  rw [div_le_iff₀ ap]
  change _ ≤ (2*Real.exp 1/c)*U*(μ n).real (ClosedCaps.closed x t)
  apply le_trans icap
  calc M*U = (2*Real.exp 1/c)*U*(c*area n) := by dsimp [M];field_simp <;> ring
       _ ≤ _ := mul_le_mul_of_nonneg_left v (by positivity)

end SpherePoisson
