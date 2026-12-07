/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import LargePoisson

noncomputable section
open Set MeasureTheory Metric Real Filter
open scoped InnerProductSpace
open SphericalCapBounds ConeSurface CapCoordinates
namespace SpherePoisson

def sine (t:ℝ) := t*Real.sqrt (1-t^2/4)
def shape (n:ℕ) (t:ℝ) := (n:ℝ)*(1-sine t)+sine t

theorem sine_values {t:ℝ} (tp:0<t) (t2:t≤Real.sqrt 2) :
    0<sine t ∧ sine t≤1 ∧ t/2≤sine t ∧ (sine t)^2=t^2*(1-t^2/4) := by
  have tt:t^2≤2:=by nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (2:ℝ)]) t2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have arg:0<1-t^2/4:=by linarith
  have sq:(sine t)^2=t^2*(1-t^2/4):=by rw [sine,mul_pow,Real.sq_sqrt arg.le]
  have lo:(1:ℝ)/2≤Real.sqrt (1-t^2/4):=by rw [Real.le_sqrt (by norm_num) arg.le];linarith
  exact ⟨mul_pos tp (Real.sqrt_pos.mpr arg),by nlinarith [sq_nonneg (1-t^2/2),sq_nonneg (sine t-1)],by unfold sine;nlinarith [mul_le_mul_of_nonneg_left lo tp.le],sq⟩

theorem shape_values {n:ℕ} (hn:2≤n) {t:ℝ} (tp:0<t) (t2:t≤Real.sqrt 2) :
    0<shape n t ∧ shape n t≤(n:ℝ) := by
  obtain ⟨sp,su,_,_⟩:=sine_values tp t2
  have h:(2:ℝ)≤n:=by exact_mod_cast hn
  unfold shape
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr su)) sp,
    by nlinarith [mul_nonneg (show 0≤(n:ℝ)-1 by linarith) sp.le]⟩

theorem measured_li :
    ∃c:ℝ,0<c ∧ ∀n:ℕ,2≤n→∀(x:S n) (t:ℝ),0<t→t≤Real.sqrt 2→
    c*area n*(sine t)^(n-1)≤(μ n).real (ClosedCaps.closed x t)*Real.sqrt (shape n t) := by
  obtain ⟨c,cp,li⟩:=MeasuredEstimates.li_closed_cap
  refine ⟨c,cp,?_⟩
  intro n hn x t tp t2
  obtain ⟨sp,_,_,sq⟩:=sine_values tp t2
  have hp:=(shape_values hn tp t2).1
  have h:=li n hn x t tp t2
  change c*area n*(shape n t)^(-(1:ℝ)/2)*(t^2*(1-t^2/4))^(((n:ℝ)-1)/2)≤(μ n).real (ClosedCaps.closed x t) at h
  have power: (t^2*(1-t^2/4))^(((n:ℝ)-1)/2)=(sine t)^(n-1):=by
    rw [←sq,←Real.rpow_natCast,←Real.rpow_mul sp.le,←Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega : 1≤n)];push_cast;ring
  rw [power,show -(1:ℝ)/2= -(1/2) by ring,Real.rpow_neg hp.le,←Real.sqrt_eq_rpow] at h
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mp
  calc _=c*area n*(Real.sqrt (shape n t))⁻¹*(sine t)^(n-1) := by ring
       _≤_ := h

theorem cap_distance {n:ℕ} {r t:ℝ} (r0:0≤r) (tp:0<t) (x y:S n) (member:y∈ClosedCaps.closed x t) :
    ‖r • (x:E n)-(y:E n)‖^2 ≤ (1-r)^2+r*t^2 := by
  have c:=norm_sub_sq_real (y:E n) (x:E n)
  rw [unit_norm,unit_norm,real_inner_comm] at c
  have b:‖(y:E n)-(x:E n)‖^2≤t^2:=pow_le_pow_left₀ (norm_nonneg _) member _
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,unit_norm,unit_norm,Real.norm_eq_abs,abs_of_nonneg r0]
  nlinarith [mul_le_mul_of_nonneg_left (c ▸ b) r0]

theorem middle_kernel {n:ℕ} (hn:2≤n) {t:ℝ} (tp:0<t) (t2:t≤Real.sqrt 2) (x y:S n) (hy:y∈ClosedCaps.closed x t) :
    (sine t)^2≤kernel (1-t^2/2) x y*area n*(sine t)^n := by
  obtain ⟨sp,su,_,sq⟩:=sine_values tp t2
  let r:=1-t^2/2
  have r0:0≤r:=by dsimp [r];nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (2:ℝ)]) t2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have r1:r<1:=by dsimp [r];nlinarith [sq_pos_of_pos tp]
  let v:=‖r • (x:E n)-(y:E n)‖
  have vp:0<v:=(sub_pos.mpr r1).trans_le (denominator_bounds r0 x y).1
  have bound:v≤sine t:=by
    have q:=cap_distance r0 tp x y hy
    change v^2≤(1-r)^2+r*t^2 at q
    dsimp [r] at q
    nlinarith [sq_nonneg (v-sine t),mul_pos sp vp]
  have a:=area_pos hn
  have num:1-r^2=(sine t)^2:=by dsimp [r];rw [sq];ring
  change (sine t)^2≤((1-r^2)/(area n*v^n))*area n*(sine t)^n
  rw [num,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos a (pow_pos vp _))]
  calc (sine t)^2*(area n*v^n) = (sine t)^2*area n*v^n := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp.le bound _) (by positivity)

theorem middle_bound {c:ℝ} (cp:0<c) {n:ℕ} (hn:2≤n) (x y:S n) {t:ℝ} (tp:0<t)
    (t2:t≤Real.sqrt 2) (hy:y∈ClosedCaps.closed x t)
    (li:c*area n*(sine t)^(n-1)≤(μ n).real (ClosedCaps.closed x t)*Real.sqrt (shape n t)) :
    1≤(2/c)*(Real.sqrt (shape n t)/t)*((μ n).real (ClosedCaps.closed x t)*kernel (1-t^2/2) x y) := by
  obtain ⟨sp,_,st,_⟩:=sine_values tp t2
  have k:=middle_kernel hn tp t2 x y hy
  let K:=kernel (1-t^2/2) x y
  have a:=area_pos hn
  have kp:0<K:=by
    have pos:0<K*area n*(sine t)^n:=(sq_pos_of_pos sp).trans_le k
    have ka:0<K*area n:=pos_of_mul_pos_left pos (pow_nonneg sp.le _)
    exact pos_of_mul_pos_left ka a.le
  have one:c*sine t≤K*((μ n).real (ClosedCaps.closed x t)*Real.sqrt (shape n t)):=by
    apply le_trans _ (mul_le_mul_of_nonneg_left li kp.le)
    have pow:(sine t)^(n-1)*sine t=(sine t)^n:=by rw [←pow_succ,show n-1+1=n by omega]
    have k':(sine t)^2≤K*area n*(sine t)^(n-1)*sine t:=by rw [mul_assoc (K*area n),pow];exact k
    have reduced:sine t≤K*area n*(sine t)^(n-1):=by apply (mul_le_mul_iff_left₀ sp).mp;simpa [pow_two] using k'
    nlinarith only [mul_le_mul_of_nonneg_left reduced cp.le]
  change 1≤(2/c)*(Real.sqrt (shape n t)/t)*((μ n).real (ClosedCaps.closed x t)*K)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left st cp.le]

end SpherePoisson
