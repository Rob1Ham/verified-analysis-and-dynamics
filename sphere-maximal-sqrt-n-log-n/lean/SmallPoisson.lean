/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import CapPoissonRanges

noncomputable section
open Set MeasureTheory Metric Real Filter
open SphericalCapBounds ConeSurface CapCoordinates
namespace SpherePoisson

theorem thin_cap {n:ℕ} (hn:2≤n) {t:ℝ} (tp:0<t) (small:t≤1/Real.sqrt (n:ℝ)) :
    (3/4:ℝ)*t^(n-1)≤(sine t)^(n-1) := by
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have nn:(2:ℝ)≤n:=by exact_mod_cast hn
  have sr:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr np
  have q:t^2≤1/n:=by
    have b:=pow_le_pow_left₀ tp.le small 2
    rwa [div_pow,one_pow,Real.sq_sqrt np.le] at b
  let a:ℝ:=1/(4*n)
  have ap:0<a:=by dsimp [a];positivity
  have al:a≤1/4:=by dsimp [a];apply (div_le_iff₀ (by positivity : 0<4*(n:ℝ))).mpr;linarith
  have eq:n*a=1/4:=by dsimp [a];field_simp
  have frac:1/(n:ℝ)/4=a:=by dsimp [a];ring
  have low:1-a≤Real.sqrt (1-t^2/4):=by
    have h0:0≤1-a:=by linarith
    have h1:t^2/4≤a:=by rw [←frac];linarith
    have aux:0≤1-t^2/4:=by linarith
    rw [Real.le_sqrt h0 aux]
    nlinarith [mul_nonneg ap.le h0]
  have bound:(3/4:ℝ)≤(1-a)^(n-1):=by
    have ber:=one_add_mul_le_pow (show -2≤ -a by linarith) (n-1)
    have cnt:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (by omega)];norm_num
    rw [cnt] at ber
    change _≤(1+-a)^(n-1)
    nlinarith only [eq,ber,ap]
  unfold sine
  rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (bound.trans (pow_le_pow_left₀ (by linarith) low _)) (pow_nonneg tp.le _)

theorem small_kernel {n:ℕ} (hn:2≤n) {t:ℝ} (tp:0<t) (small:t≤1/Real.sqrt (n:ℝ))
    (x y:S n) (hy:y∈ClosedCaps.closed x t) :
    t/Real.sqrt (n:ℝ)≤kernel (1-t/Real.sqrt (n:ℝ)) x y*area n*(Real.exp 1*t^n) := by
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have nn:(2:ℝ)≤n:=by exact_mod_cast hn
  have sr:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr np
  have q:t/Real.sqrt (n:ℝ)≤1/n:=by
    apply (div_le_iff₀ sr).mpr
    apply small.trans
    field_simp;rw [Real.sq_sqrt np.le]
  have qh:1/(n:ℝ)≤1/2:=(radius hn).2
  let r:=1-t/Real.sqrt (n:ℝ)
  have r0:0≤r:=by dsimp [r];linarith
  have r1:r<1:=by dsimp [r];linarith [div_pos tp sr]
  let v:=‖r • (x:E n)-(y:E n)‖
  have vp:0<v:=(sub_pos.mpr r1).trans_le (denominator_bounds r0 x y).1
  have base:v^2≤t^2*(1+1/n):=by
    have h:=cap_distance r0 tp x y hy
    change v^2≤(1-r)^2+r*t^2 at h
    have rr:(1-r)^2=t^2/(n:ℝ):=by dsimp [r];rw [sub_sub_cancel, div_pow,Real.sq_sqrt np.le]
    rw [rr] at h
    calc _ ≤ t^2/(n:ℝ)+t^2 := h.trans (add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right r1.le (sq_nonneg t)))
         _=t^2*(1+1/n):=by ring
  have v1:v≤t*(1+1/(n:ℝ)):=by
    have pos:0≤1/(n:ℝ):=by positivity
    have b:1+1/(n:ℝ)≤(1+1/(n:ℝ))^2:=by nlinarith [sq_nonneg (1/(n:ℝ))]
    have b':=mul_le_mul_of_nonneg_left b (sq_nonneg t)
    apply (sq_le_sq₀ vp.le (by positivity)).mp
    rw [mul_pow];exact base.trans b'
  have ub:v^n≤Real.exp 1*t^n:=by
    have pp:1+1/(n:ℝ)≤Real.exp (1/n):=by simpa [add_comm] using Real.add_one_le_exp (1/(n:ℝ))
    have power:(1+1/(n:ℝ))^n≤Real.exp 1:=by
      have z:=pow_le_pow_left₀ (by positivity) pp n
      rwa [←Real.exp_nat_mul,show (n:ℝ)*(1/n)=1 by field_simp] at z
    calc _ ≤ (t*(1+1/(n:ℝ)))^n:=pow_le_pow_left₀ vp.le v1 _
         _ ≤ Real.exp 1*t^n:=by rw [mul_pow,mul_comm (Real.exp _)];exact mul_le_mul_of_nonneg_left power (pow_nonneg tp.le _)
  have num:t/Real.sqrt (n:ℝ)≤1-r^2:=by
    have rr:1-r=t/Real.sqrt (n:ℝ):=by dsimp [r];ring
    nlinarith [mul_nonneg r0 (sub_pos.mpr r1).le]
  have ap:=area_pos hn
  change t/Real.sqrt (n:ℝ)≤((1-r^2)/(area n*v^n))*area n*(Real.exp 1*t^n)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos ap (pow_pos vp _))]
  calc _ = (t/Real.sqrt (n:ℝ))*area n*v^n:=by ring
       _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right num ap.le) ub (pow_nonneg vp.le _) (mul_nonneg ((div_pos tp sr).le.trans num) ap.le)

theorem small_bound {c:ℝ} (cp:0<c) {n:ℕ} (hn:2≤n) (x y:S n) {t:ℝ} (tp:0<t)
    (small:t≤1/Real.sqrt (n:ℝ)) (t2:t≤Real.sqrt 2) (hy:y∈ClosedCaps.closed x t)
    (li:c*area n*(sine t)^(n-1)≤(μ n).real (ClosedCaps.closed x t)*Real.sqrt (shape n t)) :
    1≤(2*Real.exp 1/c)*(n:ℝ)*((μ n).real (ClosedCaps.closed x t)*kernel (1-t/Real.sqrt (n:ℝ)) x y) := by
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have root:=Real.sqrt_pos.mpr np
  let K:=kernel (1-t/Real.sqrt (n:ℝ)) x y
  have a:=area_pos hn
  have k:=small_kernel hn tp small x y hy
  have kp:0<K:=by
    have good:0<K*area n*(Real.exp 1*t^n):=(div_pos tp root).trans_le k
    have ka:0<K*area n:=pos_of_mul_pos_left good (by positivity)
    exact pos_of_mul_pos_left ka a.le
  have hd:Real.sqrt (shape n t)≤Real.sqrt (n:ℝ):=Real.sqrt_le_sqrt (shape_values hn tp t2).2
  have f:(3/4:ℝ)*t^(n-1)≤(sine t)^(n-1):=thin_cap hn tp small
  have cmap: c*area n*((3/4)*t^(n-1))≤(μ n).real (ClosedCaps.closed x t)*Real.sqrt (n:ℝ):=
    (mul_le_mul_of_nonneg_left f (by positivity)).trans (li.trans (mul_le_mul_of_nonneg_left hd measureReal_nonneg))
  have pp:t^n=t^(n-1)*t:=by rw [←pow_succ,show n-1+1=n by omega]
  change t/Real.sqrt (n:ℝ)≤K*area n*(Real.exp 1*t^n) at k
  rw [pp,div_le_iff₀ root] at k
  have kc:1≤K*area n*Real.exp 1*t^(n-1)*Real.sqrt (n:ℝ):=by
    apply (mul_le_mul_iff_left₀ tp).mp
    nlinarith only [k]
  have q:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmap kp.le) root.le)
  have sq:=Real.sq_sqrt np.le
  have q':K*(c*area n*((3/4)*t^(n-1)))*Real.sqrt (n:ℝ)≤K*(μ n).real (ClosedCaps.closed x t)*(n:ℝ):=by
    calc _ ≤ (K*((μ n).real (ClosedCaps.closed x t)*Real.sqrt (n:ℝ)))*Real.sqrt (n:ℝ):=q
         _ = K*(μ n).real (ClosedCaps.closed x t)*(n:ℝ):=by linear_combination K*(μ n).real (ClosedCaps.closed x t)*sq
  change 1≤(2*Real.exp 1/c)*(n:ℝ)*((μ n).real (ClosedCaps.closed x t)*K)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right kc cp.le,
    mul_le_mul_of_nonneg_right q' (show 0≤2*Real.exp 1 by positivity),
    mul_nonneg (by positivity : 0≤K*area n*Real.exp 1*t^(n-1)*Real.sqrt (n:ℝ)) cp.le]

end SpherePoisson
