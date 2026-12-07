import IncreasingMeans
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped Interval
namespace DiskSobolev

/-- Monotonicity of the radial mean controls the inverse radial weight in
disk-area measure. Selecting the unique crossing gives the exact factor. -/
theorem radial_weight {p:ℝ}(hp:0<p){M:ℝ→ℝ}(c:ContinuousOn M (Icc 0 1))
    (mono:MonotoneOn M (Icc 0 1)):
    (∫r in (0:ℝ)..1,r*M r)≤(1+p/2)*(∫r in (0:ℝ)..1,r*r^p*M r):=by
  let A:=1+p/2
  have one:1<A:=by dsimp [A];linarith
  have ap:0<A:=lt_trans zero_lt_one one
  let t:=(1/A)^(1/p)
  have tp:0<t:=Real.rpow_pos_of_pos (by positivity) _
  have tu:t≤1:=Real.rpow_le_one (by positivity) ((div_le_one ap).mpr one.le) (by positivity)
  have ht:t∈Icc (0:ℝ) 1:=⟨tp.le,tu⟩
  have power:t^p=1/A:=by unfold t;rw [←Real.rpow_mul (by positivity),one_div_mul_cancel hp.ne',Real.rpow_one]
  have mom:(∫r in (0:ℝ)..1,r*r^p)=1/(p+2):=by
    have eq:(∫r in (0:ℝ)..1,r*r^p)=∫r in (0:ℝ)..1,r^(p+1):=by
      apply intervalIntegral.integral_congr;intro r hr;rw [uIcc_of_le zero_le_one] at hr
      change r*r^p=r^(p+1)
      rw [Real.rpow_add' hr.1 (by linarith :p+1≠0),Real.rpow_one,mul_comm]
    rw [eq,integral_rpow (Or.inl (by linarith))];simp [show p+1+1=p+2 by ring,Real.zero_rpow (by linarith :p+2≠0)]
  have cr:Continuous (fun r:ℝ=>r^p):=continuous_id.rpow_const (fun _=>Or.inr hp.le)
  have C:ContinuousOn M (uIcc 0 1):=by simpa using c
  have k:Continuous (fun r:ℝ=>A*(r*r^p)-r):=continuous_const.mul (continuous_id.mul cr) |>.sub continuous_id
  have intM:= (k.continuousOn.mul C).intervalIntegrable (μ:=volume)
  have intT:= (k.mul (continuous_const (y:=M t))).intervalIntegrable (0:ℝ) 1 (μ:=volume)
  have lower: (∫r in (0:ℝ)..1,(A*(r*r^p)-r)*M t)≤∫r in (0:ℝ)..1,(A*(r*r^p)-r)*M r:=by
    apply intervalIntegral.integral_mono_on zero_le_one intT intM
    intro r hr
    by_cases below:r≤t
    · have a:r^p≤1/A:=power ▸ Real.rpow_le_rpow hr.1 below hp.le
      have sign:A*(r*r^p)-r≤0:=by nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ ap).mp a) hr.1]
      exact mul_le_mul_of_nonpos_left (mono hr ht below) sign
    · have a:1/A≤r^p:=power ▸ Real.rpow_le_rpow tp.le (le_of_not_ge below) hp.le
      have sign:0≤A*(r*r^p)-r:=by nlinarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ ap).mp a) hr.1]
      exact mul_le_mul_of_nonneg_left (mono ht hr (le_of_not_ge below)) sign
  have norm:(∫r in (0:ℝ)..1,(A*(r*r^p)-r)*M t)=0:=by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (f:=fun r:ℝ=>A*(r*r^p)) (g:=fun r:ℝ=>r)
       ((continuous_const.mul (continuous_id.mul cr)).intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
       intervalIntegral.integral_const_mul,mom,integral_id]
    dsimp [A];field_simp [show p+2≠0 by linarith] <;> ring
  rw [norm] at lower
  have e(r:ℝ):(A*(r*r^p)-r)*M r=A*((r*r^p)*M r)-r*M r:=by ring
  simp_rw [e] at lower
  rw [intervalIntegral.integral_sub (f:=fun r:ℝ=>A*(r*r^p*M r)) (g:=fun r:ℝ=>r*M r)
    ((continuousOn_const.mul ((continuous_id.mul cr).continuousOn.mul C)).intervalIntegrable)
    (continuous_id.continuousOn.mul C).intervalIntegrable,intervalIntegral.integral_const_mul] at lower
  exact sub_nonneg.mp lower

end DiskSobolev
