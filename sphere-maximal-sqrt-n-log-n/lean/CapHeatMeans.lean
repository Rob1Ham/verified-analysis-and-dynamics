/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import HeatMeans
import HeatMass
open Set Real MeasureTheory
open scoped ENNReal
open SphericalCapBounds CapCoordinates
noncomputable section
namespace SphericalHarmonics.FiniteHeatData

/-- Li's cap-to-time comparison on the finite harmonic span, with a single
absolute prefactor for all ambient dimensions, spheres, data and radii. -/
theorem cap_heat_maximal_numeric :
    ∀ (m:ℕ) (_:1≤m) (ι:Type) (A:FiniteHeatData m ι)
      (_initial:∀ z:SpherePoisson.S (m+1), 0≤A.temperature 0 z) (x:SpherePoisson.S (m+1)),
      SpherePoisson.intrinsicMaximal x (fun z => A.temperature 0 z) ≤
        ENNReal.ofReal (12000*(m+1:ℝ))*A.heatMaximal x := by
  intro m hm ι A initial x
  let c : ℝ := 1000
  have cp : 0<c := by norm_num [c]
  let n := m+1
  have hn : 2≤n := by dsimp [n];omega
  have nn : (2:ℝ)≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  rw [show (12000:ℝ)=12*c by norm_num [c]]
  let f := fun z:SpherePoisson.S n => A.temperature 0 z
  apply iSup_le
  intro θ
  let t := 2*sin (θ.val/2)
  have ⟨tp, top⟩ := AngularCaps.radii θ.property
  change 0<t at tp
  change t≤2 at top
  have ae := AngularCaps.closed_ae hn x θ.property
  have measureEq : (SpherePoisson.μ n).real (AngularCaps.ball x θ) =
      (SpherePoisson.μ n).real (ClosedCaps.closed x t) := congrArg ENNReal.toReal (measure_congr ae)
  rw [setIntegral_congr_set ae,measureEq]
  let avg := (∫ y in ClosedCaps.closed x t,f y ∂SpherePoisson.μ n)/(SpherePoisson.μ n).real (ClosedCaps.closed x t)
  have bounds := SpherePoisson.li_1_4_numeric n hn x f (A.integrable_temperature 0) (Filter.Eventually.of_forall initial) t tp top
  have forRadius (r K : ℝ) (rp : 0<r) (r1:r<1) (kp:0≤K)
      (entry : avg≤c*K*SpherePoisson.extension f r x)
      (fac : K*(1+sqrt ((n:ℝ)*log (1/r))) ≤ 4*n) :
      ENNReal.ofReal avg ≤ ENNReal.ofReal ((12*c)*(m+1:ℝ))*A.heatMaximal x := by
    have est := A.poisson_time_bound hm x initial (neg_pos.mpr (log_neg rp r1))
    have target : ENNReal.ofReal (SpherePoisson.extension f r x) ≤
        ENNReal.ofReal (3*(1+sqrt ((n:ℝ)*log (1/r))))*A.heatMaximal x := by
      simpa only [f,n,Nat.cast_add,Nat.cast_one,one_div,log_inv,neg_neg,exp_log rp] using est
    have factor : c*K*(3*(1+sqrt ((n:ℝ)*log (1/r)))) ≤ (12*c)*(m+1:ℝ) := by
      have scalar := mul_le_mul_of_nonneg_left fac (mul_nonneg (by norm_num : (0:ℝ)≤3) cp.le)
      calc
        _ = 3*c*(K*(1+sqrt ((n:ℝ)*log (1/r)))) := by ring
        _ ≤ 3*c*(4*n) := scalar
        _ = _ := by simp only [n,Nat.cast_add,Nat.cast_one];ring
    calc ENNReal.ofReal avg ≤ ENNReal.ofReal (c*K)*ENNReal.ofReal (SpherePoisson.extension f r x) := by
           rw [←ENNReal.ofReal_mul (mul_nonneg cp.le kp)];exact ENNReal.ofReal_le_ofReal entry
         _ ≤ ENNReal.ofReal (c*K)*(ENNReal.ofReal (3*(1+sqrt ((n:ℝ)*log (1/r))))*A.heatMaximal x) :=
           mul_le_mul_right target _
         _ ≤ _ := by
           rw [←mul_assoc,←ENNReal.ofReal_mul (mul_nonneg cp.le kp)]
           exact mul_le_mul_left (ENNReal.ofReal_le_ofReal factor) _
  have sq : 1<sqrt (n:ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  by_cases small : t≤1/sqrt (n:ℝ)
  · have rt : t<sqrt (n:ℝ) := small.trans_lt (((div_lt_one (by linarith)).mpr sq).trans sq)
    apply forRadius (SpherePoisson.smallRadius n t) n
      (sub_pos.mpr ((div_lt_one (by linarith)).mpr rt))
      (sub_lt_self _ (div_pos tp (by linarith))) np.le (bounds.1 small)
    exact (small_factor n hn tp small).trans (by linarith)
  by_cases mid : t≤sqrt (2*(1-1/(n:ℝ)))
  · have low := le_of_not_ge small
    have q := pow_le_pow_left₀ tp.le mid 2
    have arg : 0≤2*(1-1/(n:ℝ)) := by
      have v := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) nn
      linarith
    rw [sq_sqrt arg] at q
    apply forRadius (SpherePoisson.middleRadius t) (sqrt (SpherePoisson.shape n t)/t)
      (by unfold SpherePoisson.middleRadius;linarith [one_div_pos.mpr np])
      (by unfold SpherePoisson.middleRadius;nlinarith [sq_pos_of_pos tp])
      (div_nonneg (sqrt_nonneg _) tp.le) (bounds.2.1 low mid)
    exact li2013_middle_factor_le_linear n hn t low mid
  have large := bounds.2.2 (le_of_not_ge mid)
  apply forRadius (1/(n:ℝ)) 1 (one_div_pos.mpr np) ((div_lt_one np).mpr (by linarith))
      zero_le_one (by simpa using large)
  simpa using (final_factor n hn).trans (show 2*(n:ℝ)≤4*n by linarith)
theorem cap_heat_maximal :
    ∃ C:ℝ, 0<C ∧ ∀ (m:ℕ) (_:1≤m) (ι:Type) (A:FiniteHeatData m ι)
      (_initial:∀ z:SpherePoisson.S (m+1), 0≤A.temperature 0 z) (x:SpherePoisson.S (m+1)),
      SpherePoisson.intrinsicMaximal x (fun z => A.temperature 0 z) ≤
        ENNReal.ofReal (C*(m+1:ℝ))*A.heatMaximal x := ⟨12000,by norm_num,cap_heat_maximal_numeric⟩

end SphericalHarmonics.FiniteHeatData
