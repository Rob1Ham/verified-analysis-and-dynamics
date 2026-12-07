/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import HeatComparison
import TimeAverages
import MaximalAverages

set_option maxHeartbeats 800000
noncomputable section
open Set Real MeasureTheory
open scoped ENNReal
open CapCoordinates
namespace SphericalHarmonics.FiniteHeatData
variable {m : ℕ} {ι : Type*}

/-- Maximal time average at a pole, with the actual heat evolution and real time integral. -/
def heatMaximal (A : FiniteHeatData m ι) (x : SpherePoisson.S (m+1)) : ℝ≥0∞ :=
  ⨆ r : {t : ℝ // 0<t}, ENNReal.ofReal (|∫ t in Ioc (0:ℝ) r.val, A.temperature t x| / r.val)

theorem nonnegative_time_means (A : FiniteHeatData m ι) (x : SpherePoisson.S (m+1))
    (initial : ∀ z : SpherePoisson.S (m+1), 0≤A.temperature 0 z) :
    SphericalLaplace.maximal_time_average (fun t => ENNReal.ofReal (A.temperature t x)) = A.heatMaximal x := by
  unfold SphericalLaplace.maximal_time_average heatMaximal
  apply iSup_congr
  intro r
  have meas : Continuous (fun t => A.temperature t x) :=
    by unfold temperature; fun_prop
  have integr : IntegrableOn (fun t => A.temperature t x) (Ioc (0:ℝ) r.val) :=
    meas.integrableOn_Ioc
  have pos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) r.val)] (fun t => A.temperature t x) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=r.val))] with t ht
    exact A.nonnegative initial ht.1.le x
  rw [←ofReal_integral_eq_lintegral_ofReal integr pos,abs_of_nonneg (integral_nonneg_of_ae pos),
      ENNReal.ofReal_div_of_pos r.property]

/-- The subordination integral is absolutely defined on every finite signed expansion. -/
theorem weighted_temperature_integrable (hm : 1≤m) (A : FiniteHeatData m ι)
    (x : SpherePoisson.S (m+1)) {l : ℝ} (lp : 0<l) :
    IntegrableOn (fun t => SphericalLaplace.density (((m+1:ℝ)-2)/2) l t * A.temperature t x)
      (Ioi (0:ℝ)) := by
  let n := m+1
  let a := ((n:ℝ)-2)/2
  let mode (i : ι) (t : ℝ) := exp (-((A.degree i:ℝ)*(A.degree i+n-2))*t)
  have integr (i : ι) (_ : i∈A.terms) :
      IntegrableOn (fun t => SphericalLaplace.density a l t * (mode i t * A.mode i x)) (Ioi (0:ℝ)) := by
    have weight : IntegrableOn (fun t => SphericalLaplace.density a l t * mode i t) (Ioi (0:ℝ)) :=
      Integrable.of_integral_ne_zero ((SphericalLaplace.degree_transform (n:=n) (by dsimp [n];omega)
        (A.degree i) lp).trans_ne (exp_pos _).ne')
    simpa only [IntegrableOn,mul_assoc] using weight.mul_const (A.mode i x)
  simpa only [IntegrableOn,temperature,Finset.mul_sum,a,mode,n,Nat.cast_add,Nat.cast_one] using
    integrable_finsetSum A.terms integr

/-- Ergodic heat-average bound on nonnegative finite harmonic traces (cf. Knopf 1987, eq. (18)), with the centered dimensional
shift and a common numerical factor for every ambient dimension at least two. -/
theorem poisson_time_bound (hm : 1≤m) (A : FiniteHeatData m ι) (x : SpherePoisson.S (m+1))
    (initial : ∀ z : SpherePoisson.S (m+1), 0≤A.temperature 0 z) {l : ℝ} (lp : 0<l) :
    ENNReal.ofReal (SpherePoisson.extension (fun y => A.temperature 0 y) (exp (-l)) x)
      ≤ ENNReal.ofReal (3*(1+sqrt ((m+1:ℝ)*l))) * A.heatMaximal x := by
  let a : ℝ := ((m+1:ℝ)-2)/2
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have an : 0≤a := by dsimp [a];linarith
  let f := fun t => A.temperature t x
  have fc : Continuous f := by dsimp only [f,temperature]; fun_prop
  have comp := (classical_heat_subordination hm A.terms A.degree A.mode A.harmonic A.homogeneous x lp).2
  have eqn : SpherePoisson.extension (fun y => A.temperature 0 y) (exp (-l)) x =
      ∫ t in Ioi (0:ℝ), SphericalLaplace.density a l t * f t := by
    simpa [temperature_zero,temperature,a,f] using comp
  have dp t (ht:0<t) := (SphericalLaplace.positive_density lp ht a).le
  have fp t (ht:0<t) : 0≤f t := A.nonnegative initial ht.le x
  let g := fun t => ENNReal.ofReal (f t)
  have profiles := SphericalLaplace.profile_bound an lp (g:=g) fc.measurable.ennreal_ofReal
  have profileseq : SphericalLaplace.maximal_time_average g=A.heatMaximal x :=
    A.nonnegative_time_means x initial
  rw [profileseq] at profiles
  have sqrtpi : 1 ≤ sqrt Real.pi := (Real.le_sqrt (by norm_num) Real.pi_pos.le).mpr (by linarith [Real.pi_gt_three])
  have sqrtal : sqrt (a*l) ≤ sqrt ((m+1:ℝ)*l) := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (by dsimp [a];linarith) lp.le)
  have hfac : 1 + (4+2*sqrt (a*l))/(2*sqrt Real.pi) ≤ 3*(1+sqrt ((m+1:ℝ)*l)) := by
    have div : (4+2*sqrt (a*l))/(2*sqrt Real.pi) ≤ 2+sqrt (a*l) := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (Real.sqrt_nonneg (a*l)) (sub_nonneg.mpr sqrtpi)]
    linarith [Real.sqrt_nonneg ((m+1:ℝ)*l)]
  have factor : 1+ENNReal.ofReal ((4+2*sqrt (a*l))/(2*sqrt Real.pi)) ≤
      ENNReal.ofReal (3*(1+sqrt ((m+1:ℝ)*l))) := by
    simpa [ENNReal.ofReal_add (show (0:ℝ)≤1 by norm_num) (show 0≤(4+2*sqrt (a*l))/(2*sqrt Real.pi) by positivity)] using ENNReal.ofReal_le_ofReal hfac
  rw [eqn]
  have integ := A.weighted_temperature_integrable hm x lp
  have pos : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t => SphericalLaplace.density a l t*f t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact mul_nonneg (dp t ht) (fp t ht)
  rw [ofReal_integral_eq_lintegral_ofReal integ pos]
  have cv := setLIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi
    (f:=fun t => ENNReal.ofReal (SphericalLaplace.density a l t*f t))
    (g:=fun t => g t*ENNReal.ofReal (SphericalLaplace.density a l t))
    (fun t ht => by
      change ENNReal.ofReal (SphericalLaplace.density a l t * f t) = ENNReal.ofReal (f t) * ENNReal.ofReal (SphericalLaplace.density a l t)
      rw [ENNReal.ofReal_mul (dp t ht),mul_comm])
  rw [cv,mul_comm (ENNReal.ofReal _)]
  exact profiles.trans (mul_le_mul_right factor _)
/-- Each pole has a finite classical time maximal average, also for signed data. -/
theorem heatMaximal_le_mode_sum (hm : 1≤m) (A : FiniteHeatData m ι) (x : SpherePoisson.S (m+1)) :
    A.heatMaximal x ≤ ENNReal.ofReal (∑ i∈A.terms, |A.mode i x|) := by
  let B := ∑ i∈A.terms, |A.mode i x|
  have mp : (1:ℝ)≤m := by exact_mod_cast hm
  have bounds (t : ℝ) (tp : 0≤t) : ‖A.temperature t x‖≤B := by
    unfold temperature
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have k0 : (0:ℝ)≤A.degree i := by positivity
    have base : (0:ℝ)≤A.degree i+(m+1:ℝ)-2 := by linarith
    have e := exp_le_one_iff.mpr (show -((A.degree i:ℝ)*(A.degree i+(m+1)-2))*t≤0 by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg k0 base)) tp)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) e
  apply iSup_le
  intro r
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ r.property).mpr
  have val := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Ioc (0:ℝ) r.val)
    (f:=fun t => A.temperature t x) (C:=B) (by simp) (fun t ht => bounds t ht.1.le)
  simpa only [Real.norm_eq_abs, Real.volume_real_Ioc_of_le r.property.le,sub_zero] using val
end SphericalHarmonics.FiniteHeatData
