/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import CapEstimates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Real
namespace SphericalCapBounds
/-- In the first interval of Li (1-5), the entire factor is at most 3n. -/
theorem small_factor (n : ℕ) (hn : 2≤n) {t : ℝ} (ht : 0<t)
    (ht' : t≤1/Real.sqrt (n:ℝ)) :
    (n:ℝ)*(1+Real.sqrt ((n:ℝ)*Real.log (1/(1-t/Real.sqrt (n:ℝ))))) ≤ 3*(n:ℝ) := by
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hn' : 0<(n:ℝ) := by linarith
  let s := t/Real.sqrt (n:ℝ)
  have hS : s≤1/(n:ℝ) := by
    dsimp [s];rw [div_le_iff₀ (Real.sqrt_pos.mpr hn')]
    apply ht'.trans
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_div_iff₀ (Real.sqrt_pos.mpr hn') hn').2 (by rw [Real.mul_self_sqrt hn'.le];ring_nf; exact le_rfl)
  have hhalf : s≤1/2 := hS.trans (by gcongr <;> linarith)
  have hden : 0<1-s := by linarith
  have hv := Real.log_le_sub_one_of_pos (one_div_pos.mpr hden)
  have hx : 1/(1-s)-1 ≤ 2/(n:ℝ) := by
    rw [sub_le_iff_le_add];apply (div_le_iff₀ hden).2
    have hs' := (le_div_iff₀ hn').1 hS
    field_simp [hn'.ne']; nlinarith
  have hlog := mul_le_mul_of_nonneg_left (hv.trans hx) hn'.le
  have hB : (n:ℝ)*Real.log (1/(1-s))≤4 := by
    calc _ ≤ _ := hlog
         _ = 2 := by field_simp
         _ ≤ 4 := by norm_num
  have hsqrt := Real.sqrt_le_sqrt hB
  rw [show (Real.sqrt (4:ℝ))=2 by norm_num] at hsqrt
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hsqrt]: 1+Real.sqrt ((n:ℝ)*Real.log (1/(1-s)))≤3) hn'.le) (le_of_eq (mul_comm _ _))

theorem final_factor (n : ℕ) (hn : 2≤n) :
    1+Real.sqrt ((n:ℝ)*Real.log (n:ℝ)) ≤ 2*(n:ℝ) := by
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0<(n:ℝ))
  have hB : (n:ℝ)*Real.log (n:ℝ)≤(n:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n : 0≤(n:ℝ)), Nat.cast_nonneg n (α:=ℝ)]
  have h := Real.sqrt_le_sqrt hB
  rw [Real.sqrt_sq (Nat.cast_nonneg _)] at h
  linarith

/-- Exact Archimedes zone surface-area formula for chordal caps on `S²`. -/
theorem three_dimensional_cap (t : ℝ) (ht : 0≤t) (ht' : t≤2) :
    sphericalCapMeasure 3 t = unitSphereArea 2 * (t^2/2) := by
  unfold sphericalCapMeasure
  norm_num only [Nat.reduceSub,pow_one]
  rw [integral_sin]
  rw [Real.cos_two_mul,Real.cos_arcsin]
  have h : 0≤1-(t/2)^2 := by nlinarith [mul_nonneg (show 0≤2-t by linarith) (show 0≤2+t by linarith)]
  rw [Real.sq_sqrt h,Real.cos_zero]; ring

/-- A uniform positive fraction of surface area suffices at the start of
the large-radius range `√(2(1 - 1/n)) ≤ t ≤ 2` (cf. Knopf 1987, eq. (6)). -/
theorem explicit_large_cap_fraction : ∀ n : ℕ, 2≤n →
  ∀ t : ℝ, Real.sqrt (2*(1-1/(n:ℝ))) ≤ t → t≤2 →
    ((1 / (4 * Real.pi * Real.exp 1))/4)*unitSphereArea n ≤ sphericalCapMeasure n t := by
  let c:ℝ:=(1 / (4 * Real.pi * Real.exp 1))
  have hc:0<c:=by dsimp [c];positivity
  have cap:=explicit_li_cap_bound
  intro n hn t ht ht'
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hi : 0 < 1/(n:ℝ) := by positivity
  have hin : 1/(n:ℝ) ≤ 1/2 := by gcongr <;> linarith
  let v := Real.sqrt (2*(1-1/(n:ℝ)))
  have hv : 0<v := Real.sqrt_pos.mpr (by linarith)
  have hv2 : v^2=2*(1-1/(n:ℝ)) := Real.sq_sqrt (by linarith)
  have hvt : v ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  let s := v*Real.sqrt (1-v^2/4)
  have ha : 0≤1-v^2/4 := by rw [hv2];linarith
  have hs : 0≤s := mul_nonneg hv.le (Real.sqrt_nonneg _)
  have hs2 : s^2 = 1-(1/(n:ℝ))^2 := by
    dsimp [s];rw [mul_pow,Real.sq_sqrt ha,hv2];ring
  have hs1 : s≤1 := by nlinarith [sq_nonneg (1/(n:ℝ)),sq_nonneg (s-1)]
  have hi2 : 1-s ≤ (1/(n:ℝ))^2 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)]
  have hQ : (n:ℝ)*(1-s)+s ≤ 2 := by
    calc _ ≤ (n:ℝ)*(1/(n:ℝ))^2+1 := add_le_add (mul_le_mul_of_nonneg_left hi2 hn0.le) hs1
         _ = 1/(n:ℝ)+1 := by field_simp
         _ ≤ 2 := by linarith
  have hQpos : 0<(n:ℝ)*(1-s)+s := by nlinarith [mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (sub_nonneg.mpr hs1)]
  have hiQ : (1/2:ℝ)≤((n:ℝ)*(1-s)+s)^(-(1:ℝ)/2) := by
    rw [show -(1:ℝ)/2= -(1/2) by ring,Real.rpow_neg hQpos.le,←Real.sqrt_eq_rpow,inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hQpos)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  let z := 1-(1/(n:ℝ))^2
  have hz : 0<z := by dsimp [z];nlinarith [mul_nonneg (by linarith : 0≤1-1/(n:ℝ)) (by linarith : 0≤1+1/(n:ℝ))]
  have hzs : z≤1 := by dsimp [z];nlinarith [sq_nonneg (1/(n:ℝ))]
  have hbern := one_add_mul_le_pow (show -2≤ -((1/(n:ℝ))^2) by dsimp [z] at hz;linarith) n
  have hzN : (1/2:ℝ) ≤ z^n := by
    have hinv : (n:ℝ)*(1/(n:ℝ))^2=1/(n:ℝ) := by field_simp
    dsimp [z]; rw [sub_eq_add_neg]; linarith only [hbern,hinv,hin]
  have hzE : (1/2:ℝ)≤z^(((n:ℝ)-1)/2) := hzN.trans (by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hz hzs (by linarith))
  have base : v^2*(1-v^2/4)=z := by dsimp [z];rw [hv2];ring
  have hcap := cap n hn v hv hvt
  rw [base] at hcap
  have hArea : 0<unitSphereArea n := by unfold unitSphereArea;positivity [Real.Gamma_pos_of_pos (show 0<(n:ℝ)/2 by linarith)]
  have hmin : c/4*unitSphereArea n≤sphericalCapMeasure n v := by
    apply le_trans _ hcap
    change c/4*unitSphereArea n≤c*unitSphereArea n*((n:ℝ)*(1-s)+s)^(-(1:ℝ)/2)*z^(((n:ℝ)-1)/2)
    have hprod := mul_le_mul hiQ hzE (by norm_num : (0:ℝ)≤1/2) (Real.rpow_nonneg hQpos.le _)
    nlinarith only [mul_le_mul_of_nonneg_left hprod (mul_nonneg hc.le hArea.le)]
  apply hmin.trans
  unfold sphericalCapMeasure
  have ha' : 0≤unitSphereArea (n-1) := by
    unfold unitSphereArea
    have hN' : 0 < ((n-1:ℕ):ℝ)/2 := by positivity [show 0<n-1 by omega]
    exact (div_pos (by positivity) (Real.Gamma_pos_of_pos hN')).le
  apply mul_le_mul_of_nonneg_left _ ha'
  apply intervalIntegral.integral_mono_interval
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (by positivity))
  · exact mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin (by linarith)) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le _)
    linarith only [hu.2,Real.arcsin_le_pi_div_two (t/2)]
  · exact (Real.continuous_sin.pow _).intervalIntegrable _ _

theorem large_cap_fraction : ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, 2≤n →
  ∀ t : ℝ, Real.sqrt (2*(1-1/(n:ℝ))) ≤ t → t≤2 →
    c*unitSphereArea n ≤ sphericalCapMeasure n t :=
  ⟨(1 / (4 * Real.pi * Real.exp 1))/4,by positivity,explicit_large_cap_fraction⟩

end SphericalCapBounds
