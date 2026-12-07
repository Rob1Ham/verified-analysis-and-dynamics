/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import CapHeatMeans
import CapLevelClosure
import DyadicHeat
import PositiveApproximation

noncomputable section
open Set MeasureTheory Filter Real SphereExtension SphericalHarmonics
open scoped Topology ENNReal
namespace SpherePoisson

/-- The centered spherical-cap maximal operator (cf. Knopf 1987, eq. (2), p. 78), using the closed chordal cap, all radii from
zero to two, and the absolute value of the possibly complex datum. -/
def chordalMaximal {n:ℕ} (f:S n → ℂ) (x:S n) : ℝ≥0∞ :=
  ⨆ t : {t:ℝ // t∈Icc 0 2}, ENNReal.ofReal
    ((∫ y in ClosedCaps.closed x t, ‖f y‖ ∂μ n)/(μ n).real (ClosedCaps.closed x t))

theorem chordalMaximal_eq {n:ℕ} (hn:2≤n) (f:S n → ℂ) (x:S n) :
    chordalMaximal f x = intrinsicMaximal x (fun y => ‖f y‖) := by
  have equalCaps {θ:ℝ} (h:θ∈Ioc 0 Real.pi) :
      (∫ y in AngularCaps.ball x θ, ‖f y‖ ∂μ n)/(μ n).real (AngularCaps.ball x θ) =
      (∫ y in ClosedCaps.closed x (2*sin (θ/2)), ‖f y‖ ∂μ n)/
        (μ n).real (ClosedCaps.closed x (2*sin (θ/2))) := by
    have s := AngularCaps.closed_ae hn x h
    rw [setIntegral_congr_set s,Measure.real,Measure.real,measure_congr s]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨t,tp,hi⟩
    rcases tp.eq_or_lt with rfl | tp
    · have area0 : (μ n).real (ClosedCaps.closed x 0)=0 := by
        have h := ClosedCaps.formula hn x (show (0:ℝ)≤0 by norm_num) (by norm_num : (0:ℝ)≤2)
        simpa [SphericalCapBounds.sphericalCapMeasure] using h
      simp [area0]
    · let θ := 2*arcsin (t/2)
      have hθ : θ∈Ioc 0 Real.pi := ⟨by dsimp [θ]; exact mul_pos (by norm_num) (arcsin_pos.mpr (by linarith)),
        by dsimp [θ]; linarith [arcsin_le_pi_div_two (t/2)]⟩
      have hrad : 2*sin (θ/2)=t := by
        rw [show θ/2=arcsin (t/2) by dsimp [θ];ring,sin_arcsin (by linarith) (by linarith)]
        ring
      have h := equalCaps hθ
      rw [hrad] at h
      exact (congrArg ENNReal.ofReal h.symm).le.trans
        (le_iSup (fun a : {a:ℝ // a∈Ioc 0 Real.pi} => ENNReal.ofReal ((∫ y in AngularCaps.ball x a, ‖f y‖ ∂μ n)/(μ n).real (AngularCaps.ball x a))) ⟨θ,hθ⟩)
  · apply iSup_le
    intro θ
    have r := AngularCaps.radii θ.property
    exact (congrArg ENNReal.ofReal (equalCaps θ.property)).le.trans
      (le_iSup (fun t : {t:ℝ // t∈Icc 0 2} => ENNReal.ofReal ((∫ y in ClosedCaps.closed x t, ‖f y‖ ∂μ n)/(μ n).real (ClosedCaps.closed x t))) ⟨_,r.1.le,r.2⟩)

/-- The single factor 12000n is independent of input, threshold and pole. -/
theorem finite_trace_weak {m:ℕ} (hm:1≤m) {ι:Type} (A:FiniteHeatData m ι)
    (initial:∀x,0≤A.temperature 0 (x:Surface m)) {level:ℝ} (lp:0<level) :
    level*(μ (m+1)).real {x | ENNReal.ofReal level < intrinsicMaximal x (fun z => A.temperature 0 z)}
      ≤ (12000*(m+1:ℝ)) * ∫x:Surface m,A.temperature 0 x ∂μ (m+1) := by
  let K : ℝ := 12000*(m+1:ℝ)
  have kp : 0<K := by dsimp [K];positivity
  have inclusion : {x | ENNReal.ofReal level < intrinsicMaximal x (fun z => A.temperature 0 z)} ⊆
      {x | ENNReal.ofReal (level/K) < A.heatMaximal x} := by
    intro x high
    change ENNReal.ofReal (level/K) < A.heatMaximal x
    by_contra! small
    change A.heatMaximal x ≤ ENNReal.ofReal (level/K) at small
    have dom := FiniteHeatData.cap_heat_maximal_numeric m hm ι A initial x
    have b := dom.trans (mul_le_mul_right small (ENNReal.ofReal K))
    rw [←ENNReal.ofReal_mul kp.le, show K*(level/K)=level by field_simp] at b
    exact (not_lt_of_ge b) high
  have time := A.heatMaximal_weak hm initial (div_pos lp kp)
  have bd := (mul_le_mul_of_nonneg_left (measureReal_mono inclusion) (div_pos lp kp).le).trans time
  calc
    _ = K*((level/K)*(μ (m+1)).real {x | ENNReal.ofReal level < intrinsicMaximal x (fun z => A.temperature 0 z)}) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left bd kp.le

/-- The integrable surface datum at the printed strict threshold, with the
same coefficient as for the finite harmonic expansions. -/
theorem integrable_weak {m:ℕ} (hm:1≤m) (f:Surface m→ℝ) (hf:Integrable f (μ (m+1)))
    (pos:0 ≤ᵐ[μ (m+1)] f) {level:ℝ} (lp:0<level) :
    level*(μ (m+1)).real {x | ENNReal.ofReal level < intrinsicMaximal x f}
      ≤ (12000*(m+1:ℝ))*∫x,f x ∂μ (m+1) := by
  obtain ⟨A,positive,lim⟩ := positive_harmonic_L1_sequence hm hf pos
  let F := fun (j:ℕ) (x:Surface m) => (A j).2.temperature 0 x
  have integ (j:ℕ) : Integrable (F j) (μ (m+1)) := (A j).2.integrable_temperature 0
  apply intrinsic_weak_limit f hf F integ _ lp (fun j => finite_trace_weak hm (A j).2 (positive j) lp)
  have lim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim
  rw [ENNReal.ofReal_zero] at lim'
  apply lim'.congr
  intro j
  simpa only [F, Function.comp_apply, Real.norm_eq_abs] using
    (ofReal_integral_norm_eq_lintegral_eNorm (f:=fun x => F j x-f x) ((integ j).sub hf))

/-- Knopf (1987), p. 78, Theorem (3), for every complex integrable
representative, with the printed cap and an explicit absolute constant. -/
theorem journal_three (n:ℕ) (hn:3≤n) (f:S n→ℂ) (hf:Integrable f (μ n)) {level:ℝ} (lp:0<level) :
    (μ n).real {x | ENNReal.ofReal level < chordalMaximal f x}
      ≤ (12000*(n:ℝ)/level)*(∫x,‖f x‖ ∂μ n) := by
  cases n with
  | zero => omega
  | succ m =>
    have h := integrable_weak (m:=m) (by omega) (fun x=>‖f x‖) hf.norm
      (Eventually.of_forall (fun x=>norm_nonneg _)) lp
    simp_rw [chordalMaximal_eq (by omega : 2≤m+1)]
    rw [show 12000*((m+1:ℕ):ℝ)/level*(∫x,‖f x‖ ∂μ (m+1)) =
      ((12000*(m+1:ℝ))*(∫x,‖f x‖ ∂μ (m+1)))/level by push_cast;ring]
    exact (le_div_iff₀ lp).mpr (by simpa only [mul_comm level] using h)

/-- The convention for c immediately preceding (3) on p. 78. -/
theorem journal_constant : 0 < (12000:ℝ) ∧ (12000:ℝ) < 10^6 := by norm_num

end SpherePoisson
