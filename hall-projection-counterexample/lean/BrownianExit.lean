import BrownianBall
import PhaseScales
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace HallBrownian

theorem normal_interval {m a b : ℝ} {v : ℝ≥0} (hv : 0<v) (hab : a≤b) :
    (gaussianReal m v).real (Icc a b)≤(b-a)*(Real.sqrt (2*π*v))⁻¹ := by
  let C := (Real.sqrt (2*π*v))⁻¹
  have hp (x : ℝ) : gaussianPDFReal m v x≤C := by
    change C*Real.exp (-(x-m)^2/(2*v))≤C
    calc _ ≤ C*1 := by
           apply mul_le_mul_of_nonneg_left _ (show 0≤C by dsimp only [C];positivity)
           apply Real.exp_le_one_iff.mpr
           exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
         _ = _ := mul_one _
  rw [measureReal_def,gaussianReal_apply_eq_integral _ hv.ne',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg m v))]
  apply (setIntegral_mono_on (integrable_gaussianPDFReal m v).integrableOn
    (g:=fun _ : ℝ => C) (integrableOn_const (by simp)) measurableSet_Icc (fun x _ => hp x)).trans
  rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]

/-- In any positive finite dimension, the actual ball process exits
in finite time almost surely. This only uses one coordinate and does not
assume path continuity, joint independence, or any exit distribution. -/
theorem exits_almost_surely {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 0<d) (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ j,IsBrownianReal (B j) P) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0,1≤‖ballPath B t ω‖ := by
  let A : Set Ω := {ω | ∀ t : ℝ≥0, ‖ballPath B t ω‖<1}
  let q := P.real A
  have q0 : 0≤q := measureReal_nonneg
  let r := Real.sqrt d
  have rp : 0<r := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  let j : Fin d := ⟨0,hd⟩
  have zero : q=0 := by
    by_contra h
    have qp : 0<q := lt_of_le_of_ne q0 (Ne.symm h)
    let K := 4*r/q+1
    have kp : 0<K := by dsimp [K];positivity
    let t : ℝ≥0 := ⟨K^2,sq_nonneg _⟩
    have tv : 0<t := by exact_mod_cast (sq_pos_of_pos kp)
    have H := (hB j).toIsPreBrownianReal.hasLaw_eval t
    have s : A ⊆ {ω | B j t ω∈Icc (-r) r} := by
      intro ω hω
      have ay := hω t
      have bound := (PiLp.norm_apply_le (ballPath B t ω) j).trans_lt ay
      change |r⁻¹*B j t ω|<1 at bound
      rw [abs_mul,abs_of_pos (inv_pos.mpr rp),inv_mul_eq_div,(div_lt_one rp)] at bound
      exact abs_le.mp bound.le
    have law := H.measureReal_eq (p:=fun x => x∈Icc (-r) r) measurableSet_Icc
    have peak := peak_at_scale (v:=t) kp (by rfl)
    have bound := (measureReal_mono s).trans (law.le.trans (normal_interval (m:=0) tv (by linarith : -r≤r)))
    have combined := bound.trans (mul_le_mul_of_nonneg_left peak (by linarith : 0≤r- -r))
    change q≤(r- -r)*(1/K) at combined
    rw [mul_one_div,(le_div_iff₀ kp)] at combined
    have id : q*K=4*r+q := by dsimp [K];field_simp <;> ring
    linarith
  have nul : P A=0 := (measureReal_eq_zero_iff (measure_ne_top P A)).mp zero
  rw [ae_iff]
  convert nul using 2
  ext ω;simp [A]

end HallBrownian
