/-
Transversality at `(β, C) = (5, 1/2)` for Case #94 (`m(1/2) = 1`, `m'(1/2) = -40/207`).
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace NonconvergentOrbits.Case94

open Filter Topology

/-- The parameter `C` as a function of the real root `r` of the characteristic polynomial. -/
noncomputable def Cpar (r : ℝ) : ℝ :=
  -(6 * r ^ 3 - 5 * r ^ 2 + 5) / (6 * r ^ 3 - 5 * r ^ 2 + 6 * r - 1)

theorem Cpar_at : Cpar (-1 / 2) = 1 / 2 := by
  unfold Cpar
  norm_num

/-- The derivative of a real cubic polynomial. -/
theorem hasStrictDerivAt_cubic (a b c d x : ℝ) :
    HasStrictDerivAt (fun r : ℝ => a * r ^ 3 + b * r ^ 2 + c * r + d)
      (3 * a * x ^ 2 + 2 * b * x + c) x := by
  have hid := hasStrictDerivAt_id x
  have h := ((((hid.fun_pow 3).const_mul a).add ((hid.fun_pow 2).const_mul b)).add
    (hid.const_mul c)).add (hasStrictDerivAt_const x d)
  have hf : (fun r : ℝ => a * r ^ 3 + b * r ^ 2 + c * r + d)
      = (((fun y : ℝ => a * id y ^ 3) + fun y : ℝ => b * id y ^ 2) + fun y : ℝ => c * id y)
        + fun _ : ℝ => d := by
    funext r
    simp
  have hv : 3 * a * x ^ 2 + 2 * b * x + c
      = a * ((3 : ℕ) * id x ^ (3 - 1) * 1) + b * ((2 : ℕ) * id x ^ (2 - 1) * 1) + c * 1 + 0 := by
    simp
    ring
  rw [hf, hv]
  exact h

/-- `dC/dr = 23/8` at `r = -1/2`. -/
theorem hasStrictDerivAt_Cpar : HasStrictDerivAt Cpar (23 / 8) (-1 / 2) := by
  have hN := hasStrictDerivAt_cubic 6 (-5) 0 5 (-1 / 2)
  have hD := hasStrictDerivAt_cubic 6 (-5) 6 (-1) (-1 / 2)
  have h := hN.neg.fun_div hD (by norm_num)
  have hf : Cpar = fun y : ℝ =>
      (-fun r : ℝ => 6 * r ^ 3 + -5 * r ^ 2 + 0 * r + 5) y
        / (6 * y ^ 3 + -5 * y ^ 2 + 6 * y + -1) := by
    funext y
    unfold Cpar
    simp only [Pi.neg_apply]
    ring
  rw [hf]
  convert h using 1
  norm_num

/-- If `C = Cpar r` then `r` is a root of the characteristic polynomial at `C`. -/
theorem root_of_Cpar {r C : ℝ} (hD : 6 * r ^ 3 - 5 * r ^ 2 + 6 * r - 1 ≠ 0) (h : Cpar r = C) :
    6 * r ^ 3 - 5 * r ^ 2 + 5 + C * (6 * r ^ 3 - 5 * r ^ 2 + 6 * r - 1) = 0 := by
  unfold Cpar at h
  rw [div_eq_iff hD] at h
  linarith

/-- A non-real root of a real quadratic `z² - s z + m` has squared modulus `m`. -/
theorem normSq_of_quadratic {z : ℂ} {s m : ℝ} (hz : z.im ≠ 0)
    (h : z ^ 2 - (s : ℂ) * z + (m : ℂ) = 0) : Complex.normSq z = m := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have h1 : z.im * (2 * z.re - s) = 0 := by linarith
  have h2 : 2 * z.re - s = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hz
    · exact h
  rw [Complex.normSq_apply]
  have h3 : s = 2 * z.re := by linarith
  rw [h3] at hre
  nlinarith

/-- A real quadratic `z² - s z + m` with `s² < 4m` has a non-real root. -/
theorem exists_nonreal_root {s m : ℝ} (hd : s ^ 2 < 4 * m) :
    ∃ z : ℂ, z.im ≠ 0 ∧ z ^ 2 - (s : ℂ) * z + (m : ℂ) = 0 := by
  have hpos : 0 < 4 * m - s ^ 2 := by linarith
  have hpos' : 0 < 4 * m - s * s := by nlinarith
  refine ⟨⟨s / 2, Real.sqrt (4 * m - s * s) / 2⟩, ?_, ?_⟩
  · have := Real.sqrt_pos.mpr hpos'
    simp
    linarith
  · have hsq := Real.mul_self_sqrt hpos'.le
    apply Complex.ext
    · simp [pow_two]
      linarith
    · simp [pow_two]
      ring

theorem transversality_factor :
    ∃ r m : ℝ → ℝ,
      r (1 / 2) = -1 / 2 ∧ m (1 / 2) = 1 ∧
      HasDerivAt r (8 / 23) (1 / 2) ∧ HasDerivAt m (-40 / 207) (1 / 2) ∧
      (∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ), ∀ z : ℂ,
        6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z + (5 - (C : ℂ))
          = 6 * ((C : ℂ) + 1) * (z - (r C : ℂ)) *
              (z ^ 2 - ((5 / 6 - r C : ℝ) : ℂ) * z + (m C : ℂ))) ∧
      (∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ), (5 / 6 - r C) ^ 2 < 4 * m C) ∧
      (∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ), C + 1 ≠ 0) := by
  have h0 : (23 / 8 : ℝ) ≠ 0 := by norm_num
  have hS := hasStrictDerivAt_Cpar
  set r : ℝ → ℝ := hS.localInverse Cpar (23 / 8) (-1 / 2) h0 with hr_def
  have hr_at' : r (Cpar (-1 / 2)) = -1 / 2 := (hS.eventually_left_inverse h0).self_of_nhds
  have hr_at : r (1 / 2) = -1 / 2 := by rw [← Cpar_at]; exact hr_at'
  have hr_right : ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ), Cpar (r C) = C := by
    have := hS.eventually_right_inverse h0
    rwa [Cpar_at] at this
  have hr_strict : HasStrictDerivAt r (23 / 8 : ℝ)⁻¹ (Cpar (-1 / 2)) := hS.to_localInverse h0
  have hr_deriv : HasDerivAt r (8 / 23) (1 / 2) := by
    have := hr_strict.hasDerivAt
    rw [Cpar_at] at this
    convert this using 1
    norm_num
  have hr_cont : ContinuousAt r (1 / 2) := hr_deriv.continuousAt
  set m : ℝ → ℝ := fun C => -(5 - C) / (6 * (C + 1) * r C) with hm_def
  have hm_at : m (1 / 2) = 1 := by
    simp only [hm_def, hr_at]
    norm_num
  have hm_deriv : HasDerivAt m (-40 / 207) (1 / 2) := by
    have hnum : HasDerivAt (fun C : ℝ => -(5 - C)) 1 (1 / 2) := by
      have h := (hasDerivAt_id (1 / 2 : ℝ)).sub_const 5
      have hf : (fun C : ℝ => -(5 - C)) = fun C : ℝ => id C - 5 := by
        funext C
        simp
      rw [hf]
      exact h
    have hC1 : HasDerivAt (fun C : ℝ => 6 * (C + 1)) 6 (1 / 2) := by
      have h := ((hasDerivAt_id (1 / 2 : ℝ)).add_const 1).const_mul 6
      simpa using h
    have hden : HasDerivAt (fun C : ℝ => 6 * (C + 1) * r C)
        (6 * r (1 / 2) + 6 * ((1 / 2 : ℝ) + 1) * (8 / 23)) (1 / 2) := hC1.mul hr_deriv
    have hne : 6 * ((1 / 2 : ℝ) + 1) * r (1 / 2) ≠ 0 := by rw [hr_at]; norm_num
    have h := hnum.fun_div hden hne
    convert h using 1
    rw [hr_at]
    norm_num
  have hm_cont : ContinuousAt m (1 / 2) := hm_deriv.continuousAt
  have e_r : ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ), r C ≠ 0 :=
    hr_cont.eventually_ne (by rw [hr_at]; norm_num)
  have e_D : ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ), 6 * r C ^ 3 - 5 * r C ^ 2 + 6 * r C - 1 ≠ 0 := by
    have hc : ContinuousAt (fun C : ℝ => 6 * r C ^ 3 - 5 * r C ^ 2 + 6 * r C - 1) (1 / 2) := by
      have hp : Continuous fun t : ℝ => 6 * t ^ 3 - 5 * t ^ 2 + 6 * t - 1 := by fun_prop
      exact hp.continuousAt.comp hr_cont
    exact hc.eventually_ne (by rw [hr_at]; norm_num)
  have e_C : ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ), C + 1 ≠ 0 := by
    have hc : ContinuousAt (fun C : ℝ => C + 1) (1 / 2) := by fun_prop
    exact hc.eventually_ne (by norm_num)
  have e_disc : ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ), (5 / 6 - r C) ^ 2 < 4 * m C := by
    have hl : ContinuousAt (fun C : ℝ => (5 / 6 - r C) ^ 2) (1 / 2) :=
      (continuousAt_const.sub hr_cont).pow 2
    have hrt : ContinuousAt (fun C : ℝ => 4 * m C) (1 / 2) := continuousAt_const.mul hm_cont
    exact hl.eventually_lt hrt (by rw [hm_at, hr_at]; norm_num)
  refine ⟨r, m, hr_at, hm_at, hr_deriv, hm_deriv, ?_, e_disc, e_C⟩
  filter_upwards [hr_right, e_r, e_D, e_C] with C hCr hr0 hD hC1 z
  have hroot := root_of_Cpar hD hCr
  have hm1 : 6 * (C + 1) * r C * m C = -(5 - C) := by
    simp only [hm_def]
    field_simp
  have hm2 : 6 * (C + 1) * (m C + r C * (5 / 6 - r C)) = 6 * C := by
    have hmul : r C * (6 * (C + 1) * (m C + r C * (5 / 6 - r C)) - 6 * C) = 0 := by
      linear_combination hm1 - hroot
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hr0
    · linarith
  have hm1' : (6 * ((C : ℂ) + 1) * (r C : ℂ) * (m C : ℂ)) = -(5 - (C : ℂ)) := by
    have h := congrArg (fun t : ℝ => (t : ℂ)) hm1
    push_cast at h
    linear_combination h
  have hm2' : (6 * ((C : ℂ) + 1) * ((m C : ℂ) + (r C : ℂ) * (5 / 6 - (r C : ℂ)))) = 6 * (C : ℂ) := by
    have h := congrArg (fun t : ℝ => (t : ℂ)) hm2
    push_cast at h
    linear_combination h
  push_cast
  linear_combination (-z) * hm2' + hm1'

theorem transversality_modulus :
    ∃ m : ℝ → ℝ,
      m (1 / 2) = 1 ∧ HasDerivAt m (-40 / 207) (1 / 2) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ),
        (∃ z : ℂ, z.im ≠ 0 ∧
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0 →
          Complex.normSq z = m C := by
  obtain ⟨r, m, _, hm_at, _, hm_deriv, hfac, hdisc, hC1⟩ := transversality_factor
  refine ⟨m, hm_at, hm_deriv, ?_⟩
  filter_upwards [hfac, hdisc, hC1] with C hF hd hC
  have hC' : (6 * ((C : ℂ) + 1)) ≠ 0 := by
    have : ((C + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC
    push_cast at this
    exact mul_ne_zero (by norm_num) this
  constructor
  · obtain ⟨z, hz, hq⟩ := exists_nonreal_root hd
    exact ⟨z, hz, by rw [hF z, hq, mul_zero]⟩
  · intro z hz hP
    rw [hF z] at hP
    rcases mul_eq_zero.mp hP with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hC'
      · exfalso
        apply hz
        have := congrArg Complex.im (sub_eq_zero.mp h')
        simpa using this
    · exact normSq_of_quadratic hz h

theorem transversality_norm :
    ∃ ρ : ℝ → ℝ,
      ρ (1 / 2) = 1 ∧ HasDerivAt ρ (-20 / 207) (1 / 2) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 2 : ℝ),
        (∃ z : ℂ, z.im ≠ 0 ∧
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          6 * ((C : ℂ) + 1) * z ^ 3 - 5 * ((C : ℂ) + 1) * z ^ 2 + 6 * (C : ℂ) * z
            + (5 - (C : ℂ)) = 0 →
          ‖z‖ = ρ C := by
  obtain ⟨m, hm_at, hm_deriv, hev⟩ := transversality_modulus
  refine ⟨fun C => Real.sqrt (m C), by show Real.sqrt (m (1 / 2)) = 1; rw [hm_at, Real.sqrt_one], ?_, ?_⟩
  · have h := hm_deriv.sqrt (by rw [hm_at]; norm_num)
    rw [hm_at, Real.sqrt_one] at h
    convert h using 1
    norm_num
  · filter_upwards [hev] with C hC
    refine ⟨hC.1, fun z hz hP => ?_⟩
    rw [Complex.norm_def, hC.2 z hz hP]

end NonconvergentOrbits.Case94
