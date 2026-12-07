import SharpKernelLower
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The region of Step 4 in Cartesian coordinates

On the first face write `z₁ = e^{iθ}` and `z₂ = ζ` with `s = 1 - Re ζ`, `v = Im ζ`.  If
`1 - r ≤ θ`, `400θ ≤ s ≤ 1/2` and `|v| ≤ s`, then `ζ` lies in the open unit disc and the
kernel section at `w = (r,r)` is at least `1/(1152 θ s²)` in modulus.
-/

noncomputable section
open Complex
open scoped ComplexConjugate
namespace BidiscSharp

theorem cone_inside {ζ:ℂ} (h1:0<1-ζ.re) (h2:1-ζ.re≤1/2) (h3:|ζ.im|≤1-ζ.re) : ‖ζ‖<1 := by
  have h := abs_le.mp h3
  have im2 : ζ.im*ζ.im ≤ (1-ζ.re)*(1-ζ.re) := by nlinarith
  have sq : ‖ζ‖^2 < 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith
  by_contra hge
  have := pow_le_pow_left₀ zero_le_one (not_lt.mp hge) 2
  linarith

/-- The pointwise bound on the region: `|S(r·conj e^{iθ}, r·conj ζ)| ≥ 1/(1152 θ s²)`. -/
theorem region_bound {r θ:ℝ} {ζ:ℂ} (hr:1/2≤r) (hr1:r<1) (hθ:1-r≤θ)
    (hs1:400*θ≤1-ζ.re) (hs2:1-ζ.re≤1/2) (hv:|ζ.im|≤1-ζ.re) :
    1/(1152*θ*(1-ζ.re)^2) ≤
      ‖BidiscKernel.kernel ((r:ℂ)*conj (exp ((θ:ℂ)*I))) ((r:ℂ)*conj ζ)‖ := by
  have δp : 0<1-r := by linarith
  have θp : 0<θ := by linarith
  have sp : 0<1-ζ.re := by linarith
  have rn : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have ζn : ‖ζ‖<1 := cone_inside sp hs2 hv
  have hx : ‖(r:ℂ)*conj (exp ((θ:ℂ)*I))‖<1 := by
    rw [norm_mul,rn,Complex.norm_conj,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hr1
  have hy : ‖(r:ℂ)*conj ζ‖<1 := by
    rw [norm_mul,rn,Complex.norm_conj]
    nlinarith [norm_nonneg ζ]
  have ha : ‖1-(r:ℂ)*conj (exp ((θ:ℂ)*I))‖ ≤ 2*θ := by
    have e : 1-(r:ℂ)*conj (exp ((θ:ℂ)*I)) =
        ((1-r:ℝ):ℂ) - (r:ℂ)*conj (exp (I*(θ:ℂ)) - 1) := by
      rw [mul_comm I,map_sub,map_one]
      push_cast
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,norm_mul,rn,Complex.norm_conj,Real.norm_of_nonneg δp.le]
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ)
    rw [Real.norm_of_nonneg θp.le] at h1
    have h2 := mul_le_mul_of_nonneg_right hr1.le (norm_nonneg (exp (I*(θ:ℂ)) - 1))
    linarith
  have re1 : (1-(r:ℂ)*conj ζ).re = (1-r) + r*(1-ζ.re) := by
    simp
    ring
  have im1 : (1-(r:ℂ)*conj ζ).im = r*ζ.im := by simp
  have hb_lo : (1-ζ.re)/2 ≤ ‖1-(r:ℂ)*conj ζ‖ := by
    have := Complex.re_le_norm (1-(r:ℂ)*conj ζ)
    rw [re1] at this
    nlinarith
  have hb_hi : ‖1-(r:ℂ)*conj ζ‖ ≤ 3*(1-ζ.re) := by
    have := Complex.norm_le_abs_re_add_abs_im (1-(r:ℂ)*conj ζ)
    rw [re1,im1,abs_of_nonneg (by nlinarith),abs_mul,abs_of_nonneg (by linarith : 0≤r)] at this
    nlinarith [abs_nonneg ζ.im]
  have far : 100*‖1-(r:ℂ)*conj (exp ((θ:ℂ)*I))‖ ≤ ‖1-(r:ℂ)*conj ζ‖ := by linarith
  refine le_trans ?_ (kernel_lower hx hy far)
  have apos : 0 < ‖1-(r:ℂ)*conj (exp ((θ:ℂ)*I))‖ := by
    rw [norm_pos_iff,sub_ne_zero]
    intro h
    rw [←h,norm_one] at hx
    exact lt_irrefl _ hx
  have bpos : 0 < ‖1-(r:ℂ)*conj ζ‖ := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  have b2 : ‖1-(r:ℂ)*conj ζ‖^2 ≤ (3*(1-ζ.re))^2 := pow_le_pow_left₀ bpos.le hb_hi 2
  calc 64*‖1-(r:ℂ)*conj (exp ((θ:ℂ)*I))‖*‖1-(r:ℂ)*conj ζ‖^2
      ≤ 64*(2*θ)*(3*(1-ζ.re))^2 := by gcongr
    _ = 1152*θ*(1-ζ.re)^2 := by ring

end BidiscSharp
