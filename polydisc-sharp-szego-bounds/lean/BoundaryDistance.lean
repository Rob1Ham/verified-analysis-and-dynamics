import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

noncomputable section
open Complex
namespace BidiscDistance

/-- Chord lower bound on the interval used for the circle coordinates. -/
theorem angular_chord {θ : ℝ} (hθ : |θ|≤Real.pi) :
    2*(|θ|/Real.pi)≤‖(1:ℂ)-exp ((θ:ℂ)*I)‖ := by
  let z := exp ((θ:ℂ)*I)
  have chord : ‖1-z‖=2*|Real.sin (θ/2)| := by
    rw [norm_sub_rev];unfold z;rw [mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one];simp
  have half : |θ/2|=|θ|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have sinbound := Real.mul_le_sin (abs_nonneg (θ/2)) (show |θ/2|≤Real.pi/2 by rw [half];linarith)
  rw [←Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [half];linarith [Real.pi_pos]),half] at sinbound
  have ang : |θ|/Real.pi≤|Real.sin (θ/2)| := by convert sinbound using 1 <;> ring
  change 2*(|θ|/Real.pi)≤‖1-z‖
  linarith

/-- Elementary chord-arc distance bounds on the unit disc (cf. Knopf 1989, Lemma 3.3, p. 62). -/
theorem lemma_3_3 {t θ : ℝ} (h0 : 0≤t) (h1 : t≤1) (hθ : |θ|≤Real.pi) :
    let z := exp ((θ:ℂ)*I)
    let w := ((1-t:ℝ):ℂ)*z
    t≤‖1-w‖ ∧ (t+|θ|)/(1+Real.pi)≤‖1-w‖ ∧ ‖1-w‖≤t+|θ| := by
  let z := exp ((θ:ℂ)*I)
  let w := ((1-t:ℝ):ℂ)*z
  change t≤‖1-w‖ ∧ (t+|θ|)/(1+Real.pi)≤‖1-w‖ ∧ ‖1-w‖≤t+|θ|
  have zn : ‖z‖=1 := norm_exp_ofReal_mul_I _
  have wn : ‖w‖=1-t := by
    rw [show w=((1-t:ℝ):ℂ)*z from rfl,norm_mul,zn,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
  have rad : t≤‖1-w‖ := by
    have h := norm_sub_norm_le (1:ℂ) w
    rw [norm_one,wn] at h
    linarith
  have eq : z-w=(t:ℂ)*z := by unfold w;push_cast;ring
  have sep : ‖z-w‖=t := by rw [eq,norm_mul,zn,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
  have triangle : ‖1-z‖≤2*‖1-w‖ := by
    have hb := dist_triangle (1:ℂ) w z
    simp only [dist_eq_norm] at hb
    rw [norm_sub_rev w z,sep] at hb
    linarith
  have cj := angular_chord hθ
  change 2*(|θ|/Real.pi)≤‖1-z‖ at cj
  have ang : |θ|/Real.pi≤‖1-w‖ := by linarith
  have ang' := (div_le_iff₀ Real.pi_pos).mp ang
  have snd : |θ|≤‖1-w‖*Real.pi := ang'
  have upperChord : ‖1-z‖≤|θ| := by
    rw [norm_sub_rev];unfold z;rw [mul_comm];exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine ⟨rad,(div_le_iff₀ (by positivity)).2 (by linarith),?_⟩
  have hb := dist_triangle (1:ℂ) z w
  simp only [dist_eq_norm] at hb
  rw [sep] at hb
  linarith

/-- The endpoint choice t = 1 and θ = π attains the lower constant in (4). -/
theorem sharp_endpoint : ((1:ℝ)+|Real.pi|)/(1+Real.pi)=‖(1:ℂ)-((1-1:ℝ):ℂ)*exp ((Real.pi:ℂ)*I)‖ := by
  simp [abs_of_pos Real.pi_pos,show (1:ℝ)+Real.pi≠0 by positivity]

end BidiscDistance
