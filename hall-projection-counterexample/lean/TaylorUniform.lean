import TaylorCentre
import Mathlib.Topology.UniformSpace.HeineCantor
noncomputable section
open Real Set Metric
namespace HallBrownian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two Taylor bounds are uniform in the centre x, and a single global
quadratic constant works for every epsilon. -/
theorem compact_taylor_bounds (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ C : ℝ,0≤C ∧ (∀ x y,|taylorR f x y|≤C*‖y‖^2) ∧
      ∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧ ∀ x y,‖y‖≤δ → |taylorR f x y|≤ε*‖y‖^2 := by
  let H := iteratedFDeriv ℝ 2 f
  have smooth : Continuous H := hf.continuous_iteratedFDeriv (by norm_num)
  have compact : HasCompactSupport H := hs.iteratedFDeriv 2
  obtain ⟨A,bound⟩ := smooth.bounded_above_of_compact_support compact
  refine ⟨max 0 A,le_max_left ..,?_,?_⟩
  · intro x y
    have h : ∀ s∈Ioo (0:ℝ) 1, ‖H (x+s • y)-H x‖≤2*max 0 A := by
      intro s _
      calc _ ≤ ‖H (x+s • y)‖+‖H x‖ := norm_sub_le _ _
           _ ≤ 2*max 0 A := by linarith [bound (x+s • y),bound x,le_max_right 0 A]
    exact (remainder_modulus f hf x y h).trans_eq (by ring)
  · intro ε ep
    have uc : UniformContinuous H := compact.uniformContinuous_of_continuous smooth
    obtain ⟨d,dp,mod⟩ := Metric.uniformContinuous_iff.mp uc (2*ε) (by positivity)
    refine ⟨d/2,by positivity,?_⟩
    intro x y small
    have h : ∀ s∈Ioo (0:ℝ) 1, ‖H (x+s • y)-H x‖≤2*ε := by
      intro s st
      apply le_of_lt
      rw [←dist_eq_norm]
      apply mod
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos st.1]
      have := mul_le_mul_of_nonneg_right st.2.le (norm_nonneg y)
      linarith
    exact (remainder_modulus f hf x y h).trans_eq (by ring)

end HallBrownian
