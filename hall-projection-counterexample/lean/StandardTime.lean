import CanonicalPhases
import HitMeasurable
noncomputable section
open HallBrownian MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace HallBrownian

def standardPath (d : ℕ) (t : ℝ≥0) (ω : WienerSamples d) :=
  ballPath (wienerCoord d) ((d:ℝ≥0)*t) ω

/-- Returning to the conventional Brownian clock produces independent
standard scalar Brownian motions as all spatial coordinates. -/
theorem standard_coordinates {d : ℕ} (hd : 0<d) :
    (∀ j : Fin d,IsBrownianReal (fun t ω => standardPath d t ω j) (wienerProduct d)) ∧
    iIndepFun (fun j (ω : WienerSamples d) t => standardPath d t ω j) (wienerProduct d) := by
  have pd : (d:ℝ≥0)≠0 := by exact_mod_cast hd.ne'
  constructor
  · intro j
    change IsBrownianReal (fun t ω => (Real.sqrt d)⁻¹*wienerCoord d j ((d:ℝ≥0)*t) ω) _
    simpa only [NNReal.coe_natCast] using ((wiener_coordinates d).1 j).smul pd
  · let F := fun (p : ℝ≥0 → ℝ) (t : ℝ≥0) => (Real.sqrt d)⁻¹*p ((d:ℝ≥0)*t)
    have m : Measurable F := measurable_pi_lambda (fun t => (measurable_pi_apply _).const_mul _)
    exact ((wiener_coordinates d).2.comp (fun _ => F) (fun _ => m))

theorem timechange_hit {E : Type*} [NormedAddCommGroup E] (Y : ℝ≥0 → E) (K : Set E)
    {c : ℝ≥0} (cp : 0<c) :
    (∃ t : ℝ≥0,Y (c*t)∈K ∧ ∀ s≤t,‖Y (c*s)‖<1) ↔
      ∃ t : ℝ≥0,Y t∈K ∧ ∀ s≤t,‖Y s‖<1 := by
  constructor
  · rintro ⟨t,hit,inside⟩
    refine ⟨c*t,hit,?_⟩
    intro s hs
    have le : s/c≤t := (div_le_iff₀ cp).mpr (by simpa [mul_comm] using hs)
    simpa [mul_div_cancel₀ _ cp.ne',mul_comm c] using inside (s/c) le
  · rintro ⟨t,hit,inside⟩
    refine ⟨t/c,by simpa [mul_comm c,cp.ne'] using hit,?_⟩
    intro s hs
    apply inside
    simpa [mul_comm s c] using (le_div_iff₀ cp).mp hs

end HallBrownian
