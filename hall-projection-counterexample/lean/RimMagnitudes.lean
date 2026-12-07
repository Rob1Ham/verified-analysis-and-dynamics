import RimPower
import RimEstimates
noncomputable section
open Real Complex InnerProductSpace
open scoped RealInnerProductSpace
namespace HallRim

def rootRadius (z : ℂ) : ℝ := ‖z‖^(1/4:ℝ)

theorem radius_four (z : ℂ) : rootRadius z^4=‖z‖ := by
  unfold rootRadius
  rw [←Real.rpow_mul_natCast (norm_nonneg _)];norm_num

theorem scaled_power_norms {z : ℂ} (nz : z≠0) :
    rootRadius z^3*‖dpower (1/4) z‖=1/4 ∧
    rootRadius z^7*‖ddpower (1/4) z‖=3/16 := by
  have rp := norm_pos_iff.mpr nz
  obtain ⟨d,dd⟩ := power_derivative_norms (1/4) z
  rw [d,dd];dsimp [rootRadius]
  rw [←Real.rpow_mul_natCast rp.le,←Real.rpow_mul_natCast rp.le]
  constructor <;> rw [←mul_assoc,mul_comm _ (abs _),mul_assoc,←Real.rpow_add rp] <;> norm_num

def gramFactor (R a b : ℝ) := 2*|1/R|+3*|a/(R*b)|

theorem gram_errors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R a b : ℝ} (rp : 0<R) (bp : 0<b) (bsq : b^2=1-a^2) (u x : E) (hu : ‖u‖=1) :
    let S := tangentGrad R a b u x
    let T := normalGrad R x
    let k := gramFactor R a b
    let ρ := ‖planeCoord R a b u x‖
    |inner ℝ S S-1|≤k*ρ ∧ |inner ℝ S T|≤k*ρ ∧ |inner ℝ T T-1|≤k*ρ := by
  let z := planeCoord R a b u x
  let s := tangentCoord R a b u x
  let t := normalCoord R x
  have sr : |s|≤‖z‖ := by simpa [s,z,planeCoord] using Complex.abs_re_le_norm z
  have tr : |t|≤‖z‖ := by simpa [t,z,planeCoord] using Complex.abs_im_le_norm z
  obtain ⟨tt,st,ss⟩ := gram rp bp bsq u x hu
  dsimp only
  rw [tt,ss,st];simp only [add_sub_cancel_left]
  change |2*a*s/(R*b)|≤gramFactor R a b*‖z‖ ∧
    |s/R+a*t/(R*b)|≤gramFactor R a b*‖z‖ ∧ |2*t/R|≤gramFactor R a b*‖z‖
  let A := |a/(R*b)|
  let B := |1/R|
  have a₀ : 0≤A := abs_nonneg _
  have b₀ : 0≤B := abs_nonneg _
  have bounds : 2*A≤gramFactor R a b ∧ B+A≤gramFactor R a b ∧ 2*B≤gramFactor R a b := by
    change 2*A≤2*B+3*A ∧ B+A≤2*B+3*A ∧ 2*B≤2*B+3*A
    exact ⟨by linarith only [a₀,b₀],by linarith only [a₀,b₀],by linarith only [a₀]⟩
  refine ⟨?_,?_,?_⟩
  · rw [show 2*a*s/(R*b)=2*(a/(R*b))*s by ring,abs_mul,abs_mul]
    simpa [A] using mul_le_mul bounds.1 sr (abs_nonneg _) ((by positivity : 0≤2*A).trans bounds.1)
  · calc _ ≤ |s/R|+|a*t/(R*b)| := abs_add_le _ _
         _ = B*|s|+A*|t| := by dsimp [A,B];rw [show s/R=1/R*s by ring,show a*t/(R*b)=a/(R*b)*t by ring,abs_mul,abs_mul]
         _ ≤ (B+A)*‖z‖ := by rw [add_mul];gcongr
         _ ≤ _ := mul_le_mul_of_nonneg_right bounds.2.1 (norm_nonneg _)
  · rw [show 2*t/R=2*(1/R)*t by ring,abs_mul,abs_mul]
    simpa [B] using mul_le_mul bounds.2.2 tr (abs_nonneg _) ((by positivity : 0≤2*B).trans bounds.2.2)

end HallRim
