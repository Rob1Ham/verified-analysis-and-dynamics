import SeriesKernel
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
open Set Metric Complex
namespace BidiscInputs
open BidiscKernel BidiscSeries

/-- The product norm is the maximum of the two complex moduli. -/
def discPair : Set (ℂ × ℂ) := ball 0 1

def first (z ζ : ℂ × ℂ) : ℂ := z.1 * star ζ.1
def second (z ζ : ℂ × ℂ) : ℂ := z.2 * star ζ.2

theorem domain {z ζ:ℂ × ℂ} (hz : z∈discPair) (hζ : ζ∈frontier discPair) :
    ‖first z ζ‖<1 ∧ ‖second z ζ‖<1 := by
  have hzn : ‖z‖<1 := by simpa [discPair,mem_ball,dist_zero_right] using hz
  have hn : ζ∈closedBall (0:ℂ × ℂ) 1 := closure_ball_subset_closedBall (frontier_subset_closure hζ)
  have hζn : ‖ζ‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hn
  constructor
  · simp only [first,norm_mul,norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_fst_le ζ).trans hζn)).trans_lt ((norm_fst_le z).trans_lt hzn)
  · simp only [second,norm_mul,norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_snd_le ζ).trans hζn)).trans_lt ((norm_snd_le z).trans_lt hzn)

/-- Both representations of the kernel at the original interior point and boundary point. -/
theorem journal_formulas {z ζ:ℂ × ℂ} (hz : z∈discPair) (hζ : ζ∈frontier discPair) :
    let x := first z ζ
    let y := second z ζ
    HasSum (fun p : ℕ × ℕ => (1/(2*(Real.pi:ℂ)^2))*(weighted x p.1*weighted y p.2/((p.1:ℂ)+p.2+2))) (kernel x y) ∧
    kernel x y = if x=y then (3-x)/(12*(Real.pi:ℂ)^2*(1-x)^3) else
      (1/(2*(Real.pi:ℂ)^2))*(x/((1-x)*(x-y)^2)+y/((1-y)*(x-y)^2)+(x+y)/(x-y)^3*log ((1-x)/(1-y))) := by
  obtain ⟨hx,hy⟩ := domain hz hζ
  refine ⟨printed_series hx hy,?_⟩
  split_ifs with eq
  · rw [←eq];exact diagonal _ hx
  · exact published_off_diagonal hx hy eq

end BidiscInputs
