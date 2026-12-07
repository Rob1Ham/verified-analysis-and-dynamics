import ConditionalPhase
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open ProbabilityTheory MeasureTheory Real Set
open scoped ENNReal NNReal
namespace HallBrownian

/-- For variance at least K² the peak normal density is at most 1/K,
uniformly over its center. -/
theorem peak_at_scale {K : ℝ} {v : ℝ≥0} (hK : 0<K) (hv : K^2≤v) :
    (Real.sqrt (2*π*v))⁻¹≤1/K := by
  rw [one_div]
  apply inv_anti₀ hK
  apply Real.le_sqrt_of_sq_le
  have hπ : (1:ℝ)≤2*π := by linarith [Real.pi_gt_three]
  exact hv.trans (by nlinarith only [mul_le_mul_of_nonneg_right hπ v.coe_nonneg])

theorem near_at_scale {N : ℕ} (hN : 0<N) {K m : ℝ} (hscale : K=16*(N:ℝ))
    {v : ℝ≥0} (hv : K^2≤v) :
    (gaussianReal m v).real (nearLattice (5/K))≤17/K := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hk : 0<K := by rw [hscale];positivity
  have hV : 0<v := by exact_mod_cast lt_of_lt_of_le (sq_pos_of_pos hk) hv
  have gap : 2*(5/K)*(N:ℝ)<1 := by
    rw [hscale];field_simp;linarith
  have ht := gaussian_near_lattice (m:=m) hV hN gap
  have peak := peak_at_scale hk hv
  apply ht.trans
  calc _ ≤ 1/(N:ℝ)+1/K := by linarith
       _ = _ := by rw [hscale];field_simp;ring

/-- Variance of the newly revealed phase including its actual
normalization by the square root of the node time. -/
theorem node_variance_scale {K L gap : ℝ} {t s : ℝ≥0}
    (hK : 0<K) (hL : 0<L) (ht : 0<(t:ℝ)) (ht1 : (t:ℝ)≤1) (hs : s≤t)
    (hgap : gap≤(t:ℝ)-(s:ℝ)) (hfreq : K^2≤L^2*gap) :
    K^2 ≤ (L/Real.sqrt t)^2*(nndist (t:ℝ) (s:ℝ):ℝ) := by
  have e : ((nndist (t:ℝ) (s:ℝ)):ℝ)=(t:ℝ)-(s:ℝ) := by
    rw [coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤(t:ℝ) from hs))]
  rw [e,div_pow,Real.sq_sqrt ht.le,div_mul_eq_mul_div,(le_div_iff₀ ht)]
  have ht' := mul_le_mul_of_nonneg_left ht1 (sq_nonneg K)
  have g := mul_le_mul_of_nonneg_left hgap (sq_nonneg L)
  nlinarith only [ht',hfreq,g]

end HallBrownian
