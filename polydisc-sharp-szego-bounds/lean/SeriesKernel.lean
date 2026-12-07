import ComplexKernel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set
open scoped Interval
namespace BidiscSeries
open BidiscKernel

def weighted (z : ℂ) (n : ℕ) : ℂ := (n+1 : ℂ)*z^n
def bound (r : ℝ) (n : ℕ) : ℝ := (n+1 : ℝ)*r^n

theorem sum_weighted {z : ℂ} (hz : ‖z‖<1) : HasSum (weighted z) (1/(1-z)^2) := by
  unfold weighted
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hz

private theorem sum_bound {r : ℝ} (hr : 0≤r) (hu : r<1) : Summable (bound r) := by
  have H := hasSum_choose_mul_geometric_of_norm_lt_one 1 (show ‖r‖<1 by simpa [Real.norm_of_nonneg hr])
  unfold bound
  simpa using H.summable

private theorem norm_weighted (z : ℂ) (n : ℕ) : ‖weighted z n‖=bound ‖z‖ n := by
  unfold weighted bound
  rw [norm_mul,norm_pow,←Nat.cast_one (R:=ℂ),←Nat.cast_add,Complex.norm_natCast];push_cast;ring

def term (x y : ℂ) (p : ℕ × ℕ) (s : ℝ) : ℂ := s*(weighted (x*s) p.1*weighted (y*s) p.2)

private theorem scaled_norm {z : ℂ} (hz : ‖z‖<1) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : ‖z*(s:ℂ)‖<1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hs.2) hz

theorem series_integrand {x y : ℂ} (hx : ‖x‖<1) (hy : ‖y‖<1) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    ∑' p : ℕ × ℕ, term x y p s = compact x y s := by
  have hnorm (z : ℂ) (hz : ‖z‖<1) : Summable (fun n => ‖weighted (z*s) n‖) := by
    simp_rw [norm_weighted]
    exact sum_bound (norm_nonneg _) (scaled_norm hz hs)
  unfold term compact
  rw [tsum_mul_left,←tsum_mul_tsum_of_summable_norm (hnorm x hx) (hnorm y hy),
    (sum_weighted (scaled_norm hx hs)).tsum_eq,(sum_weighted (scaled_norm hy hs)).tsum_eq]
  simp [div_eq_mul_inv,mul_inv_rev,mul_comm]

private theorem each_integral (x y : ℂ) (p : ℕ × ℕ) :
    (∫ s in (0:ℝ)..1, term x y p s)=weighted x p.1*weighted y p.2/((p.1:ℂ)+p.2+2) := by
  have h (s : ℝ) : term x y p s= (weighted x p.1*weighted y p.2)*((s^(p.1+p.2+1):ℝ):ℂ) := by
    simp only [term,weighted,mul_pow,pow_add,pow_one,Complex.ofReal_mul,Complex.ofReal_pow];ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    integral_complex_ofReal,←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp;push_cast;ring

private theorem term_cont (x y : ℂ) (p : ℕ × ℕ) : Continuous (term x y p) := by
  unfold term weighted;fun_prop

private theorem norm_term_le {x y : ℂ} (p : ℕ × ℕ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    ‖term x y p s‖≤ bound ‖x‖ p.1 * bound ‖y‖ p.2 := by
  simp only [term,norm_mul,norm_weighted,Complex.norm_real,Real.norm_of_nonneg hs.1]
  have hs0 := hs.1
  have h (z : ℂ) (n : ℕ) : bound (‖z‖*s) n ≤ bound ‖z‖ n := by
    unfold bound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) hs0)
      (mul_le_of_le_one_right (norm_nonneg z) hs.2) n) (by positivity)
  refine (mul_le_of_le_one_left ?_ hs.2).trans ?_
  · unfold bound; positivity
  · exact mul_le_mul (h x _) (h y _) (by unfold bound;positivity) (by unfold bound;positivity)

/-- The absolute sum covers every monomial and agrees with the first representation in Lemma 3.2. -/
theorem printed_series {x y : ℂ} (hx : ‖x‖<1) (hy : ‖y‖<1) :
    HasSum (fun p : ℕ × ℕ => (1/(2*(Real.pi:ℂ)^2))*
      (weighted x p.1*weighted y p.2/((p.1:ℂ)+p.2+2))) (kernel x y) := by
  have I (p : ℕ × ℕ) := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    ((term_cont x y p).intervalIntegrable 0 1 (μ:=volume))
  let B := fun p : ℕ × ℕ => bound ‖x‖ p.1*bound ‖y‖ p.2
  have bpos (r : ℝ) (hr : 0≤r) : 0≤bound r := by intro n; unfold bound;positivity
  have summ : Summable B := (sum_bound (norm_nonneg _) hx).mul_of_nonneg
    (sum_bound (norm_nonneg _) hy) (bpos _ (norm_nonneg _)) (bpos _ (norm_nonneg _))
  have major (p : ℕ × ℕ) : (∫ s in (0:ℝ)..1, ‖term x y p s‖) ≤ B p := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one ((term_cont x y p).norm.intervalIntegrable 0 1)
      (intervalIntegrable_const (c:=B p)) (fun s hs => norm_term_le p hs)
    simpa using h
  have sumint : Summable (fun p : ℕ × ℕ => ∫ s in Ioc (0:ℝ) 1, ‖term x y p s‖) := by
    apply summ.of_nonneg_of_le (fun _ => integral_nonneg (fun _=>norm_nonneg _))
    simpa only [←intervalIntegral.integral_of_le zero_le_one] using major
  have result := hasSum_integral_of_summable_integral_norm I sumint
  have hright : (∫ s in Ioc (0:ℝ) 1, ∑' p : ℕ × ℕ, term x y p s) = ∫ s in (0:ℝ)..1, compact x y s := by
    rw [←intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.integral_congr
    exact fun s hs => series_integrand hx hy (by simpa using hs)
  rw [hright] at result
  simp_rw [←intervalIntegral.integral_of_le zero_le_one,each_integral] at result
  rw [compact_form hx hy]
  exact result.mul_left _

end BidiscSeries
