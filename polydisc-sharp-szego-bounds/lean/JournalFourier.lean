import AngularExpansion
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
noncomputable section
open Set Complex Real MeasureTheory Topology Filter
open scoped Interval ENNReal
namespace PositiveBidisc

abbrev Angle := AddCircle (2*Real.pi)
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def allCoefficients (ε:ℝ)(y:ℂ):ℤ→ℂ:=Int.rec (coefficient ε y) (fun _=>0)
def circleKernel (ε:ℝ)(y:ℂ)(u:Angle):ℂ:=∑' n:ℤ,fourier n u * allCoefficients ε y n

theorem coefficient_summable {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1):
    Summable (fun n:ℤ=>‖allCoefficients ε y n‖):=by
  have base:Summable (fun n:ℕ=>‖coefficient ε y n‖):=by
    apply ((summable_geometric_of_lt_one (sub_nonneg.mpr eu) (by linarith :1-ε<1)).div_const (‖1-y‖^2)).of_nonneg_of_le
      (fun _=>norm_nonneg _) (coefficient_norm ep.le eu hy)
  have all:=base.int_rec (summable_zero (β:=ℕ) (α:=ℝ))
  convert all using 1
  funext n;cases n <;> simp [allCoefficients]

theorem circle_fourier {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1):
    fourierCoeff (circleKernel ε y)=allCoefficients ε y:=by
  exact fourierCoeff_tsum_fourier_smul (coefficient_summable ep eu hy)

theorem real_mode (n:ℤ)(a:ℝ):fourier n (a:Angle)=Complex.exp ((n:ℂ)*((a:ℂ)*I)):=by
  rw [fourier_coe_apply];congr 1
  push_cast;field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]

theorem circle_formula {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1)(a:ℝ):
    circleKernel ε y (a:Angle)=K11 ε y a:=by
  have h:= (K11_series ep eu hy a).int_rec (hasSum_zero (β:=ℕ) (α:=ℂ))
  rw [add_zero] at h
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro n;cases n with
  | ofNat k =>
    change fourier (k:ℤ) (a:Angle)*coefficient ε y k=_
    rw [real_mode,Int.cast_natCast,Complex.exp_nat_mul]
  | negSucc k => simp [allCoefficients]

theorem printed_fourier {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1)(n:ℤ):
    (1/(2*(Real.pi:ℂ)))*(∫a in -Real.pi..Real.pi,Complex.exp (-(n:ℂ)*((a:ℂ)*I))*K11 ε y a)=allCoefficients ε y n:=by
  have h:=congrFun (circle_fourier ep eu hy) n
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),show -Real.pi+2*Real.pi=Real.pi by ring] at h
  simp_rw [real_mode,circle_formula ep eu hy,Int.cast_neg,smul_eq_mul] at h
  simpa [Complex.real_smul] using h

theorem printed_fourier_norm {ε:ℝ}{y:ℂ}(ep:0<ε)(eu:ε≤1)(hy:‖y‖<1)(n:ℤ):
    ‖(1/(2*(Real.pi:ℂ)))*(∫a in -Real.pi..Real.pi,Complex.exp (-(n:ℂ)*((a:ℂ)*I))*K11 ε y a)‖≤1/‖1-y‖^2:=by
  rw [printed_fourier ep eu hy];cases n with
  | ofNat k => exact (coefficient_norm ep.le eu hy k).trans (div_le_div_of_nonneg_right (pow_le_one₀ (sub_nonneg.mpr eu) (by linarith) (n:=k)) (sq_nonneg _))
  | negSucc k => simp [allCoefficients]

end PositiveBidisc
