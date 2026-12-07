import CauchyAllExponents
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.LpSpace.Complete
noncomputable section
open Set MeasureTheory Filter Complex
open scoped ENNReal Topology
namespace PolydiscAngular
open CauchyLp PositiveBidisc
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem character_power {T : ℝ} (j : ℤ) (u : AddCircle T) (k : ℕ) :
    (fourier j u)^k = fourier ((k:ℤ)*j) u := by
  induction k with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul,fourier_zero]
  | succ k ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,fourier_add]

theorem cauchy_character (j : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    integralAt (fourier (T:=2*Real.pi) j) z = if 0 ≤ j then z^j.toNat else 0 := by
  let F (k : ℕ) (v : Angle) := (z*character v)^k * fourier j v
  have cont (k : ℕ) : Continuous (F k) :=
    ((continuous_const.mul (fourier (-1)).continuous).pow k).mul (fourier j).continuous
  have fi (k : ℕ) : Integrable (F k) circleHaar :=
    (cont k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fn (k : ℕ) (v : Angle) : ‖F k v‖ = ‖z‖^k := by
    simp only [F,norm_mul,norm_pow,character_norm,show ‖fourier j v‖=1 from Circle.norm_coe _,mul_one]
  have si : Summable (fun k : ℕ => ∫ v, ‖F k v‖ ∂circleHaar) := by
    simp only [fn,integral_const,probReal_univ,one_smul]
    exact summable_geometric_of_lt_one (norm_nonneg _) hz
  have H := hasSum_integral_of_summable_integral_norm fi si
  have atV (v : Angle) : HasSum (fun k : ℕ => F k v) (poleKernel z v * fourier j v) := by
    exact (hasSum_geometric_of_norm_lt_one (show ‖z*character v‖<1 by simpa only [norm_mul,character_norm,mul_one] using hz)).mul_right _
  have each (k : ℕ) : (∫ v, F k v ∂circleHaar) = if (k:ℤ)=j then z^k else 0 := by
    have split (v : Angle) : F k v = z^k*(fourier (-(k:ℤ)) v * fourier j v) := by
      simp only [F,mul_pow,character,character_power,mul_neg_one,mul_assoc]
    simp only [split,integral_const_mul]
    have coeff := congrFun (fourierCoeff_fourier (T:=2*Real.pi) j) (k:ℤ)
    change (∫ v : Angle, fourier (-(k:ℤ)) v * fourier j v ∂circleHaar) = _ at coeff
    rw [coeff,Pi.single_apply];split_ifs <;> simp_all
  simp only [fun v => (atV v).tsum_eq,each] at H
  change (∫ v, poleKernel z v * fourier j v ∂circleHaar) = _
  by_cases jp : 0≤j
  · rw [ite_eq_left jp]
    have val : (j.toNat:ℤ)=j := Int.toNat_of_nonneg jp
    have s := hasSum_single (f:=fun k : ℕ => if (k:ℤ)=j then z^k else 0) j.toNat (by
      intro k hk
      apply ite_eq_right
      intro eq
      exact hk (by omega))
    exact H.unique (by simpa [val] using s)
  · rw [ite_eq_right jp]
    have zero (k : ℕ) : ¬(k:ℤ)=j := by omega
    simpa [zero] using H.tsum_eq.symm

def circlePoly {ι : Type*} (s : Finset ι) (j : ι → ℤ) (a : ι → ℂ) : C(Angle,ℂ) :=
  ∑ i∈s, a i • fourier (j i)

private def abel (r : ℝ) (j : ℤ) : ℂ := if 0≤j then (r:ℂ)^j.toNat else 0

theorem smoothed_poly {ι : Type*} (s : Finset ι) (j : ι → ℤ) (a : ι → ℂ)
    {r : ℝ} (hr : r∈Ico 0 1) (u : Angle) :
    smoothed r (circlePoly s j a) u = circlePoly s j (fun i => a i*abel r (j i)) u := by
  let z := (r:ℂ)*fourier 1 u
  have hn : ‖z‖<1 := by simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1,
    show ‖fourier 1 u‖=1 from Circle.norm_coe _,mul_one];exact hr.2
  have calcMode (i : ι) : (∫ v, poleKernel z v * (a i * fourier (j i) v) ∂circleHaar) =
      (a i*abel r (j i))*fourier (j i) u := by
    simp only [mul_left_comm (poleKernel z _) (a i),integral_const_mul]
    rw [show (∫ v, poleKernel z v * fourier (j i) v ∂circleHaar) = integralAt (fourier (j i)) z from rfl,
      cauchy_character _ hn]
    by_cases h : 0≤j i
    · simp only [abel,ite_eq_left h,z,mul_pow,character_power,mul_one,Int.toNat_of_nonneg h,mul_assoc]
    · simp [abel,h]
  change (∫ v, poleKernel z v * circlePoly s j a v ∂circleHaar) = _
  simp only [circlePoly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => calcMode i)
  · intro i hi
    have ci : Continuous (fun v : Angle => a i*fourier (j i) v) := continuous_const.mul (fourier (j i) (T:=2*Real.pi)).continuous
    exact pole_integrable (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn

/-- The ordinary one-dimensional integral projection retains the zero mode.
The estimate is uniform over every finite list, with repeated frequencies allowed. -/
theorem half_circle {ι : Type*} {p : ℝ} (hp : 1<p) (s : Finset ι) (j : ι → ℤ) (a : ι → ℂ) :
    eLpNorm (circlePoly s j (fun i => if 0≤j i then a i else 0)) (ENNReal.ofReal p) circleHaar ≤
      ENNReal.ofReal (32*exponentLoss p) * eLpNorm (circlePoly s j a) (ENNReal.ofReal p) circleHaar := by
  let P := ENNReal.ofReal p
  let f := circlePoly s j a
  let g := circlePoly s j (fun i => if 0≤j i then a i else 0)
  have mem : MemLp f P circleHaar := f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F (r : ℝ) := circlePoly s j (fun i => a i*abel r (j i))
  apply Lp.eLpNorm_le_of_ae_tendsto (u:=𝓝[<] (1:ℝ)) (f:=fun r u => F r u)
  · filter_upwards [Ico_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
    simpa only [show (fun u => F r u) = smoothed r f from funext (fun u => (smoothed_poly s j a hr u).symm)] using smoothed_all hp hr mem
  · exact fun r => (F r).continuous.aestronglyMeasurable
  · exact g.continuous.aestronglyMeasurable
  · apply Eventually.of_forall
    intro u
    simp only [F,circlePoly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    apply tendsto_finsetSum
    intro i hi
    by_cases e : 0≤j i
    · simp only [abel,ite_eq_left e]
      simpa using (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds |>.pow (j i).toNat)).mul_const (fourier (j i) u)
    · simp only [abel,ite_eq_right e,mul_zero,zero_mul]
      exact tendsto_const_nhds

theorem half_circle_power {ι : Type*} {p : ℝ} (hp : 1<p) (s : Finset ι) (j : ι → ℤ) (a : ι → ℂ) :
    (∫ u, ‖circlePoly s j (fun i => if 0≤j i then a i else 0) u‖^p ∂circleHaar) ≤
      (32*exponentLoss p)^p * ∫ u, ‖circlePoly s j a u‖^p ∂circleHaar := by
  let F := circlePoly s j a
  let G := circlePoly s j (fun i => if 0≤j i then a i else 0)
  let C := 32*exponentLoss p
  have pos : 0<p := zero_lt_one.trans hp
  have cn : 0≤C := mul_nonneg (by norm_num) (loss_pos hp).le
  have m (f : C(Angle,ℂ)) : MemLp f (ENNReal.ofReal p) circleHaar :=
    f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := half_circle hp s j a
  change eLpNorm G (ENNReal.ofReal p) circleHaar ≤ ENNReal.ofReal C * eLpNorm F (ENNReal.ofReal p) circleHaar at h
  rw [size_eq pos (m G),size_eq pos (m F),←ENNReal.ofReal_mul cn] at h
  have b := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg cn (size_nonneg p F))).mp h
  have q := Real.rpow_le_rpow (size_nonneg p G) b pos.le
  have idPow (u : C(Angle,ℂ)) : (size p u)^p=∫ v, ‖u v‖^p ∂circleHaar := by
    unfold size
    rw [←Real.rpow_mul (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)),
      inv_mul_cancel₀ pos.ne',Real.rpow_one]
  rwa [Real.mul_rpow cn (size_nonneg p F),idPow,idPow] at q
end PolydiscAngular
