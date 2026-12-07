/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import ZonalProjection
import Mathlib.Analysis.Normed.Group.FunctionSeries
noncomputable section
open Set Metric Filter MeasureTheory Real InnerProductSpace CapCoordinates
open scoped NNReal ENNReal Topology
namespace SphereZonal
open SpherePoisson SphereExtension SphericalHarmonics

def eigenvalue (n k : ℕ) : ℝ := (k : ℝ)*(k + (n:ℝ) - 2)
def multiplier (n k : ℕ) (t : ℝ) : ℝ := exp (-(eigenvalue n k)*t)

private theorem multiplier_pos (n k : ℕ) (t : ℝ) : 0<multiplier n k t := exp_pos _

theorem eigenvalue_lower {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (k : ℝ)^2 ≤ eigenvalue n k := by
  have realDim : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold eigenvalue
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr realDim)]

theorem weighted_norm_summable {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0<t) :
    Summable (fun k => multiplier n k t * ‖zonal hn k‖) := by
  obtain ⟨B,bp,C,cp,bound⟩ := zonal_exponential_bound hn
  apply (Real.summable_exp_neg_nat.mul_left C).of_norm_bounded_eventually_nat
  obtain ⟨N,hN⟩ := exists_nat_gt ((log B+1)/t)
  filter_upwards [eventually_ge_atTop N] with k hk
  have large : (log B+1)/t ≤ k := hN.le.trans (by exact_mod_cast hk)
  have expbound : -(eigenvalue n k)*t+log B*(k:ℝ) ≤ -(k:ℝ) := by
    have lk := (div_le_iff₀ ht).mp large
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr lk),
      mul_le_mul_of_nonneg_right (eigenvalue_lower hn k) ht.le]
  have Bpow : B^k = exp (log B*(k:ℝ)) := by rw [mul_comm,exp_nat_mul,exp_log bp]
  have wb : multiplier n k t * B^k ≤ exp (-(k:ℝ)) := by
    rw [multiplier,Bpow,←exp_add];exact exp_le_exp.mpr expbound
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (multiplier_pos n k t).le (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (bound k) (exp_pos _).le).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left wb cp.le)

def density {n : ℕ} (hn : 2 ≤ n) (t : ℝ) : KernelSpace n :=
  ∑' k, multiplier n k t • zonal hn k

theorem density_series {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0<t) :
    HasSum (fun k => multiplier n k t • zonal hn k) (density hn t) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (multiplier_pos _ _ _)] using weighted_norm_summable hn ht

theorem density_continuous_time {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (density hn) (Ioi 0) := by
  intro t ht
  have pos : 0 < t/2 := half_pos ht
  have less : t/2<t := half_lt_self ht
  let a := t/2
  have c : ContinuousOn (density hn) (Ici a) := by
    apply continuousOn_tsum (u:=fun k => multiplier n k a * ‖zonal hn k‖)
    · intro k
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const).continuousOn
    · exact weighted_norm_summable hn pos
    · intro k u hu
      have nonneg := (sq_nonneg (k:ℝ)).trans (eigenvalue_lower hn k)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (multiplier_pos _ _ _)]
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr nonneg))) (norm_nonneg _)
  exact (c.continuousAt (Ici_mem_nhds less)).continuousWithinAt

/-- A continuous function of all three variables on positive times. -/
theorem density_continuous {n : ℕ} (hn : 2 ≤ n) :
    Continuous (fun p : Ioi (0:ℝ) × (S n × S n) => density hn p.1 p.2) := by
  have c : Continuous (fun t : Ioi (0:ℝ) => density hn t) :=
    continuousOn_iff_continuous_domRestrict.mp (density_continuous_time hn)
  exact continuous_eval.comp ((c.comp continuous_fst).prodMk continuous_snd)

theorem density_symmetric {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0<t) (x y : S n) :
    density hn t (x,y) = density hn t (y,x) := by
  have a := (ContinuousMap.evalCLM ℝ (M:=ℝ) (x,y)).hasSum (density_series hn ht)
  have b := (ContinuousMap.evalCLM ℝ (M:=ℝ) (y,x)).hasSum (density_series hn ht)
  simp only [ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply] at a b
  exact (a.congr_fun (fun k => by rw [zonal_symmetric hn k x y])).unique b

theorem density_mode {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0<t) (l : ℕ)
    {h : E (m+1) → ℝ} (hh : HarmonicOnNhd h (ball 0 1))
    (hom : ∀ (r : ℝ) (x : E (m+1)), 0 ≤ r → h (r • x) = r^l*h x) (x : Surface m) :
    (∫ y : Surface m, density (show 2≤m+1 by omega) t (x,y)*h y ∂μ (m+1)) =
      multiplier (m+1) l t * h x := by
  have hn : 2≤m+1 := by omega
  let f : SpaceC m := ⟨fun y => h y, (continuousOn_univ.mp (harmonic_from_ball l hh hom).continuousOn).comp continuous_subtype_val⟩
  have rep := (moment x f).hasSum (density_series hn ht)
  simp only [map_smul,moment_integral,smul_eq_mul] at rep
  change HasSum (fun k => multiplier (m+1) k t*(∫ y : Surface m, zonal hn k (x,y)*h y ∂μ (m+1))) _ at rep
  simp only [zonal_reproduces hm _ l hh hom x,mul_ite,mul_zero] at rep
  have one := hasSum_single (f:=fun k : ℕ => if k=l then multiplier (m+1) k t*h x else 0) l
    (fun j hj => ite_eq_right hj)
  exact rep.unique (by simpa using one)

end SphereZonal
