/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonKernelMass
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace Real CapCoordinates ConeSurface
open scoped NNReal ENNReal Topology
namespace SphereZonal
open SpherePoisson
abbrev KernelSpace (n : ℕ) := C(S n × S n, ℝ)

private def angular (n : ℕ) : KernelSpace n :=
  ⟨fun p => inner ℝ (p.1 : E n) (p.2 : E n),
    (continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)⟩

private def perturb (n : ℕ) (r : ℝ) : KernelSpace n :=
  r^2 • (1 : KernelSpace n) - (2*r) • angular n

private theorem perturb_analytic (n : ℕ) :
    AnalyticAt ℝ (perturb n) 0 := by
  exact ((analyticAt_id.pow 2).smul analyticAt_const).sub
    ((analyticAt_const.mul analyticAt_id).smul analyticAt_const)

private theorem perturb_zero (n : ℕ) : perturb n 0 = 0 := by simp [perturb]

private theorem binomial_radius (n : ℕ) [Nonempty (S n)] (a : ℝ) :
    1 ≤ (binomialSeries (KernelSpace n) a).radius := by
  apply le_trans (binomialSeries_radius_ge_one (𝔸:=ℝ) (a:=a))
  apply FormalMultilinearSeries.radius_le_of_le
  intro k
  simp [binomialSeries]

private theorem binomial_evaluate (n : ℕ) [Nonempty (S n)] (a : ℝ) (v : KernelSpace n)
    (small : ‖v‖ < 1) (p : S n × S n) :
    (binomialSeries (KernelSpace n) a).sum v p = (1 + v p)^a := by
  have vn : ‖v‖ₑ < 1 := by simpa [eNorm_eq_nnNorm] using! small
  have pn : ‖v p‖ₑ < 1 := by
    have : ‖v p‖ < 1 := (v.norm_coe_le_norm p).trans_lt small
    simpa [eNorm_eq_nnNorm] using! this
  have h := (binomialSeries (KernelSpace n) a).hasSum
    (x:=v) (by simpa using vn.trans_le (binomial_radius n a))
  have q := (ContinuousMap.evalCLM ℝ p).hasSum h
  have w := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=a)).hasSum
    (y:=v p) (by simpa using pn)
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,ContinuousMap.pow_apply,
    zero_add] at q w
  exact q.unique w

/-- Analytic generating function with values in the uniform norm on the sphere product. -/
def generating (n : ℕ) (r : ℝ) : KernelSpace n :=
  ((1-r^2)/area n) • (binomialSeries (KernelSpace n) (-(n:ℝ)/2)).sum (perturb n r)

theorem generating_analytic {n : ℕ} (hn : 2 ≤ n) :
    AnalyticAt ℝ (generating n) 0 := by
  have : Nonempty (S n) := by
    cases n with
    | zero => omega
    | succ j => exact ⟨CapCoordinates.pole j⟩
  let a := -(n:ℝ)/2
  have ba := ((binomialSeries (KernelSpace n) a).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (binomial_radius n a))).analyticAt
  have pc : AnalyticAt ℝ (binomialSeries (KernelSpace n) a).sum (perturb n 0) := by
    rwa [perturb_zero]
  have coef : AnalyticAt ℝ (fun r : ℝ => (1-r^2)/area n) 0 := by
    simp only [div_eq_mul_inv]
    exact (analyticAt_const.sub (analyticAt_id.pow 2)).mul analyticAt_const
  exact coef.smul (pc.comp (perturb_analytic n))

/-- The germ really equals the geometric Poisson kernel for every pair of poles. -/
theorem generating_geometric {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x y : S n, generating n r (x,y) = kernel r x y := by
  have : Nonempty (S n) := by
    cases n with
    | zero => omega
    | succ j => exact ⟨CapCoordinates.pole j⟩
  have small : ∀ᶠ r : ℝ in 𝓝 0, ‖perturb n r‖<1 :=
    (perturb_analytic n).continuousAt.norm.eventually_lt continuousAt_const (by simp [perturb_zero])
  filter_upwards [small] with r hr x y
  have gen : generating n r (x,y) = ((1-r^2)/area n)*(1+perturb n r (x,y))^(-(n:ℝ)/2) := by
    exact congrArg (fun z : ℝ => ((1-r^2)/area n)*z) (binomial_evaluate n _ _ hr _)
  have sq : 1+perturb n r (x,y)=‖r • (x : E n)-(y : E n)‖^2 := by
    change 1+(r^2*1-(2*r)*inner ℝ (x:E n) (y:E n))=_
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul]
    simp only [unit_norm, mul_one,one_pow,Real.norm_eq_abs,sq_abs];ring
  rw [gen,sq]
  let d := ‖r • (x : E n)-(y : E n)‖
  have poweq : (d^2)^(-(n:ℝ)/2)=(d^n)⁻¹ := by
    calc _ = d^((2:ℝ)*(-(n:ℝ)/2)) := by rw [Real.rpow_mul (show 0≤d from norm_nonneg _)];norm_num
         _ = d^(-(n:ℝ)) := by congr 1; ring
         _ = _ := by rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  change (1-r^2)/area n*(d^2)^(-(n:ℝ)/2) = (1-r^2)/(area n*d^n)
  rw [poweq];ring

/-- The zonal coefficients are continuous functions of both spherical arguments. -/
def series {n : ℕ} (hn : 2 ≤ n) : FormalMultilinearSeries ℝ ℝ (KernelSpace n) :=
  (generating_analytic hn).choose

def zonal {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : KernelSpace n := (series hn).coeff k

theorem series_represents {n : ℕ} (hn : 2 ≤ n) : HasFPowerSeriesAt (generating n) (series hn) 0 :=
  (generating_analytic hn).choose_spec

theorem zonal_exponential_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ B>0, ∃ C>0, ∀ k, ‖zonal hn k‖ ≤ C * B^k := by
  obtain ⟨_,hp⟩ := series_represents hn
  obtain ⟨r,hr,rr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨C,cp,b⟩ := (series hn).norm_mul_pow_le_of_lt_radius (rr.trans_le hp.r_le)
  have rp : 0 < (r:ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hr)
  refine ⟨(r:ℝ)⁻¹,inv_pos.mpr rp,C,cp,?_⟩
  intro k
  rw [inv_pow,←div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos rp k)).mpr
  simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef,zonal] using b k

end SphereZonal
