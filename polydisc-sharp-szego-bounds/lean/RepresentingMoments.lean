import OrthogonalMonomials
import Mathlib.Analysis.Complex.Poisson

open Set MeasureTheory Complex Metric
open scoped Interval ComplexConjugate
noncomputable section
namespace RepresentingMoments

theorem arc_poisson {r : ℝ} (hr : 0≤r) (hr1 : r<1) (j : ℕ) :
    (∫ t in Ioc 0 (2*Real.pi), (poissonKernel 0 (r:ℂ) (exp ((t:ℂ)*I))) • ((exp ((t:ℂ)*I))^j)) =
      (2*Real.pi:ℝ) • (r:ℂ)^j := by
  have hf : DiffContOnCl ℂ (fun z:ℂ=>z^j) (ball 0 1) := Differentiable.diffContOnCl (by fun_prop)
  have hmem : (r:ℂ)∈ball 0 1 := by simpa [mem_ball,Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h := hf.circleAverage_poissonKernel_smul hmem
  rw [Real.circleAverage_def] at h
  simp only [Pi.smul_apply,Function.comp_apply,circleMap_zero,circleMap,one_mul,zero_add] at h
  rw [←intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)]
  convert congrArg (fun w:ℂ=>(2*Real.pi:ℝ) • w) h using 1
  simp [smul_smul,Real.pi_ne_zero]
  field_simp
  simp_rw [mul_comm I]

private theorem centered_zero {j : ℕ} (hj : j≠0) (t : ℝ) :
    (∫ z in ball (0:ℂ) t, z^j)=0 := by
  let a := Circle.exp (Real.pi/(j:ℝ))
  let R := rotation a
  have ident : R ⁻¹' ball (0:ℂ) t=ball 0 t := by ext z;simp [mem_ball,dist_eq_norm]
  have integral_eq := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding (fun z:ℂ=>z^j) (ball 0 t)
  rw [ident] at integral_eq
  have h' : (j:ℂ)≠0 := by exact_mod_cast hj
  have pow : (a:ℂ)^j= -1 := by
    change exp (((Real.pi/(j:ℝ):ℝ):ℂ)*I)^j= -1
    rw [←exp_nat_mul,←exp_pi_mul_I]
    congr 1;push_cast;field_simp
  have term (z:ℂ) : (R z)^j= -(z^j) := by rw [show R z=(a:ℂ)*z from rfl,mul_pow,pow,neg_one_mul]
  simp_rw [term] at integral_eq
  rw [integral_neg] at integral_eq
  linear_combination -(1/2:ℂ)*integral_eq

theorem disc_mean (r : ℂ) (t : ℝ) (k : ℕ) :
    (∫ z in ball r t, z^k)=(volume.real (ball r t)) • r^k := by
  let T := Homeomorph.addLeft r
  have mp : MeasurePreserving T volume volume := measurePreserving_add_left volume r
  have hb : T ⁻¹' ball r t=ball (0:ℂ) t := by
    ext z
    change dist (r+z) r<t ↔ dist z 0<t
    rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,sub_zero]
  have J := mp.setIntegral_preimage_emb T.measurableEmbedding (fun z:ℂ=>z^k) (ball r t)
  rw [hb] at J
  have m := mp.measure_preimage (measurableSet_ball (x:=r) (ε:=t)).nullMeasurableSet
  rw [hb] at m
  rw [←J]
  change (∫ z in ball (0:ℂ) t, (r+z)^k)=_
  simp_rw [add_comm r,add_pow]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single 0]
    · simp [integral_const,Measure.real,m]
    · intro b hb h0
      rw [integral_mul_const,integral_mul_const,centered_zero h0,zero_mul,zero_mul]
    · simp
  · intro i hi
    exact (ContinuousOn.integrableOn_compact (K:=closedBall (0:ℂ) t) (isCompact_closedBall _ _) (by fun_prop)).mono_set ball_subset_closedBall

end RepresentingMoments
