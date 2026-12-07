/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PolynomialTraces
import CoordinateSplit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
noncomputable section
open Set Metric MeasureTheory MvPolynomial CapCoordinates
open SphericalHarmonics
namespace SpherePolynomial

/-- Multiplication by any coordinate preserves the real linear span of
homogeneous harmonic polynomial restrictions to the sphere. -/
theorem coordinate_preserves_span {n:ℕ} (hn:2≤n) (i:Fin n) {f:C(SpherePoisson.S n,ℝ)}
    (mem:f∈harmonicSpan n) : restriction n (X i)*f∈harmonicSpan n := by
  induction mem using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,p,hom,harm,rfl⟩ := hf
    rw [←map_mul]
    cases k with
    | zero =>
      have e := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin n)).mpr hom)
      apply single_mem ((isHomogeneous_X ℝ i).mul hom)
      rw [lap_coordinate_mul,harm,mul_zero,add_zero]
      nth_rw 1 [e]
      simp
    | succ j =>
      obtain ⟨lo,hi,loh,lol,hih,hil,eq⟩ := coordinate_split hn hom harm i
      have split : restriction n (X i*p)=restriction n lo+restriction n hi := by
        ext x; simpa only [ContinuousMap.add_apply,restriction_apply] using eq x
      rw [split]
      exact (harmonicSpan n).add_mem (single_mem loh lol) (single_mem hih hil)
  | zero => simp
  | add f g _ _ a b => rw [mul_add];exact (harmonicSpan n).add_mem a b
  | smul r f _ a => rw [mul_smul_comm];exact (harmonicSpan n).smul_mem r a

/-- Induction by constants, sums and coordinate multiples covers every
ambient polynomial, with no completeness assumption on spherical harmonics. -/
theorem polynomial_in_harmonic_span {n:ℕ} (hn:2≤n) (p:P n) : restriction n p∈harmonicSpan n := by
  induction p using MvPolynomial.induction_on with
  | C a => exact single_mem (isHomogeneous_C (Fin n) a) (by simp [lap])
  | add p q hp hq => rw [map_add];exact (harmonicSpan n).add_mem hp hq
  | mul_X p i hp => rw [mul_comm,map_mul];exact coordinate_preserves_span hn i hp

/-- Uniform density of the actual finite heat span on S^(n-1). Each
approximant is a finite sum of homogeneous ambient harmonic polynomials. -/
theorem uniform_harmonic_approximation {m:ℕ} (hm:1≤m) (f:C(SpherePoisson.S (m+1),ℝ)) {ε:ℝ} (ep:0<ε) :
    ∃ (ι:Type) (A:FiniteHeatData m ι), ∀x:SpherePoisson.S (m+1), |A.temperature 0 x-f x|<ε := by
  obtain ⟨p,near⟩ := polynomial_approximation f ep
  obtain ⟨ι,A,eq⟩ := span_expansion (polynomial_in_harmonic_span (n:=m+1) (by omega) p)
  refine ⟨ι,A,fun x => ?_⟩
  rw [eq]
  exact (show |restriction (m+1) p x-f x|≤‖restriction (m+1) p-f‖ by
    simpa only [dist_eq_norm,Real.norm_eq_abs] using ContinuousMap.dist_apply_le_dist x (f:=restriction (m+1) p) (g:=f)).trans_lt near

/-- Density stated in the uniform topology of continuous sphere functions. -/
theorem dense_continuous_span {m:ℕ} (hm:1≤m) : Dense {f:C(SpherePoisson.S (m+1),ℝ) | admitsExpansion f} := by
  apply Metric.dense_iff.mpr
  intro f ε ep
  obtain ⟨p,near⟩ := polynomial_approximation f ep
  exact ⟨restriction (m+1) p,by simpa [mem_ball,dist_eq_norm] using near,
    span_expansion (polynomial_in_harmonic_span (n:=m+1) (by omega) p)⟩

/-- Density in the actual surface-measure L¹ space, via continuous functions
on the compact sphere and the bounded continuous-to-L¹ inclusion. -/
theorem dense_surface_L1_span {m:ℕ} (hm:1≤m) :
    Dense ((ContinuousMap.toLp (E:=ℝ) 1 (SpherePoisson.μ (m+1)) ℝ) ''
      {f:C(SpherePoisson.S (m+1),ℝ) | admitsExpansion f}) := by
  apply DenseRange.dense_image _ (ContinuousLinearMap.continuous _) (dense_continuous_span hm)
  exact ContinuousMap.toLp_denseRange ℝ (SpherePoisson.μ (m+1)) ℝ (by norm_num)
end SpherePolynomial
