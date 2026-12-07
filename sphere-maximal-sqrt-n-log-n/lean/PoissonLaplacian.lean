/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonJet
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
open Real InnerProductSpace Metric Set
open scoped RealInnerProductSpace Laplacian Topology
namespace HallPoisson
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem pair_sum (e : OrthonormalBasis ι ℝ E) (X Y : E) :
    ∑ i,inner ℝ X (e i)*inner ℝ Y (e i)=inner ℝ X Y := by
  rw [←e.sum_inner_mul_inner X Y]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm Y (e i)]

theorem kernel_trace (R k : ℝ) (a ξ x : E) (different : x≠ξ) (e : OrthonormalBasis ι ℝ E) :
    Δ (kernel R k a ξ) x =
      (Fintype.card ι:ℝ)*(-2*(‖x-ξ‖^2)^k+2*k*(R^2-‖x-a‖^2)*(‖x-ξ‖^2)^(k-1))
      -8*k*(‖x-ξ‖^2)^(k-1)*inner ℝ (x-a) (x-ξ)
      +4*k*(k-1)*(R^2-‖x-a‖^2)*(‖x-ξ‖^2)^(k-2)*‖x-ξ‖^2 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  have step (i : ι) := (HallRim.line_second ((kernel_smooth R k a ξ x different).of_le (by norm_num)) (e i)).symm.trans
    (kernel_line R k a ξ x (e i) different)
  simp_rw [step,e.norm_eq_one,one_pow,mul_one]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,pair_sum,pair_sum,real_inner_self_eq_norm_sq]
  simp <;> ring

theorem kernel_laplacian (R : ℝ) (a ξ x : E) (boundary : ‖ξ-a‖=R) (different : x≠ξ)
    (e : OrthonormalBasis ι ℝ E) :
    Δ (kernel R (-(Fintype.card ι:ℝ)/2) a ξ) x=0 := by
  let k := -(Fintype.card ι:ℝ)/2
  let Q := ‖x-ξ‖^2
  let U := R^2-‖x-a‖^2
  have nz : Q ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr different))
  have id : 2*inner ℝ (x-a) (x-ξ)=Q-U := by
    have z : (x-a)-(x-ξ)=ξ-a := by abel
    have identity := norm_sub_sq_real (x-a) (x-ξ)
    rw [z,boundary] at identity
    dsimp [Q,U];linarith
  have pow1 : Q^(k-1)*Q=Q^k := by rw [Real.rpow_sub_one nz];field_simp
  have pow2 : Q^(k-2)*Q=Q^(k-1) := by
    rw [show k-2=k-1-1 by ring,Real.rpow_sub_one nz];field_simp
  rw [kernel_trace R k a ξ x different e]
  change (Fintype.card ι:ℝ)*(-2*Q^k+2*k*U*Q^(k-1))
    -8*k*Q^(k-1)*inner ℝ (x-a) (x-ξ)+4*k*(k-1)*U*Q^(k-2)*Q=0
  rw [←pow1]
  have d : (Fintype.card ι:ℝ) = -2*k := by dsimp [k]; ring
  calc
    _ = (-2*k)*(-2*(Q^(k-1)*Q)+2*k*U*Q^(k-1))
      -4*k*Q^(k-1)*(2*inner ℝ (x-a) (x-ξ))+4*k*(k-1)*U*(Q^(k-2)*Q) := by rw [d];ring
    _ = 0 := by rw [id,pow2];ring

theorem kernel_harmonic {R : ℝ} (a ξ : E) (boundary : ‖ξ-a‖=R) (e : OrthonormalBasis ι ℝ E) :
    HarmonicOnNhd (kernel R (-(Fintype.card ι:ℝ)/2) a ξ) (ball a R) := by
  intro x hx
  have diff (y) (hy : y∈ball a R) : y≠ξ := by
    rintro rfl
    rw [Metric.mem_ball,dist_eq_norm,boundary] at hy
    exact lt_irrefl _ hy
  refine ⟨(kernel_smooth _ _ _ _ _ (diff x hx)).of_le (by norm_num),?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact kernel_laplacian R a ξ y boundary (diff y hy) e

end HallPoisson
