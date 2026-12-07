/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonLaplacian
noncomputable section
open Real InnerProductSpace Metric Set Filter
open scoped Laplacian Topology
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def similarity (a : E) (s : ℝ) (x : E) := s • (x-a)

theorem similarity_harmonic (a : E) (s : ℝ) {U : Set E} (op : IsOpen U)
    {f : E → ℝ} (harm : HarmonicOnNhd f U) :
    HarmonicOnNhd (f ∘ similarity a s) ((similarity a s) ⁻¹' U) := by
  let T := similarity a s
  have smooth : ContDiff ℝ 2 T := contDiff_const.smul (contDiff_id.sub contDiff_const)
  have along (x v : E) (t : ℝ) : T (x+t • v)=T x+t • (s • v) := by
    dsimp [T,similarity]
    rw [show x+t • v-a=x-a+t • v by abel,smul_add,smul_comm s t]
  have second (x : E) (hx : T x∈U) (v : E) :
      iteratedFDeriv ℝ 2 (f ∘ T) x ![v,v]=s^2*iteratedFDeriv ℝ 2 f (T x) ![v,v] := by
    have h := (harm _ hx).1
    rw [←HallRim.line_second (h.comp x smooth.contDiffAt)]
    simp only [Function.comp_apply,along]
    rw [HallRim.line_second h]
    simp [iteratedFDeriv_two_apply,ContinuousLinearMap.smul_apply,map_smul]
    ring
  intro x hx
  refine ⟨(harm (T x) hx).1.comp x smooth.contDiffAt,?_⟩
  filter_upwards [(op.preimage smooth.continuous).mem_nhds hx] with y hy
  have H := (harm _ hy).2.self_of_nhds
  change Δ (f ∘ T) y=0
  change Δ f (T y)=0 at H
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis] at H ⊢
  dsimp only at H
  simp_rw [second y hy]
  rw [←Finset.mul_sum,H,mul_zero]

theorem scale_ball {R : ℝ} (rp : 0<R) (a : E) (x : E) :
    similarity a R⁻¹ x∈ball 0 1 ↔ x∈ball a R := by
  rw [mem_ball_zero_iff,Metric.mem_ball,dist_eq_norm]
  simp only [similarity,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos rp,←div_eq_inv_mul,div_lt_iff₀ rp,one_mul]

end HallPoisson
