/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonLaplacian
noncomputable section
open Real InnerProductSpace Metric Set Filter
open scoped Topology
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The far portion of the normalized unit ball kernel vanishes uniformly
as the interior point reaches a prescribed boundary point. -/
theorem far_kernel {p θ x : E} {δ : ℝ} (dp : 0<δ) (interior : x∈ball 0 1)
    (near : dist x p<δ/2) (far : δ≤dist p θ) :
    kernel 1 (-(Module.finrank ℝ E:ℝ)/2) 0 θ x ≤
      (1-‖x‖^2)*((δ/2)^2)^(-(Module.finrank ℝ E:ℝ)/2) := by
  simp only [kernel,one_pow,sub_zero]
  have hx := mem_ball_zero_iff.mp interior
  have den : δ/2≤‖x-θ‖ := by
    have tri := dist_triangle p x θ
    rw [dist_comm p x,dist_eq_norm x θ] at tri
    linarith
  apply mul_le_mul_of_nonneg_left _ (by nlinarith [norm_nonneg x])
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (by positivity))
    (pow_le_pow_left₀ (by positivity) den 2) (by have : (0:ℝ)≤(Module.finrank ℝ E:ℝ) := Nat.cast_nonneg _;linarith)

/-- A fixed continuous boundary trace multiplied by the Poisson kernel
admits a single comparison on all directions, including the small neighborhood of p. -/
theorem boundary_oscillation {p : sphere (0:E) 1} {g : sphere (0:E) 1 → ℝ}
    (cont : ContinuousAt g p) (bounds : ∀ u,g u∈Icc 0 1) {ε : ℝ} (ep : 0<ε) :
    ∃ δ>0,∃ C≥0,∀ x∈ball (0:E) 1,dist x (p:E)<δ → ∀ θ : sphere (0:E) 1,
      kernel 1 (-(Module.finrank ℝ E:ℝ)/2) 0 (θ:E) x*|g θ-g p|≤
      ε*kernel 1 (-(Module.finrank ℝ E:ℝ)/2) 0 (θ:E) x + C*(1-‖x‖^2) := by
  obtain ⟨δ,dp,small⟩ := (Metric.continuousAt_iff.mp cont) ε ep
  let C := ((δ/2)^2)^(-(Module.finrank ℝ E:ℝ)/2)
  have cp : 0≤C := Real.rpow_nonneg (sq_nonneg _) _
  refine ⟨δ/2,by positivity,C,cp,?_⟩
  intro x hx near θ
  let P := kernel 1 (-(Module.finrank ℝ E:ℝ)/2) 0 (θ:E) x
  have xnorm := mem_ball_zero_iff.mp hx
  have num : 0≤1-‖x‖^2 := by nlinarith [norm_nonneg x]
  have pp : 0≤P := by
    simp only [P,kernel,one_pow,sub_zero]
    exact mul_nonneg num (Real.rpow_nonneg (sq_nonneg _) _)
  change P*|g θ-g p|≤ε*P+C*(1-‖x‖^2)
  by_cases close : dist θ p<δ
  · have v : |g θ-g p|≤ε := (small close).le
    nlinarith [mul_nonneg pp (sub_nonneg.mpr v),mul_nonneg cp num]
  · have f : δ≤dist (p:E) (θ:E) := by change δ≤dist p θ;rw [dist_comm];exact le_of_not_gt close
    have b := far_kernel dp hx near f
    have osc : |g θ-g p|≤1 := abs_le.mpr ⟨by linarith [(bounds θ).1,(bounds p).2],by linarith [(bounds θ).2,(bounds p).1]⟩
    change P≤(1-‖x‖^2)*C at b
    nlinarith [mul_nonneg pp (sub_nonneg.mpr osc),mul_nonneg ep.le pp]
end HallPoisson
