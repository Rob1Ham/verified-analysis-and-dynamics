/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonLaw
import PoissonLocalization
noncomputable section
open Real InnerProductSpace Metric Set Filter MeasureTheory
open scoped Topology
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem boundary_limit (g : Dir E → ℝ) (gc : Continuous g) (bounds : ∀ θ,g θ∈Icc 0 1) (p : Dir E) :
    Tendsto (extension g) (𝓝[ball (0:E) 1] (p:E)) (𝓝 (g p)) := by
  have ig : Integrable g (surface E) := gc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A := (surface E).real univ
  have area : 0<A := area_pos
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have ep2 : 0<ε/2 := by positivity
  obtain ⟨δ,dp,C,cp,est⟩ := boundary_oscillation (gc.continuousAt (x:=p)) bounds ep2
  have tends : Tendsto (fun x : E => C*(1-‖x‖^2)) (𝓝 (p:E)) (𝓝 0) := by
    have ct : Continuous (fun x : E => C*(1-‖x‖^2)) := by fun_prop
    simpa [mem_sphere_zero_iff_norm.mp p.2] using (ct.continuousAt (x:=(p:E))).tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (p:E) dp),
    mem_nhdsWithin_of_mem_nhds (tends.eventually_lt_const ep2)] with x hx near small
  have cP := continuous_spherical_kernel hx
  have ip : Integrable (fun θ : Dir E => unitKernel x (θ:E)) (surface E) :=
    cP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iv := integrable_kernel_mul hx ig
  have ic := ip.mul_const (g p)
  have iw := iv.sub ic
  have m := kernel_unit_mass x hx
  change (∫ θ : Dir E,unitKernel x θ ∂surface E)=A at m
  have id : extension g x-g p=(∫ θ : Dir E,unitKernel x θ*g θ-unitKernel x θ*g p ∂surface E)/A := by
    rw [integral_sub iv ic,integral_mul_const,m,sub_div]
    dsimp [extension,A]
    field_simp [(area_pos (E:=E)).ne'] <;> ring_nf <;> simp only [mul_inv_cancel₀ (area_pos (E:=E)).ne',one_mul]
  have bd : |∫ θ : Dir E,unitKernel x θ*g θ-unitKernel x θ*g p ∂surface E| ≤
      ε/2*A+C*(1-‖x‖^2)*A := by
    have right := (ip.const_mul (ε/2)).add (integrable_const (C*(1-‖x‖^2)))
    calc _ ≤ ∫ θ : Dir E,‖unitKernel x θ*g θ-unitKernel x θ*g p‖ ∂surface E := norm_integral_le_integral_norm _
         _ ≤ ∫ θ : Dir E,((ε/2)*unitKernel x θ+C*(1-‖x‖^2)) ∂surface E := by
           apply integral_mono iw.norm right
           intro θ
           change ‖unitKernel x θ*g θ-unitKernel x θ*g p‖≤(ε/2)*unitKernel x θ+C*(1-‖x‖^2)
           rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (kernel_nonneg hx θ)]
           exact est x hx near θ
         _ = _ := by rw [integral_add (ip.const_mul _) (integrable_const _),integral_const_mul,m,integral_const];simp [A];ring
  rw [Real.dist_eq,id,abs_div,abs_of_pos area,div_lt_iff₀ area]
  nlinarith [mul_pos (sub_pos.mpr small) area]

end HallPoisson
