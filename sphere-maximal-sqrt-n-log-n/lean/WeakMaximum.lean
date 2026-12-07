/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import QuadraticLaplacian
noncomputable section
open Real InnerProductSpace Metric Set Filter
open scoped RealInnerProductSpace Laplacian Topology
namespace HallPoisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem weak_maximum {U : Set E} (op : IsOpen U) (compact : IsCompact (closure U))
    {g : E → ℝ} (gc : ContinuousOn g (closure U)) (harm : HarmonicOnNhd g U)
    (edge : ∀ x∈frontier U,g x≤0) : ∀ x∈U,g x≤0 := by
  intro x hx
  let q := fun y : E => ‖y-(0:E)‖^2
  have qs : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  obtain ⟨y,hy,top⟩ := compact.exists_isMaxOn ⟨x,subset_closure hx⟩ qs.continuous.continuousOn
  let b := fun ε : ℝ => fun z => ε*(q y-q z)
  have bpos (ε : ℝ) (ep : 0<ε) (z : E) (hz : z∈closure U) : 0≤b ε z :=
    mul_nonneg ep.le (sub_nonneg.mpr (top hz))
  have bd (ε : ℝ) (ep : 0<ε) (z : E) : Δ (b ε) z<0 := by
    let f := (fun _ : E => q y)-q
    have fs : ContDiff ℝ 2 f := contDiff_const.sub qs
    change Δ (ε • f) z < 0
    rw [laplacian_smul ε fs.contDiffAt]
    rw [show Δ f z=0-Δ q z from (contDiffAt_const.laplacian_sub qs.contDiffAt).trans (by simp)]
    rw [HallRim.squared_laplacian (0:E) z (stdOrthonormalBasis ℝ E)]
    simp only [Fintype.card_fin,zero_sub,smul_eq_mul]
    have dim : (0:ℝ)<(Module.finrank ℝ E:ℝ) := by exact_mod_cast Module.finrank_pos
    nlinarith [mul_pos ep dim]
  have bound (ε : ℝ) (ep : 0<ε) : g x≤b ε x := by
    have bs : ContDiff ℝ 2 (b ε) := contDiff_const.mul (contDiff_const.sub qs)
    exact HallRim.strict_comparison (D:=univ) bs.continuous (fun z _ => bs.contDiffAt)
      (fun z _ => bd ε ep z) op compact (subset_univ _) gc harm
      (fun z hz => (edge z hz).trans (bpos ε ep z (frontier_subset_closure hz))) x hx
  have t : Tendsto (fun ε : ℝ => b ε x) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun ε : ℝ => b ε x) := continuous_id.mul continuous_const
    simpa [b] using (c.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  apply le_of_tendsto_of_tendsto tendsto_const_nhds t
  filter_upwards [self_mem_nhdsWithin] with ε ep using bound ε ep

end HallPoisson
