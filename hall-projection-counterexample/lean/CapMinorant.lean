import GridMinorant
import BarrierPatch
import SourceBarrier
noncomputable section
open Real InnerProductSpace Metric Set Filter HallRim
open scoped Topology Classical
namespace HallPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- An actual cap barrier produces a global member of the Perron family taking value one there. -/
theorem cap_minorant {D : Set E} (Ds : D⊆ball 0 1) {p : E} (pn : ‖p‖≤3/4)
    (bar : hasSourceBarrier D p) : ∃ v : E → ℝ,Minorant D v ∧ v p=1 := by
  obtain ⟨r,w,rp,wc,w0,_,away,comparison⟩ := bar
  let δ := min (r/2) (1/16)
  have dp : 0<δ := lt_min (by positivity) (by norm_num)
  have dr : δ<r := (min_le_left ..).trans_lt (by linarith)
  have dsmall : δ≤1/16 := min_le_right ..
  have incl : closure (ball p δ)⊆ball p r := closure_ball_subset_closedBall.trans (closedBall_subset_ball dr)
  obtain ⟨m,mn,negative⟩ := away (δ/2) (by positivity)
  let M := -m⁻¹
  have mp : 0<M := neg_pos.mpr (inv_lt_zero.mpr mn)
  have MM : 1+M*m=0 := by dsimp [M];field_simp [mn.ne];ring
  let a := fun x => 1+M*w x
  have smooth : Continuous a := continuous_const.add (continuous_const.mul wc)
  have asub : subOn (D∩ball p r) a := subOn_affine comparison 1 mp
  have seam (z) (zcl : z∈closure D) (ze : z∈frontier (ball p δ)) : a z≤0 := by
    have dim := Metric.mem_sphere.mp (frontier_ball_subset_sphere ze)
    have lower : δ/2<dist z p := by rw [dim];linarith
    have high : dist z p<r := dim ▸ dr
    letI : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp zcl
    have bz : w z≤m := by
      apply le_of_tendsto ((wc.continuousAt (x:=z)).continuousWithinAt (s:=D)).tendsto
      have ct : Tendsto (fun y : E => dist y p) (𝓝 z) (𝓝 (dist z p)) :=
        ((continuous_id.dist continuous_const).continuousAt (x:=z)).tendsto
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ct.eventually_lt_const high),
        mem_nhdsWithin_of_mem_nhds (ct.eventually_const_lt lower)] with y yd yr yl
      exact negative y ⟨yd,yr⟩ yl.le
    change 1+M*w z≤0
    linarith [mul_le_mul_of_nonneg_left bz mp.le]
  let v := patch (ball p δ) a
  have vs : subOn D v := subOn_patch isOpen_ball incl asub (fun z hz => seam z (subset_closure hz.1) hz.2)
  have vc : ContinuousOn v (closure D) := by
    apply ContinuousOn.if
    · intro z hz
      exact max_eq_left (seam z hz.1 hz.2)
    · exact (continuous_const.sup smooth).continuousOn
    · exact continuousOn_const
  refine ⟨v,⟨vc,vs,?_⟩,?_⟩
  · intro x hx
    by_cases inside : x∈ball p δ
    · have nonpos : w x≤0 := by
        by_cases atp : x=p
        · rw [atp,w0]
        · have gap := dist_pos.mpr atp
          obtain ⟨c,cn,ineq⟩ := away (dist x p) gap
          exact (ineq x ⟨hx,(ball_subset_ball dr.le) inside⟩ le_rfl).trans cn.le
      have norm : ‖x‖<7/8 := by
        have tr := dist_triangle x p 0
        simp only [dist_zero_right] at tr
        have dist := Metric.mem_ball.mp inside
        linarith
      have maj : 1≤major x := by dsimp [major];nlinarith [norm_nonneg x,mul_nonneg (sub_nonneg.mpr norm.le) (add_nonneg (norm_nonneg x) (show 0≤(7/8:ℝ) by norm_num))]
      have av : a x≤1 := by change 1+M*w x≤1;linarith [mul_nonpos_of_nonneg_of_nonpos mp.le nonpos]
      simp only [v,patch,if_pos inside]
      exact ⟨⟨le_max_left ..,max_le zero_le_one av⟩,(max_le zero_le_one av).trans maj⟩
    · simpa [v,patch,inside] using (zero_minorant Ds).2.2 x hx
  · simp [v,patch,mem_ball_self dp,a,w0]

end HallPerron
