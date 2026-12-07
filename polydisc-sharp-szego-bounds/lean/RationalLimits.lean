import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Rat
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace NormalFace

theorem rational_inward :
    Tendsto ((↑):ℚ→ℝ) (𝓝[<] (1:ℚ)) (𝓝[<] (1:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using Rat.continuous_coe_real.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a:=(1:ℚ)) (s:=Iio 1))
  · filter_upwards [self_mem_nhdsWithin (a:=(1:ℚ)) (s:=Iio 1)] with q (hq:q<1)
    change (q:ℝ)<1
    exact_mod_cast hq

theorem real_inward_of_rational {F:ℝ→ℂ} {b:ℂ} (ct:ContinuousOn F (Ioo 0 1))
    (h:Tendsto (fun q:ℚ=>F q) (𝓝[<] (1:ℚ)) (𝓝 b)) :
    Tendsto F (𝓝[<] (1:ℝ)) (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro e ep
  have ev:=Metric.tendsto_nhds.mp h (e/2) (half_pos ep)
  obtain ⟨a,alt,ad⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp ev
  have a1:(a:ℝ)<1:=by exact_mod_cast alt
  filter_upwards [Ioo_mem_nhdsLT (max_lt (show (0:ℝ)<1 by norm_num) a1)] with r hr
  have ip:r∈Ioo 0 1:=⟨(le_max_left ..).trans_lt hr.1,hr.2⟩
  have ar:(a:ℝ)<r:=(le_max_right ..).trans_lt hr.1
  obtain ⟨q,_,_,lim⟩:=Real.exists_seq_rat_strictMono_tendsto r
  have val:=((ct.continuousAt (isOpen_Ioo.mem_nhds ip)).tendsto.comp lim).dist
    (tendsto_const_nhds (x:=b))
  apply lt_of_le_of_lt (le_of_tendsto val ?_) (half_lt_self ep)
  filter_upwards [lim.eventually (isOpen_Ioo.mem_nhds (show r∈Ioo (a:ℝ) 1 from ⟨ar,hr.2⟩))] with m hm
  have qm:q m∈Ioo a 1 := ⟨by exact_mod_cast hm.1,by exact_mod_cast hm.2⟩
  exact (ad qm).le

end NormalFace
