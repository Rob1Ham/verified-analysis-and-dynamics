import CompactExpectation
import DomainCompacts
import WienerLanding
noncomputable section
open Real MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Laplacian Topology
namespace HallBrownian
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def stoppedDiff (T : ℝ) (D : Set V) (u : V → ℝ) (ω : WienerSamples d) :=
  let Y := curveReal (wienerCoord d) ω
  u (Y (compactExit T Y D))-u 0

theorem local_harmonic_expectation (hd : 0<d) (D K : Set V) (op : IsOpen D) (bounded : IsCompact (closure D))
    (kc : IsCompact K) (start : (0:V)∈K) (inc : K⊆D) (u : V → ℝ) (harm : HarmonicOnNhd u D)
    {T : ℝ} (tp : 0<T) : AEStronglyMeasurable (stoppedDiff T K u) (wienerProduct d) ∧
    (∫ ω,stoppedDiff T K u ω ∂wienerProduct d)=0 := by
  obtain ⟨v,vc,comp,agree,zero⟩ := harmonic_localization op bounded kc inc u harm
  let Y := curveReal (wienerCoord d)
  have cm (ω) : Continuous (Y ω) := (continuous_wienerPath _ ω).comp continuous_real_toNNReal
  let vstop := fun ω => v (Y ω (compactExit T (Y ω) K))-v (Y ω 0)
  have eq : vstop =ᵐ[wienerProduct d] stoppedDiff T K u := by
    filter_upwards [wiener_start_zero d] with ω st
    have at0 : Y ω 0=0 := by simpa [Y,curveReal,wienerCurve] using st
    have inside := compact_landing tp.le (cm ω) kc.isClosed (show Y ω 0∈K by rw [at0];exact start)
    change v (Y ω (compactExit T (Y ω) K))-v (Y ω 0)=u (Y ω (compactExit T (Y ω) K))-u 0
    rw [at0,(agree 0 start).self_of_nhds,(agree _ inside).self_of_nhds]
  have gm (n) := measurable_gridMoment (measurable_wienerCoord d) v vc.continuous.measurable K kc.isClosed.measurableSet T n
  have lim (ω) : Tendsto (fun n => gridMoment T (wienerCoord d) K v n ω) atTop (𝓝 (vstop ω)) :=
    ((vc.continuous.comp (cm ω)).continuousAt.tendsto.comp (tendsto_gridStop tp (Y ω) (cm ω) K kc.isClosed)).sub_const _
  refine ⟨(aestronglyMeasurable_of_tendsto_ae atTop (fun n => (gm n).aestronglyMeasurable) (ae_of_all _ lim)).congr eq,?_⟩
  rw [←integral_congr_ae eq]
  exact compact_stopped_expectation hd v vc comp K kc.isClosed zero tp

theorem bounded_harmonic_expectation (hd : 0<d) (D : Set V) (op : IsOpen D) (bounded : IsCompact (closure D))
    (start : (0:V)∈D) (u : V → ℝ) (harm : HarmonicOnNhd u D) (uc : ContinuousOn u (closure D))
    {T : ℝ} (tp : 0<T) : AEStronglyMeasurable (stoppedDiff T D u) (wienerProduct d) ∧
    (∫ ω,stoppedDiff T D u ω ∂wienerProduct d)=0 := by
  obtain ⟨K,hK,mono,cover⟩ := domain_compacts op bounded start
  let Y := curveReal (wienerCoord d)
  have cm (ω) : Continuous (Y ω) := (continuous_wienerPath _ ω).comp continuous_real_toNNReal
  obtain ⟨M,Mb⟩ := (bounded.image_of_continuousOn uc.norm).bddAbove
  have boundU (x) (hx : x∈closure D) : ‖u x‖≤M := Mb ⟨x,hx,rfl⟩
  have exits (ω) : Tendsto (fun n => Y ω (compactExit T (Y ω) (K n))) atTop
      (𝓝 (Y ω (compactExit T (Y ω) D))) := (cm ω).continuousAt.tendsto.comp
      (exhaustion_exit tp.le (cm ω) D K (fun n => (hK n).2.2) mono cover)
  have land (ω) (at0 : Y ω 0=0) (n) : Y ω (compactExit T (Y ω) (K n))∈closure D :=
    subset_closure ((hK n).2.2 (compact_landing tp.le (cm ω) (hK n).1.isClosed (by rw [at0];exact (hK n).2.1)))
  have all := fun n => local_harmonic_expectation hd D (K n) op bounded (hK n).1 (hK n).2.1 (hK n).2.2 u harm tp
  have lim : ∀ᵐ ω ∂wienerProduct d,Tendsto (fun n => stoppedDiff T (K n) u ω) atTop (𝓝 (stoppedDiff T D u ω)) := by
    filter_upwards [wiener_start_zero d] with ω st
    have at0 : Y ω 0=0 := by simpa [Y,curveReal,wienerCurve] using st
    have endIn := isClosed_closure.mem_of_tendsto (exits ω) (Eventually.of_forall (land ω at0))
    have tends := (uc _ endIn).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨exits ω,Eventually.of_forall (land ω at0)⟩)
    exact tends.sub_const _
  have dct := tendsto_integral_of_dominated_convergence (fun _ => 2*M) (fun n => (all n).1) (integrable_const _)
    (fun n => by
      filter_upwards [wiener_start_zero d] with ω st
      have at0 : Y ω 0=0 := by simpa [Y,curveReal,wienerCurve] using st
      exact (norm_sub_le _ _).trans (by linarith [boundU _ (land ω at0 n),boundU _ (subset_closure start)])) lim
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (all n).1) lim,
    tendsto_nhds_unique dct (by simpa only [fun n => (all n).2] using (tendsto_const_nhds (x:=(0:ℝ))))⟩

end HallBrownian
