import PhysicalCoordinates
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
set_option maxHeartbeats 1000000

def scaling (p:ℝ):ℝ≥0∞:=((arcScale^2:ℝ≥0)^(p⁻¹):ℝ≥0)
theorem physical_norm_chart (same:Bool){p:ℝ}(hp:1<p){g:ℂ × ℂ→ℂ}(gm:Measurable g):
    eLpNorm g (ENNReal.ofReal p) (inputFace same)=
      scaling p*eLpNorm (g ∘ inputChart same) (ENNReal.ofReal p) polarMeasure:=by
  have pp:0<p:=by linarith
  have nz:(arcScale^2:ℝ≥0)≠0:=pow_ne_zero _ (by apply ne_of_gt;change 0<(2*Real.pi:ℝ);positivity)
  rw [physical_input_measure,eLpNorm_smul_measure_of_ne_zero' nz,eLpNorm_map_measure gm.aestronglyMeasurable (input_chart_cont same).measurable.aemeasurable,ENNReal.toReal_ofReal pp.le]
  rfl

theorem regular_equality_ae (same:Bool){ε:ℝ}(he:ε∈Ioc 0 1){f:ℂ × ℂ→ℂ}(cf:Continuous f):
    (faceRegular same ε f ∘ inputChart true)=ᵐ[polarMeasure] (2*Real.pi)^2 • depthOutput same ε (f ∘inputChart same):=by
  have on:∀ᵐ z∂polarMeasure,z.1∈Ioc (0:ℝ) 1:=Measure.quasiMeasurePreserving_fst.ae depth_support
  filter_upwards [on] with z hz;exact physical_regular_value same he hz cf z.2

theorem physical_regular_estimate (same:Bool){p ε:ℝ}(hp:1<p)(he:ε∈Ioc 0 1){f:ℂ × ℂ→ℂ}(cf:Continuous f):
    eLpNorm (faceRegular same ε f) (ENNReal.ofReal p) (inputFace true)≤
      ENNReal.ofReal (4096*exponentLoss p*(p+p/(p-1)))*eLpNorm f (ENNReal.ofReal p) (inputFace same):=by
  let P:=ENNReal.ofReal p
  let F:=f ∘ inputChart same
  let K:=1024*exponentLoss p/Real.pi^2*(p+p/(p-1))
  have b:=regularized_depth_estimate same hp he (cf.comp (input_chart_cont same))
  rw [physical_norm_chart true hp (regular_meas same ε cf.measurable),physical_norm_chart same hp cf.measurable,
    eLpNorm_congr_ae (regular_equality_ae same he cf),eLpNorm_const_smul,←ofReal_norm,Real.norm_of_nonneg (sq_nonneg _)]
  calc _ ≤ scaling p*(ENNReal.ofReal ((2*Real.pi)^2)*(ENNReal.ofReal K*eLpNorm F P polarMeasure)):=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)
       _ = _:=by
         have c:(2*Real.pi)^2*K=4096*exponentLoss p*(p+p/(p-1)):=by unfold K;field_simp [Real.pi_ne_zero,(sub_pos.mpr hp).ne'];ring
         rw [←mul_assoc (ENNReal.ofReal _),←ENNReal.ofReal_mul (sq_nonneg _),c];ring

end CauchyLp
