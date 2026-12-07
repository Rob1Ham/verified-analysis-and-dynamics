import SharpProjection
import SharpRegion
import SharpCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Step (iii): the `L¹(σ)` norm of the kernel section grows like `log²(1/δ)`

For `w = (r,r)` the reproducing kernel `k_w` satisfies two lower bounds on the first face:

* `kernel_L1_lower_near`: `∫ |k_w| dσ ≥ log²(1/(800δ))/1152` for `δ = 1 - r ≤ 1/800`;
* `kernel_L1_lower`: `∫ |k_w| dσ ≥ log²(1/δ)/4608` for `δ ≤ 800⁻²`, derived from the first
  form by `log(1/(800δ)) ≥ ½ log(1/δ)` (`log_half`).

The integral is restricted to the part `{δ ≤ θ ≤ 1/800, 400θ ≤ s ≤ 1/2, |v| ≤ s}` of the first
face (`z₁ = e^{iθ}`, `z₂ = 1 - s + iv`), where the kernel is at least `1/(1152 θ s²)`.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped ENNReal ComplexConjugate
namespace BidiscSharp
open PolydiscMoments HardyFaces BidiscNormalization

theorem kernel_measurable : Measurable (fun p:ℂ × ℂ=>BidiscKernel.kernel p.1 p.2) := by
  unfold BidiscKernel.kernel
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply measurable_const.mul
  have hm : Measurable (fun q:(ℂ × ℂ) × ℝ=>BidiscKernel.fourTerms q.1.1 q.1.2 q.2) := by
    unfold BidiscKernel.fourTerms
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The cone `{400θ ≤ s ≤ 1/2, |v| ≤ s}` in the coordinates `(Re ζ, Im ζ)`, `s = 1 - Re ζ`. -/
def cone (θ:ℝ) : Set (ℝ × ℝ) := {q | 400*θ ≤ 1-q.1 ∧ 1-q.1 ≤ 1/2 ∧ |q.2| ≤ 1-q.1}

/-- The lower bound `1/(1152 θ s²)` on the cone, zero elsewhere. -/
def lowerFn (θ:ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  (cone θ).indicator (fun q=>ENNReal.ofReal (1/(1152*θ*(1-q.1)^2)))

theorem cone_measurable (θ:ℝ) : MeasurableSet (cone θ) := by
  have c1 : Continuous fun q:ℝ × ℝ=>1-q.1 := by fun_prop
  have c2 : Continuous fun q:ℝ × ℝ=>|q.2| := by fun_prop
  exact ((isClosed_le continuous_const c1).inter
    ((isClosed_le c1 continuous_const).inter (isClosed_le c2 c1))).measurableSet

theorem lowerFn_measurable (θ:ℝ) : Measurable (lowerFn θ) :=
  (Measurable.ennreal_ofReal (by fun_prop)).indicator (cone_measurable θ)

/-- The integral of the lower bound over the cone. -/
theorem cone_lintegral {θ:ℝ} (hθ:0<θ) (h:400*θ≤1/2) :
    ∫⁻ q:ℝ × ℝ, lowerFn θ q = ENNReal.ofReal (angleDensity θ) := by
  rw [Measure.volume_eq_prod,lintegral_prod _ (lowerFn_measurable θ).aemeasurable]
  have inner : ∀ x:ℝ, ∫⁻ y, lowerFn θ (x,y) =
      (Icc (1/2:ℝ) (1-400*θ)).indicator (fun x=>ENNReal.ofReal ((1/(576*θ))/(1-x))) x := by
    intro x
    by_cases hx : x∈Icc (1/2:ℝ) (1-400*θ)
    · rw [indicator_of_mem hx]
      have xp : 0<1-x := by linarith [hx.2]
      have e : (fun y:ℝ=>lowerFn θ (x,y)) =
          (Icc (-(1-x)) (1-x)).indicator (fun _=>ENNReal.ofReal (1/(1152*θ*(1-x)^2))) := by
        funext y
        by_cases hy : y∈Icc (-(1-x)) (1-x)
        · have mem : (x,y)∈cone θ := by
            change 400*θ ≤ 1-x ∧ 1-x ≤ 1/2 ∧ |y| ≤ 1-x
            exact ⟨by linarith [hx.2],by linarith [hx.1],abs_le.mpr hy⟩
          rw [indicator_of_mem hy,lowerFn,indicator_of_mem mem]
        · have nmem : (x,y)∉cone θ := by
            intro hc
            change 400*θ ≤ 1-x ∧ 1-x ≤ 1/2 ∧ |y| ≤ 1-x at hc
            exact hy (abs_le.mp hc.2.2)
          rw [indicator_of_notMem hy,lowerFn,indicator_of_notMem nmem]
      rw [e,lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,
        ←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    · rw [indicator_of_notMem hx]
      have e : (fun y:ℝ=>lowerFn θ (x,y)) = fun _=>0 := by
        funext y
        have nmem : (x,y)∉cone θ := by
          intro hc
          change 400*θ ≤ 1-x ∧ 1-x ≤ 1/2 ∧ |y| ≤ 1-x at hc
          exact hx ⟨by linarith [hc.2.1],by linarith [hc.1]⟩
        rw [lowerFn,indicator_of_notMem nmem]
      rw [e,lintegral_zero]
  simp_rw [inner]
  have cont : ContinuousOn (fun x:ℝ=>(1/(576*θ))/(1-x)) (Icc (1/2:ℝ) (1-400*θ)) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
    intro x hx
    have xp : (0:ℝ)<1-x := by linarith [hx.2]
    exact xp.ne'
  have nonneg : ∀ x∈Icc (1/2:ℝ) (1-400*θ),0≤(1/(576*θ))/(1-x) := by
    intro x hx
    exact div_nonneg (by positivity) (by linarith [hx.2])
  rw [lintegral_indicator measurableSet_Icc,lintegral_Icc_ofReal (by linarith) cont nonneg,
    inner_log hθ]

/-- For a fixed first angle, the integral of the kernel section over the disc in `z₂`. -/
theorem disc_slice {r θ:ℝ} (hr:1/2≤r) (hr1:r<1) (hθ:1-r≤θ) (h:400*θ≤1/2) :
    ENNReal.ofReal (angleDensity θ) ≤ ∫⁻ ζ in ball (0:ℂ) 1,
      ‖BidiscKernel.kernel ((r:ℂ)*conj (exp ((θ:ℂ)*I))) ((r:ℂ)*conj ζ)‖ₑ := by
  have θp : 0<θ := by linarith
  rw [←cone_lintegral θp h,←Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding (lowerFn θ),
    ←lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro ζ
  change lowerFn θ (ζ.re,ζ.im) ≤ _
  by_cases hc : (ζ.re,ζ.im)∈cone θ
  · have hc' : 400*θ ≤ 1-ζ.re ∧ 1-ζ.re ≤ 1/2 ∧ |ζ.im| ≤ 1-ζ.re := hc
    obtain ⟨h1,h2,h3⟩ := hc'
    have hin : ζ∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact cone_inside (by linarith) h2 h3
    rw [indicator_of_mem hin,lowerFn,indicator_of_mem hc,←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (region_bound hr hr1 hθ h1 h2 h3)
  · rw [lowerFn,indicator_of_notMem hc]
    exact zero_le

/-- The kernel section in the chart `(θ,ζ) ↦ (e^{iθ},ζ)` of the first face. -/
def chartKernel (r:ℝ) (z:ℂ × ℂ) : ℝ≥0∞ :=
  ‖BidiscKernel.kernel ((r:ℂ)*conj z.1) ((r:ℂ)*conj z.2)‖ₑ

theorem chartKernel_measurable (r:ℝ) : Measurable (chartKernel r) := by
  have h1 : Continuous (fun z:ℂ × ℂ=>(((r:ℂ)*conj z.1),((r:ℂ)*conj z.2))) := by fun_prop
  exact (kernel_measurable.comp h1.measurable).eNorm

theorem face_L1_lower {r:ℝ} (hr:1/2≤r) (hr1:r<1) (small:1-r≤1/800) :
    ENNReal.ofReal (Real.log (1/(800*(1-r)))^2/1152) ≤
      ∫⁻ p, chartKernel r (chart p) ∂faceMeasure := by
  have δp : 0<1-r := by linarith
  have meas : Measurable (fun p:ℝ × ℂ=>chartKernel r (chart p)) :=
    (chartKernel_measurable r).comp chart_continuous.measurable
  rw [faceMeasure,lintegral_prod _ meas.aemeasurable]
  calc ENNReal.ofReal (Real.log (1/(800*(1-r)))^2/1152)
      = ∫⁻ θ in Icc (1-r) (1/800), ENNReal.ofReal (angleDensity θ) := by
        rw [lintegral_Icc_ofReal small (angleDensity_continuousOn δp)
          (fun θ hθ=>angleDensity_nonneg (by linarith [hθ.1]) hθ.2),outer_log δp small]
    _ ≤ ∫⁻ θ in Icc (1-r) (1/800), ∫⁻ ζ in ball (0:ℂ) 1, chartKernel r (chart (θ,ζ)) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro θ hθ
        exact disc_slice hr hr1 hθ.1 (by linarith [hθ.2])
    _ ≤ ∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ ζ in ball (0:ℂ) 1, chartKernel r (chart (θ,ζ)) := by
        apply lintegral_mono_set
        intro θ hθ
        exact ⟨by linarith [hθ.1],by linarith [hθ.2,Real.pi_gt_three]⟩

theorem surface_two :
    PolydiscMoments.surface 2 = face (0:Fin 2) + face (1:Fin 2) := by
  unfold PolydiscMoments.surface
  exact Fin.sum_univ_two _

theorem face_le : face (0:Fin 2) ≤ PolydiscMoments.surface 2 := by
  rw [surface_two]
  exact Measure.le_add_right le_rfl

/-- **Step 4 of the proof**, first form.  `‖k_w‖_{L¹(σ)} ≥ log²(1/(800δ))/1152` for `w=(r,r)`,
`δ = 1-r ≤ 1/800`. -/
theorem kernel_L1_lower_near {r:ℝ} (hr:0≤r) (hr1:r<1) (small:1-r≤1/800) :
    ENNReal.ofReal (Real.log (1/(800*(1-r)))^2/1152) ≤
      ∫⁻ v, ‖(kernelSection r hr hr1) v‖ₑ ∂PolydiscMoments.surface 2 := by
  refine (face_L1_lower (by linarith) hr1 small).trans ?_
  have mp : MeasurePreserving coords (face (0:Fin 2)) (circle.prod disk) := by
    simpa [coords,face,axis] using measurePreserving_piFinTwo (axis (0:Fin 2))
  have e1 : ∫⁻ p, chartKernel r (chart p) ∂faceMeasure = ∫⁻ z, chartKernel r z ∂(circle.prod disk) := by
    rw [arc_disk,lintegral_map (chartKernel_measurable r) chart_continuous.measurable]
  have e2 : ∫⁻ z, chartKernel r z ∂(circle.prod disk) = ∫⁻ v, chartKernel r (coords v) ∂face (0:Fin 2) :=
    (mp.lintegral_comp_emb coords.measurableEmbedding _).symm
  have ae0 : ∀ᵐ v ∂face (0:Fin 2),(kernelSection r hr hr1) v=
      conj (BidiscKernel.kernel ((r:ℂ)*conj (v 0)) ((r:ℂ)*conj (v 1))) :=
    (kernel_section_ae hr hr1).filter_mono (ae_mono face_le)
  have e3 : ∫⁻ v, chartKernel r (coords v) ∂face (0:Fin 2) =
      ∫⁻ v, ‖(kernelSection r hr hr1) v‖ₑ ∂face (0:Fin 2) := by
    apply lintegral_congr_ae
    filter_upwards [ae0] with v hv
    rw [hv,←ofReal_norm,Complex.norm_conj,ofReal_norm]
    rfl
  rw [e1,e2,e3]
  exact lintegral_mono' face_le le_rfl

/-- **Step 4 of the proof.**  `‖k_w‖_{L¹(σ)} ≥ log²(1/δ)/4608` for `w=(r,r)`, `δ = 1-r ≤ 800⁻²`. -/
theorem kernel_L1_lower {r:ℝ} (hr:0≤r) (hr1:r<1) (small:1-r≤1/640000) :
    ENNReal.ofReal (Real.log (1/(1-r))^2/4608) ≤
      ∫⁻ v, ‖(kernelSection r hr hr1) v‖ₑ ∂PolydiscMoments.surface 2 := by
  have δp : 0<1-r := by linarith
  exact (ENNReal.ofReal_le_ofReal (log_half δp small)).trans
    (kernel_L1_lower_near hr hr1 (by linarith))

end BidiscSharp
