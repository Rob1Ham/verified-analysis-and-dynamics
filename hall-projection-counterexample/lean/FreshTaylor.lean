import BallExpectation
import TaylorUniform
noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped NNReal Laplacian
namespace HallBrownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem measurable_ball_eval (B : Fin d → ℝ≥0 → Ω → ℝ) (hm : ∀ i t,Measurable (B i t)) (t : ℝ≥0) :
    Measurable (ballPath B t) := by
  unfold ballPath
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ) |>.comp (measurable_pi_lambda (fun i => hm i t))).const_smul ((Real.sqrt d)⁻¹)

theorem fresh_taylor (hd : 0<d) (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) (hm : ∀ i t,Measurable (B i t))
    (f : V → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (x : V) (t : ℝ≥0),
    |(∫ ω,f (x+ballPath B t ω)-f x ∂P)-((t:ℝ)/(2*d))*(Δ f x)|≤ε*t+C*(t:ℝ)^2 := by
  obtain ⟨A,ap,glob,localB⟩ := compact_taylor_bounds f hf hs
  obtain ⟨δ,dp,near⟩ := localB ε ep
  refine ⟨(A/δ^2)*(1+2/(d:ℝ)),by positivity,?_⟩
  intro x t
  let Y := ballPath B t
  let L := fderiv ℝ f x
  let H := iteratedFDeriv ℝ 2 f x
  have Ym : Measurable Y := measurable_ball_eval B hm t
  have Hc : Continuous (fun y : V => H ![y,y]) :=
    H.cont.comp (continuous_pi (fun i => by fin_cases i <;> fun_prop))
  have rc : Continuous (taylorR f x) := by
    unfold taylorR
    exact (((hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).sub L.continuous).sub
      (Hc.div_const _)
  have m := (rc.measurable.comp Ym).aestronglyMeasurable (μ:=P)
  have rem := gaussian_remainder hd B hB hI t (taylorR f x) m dp ep.le ap (near x) (glob x)
  have iR : Integrable (fun ω => taylorR f x (Y ω)) P := ((norm_moments hd B hB hI t).1.const_mul A).mono'
    m (ae_of_all P (fun ω => by simpa only [Real.norm_eq_abs] using glob x (Y ω)))
  obtain ⟨iL,zL⟩ := linear_expectation B hB t L
  obtain ⟨iH,zH⟩ := hessian_expectation B hB hI t f x
  have eq (ω) : f (x+Y ω)-f x=(taylorR f x (Y ω)+L (Y ω))+H ![Y ω,Y ω]/2 := by
    dsimp [taylorR,L,H];ring
  change |(∫ ω,f (x+Y ω)-f x ∂P) - _|≤_
  simp_rw [eq]
  have iRL : Integrable (fun ω => taylorR f x (Y ω)+L (Y ω)) P := iR.add iL
  have iH2 : Integrable (fun ω => H ![Y ω,Y ω]/2) P := iH.div_const _
  have iLL : Integrable (fun ω => L (Y ω)) P := iL
  rw [integral_add iRL iH2,integral_add iR iLL,show (∫ ω,L (Y ω) ∂P)=0 from zL,add_zero,integral_div,
    show (∫ ω,H ![Y ω,Y ω] ∂P)=(t:ℝ)/(d:ℝ)*(Δ f x) from zH]
  convert! rem using 2 <;> ring

end HallBrownian
