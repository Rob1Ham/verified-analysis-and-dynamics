import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace HallBrownian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Brownian increments have conditional expectation zero relative to the
entire history. Strong measurability of the individual evaluation maps
holds on the canonical space of paths. -/
theorem natural_martingale {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hM : ∀ t, StronglyMeasurable (B t)) : Martingale B (Filtration.natural B hM) P := by
  let F := Filtration.natural B hM
  have ha := Filtration.stronglyAdapted_natural hM
  refine ⟨ha,?_⟩
  intro i j hij
  let D := B j - B i
  have hd : Measurable D := (hM j).measurable.sub (hM i).measurable
  have indep : Indep (MeasurableSpace.comap D inferInstance) (F i) P := by
    rw [show F i = MeasurableSpace.comap (fun ω (t : Set.Iic i) => B t ω) inferInstance from
      Filtration.natural_eq_comap B hM i]
    have h := (hB.toIsPreBrownianReal.indepFun_shift i).comp
      (measurable_pi_apply (j-i)) measurable_id
    rw [← IndepFun_iff_Indep]
    simpa [D,Function.comp_def,add_tsub_cancel_of_le hij,Pi.sub_def] using h
  have ce := condExp_indep_eq hd.comap_le (F.le i) (comap_measurable D).stronglyMeasurable indep
  have hi := hB.toIsPreBrownianReal.integrable_eval i
  have hj := hB.toIsPreBrownianReal.integrable_eval j
  have mean : ∫ ω, D ω ∂P = 0 := by
    rw [show (∫ ω,D ω ∂P) = ∫ ω,(B j ω - B i ω) ∂P from rfl,integral_sub hj hi,
      hB.toIsPreBrownianReal.integral_eval j,hB.toIsPreBrownianReal.integral_eval i,sub_zero]
  rw [mean] at ce
  have sub := condExp_sub hj hi (F i)
  have keep := condExp_of_stronglyMeasurable (F.le i) (ha i) hi
  rw [keep] at sub
  filter_upwards [ce,sub] with ω he hs
  change P[B j | F i] ω = B i ω
  change P[D | F i] ω = P[B j | F i] ω - B i ω at hs
  linarith

/-- The square of any square-integrable real martingale is a submartingale. -/
theorem square_submartingale {ι : Type*} [Preorder ι] {F : Filtration ι mΩ}
    {X : ι → Ω → ℝ} (h : Martingale X F P) (h2 : ∀ i, MemLp (X i) 2 P) :
    Submartingale (fun i ω => (X i ω)^2) F P := by
  have hi (i) : Integrable (fun ω => (X i ω)^2) P := (h2 i).integrable_sq
  refine ⟨fun i => (h.stronglyMeasurable i).pow 2, ?_,hi⟩
  intro i j hij
  have cv : ConvexOn ℝ univ (fun x : ℝ => x^2) := (show Even 2 by decide).convexOn_pow
  have cj := cv.map_condExp_le_univ (F.le i) (continuous_pow 2).lowerSemicontinuous
    (h.integrable j) (hi j)
  filter_upwards [cj,h.2 i j hij] with ω hω e
  simpa [Function.comp_def,e] using hω

/-- Restrict a continuous-time filtration and submartingale to an ordered grid. -/
private def gridFiltration {ι : Type*} [Preorder ι] (F : Filtration ι mΩ)
    {t : ℕ → ι} (ht : Monotone t) : Filtration ℕ mΩ :=
  ⟨F ∘ t, fun _ _ h => F.mono (ht h), fun n => F.le (t n)⟩

theorem grid_maximal {ι : Type*} [Preorder ι] {F : Filtration ι mΩ}
    {X : ι → Ω → ℝ} (h : Martingale X F P) (h2 : ∀ i, MemLp (X i) 2 P)
    {t : ℕ → ι} (ht : Monotone t) (N : ℕ) (u : ℝ≥0) :
    (u:ℝ≥0∞) * P {ω | ∃ k≤N, (u:ℝ) ≤ X (t k) ω ^ 2} ≤
      ENNReal.ofReal (∫ ω, X (t N) ω ^2 ∂P) := by
  let Y := fun n ω => X (t n) ω ^ 2
  have hs := square_submartingale h h2
  have sub : Submartingale Y (gridFiltration F ht) P :=
    ⟨fun k => hs.1 (t k),fun i j hij => hs.2.1 (t i) (t j) (ht hij),fun i => hs.integrable (t i)⟩
  have hn : 0 ≤ Y := fun _ _ => sq_nonneg _
  have hi := maximal_ineq sub hn (ε:=u) N
  refine le_trans ?_ (hi.trans (ENNReal.ofReal_le_ofReal <|
    setIntegral_le_integral (sub.integrable _) (ae_of_all _ (hn N))))
  apply mul_le_mul_right _ _
  apply measure_mono
  rintro ω ⟨k,hk,hω⟩
  exact hω.trans (Finset.le_sup' (f:=fun j => Y j ω) (Finset.mem_range.mpr (by omega)))

end HallBrownian
