/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import UniformHeat
import HeatTransition
noncomputable section
open Set Metric Filter MeasureTheory Real InnerProductSpace CapCoordinates
open scoped NNReal ENNReal Topology
namespace SphereZonal
open SpherePoisson SphereExtension SphericalHarmonics

def row {m : ℕ} (hm : 1≤m) (t : ℝ) (x : Surface m) : SpaceC m :=
  (density (show 2≤m+1 by omega) t).comp ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

def rowTest {m : ℕ} (hm : 1≤m) (t : ℝ) (x : Surface m) : SpaceC m →L[ℝ] ℝ :=
  total.comp ((inclusion m).comp ((ContinuousLinearMap.mul ℝ (SpaceC m)) (row hm t x)))

theorem rowTest_integral {m : ℕ} (hm : 1≤m) (t : ℝ) (x : Surface m) (f : SpaceC m) :
    rowTest hm t x f = ∫ y, row hm t x y * f y ∂μ (m+1) := inclusion_total _

private theorem finite_representation {m : ℕ} (hm : 1≤m) {t : ℝ≥0} (ht : 0<t)
    (x : Surface m) (A : Data m) : rowTest hm t x (observedC 0 A) = observedC t A x := by
  rw [rowTest_integral]
  simp only [observedC_apply,NNReal.coe_zero,FiniteHeatData.temperature_zero,Finset.mul_sum]
  rw [integral_finsetSum]
  · unfold FiniteHeatData.temperature
    apply Finset.sum_congr rfl
    intro i hi
    change (∫ y : Surface m, density (show 2≤m+1 by omega) (t:ℝ) (x,y) * A.2.mode i y ∂μ (m+1)) = _
    simpa only [multiplier,eigenvalue,Nat.cast_add,Nat.cast_one] using
      density_mode hm (t:=(t:ℝ)) (show (0:ℝ)<(t:ℝ) by exact_mod_cast ht) (A.2.degree i) (A.2.harmonic i hi) (A.2.homogeneous i hi) x
  · intro i hi
    have cont := continuousOn_univ.mp (harmonic_from_ball _ (A.2.harmonic i hi) (A.2.homogeneous i hi)).continuousOn
    apply ((row hm t x).continuous.mul (cont.comp continuous_subtype_val)).integrable_of_hasCompactSupport
    exact HasCompactSupport.of_compactSpace _

/-- Every continuous datum evolves by this very density at every starting point. -/
theorem heatC_density {m : ℕ} (hm : 1≤m) {t : ℝ≥0} (ht : 0<t) (x : Surface m) (f : SpaceC m) :
    heatC hm t f x = ∫ y, row hm t x y * f y ∂μ (m+1) := by
  rw [←rowTest_integral]
  apply (dense_orbitC hm).induction_on (p:=fun f => heatC hm t f x = rowTest hm t x f) f
  · exact isClosed_eq (((ContinuousMap.evalCLM ℝ (M:=ℝ) x).continuous).comp (heatC hm t).continuous)
      (rowTest hm t x).continuous
  · intro A
    rw [heatC_on_finite,finite_representation hm ht]

/-- Nonnegativity follows at every pair from positivity of the actual operator and full support of area. -/
theorem density_nonnegative {m : ℕ} (hm : 1≤m) {t : ℝ≥0} (ht : 0<t) (x y : Surface m) :
    0 ≤ density (show 2≤m+1 by omega) (t:ℝ) (x,y) := by
  let K := row hm t x
  let g : SpaceC m := ⟨fun z => max (-(K z)) 0,K.continuous.neg.max continuous_const⟩
  have pos := heatC_nonnegative hm t (f:=g) (fun _ => le_max_right ..) x
  rw [heatC_density hm ht] at pos
  have eq (z : Surface m) : K z * g z = -((g z)^2) := by
    change K z * max (-(K z)) 0 = -((max (-(K z)) 0)^2)
    rcases le_total 0 (K z) with hp|hn
    · rw [max_eq_right (neg_nonpos.mpr hp)]; ring
    · rw [max_eq_left (neg_nonneg.mpr hn)]; ring
  change 0 ≤ ∫ z, K z * g z ∂μ (m+1) at pos
  simp only [eq,integral_neg] at pos
  have null : (∫ z, (g z)^2 ∂μ (m+1))=0 :=
    le_antisymm (by linarith) (integral_nonneg (fun _ => sq_nonneg _))
  have ae := (integral_eq_zero_iff_of_nonneg (μ:=μ (m+1)) (fun z => sq_nonneg (g z))
    ((g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp null
  have all := MeasureTheory.Measure.eq_of_ae_eq ae (g.continuous.pow 2) continuous_const
  have h : (max (-(K y)) 0)^2 = 0 := congrFun all y
  change 0 ≤ K y
  nlinarith [le_max_left (-(K y)) (0:ℝ),le_max_right (-(K y)) (0:ℝ)]

/-- Unit-mass identities for the positive-time spherical heat density (cf. Knopf 1987, eqs. (19)–(20)). -/
theorem density_masses {m : ℕ} (hm : 1≤m) {t : ℝ≥0} (ht : 0<t) (x : Surface m) :
    (∫ y, density (show 2≤m+1 by omega) (t:ℝ) (x,y) ∂μ (m+1)) = 1 ∧
    (∫ y, density (show 2≤m+1 by omega) (t:ℝ) (y,x) ∂μ (m+1)) = 1 := by
  have mass := (heatC_density hm ht x 1).symm
  simp only [heatC_fix_one,ContinuousMap.one_apply,mul_one] at mass
  change (∫ y, density (show 2≤m+1 by omega) (t:ℝ) (x,y) ∂μ (m+1)) = 1 at mass
  exact ⟨mass,by simpa only [fun y => density_symmetric (show 2≤m+1 by omega) (t:=(t:ℝ)) ht y x] using mass⟩

theorem transition_density {m : ℕ} (hm : 1≤m) {t : ℝ≥0} (ht : 0<t) (x : Surface m) :
    heatLaw hm t x = (μ (m+1)).withDensity (fun y => ENNReal.ofReal (row hm t x y)) := by
  let K := row hm t x
  have ki := K.continuous.integrable_of_hasCompactSupport (μ:=μ (m+1)) (HasCompactSupport.of_compactSpace _)
  let : IsFiniteMeasure ((μ (m+1)).withDensity (fun y => ENNReal.ofReal (K y))) :=
    isFiniteMeasure_withDensity_ofReal ki.2
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change (∫ y, f.toContinuousMap y ∂heatLaw hm t x) = ∫ y, f.toContinuousMap y ∂(μ (m+1)).withDensity (fun y => ENNReal.ofReal (K y))
  rw [heatLaw_integral, heatC_density hm ht,
    integral_withDensity_eq_integral_toReal_smul K.continuous.measurable.ennreal_ofReal
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (show 0≤K y from density_nonnegative hm ht x y)]
  rfl

end SphereZonal
