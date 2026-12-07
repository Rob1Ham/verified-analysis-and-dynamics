import BrownianBall
import PhaseScales
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace HallBrownian

private theorem real_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Set Ω) {a b : ℝ≥0} (ha : 0<a)
    (h : (a:ℝ≥0∞)*P A≤(b:ℝ≥0∞)) : P.real A≤(b:ℝ)/a := by
  have tr := ENNReal.toReal_mono (by simp) h
  rw [le_div_iff₀ (show 0<(a:ℝ) from ha)]
  simpa [measureReal_def,ENNReal.toReal_mul,mul_comm] using tr

theorem probability_radial_exception {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0<d) (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) P) (hI : iIndepFun (fun j ω t => B j t ω) P)
    (hM : ∀ j t, Measurable (B j t)) (h : ℝ≥0) (hp : 0<h) :
    P.real {ω | ∃ t≤(2:ℝ≥0),(h:ℝ)/4< |‖ballPath B t ω‖^2-(t:ℝ)|} ≤ 128/((d:ℝ)*h^2) := by
  let b : ℝ≥0 := h/4
  have bp : 0<b := by dsimp [b];positivity
  have H := ball_radial_maximal B hd hB hI (fun j t => (hM j t).stronglyMeasurable) 2 b
  have d0 : (0:ℝ)<d := by exact_mod_cast hd
  let q : ℝ≥0 := 8/(d:ℝ≥0)
  have rhs : ENNReal.ofReal (2*((2:ℝ≥0):ℝ)^2/d)=(q:ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)];congr 1;ext;norm_num [q,NNReal.coe_mk]
  rw [rhs] at H
  have hbound := real_tail _ (sq_pos_of_pos bp) H
  change _≤(q:ℝ)/((b^2:ℝ≥0):ℝ) at hbound
  convert! hbound using 1
  simp [q,b] <;> ring

theorem probability_node_exception {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hM : ∀ t,Measurable (B t)) (t g K L : ℝ≥0) (pK : 0<K) (pL : 0<L) (pt : 0<t)
    (gt : g≤t) (t1 : (t:ℝ)≤1) (N : ℕ) (pN : 0<N) (size : (K:ℝ)=16*(N:ℝ))
    (large : K≤L) :
    let c := (L:ℝ)/Real.sqrt t
    P.real {ω | c*B t ω∈nearLattice (5/K)}≤17/K ∧
    P.real {ω | (K:ℝ)< |B t ω|}≤1/(K:ℝ)^2 ∧
    P.real {ω | ∃ s : ℝ≥0,t-g≤s ∧ s≤t+g ∧ 1/((K:ℝ)*L)< |B s ω-B t ω|}
      ≤ 8*(g:ℝ)*((K:ℝ)*L)^2 := by
  dsimp only
  have hK : 0<(K:ℝ) := pK
  have hL : 0<(L:ℝ) := pL
  have ht : 0<(t:ℝ) := pt
  let c := (L:ℝ)/Real.sqrt t
  let v : ℝ≥0 := (NNReal.mk (c^2) (sq_nonneg c))*t
  have law : HasLaw (fun ω => c*B t ω) (gaussianReal 0 v) P := by
    simpa [v] using gaussianReal_const_mul (hB.toIsPreBrownianReal.hasLaw_eval t) c
  have var : (v:ℝ)=(L:ℝ)^2 := by change ((L:ℝ)/Real.sqrt t)^2*(t:ℝ)=_;rw [div_pow,Real.sq_sqrt ht.le];field_simp
  refine ⟨?_,?_,?_⟩
  · have eq := law.measureReal_eq (p:=fun x => x∈nearLattice (5/K)) (nearLattice_measurable _)
    exact eq.trans_le (near_at_scale pN size (by rw [var];gcongr))
  · let S := {ω | ∃ s≤t,(K:ℝ)^2<B s ω^2}
    have inc : {ω | (K:ℝ)< |B t ω|}⊆S := by
      intro ω h;refine ⟨t,le_rfl,?_⟩
      change (K:ℝ) < |B t ω| at h
      simpa only [sq_abs] using pow_lt_pow_left₀ h hK.le (by decide : 2≠0)
    have H := brownian_maximal hB (fun z => (hM z).stronglyMeasurable) t (K^2)
    have b := (measureReal_mono inc).trans (real_tail S (sq_pos_of_pos pK) H)
    exact b.trans (div_le_div_of_nonneg_right t1 (sq_nonneg (K:ℝ)))
  · let a : ℝ≥0 := 1/(K*L)
    have pa : 0<a := by dsimp [a];positivity
    have H := node_oscillation hB (fun z => (hM z).stronglyMeasurable) t g a gt
    have b := real_tail _ (show 0<a^2/4 by positivity) H
    convert! b using 1
    dsimp [a];push_cast;field_simp;ring

end HallBrownian
