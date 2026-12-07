import GaussianPhase
import BrownianHistory
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
namespace HallBrownian

/-- Uniform bounds on every translated Gaussian fiber yield a bound
on the joint mass of the new sign with any event in the revealed history. -/
theorem gaussian_history_bias {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ≥0} (hv : 0<v)
    {H : Ω → V} (hH : Measurable H) {D : Ω → ℝ} (hD : HasLaw D (gaussianReal 0 v) P)
    (ind : IndepFun H D P) {shift : V → ℝ} (hshift : Measurable shift)
    {A : Set V} (hA : MeasurableSet A) :
    |P.real {ω | H ω∈A ∧ shift (H ω)+D ω∈evenPhase} - P.real (H ⁻¹' A)/2| ≤
        (Real.sqrt (2*π*v))⁻¹/2 * P.real (H ⁻¹' A) := by
  classical
  let μ := P.map H
  let ν := gaussianReal 0 v
  let S : Set (V × ℝ) := {p | p.1∈A ∧ shift p.1+p.2∈evenPhase}
  have hS : MeasurableSet S :=
    (hA.preimage measurable_fst).inter (evenPhase_measurable.preimage ((hshift.comp measurable_fst).add measurable_snd))
  let f := S.indicator (1 : V × ℝ → ℝ)
  have hf : Integrable f (μ.prod ν) := (integrable_const 1).indicator hS
  let C := (Real.sqrt (2*π*v))⁻¹/2
  let q (x : V) := (gaussianReal (shift x) v).real evenPhase
  have law := (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hH.aemeasurable) hD).1 ind
  have e : P.real {ω | H ω∈A ∧ shift (H ω)+D ω∈evenPhase} = ∫ x, ∫ y, f (x,y) ∂ν ∂μ := by
    have m := law.measureReal_eq (p:=fun p => p∈S) hS
    change P.real _=(μ.prod ν).real S at m
    calc
      _ = (μ.prod ν).real S := m
      _ = _ := by rw [←integral_indicator_one hS];exact integral_prod f hf
  have fiber (x : V) : (∫ y, f (x,y) ∂ν)=A.indicator q x := by
    by_cases hx : x∈A
    · rw [indicator_of_mem hx]
      let T := (fun y : ℝ => shift x+y) ⁻¹' evenPhase
      have hT : MeasurableSet T := evenPhase_measurable.preimage (by fun_prop)
      have eq : (fun y => f (x,y))=T.indicator (1 : ℝ → ℝ) := by
        funext y; simp [f,S,T,hx,indicator]
      rw [eq,integral_indicator_one hT]
      dsimp [q]
      rw [←zero_add (shift x),←gaussianReal_map_const_add (μ:=0) (v:=v) (shift x),
        map_measureReal_apply (by fun_prop) evenPhase_measurable]
    · simp [f,S,hx,indicator]
  have gram : ∫ x, A.indicator q x ∂μ = ∫ x, ∫ y, f (x,y) ∂ν ∂μ := by simp_rw [fiber]
  have hmass : μ.real A=P.real (H ⁻¹' A) := map_measureReal_apply hH hA
  have hi : Integrable (A.indicator q) μ := by
    have eq : (fun x => ∫ y,f (x,y) ∂ν)=A.indicator q := funext fiber
    rw [←eq];exact hf.integral_prod_left
  have bounds (x) : |q x-1/2|≤C := gaussian_parity hv
  have le (x) : A.indicator q x≤A.indicator (fun _ => 1/2+C) x := by
    by_cases hx : x∈A <;> simp [hx];linarith [(abs_le.mp (bounds x)).2]
  have ge (x) : A.indicator (fun _ => 1/2-C) x≤A.indicator q x := by
    by_cases hx : x∈A <;> simp [hx];linarith [(abs_le.mp (bounds x)).1]
  have ub := integral_mono hi ((integrable_const (1/2+C)).indicator hA) le
  have lb := integral_mono ((integrable_const (1/2-C)).indicator hA) hi ge
  rw [integral_indicator_const _ hA,smul_eq_mul] at ub lb
  rw [e,←gram,←hmass]
  apply abs_le.mpr;constructor <;> dsimp only [C] at * <;> linarith

/-- The conditional bias bound for an actual Brownian coordinate read at t.
The history may include arbitrary times in other coordinates. An observation
at time s in the current coordinate supplies the center of the conditional law. -/
theorem brownian_history_bias {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hI : iIndepFun (fun i ω t => B i t ω) P)
    (hM : ∀ i t, Measurable (B i t)) (i : Fin d) (j : J → Fin d) (u : J → ℝ≥0)
    (k : J) {s t : ℝ≥0} (hst : s<t) (hi : j k=i) (hk : u k=s)
    (earlier : ∀ l, j l=i → u l≤s) (c : ℝ) (hc : c≠0)
    {A : Set (J → ℝ)} (hA : MeasurableSet A) :
    let H := fun ω l => B (j l) (u l) ω
    let v := NNReal.mk (c^2) (sq_nonneg _) * nndist (t:ℝ) (s:ℝ)
    |P.real {ω | H ω∈A ∧ c*B i t ω∈evenPhase} - P.real (H ⁻¹' A)/2| ≤
       (Real.sqrt (2*π*v))⁻¹/2 * P.real (H ⁻¹' A) := by
  let H := fun (ω : Ω) l => B (j l) (u l) ω
  have ind := indep_revealed_history hB hI i j u hst.le earlier
  let D := fun ω => c*(B i t ω-B i s ω)
  let v := NNReal.mk (c^2) (sq_nonneg _) * nndist (t:ℝ) (s:ℝ)
  have hd : HasLaw D (gaussianReal 0 v) P := by
    simpa [D,v] using gaussianReal_const_mul ((hB i).toIsPreBrownianReal.hasLaw_sub t s) c
  have hv : 0<v := mul_pos (by exact_mod_cast sq_pos_of_ne_zero hc)
    (pos_iff_ne_zero.mpr (nndist_eq_zero.not.mpr (by exact_mod_cast hst.ne')))
  have hmH : Measurable H := measurable_pi_lambda (fun l => hM _ _)
  have hid : IndepFun H D P := ind.symm.comp measurable_id (ψ := fun z : ℝ => c*z) (by fun_prop)
  let shift := fun b : J → ℝ => c*b k
  have hb := gaussian_history_bias hv hmH hd hid (shift:=shift) (by fun_prop) hA
  have eq (ω : Ω) : shift (H ω)+D ω=c*B i t ω := by dsimp [shift,H,D];rw [hi,hk];ring
  simpa only [eq] using hb

end HallBrownian
