import ReciprocalWeights
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped ComplexConjugate ENNReal
namespace PolydiscKernel
open PolydiscMoments
set_option maxHeartbeats 600000

instance {n:ℕ} : IsFiniteMeasure (surface n) := by unfold surface;infer_instance

theorem face_support {n:ℕ} (h i:Fin n) :
    ∀ᵐ z : Fin n→ℂ ∂face h, if i=h then ‖z i‖=1 else ‖z i‖<1 := by
  by_cases eq:i=h
  · subst i
    simp only [if_true]
    have c : ∀ᵐ w : ℂ ∂circle, ‖w‖=1 := by
      unfold circle
      rw [ae_map_iff (by fun_prop) (isClosed_eq continuous_norm continuous_const).measurableSet]
      exact Eventually.of_forall fun _=>Complex.norm_exp_ofReal_mul_I _
    have g : ∀ᵐ w : ℂ ∂axis h h, ‖w‖=1 := by simpa only [axis,if_true] using c
    simpa only [face,Function.eval] using (Measure.quasiMeasurePreserving_eval (axis h) h).ae g
  · simp only [eq,if_false]
    have d : ∀ᵐ w : ℂ ∂disk, ‖w‖<1 := by
      simpa [disk,mem_ball_zero_iff] using ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:ℂ)) (ε:=1))
    have g : ∀ᵐ w : ℂ ∂axis h i, ‖w‖<1 := by simpa only [axis,if_neg eq] using d
    simpa only [face,Function.eval] using (Measure.quasiMeasurePreserving_eval (axis h) i).ae g

theorem surface_support (n:ℕ) : ∀ᵐ z : Fin n→ℂ ∂surface n, ∀ i,‖z i‖≤1 := by
  rw [surface,ae_finsetSum_measure_iff]
  intro h _
  apply eventually_all.mpr
  intro i
  filter_upwards [face_support h i] with z hz
  by_cases e:i=h
  · exact le_of_eq (by simpa [e] using hz)
  · exact le_of_lt (by simpa [e] using hz)

def coefficient {n:ℕ} (j:Fin n→ℕ) : ℝ :=
  (∏ i,((j i:ℝ)+1))/(2*Real.pi^n*(∑ i,((j i:ℝ)+1)))
def majorant {n:ℕ} (z:Fin n→ℂ) (j:Fin n→ℕ) : ℝ :=
  (1/(2*Real.pi^n))*∏ i,(((j i:ℝ)+1)*‖z i‖^(j i))

def term {n:ℕ} (z:Fin n→ℂ) (j:Fin n→ℕ) (v:Fin n→ℂ) : ℂ :=
  (coefficient j:ℂ)*monomial j z*conj (monomial j v)
def kernel {n:ℕ} (z v:Fin n→ℂ) : ℂ := ∑' j,term z j v

theorem poly_bound {n:ℕ} {v:Fin n→ℂ} (hv:∀ i,‖v i‖≤1) (j:Fin n→ℕ) : ‖monomial j v‖≤1 := by
  unfold monomial
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun i _=>norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hv i)

theorem bound_term {n:ℕ} (hn:0<n) (z:Fin n→ℂ) (j:Fin n→ℕ) {v:Fin n→ℂ} (hv:∀ i,‖v i‖≤1) :
    ‖term z j v‖ ≤ majorant z j := by
  obtain ⟨i⟩:Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have denom : 1 ≤ ∑ k,((j k:ℝ)+1) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg (j i) (α:=ℝ))).trans (Finset.single_le_sum (f:=fun k:Fin n=>(j k:ℝ)+1) (fun k _=>by positivity) (Finset.mem_univ i))
  have coef : 0≤coefficient j := by unfold coefficient;positivity
  have bound : coefficient j ≤ (∏ k,((j k:ℝ)+1))/(2*Real.pi^n) := by
    unfold coefficient
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact le_mul_of_one_le_right (by positivity) denom
  unfold term
  rw [norm_mul,norm_mul,norm_conj,Complex.norm_real,Real.norm_of_nonneg coef]
  calc
    _ ≤ coefficient j * ‖monomial j z‖ := mul_le_of_le_one_right (by positivity) (poly_bound hv j)
    _ ≤ _ := by
      unfold majorant monomial
      rw [norm_prod,Finset.prod_mul_distrib]
      simp_rw [norm_pow]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)
        _ = _ := by ring

theorem summable_majorant {n:ℕ} {z:Fin n→ℂ} (hz:∀ i,‖z i‖<1) : Summable (majorant z) := by
  suffices prod : ∀ {n:ℕ} {z:Fin n→ℂ}, (∀ i,‖z i‖<1) →
      Summable (fun j:Fin n→ℕ=>∏ i,(((j i:ℝ)+1)*‖z i‖^(j i))) from (prod hz).mul_left _
  intro n
  induction n with
  | zero => intro z _; exact (hasSum_fintype _).summable
  | succ n ih =>
    intro z h
    apply (Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)).summable_iff.mp
    have first : Summable (fun k:ℕ=>((k:ℝ)+1)*‖z 0‖^k) := by
      simpa using (hasSum_choose_mul_geometric_of_norm_lt_one 1 (show ‖‖z 0‖‖<1 by simpa using h 0)).summable
    have rest := ih (z:=fun i=>z i.succ) (fun i=>h i.succ)
    simpa [Function.comp_def,Fin.prod_univ_succ] using summable_mul_of_summable_norm first.norm rest.norm

end PolydiscKernel
