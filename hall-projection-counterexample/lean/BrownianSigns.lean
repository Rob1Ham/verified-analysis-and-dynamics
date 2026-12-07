import ObservedSigns
import PhaseScales
noncomputable section
open Set MeasureTheory ProbabilityTheory Real HallBrownian HallSigns
open scoped ENNReal NNReal
namespace HallBrownian

theorem obs_eval (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) (l : Fin n) :
    observations X n ω l=X (n-1-l.val) ω := by
  induction n with
  | zero => exact Fin.elim0 l
  | succ n ih =>
    refine Fin.cases (motive:=fun k : Fin (n+1) => observations X (n+1) ω k=X (n+1-1-k.val) ω) ?_ (fun i => ?_) l
    · simp [observations]
    · simp only [observations,Fin.cons_succ,Fin.val_succ,ih]
      exact congrArg (fun a => X a ω) (by omega)

def parityBit (x : ℝ) : Bool := by
  classical
  exact if x∈evenPhase then true else false
private theorem parityBit_measurable : Measurable parityBit := by
  classical
  exact Measurable.ite evenPhase_measurable measurable_const measurable_const

/-- Total variation comparison for a deterministic schedule of floor signs
of actual independent Brownian coordinates. Earlier observations of the
current coordinate must all precede the start of its fresh increment. -/
theorem brownian_fair_history {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hI : iIndepFun (fun i ω t => B i t ω) P)
    (hM : ∀ i t, Measurable (B i t)) (i : ℕ → Fin d) (t s : ℕ → ℝ≥0) (c : ℕ → ℝ)
    (N : ℕ) {K : ℝ} (hK : 0<K)
    (times : ∀ n<N,s n<t n) (prev : ∀ n<N,∀ m<n,i m=i n → t m≤s n)
    (scale : ∀ n<N, K^2≤(c n)^2*(nndist (t n:ℝ) (s n:ℝ):ℝ))
    (E : Finset (History N)) :
    let X := fun n ω => parityBit (c n * B (i n) (t n) ω)
    P.real {ω | observations X N ω∈E}≤E.card/(2:ℝ)^N+N*(1/K) := by
  classical
  let X := fun n ω => parityBit (c n*B (i n) (t n) ω)
  apply observed_comparison X (fun n => parityBit_measurable.comp (measurable_const.mul (hM _ _)))
  intro n hn w
  let old (l : Fin n) := n-1-l.val
  let j : Option (Fin n) → Fin d := Option.elim' (i n) (fun l => i (old l))
  let v : Option (Fin n) → ℝ≥0 := Option.elim' (s n) (fun l => t (old l))
  let H := fun ω k => B (j k) (v k) ω
  let A : Set (Option (Fin n) → ℝ) := {b | ∀ l,parityBit (c (old l)*b (some l))=w l}
  have hA : MeasurableSet A := by
    change MeasurableSet {b : Option (Fin n) → ℝ | ∀ l,parityBit (c (old l)*b (some l))=w l}
    rw [show {b : Option (Fin n) → ℝ | ∀ l,parityBit (c (old l)*b (some l))=w l}=
      ⋂ l,{b : Option (Fin n) → ℝ | parityBit (c (old l)*b (some l))=w l} by ext;simp]
    apply MeasurableSet.iInter;intro l
    exact (measurableSet_singleton (w l)).preimage (parityBit_measurable.comp (measurable_const.mul (measurable_pi_apply _)))
  have eq (ω) : H ω∈A ↔ observations X n ω=w := by
    simp only [A,mem_setOf_eq,funext_iff,obs_eval];rfl
  have hc : c n≠0 := by
    intro h
    have s := scale n hn
    rw [h,zero_pow (by norm_num),zero_mul] at s;nlinarith [sq_pos_of_pos hK]
  have previous : ∀ k,j k=i n → v k≤s n := by
    rintro (_|l) same
    · exact le_rfl
    · exact prev n hn (old l) (by dsimp [old];have:=l.isLt;omega) same
  have hb := brownian_history_bias hB hI hM (i n) j v none (times n hn) rfl rfl previous (c n) hc hA
  let variance := NNReal.mk ((c n)^2) (sq_nonneg _) * nndist (t n:ℝ) (s n:ℝ)
  have hpeak := peak_at_scale (v:=variance) hK (scale n hn)
  change |P.real {ω | H ω∈A ∧ c n*B (i n) (t n) ω∈evenPhase} - P.real (H ⁻¹' A)/2| ≤
    (Real.sqrt (2*π*variance))⁻¹/2 * P.real (H ⁻¹' A) at hb
  have he₁ : H ⁻¹' A={ω | observations X n ω=w} := by ext ω;exact eq ω
  have he₂ : {ω | H ω∈A ∧ c n*B (i n) (t n) ω∈evenPhase}=
    {ω | observations X n ω=w ∧ X n ω=true} := by
    ext ω;simp [eq,X,parityBit]
  rw [he₁,he₂] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  linarith [show 0≤(Real.sqrt (2*π*(variance:ℝ)))⁻¹ by positivity]

end HallBrownian
