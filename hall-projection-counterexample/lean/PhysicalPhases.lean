import NodeTimes
import TreePhases
import VisitsLocal
noncomputable section
open HallGrid HallBrownian MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace HallTree
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

def level (n : ℕ) (w : Node n) : Fin (dimension n) :=
  ⟨(digits n w).length-1,by
    obtain ⟨p,b⟩ := digits_length n w
    have := dimension_ge_depth n
    omega⟩
def clock (n : ℕ) (w : Node n) : ℝ≥0 := ⟨wordTime n w,by linarith [(word_time_bounds n w).1]⟩
def fresh (n : ℕ) (w : Node n) : ℝ≥0 := ⟨timeGap n (level n w).val,(time_gap_pos _ _).le⟩
def amplitude (n : ℕ) (w : Node n) := (frequency n (level n w).val:ℝ)/Real.sqrt (clock n w)

theorem exact_frequency (n i : ℕ) :
    (frequency n i:ℝ)^2*timeGap n i=(scaleK n:ℝ)^2 := exact_frequency_grid n i

theorem gap_initial (n i : ℕ) : timeGap n i≤1/16 := by
  induction i with
  | zero => simp [timeGap]
  | succ i ih => linarith [gap_shrinks n i,time_gap_pos n i]

/-- All relative locations, node times, coordinate indices, frequencies and
fresh increments are the ones prescribed by the actual Hall grid. -/
theorem physical_tree_phases {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0<n)
    {B : Fin (dimension n) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) P) (hI : iIndepFun (fun j ω t => B j t ω) P)
    (hM : ∀ j t, Measurable (B j t)) :
    P.real {ω | ∃ v : Fin n → Bool,follows n
      (fun w => parityBit (amplitude n w*B (level n w) (clock n w) ω)) v}
      ≤ HallCaps.treeSurvival n+(size n:ℝ)*(1/(scaleK n:ℝ)) := by
  have hk : (0:ℝ)<scaleK n := by exact_mod_cast scaleK_pos n
  apply tree_phases hn hB hI hM (level n) (clock n) (fresh n) (amplitude n) hk
  · intro w;exact_mod_cast time_gap_pos n (level n w).val
  · intro w;change timeGap n _≤wordTime n _
    linarith [(word_time_bounds n w).1,gap_initial n (level n w).val]
  · intro v w ne same
    have e := congrArg Fin.val same
    change (digits n v).length-1=(digits n w).length-1 at e
    have eq : (digits n v).length=(digits n w).length := by
      have := (digits_length n v).1;have := (digits_length n w).1;omega
    change timeGap n _≤(nndist (wordTime n v) (wordTime n w):ℝ)
    rw [coe_nndist,Real.dist_eq]
    exact word_gap n ne eq
  · intro w
    have wp : 0<wordTime n w := by linarith [(word_time_bounds n w).1]
    have w1 : wordTime n w≤1 := by linarith [(word_time_bounds n w).2]
    change (scaleK n:ℝ)^2≤((frequency n _:ℝ)/Real.sqrt (wordTime n w))^2*timeGap n _
    rw [div_pow,Real.sq_sqrt wp.le,div_mul_eq_mul_div,(le_div_iff₀ wp),exact_frequency]
    simpa using mul_le_mul_of_nonneg_left w1 (sq_nonneg (scaleK n:ℝ))

end HallTree
