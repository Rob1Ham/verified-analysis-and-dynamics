import TreeWords
import GridProjection
noncomputable section
open Finset Real HallGrid
namespace HallTree
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

omit [HallGrid.ExtraDimensions] in
def digits : (n : ℕ) → Node n → List Bool
  | 0,w => nomatch w
  | _+1,(b,none) => [b]
  | n+1,(b,some w) => b::digits n w

omit [HallGrid.ExtraDimensions] in
theorem digits_length (n : ℕ) (w : Node n) : 0<(digits n w).length ∧ (digits n w).length≤n := by
  induction n with
  | zero => exact w.elim
  | succ n ih =>
    rcases w with ⟨b,(_|w)⟩
    · simp [digits]
    · obtain ⟨lo,hi⟩ := ih w
      simp [digits,hi]

omit [HallGrid.ExtraDimensions] in
theorem digits_injective (n : ℕ) : Function.Injective (digits n) := by
  induction n with
  | zero => intro w;exact w.elim
  | succ n ih =>
    rintro ⟨b,(_|v)⟩ ⟨c,(_|w)⟩ he
    · simp [digits] at he;exact Prod.ext he rfl
    · simp [digits] at he;have := (digits_length n w).1;rw [he.2] at this;simp at this
    · simp [digits] at he;have := (digits_length n v).1;rw [he.2] at this;simp at this
    · simp [digits] at he;rw [he.1,ih he.2]

omit [HallGrid.ExtraDimensions] in
def sign (b : Bool) : ℝ := if b then 1 else -1
omit [HallGrid.ExtraDimensions] in
def bitAt (l : List Bool) (i : ℕ) : ℝ := sign (l[i]?.getD false)
def signedTime (n j : ℕ) (a : ℕ → ℝ) : ℝ := 3/8+∑ i∈range j,a i*timeGap n i/2

theorem time_next (n j) (a) : signedTime n (j+1) a =signedTime n j a+a j*timeGap n j/2 := by
  simp [signedTime,sum_range_succ];ring

theorem time_gap_pos (n i : ℕ) : 0<timeGap n i := timeGap_pos_grid n i

theorem gap_shrinks (n i : ℕ) : timeGap n (i+1) ≤ timeGap n i/2 := timeGap_step_le_half n i

theorem signed_separation (n j : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i,a i=1 ∨ a i= -1) (hb : ∀ i,b i=1 ∨ b i= -1) :
    ((∀ i < j+1,a i=b i) ∧ signedTime n (j+1) a=signedTime n (j+1) b) ∨
    timeGap n j ≤ |signedTime n (j+1) a-signedTime n (j+1) b| := by
  have split_last (i : ℕ) (prev : ∀ k < i,a k=b k) (ht : signedTime n i a=signedTime n i b) :
      ((∀ k < i+1,a k=b k) ∧ signedTime n (i+1) a=signedTime n (i+1) b) ∨
      timeGap n i ≤ |signedTime n (i+1) a-signedTime n (i+1) b| := by
    rw [time_next,time_next,ht]
    by_cases eq : a i=b i
    · refine Or.inl ⟨?_,by rw [eq]⟩
      intro k hk;rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk|rfl
      · exact prev k hk
      · exact eq
    · right
      rcases ha i with h|h <;> rcases hb i with g|g <;>
        rw [h,g] at eq ⊢ <;> first | contradiction | (rw [le_abs];first | left;linarith | right;linarith)
  induction j with
  | zero => exact split_last 0 (by simp) (by simp [signedTime])
  | succ j ih =>
    rcases ih with ⟨prev,ht⟩|sep
    · exact split_last _ prev ht
    · right
      rw [time_next n (j+1) a,time_next n (j+1) b]
      have shrink := gap_shrinks n j
      have pos := time_gap_pos n (j+1)
      rcases le_abs.mp sep with sep|sep <;> rcases ha (j+1) with h|h <;> rcases hb (j+1) with g|g <;>
        rw [h,g,le_abs] <;> first | left;linarith | right;linarith

theorem signed_bounds (n m) (a : ℕ → ℝ) (bits : ∀ i,a i=1 ∨ a i= -1) :
    5/16<signedTime n m a ∧ signedTime n m a<7/16 := by
  have sum (j : ℕ) : |signedTime n j a-3/8|+timeGap n j≤1/16 := by
    induction j with
    | zero => simp [signedTime,timeGap]
    | succ j ih =>
      rw [time_next]
      have tri := abs_add_le (signedTime n j a-3/8) (a j*timeGap n j/2)
      rw [show signedTime n j a+a j*timeGap n j/2-3/8=(signedTime n j a-3/8)+(a j*timeGap n j/2) by ring]
      have gap := gap_shrinks n j
      rcases bits j with h|h <;> simp [h,abs_div,abs_of_pos (time_gap_pos n j)] at tri ⊢ <;> linarith
  have q := sum m;have p := time_gap_pos n m
  constructor <;> linarith [neg_abs_le (signedTime n m a-3/8),le_abs_self (signedTime n m a-3/8)]

def wordTime (n : ℕ) (w : Node n) := signedTime n (digits n w).length (bitAt (digits n w))

theorem word_time_bounds (n) (w : Node n) : 5/16<wordTime n w ∧ wordTime n w<7/16 := by
  apply signed_bounds;intro i;unfold bitAt sign;split <;> simp

theorem word_gap (n : ℕ) {v w : Node n} (ne : v≠w) (same : (digits n v).length=(digits n w).length) :
    timeGap n ((digits n w).length-1)≤|wordTime n v-wordTime n w| := by
  let a := bitAt (digits n v);let b := bitAt (digits n w)
  have bits (l : List Bool) (i : ℕ) : bitAt l i=1 ∨ bitAt l i= -1 := by unfold bitAt sign;split <;> simp
  have pos := (digits_length n w).1
  have len : (digits n w).length-1+1=(digits n w).length := by omega
  rcases signed_separation n ((digits n w).length-1) a b (bits _) (bits _) with ⟨eq,_⟩|gap
  · exfalso
    apply ne ((digits_injective n) ?_)
    apply List.ext_getElem same
    intro i hv hw
    have h := eq i (by omega)
    dsimp [a,b,bitAt] at h
    rw [List.getElem?_eq_getElem hv,List.getElem?_eq_getElem hw] at h
    have injective : Function.Injective sign := by
      rintro (_|_) (_|_) q <;> first | rfl | norm_num [sign] at q
    exact injective h
  · simpa [wordTime,same,len,a,b] using gap

end HallTree
