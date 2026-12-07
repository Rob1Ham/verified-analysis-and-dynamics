import VisitsLocal

noncomputable section
open Set NormedSpace
namespace HallGrid
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

private def rankCode (b : ℕ) {d : ℕ} (x : Fin d → ℕ) : ℕ :=
  ∑ i, x i * b^(d-1-i.val)

omit [HallGrid.ExtraDimensions] in
private theorem rank_succ (b d : ℕ) (x : Fin (d+1) → ℕ) :
    rankCode b x = rankCode b (fun i : Fin d => x i.castSucc)*b+x (Fin.last d) := by
  unfold rankCode
  rw [Fin.sum_univ_castSucc, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_castSucc, show d+1-1-(i:ℕ)=(d-1-i)+1 by omega,pow_succ,mul_assoc]
  · simp

omit [HallGrid.ExtraDimensions] in
private theorem rankCode_inj {b d : ℕ} (hb : 0<b) (x y : Fin d → ℕ)
    (hx : ∀ i,x i<b) (hy : ∀ i,y i<b) (eqn : rankCode b x=rankCode b y) : x=y := by
  induction d with
  | zero => ext i; exact i.elim0
  | succ d ih =>
    rw [rank_succ,rank_succ] at eqn
    have last := congrArg (fun j => j%b) eqn
    simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (hx _),Nat.mod_eq_of_lt (hy _)] at last
    have pref : rankCode b (fun i : Fin d => x i.castSucc)=rankCode b (fun i : Fin d => y i.castSucc) := by
      apply Nat.eq_of_mul_eq_mul_right hb
      omega
    have h := ih (fun i => x i.castSucc) (fun i => y i.castSucc) (fun i => hx _) (fun i => hy _) pref
    funext i
    exact Fin.lastCases last (fun j => congrFun h j) i

theorem gridRank_injOn (n : ℕ) : InjOn (gridRank n) {k | isIndex (mesh n) k} := by
  intro x hx y hy h
  let b := 2*mesh n+1
  let digit := fun (k : Fin (dimension n) → ℤ) (i : Fin (dimension n)) => (k i+(mesh n : ℤ)).toNat
  have small (k) (hk : isIndex (mesh n) k) (i) : digit k i<b := by
    have := (hk.2 i).2; dsimp [b,digit]; omega
  have hd : rankCode b (digit x)=rankCode b (digit y) := by
    simpa only [gridRank,rankCode,digit,b] using h
  have e := rankCode_inj (b:=b) (by dsimp [b];omega) _ _ (small x hx) (small y hy) hd
  funext i
  have e' := congrFun e i
  have := (hx.2 i).1; have := (hy.2 i).1
  dsimp [digit] at e'; omega

private theorem letter_choice (n i : ℕ) (k : Fin (dimension n) → ℤ) :
    letter n i k=1 ∨ letter n i k= -1 := by
  unfold letter;split
  · change (if Even _ then (1:ℝ) else -1)=1 ∨ (if Even _ then (1:ℝ) else -1) = -1
    split <;> simp_all
  · exact Or.inl rfl

private theorem node_next (n j : ℕ) (k : Fin (dimension n) → ℤ) :
    nodeTime n (j+1) k=nodeTime n j k+letter n j k*timeGap n j/2 := by
  simp only [nodeTime,Finset.sum_range_succ]; ring

private theorem positive_gap (n j : ℕ) : 0<timeGap n j := timeGap_pos_grid n j

private theorem shrinking_gap (n j : ℕ) (k : Fin (dimension n) → ℤ) :
    timeGap n (j+1)≤timeGap n j/2 := by
  have h := node_tail (n:=n) (Nat.le_succ j) k
  rw [node_next,add_sub_cancel_left] at h
  rcases letter_choice n j k with hp|hp <;>
    rw [hp] at h <;> simp [abs_div,abs_mul,abs_of_pos (positive_gap n j)] at h <;> linarith

/-- At depth j+1, different labels give times separated by at least h_j. -/
theorem node_separation (n j : ℕ) (x y : Fin (dimension n) → ℤ) :
    ((∀ i<j+1, letter n i x=letter n i y) ∧ nodeTime n (j+1) x=nodeTime n (j+1) y) ∨
      timeGap n j ≤ |nodeTime n (j+1) x-nodeTime n (j+1) y| := by
  have split_last (j : ℕ) (ha : ∀ i<j,letter n i x=letter n i y)
      (ht : nodeTime n j x=nodeTime n j y) :
      ((∀ i<j+1,letter n i x=letter n i y) ∧ nodeTime n (j+1) x=nodeTime n (j+1) y) ∨
        timeGap n j ≤ |nodeTime n (j+1) x-nodeTime n (j+1) y| := by
    rw [node_next,node_next,ht]
    by_cases he : letter n j x=letter n j y
    · refine Or.inl ⟨?_,by rw [he]⟩
      intro i hi; rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with h|rfl
      · exact ha i h
      · exact he
    · right
      rcases letter_choice n j x with e|e <;> rcases letter_choice n j y with f|f <;>
        rw [e,f] at he ⊢ <;> first | contradiction | (rw [le_abs]; first | (left;linarith) | (right;linarith))
  induction j with
  | zero => exact split_last 0 (by simp) (by simp [nodeTime])
  | succ j ih =>
    rcases ih with ⟨ha,ht⟩|hg
    · exact split_last (j+1) ha ht
    · right
      rw [node_next n (j+1) x,node_next n (j+1) y]
      have hsh := shrinking_gap n j x
      have hpos := positive_gap n (j+1)
      rcases le_abs.mp hg with h|h <;>
        rcases letter_choice n (j+1) x with e|e <;> rcases letter_choice n (j+1) y with f|f <;>
        rw [e,f,le_abs] <;> first | (left;linarith) | (right;linarith)

/-- Each physical sphere contains only one of the caps, even when
two distinct integer indices normalize to the same direction. -/
theorem shellRadius_injOn (n : ℕ) : InjOn (shellRadius n) {k | isIndex (mesh n) k} := by
  intro x hx y hy heq
  have ht : nodeTime n n x=nodeTime n n y := by
    cases n with
    | zero => simp [nodeTime]
    | succ j =>
      rcases node_separation (j+1) j x y with ⟨_,h⟩|h
      · exact h
      · have ha := shell_sq_offset hx
        have hb := shell_sq_offset hy
        have hg := shrinking_gap (j+1) j x
        have hp := positive_gap (j+1) j
        rw [heq] at ha
        rcases le_abs.mp h with h|h <;> exfalso <;> linarith
  apply gridRank_injOn n hx hy
  let base : ℝ := ((2*mesh n+1)^dimension n : ℕ)+1
  have hbase : 0<base := by dsimp [base]; positivity
  have hg := positive_gap n n
  let offset := fun k => timeGap n n/4*((gridRank n k:ℝ)+1)/base
  have hoff (k : Fin (dimension n) → ℤ) : 0<offset k := by dsimp [offset];positivity
  have sq (k : Fin (dimension n) → ℤ) : (shellRadius n k)^2=nodeTime n n k+offset k := by
    change (Real.sqrt (nodeTime n n k+offset k))^2=_
    have hn := (node_bounds (j:=n) k).1
    exact Real.sq_sqrt (by linarith [hoff k])
  have h := congrArg (fun r : ℝ => r^2) heq
  change shellRadius n x ^ 2=shellRadius n y ^ 2 at h
  rw [sq,sq,ht] at h
  have ho : offset x=offset y := by linarith
  dsimp only [offset] at ho
  have hi := (div_left_inj₀ hbase.ne').mp ho
  have hi' := mul_left_cancel₀ (by positivity : timeGap n n/4≠0) hi
  exact_mod_cast add_right_cancel hi'

end HallGrid
