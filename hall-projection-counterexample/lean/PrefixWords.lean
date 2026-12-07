import NodeTimes
import VisitsLocal
noncomputable section
open HallGrid
namespace HallTree
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

/-- The nodePrefix ending at the i-th edge of a concrete path. -/
def nodePrefix : (n : ℕ) → (Fin n → Bool) → Fin n → Node n
  | 0,_,i => i.elim0
  | n+1,v,i => Fin.cases (motive:=fun _ => Node (n+1)) (v 0,none)
      (fun j => (v 0,some (nodePrefix n (Fin.tail v) j))) i

omit [HallGrid.ExtraDimensions] in
theorem follows_prefix (n) (f : Node n → Bool) (v : Fin n → Bool) :
    follows n f v ↔ ∀ i,f (nodePrefix n v i)=v i := by
  induction n with
  | zero => constructor <;> intro h
            · intro i;exact i.elim0
            · trivial
  | succ n ih =>
    change (f (v 0,none)=v 0 ∧ follows n (fun w => f (v 0,some w)) (Fin.tail v)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨first,rest⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact first
      · exact rest j
    · intro H
      exact ⟨H 0,fun j => H j.succ⟩

omit [HallGrid.ExtraDimensions] in
theorem prefix_digits (n) (v : Fin n → Bool) (i : Fin n) :
    digits n (nodePrefix n v i)=List.ofFn (fun j : Fin (i.val+1) => v ⟨j.val,by omega⟩) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change [v 0]=List.ofFn _;simp [List.ofFn_succ]
    · change v 0::digits n (nodePrefix n (Fin.tail v) j)=List.ofFn _
      rw [List.ofFn_succ,ih];rfl

def gridPath (n : ℕ) (k : Fin (dimension n) → ℤ) (i : Fin n) : Bool :=
  decide (letter n i.val k=1)

private theorem sign_letter (n i : ℕ) (k : Fin (dimension n) → ℤ) :
    sign (decide (letter n i k=1))=letter n i k := by
  unfold letter
  split
  next hi =>
    let x := (frequency n i:ℝ)*Real.sqrt (dimension n)*NormedSpace.normalize (lattice k) (⟨i,hi⟩ : Fin (dimension n))
    change sign (decide ((if Even ⌊x⌋ then (1:ℝ) else -1)=1))=(if Even ⌊x⌋ then 1 else -1)
    by_cases e : Even ⌊x⌋ <;> norm_num [sign,e]
  · norm_num [sign]

theorem physical_prefix_time (n : ℕ) (k : Fin (dimension n) → ℤ) (i : Fin n) :
    wordTime n (nodePrefix n (gridPath n k) i)=nodeTime n (i.val+1) k := by
  rw [wordTime,prefix_digits,List.length_ofFn]
  unfold signedTime nodeTime
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have first : j < i.val+1 := Finset.mem_range.mp hj
  rw [bitAt,List.getElem?_eq_getElem (by simpa using first),List.getElem_ofFn]
  simp only [Option.getD_some,gridPath,sign_letter]

end HallTree
