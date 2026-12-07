import Results
import ObservedSigns
noncomputable section
open HallCaps HallSigns
namespace HallTree

/-- Nonroot words of length at most n. A word begins with one of the
two incoming edge labels; none terminates the word at that first edge. -/
def Node : ℕ → Type
  | 0 => Empty
  | n+1 => Bool × Option (Node n)

instance nodeFintype : (n : ℕ) → Fintype (Node n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n+1 => by
    letI := nodeFintype n
    exact inferInstanceAs (Fintype (Bool × Option (Node n)))

def size : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*(1+size n)

theorem size_formula (n : ℕ) : size n+2=2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [size,pow_succ,←ih];omega

theorem card_nodes (n : ℕ) : Fintype.card (Node n)=size n := by
  induction n with
  | zero => exact Fintype.card_empty
  | succ n ih =>
    change Fintype.card (Bool × Option (Node n))=_
    simp [size,ih,Nat.add_comm]

def encode : (n : ℕ) → (Node n → Bool) → TreeAssignment n
  | 0,_ => ()
  | n+1,f => ((f (false,none),encode n (fun t => f (false,some t))),
              (f (true,none),encode n (fun t => f (true,some t))))

def decode : (n : ℕ) → TreeAssignment n → Node n → Bool
  | 0,_,t => nomatch t
  | n+1,(l,r),(false,none) => l.1
  | n+1,(l,r),(true,none) => r.1
  | n+1,(l,r),(false,some t) => decode n l.2 t
  | n+1,(l,r),(true,some t) => decode n r.2 t

theorem decode_encode (n : ℕ) (f : Node n → Bool) : decode n (encode n f)=f := by
  induction n with
  | zero => funext t;exact t.elim
  | succ n ih =>
    funext t
    rcases t with ⟨(_|_),(_|t)⟩ <;> first | rfl | exact congrFun (ih _) t

theorem encode_decode (n : ℕ) (a : TreeAssignment n) : encode n (decode n a)=a := by
  induction n with
  | zero => cases a;rfl
  | succ n ih =>
    rcases a with ⟨⟨u,l⟩,⟨v,r⟩⟩
    change ((u,encode n (decode n l)),(v,encode n (decode n r)))=_
    rw [ih,ih]

def assign (n : ℕ) : (Node n → Bool) ≃ TreeAssignment n :=
  ⟨encode n,decode n,decode_encode n,encode_decode n⟩

/-- For any enumeration e of the actual nonroot words, rewrite the
recursive uniform-tree count as a count of ordinary Boolean histories. -/
theorem ordered_accessible_fraction (n N : ℕ) (e : Fin N ≃ Node n) :
    let A := (e.arrowCongr (Equiv.refl Bool)).trans (assign n)
    ((accessibleAssignments n).map A.symm.toEmbedding).card/(2:ℝ)^N=treeSurvival n := by
  let A := (e.arrowCongr (Equiv.refl Bool)).trans (assign n)
  change (((accessibleAssignments n).map A.symm.toEmbedding).card:ℝ)/_=_
  rw [Finset.card_map]
  have h := Fintype.card_congr A
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  rw [←accessible_fraction,←h,Nat.cast_pow,Nat.cast_ofNat]

/-- A path selects left or right successively. A reflected first word
is accounted for explicitly by its incoming Boolean label. -/
def follows : (n : ℕ) → (Node n → Bool) → (Fin n → Bool) → Prop
  | 0,_,_ => True
  | n+1,f,v => f (v 0,none)=v 0 ∧ follows n (fun t => f (v 0,some t)) (Fin.tail v)

theorem accessible_iff (n : ℕ) (f : Node n → Bool) :
    encode n f∈accessibleAssignments n ↔ ∃ v : Fin n → Bool, follows n f v := by
  induction n with
  | zero =>
    constructor
    · intro _;exact ⟨fun j => j.elim0,True.intro⟩
    · intro _;exact Finset.mem_univ _
  | succ n ih =>
    change ( (f (false,none),encode n fun t => f (false,some t)),(f (true,none),encode n fun t => f (true,some t)) )∈accessibleAssignments (n+1) ↔ _
    rw [accessible_succ_iff (n:=n) (f (false,none),encode n fun t => f (false,some t)) (f (true,none),encode n fun t => f (true,some t))]
    simp only [ih]
    constructor
    · rintro (⟨h,v,hv⟩|⟨h,v,hv⟩)
      · exact ⟨Fin.cons false v,by simpa [follows] using And.intro h hv⟩
      · exact ⟨Fin.cons true v,by simpa [follows] using And.intro h hv⟩
    · rintro ⟨v,h,hv⟩
      cases e : v 0
      · left;exact ⟨by simpa [e] using h,Fin.tail v,by simpa [e] using hv⟩
      · right;exact ⟨by simpa [e] using h,Fin.tail v,by simpa [e] using hv⟩

end HallTree
