import PerronSequence
import Mathlib.Topology.Order.MonotoneConvergence
noncomputable section
open Set Filter
open scoped Topology
namespace HallPerron

theorem increasing_family {X I : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (i₀ : I) (f : I → X → ℝ) (cont : ∀ i,Continuous (f i))
    (upper : ∀ x,BddAbove (range (fun i => f i x)))
    (maximum : ∀ i j,∃ k,∀x,f k x=max (f i x) (f j x)) :
    ∃ w : ℕ → I,(∀ x,Monotone (fun n => f (w n) x)) ∧
      ∀ x,Tendsto (fun n => f (w n) x) atTop (𝓝 (⨆ i,f i x)) := by
  classical
  letI : Nonempty I := ⟨i₀⟩
  obtain ⟨a,cofinal⟩ := countable_cofinal i₀ f cont
  choose pair hp using maximum
  let w : ℕ → I := Nat.rec (a 0) (fun n i => pair i (a (n+1)))
  have step (n x) : f (w (n+1)) x=max (f (w n) x) (f (a (n+1)) x) := hp .. 
  have inc x : Monotone (fun n => f (w n) x) := monotone_nat_of_le_succ
    (fun n => by change f (w n) x≤f (w (n+1)) x;rw [step];exact le_max_left ..)
  have dominates (n x) : f (a n) x≤f (w n) x := by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [step];exact le_max_right .. 
  refine ⟨w,inc,?_⟩
  intro x
  have bound : BddAbove (range (fun n => f (w n) x)) :=
    (upper x).mono (by rintro _ ⟨n,rfl⟩;exact mem_range_self (w n))
  have eq : (⨆ n,f (w n) x)=(⨆ i,f i x) := by
    apply le_antisymm (ciSup_le (fun n => le_ciSup (upper x) (w n)))
    apply ciSup_le
    intro i
    by_contra! big
    obtain ⟨n,high⟩ := cofinal x i _ big
    exact not_lt_of_ge ((dominates n x).trans (le_ciSup bound n)) high
  rw [←eq]
  exact tendsto_atTop_ciSup (inc x) bound

end HallPerron
