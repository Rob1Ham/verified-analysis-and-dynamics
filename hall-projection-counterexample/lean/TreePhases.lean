import BrownianSigns
import TreeWords
import Schedule
noncomputable section
open Set MeasureTheory ProbabilityTheory Real HallBrownian HallSigns HallCaps
open scoped ENNReal NNReal
namespace HallTree

/-- Finite Brownian observations on all nodes of the binary tree.
Time separation concerns only visits to the same coordinate. Each edge
keeps its prescribed sign in the accessible event. -/
theorem tree_phases {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (hn : 0<n) {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) P) (hI : iIndepFun (fun j ω t => B j t ω) P)
    (hM : ∀ j t, Measurable (B j t)) (j : Node n → Fin d) (t g : Node n → ℝ≥0)
    (c : Node n → ℝ) {K : ℝ} (hK : 0<K) (hp : ∀ w,0<g w) (fits : ∀ w,g w≤t w)
    (sep : ∀ x y,x≠y → j x=j y → g y≤nndist (t x:ℝ) (t y:ℝ))
    (amp : ∀ w,K^2≤(c w)^2*(g w:ℝ)) :
    P.real {ω | ∃ v : Fin n → Bool,follows n (fun w => parityBit (c w*B (j w) (t w) ω)) v}
      ≤ treeSurvival n+(size n:ℝ)*(1/K) := by
  classical
  let N := Fintype.card (Node n)
  have NN : 0<N := by
    change 0<Fintype.card (Node n)
    rw [card_nodes]
    cases n with
    | zero => omega
    | succ m => simp [size]
  obtain ⟨e,inc,prev,diff⟩ := fresh_time t g j sep hp fits
  let W (i : ℕ) : Node n := if h:i<N then e ⟨i,h⟩ else e ⟨0,NN⟩
  have we (k : Fin N) : W k.val=e k := by simp [W,k.isLt]
  let τ := fun m => t (W m)
  let s := fun m => t (W m)-g (W m)
  let j' := fun m => j (W m)
  let c' := fun m => c (W m)
  let X := fun m ω => parityBit (c' m * B (j' m) (τ m) ω)
  let f := fun ω w => parityBit (c w*B (j w) (t w) ω)
  let e' : Fin N ≃ Node n := Fin.revPerm.trans e
  let A := (e'.arrowCongr (Equiv.refl Bool)).trans (assign n)
  let good := (accessibleAssignments n).map A.symm.toEmbedding
  have hd (m : ℕ) (hm : m<N) :
      K^2≤(c' m)^2*(nndist (τ m:ℝ) (s m:ℝ):ℝ) := by
    have eq := diff (⟨m,hm⟩ : Fin N)
    have ord : s m≤τ m := tsub_le_self
    have e : (nndist (τ m:ℝ) (s m:ℝ):ℝ)=(g (W m):ℝ) := by
      rw [coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s m:ℝ)≤(τ m:ℝ) from ord))]
      rw [←NNReal.coe_sub ord]
      dsimp only [τ,s]
      rw [show W m=e (⟨m,hm⟩ : Fin N) by exact we (⟨m,hm⟩ : Fin N),eq]
    rw [e];exact amp _
  have H := brownian_fair_history hB hI hM j' τ s c' N hK
    (by intro m hm;simpa [s,τ,W,hm] using inc (⟨m,hm⟩ : Fin N))
    (by intro m hm k hk same;have hk' := hk.trans hm
        exact prev (⟨k,hk'⟩ : Fin N) ⟨m,hm⟩ hk (by simpa [j',W,hk',hm] using same)
          |> (by simpa [s,τ,W,hk',hm] using ·)) hd good
  have rearrange (ω : Ω) : A (observations X N ω)=encode n (f ω) := by
    change encode n ((e'.arrowCongr (Equiv.refl Bool)) (observations X N ω))=_
    apply congrArg (encode n);funext w
    obtain ⟨k,rfl⟩ := e'.surjective w
    change observations X N ω (e'.symm (e' k))=f ω (e' k)
    rw [Equiv.symm_apply_apply,obs_eval]
    have ix : N-1-k.val=(Fin.rev k).val := by simp only [Fin.val_rev];omega
    rw [ix]
    change parityBit (c (W (Fin.rev k).val)*B (j (W (Fin.rev k).val)) (t (W (Fin.rev k).val)) ω)=_
    rw [we];rfl
  have sets : {ω | observations X N ω∈good}={ω | ∃ v : Fin n → Bool,follows n (f ω) v} := by
    ext ω
    change observations X N ω∈(accessibleAssignments n).map A.symm.toEmbedding ↔ _
    rw [Finset.mem_map_equiv,Equiv.symm_symm,rearrange,accessible_iff]
    rfl
  change P.real {ω | observations X N ω∈good}≤_ at H
  rw [sets] at H
  have frac := ordered_accessible_fraction n N e'
  change (good.card:ℝ)/(2:ℝ)^N=treeSurvival n at frac
  rw [frac,show N=size n from card_nodes n] at H
  exact H

end HallTree
