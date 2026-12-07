import HitInclusion
import PhaseExceptions
import CapScales
noncomputable section
open HallGrid HallTree HallBrownian HallScales MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace HallTree
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : ℕ} {B : Fin (dimension n) → ℝ≥0 → Ω → ℝ}

private theorem node_error (hunion : ExtraDimensions.riccati = false)
    (hB : ∀ j,IsBrownianReal (B j) P) (hM : ∀ j t,Measurable (B j t))
    (w : Node n) :
    P.real (nodeBad B w) ≤ 17/(scaleK n:ℝ)+1/(scaleK n:ℝ)^2+8*(scaleK n:ℝ)⁻¹^6 := by
  let j := level n w
  let t := clock n w
  let g : ℝ≥0 := ⟨timeGap n (j.val+1),(time_gap_pos _ _).le⟩
  let K : ℝ≥0 := scaleK n
  let L : ℝ≥0 := frequency n j.val
  have pk : 0<K := by dsimp only [K];exact_mod_cast scaleK_pos n
  have pl : 0<L := by dsimp only [L];exact_mod_cast frequency_pos n j.val
  have tz : 0<t := by change 0<wordTime n w;linarith [(word_time_bounds n w).1]
  have tt : (t:ℝ)≤1 := by change wordTime n w ≤1;linarith [(word_time_bounds n w).2]
  have gt : g≤t := by change timeGap n _ ≤wordTime n w;linarith [gap_initial n (j.val+1),(word_time_bounds n w).1]
  obtain ⟨N,Np,NK⟩ := lattice_scale n
  have large : K≤L := by
    change (scaleK n:ℝ≥0)≤frequency n j.val
    exact_mod_cast scaleK_le_frequency n j.val
  obtain ⟨edge,mag,osc⟩ := probability_node_exception (hB j) (hM j) t g K L pk pl tz gt tt N Np NK large
  let A := {ω | amplitude n w*B j t ω∈nearLattice (5/K)}
  let C := {ω | (K:ℝ)< |B j t ω|}
  let D := {ω | ∃ s : ℝ≥0,t-g≤s ∧ s≤t+g ∧ 1/((K:ℝ)*L)< |B j s ω-B j t ω|}
  have incl : nodeBad B w ⊆ (A∪C)∪D := by
    intro ω h
    rcases h with h|h|⟨s,close,bad⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · right
      change |(s:ℝ)-(t:ℝ)| < (g:ℝ) at close
      refine ⟨s,?_,?_,bad⟩
      · apply tsub_le_iff_right.mpr
        exact_mod_cast (show (t:ℝ)≤(s:ℝ)+(g:ℝ) by linarith [(abs_lt.mp close).1])
      · exact_mod_cast (show (s:ℝ)≤(t:ℝ)+(g:ℝ) by linarith [(abs_lt.mp close).2])
  have Aest : P.real A ≤ 17/(scaleK n:ℝ) := edge
  have Cest : P.real C ≤ 1/(scaleK n:ℝ)^2 := mag
  have Dest : P.real D ≤8*(scaleK n:ℝ)⁻¹^6 := by
    refine osc.trans_eq ?_
    change 8*timeGap n (j.val+1)*((scaleK n:ℝ)*(frequency n j.val:ℝ))^2 = _
    rw [mul_assoc,oscillation_scale hunion]
  exact (measureReal_mono incl).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add Aest Cest)) Dest))

/-- The path event counts hits at arbitrary times up to first outer exit.
All random variables are coordinates of the same Brownian motion. -/
theorem physical_hit_bound (hunion : ExtraDimensions.riccati = false) (hn : 0<n)
    (hB : ∀ j,IsBrownianReal (B j) P)
    (hI : iIndepFun (fun j ω t => B j t ω) P) (hM : ∀ j t,Measurable (B j t)) :
    P.real (beforeExitHit B)≤HallCaps.treeSurvival n+1/(2:ℝ)^(n+2) := by
  let K : ℝ := scaleK n
  let Q := {ω | ∃ v : Fin n → Bool,follows n (fun w => parityBit (phase B w ω)) v}
  have rad : P.real (badRadius B) ≤ 1/(8*K) := by
    let h : ℝ≥0 := ⟨timeGap n n,(time_gap_pos _ _).le⟩
    have p : 0<h := time_gap_pos _ _
    have H := probability_radial_exception (dimension_pos n) B hB hI hM h p
    refine H.trans ?_
    change 128/((dimension n:ℝ)*timeGap n n^2)≤1/(8*K)
    have scale : 1024*K≤(dimension n:ℝ)*timeGap n n^2 := radial_scale n
    have kp : (0:ℝ)<K := by
      dsimp only [K];exact_mod_cast scaleK_pos n
    calc 128/((dimension n:ℝ)*timeGap n n^2) ≤ 128/(1024*K) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) scale
       _ = 1/(8*K) := by field_simp; ring
  have nodes : P.real (⋃ w,nodeBad B w)≤(size n:ℝ)*(17/K+1/K^2+8*K⁻¹^6) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun w _ => node_error hunion hB hM w)).trans_eq ?_)
    simp [card_nodes,K] <;> ring
  have acc : P.real Q≤HallCaps.treeSurvival n+(size n:ℝ)*(1/K) :=
    physical_tree_phases hn hB hI hM
  have sum := (measureReal_mono (hit_inclusion B)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add rad nodes)) acc))
  have error := aggregate_error hunion n
  change _≤HallCaps.treeSurvival n+_
  apply sum.trans
  calc _ = HallCaps.treeSurvival n+
          (1/(8*K)+(size n:ℝ)*(1/K+17/K+1/K^2+8*K⁻¹^6)) := by ring
       _ ≤ _ := add_le_add le_rfl error

end HallTree
