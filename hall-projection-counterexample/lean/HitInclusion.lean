import PhysicalPhases
import PrefixWords
import BrownianBall
noncomputable section
open HallGrid HallBrownian MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace HallTree
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]
variable {Ω : Type*} {n : ℕ} (B : Fin (dimension n) → ℝ≥0 → Ω → ℝ)
def phase (w : Node n) (ω : Ω) := amplitude n w*B (level n w) (clock n w) ω
def nodeBad (w : Node n) : Set Ω := {ω |
  phase B w ω∈nearLattice (5/(scaleK n:ℝ)) ∨
  (scaleK n:ℝ)< |B (level n w) (clock n w) ω| ∨
  ∃ u : ℝ≥0,|((u:ℝ)-(clock n w:ℝ))| <timeGap n ((level n w).val+1) ∧
    1/((scaleK n:ℝ)*frequency n (level n w).val) < |B (level n w) u ω-B (level n w) (clock n w) ω|}
def badRadius : Set Ω := {ω | ∃ t≤(2:ℝ≥0), timeGap n n/4< |‖ballPath B t ω‖^2-(t:ℝ)|}
def beforeExitHit : Set Ω := {ω | ∃ t : ℝ≥0,ballPath B t ω∈obstacle (mesh n) (capChord n) (shellRadius n) ∧
  ∀ s≤t,‖ballPath B s ω‖<1}

theorem prefix_level (n) (v : Fin n → Bool) (i : Fin n) :
    level n (nodePrefix n v i)=⟨i.val,i.isLt.trans_le (dimension_ge_depth n)⟩ := by
  ext;simp [level,prefix_digits]

theorem actual_prefix_clock (k : Fin (dimension n) → ℤ) (i : Fin n) :
    (clock n (nodePrefix n (gridPath n k) i):ℝ)=nodeTime n (i.val+1) k := physical_prefix_time n k i

private theorem observed_matches (k : Fin (dimension n) → ℤ) (ω : Ω)
    (eq : ∀ i (hi : i<n),let t := nodeTime n (i+1) k
      letter n i k=if Even ⌊(frequency n i:ℝ)*B ⟨i,hi.trans_le (dimension_ge_depth n)⟩ t.toNNReal ω/Real.sqrt t⌋ then 1 else -1) :
    follows n (fun w => parityBit (phase B w ω)) (gridPath n k) := by
  apply (follows_prefix ..).2
  intro i
  let w := nodePrefix n (gridPath n k) i
  have tt := actual_prefix_clock k i
  have nt : (nodeTime n (i.val+1) k).toNNReal=clock n w := by rw [←tt,Real.toNNReal_coe]
  have e := eq i.val i.isLt
  dsimp only at e
  rw [nt,←tt,←prefix_level n (gridPath n k) i] at e
  have pp : phase B w ω=(frequency n i.val:ℝ)*B (level n w) (clock n w) ω/Real.sqrt (clock n w) := by
    unfold phase amplitude;rw [show (level n w).val=i.val from congrArg Fin.val (prefix_level n _ i)];ring
  change parityBit (phase B w ω)=decide (letter n i.val k=1)
  let z := (frequency n i.val:ℝ)*B (level n w) (clock n w) ω/Real.sqrt (clock n w)
  change phase B w ω=z at pp
  change letter n i.val k=(if Even ⌊z⌋ then 1 else -1) at e
  rw [pp,e]
  classical
  by_cases h : Even ⌊z⌋
  · have yes : z∈evenPhase := h
    rw [parityBit,if_pos yes,if_pos h];simp
  · have no : z∉evenPhase := h
    rw [parityBit,if_neg no,if_neg h];norm_num

/-- Every hit before the outer exit belongs to the measured radius error,
a finite node error, or the accessible Brownian sign event. -/
theorem hit_inclusion : beforeExitHit B ⊆ badRadius B ∪ (⋃ w,nodeBad B w) ∪
    {ω | ∃ v : Fin n → Bool,follows n (fun w => parityBit (phase B w ω)) v} := by
  classical
  rintro ω ⟨s,hit,inside⟩
  by_cases rad : ω∈badRadius B
  · exact Or.inl (Or.inl rad)
  by_cases bad : ω∈⋃ w,nodeBad B w
  · exact Or.inl (Or.inr bad)
  right
  have radius (t : ℝ≥0) (ht : t≤2) : |‖ballPath B t ω‖^2-(t:ℝ)| ≤timeGap n n/4 :=
    le_of_not_gt (fun h => rad ⟨t,ht,h⟩)
  have less := before_exit_time_bound B ω (show timeGap n n/4<1 by linarith [gap_initial n n])
    (by simpa using radius 2 le_rfl) inside
  let Y := fun t : ℝ => ballPath B t.toNNReal ω
  let Bb := fun j (t : ℝ) => B j t.toNNReal ω
  have corr (j u) : Bb j u=Real.sqrt (dimension n)*Y u j := by
    change _=Real.sqrt (dimension n)*((Real.sqrt (dimension n))⁻¹*_)
    have pd : 0<dimension n := dimension_pos n
    field_simp [Real.sqrt_ne_zero'.mpr (by exact_mod_cast pd : (0:ℝ)<dimension n)]
    rfl
  have good (k : Fin (dimension n) → ℤ) (_ : isIndex (mesh n) k) (i) (hi : i<n) :
      let t := nodeTime n (i+1) k
      let j : Fin (dimension n) := ⟨i,hi.trans_le (dimension_ge_depth n)⟩
      let A := (frequency n i:ℝ)*Bb j t/Real.sqrt t
      (∀ m : ℤ, 5/(scaleK n:ℝ)< |A-(m:ℝ)|) ∧ |Bb j t| ≤scaleK n ∧
      (∀ u∈Icc (0:ℝ) 2, |u-t| <timeGap n (i+1) → |Bb j u-Bb j t| ≤1/((scaleK n:ℝ)*frequency n i)) := by
    dsimp only
    let f : Fin n := ⟨i,hi⟩
    let w := nodePrefix n (gridPath n k) f
    have ng : ω∉nodeBad B w := fun h => bad (mem_iUnion.mpr ⟨w,h⟩)
    change ¬(_∨_∨_) at ng
    have idx : level n w=⟨i,hi.trans_le (dimension_ge_depth n)⟩ := prefix_level n (gridPath n k) f
    have tt : (clock n w:ℝ)=nodeTime n (i+1) k := actual_prefix_clock k f
    have nt : (nodeTime n (i+1) k).toNNReal=clock n w := by rw [←tt,Real.toNNReal_coe]
    have near : ∀ m : ℤ,5/(scaleK n:ℝ)< |phase B w ω-m| :=
      fun m => lt_of_not_ge (fun h => ng (Or.inl ⟨m,h⟩))
    have mag : |B (level n w) (clock n w) ω| ≤ (scaleK n:ℝ) := le_of_not_gt (fun h => ng (Or.inr (Or.inl h)))
    have osc (u : ℝ≥0) (hu : |(u:ℝ)-(clock n w:ℝ)| <timeGap n ((level n w).val+1)) :=
      le_of_not_gt (fun h => ng (Or.inr (Or.inr ⟨u,hu,h⟩)))
    have ph : phase B w ω=(frequency n i:ℝ)*Bb ⟨i,hi.trans_le (dimension_ge_depth n)⟩ (nodeTime n (i+1) k)/Real.sqrt (nodeTime n (i+1) k) := by
      unfold phase amplitude
      dsimp only [Bb]
      rw [idx,tt,nt]
      ring
    rw [idx] at mag
    simp only [idx] at osc
    refine And.intro ?_ (And.intro ?_ ?_)
    · intro m
      simpa only [←ph] using near m
    · simpa [Bb,nt] using mag
    · intro u hu nearU
      have u0 : 0≤u := hu.1
      simpa [Bb,nt] using osc u.toNNReal (by simpa [tt,Real.coe_toNNReal u u0] using nearU)
  have radial : ∀ u∈Icc (0:ℝ) 2,|‖Y u‖^2-u| ≤timeGap n n/4 := by
    intro u hu;simpa [Y,Real.coe_toNNReal u hu.1] using radius u.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hu.2)
  have H := every_hit_matches (n:=n) (Y:=Y) (I:=Icc (0:ℝ) 2) radial Bb corr good (s:ℝ)
    ⟨s.coe_nonneg,show (s:ℝ)≤2 from less.le⟩ (by simpa [Y] using hit)
  obtain ⟨k,_,eq⟩ := H
  exact ⟨gridPath n k,observed_matches B k ω eq⟩

end HallTree
