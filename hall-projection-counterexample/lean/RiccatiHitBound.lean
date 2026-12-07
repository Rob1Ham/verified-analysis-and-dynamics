import RiccatiPhases
import HitInclusion
import CapScales
import WienerHit
noncomputable section
open Set MeasureTheory ProbabilityTheory Real HallGrid HallBrownian HallScales
open scoped NNReal ENNReal

namespace HallTree
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

omit [HallGrid.ExtraDimensions] in
private theorem real_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Set Ω) {a b : ℝ≥0} (ha : 0 < a)
    (h : (a : ℝ≥0∞) * P A ≤ (b : ℝ≥0∞)) : P.real A ≤ (b : ℝ) / a := by
  have tr := ENNReal.toReal_mono (by simp) h
  rw [le_div_iff₀ (show 0 < (a : ℝ) from ha)]
  simpa [measureReal_def, ENNReal.toReal_mul, mul_comm] using tr

/-- Global `n`-coordinate maximal event `⋃_{i < n} {∃ t ≤ 2, K < |B_i(t)|}` replacing the
`2^(n+1)`-node events `N_w^2`. -/
def coordMaxBad {Ω : Type*} {n : ℕ} (B : Fin (dimension n) → ℝ≥0 → Ω → ℝ) : Set Ω :=
  ⋃ i : Fin n, {ω | ∃ t ≤ (2 : ℝ≥0),
    (scaleK n : ℝ) < |B ⟨i.val, i.isLt.trans_le (dimension_ge_depth n)⟩ t ω|}

/-- Doob `L^2` maximal bound `P(coordMaxBad B) ≤ 2n / K^2`. -/
theorem probability_coordMaxBad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {B : Fin (dimension n) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) P) (hM : ∀ j t, Measurable (B j t)) :
    P.real (coordMaxBad B) ≤ 2 * (n : ℝ) / (scaleK n : ℝ) ^ 2 := by
  let K_nn : ℝ≥0 := scaleK n
  have pk : 0 < K_nn := Nat.cast_pos.mpr (scaleK_pos n)
  have hK_pos : 0 < (scaleK n : ℝ) := Nat.cast_pos.mpr (scaleK_pos n)
  have coord_le (i : Fin n) :
      P.real {ω | ∃ t ≤ (2 : ℝ≥0),
        (scaleK n : ℝ) < |B ⟨i.val, i.isLt.trans_le (dimension_ge_depth n)⟩ t ω|} ≤
        2 / (scaleK n : ℝ) ^ 2 := by
    let j : Fin (dimension n) := ⟨i.val, i.isLt.trans_le (dimension_ge_depth n)⟩
    let S : Set Ω := {ω | ∃ t ≤ (2 : ℝ≥0), (K_nn : ℝ) ^ 2 < (B j t ω) ^ 2}
    have hincl : {ω | ∃ t ≤ (2 : ℝ≥0), (scaleK n : ℝ) < |B j t ω|} ⊆ S := by
      rintro ω ⟨t, ht, hgt⟩
      refine ⟨t, ht, ?_⟩
      change (scaleK n : ℝ) ^ 2 < (B j t ω) ^ 2
      simpa only [sq_abs] using pow_lt_pow_left₀ hgt hK_pos.le (by decide : 2 ≠ 0)
    have H := brownian_maximal (hB j) (fun z => (hM j z).stronglyMeasurable) 2 (K_nn ^ 2)
    have hb := (measureReal_mono hincl).trans (real_tail S (sq_pos_of_pos pk) H)
    have hrhs : (((2 : ℝ≥0) : ℝ) / ((K_nn ^ 2 : ℝ≥0) : ℝ)) = 2 / (scaleK n : ℝ) ^ 2 := by
      dsimp [K_nn]; push_cast; rfl
    exact hrhs ▸ hb
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ i : Fin n, P.real {ω | ∃ t ≤ (2 : ℝ≥0),
          (scaleK n : ℝ) < |B ⟨i.val, i.isLt.trans_le (dimension_ge_depth n)⟩ t ω|}
      ≤ ∑ _i : Fin n, (2 / (scaleK n : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => coord_le i
    _ = 2 * (n : ℝ) / (scaleK n : ℝ) ^ 2 := by simp; ring

/-- Localized Proposition A: for continuous coordinate paths, every cap visit before leaving the
unit ball lies in `badRadius B ∪ coordMaxBad B ∪ {∃ v, followsOpen n (openEdge B) v}`. -/
theorem hit_inclusion_riccati {Ω : Type*} {n : ℕ}
    (B : Fin (dimension n) → ℝ≥0 → Ω → ℝ)
    (hC : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω) :
    beforeExitHit B ⊆ badRadius B ∪ coordMaxBad B ∪
      {ω | ∃ v : Fin n → Bool, followsOpen n (fun w => openEdge B w ω) v} := by
  classical
  rintro ω ⟨s, hit, inside⟩
  by_cases rad : ω ∈ badRadius B
  · exact Or.inl (Or.inl rad)
  by_cases cm : ω ∈ coordMaxBad B
  · exact Or.inl (Or.inr cm)
  right
  have radius (t : ℝ≥0) (ht : t ≤ 2) : |‖ballPath B t ω‖ ^ 2 - (t : ℝ)| ≤ timeGap n n / 4 :=
    le_of_not_gt fun h => rad ⟨t, ht, h⟩
  have less := before_exit_time_bound B ω (show timeGap n n / 4 < 1 by linarith [gap_initial n n])
    (by simpa using radius 2 le_rfl) inside
  let Y := fun t : ℝ => ballPath B t.toNNReal ω
  let Bb := fun j (t : ℝ) => B j t.toNNReal ω
  have corr (j u) : Bb j u = Real.sqrt (dimension n) * Y u j := by
    change _ = Real.sqrt (dimension n) * ((Real.sqrt (dimension n))⁻¹ * _)
    have pd : 0 < dimension n := dimension_pos n
    field_simp [Real.sqrt_ne_zero'.mpr (by exact_mod_cast pd : (0 : ℝ) < dimension n)]
    rfl
  have radial : ∀ u ∈ Icc (0 : ℝ) 2, |‖Y u‖ ^ 2 - u| ≤ timeGap n n / 4 := by
    intro u hu
    simpa [Y, Real.coe_toNNReal u hu.1] using
      radius u.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hu.2)
  rcases hit with ⟨k, hk, θ, hθ, hcap, hhit⟩
  have hs_mem : (s : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨s.coe_nonneg, show (s : ℝ) ≤ 2 from less.le⟩
  refine ⟨gridPath n k, ?_⟩
  -- Check `followsOpen` by showing `openEdge B (nodePrefix n (gridPath n k) idx) ω = true` for every `idx : Fin n`.
  suffices hall : ∀ idx : Fin n, openEdge B (nodePrefix n (gridPath n k) idx) ω = true by
    have haux : ∀ (m : ℕ) (f : Node m → Bool) (v : Fin m → Bool),
        (∀ idx : Fin m, f (nodePrefix m v idx) = true) → followsOpen m f v := by
      intro m
      induction m with
      | zero => intros; trivial
      | succ m ih =>
        intro f v hv
        exact ⟨hv 0, ih (fun t => f (v 0, some t)) (Fin.tail v) (fun j => hv j.succ)⟩
    exact haux n (fun w => openEdge B w ω) (gridPath n k) hall
  intro idx
  let i := idx.val
  have hi : i < n := idx.isLt
  let w := nodePrefix n (gridPath n k) idx
  simp only [openEdge, decide_eq_true_eq]
  by_contra hnot_open
  have hne_par : parityBit (phase B w ω) ≠ edgeBit n w := fun h => hnot_open (Or.inl h)
  have hnot_lat : phase B w ω ∉ nearLattice (5 / (scaleK n : ℝ)) :=
    fun h => hnot_open (Or.inr (Or.inl h))
  have hnot_rat : ¬∃ q : RatWindow (clock n w : ℝ) (timeGap n ((level n w).val + 1)),
      1 / ((scaleK n : ℝ) * frequency n (level n w).val) <
        |B (level n w) (q.val : ℝ).toNNReal ω - B (level n w) (clock n w) ω| :=
    fun h => hnot_open (Or.inr (Or.inr h))
  have hidx_lvl : level n w = ⟨i, hi.trans_le (dimension_ge_depth n)⟩ :=
    prefix_level n (gridPath n k) idx
  have htt : (clock n w : ℝ) = nodeTime n (i + 1) k := actual_prefix_clock k idx
  have hnt : (nodeTime n (i + 1) k).toNNReal = clock n w := by rw [← htt, Real.toNNReal_coe]
  -- 1. `|B j t_w| ≤ K` from `ω ∉ coordMaxBad B`.
  have hmag : |Bb ⟨i, hi.trans_le (dimension_ge_depth n)⟩ (nodeTime n (i + 1) k)| ≤ scaleK n := by
    have ht_le2 : clock n w ≤ (2 : ℝ≥0) := by
      change wordTime n w ≤ 2; linarith [(word_time_bounds n w).2]
    have hcm_i : ¬∃ t ≤ (2 : ℝ≥0),
        (scaleK n : ℝ) < |B ⟨i, hi.trans_le (dimension_ge_depth n)⟩ t ω| :=
      fun hex => cm (mem_iUnion.mpr ⟨idx, hex⟩)
    have hle := le_of_not_gt fun hgt => hcm_i ⟨clock n w, ht_le2, hgt⟩
    simpa [Bb, hnt] using hle
  -- 2. Oscillation bound for all real `u ∈ [0, 2]` via density of `ℚ` and continuity of `B`.
  have hinc : ∀ u ∈ Icc (0 : ℝ) 2, |u - nodeTime n (i + 1) k| < timeGap n (i + 1) →
      |Bb ⟨i, hi.trans_le (dimension_ge_depth n)⟩ u -
        Bb ⟨i, hi.trans_le (dimension_ge_depth n)⟩ (nodeTime n (i + 1) k)| ≤
        1 / ((scaleK n : ℝ) * frequency n i) := by
    intro u _ hnear
    by_contra! hgt
    let j := level n w
    let U : Set ℝ := {x : ℝ | 0 < x ∧ |x - (clock n w : ℝ)| < timeGap n (j.val + 1) ∧
      1 / ((scaleK n : ℝ) * frequency n j.val) < |B j x.toNNReal ω - B j (clock n w) ω|}
    have hU_open : IsOpen U := by
      have ho1 : IsOpen {x : ℝ | 0 < x} := isOpen_lt continuous_const continuous_id
      have ho2 : IsOpen {x : ℝ | |x - (clock n w : ℝ)| < timeGap n (j.val + 1)} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      have hcont_B : Continuous fun x : ℝ => B j x.toNNReal ω :=
        (hC j ω).comp continuous_real_toNNReal
      have ho3 : IsOpen {x : ℝ | 1 / ((scaleK n : ℝ) * frequency n j.val) <
          |B j x.toNNReal ω - B j (clock n w) ω|} :=
        isOpen_lt continuous_const (continuous_abs.comp (hcont_B.sub continuous_const))
      exact ho1.inter (ho2.inter ho3)
    have hu_pos : 0 < u := by
      have ht_lo := (node_bounds (j := i + 1) k).1
      have hg_hi := gap_initial n (i + 1)
      have := (abs_lt.mp hnear).1
      linarith
    have hu_in_U : u ∈ U := by
      refine ⟨hu_pos, ?_, ?_⟩
      · simpa [htt, j, hidx_lvl] using hnear
      · simpa [Bb, hnt, j, hidx_lvl] using hgt
    obtain ⟨q, hqU⟩ := Rat.denseRange_cast.exists_mem_open hU_open ⟨u, hu_in_U⟩
    have hq_nonneg : 0 ≤ q := by exact_mod_cast hqU.1.le
    exact hnot_rat ⟨⟨q, hq_nonneg, hqU.2.1⟩, hqU.2.2⟩
  -- 3. `visit_phase` + `same_floor` force `parityBit (phase B w ω) = edgeBit n w`, contradiction!
  have hvp := visit_phase hi hk radial hs_mem hθ (by simpa [Y] using hhit) hcap
    (corr ⟨i, hi.trans_le (dimension_ge_depth n)⟩) hmag hinc
  have hK_pos : 0 < (scaleK n : ℝ) := by exact_mod_cast scaleK_pos n
  have hfar : ∀ m : ℤ, 5 / (scaleK n : ℝ) <
      |(frequency n i : ℝ) * Bb ⟨i, hi.trans_le (dimension_ge_depth n)⟩ (nodeTime n (i + 1) k) /
        Real.sqrt (nodeTime n (i + 1) k) - (m : ℝ)| := by
    intro m
    have hph : phase B w ω =
        (frequency n i : ℝ) * Bb ⟨i, hi.trans_le (dimension_ge_depth n)⟩ (nodeTime n (i + 1) k) /
          Real.sqrt (nodeTime n (i + 1) k) := by
      unfold phase amplitude
      dsimp only [Bb]
      rw [hidx_lvl, htt, hnt]
      ring
    rw [← hph]
    exact lt_of_not_ge fun hle => hnot_lat ⟨m, hle⟩
  have hfloor := same_floor hfar
    (hvp.trans (div_le_div_of_nonneg_right (by norm_num) hK_pos.le))
  let z := (frequency n i : ℝ) * Bb ⟨i, hi.trans_le (dimension_ge_depth n)⟩ (nodeTime n (i + 1) k) /
    Real.sqrt (nodeTime n (i + 1) k)
  let center := (frequency n i : ℝ) * Real.sqrt (dimension n) *
    NormedSpace.normalize (lattice k) ⟨i, hi.trans_le (dimension_ge_depth n)⟩
  change ⌊z⌋ = ⌊center⌋ at hfloor
  have hph_z : phase B w ω = z := by
    unfold phase amplitude
    dsimp only [Bb, z]
    rw [hidx_lvl, htt, hnt]
    ring
  have hedge : edgeBit n w = decide (letter n i k = 1) := by
    dsimp [w]
    rw [edgeBit_nodePrefix]
    rfl
  have hlet : letter n i k = if Even ⌊center⌋ then 1 else -1 := by
    rw [letter, dif_pos (hi.trans_le (dimension_ge_depth n))]
    rfl
  apply hne_par
  change parityBit (phase B w ω) = edgeBit n w
  rw [hph_z, hedge, hlet, ← hfloor]
  by_cases hev : Even ⌊z⌋
  · have hyes : z ∈ evenPhase := hev
    rw [parityBit, if_pos hyes, if_pos hev]; simp
  · have hno : z ∉ evenPhase := hev
    rw [parityBit, if_neg hno, if_neg hev]; norm_num

/-- Physical Step 6 bound in the Sznitman-filtration Riccati regime (`K = 64n`, `γ = 3`). -/
theorem physical_hit_bound_riccati {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hric : ExtraDimensions.riccati = true)
    {n : ℕ} (hn : 1 ≤ n) {B : Fin (dimension n) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) P)
    (hI : iIndepFun (fun j ω t => B j t ω) P)
    (hM : ∀ j t, Measurable (B j t))
    (hC : ∀ j ω, Continuous fun t : ℝ≥0 => B j t ω) :
    P.real (beforeExitHit B) ≤
      riccatiSurvival (1 / 2 + 9 / (32 * (n : ℝ))) n + 5 / (2048 * (n : ℝ)) := by
  let K_r : ℝ := scaleK n
  have hK_eq : K_r = 64 * (n : ℝ) := by
    dsimp [K_r]; rw [scaleK_riccati hric hn]; push_cast; ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hK_pos : 0 < K_r := by rw [hK_eq]; positivity
  -- 1. Radial error `≤ 1 / (8 K_r)`.
  have hrad : P.real (badRadius B) ≤ 1 / (8 * K_r) := by
    let h : ℝ≥0 := ⟨timeGap n n, (time_gap_pos _ _).le⟩
    have hp : 0 < h := time_gap_pos _ _
    have H := probability_radial_exception (dimension_pos n) B hB hI hM h hp
    refine H.trans ?_
    change 128 / ((dimension n : ℝ) * timeGap n n ^ 2) ≤ 1 / (8 * K_r)
    have scale : 1024 * K_r ≤ (dimension n : ℝ) * timeGap n n ^ 2 := radial_scale n
    calc 128 / ((dimension n : ℝ) * timeGap n n ^ 2) ≤ 128 / (1024 * K_r) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) scale
      _ = 1 / (8 * K_r) := by field_simp [hK_pos.ne']; ring
  -- 2. Coordinate maximal error `≤ 2 n / K_r^2`.
  have hcm : P.real (coordMaxBad B) ≤ 2 * (n : ℝ) / K_r ^ 2 :=
    probability_coordMaxBad hB hM
  -- 3. Tree survival `≤ riccatiSurvival (1/2 + 18/K_r) n`.
  have htree := riccati_tree_phases hric (show 0 < n by omega) hB hI hM
  have hp_eq : 1 / 2 + 18 / K_r = 1 / 2 + 9 / (32 * (n : ℝ)) := by
    rw [hK_eq]; field_simp [hn_pos.ne']; ring
  have herr_eq : 1 / (8 * K_r) + 2 * (n : ℝ) / K_r ^ 2 = 5 / (2048 * (n : ℝ)) := by
    rw [hK_eq]; field_simp [hn_pos.ne']; ring
  have hsum := (measureReal_mono (hit_inclusion_riccati B hC)).trans
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add hrad hcm)) htree))
  rw [hp_eq] at hsum
  linarith

end HallTree

namespace HallBrownian
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

theorem killed_ball_hit_riccati (hric : ExtraDimensions.riccati = true) (n : ℕ) (hn : 1 ≤ n) :
    wienerHit n ≤ HallTree.riccatiSurvival (1 / 2 + 9 / (32 * (n : ℝ))) n +
      5 / (2048 * (n : ℝ)) ∧
    wienerHit n ≤ (4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n +
      5 / (2048 * (n : ℝ)) := by
  have h1 := HallTree.physical_hit_bound_riccati hric hn
    (wiener_coordinates _).1 (wiener_coordinates _).2
    (measurable_wienerCoord _) (continuous_wienerCoord _)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h9_nn : (0 : ℝ) ≤ 9 / (32 * (n : ℝ)) := by positivity
  have hp_half : (1 / 2 : ℝ) ≤ 1 / 2 + 9 / (32 * (n : ℝ)) := by linarith
  have hp_lt1 : 1 / 2 + 9 / (32 * (n : ℝ)) < 1 := by
    have : 9 / (32 * (n : ℝ)) ≤ 9 / 32 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hclosed := HallTree.riccati_survival_bound hp_half hp_lt1 n
  have h2p : 2 * (1 / 2 + 9 / (32 * (n : ℝ))) = 1 + 9 / (16 * (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  rw [h2p] at hclosed
  exact ⟨h1, h1.trans (add_le_add hclosed le_rfl)⟩

end HallBrownian
