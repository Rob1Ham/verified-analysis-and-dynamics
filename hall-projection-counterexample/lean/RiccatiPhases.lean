import RiccatiTree
import PhysicalPhases
import PhaseExceptions
import HistoryAverage
import Schedule
noncomputable section
open Set MeasureTheory ProbabilityTheory Real HallGrid HallBrownian HallSigns HallCaps
open scoped ENNReal NNReal

namespace HallBrownian

/-- Independence of a family of forward increments on coordinate `i` after `s` from an arbitrary
family of coordinate observations `(j k, u k)` whose visits to `i` occur on `[0, s]`. -/
theorem indep_increment_family {Ω K J : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P)
    (i : Fin d) (r : K → ℝ≥0) (j : J → Fin d) (u : J → ℝ≥0) {s : ℝ≥0}
    (hsr : ∀ l, s ≤ r l) (earlier : ∀ k, j k = i → u k ≤ s) :
    IndepFun (fun ω l => B i (r l) ω - B i s ω) (fun ω k => B (j k) (u k) ω) P := by
  classical
  let D : K → Ω → ℝ := fun l ω => B i (r l) ω - B i s ω
  let V : J → Ω → ℝ := fun k ω => B (j k) (u k) ω
  have hg : IsGaussianProcess (Sum.elim D V) P := by
    apply (joint_gaussian hB hI).of_isGaussianProcess
    rintro (l | k)
    · refine ⟨{(i, r l), (i, s)}, ?_, ?_⟩
      · exact
          { toFun := fun x => x ⟨(i, r l), by simp⟩ - x ⟨(i, s), by simp⟩
            map_add' := by intros; simp; abel
            map_smul' := by intros; simp; ring }
      · intro ω; rfl
    · refine ⟨{(j k, u k)}, ?_, ?_⟩
      · exact
          { toFun := fun x => x ⟨(j k, u k), by simp⟩
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
      · intro ω; rfl
  have mem (i' : Fin d) (t' : ℝ≥0) :=
    ((hB i').toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t').memLp_two
  apply hg.indepFun_of_covariance_eq_zero
  · intro l; exact (mem i (r l)).aemeasurable.sub (mem i s).aemeasurable
  · intro k; exact (mem (j k) (u k)).aemeasurable
  intro l k
  change cov[B i (r l) - B i s, B (j k) (u k); P] = 0
  rw [covariance_sub_left (mem i (r l)) (mem i s) (mem _ _)]
  by_cases e : j k = i
  · have hu := earlier k e
    rw [e, (hB i).toIsPreBrownianReal.covariance_eval, (hB i).toIsPreBrownianReal.covariance_eval,
      min_eq_right (hu.trans (hsr l)), min_eq_right hu, sub_self]
  · have z (t' : ℝ≥0) : cov[B i t', B (j k) (u k); P] = 0 :=
      ((hI.indepFun (Ne.symm e)).comp (measurable_pi_apply t')
        (measurable_pi_apply (u k))).covariance_eq_zero (mem i t') (mem _ _)
    rw [z, z, sub_zero]

/-- One-sided Fubini probability bound when `Z` is independent of the history `H`. -/
theorem history_upper {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → X} {Z : Ω → Y} (hm : Measurable H) (zm : Measurable Z)
    (ind : IndepFun H Z P) {A : Set X} (hA : MeasurableSet A)
    {S : Set (X × Y)} (hS : MeasurableSet S) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (fiber_le : ∀ h ∈ A, P.real {ω | (h, Z ω) ∈ S} ≤ p₀) :
    P.real {ω | H ω ∈ A ∧ (H ω, Z ω) ∈ S} ≤ p₀ * P.real (H ⁻¹' A) := by
  let μ := P.map H
  let ν := P.map Z
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff zm.aemeasurable).2 inferInstance
  let T : Set (X × Y) := {q | q.1 ∈ A ∧ q ∈ S}
  have hT : MeasurableSet T := (hA.preimage measurable_fst).inter hS
  let f : X × Y → ℝ := T.indicator (1 : X × Y → ℝ)
  have hf : Integrable f (μ.prod ν) := (integrable_const 1).indicator hT
  have pair : Measurable (fun ω => (H ω, Z ω)) := hm.prodMk zm
  have split : P.map (fun ω => (H ω, Z ω)) = μ.prod ν :=
    ind.map_prod_eq_prod_map_map hm.aemeasurable zm.aemeasurable
  have heq : P.real {ω | H ω ∈ A ∧ (H ω, Z ω) ∈ S} = ∫ h, ∫ z, f (h, z) ∂ν ∂μ := by
    have hpre : {ω | H ω ∈ A ∧ (H ω, Z ω) ∈ S} = (fun ω => (H ω, Z ω)) ⁻¹' T := rfl
    rw [hpre, ← map_measureReal_apply pair hT, split, ← integral_indicator_one hT]
    exact integral_prod f hf
  have hfiber (h : X) : (∫ z, f (h, z) ∂ν) ≤ A.indicator (fun _ => p₀) h := by
    by_cases hh : h ∈ A
    · rw [indicator_of_mem hh]
      let S_h : Set Y := {z | (h, z) ∈ S}
      have hS_h : MeasurableSet S_h := hS.preimage (measurable_const.prodMk measurable_id)
      have hfeq : (fun z => f (h, z)) = S_h.indicator (1 : Y → ℝ) := by
        funext z
        by_cases hz : (h, z) ∈ S
        · have ht : (h, z) ∈ T := ⟨hh, hz⟩
          have hsh : z ∈ S_h := hz
          rw [show f (h, z) = 1 from indicator_of_mem ht _, indicator_of_mem hsh]; rfl
        · have ht : (h, z) ∉ T := fun c => hz c.2
          have hsh : z ∉ S_h := hz
          rw [show f (h, z) = 0 from indicator_of_notMem ht _, indicator_of_notMem hsh]
      rw [hfeq, integral_indicator_one hS_h]
      have hν_eq : ν.real S_h = P.real {ω | (h, Z ω) ∈ S} := map_measureReal_apply zm hS_h
      rw [hν_eq]
      exact fiber_le h hh
    · have hfeq : ∀ z, f (h, z) = 0 := by
        intro z
        have ht : (h, z) ∉ T := fun c => hh c.1
        exact indicator_of_notMem ht _
      simp [hfeq, indicator_of_notMem hh]
  have hub := integral_mono hf.integral_prod_left ((integrable_const p₀).indicator hA) hfiber
  rw [integral_indicator_const _ hA, smul_eq_mul, map_measureReal_apply hm hA] at hub
  rw [heq]
  linarith

end HallBrownian

namespace HallTree
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [HallGrid.ExtraDimensions]

/-- Countable rational window `(t - g, t + g) ∩ ℚ_{≥ 0}` around node time `t`. -/
abbrev RatWindow (t g : ℝ) : Type :=
  {q : ℚ // 0 ≤ q ∧ |(q : ℝ) - t| < g}

/-- Localized edge event `E_w = {X_w = b_w} ∪ N_w^1 ∪ N_{w,ℚ}^3` at node `w`. -/
def OpenEdgeProp {Ω : Type*} {n : ℕ} (B : Fin (dimension n) → ℝ≥0 → Ω → ℝ)
    (w : Node n) (ω : Ω) : Prop :=
  let j := level n w
  let t := clock n w
  let g := timeGap n (j.val + 1)
  let K_r := (scaleK n : ℝ)
  let L_r := (frequency n j.val : ℝ)
  let c := amplitude n w
  parityBit (c * B j t ω) = edgeBit n w ∨
  c * B j t ω ∈ nearLattice (5 / K_r) ∨
  ∃ q : RatWindow (t : ℝ) g,
    1 / (K_r * L_r) < |B j (q.val : ℝ).toNNReal ω - B j t ω|

def openEdge {Ω : Type*} {n : ℕ} (B : Fin (dimension n) → ℝ≥0 → Ω → ℝ)
    (w : Node n) (ω : Ω) : Bool := by
  classical
  exact decide (OpenEdgeProp B w ω)

theorem openEdge_eq_true_iff {Ω : Type*} {n : ℕ} (B : Fin (dimension n) → ℝ≥0 → Ω → ℝ)
    (w : Node n) (ω : Ω) :
    openEdge B w ω = true ↔ OpenEdgeProp B w ω := by
  classical
  simp [openEdge]

theorem openEdge_eq_false_iff {Ω : Type*} {n : ℕ} (B : Fin (dimension n) → ℝ≥0 → Ω → ℝ)
    (w : Node n) (ω : Ω) :
    openEdge B w ω = false ↔ ¬ OpenEdgeProp B w ω := by
  classical
  simp [openEdge]

omit [HallGrid.ExtraDimensions] in
private theorem parityBit_meas : Measurable parityBit := by
  classical
  exact Measurable.ite evenPhase_measurable measurable_const measurable_const

theorem measurable_openEdge {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : Fin (dimension n) → ℝ≥0 → Ω → ℝ} (hM : ∀ j t, Measurable (B j t))
    (w : Node n) : Measurable (openEdge B w) := by
  classical
  let j := level n w
  let t := clock n w
  let g := timeGap n (j.val + 1)
  let K_r := (scaleK n : ℝ)
  let L_r := (frequency n j.val : ℝ)
  let c := amplitude n w
  have hm1 : MeasurableSet {ω | parityBit (c * B j t ω) = edgeBit n w} :=
    (measurableSet_singleton (edgeBit n w)).preimage
      (parityBit_meas.comp (measurable_const.mul (hM j t)))
  have hm2 : MeasurableSet {ω | c * B j t ω ∈ nearLattice (5 / K_r)} :=
    (nearLattice_measurable _).preimage (measurable_const.mul (hM j t))
  have hm3 : MeasurableSet {ω | ∃ q : RatWindow (t : ℝ) g,
      1 / (K_r * L_r) < |B j (q.val : ℝ).toNNReal ω - B j t ω|} := by
    rw [show {ω | ∃ q : RatWindow (t : ℝ) g,
        1 / (K_r * L_r) < |B j (q.val : ℝ).toNNReal ω - B j t ω|} =
        ⋃ q : RatWindow (t : ℝ) g,
          {ω | 1 / (K_r * L_r) < |B j (q.val : ℝ).toNNReal ω - B j t ω|} by ext; simp]
    refine MeasurableSet.iUnion fun q => ?_
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hM j (q.val : ℝ).toNNReal).sub (hM j t)))
  have hm_prop : MeasurableSet {ω | OpenEdgeProp B w ω} := by
    have hset_eq : {ω | OpenEdgeProp B w ω} =
        ({ω | parityBit (c * B j t ω) = edgeBit n w} ∪ {ω | c * B j t ω ∈ nearLattice (5 / K_r)}) ∪
        {ω | ∃ q : RatWindow (t : ℝ) g,
          1 / (K_r * L_r) < |B j (q.val : ℝ).toNNReal ω - B j t ω|} := by
      ext ω; simp [OpenEdgeProp, j, t, g, K_r, L_r, c]; tauto
    rw [hset_eq]
    exact (hm1.union hm2).union hm3
  have heq : openEdge B w = fun ω => if ω ∈ {ω' | OpenEdgeProp B w ω'} then true else false := by
    funext ω; simp [openEdge]
  rw [heq]
  exact Measurable.ite hm_prop measurable_const measurable_const

/-- End of the oscillation window `t_w + h_{i+1}` for node `w`. -/
def endClock (n : ℕ) (w : Node n) : ℝ≥0 :=
  clock n w + ⟨timeGap n ((level n w).val + 1), (time_gap_pos n _).le⟩

set_option maxHeartbeats 800000 in
/-- Sznitman-filtration Riccati bound on the binary sign tree via schedule-ordered monotone
stochastic domination by i.i.d. Bernoulli(`1/2 + 18/K`). -/
theorem riccati_tree_phases {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hric : ExtraDimensions.riccati = true)
    {n : ℕ} (hn : 0 < n) {B : Fin (dimension n) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) P)
    (hI : iIndepFun (fun j ω t => B j t ω) P)
    (hM : ∀ j t, Measurable (B j t)) :
    P.real {ω | ∃ v : Fin n → Bool, followsOpen n (fun w => openEdge B w ω) v} ≤
      riccatiSurvival (1 / 2 + 18 / (scaleK n : ℝ)) n := by
  classical
  let K_r : ℝ := scaleK n
  have hK64 : (64 : ℝ) ≤ K_r := by dsimp [K_r]; exact_mod_cast sixty_four_le_scaleK n
  have hKpos : 0 < K_r := by linarith
  let p_n : ℝ := 1 / 2 + 18 / K_r
  have hp0 : 0 ≤ p_n := by dsimp [p_n]; positivity
  have hp1 : p_n ≤ 1 := by
    dsimp [p_n]
    have h18 : 18 / K_r ≤ 18 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK64
    linarith
  let N := Fintype.card (Node n)
  have hNN : 0 < N := by
    change 0 < Fintype.card (Node n)
    rw [card_nodes]
    cases n with
    | zero => omega
    | succ m => simp [size]
  -- Sort all tree nodes by `endClock n w = t_w + h_{i+1}` with fresh gap `fresh n w = h_i`.
  have hsep : ∀ x y : Node n, x ≠ y → level n x = level n y →
      fresh n y ≤ nndist (endClock n x : ℝ) (endClock n y : ℝ) := by
    intro x y hne hsame
    have hval : (level n x).val = (level n y).val := congrArg Fin.val hsame
    have hlen : (digits n x).length = (digits n y).length := by
      have := (digits_length n x).1; have := (digits_length n y).1
      change (digits n x).length - 1 = (digits n y).length - 1 at hval
      omega
    have hcx : (endClock n x : ℝ) = wordTime n x + timeGap n ((level n x).val + 1) := by
      unfold endClock; push_cast; rfl
    have hcy : (endClock n y : ℝ) = wordTime n y + timeGap n ((level n y).val + 1) := by
      unfold endClock; push_cast; rfl
    have hdiff : (endClock n x : ℝ) - (endClock n y : ℝ) = wordTime n x - wordTime n y := by
      rw [hcx, hcy, hval]
      ring
    change timeGap n (level n y).val ≤ (nndist (endClock n x : ℝ) (endClock n y : ℝ) : ℝ)
    rw [coe_nndist, Real.dist_eq, hdiff]
    exact word_gap n hne hlen
  have hpos_fresh : ∀ w : Node n, 0 < fresh n w := fun w => by
    exact_mod_cast time_gap_pos n (level n w).val
  have hfits_fresh : ∀ w : Node n, fresh n w ≤ endClock n w := fun w => by
    change timeGap n (level n w).val ≤ wordTime n w + timeGap n ((level n w).val + 1)
    linarith [(word_time_bounds n w).1, gap_initial n (level n w).val,
      time_gap_pos n ((level n w).val + 1)]
  obtain ⟨e, _, prev_end, _⟩ := fresh_time (endClock n) (fresh n) (level n)
    hsep hpos_fresh hfits_fresh
  let W (m : ℕ) : Node n := if hm : m < N then e ⟨m, hm⟩ else e ⟨0, hNN⟩
  have hW_eq (k : Fin N) : W k.val = e k := by simp [W, k.isLt]
  let X : ℕ → Ω → Bool := fun m ω => openEdge B (W m) ω
  have hX_meas (m : ℕ) : Measurable (X m) := measurable_openEdge hM (W m)
  let e' : Fin N ≃ Node n := Fin.revPerm.trans e
  let A_equiv := (e'.arrowCongr (Equiv.refl Bool)).trans (assign n)
  let openSet : Finset (TreeAssignment n) := Finset.univ.filter (fun a => treeOpen n a = true)
  let good : Finset (History N) := openSet.map A_equiv.symm.toEmbedding
  -- Check upward-closedness of `good`.
  have hgood_mono : ∀ u v : History N, HistLE u v → u ∈ good → v ∈ good := by
    intro u v huv hu
    rw [Finset.mem_map_equiv] at hu ⊢
    simp only [openSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    change treeOpen n (encode n (u ∘ e'.symm)) = true at hu
    change treeOpen n (encode n (v ∘ e'.symm)) = true
    rw [treeOpen_encode_iff] at hu ⊢
    obtain ⟨leaf, hleaf⟩ := hu
    refine ⟨leaf, followsOpen_mono ?_ hleaf⟩
    intro w hw
    exact huv (e'.symm w) hw
  -- Key step: conditional Bernoulli(`p_n`) upper bound at step `m < N`.
  have hstep_upper : ∀ m < N, ∀ hist : History m,
      P.real {ω | observations X m ω = hist ∧ X m ω = true} ≤
        p_n * P.real {ω | observations X m ω = hist} := by
    intro m hm hist
    let w := W m
    have hw_e : w = e ⟨m, hm⟩ := hW_eq ⟨m, hm⟩
    let i := level n w
    let t := clock n w
    let g_r := timeGap n (i.val + 1)
    let g : ℝ≥0 := ⟨g_r, (time_gap_pos n _).le⟩
    let s : ℝ≥0 := endClock n w - fresh n w
    let c := amplitude n w
    let L_r := (frequency n i.val : ℝ)
    -- Time-order facts at node `w`.
    have hs_real : (s : ℝ) = (t : ℝ) + g_r - timeGap n i.val := by
      dsimp only [s]
      rw [NNReal.coe_sub (hfits_fresh w)]
      unfold endClock fresh
      dsimp only [t, g_r, i]
      push_cast
      rfl
    have hg_div64 : g_r ≤ timeGap n i.val / 64 := timeGap_step_le_div_sixty_four n i.val
    have hhi_pos : 0 < timeGap n i.val := time_gap_pos n i.val
    have hg_pos : 0 < g_r := time_gap_pos n (i.val + 1)
    have hst_real : (s : ℝ) < (t : ℝ) := by rw [hs_real]; linarith
    have hst : s < t := by exact_mod_cast hst_real
    have hs_before_win : (s : ℝ) ≤ (t : ℝ) - g_r := by rw [hs_real]; linarith
    -- Index types `J` (past observations + `B_i(s)`) and `K_idx` (fresh increments after `s`).
    let old (l : Fin m) : ℕ := m - 1 - l.val
    let PastIdx := Σ l : Fin m, Unit ⊕ RatWindow (clock n (W (old l)) : ℝ)
      (timeGap n ((level n (W (old l))).val + 1))
    let J := Option PastIdx
    let j_hist : J → Fin (dimension n)
      | none => i
      | some ⟨l, _⟩ => level n (W (old l))
    let u_hist : J → ℝ≥0
      | none => s
      | some ⟨l, Sum.inl ()⟩ => clock n (W (old l))
      | some ⟨_, Sum.inr q⟩ => (q.val : ℝ).toNNReal
    let K_idx := Unit ⊕ RatWindow (t : ℝ) g_r
    let r_inc : K_idx → ℝ≥0
      | Sum.inl () => t
      | Sum.inr q => (q.val : ℝ).toNNReal
    have hsr : ∀ r : K_idx, s ≤ r_inc r := by
      rintro (⟨⟩ | q)
      · exact hst.le
      · have hq0 : 0 ≤ (q.val : ℝ) := by exact_mod_cast q.property.1
        have hq_lo : (t : ℝ) - g_r < (q.val : ℝ) := by linarith [(abs_lt.mp q.property.2).1]
        change (s : ℝ) ≤ ((q.val : ℝ).toNNReal : ℝ)
        rw [Real.coe_toNNReal _ hq0]
        linarith
    have hearlier : ∀ k : J, j_hist k = i → u_hist k ≤ s := by
      rintro (_ | ⟨l, tag⟩) hsame
      · exact le_rfl
      · have hold_lt_m : old l < m := by dsimp [old]; have := l.isLt; omega
        have hold_lt_N : old l < N := hold_lt_m.trans hm
        have hW_old : W (old l) = e ⟨old l, hold_lt_N⟩ := hW_eq ⟨old l, hold_lt_N⟩
        have hprev : endClock n (W (old l)) ≤ s := by
          dsimp [s]
          rw [hW_old, hw_e]
          exact prev_end ⟨old l, hold_lt_N⟩ ⟨m, hm⟩ hold_lt_m
            (by simpa [j_hist, hW_old, hw_e, i, w] using hsame)
        rcases tag with ⟨⟩ | q
        · refine le_trans ?_ hprev
          unfold u_hist endClock
          exact le_self_add
        · refine le_trans ?_ hprev
          have hq0 : 0 ≤ (q.val : ℝ) := by exact_mod_cast q.property.1
          have hq_hi : (q.val : ℝ) < (clock n (W (old l)) : ℝ) +
              timeGap n ((level n (W (old l))).val + 1) := by
            linarith [(abs_lt.mp q.property.2).2]
          have hle_real : ((q.val : ℝ).toNNReal : ℝ) ≤ (endClock n (W (old l)) : ℝ) := by
            rw [Real.coe_toNNReal _ hq0]
            unfold endClock
            push_cast
            exact hq_hi.le
          exact_mod_cast hle_real
    let H : Ω → (J → ℝ) := fun ω k => B (j_hist k) (u_hist k) ω
    let Z : Ω → (K_idx → ℝ) := fun ω r => B i (r_inc r) ω - B i s ω
    have hmH : Measurable H := Measurable.of_eval fun _ => hM _ _
    have hmZ : Measurable Z := Measurable.of_eval fun _ => (hM _ _).sub (hM _ _)
    have hind_ZH : IndepFun Z H P :=
      indep_increment_family hB hI i r_inc j_hist u_hist hsr hearlier
    -- Reconstruct earlier node indicators from `H` and current indicator from `(H, Z)`.
    let E_past (l : Fin m) : Set (J → ℝ) :=
      let w_l := W (old l)
      let c_l := amplitude n w_l
      let K_l := (scaleK n : ℝ)
      let L_l := (frequency n (level n w_l).val : ℝ)
      {h | parityBit (c_l * h (some ⟨l, Sum.inl ()⟩)) = edgeBit n w_l ∨
           c_l * h (some ⟨l, Sum.inl ()⟩) ∈ nearLattice (5 / K_l) ∨
           ∃ q : RatWindow (clock n w_l : ℝ) (timeGap n ((level n w_l).val + 1)),
             1 / (K_l * L_l) < |h (some ⟨l, Sum.inr q⟩) - h (some ⟨l, Sum.inl ()⟩)|}
    let A_hist : Set (J → ℝ) := ⋂ l : Fin m, if hist l = true then E_past l else (E_past l)ᶜ
    have hA_meas : MeasurableSet A_hist := by
      have hEach (l : Fin m) : MeasurableSet (E_past l) := by
        let w_l := W (old l)
        let c_l := amplitude n w_l
        let K_l := (scaleK n : ℝ)
        let L_l := (frequency n (level n w_l).val : ℝ)
        have m_t : Measurable fun h : J → ℝ => h (some ⟨l, Sum.inl ()⟩) := measurable_pi_apply _
        let S1 : Set (J → ℝ) := {h | parityBit (c_l * h (some ⟨l, Sum.inl ()⟩)) = edgeBit n w_l}
        let S2 : Set (J → ℝ) := {h | c_l * h (some ⟨l, Sum.inl ()⟩) ∈ nearLattice (5 / K_l)}
        let S3 : Set (J → ℝ) := {h |
          ∃ q : RatWindow (clock n w_l : ℝ) (timeGap n ((level n w_l).val + 1)),
            1 / (K_l * L_l) < |h (some ⟨l, Sum.inr q⟩) - h (some ⟨l, Sum.inl ()⟩)|}
        have s1 : MeasurableSet S1 :=
          (measurableSet_singleton _).preimage (parityBit_meas.comp (measurable_const.mul m_t))
        have s2 : MeasurableSet S2 :=
          (nearLattice_measurable _).preimage (measurable_const.mul m_t)
        have s3 : MeasurableSet S3 := by
          have hs3_eq : S3 = ⋃ q : RatWindow (clock n w_l : ℝ) (timeGap n ((level n w_l).val + 1)),
              {h : J → ℝ | 1 / (K_l * L_l) < |h (some ⟨l, Sum.inr q⟩) - h (some ⟨l, Sum.inl ()⟩)|} := by
            ext h; simp [S3]
          rw [hs3_eq]
          refine MeasurableSet.iUnion fun q => ?_
          exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
            ((measurable_pi_apply _).sub m_t))
        have heq_set : E_past l = S1 ∪ (S2 ∪ S3) := by
          ext h; simp [E_past, w_l, c_l, K_l, L_l, S1, S2, S3]
        rw [heq_set]
        exact s1.union (s2.union s3)
      refine MeasurableSet.iInter fun l => ?_
      by_cases hl : hist l = true
      · simp [hl, hEach l]
      · simp [hl, (hEach l).compl]
    have hH_iff (ω : Ω) : H ω ∈ A_hist ↔ observations X m ω = hist := by
      simp only [A_hist, mem_iInter, funext_iff, obs_eval]
      refine forall_congr' fun l => ?_
      have hp_iff : H ω ∈ E_past l ↔ OpenEdgeProp B (W (old l)) ω := by
        simp [E_past, OpenEdgeProp, H, j_hist, u_hist, old]
      cases hl : hist l
      · simp [hp_iff, X, old, openEdge_eq_false_iff]
      · simp [hp_iff, X, old, openEdge_eq_true_iff]
    let S_cur : Set ((J → ℝ) × (K_idx → ℝ)) :=
      {pz | let phase_val := c * pz.1 none + c * pz.2 (Sum.inl ())
            parityBit phase_val = edgeBit n w ∨
            phase_val ∈ nearLattice (5 / K_r) ∨
            ∃ q : RatWindow (t : ℝ) g_r,
              1 / (K_r * L_r) < |pz.2 (Sum.inr q) - pz.2 (Sum.inl ())|}
    have hS_meas : MeasurableSet S_cur := by
      have m_ph : Measurable fun pz : (J → ℝ) × (K_idx → ℝ) =>
          c * pz.1 none + c * pz.2 (Sum.inl ()) :=
        (measurable_const.mul ((measurable_pi_apply none).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply (Sum.inl ())).comp measurable_snd))
      have s1 : MeasurableSet {pz : (J → ℝ) × (K_idx → ℝ) |
          parityBit (c * pz.1 none + c * pz.2 (Sum.inl ())) = edgeBit n w} :=
        (measurableSet_singleton _).preimage (parityBit_meas.comp m_ph)
      have s2 : MeasurableSet {pz : (J → ℝ) × (K_idx → ℝ) |
          c * pz.1 none + c * pz.2 (Sum.inl ()) ∈ nearLattice (5 / K_r)} :=
        (nearLattice_measurable _).preimage m_ph
      have s3 : MeasurableSet {pz : (J → ℝ) × (K_idx → ℝ) |
          ∃ q : RatWindow (t : ℝ) g_r,
            1 / (K_r * L_r) < |pz.2 (Sum.inr q) - pz.2 (Sum.inl ())|} := by
        rw [show {pz : (J → ℝ) × (K_idx → ℝ) | ∃ q : RatWindow (t : ℝ) g_r,
            1 / (K_r * L_r) < |pz.2 (Sum.inr q) - pz.2 (Sum.inl ())|} =
            ⋃ q : RatWindow (t : ℝ) g_r,
              {pz | 1 / (K_r * L_r) < |pz.2 (Sum.inr q) - pz.2 (Sum.inl ())|} by ext; simp]
        refine MeasurableSet.iUnion fun q => ?_
        exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (((measurable_pi_apply (Sum.inr q)).comp measurable_snd).sub
            ((measurable_pi_apply (Sum.inl ())).comp measurable_snd)))
      exact s1.union (s2.union s3)
    have hS_iff (ω : Ω) : (H ω, Z ω) ∈ S_cur ↔ X m ω = true := by
      have hph : c * H ω none + c * Z ω (Sum.inl ()) = c * B i t ω := by
        dsimp [H, Z, j_hist, u_hist, r_inc]; ring
      have hosc (q : RatWindow (t : ℝ) g_r) :
          Z ω (Sum.inr q) - Z ω (Sum.inl ()) = B i (q.val : ℝ).toNNReal ω - B i t ω := by
        dsimp [Z, r_inc]; ring
      dsimp only [X]
      rw [openEdge_eq_true_iff]
      simp [S_cur, hph, hosc, OpenEdgeProp, w, i, t, g_r, K_r, L_r, c]
    -- Bound the fiber probability `P.real {ω | (h, Z ω) ∈ S_cur} ≤ p_n` for any `h`.
    have hfiber : ∀ h ∈ A_hist, P.real {ω | (h, Z ω) ∈ S_cur} ≤ p_n := by
      intro h _
      let μ_h := c * h none
      let D_inc : Ω → ℝ := fun ω => c * (B i t ω - B i s ω)
      let v : ℝ≥0 := NNReal.mk (c ^ 2) (sq_nonneg c) * nndist (t : ℝ) (s : ℝ)
      have hc_pos : 0 < c := by
        dsimp [c, amplitude]
        have hf_pos : (0 : ℝ) < frequency n i.val := by exact_mod_cast frequency_pos n i.val
        have ht_pos : (0 : ℝ) < t := by change 0 < wordTime n w; linarith [(word_time_bounds n w).1]
        exact div_pos hf_pos (Real.sqrt_pos.mpr ht_pos)
      have hv_ge_K2 : K_r ^ 2 ≤ (v : ℝ) := by
        have ht_pos : 0 < (t : ℝ) := by change 0 < wordTime n w; linarith [(word_time_bounds n w).1]
        have ht_half : (t : ℝ) ≤ 1 / 2 := by change wordTime n w ≤ 1 / 2; linarith [(word_time_bounds n w).2]
        have hnndist : (nndist (t : ℝ) (s : ℝ) : ℝ) = (t : ℝ) - (s : ℝ) := by
          rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst_real.le)]
        have hgap_half : timeGap n i.val / 2 ≤ (t : ℝ) - (s : ℝ) := by
          rw [hs_real]; linarith
        change K_r ^ 2 ≤ c ^ 2 * (nndist (t : ℝ) (s : ℝ) : ℝ)
        rw [hnndist]
        dsimp [c, amplitude]
        rw [div_pow, Real.sq_sqrt ht_pos.le, div_mul_eq_mul_div, le_div_iff₀ ht_pos]
        have hfreq := exact_frequency n i.val
        change L_r ^ 2 * timeGap n i.val = K_r ^ 2 at hfreq
        have h1 : (frequency n i.val : ℝ) ^ 2 * (timeGap n i.val / 2) ≤
            (frequency n i.val : ℝ) ^ 2 * ((t : ℝ) - (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hgap_half (sq_nonneg _)
        have h2 : K_r ^ 2 * (t : ℝ) ≤ K_r ^ 2 * (1 / 2) :=
          mul_le_mul_of_nonneg_left ht_half (sq_nonneg K_r)
        dsimp [L_r] at hfreq
        linarith
      have hv_pos : 0 < v := by
        exact_mod_cast lt_of_lt_of_le (sq_pos_of_pos hKpos) hv_ge_K2
      have h0 : HasLaw D_inc (gaussianReal 0 v) P := by
        simpa [D_inc, v] using gaussianReal_const_mul ((hB i).toIsPreBrownianReal.hasLaw_sub t s) c
      -- Helper translating `P.real {ω | μ_h + D_inc ω ∈ T}` to `(gaussianReal μ_h v).real T`.
      have hshift_eq : ∀ {T : Set ℝ}, MeasurableSet T →
          P.real {ω | μ_h + D_inc ω ∈ T} = (gaussianReal μ_h v).real T := by
        intro T hT
        let T' : Set ℝ := (fun y : ℝ => μ_h + y) ⁻¹' T
        have hT' : MeasurableSet T' := hT.preimage (by fun_prop)
        have hm := h0.measureReal_eq (p := fun y => y ∈ T') hT'
        change P.real {ω | μ_h + D_inc ω ∈ T} = (gaussianReal 0 v).real T' at hm
        rw [hm, ← zero_add μ_h, ← gaussianReal_map_const_add (μ := 0) (v := v) μ_h,
          map_measureReal_apply (by fun_prop) hT]
      -- 1. Parity term `≤ 1/2 + 1/(2 K_r)`.
      let E1 : Set Ω := {ω | parityBit (μ_h + D_inc ω) = edgeBit n w}
      have hE1 : P.real E1 ≤ 1 / 2 + 1 / (2 * K_r) := by
        have hpar := gaussian_parity (m := μ_h) hv_pos
        have hpeak := peak_at_scale hKpos hv_ge_K2
        have hhalf_peak : (Real.sqrt (2 * π * v))⁻¹ / 2 ≤ 1 / (2 * K_r) := by
          rw [show (1 : ℝ) / (2 * K_r) = (1 / K_r) / 2 by ring]
          linarith
        cases heb : edgeBit n w
        · have hset : E1 = {ω | μ_h + D_inc ω ∈ evenPhaseᶜ} := by
            ext ω; simp [E1, heb, parityBit]
          rw [hset, hshift_eq evenPhase_measurable.compl]
          have hcompl := measureReal_add_measureReal_compl (μ := gaussianReal μ_h v) evenPhase_measurable
          rw [probReal_univ] at hcompl
          have hlo := (abs_le.mp hpar).1
          linarith
        · have hset : E1 = {ω | μ_h + D_inc ω ∈ evenPhase} := by
            ext ω; simp [E1, heb, parityBit]
          rw [hset, hshift_eq evenPhase_measurable]
          have hhi := (abs_le.mp hpar).2
          linarith
      -- 2. Near-integer cushion term `≤ 17 / K_r`.
      let E2 : Set Ω := {ω | μ_h + D_inc ω ∈ nearLattice (5 / K_r)}
      have hE2 : P.real E2 ≤ 17 / K_r := by
        obtain ⟨N_lat, hN_pos, hN_scale⟩ := lattice_scale_grid n
        dsimp [E2]
        rw [hshift_eq (nearLattice_measurable (5 / K_r))]
        exact near_at_scale hN_pos hN_scale hv_ge_K2
      -- 3. Local oscillation term `≤ 8 / K_r^2 ≤ 1 / (8 K_r)`.
      let E3 : Set Ω := {ω | ∃ u : ℝ≥0, t - g ≤ u ∧ u ≤ t + g ∧
        1 / (K_r * L_r) < |B i u ω - B i t ω|}
      have hE3 : P.real E3 ≤ 1 / (8 * K_r) := by
        let K_nn : ℝ≥0 := scaleK n
        let L_nn : ℝ≥0 := frequency n i.val
        have pk : 0 < K_nn := Nat.cast_pos.mpr (scaleK_pos n)
        have pl : 0 < L_nn := Nat.cast_pos.mpr (frequency_pos n i.val)
        have pt : 0 < t := by change 0 < wordTime n w; linarith [(word_time_bounds n w).1]
        have gt : g ≤ t := by
          change timeGap n _ ≤ wordTime n w
          linarith [gap_initial n (i.val + 1), (word_time_bounds n w).1]
        have t1 : (t : ℝ) ≤ 1 := by change wordTime n w ≤ 1; linarith [(word_time_bounds n w).2]
        obtain ⟨N_lat, hN_pos, hN_scale⟩ := lattice_scale_grid n
        have hlarge : K_nn ≤ L_nn := Nat.cast_le.mpr (scaleK_le_frequency n i.val)
        obtain ⟨_, _, osc⟩ := probability_node_exception (hB i) (hM i) t g K_nn L_nn
          pk pl pt gt t1 N_lat hN_pos hN_scale hlarge
        have hosc_eq : 8 * (g : ℝ) * (K_r * L_r) ^ 2 = 8 / K_r ^ 2 := by
          have hg_coe : (g : ℝ) = timeGap n (i.val + 1) := rfl
          calc 8 * (g : ℝ) * (K_r * L_r) ^ 2
              = 8 * (timeGap n (i.val + 1) * (K_r * L_r) ^ 2) := by rw [hg_coe]; ring
            _ = 8 * K_r⁻¹ ^ 2 := by rw [oscillation_scale_riccati hric n i.val]
            _ = 8 / K_r ^ 2 := by rw [inv_pow]; ring
        have h8_le : 8 / K_r ^ 2 ≤ 1 / (8 * K_r) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hK64, hKpos]
        exact osc.trans (hosc_eq.le.trans h8_le)
      -- Inclusion `{ω | (h, Z ω) ∈ S_cur} ⊆ (E1 ∪ E2) ∪ E3`.
      have hincl : {ω | (h, Z ω) ∈ S_cur} ⊆ (E1 ∪ E2) ∪ E3 := by
        intro ω hω
        rcases hω with h1 | h2 | ⟨q, hq⟩
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · right
          have hq0 : 0 ≤ (q.val : ℝ) := by exact_mod_cast q.property.1
          have hq_close := abs_lt.mp q.property.2
          refine ⟨(q.val : ℝ).toNNReal, ?_, ?_, ?_⟩
          · apply tsub_le_iff_right.mpr
            change (t : ℝ) ≤ ((q.val : ℝ).toNNReal : ℝ) + g_r
            rw [Real.coe_toNNReal _ hq0]; linarith only [hq_close.1]
          · change ((q.val : ℝ).toNNReal : ℝ) ≤ (t : ℝ) + g_r
            rw [Real.coe_toNNReal _ hq0]; linarith only [hq_close.2]
          · have hdiff : Z ω (Sum.inr q) - Z ω (Sum.inl ()) =
                B i (q.val : ℝ).toNNReal ω - B i t ω := by dsimp [Z, r_inc]; ring
            rwa [← hdiff]
      have hunion := (measureReal_mono hincl).trans ((measureReal_union_le _ _).trans
        (add_le_add ((measureReal_union_le _ _).trans (add_le_add hE1 hE2)) hE3))
      refine hunion.trans ?_
      dsimp only [p_n]
      have hsum : 1 / 2 + 1 / (2 * K_r) + 17 / K_r + 1 / (8 * K_r) = 1 / 2 + (141 / 8) / K_r := by
        field_simp [hKpos.ne']; ring
      rw [hsum]
      have h141 : (141 / 8 : ℝ) / K_r ≤ 18 / K_r :=
        div_le_div_of_nonneg_right (by norm_num) hKpos.le
      linarith only [h141]
    have hupper := history_upper hmH hmZ hind_ZH.symm hA_meas hS_meas hp0 hfiber
    have hsetL : {ω | H ω ∈ A_hist ∧ (H ω, Z ω) ∈ S_cur} =
        {ω | observations X m ω = hist ∧ X m ω = true} := by
      ext ω; simp [hH_iff, hS_iff]
    have hsetR : H ⁻¹' A_hist = {ω | observations X m ω = hist} := by
      ext ω; exact hH_iff ω
    rwa [hsetL, hsetR] at hupper
  -- Assemble via `observed_monotone_comparison` and `ordered_open_riccati`.
  have hcomp := observed_monotone_comparison X hX_meas N hp0 hp1 hstep_upper good hgood_mono
  have hrearr (ω : Ω) : A_equiv (observations X N ω) = encode n (fun w => openEdge B w ω) := by
    change encode n ((e'.arrowCongr (Equiv.refl Bool)) (observations X N ω)) = _
    apply congrArg (encode n); funext w
    obtain ⟨k, rfl⟩ := e'.surjective w
    change observations X N ω (e'.symm (e' k)) = openEdge B (e' k) ω
    rw [Equiv.symm_apply_apply, obs_eval]
    have ix : N - 1 - k.val = (Fin.rev k).val := by simp only [Fin.val_rev]; omega
    rw [ix]
    change openEdge B (W (Fin.rev k).val) ω = _
    rw [hW_eq]; rfl
  have hsets : {ω | observations X N ω ∈ good} =
      {ω | ∃ v : Fin n → Bool, followsOpen n (fun w => openEdge B w ω) v} := by
    ext ω
    change observations X N ω ∈ openSet.map A_equiv.symm.toEmbedding ↔ _
    rw [Finset.mem_map_equiv, Equiv.symm_symm, hrearr]
    simp only [openSet, Finset.mem_filter, Finset.mem_univ, true_and, treeOpen_encode_iff, mem_ofPred_eq]
  rw [hsets, ordered_open_riccati p_n n N e'] at hcomp
  exact hcomp

end HallTree
