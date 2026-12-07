import TreeWords
import PrefixWords
noncomputable section
open Finset MeasureTheory Set HallCaps HallSigns
namespace HallTree

set_option linter.concreteInstances false

/-- Exact filtration Riccati recursion `q_0^* = 1`, `q_{m+1}^* = 2 p q_m^* - p^2 (q_m^*)^2`. -/
def riccatiSurvival (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => 2 * p * riccatiSurvival p m - p ^ 2 * (riccatiSurvival p m) ^ 2

theorem riccatiSurvival_succ_compl (p : ℝ) (m : ℕ) :
    riccatiSurvival p (m + 1) = 1 - (1 - p * riccatiSurvival p m) ^ 2 := by
  simp only [riccatiSurvival]; ring

theorem riccatiSurvival_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    0 < riccatiSurvival p m ∧ riccatiSurvival p m ≤ 1 := by
  induction m with
  | zero => norm_num [riccatiSurvival]
  | succ m ih =>
    obtain ⟨hq0, hq1⟩ := ih
    have hpq0 : 0 < p * riccatiSurvival p m := mul_pos hp0 hq0
    have hpq1 : p * riccatiSurvival p m < 1 := by
      calc p * riccatiSurvival p m ≤ p * 1 := mul_le_mul_of_nonneg_left hq1 hp0.le
        _ < 1 := by linarith
    constructor
    · simp only [riccatiSurvival]
      nlinarith
    · rw [riccatiSurvival_succ_compl]
      nlinarith [sq_nonneg (1 - p * riccatiSurvival p m)]

/-- Closed-form upper bound `q_m^* ≤ (4 / (m + 4)) · (2p)^m` via reciprocal iteration. -/
theorem riccati_survival_bound {p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p < 1) (m : ℕ) :
    riccatiSurvival p m ≤ (4 / ((m : ℝ) + 4)) * (2 * p) ^ m := by
  have hp0 : 0 < p := by linarith
  have h2p1 : 1 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by linarith
  have inv_lb : ∀ k : ℕ, (2 * p)⁻¹ ^ k * (1 + (k : ℝ) / 4) ≤ (riccatiSurvival p k)⁻¹ := by
    intro k
    induction k with
    | zero => norm_num [riccatiSurvival]
    | succ k ih =>
      let q := riccatiSurvival p k
      obtain ⟨hq0, hq1⟩ := riccatiSurvival_bounds hp0 hp1 k
      have hq_pos : 0 < q := hq0
      have hpq_lt : p * q < 1 := by
        calc p * q ≤ p * 1 := mul_le_mul_of_nonneg_left hq1 hp0.le
          _ < 1 := by linarith
      have hstep : (2 * p)⁻¹ * q⁻¹ + 1 / 4 ≤ (riccatiSurvival p (k + 1))⁻¹ := by
        have hrec : riccatiSurvival p (k + 1) = 2 * p * q * (1 - p * q / 2) := by
          simp only [riccatiSurvival]; dsimp only [q]; ring
        have hden1 : 0 < 2 * p * q := by positivity
        have hden2 : 0 < 1 - p * q / 2 := by linarith
        have hlhs_eq : (2 * p)⁻¹ * q⁻¹ + 1 / 4 = (1 + p * q / 2) / (2 * p * q) := by
          field_simp [hp0.ne', hq_pos.ne']; ring
        rw [hlhs_eq, hrec, ← one_div, div_le_div_iff₀ hden1 (mul_pos hden1 hden2)]
        nlinarith [sq_nonneg (p * q / 2)]
      have hpow_le_one : (2 * p)⁻¹ ^ (k + 1) ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        exact inv_le_one_of_one_le₀ h2p1
      have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ (2 * p)⁻¹ by positivity)
      calc (2 * p)⁻¹ ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) / 4)
          = (2 * p)⁻¹ * ((2 * p)⁻¹ ^ k * (1 + (k : ℝ) / 4)) + (2 * p)⁻¹ ^ (k + 1) / 4 := by
              push_cast; rw [pow_succ']; ring
        _ ≤ (2 * p)⁻¹ * q⁻¹ + 1 / 4 := by linarith
        _ ≤ (riccatiSurvival p (k + 1))⁻¹ := hstep
  have hqm := (riccatiSurvival_bounds hp0 hp1 m).1
  have hm4 : 0 < (m : ℝ) + 4 := by positivity
  have hinv := inv_lb m
  have hlhs_pos : 0 < (2 * p)⁻¹ ^ m * (1 + (m : ℝ) / 4) := by positivity
  have hle : riccatiSurvival p m ≤ ((2 * p)⁻¹ ^ m * (1 + (m : ℝ) / 4))⁻¹ :=
    (le_inv_comm₀ hlhs_pos hqm).mp hinv
  refine hle.trans_eq ?_
  rw [inv_pow]
  field_simp [h2p0.ne', hm4.ne']
  ring

/-- Incoming Boolean edge label of a tree node `w`. -/
def edgeBit : (n : ℕ) → Node n → Bool
  | 0, w => nomatch w
  | _ + 1, (b, none) => b
  | n + 1, (_, some t) => edgeBit n t

theorem edgeBit_nodePrefix [HallGrid.ExtraDimensions] (n : ℕ) (v : Fin n → Bool) (i : Fin n) :
    edgeBit n (nodePrefix n v i) = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (Fin.tail v) j

/-- Path survival predicate when each node carries a Boolean open-edge indicator. -/
def followsOpen : (n : ℕ) → (Node n → Bool) → (Fin n → Bool) → Prop
  | 0, _, _ => True
  | n + 1, f, v => f (v 0, none) = true ∧ followsOpen n (fun t => f (v 0, some t)) (Fin.tail v)

theorem followsOpen_mono {n : ℕ} {f g : Node n → Bool}
    (hfg : ∀ w, f w = true → g w = true) {v : Fin n → Bool}
    (hf : followsOpen n f v) : followsOpen n g v := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨hfg _ hf.1, ih (fun t ht => hfg _ ht) hf.2⟩

/-- Computable Boolean survival check directly on `Node n → Bool`. -/
def nodeTreeOpen : (n : ℕ) → (Node n → Bool) → Bool
  | 0, _ => true
  | n + 1, f =>
      (f (false, none) && nodeTreeOpen n (fun t => f (false, some t))) ||
      (f (true, none) && nodeTreeOpen n (fun t => f (true, some t)))

theorem nodeTreeOpen_iff (n : ℕ) (f : Node n → Bool) :
    nodeTreeOpen n f = true ↔ ∃ v : Fin n → Bool, followsOpen n f v := by
  induction n with
  | zero =>
    constructor
    · intro _; exact ⟨fun j => j.elim0, True.intro⟩
    · intro _; rfl
  | succ n ih =>
    change ((f (false, none) && nodeTreeOpen n (fun t => f (false, some t))) ||
      (f (true, none) && nodeTreeOpen n (fun t => f (true, some t)))) = true ↔ _
    simp only [Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (⟨h, v, hv⟩ | ⟨h, v, hv⟩)
      · exact ⟨Fin.cons false v, by simpa [followsOpen] using And.intro h hv⟩
      · exact ⟨Fin.cons true v, by simpa [followsOpen] using And.intro h hv⟩
    · rintro ⟨v, h, hv⟩
      cases e : v 0
      · left; exact ⟨by simpa [e] using h, Fin.tail v, by simpa [e] using hv⟩
      · right; exact ⟨by simpa [e] using h, Fin.tail v, by simpa [e] using hv⟩

/-- Keep `treeOpen` on `TreeAssignment n` as `nodeTreeOpen n ∘ decode n` for compatibility. -/
def treeOpen (n : ℕ) (a : TreeAssignment n) : Bool :=
  nodeTreeOpen n (decode n a)

theorem treeOpen_encode_iff (n : ℕ) (f : Node n → Bool) :
    treeOpen n (encode n f) = true ↔ ∃ v : Fin n → Bool, followsOpen n f v := by
  rw [treeOpen, decode_encode, nodeTreeOpen_iff]

/-- Coordinatewise monotonicity relation on `History m`. -/
def HistLE {m : ℕ} (u v : History m) : Prop :=
  ∀ k : Fin m, u k = true → v k = true

private theorem histLE_false_true {m : ℕ} (w : History m) :
    HistLE (Fin.cons false w) (Fin.cons true w) := by
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · intro hk; simp at hk
  · intro hk; simpa using hk

private theorem histLE_cons {m : ℕ} (b : Bool) {u v : History m} (h : HistLE u v) :
    HistLE (Fin.cons b u) (Fin.cons b v) := by
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · intro hk; simpa using hk
  · intro hk; exact h j (by simpa using hk)

/-- Product Bernoulli(`p`) weight on `History m`. -/
def bernWeight (p : ℝ) (m : ℕ) (w : History m) : ℝ :=
  ∏ k : Fin m, (if w k then p else 1 - p)

private theorem bernWeight_zero (p : ℝ) (w : History 0) : bernWeight p 0 w = 1 := by
  simp [bernWeight]

private theorem bernWeight_cons (p : ℝ) (m : ℕ) (b : Bool) (w : History m) :
    bernWeight p (m + 1) (Fin.cons b w) = (if b then p else 1 - p) * bernWeight p m w := by
  simp [bernWeight, Fin.prod_univ_succ]

private theorem sum_children_hist {m : ℕ} (f : History (m + 1) → ℝ) :
    ∑ w : History (m + 1), f w =
      ∑ w : History m, (f (Fin.cons false w) + f (Fin.cons true w)) := by
  have he := (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp f
  rw [← he, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.consEquiv_apply, Finset.sum_add_distrib]
  ring

/-- One-sided stochastic domination of a sequential Boolean process by i.i.d. Bernoulli(`p`)
on any upward-closed function. -/
theorem monotone_bernoulli_comparison (P_mass : (m : ℕ) → History m → ℝ) (N : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (initial : ∀ w, P_mass 0 w = 1)
    (_nonneg : ∀ m ≤ N, ∀ w, 0 ≤ P_mass m w)
    (split : ∀ m < N, ∀ w, P_mass (m + 1) (Fin.cons false w) + P_mass (m + 1) (Fin.cons true w) = P_mass m w)
    (upper : ∀ m < N, ∀ w, P_mass (m + 1) (Fin.cons true w) ≤ p * P_mass m w)
    (f : History N → ℝ) (hf_mono : ∀ u v, HistLE u v → f u ≤ f v) :
    ∑ w : History N, P_mass N w * f w ≤ ∑ w : History N, bernWeight p N w * f w := by
  have step : ∀ m ≤ N, ∀ g : History m → ℝ,
      (∀ u v, HistLE u v → g u ≤ g v) →
      ∑ w : History m, P_mass m w * g w ≤ ∑ w : History m, bernWeight p m w * g w := by
    intro m
    induction m with
    | zero =>
      intro _ g _
      simp [initial, bernWeight_zero]
    | succ m ih =>
      intro hm g hg
      let g' : History m → ℝ := fun w =>
        (1 - p) * g (Fin.cons false w) + p * g (Fin.cons true w)
      have hg' : ∀ u v, HistLE u v → g' u ≤ g' v := by
        intro u v huv
        have h0 := hg _ _ (histLE_cons false huv)
        have h1 := hg _ _ (histLE_cons true huv)
        dsimp only [g']
        nlinarith
      have local_le (w : History m) :
          P_mass (m + 1) (Fin.cons false w) * g (Fin.cons false w) +
            P_mass (m + 1) (Fin.cons true w) * g (Fin.cons true w) ≤
          P_mass m w * g' w := by
        have hsp := split m (by omega) w
        have hup := upper m (by omega) w
        have hinc := hg _ _ (histLE_false_true w)
        have h0 : P_mass (m + 1) (Fin.cons false w) = P_mass m w - P_mass (m + 1) (Fin.cons true w) := by
          linarith
        have hprod_nn : 0 ≤ (p * P_mass m w - P_mass (m + 1) (Fin.cons true w)) *
            (g (Fin.cons true w) - g (Fin.cons false w)) :=
          mul_nonneg (sub_nonneg.mpr hup) (sub_nonneg.mpr hinc)
        have hid : P_mass (m + 1) (Fin.cons false w) * g (Fin.cons false w) +
            P_mass (m + 1) (Fin.cons true w) * g (Fin.cons true w) =
            P_mass m w * g' w -
              (p * P_mass m w - P_mass (m + 1) (Fin.cons true w)) *
                (g (Fin.cons true w) - g (Fin.cons false w)) := by
          rw [h0]; dsimp only [g']; ring
        linarith
      rw [sum_children_hist, sum_children_hist]
      refine (Finset.sum_le_sum fun w _ => local_le w).trans ?_
      refine (ih (by omega) g' hg').trans_eq ?_
      apply Finset.sum_congr rfl
      intro w _
      rw [bernWeight_cons, bernWeight_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, g']
      ring
  exact step N le_rfl f hf_mono

/-- Measure-level monotone Bernoulli(`p`) comparison for observed Boolean histories. -/
theorem observed_monotone_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → Bool) (hX : ∀ m, Measurable (X m))
    (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (upper : ∀ m < N, ∀ w : History m,
      P.real {ω | observations X m ω = w ∧ X m ω = true} ≤
        p * P.real {ω | observations X m ω = w})
    (E : Finset (History N)) (hE_mono : ∀ u v, HistLE u v → u ∈ E → v ∈ E) :
    P.real {ω | observations X N ω ∈ E} ≤
      ∑ w ∈ E, bernWeight p N w := by
  classical
  let A (m : ℕ) (w : History m) : Set Ω := {ω | observations X m ω = w}
  have meas (m : ℕ) (w : History m) : MeasurableSet (A m w) := by
    have hm_obs : ∀ k, Measurable (observations X k) := by
      intro k
      induction k with
      | zero => exact measurable_const
      | succ k ih =>
        apply Measurable.of_eval
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [observations] using hX k
        · simpa [observations, Function.comp_def] using (measurable_pi_apply j).comp ih
    exact (measurableSet_singleton w).preimage (hm_obs m)
  have cons_eq (m : ℕ) (b : Bool) (w : History m) :
      A (m + 1) (Fin.cons b w) = {ω | observations X m ω = w ∧ X m ω = b} := by
    ext ω; simp only [A, observations, mem_ofPred_eq, Fin.cons_inj]; tauto
  have split (m : ℕ) (w : History m) :
      P.real (A (m + 1) (Fin.cons false w)) + P.real (A (m + 1) (Fin.cons true w)) = P.real (A m w) := by
    have hdisj : Disjoint (A (m + 1) (Fin.cons false w)) (A (m + 1) (Fin.cons true w)) := by
      rw [cons_eq, cons_eq]; exact Set.disjoint_left.mpr (fun ω a b => by simp_all)
    rw [← measureReal_union hdisj (meas _ _), cons_eq, cons_eq]
    congr 1; ext ω; cases e : X m ω <;> simp [A, e]
  let f : History N → ℝ := fun w => if w ∈ E then 1 else 0
  have hf_mono : ∀ u v, HistLE u v → f u ≤ f v := by
    intro u v huv
    dsimp only [f]
    split_ifs with hu hv
    · norm_num
    · exact absurd (hE_mono u v huv hu) hv
    · norm_num
    · norm_num
  have hcomp := monotone_bernoulli_comparison (fun m w => P.real (A m w)) N hp0 hp1
    (by intro w; rw [show A 0 w = Set.univ from Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _), probReal_univ])
    (fun _ _ _ => measureReal_nonneg)
    (fun m _ => split m)
    (by intro m hm w; rw [cons_eq]; exact upper m hm w)
    f hf_mono
  have hsets : {ω | observations X N ω ∈ E} = ⋃ w ∈ E, A N w := by ext ω; simp [A]
  have hlhs : ∑ w ∈ E, P.real (A N w) = ∑ w : History N, P.real (A N w) * f w := by
    simp [f, Finset.sum_ite_mem]
  have hrhs : ∑ w : History N, bernWeight p N w * f w = ∑ w ∈ E, bernWeight p N w := by
    simp [f, Finset.sum_ite_mem]
  rw [hsets, measureReal_biUnion_finset]
  · linarith
  · intro i _ j _ ne
    exact Set.disjoint_left.mpr (fun _ hi hj => ne (hi.symm.trans hj))
  · exact fun w _ => meas _ _

/-- Product Bernoulli(`p`) weight directly on `Node n → Bool`. -/
def nodeBernWeight (p : ℝ) (n : ℕ) (x : Node n → Bool) : ℝ :=
  ∏ w : Node n, (if x w then p else 1 - p)

/-- Bijection splitting `Node (n + 1) → Bool` into its left and right `(Bool × (Node n → Bool))` subtrees. -/
private def splitNodeAssign (n : ℕ) :
    (Node (n + 1) → Bool) ≃ (Bool × (Node n → Bool)) × (Bool × (Node n → Bool)) where
  toFun x := ((x (false, none), fun t => x (false, some t)),
              (x (true, none), fun t => x (true, some t)))
  invFun q := fun
    | (false, none) => q.1.1
    | (false, some t) => q.1.2 t
    | (true, none) => q.2.1
    | (true, some t) => q.2.2 t
  left_inv x := by
    funext w
    rcases w with ⟨(_ | _), (_ | t)⟩ <;> rfl
  right_inv q := by
    rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rfl

open scoped Classical in
private theorem nodeBernWeight_split (p : ℝ) (n : ℕ)
    (q : (Bool × (Node n → Bool)) × (Bool × (Node n → Bool))) :
    nodeBernWeight p (n + 1) ((splitNodeAssign n).symm q) =
      ((if q.1.1 then p else 1 - p) * nodeBernWeight p n q.1.2) *
      ((if q.2.1 then p else 1 - p) * nodeBernWeight p n q.2.2) := by
  rcases q with ⟨⟨bL, xL⟩, ⟨bR, xR⟩⟩
  let eNode : Bool × Option (Node n) ≃ Node (n + 1) := Equiv.refl _
  have h1 : (splitNodeAssign n).symm ((bL, xL), (bR, xR)) (eNode (true, none)) = bR := rfl
  have h2 (t : Node n) : (splitNodeAssign n).symm ((bL, xL), (bR, xR)) (eNode (true, some t)) = xR t := rfl
  have h3 : (splitNodeAssign n).symm ((bL, xL), (bR, xR)) (eNode (false, none)) = bL := rfl
  have h4 (t : Node n) : (splitNodeAssign n).symm ((bL, xL), (bR, xR)) (eNode (false, some t)) = xL t := rfl
  rw [nodeBernWeight, ← eNode.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool,
    Fintype.prod_option, Fintype.prod_option]
  simp only [h1, h2, h3, h4]
  have hR : (∏ x : Node n, (if xR x = true then p else 1 - p)) = nodeBernWeight p n xR := by
    unfold nodeBernWeight; congr
  have hL : (∏ x : Node n, (if xL x = true then p else 1 - p)) = nodeBernWeight p n xL := by
    unfold nodeBernWeight; congr
  rw [hR, hL]
  ring

open scoped Classical in
private theorem sum_nodeBernWeight_eq_one (p : ℝ) (n : ℕ) :
    ∑ x : Node n → Bool, nodeBernWeight p n x = 1 := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Node 0 → Bool)) = {fun w => w.elim} := by
      ext x; simp; funext w; exact w.elim
    have h0 : nodeBernWeight p 0 (fun w => w.elim) = 1 := by
      change (∏ w : Empty, (if w.elim then p else 1 - p)) = 1
      simp
    rw [huniv, Finset.sum_singleton, h0]
  | succ n ih =>
    rw [← (splitNodeAssign n).symm.sum_comp]
    simp_rw [nodeBernWeight_split]
    rw [Fintype.sum_prod_type]
    have hbranch : ∑ bx : Bool × (Node n → Bool),
        (if bx.1 then p else 1 - p) * nodeBernWeight p n bx.2 = 1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, ih]
      ring
    calc ∑ bxL : Bool × (Node n → Bool), ∑ bxR : Bool × (Node n → Bool),
          ((if bxL.1 then p else 1 - p) * nodeBernWeight p n bxL.2) *
          ((if bxR.1 then p else 1 - p) * nodeBernWeight p n bxR.2)
        = (∑ bxL : Bool × (Node n → Bool), (if bxL.1 then p else 1 - p) * nodeBernWeight p n bxL.2) *
          (∑ bxR : Bool × (Node n → Bool), (if bxR.1 then p else 1 - p) * nodeBernWeight p n bxR.2) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro bxL _; rw [← Finset.mul_sum]
      _ = 1 := by rw [hbranch, mul_one]

open scoped Classical in
theorem sum_nodeBernWeight_open_eq_riccati (p : ℝ) (n : ℕ) :
    ∑ x : Node n → Bool, nodeBernWeight p n x * (if nodeTreeOpen n x then 1 else 0) =
      riccatiSurvival p n := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Node 0 → Bool)) = {fun w => w.elim} := by
      ext x; simp; funext w; exact w.elim
    have h0 : nodeBernWeight p 0 (fun w => w.elim) = 1 := by
      change (∏ w : Empty, (if w.elim then p else 1 - p)) = 1
      simp
    rw [huniv, Finset.sum_singleton, h0]
    simp [nodeTreeOpen, riccatiSurvival]
  | succ n ih =>
    let ind (b : Bool) : ℝ := if b then 1 else 0
    have bool_id (bL cL bR cR : Bool) :
        ind ((bL && cL) || (bR && cR)) = 1 - (1 - ind bL * ind cL) * (1 - ind bR * ind cR) := by
      cases bL <;> cases cL <;> cases bR <;> cases cR <;> norm_num [ind]
    have hbranch : ∑ bx : Bool × (Node n → Bool),
        (if bx.1 then p else 1 - p) * nodeBernWeight p n bx.2 *
          (1 - ind bx.1 * ind (nodeTreeOpen n bx.2)) =
        1 - p * riccatiSurvival p n := by
      have htot : ∑ bx : Bool × (Node n → Bool),
          (if bx.1 then p else 1 - p) * nodeBernWeight p n bx.2 = 1 := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, sum_nodeBernWeight_eq_one]
        ring
      have hhit : ∑ bx : Bool × (Node n → Bool),
          (if bx.1 then p else 1 - p) * nodeBernWeight p n bx.2 *
            (ind bx.1 * ind (nodeTreeOpen n bx.2)) =
          p * riccatiSurvival p n := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [ind, ↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, one_mul]
        calc ∑ sub : Node n → Bool,
              p * nodeBernWeight p n sub * (if nodeTreeOpen n sub = true then 1 else 0)
            = p * ∑ sub : Node n → Bool,
                nodeBernWeight p n sub * (if nodeTreeOpen n sub = true then 1 else 0) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro sub _; ring
          _ = p * riccatiSurvival p n := by rw [ih]
      calc ∑ bx : Bool × (Node n → Bool),
            (if bx.1 then p else 1 - p) * nodeBernWeight p n bx.2 *
              (1 - ind bx.1 * ind (nodeTreeOpen n bx.2))
          = (∑ bx : Bool × (Node n → Bool), (if bx.1 then p else 1 - p) * nodeBernWeight p n bx.2) -
            (∑ bx : Bool × (Node n → Bool),
              (if bx.1 then p else 1 - p) * nodeBernWeight p n bx.2 *
                (ind bx.1 * ind (nodeTreeOpen n bx.2))) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro bx _; ring
        _ = 1 - p * riccatiSurvival p n := by rw [htot, hhit]
    change ∑ x : Node (n + 1) → Bool, nodeBernWeight p (n + 1) x * ind (nodeTreeOpen (n + 1) x) =
      riccatiSurvival p (n + 1)
    have hcomp_sum :
        ∑ x : Node (n + 1) → Bool, nodeBernWeight p (n + 1) x * ind (nodeTreeOpen (n + 1) x) =
        (∑ x : Node (n + 1) → Bool, nodeBernWeight p (n + 1) x) -
        ∑ q : (Bool × (Node n → Bool)) × (Bool × (Node n → Bool)),
          ((if q.1.1 then p else 1 - p) * nodeBernWeight p n q.1.2 *
            (1 - ind q.1.1 * ind (nodeTreeOpen n q.1.2))) *
          ((if q.2.1 then p else 1 - p) * nodeBernWeight p n q.2.2 *
            (1 - ind q.2.1 * ind (nodeTreeOpen n q.2.2))) := by
      rw [← (splitNodeAssign n).symm.sum_comp (fun x => nodeBernWeight p (n + 1) x * ind (nodeTreeOpen (n + 1) x)),
          ← (splitNodeAssign n).symm.sum_comp (fun x => nodeBernWeight p (n + 1) x),
          ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      rintro ⟨⟨bL, xL⟩, ⟨bR, xR⟩⟩ _
      have hopen : nodeTreeOpen (n + 1) ((splitNodeAssign n).symm ((bL, xL), (bR, xR))) =
          ((bL && nodeTreeOpen n xL) || (bR && nodeTreeOpen n xR)) := rfl
      rw [nodeBernWeight_split, hopen, bool_id]
      ring
    rw [hcomp_sum, sum_nodeBernWeight_eq_one, Fintype.sum_prod_type]
    have hprod :
        (∑ bxL : Bool × (Node n → Bool), ∑ bxR : Bool × (Node n → Bool),
          ((if bxL.1 then p else 1 - p) * nodeBernWeight p n bxL.2 *
            (1 - ind bxL.1 * ind (nodeTreeOpen n bxL.2))) *
          ((if bxR.1 then p else 1 - p) * nodeBernWeight p n bxR.2 *
            (1 - ind bxR.1 * ind (nodeTreeOpen n bxR.2)))) =
        (1 - p * riccatiSurvival p n) ^ 2 := by
      calc _ = (∑ bxL : Bool × (Node n → Bool),
            (if bxL.1 then p else 1 - p) * nodeBernWeight p n bxL.2 *
              (1 - ind bxL.1 * ind (nodeTreeOpen n bxL.2))) *
          (∑ bxR : Bool × (Node n → Bool),
            (if bxR.1 then p else 1 - p) * nodeBernWeight p n bxR.2 *
              (1 - ind bxR.1 * ind (nodeTreeOpen n bxR.2))) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro bxL _; rw [← Finset.mul_sum]
        _ = (1 - p * riccatiSurvival p n) ^ 2 := by rw [hbranch]; ring
    rw [hprod, riccatiSurvival_succ_compl]

open scoped Classical in
/-- Under any enumeration `e' : Fin N ≃ Node n`, the Bernoulli(`p`) weight of open-path histories
equals `riccatiSurvival p n`. -/
theorem ordered_open_riccati (p : ℝ) (n N : ℕ) (e' : Fin N ≃ Node n) :
    let A := (e'.arrowCongr (Equiv.refl Bool)).trans (assign n)
    let openSet : Finset (TreeAssignment n) := Finset.univ.filter (fun a => treeOpen n a = true)
    let good : Finset (History N) := openSet.map A.symm.toEmbedding
    ∑ w ∈ good, bernWeight p N w = riccatiSurvival p n := by
  let A := (e'.arrowCongr (Equiv.refl Bool)).trans (assign n)
  let openSet : Finset (TreeAssignment n) := Finset.univ.filter (fun a => treeOpen n a = true)
  let good : Finset (History N) := openSet.map A.symm.toEmbedding
  change ∑ w ∈ good, bernWeight p N w = riccatiSurvival p n
  rw [Finset.sum_map]
  have hwt (x : Node n → Bool) : bernWeight p N (x ∘ e') = nodeBernWeight p n x := by
    unfold bernWeight nodeBernWeight
    exact e'.prod_comp (fun w => if x w then p else 1 - p)
  calc ∑ a ∈ openSet, bernWeight p N (A.symm.toEmbedding a)
      = ∑ a : TreeAssignment n, bernWeight p N (decode n a ∘ e') * (if treeOpen n a then 1 else 0) := by
          dsimp only [openSet]
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro a _
          have hx : A.symm.toEmbedding a = decode n a ∘ e' := rfl
          rw [hx]; split_ifs <;> ring
    _ = ∑ a : TreeAssignment n, nodeBernWeight p n (decode n a) * (if nodeTreeOpen n (decode n a) then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro a _; rw [hwt, treeOpen]
    _ = ∑ x : Node n → Bool, nodeBernWeight p n x * (if nodeTreeOpen n x then 1 else 0) := by
          exact (assign n).symm.sum_comp (fun x => nodeBernWeight p n x * (if nodeTreeOpen n x then 1 else 0))
    _ = riccatiSurvival p n := sum_nodeBernWeight_open_eq_riccati p n

end HallTree
