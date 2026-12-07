import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
namespace HallCaps
/-- Combine the squared-chord Markov estimate with angular erosion. -/
theorem hit_lower_bound {moment threshold miss eroded union hit c : ℝ}
    (ht : 0 < threshold) (hm : moment ≤ threshold/2)
    (hmarkov : miss*threshold ≤ moment) (he : c*union ≤ eroded)
    (he0 : 0 ≤ eroded) (hhit : (1-miss)*eroded ≤ hit) :
    c*union/2 ≤ hit := by
  have half : miss ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ ht
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr half) he0]

/-- Survival under independent fair signs at the nodes of a binary tree. -/
noncomputable def treeSurvival : ℕ → ℝ
  | 0 => 1
  | n+1 => treeSurvival n - (treeSurvival n)^2/4

theorem tree_survival_bound (n : ℕ) :
    0 < treeSurvival n ∧ treeSurvival n ≤ 4/((n:ℝ)+4) := by
  induction n with
  | zero => norm_num [treeSurvival]
  | succ n ih =>
    obtain ⟨hp, hu⟩ := ih
    have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have d : 0 < (n:ℝ)+4 := by positivity
    have D : 0 < (n:ℝ)+5 := by positivity
    have b : (4:ℝ)/((n:ℝ)+4) ≤ 1 := (div_le_iff₀ d).2 (by linarith)
    have one := hu.trans b
    constructor
    · dsimp [treeSurvival]
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr one)]
    · rw [treeSurvival, Nat.cast_succ]
      calc treeSurvival n - (treeSurvival n)^2/4
          ≤ 4/((n:ℝ)+4) - (4/((n:ℝ)+4))^2/4 := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hu)
                (show 0 ≤ 4-(4/((n:ℝ)+4)+treeSurvival n) by linarith)]
        _ ≤ 4/((n:ℝ)+1+4) := by
              rw [show (n:ℝ)+1+4 = n+5 by ring]
              field_simp
              nlinarith

open Filter Topology
open scoped Finset

/-- One Boolean per nonroot node, grouped by the two branches from the root. -/
def TreeAssignment : ℕ → Type
  | 0 => Unit
  | n+1 => (Bool × TreeAssignment n) × (Bool × TreeAssignment n)

instance assignmentFintype : (n : ℕ) → Fintype (TreeAssignment n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := assignmentFintype n
           inferInstanceAs (Fintype ((Bool × TreeAssignment n) × (Bool × TreeAssignment n)))

instance assignmentNonempty : (n : ℕ) → Nonempty (TreeAssignment n)
  | 0 => ⟨()⟩
  | n+1 => letI := assignmentNonempty n
           inferInstanceAs (Nonempty ((Bool × TreeAssignment n) × (Bool × TreeAssignment n)))

/-- A parent succeeds when a matching branch continues to an accessible leaf. -/
private noncomputable def accessibleFork {α : Type*} [Fintype α] (s : Finset α) :
    Finset ((Bool × α) × (Bool × α)) := by
  classical
  exact ((({false} ×ˢ s)ᶜ) ×ˢ (({true} ×ˢ s)ᶜ))ᶜ

noncomputable def accessibleAssignments : (n : ℕ) → Finset (TreeAssignment n)
  | 0 => Finset.univ
  | n+1 => accessibleFork (accessibleAssignments n)

/-- A successful tree has at least one matching child with a successful subtree. -/
theorem accessible_succ_iff {n : ℕ} (left right : Bool × TreeAssignment n) :
    (left, right) ∈ accessibleAssignments (n+1) ↔
    (left.1 = false ∧ left.2 ∈ accessibleAssignments n) ∨
    (right.1 = true ∧ right.2 ∈ accessibleAssignments n) := by
  classical
  change (left, right) ∈ accessibleFork (accessibleAssignments n) ↔ _
  simp only [accessibleFork, Finset.mem_compl, Finset.mem_product, Finset.mem_singleton]
  tauto

private noncomputable def fraction {α : Type*} [Fintype α] (s : Finset α) : ℝ :=
  (s.card : ℝ) / Fintype.card α

private theorem fraction_compl {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (s : Finset α) : fraction sᶜ = 1 - fraction s := by
  unfold fraction
  rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

private theorem fraction_product {α β : Type*} [Fintype α] [Fintype β]
    (s : Finset α) (t : Finset β) : fraction (s ×ˢ t) = fraction s * fraction t := by
  simp only [fraction, Finset.card_product, Fintype.card_prod, Nat.cast_mul]
  ring

private theorem fraction_accessibleFork {α : Type*} [Fintype α] [Nonempty α]
    (s : Finset α) : fraction (accessibleFork s) = fraction s - (fraction s)^2/4 := by
  classical
  rw [accessibleFork, fraction_compl, fraction_product, fraction_compl, fraction_compl,
      fraction_product, fraction_product]
  have half (b : Bool) : fraction ({b} : Finset Bool) = 1/2 := by
    norm_num [fraction]
  rw [half, half]
  ring

/-- The fraction of uniformly labelled trees with an accessible leaf is exactly q_n. -/
theorem accessible_fraction (n : ℕ) :
    ((accessibleAssignments n).card : ℝ) / Fintype.card (TreeAssignment n) = treeSurvival n := by
  change fraction (accessibleAssignments n) = treeSurvival n
  induction n with
  | zero => norm_num [accessibleAssignments, TreeAssignment, assignmentFintype, fraction, treeSurvival]
  | succ n ih =>
    exact (fraction_accessibleFork (accessibleAssignments n)).trans (by rw [ih, treeSurvival])

/-- A uniform positive projected mass and a vanishing comparison error give a
finite violation for every candidate lower-bound constant. -/
theorem counterexample_of_tree_comparison {hit projection err : ℕ → ℝ} {u : ℝ}
    (hu : 0 < u) (hproj : ∀ n ≥ 1, u ≤ projection n)
    (hhit : ∀ n ≥ 1, hit n ≤ treeSurvival n + err n)
    (herr : Tendsto err atTop (𝓝 0)) (c : ℝ) (hc : 0 < c) :
    ∃ n ≥ 1, hit n < c * projection n := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 4 / ((n : ℝ) + 4) + err n) atTop (𝓝 0) := by
    simpa using (hden.const_div_atTop (4 : ℝ)).add herr
  have hsmall := hlim.eventually (gt_mem_nhds (mul_pos hc hu))
  obtain ⟨n, hn, hs⟩ := ((eventually_ge_atTop 1).and hsmall).exists
  exact ⟨n, hn, lt_of_le_of_lt (hhit n hn) <|
    lt_of_le_of_lt (add_le_add (tree_survival_bound n).2 (le_refl (err n))) <|
    lt_of_lt_of_le hs (mul_le_mul_of_nonneg_left (hproj n hn) hc.le)⟩

/-- Specialization to full projection and the dyadic error in the manuscript. -/
theorem full_projection_counterexample {hit projection : ℕ → ℝ}
    (hproj : ∀ n ≥ 1, projection n = 1)
    (hhit : ∀ n ≥ 1, hit n ≤ treeSurvival n + (1/2:ℝ)^(n+2))
    (c : ℝ) (hc : 0 < c) : ∃ n ≥ 1, hit n < c * projection n := by
  apply counterexample_of_tree_comparison zero_lt_one (fun n hn => (hproj n hn).ge) hhit _ c hc
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  simpa only [pow_add, zero_mul] using hp.mul_const ((1/2:ℝ)^2)

end HallCaps
