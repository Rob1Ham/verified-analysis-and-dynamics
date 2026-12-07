/-
Complete Lean 4 formalization of the topological/dynamical nonconvergence deduction
(Theorem 1.3):

Given a parameter interval `(C* - δ, C*)` (`C* > 0, δ > 0`) on which the 3D state map
`F_C(u, v, w) = (v, w, (α + β w + u)/(C v + u))` possesses a family of nonempty compact
forward-invariant subsets `Γ C ⊆ (0, ∞)³` with a continuous rotation-number function
`ρ : ℝ → ℝ` on `(C* - δ, C*]` such that `ρ C* = arccos(2/3)/(2π)` and `Irrational (ρ C)`
implies `F_C` has no periodic point on `Γ C`, for EVERY `ε > 0` the set of `C ∈ (C* - ε, C*)`
for which the recurrence admits positive, bounded solutions converging neither to a constant
nor to any periodic sequence is UNCOUNTABLE (`¬ Set.Countable`).

Also formalizes Herman's circle-lift non-periodicity lemma (`lift_no_periodic_of_irrational`):
any degree-one circle lift `g : ℝ → ℝ` (`g(φ + 2π) = g(φ) + 2π`) whose rotation limit
`lim_{n → ∞} (g^[n] φ - φ)/(2π n) = ρ` is irrational has no periodic point modulo `2πℤ`.
-/
import NonconvergentOrbits.Spectrum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Cardinality

noncomputable section

namespace NonconvergentOrbits.Deduction

open Set Filter Topology

/-! ### 1. Irrationality and Uncountability on Every Nondegenerate Real Interval -/

/-- Every open interval `(u, v)` with `u < v` contains uncountably many irrational numbers. -/
theorem not_countable_irrationals_Ioo {u v : ℝ} (huv : u < v) :
    ¬ ({y ∈ Ioo u v | Irrational y}).Countable := by
  intro hcnt
  have hrat_cnt : ({y ∈ Ioo u v | ¬ Irrational y}).Countable := by
    refine Countable.mono ?_ (countable_range (fun q : ℚ => (q : ℝ)))
    intro y hy
    rcases hy with ⟨_, hnot⟩
    unfold Irrational at hnot
    push_neg at hnot
    exact hnot
  have hunion : Ioo u v = {y ∈ Ioo u v | Irrational y} ∪ {y ∈ Ioo u v | ¬ Irrational y} := by
    ext y
    simp only [mem_Ioo, mem_union, mem_setOf_eq]
    tauto
  have hIoo_cnt : (Ioo u v).Countable := by
    rw [hunion]
    exact hcnt.union hrat_cnt
  have hle : v ≤ u := Cardinal.Real.Ioo_countable_iff.mp hIoo_cnt
  linarith

/-- Dichotomy + Intermediate Value Theorem: if `ρ : ℝ → ℝ` is continuous on `(a, b]` (`a < b`)
and `ρ b` is irrational, then `{C ∈ Ioo a b | Irrational (ρ C)}` is uncountable. -/
theorem not_countable_irrational_preimage_Ioo {a b : ℝ} (hab : a < b) {ρ : ℝ → ℝ}
    (hcont : ContinuousOn ρ (Ioc a b)) (hirr : Irrational (ρ b)) :
    ¬ ({C ∈ Ioo a b | Irrational (ρ C)}).Countable := by
  by_cases hconst : ∀ C ∈ Ioo a b, ρ C = ρ b
  · intro hcnt
    have hsub : Ioo a b ⊆ {C ∈ Ioo a b | Irrational (ρ C)} := by
      intro C hC
      exact ⟨hC, (hconst C hC).symm ▸ hirr⟩
    have hIoo_cnt : (Ioo a b).Countable := Countable.mono hsub hcnt
    have hle : b ≤ a := Cardinal.Real.Ioo_countable_iff.mp hIoo_cnt
    linarith
  · push_neg at hconst
    rcases hconst with ⟨c₁, hc₁, hne⟩
    have hc₁_lt : c₁ < b := hc₁.2
    have hIcc_sub : Icc c₁ b ⊆ Ioc a b := fun x hx => ⟨lt_of_lt_of_le hc₁.1 hx.1, hx.2⟩
    have hcont_Icc : ContinuousOn ρ (Icc c₁ b) := hcont.mono hIcc_sub
    set u := min (ρ c₁) (ρ b)
    set v := max (ρ c₁) (ρ b)
    have huv : u < v := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [u, v, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
      · simp [u, v, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
    have hivt : Ioo u v ⊆ ρ '' Icc c₁ b := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := intermediate_value_Icc hc₁_lt.le hcont_Icc
        have hu : u = ρ c₁ := min_eq_left hlt.le
        have hv : v = ρ b := max_eq_right hlt.le
        rw [hu, hv]
        exact Ioo_subset_Icc_self.trans h
      · have h := intermediate_value_Icc' hc₁_lt.le hcont_Icc
        have hu : u = ρ b := min_eq_right hgt.le
        have hv : v = ρ c₁ := max_eq_left hgt.le
        rw [hu, hv]
        exact Ioo_subset_Icc_self.trans h
    have himg_sub : {y ∈ Ioo u v | Irrational y} ⊆ ρ '' {C ∈ Ioo a b | Irrational (ρ C)} := by
      rintro y ⟨hy_Ioo, hy_irr⟩
      obtain ⟨C, hC_Icc, rfl⟩ := hivt hy_Ioo
      have hC_ne_b : C ≠ b := by
        intro hEq
        rw [hEq] at hy_Ioo
        rcases le_or_gt (ρ c₁) (ρ b) with h1 | h1
        · have hv_eq : v = ρ b := max_eq_right h1
          linarith [hy_Ioo.2]
        · have hu_eq : u = ρ b := min_eq_right h1.le
          linarith [hy_Ioo.1]
      have hC_Ioo : C ∈ Ioo a b :=
        ⟨lt_of_lt_of_le hc₁.1 hC_Icc.1, lt_of_le_of_ne hC_Icc.2 hC_ne_b⟩
      exact ⟨C, ⟨hC_Ioo, hy_irr⟩, rfl⟩
    intro hcnt
    exact not_countable_irrationals_Ioo huv (Countable.mono himg_sub (hcnt.image ρ))

/-! ### 2. State Map Iteration, Compact Invariant Set Bounds, and Non-Periodicity -/

/-- State map `F(u, v, w) = (v, w, (α + β w + u)/(C v + u))` on `ℝ × ℝ × ℝ`. -/
def stateMap (α β C : ℝ) (X : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (X.2.1, X.2.2, (α + β * X.2.2 + X.1) / (C * X.2.1 + X.1))

/-- Open positive octant `(0, ∞)³`. -/
def posOctant : Set (ℝ × ℝ × ℝ) :=
  {X : ℝ × ℝ × ℝ | 0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2}

theorem isOpen_posOctant : IsOpen posOctant := by
  have h1 : IsOpen {X : ℝ × ℝ × ℝ | (0 : ℝ) < X.1} :=
    isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {X : ℝ × ℝ × ℝ | (0 : ℝ) < X.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h3 : IsOpen {X : ℝ × ℝ × ℝ | (0 : ℝ) < X.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  exact h1.inter (h2.inter h3)

theorem mapsTo_stateMap {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) :
    MapsTo (stateMap α β C) posOctant posOctant := by
  rintro ⟨u, v, w⟩ ⟨hu, hv, hw⟩
  refine ⟨hv, hw, ?_⟩
  show 0 < (α + β * w + u) / (C * v + u)
  positivity

theorem continuousOn_stateMap {α β C : ℝ} (hC : 0 < C) :
    ContinuousOn (stateMap α β C) posOctant := by
  refine continuousOn_snd.fst.prodMk (continuousOn_snd.snd.prodMk ?_)
  have hnum : ContinuousOn (fun X : ℝ × ℝ × ℝ => α + β * X.2.2 + X.1) posOctant := by fun_prop
  have hden : ContinuousOn (fun X : ℝ × ℝ × ℝ => C * X.2.1 + X.1) posOctant := by fun_prop
  refine hnum.div hden ?_
  rintro ⟨u, v, w⟩ ⟨hu, hv, _⟩
  exact (by positivity : 0 < C * v + u).ne'

theorem continuousOn_iterate_stateMap {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) :
    ∀ k : ℕ, MapsTo ((stateMap α β C)^[k]) posOctant posOctant ∧
      ContinuousOn ((stateMap α β C)^[k]) posOctant
  | 0 => ⟨mapsTo_id _, continuousOn_id⟩
  | k + 1 => by
    obtain ⟨hm, hc⟩ := continuousOn_iterate_stateMap hα hβ hC k
    rw [Function.iterate_succ']
    exact ⟨(mapsTo_stateMap hα hβ hC).comp hm, (continuousOn_stateMap hC).comp hc hm⟩

/-- Extracting a scalar orbit `x n := ((F^[n] X₀).1)` from an initial triple `X₀`. -/
theorem orbit_coords_and_recurrence (α β C : ℝ) (X₀ : ℝ × ℝ × ℝ) (n : ℕ) :
    let F := stateMap α β C
    let x : ℕ → ℝ := fun m => (F^[m] X₀).1
    (x n, x (n + 1), x (n + 2)) = F^[n] X₀ ∧
      x (n + 3) = (α + β * x (n + 2) + x n) / (C * x (n + 1) + x n) := by
  intro F x
  have h1 : x (n + 1) = (F^[n] X₀).2.1 := by
    show (F^[n + 1] X₀).1 = (F^[n] X₀).2.1
    rw [Function.iterate_succ_apply']
    rfl
  have h2 : x (n + 2) = (F^[n] X₀).2.2 := by
    show (F^[n + 2] X₀).1 = (F^[n] X₀).2.2
    rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    rfl
  have h3 : x (n + 3) = (α + β * (F^[n] X₀).2.2 + (F^[n] X₀).1) /
      (C * (F^[n] X₀).2.1 + (F^[n] X₀).1) := by
    show (F^[n + 3] X₀).1 = _
    rw [show n + 3 = (n + 2) + 1 by omega, Function.iterate_succ_apply',
      show n + 2 = (n + 1) + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    rfl
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
  · rw [h3, h1, h2]

theorem periodic_mul_add {p : ℕ → ℝ} {k : ℕ} (hp : Function.Periodic p k) (j : ℕ) :
    ∀ n : ℕ, p (n * k + j) = p j
  | 0 => by simp
  | n + 1 => by
    rw [show (n + 1) * k + j = (n * k + j) + k by ring, hp (n * k + j),
      periodic_mul_add hp j n]

/-- **Core Single-Parameter Nonconvergence Lemma (Theorem 1.3(iii)):**
If `Γ ⊆ (0, ∞)³` is nonempty, compact, forward-invariant under `F_C`, and contains no periodic
point of `F_C`, then every orbit starting at `X₀ ∈ Γ` gives a positive, uniformly bounded
solution of the 3rd-order recurrence that converges neither to a constant nor to any periodic
sequence. -/
theorem orbit_on_aperiodic_invariant_compact
    {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    {Γ : Set (ℝ × ℝ × ℝ)} (hne : Γ.Nonempty) (hcomp : IsCompact Γ)
    (hsub : Γ ⊆ posOctant) (hinv : ∀ X ∈ Γ, stateMap α β C X ∈ Γ)
    (hnoper : ∀ X ∈ Γ, ∀ k : ℕ, 1 ≤ k → (stateMap α β C)^[k] X ≠ X) :
    ∃ x : ℕ → ℝ,
      (∀ n, 0 < x n) ∧
      (∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M) ∧
      (∀ n, x (n + 3) = (α + β * x (n + 2) + x n) / (C * x (n + 1) + x n)) ∧
      (∀ c : ℝ, ¬ Tendsto x atTop (𝓝 c)) ∧
      (∀ p : ℕ → ℝ, (∃ k ≥ 1, Function.Periodic p k) →
        ¬ Tendsto (fun n => x n - p n) atTop (𝓝 0)) := by
  rcases hne with ⟨X₀, hX₀⟩
  let F := stateMap α β C
  let x : ℕ → ℝ := fun n => (F^[n] X₀).1
  have hmem : ∀ n : ℕ, F^[n] X₀ ∈ Γ := by
    intro n
    induction n with
    | zero => exact hX₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  obtain ⟨Xmin, hXmin_mem, hXmin⟩ := hcomp.exists_isMinOn ⟨X₀, hX₀⟩ continuous_fst.continuousOn
  obtain ⟨Xmax, hXmax_mem, hXmax⟩ := hcomp.exists_isMaxOn ⟨X₀, hX₀⟩ continuous_fst.continuousOn
  have hm_pos : 0 < Xmin.1 := (hsub hXmin_mem).1
  have hpos : ∀ n, 0 < x n := fun n => (hsub (hmem n)).1
  have hbnd : ∀ n, Xmin.1 ≤ x n ∧ x n ≤ Xmax.1 := fun n =>
    ⟨hXmin (hmem n), hXmax (hmem n)⟩
  have hrec : ∀ n, x (n + 3) = (α + β * x (n + 2) + x n) / (C * x (n + 1) + x n) :=
    fun n => (orbit_coords_and_recurrence α β C X₀ n).2
  have hnoper_seq : ∀ p : ℕ → ℝ, (∃ k ≥ 1, Function.Periodic p k) →
      ¬ Tendsto (fun n => x n - p n) atTop (𝓝 0) := by
    rintro p ⟨k, hk, hp⟩ hconv
    have hsub_lim : ∀ j : ℕ, Tendsto (fun n : ℕ => x (n * k + j)) atTop (𝓝 (p j)) := by
      intro j
      have ht : Tendsto (fun n : ℕ => n * k + j) atTop atTop :=
        tendsto_atTop_atTop.mpr fun B => ⟨B, fun n hn => by nlinarith⟩
      have hdiff : Tendsto (fun n : ℕ => x (n * k + j) - p (n * k + j)) atTop (𝓝 0) :=
        hconv.comp ht
      have hper : (fun n : ℕ => x (n * k + j) - p (n * k + j)) =
          fun n : ℕ => x (n * k + j) - p j := by
        funext n
        rw [periodic_mul_add hp j n]
      rw [hper] at hdiff
      simpa using hdiff.add (tendsto_const_nhds (x := p j))
    have h0 := hsub_lim 0
    simp only [add_zero] at h0
    have h1 := hsub_lim 1
    have h2 := hsub_lim 2
    set P : ℝ × ℝ × ℝ := (p 0, p 1, p 2)
    have hX_tend : Tendsto (fun n : ℕ => F^[n * k] X₀) atTop (𝓝 P) := by
      have hprod : Tendsto (fun n : ℕ => (x (n * k), x (n * k + 1), x (n * k + 2))) atTop (𝓝 P) :=
        h0.prodMk_nhds (h1.prodMk_nhds h2)
      have heq : (fun n : ℕ => (x (n * k), x (n * k + 1), x (n * k + 2))) =
          fun n : ℕ => F^[n * k] X₀ := by
        funext n
        exact (orbit_coords_and_recurrence α β C X₀ (n * k)).1
      rwa [heq] at hprod
    have hP_mem : P ∈ Γ :=
      hcomp.isClosed.mem_of_tendsto hX_tend (Eventually.of_forall fun n => hmem (n * k))
    have hFk_cont : ContinuousAt (F^[k]) P :=
      (continuousOn_iterate_stateMap hα hβ hC k).2.continuousAt
        (isOpen_posOctant.mem_nhds (hsub hP_mem))
    have hshift : Tendsto (fun n : ℕ => F^[(n + 1) * k] X₀) atTop (𝓝 P) :=
      hX_tend.comp (tendsto_add_atTop_nat 1)
    have hiter : (fun n : ℕ => F^[(n + 1) * k] X₀) = fun n : ℕ => F^[k] (F^[n * k] X₀) := by
      funext n
      rw [show (n + 1) * k = k + n * k by ring, Function.iterate_add_apply]
    have hFk_tend : Tendsto (fun n : ℕ => F^[(n + 1) * k] X₀) atTop (𝓝 (F^[k] P)) := by
      rw [hiter]
      exact hFk_cont.tendsto.comp hX_tend
    have hFP_eq : F^[k] P = P := tendsto_nhds_unique hFk_tend hshift
    exact hnoper P hP_mem k hk hFP_eq
  have hno_const : ∀ c : ℝ, ¬ Tendsto x atTop (𝓝 c) := by
    intro c hc
    refine hnoper_seq (fun _ => c) ⟨1, le_rfl, fun _ => rfl⟩ ?_
    simpa [sub_self] using hc.sub (tendsto_const_nhds (x := c))
  exact ⟨x, hpos, ⟨Xmin.1, Xmax.1, hm_pos, hbnd⟩, hrec, hno_const, hnoper_seq⟩

/-! ### 3. Unified Uncountable-Parameter Nonconvergence Theorem -/

/-- **Unified Uncountable-Parameter Nonconvergence Theorem (Theorem 1.3):**
For any `α ≥ 0, β > 0, C* > 0`, given a family of nonempty compact forward-invariant subsets
`Γ C ⊆ (0, ∞)³` on `(C* - δ, C*)` (`δ > 0`) with a continuous rotation-number map `ρ` on
`(C* - δ, C*]` satisfying `ρ C* = arccos(2/3)/(2π)` and `Irrational (ρ C) →` no periodic point
of `F_C` on `Γ C`, for every `ε > 0` the set of parameters `C ∈ (C* - ε, C*)` admitting positive
bounded solutions that converge neither to an equilibrium nor to any periodic sequence is
uncountable. -/
theorem uncountable_nonconvergent_parameters
    {α β Cstar : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hCstar : 0 < Cstar)
    {δ : ℝ} (hδ : 0 < δ)
    {Γ : ℝ → Set (ℝ × ℝ × ℝ)} {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Ioc (Cstar - δ) Cstar))
    (hρ_lim : ρ Cstar = Real.arccos (2 / 3) / (2 * Real.pi))
    (hΓ : ∀ C ∈ Ioo (Cstar - δ) Cstar,
      (Γ C).Nonempty ∧ IsCompact (Γ C) ∧ Γ C ⊆ posOctant ∧
      (∀ X ∈ Γ C, stateMap α β C X ∈ Γ C) ∧
      (Irrational (ρ C) → ∀ X ∈ Γ C, ∀ k : ℕ, 1 ≤ k → (stateMap α β C)^[k] X ≠ X))
    (ε : ℝ) (hε : 0 < ε) :
    ¬ ({C ∈ Ioo (Cstar - ε) Cstar |
        ∃ x : ℕ → ℝ,
          (∀ n, 0 < x n) ∧
          (∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M) ∧
          (∀ n, x (n + 3) = (α + β * x (n + 2) + x n) / (C * x (n + 1) + x n)) ∧
          (∀ c : ℝ, ¬ Tendsto x atTop (𝓝 c)) ∧
          (∀ p : ℕ → ℝ, (∃ k ≥ 1, Function.Periodic p k) →
            ¬ Tendsto (fun n => x n - p n) atTop (𝓝 0))}).Countable := by
  set η := min (min δ ε) (Cstar / 2)
  have hη_pos : 0 < η := lt_min (lt_min hδ hε) (half_pos hCstar)
  have hη_le_δ : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_ε : η ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_half : η ≤ Cstar / 2 := min_le_right _ _
  have hab : Cstar - η < Cstar := by linarith
  have hIoc_sub : Ioc (Cstar - η) Cstar ⊆ Ioc (Cstar - δ) Cstar :=
    fun C hC => ⟨by linarith [hC.1], hC.2⟩
  have hirr_star : Irrational (ρ Cstar) := by
    rw [hρ_lim]
    exact NonconvergentOrbits.Case94.irrational_angle
  have hunc := not_countable_irrational_preimage_Ioo hab (hρ_cont.mono hIoc_sub) hirr_star
  intro hcnt
  apply hunc
  refine Countable.mono ?_ hcnt
  rintro C ⟨hC_Ioo, hirrC⟩
  have hC_pos : 0 < C := by linarith [hC_Ioo.1, hη_le_half, half_pos hCstar]
  have hC_δ : C ∈ Ioo (Cstar - δ) Cstar := ⟨by linarith [hC_Ioo.1], hC_Ioo.2⟩
  have hC_ε : C ∈ Ioo (Cstar - ε) Cstar := ⟨by linarith [hC_Ioo.1], hC_Ioo.2⟩
  obtain ⟨hne, hcomp, hsub, hinv, hnoper⟩ := hΓ C hC_δ
  exact ⟨hC_ε, orbit_on_aperiodic_invariant_compact hα hβ hC_pos hne hcomp hsub hinv (hnoper hirrC)⟩

/-! ### 4. Herman's Elementary Circle-Lift Non-Periodicity Lemma -/

/-- Herman (1979, Ch. II, Lemma 5.2, p. 24): if a lift `g : ℝ → ℝ` satisfying
`g(φ + 2π) = g(φ) + 2π` has rotation number `ρ` (`lim_{n → ∞} (g^[n] φ - φ)/(2π n) = ρ`)
with `Irrational ρ`, then `g` has no periodic point modulo `2πℤ` (`g^[k] φ ≠ φ + 2π m`
for every `k ≥ 1`, `m : ℤ`, `φ : ℝ`). -/
theorem lift_no_periodic_of_irrational {g : ℝ → ℝ} {ρ : ℝ}
    (hper : ∀ φ : ℝ, g (φ + 2 * Real.pi) = g φ + 2 * Real.pi)
    (hrot : ∀ φ : ℝ, Tendsto (fun n : ℕ => (g^[n] φ - φ) / (2 * Real.pi * (n : ℝ))) atTop (𝓝 ρ))
    (hirr : Irrational ρ)
    (φ : ℝ) (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    g^[k] φ ≠ φ + 2 * Real.pi * (m : ℝ) := by
  intro hfix
  have hshift_int : ∀ (j : ℕ) (z : ℤ) (θ : ℝ),
      g^[j] (θ + 2 * Real.pi * (z : ℝ)) = g^[j] θ + 2 * Real.pi * (z : ℝ) := by
    have hpos_nat : ∀ (n : ℕ) (θ : ℝ),
        g (θ + 2 * Real.pi * (n : ℝ)) = g θ + 2 * Real.pi * (n : ℝ) := by
      intro n
      induction n with
      | zero => intro θ; simp
      | succ n ih =>
        intro θ
        push_cast
        rw [show θ + 2 * Real.pi * ((n : ℝ) + 1) = (θ + 2 * Real.pi * (n : ℝ)) + 2 * Real.pi by ring,
          hper, ih]
        ring
    have hneg_nat : ∀ (n : ℕ) (θ : ℝ),
        g (θ - 2 * Real.pi * (n : ℝ)) = g θ - 2 * Real.pi * (n : ℝ) := by
      intro n
      induction n with
      | zero => intro θ; simp
      | succ n ih =>
        intro θ
        push_cast
        have hsub := hper (θ - 2 * Real.pi * ((n : ℝ) + 1))
        rw [show (θ - 2 * Real.pi * ((n : ℝ) + 1)) + 2 * Real.pi = θ - 2 * Real.pi * (n : ℝ) by ring,
          ih] at hsub
        linarith
    have hstep1 : ∀ (z : ℤ) (θ : ℝ),
        g (θ + 2 * Real.pi * (z : ℝ)) = g θ + 2 * Real.pi * (z : ℝ) := by
      intro z θ
      rcases z with n | n
      · simpa using hpos_nat n θ
      · have hcast : ((Int.negSucc n : ℤ) : ℝ) = -(((n + 1 : ℕ) : ℝ)) := by push_cast; ring
        rw [hcast, show θ + 2 * Real.pi * -(((n + 1 : ℕ) : ℝ)) =
            θ - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) by ring, hneg_nat (n + 1) θ]
        ring
    intro j z
    induction j with
    | zero => intro θ; simp
    | succ j ih =>
      intro θ
      rw [Function.iterate_succ_apply' g j, ih, hstep1, ← Function.iterate_succ_apply' g j]
  have hnk : ∀ n : ℕ, g^[n * k] φ = φ + (n : ℝ) * (2 * Real.pi * (m : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n + 1) * k = k + n * k by ring, Function.iterate_add_apply, ih,
        show φ + (n : ℝ) * (2 * Real.pi * (m : ℝ)) = φ + 2 * Real.pi * ((n * m : ℤ) : ℝ) by
          push_cast; ring,
        hshift_int k (n * m) φ, hfix]
      push_cast
      ring
  have hmul_top : Tendsto (fun n : ℕ => n * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B => ⟨B, fun n hn => by nlinarith⟩
  have hsub_tend := (hrot φ).comp hmul_top
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hev : (fun _ : ℕ => (((m : ℚ) / (k : ℚ) : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => (g^[n * k] φ - φ) / (2 * Real.pi * ((n * k : ℕ) : ℝ))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [hnk n]
    push_cast
    field_simp [hpi, hk0, hn0]
    ring
  have hconst_tend : Tendsto (fun n : ℕ => (g^[n * k] φ - φ) / (2 * Real.pi * ((n * k : ℕ) : ℝ)))
      atTop (𝓝 (((m : ℚ) / (k : ℚ) : ℝ))) :=
    tendsto_const_nhds.congr' hev
  have hρ_rat : ρ = (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
    have := tendsto_nhds_unique hsub_tend hconst_tend
    push_cast
    exact this
  exact hirr ⟨(m : ℚ) / (k : ℚ), hρ_rat.symm⟩

end NonconvergentOrbits.Deduction

end
