/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Unconditional Dimension-Free Weak-`(1, 1)` Bound `≤ 4` for Zonal Functions on `S^{n-1}`

Formalizes unconditionally across all ambient dimensions `n ≥ 2` (`S^{n-1} ⊂ ℝⁿ`):
1. **1D Two-Chain Interval Covering & Uncentered Maximal Weak-`(1, 1)` Bound `≤ 2`:**
   Every finite collection of compact intervals in `ℝ` admits a subcollection covering the same
   union with pointwise multiplicity at most `2` (`finite_intervals_two_cover`), yielding the
   weak-type `(1, 1)` bound `≤ 2` for the uncentered compact-interval maximal operator with respect
   to any finite Borel measure on `[0, π]` (`uncentered_interval_weak_two`).
2. **Polynomial Tangent-Cap Inequality (`lemma_4_2_poly_bracket_pos`, `lemma_4_2_tangent_cap_inclusion`):**
   Positivity of the polynomial bracket
   `P(u, c_r) = (1 + c_r - c_r²)(c_r + c_r² - u) - c_r²(1 + c_r² - u) > 0` on `0 ≤ u ≤ c_r² < 1`
   and trigonometric concavity on `[θ₁(ψ), θ₀]`, establishing inclusion of the inner meridian sector
   into the shifted tangent cap of equal radius `r`.
3. **All-Latitude Spherical Sector-Band Enclosure (`lemma_4_1_sector_band_enclosure`):**
   Every open chordal cap `B = cap ξ₀ t` (`0 < t ≤ 2`) on `S^{n-1}` is enclosed (up to the `σ`-null
   poles `{±p}`) inside a meridian sector-band `D` whose colatitude intervals all contain
   `θ₀ = arccos ⟪ξ₀, p⟫` and satisfy `σ(D) ≤ 2 σ(B)`.
4. **Unconditional Zonal Weak-`(1, 1)` Bounds `≤ 4` (`zonal_chordalMaximal_weak_le_four`,
   `zonal_sphericalHeatMaximal_weak_le_four`):**
   For every `n ≥ 2`, every pole `p ∈ S^{n-1}`, and every `p`-zonal `f ∈ L¹(S^{n-1}, σ)`, both the
   centered spherical-cap maximal operator and the spherical heat maximal operator satisfy weak-type
   `(1, 1)` bounds with dimension-free constant `4`.
-/
import PureHeatKernel
import Mathlib.Data.Rat.Encodable

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace Real
open scoped NNReal ENNReal Topology Pointwise InnerProductSpace

namespace ZonalMaximal
set_option maxHeartbeats 800000

private theorem lintegral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ z, ∑ i ∈ s, f i z ∂μ) = ∑ i ∈ s, ∫⁻ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_m : Measurable (f a) := hf a (Finset.mem_insert_self a s)
      have hcongr : (∫⁻ z, ∑ i ∈ insert a s, f i z ∂μ) =
          ∫⁻ z, (f a z + ∑ i ∈ s, f i z) ∂μ :=
        lintegral_congr fun z => Finset.sum_insert ha
      rw [hcongr, lintegral_add_left ha_m, Finset.sum_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ## 1. Finite Two-Chain Interval Covering & 1D Uncentered Maximal Inequality (`≤ 2`) -/

/-- Strong-induction invariant for two-chain interval covering on `(L, ∞)`:
given a finite family `T` of closed intervals `[a i, b i]` with `L < b i` for all `i ∈ T`,
there is `T' ⊆ T` covering `(L, ∞) ∩ ⋃ i ∈ T, [a i, b i]` with global multiplicity `≤ 2`
and multiplicity `≤ 1` on `(-∞, L]`. -/
theorem two_cover_after_ceiling {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) :
    ∀ (T : Finset ι) (L : ℝ), (∀ i ∈ T, a i ≤ b i) → (∀ i ∈ T, L < b i) →
      ∃ T' ⊆ T,
        (∀ x : ℝ, L < x → (∃ i ∈ T, x ∈ Icc (a i) (b i)) →
          ∃ i ∈ T', x ∈ Icc (a i) (b i)) ∧
        (∀ x : ℝ, (T'.filter (fun i => x ∈ Icc (a i) (b i))).card ≤ 2) ∧
        (∀ x : ℝ, x ≤ L → (T'.filter (fun i => x ∈ Icc (a i) (b i))).card ≤ 1) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro L hab hbL
    by_cases hT : T.Nonempty
    · let S_left := T.filter (fun j => a j ≤ L)
      by_cases hleft : S_left.Nonempty
      · obtain ⟨i₁, hi₁_mem, hi₁_max⟩ := S_left.exists_max_image b hleft
        have hi₁T : i₁ ∈ T := (Finset.mem_filter.mp hi₁_mem).1
        have hai₁L : a i₁ ≤ L := (Finset.mem_filter.mp hi₁_mem).2
        have hLbi₁ : L < b i₁ := hbL i₁ hi₁T
        let T_next := T.filter (fun j => b i₁ < b j)
        have hss : T_next ⊂ T := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have : i₁ ∈ T_next := heq ▸ hi₁T
          exact (lt_irrefl (b i₁)) (Finset.mem_filter.mp this).2
        have hab_next : ∀ j ∈ T_next, a j ≤ b j := fun j hj => hab j (Finset.mem_filter.mp hj).1
        have hb_next : ∀ j ∈ T_next, b i₁ < b j := fun j hj => (Finset.mem_filter.mp hj).2
        obtain ⟨T', hT'sub, hcov, hmult2, hmult1⟩ := ih T_next hss (b i₁) hab_next hb_next
        have ha_gt_L : ∀ j ∈ T_next, L < a j := by
          intro j hj
          by_contra hle
          push_neg at hle
          have hj_left : j ∈ S_left := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hle⟩
          exact (not_lt_of_ge (hi₁_max j hj_left)) (Finset.mem_filter.mp hj).2
        have hi₁_not_T' : i₁ ∉ T' := fun hm =>
          (lt_irrefl (b i₁)) (Finset.mem_filter.mp (hT'sub hm)).2
        refine ⟨insert i₁ T', Finset.insert_subset_iff.mpr ⟨hi₁T, hT'sub.trans (Finset.filter_subset _ _)⟩,
          ?_, ?_, ?_⟩
        · intro x hxL ⟨j, hjT, hxj⟩
          by_cases hjb : b j ≤ b i₁
          · exact ⟨i₁, Finset.mem_insert_self _ _, ⟨hai₁L.trans hxL.le, hxj.2.trans hjb⟩⟩
          · push_neg at hjb
            by_cases hxbi₁ : x ≤ b i₁
            · exact ⟨i₁, Finset.mem_insert_self _ _, ⟨hai₁L.trans hxL.le, hxbi₁⟩⟩
            · push_neg at hxbi₁
              have hj_next : j ∈ T_next := Finset.mem_filter.mpr ⟨hjT, hjb⟩
              obtain ⟨k, hkT', hxk⟩ := hcov x hxbi₁ ⟨j, hj_next, hxj⟩
              exact ⟨k, Finset.mem_insert_of_mem hkT', hxk⟩
        · intro x
          rw [Finset.filter_insert]
          split_ifs with hxi₁
          · rw [Finset.card_insert_of_notMem (by simp [hi₁_not_T'])]
            exact Nat.add_le_add_right (hmult1 x hxi₁.2) 1
          · exact hmult2 x
        · intro x hxL
          have hempty : T'.filter (fun j => x ∈ Icc (a j) (b j)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j hj hmem
            have hLaj := ha_gt_L j (hT'sub hj)
            linarith [hmem.1]
          rw [Finset.filter_insert]
          split_ifs
          · rw [hempty]; simp
          · rw [hempty]; simp
      · have ha_gt_L : ∀ j ∈ T, L < a j := by
          intro j hj
          by_contra hle
          push_neg at hle
          exact hleft ⟨j, Finset.mem_filter.mpr ⟨hj, hle⟩⟩
        obtain ⟨i₀, hi₀T, hi₀_min⟩ := T.exists_min_image a hT
        let T_next := T.filter (fun j => b i₀ < b j)
        have hss : T_next ⊂ T := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have : i₀ ∈ T_next := heq ▸ hi₀T
          exact (lt_irrefl (b i₀)) (Finset.mem_filter.mp this).2
        have hab_next : ∀ j ∈ T_next, a j ≤ b j := fun j hj => hab j (Finset.mem_filter.mp hj).1
        have hb_next : ∀ j ∈ T_next, b i₀ < b j := fun j hj => (Finset.mem_filter.mp hj).2
        obtain ⟨T', hT'sub, hcov, hmult2, hmult1⟩ := ih T_next hss (b i₀) hab_next hb_next
        have hi₀_not_T' : i₀ ∉ T' := fun hm =>
          (lt_irrefl (b i₀)) (Finset.mem_filter.mp (hT'sub hm)).2
        refine ⟨insert i₀ T', Finset.insert_subset_iff.mpr ⟨hi₀T, hT'sub.trans (Finset.filter_subset _ _)⟩,
          ?_, ?_, ?_⟩
        · intro x _ ⟨j, hjT, hxj⟩
          have hai₀ : a i₀ ≤ x := (hi₀_min j hjT).trans hxj.1
          by_cases hxbi₀ : x ≤ b i₀
          · exact ⟨i₀, Finset.mem_insert_self _ _, ⟨hai₀, hxbi₀⟩⟩
          · push_neg at hxbi₀
            have hj_next : j ∈ T_next := Finset.mem_filter.mpr ⟨hjT, hxbi₀.trans_le hxj.2⟩
            obtain ⟨k, hkT', hxk⟩ := hcov x hxbi₀ ⟨j, hj_next, hxj⟩
            exact ⟨k, Finset.mem_insert_of_mem hkT', hxk⟩
        · intro x
          rw [Finset.filter_insert]
          split_ifs with hxi₀
          · rw [Finset.card_insert_of_notMem (by simp [hi₀_not_T'])]
            exact Nat.add_le_add_right (hmult1 x hxi₀.2) 1
          · exact hmult2 x
        · intro x hxL
          have hempty : (insert i₀ T').filter (fun j => x ∈ Icc (a j) (b j)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j hj hmem
            have hjT : j ∈ T := by
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact hi₀T
              · exact (Finset.mem_filter.mp (hT'sub hj')).1
            linarith [ha_gt_L j hjT, hmem.1]
          rw [hempty]; simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨∅, Finset.Subset.refl _, fun _ _ ⟨_, h, _⟩ => False.elim (Finset.notMem_empty _ h),
        by simp, by simp⟩

/-- **Finite Two-Chain Interval Covering Lemma:**
Every finite family of closed intervals `[a i, b i]` (`a i ≤ b i`) in `ℝ` has a subfamily `T' ⊆ T`
with the exact same union and pointwise overlap at most `2` everywhere on `ℝ`. -/
theorem finite_intervals_two_cover {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (a b : ι → ℝ) (hab : ∀ i ∈ T, a i ≤ b i) :
    ∃ T' ⊆ T,
      (⋃ i ∈ T', Icc (a i) (b i)) = (⋃ i ∈ T, Icc (a i) (b i)) ∧
      (∀ x : ℝ, (T'.filter (fun i => x ∈ Icc (a i) (b i))).card ≤ 2) := by
  by_cases hT : T.Nonempty
  · let L : ℝ := T.inf' hT a - 1
    have hbL : ∀ i ∈ T, L < b i := by
      intro i hi
      have hmin : T.inf' hT a ≤ a i := Finset.inf'_le a hi
      linarith [hab i hi]
    obtain ⟨T', hsub, hcov, hmult2, _⟩ := two_cover_after_ceiling a b T L hab hbL
    refine ⟨T', hsub, Subset.antisymm ?_ ?_, hmult2⟩
    · intro x hx
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨i, hiT', hxi⟩ := hx
      exact ⟨i, hsub hiT', hxi⟩
    · intro x hx
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨i, hiT, hxi⟩ := hx
      have hxL : L < x := by
        have hmin : T.inf' hT a ≤ a i := Finset.inf'_le a hiT
        linarith [hxi.1]
      obtain ⟨j, hjT', hxj⟩ := hcov x hxL ⟨i, hiT, hxi⟩
      exact ⟨j, hjT', hxj⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- Sum of set-restricted `lintegral`s over a family with pointwise overlap at most `2` is bounded
by `2 * ∫⁻ x, g x ∂ν`. -/
theorem sum_lintegral_le_two_of_mult_le_two {ι : Type*} [DecidableEq ι]
    (ν : Measure ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (T' : Finset ι) (a b : ι → ℝ)
    (hmult : ∀ x : ℝ, (T'.filter (fun i => x ∈ Icc (a i) (b i))).card ≤ 2) :
    (∑ i ∈ T', ∫⁻ x in Icc (a i) (b i), g x ∂ν) ≤ 2 * ∫⁻ x, g x ∂ν := by
  have hind : ∀ i : ι, ∫⁻ x in Icc (a i) (b i), g x ∂ν =
      ∫⁻ x, (Icc (a i) (b i)).indicator g x ∂ν := fun i =>
    (lintegral_indicator measurableSet_Icc g).symm
  simp_rw [hind]
  rw [← lintegral_finset_sum_eq T' (fun i _ => hg.indicator measurableSet_Icc),
    ← lintegral_const_mul 2 hg]
  apply lintegral_mono
  intro x
  have hpt : (∑ i ∈ T', (Icc (a i) (b i)).indicator g x) =
      ((T'.filter (fun i => x ∈ Icc (a i) (b i))).card : ℝ≥0∞) * g x := by
    classical
    calc
      (∑ i ∈ T', (Icc (a i) (b i)).indicator g x)
        = ∑ i ∈ T', if x ∈ Icc (a i) (b i) then g x else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hx : x ∈ Icc (a i) (b i) <;> simp [hx]
      _ = ∑ _i ∈ T'.filter (fun i => x ∈ Icc (a i) (b i)), g x := by
            rw [Finset.sum_filter]
      _ = ((T'.filter (fun i => x ∈ Icc (a i) (b i))).card : ℝ≥0∞) * g x := by
            rw [Finset.sum_const, nsmul_eq_mul]
  dsimp only
  rw [hpt]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult x) zero_le

/-- **1D Uncentered Interval Maximal Weak-`(1, 1)` Inequality (`≤ 2`):**
For any finite Borel measure `ν` on `ℝ`, any measurable `g : ℝ → ℝ≥0∞`, and any threshold `γ > 0`,
the superlevel set of `[0, π]`-supported closed-interval averages satisfies
`γ · ν {θ₀ ∈ [0, π] | ∃ [a, b] ⊆ [0, π] with θ₀ ∈ [a, b], γ < (ν [a, b])⁻¹ ∫_[a, b] g dν} ≤ 2 ∫ g dν`. -/
theorem uncentered_interval_weak_two (ν : Measure ℝ) [IsFiniteMeasure ν]
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) {γ : ℝ} (hγ : 0 < γ) :
    let M_unc : ℝ → ℝ≥0∞ := fun θ₀ =>
      ⨆ (a : ℝ) (b : ℝ) (_ : 0 ≤ a ∧ a ≤ θ₀ ∧ θ₀ ≤ b ∧ b ≤ Real.pi),
        (ν (Icc a b))⁻¹ * ∫⁻ θ in Icc a b, g θ ∂ν
    MeasurableSet {θ₀ ∈ Icc 0 Real.pi | ENNReal.ofReal γ < M_unc θ₀} ∧
    ENNReal.ofReal γ * ν {θ₀ ∈ Icc 0 Real.pi | ENNReal.ofReal γ < M_unc θ₀} ≤
      2 * ∫⁻ θ, g θ ∂ν := by
  intro M_unc
  let aQ : ℚ × ℚ → ℝ := fun q => max 0 (q.1 : ℝ)
  let bQ : ℚ × ℚ → ℝ := fun q => min Real.pi (q.2 : ℝ)
  let Good : Set (ℚ × ℚ) :=
    {q | aQ q ≤ bQ q ∧ ENNReal.ofReal γ * ν (Icc (aQ q) (bQ q)) < ∫⁻ θ in Icc (aQ q) (bQ q), g θ ∂ν}
  have hsub_eq : {θ₀ ∈ Icc 0 Real.pi | ENNReal.ofReal γ < M_unc θ₀} =
      ⋃ (q : ℚ × ℚ) (_ : q ∈ Good), Icc (aQ q) (bQ q) := by
    ext θ₀
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨hθ₀_Icc, hlt⟩
      dsimp only [M_unc] at hlt
      simp only [lt_iSup_iff] at hlt
      obtain ⟨a, b, ⟨ha0, haθ, hθb, hbpi⟩, havg⟩ := hlt
      have hν_ne_top : ν (Icc a b) ≠ ⊤ := measure_ne_top ν _
      have hν_pos : 0 < ν (Icc a b) := by
        by_contra h0
        have hz : ν (Icc a b) = 0 := le_antisymm (le_of_not_gt h0) (zero_le)
        have hint0 : ∫⁻ θ in Icc a b, g θ ∂ν = 0 := by
          rw [← Measure.restrict_eq_zero] at hz
          simp [hz]
        rw [hint0, mul_zero] at havg
        exact not_lt_zero havg
      have hmul_lt : ENNReal.ofReal γ * ν (Icc a b) < ∫⁻ θ in Icc a b, g θ ∂ν := by
        have hγ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal γ := ENNReal.ofReal_pos.mpr hγ
        calc
          ENNReal.ofReal γ * ν (Icc a b)
            = ν (Icc a b) * ENNReal.ofReal γ := mul_comm _ _
          _ < ν (Icc a b) * ((ν (Icc a b))⁻¹ * ∫⁻ θ in Icc a b, g θ ∂ν) :=
              ENNReal.mul_lt_mul_right hν_pos.ne' hν_ne_top havg
          _ = ∫⁻ θ in Icc a b, g θ ∂ν := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hν_pos.ne' hν_ne_top, one_mul]
      let ak : ℕ → ℝ := fun k => max 0 (a - 1 / ((k : ℝ) + 1))
      let bk : ℕ → ℝ := fun k => min Real.pi (b + 1 / ((k : ℝ) + 1))
      have hanti : Antitone (fun k : ℕ => Icc (ak k) (bk k)) := by
        intro k₁ k₂ hk x hx
        have hdiv : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        refine ⟨?_, ?_⟩
        · exact (max_le_max_left 0 (by linarith)).trans hx.1
        · exact hx.2.trans (min_le_min_left Real.pi (by linarith))
      have hiInter : (⋂ k : ℕ, Icc (ak k) (bk k)) = Icc a b := by
        ext x
        simp only [mem_iInter, mem_Icc]
        constructor
        · intro hx
          have h1 : a ≤ x := by
            by_contra hlt_a
            push_neg at hlt_a
            obtain ⟨k, hk⟩ := exists_nat_gt (1 / (a - x))
            have hpos : 0 < a - x := by linarith
            have hk' : 1 / ((k : ℝ) + 1) < a - x := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hpos).mp hk
              linarith
            have hxk := (hx k).1
            have : a - 1 / ((k : ℝ) + 1) ≤ x := (le_max_right 0 _).trans hxk
            linarith
          have h2 : x ≤ b := by
            by_contra hgt_b
            push_neg at hgt_b
            obtain ⟨k, hk⟩ := exists_nat_gt (1 / (x - b))
            have hpos : 0 < x - b := by linarith
            have hk' : 1 / ((k : ℝ) + 1) < x - b := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hpos).mp hk
              linarith
            have hxk := (hx k).2
            have : x ≤ b + 1 / ((k : ℝ) + 1) := hxk.trans (min_le_right Real.pi _)
            linarith
          exact ⟨h1, h2⟩
        · intro hx k
          have hnn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
          exact ⟨max_le (ha0.trans hx.1) ((sub_le_self a hnn).trans hx.1),
            le_min (hx.2.trans hbpi) (hx.2.trans (le_add_of_nonneg_right hnn))⟩
      have htend_ν : Tendsto (fun k : ℕ => ν (Icc (ak k) (bk k))) atTop (𝓝 (ν (Icc a b))) := by
        rw [← hiInter]
        exact tendsto_measure_iInter_atTop (fun k => measurableSet_Icc.nullMeasurableSet) hanti
          ⟨0, measure_ne_top ν _⟩
      have htend_mul : Tendsto (fun k : ℕ => ENNReal.ofReal γ * ν (Icc (ak k) (bk k)))
          atTop (𝓝 (ENNReal.ofReal γ * ν (Icc a b))) :=
        ENNReal.Tendsto.const_mul htend_ν (Or.inr ENNReal.ofReal_ne_top)
      have hev := htend_mul.eventually (gt_mem_nhds hmul_lt)
      obtain ⟨k, hk_lt⟩ := hev.exists
      have hpos_step : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ : ∃ q₁ : ℚ, ak k ≤ max 0 (q₁ : ℝ) ∧ max 0 (q₁ : ℝ) ≤ a := by
        rcases ha0.eq_or_lt with rfl | ha_pos
        · refine ⟨0, ?_, by simp⟩
          dsimp [ak]
          rw [Rat.cast_zero, max_self]
          exact max_le le_rfl (by linarith [hpos_step])
        · obtain ⟨q₁, hq1, hq2⟩ := exists_rat_btwn (max_lt ha_pos (sub_lt_self a hpos_step))
          exact ⟨q₁, le_max_of_le_right hq1.le, max_le ha_pos.le hq2.le⟩
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ : ∃ q₂ : ℚ,
          b ≤ min Real.pi (q₂ : ℝ) ∧ min Real.pi (q₂ : ℝ) ≤ bk k := by
        rcases hbpi.eq_or_lt with rfl | hb_lt
        · refine ⟨4, ?_, ?_⟩
          · have hpi4 : Real.pi ≤ (4 : ℝ) := Real.pi_le_four
            simp [hpi4]
          · have hpi4 : Real.pi ≤ ((4 : ℚ) : ℝ) := by norm_num; exact Real.pi_le_four
            dsimp [bk]
            rw [min_eq_left hpi4]
            exact le_min le_rfl (by linarith [hpos_step])
        · obtain ⟨q₂, hq1, hq2⟩ := exists_rat_btwn (lt_min hb_lt (lt_add_of_pos_right b hpos_step))
          exact ⟨q₂, le_min hb_lt.le hq1.le,
            le_min (min_le_left _ _) ((min_le_right _ _).trans (lt_min_iff.mp hq2).2.le)⟩
      refine ⟨(q₁, q₂), ⟨?_, ?_⟩, ⟨hq₁_hi.trans haθ, hθb.trans hq₂_lo⟩⟩
      · exact hq₁_hi.trans (haθ.trans (hθb.trans hq₂_lo))
      · have hsub1 : Icc a b ⊆ Icc (aQ (q₁, q₂)) (bQ (q₁, q₂)) :=
          Icc_subset_Icc hq₁_hi hq₂_lo
        have hsub2 : Icc (aQ (q₁, q₂)) (bQ (q₁, q₂)) ⊆ Icc (ak k) (bk k) :=
          Icc_subset_Icc hq₁_lo hq₂_hi
        exact (mul_le_mul_of_nonneg_left (measure_mono hsub2) zero_le).trans_lt
          (hk_lt.trans_le (lintegral_mono_set hsub1))
    · rintro ⟨q, ⟨hab_q, hgood_q⟩, hθq⟩
      have hθ_Icc : θ₀ ∈ Icc 0 Real.pi :=
        ⟨(le_max_left 0 (q.1 : ℝ)).trans hθq.1, hθq.2.trans (min_le_left Real.pi (q.2 : ℝ))⟩
      refine ⟨hθ_Icc, ?_⟩
      dsimp only [M_unc]
      refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (aQ q) (bQ q) (le_iSup_of_le
        ⟨le_max_left 0 _, hθq.1, hθq.2, min_le_left Real.pi _⟩ le_rfl))
      have hν_pos : 0 < ν (Icc (aQ q) (bQ q)) := by
        by_contra h0
        have hz : ν (Icc (aQ q) (bQ q)) = 0 := le_antisymm (le_of_not_gt h0) (zero_le)
        have hint0 : ∫⁻ θ in Icc (aQ q) (bQ q), g θ ∂ν = 0 := by
          rw [← Measure.restrict_eq_zero] at hz
          simp [hz]
        rw [hint0] at hgood_q
        exact not_lt_zero hgood_q
      have hν_ne_top : ν (Icc (aQ q) (bQ q)) ≠ ⊤ := measure_ne_top ν _
      calc
        ENNReal.ofReal γ
          = (ν (Icc (aQ q) (bQ q)))⁻¹ * (ENNReal.ofReal γ * ν (Icc (aQ q) (bQ q))) := by
              rw [← mul_assoc, mul_comm (ν (Icc (aQ q) (bQ q)))⁻¹,
                mul_assoc, ENNReal.inv_mul_cancel hν_pos.ne' hν_ne_top, mul_one]
        _ < (ν (Icc (aQ q) (bQ q)))⁻¹ * ∫⁻ θ in Icc (aQ q) (bQ q), g θ ∂ν :=
              ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hν_ne_top)
                (ENNReal.inv_ne_top.mpr hν_pos.ne') hgood_q
  have hmeas_out : MeasurableSet {θ₀ ∈ Icc 0 Real.pi | ENNReal.ofReal γ < M_unc θ₀} := by
    rw [hsub_eq]
    classical
    have heq_ite : (⋃ (q : ℚ × ℚ) (_ : q ∈ Good), Icc (aQ q) (bQ q)) =
        ⋃ q : ℚ × ℚ, (if q ∈ Good then Icc (aQ q) (bQ q) else ∅) := by
      ext x; simp only [mem_iUnion]; constructor
      · rintro ⟨q, hq, hx⟩; exact ⟨q, by simp [hq, hx]⟩
      · rintro ⟨q, hx⟩; split_ifs at hx with hq; exact ⟨q, hq, hx⟩; simp at hx
    rw [heq_ite]
    refine MeasurableSet.iUnion fun q => ?_
    split_ifs
    · exact measurableSet_Icc
    · exact MeasurableSet.empty
  refine ⟨hmeas_out, ?_⟩
  rw [hsub_eq]
  classical
  let decQ : ℕ → Option (ℚ × ℚ) := Encodable.decode₂ (ℚ × ℚ)
  let F : ℕ → Finset (ℚ × ℚ) := fun N =>
    (Finset.range N).biUnion fun k =>
      match decQ k with
      | some q => if q ∈ Good then {q} else ∅
      | none => ∅
  have hF_mono : Monotone F := fun N₁ N₂ hN =>
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hN)
  let U : ℕ → Set ℝ := fun N => ⋃ q ∈ F N, Icc (aQ q) (bQ q)
  have hU_mono : Monotone U := fun N₁ N₂ hN x hx => by
    simp only [U, mem_iUnion] at hx ⊢
    obtain ⟨q, hq, hxq⟩ := hx
    exact ⟨q, hF_mono hN hq, hxq⟩
  have hU_union : (⋃ N : ℕ, U N) = ⋃ (q : ℚ × ℚ) (_ : q ∈ Good), Icc (aQ q) (bQ q) := by
    ext x
    simp only [U, mem_iUnion]
    constructor
    · rintro ⟨N, q, hqF, hxq⟩
      simp only [F, Finset.mem_biUnion, Finset.mem_range] at hqF
      obtain ⟨k, _, hqk⟩ := hqF
      cases hdec : decQ k with
      | none => simp [hdec] at hqk
      | some q' =>
        simp only [hdec] at hqk
        split_ifs at hqk with hgood
        · simp only [Finset.mem_singleton] at hqk
          subst hqk
          exact ⟨q, hgood, hxq⟩
        · exact False.elim (Finset.notMem_empty _ hqk)
    · rintro ⟨q, hqGood, hxq⟩
      let k := Encodable.encode q
      have hdec : decQ k = some q := Encodable.decode₂_encode q
      refine ⟨k + 1, q, ?_, hxq⟩
      simp only [F, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨k, Nat.lt_succ_self k, ?_⟩
      simp [hdec, hqGood]
  rw [← hU_union, hU_mono.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro N
  have hab_FN : ∀ q ∈ F N, aQ q ≤ bQ q := by
    intro q hqF
    simp only [F, Finset.mem_biUnion, Finset.mem_range] at hqF
    obtain ⟨k, _, hqk⟩ := hqF
    cases hdec : decQ k with
    | none => simp [hdec] at hqk
    | some q' =>
      simp only [hdec] at hqk
      split_ifs at hqk with hgood
      · simp only [Finset.mem_singleton] at hqk; subst hqk; exact hgood.1
      · exact False.elim (Finset.notMem_empty _ hqk)
  have hgood_FN : ∀ q ∈ F N,
      ENNReal.ofReal γ * ν (Icc (aQ q) (bQ q)) ≤ ∫⁻ θ in Icc (aQ q) (bQ q), g θ ∂ν := by
    intro q hqF
    simp only [F, Finset.mem_biUnion, Finset.mem_range] at hqF
    obtain ⟨k, _, hqk⟩ := hqF
    cases hdec : decQ k with
    | none => simp [hdec] at hqk
    | some q' =>
      simp only [hdec] at hqk
      split_ifs at hqk with hgood
      · simp only [Finset.mem_singleton] at hqk; subst hqk; exact hgood.2.le
      · exact False.elim (Finset.notMem_empty _ hqk)
  obtain ⟨T', hT'sub, hT'union, hT'mult⟩ := finite_intervals_two_cover (F N) aQ bQ hab_FN
  calc
    ENNReal.ofReal γ * ν (U N)
      = ENNReal.ofReal γ * ν (⋃ q ∈ T', Icc (aQ q) (bQ q)) := by dsimp only [U]; rw [hT'union]
    _ ≤ ENNReal.ofReal γ * ∑ q ∈ T', ν (Icc (aQ q) (bQ q)) :=
        mul_le_mul_of_nonneg_left (measure_biUnion_finset_le T' (fun q => Icc (aQ q) (bQ q))) zero_le
    _ = ∑ q ∈ T', ENNReal.ofReal γ * ν (Icc (aQ q) (bQ q)) := Finset.mul_sum _ _ _
    _ ≤ ∑ q ∈ T', ∫⁻ θ in Icc (aQ q) (bQ q), g θ ∂ν :=
        Finset.sum_le_sum fun q hq => hgood_FN q (hT'sub hq)
    _ ≤ 2 * ∫⁻ θ, g θ ∂ν := sum_lintegral_le_two_of_mult_le_two ν g hg T' aQ bQ hT'mult

/-! ## 2. Polynomial Tangent-Cap Inequality (`Lemma 4.2`) -/

/-- The affine polynomial bracket `P(u, c_r) = (1 + c_r - c_r²)(c_r + c_r² - u) - c_r²(1 + c_r² - u)`. -/
def tangentPolyBracket (u cr : ℝ) : ℝ :=
  (1 + cr - cr ^ 2) * (cr + cr ^ 2 - u) - cr ^ 2 * (1 + cr ^ 2 - u)

/-- **Strict Positivity of the Tangent-Cap Polynomial Bracket:**
For all `0 < c_r < 1` and `0 ≤ u ≤ c_r²`, `tangentPolyBracket u c_r > 0`. -/
theorem lemma_4_2_poly_bracket_pos {u cr : ℝ} (hcr0 : 0 < cr) (hcr1 : cr < 1)
    (hu0 : 0 ≤ u) (hucr : u ≤ cr ^ 2) :
    0 < tangentPolyBracket u cr := by
  have hid : cr ^ 2 * tangentPolyBracket u cr =
      (cr ^ 2 - u) * cr * (1 - cr) * (1 + 2 * cr + 2 * cr ^ 2) + u * cr * (1 - cr ^ 2) := by
    unfold tangentPolyBracket
    ring
  have h1 : 0 ≤ cr ^ 2 - u := sub_nonneg.mpr hucr
  have h2 : 0 < 1 - cr := sub_pos.mpr hcr1
  have h3 : 0 < 1 - cr ^ 2 := by nlinarith
  have h4 : 0 < 1 + 2 * cr + 2 * cr ^ 2 := by positivity
  have hprod_pos : 0 < cr ^ 2 * tangentPolyBracket u cr := by
    rw [hid]
    rcases hu0.eq_or_lt with rfl | hu_pos
    · simp only [sub_zero, zero_mul, add_zero]
      positivity
    · have ha : 0 ≤ (cr ^ 2 - u) * cr * (1 - cr) * (1 + 2 * cr + 2 * cr ^ 2) := by positivity
      have hb : 0 < u * cr * (1 - cr ^ 2) := by positivity
      linarith
  nlinarith [sq_pos_of_pos hcr0]

/-- Exact trigonometric concavity identity on `[θ₁, θ₀] ⊆ [0, π/2]`:
if `A cos θ₁ + B sin θ₁ ≥ c` and `A cos θ₀ + B sin θ₀ ≥ c` with `c ≥ 0` and `0 ≤ θ₁ < θ₀ ≤ π/2`,
then `A cos θ + B sin θ ≥ c` for all `θ ∈ [θ₁, θ₀]`. -/
theorem trig_linear_combination_ge_on_Icc {A B c θ₁ θ₀ θ : ℝ}
    (hc : 0 ≤ c) (hθ₁_nonneg : 0 ≤ θ₁) (hθ₁₀ : θ₁ < θ₀) (hθ₀_le : θ₀ ≤ Real.pi / 2)
    (h1 : c ≤ A * Real.cos θ₁ + B * Real.sin θ₁)
    (h0 : c ≤ A * Real.cos θ₀ + B * Real.sin θ₀)
    (hθ : θ ∈ Icc θ₁ θ₀) :
    c ≤ A * Real.cos θ + B * Real.sin θ := by
  have hid : Real.sin (θ₀ - θ₁) * (A * Real.cos θ + B * Real.sin θ) =
      Real.sin (θ₀ - θ) * (A * Real.cos θ₁ + B * Real.sin θ₁) +
      Real.sin (θ - θ₁) * (A * Real.cos θ₀ + B * Real.sin θ₀) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  have hu0 : 0 ≤ θ₀ - θ := sub_nonneg.mpr hθ.2
  have hv0 : 0 ≤ θ - θ₁ := sub_nonneg.mpr hθ.1
  have huv_pos : 0 < θ₀ - θ₁ := sub_pos.mpr hθ₁₀
  have huv_le : θ₀ - θ₁ ≤ Real.pi / 2 := by linarith
  have hsin_u : 0 ≤ Real.sin (θ₀ - θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hsin_v : 0 ≤ Real.sin (θ - θ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hv0 (by linarith [Real.pi_pos])
  have hsin_uv : 0 < Real.sin (θ₀ - θ₁) :=
    Real.sin_pos_of_pos_of_lt_pi huv_pos (by linarith [Real.pi_pos])
  have hsub_add : Real.sin (θ₀ - θ₁) ≤ Real.sin (θ₀ - θ) + Real.sin (θ - θ₁) := by
    have heq : θ₀ - θ₁ = (θ₀ - θ) + (θ - θ₁) := by ring
    rw [heq, Real.sin_add]
    nlinarith [Real.cos_le_one (θ₀ - θ), Real.cos_le_one (θ - θ₁)]
  have hmul : Real.sin (θ₀ - θ₁) * c ≤ Real.sin (θ₀ - θ₁) * (A * Real.cos θ + B * Real.sin θ) := by
    rw [hid]
    calc
      Real.sin (θ₀ - θ₁) * c
        ≤ (Real.sin (θ₀ - θ) + Real.sin (θ - θ₁)) * c :=
          mul_le_mul_of_nonneg_right hsub_add hc
      _ = Real.sin (θ₀ - θ) * c + Real.sin (θ - θ₁) * c := add_mul _ _ _
      _ ≤ Real.sin (θ₀ - θ) * (A * Real.cos θ₁ + B * Real.sin θ₁) +
            Real.sin (θ - θ₁) * (A * Real.cos θ₀ + B * Real.sin θ₀) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hsin_u) (mul_le_mul_of_nonneg_left h0 hsin_v)
  exact le_of_mul_le_mul_left hmul hsin_uv

private lemma lemma_4_2_algebraic_end1 {c₀ s₀ cr q c₁ sc : ℝ}
    (hc₀_nonneg : 0 ≤ c₀) (hcr_pos : 0 < cr) (hcr_lt1 : cr < 1)
    (hs₀_pos : 0 < s₀) (hq_nonneg : 0 ≤ q) (hs₀_gt_q : q < s₀)
    (hs₀_sq : s₀ ^ 2 = 1 - c₀ ^ 2) (hq_sq : q ^ 2 = cr ^ 2 - c₀ ^ 2)
    (hc₁_gt : c₀ / cr < c₁) (h_eq : c₀ * c₁ + s₀ * sc = cr) :
    cr ≤ (c₀ / cr) * c₁ + (q / cr) * sc := by
  have hsc_eq : sc = (cr - c₁ * c₀) / s₀ := by
    apply eq_div_of_mul_eq hs₀_pos.ne'
    linarith [h_eq]
  rw [hsc_eq]
  suffices hgoal : 0 ≤ cr ^ 2 * s₀ *
      ((c₀ / cr) * c₁ + (q / cr) * ((cr - c₁ * c₀) / s₀) - cr) by
    have hpos_fac : 0 < cr ^ 2 * s₀ := by positivity
    nlinarith
  have hsimp : cr ^ 2 * s₀ * ((c₀ / cr) * c₁ + (q / cr) * ((cr - c₁ * c₀) / s₀) - cr) =
      cr * c₁ * c₀ * (s₀ - q) + cr ^ 2 * (q - cr * s₀) := by
    field_simp [hcr_pos.ne', hs₀_pos.ne']
    ring
  rw [hsimp]
  have hstep1 : c₀ ^ 2 * (s₀ - q) + cr ^ 2 * (q - cr * s₀) ≤
      cr * c₁ * c₀ * (s₀ - q) + cr ^ 2 * (q - cr * s₀) := by
    have hc₀_le : c₀ ≤ cr * c₁ := by
      have := (div_lt_iff₀ hcr_pos).mp hc₁_gt
      linarith
    have hnn : 0 ≤ c₀ * (s₀ - q) := mul_nonneg hc₀_nonneg (by linarith)
    nlinarith
  refine le_trans ?_ hstep1
  have hs₀_elim : s₀ ^ 2 = 1 - cr ^ 2 + q ^ 2 := by linarith [hs₀_sq, hq_sq]
  have hc₀2 : c₀ ^ 2 = cr ^ 2 - q ^ 2 := by linarith [hq_sq]
  have hstep2 : (s₀ + q) * (c₀ ^ 2 * (s₀ - q) + cr ^ 2 * (q - cr * s₀)) =
      (1 - cr) * (cr ^ 2 * s₀ * (s₀ + q) - q ^ 2 * (1 + cr)) := by
    calc
      (s₀ + q) * (c₀ ^ 2 * (s₀ - q) + cr ^ 2 * (q - cr * s₀))
        = c₀ ^ 2 * (s₀ ^ 2 - q ^ 2) + cr ^ 2 * (q * s₀ + q ^ 2 - cr * s₀ ^ 2 - cr * q * s₀) := by ring
      _ = (cr ^ 2 - q ^ 2) * (1 - cr ^ 2 + q ^ 2 - q ^ 2) +
            cr ^ 2 * (q * s₀ + q ^ 2 - cr * (1 - cr ^ 2 + q ^ 2) - cr * q * s₀) := by
          rw [hc₀2, hs₀_elim]
      _ = (1 - cr) * (cr ^ 2 * (1 - cr ^ 2 + q ^ 2 + s₀ * q) - q ^ 2 * (1 + cr)) := by ring
      _ = (1 - cr) * (cr ^ 2 * (s₀ ^ 2 + s₀ * q) - q ^ 2 * (1 + cr)) := by rw [← hs₀_elim]
      _ = (1 - cr) * (cr ^ 2 * s₀ * (s₀ + q) - q ^ 2 * (1 + cr)) := by ring
  suffices hinner : 0 ≤ cr ^ 2 * s₀ * (s₀ + q) - q ^ 2 * (1 + cr) by
    have hsq_pos : 0 < s₀ + q := by linarith
    have h1cr : 0 ≤ 1 - cr := by linarith
    have hprod : 0 ≤ (s₀ + q) * (c₀ ^ 2 * (s₀ - q) + cr ^ 2 * (q - cr * s₀)) := by
      rw [hstep2]; exact mul_nonneg h1cr hinner
    nlinarith
  let u := c₀ ^ 2
  have hstep3 : (cr + s₀ * q) * (cr ^ 2 * s₀ * (s₀ + q) - q ^ 2 * (1 + cr)) =
      u * ((1 + cr - cr ^ 2) * (cr + s₀ * q) - cr ^ 2 * (1 + cr ^ 2 - u)) := by
    have hs₀u : s₀ ^ 2 = 1 - u := hs₀_sq
    have hqu : q ^ 2 = cr ^ 2 - u := hq_sq
    calc
      (cr + s₀ * q) * (cr ^ 2 * s₀ * (s₀ + q) - q ^ 2 * (1 + cr))
        = (cr + s₀ * q) * (cr ^ 2 * (s₀ ^ 2 + s₀ * q) - q ^ 2 * (1 + cr)) := by ring
      _ = (cr + s₀ * q) * (cr ^ 2 * (1 - u + s₀ * q) - (cr ^ 2 - u) * (1 + cr)) := by
          rw [hs₀u, hqu]
      _ = (cr + s₀ * q) * (u * (1 + cr - cr ^ 2) - cr ^ 2 * (cr - s₀ * q)) := by ring
      _ = u * (1 + cr - cr ^ 2) * (cr + s₀ * q) - cr ^ 2 * (cr ^ 2 - s₀ ^ 2 * q ^ 2) := by ring
      _ = u * (1 + cr - cr ^ 2) * (cr + s₀ * q) -
            cr ^ 2 * (cr ^ 2 - (1 - u) * (cr ^ 2 - u)) := by rw [hs₀u, hqu]
      _ = u * ((1 + cr - cr ^ 2) * (cr + s₀ * q) - cr ^ 2 * (1 + cr ^ 2 - u)) := by ring
  have hP_pos : 0 < tangentPolyBracket u cr :=
    lemma_4_2_poly_bracket_pos hcr_pos hcr_lt1 (sq_nonneg c₀) (by dsimp [u]; linarith [hq_sq, sq_nonneg q])
  have hs₀q_ge : cr ^ 2 - u ≤ s₀ * q := by
    rw [← hq_sq]
    nlinarith
  have h1cr2_pos : 0 < 1 + cr - cr ^ 2 := by nlinarith
  have hbrack_pos : 0 < (1 + cr - cr ^ 2) * (cr + s₀ * q) - cr ^ 2 * (1 + cr ^ 2 - u) := by
    have : tangentPolyBracket u cr ≤
        (1 + cr - cr ^ 2) * (cr + s₀ * q) - cr ^ 2 * (1 + cr ^ 2 - u) := by
      unfold tangentPolyBracket
      nlinarith
    linarith
  have hden_pos : 0 < cr + s₀ * q := by positivity
  have hprod_nn : 0 ≤ (cr + s₀ * q) * (cr ^ 2 * s₀ * (s₀ + q) - q ^ 2 * (1 + cr)) := by
    rw [hstep3]
    exact mul_nonneg (sq_nonneg c₀) hbrack_pos.le
  nlinarith

/-- **Tangent-Cap Inclusion Inequality (`Lemma 4.2`):**
In Case C (`0 < r < θ₀ ≤ π / 2`), along any active meridian with `q / sin θ₀ < c_ψ ≤ 1`
(`c₀ = cos θ₀`, `s₀ = sin θ₀`, `c_r = cos r`, `q = √(c_r² - c₀²)`), the explicit root endpoints
`θ₁ = arccos(c₀ / R_ψ) - arccos(c_r / R_ψ)` and `θ₂ = arccos(c₀ / R_ψ) + arccos(c_r / R_ψ)`
(`R_ψ = √(c₀² + s₀² c_ψ²)`) satisfy:
1. `0 < θ₁ ∧ θ₁ < θ₀ ∧ θ₂ < π`;
2. every `θ ∈ [0, π]` with `c₀ cos θ + s₀ c_ψ sin θ > c_r` satisfies `θ ∈ (θ₁, θ₂)`, and every
   `θ ∈ [θ₁, θ₂]` satisfies `c₀ cos θ + s₀ c_ψ sin θ ≥ c_r`;
3. every `θ ∈ [θ₁, θ₀]` satisfies `(c₀ / c_r) cos θ + (q / c_r) c_ψ sin θ ≥ c_r`. -/
theorem lemma_4_2_tangent_cap_inclusion {r θ₀ cψ : ℝ}
    (hr_pos : 0 < r) (hrθ : r < θ₀) (hθ₀_le : θ₀ ≤ Real.pi / 2)
    (hcψ_le : cψ ≤ 1)
    (hcψ_gt : Real.sqrt ((Real.cos r) ^ 2 - (Real.cos θ₀) ^ 2) / Real.sin θ₀ < cψ) :
    let c₀ := Real.cos θ₀
    let s₀ := Real.sin θ₀
    let cr := Real.cos r
    let q := Real.sqrt (cr ^ 2 - c₀ ^ 2)
    let Rψ := Real.sqrt (c₀ ^ 2 + s₀ ^ 2 * cψ ^ 2)
    let θpk := Real.arccos (c₀ / Rψ)
    let δψ := Real.arccos (cr / Rψ)
    let θ₁ := θpk - δψ
    let θ₂ := θpk + δψ
    (0 < θ₁ ∧ θ₁ < θ₀ ∧ θ₂ < Real.pi) ∧
    (∀ θ ∈ Icc 0 Real.pi, cr < c₀ * Real.cos θ + s₀ * cψ * Real.sin θ → θ ∈ Ioo θ₁ θ₂) ∧
    (∀ θ ∈ Icc θ₁ θ₂, cr ≤ c₀ * Real.cos θ + s₀ * cψ * Real.sin θ) ∧
    (∀ θ ∈ Icc θ₁ θ₀, cr ≤ (c₀ / cr) * Real.cos θ + (q / cr) * cψ * Real.sin θ) := by
  intro c₀ s₀ cr q Rψ θpk δψ θ₁ θ₂
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc₀_nonneg : 0 ≤ c₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ₀_le⟩
  have hcr_gt_c₀ : c₀ < cr :=
    Real.strictAntiOn_cos ⟨hr_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ hrθ
  have hcr_lt1 : cr < 1 := by
    have h0 := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨hr_pos.le, by linarith⟩ hr_pos
    simpa using h0
  have hcr_pos : 0 < cr := lt_of_le_of_lt hc₀_nonneg hcr_gt_c₀
  have hs₀_pos : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi (lt_trans hr_pos hrθ) (by linarith)
  have hq_sq_pos : 0 < cr ^ 2 - c₀ ^ 2 := by nlinarith
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hq_sq_pos
  have hq_sq : q ^ 2 = cr ^ 2 - c₀ ^ 2 := Real.sq_sqrt hq_sq_pos.le
  have hcψ_pos : 0 < cψ := lt_trans (div_pos hq_pos hs₀_pos) hcψ_gt
  have hs₀cψ_gt_q : q < s₀ * cψ := by linarith [(div_lt_iff₀ hs₀_pos).mp hcψ_gt]
  have hRψ_sq_gt : cr ^ 2 < c₀ ^ 2 + s₀ ^ 2 * cψ ^ 2 := by
    have : q ^ 2 < (s₀ * cψ) ^ 2 := sq_lt_sq' (by linarith) hs₀cψ_gt_q
    linarith [hq_sq]
  have hRψ_sq_le1 : c₀ ^ 2 + s₀ ^ 2 * cψ ^ 2 ≤ 1 := by
    have hcs : c₀ ^ 2 + s₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
    have hcψ2 : cψ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg s₀]
  have hRψ_pos : 0 < Rψ := Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hcr_pos])
  have hRψ_sq : Rψ ^ 2 = c₀ ^ 2 + s₀ ^ 2 * cψ ^ 2 := Real.sq_sqrt (by positivity)
  have hRψ_gt_cr : cr < Rψ := by
    rw [← Real.sqrt_sq hcr_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg cr) hRψ_sq_gt
  have hRψ_le1 : Rψ ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hRψ_sq_le1
  have hc₀R_nonneg : 0 ≤ c₀ / Rψ := div_nonneg hc₀_nonneg hRψ_pos.le
  have hc₀R_lt1 : c₀ / Rψ < 1 := (div_lt_one hRψ_pos).mpr (hcr_gt_c₀.trans hRψ_gt_cr)
  have hcrR_pos : 0 < cr / Rψ := div_pos hcr_pos hRψ_pos
  have hcrR_lt1 : cr / Rψ < 1 := (div_lt_one hRψ_pos).mpr hRψ_gt_cr
  have hcos_θpk : Real.cos θpk = c₀ / Rψ := Real.cos_arccos (by linarith) hc₀R_lt1.le
  have hsin_θpk : Real.sin θpk = s₀ * cψ / Rψ := by
    rw [Real.sin_arccos]
    have : 1 - (c₀ / Rψ) ^ 2 = (s₀ * cψ / Rψ) ^ 2 := by
      field_simp [hRψ_pos.ne']
      linarith [hRψ_sq]
    rw [this, Real.sqrt_sq (by positivity)]
  have hcos_δψ : Real.cos δψ = cr / Rψ := Real.cos_arccos (by linarith) hcrR_lt1.le
  have hθpk_le_half : θpk ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hc₀R_nonneg
  have hδψ_lt_half : δψ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hcrR_pos
  have hδψ_pos : 0 < δψ := by
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨by linarith, hcrR_lt1.le⟩ ⟨by norm_num, le_rfl⟩ hcrR_lt1
  have h_eval : ∀ θ : ℝ, c₀ * Real.cos θ + s₀ * cψ * Real.sin θ = Rψ * Real.cos (θ - θpk) := by
    intro θ
    rw [Real.cos_sub, hcos_θpk, hsin_θpk]
    field_simp [hRψ_pos.ne']
  have hθpk_gt_δψ : δψ < θpk :=
    Real.strictAntiOn_arccos ⟨by linarith, hc₀R_lt1.le⟩
      ⟨by linarith, hcrR_lt1.le⟩ ((div_lt_div_iff_of_pos_right hRψ_pos).mpr hcr_gt_c₀)
  have hθ₁_pos : 0 < θ₁ := sub_pos.mpr hθpk_gt_δψ
  have hθpk_le_θ₀ : θpk ≤ θ₀ := by
    have hc₀_ge : c₀ ≤ c₀ / Rψ := by
      rw [le_div_iff₀ hRψ_pos]
      nlinarith [hc₀_nonneg, hRψ_le1]
    have h := Real.strictAntiOn_arccos.antitoneOn ⟨by linarith [Real.neg_one_le_cos θ₀], Real.cos_le_one θ₀⟩
      ⟨by linarith, hc₀R_lt1.le⟩ hc₀_ge
    rwa [Real.arccos_cos (by linarith) (by linarith)] at h
  have hθ₁_lt_θ₀ : θ₁ < θ₀ := by linarith
  have hθ₂_lt_pi : θ₂ < Real.pi := by linarith
  refine ⟨⟨hθ₁_pos, hθ₁_lt_θ₀, hθ₂_lt_pi⟩, ?_, ?_, ?_⟩
  · intro θ hθ hgt
    rw [h_eval θ] at hgt
    have hcos_gt : Real.cos δψ < Real.cos (θ - θpk) := by
      rw [hcos_δψ]
      exact (div_lt_iff₀ hRψ_pos).mpr (by linarith)
    have habs_le_pi : |θ - θpk| ≤ Real.pi := by
      rw [abs_le]
      exact ⟨by linarith [hθ.1, hθpk_le_half], by linarith [hθ.2, hθ₁_pos, hδψ_pos]⟩
    have habs_lt : |θ - θpk| < δψ := by
      by_contra hge
      push_neg at hge
      have hle := Real.strictAntiOn_cos.antitoneOn ⟨hδψ_pos.le, by linarith⟩
        ⟨abs_nonneg _, habs_le_pi⟩ hge
      rw [Real.cos_abs] at hle
      exact not_lt_of_ge hle hcos_gt
    rw [abs_lt] at habs_lt
    exact ⟨by linarith, by linarith⟩
  · intro θ hθ
    rw [h_eval θ]
    have habs_le : |θ - θpk| ≤ δψ := by
      rw [abs_le]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hle := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩
      ⟨hδψ_pos.le, by linarith⟩ habs_le
    rw [Real.cos_abs, hcos_δψ] at hle
    have := mul_le_mul_of_nonneg_left hle hRψ_pos.le
    rwa [mul_div_cancel₀ _ hRψ_pos.ne'] at this
  · -- Endpoint 1 (θ₀) and Endpoint 2 (θ₁) + trigonometric concavity!
    have h_end0 : cr ≤ (c₀ / cr) * Real.cos θ₀ + (q / cr) * cψ * Real.sin θ₀ := by
      have hgt_sq : cr ^ 2 < c₀ ^ 2 + q * cψ * s₀ := by
        have hqs : q ^ 2 < q * (s₀ * cψ) := by
          rw [sq]; exact mul_lt_mul_of_pos_left hs₀cψ_gt_q hq_pos
        nlinarith [hq_sq]
      have hrew : (c₀ / cr) * Real.cos θ₀ + (q / cr) * cψ * Real.sin θ₀ =
          (c₀ ^ 2 + q * cψ * s₀) / cr := by
        change (c₀ / cr) * c₀ + (q / cr) * cψ * s₀ = _
        field_simp [hcr_pos.ne']
      rw [hrew, le_div_iff₀ hcr_pos]
      nlinarith [hgt_sq]
    have h_end1 : cr ≤ (c₀ / cr) * Real.cos θ₁ + (q / cr) * cψ * Real.sin θ₁ := by
      have h_hθ₁ : c₀ * Real.cos θ₁ + s₀ * cψ * Real.sin θ₁ = cr := by
        rw [h_eval θ₁, show θ₁ - θpk = -δψ by dsimp [θ₁]; ring, Real.cos_neg, hcos_δψ]
        exact mul_div_cancel₀ cr hRψ_pos.ne'
      -- Also θ₁ < θ_tan = arccos(c₀ / cr), so c₁ := cos θ₁ > c₀ / cr!
      let c₁ := Real.cos θ₁
      have hc₁_gt : c₀ / cr < c₁ := by
        -- Evaluate h_ψ at θ_tan = arccos(c₀ / cr):
        let θtan := Real.arccos (c₀ / cr)
        have hc₀cr_lt1 : c₀ / cr < 1 := (div_lt_one hcr_pos).mpr hcr_gt_c₀
        have hc₀cr_nn : 0 ≤ c₀ / cr := div_nonneg hc₀_nonneg hcr_pos.le
        have hcos_tan : Real.cos θtan = c₀ / cr := Real.cos_arccos (by linarith) hc₀cr_lt1.le
        have hsin_tan : Real.sin θtan = q / cr := by
          rw [Real.sin_arccos]
          have : 1 - (c₀ / cr) ^ 2 = (q / cr) ^ 2 := by
            field_simp [hcr_pos.ne']; linarith [hq_sq]
          rw [this, Real.sqrt_sq (by positivity)]
        have htan_Icc : θtan ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have h_htan : cr < c₀ * Real.cos θtan + s₀ * cψ * Real.sin θtan := by
          rw [hcos_tan, hsin_tan]
          have : cr ^ 2 < c₀ ^ 2 + s₀ * cψ * q := by
            have := mul_lt_mul_of_pos_right hs₀cψ_gt_q hq_pos
            nlinarith [hq_sq]
          have hrew : c₀ * (c₀ / cr) + s₀ * cψ * (q / cr) = (c₀ ^ 2 + s₀ * cψ * q) / cr := by
            field_simp [hcr_pos.ne']
          rw [hrew, lt_div_iff₀ hcr_pos]
          linarith
        -- Hence |θtan - θpk| < δψ, so θ₁ = θpk - δψ < θtan!
        rw [h_eval θtan] at h_htan
        have hcos_gt : Real.cos δψ < Real.cos (θtan - θpk) := by
          rw [hcos_δψ]; exact (div_lt_iff₀ hRψ_pos).mpr (by linarith)
        have habs_lt : |θtan - θpk| < δψ := by
          by_contra hge; push_neg at hge
          have habs_pi : |θtan - θpk| ≤ Real.pi := by
            rw [abs_le]
            exact ⟨by linarith [htan_Icc.1, hθpk_le_half],
              by linarith [Real.arccos_le_pi_div_two.mpr hc₀cr_nn, hθ₁_pos, hδψ_pos]⟩
          have hle := Real.strictAntiOn_cos.antitoneOn ⟨hδψ_pos.le, by linarith⟩
            ⟨abs_nonneg _, habs_pi⟩ hge
          rw [Real.cos_abs] at hle
          exact not_lt_of_ge hle hcos_gt
        have hθ₁_lt_tan : θ₁ < θtan := by rw [abs_lt] at habs_lt; linarith
        have hlt_cos := Real.strictAntiOn_cos ⟨hθ₁_pos.le, by linarith⟩ htan_Icc hθ₁_lt_tan
        rwa [hcos_tan] at hlt_cos
      have hs₀_sq : s₀ ^ 2 = 1 - c₀ ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ₀; linarith
      have hs₀_gt_q : q < s₀ := by
        rw [← Real.sqrt_sq hs₀_pos.le]
        exact Real.sqrt_lt_sqrt hq_sq_pos.le (by nlinarith [hq_sq, hs₀_sq, hcr_lt1, hcr_pos])
      rw [mul_assoc (q / cr)]
      exact lemma_4_2_algebraic_end1 hc₀_nonneg hcr_pos hcr_lt1 hs₀_pos hq_pos.le hs₀_gt_q
        hs₀_sq hq_sq hc₁_gt (by linarith [show c₁ = Real.cos θ₁ from rfl, h_hθ₁])
    intro θ hθ
    exact trig_linear_combination_ge_on_Icc hcr_pos.le hθ₁_pos.le hθ₁_lt_θ₀ hθ₀_le h_end1 h_end0 hθ

/-! ## 3. Polar Colatitude Disintegration & All-Latitude Sector-Band Enclosure (`Lemma 4.1`) -/

open CapCoordinates ConeSurface

/-- Radial colatitude measure `μ_rad m` on `ℝ` (`m ≥ 1`), defined as the pushforward of
`(m + 1) • (volume × volumeIoiPow (m - 1))` restricted to `{s² + ρ² < 1}` under
`(s, ρ) ↦ arccos (s / √(s² + ρ²))`. -/
def colatMeasure (m : ℕ) : Measure ℝ :=
  let P : Measure (ℝ × Ioi (0 : ℝ)) :=
    (((m + 1 : ℝ≥0∞) • ((volume : Measure ℝ).prod (Measure.volumeIoiPow (m - 1)))).restrict
      {p : ℝ × Ioi (0 : ℝ) | p.1 ^ 2 + p.2.1 ^ 2 < 1})
  Measure.map (fun p : ℝ × Ioi (0 : ℝ) => Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2))) P

instance colatMeasure_isFiniteMeasure (m : ℕ) : IsFiniteMeasure (colatMeasure m) := by
  unfold colatMeasure
  dsimp only
  have hmeas : Measurable (fun p : ℝ × Ioi (0 : ℝ) =>
      Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2))) := by
    fun_prop
  refine ⟨?_⟩
  rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    smul_apply, smul_eq_mul]
  have hsub : {p : ℝ × Ioi (0 : ℝ) | p.1 ^ 2 + p.2.1 ^ 2 < 1} ⊆
      Icc (-1 : ℝ) 1 ×ˢ {ρ : Ioi (0 : ℝ) | ρ.1 < 1} := by
    rintro ⟨s, ρ, hρ⟩ hp
    change s ^ 2 + ρ ^ 2 < 1 at hp
    have hρ_pos : 0 < ρ := hρ
    refine ⟨⟨by nlinarith [sq_nonneg (s + 1), sq_nonneg ρ], by nlinarith [sq_nonneg (s - 1), sq_nonneg ρ]⟩, ?_⟩
    change ρ < 1
    nlinarith [sq_nonneg s, sq_nonneg (ρ - 1)]
  refine ENNReal.mul_lt_top (by finiteness) ((measure_mono hsub).trans_lt ?_)
  rw [Measure.prod_prod, Real.volume_Icc]
  have hIio : {ρ : Ioi (0 : ℝ) | ρ.1 < 1} = Iio (⟨1, mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ)) := rfl
  rw [hIio, Measure.volumeIoiPow_apply_Iio]
  finiteness

/-- Meridian sector-band on `S^m` (`m ≥ 1`) relative to the north pole `pole m = e₁`:
consists of points `y ∈ S^m` with transverse slice `v = (split m y).2 ≠ 0`, meridian direction
`⟨‖v‖⁻¹ • v⟩ ∈ Σ`, and colatitude `arccos ((split m y).1) ∈ [a α̃, b α̃]`. -/
def meridianBand (m : ℕ) (Mset : Set (sphere (0 : E m) 1))
    (a b : sphere (0 : E m) 1 → ℝ) : Set (sphere (0 : E (m + 1)) 1) :=
  {y | ∃ h : (split m (y : E (m + 1))).2 ≠ 0,
    let v := (split m (y : E (m + 1))).2
    let α : sphere (0 : E m) 1 := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    α ∈ Mset ∧ Real.arccos (split m (y : E (m + 1))).1 ∈ Icc (a α) (b α)}

theorem measurableSet_meridianBand {m : ℕ} {Mset : Set (sphere (0 : E m) 1)}
    (hMset : MeasurableSet Mset) {a b : sphere (0 : E m) 1 → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet (meridianBand m Mset a b) := by
  let Uopen : Set (sphere (0 : E (m + 1)) 1) :=
    {y | (split m (y : E (m + 1))).2 ≠ 0}
  have hcont_split : Continuous (fun y : sphere (0 : E (m + 1)) 1 => split m (y : E (m + 1))) := by
    have heq : (fun y : sphere (0 : E (m + 1)) 1 => split m (y : E (m + 1))) =
        fun y : sphere (0 : E (m + 1)) 1 => ((y : E (m + 1)).ofLp 0,
          WithLp.toLp 2 (fun i : Fin m => (y : E (m + 1)).ofLp i.succ)) := by
      ext y : 1
      apply Prod.ext
      · rfl
      · ext i; rfl
    rw [heq]
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
  have hU_open : IsOpen Uopen :=
    isOpen_ne_fun (continuous_snd.comp hcont_split) continuous_const
  let emb : MeasurableEmbedding (Subtype.val : Uopen → sphere (0 : E (m + 1)) 1) :=
    MeasurableEmbedding.subtype_coe hU_open.measurableSet
  let αMap : Uopen → sphere (0 : E m) 1 := fun y =>
    let v := (split m (y.1 : E (m + 1))).2
    ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]⟩
  have hα_cont : Continuous αMap := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp (continuous_snd.comp (hcont_split.comp continuous_subtype_val))).inv₀
      (fun y => norm_ne_zero_iff.mpr y.2)).smul
      (continuous_snd.comp (hcont_split.comp continuous_subtype_val))
  let θMap : Uopen → ℝ := fun y => Real.arccos (split m (y.1 : E (m + 1))).1
  have hθ_cont : Continuous θMap :=
    Real.continuous_arccos.comp (continuous_fst.comp (hcont_split.comp continuous_subtype_val))
  let subSet : Set Uopen :=
    {y : Uopen | αMap y ∈ Mset ∧ a (αMap y) ≤ θMap y ∧ θMap y ≤ b (αMap y)}
  have hsub_meas : MeasurableSet subSet :=
    (hα_cont.measurable hMset).inter
      ((measurableSet_le (ha.comp hα_cont.measurable) hθ_cont.measurable).inter
        (measurableSet_le hθ_cont.measurable (hb.comp hα_cont.measurable)))
  have himg : Subtype.val '' subSet = meridianBand m Mset a b := by
    ext y
    constructor
    · rintro ⟨⟨y', hy'⟩, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨hy', h1, h2, h3⟩
    · rintro ⟨hy, h1, h2, h3⟩
      exact ⟨⟨y, hy⟩, ⟨h1, h2, h3⟩, rfl⟩
  rw [← himg]
  exact emb.measurableSet_image.mpr hsub_meas

/-- The `e₁`-axis `{z ∈ E (m + 1) | (split m z).2 = 0}` has Lebesgue `volume` zero whenever `m ≥ 1`. -/
theorem volume_split_snd_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    volume {z : E (m + 1) | (split m z).2 = 0} = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpre : {z : E (m + 1) | (split m z).2 = 0} = (split m) ⁻¹' (univ ×ˢ ({0} : Set (E m))) := by
    ext z; simp
  rw [hpre, (split_measure m).measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
    show (volume : Measure (ℝ × E m)) = (volume : Measure ℝ).prod (volume : Measure (E m)) from rfl,
    Measure.prod_prod, measure_singleton, mul_zero]

/-- Therefore the poles `{y ∈ S^m | (split m y).2 = 0}` have surface measure `σ = 0` for `m ≥ 1`. -/
theorem sphere_poles_measure_zero {m : ℕ} (hm : 1 ≤ m) :
    (volume : Measure (E (m + 1))).toSphere
      {y : sphere (0 : E (m + 1)) 1 | (split m (y : E (m + 1))).2 = 0} = 0 := by
  let Pset : Set (sphere (0 : E (m + 1)) 1) :=
    {y : sphere (0 : E (m + 1)) 1 | (split m (y : E (m + 1))).2 = 0}
  have hcont : Continuous (fun y : sphere (0 : E (m + 1)) 1 => (split m (y : E (m + 1))).2) := by
    have heq : (fun y : sphere (0 : E (m + 1)) 1 => (split m (y : E (m + 1))).2) =
        fun y : sphere (0 : E (m + 1)) 1 =>
          WithLp.toLp 2 (fun i : Fin m => (y : E (m + 1)).ofLp i.succ) := by
      ext y i; rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
  have hP_meas : MeasurableSet Pset := isClosed_eq hcont continuous_const |>.measurableSet
  rw [Measure.toSphere_apply' _ hP_meas]
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' Pset) ⊆ {z : E (m + 1) | (split m z).2 = 0} := by
    rintro z ⟨r, _, w, ⟨y, hy, rfl⟩, rfl⟩
    have hlin : (split m (r • (y : E (m + 1)))).2 = r • (split m (y : E (m + 1))).2 := by
      ext i; rfl
    simp [Pset] at hy
    simp [hlin, hy]
  rw [measure_mono_null hsub (volume_split_snd_eq_zero hm), mul_zero]

/-- Polar slice disintegration of `(ℝ × E m)` Lebesgue volume over `(S^{m-1}, σ_{m-1})` and
`(ℝ × Ioi 0, ds × ρ^{m-1} dρ)` via `homeomorphUnitSphereProd` and Tonelli's theorem. -/
private lemma polar_split_measure_eq {m : ℕ}
    {P : Set (ℝ × (sphere (0 : E m) 1 × Ioi (0 : ℝ)))} (hP : MeasurableSet P) :
    ((volume : Measure ℝ).prod (volume : Measure (E m)))
      {p : ℝ × E m | ∃ hv : p.2 ≠ 0, (p.1, homeomorphUnitSphereProd (E m) ⟨p.2, hv⟩) ∈ P} =
    ∫⁻ α : sphere (0 : E m) 1,
      ((volume : Measure ℝ).prod (Measure.volumeIoiPow (m - 1)))
        {sr : ℝ × Ioi (0 : ℝ) | (sr.1, (α, sr.2)) ∈ P}
          ∂(volume : Measure (E m)).toSphere := by
  let emb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set (E m)) → E m) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E m)).compl
  let embProd : MeasurableEmbedding (Prod.map (id : ℝ → ℝ) (Subtype.val : ({0}ᶜ : Set (E m)) → E m)) :=
    MeasurableEmbedding.id.prodMap emb
  have hmpSphere := (volume : Measure (E m)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace, Fintype.card_fin] at hmpSphere
  let S : Set (ℝ × E m) :=
    Prod.map (id : ℝ → ℝ) (Subtype.val : ({0}ᶜ : Set (E m)) → E m) ''
      ((Prod.map id (homeomorphUnitSphereProd (E m))) ⁻¹' P)
  have hS_meas : MeasurableSet S :=
    embProd.measurableSet_image.mpr
      ((measurable_id.prodMap (homeomorphUnitSphereProd (E m)).measurable) hP)
  have hS_eq : {p : ℝ × E m | ∃ hv : p.2 ≠ 0, (p.1, homeomorphUnitSphereProd (E m) ⟨p.2, hv⟩) ∈ P} = S := by
    ext ⟨s, v⟩
    simp only [S, mem_image, Prod.exists, Prod.map_apply, id_eq, Subtype.exists,
      mem_compl_singleton_iff, mem_preimage, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, hp⟩; exact ⟨s, v, hv, hp, rfl, rfl⟩
    · rintro ⟨s', v', hv', hp, rfl, rfl⟩; exact ⟨hv', hp⟩
  rw [hS_eq, Measure.prod_apply hS_meas]
  have hslice : ∀ s : ℝ, volume (Prod.mk s ⁻¹' S) =
      ∫⁻ α : sphere (0 : E m) 1,
        (Measure.volumeIoiPow (m - 1)) (Prod.mk α ⁻¹' (Prod.mk s ⁻¹' P))
          ∂(volume : Measure (E m)).toSphere := by
    intro s
    have hpre_s : Prod.mk s ⁻¹' S =
        Subtype.val '' ((homeomorphUnitSphereProd (E m)) ⁻¹' (Prod.mk s ⁻¹' P)) := by
      ext v
      simp only [S, mem_preimage, mem_image, Prod.exists, Prod.map_apply, id_eq, Subtype.exists,
        mem_compl_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨s', v', hv', hp, hs_eq, rfl⟩; subst hs_eq; exact ⟨v', hv', hp, rfl⟩
      · rintro ⟨v', hv', hp, rfl⟩; exact ⟨s, v', hv', hp, rfl, rfl⟩
    rw [hpre_s, ← emb.comap_apply,
      hmpSphere.measure_preimage (measurable_prodMk_left hP).nullMeasurableSet,
      Measure.prod_apply (measurable_prodMk_left hP)]
  simp_rw [hslice]
  have hmeas_f : Measurable (Function.uncurry fun (s : ℝ) (α : sphere (0 : E m) 1) =>
      (Measure.volumeIoiPow (m - 1)) (Prod.mk α ⁻¹' (Prod.mk s ⁻¹' P))) := by
    let Q : Set ((ℝ × sphere (0 : E m) 1) × Ioi (0 : ℝ)) :=
      {q | (q.1.1, (q.1.2, q.2)) ∈ P}
    have hQ_meas : MeasurableSet Q :=
      (measurable_fst.comp measurable_fst |>.prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hP
    have heq : (Function.uncurry fun (s : ℝ) (α : sphere (0 : E m) 1) =>
        (Measure.volumeIoiPow (m - 1)) (Prod.mk α ⁻¹' (Prod.mk s ⁻¹' P))) =
        fun p : ℝ × sphere (0 : E m) 1 => (Measure.volumeIoiPow (m - 1)) (Prod.mk p ⁻¹' Q) := by
      ext ⟨s, α⟩; rfl
    rw [heq]
    exact measurable_measure_prodMk_left hQ_meas
  rw [lintegral_lintegral_swap hmeas_f.aemeasurable]
  apply lintegral_congr
  intro α
  have hα_meas : MeasurableSet {sr : ℝ × Ioi (0 : ℝ) | (sr.1, (α, sr.2)) ∈ P} :=
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) hP
  rw [Measure.prod_apply hα_meas]
  rfl

/-- **Polar Disintegration of `lintegral` over `meridianBand`:**
For any `m ≥ 1`, measurable `Mset ⊆ S^{m-1}`, measurable `a, b : S^{m-1} → ℝ`, and measurable
`G : ℝ → ℝ≥0∞`,
`∫⁻ y in meridianBand m Mset a b, G (arccos (split m y).1) ∂σ =`
`  ∫⁻ α in Mset, (∫⁻ θ in Icc (a α) (b α), G θ ∂(colatMeasure m)) ∂σ_{S^{m-1}}`. -/
theorem lintegral_meridianBand {m : ℕ} (hm : 1 ≤ m)
    {Mset : Set (sphere (0 : E m) 1)} (hMset : MeasurableSet Mset)
    {a b : sphere (0 : E m) 1 → ℝ} (ha : Measurable a) (hb : Measurable b)
    (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ y in meridianBand m Mset a b,
        G (Real.arccos (split m (y : E (m + 1))).1)
          ∂(volume : Measure (E (m + 1))).toSphere =
      ∫⁻ α in Mset,
        (∫⁻ θ in Icc (a α) (b α), G θ ∂(colatMeasure m))
          ∂(volume : Measure (E m)).toSphere := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hBand := measurableSet_meridianBand hMset ha hb
  have hcont_s : Continuous (fun y : sphere (0 : E (m + 1)) 1 =>
      Real.arccos (split m (y : E (m + 1))).1) := by
    have hcont_fst : Continuous (fun y : sphere (0 : E (m + 1)) 1 => (split m (y : E (m + 1))).1) := by
      have heq : (fun y : sphere (0 : E (m + 1)) 1 => (split m (y : E (m + 1))).1) =
          fun y : sphere (0 : E (m + 1)) 1 => (y : E (m + 1)).ofLp 0 := rfl
      rw [heq]
      exact (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
    exact Real.continuous_arccos.comp hcont_fst
  have hslice_meas : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      Measurable (fun α : sphere (0 : E m) 1 =>
        ∫⁻ θ in Icc (a α) (b α), g θ ∂colatMeasure m) := fun g hg => by
    have hprod_meas : Measurable (fun p : sphere (0 : E m) 1 × ℝ =>
        if a p.1 ≤ p.2 ∧ p.2 ≤ b p.1 then g p.2 else 0) :=
      Measurable.ite ((measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst)))
        (hg.comp measurable_snd) measurable_const
    have heq_fn : (fun α : sphere (0 : E m) 1 => ∫⁻ θ in Icc (a α) (b α), g θ ∂colatMeasure m) =
        fun α => ∫⁻ θ, (if a α ≤ θ ∧ θ ≤ b α then g θ else 0) ∂colatMeasure m := by
      ext α
      rw [← lintegral_indicator measurableSet_Icc]
      congr 1; ext θ
      by_cases hθ : θ ∈ Icc (a α) (b α)
      · simp [hθ, mem_Icc.mp hθ]
      · have : ¬(a α ≤ θ ∧ θ ≤ b α) := fun hh => hθ hh
        simp [hθ, this]
    rw [heq_fn]
    exact hprod_meas.lintegral_prod_right'
  refine Measurable.ennreal_induction
    (motive := fun f =>
      ∫⁻ y in meridianBand m Mset a b,
          f (Real.arccos (split m (y : E (m + 1))).1)
            ∂(volume : Measure (E (m + 1))).toSphere =
        ∫⁻ α in Mset,
          (∫⁻ θ in Icc (a α) (b α), f θ ∂(colatMeasure m))
            ∂(volume : Measure (E m)).toSphere)
    ?_ ?_ ?_ hG
  · intro c M hM
    -- Reduce M.indicator (fun _ => c) = c * M.indicator (fun _ => 1):
    have hind_c : (Set.indicator M fun _ : ℝ => c) =
        fun x => c * Set.indicator M (fun _ => (1 : ℝ≥0∞)) x := by
      ext x; by_cases hx : x ∈ M <;> simp [hx]
    simp_rw [hind_c]
    have hind_meas : Measurable (fun y : sphere (0 : E (m + 1)) 1 =>
        Set.indicator M (fun _ => (1 : ℝ≥0∞)) (Real.arccos (split m (y : E (m + 1))).1)) :=
      (measurable_const.indicator hM).comp hcont_s.measurable
    rw [lintegral_const_mul c hind_meas]
    have hinner_c : ∀ α : sphere (0 : E m) 1,
        (∫⁻ θ in Icc (a α) (b α), c * Set.indicator M (fun _ => (1 : ℝ≥0∞)) θ ∂colatMeasure m) =
          c * ∫⁻ θ in Icc (a α) (b α), Set.indicator M (fun _ => (1 : ℝ≥0∞)) θ ∂colatMeasure m :=
      fun α => lintegral_const_mul c (measurable_const.indicator hM)
    simp_rw [hinner_c]
    rw [lintegral_const_mul c (hslice_meas _ (measurable_const.indicator hM))]
    congr 1
    let B_M : Set (sphere (0 : E (m + 1)) 1) :=
      meridianBand m Mset a b ∩ {y | Real.arccos (split m (y : E (m + 1))).1 ∈ M}
    have hBM_meas : MeasurableSet B_M := hBand.inter (hcont_s.measurable hM)
    have hlhs : ∫⁻ y in meridianBand m Mset a b,
        Set.indicator M (fun _ => (1 : ℝ≥0∞)) (Real.arccos (split m (y : E (m + 1))).1)
          ∂(volume : Measure (E (m + 1))).toSphere =
        (volume : Measure (E (m + 1))).toSphere B_M := by
      rw [← lintegral_indicator hBand]
      have hcongr : (meridianBand m Mset a b).indicator
          (fun y : sphere (0 : E (m + 1)) 1 =>
            Set.indicator M (fun _ => (1 : ℝ≥0∞)) (Real.arccos (split m (y : E (m + 1))).1)) =
          B_M.indicator (fun _ => 1) := by
        ext y
        by_cases hy1 : y ∈ meridianBand m Mset a b <;>
          by_cases hy2 : Real.arccos (split m (y : E (m + 1))).1 ∈ M <;>
          simp [B_M, hy1, hy2]
      rw [hcongr, lintegral_indicator hBM_meas, setLIntegral_one]
    rw [hlhs, Measure.toSphere_apply' _ hBM_meas, finrank_euclideanSpace, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one]
    let Cone_BM := Ioo (0 : ℝ) 1 • (Subtype.val '' B_M)
    let PolarSet : Set (ℝ × (sphere (0 : E m) 1 × Ioi (0 : ℝ))) :=
      {q | q.1 ^ 2 + q.2.2.1 ^ 2 < 1 ∧ q.2.1 ∈ Mset ∧
        Real.arccos (q.1 / Real.sqrt (q.1 ^ 2 + q.2.2.1 ^ 2)) ∈ Icc (a q.2.1) (b q.2.1) ∩ M}
    have hPolar_meas : MeasurableSet PolarSet := by
      have hc1 : Measurable (fun q : ℝ × (sphere (0 : E m) 1 × Ioi (0 : ℝ)) =>
          q.1 ^ 2 + q.2.2.1 ^ 2) := by fun_prop
      have hc2 : Measurable (fun q : ℝ × (sphere (0 : E m) 1 × Ioi (0 : ℝ)) => q.2.1) :=
        measurable_fst.comp measurable_snd
      have hc3 : Measurable (fun q : ℝ × (sphere (0 : E m) 1 × Ioi (0 : ℝ)) =>
          Real.arccos (q.1 / Real.sqrt (q.1 ^ 2 + q.2.2.1 ^ 2))) := by fun_prop
      exact (measurableSet_lt hc1 measurable_const).inter
        ((hc2 hMset).inter
          (((measurableSet_le (ha.comp hc2) hc3).inter (measurableSet_le hc3 (hb.comp hc2))).inter
            (hc3 hM)))
    let SplitSet : Set (ℝ × E m) :=
      {p : ℝ × E m | ∃ hv : p.2 ≠ 0, (p.1, homeomorphUnitSphereProd (E m) ⟨p.2, hv⟩) ∈ PolarSet}
    have hpre_cone : Cone_BM = (split m) ⁻¹' SplitSet := by
      ext z
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, w, ⟨y, ⟨⟨hy_ne, hαM, hθIcc⟩, hθM⟩, rfl⟩, rfl⟩
        have hs_smul : (split m (r • (y : E (m + 1)))).1 = r * (split m (y : E (m + 1))).1 := rfl
        have hv_smul : (split m (r • (y : E (m + 1)))).2 = r • (split m (y : E (m + 1))).2 := by
          ext i; rfl
        have hv_ne : (split m (r • (y : E (m + 1)))).2 ≠ 0 := by
          rw [hv_smul]; exact smul_ne_zero hr0.ne' hy_ne
        have hnorm_sq : (split m (r • (y : E (m + 1)))).1 ^ 2 +
            ‖(split m (r • (y : E (m + 1)))).2‖ ^ 2 = r ^ 2 := by
          rw [← split_norm, norm_smul, unit_norm, Real.norm_of_nonneg hr0.le, mul_one]
        have hsqrt_r : Real.sqrt ((split m (r • (y : E (m + 1)))).1 ^ 2 +
            ‖(split m (r • (y : E (m + 1)))).2‖ ^ 2) = r := by
          rw [hnorm_sq, Real.sqrt_sq hr0.le]
        have hα_eq : (homeomorphUnitSphereProd (E m) ⟨(split m (r • (y : E (m + 1)))).2, hv_ne⟩).1 =
            ⟨‖(split m (y : E (m + 1))).2‖⁻¹ • (split m (y : E (m + 1))).2,
              by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                   inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]⟩ := by
          apply Subtype.ext
          simp only [homeomorphUnitSphereProd_apply_fst_coe]
          rw [hv_smul, norm_smul, Real.norm_of_nonneg hr0.le, mul_inv, smul_smul]
          congr 1; field_simp [hr0.ne']
        have hρ_eq : ((homeomorphUnitSphereProd (E m) ⟨(split m (r • (y : E (m + 1)))).2, hv_ne⟩).2 : ℝ) =
            ‖(split m (r • (y : E (m + 1)))).2‖ := by simp [homeomorphUnitSphereProd]
        refine ⟨hv_ne, ?_⟩
        change (split m (r • (y : E (m + 1)))).1 ^ 2 +
            ((homeomorphUnitSphereProd (E m) ⟨(split m (r • (y : E (m + 1)))).2, hv_ne⟩).2 : ℝ) ^ 2 < 1 ∧
          (homeomorphUnitSphereProd (E m) ⟨(split m (r • (y : E (m + 1)))).2, hv_ne⟩).1 ∈ Mset ∧
          Real.arccos ((split m (r • (y : E (m + 1)))).1 /
            Real.sqrt ((split m (r • (y : E (m + 1)))).1 ^ 2 +
              ((homeomorphUnitSphereProd (E m) ⟨(split m (r • (y : E (m + 1)))).2, hv_ne⟩).2 : ℝ) ^ 2)) ∈
            Icc (a (homeomorphUnitSphereProd (E m) ⟨(split m (r • (y : E (m + 1)))).2, hv_ne⟩).1)
                (b (homeomorphUnitSphereProd (E m) ⟨(split m (r • (y : E (m + 1)))).2, hv_ne⟩).1) ∩ M
        rw [hα_eq, hρ_eq, hnorm_sq, Real.sqrt_sq hr0.le, hs_smul, mul_div_cancel_left₀ _ hr0.ne']
        exact ⟨by nlinarith, hαM, hθIcc, hθM⟩
      · rintro ⟨hv_ne, hp⟩
        let s := (split m z).1
        let v := (split m z).2
        have hρ_eq : ((homeomorphUnitSphereProd (E m) ⟨v, hv_ne⟩).2 : ℝ) = ‖v‖ := by
          simp [homeomorphUnitSphereProd]
        change s ^ 2 + ((homeomorphUnitSphereProd (E m) ⟨v, hv_ne⟩).2 : ℝ) ^ 2 < 1 ∧
          (homeomorphUnitSphereProd (E m) ⟨v, hv_ne⟩).1 ∈ Mset ∧
          Real.arccos (s / Real.sqrt (s ^ 2 + ((homeomorphUnitSphereProd (E m) ⟨v, hv_ne⟩).2 : ℝ) ^ 2)) ∈
            Icc (a (homeomorphUnitSphereProd (E m) ⟨v, hv_ne⟩).1)
                (b (homeomorphUnitSphereProd (E m) ⟨v, hv_ne⟩).1) ∩ M at hp
        rw [hρ_eq] at hp
        have hnorm_pos : 0 < ‖z‖ := by
          have : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
          have hsq := split_norm z
          exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (split m z).1]) |>.trans_eq
            (Real.sqrt_sq (norm_nonneg z))
        have hnorm_lt1 : ‖z‖ < 1 := by
          have hsq := split_norm z
          nlinarith [norm_nonneg z, hp.1]
        let y : sphere (0 : E (m + 1)) 1 := ⟨‖z‖⁻¹ • z, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ hnorm_pos.ne']⟩
        have hs_y : (split m (y : E (m + 1))).1 = s / ‖z‖ := by
          change ‖z‖⁻¹ * s = s / ‖z‖; ring
        have hv_y : (split m (y : E (m + 1))).2 = ‖z‖⁻¹ • v := by ext i; rfl
        have hvy_ne : (split m (y : E (m + 1))).2 ≠ 0 := by
          rw [hv_y]; exact smul_ne_zero (inv_ne_zero hnorm_pos.ne') hv_ne
        have hsqrt_z : Real.sqrt (s ^ 2 + ‖v‖ ^ 2) = ‖z‖ := by
          rw [← split_norm, Real.sqrt_sq (norm_nonneg z)]
        have hα_eq : (⟨‖(split m (y : E (m + 1))).2‖⁻¹ • (split m (y : E (m + 1))).2,
            by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                 inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvy_ne)]⟩ : sphere (0 : E m) 1) =
            (homeomorphUnitSphereProd (E m) ⟨v, hv_ne⟩).1 := by
          apply Subtype.ext
          simp only [homeomorphUnitSphereProd_apply_fst_coe]
          change ‖‖z‖⁻¹ • v‖⁻¹ • (‖z‖⁻¹ • v) = ‖v‖⁻¹ • v
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), mul_inv, inv_inv,
            smul_smul]
          congr 1; field_simp [hnorm_pos.ne']
        refine ⟨‖z‖, ⟨hnorm_pos, hnorm_lt1⟩, (y : E (m + 1)), ⟨y, ?_, rfl⟩, ?_⟩
        · refine ⟨⟨hvy_ne, ?_⟩, ?_⟩
          · dsimp only
            rw [hα_eq, hs_y, ← hsqrt_z]
            exact ⟨hp.2.1, hp.2.2.1⟩
          · change Real.arccos (split m (y : E (m + 1))).1 ∈ M
            rw [hs_y, ← hsqrt_z]
            exact hp.2.2.2
        · change ‖z‖ • (‖z‖⁻¹ • z) = z
          rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    have hSplit_meas : MeasurableSet SplitSet := by
      let emb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set (E m)) → E m) :=
        MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E m)).compl
      have heq_sp : SplitSet = Prod.map (id : ℝ → ℝ) (Subtype.val : ({0}ᶜ : Set (E m)) → E m) ''
          ((Prod.map id (homeomorphUnitSphereProd (E m))) ⁻¹' PolarSet) := by
        ext ⟨s, v⟩
        simp only [SplitSet, mem_image, Prod.exists, Prod.map_apply, id_eq,
          Subtype.exists, mem_compl_singleton_iff, mem_preimage, Prod.mk.injEq]
        constructor
        · rintro ⟨hv, hp⟩; exact ⟨s, v, hv, hp, rfl, rfl⟩
        · rintro ⟨s', v', hv', hp, rfl, rfl⟩; exact ⟨hv', hp⟩
      rw [heq_sp]
      exact (MeasurableEmbedding.id.prodMap emb).measurableSet_image.mpr
        ((measurable_id.prodMap (homeomorphUnitSphereProd (E m)).measurable) hPolar_meas)
    change ((m : ℝ≥0∞) + 1) * volume Cone_BM = _
    rw [hpre_cone, (split_measure m).measure_preimage hSplit_meas.nullMeasurableSet]
    change ((m : ℝ≥0∞) + 1) *
      ((volume : Measure ℝ).prod (volume : Measure (E m))) SplitSet = _
    rw [polar_split_measure_eq hPolar_meas]
    have hmeas_int : Measurable (fun α : sphere (0 : E m) 1 =>
        ((volume : Measure ℝ).prod (Measure.volumeIoiPow (m - 1)))
          {sr : ℝ × Ioi (0 : ℝ) | (sr.1, (α, sr.2)) ∈ PolarSet}) := by
      let Q : Set (sphere (0 : E m) 1 × (ℝ × Ioi (0 : ℝ))) :=
        {q | (q.2.1, (q.1, q.2.2)) ∈ PolarSet}
      have hQ_meas : MeasurableSet Q :=
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hPolar_meas
      exact measurable_measure_prodMk_left hQ_meas
    rw [← lintegral_const_mul ((m : ℝ≥0∞) + 1) hmeas_int, ← lintegral_indicator hMset]
    apply lintegral_congr
    intro α
    have hmeas_θ : Measurable (fun p : ℝ × Ioi (0 : ℝ) =>
        Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2))) := by fun_prop
    by_cases hα : α ∈ Mset
    · rw [indicator_of_mem hα]
      have hinner : ∫⁻ θ in Icc (a α) (b α),
          Set.indicator M (fun _ => (1 : ℝ≥0∞)) θ ∂(colatMeasure m) =
          colatMeasure m (Icc (a α) (b α) ∩ M) := by
        rw [← lintegral_indicator measurableSet_Icc]
        have hc : (Icc (a α) (b α)).indicator (Set.indicator M (fun _ => (1 : ℝ≥0∞))) =
            (Icc (a α) (b α) ∩ M).indicator (fun _ => 1) := by
          ext θ
          by_cases h1 : θ ∈ Icc (a α) (b α) <;> by_cases h2 : θ ∈ M <;> simp [h1, h2]
        rw [hc, lintegral_indicator (measurableSet_Icc.inter hM), setLIntegral_one]
      rw [hinner]
      unfold colatMeasure
      dsimp only
      rw [Measure.map_apply hmeas_θ (measurableSet_Icc.inter hM),
        Measure.restrict_apply (hmeas_θ (measurableSet_Icc.inter hM)),
        smul_apply, smul_eq_mul]
      congr 1
      congr 1
      ext ⟨s, ρ⟩
      simp [PolarSet, hα, and_comm, and_left_comm, and_assoc]
    · rw [indicator_of_notMem hα]
      have hempty : {sr : ℝ × Ioi (0 : ℝ) | (sr.1, (α, sr.2)) ∈ PolarSet} = ∅ := by
        ext ⟨s, ρ⟩; simp [PolarSet, hα]
      simp [hempty]
  · intro f₁ f₂ _ hf₁ hf₂ h_ind₁ h_ind₂
    simp_rw [Pi.add_apply]
    have hf₁_comp : Measurable (fun y : sphere (0 : E (m + 1)) 1 =>
        f₁ (Real.arccos (split m (y : E (m + 1))).1)) := hf₁.comp hcont_s.measurable
    rw [lintegral_add_left hf₁_comp, h_ind₁, h_ind₂,
      ← lintegral_add_left (hslice_meas f₁ hf₁)]
    apply lintegral_congr
    intro α
    exact (lintegral_add_left hf₁ _).symm
  · intro f hf hmono h_ind
    have hcomp_meas : ∀ k : ℕ,
        Measurable (fun y : sphere (0 : E (m + 1)) 1 =>
          f k (Real.arccos (split m (y : E (m + 1))).1)) :=
      fun k => (hf k).comp hcont_s.measurable
    rw [lintegral_iSup hcomp_meas (fun i j hij y => hmono hij _)]
    simp_rw [h_ind]
    rw [← lintegral_iSup (fun k => hslice_meas (f k) (hf k))
      (fun i j hij α => lintegral_mono (fun θ => hmono hij θ))]
    apply lintegral_congr
    intro α
    exact (lintegral_iSup hf hmono).symm

/-- Full-sphere zonal disintegration corollary: for every `m ≥ 1` and measurable `G : ℝ → ℝ≥0∞`,
`∫⁻ y : S^m, G (arccos (split m y).1) ∂σ = σ_{S^{m-1}}(univ) * ∫⁻ θ, G θ ∂(colatMeasure m)`. -/
theorem lintegral_zonal_full_sphere {m : ℕ} (hm : 1 ≤ m) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ y : sphere (0 : E (m + 1)) 1,
        G (Real.arccos (split m (y : E (m + 1))).1)
          ∂(volume : Measure (E (m + 1))).toSphere =
      ((volume : Measure (E m)).toSphere univ) * ∫⁻ θ, G θ ∂(colatMeasure m) := by
  have hfull : meridianBand m univ (fun _ => 0) (fun _ => Real.pi) =
      {y : sphere (0 : E (m + 1)) 1 | (split m (y : E (m + 1))).2 ≠ 0} := by
    ext y
    constructor
    · rintro ⟨hy_ne, _, _, _⟩; exact hy_ne
    · intro hy_ne; exact ⟨hy_ne, trivial, Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hae : (meridianBand m univ (fun _ => 0) (fun _ => Real.pi) : Set (sphere (0 : E (m + 1)) 1)) =ᵐ[(volume : Measure (E (m + 1))).toSphere]
      univ := by
    rw [hfull]
    apply Filter.eventuallyEqSet_univ.mpr
    rw [mem_ae_iff]
    simpa [compl_setOf] using sphere_poles_measure_zero hm
  have hlhs : ∫⁻ y : sphere (0 : E (m + 1)) 1,
      G (Real.arccos (split m (y : E (m + 1))).1) ∂(volume : Measure (E (m + 1))).toSphere =
      ∫⁻ y in meridianBand m univ (fun _ => 0) (fun _ => Real.pi),
        G (Real.arccos (split m (y : E (m + 1))).1) ∂(volume : Measure (E (m + 1))).toSphere := by
    rw [← setLIntegral_univ, setLIntegral_congr hae.symm]
  rw [hlhs, lintegral_meridianBand hm MeasurableSet.univ measurable_const measurable_const G hG,
    setLIntegral_univ]
  have hsupp : colatMeasure m (Icc 0 Real.pi)ᶜ = 0 := by
    unfold colatMeasure
    dsimp only
    have hm_arccos : Measurable (fun p : ℝ × Ioi (0 : ℝ) =>
        Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2))) := by fun_prop
    rw [Measure.map_apply hm_arccos measurableSet_Icc.compl]
    have hempty : (fun p : ℝ × Ioi (0 : ℝ) =>
        Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2))) ⁻¹' (Icc 0 Real.pi)ᶜ = ∅ := by
      ext p; simp [Real.arccos_nonneg, Real.arccos_le_pi]
    simp [hempty]
  have hIcc_eq : ∫⁻ θ in Icc 0 Real.pi, G θ ∂(colatMeasure m) = ∫⁻ θ, G θ ∂(colatMeasure m) := by
    have hae_colat : (Icc 0 Real.pi : Set ℝ) =ᵐ[colatMeasure m] univ :=
      Filter.eventuallyEqSet_univ.mpr (mem_ae_iff.mpr hsupp)
    rw [setLIntegral_congr hae_colat, setLIntegral_univ]
  simp_rw [hIcc_eq]
  rw [lintegral_const, mul_comm]

/-- Orthogonal inner-product split on `E (m + 1)` under `CapCoordinates.split m`. -/
private lemma split_inner_eq {m : ℕ} (y z : E (m + 1)) :
    ⟪y, z⟫_ℝ = (split m y).1 * (split m z).1 + ⟪(split m y).2, (split m z).2⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [split, RCLike.inner_apply, conj_trivial]
  congr 1
  exact mul_comm _ _

/-- Northern-hemisphere Case B (`0 ≤ θξ ≤ r < π/2`) of `lemma_4_1_sector_band_enclosure`. -/
private lemma sector_band_northern_case_B {m : ℕ} (hm : 1 ≤ m)
    (ξ : sphere (0 : E (m + 1)) 1) {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2)
    (hObtuse : t < Real.sqrt 2) (hsξ_nn : 0 ≤ (split m (ξ : E (m + 1))).1)
    (hCaseB : Real.arccos (split m (ξ : E (m + 1))).1 ≤ 2 * Real.arcsin (t / 2)) :
    let σ := (volume : Measure (E (m + 1))).toSphere
    let θξ := Real.arccos (split m (ξ : E (m + 1))).1
    ∃ (Mset : Set (sphere (0 : E m) 1)) (a b : sphere (0 : E m) 1 → ℝ),
      MeasurableSet Mset ∧ Measurable a ∧ Measurable b ∧
      (∀ α ∈ Mset, 0 ≤ a α ∧ a α ≤ θξ ∧ θξ ≤ b α ∧ b α ≤ Real.pi) ∧
      (cap ξ t \ {y | (split m (y : E (m + 1))).2 = 0} ⊆ meridianBand m Mset a b) ∧
      σ (meridianBand m Mset a b) ≤ 2 * σ (ClosedCaps.closed ξ t) := by
  intro σ θξ
  have hn : 2 ≤ m + 1 := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let r : ℝ := 2 * Real.arcsin (t / 2)
  obtain ⟨hr_pos, hr_pi, hcos_r⟩ := AngularIntegral.chord_angle ht0 ht2
  have hcr_pos : 0 < Real.cos r := by
    rw [hcos_r]
    have ht_sq : t ^ 2 < 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hObtuse
      rwa [Real.sq_sqrt (by norm_num)] at this
    linarith
  have hr_lt_half : r < Real.pi / 2 := by
    by_contra hge; push_neg at hge
    have : Real.cos r ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
    linarith
  have hθξ_le_half : θξ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hsξ_nn
  have hθξ_nn : 0 ≤ θξ := Real.arccos_nonneg _
  let sξ := (split m (ξ : E (m + 1))).1
  let vξ := (split m (ξ : E (m + 1))).2
  have hsξ_sq_vξ : sξ ^ 2 + ‖vξ‖ ^ 2 = 1 := by rw [← split_norm, unit_norm]; ring
  have hsξ_le1 : sξ ≤ 1 := by nlinarith [sq_nonneg ‖vξ‖, sq_nonneg (sξ - 1)]
  have hcos_θξ : Real.cos θξ = sξ := Real.cos_arccos (by linarith) hsξ_le1
  have hsin_θξ : Real.sin θξ = ‖vξ‖ := by
    rw [Real.sin_arccos, show 1 - sξ ^ 2 = ‖vξ‖ ^ 2 by linarith [hsξ_sq_vξ],
      Real.sqrt_sq (norm_nonneg vξ)]
  let defaultPole : sphere (0 : E m) 1 := ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp [EuclideanSpace.single]⟩
  let e₁_dir : sphere (0 : E m) 1 :=
    if hv : vξ = 0 then defaultPole else
      ⟨‖vξ‖⁻¹ • vξ, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hvξ_eq : vξ = Real.sin θξ • (e₁_dir : E m) := by
    rw [hsin_θξ]
    by_cases hv : vξ = 0
    · simp [hv]
    · dsimp [e₁_dir]; rw [dif_neg hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have h_inner_decomp : ∀ y : sphere (0 : E (m + 1)) 1,
      ∀ hy_ne : (split m (y : E (m + 1))).2 ≠ 0,
        let v := (split m (y : E (m + 1))).2
        let α : sphere (0 : E m) 1 := ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]⟩
        let θ := Real.arccos (split m (y : E (m + 1))).1
        ⟪(y : E (m + 1)), (ξ : E (m + 1))⟫_ℝ =
          Real.cos θ * Real.cos θξ + Real.sin θ * Real.sin θξ * ⟪(α : E m), (e₁_dir : E m)⟫_ℝ := by
    intro y hy_ne v α θ
    have hsy_sq : (split m (y : E (m + 1))).1 ^ 2 + ‖v‖ ^ 2 = 1 := by rw [← split_norm, unit_norm]; ring
    have hsy_abs : -1 ≤ (split m (y : E (m + 1))).1 ∧ (split m (y : E (m + 1))).1 ≤ 1 :=
      ⟨by nlinarith [sq_nonneg ‖v‖, sq_nonneg ((split m (y : E (m + 1))).1 + 1)],
       by nlinarith [sq_nonneg ‖v‖, sq_nonneg ((split m (y : E (m + 1))).1 - 1)]⟩
    have hcos_θ : Real.cos θ = (split m (y : E (m + 1))).1 := Real.cos_arccos hsy_abs.1 hsy_abs.2
    have hsin_θ : Real.sin θ = ‖v‖ := by
      rw [Real.sin_arccos, show 1 - (split m (y : E (m + 1))).1 ^ 2 = ‖v‖ ^ 2 by linarith [hsy_sq],
        Real.sqrt_sq (norm_nonneg v)]
    have hv_α : v = Real.sin θ • (α : E m) := by
      rw [hsin_θ]; change v = ‖v‖ • (‖v‖⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy_ne), one_smul]
    rw [split_inner_eq, ← hcos_θ, show (split m (ξ : E (m + 1))).1 = sξ from rfl, ← hcos_θξ,
      show (split m (y : E (m + 1))).2 = v from rfl,
      show (split m (ξ : E (m + 1))).2 = vξ from rfl, hv_α, hvξ_eq,
      real_inner_smul_left, real_inner_smul_right]
    ring
  let cψ_fn : sphere (0 : E m) 1 → ℝ := fun α => ⟪(α : E m), (e₁_dir : E m)⟫_ℝ
  let R_fn : sphere (0 : E m) 1 → ℝ := fun α =>
    Real.sqrt ((Real.cos θξ) ^ 2 + (Real.sin θξ) ^ 2 * (cψ_fn α) ^ 2)
  let φ_fn : sphere (0 : E m) 1 → ℝ := fun α =>
    if 0 ≤ cψ_fn α then Real.arccos (Real.cos θξ / R_fn α)
    else -Real.arccos (Real.cos θξ / R_fn α)
  let θ₂_fn : sphere (0 : E m) 1 → ℝ := fun α =>
    φ_fn α + Real.arccos (Real.cos r / R_fn α)
  let b_fn : sphere (0 : E m) 1 → ℝ := fun α => max (θ₂_fn α) θξ
  have hcψ_cont : Continuous cψ_fn := continuous_subtype_val.inner continuous_const
  have hR_cont : Continuous R_fn := by fun_prop
  have hφ_meas : Measurable φ_fn :=
    Measurable.ite (measurableSet_le measurable_const hcψ_cont.measurable)
      (Real.continuous_arccos.measurable.comp (measurable_const.div hR_cont.measurable))
      ((Real.continuous_arccos.measurable.comp (measurable_const.div hR_cont.measurable)).neg)
  have hb_meas : Measurable b_fn :=
    (hφ_meas.add (Real.continuous_arccos.measurable.comp
      (measurable_const.div hR_cont.measurable))).max measurable_const
  have hcos_ξ_ge : Real.cos r ≤ Real.cos θξ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθξ_nn, by linarith⟩ ⟨hr_pos.le, by linarith⟩ hCaseB
  have hR_ge_cos : ∀ α, Real.cos θξ ≤ R_fn α := fun α => by
    rw [← Real.sqrt_sq (hcr_pos.le.trans hcos_ξ_ge)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin θξ * cψ_fn α)])
  have hR_pos : ∀ α, 0 < R_fn α := fun α => lt_of_lt_of_le hcr_pos (hcos_ξ_ge.trans (hR_ge_cos α))
  have hR_le1 : ∀ α, R_fn α ≤ 1 := fun α => by
    rw [← Real.sqrt_one]; apply Real.sqrt_le_sqrt
    have h1 : (cψ_fn α) ^ 2 ≤ 1 := by
      have habs := abs_real_inner_le_norm (α : E m) (e₁_dir : E m)
      rw [unit_norm, unit_norm, mul_one] at habs
      rw [← sq_abs]
      nlinarith [abs_nonneg (cψ_fn α)]
    have h2 := Real.cos_sq_add_sin_sq θξ
    nlinarith [sq_nonneg (Real.sin θξ)]
  have h_eval_B : ∀ α θ,
      Real.cos θ * Real.cos θξ + Real.sin θ * Real.sin θξ * cψ_fn α =
        R_fn α * Real.cos (θ - φ_fn α) := by
    intro α θ
    have hcos_φ : Real.cos (φ_fn α) = Real.cos θξ / R_fn α := by
      have hle1 : Real.cos θξ / R_fn α ≤ 1 := (div_le_one (hR_pos α)).mpr (hR_ge_cos α)
      have hnn : -1 ≤ Real.cos θξ / R_fn α := by
        have : 0 ≤ Real.cos θξ / R_fn α := div_nonneg (hcr_pos.le.trans hcos_ξ_ge) (hR_pos α).le
        linarith
      dsimp [φ_fn]; split_ifs
      · exact Real.cos_arccos hnn hle1
      · rw [Real.cos_neg, Real.cos_arccos hnn hle1]
    have hsin_φ : Real.sin (φ_fn α) = Real.sin θξ * cψ_fn α / R_fn α := by
      have hsq_id : 1 - (Real.cos θξ / R_fn α) ^ 2 =
          (Real.sin θξ * |cψ_fn α| / R_fn α) ^ 2 := by
        have hR2 : (R_fn α) ^ 2 = (Real.cos θξ) ^ 2 + (Real.sin θξ) ^ 2 * (cψ_fn α) ^ 2 :=
          Real.sq_sqrt (by positivity)
        field_simp [(hR_pos α).ne']
        rw [sq_abs]; linarith [hR2]
      have hsin_nn : 0 ≤ Real.sin θξ := Real.sin_nonneg_of_nonneg_of_le_pi hθξ_nn (by linarith)
      dsimp [φ_fn]; split_ifs with hc
      · rw [Real.sin_arccos, hsq_id, Real.sqrt_sq (by positivity), abs_of_nonneg hc]
      · push_neg at hc
        rw [Real.sin_neg, Real.sin_arccos, hsq_id, Real.sqrt_sq (by positivity), abs_of_neg hc]
        ring
    rw [Real.cos_sub, hcos_φ, hsin_φ]
    field_simp [(hR_pos α).ne']
  have h_arccos_le : ∀ α, Real.arccos (Real.cos θξ / R_fn α) ≤ Real.arccos (Real.cos r / R_fn α) :=
    fun α => Real.strictAntiOn_arccos.antitoneOn
      ⟨by have : 0 ≤ Real.cos r / R_fn α := div_nonneg hcr_pos.le (hR_pos α).le; linarith,
       (div_le_one (hR_pos α)).mpr (hcos_ξ_ge.trans (hR_ge_cos α))⟩
      ⟨by have : 0 ≤ Real.cos θξ / R_fn α := div_nonneg (hcr_pos.le.trans hcos_ξ_ge) (hR_pos α).le; linarith,
       (div_le_one (hR_pos α)).mpr (hR_ge_cos α)⟩
      ((div_le_div_iff_of_pos_right (hR_pos α)).mpr hcos_ξ_ge)
  have hθ₂_bounds : ∀ α, 0 ≤ θ₂_fn α ∧ θ₂_fn α ≤ Real.pi := by
    intro α
    have h1 := h_arccos_le α
    have h_half1 : Real.arccos (Real.cos θξ / R_fn α) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (div_nonneg (hcr_pos.le.trans hcos_ξ_ge) (hR_pos α).le)
    have h_half2 : Real.arccos (Real.cos r / R_fn α) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (div_nonneg hcr_pos.le (hR_pos α).le)
    dsimp [θ₂_fn, φ_fn]; split_ifs
    · exact ⟨add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _), by linarith⟩
    · exact ⟨by linarith, by linarith [Real.arccos_nonneg (Real.cos θξ / R_fn α)]⟩
  refine ⟨univ, fun _ => 0, b_fn, MeasurableSet.univ, measurable_const, hb_meas, ?_, ?_, ?_⟩
  · intro α _
    exact ⟨le_rfl, hθξ_nn, le_max_right _ _, max_le (hθ₂_bounds α).2 (by linarith)⟩
  · intro y ⟨hy_cap, hy_ne⟩
    refine ⟨hy_ne, trivial, Real.arccos_nonneg _, ?_⟩
    have hgt := (ConeSurface.chord ht0).mp hy_cap
    rw [← hcos_r, h_inner_decomp y hy_ne, h_eval_B] at hgt
    let v := (split m (y : E (m + 1))).2
    let α : sphere (0 : E m) 1 := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]⟩
    let θ := Real.arccos (split m (y : E (m + 1))).1
    change Real.cos r < R_fn α * Real.cos (θ - φ_fn α) at hgt
    have hcos_gt : Real.cos (Real.arccos (Real.cos r / R_fn α)) < Real.cos (θ - φ_fn α) := by
      rw [Real.cos_arccos (by have : 0 ≤ Real.cos r / R_fn α := div_nonneg hcr_pos.le (hR_pos α).le; linarith)
          ((div_le_one (hR_pos α)).mpr (hcos_ξ_ge.trans (hR_ge_cos α)))]
      exact (div_lt_iff₀ (hR_pos α)).mpr (by linarith)
    have habs_lt : |θ - φ_fn α| < Real.arccos (Real.cos r / R_fn α) := by
      by_contra hge; push_neg at hge
      have hφ_abs : |φ_fn α| ≤ Real.pi / 2 := by
        dsimp [φ_fn]; split_ifs <;> rw [abs_le] <;>
          refine ⟨?_, ?_⟩ <;> linarith [Real.arccos_nonneg (Real.cos θξ / R_fn α),
            Real.arccos_le_pi_div_two.mpr (div_nonneg (hcr_pos.le.trans hcos_ξ_ge) (hR_pos α).le)]
      have habs_pi : |θ - φ_fn α| ≤ Real.pi := by
        by_contra hgt_pi; push_neg at hgt_pi
        have hle_32 : |θ - φ_fn α| ≤ 3 * Real.pi / 2 := by
          rw [abs_le] at hφ_abs ⊢
          exact ⟨by linarith [Real.arccos_nonneg (split m (y : E (m + 1))).1, Real.arccos_le_pi (split m (y : E (m + 1))).1],
                 by linarith [Real.arccos_nonneg (split m (y : E (m + 1))).1, Real.arccos_le_pi (split m (y : E (m + 1))).1]⟩
        have hcos_np : Real.cos (|θ - φ_fn α|) ≤ 0 := by
          have hneg : Real.cos (|θ - φ_fn α|) = -Real.cos (|θ - φ_fn α| - Real.pi) := by
            simp [Real.cos_sub_pi]
          rw [hneg]
          have hnn_c : 0 ≤ Real.cos (|θ - φ_fn α| - Real.pi) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          linarith
        rw [Real.cos_abs] at hcos_np
        have hpos_c : 0 < Real.cos (θ - φ_fn α) :=
          pos_of_mul_pos_right (hcr_pos.trans hgt) (hR_pos α).le
        linarith
      have hle := Real.strictAntiOn_cos.antitoneOn
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨abs_nonneg _, habs_pi⟩ hge
      rw [Real.cos_abs] at hle
      exact not_lt_of_ge hle hcos_gt
    have hθ_le : θ ≤ θ₂_fn α := by rw [abs_lt] at habs_lt; dsimp [θ₂_fn]; linarith
    exact hθ_le.trans (le_max_left _ _)
  · let t₀ := 2 * Real.sin (θξ / 2)
    have hsub_union : meridianBand m univ (fun _ => 0) b_fn ⊆
        ClosedCaps.closed ξ t ∪ ClosedCaps.closed (pole m) t₀ := by
      intro y ⟨hy_ne, _, hθ0, hθb⟩
      let v := (split m (y : E (m + 1))).2
      let α : sphere (0 : E m) 1 := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]⟩
      let θ := Real.arccos (split m (y : E (m + 1))).1
      change θ ≤ max (θ₂_fn α) θξ at hθb
      rcases le_or_gt θ θξ with hle_ξ | hgt_ξ
      · right
        have ht₀_nn : 0 ≤ t₀ := by
          dsimp [t₀]; exact mul_nonneg (by norm_num)
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        have hsy_sq : (split m (y : E (m + 1))).1 ^ 2 + ‖v‖ ^ 2 = 1 := by
          rw [← split_norm, unit_norm]; ring
        have hsy1 : -1 ≤ (split m (y : E (m + 1))).1 ∧ (split m (y : E (m + 1))).1 ≤ 1 :=
          ⟨by nlinarith [sq_nonneg ‖v‖, sq_nonneg ((split m (y : E (m + 1))).1 + 1)],
           by nlinarith [sq_nonneg ‖v‖, sq_nonneg ((split m (y : E (m + 1))).1 - 1)]⟩
        have hcos_θ : Real.cos θ = (split m (y : E (m + 1))).1 := Real.cos_arccos hsy1.1 hsy1.2
        have hcos_ge : Real.cos θξ ≤ ⟪(y : E (m + 1)), (pole m : E (m + 1))⟫_ℝ := by
          rw [split_inner, ← hcos_θ]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0, Real.arccos_le_pi _⟩
            ⟨hθξ_nn, by linarith⟩ hle_ξ
        have hcos_half : Real.cos θξ = 1 - t₀ ^ 2 / 2 := by
          dsimp [t₀]
          have h1 : Real.cos θξ = Real.cos (2 * (θξ / 2)) := by ring_nf
          rw [h1, Real.cos_two_mul, Real.cos_sq']
          ring
        change ‖(y : E (m + 1)) - (pole m : E (m + 1))‖ ≤ t₀
        have hns := norm_sub_sq_real (y : E (m + 1)) (pole m : E (m + 1))
        rw [unit_norm, unit_norm] at hns
        have hsq_le : ‖(y : E (m + 1)) - (pole m : E (m + 1))‖ ^ 2 ≤ t₀ ^ 2 := by linarith
        nlinarith [norm_nonneg ((y : E (m + 1)) - (pole m : E (m + 1))), ht₀_nn]
      · left
        have hle_θ₂ : θ ≤ θ₂_fn α := by
          rcases le_total (θ₂_fn α) θξ with hm1 | hm2
          · rw [max_eq_right hm1] at hθb; linarith
          · rwa [max_eq_left hm2] at hθb
        have habs_le : |θ - φ_fn α| ≤ Real.arccos (Real.cos r / R_fn α) := by
          have hθ0' : 0 ≤ θ := Real.arccos_nonneg _
          have harc_le := h_arccos_le α
          have harc_nn1 : 0 ≤ Real.arccos (Real.cos θξ / R_fn α) := Real.arccos_nonneg _
          have harc_nn2 : 0 ≤ Real.arccos (Real.cos r / R_fn α) := Real.arccos_nonneg _
          rw [abs_le]
          refine ⟨?_, by dsimp [θ₂_fn] at hle_θ₂; linarith⟩
          dsimp [φ_fn]; split_ifs <;> linarith
        have hle_c := Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, habs_le.trans (Real.arccos_le_pi _)⟩
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ habs_le
        rw [Real.cos_abs, Real.cos_arccos
          (by have : 0 ≤ Real.cos r / R_fn α := div_nonneg hcr_pos.le (hR_pos α).le; linarith)
          ((div_le_one (hR_pos α)).mpr (hcos_ξ_ge.trans (hR_ge_cos α)))] at hle_c
        have hprod := mul_le_mul_of_nonneg_left hle_c (hR_pos α).le
        rw [mul_div_cancel₀ _ (hR_pos α).ne', ← h_eval_B, ← h_inner_decomp y hy_ne, hcos_r] at hprod
        change ‖(y : E (m + 1)) - (ξ : E (m + 1))‖ ≤ t
        have hns := norm_sub_sq_real (y : E (m + 1)) (ξ : E (m + 1))
        rw [unit_norm, unit_norm] at hns
        have hsq_le : ‖(y : E (m + 1)) - (ξ : E (m + 1))‖ ^ 2 ≤ t ^ 2 := by linarith
        nlinarith [norm_nonneg ((y : E (m + 1)) - (ξ : E (m + 1)))]
    have ht₀_le_t : t₀ ≤ t := by
      have hr_eq : t = 2 * Real.sin (r / 2) := by
        dsimp [r]
        rw [mul_div_cancel_left₀ _ (by norm_num), Real.sin_arcsin (by linarith) (by linarith)]
        ring
      rw [hr_eq]
      exact mul_le_mul_of_nonneg_left
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
        (by norm_num)
    have ht₀_nn : 0 ≤ t₀ := by
      dsimp [t₀]; exact mul_nonneg (by norm_num)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    have hcap_le : σ (ClosedCaps.closed (pole m) t₀) ≤ σ (ClosedCaps.closed ξ t) := by
      have h1 := ClosedCaps.formula hn (pole m) ht₀_nn (ht₀_le_t.trans ht2)
      have hsub_t0 : ClosedCaps.closed ξ t₀ ⊆ ClosedCaps.closed ξ t :=
        fun y hy => le_trans hy ht₀_le_t
      have h1' := ClosedCaps.formula hn ξ ht₀_nn (ht₀_le_t.trans ht2)
      have heq_real : σ.real (ClosedCaps.closed (pole m) t₀) = σ.real (ClosedCaps.closed ξ t₀) :=
        h1.trans h1'.symm
      rw [← ofReal_measureReal (measure_ne_top σ _), heq_real,
        ofReal_measureReal (measure_ne_top σ _)]
      exact measure_mono hsub_t0
    calc
      σ (meridianBand m univ (fun _ => 0) b_fn)
        ≤ σ (ClosedCaps.closed ξ t ∪ ClosedCaps.closed (pole m) t₀) := measure_mono hsub_union
      _ ≤ σ (ClosedCaps.closed ξ t) + σ (ClosedCaps.closed (pole m) t₀) := measure_union_le _ _
      _ ≤ σ (ClosedCaps.closed ξ t) + σ (ClosedCaps.closed ξ t) := add_le_add le_rfl hcap_le
      _ = 2 * σ (ClosedCaps.closed ξ t) := (two_mul _).symm

/-- Northern-hemisphere Case C (`0 < r < θξ ≤ π/2`) of `lemma_4_1_sector_band_enclosure`. -/
private lemma sector_band_northern_case_C {m : ℕ} (hm : 1 ≤ m)
    (ξ : sphere (0 : E (m + 1)) 1) {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2)
    (hObtuse : t < Real.sqrt 2) (hsξ_nn : 0 ≤ (split m (ξ : E (m + 1))).1)
    (hCaseC : 2 * Real.arcsin (t / 2) < Real.arccos (split m (ξ : E (m + 1))).1) :
    let σ := (volume : Measure (E (m + 1))).toSphere
    let θξ := Real.arccos (split m (ξ : E (m + 1))).1
    ∃ (Mset : Set (sphere (0 : E m) 1)) (a b : sphere (0 : E m) 1 → ℝ),
      MeasurableSet Mset ∧ Measurable a ∧ Measurable b ∧
      (∀ α ∈ Mset, 0 ≤ a α ∧ a α ≤ θξ ∧ θξ ≤ b α ∧ b α ≤ Real.pi) ∧
      (cap ξ t \ {y | (split m (y : E (m + 1))).2 = 0} ⊆ meridianBand m Mset a b) ∧
      σ (meridianBand m Mset a b) ≤ 2 * σ (ClosedCaps.closed ξ t) := by
  intro σ θξ
  have hn : 2 ≤ m + 1 := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let r : ℝ := 2 * Real.arcsin (t / 2)
  obtain ⟨hr_pos, hr_pi, hcos_r⟩ := AngularIntegral.chord_angle ht0 ht2
  have hcr_pos : 0 < Real.cos r := by
    rw [hcos_r]
    have ht_sq : t ^ 2 < 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hObtuse
      rwa [Real.sq_sqrt (by norm_num)] at this
    linarith
  have hθξ_le_half : θξ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hsξ_nn
  have hθξ_nn : 0 ≤ θξ := Real.arccos_nonneg _
  let sξ := (split m (ξ : E (m + 1))).1
  let vξ := (split m (ξ : E (m + 1))).2
  have hsξ_sq_vξ : sξ ^ 2 + ‖vξ‖ ^ 2 = 1 := by rw [← split_norm, unit_norm]; ring
  have hsξ_le1 : sξ ≤ 1 := by nlinarith [sq_nonneg ‖vξ‖, sq_nonneg (sξ - 1)]
  have hcos_θξ : Real.cos θξ = sξ := Real.cos_arccos (by linarith) hsξ_le1
  have hsin_θξ : Real.sin θξ = ‖vξ‖ := by
    rw [Real.sin_arccos, show 1 - sξ ^ 2 = ‖vξ‖ ^ 2 by linarith [hsξ_sq_vξ],
      Real.sqrt_sq (norm_nonneg vξ)]
  let defaultPole : sphere (0 : E m) 1 := ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp [EuclideanSpace.single]⟩
  let e₁_dir : sphere (0 : E m) 1 :=
    if hv : vξ = 0 then defaultPole else
      ⟨‖vξ‖⁻¹ • vξ, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hvξ_eq : vξ = Real.sin θξ • (e₁_dir : E m) := by
    rw [hsin_θξ]
    by_cases hv : vξ = 0
    · simp [hv]
    · dsimp [e₁_dir]; rw [dif_neg hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have h_inner_decomp : ∀ y : sphere (0 : E (m + 1)) 1,
      ∀ hy_ne : (split m (y : E (m + 1))).2 ≠ 0,
        let v := (split m (y : E (m + 1))).2
        let α : sphere (0 : E m) 1 := ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]⟩
        let θ := Real.arccos (split m (y : E (m + 1))).1
        ⟪(y : E (m + 1)), (ξ : E (m + 1))⟫_ℝ =
          Real.cos θ * Real.cos θξ + Real.sin θ * Real.sin θξ * ⟪(α : E m), (e₁_dir : E m)⟫_ℝ := by
    intro y hy_ne v α θ
    have hsy_sq : (split m (y : E (m + 1))).1 ^ 2 + ‖v‖ ^ 2 = 1 := by rw [← split_norm, unit_norm]; ring
    have hsy_abs : -1 ≤ (split m (y : E (m + 1))).1 ∧ (split m (y : E (m + 1))).1 ≤ 1 :=
      ⟨by nlinarith [sq_nonneg ‖v‖, sq_nonneg ((split m (y : E (m + 1))).1 + 1)],
       by nlinarith [sq_nonneg ‖v‖, sq_nonneg ((split m (y : E (m + 1))).1 - 1)]⟩
    have hcos_θ : Real.cos θ = (split m (y : E (m + 1))).1 := Real.cos_arccos hsy_abs.1 hsy_abs.2
    have hsin_θ : Real.sin θ = ‖v‖ := by
      rw [Real.sin_arccos, show 1 - (split m (y : E (m + 1))).1 ^ 2 = ‖v‖ ^ 2 by linarith [hsy_sq],
        Real.sqrt_sq (norm_nonneg v)]
    have hv_α : v = Real.sin θ • (α : E m) := by
      rw [hsin_θ]; change v = ‖v‖ • (‖v‖⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy_ne), one_smul]
    rw [split_inner_eq, ← hcos_θ, show (split m (ξ : E (m + 1))).1 = sξ from rfl, ← hcos_θξ,
      show (split m (y : E (m + 1))).2 = v from rfl,
      show (split m (ξ : E (m + 1))).2 = vξ from rfl, hv_α, hvξ_eq,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hs₀_pos : 0 < Real.sin θξ := Real.sin_pos_of_pos_of_lt_pi (hr_pos.trans hCaseC) (by linarith)
  have hcr_gt_c₀ : Real.cos θξ < Real.cos r :=
    Real.strictAntiOn_cos ⟨hr_pos.le, by linarith⟩ ⟨hθξ_nn, by linarith⟩ hCaseC
  let q := Real.sqrt (Real.cos r ^ 2 - Real.cos θξ ^ 2)
  have hq_sq : q ^ 2 = Real.cos r ^ 2 - Real.cos θξ ^ 2 := Real.sq_sqrt (by nlinarith)
  let cψ_fn : sphere (0 : E m) 1 → ℝ := fun α => ⟪(α : E m), (e₁_dir : E m)⟫_ℝ
  let Mset : Set (sphere (0 : E m) 1) := {α | q / Real.sin θξ < cψ_fn α}
  let Rψ_fn : sphere (0 : E m) 1 → ℝ :=
    fun α => Real.sqrt (Real.cos θξ ^ 2 + Real.sin θξ ^ 2 * (cψ_fn α) ^ 2)
  let θ₁_fn : sphere (0 : E m) 1 → ℝ :=
    fun α => Real.arccos (Real.cos θξ / Rψ_fn α) - Real.arccos (Real.cos r / Rψ_fn α)
  let θ₂_fn : sphere (0 : E m) 1 → ℝ :=
    fun α => Real.arccos (Real.cos θξ / Rψ_fn α) + Real.arccos (Real.cos r / Rψ_fn α)
  let b_fn : sphere (0 : E m) 1 → ℝ := fun α => max θξ (θ₂_fn α)
  have hcψ_cont : Continuous cψ_fn := continuous_subtype_val.inner continuous_const
  have hMset_meas : MeasurableSet Mset := (isOpen_lt continuous_const hcψ_cont).measurableSet
  have hRψ_cont : Continuous Rψ_fn := by fun_prop
  have hθ₁_meas : Measurable θ₁_fn :=
    (Real.continuous_arccos.measurable.comp (measurable_const.div hRψ_cont.measurable)).sub
      (Real.continuous_arccos.measurable.comp (measurable_const.div hRψ_cont.measurable))
  have hb_meas : Measurable b_fn :=
    measurable_const.max
      ((Real.continuous_arccos.measurable.comp (measurable_const.div hRψ_cont.measurable)).add
        (Real.continuous_arccos.measurable.comp (measurable_const.div hRψ_cont.measurable)))
  have hcψ_le1 : ∀ α : sphere (0 : E m) 1, cψ_fn α ≤ 1 := fun α => by
    have := real_inner_le_norm (α : E m) (e₁_dir : E m)
    rwa [unit_norm, unit_norm, mul_one] at this
  let z_tan : E (m + 1) :=
    WithLp.toLp 2 (Fin.cases (Real.cos θξ / Real.cos r) (fun i => (q / Real.cos r) * (e₁_dir : E m).ofLp i))
  have hz_tan_split1 : (split m z_tan).1 = Real.cos θξ / Real.cos r := rfl
  have hz_tan_split2 : (split m z_tan).2 = (q / Real.cos r) • (e₁_dir : E m) := by ext i; rfl
  have hz_tan_norm : ‖z_tan‖ = 1 := by
    have hsq : ‖z_tan‖ ^ 2 = 1 := by
      rw [split_norm, hz_tan_split1, hz_tan_split2, norm_smul, unit_norm, mul_one,
        Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hcr_pos.le)]
      field_simp [hcr_pos.ne']
      linarith [hq_sq]
    nlinarith [norm_nonneg z_tan]
  let ξ_tan : sphere (0 : E (m + 1)) 1 :=
    ⟨z_tan, by simpa [mem_sphere, dist_zero_right] using hz_tan_norm⟩
  refine ⟨Mset, θ₁_fn, b_fn, hMset_meas, hθ₁_meas, hb_meas, ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨⟨h1, h2, h3⟩, _, _, _⟩ :=
      lemma_4_2_tangent_cap_inclusion hr_pos hCaseC hθξ_le_half (hcψ_le1 α) hα
    exact ⟨h1.le, h2.le, le_max_left _ _, max_le (by linarith) h3.le⟩
  · intro y ⟨hy_cap, hy_ne⟩
    have hgt := (ConeSurface.chord ht0).mp hy_cap
    rw [← hcos_r, h_inner_decomp y hy_ne] at hgt
    let v := (split m (y : E (m + 1))).2
    let α : sphere (0 : E m) 1 := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]⟩
    let θ := Real.arccos (split m (y : E (m + 1))).1
    change Real.cos r < Real.cos θ * Real.cos θξ + Real.sin θ * Real.sin θξ * cψ_fn α at hgt
    have hα_mem : α ∈ Mset := by
      change q / Real.sin θξ < cψ_fn α
      rw [div_lt_iff₀ hs₀_pos]
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      by_contra hle; push_neg at hle
      rw [mul_comm] at hle
      by_cases hcψ_nn : 0 ≤ cψ_fn α
      · have hcs : (Real.cos θξ * Real.cos θ + Real.sin θξ * cψ_fn α * Real.sin θ) ^ 2 ≤
            (Real.cos θξ ^ 2 + (Real.sin θξ * cψ_fn α) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          nlinarith [sq_nonneg (Real.cos θξ * Real.sin θ - Real.sin θξ * cψ_fn α * Real.cos θ)]
        rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
        have hle_cr2 : Real.cos θξ ^ 2 + (Real.sin θξ * cψ_fn α) ^ 2 ≤ Real.cos r ^ 2 := by
          have hnn_prod : 0 ≤ Real.sin θξ * cψ_fn α := mul_nonneg hs₀_pos.le hcψ_nn
          have hnn_q : 0 ≤ q := Real.sqrt_nonneg _
          have : (Real.sin θξ * cψ_fn α) ^ 2 ≤ q ^ 2 := by nlinarith
          linarith [hq_sq]
        nlinarith [hcr_pos]
      · push_neg at hcψ_nn
        have h1 : Real.sin θ * Real.sin θξ * cψ_fn α ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsin_nn hs₀_pos.le) hcψ_nn.le
        have h2 : Real.cos θ * Real.cos θξ ≤ Real.cos θξ := by
          nlinarith [Real.cos_le_one θ, hsξ_nn, hcos_θξ]
        linarith
    obtain ⟨_, hIoo, _, _⟩ :=
      lemma_4_2_tangent_cap_inclusion hr_pos hCaseC hθξ_le_half (hcψ_le1 α) hα_mem
    have hgt' : Real.cos r < Real.cos θξ * Real.cos θ + Real.sin θξ * cψ_fn α * Real.sin θ := by
      linarith
    have hmem := hIoo θ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hgt'
    exact ⟨hy_ne, hα_mem, hmem.1.le, hmem.2.le.trans (le_max_right _ _)⟩
  · have hsub_union : meridianBand m Mset θ₁_fn b_fn ⊆
        ClosedCaps.closed ξ_tan t ∪ ClosedCaps.closed ξ t := by
      intro y ⟨hy_ne, hα_mem, hθ1, hθb⟩
      let v := (split m (y : E (m + 1))).2
      let α : sphere (0 : E m) 1 := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]⟩
      let θ := Real.arccos (split m (y : E (m + 1))).1
      change θ₁_fn α ≤ θ at hθ1
      change θ ≤ max θξ (θ₂_fn α) at hθb
      obtain ⟨_, _, h_cap_ξ, h_cap_tan⟩ :=
        lemma_4_2_tangent_cap_inclusion hr_pos hCaseC hθξ_le_half (hcψ_le1 α) hα_mem
      rcases le_or_gt θ θξ with hle_ξ | hgt_ξ
      · left
        have htan_ge : Real.cos r ≤
            (Real.cos θξ / Real.cos r) * Real.cos θ + (q / Real.cos r) * cψ_fn α * Real.sin θ :=
          h_cap_tan θ ⟨hθ1, hle_ξ⟩
        have hsy_sq : (split m (y : E (m + 1))).1 ^ 2 + ‖v‖ ^ 2 = 1 := by
          rw [← split_norm, unit_norm]; ring
        have hsy_abs : -1 ≤ (split m (y : E (m + 1))).1 ∧ (split m (y : E (m + 1))).1 ≤ 1 :=
          ⟨by nlinarith [sq_nonneg ‖v‖, sq_nonneg ((split m (y : E (m + 1))).1 + 1)],
           by nlinarith [sq_nonneg ‖v‖, sq_nonneg ((split m (y : E (m + 1))).1 - 1)]⟩
        have hcos_θ : Real.cos θ = (split m (y : E (m + 1))).1 := Real.cos_arccos hsy_abs.1 hsy_abs.2
        have hsin_θ : Real.sin θ = ‖v‖ := by
          rw [Real.sin_arccos, show 1 - (split m (y : E (m + 1))).1 ^ 2 = ‖v‖ ^ 2 by linarith [hsy_sq],
            Real.sqrt_sq (norm_nonneg v)]
        have hv_α : v = Real.sin θ • (α : E m) := by
          rw [hsin_θ]; change v = ‖v‖ • (‖v‖⁻¹ • v)
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy_ne), one_smul]
        have hsplit_inner := split_inner_eq (y : E (m + 1)) z_tan
        rw [hz_tan_split1, hz_tan_split2, ← hcos_θ,
          show (split m (y : E (m + 1))).2 = v from rfl, hv_α,
          real_inner_smul_left, real_inner_smul_right] at hsplit_inner
        have hinner_ge : 1 - t ^ 2 / 2 ≤ ⟪(y : E (m + 1)), (ξ_tan : E (m + 1))⟫_ℝ := by
          rw [← hcos_r]
          change Real.cos r ≤ ⟪(y : E (m + 1)), z_tan⟫_ℝ
          rw [hsplit_inner]
          change Real.cos r ≤ Real.cos θ * (Real.cos θξ / Real.cos r) +
            Real.sin θ * ((q / Real.cos r) * cψ_fn α)
          linarith [htan_ge]
        change ‖(y : E (m + 1)) - (ξ_tan : E (m + 1))‖ ≤ t
        have hns := norm_sub_sq_real (y : E (m + 1)) (ξ_tan : E (m + 1))
        rw [unit_norm, unit_norm] at hns
        have hsq_le : ‖(y : E (m + 1)) - (ξ_tan : E (m + 1))‖ ^ 2 ≤ t ^ 2 := by linarith
        nlinarith [norm_nonneg ((y : E (m + 1)) - (ξ_tan : E (m + 1))), ht0]
      · right
        have hle_θ₂ : θ ≤ θ₂_fn α := by
          rcases le_total θξ (θ₂_fn α) with hm1 | hm2
          · rwa [max_eq_right hm1] at hθb
          · rw [max_eq_left hm2] at hθb; linarith
        have hξ_ge : Real.cos r ≤
            Real.cos θξ * Real.cos θ + Real.sin θξ * cψ_fn α * Real.sin θ :=
          h_cap_ξ θ ⟨hθ1, hle_θ₂⟩
        have hinner_ge : 1 - t ^ 2 / 2 ≤ ⟪(y : E (m + 1)), (ξ : E (m + 1))⟫_ℝ := by
          rw [← hcos_r, h_inner_decomp y hy_ne]
          linarith [hξ_ge]
        change ‖(y : E (m + 1)) - (ξ : E (m + 1))‖ ≤ t
        have hns := norm_sub_sq_real (y : E (m + 1)) (ξ : E (m + 1))
        rw [unit_norm, unit_norm] at hns
        have hsq_le : ‖(y : E (m + 1)) - (ξ : E (m + 1))‖ ^ 2 ≤ t ^ 2 := by linarith
        nlinarith [norm_nonneg ((y : E (m + 1)) - (ξ : E (m + 1))), ht0]
    have heq_tan : σ (ClosedCaps.closed ξ_tan t) = σ (ClosedCaps.closed ξ t) := by
      have h1 := ClosedCaps.formula hn ξ_tan ht0.le ht2
      have h2 := ClosedCaps.formula hn ξ ht0.le ht2
      rw [← ofReal_measureReal (measure_ne_top σ _), h1, ← h2,
        ofReal_measureReal (measure_ne_top σ _)]
    calc
      σ (meridianBand m Mset θ₁_fn b_fn)
        ≤ σ (ClosedCaps.closed ξ_tan t ∪ ClosedCaps.closed ξ t) := measure_mono hsub_union
      _ ≤ σ (ClosedCaps.closed ξ_tan t) + σ (ClosedCaps.closed ξ t) := measure_union_le _ _
      _ = 2 * σ (ClosedCaps.closed ξ t) := by rw [heq_tan, two_mul]

/-- **All-Latitude Spherical Sector-Band Enclosure (`Lemma 4.1`):**
For every `m ≥ 1`, every center `ξ₀ ∈ S^m`, and every chordal radius `t ∈ (0, 2]`, there exist a
measurable meridian set `Mset ⊆ S^{m-1}` and measurable endpoint maps `a, b : S^{m-1} → ℝ` such that:
1. `0 ≤ a α ∧ a α ≤ arccos (split m ξ₀).1 ∧ arccos (split m ξ₀).1 ≤ b α ∧ b α ≤ π` for all `α ∈ Mset`;
2. `cap ξ₀ t \ {poles} ⊆ meridianBand m Mset a b`;
3. `σ(meridianBand m Mset a b) ≤ 2 * σ(ClosedCaps.closed ξ₀ t)`. -/
theorem lemma_4_1_sector_band_enclosure {m : ℕ} (hm : 1 ≤ m)
    (ξ₀ : sphere (0 : E (m + 1)) 1) {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    let σ := (volume : Measure (E (m + 1))).toSphere
    let θ₀ := Real.arccos (split m (ξ₀ : E (m + 1))).1
    ∃ (Mset : Set (sphere (0 : E m) 1)) (a b : sphere (0 : E m) 1 → ℝ),
      MeasurableSet Mset ∧ Measurable a ∧ Measurable b ∧
      (∀ α ∈ Mset, 0 ≤ a α ∧ a α ≤ θ₀ ∧ θ₀ ≤ b α ∧ b α ≤ Real.pi) ∧
      (cap ξ₀ t \ {y | (split m (y : E (m + 1))).2 = 0} ⊆ meridianBand m Mset a b) ∧
      σ (meridianBand m Mset a b) ≤ 2 * σ (ClosedCaps.closed ξ₀ t) := by
  intro σ θ₀
  have hn : 2 ≤ m + 1 := by omega
  by_cases hObtuse : Real.sqrt 2 ≤ t
  · refine ⟨univ, fun _ => 0, fun _ => Real.pi, MeasurableSet.univ, measurable_const,
      measurable_const, ?_, ?_, ?_⟩
    · intro _ _
      exact ⟨le_rfl, Real.arccos_nonneg _, Real.arccos_le_pi _, le_rfl⟩
    · intro y ⟨_, hy_ne⟩
      exact ⟨hy_ne, trivial, Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    · have hhalf := SphericalMaximal.obtuse_cap_area_lower hn ξ₀ hObtuse ht2
      have htot : σ.real univ ≤ 2 * σ.real (ClosedCaps.closed ξ₀ t) := by linarith
      calc
        σ (meridianBand m univ (fun _ => 0) (fun _ => Real.pi))
          ≤ σ univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal (σ.real univ) := (ofReal_measureReal (measure_ne_top σ univ)).symm
        _ ≤ ENNReal.ofReal (2 * σ.real (ClosedCaps.closed ξ₀ t)) := ENNReal.ofReal_le_ofReal htot
        _ = 2 * σ (ClosedCaps.closed ξ₀ t) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
              ofReal_measureReal (measure_ne_top σ _)]
  · push_neg at hObtuse
    have hNorthern : ∀ ξ : sphere (0 : E (m + 1)) 1, 0 ≤ (split m (ξ : E (m + 1))).1 →
        let θξ := Real.arccos (split m (ξ : E (m + 1))).1
        ∃ (Mset : Set (sphere (0 : E m) 1)) (a b : sphere (0 : E m) 1 → ℝ),
          MeasurableSet Mset ∧ Measurable a ∧ Measurable b ∧
          (∀ α ∈ Mset, 0 ≤ a α ∧ a α ≤ θξ ∧ θξ ≤ b α ∧ b α ≤ Real.pi) ∧
          (cap ξ t \ {y | (split m (y : E (m + 1))).2 = 0} ⊆ meridianBand m Mset a b) ∧
          σ (meridianBand m Mset a b) ≤ 2 * σ (ClosedCaps.closed ξ t) := by
      intro ξ hsξ_nn
      rcases le_or_gt (Real.arccos (split m (ξ : E (m + 1))).1) (2 * Real.arcsin (t / 2)) with hB | hC
      · exact sector_band_northern_case_B hm ξ ht0 ht2 hObtuse hsξ_nn hB
      · exact sector_band_northern_case_C hm ξ ht0 ht2 hObtuse hsξ_nn hC
    by_cases hs₀_nn : 0 ≤ (split m (ξ₀ : E (m + 1))).1
    · exact hNorthern ξ₀ hs₀_nn
    · push_neg at hs₀_nn
      let reflVec : E (m + 1) →ₗᵢ[ℝ] E (m + 1) :=
        { toLinearMap :=
            { toFun := fun z => WithLp.toLp 2 (Fin.cases (-(z.ofLp 0)) (fun i => z.ofLp i.succ))
              map_add' := fun x y => by ext j; refine Fin.cases ?_ ?_ j <;> simp [add_comm]
              map_smul' := fun c x => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
          norm_map' := fun z => by
            let w : E (m + 1) := WithLp.toLp 2 (Fin.cases (-(z.ofLp 0)) (fun i => z.ofLp i.succ))
            change ‖w‖ = ‖z‖
            have hsq : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
                Fin.sum_univ_succ, Fin.sum_univ_succ]
              have h0 : (w 0) ^ 2 = (z 0) ^ 2 := by change (-(z.ofLp 0)) ^ 2 = (z.ofLp 0) ^ 2; ring
              rw [h0]; rfl
            exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg z)).mp hsq }
      let reflEquiv : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1) :=
        { reflVec with
          invFun := reflVec
          left_inv := fun z => by ext j; refine Fin.cases ?_ ?_ j <;> simp [reflVec]
          right_inv := fun z => by ext j; refine Fin.cases ?_ ?_ j <;> simp [reflVec] }
      have hrefl_fst : ∀ z : E (m + 1), (split m (reflEquiv z)).1 = -(split m z).1 := fun z => rfl
      have hrefl_snd : ∀ z : E (m + 1), (split m (reflEquiv z)).2 = (split m z).2 := fun z => by
        ext i; rfl
      let ξ' : sphere (0 : E (m + 1)) 1 := ⟨reflEquiv (ξ₀ : E (m + 1)), by
        rw [mem_sphere_zero_iff_norm, reflEquiv.norm_map, unit_norm]⟩
      have hs'_nn : 0 ≤ (split m (ξ' : E (m + 1))).1 := by
        rw [hrefl_fst]; linarith
      obtain ⟨Mset, a', b', hMset, ha', hb', hIcc', hsub', hmeas'⟩ := hNorthern ξ' hs'_nn
      let a : sphere (0 : E m) 1 → ℝ := fun α => Real.pi - b' α
      let b : sphere (0 : E m) 1 → ℝ := fun α => Real.pi - a' α
      have ha_meas : Measurable a := measurable_const.sub hb'
      have hb_meas : Measurable b := measurable_const.sub ha'
      have hθ'_eq : Real.arccos (split m (ξ' : E (m + 1))).1 = Real.pi - θ₀ := by
        change Real.arccos (-(split m (ξ₀ : E (m + 1))).1) = Real.pi - Real.arccos (split m (ξ₀ : E (m + 1))).1
        exact Real.arccos_neg _
      let reflSph : sphere (0 : E (m + 1)) 1 → sphere (0 : E (m + 1)) 1 := fun y =>
        ⟨reflEquiv (y : E (m + 1)), by rw [mem_sphere_zero_iff_norm, reflEquiv.norm_map, unit_norm]⟩
      have hreflSph_inv : ∀ y, reflSph (reflSph y) = y := fun y => by
        apply Subtype.ext; exact reflEquiv.left_inv (y : E (m + 1))
      have hrefl_band : meridianBand m Mset a b = reflSph ⁻¹' (meridianBand m Mset a' b') := by
        ext y
        simp only [mem_preimage, meridianBand, mem_setOf_eq, mem_Icc]
        have hs_neg : Real.arccos (split m ((reflSph y) : E (m + 1))).1 =
            Real.pi - Real.arccos (split m (y : E (m + 1))).1 := by
          change Real.arccos (split m (reflEquiv (y : E (m + 1)))).1 = _
          rw [hrefl_fst, Real.arccos_neg]
        have hv_eq : (split m ((reflSph y) : E (m + 1))).2 = (split m (y : E (m + 1))).2 :=
          hrefl_snd (y : E (m + 1))
        constructor
        · rintro ⟨hy_ne, hα, ha_le, hb_le⟩
          refine ⟨by rwa [hv_eq], ?_⟩
          dsimp only [a, b] at ha_le hb_le ⊢
          simp_rw [hv_eq, hs_neg]
          exact ⟨hα, by linarith, by linarith⟩
        · rintro ⟨hy'_ne, hα, ha'_le, hb'_le⟩
          have hy_ne : (split m (y : E (m + 1))).2 ≠ 0 := by rwa [← hv_eq]
          refine ⟨hy_ne, ?_⟩
          simp_rw [hv_eq, hs_neg] at hα ha'_le hb'_le
          dsimp only [a, b]
          exact ⟨hα, by linarith, by linarith⟩
      -- Measure preservation of reflSph on σ:
      have hrefl_sigma : ∀ Sset : Set (sphere (0 : E (m + 1)) 1), MeasurableSet Sset →
          σ (reflSph ⁻¹' Sset) = σ Sset := by
        intro Sset hS
        have hcont_r : Continuous reflSph :=
          Continuous.subtype_mk (reflEquiv.continuous.comp continuous_subtype_val) _
        rw [Measure.toSphere_apply' _ (hcont_r.measurable hS), Measure.toSphere_apply' _ hS]
        congr 1
        have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' (reflSph ⁻¹' Sset)) =
            reflEquiv ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' Sset)) := by
          ext z
          constructor
          · rintro ⟨r, hr, w, ⟨y, hy, rfl⟩, rfl⟩
            refine ⟨r, hr, reflEquiv (y : E (m + 1)), ⟨reflSph y, hy, rfl⟩, ?_⟩
            exact (reflEquiv.map_smul r (y : E (m + 1))).symm
          · rintro ⟨r, hr, w, ⟨y, hy, rfl⟩, hrz⟩
            have hz : z = r • (reflEquiv.symm (y : E (m + 1))) := by
              have := congrArg reflEquiv.symm hrz
              simpa [map_smul] using this.symm
            have hsymm : reflEquiv.symm (y : E (m + 1)) = (reflSph y : E (m + 1)) := rfl
            refine ⟨r, hr, (reflSph y : E (m + 1)), ⟨reflSph y, ?_, rfl⟩, ?_⟩
            · simpa [hreflSph_inv] using hy
            · rw [← hsymm]; exact hz.symm
        rw [hcone]
        exact reflEquiv.measurePreserving.measure_preimage_emb
          reflEquiv.toHomeomorph.measurableEmbedding _
      refine ⟨Mset, a, b, hMset, ha_meas, hb_meas, ?_, ?_, ?_⟩
      · intro α hα
        obtain ⟨h1, h2, h3, h4⟩ := hIcc' α hα
        rw [hθ'_eq] at h2 h3
        dsimp [a, b]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · intro y ⟨hy_cap, hy_ne⟩
        rw [hrefl_band, mem_preimage]
        apply hsub'
        refine ⟨?_, ?_⟩
        · change ‖((reflSph y) : E (m + 1)) - (ξ' : E (m + 1))‖ < t
          change ‖reflEquiv (y : E (m + 1)) - reflEquiv (ξ₀ : E (m + 1))‖ < t
          rw [← map_sub, reflEquiv.norm_map]
          exact hy_cap
        · change (split m (reflEquiv (y : E (m + 1)))).2 ≠ 0
          rwa [hrefl_snd]
      · rw [hrefl_band, hrefl_sigma _ (measurableSet_meridianBand hMset ha' hb')]
        have hcap_eq : σ (ClosedCaps.closed ξ' t) = σ (ClosedCaps.closed ξ₀ t) := by
          have h1 := ClosedCaps.formula hn ξ' ht0.le ht2
          have h2 := ClosedCaps.formula hn ξ₀ ht0.le ht2
          rw [← ofReal_measureReal (measure_ne_top σ _), h1, ← h2,
            ofReal_measureReal (measure_ne_top σ _)]
        rw [← hcap_eq]
        exact hmeas'

/-! ## 4. Unconditional Zonal Weak-`(1, 1)` Bound `≤ 4` on `S^{n-1}` (`Theorem 4.4`) -/

/-- Great-circle curve `γ α θ = (cos θ, sin θ • α) ∈ S^m` along meridian `α ∈ S^{m-1}`. -/
def meridianCurve {m : ℕ} (α : sphere (0 : E m) 1) (θ : ℝ) : sphere (0 : E (m + 1)) 1 :=
  ⟨WithLp.toLp 2 (Fin.cases (Real.cos θ) (fun i => Real.sin θ * (α : E m) i)), by
    rw [mem_sphere_zero_iff_norm]
    let v : E (m + 1) := WithLp.toLp 2 (Fin.cases (Real.cos θ) (fun i => Real.sin θ * (α : E m) i))
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      have hα2 : ∑ i : Fin m, ((α : E m) i) ^ 2 = 1 := by
        have hu := unit_norm α
        have hu2 : ‖(α : E m)‖ ^ 2 = 1 := by rw [hu]; norm_num
        rw [EuclideanSpace.real_norm_sq_eq] at hu2
        exact hu2
      have h0 : (v 0) ^ 2 = Real.cos θ ^ 2 := rfl
      have hrest : (∑ i : Fin m, (v i.succ) ^ 2) =
          Real.sin θ ^ 2 * ∑ i : Fin m, ((α : E m) i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (Real.sin θ * (α : E m) i) ^ 2 = _
        ring
      rw [h0, hrest, hα2, mul_one]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg v]⟩

theorem continuous_meridianCurve {m : ℕ} (α : sphere (0 : E m) 1) :
    Continuous (meridianCurve α) := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine Fin.cases ?_ ?_ j
  · exact Real.continuous_cos
  · intro i; exact Real.continuous_sin.mul continuous_const

theorem meridianCurve_inner_pole {m : ℕ} (α : sphere (0 : E m) 1) (θ : ℝ) :
    ⟪(meridianCurve α θ : E (m + 1)), (pole m : E (m + 1))⟫_ℝ = Real.cos θ := by
  rw [split_inner]
  rfl

/-- Every `pole m`-zonal `σ`-a.e. measurable function `f : S^m → ℂ` has a Borel-measurable 1D
colatitude profile `g : ℝ → ℝ≥0∞` agreeing `σ`-almost everywhere with `‖f ·‖ₑ`. -/
theorem exists_measurable_colat_profile {m : ℕ} (hm : 1 ≤ m)
    {f : sphere (0 : E (m + 1)) 1 → ℂ}
    (hf : AEStronglyMeasurable f ((volume : Measure (E (m + 1))).toSphere))
    (hzonal : ∀ y₁ y₂ : sphere (0 : E (m + 1)) 1,
      ⟪(y₁ : E (m + 1)), (pole m : E (m + 1))⟫_ℝ =
        ⟪(y₂ : E (m + 1)), (pole m : E (m + 1))⟫_ℝ → f y₁ = f y₂) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (fun y : sphere (0 : E (m + 1)) 1 => ‖f y‖ₑ) =ᵐ[(volume : Measure (E (m + 1))).toSphere]
        fun y => g (Real.arccos (split m (y : E (m + 1))).1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let σ := (volume : Measure (E (m + 1))).toSphere
  have hf_norm : AEMeasurable (fun y : sphere (0 : E (m + 1)) 1 => ‖f y‖ₑ) σ := hf.eNorm
  obtain ⟨M₀, hM₀_meas, hM₀_ae⟩ :
      ∃ M₀ : sphere (0 : E (m + 1)) 1 → ℝ≥0∞, Measurable M₀ ∧ (fun y => ‖f y‖ₑ) =ᵐ[σ] M₀ :=
    ⟨hf_norm.mk (fun y => ‖f y‖ₑ), hf_norm.measurable_mk, hf_norm.ae_eq_mk⟩
  let N : Set (sphere (0 : E (m + 1)) 1) := {y | ‖f y‖ₑ ≠ M₀ y}
  have hN_zero : σ N = 0 := ae_iff.mp hM₀_ae
  obtain ⟨N', hN'_meas, hN_sub, hN'_zero⟩ :
      ∃ N' : Set (sphere (0 : E (m + 1)) 1), MeasurableSet N' ∧ N ⊆ N' ∧ σ N' = 0 :=
    ⟨toMeasurable σ N, measurableSet_toMeasurable σ N, subset_toMeasurable σ N,
      by rw [measure_toMeasurable, hN_zero]⟩
  -- Disintegrate σ N' = 0 over meridians α ∈ S^{m-1} to select one good meridian α₀!
  let θ_pair : ℝ × Ioi (0 : ℝ) → ℝ := fun p =>
    Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2))
  have hθ_pair_meas : Measurable θ_pair := by unfold θ_pair; fun_prop
  let BadPolar : Set (sphere (0 : E m) 1 × (ℝ × Ioi (0 : ℝ))) :=
    {q | q.2.1 ^ 2 + q.2.2.1 ^ 2 < 1 ∧ meridianCurve q.1 (θ_pair q.2) ∈ N'}
  have hBad_meas : MeasurableSet BadPolar := by
    have heq_bad : BadPolar =
        {q : sphere (0 : E m) 1 × (ℝ × Ioi (0 : ℝ)) |
          q.2.1 ^ 2 + q.2.2.1 ^ 2 < 1 ∧
          (meridianCurve q.1 (θ_pair q.2) : E (m + 1)) ∈ Subtype.val '' N'} := by
      ext q
      simp [BadPolar]
    rw [heq_bad]
    have hc1 : Measurable (fun q : sphere (0 : E m) 1 × (ℝ × Ioi (0 : ℝ)) =>
        q.2.1 ^ 2 + q.2.2.1 ^ 2) := by fun_prop
    have hc2 : Measurable (fun q : sphere (0 : E m) 1 × (ℝ × Ioi (0 : ℝ)) =>
        (meridianCurve q.1 (θ_pair q.2) : E (m + 1))) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun j => ?_)
      refine Fin.cases ?_ ?_ j
      · exact Real.continuous_cos.measurable.comp (hθ_pair_meas.comp measurable_snd)
      · intro i
        exact (Real.continuous_sin.measurable.comp (hθ_pair_meas.comp measurable_snd)).mul
          (((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp
            continuous_subtype_val).measurable.comp measurable_fst)
    have hN'_img_meas : MeasurableSet (Subtype.val '' N') :=
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr hN'_meas
    exact (measurableSet_lt hc1 measurable_const).inter (hc2 hN'_img_meas)
  -- Show BadPolar has product measure zero from σ N' = 0 via polar_split_measure_eq!
  let P_bad : Set (ℝ × (sphere (0 : E m) 1 × Ioi (0 : ℝ))) :=
    {q | (q.2.1, (q.1, q.2.2)) ∈ BadPolar}
  have hP_bad_meas : MeasurableSet P_bad :=
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hBad_meas
  have hBad_int_zero : ∫⁻ α : sphere (0 : E m) 1,
      ((volume : Measure ℝ).prod (Measure.volumeIoiPow (m - 1))) (Prod.mk α ⁻¹' BadPolar)
        ∂(volume : Measure (E m)).toSphere = 0 := by
    have h1 := (polar_split_measure_eq hP_bad_meas).symm
    have hpre_eq : ∀ α : sphere (0 : E m) 1,
        {sr : ℝ × Ioi (0 : ℝ) | (sr.1, (α, sr.2)) ∈ P_bad} = Prod.mk α ⁻¹' BadPolar :=
      fun _ => rfl
    simp_rw [hpre_eq] at h1
    rw [h1]
    let SplitBad : Set (ℝ × E m) :=
      {p : ℝ × E m | ∃ hv : p.2 ≠ 0, (p.1, homeomorphUnitSphereProd (E m) ⟨p.2, hv⟩) ∈ P_bad}
    have hSplitBad_meas : MeasurableSet SplitBad := by
      let emb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set (E m)) → E m) :=
        MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E m)).compl
      have heq : SplitBad = Prod.map (id : ℝ → ℝ) (Subtype.val : ({0}ᶜ : Set (E m)) → E m) ''
          ((Prod.map id (homeomorphUnitSphereProd (E m))) ⁻¹' P_bad) := by
        ext ⟨s, v⟩
        simp only [SplitBad, mem_image, Prod.exists, Prod.map_apply, id_eq,
          Subtype.exists, mem_compl_singleton_iff, mem_preimage, Prod.mk.injEq]
        constructor
        · rintro ⟨hv, hp⟩; exact ⟨s, v, hv, hp, rfl, rfl⟩
        · rintro ⟨s', v', hv', hp, rfl, rfl⟩; exact ⟨hv', hp⟩
      rw [heq]
      exact (MeasurableEmbedding.id.prodMap emb).measurableSet_image.mpr
        ((measurable_id.prodMap (homeomorphUnitSphereProd (E m)).measurable) hP_bad_meas)
    change (volume : Measure (ℝ × E m)) SplitBad = 0
    rw [← (split_measure m).measure_preimage hSplitBad_meas.nullMeasurableSet]
    have hcone_zero : volume (Ioo (0 : ℝ) 1 • (Subtype.val '' N')) = 0 := by
      have h0 := hN'_zero
      rw [Measure.toSphere_apply' _ hN'_meas, finrank_euclideanSpace, Fintype.card_fin] at h0
      rcases mul_eq_zero.mp h0 with hdim | hvol
      · exact False.elim ((Nat.cast_ne_zero.mpr (by omega : m + 1 ≠ 0)) hdim)
      · exact hvol
    apply measure_mono_null _ hcone_zero
    intro z hz
    obtain ⟨hv, hbp⟩ := hz
    let s := (split m z).1
    let v := (split m z).2
    have hρ_eq : ((homeomorphUnitSphereProd (E m) ⟨v, hv⟩).2 : ℝ) = ‖v‖ := by
      simp [homeomorphUnitSphereProd]
    change s ^ 2 + ((homeomorphUnitSphereProd (E m) ⟨v, hv⟩).2 : ℝ) ^ 2 < 1 ∧
      meridianCurve (homeomorphUnitSphereProd (E m) ⟨v, hv⟩).1
        (Real.arccos (s / Real.sqrt (s ^ 2 + ((homeomorphUnitSphereProd (E m) ⟨v, hv⟩).2 : ℝ) ^ 2))) ∈ N' at hbp
    rw [hρ_eq] at hbp
    obtain ⟨hlt1, hmemN'⟩ := hbp
    have hnorm_sq : ‖z‖ ^ 2 = s ^ 2 + ‖v‖ ^ 2 := split_norm z
    have hnorm_pos : 0 < ‖z‖ := by
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg s]) |>.trans_eq (Real.sqrt_sq (norm_nonneg z))
    have hnorm_lt1 : ‖z‖ < 1 := by nlinarith [norm_nonneg z]
    have hsqrt_z : Real.sqrt (s ^ 2 + ‖v‖ ^ 2) = ‖z‖ := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg z)]
    let α : sphere (0 : E m) 1 := (homeomorphUnitSphereProd (E m) ⟨v, hv⟩).1
    let θ := Real.arccos (s / ‖z‖)
    have hmemN'' : meridianCurve α θ ∈ N' := by
      simpa [α, θ, hsqrt_z] using hmemN'
    refine ⟨‖z‖, ⟨hnorm_pos, hnorm_lt1⟩, (meridianCurve α θ : E (m + 1)),
      ⟨meridianCurve α θ, hmemN'', rfl⟩, ?_⟩
    apply (split m).injective
    apply Prod.ext
    · have h1 : (split m (‖z‖ • (meridianCurve α θ : E (m + 1)))).1 = ‖z‖ * Real.cos θ := rfl
      have hcos_θ : Real.cos θ = s / ‖z‖ := by
        apply Real.cos_arccos
        · rw [le_div_iff₀ hnorm_pos]; nlinarith [sq_nonneg (s + ‖z‖), sq_nonneg ‖v‖]
        · rw [div_le_iff₀ hnorm_pos]; nlinarith [sq_nonneg (s - ‖z‖), sq_nonneg ‖v‖]
      rw [h1, hcos_θ, mul_div_cancel₀ _ hnorm_pos.ne']
    · have h2 : (split m (‖z‖ • (meridianCurve α θ : E (m + 1)))).2 =
          (‖z‖ * Real.sin θ) • (α : E m) := by
        ext i
        change ‖z‖ * (Real.sin θ * (α : E m).ofLp i) = (‖z‖ * Real.sin θ) * (α : E m).ofLp i
        ring
      have hsin_θ : Real.sin θ = ‖v‖ / ‖z‖ := by
        rw [Real.sin_arccos]
        have : 1 - (s / ‖z‖) ^ 2 = (‖v‖ / ‖z‖) ^ 2 := by
          field_simp [hnorm_pos.ne']; linarith [hnorm_sq]
        rw [this, Real.sqrt_sq (div_nonneg (norm_nonneg v) hnorm_pos.le)]
      have hα_val : (α : E m) = ‖v‖⁻¹ • v := by simp [α, homeomorphUnitSphereProd]
      rw [h2, hsin_θ, mul_div_cancel₀ _ hnorm_pos.ne', hα_val, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hae_α := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hBad_meas)).mp hBad_int_zero
  have hne_sph : (volume : Measure (E m)).toSphere ≠ 0 := Measure.toSphere_ne_zero _
  have hex_α : ∃ α₀ : sphere (0 : E m) 1,
      ((volume : Measure ℝ).prod (Measure.volumeIoiPow (m - 1))) (Prod.mk α₀ ⁻¹' BadPolar) = 0 := by
    have hnull := ae_iff.mp hae_α
    simp only [Pi.zero_apply] at hnull
    by_contra hall; push_neg at hall
    have huniv : {α | ¬((volume : Measure ℝ).prod (Measure.volumeIoiPow (m - 1)))
        (Prod.mk α ⁻¹' BadPolar) = 0} = univ := eq_univ_of_forall hall
    rw [huniv] at hnull
    exact hne_sph (Measure.measure_univ_eq_zero.mp hnull)
  obtain ⟨α₀, hα₀_zero⟩ := hex_α
  let g : ℝ → ℝ≥0∞ := fun θ => M₀ (meridianCurve α₀ θ)
  have hg_meas : Measurable g := hM₀_meas.comp (continuous_meridianCurve α₀).measurable
  have hcolat_bad_zero : colatMeasure m (meridianCurve α₀ ⁻¹' N') = 0 := by
    unfold colatMeasure
    dsimp only
    rw [Measure.map_apply hθ_pair_meas ((continuous_meridianCurve α₀).measurable hN'_meas),
      Measure.restrict_apply (hθ_pair_meas ((continuous_meridianCurve α₀).measurable hN'_meas)),
      smul_apply, smul_eq_mul]
    have heq_set : θ_pair ⁻¹' (meridianCurve α₀ ⁻¹' N') ∩
        {p : ℝ × Ioi (0 : ℝ) | p.1 ^ 2 + p.2.1 ^ 2 < 1} = Prod.mk α₀ ⁻¹' BadPolar := by
      ext ⟨s, ρ⟩; simp [BadPolar, θ_pair, and_comm]
    rw [heq_set, hα₀_zero, mul_zero]
  have hσ_bad_zero : σ {y : sphere (0 : E (m + 1)) 1 |
      meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1) ∈ N'} = 0 := by
    let Bθ : Set ℝ := meridianCurve α₀ ⁻¹' N'
    have hBθ_meas : MeasurableSet Bθ := (continuous_meridianCurve α₀).measurable hN'_meas
    have hl := lintegral_zonal_full_sphere hm (Bθ.indicator (fun _ => 1)) (measurable_const.indicator hBθ_meas)
    rw [lintegral_indicator hBθ_meas, setLIntegral_one, hcolat_bad_zero, mul_zero] at hl
    have heq_ind : (fun y : sphere (0 : E (m + 1)) 1 =>
        (Bθ.indicator (fun _ => (1 : ℝ≥0∞))) (Real.arccos (split m (y : E (m + 1))).1)) =
        {y : sphere (0 : E (m + 1)) 1 |
          meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1) ∈ N'}.indicator (fun _ => 1) := by
      ext y
      by_cases hy : meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1) ∈ N' <;>
        simp [Bθ, hy]
    have hset_meas : MeasurableSet {y : sphere (0 : E (m + 1)) 1 |
        meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1) ∈ N'} := by
      have hc : Continuous (fun y : sphere (0 : E (m + 1)) 1 =>
          Real.arccos (split m (y : E (m + 1))).1) := by
        have hcf : Continuous (fun y : sphere (0 : E (m + 1)) 1 => (split m (y : E (m + 1))).1) := by
          have he : (fun y : sphere (0 : E (m + 1)) 1 => (split m (y : E (m + 1))).1) =
              fun y : sphere (0 : E (m + 1)) 1 => (y : E (m + 1)).ofLp 0 := rfl
          rw [he]
          exact (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
        exact Real.continuous_arccos.comp hcf
      exact hc.measurable hBθ_meas
    rw [heq_ind, lintegral_indicator hset_meas, setLIntegral_one] at hl
    exact hl
  refine ⟨g, hg_meas, ?_⟩
  have hae_not_bad : ∀ᵐ (y : sphere (0 : E (m + 1)) 1) ∂σ,
      meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1) ∉ N' := by
    rw [ae_iff]
    simpa only [compl_ofPred, Classical.not_not] using hσ_bad_zero
  filter_upwards [hae_not_bad] with y hy_not_N'
  have hy_abs : -1 ≤ (split m (y : E (m + 1))).1 ∧ (split m (y : E (m + 1))).1 ≤ 1 := by
    have hsq : (split m (y : E (m + 1))).1 ^ 2 + ‖(split m (y : E (m + 1))).2‖ ^ 2 = 1 := by
      rw [← split_norm, unit_norm]; ring
    exact ⟨by nlinarith [sq_nonneg ‖(split m (y : E (m + 1))).2‖, sq_nonneg ((split m (y : E (m + 1))).1 + 1)],
           by nlinarith [sq_nonneg ‖(split m (y : E (m + 1))).2‖, sq_nonneg ((split m (y : E (m + 1))).1 - 1)]⟩
  have hinner_eq : ⟪(y : E (m + 1)), (pole m : E (m + 1))⟫_ℝ =
      ⟪(meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1) : E (m + 1)),
        (pole m : E (m + 1))⟫_ℝ := by
    rw [split_inner, meridianCurve_inner_pole, Real.cos_arccos hy_abs.1 hy_abs.2]
  have hf_eq := hzonal y (meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1)) hinner_eq
  have hnot_N : meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1) ∉ N :=
    fun h => hy_not_N' (hN_sub h)
  have hM₀_eq : ‖f (meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1))‖ₑ =
      M₀ (meridianCurve α₀ (Real.arccos (split m (y : E (m + 1))).1)) :=
    not_ne_iff.mp hnot_N
  rw [hf_eq, hM₀_eq]

/-- North-pole (`pole m`) specialization of Theorem 4.4: weak-`(1, 1)` bound `≤ 4` for
`chordalCapMaximal (m + 1) f`. -/
theorem northPole_zonal_chordalMaximal_weak_le_four {m : ℕ} (hm : 1 ≤ m)
    {f : sphere (0 : E (m + 1)) 1 → ℂ}
    (hf : Integrable f ((volume : Measure (E (m + 1))).toSphere))
    (hzonal : ∀ y₁ y₂ : sphere (0 : E (m + 1)) 1,
      ⟪(y₁ : E (m + 1)), (pole m : E (m + 1))⟫_ℝ =
        ⟪(y₂ : E (m + 1)), (pole m : E (m + 1))⟫_ℝ → f y₁ = f y₂) :
    let σ := (volume : Measure (E (m + 1))).toSphere
    SphericalMaximal.weakL1 σ (SphericalMaximal.chordalCapMaximal (m + 1) f) ≤
      ENNReal.ofReal 4 * ∫⁻ y, ‖f y‖ₑ ∂σ := by
  intro σ
  have hn : 2 ≤ m + 1 := by omega
  obtain ⟨g, hg_meas, hg_ae⟩ := exists_measurable_colat_profile hm hf.1 hzonal
  let ν := colatMeasure m
  let M_unc : ℝ → ℝ≥0∞ := fun θ₀ =>
    ⨆ (a : ℝ) (b : ℝ) (_ : 0 ≤ a ∧ a ≤ θ₀ ∧ θ₀ ≤ b ∧ b ≤ Real.pi),
      (ν (Icc a b))⁻¹ * ∫⁻ θ in Icc a b, g θ ∂ν
  -- Step 1: Pointwise domination `chordalCapMaximal (m + 1) f ξ₀ ≤ 2 * M_unc (arccos (split m ξ₀).1)`:
  have hpt : ∀ ξ₀ : sphere (0 : E (m + 1)) 1,
      SphericalMaximal.chordalCapMaximal (m + 1) f ξ₀ ≤
        2 * M_unc (Real.arccos (split m (ξ₀ : E (m + 1))).1) := by
    intro ξ₀
    unfold SphericalMaximal.chordalCapMaximal
    apply iSup₂_le
    intro t ht
    obtain ⟨ht0, ht2⟩ := ht
    let θ₀ := Real.arccos (split m (ξ₀ : E (m + 1))).1
    obtain ⟨Mset, a, b, hMset, ha, hb, hIcc, hsub_band, hσ_band⟩ :=
      lemma_4_1_sector_band_enclosure hm ξ₀ ht0 ht2
    -- Replace closed cap integral by open cap \ poles integral, then enclose in meridianBand:
    have hae_cap : ClosedCaps.closed ξ₀ t =ᵐ[σ] cap ξ₀ t :=
      ClosedCaps.sphere_edge hn ξ₀ t ht0.le ht2
    have hpoles_zero : σ {y | (split m (y : E (m + 1))).2 = 0} = 0 :=
      sphere_poles_measure_zero hm
    have hae_diff : (cap ξ₀ t : Set (sphere (0 : E (m + 1)) 1)) =ᵐ[σ]
        cap ξ₀ t \ {y | (split m (y : E (m + 1))).2 = 0} :=
      ae_eq_set.mpr ⟨by simp [sdiff_sdiff_right_self, measure_mono_null inter_subset_right hpoles_zero],
        by simp [Set.diff_eq_empty.mpr diff_subset]⟩
    have hint_le : ∫⁻ y in ClosedCaps.closed ξ₀ t, ‖f y‖ₑ ∂σ ≤
        ∫⁻ y in meridianBand m Mset a b, g (Real.arccos (split m (y : E (m + 1))).1) ∂σ := by
      rw [lintegral_congr_ae (ae_restrict_of_ae hg_ae),
        setLIntegral_congr (hae_cap.trans hae_diff)]
      exact lintegral_mono_set hsub_band
    -- Disintegrate over meridianBand and bound every meridian slice by M_unc θ₀ * ν(Icc (a α) (b α)):
    rw [lintegral_meridianBand hm hMset ha hb g hg_meas] at hint_le
    have hslice_le : ∀ α ∈ Mset,
        ∫⁻ θ in Icc (a α) (b α), g θ ∂ν ≤ M_unc θ₀ * ν (Icc (a α) (b α)) := by
      intro α hα
      by_cases hν0 : ν (Icc (a α) (b α)) = 0
      · have hz : ∫⁻ θ in Icc (a α) (b α), g θ ∂ν = 0 := by
          rw [← Measure.restrict_eq_zero] at hν0
          simp [hν0]
        rw [hz, hν0, mul_zero]
      · have hν_top : ν (Icc (a α) (b α)) ≠ ⊤ := measure_ne_top ν _
        have hle_sup : (ν (Icc (a α) (b α)))⁻¹ * ∫⁻ θ in Icc (a α) (b α), g θ ∂ν ≤ M_unc θ₀ :=
          le_iSup₂_of_le (a α) (b α) (le_iSup_of_le (hIcc α hα) le_rfl)
        calc
          ∫⁻ θ in Icc (a α) (b α), g θ ∂ν
            = ((ν (Icc (a α) (b α)))⁻¹ * ∫⁻ θ in Icc (a α) (b α), g θ ∂ν) * ν (Icc (a α) (b α)) := by
                rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hν0 hν_top, one_mul]
          _ ≤ M_unc θ₀ * ν (Icc (a α) (b α)) := mul_le_mul_of_nonneg_right hle_sup zero_le
    have hband_one := lintegral_meridianBand hm hMset ha hb (fun _ => 1) measurable_const
    simp only [setLIntegral_one] at hband_one
    have hint_band_le : ∫⁻ α in Mset, (∫⁻ θ in Icc (a α) (b α), g θ ∂ν)
        ∂(volume : Measure (E m)).toSphere ≤
        M_unc θ₀ * σ (meridianBand m Mset a b) := by
      calc
        ∫⁻ α in Mset, (∫⁻ θ in Icc (a α) (b α), g θ ∂ν) ∂(volume : Measure (E m)).toSphere
          ≤ ∫⁻ α in Mset, M_unc θ₀ * ν (Icc (a α) (b α)) ∂(volume : Measure (E m)).toSphere :=
            setLIntegral_mono' hMset fun α hα => hslice_le α hα
        _ = M_unc θ₀ * ∫⁻ α in Mset, ν (Icc (a α) (b α)) ∂(volume : Measure (E m)).toSphere := by
              have hm_nu : Measurable (fun α : sphere (0 : E m) 1 => ν (Icc (a α) (b α))) := by
                have hprod_m : Measurable (fun p : sphere (0 : E m) 1 × ℝ =>
                    if a p.1 ≤ p.2 ∧ p.2 ≤ b p.1 then (1 : ℝ≥0∞) else 0) :=
                  Measurable.ite ((measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
                    (measurableSet_le measurable_snd (hb.comp measurable_fst)))
                    measurable_const measurable_const
                have heq_m : (fun α : sphere (0 : E m) 1 => ν (Icc (a α) (b α))) =
                    fun α => ∫⁻ θ, (if a α ≤ θ ∧ θ ≤ b α then (1 : ℝ≥0∞) else 0) ∂ν := by
                  ext α
                  rw [← setLIntegral_one, ← lintegral_indicator measurableSet_Icc]
                  congr 1; ext θ
                  by_cases hθ : θ ∈ Icc (a α) (b α)
                  · simp [hθ, mem_Icc.mp hθ]
                  · have : ¬(a α ≤ θ ∧ θ ≤ b α) := fun hh => hθ hh
                    simp [hθ, this]
                rw [heq_m]; exact hprod_m.lintegral_prod_right'
              exact lintegral_const_mul (M_unc θ₀) hm_nu
        _ = M_unc θ₀ * σ (meridianBand m Mset a b) := by rw [← hband_one]
    have htot_le : ∫⁻ y in ClosedCaps.closed ξ₀ t, ‖f y‖ₑ ∂σ ≤
        (2 * M_unc θ₀) * σ (ClosedCaps.closed ξ₀ t) := by
      calc
        ∫⁻ y in ClosedCaps.closed ξ₀ t, ‖f y‖ₑ ∂σ
          ≤ M_unc θ₀ * σ (meridianBand m Mset a b) := hint_le.trans hint_band_le
        _ ≤ M_unc θ₀ * (2 * σ (ClosedCaps.closed ξ₀ t)) := mul_le_mul_of_nonneg_left hσ_band zero_le
        _ = (2 * M_unc θ₀) * σ (ClosedCaps.closed ξ₀ t) := by ring
    -- Multiply by (σ (ClosedCaps.closed ξ₀ t))⁻¹:
    change (σ (ClosedCaps.closed ξ₀ t))⁻¹ * ∫⁻ y in ClosedCaps.closed ξ₀ t, ‖f y‖ₑ ∂σ ≤
      2 * M_unc θ₀
    by_cases hσ0 : σ (ClosedCaps.closed ξ₀ t) = 0
    · rw [hσ0, ENNReal.inv_zero]
      have hz : ∫⁻ y in ClosedCaps.closed ξ₀ t, ‖f y‖ₑ ∂σ = 0 := by
        rw [← Measure.restrict_eq_zero] at hσ0; simp [hσ0]
      rw [hz, mul_zero]; exact zero_le
    · have hσ_top : σ (ClosedCaps.closed ξ₀ t) ≠ ⊤ := measure_ne_top σ _
      calc
        (σ (ClosedCaps.closed ξ₀ t))⁻¹ * ∫⁻ y in ClosedCaps.closed ξ₀ t, ‖f y‖ₑ ∂σ
          ≤ (σ (ClosedCaps.closed ξ₀ t))⁻¹ * ((2 * M_unc θ₀) * σ (ClosedCaps.closed ξ₀ t)) :=
            mul_le_mul_of_nonneg_left htot_le zero_le
        _ = 2 * M_unc θ₀ := by
            rw [mul_comm (2 * M_unc θ₀), ← mul_assoc, ENNReal.inv_mul_cancel hσ0 hσ_top, one_mul]
  -- Step 2: Combine pointwise 2× domination with `uncentered_interval_weak_two` (`≤ 2`)!
  unfold SphericalMaximal.weakL1
  apply iSup₂_le
  intro lam hlam
  have hlam2 : 0 < lam / 2 := half_pos hlam
  obtain ⟨hS_hi_meas, hν_weak⟩ := uncentered_interval_weak_two ν g hg_meas hlam2
  let S_hi : Set ℝ := {θ₀ ∈ Icc 0 Real.pi | ENNReal.ofReal (lam / 2) < M_unc θ₀}
  have hsub_lvl : {ξ₀ : sphere (0 : E (m + 1)) 1 |
      ENNReal.ofReal lam < SphericalMaximal.chordalCapMaximal (m + 1) f ξ₀} ⊆
      {ξ₀ : sphere (0 : E (m + 1)) 1 |
        Real.arccos (split m (ξ₀ : E (m + 1))).1 ∈ S_hi} := by
    intro ξ₀ hξ₀
    simp only [mem_setOf_eq, S_hi, mem_Icc] at hξ₀ ⊢
    refine ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    have hlt2 : ENNReal.ofReal lam < 2 * M_unc (Real.arccos (split m (ξ₀ : E (m + 1))).1) :=
      lt_of_lt_of_le hξ₀ (hpt ξ₀)
    have hlam_eq : ENNReal.ofReal lam = 2 * ENNReal.ofReal (lam / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
        ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rw [hlam_eq] at hlt2
    by_contra hge; push_neg at hge
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left hge zero_le) hlt2
  -- Evaluate σ {ξ₀ | arccos (split m ξ₀).1 ∈ S_hi} via lintegral_zonal_full_sphere:
  have hσ_lvl : σ {ξ₀ : sphere (0 : E (m + 1)) 1 |
      Real.arccos (split m (ξ₀ : E (m + 1))).1 ∈ S_hi} =
      ((volume : Measure (E m)).toSphere univ) * ν S_hi := by
    have hl := lintegral_zonal_full_sphere hm (S_hi.indicator (fun _ => 1))
      (measurable_const.indicator hS_hi_meas)
    rw [lintegral_indicator hS_hi_meas, setLIntegral_one] at hl
    have heq_ind : (fun y : sphere (0 : E (m + 1)) 1 =>
        (S_hi.indicator (fun _ => (1 : ℝ≥0∞))) (Real.arccos (split m (y : E (m + 1))).1)) =
        {ξ₀ : sphere (0 : E (m + 1)) 1 |
          Real.arccos (split m (ξ₀ : E (m + 1))).1 ∈ S_hi}.indicator (fun _ => 1) := by
      ext y
      by_cases hy : Real.arccos (split m (y : E (m + 1))).1 ∈ S_hi <;> simp [hy]
    have hmeas_pre : MeasurableSet {ξ₀ : sphere (0 : E (m + 1)) 1 |
        Real.arccos (split m (ξ₀ : E (m + 1))).1 ∈ S_hi} := by
      have hc : Continuous (fun y : sphere (0 : E (m + 1)) 1 =>
          Real.arccos (split m (y : E (m + 1))).1) := by
        have hcf : Continuous (fun y : sphere (0 : E (m + 1)) 1 => (split m (y : E (m + 1))).1) := by
          have he : (fun y : sphere (0 : E (m + 1)) 1 => (split m (y : E (m + 1))).1) =
              fun y : sphere (0 : E (m + 1)) 1 => (y : E (m + 1)).ofLp 0 := rfl
          rw [he]
          exact (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
        exact Real.continuous_arccos.comp hcf
      exact hc.measurable hS_hi_meas
    rw [heq_ind, lintegral_indicator hmeas_pre, setLIntegral_one] at hl
    exact hl
  have hL1_eq : ((volume : Measure (E m)).toSphere univ) * (∫⁻ θ, g θ ∂ν) =
      ∫⁻ y, ‖f y‖ₑ ∂σ := by
    rw [← lintegral_zonal_full_sphere hm g hg_meas]
    exact (lintegral_congr_ae hg_ae).symm
  have hlam_eq : ENNReal.ofReal lam = 2 * ENNReal.ofReal (lam / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have h4_eq : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  rw [h4_eq]
  calc
    ENNReal.ofReal lam * σ {ξ₀ | ENNReal.ofReal lam < SphericalMaximal.chordalCapMaximal (m + 1) f ξ₀}
      ≤ ENNReal.ofReal lam * σ {ξ₀ | Real.arccos (split m (ξ₀ : E (m + 1))).1 ∈ S_hi} :=
        mul_le_mul_of_nonneg_left (measure_mono hsub_lvl) zero_le
    _ = 2 * ((volume : Measure (E m)).toSphere univ) * (ENNReal.ofReal (lam / 2) * ν S_hi) := by
        rw [hlam_eq, hσ_lvl]; ring
    _ ≤ 2 * ((volume : Measure (E m)).toSphere univ) * (2 * ∫⁻ θ, g θ ∂ν) :=
        mul_le_mul_of_nonneg_left hν_weak zero_le
    _ = 4 * (((volume : Measure (E m)).toSphere univ) * ∫⁻ θ, g θ ∂ν) := by ring
    _ = 4 * ∫⁻ y, ‖f y‖ₑ ∂σ := by rw [hL1_eq]

/-- **Theorem 4.4(a) (`zonal_chordalMaximal_weak_le_four`):**
For every ambient dimension `n ≥ 2`, every pole `p ∈ S^{n-1}`, and every `p`-zonal integrable
function `f ∈ L¹(S^{n-1}, σ)`, the centered spherical-cap maximal operator satisfies the
unconditional dimension-free weak-`(1, 1)` bound `weakL1 σ (chordalCapMaximal n f) ≤ 4 ‖f‖_{L¹}`. -/
theorem zonal_chordalMaximal_weak_le_four (n : ℕ) (hn : 2 ≤ n)
    (p : sphere (0 : E n) 1) (f : sphere (0 : E n) 1 → ℂ)
    (hf : Integrable f ((volume : Measure (E n)).toSphere))
    (hzonal : ∀ y₁ y₂ : sphere (0 : E n) 1,
      ⟪(y₁ : E n), (p : E n)⟫_ℝ = ⟪(y₂ : E n), (p : E n)⟫_ℝ → f y₁ = f y₂) :
    let σ := (volume : Measure (E n)).toSphere
    SphericalMaximal.weakL1 σ (SphericalMaximal.chordalCapMaximal n f) ≤
      ENNReal.ofReal 4 * ∫⁻ y, ‖f y‖ₑ ∂σ := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    intro σ
    -- Orthogonal reflection R swapping p and pole m (`R.symm = R`):
    let R : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1) :=
      Submodule.reflection (ℝ ∙ ((p : E (m + 1)) - (pole m : E (m + 1))))ᗮ
    have hRp : R (p : E (m + 1)) = (pole m : E (m + 1)) :=
      Submodule.reflection_sub ((unit_norm p).trans (unit_norm (pole m)).symm)
    have hRinv : ∀ z : E (m + 1), R (R z) = z := Submodule.reflection_reflection _
    let Rsph : sphere (0 : E (m + 1)) 1 ≃ᵐ sphere (0 : E (m + 1)) 1 :=
      { toFun := fun y => ⟨R (y : E (m + 1)), by rw [mem_sphere_zero_iff_norm, R.norm_map, unit_norm]⟩
        invFun := fun y => ⟨R (y : E (m + 1)), by rw [mem_sphere_zero_iff_norm, R.norm_map, unit_norm]⟩
        left_inv := fun y => by apply Subtype.ext; exact hRinv (y : E (m + 1))
        right_inv := fun y => by apply Subtype.ext; exact hRinv (y : E (m + 1))
        measurable_toFun := (Continuous.subtype_mk (R.continuous.comp continuous_subtype_val)
          (fun y => by dsimp; rw [mem_sphere_zero_iff_norm, R.norm_map, unit_norm])).measurable
        measurable_invFun := (Continuous.subtype_mk (R.continuous.comp continuous_subtype_val)
          (fun y => by dsimp; rw [mem_sphere_zero_iff_norm, R.norm_map, unit_norm])).measurable }
    have hmpR : MeasurePreserving Rsph σ σ := by
      refine ⟨Rsph.measurable, ?_⟩
      ext Sset hS
      rw [Measure.map_apply Rsph.measurable hS, Measure.toSphere_apply' _ (Rsph.measurable hS),
        Measure.toSphere_apply' _ hS]
      congr 1
      have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' (Rsph ⁻¹' Sset)) =
          R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' Sset)) := by
        ext z
        constructor
        · rintro ⟨r, hr, w, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨r, hr, R (y : E (m + 1)), ⟨Rsph y, hy, rfl⟩, (R.map_smul r (y : E (m + 1))).symm⟩
        · rintro ⟨r, hr, w, ⟨y, hy, rfl⟩, hrz⟩
          have hz : z = r • R (y : E (m + 1)) := by
            have := congrArg R hrz
            simpa [hRinv, map_smul] using this.symm
          have hRsph_inv : Rsph (Rsph y) = y := Subtype.ext (hRinv (y : E (m + 1)))
          have hy' : Rsph (Rsph y) ∈ Sset := by rwa [hRsph_inv]
          exact ⟨r, hr, R (y : E (m + 1)), ⟨Rsph y, hy', rfl⟩, hz.symm⟩
      rw [hcone]
      exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _
    let f' : sphere (0 : E (m + 1)) 1 → ℂ := f ∘ Rsph
    have hf'_int : Integrable f' σ := hmpR.integrable_comp_emb Rsph.measurableEmbedding |>.mpr hf
    have hf'_zonal : ∀ y₁ y₂ : sphere (0 : E (m + 1)) 1,
        ⟪(y₁ : E (m + 1)), (pole m : E (m + 1))⟫_ℝ =
          ⟪(y₂ : E (m + 1)), (pole m : E (m + 1))⟫_ℝ → f' y₁ = f' y₂ := by
      intro y₁ y₂ heq
      apply hzonal (Rsph y₁) (Rsph y₂)
      change ⟪R (y₁ : E (m + 1)), (p : E (m + 1))⟫_ℝ = ⟪R (y₂ : E (m + 1)), (p : E (m + 1))⟫_ℝ
      have hp_eq : (p : E (m + 1)) = R (pole m : E (m + 1)) := by rw [← hRp, hRinv]
      rw [hp_eq, R.inner_map_map, R.inner_map_map]
      exact heq
    have hmax_eq : ∀ ξ : sphere (0 : E (m + 1)) 1,
        SphericalMaximal.chordalCapMaximal (m + 1) f ξ =
          SphericalMaximal.chordalCapMaximal (m + 1) f' (Rsph ξ) := by
      intro ξ
      unfold SphericalMaximal.chordalCapMaximal
      apply iSup_congr; intro t
      apply iSup_congr; intro _
      have hpre_cap : Rsph ⁻¹' (ClosedCaps.closed ξ t) = ClosedCaps.closed (Rsph ξ) t := by
        ext y
        change ‖R (y : E (m + 1)) - (ξ : E (m + 1))‖ ≤ t ↔
          ‖(y : E (m + 1)) - R (ξ : E (m + 1))‖ ≤ t
        have hξ_eq : (ξ : E (m + 1)) = R (R (ξ : E (m + 1))) := (hRinv _).symm
        conv_lhs => rw [hξ_eq, ← map_sub, R.norm_map]
      have hcap_meas : MeasurableSet (ClosedCaps.closed ξ t) :=
        (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
      have hσ_cap : σ (ClosedCaps.closed ξ t) = σ (ClosedCaps.closed (Rsph ξ) t) := by
        rw [← hpre_cap]
        exact (hmpR.measure_preimage_emb Rsph.measurableEmbedding (ClosedCaps.closed ξ t)).symm
      have hint_cap : ∫⁻ y in ClosedCaps.closed (Rsph ξ) t, ‖f' y‖ₑ ∂σ =
          ∫⁻ y in ClosedCaps.closed ξ t, ‖f y‖ₑ ∂σ := by
        rw [← hpre_cap]
        exact hmpR.setLIntegral_comp_preimage_emb Rsph.measurableEmbedding (fun y => ‖f y‖ₑ) (ClosedCaps.closed ξ t)
      change (σ (ClosedCaps.closed ξ t))⁻¹ * (∫⁻ y in ClosedCaps.closed ξ t, ‖f y‖ₑ ∂σ) =
        (σ (ClosedCaps.closed (Rsph ξ) t))⁻¹ * (∫⁻ y in ClosedCaps.closed (Rsph ξ) t, ‖f' y‖ₑ ∂σ)
      rw [hσ_cap, hint_cap]
    have hweak_eq : SphericalMaximal.weakL1 σ (SphericalMaximal.chordalCapMaximal (m + 1) f) =
        SphericalMaximal.weakL1 σ (SphericalMaximal.chordalCapMaximal (m + 1) f') := by
      unfold SphericalMaximal.weakL1
      apply iSup_congr; intro a
      apply iSup_congr; intro _
      congr 1
      have hpre_lvl : Rsph ⁻¹' {x | ENNReal.ofReal a < SphericalMaximal.chordalCapMaximal (m + 1) f' x} =
          {x | ENNReal.ofReal a < SphericalMaximal.chordalCapMaximal (m + 1) f x} := by
        ext x; simp [hmax_eq x]
      rw [← hpre_lvl]
      exact hmpR.measure_preimage_emb Rsph.measurableEmbedding _
    have hL1_eq : ∫⁻ y, ‖f' y‖ₑ ∂σ = ∫⁻ y, ‖f y‖ₑ ∂σ :=
      hmpR.lintegral_comp_emb Rsph.measurableEmbedding (fun y => ‖f y‖ₑ)
    rw [hweak_eq, ← hL1_eq]
    exact northPole_zonal_chordalMaximal_weak_le_four hm hf'_int hf'_zonal

/-- **Theorem 4.4(b) (`zonal_sphericalHeatMaximal_weak_le_four`):**
For every ambient dimension `n ≥ 2`, every pole `p ∈ S^{n-1}`, and every `p`-zonal integrable
function `f ∈ L¹(S^{n-1}, σ)`, the spherical heat maximal operator satisfies the unconditional
dimension-free weak-`(1, 1)` bound `weakL1 σ (sphericalHeatMaximal hn f) ≤ 4 ‖f‖_{L¹}`. -/
theorem zonal_sphericalHeatMaximal_weak_le_four (n : ℕ) (hn : 2 ≤ n)
    (p : sphere (0 : E n) 1) (f : sphere (0 : E n) 1 → ℂ)
    (hf : Integrable f ((volume : Measure (E n)).toSphere))
    (hzonal : ∀ y₁ y₂ : sphere (0 : E n) 1,
      ⟪(y₁ : E n), (p : E n)⟫_ℝ = ⟪(y₂ : E n), (p : E n)⟫_ℝ → f y₁ = f y₂) :
    let σ := (volume : Measure (E n)).toSphere
    SphericalMaximal.weakL1 σ (SphericalMaximal.sphericalHeatMaximal hn f) ≤
      ENNReal.ofReal 4 * ∫⁻ y, ‖f y‖ₑ ∂σ := by
  intro σ
  have hmono : SphericalMaximal.weakL1 σ (SphericalMaximal.sphericalHeatMaximal hn f) ≤
      SphericalMaximal.weakL1 σ (SphericalMaximal.chordalCapMaximal n f) := by
    unfold SphericalMaximal.weakL1
    apply iSup_mono; intro a
    apply iSup_mono; intro _
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    apply measure_mono
    intro x hx
    exact lt_of_lt_of_le hx (SphericalMaximal.sphericalHeatMaximal_le_chordalCapMaximal hn f hf x)
  exact hmono.trans (zonal_chordalMaximal_weak_le_four n hn p f hf hzonal)

end ZonalMaximal
