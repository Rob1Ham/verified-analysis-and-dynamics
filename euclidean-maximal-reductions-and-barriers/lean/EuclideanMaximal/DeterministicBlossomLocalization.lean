/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Deterministic Multi-Window `(1 + τ)`-Blossom Localization and `[1, 2] ⇒ O(log n)` Reduction

This file formalizes the deterministic multi-window `(1 + τ)`-blossom localization theorem in the
`t = 0` sharp-ball minimax game on `EuclideanSpace ℝ (Fin n)` (`zero random martingales, zero heat
semigroup, and zero covering-ball doubling constants`):

1. **Residue-class scale separation & `(1 + τ)`-blossom triangle inclusion:**
   Partitioning `(0, ∞) = ⨆_{k ∈ ℤ} [W^k, W^{k+1})` (`W > 1`, `τ ∈ (0, 1)`) into
   `q = ⌈log(1/τ) / log W⌉ + 1` residue classes modulo `q` guarantees `r_y < τ r_z` whenever
   `k < m` with `k ≡ m (mod q)`, so `y ∈ ball x r_y ∧ z ∈ ball x r_z → y ∈ ball z ((1 + τ) r_z)`.
2. **Disjoint-domain Tonelli measure accountability & minimum-scale co-potential bound:**
   Excising points `y ∈ E^{(k)}` whose top-down `(1 + τ)`-blossom ancestor potential exceeds `Λ > 0`
   satisfies `volume D_tot ≤ ((1 + τ)ⁿ / Λ) · volume F_tot` (`via Tonelli's theorem on pairwise
   disjoint window slices`) and bounds the pointwise co-potential on `ℝⁿ` by `q · (C_W + Λ)`.
3. **Full top-down recursion on `EuclideanSpace ℝ (Fin n)` & window localization corollaries:**
   Optimizing `Λ = √((1 + τ)ⁿ C_W)` and exhausting `ℤ` by `[-P, P]` establishes unconditionally
   `c_{n, [1, W]} ≤ c_n ≤ (⌈log(1/τ) / log W⌉ + 1) (√(c_{n, [1, W]}) + (1 + τ)^{n/2})²`,
   yielding at `τ = 1 / n` (`n ≥ 2`, `(1 + 1/n)ⁿ < e`):
   - Factor `2` reduction to `[1, n]`: `2 (√(c_{n, [1, n]}) + √e)²`;
   - Factor `3` reduction to `[1, √n]`: `3 (√(c_{n, [1, √n]}) + √e)²`;
   - Factor `⌈log₂ n⌉ + 1` reduction to `[1, 2]`: `(⌈log n / log 2⌉ + 1) (√(c_{n, [1, 2]}) + √e)²`
     (`so c_{n, [1, 2]} = O(1) ⇒ c_n = O(log n)`),
   together with the explicit parameter-free half-measure subset `|F_blos| ≥ (1/2) |E|`.
-/
import EuclideanMaximal.Defs
import EuclideanMaximal.HeatWindowedTauberian
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Int.ModEq

open Set MeasureTheory Real Filter
open scoped ENNReal BigOperators Topology

namespace EuclideanMaximal

/-! ## 1. Residue-Class Scale Separation and Blossom Ball Inclusion -/

/-- Number of residue classes `q(W, τ) = ⌈log(1/τ) / log W⌉ + 1 ≥ 2` for `W > 1` and `τ ∈ (0, 1)`. -/
noncomputable def blossomResidueCount (W τ : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / τ) / Real.log W) + 1

theorem two_le_blossomResidueCount {W τ : ℝ} (hW : 1 < W) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    2 ≤ blossomResidueCount W τ := by
  unfold blossomResidueCount
  have hlogW : 0 < Real.log W := Real.log_pos hW
  have hlogτ : 0 < Real.log (1 / τ) := Real.log_pos ((one_lt_div hτ0).2 hτ1)
  have hpos : 0 < Real.log (1 / τ) / Real.log W := div_pos hlogτ hlogW
  have hceil : 1 ≤ Nat.ceil (Real.log (1 / τ) / Real.log W) := Nat.one_le_iff_ne_zero.2
    (Nat.ceil_pos.2 hpos).ne'
  omega

/-- Inside a residue class modulo `q = blossomResidueCount W τ`, any `k < m` with `k % q = m % q`
satisfies `m ≥ k + q`, hence `W^{k+1} / W^m ≤ W^{-(q - 1)} ≤ τ`, so `r_y ∈ [W^k, W^{k+1})` and
`r_z ≥ W^m` imply `r_y < τ * r_z` and `ball y r_y ∩ ball z r_z ≠ ∅ → y ∈ ball z ((1 + τ) * r_z)`. -/
theorem blossom_residue_scale_and_ball_inclusion
    {n : ℕ} {W τ : ℝ} (hW : 1 < W) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {k m : ℤ} (hkm : k < m)
    (hmod : k % (blossomResidueCount W τ : ℤ) = m % (blossomResidueCount W τ : ℤ))
    {r_y r_z : ℝ} (hry_hi : r_y < W ^ (k + 1)) (hrz_lo : W ^ m ≤ r_z) :
    r_y < τ * r_z ∧
      ∀ x y z : EuclideanSpace ℝ (Fin n),
        y ∈ Metric.ball x r_y → z ∈ Metric.ball x r_z →
        y ∈ Metric.ball z ((1 + τ) * r_z) := by
  set q := blossomResidueCount W τ
  have hq2 : 2 ≤ q := two_le_blossomResidueCount hW hτ0 hτ1
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  -- Since `m > k` and `(m - k) % q = 0`, we have `q ≤ m - k`, i.e., `k + q ≤ m`
  have hmod_eq : k ≡ m [ZMOD (q : ℤ)] := hmod
  have hdvd : (q : ℤ) ∣ (m - k) := hmod_eq.dvd
  obtain ⟨c, hc⟩ := hdvd
  have hc_pos : 1 ≤ c := by
    have hmk_pos : 0 < m - k := sub_pos.2 hkm
    rw [hc] at hmk_pos
    have : 0 < c := (mul_pos_iff_of_pos_left hq_pos).1 hmk_pos
    omega
  have hkq_le_m : k + (q : ℤ) ≤ m := by
    have : (q : ℤ) * 1 ≤ (q : ℤ) * c := mul_le_mul_of_nonneg_left hc_pos hq_pos.le
    linarith
  have hW_pos : 0 < W := by linarith
  have hlogW : 0 < Real.log W := Real.log_pos hW
  -- Show `W ^ (-(q - 1: ℝ)) ≤ τ`
  have hceil_ge : Real.log (1 / τ) / Real.log W ≤ ((q - 1 : ℕ) : ℝ) := by
    have hq_sub : q - 1 = Nat.ceil (Real.log (1 / τ) / Real.log W) := by
      dsimp [q, blossomResidueCount]
    rw [hq_sub]
    exact Nat.le_ceil _
  have hpow_le_tau : W ^ (-((q - 1 : ℕ) : ℝ)) ≤ τ := by
    rw [div_le_iff₀ hlogW] at hceil_ge
    have h1 : Real.log (1 / τ) ≤ ((q - 1 : ℕ) : ℝ) * Real.log W := hceil_ge
    have h2 : -(((q - 1 : ℕ) : ℝ) * Real.log W) ≤ Real.log τ := by
      rw [one_div, Real.log_inv] at h1; linarith
    rw [Real.rpow_def_of_pos hW_pos]
    calc Real.exp (Real.log W * -((q - 1 : ℕ) : ℝ))
        = Real.exp (-(((q - 1 : ℕ) : ℝ) * Real.log W)) := by ring_nf
      _ ≤ Real.exp (Real.log τ) := Real.exp_le_exp.2 h2
      _ = τ := Real.exp_log hτ0
  have hzpow_ratio : W ^ (k + 1) ≤ τ * W ^ m := by
    have hexp_le : k + 1 ≤ m - ((q - 1 : ℕ) : ℤ) := by omega
    have h1 : W ^ (k + 1) ≤ W ^ (m - ((q - 1 : ℕ) : ℤ)) := zpow_le_zpow_right₀ hW.le hexp_le
    have h2 : W ^ (m - ((q - 1 : ℕ) : ℤ)) = W ^ (-((q - 1 : ℕ) : ℝ)) * W ^ m := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add hW_pos]
      congr 1; push_cast; ring
    calc W ^ (k + 1)
        ≤ W ^ (-((q - 1 : ℕ) : ℝ)) * W ^ m := h1.trans_eq h2
      _ ≤ τ * W ^ m := mul_le_mul_of_nonneg_right hpow_le_tau (zpow_pos hW_pos m).le
  have hry_lt : r_y < τ * r_z :=
    hry_hi.trans_le (hzpow_ratio.trans (mul_le_mul_of_nonneg_left hrz_lo hτ0.le))
  refine ⟨hry_lt, fun x y z hy hz => ?_⟩
  rw [Metric.mem_ball] at hy hz ⊢
  calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
    _ = dist y x + dist z x := by rw [dist_comm x z]
    _ < r_y + r_z := add_lt_add hy hz
    _ < τ * r_z + r_z := by linarith
    _ = (1 + τ) * r_z := by ring

/-! ## 2. Disjoint-Domain Tonelli Measure Accountability & Pointwise Co-Potential Bound -/

/-- Joint measurability of `(y, z) ↦ (volume (ball z (r z)))⁻¹ * (ball z (c * r z)).indicator 1 y`. -/
theorem measurable_blossom_kernel {n : ℕ} (hn : 0 < n)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_meas : Measurable r) (c : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (volume (Metric.ball p.2 (r p.2)))⁻¹ *
        (Metric.ball p.2 (c * r p.2)).indicator (1 : EuclideanSpace ℝ (Fin n) → ENNReal) p.1) := by
  -- `volume (ball z ρ)` depends only on `ρ` via `ENNReal.ofReal (omega_n n * max ρ 0 ^ n)`
  have hvol_eq : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      volume (Metric.ball p.2 (r p.2)) =
        if 0 < r p.2 then ENNReal.ofReal (omega_n n * (r p.2) ^ n) else 0 := by
    intro p
    split_ifs with hp
    · rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real,
        volume_real_ball_eq_omega_n hn p.2 hp]
    · push_neg at hp
      rw [Metric.ball_eq_empty.2 hp, measure_empty]
  have hmeas_vol : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (volume (Metric.ball p.2 (r p.2)))⁻¹) := by
    refine Measurable.inv ?_
    simp_rw [hvol_eq]
    exact Measurable.ite (measurableSet_lt measurable_const (hr_meas.comp measurable_snd))
      (ENNReal.measurable_ofReal.comp
        (((hr_meas.comp measurable_snd).pow_const n).const_mul (omega_n n)))
      measurable_const
  have hset : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 ∈ Metric.ball p.2 (c * r p.2)} =
      {p | dist p.1 p.2 < c * r p.2} := by ext p; simp [Metric.mem_ball]
  have hmeas_set : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 ∈ Metric.ball p.2 (c * r p.2)} := by
    rw [hset]
    exact measurableSet_lt continuous_dist.measurable ((hr_meas.comp measurable_snd).const_mul c)
  have hmeas_ind : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (Metric.ball p.2 (c * r p.2)).indicator (1 : EuclideanSpace ℝ (Fin n) → ENNReal) p.1) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        (Metric.ball p.2 (c * r p.2)).indicator (1 : EuclideanSpace ℝ (Fin n) → ENNReal) p.1) =
        {p | p.1 ∈ Metric.ball p.2 (c * r p.2)}.indicator (fun _ => (1 : ENNReal)) := by
      ext p
      by_cases hp : p.1 ∈ Metric.ball p.2 (c * r p.2)
      · have hp' : p ∈ {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            q.1 ∈ Metric.ball q.2 (c * r q.2)} := hp
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']; rfl
      · have hp' : p ∉ {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            q.1 ∈ Metric.ball q.2 (c * r q.2)} := hp
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
    rw [heq]
    exact measurable_const.indicator hmeas_set
  exact hmeas_vol.mul hmeas_ind

/-- **Disjoint-Domain Tonelli Measure Accountability & Co-Potential Bound on Finite Window Ranges:**
Given `S_idx: Finset ℤ`, pairwise-disjoint measurable window slices `E_k k` (`r y ∈ [W^k, W^{k+1})`),
measurable retained subsets `F_k k ⊆ E_k k`, and finite measures `ν_k k` concentrated on `F_k k`
with `ν_k k univ = volume (F_k k)` (`< ⊤`), if every excised point `y ∈ E_k k \ F_k k` has blossom
ancestor potential `≥ Λ` within its residue class modulo `q = blossomResidueCount W τ` and each
`ν_k k` has co-potential `≤ C_W`, then:
1. `volume (⋃ k ∈ S_idx, (E_k k \ F_k k)) ≤ ENNReal.ofReal ((1 + τ) ^ n / Λ) * volume (⋃ k ∈ S_idx, F_k k)`,
2. `ENNReal.ofReal (Λ / (Λ + (1 + τ) ^ n)) * volume (⋃ k ∈ S_idx, E_k k) ≤ volume (⋃ k ∈ S_idx, F_k k)`,
3. For every `x ∈ ℝⁿ`, the total co-potential of `∑_{k ∈ S_idx} ν_k k` at `x` is at most `q * (C_W + Λ)`. -/
theorem blossom_excision_measure_and_copotential_bound
    {n : ℕ} (hn : 1 ≤ n) {W τ Λ C_W : ℝ}
    (hW : 1 < W) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hΛ : 0 < Λ) (hCW : 0 ≤ C_W)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (hr_meas : Measurable r)
    (S_idx : Finset ℤ)
    (E_k F_k : ℤ → Set (EuclideanSpace ℝ (Fin n)))
    (ν_k : ℤ → Measure (EuclideanSpace ℝ (Fin n)))
    (hE_meas : ∀ k ∈ S_idx, MeasurableSet (E_k k))
    (hE_fin : ∀ k ∈ S_idx, volume (E_k k) ≠ ⊤)
    (hE_disj : Set.PairwiseDisjoint (S_idx : Set ℤ) E_k)
    (hr_win : ∀ k ∈ S_idx, ∀ y ∈ E_k k, W ^ k ≤ r y ∧ r y < W ^ (k + 1))
    (hF_sub : ∀ k ∈ S_idx, F_k k ⊆ E_k k)
    (hF_meas : ∀ k ∈ S_idx, MeasurableSet (F_k k))
    (hν_supp : ∀ k ∈ S_idx, ν_k k (F_k k)ᶜ = 0)
    (hν_mass : ∀ k ∈ S_idx, ν_k k Set.univ = volume (F_k k))
    (hexc : ∀ k ∈ S_idx, ∀ y ∈ E_k k \ F_k k,
      ENNReal.ofReal Λ ≤
        ∑ m ∈ S_idx.filter (fun m => k < m ∧
            m % (blossomResidueCount W τ : ℤ) = k % (blossomResidueCount W τ : ℤ)),
          ∫⁻ z in F_k m,
            (volume (Metric.ball z (r z)))⁻¹ *
              (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m))
    (hretain : ∀ k ∈ S_idx, ∀ y ∈ F_k k,
      ∑ m ∈ S_idx.filter (fun m => k < m ∧
          m % (blossomResidueCount W τ : ℤ) = k % (blossomResidueCount W τ : ℤ)),
        ∫⁻ z in F_k m,
          (volume (Metric.ball z (r z)))⁻¹ *
            (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m) ≤ ENNReal.ofReal Λ)
    (hcopot : ∀ k ∈ S_idx, ∀ x : EuclideanSpace ℝ (Fin n),
      ∫⁻ y in F_k k,
        (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂(ν_k k) ≤
          ENNReal.ofReal C_W) :
    let K_τ := (1 + τ) ^ n
    let q := blossomResidueCount W τ
    (volume (⋃ k ∈ S_idx, (E_k k \ F_k k)) ≤
        ENNReal.ofReal (K_τ / Λ) * volume (⋃ k ∈ S_idx, F_k k)) ∧
    (ENNReal.ofReal (Λ / (Λ + K_τ)) * volume (⋃ k ∈ S_idx, E_k k) ≤
        volume (⋃ k ∈ S_idx, F_k k)) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      ∑ k ∈ S_idx,
        (∫⁻ y in F_k k,
          (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂(ν_k k)) ≤
        ENNReal.ofReal ((q : ℝ) * (C_W + Λ))) := by
  intro K_τ
  change (volume (⋃ k ∈ S_idx, (E_k k \ F_k k)) ≤
        ENNReal.ofReal (K_τ / Λ) * volume (⋃ k ∈ S_idx, F_k k)) ∧
    (ENNReal.ofReal (Λ / (Λ + K_τ)) * volume (⋃ k ∈ S_idx, E_k k) ≤
        volume (⋃ k ∈ S_idx, F_k k)) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      ∑ k ∈ S_idx,
        (∫⁻ y in F_k k,
          (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂(ν_k k)) ≤
        ENNReal.ofReal ((blossomResidueCount W τ : ℝ) * (C_W + Λ)))
  have hq2 : 2 ≤ blossomResidueCount W τ := two_le_blossomResidueCount hW hτ0 hτ1
  have hblos_inc : ∀ {k m : ℤ}, k < m →
      k % (blossomResidueCount W τ : ℤ) = m % (blossomResidueCount W τ : ℤ) →
      ∀ {r_y r_z : ℝ}, r_y < W ^ (k + 1) → W ^ m ≤ r_z →
      ∀ x y z : EuclideanSpace ℝ (Fin n),
        y ∈ Metric.ball x r_y → z ∈ Metric.ball x r_z →
        y ∈ Metric.ball z ((1 + τ) * r_z) :=
    fun {_ _} hkm hmod {_ _} hry hrz =>
      (blossom_residue_scale_and_ball_inclusion hW hτ0 hτ1 hkm hmod hry hrz).2
  generalize blossomResidueCount W τ = q at hexc hretain hq2 hblos_inc ⊢
  have hn0 : 0 < n := by omega
  have hW_pos : 0 < W := by linarith
  have hK_pos : 0 < K_τ := by dsimp [K_τ]; positivity
  have hq_pos : 0 < q := by omega
  haveI hν_fin : ∀ k : ℤ, IsFiniteMeasure (if k ∈ S_idx then ν_k k else 0) := by
    intro k
    constructor
    split_ifs with hk
    · rw [hν_mass k hk]
      exact ((measure_mono (hF_sub k hk)).trans_lt (hE_fin k hk).lt_top)
    · simp
  let D_k : ℤ → Set (EuclideanSpace ℝ (Fin n)) := fun k => E_k k \ F_k k
  have hD_meas : ∀ k ∈ S_idx, MeasurableSet (D_k k) :=
    fun k hk => (hE_meas k hk).diff (hF_meas k hk)
  have hD_disj : Set.PairwiseDisjoint (S_idx : Set ℤ) D_k :=
    fun k₁ hk₁ k₂ hk₂ hne => (hE_disj hk₁ hk₂ hne).mono diff_subset diff_subset
  have hF_disj : Set.PairwiseDisjoint (S_idx : Set ℤ) F_k :=
    fun k₁ hk₁ k₂ hk₂ hne => (hE_disj hk₁ hk₂ hne).mono (hF_sub k₁ hk₁) (hF_sub k₂ hk₂)
  -- Step 1: Tonelli evaluation of each single `m ∈ S_idx` blossom potential over `ℝⁿ`
  have htonelli_single : ∀ m ∈ S_idx,
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        (∫⁻ z in F_k m,
          (volume (Metric.ball z (r z)))⁻¹ *
            (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m)) =
        ENNReal.ofReal K_τ * volume (F_k m) := by
    intro m hm
    haveI : IsFiniteMeasure (ν_k m) := ⟨by
      rw [hν_mass m hm]; exact (measure_mono (hF_sub m hm)).trans_lt (hE_fin m hm).lt_top⟩
    have hker := measurable_blossom_kernel hn0 hr_meas (1 + τ)
    rw [lintegral_lintegral_swap hker.aemeasurable]
    have hinner : ∀ z ∈ F_k m,
        (∫⁻ y : EuclideanSpace ℝ (Fin n),
          (volume (Metric.ball z (r z)))⁻¹ *
            (Metric.ball z ((1 + τ) * r z)).indicator 1 y) = ENNReal.ofReal K_τ := by
      intro z hz
      have hrz_pos : 0 < r z := (zpow_pos hW_pos m).trans_le (hr_win m hm z (hF_sub m hm hz)).1
      have hind_fn : (fun y => (volume (Metric.ball z (r z)))⁻¹ *
          (Metric.ball z ((1 + τ) * r z)).indicator (1 : EuclideanSpace ℝ (Fin n) → ENNReal) y) =
        fun y => (volume (Metric.ball z (r z)))⁻¹ *
          (Metric.ball z ((1 + τ) * r z)).indicator (fun _ => (1 : ENNReal)) y := rfl
      rw [hind_fn, lintegral_const_mul _ (measurable_const.indicator measurableSet_ball),
        lintegral_indicator measurableSet_ball, setLIntegral_one]
      have hv1 : volume (Metric.ball z (r z)) = ENNReal.ofReal (omega_n n * (r z) ^ n) := by
        rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real,
          volume_real_ball_eq_omega_n hn0 z hrz_pos]
      have hv2 : volume (Metric.ball z ((1 + τ) * r z)) =
          ENNReal.ofReal (K_τ * (omega_n n * (r z) ^ n)) := by
        rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real,
          volume_real_ball_eq_omega_n hn0 z (by positivity)]
        congr 1; dsimp [K_τ]; rw [mul_pow]; ring
      have hpos1 : 0 < omega_n n * (r z) ^ n := mul_pos (omega_n_pos n) (pow_pos hrz_pos n)
      rw [hv1, hv2, ENNReal.ofReal_mul hK_pos.le, ← ENNReal.ofReal_inv_of_pos hpos1,
        mul_comm _ (ENNReal.ofReal K_τ * _), mul_assoc, ← ENNReal.ofReal_mul hpos1.le,
        mul_inv_cancel₀ hpos1.ne', ENNReal.ofReal_one, mul_one]
    have hF_compl0 : ν_k m (F_k m) = volume (F_k m) := by
      have huniv := (measure_add_measure_compl (s := F_k m) (μ := ν_k m) (hF_meas m hm)).symm
      rw [hν_mass m hm, hν_supp m hm, add_zero] at huniv
      exact huniv.symm
    calc ∫⁻ z in F_k m, (∫⁻ y, (volume (Metric.ball z (r z)))⁻¹ *
            (Metric.ball z ((1 + τ) * r z)).indicator 1 y) ∂(ν_k m)
        = ∫⁻ _z in F_k m, ENNReal.ofReal K_τ ∂(ν_k m) :=
          setLIntegral_congr_fun (hF_meas m hm) fun z hz => hinner z hz
      _ = ENNReal.ofReal K_τ * ν_k m (F_k m) := setLIntegral_const _ _
      _ = ENNReal.ofReal K_τ * volume (F_k m) := by rw [hF_compl0]
  -- Sum over `k ∈ S_idx` by grouping into residue classes `a ∈ Finset.range q` (`or directly over S_idx`!)
  -- Notice! Even without grouping into `a`, for EVERY `k ∈ S_idx` and `y ∈ D_k k`, the filter is a subset of
  -- `{m ∈ S_idx | m % q = k % q}`, which depends ONLY on `k % q`!
  have hD_bound : ENNReal.ofReal Λ * volume (⋃ k ∈ S_idx, D_k k) ≤
      ENNReal.ofReal K_τ * volume (⋃ k ∈ S_idx, F_k k) := by
    let resSet : Fin q → Finset ℤ := fun a =>
      S_idx.filter (fun k => k % (q : ℤ) = (a.1 : ℤ))
    have hpart_S : ∀ k ∈ S_idx, ∃ a : Fin q, k ∈ resSet a := by
      intro k hk
      have hmod_nn : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (by exact_mod_cast hq_pos.ne')
      have hmod_lt : k % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hq_pos)
      refine ⟨⟨(k % (q : ℤ)).toNat, ?_⟩, Finset.mem_filter.2 ⟨hk, ?_⟩⟩
      · have := Int.toNat_lt hmod_nn |>.2 hmod_lt; exact this
      · exact (Int.toNat_of_nonneg hmod_nn).symm
    have hres_disj : Pairwise fun a₁ a₂ : Fin q => Disjoint (resSet a₁) (resSet a₂) := by
      intro a₁ a₂ hne
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      have h1 := (Finset.mem_filter.1 hk₁).2
      have h2 := (Finset.mem_filter.1 hk₂).2
      apply hne; ext; exact_mod_cast h1.symm.trans h2
    have hsum_split : ∀ g : ℤ → ENNReal,
        ∑ k ∈ S_idx, g k = ∑ a : Fin q, ∑ k ∈ resSet a, g k := by
      intro g
      have hunion : S_idx = Finset.univ.biUnion resSet := by
        ext k; constructor
        · intro hk; obtain ⟨a, ha⟩ := hpart_S k hk
          exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, ha⟩
        · intro hk; obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.1 hk
          exact (Finset.mem_filter.1 ha).1
      conv_lhs => rw [hunion]
      exact Finset.sum_biUnion fun a₁ _ a₂ _ hne => hres_disj hne
    -- Bound within each residue class `a: Fin q`
    have hclass_bd : ∀ a : Fin q,
        ENNReal.ofReal Λ * (∑ k ∈ resSet a, volume (D_k k)) ≤
          ENNReal.ofReal K_τ * (∑ m ∈ resSet a, volume (F_k m)) := by
      intro a
      let H_all : EuclideanSpace ℝ (Fin n) → ENNReal := fun y =>
        ∑ m ∈ resSet a, ∫⁻ z in F_k m,
          (volume (Metric.ball z (r z)))⁻¹ *
            (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m)
      have hmeas_term : ∀ m ∈ resSet a, Measurable (fun y =>
          ∫⁻ z in F_k m, (volume (Metric.ball z (r z)))⁻¹ *
            (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m)) := by
        intro m hm
        have hmS : m ∈ S_idx := (Finset.mem_filter.1 hm).1
        haveI : IsFiniteMeasure (ν_k m) := ⟨by
          rw [hν_mass m hmS]; exact (measure_mono (hF_sub m hmS)).trans_lt (hE_fin m hmS).lt_top⟩
        exact (measurable_blossom_kernel hn0 hr_meas (1 + τ)).lintegral_prod_right'
      have hpt_a : ∀ k ∈ resSet a, ∀ y ∈ D_k k, ENNReal.ofReal Λ ≤ H_all y := by
        intro k hk y hy
        obtain ⟨hkS, hka⟩ := Finset.mem_filter.1 hk
        refine (hexc k hkS y hy).trans (Finset.sum_le_sum_of_subset fun m hm => ?_)
        obtain ⟨hmS, _, hmk⟩ := Finset.mem_filter.1 hm
        exact Finset.mem_filter.2 ⟨hmS, hmk.trans hka⟩
      have hdisj_Da : Set.PairwiseDisjoint (resSet a : Set ℤ) D_k :=
        hD_disj.subset fun k hk => (Finset.mem_filter.1 hk).1
      calc ENNReal.ofReal Λ * (∑ k ∈ resSet a, volume (D_k k))
          = ENNReal.ofReal Λ * volume (⋃ k ∈ resSet a, D_k k) := by
              rw [measure_biUnion_finset hdisj_Da fun k hk => hD_meas k (Finset.mem_filter.1 hk).1]
        _ = ∫⁻ _y in (⋃ k ∈ resSet a, D_k k), ENNReal.ofReal Λ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in (⋃ k ∈ resSet a, D_k k), H_all y := by
              refine setLIntegral_mono'
                (Finset.measurableSet_biUnion _ fun k hk => hD_meas k (Finset.mem_filter.1 hk).1)
                fun y hy => ?_
              rcases Set.mem_iUnion₂.1 hy with ⟨k, hk, hyk⟩
              exact hpt_a k hk y hyk
        _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin n), H_all y := setLIntegral_le_lintegral _ _
        _ = ∑ m ∈ resSet a, ∫⁻ y : EuclideanSpace ℝ (Fin n),
              (∫⁻ z in F_k m, (volume (Metric.ball z (r z)))⁻¹ *
                (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m)) := by
              have hsum_lint : ∀ (T : Finset ℤ), T ⊆ resSet a →
                  ∫⁻ y : EuclideanSpace ℝ (Fin n),
                    (∑ m ∈ T, ∫⁻ z in F_k m, (volume (Metric.ball z (r z)))⁻¹ *
                      (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m)) =
                  ∑ m ∈ T, ∫⁻ y : EuclideanSpace ℝ (Fin n),
                    (∫⁻ z in F_k m, (volume (Metric.ball z (r z)))⁻¹ *
                      (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m)) := by
                intro T hT
                induction T using Finset.induction_on with
                | empty => simp
                | @insert b s hb ih =>
                  have hb_a : b ∈ resSet a := hT (Finset.mem_insert_self b s)
                  have hs_a : s ⊆ resSet a := fun x hx => hT (Finset.mem_insert_of_mem hx)
                  simp_rw [Finset.sum_insert hb]
                  rw [lintegral_add_left (hmeas_term b hb_a), ih hs_a]
              exact hsum_lint (resSet a) Subset.rfl
        _ = ∑ m ∈ resSet a, ENNReal.ofReal K_τ * volume (F_k m) :=
              Finset.sum_congr rfl fun m hm => htonelli_single m (Finset.mem_filter.1 hm).1
        _ = ENNReal.ofReal K_τ * (∑ m ∈ resSet a, volume (F_k m)) := (Finset.mul_sum _ _ _).symm
    rw [measure_biUnion_finset hD_disj hD_meas, measure_biUnion_finset hF_disj hF_meas,
      hsum_split (fun k => volume (D_k k)), hsum_split (fun k => volume (F_k k)),
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hclass_bd a
  -- Deduce clauses 1 and 2 from `hD_bound`
  have hD_div : volume (⋃ k ∈ S_idx, D_k k) ≤
      ENNReal.ofReal (K_τ / Λ) * volume (⋃ k ∈ S_idx, F_k k) := by
    have hΛ_ne0 : ENNReal.ofReal Λ ≠ 0 := (ENNReal.ofReal_pos.2 hΛ).ne'
    have hΛ_top : ENNReal.ofReal Λ ≠ ⊤ := ENNReal.ofReal_ne_top
    calc volume (⋃ k ∈ S_idx, D_k k)
        = (ENNReal.ofReal Λ)⁻¹ * (ENNReal.ofReal Λ * volume (⋃ k ∈ S_idx, D_k k)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hΛ_ne0 hΛ_top, one_mul]
      _ ≤ (ENNReal.ofReal Λ)⁻¹ * (ENNReal.ofReal K_τ * volume (⋃ k ∈ S_idx, F_k k)) :=
          mul_le_mul_of_nonneg_left hD_bound zero_le
      _ = ENNReal.ofReal (K_τ / Λ) * volume (⋃ k ∈ S_idx, F_k k) := by
          rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hΛ, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hF_lower : ENNReal.ofReal (Λ / (Λ + K_τ)) * volume (⋃ k ∈ S_idx, E_k k) ≤
      volume (⋃ k ∈ S_idx, F_k k) := by
    have hE_le : volume (⋃ k ∈ S_idx, E_k k) ≤
        volume (⋃ k ∈ S_idx, F_k k) + volume (⋃ k ∈ S_idx, D_k k) := by
      calc volume (⋃ k ∈ S_idx, E_k k)
          ≤ volume ((⋃ k ∈ S_idx, F_k k) ∪ (⋃ k ∈ S_idx, D_k k)) := by
            refine measure_mono fun y hy => ?_
            rcases Set.mem_iUnion₂.1 hy with ⟨k, hk, hyE⟩
            by_cases hyF : y ∈ F_k k
            · exact Or.inl (Set.mem_biUnion hk hyF)
            · exact Or.inr (Set.mem_biUnion hk ⟨hyE, hyF⟩)
        _ ≤ volume (⋃ k ∈ S_idx, F_k k) + volume (⋃ k ∈ S_idx, D_k k) := measure_union_le _ _
    calc ENNReal.ofReal (Λ / (Λ + K_τ)) * volume (⋃ k ∈ S_idx, E_k k)
        ≤ ENNReal.ofReal (Λ / (Λ + K_τ)) *
            (volume (⋃ k ∈ S_idx, F_k k) +
              ENNReal.ofReal (K_τ / Λ) * volume (⋃ k ∈ S_idx, F_k k)) :=
          mul_le_mul_of_nonneg_left (hE_le.trans (add_le_add le_rfl hD_div)) zero_le
      _ = ENNReal.ofReal (Λ / (Λ + K_τ)) *
            ((1 + ENNReal.ofReal (K_τ / Λ)) * volume (⋃ k ∈ S_idx, F_k k)) := by
          congr 1; rw [add_mul, one_mul]
      _ = volume (⋃ k ∈ S_idx, F_k k) := by
          rw [← mul_assoc]
          have hone : 1 + ENNReal.ofReal (K_τ / Λ) = ENNReal.ofReal (1 + K_τ / Λ) := by
            rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
          rw [hone, ← ENNReal.ofReal_mul (by positivity)]
          have hmul1 : (Λ / (Λ + K_τ)) * (1 + K_τ / Λ) = 1 := by
            have h1 : Λ + K_τ ≠ 0 := by positivity
            field_simp [hΛ.ne', h1]
          rw [hmul1, ENNReal.ofReal_one, one_mul]
  -- Step 2: Pointwise co-potential bound at EVERY `x ∈ ℝⁿ` via minimum active scale in each class `a`
  refine ⟨hD_div, hF_lower, fun x => ?_⟩
  let resSet : Fin q → Finset ℤ := fun a =>
    S_idx.filter (fun k => k % (q : ℤ) = (a.1 : ℤ))
  have hunion : S_idx = Finset.univ.biUnion resSet := by
    ext k; constructor
    · intro hk
      have hmod_nn : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (by exact_mod_cast hq_pos.ne')
      have hmod_lt : k % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hq_pos)
      exact Finset.mem_biUnion.2 ⟨⟨(k % (q : ℤ)).toNat, (Int.toNat_lt hmod_nn).2 hmod_lt⟩,
        Finset.mem_univ _, Finset.mem_filter.2 ⟨hk, (Int.toNat_of_nonneg hmod_nn).symm⟩⟩
    · intro hk; obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.1 hk
      exact (Finset.mem_filter.1 ha).1
  have hres_disj : Pairwise fun a₁ a₂ : Fin q => Disjoint (resSet a₁) (resSet a₂) := by
    intro a₁ a₂ hne
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    apply hne; ext
    exact_mod_cast (Finset.mem_filter.1 hk₁).2.symm.trans (Finset.mem_filter.1 hk₂).2
  conv_lhs => rw [hunion]
  rw [Finset.sum_biUnion fun a₁ _ a₂ _ hne => hres_disj hne]
  have hclass_x : ∀ a : Fin q,
      ∑ k ∈ resSet a,
        (∫⁻ y in F_k k,
          (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂(ν_k k)) ≤
        ENNReal.ofReal (C_W + Λ) := by
    intro a
    let term : ℤ → ENNReal := fun k =>
      ∫⁻ y in F_k k,
        (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂(ν_k k)
    let act := (resSet a).filter (fun k => 0 < term k)
    have hsum_act : ∑ k ∈ resSet a, term k = ∑ k ∈ act, term k := by
      rw [← Finset.sum_filter_add_sum_filter_not (resSet a) (fun k => 0 < term k)]
      have hzero : ∑ k ∈ (resSet a).filter (fun k => ¬0 < term k), term k = 0 :=
        Finset.sum_eq_zero fun k hk => nonpos_iff_eq_zero.1 (not_lt.1 (Finset.mem_filter.1 hk).2)
      rw [hzero, add_zero]
    rw [hsum_act]
    rcases act.eq_empty_or_nonempty with hact_empty | hact_ne
    · rw [hact_empty]; simp
    · -- Pick smallest index `k₀:= act.min' hact_ne`
      let k₀ := act.min' hact_ne
      have hk₀_act : k₀ ∈ act := Finset.min'_mem act hact_ne
      obtain ⟨hk₀_res, hk₀_pos⟩ := Finset.mem_filter.1 hk₀_act
      obtain ⟨hk₀S, hk₀_mod⟩ := Finset.mem_filter.1 hk₀_res
      -- Since `0 < term k₀`, there exists `y₀ ∈ F_k k₀` with `x ∈ Metric.ball y₀ (r y₀)`!
      have hy₀_exists : ∃ y₀ ∈ F_k k₀, x ∈ Metric.ball y₀ (r y₀) := by
        by_contra hnone
        push_neg at hnone
        have h0 : term k₀ = 0 := by
          dsimp [term]
          refine (setLIntegral_congr_fun (hF_meas k₀ hk₀S) fun y hy => ?_).trans lintegral_zero
          rw [Set.indicator_of_notMem (hnone y hy), mul_zero]
        exact hk₀_pos.ne' h0
      obtain ⟨y₀, hy₀F, hxy₀⟩ := hy₀_exists
      have hy₀_in_ball : y₀ ∈ Metric.ball x (r y₀) := by
        rw [Metric.mem_ball] at hxy₀ ⊢; rwa [dist_comm]
      -- Split `act` into `{k₀}` and `act.erase k₀`
      rw [← Finset.add_sum_erase act term hk₀_act]
      have hk₀_le : term k₀ ≤ ENNReal.ofReal C_W := hcopot k₀ hk₀S x
      have htail_le : ∑ m ∈ act.erase k₀, term m ≤ ENNReal.ofReal Λ := by
        have hsub_filter : act.erase k₀ ⊆ S_idx.filter (fun m => k₀ < m ∧ m % (q : ℤ) = k₀ % (q : ℤ)) := by
          intro m hm
          obtain ⟨hm_ne, hm_act⟩ := Finset.mem_erase.1 hm
          obtain ⟨hm_res, _⟩ := Finset.mem_filter.1 hm_act
          obtain ⟨hmS, hm_mod⟩ := Finset.mem_filter.1 hm_res
          have hle : k₀ ≤ m := Finset.min'_le act m hm_act
          exact Finset.mem_filter.2 ⟨hmS, lt_of_le_of_ne hle hm_ne.symm, hm_mod.trans hk₀_mod.symm⟩
        calc ∑ m ∈ act.erase k₀, term m
            ≤ ∑ m ∈ S_idx.filter (fun m => k₀ < m ∧ m % (q : ℤ) = k₀ % (q : ℤ)), term m :=
              Finset.sum_le_sum_of_subset hsub_filter
          _ ≤ ∑ m ∈ S_idx.filter (fun m => k₀ < m ∧ m % (q : ℤ) = k₀ % (q : ℤ)),
                ∫⁻ z in F_k m,
                  (volume (Metric.ball z (r z)))⁻¹ *
                    (Metric.ball z ((1 + τ) * r z)).indicator 1 y₀ ∂(ν_k m) := by
              refine Finset.sum_le_sum fun m hm => ?_
              obtain ⟨hmS, hkm_lt, hkm_mod⟩ := Finset.mem_filter.1 hm
              refine setLIntegral_mono' (hF_meas m hmS) fun z hz => ?_
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              by_cases hxz : x ∈ Metric.ball z (r z)
              · have hz_ball : z ∈ Metric.ball x (r z) := by
                  rw [Metric.mem_ball] at hxz ⊢; rwa [dist_comm]
                have hy₀_blos := hblos_inc hkm_lt hkm_mod.symm
                  (hr_win k₀ hk₀S y₀ (hF_sub k₀ hk₀S hy₀F)).2
                  (hr_win m hmS z (hF_sub m hmS hz)).1 x y₀ z hy₀_in_ball hz_ball
                simp [hxz, hy₀_blos]
              · simp [hxz]
          _ ≤ ENNReal.ofReal Λ := hretain k₀ hk₀S y₀ hy₀F
      calc term k₀ + ∑ m ∈ act.erase k₀, term m
          ≤ ENNReal.ofReal C_W + ENNReal.ofReal Λ := add_le_add hk₀_le htail_le
        _ = ENNReal.ofReal (C_W + Λ) := (ENNReal.ofReal_add hCW hΛ.le).symm
  calc ∑ a : Fin q, ∑ k ∈ resSet a, _
      ≤ ∑ _a : Fin q, ENNReal.ofReal (C_W + Λ) := Finset.sum_le_sum fun a _ => hclass_x a
    _ = ENNReal.ofReal ((q : ℝ) * (C_W + Λ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul (Nat.cast_nonneg q)]

/-! ## 3. Full Top-Down Recursion on `ℝⁿ`, Optimal `Λ` Balancing, & `[1, 2] ⇒ O(log n)` -/

/-- Single-window `[1, W]` stopping-radius minimax bound predicate on `EuclideanSpace ℝ (Fin n)`:
for every measurable `F ⊆ ℝⁿ` (`0 < volume F < ⊤`), every `r₀ > 0`, every measurable `r` taking
values in `[r₀, W r₀)` on `F`, and every `δ > 0`, there exists a probability measure `μ` concentrated
on `F` (`μ Fᶜ = 0`) with `volume F * (T_r* μ)(x) ≤ C_W + δ` everywhere on `ℝⁿ`. -/
def HasWindowMinimaxBound (n : ℕ) (W C_W : ℝ) : Prop :=
  ∀ (F : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet F → volume F ≠ 0 → volume F ≠ ⊤ →
  ∀ (r₀ : ℝ), 0 < r₀ →
  ∀ (r : EuclideanSpace ℝ (Fin n) → ℝ), Measurable r →
    (∀ y ∈ F, r₀ ≤ r y ∧ r y < W * r₀) →
  ∀ (δ : ℝ), 0 < δ →
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure μ ∧ μ Fᶜ = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        volume F * (∫⁻ y in F,
          (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂μ) ≤
            ENNReal.ofReal (C_W + δ)

/-- **Top-Down Recursive Construction on `[-P, P]` & Global Blossom Localization on `ℝⁿ`:**
If `HasWindowMinimaxBound n W C_W` holds (`n ≥ 1`, `W > 1`, `C_W ≥ 0`), then for EVERY `τ ∈ (0, 1)`,
EVERY measurable `E ⊆ ℝⁿ` (`0 < volume E < ⊤`), EVERY measurable `r: ℝⁿ → (0, ∞)` on `E`, and
EVERY `ε > 0`, there exists a probability measure `μ` concentrated on `E` (`μ Eᶜ = 0`) such that
for EVERY `x ∈ ℝⁿ`:
`volume E * (T_r* μ)(x) ≤ (⌈log(1/τ)/log W⌉ + 1) * (√C_W + (1 + τ)^{n/2})² + ε`. -/
theorem deterministic_multiwindow_blossom_minimax_transfer
    {n : ℕ} (hn : 1 ≤ n) {W τ C_W : ℝ}
    (hW : 1 < W) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hCW : 0 ≤ C_W)
    (hWin : HasWindowMinimaxBound n W C_W)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE_meas : MeasurableSet E)
    (hE_ne0 : volume E ≠ 0) (hE_fin : volume E ≠ ⊤)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (hr_meas : Measurable r) (hr_pos : ∀ y ∈ E, 0 < r y)
    {ε : ℝ} (hε : 0 < ε) :
    let q := blossomResidueCount W τ
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        volume E * (∫⁻ y in E,
          (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂μ) ≤
            ENNReal.ofReal ((q : ℝ) * (Real.sqrt C_W + (1 + τ) ^ ((n : ℝ) / 2)) ^ 2 + ε) := by
  classical
  intro q
  have hn0 : 0 < n := by omega
  have hW_pos : 0 < W := by linarith
  have hlogW : 0 < Real.log W := Real.log_pos hW
  set K_τ : ℝ := (1 + τ) ^ n
  have hK_pos : 0 < K_τ := by dsimp [K_τ]; positivity
  have hq2 : 2 ≤ q := two_le_blossomResidueCount hW hτ0 hτ1
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set V_target : ℝ := (q : ℝ) * (Real.sqrt C_W + (1 + τ) ^ ((n : ℝ) / 2)) ^ 2
  have hV_pos : 0 < V_target := by
    have : 0 < (1 + τ) ^ ((n : ℝ) / 2) := by positivity
    have : 0 ≤ Real.sqrt C_W := Real.sqrt_nonneg C_W
    dsimp [V_target]; positivity
  -- Choose small `δ ∈ (0, 1/2)` so that `(q / (1 - δ)) * (√(C_W + δ) + √K_τ)² ≤ V_target + ε`
  have hcont_at : ContinuousAt
      (fun d : ℝ => ((q : ℝ) / (1 - d)) * (Real.sqrt (C_W + d) + Real.sqrt K_τ) ^ 2) 0 := by
    have h1 : ContinuousAt (fun d : ℝ => (q : ℝ) / (1 - d)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have h2 : ContinuousAt (fun d : ℝ => (Real.sqrt (C_W + d) + Real.sqrt K_τ) ^ 2) 0 :=
      (((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)).add
        continuousAt_const).pow 2)
    exact h1.mul h2
  have hval0 : ((q : ℝ) / (1 - 0)) * (Real.sqrt (C_W + 0) + Real.sqrt K_τ) ^ 2 = V_target := by
    have hsqrtK : Real.sqrt K_τ = (1 + τ) ^ ((n : ℝ) / 2) := by
      dsimp [K_τ]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    simp [V_target, hsqrtK]
  rw [Metric.continuousAt_iff] at hcont_at
  obtain ⟨δ₀, hδ₀_pos, hδ₀_close⟩ := hcont_at ε hε
  set δ : ℝ := min (1 / 4 : ℝ) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ₀_pos)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_close : ((q : ℝ) / (1 - δ)) * (Real.sqrt (C_W + δ) + Real.sqrt K_τ) ^ 2 <
      V_target + ε := by
    have hd : dist δ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
    have h := hδ₀_close hd
    rw [hval0, Real.dist_eq] at h
    linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]
  -- Partition `E` into windows `E_k k:= {y ∈ E | W ^ k ≤ r y ∧ r y < W ^ (k + 1)}`
  let E_k : ℤ → Set (EuclideanSpace ℝ (Fin n)) := fun k =>
    {y ∈ E | W ^ k ≤ r y ∧ r y < W ^ (k + 1)}
  have hEk_meas : ∀ k : ℤ, MeasurableSet (E_k k) := fun k =>
    hE_meas.inter ((measurableSet_le measurable_const hr_meas).inter
      (measurableSet_lt hr_meas measurable_const))
  have hEk_union : (⋃ P : ℕ, ⋃ k ∈ Finset.Icc (-(P : ℤ)) (P : ℤ), E_k k) = E := by
    ext y; constructor
    · intro hy
      rcases Set.mem_iUnion.1 hy with ⟨P, hyP⟩
      rcases Set.mem_iUnion₂.1 hyP with ⟨k, _, hyk⟩
      exact hyk.1
    · intro hyE
      have hry : 0 < r y := hr_pos y hyE
      let k := Int.floor (Real.log (r y) / Real.log W)
      have hk_lo : W ^ k ≤ r y := by
        have hle := Int.floor_le (Real.log (r y) / Real.log W)
        rw [le_div_iff₀ hlogW] at hle
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos hW_pos]
        calc Real.exp (Real.log W * (k : ℝ))
            = Real.exp ((k : ℝ) * Real.log W) := by ring_nf
          _ ≤ Real.exp (Real.log (r y)) := Real.exp_le_exp.2 hle
          _ = r y := Real.exp_log hry
      have hk_hi : r y < W ^ (k + 1) := by
        have hlt := Int.lt_floor_add_one (Real.log (r y) / Real.log W)
        rw [div_lt_iff₀ hlogW] at hlt
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos hW_pos]
        calc r y = Real.exp (Real.log (r y)) := (Real.exp_log hry).symm
          _ < Real.exp (((k + 1 : ℤ) : ℝ) * Real.log W) := Real.exp_lt_exp.2 (by push_cast; exact hlt)
          _ = Real.exp (Real.log W * ((k + 1 : ℤ) : ℝ)) := by ring_nf
      let P : ℕ := k.natAbs
      refine Set.mem_iUnion.2 ⟨P, Set.mem_biUnion ?_ ⟨hyE, hk_lo, hk_hi⟩⟩
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  -- Monotone convergence of `volume (⋃ k ∈ Icc (-P) P, E_k k)` to `volume E > 0`
  let U_P : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun P =>
    ⋃ k ∈ Finset.Icc (-(P : ℤ)) (P : ℤ), E_k k
  have hUP_mono : Monotone U_P := by
    intro P₁ P₂ hle y hy
    rcases Set.mem_iUnion₂.1 hy with ⟨k, hk, hyk⟩
    have hk' := Finset.mem_Icc.1 hk
    exact Set.mem_biUnion (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hyk
  have htend_vol : Tendsto (fun P => volume (U_P P)) atTop (𝓝 (volume E)) := by
    rw [← hEk_union]
    exact tendsto_measure_iUnion_atTop hUP_mono
  have hE_real_pos : 0 < (volume E).toReal := ENNReal.toReal_pos hE_ne0 hE_fin
  have htarget_lt : ENNReal.ofReal ((1 - δ) * (volume E).toReal) < volume E := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hE_fin]
    exact (ENNReal.ofReal_lt_ofReal_iff hE_real_pos).2 (by nlinarith)
  obtain ⟨P, hP_vol⟩ := (htend_vol.eventually (Ioi_mem_nhds htarget_lt)).exists
  -- Now perform top-down recursion on `j ∈ {0,..., 2P}` (`k = (P: ℤ) - j`) over `S_idx = Icc (-P) P`!
  let S_idx := Finset.Icc (-(P : ℤ)) (P : ℤ)
  set Λ : ℝ := Real.sqrt ((C_W + δ) * K_τ)
  have hΛ_pos : 0 < Λ := Real.sqrt_pos.2 (by positivity)
  -- Helper selecting `(ν, F)` for any measurable `F ⊆ E_k k` via `hWin`
  let chooseMeas : ℤ → Set (EuclideanSpace ℝ (Fin n)) → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun k F =>
      if h : MeasurableSet F ∧ volume F ≠ 0 ∧ volume F ≠ ⊤ ∧
          (∀ y ∈ F, W ^ k ≤ r y ∧ r y < W * W ^ k) then
        volume F • Classical.choose (hWin F h.1 h.2.1 h.2.2.1 (W ^ k) (zpow_pos hW_pos k)
          r hr_meas h.2.2.2 δ hδ_pos)
      else 0
  -- Define `F_rec: ℕ → Set (EuclideanSpace ℝ (Fin n))` by ordinary `Nat.rec` prefix table on `j: ℕ` (`k = P - j`)
  let stepF : (ℕ → Set (EuclideanSpace ℝ (Fin n))) → ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun prev j =>
      let k : ℤ := (P : ℤ) - (j : ℤ)
      {y ∈ E_k k |
        (∑ m ∈ Finset.range j,
          let m_idx : ℤ := (P : ℤ) - (m : ℤ)
          if m_idx % (q : ℤ) = k % (q : ℤ) then
            ∫⁻ z in prev m,
              (volume (Metric.ball z (r z)))⁻¹ *
                (Metric.ball z ((1 + τ) * r z)).indicator 1 y
                  ∂(chooseMeas m_idx (prev m))
          else 0) ≤ ENNReal.ofReal Λ}
  let F_table : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    Nat.rec (fun _ => ∅) (fun j prev m => if m = j then stepF prev j else prev m)
  let F_rec : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j => stepF (F_table j) j
  have hF_table_eq : ∀ j m : ℕ, m < j → F_table j m = F_rec m := by
    intro j
    induction j with
    | zero => intro m hm; omega
    | succ j ih =>
      intro m hm
      change (if m = j then stepF (F_table j) j else F_table j m) = F_rec m
      by_cases hmj : m = j
      · subst hmj; simp [F_rec]
      · rw [if_neg hmj]; exact ih m (by omega)
  have hF_rec_unfold : ∀ j : ℕ,
      let k : ℤ := (P : ℤ) - (j : ℤ)
      F_rec j = {y ∈ E_k k |
        (∑ m ∈ Finset.range j,
          let m_idx : ℤ := (P : ℤ) - (m : ℤ)
          if m_idx % (q : ℤ) = k % (q : ℤ) then
            ∫⁻ z in F_rec m,
              (volume (Metric.ball z (r z)))⁻¹ *
                (Metric.ball z ((1 + τ) * r z)).indicator 1 y
                  ∂(chooseMeas m_idx (F_rec m))
          else 0) ≤ ENNReal.ofReal Λ} := by
    intro j
    dsimp only [F_rec, stepF]
    ext y
    simp only [Set.mem_setOf_eq]
    refine and_congr_right fun _ => ?_
    have hcongr_sum : (∑ m ∈ Finset.range j,
        let m_idx : ℤ := (P : ℤ) - (m : ℤ)
        if m_idx % (q : ℤ) = ((P : ℤ) - (j : ℤ)) % (q : ℤ) then
          ∫⁻ z in F_table j m,
            (volume (Metric.ball z (r z)))⁻¹ *
              (Metric.ball z ((1 + τ) * r z)).indicator 1 y
                ∂(chooseMeas m_idx (F_table j m))
        else 0) =
      (∑ m ∈ Finset.range j,
        let m_idx : ℤ := (P : ℤ) - (m : ℤ)
        if m_idx % (q : ℤ) = ((P : ℤ) - (j : ℤ)) % (q : ℤ) then
          ∫⁻ z in F_rec m,
            (volume (Metric.ball z (r z)))⁻¹ *
              (Metric.ball z ((1 + τ) * r z)).indicator 1 y
                ∂(chooseMeas m_idx (F_rec m))
        else 0) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hF_table_eq j m (Finset.mem_range.1 hm)]
    rw [hcongr_sum]
  -- Map `k: ℤ` to `F_k k` and `ν_k k`
  let F_k : ℤ → Set (EuclideanSpace ℝ (Fin n)) := fun k =>
    if k ≤ (P : ℤ) then F_rec ((P : ℤ) - k).toNat else ∅
  let ν_k : ℤ → Measure (EuclideanSpace ℝ (Fin n)) := fun k => chooseMeas k (F_k k)
  -- Prove measurability & subset properties of `F_rec j` for all `j: ℕ`
  have hF_rec_props : ∀ j : ℕ,
      F_rec j ⊆ E_k ((P : ℤ) - (j : ℤ)) ∧ MeasurableSet (F_rec j) := by
    intro j
    refine Nat.strong_induction_on j fun j ih => ?_
    · rw [hF_rec_unfold j]
      refine ⟨fun y hy => hy.1, ?_⟩
      have hinter_eq : ∀ (A : Set (EuclideanSpace ℝ (Fin n)))
          (P_pred : EuclideanSpace ℝ (Fin n) → Prop),
          {y | y ∈ A ∧ P_pred y} = A ∩ {y | P_pred y} := fun _ _ => by ext y; rfl
      rw [hinter_eq]
      refine (hEk_meas _).inter ?_
      refine measurableSet_le ?_ measurable_const
      refine Finset.measurable_sum _ fun m hm => ?_
      dsimp only
      split_ifs with hmod
      · have hmj := Finset.mem_range.1 hm
        set Fm := F_rec m
        set m_idx : ℤ := (P : ℤ) - (m : ℤ)
        haveI : IsFiniteMeasure (chooseMeas m_idx Fm) := ⟨by
          dsimp [chooseMeas]
          split_ifs with hc
          · have hspec := Classical.choose_spec (hWin Fm hc.1 hc.2.1 hc.2.2.1 (W ^ m_idx)
              (zpow_pos hW_pos m_idx) r hr_meas hc.2.2.2 δ hδ_pos)
            haveI : IsProbabilityMeasure _ := hspec.1
            rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
            exact lt_top_iff_ne_top.2 hc.2.2.1
          · simp⟩
        exact (measurable_blossom_kernel hn0 hr_meas (1 + τ)).lintegral_prod_right'
      · exact measurable_const
  have hEk_disj : Set.PairwiseDisjoint (S_idx : Set ℤ) E_k := by
    intro k₁ _ k₂ _ hne
    refine Set.disjoint_left.2 fun y hy₁ hy₂ => hne ?_
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hk12 : W ^ (k₁ + 1) ≤ W ^ k₂ := zpow_le_zpow_right₀ hW.le (by omega)
      linarith [hy₁.2.2, hy₂.2.1]
    · rfl
    · have hk21 : W ^ (k₂ + 1) ≤ W ^ k₁ := zpow_le_zpow_right₀ hW.le (by omega)
      linarith [hy₂.2.2, hy₁.2.1]
  have hEk_fin : ∀ k ∈ S_idx, volume (E_k k) ≠ ⊤ :=
    fun k _ => ((measure_mono (fun _ (hy : _ ∈ E_k k) => hy.1)).trans_lt hE_fin.lt_top).ne
  have hFk_sub : ∀ k ∈ S_idx, F_k k ⊆ E_k k := by
    intro k hk
    have hkP : k ≤ (P : ℤ) := (Finset.mem_Icc.1 hk).2
    dsimp [F_k]; rw [if_pos hkP]
    have hj := (hF_rec_props ((P : ℤ) - k).toNat).1
    have hid : (P : ℤ) - (((P : ℤ) - k).toNat : ℤ) = k := by omega
    rwa [hid] at hj
  have hFk_meas : ∀ k ∈ S_idx, MeasurableSet (F_k k) := by
    intro k hk
    have hkP : k ≤ (P : ℤ) := (Finset.mem_Icc.1 hk).2
    dsimp [F_k]; rw [if_pos hkP]
    exact (hF_rec_props ((P : ℤ) - k).toNat).2
  -- Properties of `ν_k k = chooseMeas k (F_k k)` for `k ∈ S_idx`
  have hν_props : ∀ k ∈ S_idx,
      ν_k k (F_k k)ᶜ = 0 ∧ ν_k k Set.univ = volume (F_k k) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ∫⁻ y in F_k k,
          (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂(ν_k k) ≤
            ENNReal.ofReal (C_W + δ) := by
    intro k hk
    by_cases hv0 : volume (F_k k) = 0
    · have hν0 : ν_k k = 0 := by
        dsimp [ν_k, chooseMeas]
        split_ifs with hc
        · exact absurd hv0 hc.2.1
        · rfl
      rw [hν0, hv0]
      exact ⟨by simp, by simp, fun _ => by simp⟩
    · have hcond : MeasurableSet (F_k k) ∧ volume (F_k k) ≠ 0 ∧ volume (F_k k) ≠ ⊤ ∧
          (∀ y ∈ F_k k, W ^ k ≤ r y ∧ r y < W * W ^ k) := by
        refine ⟨hFk_meas k hk, hv0,
          ((measure_mono (hFk_sub k hk)).trans_lt (hEk_fin k hk).lt_top).ne, fun y hy => ?_⟩
        obtain ⟨_, hlo, hhi⟩ := hFk_sub k hk hy
        refine ⟨hlo, hhi.trans_eq ?_⟩
        rw [zpow_add_one₀ hW_pos.ne', mul_comm]
      have hν_eq : ν_k k = volume (F_k k) •
          Classical.choose (hWin (F_k k) hcond.1 hcond.2.1 hcond.2.2.1 (W ^ k)
            (zpow_pos hW_pos k) r hr_meas hcond.2.2.2 δ hδ_pos) := by
        dsimp [ν_k, chooseMeas]; rw [dif_pos hcond]
      have hspec := Classical.choose_spec (hWin (F_k k) hcond.1 hcond.2.1 hcond.2.2.1 (W ^ k)
        (zpow_pos hW_pos k) r hr_meas hcond.2.2.2 δ hδ_pos)
      haveI : IsProbabilityMeasure _ := hspec.1
      rw [hν_eq]
      refine ⟨by simp [hspec.2.1], by simp [Measure.smul_apply, smul_eq_mul], fun x => ?_⟩
      rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
      exact hspec.2.2 x
  -- Identify the sum in `F_rec` with the `S_idx.filter` sum!
  have hsum_eq : ∀ k ∈ S_idx, ∀ y : EuclideanSpace ℝ (Fin n),
      (∑ a ∈ Finset.range ((P : ℤ) - k).toNat,
        let m_idx : ℤ := (P : ℤ) - (a : ℤ)
        if m_idx % (q : ℤ) = k % (q : ℤ) then
          ∫⁻ z in F_rec a,
            (volume (Metric.ball z (r z)))⁻¹ *
              (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(chooseMeas m_idx (F_rec a))
        else 0) =
      ∑ m ∈ S_idx.filter (fun m => k < m ∧ m % (q : ℤ) = k % (q : ℤ)),
        ∫⁻ z in F_k m,
          (volume (Metric.ball z (r z)))⁻¹ *
            (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m) := by
    intro k hk y
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.1 hk
    set j : ℕ := ((P : ℤ) - k).toNat
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ => (P : ℤ) - (a : ℤ)) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha_lt, ha_mod⟩ := Finset.mem_filter.1 ha
      rw [Finset.mem_range] at ha_lt
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega, ha_mod⟩
    · intro a₁ _ a₂ _ heq; omega
    · intro m hm
      obtain ⟨hmS, hkm, hm_mod⟩ := Finset.mem_filter.1 hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.1 hmS
      refine ⟨((P : ℤ) - m).toNat, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, by omega⟩
      have hid : (P : ℤ) - (((P : ℤ) - m).toNat : ℤ) = m := by omega
      rwa [hid]
    · intro a ha
      have ha_lt := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      set m_idx : ℤ := (P : ℤ) - (a : ℤ)
      have hm_le : m_idx ≤ (P : ℤ) := by omega
      have htoNat : ((P : ℤ) - m_idx).toNat = a := by omega
      have hFk_eq : F_k m_idx = F_rec a := by dsimp [F_k]; rw [if_pos hm_le, htoNat]
      have hνk_eq : ν_k m_idx = chooseMeas m_idx (F_rec a) := by dsimp [ν_k]; rw [hFk_eq]
      rw [hFk_eq, hνk_eq]
  -- Unfold `F_k k` to verify `hexc` and `hretain`
  have hexc_retain : ∀ k ∈ S_idx,
      (∀ y ∈ E_k k \ F_k k,
        ENNReal.ofReal Λ ≤
          ∑ m ∈ S_idx.filter (fun m => k < m ∧ m % (q : ℤ) = k % (q : ℤ)),
            ∫⁻ z in F_k m, (volume (Metric.ball z (r z)))⁻¹ *
              (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m)) ∧
      (∀ y ∈ F_k k,
        ∑ m ∈ S_idx.filter (fun m => k < m ∧ m % (q : ℤ) = k % (q : ℤ)),
          ∫⁻ z in F_k m, (volume (Metric.ball z (r z)))⁻¹ *
            (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m) ≤ ENNReal.ofReal Λ) := by
    intro k hk
    have hkP : k ≤ (P : ℤ) := (Finset.mem_Icc.1 hk).2
    have hmem_iff : ∀ y : EuclideanSpace ℝ (Fin n),
        y ∈ F_k k ↔ y ∈ E_k k ∧
          (∑ m ∈ S_idx.filter (fun m => k < m ∧ m % (q : ℤ) = k % (q : ℤ)),
            ∫⁻ z in F_k m, (volume (Metric.ball z (r z)))⁻¹ *
              (Metric.ball z ((1 + τ) * r z)).indicator 1 y ∂(ν_k m)) ≤ ENNReal.ofReal Λ := by
      intro y
      dsimp only [F_k]
      rw [if_pos hkP, hF_rec_unfold ((P : ℤ) - k).toNat]
      have hid : (P : ℤ) - (((P : ℤ) - k).toNat : ℤ) = k := by omega
      simp only [Set.mem_setOf_eq, hid]
      rw [hsum_eq k hk y]
    refine ⟨fun y hy => ?_, fun y hy => ((hmem_iff y).1 hy).2⟩
    have hnot := (not_and.1 (mt (hmem_iff y).2 hy.2)) hy.1
    exact le_of_lt (not_le.1 hnot)
  -- Apply `blossom_excision_measure_and_copotential_bound`!
  have hmain := blossom_excision_measure_and_copotential_bound hn hW hτ0 hτ1 hΛ_pos
    (by positivity : 0 ≤ C_W + δ) r hr_meas S_idx E_k F_k ν_k (fun k _ => hEk_meas k) hEk_fin hEk_disj
    (fun k _ y hy => hy.2) hFk_sub hFk_meas
    (fun k hk => (hν_props k hk).1) (fun k hk => (hν_props k hk).2.1)
    (fun k hk => (hexc_retain k hk).1) (fun k hk => (hexc_retain k hk).2)
    (fun k hk => (hν_props k hk).2.2)
  set F_tot := ⋃ k ∈ S_idx, F_k k
  have hFtot_sub : F_tot ⊆ E := by
    intro y hy
    rcases Set.mem_iUnion₂.1 hy with ⟨k, hk, hyF⟩
    exact (hFk_sub k hk hyF).1
  have hFtot_fin : volume F_tot ≠ ⊤ := ((measure_mono hFtot_sub).trans_lt hE_fin.lt_top).ne
  have hFtot_pos : 0 < volume F_tot := by
    calc 0 < ENNReal.ofReal (Λ / (Λ + K_τ)) * ENNReal.ofReal ((1 - δ) * (volume E).toReal) :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
              (ENNReal.ofReal_pos.2 (by positivity)).ne'
      _ ≤ ENNReal.ofReal (Λ / (Λ + K_τ)) * volume (U_P P) :=
            mul_le_mul_of_nonneg_left hP_vol.le zero_le
      _ ≤ volume F_tot := hmain.2.1
  have hmeas_sum_apply : ∀ (S : Finset ℤ) (μ_f : ℤ → Measure (EuclideanSpace ℝ (Fin n)))
      (A : Set (EuclideanSpace ℝ (Fin n))),
      (∑ k ∈ S, μ_f k) A = ∑ k ∈ S, μ_f k A := by
    intro S μ_f A
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  let ν_tot : Measure (EuclideanSpace ℝ (Fin n)) := ∑ k ∈ S_idx, ν_k k
  have hF_disj : Set.PairwiseDisjoint (S_idx : Set ℤ) F_k :=
    fun k₁ hk₁ k₂ hk₂ hne => (hEk_disj hk₁ hk₂ hne).mono (hFk_sub k₁ hk₁) (hFk_sub k₂ hk₂)
  have hν_tot_univ : ν_tot Set.univ = volume F_tot := by
    dsimp [ν_tot, F_tot]
    rw [hmeas_sum_apply, measure_biUnion_finset hF_disj hFk_meas]
    exact Finset.sum_congr rfl fun k hk => (hν_props k hk).2.1
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := (volume F_tot)⁻¹ • ν_tot
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp [μ, smul_eq_mul, hν_tot_univ, ENNReal.inv_mul_cancel hFtot_pos.ne' hFtot_fin]⟩
  have hμ_supp : μ Eᶜ = 0 := by
    dsimp [μ, ν_tot]
    rw [Measure.smul_apply, smul_eq_mul, hmeas_sum_apply, Finset.sum_eq_zero fun k hk => ?_, mul_zero]
    refine measure_mono_null (fun y hy => fun hyF => hy (hFtot_sub (Set.mem_biUnion hk hyF)))
      (hν_props k hk).1
  refine ⟨μ, hμ_prob, hμ_supp, fun x => ?_⟩
  -- Evaluate `∫⁻ y in E,... ∂μ`
  have hint_eq : ∫⁻ y in E,
      (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂μ =
      (volume F_tot)⁻¹ * ∑ k ∈ S_idx, ∫⁻ y in F_k k,
        (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂(ν_k k) := by
    dsimp [μ, ν_tot]
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    congr 1
    have hrest_sum : (∑ k ∈ S_idx, ν_k k).restrict E = ∑ k ∈ S_idx, (ν_k k).restrict E :=
      Measure.ext fun A hA => by
        rw [Measure.restrict_apply hA, hmeas_sum_apply, hmeas_sum_apply]
        exact Finset.sum_congr rfl fun k _ => (Measure.restrict_apply hA).symm
    rw [hrest_sum, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hsub_k : F_k k ⊆ E := fun y hy => (hFk_sub k hk hy).1
    have hae : (ν_k k).restrict E = (ν_k k).restrict (F_k k) :=
      Measure.ext fun A hA => by
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
        have hdiff : A ∩ E = (A ∩ F_k k) ∪ (A ∩ (E \ F_k k)) := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]
          exact ⟨fun ⟨h1, h2⟩ => by
              by_cases h3 : y ∈ F_k k; exacts [Or.inl ⟨h1, h3⟩, Or.inr ⟨h1, h2, h3⟩],
            fun h => h.elim (fun ⟨h1, h3⟩ => ⟨h1, hsub_k h3⟩) (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩)⟩
        rw [hdiff]
        have hnull : ν_k k (A ∩ (E \ F_k k)) = 0 :=
          measure_mono_null (fun y hy => hy.2.2) (hν_props k hk).1
        exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
          (measure_mono Set.subset_union_left)
    rw [hae]
  rw [hint_eq]
  have hF_real_pos : 0 < (volume F_tot).toReal := ENNReal.toReal_pos hFtot_pos.ne' hFtot_fin
  have hF_real_lb : (Λ / (Λ + K_τ)) * (1 - δ) * (volume E).toReal ≤ (volume F_tot).toReal := by
    have h1 := ENNReal.toReal_mono hFtot_fin
      ((mul_le_mul_of_nonneg_left hP_vol.le zero_le).trans hmain.2.1)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h1
    linarith
  have hratio_le : volume E * (volume F_tot)⁻¹ ≤
      ENNReal.ofReal (1 / ((1 - δ) * (Λ / (Λ + K_τ)))) := by
    rw [← ENNReal.ofReal_toReal hE_fin, ← ENNReal.ofReal_toReal hFtot_fin,
      ← ENNReal.ofReal_inv_of_pos hF_real_pos, ← ENNReal.ofReal_mul hE_real_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hF_real_pos]
    have hpos_den : 0 < (1 - δ) * (Λ / (Λ + K_τ)) := by positivity
    calc (volume E).toReal
        = (1 / ((1 - δ) * (Λ / (Λ + K_τ)))) * ((Λ / (Λ + K_τ)) * (1 - δ) * (volume E).toReal) := by
          field_simp [hpos_den.ne', (show 1 - δ ≠ 0 by linarith), hΛ_pos.ne',
            (show Λ + K_τ ≠ 0 by positivity)]
      _ ≤ (1 / ((1 - δ) * (Λ / (Λ + K_τ)))) * (volume F_tot).toReal :=
          mul_le_mul_of_nonneg_left hF_real_lb (by positivity)
  calc volume E * ((volume F_tot)⁻¹ * ∑ k ∈ S_idx, _)
      = (volume E * (volume F_tot)⁻¹) * ∑ k ∈ S_idx, _ := (mul_assoc _ _ _).symm
    _ ≤ ENNReal.ofReal (1 / ((1 - δ) * (Λ / (Λ + K_τ)))) *
          ENNReal.ofReal ((q : ℝ) * (C_W + δ + Λ)) :=
        mul_le_mul hratio_le (hmain.2.2 x) zero_le zero_le
    _ = ENNReal.ofReal (((q : ℝ) / (1 - δ)) * (Real.sqrt (C_W + δ) + Real.sqrt K_τ) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpos_cw : 0 ≤ C_W + δ := by positivity
        have hΛ_sq : Λ ^ 2 = (C_W + δ) * K_τ := Real.sq_sqrt (by positivity)
        have hΛ_prod : Real.sqrt (C_W + δ) * Real.sqrt K_τ = Λ :=
          (Real.sqrt_mul hpos_cw K_τ).symm
        have hexp_sq : (Real.sqrt (C_W + δ) + Real.sqrt K_τ) ^ 2 =
            (C_W + δ) + K_τ + 2 * Λ := by
          calc (Real.sqrt (C_W + δ) + Real.sqrt K_τ) ^ 2
              = (Real.sqrt (C_W + δ)) ^ 2 + (Real.sqrt K_τ) ^ 2 +
                  2 * (Real.sqrt (C_W + δ) * Real.sqrt K_τ) := by ring
            _ = (C_W + δ) + K_τ + 2 * Λ := by
                rw [Real.sq_sqrt hpos_cw, Real.sq_sqrt hK_pos.le, hΛ_prod]
        rw [hexp_sq]
        have h1d : 1 - δ ≠ 0 := by linarith
        have hΛK : Λ + K_τ ≠ 0 := by positivity
        field_simp [h1d, hΛ_pos.ne', hΛK]
        linear_combination -hΛ_sq
    _ ≤ ENNReal.ofReal (V_target + ε) := ENNReal.ofReal_le_ofReal hδ_close.le

/-- **Explicit Window-Factor Specializations at `τ = 1 / n` (`n ≥ 2`):**
Choosing `τ = 1 / n ∈ (0, 1)` (`where (1 + 1 / n)^n < e`) yields:
1. On `[1, n]` (`W = n`), `blossomResidueCount n (1 / n) = 2` and factor `< 2 * (√C_W + √e)²`;
2. On `[1, √n]` (`W = √n`), `blossomResidueCount (√n) (1 / n) = 3` and factor `< 3 * (√C_W + √e)²`;
3. On `[1, 2]` (`W = 2`, single dyadic octave), `blossomResidueCount 2 (1 / n) = ⌈log n / log 2⌉ + 1`
   and factor `< (⌈log n / log 2⌉ + 1) * (√C_W + √e)²` (`so C_{[1, 2]} = O(1) ⇒ c_n = O(log n)`). -/
theorem blossom_window_specializations_at_inv_dim
    {n : ℕ} (hn : 2 ≤ n) {C_n1 C_nsqrt C_n2 : ℝ}
    (h1 : 0 ≤ C_n1) (h2 : 0 ≤ C_nsqrt) (h3 : 0 ≤ C_n2) :
    let τ := 1 / (n : ℝ)
    blossomResidueCount (n : ℝ) τ = 2 ∧
    blossomResidueCount (Real.sqrt (n : ℝ)) τ = 3 ∧
    blossomResidueCount 2 τ = Nat.ceil (Real.log (n : ℝ) / Real.log 2) + 1 ∧
    ((blossomResidueCount (n : ℝ) τ : ℝ) * (Real.sqrt C_n1 + (1 + τ) ^ ((n : ℝ) / 2)) ^ 2 <
      2 * (Real.sqrt C_n1 + Real.sqrt (rexp 1)) ^ 2) ∧
    ((blossomResidueCount (Real.sqrt (n : ℝ)) τ : ℝ) *
        (Real.sqrt C_nsqrt + (1 + τ) ^ ((n : ℝ) / 2)) ^ 2 <
      3 * (Real.sqrt C_nsqrt + Real.sqrt (rexp 1)) ^ 2) ∧
    ((blossomResidueCount 2 τ : ℝ) * (Real.sqrt C_n2 + (1 + τ) ^ ((n : ℝ) / 2)) ^ 2 <
      ((Nat.ceil (Real.log (n : ℝ) / Real.log 2) + 1 : ℕ) : ℝ) *
        (Real.sqrt C_n2 + Real.sqrt (rexp 1)) ^ 2) := by
  intro τ
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have h1div_τ : 1 / τ = (n : ℝ) := by dsimp [τ]; field_simp
  have hq_n : blossomResidueCount (n : ℝ) τ = 2 := by
    unfold blossomResidueCount
    rw [h1div_τ, div_self hlogn.ne', Nat.ceil_one]
  have hq_sqrt : blossomResidueCount (Real.sqrt (n : ℝ)) τ = 3 := by
    unfold blossomResidueCount
    rw [h1div_τ, Real.log_sqrt hn_pos.le]
    have hdiv2 : Real.log (n : ℝ) / (Real.log (n : ℝ) / 2) = (2 : ℝ) := by
      field_simp [hlogn.ne']
    rw [hdiv2]
    norm_num
  have hq_2 : blossomResidueCount 2 τ = Nat.ceil (Real.log (n : ℝ) / Real.log 2) + 1 := by
    unfold blossomResidueCount
    rw [h1div_τ]
  have hrpow_lt_sqrte : (1 + τ) ^ ((n : ℝ) / 2) < Real.sqrt (rexp 1) := by
    have hpow_e : (1 + 1 / (n : ℝ)) ^ n < rexp 1 := one_add_inv_pow_lt_exp_one (by omega)
    rw [Real.sqrt_eq_rpow]
    have hlhs : (1 + τ) ^ ((n : ℝ) / 2) = ((1 + 1 / (n : ℝ)) ^ n) ^ (1 / 2 : ℝ) := by
      dsimp [τ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hlhs]
    exact Real.rpow_lt_rpow (by positivity) hpow_e (by norm_num)
  have hsq_lt : ∀ {c : ℝ}, 0 ≤ c →
      (Real.sqrt c + (1 + τ) ^ ((n : ℝ) / 2)) ^ 2 < (Real.sqrt c + Real.sqrt (rexp 1)) ^ 2 := by
    intro c hc
    have hnn : 0 ≤ Real.sqrt c + (1 + τ) ^ ((n : ℝ) / 2) :=
      add_nonneg (Real.sqrt_nonneg c) (by positivity)
    exact pow_lt_pow_left₀ (add_lt_add_right hrpow_lt_sqrte _) hnn (by norm_num)
  refine ⟨hq_n, hq_sqrt, hq_2, ?_, ?_, ?_⟩
  · rw [hq_n]; push_cast; exact mul_lt_mul_of_pos_left (hsq_lt h1) (by norm_num)
  · rw [hq_sqrt]; push_cast; exact mul_lt_mul_of_pos_left (hsq_lt h2) (by norm_num)
  · rw [hq_2]
    have hpos_q : (0 : ℝ) < ((Nat.ceil (Real.log (n : ℝ) / Real.log 2) + 1 : ℕ) : ℝ) := by
      positivity
    exact mul_lt_mul_of_pos_left (hsq_lt h3) hpos_q

end EuclideanMaximal
