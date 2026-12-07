import HeatMaximalBounds.CertifiedHeatLowerBounds
import HeatMaximalBounds.HeatSubTwoKappaThreshold

/-!
# Headline Statements: Euclidean Heat Maximal Lower Bounds and Dimension-26 Extinction

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Summary of Main Theorems (Aligned with White-Paper Numbering)

1. **Theorem 1.1 — Subordination, Unit Lower Bound, and Dimension Monotonicity:**
   * `heat_subordinated_to_hl_maximal` (`Theorem 1.1(a)`): Every universal weak-type `(1,1)`
     constant `C` for the centered Euclidean-ball Hardy-Littlewood maximal operator on `ℝⁿ` is also
     a weak-type `(1,1)` constant for the Euclidean heat maximal operator (`h_n ≤ c_n`).
   * `one_le_heat_maximal_weak_constant` (`Theorem 1.1(b)`): `1 ≤ C` for `n ≥ 1` (`1 ≤ h_n`).
   * `heat_maximal_weak_constant_mono` (`Theorem 1.1(c)`): `h_m ≤ h_n` for `1 ≤ m ≤ n`.

2. **Theorem 1.2 — Certified Strict Endpoint Jump Above `1` (`h_2 > 1` and `h_3 > 1`):**
   * `heat_maximal_lower_bound_dim_ge_two` and `hl_maximal_lower_bound_dim_ge_two`
     (`Theorem 1.2(a)`): For every `n ≥ 2`, `((12200 : ℝ) / 12109) ^ 2 ≤ C` and `1.0150866 < C`,
     establishing a strict jump at `p = 1` above `lim_{p ↓ 1} (p - 1) ‖𝓗_*‖_{p → p} = 1`
     (Ciccone, Hormozi, Madrid, Niksinski, and Wrobel, `arXiv:2610.10247v1`, 2026).
   * `heat_maximal_lower_bound_dim_ge_three` and `hl_maximal_lower_bound_dim_ge_three`
     (`Theorem 1.2(b)`): For every `n ≥ 3`, `((2100 : ℝ) / 2089) ^ 3 ≤ C` and `1.0158803 < C`.

3. **Theorem 1.3 — Exact Dimension-26 Exterior Heat Extinction Phase Transition:**
   * `lin_exterior_heat_root_exists_unique` (`Theorem 1.3(a)`): Existence, uniqueness, and strict
     global variational attainment of Yongxi Lin's (2026, §4.5) positive root
     `a(n) ∈ (n / (2 ρ_n), n / 2)` solving `exp(-(ρ_n - 1) a) = 1 - 2 a / n`.
   * `lin_exterior_heat_strict_mono` (`Theorem 1.3(b)`): `C_Δ(m) < C_Δ(n)` for `1 ≤ m < n`.
   * `lin_exterior_heat_sub_two_iff` and `lin_exterior_heat_gt_two_of_ge_27` (`Theorem 1.3(b)`):
     `C_Δ(n) < 2 ↔ n ≤ 26` for `n ≥ 1`, and `2 < C_Δ(n)` for every `n ≥ 27`.
   * `lin_exterior_heat_lt_sqrt` (`Theorem 1.3(b)`): `C_Δ(n) < √n` for every `n ≥ 2`.
   * `exterior_above_two_kappa_extinction` (`Theorem 1.3(c)`): For `1 ≤ k ≤ 26`, any field `Φ`
     majorized on `Ωᶜ` by `C_Δ(k) · κ` satisfies `(Φ(x, t) - 2κ)_+ = 0` identically and zero
     above-`2κ` exterior temporal square function.

4. **Theorem 1.4 — Same-Point Euclidean Heat-Semigroup Temporal Harnack Inequality:**
   * `heat_semigroup_temporal_harnack`: `t · max (-∂_t H_t f(x)) 0 / H_t f(x) ≤ √((1/2) n log n)`
     for `n ≥ 2`.
-/

noncomputable section

open Set MeasureTheory Real
open scoped ENNReal

namespace HeatMaximalStatements

/-- **Theorem 1.1(a) (`h_n ≤ c_n`, Radial Layer-Cake Subordination):**
For every dimension `n`, any universal weak-type `(1,1)` constant `C` for the centered
Euclidean-ball Hardy-Littlewood maximal operator on `EuclideanSpace ℝ (Fin n)` is also a
universal weak-type `(1,1)` constant for the Euclidean heat maximal operator. -/
theorem heat_subordinated_to_hl_maximal (n : ℕ) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : 0 < r,
              (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ := by
  intro f hf a ha
  have hweak_hl : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable g →
      HeatMaximalBounds.weakL1 volume (HeatMaximalBounds.hlMaximal n g) ≤
        ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ := by
    intro g hg
    rw [HeatMaximalBounds.weakL1_le_iff_hasWeakOneOneBound]
    intro b hb
    unfold HeatMaximalBounds.hlMaximal
    exact hC g hg b hb
  have hweak_heat := HeatMaximalBounds.hlMaximal_weak_implies_heatMaximal n C hweak_hl f hf
  have hbound :=
    (HeatMaximalBounds.weakL1_le_iff_hasWeakOneOneBound
      volume (HeatMaximalBounds.heatMaximal n f) (∫⁻ x, ‖f x‖ₑ) C).mp hweak_heat a ha
  simpa [HeatMaximalBounds.heatMaximal, HeatMaximalBounds.heatSemigroup,
    HeatMaximalBounds.heatKernel] using hbound

/-- **Theorem 1.1(b) (`1 ≤ h_n`, Unit Lower Bound):**
For every dimension `n ≥ 1`, every universal weak-type `(1,1)` constant `C` for the Euclidean
heat maximal operator satisfies `1 ≤ C`. -/
theorem one_le_heat_maximal_weak_constant (n : ℕ) (hn : 1 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    1 ≤ C := by
  refine HeatMaximalBounds.one_le_heat_weak_constant n hn C fun f hf a ha => ?_
  simpa [HeatMaximalBounds.heatMaximal, HeatMaximalBounds.heatSemigroup,
    HeatMaximalBounds.heatKernel] using hC f hf a ha

/-- **Theorem 1.1(c) (`h_m ≤ h_n`, Dimension Monotonicity):**
For all integers `1 ≤ m ≤ n`, any universal weak-type `(1,1)` constant `C` for the Euclidean
heat maximal operator in dimension `n` is also a universal weak-type `(1,1)` constant in
dimension `m`. -/
theorem heat_maximal_weak_constant_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (C : ℝ)
    (hC : ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ), Integrable F →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {q : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
                Real.exp (-‖q - y‖ ^ 2 / (4 * t)) * F y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ q, ‖F q‖ₑ) :
    ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin m) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((m : ℝ) / 2)) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ := by
  intro f hf a ha
  have hC' : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ, Integrable F →
      ∀ b : ℝ, 0 < b →
        ENNReal.ofReal b * volume {q : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal b < HeatMaximalBounds.heatMaximal n F q}
          ≤ ENNReal.ofReal C * ∫⁻ q, ‖F q‖ₑ := by
    intro F hF b hb
    simpa [HeatMaximalBounds.heatMaximal, HeatMaximalBounds.heatSemigroup,
      HeatMaximalBounds.heatKernel] using hC F hF b hb
  have hm' := HeatMaximalBounds.heat_weak_constant_mono hm hmn C hC' f hf a ha
  simpa [HeatMaximalBounds.heatMaximal, HeatMaximalBounds.heatSemigroup,
    HeatMaximalBounds.heatKernel] using hm'

/-- **Theorem 1.2(a) (`h_n ≥ (12200 / 12109)² > 1.0150866` for `n ≥ 2`):**
For every dimension `n ≥ 2`, every universal weak-type `(1,1)` constant `C` for the Euclidean
heat maximal operator satisfies `((12200 : ℝ) / 12109) ^ 2 ≤ C` and `(1.0150866 : ℝ) < C`. -/
theorem heat_maximal_lower_bound_dim_ge_two (n : ℕ) (hn : 2 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((12200 : ℝ) / 12109) ^ 2 ≤ C ∧ (1.0150866 : ℝ) < C := by
  have hmain := HeatMaximalBounds.heat_lower_bound_dim_ge_two n hn C hC
  exact ⟨hmain, lt_of_lt_of_le HeatMaximalBounds.heat_lower_bound_dim_ge_two_decimal hmain⟩

/-- **Theorem 1.2(a) (`c_n ≥ (12200 / 12109)²` for `n ≥ 2`, Centered Euclidean Balls):**
For every dimension `n ≥ 2`, every universal weak-type `(1,1)` constant `C` for the centered
Euclidean-ball Hardy-Littlewood maximal operator satisfies `((12200 : ℝ) / 12109) ^ 2 ≤ C`. -/
theorem hl_maximal_lower_bound_dim_ge_two (n : ℕ) (hn : 2 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : 0 < r,
              (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((12200 : ℝ) / 12109) ^ 2 ≤ C :=
  HeatMaximalBounds.hlMaximal_lower_bound_dim_ge_two n hn C hC

/-- **Theorem 1.2(b) (`h_n ≥ (2100 / 2089)³ > 1.0158803` for `n ≥ 3`):**
For every dimension `n ≥ 3`, every universal weak-type `(1,1)` constant `C` for the Euclidean
heat maximal operator satisfies `((2100 : ℝ) / 2089) ^ 3 ≤ C` and `(1.0158803 : ℝ) < C`. -/
theorem heat_maximal_lower_bound_dim_ge_three (n : ℕ) (hn : 3 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ t : ℝ, ⨆ _ : 0 < t,
              ‖∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((2100 : ℝ) / 2089) ^ 3 ≤ C ∧ (1.0158803 : ℝ) < C := by
  have hmain := HeatMaximalBounds.heat_lower_bound_dim_ge_three n hn C hC
  have hdec : (1.0158803 : ℝ) < ((2100 : ℝ) / 2089) ^ 3 := by norm_num
  exact ⟨hmain, lt_of_lt_of_le hdec hmain⟩

/-- **Theorem 1.2(b) (`c_n ≥ (2100 / 2089)³` for `n ≥ 3`, Centered Euclidean Balls):**
For every dimension `n ≥ 3`, every universal weak-type `(1,1)` constant `C` for the centered
Euclidean-ball Hardy-Littlewood maximal operator satisfies `((2100 : ℝ) / 2089) ^ 3 ≤ C`. -/
theorem hl_maximal_lower_bound_dim_ge_three (n : ℕ) (hn : 3 ≤ n) (C : ℝ)
    (hC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
      ∀ (a : ℝ), 0 < a →
        ENNReal.ofReal a * volume {x : EuclideanSpace ℝ (Fin n) |
            ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : 0 < r,
              (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ}
          ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ) :
    ((2100 : ℝ) / 2089) ^ 3 ≤ C :=
  HeatMaximalBounds.hlMaximal_lower_bound_dim_ge_three n hn C hC

/-- **Theorem 1.3(a) (Existence, Uniqueness, and Variational Attainment of `a(n)`):**
For every integer `n ≥ 1`, letting `ρ_n = e` when `n = 2` and `ρ_n = (n / 2)^{2 / (n - 2)}`
when `n ≠ 2`, there exists a unique real root `a ∈ (n / (2 ρ_n), n / 2)` solving
`exp(-(ρ_n - 1) a) = 1 - 2 a / n`, and `J_n` attains its strict global maximum on `(0, ∞)`
uniquely at `a` (so `J_n(b) < J_n(a)` for every `b > 0` with `b ≠ a`, and `sup_{b > 0} J_n(b) = J_n(a)`). -/
theorem lin_exterior_heat_root_exists_unique (n : ℕ) (hn : 1 ≤ n) :
    let rho : ℝ := if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))
    let J : ℝ → ℝ := fun a =>
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (2 * (rho * a) ^ ((n : ℝ) / 2) * Real.exp (-a) / (n : ℝ) +
          ∫ z in Ioi (rho * a), z ^ ((n : ℝ) / 2 - 1) * Real.exp (-z))
    ∃! a : ℝ, (n : ℝ) / (2 * rho) < a ∧ a < (n : ℝ) / 2 ∧
      Real.exp (-(rho - 1) * a) = 1 - 2 * a / (n : ℝ) ∧
      (∀ b : ℝ, 0 < b → b ≠ a → J b < J a) ∧
      (⨆ b : {b : ℝ // 0 < b}, J b.1) = J a := by
  dsimp only
  refine ⟨HeatMaximalBounds.linRoot n, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [HeatMaximalBounds.linRho] using HeatMaximalBounds.linRoot_gt_lower hn
    · exact HeatMaximalBounds.linRoot_lt_half hn
    · simpa [HeatMaximalBounds.linRho] using HeatMaximalBounds.linRoot_eq hn
    · intro b hb hne
      simpa [HeatMaximalBounds.C_Delta, HeatMaximalBounds.linHeatObjective,
        HeatMaximalBounds.linHeatObjectiveRho, HeatMaximalBounds.linRho] using
        HeatMaximalBounds.linHeatObjective_lt_C_Delta_of_ne hn hb hne
    · simpa [HeatMaximalBounds.C_Delta, HeatMaximalBounds.linHeatObjective,
        HeatMaximalBounds.linHeatObjectiveRho, HeatMaximalBounds.linRho] using
        (HeatMaximalBounds.C_Delta_eq_iSup hn).symm
  · rintro a ⟨ha_lo, _, ha_eq, _, _⟩
    have hrho_pos := HeatMaximalBounds.linRho_pos hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have ha_lo' : (n : ℝ) / (2 * HeatMaximalBounds.linRho n) < a := by
      simpa [HeatMaximalBounds.linRho] using ha_lo
    have ha_pos : 0 < a := lt_trans (by positivity) ha_lo'
    have ha_eq' : Real.exp (-(HeatMaximalBounds.linRho n - 1) * a) = 1 - 2 * a / (n : ℝ) := by
      simpa [HeatMaximalBounds.linRho] using ha_eq
    exact HeatMaximalBounds.eq_linRoot_of_pos hn ha_pos ha_eq'

/-- **Theorem 1.3(b) (Strict Dimension Monotonicity `C_Δ(m) < C_Δ(n)` for `1 ≤ m < n`):**
Whenever `1 ≤ m < n`, the variational exterior heat constant satisfies `C_Δ(m) < C_Δ(n)`. -/
theorem lin_exterior_heat_strict_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    let rho_m : ℝ := if m = 2 then Real.exp 1 else ((m : ℝ) / 2) ^ (2 / ((m : ℝ) - 2))
    let rho_n : ℝ := if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))
    (⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((m : ℝ) / 2))⁻¹ *
        (2 * (rho_m * a.1) ^ ((m : ℝ) / 2) * Real.exp (-a.1) / (m : ℝ) +
          ∫ z in Ioi (rho_m * a.1), z ^ ((m : ℝ) / 2 - 1) * Real.exp (-z))) <
    (⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (2 * (rho_n * a.1) ^ ((n : ℝ) / 2) * Real.exp (-a.1) / (n : ℝ) +
          ∫ z in Ioi (rho_n * a.1), z ^ ((n : ℝ) / 2 - 1) * Real.exp (-z))) := by
  dsimp only
  have hn : 1 ≤ n := by omega
  have hm_eq : (⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((m : ℝ) / 2))⁻¹ *
        (2 * ((if m = 2 then Real.exp 1 else ((m : ℝ) / 2) ^ (2 / ((m : ℝ) - 2))) * a.1) ^
            ((m : ℝ) / 2) * Real.exp (-a.1) / (m : ℝ) +
          ∫ z in Ioi ((if m = 2 then Real.exp 1 else ((m : ℝ) / 2) ^ (2 / ((m : ℝ) - 2))) * a.1),
            z ^ ((m : ℝ) / 2 - 1) * Real.exp (-z))) = HeatMaximalBounds.C_Delta m := by
    rw [HeatMaximalBounds.C_Delta_eq_iSup hm]
    rfl
  have hn_eq : (⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (2 * ((if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))) * a.1) ^
            ((n : ℝ) / 2) * Real.exp (-a.1) / (n : ℝ) +
          ∫ z in Ioi ((if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))) * a.1),
            z ^ ((n : ℝ) / 2 - 1) * Real.exp (-z))) = HeatMaximalBounds.C_Delta n := by
    rw [HeatMaximalBounds.C_Delta_eq_iSup hn]
    rfl
  rw [hm_eq, hn_eq]
  exact HeatMaximalBounds.C_Delta_strictMono hm hmn

/-- **Theorem 1.3(b) (Exact Dimension-26 Sub-`2` Cutoff for `C_Δ(n)`):**
For every integer `n ≥ 1`, `C_Δ(n) < 2` if and only if `n ≤ 26`. -/
theorem lin_exterior_heat_sub_two_iff (n : ℕ) (hn : 1 ≤ n) :
    let rho : ℝ := if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))
    (⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (2 * (rho * a.1) ^ ((n : ℝ) / 2) * Real.exp (-a.1) / (n : ℝ) +
          ∫ z in Ioi (rho * a.1), z ^ ((n : ℝ) / 2 - 1) * Real.exp (-z))) < 2 ↔
      n ≤ 26 := by
  dsimp only
  have heq : (⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (2 * ((if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))) * a.1) ^
            ((n : ℝ) / 2) * Real.exp (-a.1) / (n : ℝ) +
          ∫ z in Ioi ((if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))) * a.1),
            z ^ ((n : ℝ) / 2 - 1) * Real.exp (-z))) = HeatMaximalBounds.C_Delta n := by
    rw [HeatMaximalBounds.C_Delta_eq_iSup hn]
    rfl
  rw [heq]
  exact HeatMaximalBounds.C_Delta_lt_two_iff hn

/-- **Theorem 1.3(b) (Super-`2` Regime `2 < C_Δ(n)` for Every `n ≥ 27`):**
For every integer `n ≥ 27`, `2 < C_Δ(n)`. -/
theorem lin_exterior_heat_gt_two_of_ge_27 (n : ℕ) (hn : 27 ≤ n) :
    let rho : ℝ := if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))
    2 < ⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (2 * (rho * a.1) ^ ((n : ℝ) / 2) * Real.exp (-a.1) / (n : ℝ) +
          ∫ z in Ioi (rho * a.1), z ^ ((n : ℝ) / 2 - 1) * Real.exp (-z)) := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have heq : (⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (2 * ((if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))) * a.1) ^
            ((n : ℝ) / 2) * Real.exp (-a.1) / (n : ℝ) +
          ∫ z in Ioi ((if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))) * a.1),
            z ^ ((n : ℝ) / 2 - 1) * Real.exp (-z))) = HeatMaximalBounds.C_Delta n := by
    rw [HeatMaximalBounds.C_Delta_eq_iSup hn1]
    rfl
  rw [heq]
  exact HeatMaximalBounds.two_lt_C_Delta_of_27_le hn

/-- **Theorem 1.3(b) (Universal Sub-`√n` Exterior Majorant Bound `C_Δ(n) < √n` for `n ≥ 2`):**
For every integer `n ≥ 2`, `C_Δ(n) < √n`. -/
theorem lin_exterior_heat_lt_sqrt (n : ℕ) (hn : 2 ≤ n) :
    let rho : ℝ := if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))
    (⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (2 * (rho * a.1) ^ ((n : ℝ) / 2) * Real.exp (-a.1) / (n : ℝ) +
          ∫ z in Ioi (rho * a.1), z ^ ((n : ℝ) / 2 - 1) * Real.exp (-z))) <
      Real.sqrt (n : ℝ) := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have heq : (⨆ a : {a : ℝ // 0 < a},
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (2 * ((if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))) * a.1) ^
            ((n : ℝ) / 2) * Real.exp (-a.1) / (n : ℝ) +
          ∫ z in Ioi ((if n = 2 then Real.exp 1 else ((n : ℝ) / 2) ^ (2 / ((n : ℝ) - 2))) * a.1),
            z ^ ((n : ℝ) / 2 - 1) * Real.exp (-z))) = HeatMaximalBounds.C_Delta n := by
    rw [HeatMaximalBounds.C_Delta_eq_iSup hn1]
    rfl
  rw [heq]
  exact HeatMaximalBounds.C_Delta_lt_sqrt hn

/-- **Theorem 1.3(c) (Structural Exterior Above-`2κ` Extinction for `1 ≤ k ≤ 26`):**
Whenever `1 ≤ k ≤ 26`, `0 ≤ κ`, and `Φ(x, t) ≤ C_Δ(k) · κ` on `Ωᶜ × (0, ∞)`, the excess
`max (Φ(x, t) - 2κ) 0` vanishes identically on `Ωᶜ × (0, ∞)` and both the `ℝ≥0∞` and Bochner
above-`2κ` exterior temporal square functions vanish identically. -/
theorem exterior_above_two_kappa_extinction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω)
    (Phi dtPhi : X → ℝ → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk26 : k ≤ 26)
    {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (h_cap :
      let rho : ℝ := if k = 2 then Real.exp 1 else ((k : ℝ) / 2) ^ (2 / ((k : ℝ) - 2))
      let c_delta : ℝ := ⨆ a : {a : ℝ // 0 < a},
        (Real.Gamma ((k : ℝ) / 2))⁻¹ *
          (2 * (rho * a.1) ^ ((k : ℝ) / 2) * Real.exp (-a.1) / (k : ℝ) +
            ∫ z in Ioi (rho * a.1), z ^ ((k : ℝ) / 2 - 1) * Real.exp (-z))
      ∀ x ∈ Ωᶜ, ∀ t : ℝ, 0 < t → Phi x t ≤ c_delta * kappa) :
    (∀ x ∈ Ωᶜ, ∀ t : ℝ, 0 < t → max (Phi x t - 2 * kappa) 0 = 0) ∧
      (∫⁻ x in Ωᶜ, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t * (deriv (fun s => max (Phi x s - 2 * kappa) 0) t) ^ 2) ∂volume ∂μ) = 0 ∧
      (∫ x in Ωᶜ, ∫ t in Ioi (0 : ℝ),
        {s : ℝ | 2 * kappa < Phi x s}.indicator (fun s => s * (dtPhi x s) ^ 2) t ∂volume ∂μ) = 0 := by
  have hcap' : HeatMaximalBounds.HasExteriorLinHeatCap k Ω Phi kappa := by
    intro x hx t ht
    have heq : HeatMaximalBounds.C_Delta k = ⨆ a : {a : ℝ // 0 < a},
        (Real.Gamma ((k : ℝ) / 2))⁻¹ *
          (2 * ((if k = 2 then Real.exp 1 else ((k : ℝ) / 2) ^ (2 / ((k : ℝ) - 2))) * a.1) ^
              ((k : ℝ) / 2) * Real.exp (-a.1) / (k : ℝ) +
            ∫ z in Ioi ((if k = 2 then Real.exp 1 else ((k : ℝ) / 2) ^ (2 / ((k : ℝ) - 2))) * a.1),
              z ^ ((k : ℝ) / 2 - 1) * Real.exp (-z)) :=
      HeatMaximalBounds.C_Delta_eq_iSup hk1
    rw [heq]
    exact h_cap x hx t ht
  exact HeatMaximalBounds.exterior_sub_two_kappa_extinction μ hΩ Phi dtPhi hk1 hk26 hkappa hcap'

/-- **Theorem 1.4 (Same-Point Euclidean Heat-Semigroup Temporal Harnack Inequality):**
For every `n ≥ 2`, nonnegative `f ∈ L¹(ℝⁿ)`, `x ∈ ℝⁿ`, `t > 0`, and `κ > 0`, if
`κ ≤ H_t f(x)` and `H_τ f(x) ≤ √n · κ` for all `τ > 0`, then
`t · max (-∂_t(H_s f(x))|_{s=t}) 0 / H_t f(x) ≤ √((1/2) n log n)`. -/
theorem heat_semigroup_temporal_harnack
    {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume) (hf_nonneg : ∀ z, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin n)} {t kappa : ℝ} (ht : 0 < t) (hkappa : 0 < kappa)
    (h_lower : kappa ≤
      ∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y)
    (h_upper : ∀ τ : ℝ, 0 < τ →
      (∫ y, (4 * Real.pi * τ) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x - y‖ ^ 2 / (4 * τ)) * f y) ≤
        Real.sqrt (n : ℝ) * kappa) :
    t * max (-deriv (fun s =>
        ∫ y, (4 * Real.pi * s) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x - y‖ ^ 2 / (4 * s)) * f y) t) 0 /
      (∫ y, (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y) ≤
      Real.sqrt ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  simpa [HeatMaximalBounds.heatSemigroup, HeatMaximalBounds.heatKernel] using
    HeatMaximalBounds.exterior_heatSemigroup_temporal_harnack_of_le_sqrt
      hn hf_int hf_nonneg ht hkappa h_lower h_upper

end HeatMaximalStatements
