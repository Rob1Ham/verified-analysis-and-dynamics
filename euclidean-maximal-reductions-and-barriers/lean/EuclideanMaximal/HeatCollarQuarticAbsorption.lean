/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Quadratic-Ramp Rellich Identity & Young Quartic Collar Absorption

This file formalizes spatiotemporal Rellich divergence cancellation, quadratic-ramp collar
quartic absorption, volume-radius encroachment bounds, and cutoff-free inhomogeneous Rellich–Poon
identities:

1. **Quadratic collar ramp `psi2`, ramp density, `psi2Deriv`, and primitive `Psi2`:**
   - Exact piecewise evaluations on `(-∞, κ]`, `(κ, 2κ)`, and `[2κ, ∞)`;
   - Exact `HasDerivAt` formula away from `{κ, 2κ}` and collar square-root identity
     `(1 / 2) * psi2Deriv κ s = √(psi2 κ s) / κ`;
   - Exact Fundamental-Theorem-of-Calculus evaluation of `Psi2 κ s = ∫ r in 0..s, psi2 κ r`
     and `Psi1_linear κ s = ∫ r in 0..s, psi1 κ r`, plus `Psi2 κ s ≤ Psi1_linear κ s ≤ max (s - κ) 0`.
2. **Exact algebraic jet & genuine `deriv` calculus Rellich-divergence cancellation:**
   - Pointwise cancellation of mixed spatiotemporal derivatives `ψ(Φ) t ∂_{y_i}(∂_t Φ) ∂_{y_i} Φ`
     in `∑_i ∂_{y_i}(ψ(Φ) t ∂_t Φ ∂_{y_i} Φ) + ∂_t(-(1/2) ψ(Φ) t ‖∇_y Φ‖²)`, proved both at the
     jet level and at the genuine `deriv` / Hilbert `gradient` level for `C²` space-time fields `Φ`
     and differentiable ramps `ψ`.
3. **Pointwise & integral Young quartic collar absorption and `Lambda_grad` bound:**
   - Pointwise collar Young inequality eliminating `-∂_t Φ` in favor of `(1/2) ψ_{(2)}(Φ) t |∂_t Φ|²`
     and `(1 / (2 κ²)) t |∇_y Φ|⁴`;
   - Measure-theoretic integral absorption `κ m Q^{(>2κ)} ≤ 2 I_src^{(2)} + I_quart`,
     unit-constant collar Dirichlet bound `I_quart ≤ 4 Λ_grad κ m`, and
     `κ m Q^{(>2κ)} ≤ 2 I_src^{(2)} + 4 Λ_grad κ m`.
4. **Conditional `o(log n)` & `o(√n log n)` synthesis (`β < 3` global, `β < 2` single-octave):**
   - Combining collar quartic absorption with the log-time cube-root Tauberian bound
     yields `h_n / log n → 0` and `c_n / (√n log n) → 0` as `n → ∞` for `0 ≤ β < 3` globally and
     for `0 ≤ β < 2` on a single dyadic time octave.
5. **Coupled Order-0 / Order-1 Absorption, Volume-Radius Encroachment, & Inhomogeneous Rellich–Poon:**
   - Exact pointwise Hilbert–Schmidt Hessian square completion and coupled order-0 / order-1 collar
     bound `κ m Q^{(>2κ)} ≤ min(2 I_src^{(2)}, I_src^{(0)}) + I_quart`;
   - Unconditional volume-radius encroachment collar bound
     `Λ ≤ log C_D + R_vol² / (4 t) < (1 / 2) log n + R_vol² / (4 t)`;
   - Cutoff-free inhomogeneous Rellich–Poon square-completion identity, backward-Gaussian energy
     equation, and early-gradient Cauchy–Schwarz bound.
-/
import EuclideanMaximal.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set MeasureTheory Real Filter Finset InnerProductSpace
open scoped Topology ENNReal Gradient

namespace EuclideanMaximal

/-! ## 1. Quadratic Collar Ramp `psi2`, Ramp Density, and Primitive `Psi2` -/

/-- Linear monotone collar ramp `ψ_1(κ, s) = min(1, max((s - κ)/κ, 0))`. -/
noncomputable def psi1 (kappa s : ℝ) : ℝ :=
  min 1 (max ((s - kappa) / kappa) 0)

/-- Exact primitive `Ψ_1^{prior}(κ, s) = ∫_0^s ψ_1(κ, r) dr`. -/
noncomputable def Psi1_linear (kappa s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, psi1 kappa r

/-- Closed piecewise formula for `Ψ_1^{prior}(κ, s)`:
`0` on `(-∞, κ]`, `(s - κ)² / (2κ)` on `(κ, 2κ)`, and `s - (3/2)κ` on `[2κ, ∞)`. -/
noncomputable def Psi1_linear_closed (kappa s : ℝ) : ℝ :=
  if s ≤ kappa then 0
  else if s < 2 * kappa then (s - kappa) ^ 2 / (2 * kappa)
  else s - (3 / 2 : ℝ) * kappa

/-- Quadratic collar ramp `ψ_{(2)}(κ, s) = (min(1, max((s - κ)/κ, 0)))²`. -/
noncomputable def psi2 (kappa s : ℝ) : ℝ :=
  (min 1 (max ((s - kappa) / kappa) 0)) ^ 2

/-- Collar ramp density `(s - κ) / κ²` supported on the open collar `(κ, 2κ)`, equal to
`(1 / 2) * psi2Deriv κ s`. -/
noncomputable def psi2RampDensity (kappa s : ℝ) : ℝ :=
  if kappa < s ∧ s < 2 * kappa then (s - kappa) / kappa ^ 2 else 0

/-- Collar derivative `ψ_{(2)}'(κ, s)` equal to `2 * (s - κ) / κ²` on `(κ, 2κ)` and `0` elsewhere. -/
noncomputable def psi2Deriv (kappa s : ℝ) : ℝ :=
  if kappa < s ∧ s < 2 * kappa then 2 * (s - kappa) / kappa ^ 2 else 0

/-- Exact primitive `Ψ_{(2)}(κ, s) = ∫_0^s ψ_{(2)}(κ, r) dr`. -/
noncomputable def Psi2 (kappa s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, psi2 kappa r

/-- Closed piecewise formula for `Ψ_{(2)}(κ, s)`:
`0` on `(-∞, κ]`, `(s - κ)³ / (3κ²)` on `(κ, 2κ)`, and `s - (5/3)κ` on `[2κ, ∞)`. -/
noncomputable def Psi2_closed (kappa s : ℝ) : ℝ :=
  if s ≤ kappa then 0
  else if s < 2 * kappa then (s - kappa) ^ 3 / (3 * kappa ^ 2)
  else s - (5 / 3 : ℝ) * kappa

theorem psi2_eq_psi1_sq (kappa s : ℝ) : psi2 kappa s = (psi1 kappa s) ^ 2 := rfl

theorem psi1_bounds (kappa s : ℝ) : 0 ≤ psi1 kappa s ∧ psi1 kappa s ≤ 1 := by
  unfold psi1
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

/-- Unconditional unit-interval bounds `0 ≤ ψ_{(2)}(κ, s) ≤ 1`. -/
theorem psi2_bounds (kappa s : ℝ) : 0 ≤ psi2 kappa s ∧ psi2 kappa s ≤ 1 := by
  have ⟨h0, h1⟩ := psi1_bounds kappa s
  rw [psi2_eq_psi1_sq]
  exact ⟨sq_nonneg _, by nlinarith⟩

theorem psi1_eq_zero_of_le {kappa s : ℝ} (hk : 0 < kappa) (hs : s ≤ kappa) :
    psi1 kappa s = 0 := by
  unfold psi1
  have hdiv : (s - kappa) / kappa ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
  rw [max_eq_right hdiv, min_eq_right zero_le_one]

/-- `ψ_{(2)}(κ, s) = 0` for `s ≤ κ` (`κ > 0`). -/
theorem psi2_eq_zero_of_le {kappa s : ℝ} (hk : 0 < kappa) (hs : s ≤ kappa) :
    psi2 kappa s = 0 := by
  rw [psi2_eq_psi1_sq, psi1_eq_zero_of_le hk hs, sq]
  ring

theorem psi1_eq_on_Icc {kappa s : ℝ} (hk : 0 < kappa) (hs : s ∈ Set.Icc kappa (2 * kappa)) :
    psi1 kappa s = (s - kappa) / kappa := by
  unfold psi1
  have h0 : 0 ≤ (s - kappa) / kappa := div_nonneg (by linarith [hs.1]) hk.le
  have h1 : (s - kappa) / kappa ≤ 1 := (div_le_one hk).2 (by linarith [hs.2])
  rw [max_eq_left h0, min_eq_right h1]

theorem psi2_eq_on_Icc {kappa s : ℝ} (hk : 0 < kappa) (hs : s ∈ Set.Icc kappa (2 * kappa)) :
    psi2 kappa s = ((s - kappa) / kappa) ^ 2 := by
  rw [psi2_eq_psi1_sq, psi1_eq_on_Icc hk hs]

theorem psi2_eq_on_collar {kappa s : ℝ} (hs : s ∈ Set.Ioo kappa (2 * kappa)) :
    psi2 kappa s = ((s - kappa) / kappa) ^ 2 := by
  have hk : 0 < kappa := by linarith [hs.1, hs.2]
  exact psi2_eq_on_Icc hk ⟨hs.1.le, hs.2.le⟩

theorem psi1_eq_one_of_ge {kappa s : ℝ} (hk : 0 < kappa) (hs : 2 * kappa ≤ s) :
    psi1 kappa s = 1 := by
  unfold psi1
  have h1 : 1 ≤ (s - kappa) / kappa := (one_le_div hk).2 (by linarith)
  rw [max_eq_left (zero_le_one.trans h1), min_eq_left h1]

/-- `ψ_{(2)}(κ, s) = 1` for `2κ ≤ s` (`κ > 0`). -/
theorem psi2_eq_one_of_ge {kappa s : ℝ} (hk : 0 < kappa) (hs : 2 * kappa ≤ s) :
    psi2 kappa s = 1 := by
  rw [psi2_eq_psi1_sq, psi1_eq_one_of_ge hk hs]
  ring

/-- Relation between `psi2Deriv` and the ramp density `psi2RampDensity`. -/
theorem psi2Deriv_eq_two_mul_rampDensity (kappa s : ℝ) :
    psi2Deriv kappa s = 2 * psi2RampDensity kappa s := by
  unfold psi2Deriv psi2RampDensity
  split_ifs <;> ring

/-- On `(κ, 2κ)`, `psi2Deriv κ s = 2 * ((s - κ) / κ²)`. -/
theorem psi2Deriv_on_collar {kappa s : ℝ} (hs : s ∈ Set.Ioo kappa (2 * kappa)) :
    psi2Deriv kappa s = 2 * ((s - kappa) / kappa ^ 2) := by
  unfold psi2Deriv
  split_ifs with h
  · ring
  · exfalso; exact h ⟨hs.1, hs.2⟩

/-- On `(κ, 2κ)`, `(1 / 2) * psi2Deriv κ s = (s - κ) / κ²`. -/
theorem half_mul_psi2Deriv_on_collar {kappa s : ℝ} (hs : s ∈ Set.Ioo kappa (2 * kappa)) :
    (1 / 2 : ℝ) * psi2Deriv kappa s = (s - kappa) / kappa ^ 2 := by
  rw [psi2Deriv_on_collar hs]
  ring

/-- Exact collar square-root identity `(1 / 2) * psi2Deriv κ s = √(psi2 κ s) / κ`
for `s ∈ (κ, 2κ)`. -/
theorem half_mul_psi2Deriv_eq_sqrt_psi2_div {kappa s : ℝ} (hk : 0 < kappa)
    (hs : s ∈ Set.Ioo kappa (2 * kappa)) :
    (1 / 2 : ℝ) * psi2Deriv kappa s = Real.sqrt (psi2 kappa s) / kappa := by
  rw [half_mul_psi2Deriv_on_collar hs, psi2_eq_on_collar hs]
  have hnonneg : 0 ≤ (s - kappa) / kappa := div_nonneg (by linarith [hs.1]) hk.le
  rw [Real.sqrt_sq hnonneg, div_div, sq]

/-- Exact derivative `HasDerivAt (psi2 κ) (psi2Deriv κ s) s` at every `s ∉ {κ, 2κ}` (`κ > 0`). -/
theorem hasDerivAt_psi2 {kappa s : ℝ} (hk : 0 < kappa)
    (hs : s ∉ ({kappa, 2 * kappa} : Set ℝ)) :
    HasDerivAt (psi2 kappa) (psi2Deriv kappa s) s := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs
  rcases hs with ⟨hne1, hne2⟩
  rcases lt_trichotomy s kappa with hlt1 | rfl | hgt1
  · have hzero : psi2Deriv kappa s = 0 := by
      unfold psi2Deriv
      split_ifs with h
      · linarith [h.1]
      · rfl
    rw [hzero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt1] with x hx
    exact psi2_eq_zero_of_le hk (le_of_lt hx)
  · exact absurd rfl hne1
  · rcases lt_trichotomy s (2 * kappa) with hlt2 | rfl | hgt2
    · have hval : psi2Deriv kappa s = 2 * ((s - kappa) / kappa) * (1 / kappa) := by
        unfold psi2Deriv
        split_ifs with h
        · ring
        · exfalso; exact h ⟨hgt1, hlt2⟩
      rw [hval]
      have hid : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
      have hlin : HasDerivAt (fun x : ℝ => (x - kappa) / kappa) (1 / kappa) s :=
        (hid.sub_const kappa).div_const kappa
      have hsq : HasDerivAt (fun x : ℝ => ((x - kappa) / kappa) ^ 2)
          (2 * ((s - kappa) / kappa) * (1 / kappa)) s := by
        convert hlin.fun_pow 2 using 1
        push_cast
        ring
      refine hsq.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact psi2_eq_on_collar hx
    · exact absurd rfl hne2
    · have hzero : psi2Deriv kappa s = 0 := by
        unfold psi2Deriv
        split_ifs with h
        · linarith [h.2]
        · rfl
      rw [hzero]
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with x hx
      exact psi2_eq_one_of_ge hk (le_of_lt hx)

theorem continuous_psi1 (kappa : ℝ) : Continuous (psi1 kappa) := by
  unfold psi1
  exact continuous_const.min
    (((continuous_id.sub continuous_const).div_const kappa).max continuous_const)

theorem continuous_psi2 (kappa : ℝ) : Continuous (psi2 kappa) := by
  unfold psi2
  exact (continuous_psi1 kappa).pow 2

private theorem Psi1_linear_closed_of_le {kappa s : ℝ} (hs : s ≤ kappa) :
    Psi1_linear_closed kappa s = 0 := by
  have _ := hs
  unfold Psi1_linear_closed
  split_ifs
  rfl

private theorem Psi2_closed_of_le {kappa s : ℝ} (hs : s ≤ kappa) :
    Psi2_closed kappa s = 0 := by
  have _ := hs
  unfold Psi2_closed
  split_ifs
  rfl

/-- `Psi1_linear_closed κ` is everywhere differentiable on `ℝ` with derivative `psi1 κ` (`κ > 0`). -/
theorem hasDerivAt_Psi1_linear_closed {kappa r : ℝ} (hk : 0 < kappa) :
    HasDerivAt (Psi1_linear_closed kappa) (psi1 kappa r) r := by
  have hk_ne : kappa ≠ 0 := hk.ne'
  have hmid_eq : ∀ x ∈ Icc kappa (2 * kappa),
      Psi1_linear_closed kappa x = (x - kappa) ^ 2 / (2 * kappa) := by
    intro x hx
    unfold Psi1_linear_closed
    split_ifs with h1 h2
    · have hxk : x = kappa := le_antisymm h1 hx.1
      subst x
      ring
    · rfl
    · have hx2 : x = 2 * kappa := le_antisymm hx.2 (not_lt.1 h2)
      subst x
      field_simp
      ring
  have hmid_deriv : ∀ x, HasDerivAt (fun y : ℝ => (y - kappa) ^ 2 / (2 * kappa))
      ((x - kappa) / kappa) x := by
    intro x
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h1 := (hid.sub_const kappa).fun_pow 2
    convert h1.div_const (2 * kappa) using 1
    push_cast
    field_simp
  rcases lt_trichotomy r kappa with hlt1 | heq1 | hgt1
  · rw [psi1_eq_zero_of_le hk hlt1.le]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt1] with x hx
    exact Psi1_linear_closed_of_le (mem_Iio.1 hx).le
  · subst r
    rw [psi1_eq_zero_of_le hk le_rfl]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const kappa (Iic kappa) (0 : ℝ)).congr
        (fun x hx => Psi1_linear_closed_of_le (mem_Iic.1 hx)) (Psi1_linear_closed_of_le le_rfl)
    · have hIcc : HasDerivWithinAt (Psi1_linear_closed kappa) 0 (Icc kappa (2 * kappa)) kappa := by
        have hd : HasDerivWithinAt (fun y : ℝ => (y - kappa) ^ 2 / (2 * kappa)) 0
            (Icc kappa (2 * kappa)) kappa := by
          simpa using (hmid_deriv kappa).hasDerivWithinAt
        exact hd.congr hmid_eq (hmid_eq kappa ⟨le_rfl, by linarith⟩)
      refine hIcc.mono_of_mem_nhdsWithin ?_
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  · rcases lt_trichotomy r (2 * kappa) with hlt2 | heq2 | hgt2
    · rw [psi1_eq_on_Icc hk ⟨hgt1.le, hlt2.le⟩]
      refine (hmid_deriv r).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact hmid_eq x ⟨hx.1.le, hx.2.le⟩
    · subst r
      rw [psi1_eq_one_of_ge hk le_rfl]
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      refine HasDerivWithinAt.union ?_ ?_
      · have hIcc : HasDerivWithinAt (Psi1_linear_closed kappa) 1
            (Icc kappa (2 * kappa)) (2 * kappa) := by
          have hd : HasDerivWithinAt (fun y : ℝ => (y - kappa) ^ 2 / (2 * kappa)) 1
              (Icc kappa (2 * kappa)) (2 * kappa) := by
            convert (hmid_deriv (2 * kappa)).hasDerivWithinAt using 1
            field_simp
            ring
          exact hd.congr hmid_eq (hmid_eq (2 * kappa) ⟨by linarith, le_rfl⟩)
        refine hIcc.mono_of_mem_nhdsWithin ?_
        rw [← Ici_inter_Iic, Set.inter_comm]
        exact inter_mem_nhdsWithin _ (Ici_mem_nhds (by linarith))
      · have hid : HasDerivAt (fun y : ℝ => y) 1 (2 * kappa) := hasDerivAt_id (2 * kappa)
        have hd : HasDerivWithinAt (fun y : ℝ => y - (3 / 2 : ℝ) * kappa) 1
            (Ici (2 * kappa)) (2 * kappa) :=
          (hid.sub_const ((3 / 2 : ℝ) * kappa)).hasDerivWithinAt
        refine hd.congr (fun x hx => ?_) ?_
        · unfold Psi1_linear_closed
          split_ifs with h1 h2
          · linarith [mem_Ici.1 hx]
          · linarith [mem_Ici.1 hx]
          · rfl
        · unfold Psi1_linear_closed
          split_ifs with h1 h2
          · linarith
          · linarith
          · rfl
    · rw [psi1_eq_one_of_ge hk hgt2.le]
      have hid : HasDerivAt (fun y : ℝ => y) 1 r := hasDerivAt_id r
      have hd : HasDerivAt (fun y : ℝ => y - (3 / 2 : ℝ) * kappa) 1 r :=
        hid.sub_const ((3 / 2 : ℝ) * kappa)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with x hx
      unfold Psi1_linear_closed
      split_ifs with h1 h2
      · linarith [mem_Ioi.1 hx]
      · linarith [mem_Ioi.1 hx]
      · rfl

/-- `Psi2_closed κ` is everywhere differentiable on `ℝ` with derivative `psi2 κ` (`κ > 0`). -/
theorem hasDerivAt_Psi2_closed {kappa r : ℝ} (hk : 0 < kappa) :
    HasDerivAt (Psi2_closed kappa) (psi2 kappa r) r := by
  have hk_ne : kappa ≠ 0 := hk.ne'
  have hmid_eq : ∀ x ∈ Icc kappa (2 * kappa),
      Psi2_closed kappa x = (x - kappa) ^ 3 / (3 * kappa ^ 2) := by
    intro x hx
    unfold Psi2_closed
    split_ifs with h1 h2
    · have hxk : x = kappa := le_antisymm h1 hx.1
      subst x
      ring
    · rfl
    · have hx2 : x = 2 * kappa := le_antisymm hx.2 (not_lt.1 h2)
      subst x
      field_simp
      ring
  have hmid_deriv : ∀ x, HasDerivAt (fun y : ℝ => (y - kappa) ^ 3 / (3 * kappa ^ 2))
      (((x - kappa) / kappa) ^ 2) x := by
    intro x
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h1 := (hid.sub_const kappa).fun_pow 3
    convert h1.div_const (3 * kappa ^ 2) using 1
    push_cast
    field_simp
  rcases lt_trichotomy r kappa with hlt1 | heq1 | hgt1
  · rw [psi2_eq_zero_of_le hk hlt1.le]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt1] with x hx
    exact Psi2_closed_of_le (mem_Iio.1 hx).le
  · subst r
    rw [psi2_eq_zero_of_le hk le_rfl]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const kappa (Iic kappa) (0 : ℝ)).congr
        (fun x hx => Psi2_closed_of_le (mem_Iic.1 hx)) (Psi2_closed_of_le le_rfl)
    · have hIcc : HasDerivWithinAt (Psi2_closed kappa) 0 (Icc kappa (2 * kappa)) kappa := by
        have hd : HasDerivWithinAt (fun y : ℝ => (y - kappa) ^ 3 / (3 * kappa ^ 2)) 0
            (Icc kappa (2 * kappa)) kappa := by
          simpa using (hmid_deriv kappa).hasDerivWithinAt
        exact hd.congr hmid_eq (hmid_eq kappa ⟨le_rfl, by linarith⟩)
      refine hIcc.mono_of_mem_nhdsWithin ?_
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  · rcases lt_trichotomy r (2 * kappa) with hlt2 | heq2 | hgt2
    · rw [psi2_eq_on_Icc hk ⟨hgt1.le, hlt2.le⟩]
      refine (hmid_deriv r).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact hmid_eq x ⟨hx.1.le, hx.2.le⟩
    · subst r
      rw [psi2_eq_one_of_ge hk le_rfl]
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      refine HasDerivWithinAt.union ?_ ?_
      · have hIcc : HasDerivWithinAt (Psi2_closed kappa) 1
            (Icc kappa (2 * kappa)) (2 * kappa) := by
          have hd : HasDerivWithinAt (fun y : ℝ => (y - kappa) ^ 3 / (3 * kappa ^ 2)) 1
              (Icc kappa (2 * kappa)) (2 * kappa) := by
            convert (hmid_deriv (2 * kappa)).hasDerivWithinAt using 1
            field_simp
            ring
          exact hd.congr hmid_eq (hmid_eq (2 * kappa) ⟨by linarith, le_rfl⟩)
        refine hIcc.mono_of_mem_nhdsWithin ?_
        rw [← Ici_inter_Iic, Set.inter_comm]
        exact inter_mem_nhdsWithin _ (Ici_mem_nhds (by linarith))
      · have hid : HasDerivAt (fun y : ℝ => y) 1 (2 * kappa) := hasDerivAt_id (2 * kappa)
        have hd : HasDerivWithinAt (fun y : ℝ => y - (5 / 3 : ℝ) * kappa) 1
            (Ici (2 * kappa)) (2 * kappa) :=
          (hid.sub_const ((5 / 3 : ℝ) * kappa)).hasDerivWithinAt
        refine hd.congr (fun x hx => ?_) ?_
        · unfold Psi2_closed
          split_ifs with h1 h2
          · linarith [mem_Ici.1 hx]
          · linarith [mem_Ici.1 hx]
          · rfl
        · unfold Psi2_closed
          split_ifs with h1 h2
          · linarith
          · linarith
          · rfl
    · rw [psi2_eq_one_of_ge hk hgt2.le]
      have hid : HasDerivAt (fun y : ℝ => y) 1 r := hasDerivAt_id r
      have hd : HasDerivAt (fun y : ℝ => y - (5 / 3 : ℝ) * kappa) 1 r :=
        hid.sub_const ((5 / 3 : ℝ) * kappa)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with x hx
      unfold Psi2_closed
      split_ifs with h1 h2
      · linarith [mem_Ioi.1 hx]
      · linarith [mem_Ioi.1 hx]
      · rfl

/-- Exact Fundamental-Theorem-of-Calculus identity `Psi1_linear κ s = Psi1_linear_closed κ s` (`κ > 0`). -/
theorem Psi1_linear_eq_closed {kappa s : ℝ} (hk : 0 < kappa) :
    Psi1_linear kappa s = Psi1_linear_closed kappa s := by
  unfold Psi1_linear
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_Psi1_linear_closed hk)
    ((continuous_psi1 kappa).intervalIntegrable 0 s)]
  rw [Psi1_linear_closed_of_le hk.le, sub_zero]

/-- Exact Fundamental-Theorem-of-Calculus identity `Psi2 κ s = Psi2_closed κ s` (`κ > 0`). -/
theorem Psi2_eq_closed {kappa s : ℝ} (hk : 0 < kappa) :
    Psi2 kappa s = Psi2_closed kappa s := by
  unfold Psi2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_Psi2_closed hk)
    ((continuous_psi2 kappa).intervalIntegrable 0 s)]
  rw [Psi2_closed_of_le hk.le, sub_zero]

/-- Closed-form evaluation of `Psi2 κ s` across all three threshold regimes. -/
theorem Psi2_eq_zero_of_le {kappa s : ℝ} (hk : 0 < kappa) (hs : s ≤ kappa) :
    Psi2 kappa s = 0 := by
  rw [Psi2_eq_closed hk]
  exact Psi2_closed_of_le hs

theorem Psi2_eq_on_collar {kappa s : ℝ} (hk : 0 < kappa) (hs : s ∈ Set.Ioo kappa (2 * kappa)) :
    Psi2 kappa s = (s - kappa) ^ 3 / (3 * kappa ^ 2) := by
  rw [Psi2_eq_closed hk]
  unfold Psi2_closed
  split_ifs with h1 h2
  · linarith [hs.1]
  · rfl
  · linarith [hs.2]

theorem Psi2_eq_above_collar {kappa s : ℝ} (hk : 0 < kappa) (hs : 2 * kappa ≤ s) :
    Psi2 kappa s = s - (5 / 3 : ℝ) * kappa := by
  rw [Psi2_eq_closed hk]
  unfold Psi2_closed
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

theorem Psi2_nonneg {kappa s : ℝ} (hs : 0 ≤ s) : 0 ≤ Psi2 kappa s := by
  unfold Psi2
  exact intervalIntegral.integral_nonneg hs (fun r _ => (psi2_bounds kappa r).1)

/-- Exact primitive domination `Psi2 κ s ≤ Psi1_linear κ s ≤ max (s - κ) 0` for `s ≥ 0, κ > 0`. -/
theorem Psi2_le_Psi1_linear_le_max {kappa s : ℝ} (hk : 0 < kappa) (hs : 0 ≤ s) :
    Psi2 kappa s ≤ Psi1_linear kappa s ∧ Psi1_linear kappa s ≤ max (s - kappa) 0 := by
  have _ := hs
  constructor
  · unfold Psi2 Psi1_linear
    refine intervalIntegral.integral_mono_on hs
      ((continuous_psi2 kappa).intervalIntegrable 0 s)
      ((continuous_psi1 kappa).intervalIntegrable 0 s) ?_
    intro r _
    have ⟨h0, h1⟩ := psi1_bounds kappa r
    rw [psi2_eq_psi1_sq]
    nlinarith
  · rw [Psi1_linear_eq_closed hk]
    unfold Psi1_linear_closed
    split_ifs with h1 h2
    · exact le_max_right _ _
    · have hpos : 0 < s - kappa := by linarith
      rw [max_eq_left hpos.le, div_le_iff₀ (by positivity)]
      nlinarith
    · have hpos : 0 ≤ s - kappa := by linarith
      rw [max_eq_left hpos]
      linarith

theorem Psi2_le_Psi1_linear {kappa s : ℝ} (hk : 0 < kappa) (hs : 0 ≤ s) :
    Psi2 kappa s ≤ Psi1_linear kappa s :=
  (Psi2_le_Psi1_linear_le_max hk hs).1

theorem Psi1_linear_le_max {kappa s : ℝ} (hk : 0 < kappa) (hs : 0 ≤ s) :
    Psi1_linear kappa s ≤ max (s - kappa) 0 :=
  (Psi2_le_Psi1_linear_le_max hk hs).2

/-! ## 2. Pointwise Algebraic & Calculus Rellich-Divergence Cancellation -/

/-- **Pointwise Algebraic Jet Rellich-Divergence Identity:**
Summing the spatial divergence jet of `P_i = ψ(Φ) t (∂_t Φ)(∂_{y_i} Φ)` and the temporal derivative
jet of `Q = -(1/2) ψ(Φ) t ∑_i (∂_{y_i} Φ)²` cancels all mixed spatiotemporal derivatives
`ψ(Φ) t (∂_{y_i} ∂_t Φ)(∂_{y_i} Φ)` identically whenever `∂_{y_i} ∂_t Φ = ∂_t ∂_{y_i} Φ`. -/
theorem rellich_divergence_jet_identity {n : ℕ}
    (t psiVal psiDerivVal dtPhi : ℝ)
    (dyPhi dyyPhi dy_dtPhi dt_dyPhi : Fin n → ℝ)
    (h_symm : ∀ i : Fin n, dy_dtPhi i = dt_dyPhi i) :
    (∑ i : Fin n,
        (psiDerivVal * dyPhi i * t * dtPhi * dyPhi i
          + psiVal * t * dy_dtPhi i * dyPhi i
          + psiVal * t * dtPhi * dyyPhi i))
      + (-(1 / 2 : ℝ) * psiDerivVal * dtPhi * t * (∑ i : Fin n, (dyPhi i) ^ 2)
          - (1 / 2 : ℝ) * psiVal * (∑ i : Fin n, (dyPhi i) ^ 2)
          - (1 / 2 : ℝ) * psiVal * t * (∑ i : Fin n, 2 * dyPhi i * dt_dyPhi i))
      = -psiVal * t * (dtPhi - ∑ i : Fin n, dyyPhi i) * dtPhi
        + psiVal * t * dtPhi ^ 2
        - (1 / 2 : ℝ) * psiDerivVal * t * (-dtPhi) * (∑ i : Fin n, (dyPhi i) ^ 2)
        - (1 / 2 : ℝ) * psiVal * (∑ i : Fin n, (dyPhi i) ^ 2) := by
  have h_mix : (∑ i : Fin n, dy_dtPhi i * dyPhi i) = ∑ i : Fin n, dyPhi i * dt_dyPhi i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_symm i, mul_comm]
  have h1 : (∑ i : Fin n,
        (psiDerivVal * dyPhi i * t * dtPhi * dyPhi i
          + psiVal * t * dy_dtPhi i * dyPhi i
          + psiVal * t * dtPhi * dyyPhi i))
      = psiDerivVal * t * dtPhi * (∑ i : Fin n, (dyPhi i) ^ 2)
        + psiVal * t * (∑ i : Fin n, dy_dtPhi i * dyPhi i)
        + psiVal * t * dtPhi * (∑ i : Fin n, dyyPhi i) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_; ring
    · refine Finset.sum_congr rfl fun i _ => ?_; ring
  have h2 : (∑ i : Fin n, 2 * dyPhi i * dt_dyPhi i)
      = 2 * (∑ i : Fin n, dyPhi i * dt_dyPhi i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, h2, h_mix]
  ring

private theorem hasDerivAt_comp_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {L : E →L[ℝ] ℝ} {γ : ℝ → E} {z w : E} {r : ℝ}
    (hG : HasFDerivAt G L z) (hγ : HasDerivAt γ w r) (hz : γ r = z) :
    HasDerivAt (fun s => G (γ s)) (L w) r := by
  rw [← hz] at hG
  exact hG.comp_hasDerivAt r hγ

private theorem hasDerivAt_comp_1d {g f : ℝ → ℝ} {g' f' y₀ r : ℝ}
    (hg : HasDerivAt g g' y₀) (hf : HasDerivAt f f' r) (hy : f r = y₀) :
    HasDerivAt (fun s => g (f s)) (g' * f') r := by
  rw [← hy] at hg
  exact hg.comp r hf

private theorem hasDerivAt_translate_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
  have h1 := (hid.smul_const v).const_add x
  rwa [one_smul] at h1

/-- Helper: Euclidean gradient norm squared equals the sum of squared directional `deriv`s along
the standard orthonormal basis `EuclideanSpace.single i 1`. -/
theorem gradient_norm_sq_eq_sum_coord_deriv_sq {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hg : DifferentiableAt ℝ g y) :
    ‖∇ g y‖ ^ 2 =
      ∑ i : Fin n, (deriv (fun s : ℝ => g (y + s • EuclideanSpace.single i (1 : ℝ))) 0) ^ 2 := by
  have hnorm : ‖∇ g y‖ ^ 2 = ∑ i : Fin n, (∇ g y i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  rw [hnorm]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hcurve := hasDerivAt_translate_dir y (EuclideanSpace.single i (1 : ℝ))
  have hcomp := hasDerivAt_comp_fderiv hg.hasFDerivAt hcurve (by simp)
  rw [hcomp.deriv, ← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- **Genuine Calculus Rellich-Divergence Identity:**
For any `C²` space-time field `Φ: EuclideanSpace ℝ (Fin n) → ℝ → ℝ`
(`ContDiff ℝ 2 (Function.uncurry Φ)`) and any ramp `ψ: ℝ → ℝ` differentiable at `Φ y t`, the exact
spatial coordinate divergence plus temporal derivative
`∑_i ∂_{y_i}(ψ(Φ) t ∂_t Φ ∂_{y_i} Φ) + ∂_t(-(1/2) ψ(Φ) t ∑_i (∂_{y_i} Φ)²)`
cancels all mixed second derivatives identically by Schwarz symmetry (`ContDiffAt.isSymmSndFDerivAt`). -/
theorem rellich_divergence_deriv_identity {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ψ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hψ : DifferentiableAt ℝ ψ (Φ y t)) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i (1 : ℝ)
    let dyPhi : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ :=
      fun x τ i => deriv (fun s : ℝ => Φ (x + s • e i) τ) 0
    let dyyPhi : Fin n → ℝ :=
      fun i => deriv (fun s : ℝ => dyPhi (y + s • e i) t i) 0
    (∑ i : Fin n,
        deriv (fun s : ℝ =>
          ψ (Φ (y + s • e i) t) * t * deriv (Φ (y + s • e i)) t * dyPhi (y + s • e i) t i) 0)
      + deriv (fun τ : ℝ =>
          -(1 / 2 : ℝ) * ψ (Φ y τ) * τ * ∑ i : Fin n, (dyPhi y τ i) ^ 2) t
      = -ψ (Φ y t) * t * (deriv (Φ y) t - ∑ i : Fin n, dyyPhi i) * deriv (Φ y) t
        + ψ (Φ y t) * t * (deriv (Φ y) t) ^ 2
        - (1 / 2 : ℝ) * deriv ψ (Φ y t) * t * (-deriv (Φ y) t) * (∑ i : Fin n, (dyPhi y t i) ^ 2)
        - (1 / 2 : ℝ) * ψ (Φ y t) * (∑ i : Fin n, (dyPhi y t i) ^ 2) := by
  intro e dyPhi dyyPhi
  set F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := Function.uncurry Φ
  have hF_diff : Differentiable ℝ F := hΦ.differentiable two_ne_zero
  have hDF_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hΦ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h_symm : IsSymmSndFDerivAt ℝ F (y, t) :=
    hΦ.contDiffAt.isSymmSndFDerivAt (by simp)
  set vt : EuclideanSpace ℝ (Fin n) × ℝ := (0, 1)
  let vi : Fin n → EuclideanSpace ℝ (Fin n) × ℝ := fun i => (e i, 0)
  have h_dt_eq : ∀ x : EuclideanSpace ℝ (Fin n), deriv (Φ x) t = fderiv ℝ F (x, t) vt := by
    intro x
    have hc : HasDerivAt (fun τ : ℝ => (x, τ)) vt t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hd : HasDerivAt (Φ x) (fderiv ℝ F (x, t) vt) t :=
      hasDerivAt_comp_fderiv (hF_diff (x, t)).hasFDerivAt hc rfl
    exact hd.deriv
  have h_dy_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ) (i : Fin n),
      dyPhi x τ i = fderiv ℝ F (x, τ) (vi i) := by
    intro x τ i
    have hc : HasDerivAt (fun s : ℝ => (x + s • e i, τ)) (vi i) 0 :=
      (hasDerivAt_translate_dir x (e i)).prodMk (hasDerivAt_const (0 : ℝ) τ)
    have hd : HasDerivAt (fun s : ℝ => Φ (x + s • e i) τ) (fderiv ℝ F (x, τ) (vi i)) 0 :=
      hasDerivAt_comp_fderiv (hF_diff (x, τ)).hasFDerivAt hc (by simp)
    exact hd.deriv
  have h_curve_i : ∀ i : Fin n, HasDerivAt (fun s : ℝ => (y + s • e i, t)) (vi i) 0 :=
    fun i => (hasDerivAt_translate_dir y (e i)).prodMk (hasDerivAt_const (0 : ℝ) t)
  have h_curve_t : HasDerivAt (fun τ : ℝ => (y, τ)) vt t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  have h_dy_dt : ∀ i : Fin n,
      HasDerivAt (fun s : ℝ => deriv (Φ (y + s • e i)) t)
        (fderiv ℝ (fderiv ℝ F) (y, t) (vi i) vt) 0 := by
    intro i
    have heval : HasFDerivAt (fun L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ => L vt)
        (ContinuousLinearMap.apply ℝ ℝ vt) (fderiv ℝ F (y, t)) :=
      (ContinuousLinearMap.apply ℝ ℝ vt).hasFDerivAt
    have hcompF : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ F z vt)
        ((ContinuousLinearMap.apply ℝ ℝ vt).comp (fderiv ℝ (fderiv ℝ F) (y, t))) (y, t) :=
      heval.comp (y, t) (hDF_diff (y, t)).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ F (y + s • e i, t) vt)
        (fderiv ℝ (fderiv ℝ F) (y, t) (vi i) vt) 0 :=
      hasDerivAt_comp_fderiv hcompF (h_curve_i i) (by simp)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => h_dt_eq (y + s • e i))
  have h_dyy : ∀ i : Fin n,
      HasDerivAt (fun s : ℝ => dyPhi (y + s • e i) t i)
        (fderiv ℝ (fderiv ℝ F) (y, t) (vi i) (vi i)) 0 := by
    intro i
    have heval : HasFDerivAt (fun L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ => L (vi i))
        (ContinuousLinearMap.apply ℝ ℝ (vi i)) (fderiv ℝ F (y, t)) :=
      (ContinuousLinearMap.apply ℝ ℝ (vi i)).hasFDerivAt
    have hcompF : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ F z (vi i))
        ((ContinuousLinearMap.apply ℝ ℝ (vi i)).comp (fderiv ℝ (fderiv ℝ F) (y, t))) (y, t) :=
      heval.comp (y, t) (hDF_diff (y, t)).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ F (y + s • e i, t) (vi i))
        (fderiv ℝ (fderiv ℝ F) (y, t) (vi i) (vi i)) 0 :=
      hasDerivAt_comp_fderiv hcompF (h_curve_i i) (by simp)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => h_dy_eq (y + s • e i) t i)
  have h_dt_dy : ∀ i : Fin n,
      HasDerivAt (fun τ : ℝ => dyPhi y τ i)
        (fderiv ℝ (fderiv ℝ F) (y, t) vt (vi i)) t := by
    intro i
    have heval : HasFDerivAt (fun L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ => L (vi i))
        (ContinuousLinearMap.apply ℝ ℝ (vi i)) (fderiv ℝ F (y, t)) :=
      (ContinuousLinearMap.apply ℝ ℝ (vi i)).hasFDerivAt
    have hcompF : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ F z (vi i))
        ((ContinuousLinearMap.apply ℝ ℝ (vi i)).comp (fderiv ℝ (fderiv ℝ F) (y, t))) (y, t) :=
      heval.comp (y, t) (hDF_diff (y, t)).hasFDerivAt
    have h1 : HasDerivAt (fun τ : ℝ => fderiv ℝ F (y, τ) (vi i))
        (fderiv ℝ (fderiv ℝ F) (y, t) vt (vi i)) t :=
      hasDerivAt_comp_fderiv hcompF h_curve_t rfl
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => h_dy_eq y τ i)
  have hP : ∀ i : Fin n,
      deriv (fun s : ℝ =>
        ψ (Φ (y + s • e i) t) * t * deriv (Φ (y + s • e i)) t * dyPhi (y + s • e i) t i) 0
      = deriv ψ (Φ y t) * dyPhi y t i * t * deriv (Φ y) t * dyPhi y t i
        + ψ (Φ y t) * t * (fderiv ℝ (fderiv ℝ F) (y, t) (vi i) vt) * dyPhi y t i
        + ψ (Φ y t) * t * deriv (Φ y) t * dyyPhi i := by
    intro i
    have hPhi_i : HasDerivAt (fun s : ℝ => Φ (y + s • e i) t) (dyPhi y t i) 0 := by
      rw [h_dy_eq y t i]
      exact hasDerivAt_comp_fderiv (hF_diff (y, t)).hasFDerivAt (h_curve_i i) (by simp)
    have hpsi_i : HasDerivAt (fun s : ℝ => ψ (Φ (y + s • e i) t))
        (deriv ψ (Φ y t) * dyPhi y t i) 0 :=
      hasDerivAt_comp_1d hψ.hasDerivAt hPhi_i (by simp)
    have hdyy_i : HasDerivAt (fun s : ℝ => dyPhi (y + s • e i) t i) (dyyPhi i) 0 := by
      have heq : dyyPhi i = fderiv ℝ (fderiv ℝ F) (y, t) (vi i) (vi i) := (h_dyy i).deriv
      rw [heq]
      exact h_dyy i
    have hprod := ((hpsi_i.mul_const t).fun_mul (h_dy_dt i)).fun_mul hdyy_i
    rw [hprod.deriv]
    simp only [zero_smul, add_zero]
    ring
  have hQ :
      deriv (fun τ : ℝ => -(1 / 2 : ℝ) * ψ (Φ y τ) * τ * ∑ i : Fin n, (dyPhi y τ i) ^ 2) t
      = -(1 / 2 : ℝ) * deriv ψ (Φ y t) * deriv (Φ y) t * t * (∑ i : Fin n, (dyPhi y t i) ^ 2)
        - (1 / 2 : ℝ) * ψ (Φ y t) * (∑ i : Fin n, (dyPhi y t i) ^ 2)
        - (1 / 2 : ℝ) * ψ (Φ y t) * t *
            (∑ i : Fin n, 2 * dyPhi y t i * (fderiv ℝ (fderiv ℝ F) (y, t) vt (vi i))) := by
    have hPhi_t : HasDerivAt (Φ y) (deriv (Φ y) t) t := by
      rw [h_dt_eq y]
      exact hasDerivAt_comp_fderiv (hF_diff (y, t)).hasFDerivAt h_curve_t rfl
    have hpsi_t : HasDerivAt (fun τ : ℝ => ψ (Φ y τ)) (deriv ψ (Φ y t) * deriv (Φ y) t) t :=
      hasDerivAt_comp_1d hψ.hasDerivAt hPhi_t rfl
    have hid_t : HasDerivAt (fun τ : ℝ => τ) 1 t := hasDerivAt_id t
    have hfac12 := (hpsi_t.const_mul (-(1 / 2 : ℝ))).fun_mul hid_t
    have hsum : HasDerivAt (fun τ : ℝ => ∑ i : Fin n, (dyPhi y τ i) ^ 2)
        (∑ i : Fin n, 2 * dyPhi y t i * (fderiv ℝ (fderiv ℝ F) (y, t) vt (vi i))) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      convert (h_dt_dy i).fun_pow 2 using 1
      push_cast
      ring
    have hprod := hfac12.fun_mul hsum
    rw [hprod.deriv]
    ring
  rw [Finset.sum_congr rfl fun i _ => hP i, hQ]
  exact rellich_divergence_jet_identity t (ψ (Φ y t)) (deriv ψ (Φ y t)) (deriv (Φ y) t)
    (dyPhi y t) dyyPhi
    (fun i => fderiv ℝ (fderiv ℝ F) (y, t) (vi i) vt)
    (fun i => fderiv ℝ (fderiv ℝ F) (y, t) vt (vi i))
    (fun i => h_symm.eq (vi i) vt)

/-- Companion calculus Rellich-divergence identity written directly with the Hilbert-space
spatial gradient norm `‖∇ (fun x => Φ x t) y‖ ^ 2`. -/
theorem rellich_divergence_deriv_gradient_norm_identity {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ψ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hψ : DifferentiableAt ℝ ψ (Φ y t)) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i (1 : ℝ)
    let dyPhi : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ :=
      fun x τ i => deriv (fun s : ℝ => Φ (x + s • e i) τ) 0
    let dyyPhi : Fin n → ℝ :=
      fun i => deriv (fun s : ℝ => dyPhi (y + s • e i) t i) 0
    (∑ i : Fin n,
        deriv (fun s : ℝ =>
          ψ (Φ (y + s • e i) t) * t * deriv (Φ (y + s • e i)) t * dyPhi (y + s • e i) t i) 0)
      + deriv (fun τ : ℝ =>
          -(1 / 2 : ℝ) * ψ (Φ y τ) * τ * ‖∇ (fun x => Φ x τ) y‖ ^ 2) t
      = -ψ (Φ y t) * t * (deriv (Φ y) t - ∑ i : Fin n, dyyPhi i) * deriv (Φ y) t
        + ψ (Φ y t) * t * (deriv (Φ y) t) ^ 2
        - (1 / 2 : ℝ) * deriv ψ (Φ y t) * t * (-deriv (Φ y) t) * ‖∇ (fun x => Φ x t) y‖ ^ 2
        - (1 / 2 : ℝ) * ψ (Φ y t) * ‖∇ (fun x => Φ x t) y‖ ^ 2 := by
  intro e dyPhi dyyPhi
  have hdiff_y : ∀ τ : ℝ, DifferentiableAt ℝ (fun x => Φ x τ) y := by
    intro τ
    have hF : Differentiable ℝ (Function.uncurry Φ) := hΦ.differentiable two_ne_zero
    have hinl : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin n) => (x, τ)) y :=
      differentiableAt_id.prodMk (differentiableAt_const τ)
    exact (hF (y, τ)).comp y hinl
  have hgrad_eq : ∀ τ : ℝ, ‖∇ (fun x => Φ x τ) y‖ ^ 2 = ∑ i : Fin n, (dyPhi y τ i) ^ 2 :=
    fun τ => gradient_norm_sq_eq_sum_coord_deriv_sq (fun x => Φ x τ) y (hdiff_y τ)
  have hcongr : (fun τ : ℝ => -(1 / 2 : ℝ) * ψ (Φ y τ) * τ * ‖∇ (fun x => Φ x τ) y‖ ^ 2) =
      (fun τ : ℝ => -(1 / 2 : ℝ) * ψ (Φ y τ) * τ * ∑ i : Fin n, (dyPhi y τ i) ^ 2) := by
    ext τ
    rw [hgrad_eq τ]
  rw [hcongr, hgrad_eq t]
  exact rellich_divergence_deriv_identity Φ ψ y t hΦ hψ

/-! ## 3. Young's Inequality Quartic Collar Absorption & `Lambda_grad` Bound (`eqs. (3.1), (3.9)–(3.11)`) -/

/-- **Pointwise Young Inequality on the Collar `(κ, 2κ)`:**
For `s ∈ (κ, 2κ)`, `t ≥ 0`, and `κ > 0`,
`((s - κ) / κ²) t (-dtPhi) gradSq ≤ (1/2) ψ_{(2)}(κ, s) t dtPhi² + (1/(2κ²)) t gradSq²`. -/
theorem collar_young_quartic_pointwise {kappa s t dtPhi gradSq : ℝ}
    (hk : 0 < kappa) (ht : 0 ≤ t) (hs : s ∈ Set.Ioo kappa (2 * kappa)) :
    ((s - kappa) / kappa ^ 2) * t * (-dtPhi) * gradSq
      ≤ (1 / 2 : ℝ) * psi2 kappa s * t * dtPhi ^ 2 + (1 / (2 * kappa ^ 2)) * t * gradSq ^ 2 := by
  rw [psi2_eq_on_collar hs]
  have hk_ne : kappa ≠ 0 := hk.ne'
  suffices h : 0 ≤ (t / (2 * kappa ^ 2)) * ((s - kappa) * (-dtPhi) - gradSq) ^ 2 by
    have hid :
        (1 / 2 : ℝ) * ((s - kappa) / kappa) ^ 2 * t * dtPhi ^ 2
          + (1 / (2 * kappa ^ 2)) * t * gradSq ^ 2
          - ((s - kappa) / kappa ^ 2) * t * (-dtPhi) * gradSq
        = (t / (2 * kappa ^ 2)) * ((s - kappa) * (-dtPhi) - gradSq) ^ 2 := by
      field_simp
      ring
    linarith
  positivity

/-- Global pointwise `psi2Deriv` Young inequality valid at all real values `s: ℝ` (`t ≥ 0, κ > 0`). -/
theorem psi2Deriv_young_quartic_pointwise {kappa s t dtPhi gradSq : ℝ}
    (hk : 0 < kappa) (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * psi2Deriv kappa s * t * (-dtPhi) * gradSq
      ≤ (1 / 2 : ℝ) * psi2 kappa s * t * dtPhi ^ 2
        + (if kappa < s ∧ s < 2 * kappa then (1 / (2 * kappa ^ 2)) * t * gradSq ^ 2 else 0) := by
  unfold psi2Deriv
  split_ifs with hs
  · have hcol : (1 / 2 : ℝ) * (2 * (s - kappa) / kappa ^ 2) * t * (-dtPhi) * gradSq
        = ((s - kappa) / kappa ^ 2) * t * (-dtPhi) * gradSq := by ring
    rw [hcol]
    exact collar_young_quartic_pointwise hk ht ⟨hs.1, hs.2⟩
  · simp only [mul_zero, zero_mul, add_zero]
    have hpsi := (psi2_bounds kappa s).1
    positivity

/-- Pointwise `Lambda_grad` domination on the collar `(κ, 2κ)`:
if `(t * gradSq) / s² ≤ Lambda_grad` and `gradSq ≥ 0` on `s ∈ (κ, 2κ)`, then
`t * gradSq² ≤ 4 * κ² * Lambda_grad * gradSq`. -/
theorem collar_quartic_le_four_lambda_grad_pointwise {kappa s t gradSq Lambda_grad : ℝ}
    (hk : 0 < kappa) (hgrad : 0 ≤ gradSq) (hLam : 0 ≤ Lambda_grad)
    (hs : s ∈ Set.Ioo kappa (2 * kappa))
    (hratio : (t * gradSq) / s ^ 2 ≤ Lambda_grad) :
    t * gradSq ^ 2 ≤ 4 * kappa ^ 2 * Lambda_grad * gradSq := by
  have hs_pos : 0 < s := lt_trans hk hs.1
  have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  have ht_grad : t * gradSq ≤ Lambda_grad * s ^ 2 := (div_le_iff₀ hs_sq_pos).1 hratio
  have hs_sq_le : s ^ 2 ≤ 4 * kappa ^ 2 := by nlinarith [hs.1, hs.2]
  have h1 : t * gradSq ≤ 4 * kappa ^ 2 * Lambda_grad := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 hgrad
  calc
    t * gradSq ^ 2 = (t * gradSq) * gradSq := by ring
    _ ≤ 4 * kappa ^ 2 * Lambda_grad * gradSq := h2

/-- **Unit-Constant Collar Dirichlet Bound:**
Whenever a space-time field `Φ` satisfies the convex-ramp dissipation identity
`∫_{κ < Φ < 2κ} ‖∇Φ‖² = ∫ w * min(max(Φ - κ, 0), κ)` with `w ≥ 0` and total source budget `∫ w ≤ m`,
one has `∫_{κ < Φ < 2κ} ‖∇Φ‖² ≤ κ m` with unit constant `1`. -/
theorem collar_dirichlet_bound_of_ramp_identity {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (Φ gradNormSq w : α → ℝ) {kappa m : ℝ}
    (hk : 0 < kappa)
    (hw_nonneg : ∀ᵐ p ∂ν, 0 ≤ w p)
    (hw_int : Integrable w ν)
    (hw_ramp_int : Integrable (fun p => w p * min (max (Φ p - kappa) 0) kappa) ν)
    (hw_mass : ∫ p, w p ∂ν ≤ m)
    (hdiss : (∫ p in {p | kappa < Φ p ∧ Φ p < 2 * kappa}, gradNormSq p ∂μ) =
        ∫ p, w p * min (max (Φ p - kappa) 0) kappa ∂ν) :
    (∫ p in {p | kappa < Φ p ∧ Φ p < 2 * kappa}, gradNormSq p ∂μ) ≤ kappa * m := by
  rw [hdiss]
  have hle : (∫ p, w p * min (max (Φ p - kappa) 0) kappa ∂ν) ≤ ∫ p, w p * kappa ∂ν := by
    refine integral_mono_ae hw_ramp_int (hw_int.mul_const kappa) ?_
    filter_upwards [hw_nonneg] with p hp
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hp
  rw [integral_mul_const] at hle
  nlinarith

/-- Source-term domination `I_src^{(2)} ≤ I_src^{prior}`,
derived unconditionally from `Psi2 κ s ≤ Psi1_linear κ s` (`s ≥ 0, κ > 0`). -/
theorem source_integral_Psi2_le_Psi1_linear {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (Φ neg_t_dw_pos : α → ℝ) {kappa : ℝ} (hk : 0 < kappa)
    (hΦ_nonneg : ∀ᵐ p ∂ν, 0 ≤ Φ p)
    (hdw_nonneg : ∀ᵐ p ∂ν, 0 ≤ neg_t_dw_pos p)
    (hint2 : Integrable (fun p => neg_t_dw_pos p * Psi2 kappa (Φ p)) ν)
    (hint1 : Integrable (fun p => neg_t_dw_pos p * Psi1_linear kappa (Φ p)) ν) :
    (∫ p, neg_t_dw_pos p * Psi2 kappa (Φ p) ∂ν) ≤
      ∫ p, neg_t_dw_pos p * Psi1_linear kappa (Φ p) ∂ν := by
  refine integral_mono_ae hint2 hint1 ?_
  filter_upwards [hΦ_nonneg, hdw_nonneg] with p hΦp hdwp
  exact mul_le_mul_of_nonneg_left (Psi2_le_Psi1_linear hk hΦp) hdwp

/-- **Measure-Theoretic Young Quartic Collar Absorption & `Lambda_grad` Theorem:**
Given any space-time measure `μ`, fields `Φ, t, dtPhi, gradNormSq: α → ℝ`, collar set
`collar:= {p | κ < Φ p ∧ Φ p < 2κ}`, quadratic-ramp Rellich inequality, and unit-constant collar
Dirichlet bound `∫_{collar} gradNormSq ≤ κ m` (`eq. (3.1)`), one has unconditionally:
1. `κ * m * Q_gt_2kappa ≤ 2 * I_src_2 + I_quart` (`eq. (3.9)`),
2. `I_quart ≤ 4 * Lambda_grad * κ * m` (`eq. (3.11a)`), and
3. `κ * m * Q_gt_2kappa ≤ 2 * I_src_2 + 4 * Lambda_grad * κ * m` (`eq. (3.11b)`). -/
theorem quadratic_ramp_quartic_collar_absorption {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Φ t dtPhi gradNormSq : α → ℝ)
    {kappa m Q_gt_2kappa I_src_2 Lambda_grad : ℝ}
    (hk : 0 < kappa)
    (ht_nonneg : ∀ᵐ p ∂μ, 0 ≤ t p)
    (hgrad_nonneg : ∀ᵐ p ∂μ, 0 ≤ gradNormSq p)
    (hLam_nonneg : 0 ≤ Lambda_grad)
    (hcollar_meas : MeasurableSet {p | kappa < Φ p ∧ Φ p < 2 * kappa})
    (hL2_int : Integrable (fun p => psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2) μ)
    (hcol_int : IntegrableOn
      (fun p => ((Φ p - kappa) / kappa ^ 2) * t p * (-dtPhi p) * gradNormSq p)
      {p | kappa < Φ p ∧ Φ p < 2 * kappa} μ)
    (hquart_int : IntegrableOn (fun p => t p * (gradNormSq p) ^ 2)
      {p | kappa < Φ p ∧ Φ p < 2 * kappa} μ)
    (hdir_int : IntegrableOn gradNormSq {p | kappa < Φ p ∧ Φ p < 2 * kappa} μ)
    (hQ_le_L2 : kappa * m * Q_gt_2kappa ≤
      ∫ p, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ)
    (hRellich : (∫ p, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ) ≤
      I_src_2 + ∫ p in {p | kappa < Φ p ∧ Φ p < 2 * kappa},
        ((Φ p - kappa) / kappa ^ 2) * t p * (-dtPhi p) * gradNormSq p ∂μ)
    (hDirichlet : (∫ p in {p | kappa < Φ p ∧ Φ p < 2 * kappa}, gradNormSq p ∂μ) ≤ kappa * m)
    (hLambda : ∀ p ∈ {p | kappa < Φ p ∧ Φ p < 2 * kappa},
      (t p * gradNormSq p) / (Φ p) ^ 2 ≤ Lambda_grad) :
    let collar := {p | kappa < Φ p ∧ Φ p < 2 * kappa}
    let I_quart := (1 / kappa ^ 2) * ∫ p in collar, t p * (gradNormSq p) ^ 2 ∂μ
    kappa * m * Q_gt_2kappa ≤ 2 * I_src_2 + I_quart ∧
      I_quart ≤ 4 * Lambda_grad * kappa * m ∧
      kappa * m * Q_gt_2kappa ≤ 2 * I_src_2 + 4 * Lambda_grad * kappa * m := by
  intro collar I_quart
  have hL2_nonneg : 0 ≤ᵐ[μ] fun p => psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 := by
    filter_upwards [ht_nonneg] with p htp
    have hpsi := (psi2_bounds kappa (Φ p)).1
    positivity
  have hL2_col_int : IntegrableOn (fun p => psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2) collar μ :=
    hL2_int.integrableOn
  have hyoung_int : IntegrableOn
      (fun p => (1 / 2 : ℝ) * (psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2) +
        (1 / (2 * kappa ^ 2)) * (t p * (gradNormSq p) ^ 2)) collar μ :=
    (hL2_col_int.const_mul (1 / 2 : ℝ)).add (hquart_int.const_mul (1 / (2 * kappa ^ 2)))
  have hcol_le :
      (∫ p in collar, ((Φ p - kappa) / kappa ^ 2) * t p * (-dtPhi p) * gradNormSq p ∂μ) ≤
        (1 / 2 : ℝ) * (∫ p in collar, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ) +
        (1 / (2 * kappa ^ 2)) * (∫ p in collar, t p * (gradNormSq p) ^ 2 ∂μ) := by
    have hmono :
        (∫ p in collar, ((Φ p - kappa) / kappa ^ 2) * t p * (-dtPhi p) * gradNormSq p ∂μ) ≤
          ∫ p in collar, ((1 / 2 : ℝ) * (psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2) +
            (1 / (2 * kappa ^ 2)) * (t p * (gradNormSq p) ^ 2)) ∂μ := by
      refine setIntegral_mono_ae_restrict hcol_int hyoung_int ?_
      filter_upwards [ae_restrict_of_ae ht_nonneg, ae_restrict_mem hcollar_meas] with p htp hp
      have hy := collar_young_quartic_pointwise (dtPhi := dtPhi p) (gradSq := gradNormSq p)
        hk htp ⟨hp.1, hp.2⟩
      linarith
    rw [integral_add (hL2_col_int.const_mul _) (hquart_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hset_le_global :
      (∫ p in collar, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ) ≤
        ∫ p, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ :=
    setIntegral_le_integral hL2_int hL2_nonneg
  have hquart_half :
      (1 / (2 * kappa ^ 2)) * (∫ p in collar, t p * (gradNormSq p) ^ 2 ∂μ) =
        (1 / 2 : ℝ) * I_quart := by
    dsimp [I_quart]
    ring
  have hL2_absorbed :
      (∫ p, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ) ≤ 2 * I_src_2 + I_quart := by
    linarith [hRellich, hcol_le, hset_le_global, hquart_half]
  have hpart1 : kappa * m * Q_gt_2kappa ≤ 2 * I_src_2 + I_quart :=
    hQ_le_L2.trans hL2_absorbed
  have hquart_le_dir :
      (∫ p in collar, t p * (gradNormSq p) ^ 2 ∂μ) ≤
        (4 * kappa ^ 2 * Lambda_grad) * (∫ p in collar, gradNormSq p ∂μ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hquart_int (hdir_int.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae hgrad_nonneg, ae_restrict_mem hcollar_meas] with p hgp hp
    exact collar_quartic_le_four_lambda_grad_pointwise hk hgp hLam_nonneg ⟨hp.1, hp.2⟩
      (hLambda p hp)
  have hpart2 : I_quart ≤ 4 * Lambda_grad * kappa * m := by
    dsimp [I_quart]
    have hk2_pos : 0 < kappa ^ 2 := sq_pos_of_pos hk
    have h1 : (1 / kappa ^ 2) * (∫ p in collar, t p * (gradNormSq p) ^ 2 ∂μ) ≤
        (1 / kappa ^ 2) * ((4 * kappa ^ 2 * Lambda_grad) * (∫ p in collar, gradNormSq p ∂μ)) :=
      mul_le_mul_of_nonneg_left hquart_le_dir (by positivity)
    have h2 : (1 / kappa ^ 2) * ((4 * kappa ^ 2 * Lambda_grad) * (∫ p in collar, gradNormSq p ∂μ)) =
        4 * Lambda_grad * (∫ p in collar, gradNormSq p ∂μ) := by
      field_simp [hk.ne']
    have h3 : 4 * Lambda_grad * (∫ p in collar, gradNormSq p ∂μ) ≤ 4 * Lambda_grad * (kappa * m) :=
      mul_le_mul_of_nonneg_left hDirichlet (by positivity)
    linarith
  exact ⟨hpart1, hpart2, by linarith⟩

/-- Concrete Euclidean space-time specialization of `quadratic_ramp_quartic_collar_absorption` on
`EuclideanSpace ℝ (Fin n) × ℝ` with `‖∇_y Φ(y, t)‖⁴ = (‖∇_y Φ(y, t)‖²)²` (`eqs. (3.9) & (3.11)`). -/
theorem euclidean_quartic_collar_absorption {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × ℝ))
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {kappa m Q_gt_2kappa I_src_2 Lambda_grad : ℝ}
    (hk : 0 < kappa)
    (ht_nonneg : ∀ᵐ p ∂μ, 0 ≤ p.2)
    (hLam_nonneg : 0 ≤ Lambda_grad)
    (hcollar_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℝ |
      kappa < Φ p.1 p.2 ∧ Φ p.1 p.2 < 2 * kappa})
    (hL2_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        psi2 kappa (Φ p.1 p.2) * p.2 * (deriv (Φ p.1) p.2) ^ 2) μ)
    (hcol_int : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        ((Φ p.1 p.2 - kappa) / kappa ^ 2) * p.2 * (-deriv (Φ p.1) p.2) *
          ‖∇ (fun y => Φ y p.2) p.1‖ ^ 2)
      {p | kappa < Φ p.1 p.2 ∧ Φ p.1 p.2 < 2 * kappa} μ)
    (hquart_int : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 * ‖∇ (fun y => Φ y p.2) p.1‖ ^ 4)
      {p | kappa < Φ p.1 p.2 ∧ Φ p.1 p.2 < 2 * kappa} μ)
    (hdir_int : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ‖∇ (fun y => Φ y p.2) p.1‖ ^ 2)
      {p | kappa < Φ p.1 p.2 ∧ Φ p.1 p.2 < 2 * kappa} μ)
    (hQ_le_L2 : kappa * m * Q_gt_2kappa ≤
      ∫ p, psi2 kappa (Φ p.1 p.2) * p.2 * (deriv (Φ p.1) p.2) ^ 2 ∂μ)
    (hRellich : (∫ p, psi2 kappa (Φ p.1 p.2) * p.2 * (deriv (Φ p.1) p.2) ^ 2 ∂μ) ≤
      I_src_2 + ∫ p in {p | kappa < Φ p.1 p.2 ∧ Φ p.1 p.2 < 2 * kappa},
        ((Φ p.1 p.2 - kappa) / kappa ^ 2) * p.2 * (-deriv (Φ p.1) p.2) *
          ‖∇ (fun y => Φ y p.2) p.1‖ ^ 2 ∂μ)
    (hDirichlet : (∫ p in {p | kappa < Φ p.1 p.2 ∧ Φ p.1 p.2 < 2 * kappa},
        ‖∇ (fun y => Φ y p.2) p.1‖ ^ 2 ∂μ) ≤ kappa * m)
    (hLambda : ∀ p ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ |
        kappa < Φ p.1 p.2 ∧ Φ p.1 p.2 < 2 * kappa},
      (p.2 * ‖∇ (fun y => Φ y p.2) p.1‖ ^ 2) / (Φ p.1 p.2) ^ 2 ≤ Lambda_grad) :
    let collar := {p : EuclideanSpace ℝ (Fin n) × ℝ |
      kappa < Φ p.1 p.2 ∧ Φ p.1 p.2 < 2 * kappa}
    let I_quart := (1 / kappa ^ 2) * ∫ p in collar, p.2 * ‖∇ (fun y => Φ y p.2) p.1‖ ^ 4 ∂μ
    kappa * m * Q_gt_2kappa ≤ 2 * I_src_2 + I_quart ∧
      I_quart ≤ 4 * Lambda_grad * kappa * m ∧
      kappa * m * Q_gt_2kappa ≤ 2 * I_src_2 + 4 * Lambda_grad * kappa * m := by
  have hpow4 : (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 * (‖∇ (fun y => Φ y p.2) p.1‖ ^ 2) ^ 2)
      = (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 * ‖∇ (fun y => Φ y p.2) p.1‖ ^ 4) := by
    ext p
    ring
  simpa only [hpow4] using
    quadratic_ramp_quartic_collar_absorption μ
      (fun p => Φ p.1 p.2) (fun p => p.2) (fun p => deriv (Φ p.1) p.2)
      (fun p => ‖∇ (fun y => Φ y p.2) p.1‖ ^ 2)
      hk ht_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hLam_nonneg
      hcollar_meas hL2_int hcol_int (by simpa only [hpow4] using hquart_int)
      hdir_int hQ_le_L2 hRellich hDirichlet hLambda

/-! ## 4. Conditional `o(log n)` & `o(√n log n)` Synthesis (`β < 3` Global, `β < 2` Single-Octave) -/

/-- Asymptotic helper: `(log n) ^ γ → 0` as `n → ∞` (`n: ℕ`) whenever `γ < 0`. -/
theorem tendsto_log_nat_rpow_neg {γ : ℝ} (hγ : γ < 0) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ γ) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun x : ℝ => x ^ γ) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.2 hγ)
  exact hpow.comp hlog

/-- Transfer from `h_n = o(log n)` to `c_n = o(√n log n)` under the ball-to-heat comparison inequality
`c_n ≤ C_A √n h_n` (`Stein 1982`). -/
theorem tendsto_ball_maximal_sublog_of_heat {h c : ℕ → ℝ} {C_A : ℝ}
    (hh_nonneg : ∀ n, 0 ≤ h n)
    (hc_nonneg : ∀ n, 0 ≤ c n)
    (hc_le : ∀ n, c n ≤ C_A * Real.sqrt (n : ℝ) * h n)
    (hh_tendsto : Tendsto (fun n : ℕ => h n / Real.log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => c n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) := by
  set C' : ℝ := max C_A 0
  have hupper_tendsto :
      Tendsto (fun n : ℕ => C' * (h n / Real.log (n : ℝ))) atTop (nhds 0) := by
    simpa [mul_zero] using hh_tendsto.const_mul C'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hcn := hc_nonneg n
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h1 : c n ≤ C' * Real.sqrt (n : ℝ) * h n := by
      calc
        c n ≤ C_A * Real.sqrt (n : ℝ) * h n := hc_le n
        _ ≤ C' * Real.sqrt (n : ℝ) * h n := by
          have hprod : 0 ≤ Real.sqrt (n : ℝ) * h n := mul_nonneg hsqrt.le (hh_nonneg n)
          have hC : C_A ≤ C' := le_max_left _ _
          nlinarith
    have hdenom : 0 < Real.sqrt (n : ℝ) * Real.log (n : ℝ) := mul_pos hsqrt hlog
    rw [div_le_iff₀ hdenom]
    calc
      c n ≤ C' * Real.sqrt (n : ℝ) * h n := h1
      _ = C' * (h n / Real.log (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
        field_simp [hlog.ne']

/-- **Global `β < 3` Synthesis:**
Combining the global quartic-absorption bound `(3.11)` with the log-time cube-root Tauberian bound
`h_n ≤ 16 + 4 Q_n^{1/3}`,
if `I_src^{(2)} ≤ C₁ (log n)^β κ m` and `Λ_grad ≤ C₂ (log n)^β` with `0 ≤ β < 3`, then
`h_n / log n → 0` as `n → ∞`. -/
theorem global_quartic_sublog_tendsto_heat
    {h Q I_src2 Lambda_grad kappa m : ℕ → ℝ} {C₁ C₂ β : ℝ}
    (hh_nonneg : ∀ n, 0 ≤ h n)
    (hQ_nonneg : ∀ n, 0 ≤ Q n)
    (hkappa_pos : ∀ n, 0 < kappa n)
    (hm_pos : ∀ n, 0 < m n)
    (hβ₀ : 0 ≤ β) (hβ₃ : β < 3)
    (hh_cubic : ∀ n, h n ≤ 16 + 4 * (Q n) ^ (1 / 3 : ℝ))
    (h_rellich : ∀ n, kappa n * m n * Q n ≤
      2 * I_src2 n + 4 * Lambda_grad n * kappa n * m n)
    (h_src : ∀ n, I_src2 n ≤ C₁ * (Real.log (n : ℝ)) ^ β * kappa n * m n)
    (h_lam : ∀ n, Lambda_grad n ≤ C₂ * (Real.log (n : ℝ)) ^ β) :
    Tendsto (fun n : ℕ => h n / Real.log (n : ℝ)) atTop (nhds 0) := by
  have _ := hβ₀
  set K : ℝ := max (2 * C₁ + 4 * C₂) 0
  have hK_nonneg : 0 ≤ K := le_max_right _ _
  have ht1 : Tendsto (fun n : ℕ => 16 * (Real.log (n : ℝ)) ^ (-1 : ℝ)) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_log_nat_rpow_neg (by norm_num : (-1 : ℝ) < 0)).const_mul 16
  have ht2 : Tendsto
      (fun n : ℕ => (4 * K ^ (1 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ (β / 3 - 1))
      atTop (nhds 0) := by
    have hexp : β / 3 - 1 < 0 := by linarith
    simpa [mul_zero] using (tendsto_log_nat_rpow_neg hexp).const_mul (4 * K ^ (1 / 3 : ℝ))
  have hupper : Tendsto
      (fun n : ℕ => 16 * (Real.log (n : ℝ)) ^ (-1 : ℝ) +
        (4 * K ^ (1 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ (β / 3 - 1))
      atTop (nhds 0) := by
    simpa using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact div_nonneg (hh_nonneg n) hlog.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    set L : ℝ := Real.log (n : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hkm_pos : 0 < kappa n * m n := mul_pos (hkappa_pos n) (hm_pos n)
    have hLβ_nonneg : 0 ≤ L ^ β := Real.rpow_nonneg hL_pos.le β
    have hQ_bound : Q n ≤ K * L ^ β := by
      have h1 : kappa n * m n * Q n ≤ (2 * C₁ + 4 * C₂) * L ^ β * (kappa n * m n) := by
        have hs := h_src n
        have hl := mul_le_mul_of_nonneg_right (h_lam n) hkm_pos.le
        linarith [h_rellich n]
      have h2 : Q n ≤ (2 * C₁ + 4 * C₂) * L ^ β := by
        nlinarith
      have hK_le : 2 * C₁ + 4 * C₂ ≤ K := le_max_left _ _
      nlinarith
    have hQ_rpow : (Q n) ^ (1 / 3 : ℝ) ≤ K ^ (1 / 3 : ℝ) * L ^ (β / 3) := by
      calc
        (Q n) ^ (1 / 3 : ℝ) ≤ (K * L ^ β) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (hQ_nonneg n) hQ_bound (by positivity)
        _ = K ^ (1 / 3 : ℝ) * (L ^ β) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow hK_nonneg hLβ_nonneg
        _ = K ^ (1 / 3 : ℝ) * L ^ (β / 3) := by
          rw [← Real.rpow_mul hL_pos.le]
          ring_nf
    have hh_le : h n ≤ 16 + 4 * K ^ (1 / 3 : ℝ) * L ^ (β / 3) := by
      linarith [hh_cubic n, hQ_rpow]
    calc
      h n / L ≤ (16 + 4 * K ^ (1 / 3 : ℝ) * L ^ (β / 3)) / L :=
        div_le_div_of_nonneg_right hh_le hL_pos.le
      _ = 16 * (L ^ (-1 : ℝ)) + (4 * K ^ (1 / 3 : ℝ)) * (L ^ (β / 3) * L ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one]
        ring
      _ = 16 * L ^ (-1 : ℝ) + (4 * K ^ (1 / 3 : ℝ)) * L ^ (β / 3 - 1) := by
        rw [← Real.rpow_add hL_pos]
        ring_nf

/-- Combined global `β < 3` synthesis yielding both `h_n / log n → 0` and
`c_n / (√n log n) → 0`. -/
theorem global_quartic_sublog_tendsto_heat_and_ball
    {h c Q I_src2 Lambda_grad kappa m : ℕ → ℝ} {C₁ C₂ C_A β : ℝ}
    (hh_nonneg : ∀ n, 0 ≤ h n)
    (hc_nonneg : ∀ n, 0 ≤ c n)
    (hQ_nonneg : ∀ n, 0 ≤ Q n)
    (hkappa_pos : ∀ n, 0 < kappa n)
    (hm_pos : ∀ n, 0 < m n)
    (hβ₀ : 0 ≤ β) (hβ₃ : β < 3)
    (hh_cubic : ∀ n, h n ≤ 16 + 4 * (Q n) ^ (1 / 3 : ℝ))
    (hc_le : ∀ n, c n ≤ C_A * Real.sqrt (n : ℝ) * h n)
    (h_rellich : ∀ n, kappa n * m n * Q n ≤
      2 * I_src2 n + 4 * Lambda_grad n * kappa n * m n)
    (h_src : ∀ n, I_src2 n ≤ C₁ * (Real.log (n : ℝ)) ^ β * kappa n * m n)
    (h_lam : ∀ n, Lambda_grad n ≤ C₂ * (Real.log (n : ℝ)) ^ β) :
    Tendsto (fun n : ℕ => h n / Real.log (n : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ => c n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) := by
  have hh := global_quartic_sublog_tendsto_heat hh_nonneg hQ_nonneg hkappa_pos hm_pos
    hβ₀ hβ₃ hh_cubic h_rellich h_src h_lam
  exact ⟨hh, tendsto_ball_maximal_sublog_of_heat hh_nonneg hc_nonneg hc_le hh⟩

/-- **Single-Octave `β < 2` Synthesis:**
Under the Naor–Tao scale-localized single-octave cube-root bound
`h_n ≤ C₀ (1 + (log n)^{1/3} Q_{oct, n}^{1/3})`, any single-octave bound
`Q_{oct, n} ≤ C₁ (log n)^β` with `0 ≤ β < 2` forces `h_n / log n → 0` as `n → ∞`. -/
theorem single_octave_sublog_tendsto_heat
    {h Q_oct : ℕ → ℝ} {C₀ C₁ β : ℝ}
    (hh_nonneg : ∀ n, 0 ≤ h n)
    (hQ_nonneg : ∀ n, 0 ≤ Q_oct n)
    (hβ₀ : 0 ≤ β) (hβ₂ : β < 2)
    (hh_oct : ∀ n, h n ≤ C₀ * (1 + (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * (Q_oct n) ^ (1 / 3 : ℝ)))
    (hQ_oct : ∀ n, Q_oct n ≤ C₁ * (Real.log (n : ℝ)) ^ β) :
    Tendsto (fun n : ℕ => h n / Real.log (n : ℝ)) atTop (nhds 0) := by
  have _ := hβ₀
  set K₀ : ℝ := max C₀ 0
  set K₁ : ℝ := max C₁ 0
  have hK₀_nonneg : 0 ≤ K₀ := le_max_right _ _
  have hK₁_nonneg : 0 ≤ K₁ := le_max_right _ _
  have ht1 : Tendsto (fun n : ℕ => K₀ * (Real.log (n : ℝ)) ^ (-1 : ℝ)) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_log_nat_rpow_neg (by norm_num : (-1 : ℝ) < 0)).const_mul K₀
  have ht2 : Tendsto
      (fun n : ℕ => (K₀ * K₁ ^ (1 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ ((1 + β) / 3 - 1))
      atTop (nhds 0) := by
    have hexp : (1 + β) / 3 - 1 < 0 := by linarith
    simpa [mul_zero] using (tendsto_log_nat_rpow_neg hexp).const_mul (K₀ * K₁ ^ (1 / 3 : ℝ))
  have hupper : Tendsto
      (fun n : ℕ => K₀ * (Real.log (n : ℝ)) ^ (-1 : ℝ) +
        (K₀ * K₁ ^ (1 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ ((1 + β) / 3 - 1))
      atTop (nhds 0) := by
    simpa using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact div_nonneg (hh_nonneg n) hlog.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    set L : ℝ := Real.log (n : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hL13_nonneg : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL_pos.le _
    have hLβ_nonneg : 0 ≤ L ^ β := Real.rpow_nonneg hL_pos.le β
    have hQ13_nonneg : 0 ≤ (Q_oct n) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (hQ_nonneg n) _
    have hQ_bound : Q_oct n ≤ K₁ * L ^ β := by
      have h1 := hQ_oct n
      have hK₁ : C₁ ≤ K₁ := le_max_left _ _
      nlinarith
    have hQ_rpow : (Q_oct n) ^ (1 / 3 : ℝ) ≤ K₁ ^ (1 / 3 : ℝ) * L ^ (β / 3) := by
      calc
        (Q_oct n) ^ (1 / 3 : ℝ) ≤ (K₁ * L ^ β) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (hQ_nonneg n) hQ_bound (by positivity)
        _ = K₁ ^ (1 / 3 : ℝ) * (L ^ β) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow hK₁_nonneg hLβ_nonneg
        _ = K₁ ^ (1 / 3 : ℝ) * L ^ (β / 3) := by
          rw [← Real.rpow_mul hL_pos.le]
          ring_nf
    have hprod_rpow :
        L ^ (1 / 3 : ℝ) * (Q_oct n) ^ (1 / 3 : ℝ) ≤ K₁ ^ (1 / 3 : ℝ) * L ^ ((1 + β) / 3) := by
      calc
        L ^ (1 / 3 : ℝ) * (Q_oct n) ^ (1 / 3 : ℝ)
            ≤ L ^ (1 / 3 : ℝ) * (K₁ ^ (1 / 3 : ℝ) * L ^ (β / 3)) :=
          mul_le_mul_of_nonneg_left hQ_rpow hL13_nonneg
        _ = K₁ ^ (1 / 3 : ℝ) * (L ^ (1 / 3 : ℝ) * L ^ (β / 3)) := by ring
        _ = K₁ ^ (1 / 3 : ℝ) * L ^ ((1 + β) / 3) := by
          rw [← Real.rpow_add hL_pos]
          ring_nf
    have hbrack_nonneg : 0 ≤ 1 + L ^ (1 / 3 : ℝ) * (Q_oct n) ^ (1 / 3 : ℝ) := by positivity
    have hh_le : h n ≤ K₀ + K₀ * K₁ ^ (1 / 3 : ℝ) * L ^ ((1 + β) / 3) := by
      have hC₀ : C₀ ≤ K₀ := le_max_left _ _
      have h1 : h n ≤ K₀ * (1 + L ^ (1 / 3 : ℝ) * (Q_oct n) ^ (1 / 3 : ℝ)) :=
        (hh_oct n).trans (mul_le_mul_of_nonneg_right hC₀ hbrack_nonneg)
      have h2 : K₀ * (1 + L ^ (1 / 3 : ℝ) * (Q_oct n) ^ (1 / 3 : ℝ)) ≤
          K₀ * (1 + K₁ ^ (1 / 3 : ℝ) * L ^ ((1 + β) / 3)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK₀_nonneg
      linarith
    calc
      h n / L ≤ (K₀ + K₀ * K₁ ^ (1 / 3 : ℝ) * L ^ ((1 + β) / 3)) / L :=
        div_le_div_of_nonneg_right hh_le hL_pos.le
      _ = K₀ * L ^ (-1 : ℝ) + (K₀ * K₁ ^ (1 / 3 : ℝ)) * (L ^ ((1 + β) / 3) * L ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one]
        ring
      _ = K₀ * L ^ (-1 : ℝ) + (K₀ * K₁ ^ (1 / 3 : ℝ)) * L ^ ((1 + β) / 3 - 1) := by
        rw [← Real.rpow_add hL_pos]
        ring_nf

/-- Combined single-octave `β < 2` synthesis yielding both `h_n / log n → 0` and
`c_n / (√n log n) → 0`. -/
theorem single_octave_sublog_tendsto_heat_and_ball
    {h c Q_oct : ℕ → ℝ} {C₀ C₁ C_A β : ℝ}
    (hh_nonneg : ∀ n, 0 ≤ h n)
    (hc_nonneg : ∀ n, 0 ≤ c n)
    (hQ_nonneg : ∀ n, 0 ≤ Q_oct n)
    (hβ₀ : 0 ≤ β) (hβ₂ : β < 2)
    (hh_oct : ∀ n, h n ≤ C₀ * (1 + (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) * (Q_oct n) ^ (1 / 3 : ℝ)))
    (hc_le : ∀ n, c n ≤ C_A * Real.sqrt (n : ℝ) * h n)
    (hQ_oct : ∀ n, Q_oct n ≤ C₁ * (Real.log (n : ℝ)) ^ β) :
    Tendsto (fun n : ℕ => h n / Real.log (n : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ => c n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) := by
  have hh := single_octave_sublog_tendsto_heat hh_nonneg hQ_nonneg hβ₀ hβ₂ hh_oct hQ_oct
  exact ⟨hh, tendsto_ball_maximal_sublog_of_heat hh_nonneg hc_nonneg hc_le hh⟩

/-! ## 5. Coupled Collar Absorption, Volume Encroachment, and Inhomogeneous Rellich–Poon Bounds -/

/-! ### 5.1. Quadratic-Ramp HS Hessian Completion & Coupled Order-0 / Order-1 Bound -/

/-- Global nonnegativity `0 ≤ psi2Deriv κ v` for all `κ, v: ℝ`. -/
theorem psi2Deriv_nonneg (kappa v : ℝ) : 0 ≤ psi2Deriv kappa v := by
  unfold psi2Deriv
  split_ifs with h
  · exact div_nonneg (by linarith [h.1]) (sq_nonneg kappa)
  · exact le_rfl

/-- **Exact Quadratic-Ramp Hilbert–Schmidt Hessian Square Completion:**
Pulling `√(psi2 κ v)` inside the Hilbert–Schmidt norm avoids any `0 / 0` singularity on `{v ≤ κ}`
and yields for all `v: ℝ`, `κ > 0`, `H: Fin n → Fin n → ℝ`, and `g: Fin n → ℝ`:
`∑_{i,j} (√(psi2 κ v) H_{ij} + (1/κ) 1_{κ < v < 2κ} g_i g_j)²`
`= psi2 κ v ∑_{i,j} H_{ij}² + psi2Deriv κ v ∑_{i,j} g_i H_{ij} g_j`
`  + (1/κ²) 1_{κ < v < 2κ} (∑_i g_i²)²`. -/
theorem psi2_hessian_hs_completion_pointwise {n : ℕ} {kappa v : ℝ} (hk : 0 < kappa)
    (H : Fin n → Fin n → ℝ) (g : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
        (Real.sqrt (psi2 kappa v) * H i j +
          (if kappa < v ∧ v < 2 * kappa then (1 / kappa) else 0) * g i * g j) ^ 2)
      = psi2 kappa v * (∑ i : Fin n, ∑ j : Fin n, (H i j) ^ 2)
        + psi2Deriv kappa v * (∑ i : Fin n, ∑ j : Fin n, g i * H i j * g j)
        + (if kappa < v ∧ v < 2 * kappa then (1 / kappa ^ 2) * (∑ i : Fin n, (g i) ^ 2) ^ 2
           else 0) := by
  set a : ℝ := Real.sqrt (psi2 kappa v)
  set c : ℝ := if kappa < v ∧ v < 2 * kappa then (1 / kappa) else 0
  have ha_sq : a ^ 2 = psi2 kappa v := Real.sq_sqrt (psi2_bounds kappa v).1
  have hcross : 2 * a * c = psi2Deriv kappa v := by
    dsimp [a, c]
    split_ifs with h
    · have hhalf := half_mul_psi2Deriv_eq_sqrt_psi2_div hk ⟨h.1, h.2⟩
      have hdiv : 2 * Real.sqrt (psi2 kappa v) * (1 / kappa) =
          2 * (Real.sqrt (psi2 kappa v) / kappa) := by ring
      linarith
    · unfold psi2Deriv
      simp [h]
  have hc_sq : c ^ 2 = if kappa < v ∧ v < 2 * kappa then (1 / kappa ^ 2) else 0 := by
    dsimp [c]
    split_ifs <;> ring
  have hsum_g4 :
      (∑ i : Fin n, ∑ j : Fin n, (g i) ^ 2 * (g j) ^ 2) = (∑ i : Fin n, (g i) ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hexpand :
      (∑ i : Fin n, ∑ j : Fin n, (a * H i j + c * g i * g j) ^ 2) =
        a ^ 2 * (∑ i : Fin n, ∑ j : Fin n, (H i j) ^ 2)
          + (2 * a * c) * (∑ i : Fin n, ∑ j : Fin n, g i * H i j * g j)
          + c ^ 2 * (∑ i : Fin n, ∑ j : Fin n, (g i) ^ 2 * (g j) ^ 2) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, (a * H i j + c * g i * g j) ^ 2)
          = ∑ i : Fin n, ∑ j : Fin n,
              ((a ^ 2 * (H i j) ^ 2 + (2 * a * c) * (g i * H i j * g j)) +
                c ^ 2 * ((g i) ^ 2 * (g j) ^ 2)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = (∑ i : Fin n, ∑ j : Fin n, (a ^ 2 * (H i j) ^ 2 + (2 * a * c) * (g i * H i j * g j)))
            + ∑ i : Fin n, ∑ j : Fin n, c ^ 2 * ((g i) ^ 2 * (g j) ^ 2) := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ i : Fin n, ∑ j : Fin n, a ^ 2 * (H i j) ^ 2)
            + (∑ i : Fin n, ∑ j : Fin n, (2 * a * c) * (g i * H i j * g j))
            + ∑ i : Fin n, ∑ j : Fin n, c ^ 2 * ((g i) ^ 2 * (g j) ^ 2) := by
            simp only [Finset.sum_add_distrib]
      _ = a ^ 2 * (∑ i : Fin n, ∑ j : Fin n, (H i j) ^ 2)
            + (2 * a * c) * (∑ i : Fin n, ∑ j : Fin n, g i * H i j * g j)
            + c ^ 2 * (∑ i : Fin n, ∑ j : Fin n, (g i) ^ 2 * (g j) ^ 2) := by
            simp only [← Finset.mul_sum]
  rw [hexpand, ha_sq, hcross, hc_sq, hsum_g4]
  split_ifs <;> ring

/-- Pointwise Bochner–Cordes collar domination implied by `psi2_hessian_hs_completion_pointwise`. -/
theorem psi2_bochner_cordes_pointwise_bound {n : ℕ} {kappa v : ℝ} (hk : 0 < kappa)
    (H : Fin n → Fin n → ℝ) (g : Fin n → ℝ) :
    -psi2Deriv kappa v * (∑ i : Fin n, ∑ j : Fin n, g i * H i j * g j) ≤
      psi2 kappa v * (∑ i : Fin n, ∑ j : Fin n, (H i j) ^ 2) +
        (if kappa < v ∧ v < 2 * kappa then (1 / kappa ^ 2) * (∑ i : Fin n, (g i) ^ 2) ^ 2
         else 0) := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (Real.sqrt (psi2 kappa v) * H i j +
        (if kappa < v ∧ v < 2 * kappa then (1 / kappa) else 0) * g i * g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [psi2_hessian_hs_completion_pointwise hk H g] at hnonneg
  linarith

/-- **Coupled Order-0 / Order-1 Collar Absorption Bound:**
Combining the completed Hilbert–Schmidt Hessian identity `(1.2)` (whose order-0 source integral
`I_src_0` involves zero temporal derivatives `∂_t w_t`) with the order-1 Rellich bound `(3.9)`
yields unconditionally:
1. `(∫ p, psi2 κ (Φ p) * t p * (dtPhi p) ^ 2 ∂μ) ≤ I_src_0 + I_quart` (`from eq. (1.2)`),
2. `κ * m * Q_gt_2kappa ≤ min (2 * I_src_2) I_src_0 + I_quart` (`exact eq. (1.3)`), and
3. `κ * m * Q_gt_2kappa ≤ min (2 * I_src_2) I_src_0 + 4 * Lambda_grad * κ * m`. -/
theorem coupled_order_zero_and_one_collar_bound {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (Omega_st : Set α)
    (Φ t dtPhi w : α → ℝ)
    (gradPhi : α → Fin n → ℝ) (hessPhi : α → Fin n → Fin n → ℝ)
    {kappa m Q_gt_2kappa I_src_0 I_src_2 Lambda_grad : ℝ}
    (hk : 0 < kappa)
    (ht_nonneg : ∀ᵐ p ∂μ, 0 ≤ t p)
    (hw_nonneg : ∀ᵐ p ∂μ.restrict Omega_st, 0 ≤ w p)
    (hLam_nonneg : 0 ≤ Lambda_grad)
    (hcollar_meas : MeasurableSet {p | kappa < Φ p ∧ Φ p < 2 * kappa})
    (hL2_int : Integrable (fun p => psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2) μ)
    (hhess_int : Integrable
      (fun p => psi2 kappa (Φ p) * t p * ∑ i : Fin n, ∑ j : Fin n, (hessPhi p i j) ^ 2) μ)
    (hcordes_int : Integrable
      (fun p => psi2Deriv kappa (Φ p) * t p *
        ∑ i : Fin n, ∑ j : Fin n, gradPhi p i * hessPhi p i j * gradPhi p j) μ)
    (hw_grad_int : IntegrableOn
      (fun p => t p * psi2Deriv kappa (Φ p) * w p * ∑ i : Fin n, (gradPhi p i) ^ 2)
      Omega_st μ)
    (hcol_int : IntegrableOn
      (fun p => ((Φ p - kappa) / kappa ^ 2) * t p * (-dtPhi p) *
        ∑ i : Fin n, (gradPhi p i) ^ 2)
      {p | kappa < Φ p ∧ Φ p < 2 * kappa} μ)
    (hquart_int : IntegrableOn
      (fun p => t p * (∑ i : Fin n, (gradPhi p i) ^ 2) ^ 2)
      {p | kappa < Φ p ∧ Φ p < 2 * kappa} μ)
    (hdir_int : IntegrableOn (fun p => ∑ i : Fin n, (gradPhi p i) ^ 2)
      {p | kappa < Φ p ∧ Φ p < 2 * kappa} μ)
    (hQ_le_L2 : kappa * m * Q_gt_2kappa ≤
      ∫ p, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ)
    (hBochner_0 :
      (∫ p, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ)
        + (∫ p, psi2 kappa (Φ p) * t p * ∑ i : Fin n, ∑ j : Fin n, (hessPhi p i j) ^ 2 ∂μ)
        + (∫ p, psi2Deriv kappa (Φ p) * t p *
            ∑ i : Fin n, ∑ j : Fin n, gradPhi p i * hessPhi p i j * gradPhi p j ∂μ)
        + (∫ p in Omega_st,
            t p * psi2Deriv kappa (Φ p) * w p * ∑ i : Fin n, (gradPhi p i) ^ 2 ∂μ)
        = I_src_0)
    (hRellich_1 : (∫ p, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ) ≤
      I_src_2 + ∫ p in {p | kappa < Φ p ∧ Φ p < 2 * kappa},
        ((Φ p - kappa) / kappa ^ 2) * t p * (-dtPhi p) * ∑ i : Fin n, (gradPhi p i) ^ 2 ∂μ)
    (hDirichlet :
      (∫ p in {p | kappa < Φ p ∧ Φ p < 2 * kappa}, ∑ i : Fin n, (gradPhi p i) ^ 2 ∂μ) ≤
        kappa * m)
    (hLambda : ∀ p ∈ {p | kappa < Φ p ∧ Φ p < 2 * kappa},
      (t p * ∑ i : Fin n, (gradPhi p i) ^ 2) / (Φ p) ^ 2 ≤ Lambda_grad) :
    let collar := {p | kappa < Φ p ∧ Φ p < 2 * kappa}
    let I_quart :=
      (1 / kappa ^ 2) * ∫ p in collar, t p * (∑ i : Fin n, (gradPhi p i) ^ 2) ^ 2 ∂μ
    (∫ p, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ) ≤ I_src_0 + I_quart ∧
      kappa * m * Q_gt_2kappa ≤ min (2 * I_src_2) I_src_0 + I_quart ∧
      kappa * m * Q_gt_2kappa ≤ min (2 * I_src_2) I_src_0 + 4 * Lambda_grad * kappa * m := by
  intro collar I_quart
  have hind_int : Integrable
      (collar.indicator (fun p => (1 / kappa ^ 2) * (t p * (∑ i : Fin n, (gradPhi p i) ^ 2) ^ 2)))
      μ :=
    (integrable_indicator_iff hcollar_meas).mpr (hquart_int.const_mul (1 / kappa ^ 2))
  have hcordes_bound :
      -(∫ p, psi2Deriv kappa (Φ p) * t p *
          ∑ i : Fin n, ∑ j : Fin n, gradPhi p i * hessPhi p i j * gradPhi p j ∂μ) ≤
        (∫ p, psi2 kappa (Φ p) * t p * ∑ i : Fin n, ∑ j : Fin n, (hessPhi p i j) ^ 2 ∂μ) +
          I_quart := by
    have hmono :
        (∫ p, -(psi2Deriv kappa (Φ p) * t p *
            ∑ i : Fin n, ∑ j : Fin n, gradPhi p i * hessPhi p i j * gradPhi p j) ∂μ) ≤
          ∫ p, (psi2 kappa (Φ p) * t p * ∑ i : Fin n, ∑ j : Fin n, (hessPhi p i j) ^ 2 +
            collar.indicator
              (fun p => (1 / kappa ^ 2) * (t p * (∑ i : Fin n, (gradPhi p i) ^ 2) ^ 2)) p) ∂μ := by
      refine integral_mono_ae hcordes_int.neg (hhess_int.add hind_int) ?_
      filter_upwards [ht_nonneg] with p htp
      have hpt := mul_le_mul_of_nonneg_left
        (psi2_bochner_cordes_pointwise_bound (v := Φ p) hk (hessPhi p) (gradPhi p)) htp
      by_cases hp : p ∈ collar
      · have hcol : kappa < Φ p ∧ Φ p < 2 * kappa := hp
        rw [Set.indicator_of_mem hp]
        simp only [hcol, and_self, ↓reduceIte] at hpt
        linarith
      · have hncol : ¬ (kappa < Φ p ∧ Φ p < 2 * kappa) := hp
        rw [Set.indicator_of_notMem hp]
        simp only [hncol, ↓reduceIte, add_zero] at hpt
        linarith
    rw [integral_neg, integral_add hhess_int hind_int, integral_indicator hcollar_meas,
      integral_const_mul] at hmono
    exact hmono
  have hw_term_nonneg :
      0 ≤ ∫ p in Omega_st,
        t p * psi2Deriv kappa (Φ p) * w p * ∑ i : Fin n, (gradPhi p i) ^ 2 ∂μ := by
    have _ := hw_grad_int
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae ht_nonneg, hw_nonneg] with p htp hwp
    have hd := psi2Deriv_nonneg kappa (Φ p)
    have hgsq : 0 ≤ ∑ i : Fin n, (gradPhi p i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have horder0_L2 :
      (∫ p, psi2 kappa (Φ p) * t p * (dtPhi p) ^ 2 ∂μ) ≤ I_src_0 + I_quart := by
    linarith [hBochner_0, hcordes_bound, hw_term_nonneg]
  have hQ_order0 : kappa * m * Q_gt_2kappa ≤ I_src_0 + I_quart :=
    hQ_le_L2.trans horder0_L2
  have horder1 := quadratic_ramp_quartic_collar_absorption μ Φ t dtPhi
    (fun p => ∑ i : Fin n, (gradPhi p i) ^ 2) hk ht_nonneg
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hLam_nonneg hcollar_meas hL2_int hcol_int hquart_int hdir_int hQ_le_L2 hRellich_1 hDirichlet
    hLambda
  have hQ_min : kappa * m * Q_gt_2kappa ≤ min (2 * I_src_2) I_src_0 + I_quart := by
    rcases le_total (2 * I_src_2) I_src_0 with hle | hle
    · rw [min_eq_left hle]
      exact horder1.1
    · rw [min_eq_right hle]
      exact hQ_order0
  exact ⟨horder0_L2, hQ_min, by linarith [hQ_min, horder1.2.1]⟩

/-! ### 5.2. Volume-Radius Encroachment Collar Bound -/

/-- **Unconditional Volume-Radius Encroachment Collar Bound:**
Whenever `Λ > log C_D` forces an open encroachment ball
`Metric.ball x_c (2 * √(t * (Λ - log C_D))) ⊆ Ω` and
`Ω ⊆ ℝⁿ` (`n ≥ 1`) has finite Lebesgue volume `volume.real Ω ≤ m / κ`, volume monotonicity
`volume.real (Metric.ball x_c r_enc) ≤ volume.real Ω` forces `r_enc ≤ R_vol:= (m / (κ ω_n))^{1/n}`
and hence `Λ ≤ log C_D + R_vol² / (4 t)` (and `< (1 / 2) * log n + R_vol² / (4 t)` whenever
`C_D < √n`), invariant under translating disconnected components of `Ω` arbitrarily far apart. -/
theorem volume_radius_encroachment_collar_bound {n : ℕ} (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {m kappa C_D t Lambda : ℝ}
    (hm : 0 < m) (hkappa : 0 < kappa) (hCD : 0 < C_D) (ht : 0 < t)
    (hΩ_fin : volume Ω ≠ ⊤)
    (hΩ_vol : volume.real Ω ≤ m / kappa)
    (henc : Real.log C_D < Lambda →
      ∃ x_c : EuclideanSpace ℝ (Fin n),
        Metric.ball x_c (2 * Real.sqrt (t * (Lambda - Real.log C_D))) ⊆ Ω) :
    let R_vol := (m / (kappa * omega_n n)) ^ (1 / (n : ℝ))
    Lambda ≤ Real.log C_D + R_vol ^ 2 / (4 * t) ∧
      (C_D < Real.sqrt (n : ℝ) →
        Lambda < (1 / 2 : ℝ) * Real.log (n : ℝ) + R_vol ^ 2 / (4 * t)) := by
  intro R_vol
  have homega_pos : 0 < omega_n n := omega_n_pos n
  have hR_nonneg : 0 ≤ R_vol := by
    dsimp [R_vol]
    exact Real.rpow_nonneg (by positivity) _
  have hmain : Lambda ≤ Real.log C_D + R_vol ^ 2 / (4 * t) := by
    by_cases hle : Lambda ≤ Real.log C_D
    · have hnonneg : 0 ≤ R_vol ^ 2 / (4 * t) := by positivity
      linarith
    · have hlt : Real.log C_D < Lambda := lt_of_not_ge hle
      obtain ⟨x_c, hsub⟩ := henc hlt
      set r_enc : ℝ := 2 * Real.sqrt (t * (Lambda - Real.log C_D))
      have hsub_pos : 0 < Lambda - Real.log C_D := sub_pos.mpr hlt
      have hrenc_pos : 0 < r_enc := by
        dsimp [r_enc]
        positivity
      have hball_le_Ω : volume.real (Metric.ball x_c r_enc) ≤ volume.real Ω := by
        rw [Measure.real, Measure.real]
        exact ENNReal.toReal_mono hΩ_fin (measure_mono hsub)
      rw [volume_real_ball_eq_omega_n hn x_c hrenc_pos] at hball_le_Ω
      have hpow_le : r_enc ^ n ≤ m / (kappa * omega_n n) := by
        have h1 : omega_n n * r_enc ^ n ≤ m / kappa := hball_le_Ω.trans hΩ_vol
        rw [le_div_iff₀ (mul_pos hkappa homega_pos)]
        have h2 : omega_n n * r_enc ^ n * kappa ≤ m := (le_div_iff₀ hkappa).mp h1
        linarith
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hr_le_R : r_enc ≤ R_vol := by
        calc
          r_enc = (r_enc ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
            rw [← Real.rpow_mul hrenc_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
          _ = (r_enc ^ n) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast]
          _ ≤ (m / (kappa * omega_n n)) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (pow_nonneg hrenc_pos.le n) hpow_le (by positivity)
      have hsq_le : r_enc ^ 2 ≤ R_vol ^ 2 := pow_le_pow_left₀ hrenc_pos.le hr_le_R 2
      have hrenc_sq : r_enc ^ 2 = 4 * t * (Lambda - Real.log C_D) := by
        dsimp [r_enc]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hdiv : Lambda - Real.log C_D ≤ R_vol ^ 2 / (4 * t) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
  refine ⟨hmain, fun hCD_lt => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog_lt : Real.log C_D < (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    calc
      Real.log C_D < Real.log (Real.sqrt (n : ℝ)) := Real.log_lt_log hCD hCD_lt
      _ = Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow]
      _ = (1 / 2 : ℝ) * Real.log (n : ℝ) := by
        rw [Real.log_rpow hn_pos]
  linarith

/-! ### 5.3. Cutoff-Free Inhomogeneous Rellich–Poon Square-Completion Core -/

/-- **Pointwise Inhomogeneous Rellich–Poon Square-Completion Identity:**
`2 * τ * (A * (A - F)) = 2 * τ * (A - F / 2) ^ 2 - (τ / 2) * F ^ 2` (so `-(τ / 2) * F ^ 2 ≤ 2 * τ * (A * (A - F))` for all `τ ≥ 0`). -/
theorem rellich_poon_square_completion_pointwise (τ A F : ℝ) :
    2 * τ * (A * (A - F)) = 2 * τ * (A - F / 2) ^ 2 - (τ / 2) * F ^ 2 ∧
      (0 ≤ τ → -(τ / 2) * F ^ 2 ≤ 2 * τ * (A * (A - F))) := by
  have hid : 2 * τ * (A * (A - F)) = 2 * τ * (A - F / 2) ^ 2 - (τ / 2) * F ^ 2 := by ring
  refine ⟨hid, fun hτ => ?_⟩
  have hsq : 0 ≤ 2 * τ * (A - F / 2) ^ 2 := by positivity
  linarith

/-- **Probability-Measure Vector Cauchy–Schwarz Bound for `∇Φ_early`:**
For any probability measure `μ_star` (`such as h_{τ_*}(y_0 - y) dy`), seminormed group `E`, and
integrable vector field `G: α → E` with `Integrable (fun y => ‖G y‖ ^ 2) μ_star`,
`τ_star * ‖∫ y, G y ∂μ_star‖ ^ 2 ≤ τ_star * ∫ y, ‖G y‖ ^ 2 ∂μ_star` (`for τ_star ≥ 0`). -/
theorem rellich_poon_early_gradient_cauchy_schwarz {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ_star : Measure α) [IsProbabilityMeasure μ_star]
    (G : α → E) {τ_star : ℝ} (hτ : 0 ≤ τ_star)
    (hG_int : Integrable G μ_star)
    (hG2_int : Integrable (fun y => ‖G y‖ ^ 2) μ_star) :
    τ_star * ‖∫ y, G y ∂μ_star‖ ^ 2 ≤ τ_star * ∫ y, ‖G y‖ ^ 2 ∂μ_star := by
  have hnorm_le : ‖∫ y, G y ∂μ_star‖ ≤ ∫ y, ‖G y‖ ∂μ_star := norm_integral_le_integral_norm G
  have hsq1 : ‖∫ y, G y ∂μ_star‖ ^ 2 ≤ (∫ y, ‖G y‖ ∂μ_star) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  set c : ℝ := ∫ y, ‖G y‖ ∂μ_star
  have hGn_int : Integrable (fun y => ‖G y‖) μ_star := hG_int.norm
  have hvar_eq : (fun y => (‖G y‖ - c) ^ 2) =
      fun y => (‖G y‖ ^ 2 - (2 * c) * ‖G y‖) + c ^ 2 := by
    ext y
    ring
  have hvar_int : Integrable (fun y => (‖G y‖ - c) ^ 2) μ_star := by
    rw [hvar_eq]
    exact (hG2_int.sub (hGn_int.const_mul (2 * c))).add (integrable_const (c ^ 2))
  have hvar_nonneg : 0 ≤ ∫ y, (‖G y‖ - c) ^ 2 ∂μ_star :=
    integral_nonneg fun _ => sq_nonneg _
  have hvar_eval : ∫ y, (‖G y‖ - c) ^ 2 ∂μ_star = (∫ y, ‖G y‖ ^ 2 ∂μ_star) - c ^ 2 := by
    calc
      ∫ y, (‖G y‖ - c) ^ 2 ∂μ_star
          = ∫ y, ((‖G y‖ ^ 2 - (2 * c) * ‖G y‖) + c ^ 2) ∂μ_star := by rw [hvar_eq]
      _ = (∫ y, (‖G y‖ ^ 2 - (2 * c) * ‖G y‖) ∂μ_star) + ∫ _y, c ^ 2 ∂μ_star :=
            integral_add (hG2_int.sub (hGn_int.const_mul (2 * c))) (integrable_const (c ^ 2))
      _ = ((∫ y, ‖G y‖ ^ 2 ∂μ_star) - ∫ y, (2 * c) * ‖G y‖ ∂μ_star) + c ^ 2 := by
            rw [integral_sub hG2_int (hGn_int.const_mul (2 * c)), integral_const,
              probReal_univ, one_smul]
      _ = ((∫ y, ‖G y‖ ^ 2 ∂μ_star) - (2 * c) * c) + c ^ 2 := by
            rw [integral_const_mul]
      _ = (∫ y, ‖G y‖ ^ 2 ∂μ_star) - c ^ 2 := by ring
  have hsq2 : c ^ 2 ≤ ∫ y, ‖G y‖ ^ 2 ∂μ_star := by linarith [hvar_nonneg, hvar_eval]
  exact mul_le_mul_of_nonneg_left (hsq1.trans hsq2) hτ

/-- **Cutoff-Free Inhomogeneous Rellich–Poon Energy Identity & Early-Gradient Bound:**
Given backward-Gaussian probability kernels `γ τ` (`τ ∈ [τ_*, t_0]`), `E_Phi: ℝ → ℝ` with
`E_Phi t_0 = 0`, and `d/dτ E_Phi(τ) = 2 τ ∫ A(τ, y) (A(τ, y) - F(τ, y)) d(γ τ)(y)` on `[τ_*, t_0]`,
completing the square inside `(d/dτ) E_Phi` and integrating over `[τ_*, t_0]` proves both the exact
cutoff-free identity `(4.2)` and the early-gradient Cauchy–Schwarz bound `(4.3)` with zero spatial
cutoff and zero dimension-`n` constant. -/
theorem rellich_poon_inhomogeneous_energy_identity_and_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → Measure α)
    (E_Phi : ℝ → ℝ) (A F : ℝ → α → ℝ) (G : α → E)
    {τ_star t₀ : ℝ} (hτ_pos : 0 < τ_star) (hτ_le : τ_star ≤ t₀)
    [IsProbabilityMeasure (γ τ_star)]
    (hE_t0 : E_Phi t₀ = 0)
    (hA_int : ∀ τ ∈ Set.Icc τ_star t₀, Integrable (fun y => A τ y * (A τ y - F τ y)) (γ τ))
    (hsq_int : ∀ τ ∈ Set.Icc τ_star t₀, Integrable (fun y => (A τ y - F τ y / 2) ^ 2) (γ τ))
    (hF_int : ∀ τ ∈ Set.Icc τ_star t₀, Integrable (fun y => (F τ y) ^ 2) (γ τ))
    (hderiv : ∀ τ ∈ Set.uIcc τ_star t₀,
      HasDerivAt E_Phi (2 * τ * ∫ y, A τ y * (A τ y - F τ y) ∂(γ τ)) τ)
    (hint_sq : IntervalIntegrable
      (fun τ => 2 * τ * ∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) volume τ_star t₀)
    (hint_F : IntervalIntegrable
      (fun τ => (τ / 2) * ∫ y, (F τ y) ^ 2 ∂(γ τ)) volume τ_star t₀)
    (hG_int : Integrable G (γ τ_star))
    (hG2_int : Integrable (fun y => ‖G y‖ ^ 2) (γ τ_star))
    (hE_def : E_Phi τ_star = τ_star * ∫ y, ‖G y‖ ^ 2 ∂(γ τ_star)) :
    (E_Phi τ_star +
        ∫ τ in τ_star..t₀, 2 * τ * (∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) =
      ∫ τ in τ_star..t₀, (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ))) ∧
    E_Phi τ_star ≤ ∫ τ in τ_star..t₀, (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ)) ∧
    τ_star * ‖∫ y, G y ∂(γ τ_star)‖ ^ 2 ≤
      ∫ τ in τ_star..t₀, (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ)) := by
  have hderiv_rew : ∀ τ ∈ Set.uIcc τ_star t₀,
      2 * τ * (∫ y, A τ y * (A τ y - F τ y) ∂(γ τ)) =
        2 * τ * (∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) -
          (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ)) := by
    intro τ hτ
    have hτ_Icc : τ ∈ Set.Icc τ_star t₀ := by rwa [Set.uIcc_of_le hτ_le] at hτ
    have hfun_eq : (fun y => 2 * τ * (A τ y * (A τ y - F τ y))) =
        fun y => 2 * τ * (A τ y - F τ y / 2) ^ 2 - (τ / 2) * (F τ y) ^ 2 := by
      ext y
      exact (rellich_poon_square_completion_pointwise τ (A τ y) (F τ y)).1
    calc
      2 * τ * (∫ y, A τ y * (A τ y - F τ y) ∂(γ τ))
          = ∫ y, 2 * τ * (A τ y * (A τ y - F τ y)) ∂(γ τ) :=
            (integral_const_mul (2 * τ) _).symm
      _ = ∫ y, (2 * τ * (A τ y - F τ y / 2) ^ 2 - (τ / 2) * (F τ y) ^ 2) ∂(γ τ) := by
            rw [hfun_eq]
      _ = (∫ y, 2 * τ * (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) -
            ∫ y, (τ / 2) * (F τ y) ^ 2 ∂(γ τ) :=
            integral_sub ((hsq_int τ hτ_Icc).const_mul (2 * τ))
              ((hF_int τ hτ_Icc).const_mul (τ / 2))
      _ = 2 * τ * (∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) -
            (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ)) := by
            rw [integral_const_mul, integral_const_mul]
  have _ := hA_int
  have hderiv' : ∀ τ ∈ Set.uIcc τ_star t₀,
      HasDerivAt E_Phi
        (2 * τ * (∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) -
          (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ))) τ := by
    intro τ hτ
    rw [← hderiv_rew τ hτ]
    exact hderiv τ hτ
  have hint_diff : IntervalIntegrable
      (fun τ => 2 * τ * (∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) -
        (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ))) volume τ_star t₀ :=
    hint_sq.sub hint_F
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint_diff
  rw [intervalIntegral.integral_sub hint_sq hint_F, hE_t0, zero_sub] at hftc
  have heq : E_Phi τ_star +
      ∫ τ in τ_star..t₀, 2 * τ * (∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) =
        ∫ τ in τ_star..t₀, (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ)) := by
    have hneg := congr_arg Neg.neg hftc
    rw [neg_sub, neg_neg] at hneg
    linarith [hneg]
  have hsq_nonneg : 0 ≤ ∫ τ in τ_star..t₀, 2 * τ * (∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ)) := by
    refine intervalIntegral.integral_nonneg hτ_le fun τ hτ => ?_
    have hτ_nonneg : 0 ≤ τ := hτ_pos.le.trans hτ.1
    have hint_nonneg : 0 ≤ ∫ y, (A τ y - F τ y / 2) ^ 2 ∂(γ τ) :=
      integral_nonneg fun _ => sq_nonneg _
    positivity
  have hbound : E_Phi τ_star ≤ ∫ τ in τ_star..t₀, (τ / 2) * (∫ y, (F τ y) ^ 2 ∂(γ τ)) := by
    linarith
  have hcs := rellich_poon_early_gradient_cauchy_schwarz (γ τ_star) G hτ_pos.le hG_int hG2_int
  rw [← hE_def] at hcs
  exact ⟨heq, hbound, hcs.trans hbound⟩

end EuclideanMaximal
