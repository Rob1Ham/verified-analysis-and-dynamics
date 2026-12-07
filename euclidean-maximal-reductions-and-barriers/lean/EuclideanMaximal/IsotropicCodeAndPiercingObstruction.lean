/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Two-Latitude Isotropic-Covariance Spherical Codes, Universal Riesz Star-Cone Obstructions,
# and Multi-Scale Deep-Cone Piercing Avoidance

This file formalizes geometric and harmonic-analytic spherical-code constructions and star-cone
obstruction theorems in `ℝⁿ`:
1. `4(n - 1)`-atom two-latitude spherical codes on `S^{n-1}` with exact isotropic covariance
   `(z / n) ⟪u, v⟫` around barycenter `√(1 - z) e_n`;
2. Universal positive-kernel scale-averaging star-cone Riesz obstructions and skewed `2`-atom
   super-singleton volume maximizers;
3. Spherical-support moment identities, Clifford-torus off-axis star-cone separation, and
   multi-scale disjoint-center two-latitude Laguerre isolation and star-cone support avoidance
   for high-dimensional centered maximal operators.
-/
import EuclideanMaximal.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace BigOperators

namespace EuclideanMaximal

/-! ## 1. Explicit `4(n - 1)`-Atom Two-Latitude Isotropic-Covariance Spherical Code -/

/-- Upper latitude `a_+ = √(1 - z) + √(z / n)` of the `4(n - 1)`-atom isotropic-covariance code. -/
noncomputable def aPlus (n : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (1 - z) + Real.sqrt (z / (n : ℝ))

/-- Lower latitude `a_- = √(1 - z) - √(z / n)` of the `4(n - 1)`-atom isotropic-covariance code. -/
noncomputable def aMinus (n : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (1 - z) - Real.sqrt (z / (n : ℝ))

/-- At the left endpoint `z = 4n / (n + 1)²` (`n ≥ 2`), `aPlus n z = 1`, collapsing the `2(n - 1)`
upper-latitude sites onto the north pole. -/
theorem aPlus_eq_one_at_endpoint {n : ℕ} (hn : 2 ≤ n) :
    aPlus n (4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2) = 1 := by
  unfold aPlus
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : 1 - 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 = (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ 2 := by
    field_simp
    ring
  have h2 : (4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2) / (n : ℝ) = (2 / ((n : ℝ) + 1)) ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [h1, h2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- Exact open-interval characterization: for `n ≥ 2` and
`z ∈ (0, 1)`, `aPlus n z < 1` holds if and only if `4 * n / (n + 1)² < z`. -/
theorem aPlus_lt_one_iff {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    aPlus n z < 1 ↔ 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z := by
  unfold aPlus
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs1 : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (z / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsum_nonneg : 0 ≤ Real.sqrt (1 - z) + Real.sqrt (z / (n : ℝ)) := by positivity
  rw [← sq_lt_sq₀ hsum_nonneg zero_le_one]
  have hsq : (Real.sqrt (1 - z) + Real.sqrt (z / (n : ℝ))) ^ 2 =
      (1 - z) + z / (n : ℝ) + 2 * (Real.sqrt (1 - z) * Real.sqrt (z / (n : ℝ))) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - z),
      Real.sq_sqrt (by positivity : 0 ≤ z / (n : ℝ))]
  rw [hsq]
  have hstep1 :
      (1 - z) + z / (n : ℝ) + 2 * (Real.sqrt (1 - z) * Real.sqrt (z / (n : ℝ))) < 1 ^ 2 ↔
      2 * (Real.sqrt (1 - z) * Real.sqrt (z / (n : ℝ))) < z * (((n : ℝ) - 1) / (n : ℝ)) := by
    have h_alg : 1 ^ 2 - ((1 - z) + z / (n : ℝ)) = z * (((n : ℝ) - 1) / (n : ℝ)) := by
      field_simp
      ring
    constructor <;> intro h <;> linarith
  rw [hstep1]
  have hlhs_nonneg : 0 ≤ 2 * (Real.sqrt (1 - z) * Real.sqrt (z / (n : ℝ))) := by positivity
  have hrhs_nonneg : 0 ≤ z * (((n : ℝ) - 1) / (n : ℝ)) := by positivity
  rw [← sq_lt_sq₀ hlhs_nonneg hrhs_nonneg]
  have hlhs_sq : (2 * (Real.sqrt (1 - z) * Real.sqrt (z / (n : ℝ)))) ^ 2 =
      4 * (1 - z) * (z / (n : ℝ)) := by
    have h_r : (2 * (Real.sqrt (1 - z) * Real.sqrt (z / (n : ℝ)))) ^ 2 =
        4 * (Real.sqrt (1 - z) ^ 2) * (Real.sqrt (z / (n : ℝ)) ^ 2) := by ring
    rw [h_r, Real.sq_sqrt (by linarith : 0 ≤ 1 - z),
      Real.sq_sqrt (by positivity : 0 ≤ z / (n : ℝ))]
  rw [hlhs_sq]
  have hden_pos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  rw [div_lt_iff₀ hden_pos]
  constructor
  · intro h
    have hmul : 4 * (1 - z) * (z / (n : ℝ)) * ((n : ℝ) ^ 2 / z) <
        (z * (((n : ℝ) - 1) / (n : ℝ))) ^ 2 * ((n : ℝ) ^ 2 / z) :=
      mul_lt_mul_of_pos_right h (by positivity)
    have e1 : 4 * (1 - z) * (z / (n : ℝ)) * ((n : ℝ) ^ 2 / z) = 4 * (n : ℝ) * (1 - z) := by
      field_simp
    have e2 : (z * (((n : ℝ) - 1) / (n : ℝ))) ^ 2 * ((n : ℝ) ^ 2 / z) =
        z * ((n : ℝ) - 1) ^ 2 := by
      field_simp
    rw [e1, e2] at hmul
    nlinarith
  · intro h
    have hlin : 4 * (n : ℝ) * (1 - z) < z * ((n : ℝ) - 1) ^ 2 := by nlinarith
    have hmul : (4 * (n : ℝ) * (1 - z)) * (z / (n : ℝ) ^ 2) <
        (z * ((n : ℝ) - 1) ^ 2) * (z / (n : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_right hlin (by positivity)
    have e1 : (4 * (n : ℝ) * (1 - z)) * (z / (n : ℝ) ^ 2) = 4 * (1 - z) * (z / (n : ℝ)) := by
      field_simp
    have e2 : (z * ((n : ℝ) - 1) ^ 2) * (z / (n : ℝ) ^ 2) =
        (z * (((n : ℝ) - 1) / (n : ℝ))) ^ 2 := by
      field_simp
    rwa [e1, e2] at hmul

/-- On the admissible open variance-ratio interval `z ∈ (4n / (n + 1)², 1)` (`n ≥ 2`),
the two latitudes satisfy `-1 < aMinus n z < aPlus n z < 1`. -/
theorem aMinus_lt_aPlus_bounds {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1) :
    -1 < aMinus n z ∧ aMinus n z < aPlus n z ∧ aPlus n z < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hz0 : 0 < z := lt_trans (by positivity) hz_lo
  have hs1 : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (z / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hs2_lt_one : Real.sqrt (z / (n : ℝ)) < 1 := by
    have hzn : z / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc Real.sqrt (z / (n : ℝ)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hzn
      _ = 1 := Real.sqrt_one
  refine ⟨?_, ?_, (aPlus_lt_one_iff hn hz0 hz_hi).mpr hz_lo⟩
  · unfold aMinus; linarith
  · unfold aMinus aPlus; linarith

/-- Explicit `4(n - 1)`-atom Two-Latitude Isotropic-Covariance code map
`Fin (n - 1) × Bool × Bool → EuclideanSpace ℝ (Fin n)`:
index `(j, bLat, bSign)` selects horizontal coordinate `j` in `{0, …, n - 2}`,
latitude `a_+` (`bLat = true`) vs `a_-` (`bLat = false`) on coordinate `n - 1`,
and sign `+1` (`bSign = true`) vs `-1` (`bSign = false`). -/
noncomputable def codeSite (n : ℕ) (z : ℝ)
    (idx : Fin (n - 1) × Bool × Bool) : EuclideanSpace ℝ (Fin n) :=
  let a := if idx.2.1 then aPlus n z else aMinus n z
  let s : ℝ := if idx.2.2 then 1 else -1
  EuclideanSpace.single ⟨idx.1.1, by have := idx.1.isLt; omega⟩ (s * Real.sqrt (1 - a ^ 2)) +
    EuclideanSpace.single ⟨n - 1, by have := idx.1.isLt; omega⟩ a

/-- Both latitudes `a_±` have strict square `< 1` when `z ∈ (4n / (n + 1)², 1)` (`n ≥ 2`). -/
theorem codeLat_sq_lt_one {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1) (bLat : Bool) :
    (if bLat then aPlus n z else aMinus n z) ^ 2 < 1 := by
  obtain ⟨h1, h2, h3⟩ := aMinus_lt_aPlus_bounds hn hz_lo hz_hi
  cases bLat <;> simp only [ ↓reduceIte, Bool.false_eq_true] <;> nlinarith

/-- Inner product of two standard coordinate vectors in `EuclideanSpace ℝ (Fin n)`. -/
private theorem inner_single_single {n : ℕ} (i k : Fin n) (a b : ℝ) :
    ⟪(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n)),
      EuclideanSpace.single k b⟫ = if i = k then a * b else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp only [PiLp.single_apply, conj_trivial]
  split_ifs with h
  · subst h; ring
  · simp

/-- Pairwise injectivity of `codeSite n z` on `Fin (n - 1) × Bool × Bool` for
`z ∈ (4n / (n + 1)², 1)` (`n ≥ 2`). -/
theorem codeSite_injective {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1) :
    Function.Injective (codeSite n z) := by
  rintro ⟨j₁, bLat₁, bSign₁⟩ ⟨j₂, bLat₂, bSign₂⟩ h_eq
  obtain ⟨_, h_lt_lat, _⟩ := aMinus_lt_aPlus_bounds hn hz_lo hz_hi
  have hlast : n - 1 < n := by omega
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨n - 1, hlast⟩ 1
  have h_vert := congrArg (fun v : EuclideanSpace ℝ (Fin n) => ⟪v, e_last⟫) h_eq
  simp only [codeSite, e_last, inner_add_left, inner_single_single] at h_vert
  have hj₁_ne : (⟨j₁.1, by have := j₁.isLt; omega⟩ : Fin n) ≠ ⟨n - 1, hlast⟩ := by
    intro hc
    have hval : j₁.1 = n - 1 := congrArg Fin.val hc
    have := j₁.isLt
    omega
  have hj₂_ne : (⟨j₂.1, by have := j₂.isLt; omega⟩ : Fin n) ≠ ⟨n - 1, hlast⟩ := by
    intro hc
    have hval : j₂.1 = n - 1 := congrArg Fin.val hc
    have := j₂.isLt
    omega
  simp only [hj₁_ne, hj₂_ne, ↓reduceIte, mul_one, zero_add] at h_vert
  have hbLat : bLat₁ = bLat₂ := by
    cases bLat₁ <;> cases bLat₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h_vert ⊢
    · exfalso; linarith
    · exfalso; linarith
  subst hbLat
  have ha_sq : (if bLat₁ then aPlus n z else aMinus n z) ^ 2 < 1 :=
    codeLat_sq_lt_one hn hz_lo hz_hi bLat₁
  have hr_pos : 0 < Real.sqrt (1 - (if bLat₁ then aPlus n z else aMinus n z) ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  let e_j₁ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨j₁.1, by have := j₁.isLt; omega⟩ 1
  have h_horiz := congrArg (fun v : EuclideanSpace ℝ (Fin n) => ⟪v, e_j₁⟫) h_eq
  simp only [codeSite, e_j₁, inner_add_left, inner_single_single] at h_horiz
  have hlast_ne_j₁ : (⟨n - 1, hlast⟩ : Fin n) ≠ ⟨j₁.1, by have := j₁.isLt; omega⟩ :=
    hj₁_ne.symm
  simp only [↓reduceIte, hlast_ne_j₁, mul_one, add_zero] at h_horiz
  have hj_eq_fin :
      (⟨j₂.1, by have := j₂.isLt; omega⟩ : Fin n) = ⟨j₁.1, by have := j₁.isLt; omega⟩ := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h_horiz
    cases bSign₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at h_horiz <;> nlinarith
  have hj_eq : j₁ = j₂ := Fin.ext (congrArg Fin.val hj_eq_fin).symm
  subst hj_eq
  simp only [↓reduceIte] at h_horiz
  have hbSign : bSign₁ = bSign₂ := by
    cases bSign₁ <;> cases bSign₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h_horiz ⊢ <;>
      nlinarith
  subst hbSign
  rfl

/-- The image of `codeSite n z` in `EuclideanSpace ℝ (Fin n)` has exact cardinality `4 * (n - 1)`. -/
theorem card_codeSite_image {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1) :
    (Finset.univ.image (codeSite n z)).card = 4 * (n - 1) := by
  rw [Finset.card_image_of_injective _ (codeSite_injective hn hz_lo hz_hi), Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Every site of the Two-Latitude code satisfies `‖codeSite n z idx‖ ^ 2 = 1`. -/
theorem norm_sq_codeSite_eq_one {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1)
    (idx : Fin (n - 1) × Bool × Bool) :
    ‖codeSite n z idx‖ ^ 2 = 1 := by
  rcases idx with ⟨j, bLat, bSign⟩
  have ha_sq : (if bLat then aPlus n z else aMinus n z) ^ 2 < 1 :=
    codeLat_sq_lt_one hn hz_lo hz_hi bLat
  have hj_ne :
      (⟨j.1, by have := j.isLt; omega⟩ : Fin n) ≠ ⟨n - 1, by have := j.isLt; omega⟩ := by
    intro hc
    have hval : j.1 = n - 1 := congrArg Fin.val hc
    have := j.isLt
    omega
  rw [← real_inner_self_eq_norm_sq, codeSite]
  simp only [inner_add_left, inner_add_right, inner_single_single, hj_ne, hj_ne.symm, ↓reduceIte]
  have hs_sq : (if bSign then (1 : ℝ) else -1) ^ 2 = 1 := by cases bSign <;> norm_num
  have hsqrt_sq :
      Real.sqrt (1 - (if bLat then aPlus n z else aMinus n z) ^ 2) ^ 2 =
        1 - (if bLat then aPlus n z else aMinus n z) ^ 2 :=
    Real.sq_sqrt (by linarith)
  nlinarith

/-- Every site of the Two-Latitude code lies on the unit sphere `‖codeSite n z idx‖ = 1`
(hence `V_{u_0} = 0` identically at `x_0 = 0`, `u_0 = -e_n`). -/
theorem norm_codeSite_eq_one {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1)
    (idx : Fin (n - 1) × Bool × Bool) :
    ‖codeSite n z idx‖ = 1 := by
  have hsq := norm_sq_codeSite_eq_one hn hz_lo hz_hi idx
  have hnonneg : 0 ≤ ‖codeSite n z idx‖ := norm_nonneg _
  nlinarith

/-- Exact barycenter of the `4(n - 1)`-atom Two-Latitude code:
`(4 * (n - 1))⁻¹ • ∑ idx, codeSite n z idx = √(1 - z) • e_n`. -/
theorem codeSite_barycenter {n : ℕ} (hn : 2 ≤ n) (z : ℝ) :
    (4 * ((n : ℝ) - 1))⁻¹ • ∑ idx : Fin (n - 1) × Bool × Bool, codeSite n z idx =
      Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) := by
  rw [Fintype.sum_prod_type]
  have h_inner : ∀ j : Fin (n - 1),
      (∑ x : Bool × Bool, codeSite n z (j, x)) =
        (4 * Real.sqrt (1 - z)) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) := by
    intro j
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, codeSite, ↓reduceIte, Bool.false_eq_true]
    ext m
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, aPlus, aMinus]
    split_ifs <;> ring
  simp_rw [h_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hn_sub]
  congr 1
  field_simp

/-- Exact isotropic covariance:
around `barycenter = √(1 - z) • e_n`, the `4(n - 1)`-atom equal-weight code has covariance
bilinear form identically equal to `(z / n) * ⟪u, v⟫` for all `u, v ∈ ℝⁿ`. -/
theorem codeSite_isotropic_covariance {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1)
    (u v : EuclideanSpace ℝ (Fin n)) :
    let barycenter : EuclideanSpace ℝ (Fin n) :=
      Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ);
    (4 * ((n : ℝ) - 1))⁻¹ *
      (∑ idx : Fin (n - 1) × Bool × Bool,
        ⟪codeSite n z idx - barycenter, u⟫ * ⟪codeSite n z idx - barycenter, v⟫) =
      (z / (n : ℝ)) * ⟪u, v⟫ := by
  intro barycenter
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hz0 : 0 < z := lt_trans (by positivity) hz_lo
  have ha_plus_sq : aPlus n z ^ 2 < 1 := codeLat_sq_lt_one hn hz_lo hz_hi true
  have ha_minus_sq : aMinus n z ^ 2 < 1 := codeLat_sq_lt_one hn hz_lo hz_hi false
  rw [Fintype.sum_prod_type]
  have h_sum_lat_sign : ∀ j : Fin (n - 1),
      (∑ x : Bool × Bool,
        ⟪codeSite n z (j, x) - barycenter, u⟫ *
          ⟪codeSite n z (j, x) - barycenter, v⟫) =
        4 * (((n : ℝ) - 1) * (z / (n : ℝ))) *
            (u.ofLp ⟨j.1, by have := j.isLt; omega⟩ *
              v.ofLp ⟨j.1, by have := j.isLt; omega⟩) +
          4 * (z / (n : ℝ)) *
            (u.ofLp ⟨n - 1, by omega⟩ * v.ofLp ⟨n - 1, by omega⟩) := by
    intro j
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have h_inner_eval : ∀ (bLat bSign : Bool) (w : EuclideanSpace ℝ (Fin n)),
        ⟪codeSite n z (j, bLat, bSign) - barycenter, w⟫ =
          (if bSign then (1 : ℝ) else -1) *
            Real.sqrt (1 - (if bLat then aPlus n z else aMinus n z) ^ 2) *
              w.ofLp ⟨j.1, by have := j.isLt; omega⟩ +
          ((if bLat then aPlus n z else aMinus n z) - Real.sqrt (1 - z)) *
            w.ofLp ⟨n - 1, by omega⟩ := by
      intro bLat bSign w
      simp only [codeSite, barycenter, inner_sub_left, inner_add_left, inner_smul_left,
        EuclideanSpace.inner_single_left, conj_trivial]
      ring
    simp only [h_inner_eval, ↓reduceIte, Bool.false_eq_true]
    have h_sp : Real.sqrt (1 - aPlus n z ^ 2) ^ 2 = 1 - aPlus n z ^ 2 :=
      Real.sq_sqrt (by linarith)
    have h_sm : Real.sqrt (1 - aMinus n z ^ 2) ^ 2 = 1 - aMinus n z ^ 2 :=
      Real.sq_sqrt (by linarith)
    have h_dp : aPlus n z - Real.sqrt (1 - z) = Real.sqrt (z / (n : ℝ)) := by
      unfold aPlus; ring
    have h_dm : aMinus n z - Real.sqrt (1 - z) = -Real.sqrt (z / (n : ℝ)) := by
      unfold aMinus; ring
    have h_zn_sq : Real.sqrt (z / (n : ℝ)) ^ 2 = z / (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h_lat_sum : (1 - aPlus n z ^ 2) + (1 - aMinus n z ^ 2) =
        2 * (((n : ℝ) - 1) * (z / (n : ℝ))) := by
      unfold aPlus aMinus
      have hs1 : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
      calc (1 - (Real.sqrt (1 - z) + Real.sqrt (z / (n : ℝ))) ^ 2) +
            (1 - (Real.sqrt (1 - z) - Real.sqrt (z / (n : ℝ))) ^ 2)
          = 2 - 2 * (Real.sqrt (1 - z) ^ 2 + Real.sqrt (z / (n : ℝ)) ^ 2) := by ring
        _ = 2 - 2 * ((1 - z) + z / (n : ℝ)) := by rw [hs1, h_zn_sq]
        _ = 2 * (((n : ℝ) - 1) * (z / (n : ℝ))) := by field_simp; ring
    rw [h_dp, h_dm]
    calc ((1 * Real.sqrt (1 - aPlus n z ^ 2) * u.ofLp ⟨j.1, _⟩ +
              Real.sqrt (z / (n : ℝ)) * u.ofLp ⟨n - 1, _⟩) *
            (1 * Real.sqrt (1 - aPlus n z ^ 2) * v.ofLp ⟨j.1, _⟩ +
              Real.sqrt (z / (n : ℝ)) * v.ofLp ⟨n - 1, _⟩) +
          (-1 * Real.sqrt (1 - aPlus n z ^ 2) * u.ofLp ⟨j.1, _⟩ +
              Real.sqrt (z / (n : ℝ)) * u.ofLp ⟨n - 1, _⟩) *
            (-1 * Real.sqrt (1 - aPlus n z ^ 2) * v.ofLp ⟨j.1, _⟩ +
              Real.sqrt (z / (n : ℝ)) * v.ofLp ⟨n - 1, _⟩)) +
        ((1 * Real.sqrt (1 - aMinus n z ^ 2) * u.ofLp ⟨j.1, _⟩ +
              -Real.sqrt (z / (n : ℝ)) * u.ofLp ⟨n - 1, _⟩) *
            (1 * Real.sqrt (1 - aMinus n z ^ 2) * v.ofLp ⟨j.1, _⟩ +
              -Real.sqrt (z / (n : ℝ)) * v.ofLp ⟨n - 1, _⟩) +
          (-1 * Real.sqrt (1 - aMinus n z ^ 2) * u.ofLp ⟨j.1, _⟩ +
              -Real.sqrt (z / (n : ℝ)) * u.ofLp ⟨n - 1, _⟩) *
            (-1 * Real.sqrt (1 - aMinus n z ^ 2) * v.ofLp ⟨j.1, _⟩ +
              -Real.sqrt (z / (n : ℝ)) * v.ofLp ⟨n - 1, _⟩))
        = 2 * (Real.sqrt (1 - aPlus n z ^ 2) ^ 2 + Real.sqrt (1 - aMinus n z ^ 2) ^ 2) *
            (u.ofLp ⟨j.1, _⟩ * v.ofLp ⟨j.1, _⟩) +
          4 * (Real.sqrt (z / (n : ℝ)) ^ 2) * (u.ofLp ⟨n - 1, _⟩ * v.ofLp ⟨n - 1, _⟩) := by ring
      _ = 4 * (((n : ℝ) - 1) * (z / (n : ℝ))) * (u.ofLp ⟨j.1, _⟩ * v.ofLp ⟨j.1, _⟩) +
          4 * (z / (n : ℝ)) * (u.ofLp ⟨n - 1, _⟩ * v.ofLp ⟨n - 1, _⟩) := by
          rw [h_sp, h_sm, h_lat_sum, h_zn_sq]; ring
  simp_rw [h_sum_lat_sign, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hn_sub]
  have h_coord_sum :
      (∑ j : Fin (n - 1),
        u.ofLp ⟨j.1, by have := j.isLt; omega⟩ * v.ofLp ⟨j.1, by have := j.isLt; omega⟩) +
        u.ofLp ⟨n - 1, by omega⟩ * v.ofLp ⟨n - 1, by omega⟩ = ⟪u, v⟫ := by
    rw [PiLp.inner_apply]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.castSucc, Fin.castAdd, Fin.castLE, RCLike.inner_apply, conj_trivial]
      ring
    · simp only [Fin.last, RCLike.inner_apply, conj_trivial]
      ring
  rw [← h_coord_sum]
  field_simp

/-- Coordinate-matrix form of `codeSite_isotropic_covariance`:
`Σ(μ^{(1)})_{i, k} = z / n` if `i = k` and `0` otherwise. -/
theorem codeSite_isotropic_covariance_matrix {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1)
    (i k : Fin n) :
    let barycenter : EuclideanSpace ℝ (Fin n) :=
      Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ);
    (4 * ((n : ℝ) - 1))⁻¹ *
      (∑ idx : Fin (n - 1) × Bool × Bool,
        ⟪codeSite n z idx - barycenter, EuclideanSpace.single i (1 : ℝ)⟫ *
          ⟪codeSite n z idx - barycenter, EuclideanSpace.single k (1 : ℝ)⟫) =
      if i = k then z / (n : ℝ) else 0 := by
  intro barycenter
  rw [codeSite_isotropic_covariance hn hz_lo hz_hi, inner_single_single]
  split_ifs <;> ring

/-- At `x_0 = 0` (`c_λ = 1`), the full `4(n - 1)`-atom code achieves exact Laguerre value `0`. -/
theorem codeSite_laguerre_full_eq_zero {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1) :
    let U : Finset (Fin (n - 1) × Bool × Bool) := Finset.univ;
    (U.card : ℝ)⁻¹ * (∑ idx ∈ U, ‖(0 : EuclideanSpace ℝ (Fin n)) - codeSite n z idx‖ ^ 2) -
      ((U.card : ℝ) / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ)) = 0 := by
  intro U
  have hcard_nat : U.card = 4 * (n - 1) := by
    simp only [U, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hcard_real : (U.card : ℝ) = 4 * ((n : ℝ) - 1) := by
    rw [hcard_nat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hM_pos : 0 < 4 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard_pos : (0 : ℝ) < (U.card : ℝ) := by linarith
  have hsum : ∀ idx ∈ U, ‖(0 : EuclideanSpace ℝ (Fin n)) - codeSite n z idx‖ ^ 2 = 1 := by
    intro idx _
    rw [zero_sub, norm_neg]
    exact norm_sq_codeSite_eq_one hn hz_lo hz_hi idx
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hcard_pos.ne', hcard_real, div_self hM_pos.ne',
    Real.one_rpow, sub_self]

/-- Strict Laguerre exposure of the full Two-Latitude code at `x_0 = 0`:
every nonempty proper subset `T ⊂ Finset.univ` has strictly positive Laguerre functional
`1 - (|T| / (4(n - 1)))^{2/n} ≥ 1 - (1 - 1 / (4(n - 1)))^{2/n} > 0`. -/
theorem codeSite_laguerre_strict_exposure {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1)
    {T : Finset (Fin (n - 1) × Bool × Bool)} (hT_ne : T.Nonempty)
    (hT_ssub : T ⊂ Finset.univ) :
    let val := (T.card : ℝ)⁻¹ *
        (∑ idx ∈ T, ‖(0 : EuclideanSpace ℝ (Fin n)) - codeSite n z idx‖ ^ 2) -
      ((T.card : ℝ) / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ));
    val = 1 - ((T.card : ℝ) / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ)) ∧
      1 - (1 - 1 / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ)) ≤ val ∧
      0 < 1 - (1 - 1 / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ)) := by
  intro val
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_nat : Fintype.card (Fin (n - 1) × Bool × Bool) = 4 * (n - 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hM_real : (4 * ((n : ℝ) - 1)) = ((4 * (n - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hM_ge4 : (4 : ℝ) ≤ 4 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hT_pos_nat : 0 < T.card := Finset.Nonempty.card_pos hT_ne
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT_pos_nat
  have hT_lt : T.card < 4 * (n - 1) := by
    have := Finset.card_lt_card hT_ssub
    rwa [Finset.card_univ, hM_nat] at this
  have hT_le : (T.card : ℝ) ≤ 4 * ((n : ℝ) - 1) - 1 := by
    have hle_nat : T.card + 1 ≤ 4 * (n - 1) := by omega
    have hle_r : (T.card : ℝ) + 1 ≤ ((4 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hle_nat
    linarith [hM_real]
  have hsum : ∀ idx ∈ T, ‖(0 : EuclideanSpace ℝ (Fin n)) - codeSite n z idx‖ ^ 2 = 1 := by
    intro idx _
    rw [zero_sub, norm_neg]
    exact norm_sq_codeSite_eq_one hn hz_lo hz_hi idx
  have hval_eq : val = 1 - ((T.card : ℝ) / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ)) := by
    dsimp [val]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hT_pos.ne']
  refine ⟨hval_eq, ?_, ?_⟩
  · rw [hval_eq]
    have hfrac_le : (T.card : ℝ) / (4 * ((n : ℝ) - 1)) ≤ 1 - 1 / (4 * ((n : ℝ) - 1)) := by
      have h_eq : 1 - 1 / (4 * ((n : ℝ) - 1)) =
          (4 * ((n : ℝ) - 1) - 1) / (4 * ((n : ℝ) - 1)) := by
        rw [one_sub_div (by linarith)]
      rw [h_eq]
      exact div_le_div_of_nonneg_right hT_le (by linarith)
    have hrpow_le := Real.rpow_le_rpow (z := 2 / (n : ℝ)) (by positivity) hfrac_le (by positivity)
    linarith
  · have hbase_pos : 0 ≤ 1 - 1 / (4 * ((n : ℝ) - 1)) := by
      have : 1 / (4 * ((n : ℝ) - 1)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    have hbase_lt : 1 - 1 / (4 * ((n : ℝ) - 1)) < 1 := by
      have : 0 < 1 / (4 * ((n : ℝ) - 1)) := by positivity
      linarith
    have hrpow_lt : (1 - 1 / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ)) < 1 :=
      Real.rpow_lt_one hbase_pos hbase_lt (by positivity)
    linarith

/-! ## 2. Universal Positive-Kernel Star-Cone Riesz Obstruction & Skewed `2`-Atom Maximizer -/

/-- Effective reduced sphere-separation radius `R̃_{n,z} = 1 - z / (4n)`. -/
noncomputable def R_tilde (n : ℕ) (z : ℝ) : ℝ :=
  1 - z / (4 * (n : ℝ))

private theorem one_sub_mul_le_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * t ≤ (1 - t) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_pow ht0 ht1 k
    push_cast
    have h_step : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h_sq_nn : 0 ≤ (k : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)
    calc 1 - ((k : ℝ) + 1) * t
        ≤ 1 - ((k : ℝ) + 1) * t + (k : ℝ) * t ^ 2 := by linarith
      _ = (1 - (k : ℝ) * t) * (1 - t) := by ring
      _ ≤ (1 - t) ^ (k + 1) := by simpa [pow_succ] using h_step

/-- Exact algebraic constant chain for `R_tilde n z`:
for `n ≥ 2` and `z ∈ (0, 1)`, `√(1 - z) < R_tilde n z`, `(3/8) * z ≤ R_tilde n z - √(1 - z)`,
`R_tilde n z ^ (-(n - 1)) < 4 / 3`, and
`R_tilde n z ^ (-(n - 1)) / (R_tilde n z - √(1 - z)) < (32 / 9) / z < 4 / z`. -/
theorem R_tilde_algebraic_bounds {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Real.sqrt (1 - z) < R_tilde n z ∧
      (3 / 8 : ℝ) * z ≤ R_tilde n z - Real.sqrt (1 - z) ∧
      (R_tilde n z) ^ (-((n - 1 : ℕ) : ℝ)) < 4 / 3 ∧
      (R_tilde n z) ^ (-((n - 1 : ℕ) : ℝ)) / (R_tilde n z - Real.sqrt (1 - z)) < (32 / 9) / z ∧
      (32 / 9 : ℝ) / z < 4 / z := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrt_lt : Real.sqrt (1 - z) < 1 - z / 2 := by
    have h1 : 0 ≤ Real.sqrt (1 - z) := Real.sqrt_nonneg _
    have h2 : 0 ≤ 1 - z / 2 := by linarith
    rw [← sq_lt_sq₀ h1 h2, Real.sq_sqrt (by linarith)]
    nlinarith
  have hdiv_le : z / (4 * (n : ℝ)) ≤ z / 8 :=
    div_le_div_of_nonneg_left hz0.le (by norm_num) (by linarith)
  have hgap_lt : (3 / 8 : ℝ) * z < R_tilde n z - Real.sqrt (1 - z) := by
    unfold R_tilde
    linarith
  have hR_pos : 0 < R_tilde n z := by
    unfold R_tilde
    linarith
  have hpow_gt : (3 / 4 : ℝ) < (R_tilde n z) ^ (n - 1) := by
    have ht0 : 0 ≤ z / (4 * (n : ℝ)) := by positivity
    have ht1 : z / (4 * (n : ℝ)) ≤ 1 := by linarith
    have hbern := one_sub_mul_le_pow ht0 ht1 (n - 1)
    have h_sub : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
    have hmul_lt : ((n - 1 : ℕ) : ℝ) * (z / (4 * (n : ℝ))) < 1 / 4 := by
      have h1 : ((n - 1 : ℕ) : ℝ) * (z / (4 * (n : ℝ))) < (n : ℝ) * (1 / (4 * (n : ℝ))) := by
        have h_z4 : z / (4 * (n : ℝ)) < 1 / (4 * (n : ℝ)) :=
          div_lt_div_of_pos_right hz1 (by positivity)
        have hk_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc ((n - 1 : ℕ) : ℝ) * (z / (4 * (n : ℝ)))
            ≤ ((n - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left h_z4.le hk_nn
          _ < (n : ℝ) * (1 / (4 * (n : ℝ))) :=
              mul_lt_mul_of_pos_right h_sub (by positivity)
      have h2 : (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 4 := by field_simp
      linarith
    unfold R_tilde
    linarith
  have hrpow_lt : (R_tilde n z) ^ (-((n - 1 : ℕ) : ℝ)) < 4 / 3 := by
    rw [Real.rpow_neg hR_pos.le, Real.rpow_natCast]
    have hpow_pos : 0 < (R_tilde n z) ^ (n - 1) := by linarith
    rw [inv_eq_one_div, div_lt_div_iff₀ hpow_pos (by norm_num)]
    linarith
  have hgap_pos : 0 < R_tilde n z - Real.sqrt (1 - z) := by linarith
  have hrat_lt :
      (R_tilde n z) ^ (-((n - 1 : ℕ) : ℝ)) / (R_tilde n z - Real.sqrt (1 - z)) < (32 / 9) / z := by
    have hrpow_pos : 0 < (R_tilde n z) ^ (-((n - 1 : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos hR_pos _
    rw [div_lt_div_iff₀ hgap_pos hz0]
    calc (R_tilde n z) ^ (-((n - 1 : ℕ) : ℝ)) * z
        < (4 / 3 : ℝ) * z := mul_lt_mul_of_pos_right hrpow_lt hz0
      _ = (32 / 9 : ℝ) * ((3 / 8 : ℝ) * z) := by ring
      _ < (32 / 9 : ℝ) * (R_tilde n z - Real.sqrt (1 - z)) :=
        mul_lt_mul_of_pos_left hgap_lt (by norm_num)
  have h32_lt : (32 / 9 : ℝ) / z < 4 / z :=
    div_lt_div_of_pos_right (by norm_num) hz0
  exact ⟨by linarith, hgap_lt.le, hrpow_lt, hrat_lt, h32_lt⟩

/-- Cone-ray to unit-sphere triangle-inequality lower bound:
for any `p₁` on `S^{n-1}`, any unit direction `u` in the polar cap `⟪u, -e_n⟫ ≥ cos ϑ_*`
with `0 ≤ ϑ_* ≤ z / (4 n √(1 - z))`, and `ρ ∈ [0, √(1 - z)]`,
`‖c₁ + ρ • u - p₁‖ ≥ R_tilde n z - √(1 - z) + ρ`. -/
theorem cone_ray_sphere_dist_lower_bound {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    {p₁ u : EuclideanSpace ℝ (Fin n)} (hp₁ : ‖p₁‖ = 1) (hu : ‖u‖ = 1)
    {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ_hi : ϑ ≤ z / (4 * (n : ℝ) * Real.sqrt (1 - z)))
    (hcap : Real.cos ϑ ≤ ⟪u, -EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)⟫)
    {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ Real.sqrt (1 - z)) :
    let c₁ : EuclideanSpace ℝ (Fin n) :=
      Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ);
    R_tilde n z - Real.sqrt (1 - z) + ρ ≤ ‖c₁ + ρ • u - p₁‖ := by
  intro c₁
  let e_n : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)
  have hen_norm : ‖e_n‖ = 1 := by
    have hsq : ‖e_n‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_single_single]
      simp
    nlinarith [norm_nonneg e_n]
  have hchord_sq : ‖u + e_n‖ ^ 2 ≤ ϑ ^ 2 := by
    have hexp : ‖u + e_n‖ ^ 2 = 2 * (1 - ⟪u, -e_n⟫) := by
      rw [norm_add_sq_real, hu, hen_norm, inner_neg_right]
      ring
    have hcos_id : 1 - Real.cos ϑ = 2 * Real.sin (ϑ / 2) ^ 2 := by
      have h2 : ϑ = 2 * (ϑ / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
    have hsin_le : Real.sin (ϑ / 2) ^ 2 ≤ (ϑ / 2) ^ 2 := by
      have habs : |Real.sin (ϑ / 2)| ≤ |ϑ / 2| := Real.abs_sin_le_abs
      have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hpow
    linarith
  have hchord : ‖u + e_n‖ ≤ ϑ := by
    have := (sq_le_sq₀ (norm_nonneg _) hϑ0).mp hchord_sq
    exact this
  let x₁ : EuclideanSpace ℝ (Fin n) := c₁ + Real.sqrt (1 - z) • u
  have hx₁_eq : x₁ = Real.sqrt (1 - z) • (u + e_n) := by
    dsimp [x₁, c₁, e_n]
    rw [smul_add, add_comm]
  have hs1_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr (by linarith)
  have hx₁_norm : ‖x₁‖ ≤ z / (4 * (n : ℝ)) := by
    rw [hx₁_eq, norm_smul, Real.norm_of_nonneg hs1_pos.le]
    calc Real.sqrt (1 - z) * ‖u + e_n‖
        ≤ Real.sqrt (1 - z) * ϑ := mul_le_mul_of_nonneg_left hchord hs1_pos.le
      _ ≤ Real.sqrt (1 - z) * (z / (4 * (n : ℝ) * Real.sqrt (1 - z))) :=
        mul_le_mul_of_nonneg_left hϑ_hi hs1_pos.le
      _ = z / (4 * (n : ℝ)) := by
        have hs_ne : Real.sqrt (1 - z) ≠ 0 := hs1_pos.ne'
        field_simp
  let y₁ : EuclideanSpace ℝ (Fin n) := c₁ + ρ • u
  have hyx_norm : ‖y₁ - x₁‖ = Real.sqrt (1 - z) - ρ := by
    have hdiff : y₁ - x₁ = (ρ - Real.sqrt (1 - z)) • u := by
      dsimp [y₁, x₁]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    rw [hdiff, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have htri : ‖p₁‖ ≤ ‖y₁ - p₁‖ + ‖y₁ - x₁‖ + ‖x₁‖ := by
    have hp_decomp : p₁ = (p₁ - y₁) + (y₁ - x₁) + x₁ := by abel
    calc ‖p₁‖ = ‖(p₁ - y₁) + (y₁ - x₁) + x₁‖ := by rw [← hp_decomp]
      _ ≤ ‖(p₁ - y₁) + (y₁ - x₁)‖ + ‖x₁‖ := norm_add_le _ _
      _ ≤ ‖p₁ - y₁‖ + ‖y₁ - x₁‖ + ‖x₁‖ := by linarith [norm_add_le (p₁ - y₁) (y₁ - x₁)]
      _ = ‖y₁ - p₁‖ + ‖y₁ - x₁‖ + ‖x₁‖ := by rw [norm_sub_rev]
  unfold R_tilde
  linarith [hp₁, htri, hyx_norm, hx₁_norm]

/-- Exact 1D cone-shell Riesz integral bound:
for `n ≥ 2` and `z ∈ (0, 1)`,
`∫ ρ in 0..√(1 - z), ρ^(n - 1) / (R_tilde n z - √(1 - z) + ρ)^n ≤ 4 * (1 - z)^(n / 2) / (n * z)`. -/
theorem cone_shell_riesz_integral_bound {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    (∫ ρ in (0 : ℝ)..Real.sqrt (1 - z),
      ρ ^ (n - 1) / (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n) ≤
      (4 * (1 - z) ^ ((n : ℝ) / 2)) / ((n : ℝ) * z) := by
  obtain ⟨hR_gt, hgap_ge, hrpow_lt, hrat_lt, h32_lt⟩ := R_tilde_algebraic_bounds hn hz0 hz1
  let a : ℝ := R_tilde n z - Real.sqrt (1 - z)
  let r : ℝ := Real.sqrt (1 - z)
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have har_eq : a + r = R_tilde n z := by dsimp [a, r]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let F : ℝ → ℝ := fun ρ => (((n : ℝ) * a)⁻¹) * (ρ / (a + ρ)) ^ n
  have h_deriv : ∀ ρ ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt F (ρ ^ (n - 1) / (a + ρ) ^ (n + 1)) ρ := by
    intro ρ hρ
    rw [Set.uIcc_of_le hr_pos.le] at hρ
    have hap_pos : 0 < a + ρ := by linarith [hρ.1]
    have hd_id : HasDerivAt (fun x : ℝ => x) 1 ρ := hasDerivAt_id ρ
    have hd_den : HasDerivAt (fun x : ℝ => a + x) 1 ρ := by
      simpa using (hasDerivAt_id ρ).const_add a
    have hd_div : HasDerivAt (fun x : ℝ => x / (a + x)) (a / (a + ρ) ^ 2) ρ := by
      convert hd_id.div hd_den hap_pos.ne' using 1
      ring
    have hd_pow : HasDerivAt (fun x : ℝ => (x / (a + x)) ^ n)
        ((n : ℝ) * (ρ / (a + ρ)) ^ (n - 1) * (a / (a + ρ) ^ 2)) ρ :=
      hd_div.pow n
    convert hd_pow.const_mul (((n : ℝ) * a)⁻¹) using 1
    rw [div_pow]
    have hpow_comb : (a + ρ) ^ (n - 1) * (a + ρ) ^ 2 = (a + ρ) ^ (n + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hap_ne : a + ρ ≠ 0 := hap_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have ha_ne : a ≠ 0 := ha_pos.ne'
    field_simp
    rw [← hpow_comb]
    ring
  have hcont_g1 : ContinuousOn (fun ρ : ℝ => ρ ^ (n - 1) / (a + ρ) ^ n) (Set.uIcc 0 r) := by
    refine ContinuousOn.div (continuousOn_id.pow (n - 1))
      ((continuousOn_const.add continuousOn_id).pow n) fun ρ hρ => ?_
    rw [Set.uIcc_of_le hr_pos.le] at hρ
    change (a + ρ) ^ n ≠ 0
    exact pow_ne_zero _ (by linarith [hρ.1])
  have hcont_g2 :
      ContinuousOn (fun ρ : ℝ => ρ ^ (n - 1) / (a + ρ) ^ (n + 1)) (Set.uIcc 0 r) := by
    refine ContinuousOn.div (continuousOn_id.pow (n - 1))
      ((continuousOn_const.add continuousOn_id).pow (n + 1)) fun ρ hρ => ?_
    rw [Set.uIcc_of_le hr_pos.le] at hρ
    change (a + ρ) ^ (n + 1) ≠ 0
    exact pow_ne_zero _ (by linarith [hρ.1])
  have hint_g1 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (n - 1) / (a + ρ) ^ n) volume 0 r :=
    hcont_g1.intervalIntegrable
  have hint_g2 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (n - 1) / (a + ρ) ^ (n + 1)) volume 0 r :=
    hcont_g2.intervalIntegrable
  have hftc : (∫ ρ in (0 : ℝ)..r, ρ ^ (n - 1) / (a + ρ) ^ (n + 1)) = F r - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hint_g2
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [zero_div, zero_pow (by omega : n ≠ 0), mul_zero]
  have h_pt : ∀ ρ ∈ Set.Icc (0 : ℝ) r,
      ρ ^ (n - 1) / (a + ρ) ^ n ≤ (a + r) * (ρ ^ (n - 1) / (a + ρ) ^ (n + 1)) := by
    intro ρ hρ
    have hap_pos : 0 < a + ρ := by linarith [hρ.1]
    have h_ident : ρ ^ (n - 1) / (a + ρ) ^ n =
        (a + ρ) * (ρ ^ (n - 1) / (a + ρ) ^ (n + 1)) := by
      rw [pow_succ (a + ρ) n]
      have hap_ne : a + ρ ≠ 0 := hap_pos.ne'
      field_simp
    rw [h_ident]
    have h_nn : 0 ≤ ρ ^ (n - 1) / (a + ρ) ^ (n + 1) :=
      div_nonneg (pow_nonneg hρ.1 _) (pow_nonneg hap_pos.le _)
    exact mul_le_mul_of_nonneg_right (by linarith [hρ.2]) h_nn
  have hmono := intervalIntegral.integral_mono_on hr_pos.le hint_g1 (hint_g2.const_mul (a + r)) h_pt
  rw [intervalIntegral.integral_const_mul, hftc, hF0, sub_zero] at hmono
  have hr_pow : r ^ n = (1 - z) ^ ((n : ℝ) / 2) := by
    dsimp [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 - z)]
    ring_nf
  have hR_pos : 0 < R_tilde n z := by linarith [hr_pos]
  have h_rhs_eq : (a + r) * F r =
      ((1 - z) ^ ((n : ℝ) / 2) / (n : ℝ)) *
        ((R_tilde n z) ^ (-((n - 1 : ℕ) : ℝ)) / a) := by
    dsimp [F]
    rw [har_eq, div_pow, hr_pow, Real.rpow_neg hR_pos.le, Real.rpow_natCast]
    have hR_pow_split : (R_tilde n z) ^ n = (R_tilde n z) ^ (n - 1) * R_tilde n z := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hR_pow_split]
    have hR_ne : R_tilde n z ≠ 0 := hR_pos.ne'
    have hRn1_ne : (R_tilde n z) ^ (n - 1) ≠ 0 := pow_ne_zero _ hR_ne
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have ha_ne : a ≠ 0 := ha_pos.ne'
    field_simp
  have hrat4 : (R_tilde n z) ^ (-((n - 1 : ℕ) : ℝ)) / a < 4 / z := by
    dsimp [a]; linarith
  have h_strict : (a + r) * F r < (4 * (1 - z) ^ ((n : ℝ) / 2)) / ((n : ℝ) * z) := by
    rw [h_rhs_eq]
    have hpref_pos : 0 < (1 - z) ^ ((n : ℝ) / 2) / (n : ℝ) := by
      have : 0 < (1 - z) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
      positivity
    calc ((1 - z) ^ ((n : ℝ) / 2) / (n : ℝ)) * ((R_tilde n z) ^ (-((n - 1 : ℕ) : ℝ)) / a)
        < ((1 - z) ^ ((n : ℝ) / 2) / (n : ℝ)) * (4 / z) :=
          mul_lt_mul_of_pos_left hrat4 hpref_pos
      _ = (4 * (1 - z) ^ ((n : ℝ) / 2)) / ((n : ℝ) * z) := by ring
  exact le_trans hmono h_strict.le

/-- Normalized form of `cone_shell_riesz_integral_bound`: dividing by `(1 - z)^((n - 2)/2)`
yields `≤ 4 * (1 - z) / (n * z)`. -/
theorem cone_shell_riesz_integral_normalized_bound {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    (∫ ρ in (0 : ℝ)..Real.sqrt (1 - z),
      ρ ^ (n - 1) / (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n) /
        (1 - z) ^ (((n : ℝ) - 2) / 2) ≤
      4 * (1 - z) / ((n : ℝ) * z) := by
  have h1z_pos : 0 < 1 - z := by linarith
  have hden_pos : 0 < (1 - z) ^ (((n : ℝ) - 2) / 2) := Real.rpow_pos_of_pos h1z_pos _
  have hbound := div_le_div_of_nonneg_right
    (cone_shell_riesz_integral_bound hn hz0 hz1) hden_pos.le
  refine le_trans hbound (le_of_eq ?_)
  have hrpow_div :
      (1 - z) ^ ((n : ℝ) / 2) / (1 - z) ^ (((n : ℝ) - 2) / 2) = 1 - z := by
    rw [← Real.rpow_sub h1z_pos]
    have hexp : (n : ℝ) / 2 - ((n : ℝ) - 2) / 2 = 1 := by ring
    rw [hexp, Real.rpow_one]
  calc (4 * (1 - z) ^ ((n : ℝ) / 2) / ((n : ℝ) * z)) / (1 - z) ^ (((n : ℝ) - 2) / 2)
      = (4 / ((n : ℝ) * z)) *
          ((1 - z) ^ ((n : ℝ) / 2) / (1 - z) ^ (((n : ℝ) - 2) / 2)) := by ring
    _ = 4 * (1 - z) / ((n : ℝ) * z) := by rw [hrpow_div]; ring

/-- Logarithmic scale-window normalization `∫_{R_min}^{W R_min} R⁻¹ dR = log W`
(`R_min > 0`, `W > 1`). -/
theorem integral_inv_scale_window {R_min W : ℝ} (hR : 0 < R_min) (hW : 1 < W) :
    (∫ R in R_min..(W * R_min), R⁻¹) = Real.log W := by
  have hle : R_min ≤ W * R_min := by nlinarith
  have h_deriv : ∀ R ∈ Set.uIcc R_min (W * R_min), HasDerivAt Real.log R⁻¹ R := by
    intro R hR_mem
    rw [Set.uIcc_of_le hle] at hR_mem
    exact Real.hasDerivAt_log (by linarith [hR_mem.1])
  have h_cont : ContinuousOn (fun R : ℝ => R⁻¹) (Set.uIcc R_min (W * R_min)) := by
    refine continuousOn_id.inv₀ fun R hR_mem => ?_
    rw [Set.uIcc_of_le hle] at hR_mem
    change R ≠ 0
    linarith [hR_mem.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_cont.intervalIntegrable,
    Real.log_mul (by linarith) hR.ne']
  ring

/-- Scale-dilation identity and Riesz upper bound for a radial-average kernel `K_rad`
with unit-mass normalization `∫_{(0, ∞)} r^(n - 1) K_rad(r) dr = 1 / (n * ω_n)`. -/
theorem scale_dilation_radial_kernel_bound {n : ℕ} (hn : 1 ≤ n)
    {R_min W d : ℝ} (hR : 0 < R_min) (hW : 1 < W) (hd : 0 < d)
    {K_rad : ℝ → ℝ}
    (hK_nonneg : ∀ r > 0, 0 ≤ K_rad r)
    (hK_int : IntegrableOn (fun r : ℝ => r ^ (n - 1) * K_rad r) (Set.Ioi 0) volume)
    (hK_norm : (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * K_rad r) = 1 / ((n : ℝ) * omega_n n)) :
    d ^ n * (∫ R in R_min..(W * R_min), R ^ (n - 1) * K_rad (R * d)) =
        (∫ r in (R_min * d)..(W * R_min * d), r ^ (n - 1) * K_rad r) ∧
      (∫ R in R_min..(W * R_min), R ^ (n - 1) * K_rad (R * d)) ≤
        1 / (((n : ℝ) * omega_n n) * d ^ n) := by
  have hd_split : d ^ n = d * d ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have h_ident :
      d ^ n * (∫ R in R_min..(W * R_min), R ^ (n - 1) * K_rad (R * d)) =
        (∫ r in (R_min * d)..(W * R_min * d), r ^ (n - 1) * K_rad r) := by
    have h_comp := intervalIntegral.integral_comp_mul_right
      (fun r : ℝ => r ^ (n - 1) * K_rad r) hd.ne' (a := R_min) (b := W * R_min)
    simp only [smul_eq_mul] at h_comp
    have h_comp' :
        d * (∫ x in R_min..(W * R_min), (x * d) ^ (n - 1) * K_rad (x * d)) =
          (∫ r in (R_min * d)..(W * R_min * d), r ^ (n - 1) * K_rad r) := by
      rw [h_comp, mul_inv_cancel_left₀ hd.ne']
    rw [← h_comp', hd_split, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun R _ => ?_
    rw [mul_pow]
    ring
  refine ⟨h_ident, ?_⟩
  have hab : R_min * d ≤ W * R_min * d :=
    mul_le_mul_of_nonneg_right (by nlinarith) hd.le
  have h_le_norm :
      (∫ r in (R_min * d)..(W * R_min * d), r ^ (n - 1) * K_rad r) ≤
        1 / ((n : ℝ) * omega_n n) := by
    rw [intervalIntegral.integral_of_le hab, ← hK_norm]
    refine setIntegral_mono_set hK_int ?_ ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
      exact mul_nonneg (pow_nonneg hr.out.le _) (hK_nonneg r hr.out)
    · refine Filter.Eventually.of_forall fun r hr => ?_
      have : 0 < R_min * d := mul_pos hR hd
      exact lt_trans this hr.1
  have hd_pow_pos : 0 < d ^ n := pow_pos hd n
  have hnom_pos : 0 < (n : ℝ) * omega_n n :=
    mul_pos (by exact_mod_cast hn) (omega_n_pos n)
  have hnom_ne : (n : ℝ) * omega_n n ≠ 0 := hnom_pos.ne'
  rw [le_div_iff₀ (mul_pos hnom_pos hd_pow_pos)]
  have h_rearr :
      (∫ R in R_min..(W * R_min), R ^ (n - 1) * K_rad (R * d)) *
        ((n : ℝ) * omega_n n * d ^ n) =
      ((n : ℝ) * omega_n n) *
        (d ^ n * (∫ R in R_min..(W * R_min), R ^ (n - 1) * K_rad (R * d))) := by ring
  rw [h_rearr, h_ident]
  calc ((n : ℝ) * omega_n n) * (∫ r in (R_min * d)..(W * R_min * d), r ^ (n - 1) * K_rad r)
      ≤ ((n : ℝ) * omega_n n) * (1 / ((n : ℝ) * omega_n n)) :=
        mul_le_mul_of_nonneg_left h_le_norm hnom_pos.le
    _ = 1 := mul_one_div_cancel hnom_ne

/-- Universal positive-kernel scale-averaging star-cone Riesz obstruction: for any continuous nonnegative radial-average profile `K_rad` on `(0, ∞)`
with `∫_{(0, ∞)} r^(n - 1) K_rad(r) dr = 1 / (n * ω_n)` and any continuous ray-separation profile
`d(ρ) ≥ R_tilde n z - √(1 - z) + ρ` on `[0, √(1 - z)]`, both the `dR / (R log W)` scale average and
the minimum over `R ∈ [R_min, W R_min]` are bounded by `4 (1 - z) / (n z log W)`, forcing any
uniform cellwise star-cone lower factor `M⁻¹` to lose at least `M ≥ (n z / (4 (1 - z))) log W`. -/
theorem star_cone_riesz_scale_averaging_obstruction {n : ℕ} (hn : 2 ≤ n)
    {z R_min W Θ_star : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hR : 0 < R_min) (hW : 1 < W) (hΘ : 0 < Θ_star)
    {K_rad d : ℝ → ℝ}
    (hK_cont : ContinuousOn K_rad (Set.Ioi 0))
    (hK_nonneg : ∀ r > 0, 0 ≤ K_rad r)
    (hK_int : IntegrableOn (fun r : ℝ => r ^ (n - 1) * K_rad r) (Set.Ioi 0) volume)
    (hK_norm : (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * K_rad r) = 1 / ((n : ℝ) * omega_n n))
    (hd_cont : ContinuousOn d (Set.Icc 0 (Real.sqrt (1 - z))))
    (hd_lb : ∀ ρ ∈ Set.Icc (0 : ℝ) (Real.sqrt (1 - z)),
      R_tilde n z - Real.sqrt (1 - z) + ρ ≤ d ρ) :
    let F : ℝ → ℝ := fun R =>
      (n : ℝ) * omega_n n * Θ_star *
        (∫ ρ in (0 : ℝ)..Real.sqrt (1 - z), R ^ n * ρ ^ (n - 1) * K_rad (R * d ρ));
    let denom : ℝ := (1 - z) ^ (((n : ℝ) - 2) / 2) * Θ_star;
    (Real.log W)⁻¹ * (∫ R in R_min..(W * R_min), (F R / denom) * R⁻¹) ≤
        4 * (1 - z) / ((n : ℝ) * z * Real.log W) ∧
      (∃ R ∈ Set.Icc R_min (W * R_min),
        F R / denom ≤ 4 * (1 - z) / ((n : ℝ) * z * Real.log W)) ∧
      (∀ M : ℝ, 0 < M →
        (∀ R ∈ Set.Icc R_min (W * R_min), M⁻¹ * denom ≤ F R) →
        ((n : ℝ) * z / (4 * (1 - z))) * Real.log W ≤ M) := by
  intro F denom
  obtain ⟨_, hgap_ge, _, _, _⟩ := R_tilde_algebraic_bounds hn hz0 hz1
  let r_max : ℝ := Real.sqrt (1 - z)
  have hr_pos : 0 < r_max := Real.sqrt_pos.mpr (by linarith)
  have hR_le : R_min ≤ W * R_min := by nlinarith
  have hlog_pos : 0 < Real.log W := Real.log_pos hW
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1z_pos : 0 < 1 - z := by linarith
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    exact mul_pos (Real.rpow_pos_of_pos h1z_pos _) hΘ
  have hd_pos : ∀ ρ ∈ Set.Icc (0 : ℝ) r_max, 0 < d ρ := by
    intro ρ hρ
    have hgap_pos : 0 < R_tilde n z - Real.sqrt (1 - z) := by linarith
    linarith [hd_lb ρ hρ, hρ.1]
  have h_joint_cont : ContinuousOn
      (fun p : ℝ × ℝ => p.1 ^ (n - 1) * p.2 ^ (n - 1) * K_rad (p.1 * d p.2))
      (Set.uIcc R_min (W * R_min) ×ˢ Set.uIcc 0 r_max) := by
    rw [Set.uIcc_of_le hR_le, Set.uIcc_of_le hr_pos.le]
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ (n - 1) * p.2 ^ (n - 1))
        (Set.Icc R_min (W * R_min) ×ˢ Set.Icc 0 r_max) :=
      (continuous_fst.continuousOn.pow _).mul (continuous_snd.continuousOn.pow _)
    have hc_arg : ContinuousOn (fun p : ℝ × ℝ => p.1 * d p.2)
        (Set.Icc R_min (W * R_min) ×ˢ Set.Icc 0 r_max) :=
      continuous_fst.continuousOn.mul (hd_cont.comp continuous_snd.continuousOn fun p hp => hp.2)
    have hc_k : ContinuousOn (fun p : ℝ × ℝ => K_rad (p.1 * d p.2))
        (Set.Icc R_min (W * R_min) ×ˢ Set.Icc 0 r_max) := by
      refine hK_cont.comp hc_arg ?_
      intro p hp
      exact Set.mem_Ioi.mpr (mul_pos (by linarith [hp.1.1]) (hd_pos p.2 hp.2))
    exact hc1.mul hc_k
  have h_integrand_eq : ∀ R ∈ Set.uIcc R_min (W * R_min),
      (F R / denom) * R⁻¹ =
        (((n : ℝ) * omega_n n * Θ_star) / denom) *
          (∫ ρ in (0 : ℝ)..r_max, R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ)) := by
    intro R hR_mem
    rw [Set.uIcc_of_le hR_le] at hR_mem
    have hR_pos : 0 < R := by linarith [hR_mem.1]
    have hR_split : R ^ n = R * R ^ (n - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    dsimp [F]
    have h_pull :
        (∫ ρ in (0 : ℝ)..r_max, R ^ n * ρ ^ (n - 1) * K_rad (R * d ρ)) =
          R * (∫ ρ in (0 : ℝ)..r_max, R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ρ _ => ?_
      rw [hR_split]; ring
    rw [h_pull]
    have hR_ne : R ≠ 0 := hR_pos.ne'
    field_simp
  have h_prod_int : IntegrableOn
      (Function.uncurry fun R ρ : ℝ => R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ))
      (Set.uIoc R_min (W * R_min) ×ˢ Set.uIoc 0 r_max) volume :=
    (h_joint_cont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have h_swap := intervalIntegral_intervalIntegral_swap
    (F := fun R ρ : ℝ => R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ))
    (a := R_min) (b := W * R_min) (c := (0 : ℝ)) (d := r_max) h_prod_int
  have h_inner_le : ∀ ρ ∈ Set.Icc (0 : ℝ) r_max,
      (∫ R in R_min..(W * R_min), R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ)) ≤
        (1 / ((n : ℝ) * omega_n n)) *
          (ρ ^ (n - 1) / (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n) := by
    intro ρ hρ
    have h_factor :
        (∫ R in R_min..(W * R_min), R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ)) =
          ρ ^ (n - 1) * (∫ R in R_min..(W * R_min), R ^ (n - 1) * K_rad (R * d ρ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun R _ => by ring
    rw [h_factor]
    have hd_p : 0 < d ρ := hd_pos ρ hρ
    have h_dil := (scale_dilation_radial_kernel_bound (by omega) hR hW hd_p
      hK_nonneg hK_int hK_norm).2
    have hgap_pos : 0 < R_tilde n z - Real.sqrt (1 - z) + ρ := by
      have : 0 < R_tilde n z - Real.sqrt (1 - z) := by linarith
      linarith [hρ.1]
    have hd_pow_ge : (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n ≤ (d ρ) ^ n :=
      pow_le_pow_left₀ hgap_pos.le (hd_lb ρ hρ) n
    have hnom_pos : 0 < (n : ℝ) * omega_n n := mul_pos hn_pos (omega_n_pos n)
    have h_inv_le : 1 / (((n : ℝ) * omega_n n) * (d ρ) ^ n) ≤
        1 / (((n : ℝ) * omega_n n) * (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n) :=
      one_div_le_one_div_of_le (mul_pos hnom_pos (pow_pos hgap_pos n))
        (mul_le_mul_of_nonneg_left hd_pow_ge hnom_pos.le)
    calc ρ ^ (n - 1) * (∫ R in R_min..(W * R_min), R ^ (n - 1) * K_rad (R * d ρ))
        ≤ ρ ^ (n - 1) * (1 / (((n : ℝ) * omega_n n) * (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n)) :=
          mul_le_mul_of_nonneg_left (le_trans h_dil h_inv_le) (pow_nonneg hρ.1 _)
      _ = (1 / ((n : ℝ) * omega_n n)) *
            (ρ ^ (n - 1) / (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n) := by ring
  have h_prod_meas : Integrable
      (Function.uncurry fun R ρ : ℝ => R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ))
      ((volume.restrict (Set.uIoc R_min (W * R_min))).prod (volume.restrict (Set.uIoc 0 r_max))) := by
    have h1 := h_prod_int
    rwa [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at h1
  have hint_lhs : IntervalIntegrable
      (fun ρ : ℝ => ∫ R in R_min..(W * R_min), R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ))
      volume 0 r_max := by
    rw [intervalIntegrable_iff, IntegrableOn]
    have h_eq_fn : (fun ρ : ℝ => ∫ R in R_min..(W * R_min), R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ)) =
        (fun ρ : ℝ => ∫ R in Set.uIoc R_min (W * R_min), R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ)) := by
      ext ρ
      rw [intervalIntegral.integral_of_le hR_le, Set.uIoc_of_le hR_le]
    rw [h_eq_fn]
    exact h_prod_meas.swap.integral_prod_left
  have hint_rhs : IntervalIntegrable
      (fun ρ : ℝ => (1 / ((n : ℝ) * omega_n n)) *
        (ρ ^ (n - 1) / (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n))
      volume 0 r_max := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.div (continuousOn_id.pow _)
      ((continuousOn_const.add continuousOn_id).pow _) fun ρ hρ => ?_)
    rw [Set.uIcc_of_le hr_pos.le] at hρ
    change (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n ≠ 0
    have : 0 < R_tilde n z - Real.sqrt (1 - z) := by linarith
    exact pow_ne_zero _ (by linarith [hρ.1])
  have h_avg_bound :
      (Real.log W)⁻¹ * (∫ R in R_min..(W * R_min), (F R / denom) * R⁻¹) ≤
        4 * (1 - z) / ((n : ℝ) * z * Real.log W) := by
    rw [intervalIntegral.integral_congr h_integrand_eq, intervalIntegral.integral_const_mul,
      h_swap]
    have hmono := intervalIntegral.integral_mono_on hr_pos.le hint_lhs hint_rhs h_inner_le
    rw [intervalIntegral.integral_const_mul] at hmono
    have hpref_pos : 0 ≤ (Real.log W)⁻¹ * (((n : ℝ) * omega_n n * Θ_star) / denom) := by
      have : 0 ≤ (n : ℝ) * omega_n n * Θ_star :=
        mul_nonneg (mul_nonneg hn_pos.le (omega_n_pos n).le) hΘ.le
      positivity
    have hstep1 :
        (Real.log W)⁻¹ *
          ((((n : ℝ) * omega_n n * Θ_star) / denom) *
            (∫ y in (0 : ℝ)..r_max,
              ∫ x in R_min..(W * R_min), x ^ (n - 1) * y ^ (n - 1) * K_rad (x * d y))) ≤
        (Real.log W)⁻¹ *
          ((((n : ℝ) * omega_n n * Θ_star) / denom) *
            ((1 / ((n : ℝ) * omega_n n)) *
              (∫ ρ in (0 : ℝ)..r_max,
                ρ ^ (n - 1) / (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n))) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hmono hpref_pos
    refine le_trans hstep1 ?_
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hom_ne : omega_n n ≠ 0 := (omega_n_pos n).ne'
    have hΘ_ne : Θ_star ≠ 0 := hΘ.ne'
    have hrpow_ne : (1 - z) ^ (((n : ℝ) - 2) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos h1z_pos _).ne'
    have h_simp :
        (Real.log W)⁻¹ *
          ((((n : ℝ) * omega_n n * Θ_star) / denom) *
            ((1 / ((n : ℝ) * omega_n n)) *
              (∫ ρ in (0 : ℝ)..r_max,
                ρ ^ (n - 1) / (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n))) =
        (Real.log W)⁻¹ *
          ((∫ ρ in (0 : ℝ)..r_max,
              ρ ^ (n - 1) / (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n) /
            (1 - z) ^ (((n : ℝ) - 2) / 2)) := by
      dsimp [denom]
      field_simp
    rw [h_simp]
    have hcone := cone_shell_riesz_integral_normalized_bound hn hz0 hz1
    calc (Real.log W)⁻¹ *
          ((∫ ρ in (0 : ℝ)..r_max,
              ρ ^ (n - 1) / (R_tilde n z - Real.sqrt (1 - z) + ρ) ^ n) /
            (1 - z) ^ (((n : ℝ) - 2) / 2))
        ≤ (Real.log W)⁻¹ * (4 * (1 - z) / ((n : ℝ) * z)) :=
          mul_le_mul_of_nonneg_left hcone (by positivity)
      _ = 4 * (1 - z) / ((n : ℝ) * z * Real.log W) := by ring
  have h_exists : ∃ R ∈ Set.Icc R_min (W * R_min),
      F R / denom ≤ 4 * (1 - z) / ((n : ℝ) * z * Real.log W) := by
    let B : ℝ := 4 * (1 - z) / ((n : ℝ) * z * Real.log W)
    by_contra! h_gt
    have hint_outer_core : IntervalIntegrable
        (fun R : ℝ => ∫ ρ in (0 : ℝ)..r_max, R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ))
        volume R_min (W * R_min) := by
      rw [intervalIntegrable_iff, IntegrableOn]
      have h_eq_fn : (fun R : ℝ => ∫ ρ in (0 : ℝ)..r_max, R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ)) =
          (fun R : ℝ => ∫ ρ in Set.uIoc 0 r_max, R ^ (n - 1) * ρ ^ (n - 1) * K_rad (R * d ρ)) := by
        ext R
        rw [intervalIntegral.integral_of_le hr_pos.le, Set.uIoc_of_le hr_pos.le]
      rw [h_eq_fn]
      exact h_prod_meas.integral_prod_left
    have hint_g : IntervalIntegrable (fun R : ℝ => (F R / denom) * R⁻¹)
        volume R_min (W * R_min) :=
      (hint_outer_core.const_mul (((n : ℝ) * omega_n n * Θ_star) / denom)).congr
        fun R hRm => (h_integrand_eq R (Set.uIoc_subset_uIcc hRm)).symm
    have hint_B : IntervalIntegrable (fun R : ℝ => B * R⁻¹) volume R_min (W * R_min) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR_le]
      refine continuousOn_const.mul (continuousOn_id.inv₀ fun R hRm => ?_)
      change R ≠ 0
      linarith [hRm.1]
    have h_pos_int : 0 < ∫ R in R_min..(W * R_min), ((F R / denom) * R⁻¹ - B * R⁻¹) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint_g.sub hint_B) ?_ (by nlinarith)
      intro R hRo
      have hRc : R ∈ Set.Icc R_min (W * R_min) := ⟨hRo.1.le, hRo.2.le⟩
      have hR_pos : 0 < R := lt_trans hR hRo.1
      have hdiff : 0 < F R / denom - B := sub_pos.mpr (h_gt R hRc)
      have : (F R / denom) * R⁻¹ - B * R⁻¹ = (F R / denom - B) * R⁻¹ := by ring
      rw [this]
      exact mul_pos hdiff (inv_pos.mpr hR_pos)
    rw [intervalIntegral.integral_sub hint_g hint_B, intervalIntegral.integral_const_mul,
      integral_inv_scale_window hR hW] at h_pos_int
    have h_le_B : ∫ R in R_min..(W * R_min), (F R / denom) * R⁻¹ ≤ B * Real.log W := by
      have hm := mul_le_mul_of_nonneg_right h_avg_bound hlog_pos.le
      have hc : (Real.log W)⁻¹ * (∫ R in R_min..(W * R_min), (F R / denom) * R⁻¹) * Real.log W =
          ∫ R in R_min..(W * R_min), (F R / denom) * R⁻¹ := by
        have : Real.log W ≠ 0 := hlog_pos.ne'
        field_simp
      rw [hc] at hm
      exact hm
    linarith
  refine ⟨h_avg_bound, h_exists, ?_⟩
  intro M hM h_unif
  rcases h_exists with ⟨R₁, hR₁_mem, hR₁_ub⟩
  have hR₁_lb : M⁻¹ ≤ F R₁ / denom := by
    rw [le_div_iff₀ hdenom_pos]
    exact h_unif R₁ hR₁_mem
  have hM_inv : M⁻¹ ≤ 4 * (1 - z) / ((n : ℝ) * z * Real.log W) := le_trans hR₁_lb hR₁_ub
  have hrhs_pos : 0 < 4 * (1 - z) / ((n : ℝ) * z * Real.log W) := by positivity
  have h_mul := mul_le_mul_of_nonneg_left hM_inv hM.le
  rw [mul_inv_cancel₀ hM.ne'] at h_mul
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h_clear : 1 ≤ M * (4 * (1 - z)) / ((n : ℝ) * z * Real.log W) := by
    simpa [mul_div_assoc] using h_mul
  rwa [le_div_iff₀ (by positivity), one_mul] at h_clear

/-- Skewed collinear `2`-atom maximizer:
for every `n ≥ 1` and `z ∈ (0, 1)`, the `2`-atom probability measure with weights
`w₁ = (1 + √(1 - z)) / 2`, `w₂ = (1 - √(1 - z)) / 2` at `p₁ = -(1 - √(1 - z)) e₁`,
`p₂ = +(1 + √(1 - z)) e₁` has total mass `1`, barycenter `0`, variance `z`, strictly disjoint
singleton balls (`w₁^(1/n) + w₂^(1/n) < 2 = ‖p₂ - p₁‖`), unit distance `‖x₀ - p₁‖ = ‖x₀ - p₂‖ = 1 >
max (w₁^(1/n)) (w₂^(1/n))` at `x₀ = √(1 - z) e₁`, and strict super-singleton volume excess
`ω_n < Vol_n(B(p₁, w₁^(1/n)) ∪ B(p₂, w₂^(1/n)) ∪ B(0, √(1 - z)))`. -/
theorem skewed_two_atom_collinear_maximizer {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ);
    let w₁ : ℝ := (1 + Real.sqrt (1 - z)) / 2;
    let w₂ : ℝ := (1 - Real.sqrt (1 - z)) / 2;
    let p₁ : EuclideanSpace ℝ (Fin n) := -(1 - Real.sqrt (1 - z)) • e₁;
    let p₂ : EuclideanSpace ℝ (Fin n) := (1 + Real.sqrt (1 - z)) • e₁;
    let x₀ : EuclideanSpace ℝ (Fin n) := Real.sqrt (1 - z) • e₁;
    0 < w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧
      w₁ • p₁ + w₂ • p₂ = 0 ∧
      w₁ * ‖p₁‖ ^ 2 + w₂ * ‖p₂‖ ^ 2 = z ∧
      w₁ ^ (1 / (n : ℝ)) + w₂ ^ (1 / (n : ℝ)) < 2 ∧
      ‖p₂ - p₁‖ = 2 ∧
      ‖x₀ - p₁‖ = 1 ∧ ‖x₀ - p₂‖ = 1 ∧
      max (w₁ ^ (1 / (n : ℝ))) (w₂ ^ (1 / (n : ℝ))) < 1 ∧
      omega_n n < volume.real (Metric.ball p₁ (w₁ ^ (1 / (n : ℝ))) ∪
        Metric.ball p₂ (w₂ ^ (1 / (n : ℝ))) ∪ Metric.ball 0 (Real.sqrt (1 - z))) := by
  intro e₁ w₁ w₂ p₁ p₂ x₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : Real.sqrt (1 - z) < 1 := by
    calc Real.sqrt (1 - z) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hs_sq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_single_single]
      simp
    nlinarith [norm_nonneg e₁]
  have hw₁_pos : 0 < w₁ := by dsimp [w₁]; linarith
  have hw₂_pos : 0 < w₂ := by dsimp [w₂]; linarith
  have hw₁_lt : w₁ < 1 := by dsimp [w₁]; linarith
  have hw₂_lt : w₂ < 1 := by dsimp [w₂]; linarith
  have hr₁_pos : 0 < w₁ ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hw₁_pos _
  have hr₂_pos : 0 < w₂ ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hw₂_pos _
  have hr₁_lt : w₁ ^ (1 / (n : ℝ)) < 1 := Real.rpow_lt_one hw₁_pos.le hw₁_lt (by positivity)
  have hr₂_lt : w₂ ^ (1 / (n : ℝ)) < 1 := Real.rpow_lt_one hw₂_pos.le hw₂_lt (by positivity)
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; ring
  have hbary : w₁ • p₁ + w₂ • p₂ = 0 := by
    dsimp [w₁, w₂, p₁, p₂]
    rw [smul_smul, smul_smul, ← add_smul]
    have hcoef : (1 + Real.sqrt (1 - z)) / 2 * -(1 - Real.sqrt (1 - z)) +
        (1 - Real.sqrt (1 - z)) / 2 * (1 + Real.sqrt (1 - z)) = 0 := by ring
    rw [hcoef, zero_smul]
  have hp₁_norm : ‖p₁‖ = 1 - Real.sqrt (1 - z) := by
    dsimp [p₁]
    rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
  have hp₂_norm : ‖p₂‖ = 1 + Real.sqrt (1 - z) := by
    dsimp [p₂]
    rw [norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (by linarith)]
  have hvar : w₁ * ‖p₁‖ ^ 2 + w₂ * ‖p₂‖ ^ 2 = z := by
    rw [hp₁_norm, hp₂_norm]
    dsimp [w₁, w₂]
    nlinarith [hs_sq]
  have hp_diff : ‖p₂ - p₁‖ = 2 := by
    have hsub : p₂ - p₁ = (2 : ℝ) • e₁ := by
      dsimp [p₁, p₂]
      rw [← sub_smul]
      congr 1; ring
    rw [hsub, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hx₀_p₁ : ‖x₀ - p₁‖ = 1 := by
    have hsub : x₀ - p₁ = (1 : ℝ) • e₁ := by
      dsimp [x₀, p₁]
      rw [← sub_smul]
      congr 1; ring
    rw [hsub, one_smul, he₁_norm]
  have hx₀_p₂ : ‖x₀ - p₂‖ = 1 := by
    have hsub : x₀ - p₂ = (-1 : ℝ) • e₁ := by
      dsimp [x₀, p₂]
      rw [← sub_smul]
      congr 1; ring
    rw [hsub, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_one]
  refine ⟨hw₁_pos, hw₂_pos, hw_sum, hbary, hvar, by linarith, hp_diff, hx₀_p₁, hx₀_p₂,
    max_lt hr₁_lt hr₂_lt, ?_⟩
  -- Super-singleton volume excess via an explicit interior ball near x₀ inside B(0, √(1 - z))
  let r₁ := w₁ ^ (1 / (n : ℝ))
  let r₂ := w₂ ^ (1 / (n : ℝ))
  let B₁ := Metric.ball p₁ r₁
  let B₂ := Metric.ball p₂ r₂
  let B₀ := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (1 - z))
  have hdisj₁₂ : Disjoint B₁ B₂ := by
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm, norm_sub_rev, hp_diff]
    dsimp [r₁, r₂]; linarith
  let ε : ℝ := (1 / 2) * min (Real.sqrt (1 - z)) (1 - r₁)
  have hε_pos : 0 < ε := by
    dsimp [ε, r₁]
    exact mul_pos (by norm_num) (lt_min hs_pos (by linarith))
  have hε_lt_s : ε < Real.sqrt (1 - z) := by
    have : min (Real.sqrt (1 - z)) (1 - r₁) ≤ Real.sqrt (1 - z) := min_le_left _ _
    dsimp [ε]; linarith
  have hε_lt_gap : ε < 1 - r₁ := by
    have : min (Real.sqrt (1 - z)) (1 - r₁) ≤ 1 - r₁ := min_le_right _ _
    dsimp [ε]; linarith
  let y : EuclideanSpace ℝ (Fin n) := (Real.sqrt (1 - z) - ε) • e₁
  let δ : ℝ := (1 / 2) * min ε (1 - ε - r₁)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact mul_pos (by norm_num) (lt_min hε_pos (by linarith))
  let Bδ := Metric.ball y δ
  have hBδ_sub_B₀ : Bδ ⊆ B₀ := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have hy_norm : ‖y‖ = Real.sqrt (1 - z) - ε := by
      dsimp [y]
      rw [norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    have hδ_le : δ < ε := by
      have : min ε (1 - ε - r₁) ≤ ε := min_le_left _ _
      dsimp [δ]; linarith
    calc ‖q‖ = ‖(q - y) + y‖ := by abel_nf
      _ ≤ ‖q - y‖ + ‖y‖ := norm_add_le _ _
      _ < δ + (Real.sqrt (1 - z) - ε) := by linarith
      _ < Real.sqrt (1 - z) := by linarith
  have hdisj_δ₁ : Disjoint B₁ Bδ := by
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm, norm_sub_rev]
    have hyp₁ : y - p₁ = (1 - ε) • e₁ := by
      dsimp [y, p₁]
      rw [← sub_smul]
      congr 1; ring
    rw [hyp₁, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    have : min ε (1 - ε - r₁) ≤ 1 - ε - r₁ := min_le_right _ _
    dsimp [δ]; linarith
  have hdisj_δ₂ : Disjoint B₂ Bδ := by
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have hyp₂ : p₂ - y = (1 + ε) • e₁ := by
      dsimp [y, p₂]
      rw [← sub_smul]
      congr 1; ring
    rw [hyp₂, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    have : min ε (1 - ε - r₁) ≤ ε := min_le_left _ _
    dsimp [δ, r₂]; linarith
  have hsub_union : (B₁ ∪ B₂) ∪ Bδ ⊆ B₁ ∪ B₂ ∪ B₀ :=
    Set.union_subset_union_right _ hBδ_sub_B₀
  have hfin_big : volume (B₁ ∪ B₂ ∪ B₀) ≠ ⊤ := by
    refine ne_of_lt ?_
    calc volume (B₁ ∪ B₂ ∪ B₀)
        ≤ volume (B₁ ∪ B₂) + volume B₀ := measure_union_le _ _
      _ ≤ (volume B₁ + volume B₂) + volume B₀ := by gcongr; exact measure_union_le _ _
      _ < ⊤ := by
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
          ⟨measure_ball_lt_top, measure_ball_lt_top⟩,
          measure_ball_lt_top⟩
  have hfin_12 : volume (B₁ ∪ B₂) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_union_le _ _)
      (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, measure_ball_lt_top⟩))
  have hvol_mono : volume.real ((B₁ ∪ B₂) ∪ Bδ) ≤ volume.real (B₁ ∪ B₂ ∪ B₀) :=
    measureReal_mono hsub_union hfin_big
  have hvol_disj1 : volume.real ((B₁ ∪ B₂) ∪ Bδ) =
      volume.real (B₁ ∪ B₂) + volume.real Bδ :=
    measureReal_union (hdisj_δ₁.union_left hdisj_δ₂) measurableSet_ball
      hfin_12 measure_ball_lt_top.ne
  have hvol_disj2 : volume.real (B₁ ∪ B₂) = volume.real B₁ + volume.real B₂ :=
    measureReal_union hdisj₁₂ measurableSet_ball
      measure_ball_lt_top.ne measure_ball_lt_top.ne
  have hvol_B₁ : volume.real B₁ = omega_n n * w₁ := by
    dsimp [B₁, r₁]
    rw [volume_real_ball_eq_omega_n hn p₁ hr₁_pos, ← Real.rpow_natCast,
      ← Real.rpow_mul hw₁_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hvol_B₂ : volume.real B₂ = omega_n n * w₂ := by
    dsimp [B₂, r₂]
    rw [volume_real_ball_eq_omega_n hn p₂ hr₂_pos, ← Real.rpow_natCast,
      ← Real.rpow_mul hw₂_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hvol_Bδ : 0 < volume.real Bδ := by
    dsimp [Bδ]
    rw [volume_real_ball_eq_omega_n hn y hδ_pos]
    exact mul_pos (omega_n_pos n) (pow_pos hδ_pos n)
  calc omega_n n = omega_n n * (w₁ + w₂) := by rw [hw_sum, mul_one]
    _ = volume.real B₁ + volume.real B₂ := by rw [hvol_B₁, hvol_B₂]; ring
    _ < (volume.real B₁ + volume.real B₂) + volume.real Bδ := by linarith
    _ = volume.real ((B₁ ∪ B₂) ∪ Bδ) := by rw [hvol_disj1, hvol_disj2]
    _ ≤ volume.real (B₁ ∪ B₂ ∪ B₀) := hvol_mono

/-! ## 3. Spherical-Support Identities & Multi-Scale Hollow-Cone Piercing Avoidance -/

/-! ### 3.1 Global Outer Radial Monotonicity & Spherical-Support Identities -/

/-- Exact squared-distance radial formula along a unit ray `u` (`‖u‖ = 1`) against a sphere
point `p` (`‖p‖ = ρ`). -/
theorem radial_dist_sq_eq {n : ℕ} {u p : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hu : ‖u‖ = 1) (hp : ‖p‖ = ρ) (r_x : ℝ) :
    ‖r_x • u - p‖ ^ 2 = r_x ^ 2 + ρ ^ 2 - 2 * r_x * ⟪u, p⟫ := by
  rw [norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, hp,
    inner_smul_left, conj_trivial]
  ring

/-- Derivative of `r_x ↦ ‖r_x • u - p‖ ^ 2` and strict positivity for `r_x > ρ`
when `‖u‖ = 1` and `‖p‖ = ρ`. -/
theorem radial_dist_sq_hasDerivAt_pos {n : ℕ} {u p : EuclideanSpace ℝ (Fin n)} {ρ r_x : ℝ}
    (hu : ‖u‖ = 1) (hp : ‖p‖ = ρ) (hr : ρ < r_x) :
    HasDerivAt (fun t : ℝ => ‖t • u - p‖ ^ 2) (2 * (r_x - ⟪u, p⟫)) r_x ∧
      2 * (r_x - ρ) ≤ 2 * (r_x - ⟪u, p⟫) ∧
      0 < 2 * (r_x - ρ) := by
  have h_eq : (fun t : ℝ => ‖t • u - p‖ ^ 2) = fun t : ℝ => t ^ 2 + ρ ^ 2 - 2 * t * ⟪u, p⟫ := by
    ext t
    exact radial_dist_sq_eq hu hp t
  have h_deriv : HasDerivAt (fun t : ℝ => ‖t • u - p‖ ^ 2) (2 * (r_x - ⟪u, p⟫)) r_x := by
    rw [h_eq]
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 + ρ ^ 2) (2 * r_x) r_x := by
      simpa using (hasDerivAt_pow 2 r_x).add_const (ρ ^ 2)
    have hd2 : HasDerivAt (fun t : ℝ => 2 * t * ⟪u, p⟫) (2 * ⟪u, p⟫) r_x := by
      have hid : HasDerivAt (fun t : ℝ => t) 1 r_x := hasDerivAt_id' r_x
      convert (hid.const_mul 2).mul_const ⟪u, p⟫ using 1
      ring
    convert hd1.sub hd2 using 1
    ring
  have h_cs : ⟪u, p⟫ ≤ ρ := by
    calc ⟪u, p⟫ ≤ ‖u‖ * ‖p‖ := real_inner_le_norm u p
      _ = ρ := by rw [hu, hp, one_mul]
  exact ⟨h_deriv, by linarith, by linarith⟩

/-- Strict outer radial growth of `‖r_x • u - p‖ ^ 2` and `‖r_x • u - p‖` on `[ρ, ∞)`,
implying outer ray nonincrease of open-ball indicators, quadratic caps, and the Euclidean
heat kernel. -/
theorem spherical_support_outer_ray_monotonicity {n : ℕ} {u p : EuclideanSpace ℝ (Fin n)}
    {ρ r₁ r₂ : ℝ} (_hρ : 0 < ρ) (hu : ‖u‖ = 1) (hp : ‖p‖ = ρ)
    (hr₁ : ρ ≤ r₁) (hr_lt : r₁ < r₂) :
    ‖r₁ • u - p‖ ^ 2 < ‖r₂ • u - p‖ ^ 2 ∧
      ‖r₁ • u - p‖ < ‖r₂ • u - p‖ ∧
      (∀ r : ℝ, r₂ • u ∈ Metric.ball p r → r₁ • u ∈ Metric.ball p r) ∧
      (∀ s : ℝ, max 0 (s ^ 2 - ‖r₂ • u - p‖ ^ 2) ≤ max 0 (s ^ 2 - ‖r₁ • u - p‖ ^ 2)) ∧
      (∀ t : ℝ, 0 < t → heatKernel n t (r₂ • u - p) < heatKernel n t (r₁ • u - p)) := by
  have h_cs : ⟪u, p⟫ ≤ ρ := by
    calc ⟪u, p⟫ ≤ ‖u‖ * ‖p‖ := real_inner_le_norm u p
      _ = ρ := by rw [hu, hp, one_mul]
  have hsq_lt : ‖r₁ • u - p‖ ^ 2 < ‖r₂ • u - p‖ ^ 2 := by
    rw [radial_dist_sq_eq hu hp r₁, radial_dist_sq_eq hu hp r₂]
    have hdiff : (r₂ ^ 2 + ρ ^ 2 - 2 * r₂ * ⟪u, p⟫) - (r₁ ^ 2 + ρ ^ 2 - 2 * r₁ * ⟪u, p⟫) =
        (r₂ - r₁) * (r₂ + r₁ - 2 * ⟪u, p⟫) := by ring
    have hpos : 0 < (r₂ - r₁) * (r₂ + r₁ - 2 * ⟪u, p⟫) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have hnorm_lt : ‖r₁ • u - p‖ < ‖r₂ • u - p‖ := by
    by_contra hge
    rw [not_lt] at hge
    have : ‖r₂ • u - p‖ ^ 2 ≤ ‖r₁ • u - p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hge 2
    linarith
  refine ⟨hsq_lt, hnorm_lt, ?_, ?_, ?_⟩
  · intro r hmem
    rw [Metric.mem_ball, dist_eq_norm] at hmem ⊢
    exact lt_trans hnorm_lt hmem
  · intro s
    exact max_le_max le_rfl (by linarith)
  · intro t ht
    unfold heatKernel
    have hpref_pos : 0 < (4 * π * t) ^ (-((n : ℝ) / 2)) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hexp_lt :
        Real.exp (-‖r₂ • u - p‖ ^ 2 / (4 * t)) < Real.exp (-‖r₁ • u - p‖ ^ 2 / (4 * t)) := by
      refine Real.exp_lt_exp.mpr ?_
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    exact mul_lt_mul_of_pos_left hexp_lt hpref_pos

/-- Exact spherical-support moment, boundary-chord, radial-variance, and outward-normal cosine
identities: for any nonempty finite family `S_i` on
`S^{n-1}(0, ρ)` (`ρ > 0`) with positive weights `w`,
1. `‖c_i‖ ^ 2 + σ_i ^ 2 = ρ ^ 2`,
2. at any `x` with `‖x - c_i‖ = r_i` (`R_i ^ 2 = r_i ^ 2 + σ_i ^ 2`) and any `y` with `‖y‖ = ρ`,
   `R_i ^ 2 - ‖x - y‖ ^ 2 = 2 * ⟪x, y - c_i⟫`,
3. `m_i⁻¹ * ∑ q ∈ S_i, w q * ((R_i ^ 2 - ‖x - p q‖ ^ 2) / R_i ^ 2) ^ 2 =
     (4 / R_i ^ 4) * (m_i⁻¹ * ∑ q ∈ S_i, w q * ⟪x, p q - c_i⟫ ^ 2)`,
4. if `x = ‖x‖ • u` with `‖u‖ = 1` and `ρ ≤ ‖x‖`, then
   `⟪u, r_i⁻¹ • (x - c_i)⟫ = (‖x‖ ^ 2 - ρ ^ 2 + R_i ^ 2) / (2 * ‖x‖ * r_i) > 0`. -/
theorem spherical_support_moment_and_normal_identities {n : ℕ} {ι : Type*}
    (S_i : Finset ι) (hS : S_i.Nonempty)
    (w : ι → ℝ) (hw : ∀ q ∈ S_i, 0 < w q)
    (p : ι → EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : ∀ q ∈ S_i, ‖p q‖ = ρ) :
    let m_i : ℝ := ∑ q ∈ S_i, w q;
    let c_i : EuclideanSpace ℝ (Fin n) := m_i⁻¹ • ∑ q ∈ S_i, w q • p q;
    let σ_i_sq : ℝ := m_i⁻¹ * ∑ q ∈ S_i, w q * ‖p q - c_i‖ ^ 2;
    ‖c_i‖ ^ 2 + σ_i_sq = ρ ^ 2 ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (r_i R_i : ℝ),
        0 < r_i → 0 < R_i → ‖x - c_i‖ = r_i → R_i ^ 2 = r_i ^ 2 + σ_i_sq →
        ((∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ = ρ → R_i ^ 2 - ‖x - y‖ ^ 2 = 2 * ⟪x, y - c_i⟫) ∧
          m_i⁻¹ * (∑ q ∈ S_i, w q * ((R_i ^ 2 - ‖x - p q‖ ^ 2) / R_i ^ 2) ^ 2) =
            (4 / R_i ^ 4) * (m_i⁻¹ * ∑ q ∈ S_i, w q * ⟪x, p q - c_i⟫ ^ 2) ∧
          (∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → x = ‖x‖ • u → ρ ≤ ‖x‖ →
            ⟪u, r_i⁻¹ • (x - c_i)⟫ = (‖x‖ ^ 2 - ρ ^ 2 + R_i ^ 2) / (2 * ‖x‖ * r_i) ∧
              0 < (‖x‖ ^ 2 - ρ ^ 2 + R_i ^ 2) / (2 * ‖x‖ * r_i))) := by
  intro m_i c_i σ_i_sq
  have hm_pos : 0 < m_i := Finset.sum_pos hw hS
  have hm_ne : m_i ≠ 0 := hm_pos.ne'
  have hsum_ci : (∑ q ∈ S_i, w q • p q) = m_i • c_i := by
    dsimp [c_i]
    rw [smul_inv_smul₀ hm_ne]
  have hinner_sum : (∑ q ∈ S_i, w q * ⟪p q, c_i⟫) = m_i * ‖c_i‖ ^ 2 := by
    have h1 : (∑ q ∈ S_i, w q * ⟪p q, c_i⟫) = ⟪∑ q ∈ S_i, w q • p q, c_i⟫ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [inner_smul_left, conj_trivial]
    rw [h1, hsum_ci, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  have hvar_id : ‖c_i‖ ^ 2 + σ_i_sq = ρ ^ 2 := by
    dsimp [σ_i_sq]
    have h_each : ∀ q ∈ S_i,
        w q * ‖p q - c_i‖ ^ 2 = w q * ρ ^ 2 - 2 * (w q * ⟪p q, c_i⟫) + w q * ‖c_i‖ ^ 2 := by
      intro q hq
      rw [norm_sub_sq_real, hp q hq]
      ring
    rw [Finset.sum_congr rfl h_each, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hinner_sum]
    change ‖c_i‖ ^ 2 + m_i⁻¹ * (m_i * ρ ^ 2 - 2 * (m_i * ‖c_i‖ ^ 2) + m_i * ‖c_i‖ ^ 2) = ρ ^ 2
    field_simp
    ring
  refine ⟨hvar_id, ?_⟩
  intro x r_i R_i hr_i hR_i hx_sph hR_sq
  have hR_exp : R_i ^ 2 = ‖x‖ ^ 2 + ρ ^ 2 - 2 * ⟪x, c_i⟫ := by
    have hxc : r_i ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, c_i⟫ + ‖c_i‖ ^ 2 := by
      rw [← hx_sph, norm_sub_sq_real]
    linarith [hR_sq, hvar_id, hxc]
  have hchord_id : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ = ρ →
      R_i ^ 2 - ‖x - y‖ ^ 2 = 2 * ⟪x, y - c_i⟫ := by
    intro y hy
    have hxy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ρ ^ 2 := by
      rw [norm_sub_sq_real, hy]
    rw [hR_exp, hxy, inner_sub_right]
    ring
  have hVx_id :
      m_i⁻¹ * (∑ q ∈ S_i, w q * ((R_i ^ 2 - ‖x - p q‖ ^ 2) / R_i ^ 2) ^ 2) =
        (4 / R_i ^ 4) * (m_i⁻¹ * ∑ q ∈ S_i, w q * ⟪x, p q - c_i⟫ ^ 2) := by
    have h_term : ∀ q ∈ S_i,
        w q * ((R_i ^ 2 - ‖x - p q‖ ^ 2) / R_i ^ 2) ^ 2 =
          (4 / R_i ^ 4) * (w q * ⟪x, p q - c_i⟫ ^ 2) := by
      intro q hq
      rw [hchord_id (p q) (hp q hq)]
      ring
    rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum]
    ring
  refine ⟨hchord_id, hVx_id, ?_⟩
  intro u _hu hx_ray hρ_le_x
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hρ hρ_le_x
  have hden_pos : 0 < 2 * ‖x‖ * r_i := by positivity
  have h_prod : 2 * ‖x‖ * r_i * ⟪u, r_i⁻¹ • (x - c_i)⟫ = ‖x‖ ^ 2 - ρ ^ 2 + R_i ^ 2 := by
    have h1 : ‖x‖ * (r_i * ⟪u, r_i⁻¹ • (x - c_i)⟫) = ⟪x, x - c_i⟫ := by
      rw [inner_smul_right, mul_inv_cancel_left₀ hr_i.ne', ← real_inner_smul_left, ← hx_ray]
    have h2 : ⟪x, x - c_i⟫ = ‖x‖ ^ 2 - ⟪x, c_i⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [hR_exp]
  have hcos_eq : ⟪u, r_i⁻¹ • (x - c_i)⟫ = (‖x‖ ^ 2 - ρ ^ 2 + R_i ^ 2) / (2 * ‖x‖ * r_i) := by
    rw [eq_div_iff hden_pos.ne']
    linarith [h_prod]
  have hcos_pos : 0 < (‖x‖ ^ 2 - ρ ^ 2 + R_i ^ 2) / (2 * ‖x‖ * r_i) := by
    have hsq_le : ρ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hρ.le hρ_le_x 2
    have hR2_pos : 0 < R_i ^ 2 := pow_pos hR_i 2
    exact div_pos (by linarith) hden_pos
  exact ⟨hcos_eq, hcos_pos⟩

/-! ### 3.2 Clifford Torus Half-Subspace & Off-Axis Star-Cone Avoidance -/

/-- Membership on the Clifford torus `𝕋^m(√m) = (S¹(1))^m ⊂ ℝ^{2m}`: every 2D coordinate block
`(p_{2b}, p_{2b+1})` has unit Euclidean norm squared. -/
def IsCliffordTorusPoint (m : ℕ) (p : EuclideanSpace ℝ (Fin (2 * m))) : Prop :=
  ∀ b : Fin m,
    p.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩ ^ 2 +
      p.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ ^ 2 = 1

private theorem sum_fin_two_mul_blocks {m : ℕ} (f : Fin (2 * m) → ℝ) :
    (∑ b : Fin m,
      (f ⟨2 * b.1, by have := b.isLt; omega⟩ +
        f ⟨2 * b.1 + 1, by have := b.isLt; omega⟩)) =
      ∑ j : Fin (2 * m), f j := by
  let φ : Fin m × Bool → Fin (2 * m) := fun x =>
    ⟨2 * x.1.1 + if x.2 then 1 else 0, by
      have := x.1.isLt
      cases x.2 <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ h
    have hv := congrArg Fin.val h
    simp only [φ] at hv
    cases c₁ <;> cases c₂ <;> simp at hv
    · exact Prod.ext (Fin.ext (by omega)) rfl
    · omega
    · omega
    · exact Prod.ext (Fin.ext (by omega)) rfl
  have hcard : Fintype.card (Fin m × Bool) = Fintype.card (Fin (2 * m)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    ring
  let e : Fin m × Bool ≃ Fin (2 * m) :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)
  have hsum := Equiv.sum_comp e f
  rw [← hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  simp only [e, Equiv.ofBijective_apply, φ, ↓reduceIte, Bool.false_eq_true, add_zero]
  ring

/-- Every Clifford torus point `p ∈ 𝕋^m(√m)` lies on the sphere `S^{2m-1}(0, √m)`. -/
theorem clifford_torus_norm_sq {m : ℕ} {p : EuclideanSpace ℝ (Fin (2 * m))}
    (hp : IsCliffordTorusPoint m p) :
    ‖p‖ ^ 2 = (m : ℝ) ∧ ‖p‖ = Real.sqrt (m : ℝ) := by
  have hsq : ‖p‖ ^ 2 = (m : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have h_real : (∑ i : Fin (2 * m), ‖p.ofLp i‖ ^ 2) = ∑ i : Fin (2 * m), p.ofLp i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [h_real, ← sum_fin_two_mul_blocks]
    have h_one : (∑ b : Fin m,
        (p.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩ ^ 2 +
          p.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ ^ 2)) = ∑ _b : Fin m, (1 : ℝ) :=
      Finset.sum_congr rfl fun b _ => hp b
    rw [h_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨hsq, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg p), hsq]

/-- Clifford torus half-subspace cone-axis distance:
for even `m`, any point `y` in the half-subspace `{y ∈ ℝ^{2m} | ∀ j ≥ m, y_j = 0}`, and any
Clifford torus point `p ∈ 𝕋^m(√m)`, `‖y - p‖ ^ 2 ≥ m / 2` and `‖y - p‖ ≥ √(m / 2)` (hence
`y ∉ 𝕋^m(√m)` when `m ≥ 1`, and the entire segment `[c_i, x]` inside the half-subspace avoids
`𝕋^m(√m)` at distance `≥ √(m / 2)`). -/
theorem clifford_half_subspace_dist_sq_ge {m : ℕ} (hm_even : Even m)
    {y p : EuclideanSpace ℝ (Fin (2 * m))}
    (hy : ∀ j : Fin (2 * m), m ≤ j.1 → y.ofLp j = 0)
    (hp : IsCliffordTorusPoint m p) :
    (m : ℝ) / 2 ≤ ‖y - p‖ ^ 2 ∧
      Real.sqrt ((m : ℝ) / 2) ≤ ‖y - p‖ ∧
      (1 ≤ m → ¬ IsCliffordTorusPoint m y) := by
  rcases hm_even with ⟨k, rfl⟩
  have hnorm_blocks :
      ‖y - p‖ ^ 2 =
        ∑ b : Fin (k + k),
          ((y.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩ -
              p.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩) ^ 2 +
            (y.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ -
              p.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    have h_real : (∑ j : Fin (2 * (k + k)), ‖(y - p).ofLp j‖ ^ 2) =
        ∑ j : Fin (2 * (k + k)), (y.ofLp j - p.ofLp j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [h_real, ← sum_fin_two_mul_blocks]
  let S_hi : Finset (Fin (k + k)) := Finset.univ.filter fun b => k ≤ b.1
  have hsub_le :
      (∑ b ∈ S_hi,
        ((y.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩ -
            p.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩) ^ 2 +
          (y.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ -
            p.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩) ^ 2)) ≤
        ‖y - p‖ ^ 2 := by
    rw [hnorm_blocks]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun b _ _ => by positivity
  have h_on_hi : ∀ b ∈ S_hi,
      (y.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩ -
          p.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩) ^ 2 +
        (y.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ -
          p.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩) ^ 2 = 1 := by
    intro b hb
    have hbk : k ≤ b.1 := (Finset.mem_filter.mp hb).2
    have hy0 : y.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩ = 0 :=
      hy ⟨2 * b.1, by have := b.isLt; omega⟩ (by dsimp only; omega)
    have hy1 : y.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ = 0 :=
      hy ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ (by dsimp only; omega)
    rw [hy0, hy1, zero_sub, zero_sub, neg_sq, neg_sq]
    exact hp b
  have hcard_hi : S_hi.card = k := by
    let emb : Fin k ↪ Fin (k + k) :=
      ⟨fun i => ⟨k + i.1, by have := i.isLt; omega⟩, fun i₁ i₂ h => by
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (by omega)⟩
    have himg : Finset.univ.map emb = S_hi := by
      ext b
      simp only [Finset.mem_map, Finset.mem_univ, true_and, S_hi, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        change k ≤ k + i.1
        omega
      · intro hbk
        refine ⟨⟨b.1 - k, by have := b.isLt; omega⟩, ?_⟩
        apply Fin.ext
        change k + (b.1 - k) = b.1
        omega
    rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum_hi :
      (∑ b ∈ S_hi,
        ((y.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩ -
            p.ofLp ⟨2 * b.1, by have := b.isLt; omega⟩) ^ 2 +
          (y.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ -
            p.ofLp ⟨2 * b.1 + 1, by have := b.isLt; omega⟩) ^ 2)) = (k : ℝ) := by
    rw [Finset.sum_congr rfl h_on_hi, Finset.sum_const, hcard_hi, nsmul_eq_mul, mul_one]
  have h_half_eq : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  have hsq_ge : ((k + k : ℕ) : ℝ) / 2 ≤ ‖y - p‖ ^ 2 := by linarith
  have hnorm_ge : Real.sqrt (((k + k : ℕ) : ℝ) / 2) ≤ ‖y - p‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_ge
  refine ⟨hsq_ge, hnorm_ge, ?_⟩
  intro hm1 hy_ct
  have hk_pos : 0 < k := by omega
  let b_last : Fin (k + k) := ⟨k, by omega⟩
  have h1 := hy_ct b_last
  have hz0 : y.ofLp ⟨2 * b_last.1, by have := b_last.isLt; omega⟩ = 0 :=
    hy ⟨2 * b_last.1, by have := b_last.isLt; omega⟩ (by change k + k ≤ 2 * k; omega)
  have hz1 : y.ofLp ⟨2 * b_last.1 + 1, by have := b_last.isLt; omega⟩ = 0 :=
    hy ⟨2 * b_last.1 + 1, by have := b_last.isLt; omega⟩ (by change k + k ≤ 2 * k + 1; omega)
  rw [hz0, hz1] at h1
  norm_num at h1

/-- Off-axis Clifford star-cone separation:
if `z` lies within distance `r_i * sin ψ` of a half-subspace axis point `y` and
`r_i * sin ψ ≤ √(m / 2) / 2` (`m` even), then `‖z - p‖ ≥ (1 / 2) * √(m / 2)` for every
`p ∈ 𝕋^m(√m)`. -/
theorem clifford_off_axis_cone_dist_ge {m : ℕ} (hm_even : Even m)
    {y z p : EuclideanSpace ℝ (Fin (2 * m))} {r_i ψ : ℝ}
    (hy : ∀ j : Fin (2 * m), m ≤ j.1 → y.ofLp j = 0)
    (hp : IsCliffordTorusPoint m p)
    (hz_off : ‖z - y‖ ≤ r_i * Real.sin ψ)
    (hψ_open : r_i * Real.sin ψ ≤ Real.sqrt ((m : ℝ) / 2) / 2) :
    (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / 2) ≤ ‖z - p‖ := by
  have hyp := (clifford_half_subspace_dist_sq_ge hm_even hy hp).2.1
  have htri : ‖y - p‖ ≤ ‖z - y‖ + ‖z - p‖ := by
    have hdecomp : y - p = (y - z) + (z - p) := by abel
    calc ‖y - p‖ = ‖(y - z) + (z - p)‖ := by rw [← hdecomp]
      _ ≤ ‖y - z‖ + ‖z - p‖ := norm_add_le _ _
      _ = ‖z - y‖ + ‖z - p‖ := by rw [norm_sub_rev]
  linarith

/-! ### 3.3 Multi-Scale Disjoint-Center Two-Latitude Codes: Laguerre Isolation & Full-Cone Avoidance -/

/-- Atom site `x_j + ρ_j • codeSite n z idx` in shell `j: Fin L` of the `L`-scale Two-Latitude
spherical code. -/
noncomputable def multiCodeSite (n : ℕ) (z : ℝ) {L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (ρ : Fin L → ℝ)
    (q : Fin L × (Fin (n - 1) × Bool × Bool)) : EuclideanSpace ℝ (Fin n) :=
  x q.1 + ρ q.1 • codeSite n z q.2

/-- Equal-within-shell atom weight `c₀ * ρ_j ^ n / (4 * (n - 1))` so total shell weight is
`w_j = c₀ * ρ_j ^ n ∝ ρ_j ^ n`. -/
noncomputable def multiCodeAtomWeight (n : ℕ) {L : ℕ} (c₀ : ℝ) (ρ : Fin L → ℝ)
    (q : Fin L × (Fin (n - 1) × Bool × Bool)) : ℝ :=
  c₀ * (ρ q.1) ^ n / (4 * ((n : ℝ) - 1))

/-- Full index slice `S_k = {q | q.1 = k}` of shell `k: Fin L`. -/
def shellFinset (n : ℕ) {L : ℕ} (k : Fin L) :
    Finset (Fin L × (Fin (n - 1) × Bool × Bool)) :=
  Finset.univ.filter fun q => q.1 = k

/-- Multi-shell moment-ball Laguerre functional `K_λ(pt; T)` at threshold scale `c_λ = c₀⁻¹`
(where `R_λ(S_k) = ρ_k` simultaneously across all `k: Fin L`). -/
noncomputable def multiShellLaguerre (n : ℕ) (z : ℝ) {L : ℕ} (c₀ : ℝ)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (ρ : Fin L → ℝ)
    (pt : EuclideanSpace ℝ (Fin n))
    (T : Finset (Fin L × (Fin (n - 1) × Bool × Bool))) : ℝ :=
  let mT := ∑ q ∈ T, multiCodeAtomWeight n c₀ ρ q
  mT⁻¹ * (∑ q ∈ T, multiCodeAtomWeight n c₀ ρ q * ‖pt - multiCodeSite n z x ρ q‖ ^ 2) -
    (mT / c₀) ^ (2 / (n : ℝ))

/-- Pairwise distinctness of all `4(n - 1) L` sites in the multi-scale Two-Latitude code. -/
theorem multiscale_codeSite_injective {n L : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1)
    {x : Fin L → EuclideanSpace ℝ (Fin n)} {ρ : Fin L → ℝ}
    (hρ_pos : ∀ j : Fin L, 0 < ρ j)
    (hx_sep : ∀ j₁ j₂ : Fin L, j₁ ≠ j₂ → 8 * max (ρ j₁) (ρ j₂) ≤ ‖x j₁ - x j₂‖) :
    Function.Injective (multiCodeSite n z x ρ) := by
  rintro ⟨j₁, idx₁⟩ ⟨j₂, idx₂⟩ h_eq
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [multiCodeSite, add_right_inj] at h_eq
    have h_smul := congrArg ((ρ j₁)⁻¹ • ·) h_eq
    simp only [inv_smul_smul₀ (hρ_pos j₁).ne'] at h_smul
    exact Prod.ext rfl (codeSite_injective hn hz_lo hz_hi h_smul)
  · exfalso
    have hsep := hx_sep j₁ j₂ hj
    have hn1 := norm_codeSite_eq_one hn hz_lo hz_hi idx₁
    have hn2 := norm_codeSite_eq_one hn hz_lo hz_hi idx₂
    have hdiff : x j₁ - x j₂ = ρ j₂ • codeSite n z idx₂ - ρ j₁ • codeSite n z idx₁ := by
      dsimp [multiCodeSite] at h_eq
      calc x j₁ - x j₂
          = (x j₁ + ρ j₁ • codeSite n z idx₁) - x j₂ - ρ j₁ • codeSite n z idx₁ := by abel
        _ = (x j₂ + ρ j₂ • codeSite n z idx₂) - x j₂ - ρ j₁ • codeSite n z idx₁ := by rw [h_eq]
        _ = ρ j₂ • codeSite n z idx₂ - ρ j₁ • codeSite n z idx₁ := by abel
    have h_ub : ‖x j₁ - x j₂‖ ≤ ρ j₂ + ρ j₁ := by
      calc ‖x j₁ - x j₂‖ = ‖ρ j₂ • codeSite n z idx₂ - ρ j₁ • codeSite n z idx₁‖ := by rw [hdiff]
        _ ≤ ‖ρ j₂ • codeSite n z idx₂‖ + ‖ρ j₁ • codeSite n z idx₁‖ := norm_sub_le _ _
        _ = ρ j₂ + ρ j₁ := by
          rw [norm_smul, norm_smul, hn1, hn2, mul_one, mul_one,
            Real.norm_of_nonneg (hρ_pos j₂).le, Real.norm_of_nonneg (hρ_pos j₁).le]
    have hm1 : ρ j₁ ≤ max (ρ j₁) (ρ j₂) := le_max_left _ _
    have hm2 : ρ j₂ ≤ max (ρ j₁) (ρ j₂) := le_max_right _ _
    have hpos_m : 0 < max (ρ j₁) (ρ j₂) := lt_of_lt_of_le (hρ_pos j₁) hm1
    linarith

private theorem fifteen_mul_sub_one_le_four_pow {n : ℕ} (hn : 2 ≤ n) :
    15 * ((n : ℝ) - 1) ≤ (4 : ℝ) ^ n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    push_cast [pow_succ]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith

private theorem geom_shell_sum_le {n L : ℕ} {ρ : Fin L → ℝ}
    (hρ_pos : ∀ j : Fin L, 0 < ρ j)
    (hρ_geom : ∀ j₁ j₂ : Fin L, j₁ < j₂ → 4 * ρ j₁ ≤ ρ j₂) (j_star : Fin L) :
    ((4 : ℝ) ^ n - 1) * (∑ j ∈ Finset.univ.filter (fun j : Fin L => j < j_star), (ρ j) ^ n) ≤
      (ρ j_star) ^ n := by
  have h_ind : ∀ (m : ℕ) (hm : m < L),
      ((4 : ℝ) ^ n - 1) * (∑ i ∈ Finset.range m, if h : i < L then (ρ ⟨i, h⟩) ^ n else 0) ≤
        (ρ ⟨m, hm⟩) ^ n := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      exact pow_nonneg (hρ_pos ⟨0, hm⟩).le n
    | succ m ih =>
      intro hm1
      have hm : m < L := by omega
      simp only [Finset.sum_range_succ, hm, ↓reduceDIte, mul_add]
      have hstep := ih hm
      have h4_le : 4 * ρ ⟨m, hm⟩ ≤ ρ ⟨m + 1, hm1⟩ :=
        hρ_geom ⟨m, hm⟩ ⟨m + 1, hm1⟩ (Fin.mk_lt_mk.mpr (by omega))
      have hpow4 : (4 : ℝ) ^ n * (ρ ⟨m, hm⟩) ^ n ≤ (ρ ⟨m + 1, hm1⟩) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (hρ_pos ⟨m, hm⟩).le) h4_le n
      linarith [hstep, hpow4]
  have h_bij :
      (∑ j ∈ Finset.univ.filter (fun j : Fin L => j < j_star), (ρ j) ^ n) =
        ∑ i ∈ Finset.range j_star.1, if h : i < L then (ρ ⟨i, h⟩) ^ n else 0 := by
    refine Finset.sum_bij (fun (j : Fin L) _ => j.1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro i hi
      have hi_lt : i < j_star.1 := Finset.mem_range.mp hi
      have hi_L : i < L := lt_trans hi_lt j_star.isLt
      exact ⟨⟨i, hi_L⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hi_lt⟩, rfl⟩
    · intro j _
      simp only [j.isLt, ↓reduceDIte]
  rw [h_bij]
  exact h_ind j_star.1 j_star.isLt

private theorem card_shellFinset (n : ℕ) {L : ℕ} (k : Fin L) :
    (shellFinset n k).card = 4 * (n - 1) := by
  let emb : (Fin (n - 1) × Bool × Bool) ↪ (Fin L × (Fin (n - 1) × Bool × Bool)) :=
    ⟨fun idx => (k, idx), fun _ _ h => (Prod.mk.inj h).2⟩
  have himg : Finset.univ.map emb = shellFinset n k := by
    ext ⟨j, idx⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, shellFinset, Finset.mem_filter, emb]
    constructor
    · rintro ⟨idx', h⟩
      exact (Prod.mk.inj h).1.symm
    · intro hjk
      exact ⟨idx, Prod.ext hjk.symm rfl⟩
  rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  ring

/-- Multi-shell Laguerre isolation:
for geometric scales `ρ_{j+1} ≥ 4 ρ_j > 0`, centers separated by `‖x_j - x_{j'}‖ ≥ 8 max(ρ_j, ρ_{j'})`,
and shell weights `w_j = c₀ ρ_j ^ n` (`c₀ > 0`), at every cavity center `x_k` (`k: Fin L`),
`K_λ(x_k; S_k) = 0` while **every** nonempty subset `T ≠ S_k` across all `L` shells satisfies
`K_λ(x_k; T) > 0` strictly. -/
theorem multiscale_laguerre_isolation {n L : ℕ} (hn : 2 ≤ n) {z c₀ : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1) (hc₀ : 0 < c₀)
    {x : Fin L → EuclideanSpace ℝ (Fin n)} {ρ : Fin L → ℝ}
    (hρ_pos : ∀ j : Fin L, 0 < ρ j)
    (hρ_geom : ∀ j₁ j₂ : Fin L, j₁ < j₂ → 4 * ρ j₁ ≤ ρ j₂)
    (hx_sep : ∀ j₁ j₂ : Fin L, j₁ ≠ j₂ → 8 * max (ρ j₁) (ρ j₂) ≤ ‖x j₁ - x j₂‖)
    (k : Fin L) :
    multiShellLaguerre n z c₀ x ρ (x k) (shellFinset n k) = 0 ∧
      ∀ T : Finset (Fin L × (Fin (n - 1) × Bool × Bool)),
        T.Nonempty → T ≠ shellFinset n k →
        0 < multiShellLaguerre n z c₀ x ρ (x k) T := by
  let M : ℝ := 4 * ((n : ℝ) - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_ge4 : (4 : ℝ) ≤ M := by dsimp [M]; linarith [hn2]
  have hM_pos : 0 < M := by linarith [hM_ge4]
  have hM_nat : ((4 * (n - 1) : ℕ) : ℝ) = M := by
    dsimp [M]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let μ_norm : Fin L × (Fin (n - 1) × Bool × Bool) → ℝ := fun q => (ρ q.1) ^ n / M
  have hw_eq : ∀ q, multiCodeAtomWeight n c₀ ρ q = c₀ * μ_norm q := by
    intro q; dsimp [multiCodeAtomWeight, μ_norm, M]; ring
  have hμ_pos : ∀ q, 0 < μ_norm q := fun q => div_pos (pow_pos (hρ_pos q.1) n) hM_pos
  have h_dist_same : ∀ q, q.1 = k → ‖x k - multiCodeSite n z x ρ q‖ ^ 2 = (ρ k) ^ 2 := by
    intro q hqk
    dsimp [multiCodeSite]
    rw [hqk, sub_add_cancel_left, norm_neg, norm_smul,
      norm_codeSite_eq_one hn hz_lo hz_hi q.2, mul_one, Real.norm_of_nonneg (hρ_pos k).le]
  have h_dist_diff : ∀ q, q.1 ≠ k →
      49 * (max (ρ k) (ρ q.1)) ^ 2 ≤ ‖x k - multiCodeSite n z x ρ q‖ ^ 2 := by
    intro q hq_ne
    have hsep := hx_sep k q.1 hq_ne.symm
    have hnorm_p : ‖ρ q.1 • codeSite n z q.2‖ = ρ q.1 := by
      rw [norm_smul, norm_codeSite_eq_one hn hz_lo hz_hi q.2, mul_one,
        Real.norm_of_nonneg (hρ_pos q.1).le]
    have htri : ‖x k - x q.1‖ ≤ ‖x k - multiCodeSite n z x ρ q‖ + ρ q.1 := by
      have hdecomp : x k - x q.1 = (x k - multiCodeSite n z x ρ q) + ρ q.1 • codeSite n z q.2 := by
        dsimp [multiCodeSite]; abel
      calc ‖x k - x q.1‖
          = ‖(x k - multiCodeSite n z x ρ q) + ρ q.1 • codeSite n z q.2‖ := by rw [← hdecomp]
        _ ≤ ‖x k - multiCodeSite n z x ρ q‖ + ‖ρ q.1 • codeSite n z q.2‖ := norm_add_le _ _
        _ = ‖x k - multiCodeSite n z x ρ q‖ + ρ q.1 := by rw [hnorm_p]
    have hm_le : ρ q.1 ≤ max (ρ k) (ρ q.1) := le_max_right _ _
    have hm_pos : 0 < max (ρ k) (ρ q.1) := lt_of_lt_of_le (hρ_pos k) (le_max_left _ _)
    have h7 : 7 * max (ρ k) (ρ q.1) ≤ ‖x k - multiCodeSite n z x ρ q‖ := by
      linarith [hsep, htri, hm_le]
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) hm_pos.le) h7 2
    linarith [hsq, show (7 * max (ρ k) (ρ q.1)) ^ 2 = 49 * (max (ρ k) (ρ q.1)) ^ 2 by ring]
  have h_shell_sub_mass : ∀ (j : Fin L) (U : Finset (Fin L × (Fin (n - 1) × Bool × Bool))),
      (∀ q ∈ U, q.1 = j) → (∑ q ∈ U, μ_norm q) = (U.card : ℝ) * ((ρ j) ^ n / M) := by
    intro j U hU
    have h_congr : ∀ q ∈ U, μ_norm q = (ρ j) ^ n / M := by
      intro q hq; dsimp [μ_norm]; rw [hU q hq]
    rw [Finset.sum_congr rfl h_congr, Finset.sum_const, nsmul_eq_mul]
  have h_full_shell_mass : ∀ j : Fin L, (∑ q ∈ shellFinset n j, μ_norm q) = (ρ j) ^ n := by
    intro j
    rw [h_shell_sub_mass j (shellFinset n j) (fun q hq => (Finset.mem_filter.mp hq).2),
      card_shellFinset, hM_nat, mul_div_cancel₀ _ hM_pos.ne']
  have h_lag_eq : ∀ T : Finset (Fin L × (Fin (n - 1) × Bool × Bool)),
      let μT := ∑ q ∈ T, μ_norm q;
      multiShellLaguerre n z c₀ x ρ (x k) T =
        μT⁻¹ * (∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2) -
          μT ^ (2 / (n : ℝ)) := by
    intro T μT
    dsimp [multiShellLaguerre]
    simp_rw [hw_eq]
    have h1 : (∑ q ∈ T, c₀ * μ_norm q) = c₀ * μT := by rw [← Finset.mul_sum]
    have h2 : (∑ q ∈ T, c₀ * μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2) =
        c₀ * ∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [h1, h2, mul_div_cancel_left₀ _ hc₀.ne', mul_inv, mul_comm c₀⁻¹, mul_assoc,
      inv_mul_cancel_left₀ hc₀.ne']
  have hSk_zero : multiShellLaguerre n z c₀ x ρ (x k) (shellFinset n k) = 0 := by
    rw [h_lag_eq (shellFinset n k)]
    have hsum_d :
        (∑ q ∈ shellFinset n k, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2) =
          (ρ k) ^ n * (ρ k) ^ 2 := by
      have hc : ∀ q ∈ shellFinset n k,
          μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 = μ_norm q * (ρ k) ^ 2 := by
        intro q hq
        rw [h_dist_same q (Finset.mem_filter.mp hq).2]
      rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, h_full_shell_mass]
    rw [hsum_d, h_full_shell_mass, inv_mul_cancel_left₀ (pow_pos (hρ_pos k) n).ne',
      ← Real.rpow_natCast (ρ k) n, ← Real.rpow_mul (hρ_pos k).le]
    have hexp : (n : ℝ) * (2 / (n : ℝ)) = (2 : ℕ) := by field_simp; norm_cast
    rw [hexp, Real.rpow_natCast, sub_self]
  refine ⟨hSk_zero, ?_⟩
  intro T hT_ne hT_ne_Sk
  rw [h_lag_eq T]
  let μT : ℝ := ∑ q ∈ T, μ_norm q
  have hμT_pos : 0 < μT := Finset.sum_pos (fun q _ => hμ_pos q) hT_ne
  by_cases hsub_Sk : T ⊆ shellFinset n k
  · -- Case 1: T ⊂ S_k
    have hssub : T ⊂ shellFinset n k := ssubset_of_subset_of_ne hsub_Sk hT_ne_Sk
    have hcard_lt : T.card < 4 * (n - 1) := by
      simpa [card_shellFinset] using Finset.card_lt_card hssub
    have hμT_lt : μT < (ρ k) ^ n := by
      have h1 : μT = (T.card : ℝ) * ((ρ k) ^ n / M) :=
        h_shell_sub_mass k T fun q hq => (Finset.mem_filter.mp (hsub_Sk hq)).2
      have hcard_r : (T.card : ℝ) < M := by
        rw [← hM_nat]; exact_mod_cast hcard_lt
      rw [h1]
      calc (T.card : ℝ) * ((ρ k) ^ n / M)
          < M * ((ρ k) ^ n / M) := mul_lt_mul_of_pos_right hcard_r (div_pos (pow_pos (hρ_pos k) n) hM_pos)
        _ = (ρ k) ^ n := mul_div_cancel₀ _ hM_pos.ne'
    have hrpow_lt : μT ^ (2 / (n : ℝ)) < (ρ k) ^ 2 := by
      have h1 := Real.rpow_lt_rpow hμT_pos.le hμT_lt (by positivity : (0 : ℝ) < 2 / (n : ℝ))
      have h2 : ((ρ k) ^ n) ^ (2 / (n : ℝ)) = (ρ k) ^ 2 := by
        rw [← Real.rpow_natCast (ρ k) n, ← Real.rpow_mul (hρ_pos k).le]
        have hexp : (n : ℝ) * (2 / (n : ℝ)) = (2 : ℕ) := by field_simp; norm_cast
        rw [hexp, Real.rpow_natCast]
      rwa [h2] at h1
    have havg_eq :
        μT⁻¹ * (∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2) = (ρ k) ^ 2 := by
      have hc : ∀ q ∈ T,
          μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 = μ_norm q * (ρ k) ^ 2 := by
        intro q hq
        exact congrArg (μ_norm q * ·) (h_dist_same q (Finset.mem_filter.mp (hsub_Sk hq)).2)
      rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
      exact inv_mul_cancel_left₀ hμT_pos.ne' _
    linarith [hrpow_lt, havg_eq]
  · -- Case 2: T contains at least one atom from a shell j ≠ k
    let J_act : Finset (Fin L) := T.image Prod.fst
    have hJ_ne : J_act.Nonempty := hT_ne.image _
    let j_star : Fin L := J_act.max' hJ_ne
    have hj_star_mem : j_star ∈ J_act := Finset.max'_mem J_act hJ_ne
    have hj_star_ge : ∀ q ∈ T, q.1 ≤ j_star := fun q hq =>
      Finset.le_max' J_act q.1 (Finset.mem_image_of_mem _ hq)
    let T_top := T.filter fun q => q.1 = j_star
    let T_low := T.filter fun q => q.1 ≠ j_star
    have hμ_split : μT = (∑ q ∈ T_top, μ_norm q) + (∑ q ∈ T_low, μ_norm q) := by
      dsimp [μT, T_top, T_low]
      exact (Finset.sum_filter_add_sum_filter_not T (fun q => q.1 = j_star) μ_norm).symm
    have h4pow_gt1 : (1 : ℝ) < (4 : ℝ) ^ n := by
      have h15 := fifteen_mul_sub_one_le_four_pow hn
      linarith [h15, hn2]
    have h_low_le : (∑ q ∈ T_low, μ_norm q) ≤ (ρ j_star) ^ n / ((4 : ℝ) ^ n - 1) := by
      let U_low := (Finset.univ.filter fun j : Fin L => j < j_star).biUnion (shellFinset n)
      have hT_low_sub : T_low ⊆ U_low := by
        intro q hq
        have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
        have hq_ne : q.1 ≠ j_star := (Finset.mem_filter.mp hq).2
        have hq_lt : q.1 < j_star := lt_of_le_of_ne (hj_star_ge q hqT) hq_ne
        exact Finset.mem_biUnion.mpr
          ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have h_sub_sum : (∑ q ∈ T_low, μ_norm q) ≤ ∑ q ∈ U_low, μ_norm q :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_low_sub fun q _ _ => (hμ_pos q).le
      have h_biUnion_sum :
          (∑ q ∈ U_low, μ_norm q) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin L => j < j_star), (ρ j) ^ n := by
        dsimp [U_low]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ => h_full_shell_mass j
        · intro j₁ _ j₂ _ hne
          refine Finset.disjoint_left.mpr fun q hq1 hq2 => hne ?_
          rw [← (Finset.mem_filter.mp hq1).2, ← (Finset.mem_filter.mp hq2).2]
      rw [le_div_iff₀ (by linarith [h4pow_gt1])]
      calc (∑ q ∈ T_low, μ_norm q) * ((4 : ℝ) ^ n - 1)
          ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin L => j < j_star), (ρ j) ^ n) *
              ((4 : ℝ) ^ n - 1) :=
            mul_le_mul_of_nonneg_right (h_sub_sum.trans_eq h_biUnion_sum) (by linarith [h4pow_gt1])
        _ = ((4 : ℝ) ^ n - 1) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin L => j < j_star), (ρ j) ^ n) := mul_comm _ _
        _ ≤ (ρ j_star) ^ n := geom_shell_sum_le hρ_pos hρ_geom j_star
    have h415 : (ρ j_star) ^ n / ((4 : ℝ) ^ n - 1) ≤ (4 / 15 : ℝ) * ((ρ j_star) ^ n / M) := by
      rw [div_le_iff₀ (by linarith [h4pow_gt1])]
      have h15 := fifteen_mul_sub_one_le_four_pow hn
      have hM_le : M ≤ (4 / 15 : ℝ) * ((4 : ℝ) ^ n - 1) := by dsimp [M]; linarith [h15]
      have hrp_nn : 0 ≤ (ρ j_star) ^ n / M := div_nonneg (pow_nonneg (hρ_pos j_star).le n) hM_pos.le
      calc (ρ j_star) ^ n = ((ρ j_star) ^ n / M) * M := by rw [div_mul_cancel₀ _ hM_pos.ne']
        _ ≤ ((ρ j_star) ^ n / M) * ((4 / 15 : ℝ) * ((4 : ℝ) ^ n - 1)) :=
          mul_le_mul_of_nonneg_left hM_le hrp_nn
        _ = (4 / 15 : ℝ) * ((ρ j_star) ^ n / M) * ((4 : ℝ) ^ n - 1) := by ring
    by_cases hk_lt : k < j_star
    · -- Subcase 2a: k < j_star
      obtain ⟨q_top, hq_top_T, hq_top_fst⟩ := Finset.mem_image.mp hj_star_mem
      have htop_ne : T_top.Nonempty := ⟨q_top, Finset.mem_filter.mpr ⟨hq_top_T, hq_top_fst⟩⟩
      let μ_top := ∑ q ∈ T_top, μ_norm q
      have hμ_top_lb : (ρ j_star) ^ n / M ≤ μ_top := by
        have h1 : μ_top = (T_top.card : ℝ) * ((ρ j_star) ^ n / M) :=
          h_shell_sub_mass j_star T_top fun q hq => (Finset.mem_filter.mp hq).2
        have hc1 : (1 : ℝ) ≤ (T_top.card : ℝ) := by
          exact_mod_cast Finset.Nonempty.card_pos htop_ne
        rw [h1]
        nlinarith [hc1, div_pos (pow_pos (hρ_pos j_star) n) hM_pos]
      have hμ_top_ub : μ_top ≤ (ρ j_star) ^ n := by
        have hsub : T_top ⊆ shellFinset n j_star := fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => (hμ_pos q).le).trans_eq
          (h_full_shell_mass j_star)
      have hμT_le_19 : μT ≤ (19 / 15 : ℝ) * μ_top := by
        have hlow_top : (∑ q ∈ T_low, μ_norm q) ≤ (4 / 15 : ℝ) * μ_top := by
          calc (∑ q ∈ T_low, μ_norm q)
              ≤ (4 / 15 : ℝ) * ((ρ j_star) ^ n / M) := le_trans h_low_le h415
            _ ≤ (4 / 15 : ℝ) * μ_top := mul_le_mul_of_nonneg_left hμ_top_lb (by norm_num)
        linarith [hμ_split, hlow_top]
      have hμT_lt_2 : μT < 2 * (ρ j_star) ^ n := by
        linarith [hμT_le_19, hμ_top_ub, pow_pos (hρ_pos j_star) n]
      have hrpow_lt_2 : μT ^ (2 / (n : ℝ)) < 2 * (ρ j_star) ^ 2 := by
        have h1 := Real.rpow_lt_rpow hμT_pos.le hμT_lt_2 (by positivity : (0 : ℝ) < 2 / (n : ℝ))
        have h2 : (2 * (ρ j_star) ^ n) ^ (2 / (n : ℝ)) ≤ 2 * (ρ j_star) ^ 2 := by
          rw [Real.mul_rpow (by norm_num) (pow_nonneg (hρ_pos j_star).le n),
            ← Real.rpow_natCast (ρ j_star) n, ← Real.rpow_mul (hρ_pos j_star).le]
          have hexp : (n : ℝ) * (2 / (n : ℝ)) = (2 : ℕ) := by field_simp; norm_cast
          rw [hexp, Real.rpow_natCast]
          have h2le : (2 : ℝ) ^ (2 / (n : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by rw [div_le_one hn_pos]; exact hn2)
          rw [Real.rpow_one] at h2le
          exact mul_le_mul_of_nonneg_right h2le (sq_nonneg _)
        exact lt_of_lt_of_le h1 h2
      have hk_le_jstar : ρ k ≤ ρ j_star := by
        have hgeom := hρ_geom k j_star hk_lt
        linarith [hgeom, hρ_pos k]
      have hsum_top_lb :
          49 * (ρ j_star) ^ 2 * μ_top ≤
            ∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 := by
        have hsub : T_top ⊆ T := Finset.filter_subset _ _
        have h1 :
            (∑ q ∈ T_top, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2) ≤
              ∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
            mul_nonneg (hμ_pos q).le (sq_nonneg _)
        have h2 : ∀ q ∈ T_top,
            μ_norm q * (49 * (ρ j_star) ^ 2) ≤
              μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 := by
          intro q hq
          have hq_fst : q.1 = j_star := (Finset.mem_filter.mp hq).2
          have hq_ne : q.1 ≠ k := by rw [hq_fst]; exact hk_lt.ne'
          have hd := h_dist_diff q hq_ne
          rw [hq_fst, max_eq_right hk_le_jstar] at hd
          exact mul_le_mul_of_nonneg_left hd (hμ_pos q).le
        have h3 := Finset.sum_le_sum h2
        rw [← Finset.sum_mul, mul_comm] at h3
        exact le_trans h3 h1
      have havg_ge : 2 * (ρ j_star) ^ 2 ≤
          μT⁻¹ * (∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hμT_pos]
        have hr2_pos : 0 < (ρ j_star) ^ 2 := pow_pos (hρ_pos j_star) 2
        have hμ_top_pos : 0 < μ_top := lt_of_lt_of_le (div_pos (pow_pos (hρ_pos j_star) n) hM_pos) hμ_top_lb
        calc 2 * (ρ j_star) ^ 2 * μT
            ≤ 2 * (ρ j_star) ^ 2 * ((19 / 15 : ℝ) * μ_top) :=
              mul_le_mul_of_nonneg_left hμT_le_19 (mul_nonneg (by norm_num) hr2_pos.le)
          _ ≤ 49 * (ρ j_star) ^ 2 * μ_top := by nlinarith [hr2_pos, hμ_top_pos]
          _ ≤ ∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 := hsum_top_lb
      linarith [hrpow_lt_2, havg_ge]
    · -- Subcase 2b: j_star ≤ k, with at least one atom outside S_k
      have hj_star_le : j_star ≤ k := le_of_not_gt hk_lt
      obtain ⟨q_out, hq_out_T, hq_out_not_Sk⟩ := Finset.not_subset.mp hsub_Sk
      have hq_out_ne : q_out.1 ≠ k := by
        intro hc
        exact hq_out_not_Sk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      let T_in := T.filter fun q => q.1 = k
      let T_out := T.filter fun q => q.1 ≠ k
      have hT_out_ne : T_out.Nonempty := ⟨q_out, Finset.mem_filter.mpr ⟨hq_out_T, hq_out_ne⟩⟩
      let μ_in := ∑ q ∈ T_in, μ_norm q
      let μ_out := ∑ q ∈ T_out, μ_norm q
      have hμ_out_pos : 0 < μ_out := Finset.sum_pos (fun q _ => hμ_pos q) hT_out_ne
      have hμ_decomp : μT = μ_in + μ_out := by
        dsimp [μT, μ_in, μ_out, T_in, T_out]
        exact (Finset.sum_filter_add_sum_filter_not T (fun q => q.1 = k) μ_norm).symm
      have hμ_out_le : μ_out ≤ (4 / 15 : ℝ) * ((ρ k) ^ n / M) := by
        let U_k := (Finset.univ.filter fun j : Fin L => j < k).biUnion (shellFinset n)
        have hT_out_sub : T_out ⊆ U_k := by
          intro q hq
          have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
          have hq_ne : q.1 ≠ k := (Finset.mem_filter.mp hq).2
          have hq_lt : q.1 < k := lt_of_le_of_ne (le_trans (hj_star_ge q hqT) hj_star_le) hq_ne
          exact Finset.mem_biUnion.mpr
            ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_lt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hs1 : μ_out ≤ ∑ q ∈ U_k, μ_norm q :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_out_sub fun q _ _ => (hμ_pos q).le
        have hs2 :
            (∑ q ∈ U_k, μ_norm q) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin L => j < k), (ρ j) ^ n := by
          dsimp [U_k]
          rw [Finset.sum_biUnion]
          · exact Finset.sum_congr rfl fun j _ => h_full_shell_mass j
          · intro j₁ _ j₂ _ hne
            refine Finset.disjoint_left.mpr fun q hq1 hq2 => hne ?_
            rw [← (Finset.mem_filter.mp hq1).2, ← (Finset.mem_filter.mp hq2).2]
        have hs3 :
            (∑ j ∈ Finset.univ.filter (fun j : Fin L => j < k), (ρ j) ^ n) ≤
              (ρ k) ^ n / ((4 : ℝ) ^ n - 1) := by
          rw [le_div_iff₀ (by linarith [h4pow_gt1]), mul_comm]
          exact geom_shell_sum_le hρ_pos hρ_geom k
        have hs4 : (ρ k) ^ n / ((4 : ℝ) ^ n - 1) ≤ (4 / 15 : ℝ) * ((ρ k) ^ n / M) := by
          rw [div_le_iff₀ (by linarith [h4pow_gt1])]
          have h15 := fifteen_mul_sub_one_le_four_pow hn
          have hM_le : M ≤ (4 / 15 : ℝ) * ((4 : ℝ) ^ n - 1) := by dsimp [M]; linarith [h15]
          calc (ρ k) ^ n = ((ρ k) ^ n / M) * M := by rw [div_mul_cancel₀ _ hM_pos.ne']
            _ ≤ ((ρ k) ^ n / M) * ((4 / 15 : ℝ) * ((4 : ℝ) ^ n - 1)) :=
              mul_le_mul_of_nonneg_left hM_le (div_nonneg (pow_nonneg (hρ_pos k).le n) hM_pos.le)
            _ = (4 / 15 : ℝ) * ((ρ k) ^ n / M) * ((4 : ℝ) ^ n - 1) := by ring
        exact le_trans hs1 (hs2.le.trans (le_trans hs3 hs4))
      have h_sum_d_lb :
          μ_in * (ρ k) ^ 2 + μ_out * (49 * (ρ k) ^ 2) ≤
            ∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not T (fun q => q.1 = k)
          fun q => μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2).symm
        rw [hsplit]
        have hin_eq :
            (∑ q ∈ T_in, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2) = μ_in * (ρ k) ^ 2 := by
          have hc : ∀ q ∈ T_in,
              μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 = μ_norm q * (ρ k) ^ 2 := by
            intro q hq
            rw [h_dist_same q (Finset.mem_filter.mp hq).2]
          rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
        have hout_lb :
            μ_out * (49 * (ρ k) ^ 2) ≤
              ∑ q ∈ T_out, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun q hq => ?_
          have hq_ne : q.1 ≠ k := (Finset.mem_filter.mp hq).2
          have hd := h_dist_diff q hq_ne
          have hmax_ge : (ρ k) ^ 2 ≤ (max (ρ k) (ρ q.1)) ^ 2 :=
            pow_le_pow_left₀ (hρ_pos k).le (le_max_left _ _) 2
          exact mul_le_mul_of_nonneg_left (le_trans (by linarith [hmax_ge]) hd) (hμ_pos q).le
        linarith [hin_eq, hout_lb]
      by_cases hin_full : T_in = shellFinset n k
      · -- Subcase 2b(i): T_in = S_k, so μ_in = (ρ k)^n and t:= μ_out / (ρ k)^n ∈ (0, 1/15]
        have hμ_in_eq : μ_in = (ρ k) ^ n := by
          dsimp [μ_in]; rw [hin_full, h_full_shell_mass]
        let rk_n := (ρ k) ^ n
        have hrk_n_pos : 0 < rk_n := pow_pos (hρ_pos k) n
        have hrk_ne : rk_n ≠ 0 := hrk_n_pos.ne'
        let t := μ_out / rk_n
        have ht_pos : 0 < t := div_pos hμ_out_pos hrk_n_pos
        have ht_le : t ≤ 1 / 15 := by
          dsimp [t, rk_n]
          rw [div_le_iff₀ hrk_n_pos]
          have hM4 : 4 / M ≤ 1 := by rw [div_le_one hM_pos]; exact hM_ge4
          have h_bd : (4 / 15 : ℝ) * ((ρ k) ^ n / M) ≤ (1 / 15 : ℝ) * (ρ k) ^ n := by
            calc (4 / 15 : ℝ) * ((ρ k) ^ n / M)
                = (1 / 15 : ℝ) * (ρ k) ^ n * (4 / M) := by ring
              _ ≤ (1 / 15 : ℝ) * (ρ k) ^ n * 1 :=
                mul_le_mul_of_nonneg_left hM4 (mul_nonneg (by norm_num) (pow_nonneg (hρ_pos k).le n))
              _ = (1 / 15 : ℝ) * (ρ k) ^ n := mul_one _
          linarith [hμ_out_le, h_bd]
        have hμT_t : μT = rk_n * (1 + t) := by
          rw [hμ_decomp, hμ_in_eq]
          dsimp [t]; field_simp; rfl
        have hrpow_ub : μT ^ (2 / (n : ℝ)) ≤ (ρ k) ^ 2 * (1 + t) := by
          rw [hμT_t, Real.mul_rpow hrk_n_pos.le (by positivity)]
          have hrk_rpow : rk_n ^ (2 / (n : ℝ)) = (ρ k) ^ 2 := by
            dsimp [rk_n]
            rw [← Real.rpow_natCast (ρ k) n, ← Real.rpow_mul (hρ_pos k).le]
            have hexp : (n : ℝ) * (2 / (n : ℝ)) = (2 : ℕ) := by field_simp; norm_cast
            rw [hexp, Real.rpow_natCast]
          rw [hrk_rpow]
          have h1t : (1 + t) ^ (2 / (n : ℝ)) ≤ (1 + t) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [ht_pos])
              (by rw [div_le_one hn_pos]; exact hn2)
          rw [Real.rpow_one] at h1t
          exact mul_le_mul_of_nonneg_left h1t (sq_nonneg _)
        have h_strict_sum :
            μT * ((ρ k) ^ 2 * (1 + t)) <
              ∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 := by
          have hlhs : μT * ((ρ k) ^ 2 * (1 + t)) = rk_n * (ρ k) ^ 2 * (1 + 2 * t + t ^ 2) := by
            rw [hμT_t]; ring
          have hrhs_lb :
              rk_n * (ρ k) ^ 2 * (1 + 49 * t) ≤
                ∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2 := by
            have heq : μ_in * (ρ k) ^ 2 + μ_out * (49 * (ρ k) ^ 2) =
                rk_n * (ρ k) ^ 2 * (1 + 49 * t) := by
              rw [hμ_in_eq]; dsimp [t]; field_simp; ring
            linarith [h_sum_d_lb, heq]
          have hprod_pos : 0 < rk_n * (ρ k) ^ 2 := mul_pos hrk_n_pos (pow_pos (hρ_pos k) 2)
          have ht_poly : 1 + 2 * t + t ^ 2 < 1 + 49 * t := by nlinarith [ht_pos, ht_le]
          have hmul_lt := mul_lt_mul_of_pos_left ht_poly hprod_pos
          linarith [hlhs, hrhs_lb, hmul_lt]
        have h_div_gt :
            (ρ k) ^ 2 * (1 + t) <
              μT⁻¹ * (∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2) := by
          rw [← div_eq_inv_mul, lt_div_iff₀ hμT_pos, mul_comm]
          exact h_strict_sum
        linarith [hrpow_ub, h_div_gt]
      · -- Subcase 2b(ii): T_in ⊂ S_k, so μT < (ρ k)^n and every atom has ‖x_k - q‖^2 ≥ (ρ k)^2
        have hT_in_sub : T_in ⊆ shellFinset n k := fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
        have hT_in_ssub : T_in ⊂ shellFinset n k := ssubset_of_subset_of_ne hT_in_sub hin_full
        have hcard_in_lt : T_in.card < 4 * (n - 1) := by
          simpa [card_shellFinset] using Finset.card_lt_card hT_in_ssub
        have hcard_in_le : (T_in.card : ℝ) ≤ M - 1 := by
          have hle_nat : T_in.card + 1 ≤ 4 * (n - 1) := by omega
          have hle_r : (T_in.card : ℝ) + 1 ≤ ((4 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hle_nat
          linarith [hM_nat, hle_r]
        have hμ_in_le : μ_in ≤ (M - 1) * ((ρ k) ^ n / M) := by
          dsimp [μ_in]
          rw [h_shell_sub_mass k T_in fun q hq => (Finset.mem_filter.mp hq).2]
          exact mul_le_mul_of_nonneg_right hcard_in_le (div_nonneg (pow_nonneg (hρ_pos k).le n) hM_pos.le)
        have hμT_lt_rk : μT < (ρ k) ^ n := by
          have hrk_div_pos : 0 < (ρ k) ^ n / M := div_pos (pow_pos (hρ_pos k) n) hM_pos
          have h_id : M * ((ρ k) ^ n / M) = (ρ k) ^ n := mul_div_cancel₀ _ hM_pos.ne'
          linarith [hμ_decomp, hμ_in_le, hμ_out_le, h_id, hrk_div_pos]
        have hrpow_lt_rk : μT ^ (2 / (n : ℝ)) < (ρ k) ^ 2 := by
          have h1 := Real.rpow_lt_rpow hμT_pos.le hμT_lt_rk (by positivity : (0 : ℝ) < 2 / (n : ℝ))
          have h2 : ((ρ k) ^ n) ^ (2 / (n : ℝ)) = (ρ k) ^ 2 := by
            rw [← Real.rpow_natCast (ρ k) n, ← Real.rpow_mul (hρ_pos k).le]
            have hexp : (n : ℝ) * (2 / (n : ℝ)) = (2 : ℕ) := by field_simp; norm_cast
            rw [hexp, Real.rpow_natCast]
          rwa [h2] at h1
        have havg_ge_rk :
            (ρ k) ^ 2 ≤ μT⁻¹ * (∑ q ∈ T, μ_norm q * ‖x k - multiCodeSite n z x ρ q‖ ^ 2) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hμT_pos]
          have hμ_in_nn : 0 ≤ μ_in := Finset.sum_nonneg fun q _ => (hμ_pos q).le
          have hrk2_nn : 0 ≤ (ρ k) ^ 2 := sq_nonneg _
          have h_lb1 : (ρ k) ^ 2 * μT ≤ μ_in * (ρ k) ^ 2 + μ_out * (49 * (ρ k) ^ 2) := by
            rw [hμ_decomp]; nlinarith [hμ_in_nn, hrk2_nn, hμ_out_pos]
          exact le_trans h_lb1 h_sum_d_lb
        linarith [hrpow_lt_rk, havg_ge_rk]

/-! #### Helper Lemmas for Full Star-Cone Avoidance on `P_{n, z}` -/

private theorem cone_quad_three_branch_lb {d2 dot A val : ℝ} (hA : 0 < A)
    (h1 : dot ≤ 0 → val < d2)
    (h2 : 0 ≤ dot → dot ≤ A → val < d2 - dot ^ 2 / A)
    (h3 : A ≤ dot → val < d2 - 2 * dot + A) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, val < d2 - 2 * s * dot + s ^ 2 * A := by
  intro s hs
  by_cases hd0 : dot ≤ 0
  · have h_nonneg : 0 ≤ -2 * s * dot + s ^ 2 * A := by
      have h_lin : 0 ≤ -2 * s * dot := by nlinarith [hs.1, hd0]
      have h_sq : 0 ≤ s ^ 2 * A := by positivity
      linarith [h_lin, h_sq]
    linarith [h1 hd0, h_nonneg]
  · rw [not_le] at hd0
    by_cases hdA : dot ≤ A
    · have h_comp : d2 - 2 * s * dot + s ^ 2 * A =
          (d2 - dot ^ 2 / A) + A * (s - dot / A) ^ 2 := by
        have hA_ne : A ≠ 0 := hA.ne'
        field_simp
        ring
      have h_sq_nn : 0 ≤ A * (s - dot / A) ^ 2 := by positivity
      linarith [h2 hd0.le hdA, h_comp, h_sq_nn]
    · rw [not_le] at hdA
      have h_end : d2 - 2 * s * dot + s ^ 2 * A - (d2 - 2 * dot + A) =
          (1 - s) * (2 * dot - A * (1 + s)) := by ring
      have h_ge : 0 ≤ (1 - s) * (2 * dot - A * (1 + s)) :=
        mul_nonneg (by linarith [hs.2]) (by nlinarith [hs.2, hdA, hA])
      linarith [h3 hdA.le, h_end, h_ge]

private noncomputable def upperConeSmallBound (n : ℕ) : ℝ :=
  match n with
  | 3 => 3 / 4 | 4 => 18 / 25 | 5 => 17 / 25 | 6 => 16 / 25
  | 7 => 3 / 5 | 8 => 57 / 100 | 9 => 11 / 20 | _ => 12 / 25

private theorem upper_cone_middle_branch_small_n {n : ℕ} (hn_lo : 3 ≤ n) (hn_hi : n ≤ 10)
    {b u : ℝ} (hb : b = upperConeSmallBound n)
    (_hu_pos : 0 < u) (hu_lt : u < ((n : ℝ) - 1) / 2)
    (hdot_le_A : b * ((n : ℝ) + u ^ 2) - 2 * u ≤ 2 * u ^ 2) :
    0 < (1 + u ^ 2 / (n : ℝ)) *
          (4 * (n : ℝ) * u ^ 2 * (1 - (2 / (n : ℝ)) * u) -
            (b * ((n : ℝ) + u ^ 2) - 2 * u) ^ 2) -
        (9 / 16 : ℝ) * (n : ℝ) * u ^ 2 := by
  unfold upperConeSmallBound at hb
  interval_cases n
  · -- n = 3
    norm_num at hb hu_lt hdot_le_A
    subst hb
    rw [Nat.cast_ofNat]
    have hu0 : (3 / 4 : ℝ) ≤ u := by nlinarith [hdot_le_A]
    let α : ℝ := u - 3 / 4
    let β : ℝ := 1 - u
    have hα : 0 ≤ α := by dsimp [α]; linarith [hu0]
    have hβ : 0 < β := by dsimp [β]; linarith [hu_lt]
    have hid :
        (1 + u ^ 2 / 3) * (4 * 3 * u ^ 2 * (1 - 2 / 3 * u) - (3 / 4 * (3 + u ^ 2) - 2 * u) ^ 2) -
          9 / 16 * 3 * u ^ 2 =
        (93573 / 16 : ℝ) * β ^ 6 + (82977 / 2 : ℝ) * α * β ^ 5 + (117704 : ℝ) * α ^ 2 * β ^ 4 +
          (172256 : ℝ) * α ^ 3 * β ^ 3 + (412784 / 3 : ℝ) * α ^ 4 * β ^ 2 +
          (170624 / 3 : ℝ) * α ^ 5 * β + (9472 : ℝ) * α ^ 6 := by
      dsimp [α, β]; ring
    rw [hid]; positivity
  · -- n = 4
    norm_num at hb hu_lt hdot_le_A
    subst hb
    rw [Nat.cast_ofNat]
    have hu0 : (7 / 8 : ℝ) ≤ u := by nlinarith [hdot_le_A]
    let α : ℝ := u - 7 / 8
    let β : ℝ := 3 / 2 - u
    have hα : 0 ≤ α := by dsimp [α]; linarith [hu0]
    have hβ : 0 < β := by dsimp [β]; linarith [hu_lt]
    have hid :
        (1 + u ^ 2 / 4) * (4 * 4 * u ^ 2 * (1 - 2 / 4 * u) - (18 / 25 * (4 + u ^ 2) - 2 * u) ^ 2) -
          9 / 16 * 4 * u ^ 2 =
        (4088459 / 78125 : ℝ) * β ^ 6 + (34584232 / 78125 : ℝ) * α * β ^ 5 +
          (108814992 / 78125 : ℝ) * α ^ 2 * β ^ 4 + (168396544 / 78125 : ℝ) * α ^ 3 * β ^ 3 +
          (5427456 / 3125 : ℝ) * α ^ 4 * β ^ 2 + (10561536 / 15625 : ℝ) * α ^ 5 * β +
          (1437696 / 15625 : ℝ) * α ^ 6 := by
      dsimp [α, β]; ring
    rw [hid]; positivity
  · -- n = 5
    norm_num at hb hu_lt hdot_le_A
    subst hb
    rw [Nat.cast_ofNat]
    have hu0 : (1 : ℝ) ≤ u := by nlinarith [hdot_le_A]
    let α : ℝ := u - 1
    let β : ℝ := 2 - u
    have hα : 0 ≤ α := by dsimp [α]; linarith [hu0]
    have hβ : 0 < β := by dsimp [β]; linarith [hu_lt]
    have hid :
        (1 + u ^ 2 / 5) * (4 * 5 * u ^ 2 * (1 - 2 / 5 * u) - (17 / 25 * (5 + u ^ 2) - 2 * u) ^ 2) -
          9 / 16 * 5 * u ^ 2 =
        (319791 / 50000 : ℝ) * β ^ 6 + (363839 / 6250 : ℝ) * α * β ^ 5 +
          (38527 / 200 : ℝ) * α ^ 2 * β ^ 4 + (771489 / 2500 : ℝ) * α ^ 3 * β ^ 3 +
          (100531 / 400 : ℝ) * α ^ 4 * β ^ 2 + (1163763 / 12500 : ℝ) * α ^ 5 * β +
          (118251 / 12500 : ℝ) * α ^ 6 := by
      dsimp [α, β]; ring
    rw [hid]; positivity
  · -- n = 6
    norm_num at hb hu_lt hdot_le_A
    subst hb
    rw [Nat.cast_ofNat]
    have hu0 : (1 : ℝ) ≤ u := by nlinarith [hdot_le_A]
    let α : ℝ := u - 1
    let β : ℝ := 5 / 2 - u
    have hα : 0 ≤ α := by dsimp [α]; linarith [hu0]
    have hβ : 0 < β := by dsimp [β]; linarith [hu_lt]
    have hid :
        (1 + u ^ 2 / 6) * (4 * 6 * u ^ 2 * (1 - 2 / 6 * u) - (16 / 25 * (6 + u ^ 2) - 2 * u) ^ 2) -
          9 / 16 * 6 * u ^ 2 =
        (1336 / 1875 : ℝ) * β ^ 6 + (1223288 / 151875 : ℝ) * α * β ^ 5 +
          (4587662 / 151875 : ℝ) * α ^ 2 * β ^ 4 + (2687288 / 50625 : ℝ) * α ^ 3 * β ^ 3 +
          (7036196 / 151875 : ℝ) * α ^ 4 * β ^ 2 + (2637032 / 151875 : ℝ) * α ^ 5 * β +
          (59914 / 50625 : ℝ) * α ^ 6 := by
      dsimp [α, β]; ring
    rw [hid]; positivity
  · -- n = 7
    norm_num at hb hu_lt hdot_le_A
    subst hb
    rw [Nat.cast_ofNat]
    have hu0 : (9 / 8 : ℝ) ≤ u := by nlinarith [hdot_le_A]
    let α : ℝ := u - 9 / 8
    let β : ℝ := 3 - u
    have hα : 0 ≤ α := by dsimp [α]; linarith [hu0]
    have hβ : 0 < β := by dsimp [β]; linarith [hu_lt]
    have hid :
        (1 + u ^ 2 / 7) * (4 * 7 * u ^ 2 * (1 - 2 / 7 * u) - (3 / 5 * (7 + u ^ 2) - 2 * u) ^ 2) -
          9 / 16 * 7 * u ^ 2 =
        (75150191 / 221484375 : ℝ) * β ^ 6 + (825483536 / 221484375 : ℝ) * α * β ^ 5 +
          (624800768 / 44296875 : ℝ) * α ^ 2 * β ^ 4 + (124496896 / 4921875 : ℝ) * α ^ 3 * β ^ 3 +
          (998718208 / 44296875 : ℝ) * α ^ 4 * β ^ 2 + (1864093696 / 221484375 : ℝ) * α ^ 5 * β +
          (87801856 / 221484375 : ℝ) * α ^ 6 := by
      dsimp [α, β]; ring
    rw [hid]; positivity
  · -- n = 8
    norm_num at hb hu_lt hdot_le_A
    subst hb
    rw [Nat.cast_ofNat]
    have hu0 : (9 / 8 : ℝ) ≤ u := by nlinarith [hdot_le_A]
    let α : ℝ := u - 9 / 8
    let β : ℝ := 7 / 2 - u
    have hα : 0 ≤ α := by dsimp [α]; linarith [hu0]
    have hβ : 0 < β := by dsimp [β]; linarith [hu_lt]
    have hid :
        (1 + u ^ 2 / 8) * (4 * 8 * u ^ 2 * (1 - 2 / 8 * u) - (57 / 100 * (8 + u ^ 2) - 2 * u) ^ 2) -
          9 / 16 * 8 * u ^ 2 =
        (364401911007 / 3763670480000 : ℝ) * β ^ 6 +
          (576665322627 / 470458810000 : ℝ) * α * β ^ 5 +
          (1189589283953 / 235229405000 : ℝ) * α ^ 2 * β ^ 4 +
          (286308176202 / 29403675625 : ℝ) * α ^ 3 * β ^ 3 +
          (272624522402 / 29403675625 : ℝ) * α ^ 4 * β ^ 2 +
          (105746611248 / 29403675625 : ℝ) * α ^ 5 * β +
          (2732140512 / 29403675625 : ℝ) * α ^ 6 := by
      dsimp [α, β]; ring
    rw [hid]; positivity
  · -- n = 9
    norm_num at hb hu_lt hdot_le_A
    subst hb
    rw [Nat.cast_ofNat]
    have hu0 : (5 / 4 : ℝ) ≤ u := by nlinarith [hdot_le_A]
    let α : ℝ := u - 5 / 4
    let β : ℝ := 4 - u
    have hα : 0 ≤ α := by dsimp [α]; linarith [hu0]
    have hβ : 0 < β := by dsimp [β]; linarith [hu_lt]
    have hid :
        (1 + u ^ 2 / 9) * (4 * 9 * u ^ 2 * (1 - 2 / 9 * u) - (11 / 20 * (9 + u ^ 2) - 2 * u) ^ 2) -
          9 / 16 * 9 * u ^ 2 =
        (396869711 / 6377619600 : ℝ) * β ^ 6 + (306100216 / 398601225 : ℝ) * α * β ^ 5 +
          (423961919 / 132867075 : ℝ) * α ^ 2 * β ^ 4 +
          (2489238208 / 398601225 : ℝ) * α ^ 3 * β ^ 3 +
          (482218816 / 79720245 : ℝ) * α ^ 4 * β ^ 2 +
          (12405248 / 5314683 : ℝ) * α ^ 5 * β +
          (20224 / 1771561 : ℝ) * α ^ 6 := by
      dsimp [α, β]; ring
    rw [hid]; positivity
  · -- n = 10
    norm_num at hb hu_lt hdot_le_A
    subst hb
    rw [Nat.cast_ofNat]
    have hu0 : (9 / 8 : ℝ) ≤ u := by nlinarith [hdot_le_A]
    let α : ℝ := u - 9 / 8
    let β : ℝ := 9 / 2 - u
    have hα : 0 ≤ α := by dsimp [α]; linarith [hu0]
    have hβ : 0 < β := by dsimp [β]; linarith [hu_lt]
    have hid :
        (1 + u ^ 2 / 10) *
          (4 * 10 * u ^ 2 * (1 - 2 / 10 * u) - (12 / 25 * (10 + u ^ 2) - 2 * u) ^ 2) -
          9 / 16 * 10 * u ^ 2 =
        (2352853912 / 134521003125 : ℝ) * β ^ 6 +
          (11632522016 / 44840334375 : ℝ) * α * β ^ 5 +
          (10821129856 / 8968066875 : ℝ) * α ^ 2 * β ^ 4 +
          (69874699264 / 26904200625 : ℝ) * α ^ 3 * β ^ 3 +
          (25113258496 / 8968066875 : ℝ) * α ^ 4 * β ^ 2 +
          (54580637696 / 44840334375 : ℝ) * α ^ 5 * β +
          (3544932352 / 134521003125 : ℝ) * α ^ 6 := by
      dsimp [α, β]; ring
    rw [hid]; positivity

private theorem upper_cone_middle_branch_large_n {n : ℕ} (hn : 11 ≤ n) {u : ℝ}
    (hu_pos : 0 < u) (hu_lt : u < ((n : ℝ) - 1) / 2)
    (hdot_le_A : (24 / (5 * (n : ℝ))) * ((n : ℝ) + u ^ 2) - 2 * u ≤ 2 * u ^ 2) :
    0 < (1 + u ^ 2 / (n : ℝ)) *
          (4 * (n : ℝ) * u ^ 2 * (1 - (2 / (n : ℝ)) * u) -
            ((24 / (5 * (n : ℝ))) * ((n : ℝ) + u ^ 2) - 2 * u) ^ 2) -
        (9 / 16 : ℝ) * (n : ℝ) * u ^ 2 := by
  have hn11 : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [hn11]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hu_ge_98 : (9 / 8 : ℝ) ≤ u := by
    have hmul := mul_le_mul_of_nonneg_left hdot_le_A (by positivity : (0 : ℝ) ≤ 5 * (n : ℝ))
    have h_simp : 5 * (n : ℝ) * ((24 / (5 * (n : ℝ))) * ((n : ℝ) + u ^ 2) - 2 * u) =
        24 * (n : ℝ) + 24 * u ^ 2 - 10 * (n : ℝ) * u := by
      field_simp; ring
    rw [h_simp] at hmul
    have h_quad : 24 * (n : ℝ) < 10 * (n : ℝ) * (u ^ 2 + u) := by
      have hu2_pos : 0 < 24 * u ^ 2 := by positivity
      nlinarith [hmul, hu2_pos]
    have h_div : (12 / 5 : ℝ) < u ^ 2 + u := by nlinarith [h_quad, hn_pos]
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [h_div, hlt, hu_pos]
  let N : ℝ := (n : ℝ)
  suffices hF : 0 < 64 * (N + u ^ 2) *
      (25 * N ^ 2 * u ^ 2 * (N - 2 * u) - (12 * N + 12 * u ^ 2 - 5 * N * u) ^ 2) -
      225 * N ^ 4 * u ^ 2 by
    have h_scale :
        64 * (N + u ^ 2) *
            (25 * N ^ 2 * u ^ 2 * (N - 2 * u) - (12 * N + 12 * u ^ 2 - 5 * N * u) ^ 2) -
          225 * N ^ 4 * u ^ 2 =
        400 * N ^ 3 *
          ((1 + u ^ 2 / N) *
              (4 * N * u ^ 2 * (1 - (2 / N) * u) -
                ((24 / (5 * N)) * (N + u ^ 2) - 2 * u) ^ 2) -
            (9 / 16 : ℝ) * N * u ^ 2) := by
      dsimp [N]
      field_simp
      ring
    rw [h_scale] at hF
    have h400_pos : 0 < 400 * N ^ 3 := by dsimp [N]; positivity
    exact pos_of_mul_pos_right hF h400_pos.le
  let y : ℝ := (N - 1) / 2 - u
  have hy_pos : 0 < y := by dsimp [y, N]; linarith [hu_lt]
  have hN_eq : N = 1 + 2 * u + 2 * y := by dsimp [y]; ring
  rw [hN_eq]
  by_cases hy_split : (3 / 2 : ℝ) ≤ y
  · let dx : ℝ := u - 9 / 8
    let dy : ℝ := y - 3 / 2
    have hdx : 0 ≤ dx := by dsimp [dx]; linarith [hu_ge_98]
    have hdy : 0 ≤ dy := by dsimp [dy]; linarith [hy_split]
    have hid :
        64 * ((1 + 2 * u + 2 * y) + u ^ 2) *
            (25 * (1 + 2 * u + 2 * y) ^ 2 * u ^ 2 * ((1 + 2 * u + 2 * y) - 2 * u) -
              (12 * (1 + 2 * u + 2 * y) + 12 * u ^ 2 - 5 * (1 + 2 * u + 2 * y) * u) ^ 2) -
          225 * (1 + 2 * u + 2 * y) ^ 4 * u ^ 2 =
        (7975632159 / 16384 : ℝ) + (110394441 / 64 : ℝ) * dy +
          (153739161 / 128 : ℝ) * dy ^ 2 + (311292 : ℝ) * dy ^ 3 + (111375 / 4 : ℝ) * dy ^ 4 +
          (4599597909 / 1024 : ℝ) * dx + (482006169 / 64 : ℝ) * dx * dy +
          (7515873 / 2 : ℝ) * dx * dy ^ 2 + (738465 : ℝ) * dx * dy ^ 3 +
          (49500 : ℝ) * dx * dy ^ 4 + (1589175489 / 256 : ℝ) * dx ^ 2 +
          (65357869 / 8 : ℝ) * dx ^ 2 * dy + (3184563 : ℝ) * dx ^ 2 * dy ^ 2 +
          (471000 : ℝ) * dx ^ 2 * dy ^ 3 + (22000 : ℝ) * dx ^ 2 * dy ^ 4 +
          (32030643 / 8 : ℝ) * dx ^ 3 + (4339674 : ℝ) * dx ^ 3 * dy +
          (1286640 : ℝ) * dx ^ 3 * dy ^ 2 + (120000 : ℝ) * dx ^ 3 * dy ^ 3 +
          (5651889 / 4 : ℝ) * dx ^ 4 + (1274384 : ℝ) * dx ^ 4 * dy +
          (269600 : ℝ) * dx ^ 4 * dy ^ 2 + (12800 : ℝ) * dx ^ 4 * dy ^ 3 +
          (270036 : ℝ) * dx ^ 5 + (202560 : ℝ) * dx ^ 5 * dy +
          (25600 : ℝ) * dx ^ 5 * dy ^ 2 + (21744 : ℝ) * dx ^ 6 +
          (12800 : ℝ) * dx ^ 6 * dy := by
      dsimp [dx, dy]; ring
    rw [hid]; positivity
  · rw [not_le] at hy_split
    have hu_ge_72 : (7 / 2 : ℝ) ≤ u := by
      dsimp [y, N] at hy_split
      linarith [hn11, hy_split]
    let dx : ℝ := u - 7 / 2
    let dy : ℝ := y
    have hdx : 0 ≤ dx := by dsimp [dx]; linarith [hu_ge_72]
    have hdy : 0 < dy := hy_pos
    have hid :
        64 * ((1 + 2 * u + 2 * y) + u ^ 2) *
            (25 * (1 + 2 * u + 2 * y) ^ 2 * u ^ 2 * ((1 + 2 * u + 2 * y) - 2 * u) -
              (12 * (1 + 2 * u + 2 * y) + 12 * u ^ 2 - 5 * (1 + 2 * u + 2 * y) * u) ^ 2) -
          225 * (1 + 2 * u + 2 * y) ^ 4 * u ^ 2 =
        (362736 : ℝ) + (56301984 : ℝ) * dy + (29160832 : ℝ) * dy ^ 2 +
          (5119712 : ℝ) * dy ^ 3 + (269500 : ℝ) * dy ^ 4 + (5843808 : ℝ) * dx +
          (84904128 : ℝ) * dx * dy + (35640192 : ℝ) * dx * dy ^ 2 +
          (4768240 : ℝ) * dx * dy ^ 3 + (154000 : ℝ) * dx * dy ^ 4 +
          (6122880 : ℝ) * dx ^ 2 + (52325216 : ℝ) * dx ^ 2 * dy +
          (17286248 : ℝ) * dx ^ 2 * dy ^ 2 + (1627200 : ℝ) * dx ^ 2 * dy ^ 3 +
          (22000 : ℝ) * dx ^ 2 * dy ^ 4 + (2623680 : ℝ) * dx ^ 3 +
          (17056752 : ℝ) * dx ^ 3 * dy + (4204640 : ℝ) * dx ^ 3 * dy ^ 2 +
          (241600 : ℝ) * dx ^ 3 * dy ^ 3 + (562620 : ℝ) * dx ^ 4 +
          (3128384 : ℝ) * dx ^ 4 * dy + (516000 : ℝ) * dx ^ 4 * dy ^ 2 +
          (12800 : ℝ) * dx ^ 4 * dy ^ 3 + (60048 : ℝ) * dx ^ 5 +
          (308160 : ℝ) * dx ^ 5 * dy + (25600 : ℝ) * dx ^ 5 * dy ^ 2 +
          (2544 : ℝ) * dx ^ 6 + (12800 : ℝ) * dx ^ 6 * dy := by
      dsimp [dx, dy]; ring
    rw [hid]; positivity

private theorem rpow_neg_two_div_ge_of_pow_le {M p q : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hM : 0 < M) (_hpq : 0 < p / q) (hq : 0 < q)
    (h_pow : M ^ 2 * p ^ n ≤ q ^ n) :
    p / q ≤ M ^ (-2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrhs_pos : 0 < M ^ (-2 / (n : ℝ)) := Real.rpow_pos_of_pos hM _
  by_contra hlt
  rw [not_le] at hlt
  have hpow_lt := pow_lt_pow_left₀ hlt hrhs_pos.le (by omega : n ≠ 0)
  have hrhs_pow : (M ^ (-2 / (n : ℝ))) ^ n = 1 / M ^ 2 := by
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hM.le]
    have hexp : (-2 / (n : ℝ)) * (n : ℝ) = -(2 : ℕ) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; norm_cast
    rw [hexp, Real.rpow_neg hM.le, Real.rpow_natCast, one_div]
  rw [hrhs_pow, div_pow, div_lt_div_iff₀ (pow_pos hM 2) (pow_pos hq n)] at hpow_lt
  linarith [hpow_lt, h_pow]

private theorem unit_code_laguerre_chord_bounds {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx_sph : ‖x - Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)‖ =
      Real.sqrt (1 - z))
    (hx_cell : ∀ T : Finset (Fin (n - 1) × Bool × Bool), T.Nonempty →
      ((T.card : ℝ) / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ)) ≤
        (T.card : ℝ)⁻¹ * ∑ idx ∈ T, ‖x - codeSite n z idx‖ ^ 2)
    (idx : Fin (n - 1) × Bool × Bool) :
    (1 - ‖x - codeSite n z idx‖ ^ 2 =
      2 * ⟪x, codeSite n z idx -
        Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)⟫) ∧
    (1 - ‖x - codeSite n z idx‖ ^ 2 ≤
      1 - (4 * ((n : ℝ) - 1)) ^ (-2 / (n : ℝ))) ∧
    (if idx.2.1 then
      1 - ‖x - codeSite n z idx‖ ^ 2 ≤
        2 / (n : ℝ) + 2 * (1 - (2 : ℝ) ^ (-2 / (n : ℝ)))
    else
      1 - ‖x - codeSite n z idx‖ ^ 2 ≤ 2 / (n : ℝ)) := by
  let c₁ : EuclideanSpace ℝ (Fin n) :=
    Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)
  let M : ℝ := 4 * ((n : ℝ) - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_ge4 : (4 : ℝ) ≤ M := by dsimp [M]; linarith [hn2]
  have hM_pos : 0 < M := by linarith [hM_ge4]
  have hM_nat : ((4 * (n - 1) : ℕ) : ℝ) = M := by
    dsimp [M]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h1z_pos : 0 < 1 - z := by linarith [hz_hi]
  have hc₁_sq : ‖c₁‖ ^ 2 = 1 - z := by
    dsimp [c₁]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h1z_pos.le]
    have hen : ‖(EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_single_single]
      simp
    rw [hen, mul_one]
  have hx_norm_sq : ‖x‖ ^ 2 = 2 * ⟪x, c₁⟫ := by
    have hxc : ‖x - c₁‖ ^ 2 = 1 - z := by
      rw [hx_sph, Real.sq_sqrt h1z_pos.le]
    rw [norm_sub_sq_real, hc₁_sq] at hxc
    linarith [hxc]
  have h_chord : ∀ q : Fin (n - 1) × Bool × Bool,
      1 - ‖x - codeSite n z q‖ ^ 2 = 2 * ⟪x, codeSite n z q - c₁⟫ := by
    intro q
    rw [norm_sub_sq_real, norm_sq_codeSite_eq_one hn hz_lo hz_hi q, hx_norm_sq, inner_sub_right]
    ring
  have h_sum_all : (∑ q : Fin (n - 1) × Bool × Bool, ‖x - codeSite n z q‖ ^ 2) = M := by
    have hbary := codeSite_barycenter hn z
    have hsum_sites : (∑ q : Fin (n - 1) × Bool × Bool, codeSite n z q) = M • c₁ := by
      dsimp [M, c₁] at hbary ⊢
      have hm_eq := congrArg (M • ·) hbary
      dsimp [M] at hm_eq
      rwa [smul_inv_smul₀ hM_pos.ne'] at hm_eq
    have h_diff_sum :
        (∑ q : Fin (n - 1) × Bool × Bool, (1 - ‖x - codeSite n z q‖ ^ 2)) = 0 := by
      simp_rw [h_chord, ← Finset.mul_sum, ← inner_sum, Finset.sum_sub_distrib, hsum_sites,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have hcard_eq : (n - 1) * (2 * 2) = 4 * (n - 1) := by ring
      rw [hcard_eq, ← Nat.cast_smul_eq_nsmul ℝ, hM_nat, sub_self, inner_zero_right, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h_diff_sum
    have hcard_eq : (n - 1) * (2 * 2) = 4 * (n - 1) := by ring
    rw [hcard_eq, nsmul_eq_mul, mul_one, hM_nat] at h_diff_sum
    linarith [h_diff_sum]
  have h_single : 1 - ‖x - codeSite n z idx‖ ^ 2 ≤ 1 - M ^ (-2 / (n : ℝ)) := by
    have hs1 := hx_cell {idx} (Finset.singleton_nonempty idx)
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton] at hs1
    have h_inv_rpow : ((1 : ℝ) / M) ^ (2 / (n : ℝ)) = M ^ (-2 / (n : ℝ)) := by
      rw [one_div, Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le, neg_div]
    dsimp [M] at h_inv_rpow ⊢
    rw [h_inv_rpow] at hs1
    linarith [hs1]
  let idx' : Fin (n - 1) × Bool × Bool := (idx.1, idx.2.1, !idx.2.2)
  have h_comp_p' : -(2 / (n : ℝ)) ≤ 1 - ‖x - codeSite n z idx'‖ ^ 2 := by
    let Tc := Finset.univ.erase idx'
    have hTc_card_nat : Tc.card = 4 * (n - 1) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    have hTc_ne : Tc.Nonempty := by
      rw [← Finset.card_pos, hTc_card_nat]; omega
    have hTc_card_r : (Tc.card : ℝ) = M - 1 := by
      rw [hTc_card_nat, Nat.cast_sub (by omega : 1 ≤ 4 * (n - 1)), hM_nat, Nat.cast_one]
    have hTc_pos : 0 < M - 1 := by linarith [hM_ge4]
    have hc := hx_cell Tc hTc_ne
    rw [hTc_card_r] at hc
    have hmul_c := mul_le_mul_of_nonneg_left hc hTc_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hTc_pos.ne', one_mul] at hmul_c
    have hsum_erase :
        (∑ q ∈ Tc, ‖x - codeSite n z q‖ ^ 2) = M - ‖x - codeSite n z idx'‖ ^ 2 := by
      have h_er := Finset.add_sum_erase Finset.univ (fun q => ‖x - codeSite n z q‖ ^ 2)
        (Finset.mem_univ idx')
      dsimp [Tc] at h_er ⊢
      linarith [h_er, h_sum_all]
    rw [hsum_erase] at hmul_c
    have hrpow_id : (M - 1) * ((M - 1) / M) ^ (2 / (n : ℝ)) =
        M * (1 - 1 / M) ^ (1 + 2 / (n : ℝ)) := by
      have hdiv_eq : (M - 1) / M = 1 - 1 / M := by
        have hM_ne : M ≠ 0 := hM_pos.ne'
        field_simp
      have h1M_pos : 0 < 1 - 1 / M := by
        have hlt1 : 1 / M < 1 := by rw [div_lt_one hM_pos]; linarith [hM_ge4]
        linarith [hlt1]
      rw [hdiv_eq, Real.rpow_add h1M_pos, Real.rpow_one]
      have hM_sub : M * (1 - 1 / M) = M - 1 := by
        have hM_ne : M ≠ 0 := hM_pos.ne'
        field_simp
      calc (M - 1) * (1 - 1 / M) ^ (2 / (n : ℝ))
          = (M * (1 - 1 / M)) * (1 - 1 / M) ^ (2 / (n : ℝ)) := by rw [hM_sub]
        _ = M * ((1 - 1 / M) * (1 - 1 / M) ^ (2 / (n : ℝ))) := by ring
    have hbern : 1 + (1 + 2 / (n : ℝ)) * (-1 / M) ≤ (1 + (-1 / M)) ^ (1 + 2 / (n : ℝ)) := by
      refine one_add_mul_self_le_rpow_one_add ?_ ?_
      · have hneg_eq : -1 / M = -(1 / M) := by ring
        have hle1 : 1 / M ≤ 1 := by rw [div_le_one hM_pos]; linarith [hM_ge4]
        linarith [hneg_eq, hle1]
      · have h2n_pos : (0 : ℝ) < 2 / (n : ℝ) := div_pos (by norm_num) hn_pos
        linarith [h2n_pos]
    have hbern' : M - (1 + 2 / (n : ℝ)) ≤ M * (1 - 1 / M) ^ (1 + 2 / (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hbern hM_pos.le
      have h1 : M * (1 + (1 + 2 / (n : ℝ)) * (-1 / M)) = M - (1 + 2 / (n : ℝ)) := by
        have hM_ne : M ≠ 0 := hM_pos.ne'
        field_simp; ring
      have h2 : 1 + (-1 / M) = 1 - 1 / M := by ring
      rwa [h1, h2] at hm
    dsimp [M] at hmul_c
    linarith [hmul_c, hrpow_id, hbern']
  have h_pair_sum :
      (1 - ‖x - codeSite n z idx‖ ^ 2) + (1 - ‖x - codeSite n z idx'‖ ^ 2) =
        4 * ((if idx.2.1 then aPlus n z else aMinus n z) - Real.sqrt (1 - z)) *
          x.ofLp ⟨n - 1, by omega⟩ := by
    rw [h_chord idx, h_chord idx']
    have hp_add : codeSite n z idx + codeSite n z idx' =
        (2 * if idx.2.1 then aPlus n z else aMinus n z) •
          EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) := by
      rcases idx with ⟨j, bLat, bSign⟩
      dsimp [idx', codeSite]
      ext m
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      cases bSign <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
        split_ifs <;> ring
    have h_inner_comb : 2 * ⟪x, codeSite n z idx - c₁⟫ + 2 * ⟪x, codeSite n z idx' - c₁⟫ =
        2 * ⟪x, (codeSite n z idx + codeSite n z idx') - (2 : ℝ) • c₁⟫ := by
      simp only [inner_sub_right, inner_add_right, inner_smul_right]
      ring
    rw [h_inner_comb, hp_add]
    dsimp [c₁]
    rw [smul_smul, ← sub_smul, real_inner_comm]
    simp only [inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial]
    ring
  have hxn_nonneg : 0 ≤ x.ofLp ⟨n - 1, by omega⟩ := by
    have hsq_le : (x.ofLp ⟨n - 1, by omega⟩ - Real.sqrt (1 - z)) ^ 2 ≤ 1 - z := by
      have h1 : ‖x - c₁‖ ^ 2 = 1 - z := by rw [hx_sph, Real.sq_sqrt h1z_pos.le]
      rw [EuclideanSpace.norm_sq_eq] at h1
      have hterm : ‖(x - c₁).ofLp ⟨n - 1, by omega⟩‖ ^ 2 ≤
          ∑ i : Fin n, ‖(x - c₁).ofLp i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin n => ‖(x - c₁).ofLp i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      have heval : ‖(x - c₁).ofLp ⟨n - 1, by omega⟩‖ ^ 2 =
          (x.ofLp ⟨n - 1, by omega⟩ - Real.sqrt (1 - z)) ^ 2 := by
        let idx_n : Fin n := ⟨n - 1, by omega⟩
        change ‖(x - Real.sqrt (1 - z) • EuclideanSpace.single idx_n (1 : ℝ)).ofLp idx_n‖ ^ 2 =
          (x.ofLp idx_n - Real.sqrt (1 - z)) ^ 2
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          ↓reduceIte, mul_one, Real.norm_eq_abs, sq_abs]
      linarith [h1, hterm, heval]
    have h_abs : |x.ofLp ⟨n - 1, by omega⟩ - Real.sqrt (1 - z)| ≤ Real.sqrt (1 - z) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    linarith [(abs_le.mp h_abs).1]
  have h_upper_half :
      2 * Real.sqrt (z / (n : ℝ)) * x.ofLp ⟨n - 1, by omega⟩ ≤
        1 - (2 : ℝ) ^ (-2 / (n : ℝ)) := by
    let T_up : Finset (Fin (n - 1) × Bool × Bool) := Finset.univ.filter fun q => q.2.1 = true
    have hf_up : Function.Injective (fun y : Fin (n - 1) × Bool => (y.1, true, y.2)) := by
      intro y₁ y₂ h
      exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    let emb_up : (Fin (n - 1) × Bool) ↪ (Fin (n - 1) × Bool × Bool) :=
      ⟨fun y => (y.1, true, y.2), hf_up⟩
    have himg_up : Finset.univ.map emb_up = T_up := by
      ext ⟨j, bLat, bSign⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and, T_up, Finset.mem_filter, emb_up]
      constructor
      · rintro ⟨⟨j', s'⟩, h⟩
        exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      · intro hb
        exact ⟨(j, bSign), Prod.ext rfl (Prod.ext hb.symm rfl)⟩
    have hcard_up : T_up.card = 2 * (n - 1) := by
      rw [← himg_up, Finset.card_map, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
      ring
    have hT_up_ne : T_up.Nonempty := by rw [← Finset.card_pos, hcard_up]; omega
    have hcard_up_r : (T_up.card : ℝ) = M / 2 := by
      rw [hcard_up]
      dsimp [M]
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    have hc_up := hx_cell T_up hT_up_ne
    rw [hcard_up_r] at hc_up
    have hM2_pos : 0 < M / 2 := by linarith [hM_pos]
    have hfrac_half : (M / 2) / M = 1 / 2 := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      field_simp
    have h_rpow_half : ((1 / 2 : ℝ)) ^ (2 / (n : ℝ)) = (2 : ℝ) ^ (-2 / (n : ℝ)) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_div]
    dsimp [M] at hfrac_half
    rw [hfrac_half, h_rpow_half] at hc_up
    have hmul_up := mul_le_mul_of_nonneg_left hc_up hM2_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hM2_pos.ne', one_mul] at hmul_up
    have h_sum_up :
        (∑ q ∈ T_up, (1 - ‖x - codeSite n z q‖ ^ 2)) =
          (M / 2) * (2 * Real.sqrt (z / (n : ℝ)) * x.ofLp ⟨n - 1, by omega⟩) := by
      simp_rw [h_chord]
      rw [← himg_up, Finset.sum_map, Fintype.sum_prod_type]
      have h_pair_j : ∀ j : Fin (n - 1),
          (∑ bSign : Bool, 2 * ⟪x, codeSite n z (emb_up (j, bSign)) - c₁⟫) =
            4 * Real.sqrt (z / (n : ℝ)) * x.ofLp ⟨n - 1, by omega⟩ := by
        intro j
        rw [Fintype.sum_bool]
        change 2 * ⟪x, codeSite n z (j, true, true) - c₁⟫ +
            2 * ⟪x, codeSite n z (j, true, false) - c₁⟫ = _
        have h_add_up :
            (codeSite n z (j, true, true) - c₁) + (codeSite n z (j, true, false) - c₁) =
              (2 * Real.sqrt (z / (n : ℝ))) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) := by
          let idx_n : Fin n := ⟨n - 1, by omega⟩
          ext m
          change ((codeSite n z (j, true, true) -
              Real.sqrt (1 - z) • EuclideanSpace.single idx_n (1 : ℝ)) +
            (codeSite n z (j, true, false) -
              Real.sqrt (1 - z) • EuclideanSpace.single idx_n (1 : ℝ))).ofLp m =
            ((2 * Real.sqrt (z / (n : ℝ))) • EuclideanSpace.single idx_n (1 : ℝ)).ofLp m
          simp only [codeSite, aPlus, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, ↓reduceIte, Bool.false_eq_true]
          split_ifs <;> ring
        have h_in : 2 * ⟪x, codeSite n z (j, true, true) - c₁⟫ +
            2 * ⟪x, codeSite n z (j, true, false) - c₁⟫ =
            2 * ⟪x, (codeSite n z (j, true, true) - c₁) +
              (codeSite n z (j, true, false) - c₁)⟫ := by
          rw [inner_add_right]; ring
        rw [h_in, h_add_up, real_inner_comm]
        simp only [inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial]
        ring
      simp_rw [h_pair_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hn_sub]
      dsimp [M]; ring
    have h_sum_1 :
        (∑ q ∈ T_up, (1 - ‖x - codeSite n z q‖ ^ 2)) =
          M / 2 - ∑ q ∈ T_up, ‖x - codeSite n z q‖ ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_up_r]
    have h_prod_le :
        (M / 2) * (2 * Real.sqrt (z / (n : ℝ)) * x.ofLp ⟨n - 1, by omega⟩) ≤
          (M / 2) * (1 - (2 : ℝ) ^ (-2 / (n : ℝ))) := by
      linarith [h_sum_up, h_sum_1, hmul_up]
    exact le_of_mul_le_mul_left h_prod_le hM2_pos
  have h_lat_bound :
      if idx.2.1 then
        1 - ‖x - codeSite n z idx‖ ^ 2 ≤ 2 / (n : ℝ) + 2 * (1 - (2 : ℝ) ^ (-2 / (n : ℝ)))
      else
        1 - ‖x - codeSite n z idx‖ ^ 2 ≤ 2 / (n : ℝ) := by
    cases hb : idx.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h_dm : aMinus n z - Real.sqrt (1 - z) = -Real.sqrt (z / (n : ℝ)) := by
        unfold aMinus; ring
      rw [hb] at h_pair_sum
      simp only [Bool.false_eq_true, ↓reduceIte, h_dm] at h_pair_sum
      have hnonpos : 4 * (-Real.sqrt (z / (n : ℝ))) * x.ofLp ⟨n - 1, by omega⟩ ≤ 0 := by
        have hsq_nn : 0 ≤ Real.sqrt (z / (n : ℝ)) := Real.sqrt_nonneg _
        nlinarith [hsq_nn, hxn_nonneg]
      linarith [h_pair_sum, h_comp_p', hnonpos]
    · simp only [↓reduceIte]
      have h_dp : aPlus n z - Real.sqrt (1 - z) = Real.sqrt (z / (n : ℝ)) := by
        unfold aPlus; ring
      rw [hb] at h_pair_sum
      simp only [↓reduceIte, h_dp] at h_pair_sum
      have h_four_le :
          4 * Real.sqrt (z / (n : ℝ)) * x.ofLp ⟨n - 1, by omega⟩ ≤
            2 * (1 - (2 : ℝ) ^ (-2 / (n : ℝ))) := by
        have h2 := mul_le_mul_of_nonneg_left h_upper_half (by norm_num : (0 : ℝ) ≤ 2)
        have hid : 2 * (2 * Real.sqrt (z / (n : ℝ)) * x.ofLp ⟨n - 1, by omega⟩) =
            4 * Real.sqrt (z / (n : ℝ)) * x.ofLp ⟨n - 1, by omega⟩ := by ring
        linarith [h2, hid]
      linarith [h_pair_sum, h_comp_p', h_four_le]
  exact ⟨h_chord idx, h_single, h_lat_bound⟩

private theorem unit_code_cone_quad_identity {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx_sph : ‖x - Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)‖ =
      Real.sqrt (1 - z))
    (idx : Fin (n - 1) × Bool × Bool)
    (h_chord_idx : 1 - ‖x - codeSite n z idx‖ ^ 2 =
      2 * ⟪x, codeSite n z idx -
        Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)⟫)
    {s : ℝ} (hs0 : 0 ≤ s) :
    let c₁ : EuclideanSpace ℝ (Fin n) :=
      Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ);
    let t : ℝ := Real.sqrt ((1 - z) / ((n : ℝ) * z));
    (‖(1 - s) • c₁ + s • x - codeSite n z idx‖ ^ 2 =
      ‖codeSite n z idx - c₁‖ ^ 2 -
        2 * s * ⟪x - c₁, codeSite n z idx - c₁⟫ + s ^ 2 * (1 - z)) ∧
    (‖codeSite n z idx - c₁‖ ^ 2 =
      if idx.2.1 then z - 2 * t * z else z + 2 * t * z) ∧
    (2 * ⟪x - c₁, codeSite n z idx - c₁⟫ =
      (1 - ‖x - codeSite n z idx‖ ^ 2) -
        if idx.2.1 then 2 * t * z else -(2 * t * z)) := by
  intro c₁ t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hz0 : 0 < z := lt_trans (by positivity) hz_lo
  have h1z_pos : 0 < 1 - z := by linarith [hz_hi]
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = (1 - z) / ((n : ℝ) * z) := Real.sq_sqrt (by positivity)
  have hprod_sqrt :
      2 * Real.sqrt (1 - z) * Real.sqrt (z / (n : ℝ)) = 2 * t * z := by
    rw [mul_assoc, ← Real.sqrt_mul h1z_pos.le]
    have h_arg : (1 - z) * (z / (n : ℝ)) = (t * z) ^ 2 := by
      rw [mul_pow, ht_sq]
      have hnz_ne : (n : ℝ) * z ≠ 0 := (mul_pos hn_pos hz0).ne'
      field_simp
    rw [h_arg, Real.sqrt_sq (mul_pos ht_pos hz0).le, mul_assoc]
  have hs1_sq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1z_pos.le
  have hc₁_sq : ‖c₁‖ ^ 2 = 1 - z := by
    dsimp [c₁]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs1_sq]
    have hen : ‖(EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_single_single]
      simp
    rw [hen, mul_one]
  have h_cone_quad :
      ‖(1 - s) • c₁ + s • x - codeSite n z idx‖ ^ 2 =
        ‖codeSite n z idx - c₁‖ ^ 2 -
          2 * s * ⟪x - c₁, codeSite n z idx - c₁⟫ + s ^ 2 * (1 - z) := by
    have hvec : (1 - s) • c₁ + s • x - codeSite n z idx =
        s • (x - c₁) - (codeSite n z idx - c₁) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hvx : ‖x - c₁‖ ^ 2 = 1 - z := by rw [hx_sph, hs1_sq]
    rw [hvec, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs0, mul_pow, hvx,
      inner_smul_left, conj_trivial]
    ring
  have h_pc₁_sq :
      ‖codeSite n z idx - c₁‖ ^ 2 =
        if idx.2.1 then z - 2 * t * z else z + 2 * t * z := by
    rw [norm_sub_sq_real, norm_sq_codeSite_eq_one hn hz_lo hz_hi idx, hc₁_sq]
    have h_in : 2 * ⟪codeSite n z idx, c₁⟫ =
        2 * Real.sqrt (1 - z) * (if idx.2.1 then aPlus n z else aMinus n z) := by
      rcases idx with ⟨j, bLat, bSign⟩
      have hj_ne :
          (⟨j.1, by have := j.isLt; omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro hc; have hv : j.1 = n - 1 := congrArg Fin.val hc; have := j.isLt; omega
      dsimp [c₁, codeSite]
      simp only [inner_add_left, inner_smul_right, inner_single_single,
        hj_ne, ↓reduceIte]
      ring
    rw [h_in]
    cases idx.2.1 <;> simp only [↓reduceIte, Bool.false_eq_true, aPlus, aMinus]
    · calc 1 - 2 * Real.sqrt (1 - z) * (Real.sqrt (1 - z) - Real.sqrt (z / (n : ℝ))) + (1 - z)
          = 2 - z - 2 * Real.sqrt (1 - z) ^ 2 + 2 * Real.sqrt (1 - z) * Real.sqrt (z / (n : ℝ)) := by ring
        _ = 2 - z - 2 * (1 - z) + 2 * t * z := by rw [hs1_sq, hprod_sqrt]
        _ = z + 2 * t * z := by ring
    · calc 1 - 2 * Real.sqrt (1 - z) * (Real.sqrt (1 - z) + Real.sqrt (z / (n : ℝ))) + (1 - z)
          = 2 - z - 2 * Real.sqrt (1 - z) ^ 2 - 2 * Real.sqrt (1 - z) * Real.sqrt (z / (n : ℝ)) := by ring
        _ = 2 - z - 2 * (1 - z) - 2 * t * z := by rw [hs1_sq, hprod_sqrt]
        _ = z - 2 * t * z := by ring
  have h_dot_eq :
      2 * ⟪x - c₁, codeSite n z idx - c₁⟫ =
        (1 - ‖x - codeSite n z idx‖ ^ 2) -
          if idx.2.1 then 2 * t * z else -(2 * t * z) := by
    rw [inner_sub_left, mul_sub]
    dsimp [c₁] at h_chord_idx ⊢
    rw [← h_chord_idx]
    have h_c₁_xi :
        2 * ⟪Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ),
          codeSite n z idx -
            Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)⟫ =
        if idx.2.1 then 2 * t * z else -(2 * t * z) := by
      rcases idx with ⟨j, bLat, bSign⟩
      have hj_ne :
          (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨j.1, by have := j.isLt; omega⟩ := by
        intro hc; have hv : n - 1 = j.1 := congrArg Fin.val hc; have := j.isLt; omega
      dsimp [codeSite]
      simp only [inner_sub_right, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, inner_single_single, hj_ne, ↓reduceIte]
      cases bLat <;> simp only [↓reduceIte, Bool.false_eq_true, aPlus, aMinus]
      · rw [← hprod_sqrt]; ring
      · rw [← hprod_sqrt]; ring
    rw [h_c₁_xi]
  exact ⟨h_cone_quad, h_pc₁_sq, h_dot_eq⟩

private theorem unit_cone_lower_lat_scalar {z t s b : ℝ}
    (hz0 : 0 < z) (hz_hi : z < 1) (ht_pos : 0 < t)
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hb_1_sub : (1 / 4 : ℝ) ≤ 1 - b) (hb_lt_z : b < z) :
    (9 / 64 : ℝ) * z ^ 2 <
      (z + 2 * t * z) - 2 * s * ((b + 2 * t * z) / 2) + s ^ 2 * (1 - z) := by
  have h1z_pos : 0 < 1 - z := by linarith [hz_hi]
  refine cone_quad_three_branch_lb h1z_pos ?_ ?_ ?_ s hs
  · intro _
    have hz_sq_lt : (9 / 64 : ℝ) * z ^ 2 < z := by nlinarith [hz0, hz_hi]
    have h2tz_pos : 0 < 2 * t * z := by positivity
    linarith [hz_sq_lt, h2tz_pos]
  · intro hd0 hdA
    have hsq_le_dot : ((b + 2 * t * z) / 2) ^ 2 / (1 - z) ≤ (b + 2 * t * z) / 2 := by
      rw [div_le_iff₀ h1z_pos, sq]
      exact mul_le_mul_of_nonneg_left hdA hd0
    have hz2_lt : (9 / 64 : ℝ) * z ^ 2 < z / 2 := by nlinarith [hz0, hz_hi]
    have htz_pos : 0 < t * z := mul_pos ht_pos hz0
    linarith [hsq_le_dot, hz2_lt, hb_lt_z, htz_pos]
  · intro _
    have h_end_eq : (z + 2 * t * z) - 2 * ((b + 2 * t * z) / 2) + (1 - z) = 1 - b := by ring
    rw [h_end_eq]
    have hz2_lt1 : z ^ 2 < 1 := by nlinarith [hz0, hz_hi]
    linarith [hb_1_sub, hz2_lt1]

private theorem unit_cone_upper_lat_scalar {n : ℕ} (hn : 2 ≤ n) {z t s b : ℝ}
    (hz0 : 0 < z) (hz_hi : z < 1) (ht_pos : 0 < t)
    (hz_eq_t : z * (1 + (n : ℝ) * t ^ 2) = 1)
    (h1z_eq_t : 1 - z = (n : ℝ) * t ^ 2 * z)
    (ht_lt_max : t < ((n : ℝ) - 1) / (2 * (n : ℝ)))
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hb_1_sub : (1 / 4 : ℝ) ≤ 1 - b)
    (hb_n2 : n = 2 → b = 3 / 4)
    (hb_small : 3 ≤ n → n ≤ 10 → b = upperConeSmallBound n)
    (hb_large : 11 ≤ n → b = 24 / (5 * (n : ℝ))) :
    (9 / 64 : ℝ) * z ^ 2 <
      (z - 2 * t * z) - 2 * s * ((b - 2 * t * z) / 2) + s ^ 2 * (1 - z) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1z_pos : 0 < 1 - z := by linarith [hz_hi]
  let d2 := z - 2 * t * z
  let dot := (b - 2 * t * z) / 2
  refine cone_quad_three_branch_lb h1z_pos ?_ ?_ ?_ s hs
  · -- Branch 1: dot ≤ 0 => d2 = (1 - 2*t)*z > (9/64)*z^2
    intro _
    suffices h_fac : (9 / 64 : ℝ) < (1 - 2 * t) * (1 + (n : ℝ) * t ^ 2) by
      have hmul := mul_lt_mul_of_pos_right h_fac (pow_pos hz0 2)
      have hid : (1 - 2 * t) * (1 + (n : ℝ) * t ^ 2) * z ^ 2 = (1 - 2 * t) * z := by
        calc (1 - 2 * t) * (1 + (n : ℝ) * t ^ 2) * z ^ 2
            = (1 - 2 * t) * z * (z * (1 + (n : ℝ) * t ^ 2)) := by ring
          _ = (1 - 2 * t) * z := by rw [hz_eq_t, mul_one]
      linarith [hmul, hid]
    by_cases ht25 : t ≤ 2 / 5
    · have h1 : (1 / 5 : ℝ) ≤ 1 - 2 * t := by linarith [ht25]
      have h2 : 1 < 1 + (n : ℝ) * t ^ 2 := by
        have hnt2 : 0 < (n : ℝ) * t ^ 2 := by positivity
        linarith [hnt2]
      nlinarith [h1, h2]
    · rw [not_le] at ht25
      have h1 : 1 / (n : ℝ) < 1 - 2 * t := by
        have h2t : 2 * t < ((n : ℝ) - 1) / (n : ℝ) := by
          have hmul2 := mul_lt_mul_of_pos_left ht_lt_max (by norm_num : (0 : ℝ) < 2)
          have hid2 : 2 * (((n : ℝ) - 1) / (2 * (n : ℝ))) = ((n : ℝ) - 1) / (n : ℝ) := by ring
          rwa [hid2] at hmul2
        have hsub : 1 - ((n : ℝ) - 1) / (n : ℝ) = 1 / (n : ℝ) := by
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp; ring
        linarith [h2t, hsub]
      have h2 : (4 / 25 : ℝ) * (n : ℝ) < 1 + (n : ℝ) * t ^ 2 := by
        have ht2_gt : (4 / 25 : ℝ) < t ^ 2 := by nlinarith [ht25]
        have hmul_n := mul_lt_mul_of_pos_left ht2_gt hn_pos
        linarith [hmul_n]
      have hprod := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      have hcancel : (1 / (n : ℝ)) * ((4 / 25 : ℝ) * (n : ℝ)) = 4 / 25 := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
      linarith [hprod, hcancel]
  · -- Branch 2: 0 ≤ dot ≤ 1 - z
    intro _hd0 hdA
    let u : ℝ := (n : ℝ) * t
    have hu_pos : 0 < u := mul_pos hn_pos ht_pos
    have hu_lt : u < ((n : ℝ) - 1) / 2 := by
      dsimp [u]
      have hm := mul_lt_mul_of_pos_left ht_lt_max hn_pos
      have hid : (n : ℝ) * (((n : ℝ) - 1) / (2 * (n : ℝ))) = ((n : ℝ) - 1) / 2 := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
      rwa [hid] at hm
    have ht_u : t = u / (n : ℝ) := by
      dsimp [u]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    have hz_u : z * ((n : ℝ) + u ^ 2) = (n : ℝ) := by
      have h1nt : 1 + (n : ℝ) * t ^ 2 = ((n : ℝ) + u ^ 2) / (n : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        rw [ht_u]; field_simp
      rw [h1nt] at hz_eq_t
      have hm_eq : z * (((n : ℝ) + u ^ 2) / (n : ℝ)) * (n : ℝ) = 1 * (n : ℝ) :=
        congrArg (· * (n : ℝ)) hz_eq_t
      have hsimp : z * (((n : ℝ) + u ^ 2) / (n : ℝ)) * (n : ℝ) = z * ((n : ℝ) + u ^ 2) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
      rwa [hsimp, one_mul] at hm_eq
    have hdot_u : 2 * dot * (n : ℝ) = z * (b * ((n : ℝ) + u ^ 2) - 2 * u) := by
      have hbn : b * (n : ℝ) = b * (z * ((n : ℝ) + u ^ 2)) := congrArg (b * ·) hz_u.symm
      change 2 * ((b - 2 * t * z) / 2) * (n : ℝ) = _
      calc 2 * ((b - 2 * t * z) / 2) * (n : ℝ)
          = b * (n : ℝ) - 2 * u * z := by dsimp [u]; ring
        _ = b * (z * ((n : ℝ) + u ^ 2)) - 2 * u * z := by rw [hbn]
        _ = z * (b * ((n : ℝ) + u ^ 2) - 2 * u) := by ring
    have h1z_u : (1 - z) * (n : ℝ) = z * u ^ 2 := by
      rw [h1z_eq_t]
      dsimp [u]; ring
    have hdot_le_A_u : b * ((n : ℝ) + u ^ 2) - 2 * u ≤ 2 * u ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdA (by norm_num : (0 : ℝ) ≤ 2)) hn_pos.le
      have hl : 2 * dot * (n : ℝ) ≤ 2 * ((1 - z) * (n : ℝ)) := by
        dsimp [dot]; linarith [hm]
      rw [hdot_u, h1z_u] at hl
      nlinarith [hl, hz0]
    by_cases hn2_eq : n = 2
    · exfalso
      have hb2 := hb_n2 hn2_eq
      subst hn2_eq
      rw [hb2] at hdot_le_A_u
      norm_num at hu_lt hdot_le_A_u
      nlinarith [hu_pos, hu_lt, hdot_le_A_u]
    · have hn3 : 3 ≤ n := by omega
      have hpoly_pos :
          0 < (1 + u ^ 2 / (n : ℝ)) *
                (4 * (n : ℝ) * u ^ 2 * (1 - (2 / (n : ℝ)) * u) -
                  (b * ((n : ℝ) + u ^ 2) - 2 * u) ^ 2) -
              (9 / 16 : ℝ) * (n : ℝ) * u ^ 2 := by
        by_cases hn10 : n ≤ 10
        · exact upper_cone_middle_branch_small_n hn3 hn10 (hb_small hn3 hn10)
            hu_pos hu_lt hdot_le_A_u
        · have hb_l := hb_large (by omega)
          rw [hb_l] at hdot_le_A_u ⊢
          exact upper_cone_middle_branch_large_n (by omega) hu_pos hu_lt hdot_le_A_u
      have h_ident :
          4 * (n : ℝ) * u ^ 2 *
            (((d2 - dot ^ 2 / (1 - z)) - (9 / 64 : ℝ) * z ^ 2) / z ^ 2) =
          (1 + u ^ 2 / (n : ℝ)) *
              (4 * (n : ℝ) * u ^ 2 * (1 - (2 / (n : ℝ)) * u) -
                (b * ((n : ℝ) + u ^ 2) - 2 * u) ^ 2) -
            (9 / 16 : ℝ) * (n : ℝ) * u ^ 2 := by
        have hd2_z : d2 = z * (1 - (2 / (n : ℝ)) * u) := by
          dsimp [d2]; rw [ht_u]; ring
        have hdot_z : dot = z * (b * ((n : ℝ) + u ^ 2) - 2 * u) / (2 * (n : ℝ)) := by
          rw [eq_div_iff (by positivity)]
          linarith [hdot_u]
        have h1z_z : 1 - z = z * u ^ 2 / (n : ℝ) := by
          rw [eq_div_iff hn_pos.ne']
          linarith [h1z_u]
        have hz_inv : 1 / z = 1 + u ^ 2 / (n : ℝ) := by
          rw [div_eq_iff hz0.ne']
          have h_zf : z * (1 + u ^ 2 / (n : ℝ)) = z * ((n : ℝ) + u ^ 2) / (n : ℝ) := by
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp
          rw [mul_comm, h_zf, hz_u, div_self hn_pos.ne']
        rw [hd2_z, hdot_z, h1z_z]
        have h_split :
            ((z * (1 - (2 / (n : ℝ)) * u) -
                (z * (b * ((n : ℝ) + u ^ 2) - 2 * u) / (2 * (n : ℝ))) ^ 2 /
                  (z * u ^ 2 / (n : ℝ))) -
              (9 / 64 : ℝ) * z ^ 2) / z ^ 2 =
            (1 / z) *
                ((1 - (2 / (n : ℝ)) * u) -
                  (b * ((n : ℝ) + u ^ 2) - 2 * u) ^ 2 / (4 * (n : ℝ) * u ^ 2)) -
              9 / 64 := by
          have hz_ne : z ≠ 0 := hz0.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          have hu_ne : u ≠ 0 := hu_pos.ne'
          field_simp
          ring
        rw [h_split, hz_inv]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hu_ne : u ≠ 0 := hu_pos.ne'
        field_simp
        ring
      rw [← h_ident] at hpoly_pos
      have hfac_pos : 0 < 4 * (n : ℝ) * u ^ 2 := by positivity
      have hdiv_pos : 0 < ((d2 - dot ^ 2 / (1 - z)) - (9 / 64 : ℝ) * z ^ 2) / z ^ 2 :=
        pos_of_mul_pos_right hpoly_pos hfac_pos.le
      have hsub_pos : 0 < (d2 - dot ^ 2 / (1 - z)) - (9 / 64 : ℝ) * z ^ 2 :=
        (div_pos_iff_of_pos_right (pow_pos hz0 2)).mp hdiv_pos
      dsimp [d2, dot] at hsub_pos
      linarith [hsub_pos]
  · -- Branch 3: 1 - z ≤ dot => d2 - 2*dot + (1 - z) = 1 - b ≥ 1/4 > (9/64)*z^2
    intro _
    have h_end_eq : (z - 2 * t * z) - 2 * ((b - 2 * t * z) / 2) + (1 - z) = 1 - b := by ring
    rw [h_end_eq]
    have hz2_lt1 : z ^ 2 < 1 := by nlinarith [hz0, hz_hi]
    linarith [hb_1_sub, hz2_lt1]

/-- Unit-scale full star-cone avoidance on the `4(n - 1)`-atom Two-Latitude code: at any outer-cap closure point `x`
(`‖x - c₁‖ = √(1 - z)` and `K_λ(x; T) ≥ 0` for all nonempty `T`), every point `(1 - s) • c₁ + s • x`
(`s ∈ [0, 1]`) has Euclidean distance strictly greater than `(3 / 8) * z` from every code site. -/
theorem unit_two_latitude_cone_dist_gt {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx_sph : ‖x - Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)‖ =
      Real.sqrt (1 - z))
    (hx_cell : ∀ T : Finset (Fin (n - 1) × Bool × Bool), T.Nonempty →
      ((T.card : ℝ) / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ)) ≤
        (T.card : ℝ)⁻¹ * ∑ idx ∈ T, ‖x - codeSite n z idx‖ ^ 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (idx : Fin (n - 1) × Bool × Bool) :
    let c₁ : EuclideanSpace ℝ (Fin n) :=
      Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ);
    (3 / 8 : ℝ) * z < ‖(1 - s) • c₁ + s • x - codeSite n z idx‖ := by
  intro c₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hz0 : 0 < z := lt_trans (by positivity) hz_lo
  obtain ⟨h_chord_idx, h_single, h_lat_bound⟩ :=
    unit_code_laguerre_chord_bounds hn hz_lo hz_hi hx_sph hx_cell idx
  obtain ⟨h_cone_quad, h_pc₁_sq, h_dot_eq⟩ :=
    unit_code_cone_quad_identity hn hz_lo hz_hi hx_sph idx h_chord_idx hs.1
  let t : ℝ := Real.sqrt ((1 - z) / ((n : ℝ) * z))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = (1 - z) / ((n : ℝ) * z) := Real.sq_sqrt (by positivity)
  have hz_eq_t : z * (1 + (n : ℝ) * t ^ 2) = 1 := by
    have hnz_ne : (n : ℝ) * z ≠ 0 := (mul_pos hn_pos hz0).ne'
    rw [ht_sq]; field_simp; ring
  have h1z_eq_t : 1 - z = (n : ℝ) * t ^ 2 * z := by linarith [hz_eq_t]
  have ht_lt_max : t < ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    have h_t_sq_lt : t ^ 2 < (((n : ℝ) - 1) / (2 * (n : ℝ))) ^ 2 := by
      rw [ht_sq, div_lt_iff₀ (by positivity)]
      have hden_pos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
      have hz_clear := (div_lt_iff₀ hden_pos).mp hz_lo
      have h_id : (((n : ℝ) - 1) / (2 * (n : ℝ))) ^ 2 * ((n : ℝ) * z) =
          z * ((n : ℝ) - 1) ^ 2 / (4 * (n : ℝ)) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp; ring
      rw [h_id, lt_div_iff₀ (by positivity)]
      nlinarith [hz_clear, hn2]
    have hmax_nn : 0 ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) :=
      div_nonneg (by linarith [hn2]) (by positivity)
    exact (sq_lt_sq₀ ht_pos.le hmax_nn).mp h_t_sq_lt
  suffices hsq_gt : ((3 / 8 : ℝ) * z) ^ 2 < ‖(1 - s) • c₁ + s • x - codeSite n z idx‖ ^ 2 by
    have hlhs_nn : 0 ≤ (3 / 8 : ℝ) * z := by positivity
    exact (sq_lt_sq₀ hlhs_nn (norm_nonneg _)).mp hsq_gt
  dsimp [c₁] at h_cone_quad h_pc₁_sq h_dot_eq ⊢
  rw [h_cone_quad]
  have h964 : ((3 / 8 : ℝ) * z) ^ 2 = (9 / 64 : ℝ) * z ^ 2 := by ring
  rw [h964]
  cases hbLat : idx.2.1
  · -- Lower latitude
    rw [hbLat] at h_pc₁_sq h_dot_eq h_lat_bound
    simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] at h_pc₁_sq h_dot_eq h_lat_bound
    generalize hb_def : (if n = 2 then (3 / 4 : ℝ) else 2 / (n : ℝ)) = b
    have hb_ge_actual : 1 - ‖x - codeSite n z idx‖ ^ 2 ≤ b := by
      rw [← hb_def]
      split_ifs with hn_eq2
      · subst hn_eq2
        have h14 := rpow_neg_two_div_ge_of_pow_le (M := 4 * ((2 : ℝ) - 1)) (p := 1) (q := 4)
          (n := 2) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rw [Nat.cast_ofNat] at h_single
        linarith [h_single, h14]
      · exact h_lat_bound
    have h1_sub_b : (1 / 4 : ℝ) ≤ 1 - b := by
      rw [← hb_def]
      split_ifs with hn_eq2
      · norm_num
      · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
        have h23 : 2 / (n : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn3
        linarith [h23]
    have hb_lt_z : b < z := by
      rw [← hb_def]
      split_ifs with hn_eq2
      · subst hn_eq2; norm_num at hz_lo; linarith [hz_lo]
      · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
        have h2n_lt : 2 / (n : ℝ) < 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 := by
          rw [div_lt_div_iff₀ hn_pos (by positivity)]
          nlinarith [hn3]
        exact lt_trans h2n_lt hz_lo
    have h_mono_dot :
        (z + 2 * t * z) - 2 * s * ((b + 2 * t * z) / 2) + s ^ 2 * (1 - z) ≤
          ‖codeSite n z idx -
              Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)‖ ^ 2 -
            2 * s * ⟪x - Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ),
              codeSite n z idx -
                Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)⟫ +
            s ^ 2 * (1 - z) := by
      rw [h_pc₁_sq]
      dsimp [t] at h_dot_eq ⊢
      have h_lin :
          2 * ⟪x - Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ),
            codeSite n z idx -
              Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)⟫ ≤
            b + 2 * Real.sqrt ((1 - z) / ((n : ℝ) * z)) * z := by
        linarith [h_dot_eq, hb_ge_actual]
      have h_mul_s := mul_le_mul_of_nonneg_left h_lin hs.1
      linarith [h_mul_s]
    exact lt_of_lt_of_le
      (unit_cone_lower_lat_scalar hz0 hz_hi ht_pos hs h1_sub_b hb_lt_z) h_mono_dot
  · -- Upper latitude
    rw [hbLat] at h_pc₁_sq h_dot_eq h_lat_bound
    simp only [↓reduceIte] at h_pc₁_sq h_dot_eq h_lat_bound
    generalize hb_def :
      (if n = 2 then (3 / 4 : ℝ)
      else if n = 3 then 3 / 4
      else if n = 4 then 18 / 25
      else if n = 5 then 17 / 25
      else if n = 6 then 16 / 25
      else if n = 7 then 3 / 5
      else if n = 8 then 57 / 100
      else if n = 9 then 11 / 20
      else 24 / (5 * (n : ℝ))) = b
    have hb_ge_actual : 1 - ‖x - codeSite n z idx‖ ^ 2 ≤ b := by
      rw [← hb_def]
      by_cases hn9 : n ≤ 9
      · interval_cases n
        · simp only [↓reduceIte]
          have h14 := rpow_neg_two_div_ge_of_pow_le (M := 4 * ((2 : ℝ) - 1)) (p := 1) (q := 4)
            (n := 2) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [Nat.cast_ofNat] at h_single; linarith [h_single, h14]
        · simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
          have h14 := rpow_neg_two_div_ge_of_pow_le (M := 4 * ((3 : ℝ) - 1)) (p := 1) (q := 4)
            (n := 3) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [Nat.cast_ofNat] at h_single; linarith [h_single, h14]
        · simp only [show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
          have h14 := rpow_neg_two_div_ge_of_pow_le (M := 4 * ((4 : ℝ) - 1)) (p := 7) (q := 25)
            (n := 4) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [Nat.cast_ofNat] at h_single; linarith [h_single, h14]
        · simp only [show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega,
            show (5 : ℕ) ≠ 4 by omega, ↓reduceIte]
          have h14 := rpow_neg_two_div_ge_of_pow_le (M := 4 * ((5 : ℝ) - 1)) (p := 8) (q := 25)
            (n := 5) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [Nat.cast_ofNat] at h_single; linarith [h_single, h14]
        · simp only [show (6 : ℕ) ≠ 2 by omega, show (6 : ℕ) ≠ 3 by omega,
            show (6 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 5 by omega, ↓reduceIte]
          have h14 := rpow_neg_two_div_ge_of_pow_le (M := 4 * ((6 : ℝ) - 1)) (p := 9) (q := 25)
            (n := 6) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [Nat.cast_ofNat] at h_single; linarith [h_single, h14]
        · simp only [show (7 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 3 by omega,
            show (7 : ℕ) ≠ 4 by omega, show (7 : ℕ) ≠ 5 by omega,
            show (7 : ℕ) ≠ 6 by omega, ↓reduceIte]
          have h14 := rpow_neg_two_div_ge_of_pow_le (M := 4 * ((7 : ℝ) - 1)) (p := 2) (q := 5)
            (n := 7) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [Nat.cast_ofNat] at h_single; linarith [h_single, h14]
        · simp only [show (8 : ℕ) ≠ 2 by omega, show (8 : ℕ) ≠ 3 by omega,
            show (8 : ℕ) ≠ 4 by omega, show (8 : ℕ) ≠ 5 by omega,
            show (8 : ℕ) ≠ 6 by omega, show (8 : ℕ) ≠ 7 by omega, ↓reduceIte]
          have h14 := rpow_neg_two_div_ge_of_pow_le (M := 4 * ((8 : ℝ) - 1)) (p := 43) (q := 100)
            (n := 8) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [Nat.cast_ofNat] at h_single; linarith [h_single, h14]
        · simp only [show (9 : ℕ) ≠ 2 by omega, show (9 : ℕ) ≠ 3 by omega,
            show (9 : ℕ) ≠ 4 by omega, show (9 : ℕ) ≠ 5 by omega,
            show (9 : ℕ) ≠ 6 by omega, show (9 : ℕ) ≠ 7 by omega,
            show (9 : ℕ) ≠ 8 by omega, ↓reduceIte]
          have h14 := rpow_neg_two_div_ge_of_pow_le (M := 4 * ((9 : ℝ) - 1)) (p := 9) (q := 20)
            (n := 9) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [Nat.cast_ofNat] at h_single; linarith [h_single, h14]
      · simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
          show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
          show n ≠ 8 by omega, show n ≠ 9 by omega, ↓reduceIte]
        have hlog2 : 2 * Real.log 2 < 7 / 5 := by linarith [Real.log_two_lt_d9]
        have h2_rpow : 1 - 7 / (5 * (n : ℝ)) ≤ (2 : ℝ) ^ (-2 / (n : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hexp_ge := Real.add_one_le_exp (Real.log 2 * (-2 / (n : ℝ)))
          have harg_ge : 1 - 7 / (5 * (n : ℝ)) ≤ Real.log 2 * (-2 / (n : ℝ)) + 1 := by
            have hdiv : (2 * Real.log 2) / (n : ℝ) < (7 / 5) / (n : ℝ) :=
              div_lt_div_of_pos_right hlog2 hn_pos
            have h1 : Real.log 2 * (-2 / (n : ℝ)) = -((2 * Real.log 2) / (n : ℝ)) := by ring
            have h2 : (7 / 5) / (n : ℝ) = 7 / (5 * (n : ℝ)) := by ring
            linarith [hdiv, h1, h2]
          exact le_trans harg_ge hexp_ge
        have h_comb : 2 / (n : ℝ) + 2 * (7 / (5 * (n : ℝ))) = 24 / (5 * (n : ℝ)) := by ring
        linarith [h_lat_bound, h2_rpow, h_comb]
    have h1_sub_b : (1 / 4 : ℝ) ≤ 1 - b := by
      rw [← hb_def]
      by_cases hn9 : n ≤ 9
      · interval_cases n <;> norm_num
      · have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10 ≤ n)
        simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
          show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
          show n ≠ 8 by omega, show n ≠ 9 by omega, ↓reduceIte]
        have h24 : 24 / (5 * (n : ℝ)) ≤ 24 / 50 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hn10])
        linarith [h24]
    have hb_n2 : n = 2 → b = 3 / 4 := by
      intro h2; rw [← hb_def]; subst h2; norm_num
    have hb_small : 3 ≤ n → n ≤ 10 → b = upperConeSmallBound n := by
      intro h3 h10
      rw [← hb_def]
      interval_cases n <;> norm_num [upperConeSmallBound]
    have hb_large : 11 ≤ n → b = 24 / (5 * (n : ℝ)) := by
      intro h11; rw [← hb_def]
      simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
        show n ≠ 8 by omega, show n ≠ 9 by omega, ↓reduceIte]
    have h_mono_dot :
        (z - 2 * t * z) - 2 * s * ((b - 2 * t * z) / 2) + s ^ 2 * (1 - z) ≤
          ‖codeSite n z idx -
              Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)‖ ^ 2 -
            2 * s * ⟪x - Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ),
              codeSite n z idx -
                Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)⟫ +
            s ^ 2 * (1 - z) := by
      rw [h_pc₁_sq]
      dsimp [t] at h_dot_eq ⊢
      have h_lin :
          2 * ⟪x - Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ),
            codeSite n z idx -
              Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)⟫ ≤
            b - 2 * Real.sqrt ((1 - z) / ((n : ℝ) * z)) * z := by
        linarith [h_dot_eq, hb_ge_actual]
      have h_mul_s := mul_le_mul_of_nonneg_left h_lin hs.1
      linarith [h_mul_s]
    exact lt_of_lt_of_le
      (unit_cone_upper_lat_scalar hn hz0 hz_hi ht_pos hz_eq_t h1z_eq_t ht_lt_max hs
        h1_sub_b hb_n2 hb_small hb_large)
      h_mono_dot

private theorem continuous_finset_sum_real {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i u hnot ih =>
    have h_eq : (fun a => ∑ j ∈ insert i u, f j a) =
        fun a => f i a + ∑ j ∈ u, f j a :=
      funext fun a => Finset.sum_insert hnot
    rw [h_eq]
    exact (hf i (Finset.mem_insert_self i u)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Full multi-scale star-cone avoidance:
across all `L` scales `ρ_{j+1} ≥ 4 ρ_j > 0` and centers `‖x_j - x_{j'}‖ ≥ 8 max(ρ_j, ρ_{j'})`,
for every shell `k: Fin L`, every exposed outer-cap subset `F_k` lying on the moment sphere
`‖pt - c_k‖ = √(1 - z) ρ_k` inside the Laguerre cell `{pt | ∀ T ≠ ∅, 0 ≤ K_λ(pt; T)}`, every
`x_pt ∈ closure F_k`, every `s ∈ [0, 1]`, and every atom `q` in the full multi-scale code,
`‖(1 - s) • c_k + s • x_pt - multiCodeSite n z x ρ q‖ > (3 / 8) * z * ρ_k > 0`; consequently,
the star-cone `K_k` over `closure F_k` is completely disjoint from `supp μ`. -/
theorem multiscale_full_star_cone_avoidance {n L : ℕ} (hn : 2 ≤ n) {z c₀ : ℝ}
    (hz_lo : 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 < z) (hz_hi : z < 1) (hc₀ : 0 < c₀)
    {x : Fin L → EuclideanSpace ℝ (Fin n)} {ρ : Fin L → ℝ}
    (hρ_pos : ∀ j : Fin L, 0 < ρ j)
    (hx_sep : ∀ j₁ j₂ : Fin L, j₁ ≠ j₂ → 8 * max (ρ j₁) (ρ j₂) ≤ ‖x j₁ - x j₂‖)
    (k : Fin L) (F_k : Set (EuclideanSpace ℝ (Fin n)))
    (hF_k : F_k ⊆ {pt |
      ‖pt - (x k + (Real.sqrt (1 - z) * ρ k) •
          EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ))‖ = Real.sqrt (1 - z) * ρ k ∧
      ∀ T : Finset (Fin L × (Fin (n - 1) × Bool × Bool)),
        T.Nonempty → 0 ≤ multiShellLaguerre n z c₀ x ρ pt T}) :
    let c_k : EuclideanSpace ℝ (Fin n) :=
      x k + (Real.sqrt (1 - z) * ρ k) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ);
    0 < (3 / 8 : ℝ) * z * ρ k ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x_pt ∈ closure F_k,
        ∀ q : Fin L × (Fin (n - 1) × Bool × Bool),
          (3 / 8 : ℝ) * z * ρ k <
            ‖(1 - s) • c_k + s • x_pt - multiCodeSite n z x ρ q‖) ∧
      ((⋃ s ∈ Set.Icc (0 : ℝ) 1, (fun pt => (1 - s) • c_k + s • pt) '' closure F_k) ∩
        Set.range (multiCodeSite n z x ρ) = ∅) := by
  intro c_k
  have hz0 : 0 < z := lt_trans (by positivity) hz_lo
  have h1z_pos : 0 < 1 - z := by linarith [hz_hi]
  have h38_pos : 0 < (3 / 8 : ℝ) * z * ρ k := by
    have hρk := hρ_pos k
    positivity
  have h_closed : IsClosed {pt : EuclideanSpace ℝ (Fin n) |
      ‖pt - c_k‖ = Real.sqrt (1 - z) * ρ k ∧
      ∀ T : Finset (Fin L × (Fin (n - 1) × Bool × Bool)),
        T.Nonempty → 0 ≤ multiShellLaguerre n z c₀ x ρ pt T} := by
    have hc1 : IsClosed {pt : EuclideanSpace ℝ (Fin n) | ‖pt - c_k‖ = Real.sqrt (1 - z) * ρ k} :=
      isClosed_eq ((continuous_id.sub continuous_const).norm) continuous_const
    have hc2 : IsClosed {pt : EuclideanSpace ℝ (Fin n) |
        ∀ T : Finset (Fin L × (Fin (n - 1) × Bool × Bool)),
          T.Nonempty → 0 ≤ multiShellLaguerre n z c₀ x ρ pt T} := by
      have h_eq_iInter : {pt : EuclideanSpace ℝ (Fin n) |
          ∀ T : Finset (Fin L × (Fin (n - 1) × Bool × Bool)),
            T.Nonempty → 0 ≤ multiShellLaguerre n z c₀ x ρ pt T} =
          ⋂ (T : Finset (Fin L × (Fin (n - 1) × Bool × Bool))) (_ : T.Nonempty),
            {pt | 0 ≤ multiShellLaguerre n z c₀ x ρ pt T} := by
        ext pt; simp
      rw [h_eq_iInter]
      refine isClosed_iInter fun T => isClosed_iInter fun _ => ?_
      refine isClosed_le continuous_const ?_
      change Continuous fun pt =>
        (∑ q ∈ T, multiCodeAtomWeight n c₀ ρ q)⁻¹ *
          (∑ q ∈ T, multiCodeAtomWeight n c₀ ρ q * ‖pt - multiCodeSite n z x ρ q‖ ^ 2) -
          ((∑ q ∈ T, multiCodeAtomWeight n c₀ ρ q) / c₀) ^ (2 / (n : ℝ))
      refine Continuous.sub (continuous_const.mul ?_) continuous_const
      refine continuous_finset_sum_real T _ fun q _ => ?_
      exact continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2)
    exact hc1.inter hc2
  have h_closure_sub := closure_minimal hF_k h_closed
  have h_main : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x_pt ∈ closure F_k,
      ∀ q : Fin L × (Fin (n - 1) × Bool × Bool),
        (3 / 8 : ℝ) * z * ρ k < ‖(1 - s) • c_k + s • x_pt - multiCodeSite n z x ρ q‖ := by
    intro s hs x_pt hx_cl q
    obtain ⟨hx_sph_k, hx_cell_k⟩ := h_closure_sub hx_cl
    by_cases hqk : q.1 = k
    · rcases q with ⟨j, idx⟩
      dsimp at hqk
      subst j
      let c₁ : EuclideanSpace ℝ (Fin n) :=
        Real.sqrt (1 - z) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)
      let x' : EuclideanSpace ℝ (Fin n) := (ρ k)⁻¹ • (x_pt - x k)
      have hρk_pos : 0 < ρ k := hρ_pos k
      have hx'_sph : ‖x' - c₁‖ = Real.sqrt (1 - z) := by
        have hdiff : x' - c₁ = (ρ k)⁻¹ • (x_pt - c_k) := by
          have hc1_eq : c₁ = (ρ k)⁻¹ • ((Real.sqrt (1 - z) * ρ k) •
              EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)) := by
            dsimp [c₁]
            rw [smul_smul]
            congr 1
            have hρk_ne : ρ k ≠ 0 := hρk_pos.ne'
            field_simp
          dsimp [x', c_k]
          rw [hc1_eq, ← smul_sub]
          congr 1
          abel
        rw [hdiff, norm_smul, hx_sph_k, Real.norm_of_nonneg (inv_nonneg.mpr hρk_pos.le)]
        have hρk_ne : ρ k ≠ 0 := hρk_pos.ne'
        field_simp
      have hx'_cell : ∀ T : Finset (Fin (n - 1) × Bool × Bool), T.Nonempty →
          ((T.card : ℝ) / (4 * ((n : ℝ) - 1))) ^ (2 / (n : ℝ)) ≤
            (T.card : ℝ)⁻¹ * ∑ i ∈ T, ‖x' - codeSite n z i‖ ^ 2 := by
        intro T hT_ne
        let emb : (Fin (n - 1) × Bool × Bool) ↪ (Fin L × (Fin (n - 1) × Bool × Bool)) :=
          ⟨fun i => (k, i), fun _ _ h => (Prod.mk.inj h).2⟩
        let Tk := T.map emb
        have hTk_ne : Tk.Nonempty := hT_ne.map
        have hlag_nn := hx_cell_k Tk hTk_ne
        dsimp [multiShellLaguerre] at hlag_nn
        let M : ℝ := 4 * ((n : ℝ) - 1)
        have hM_pos : 0 < M := by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          dsimp [M]; linarith [hn2]
        let w₀ : ℝ := c₀ * (ρ k) ^ n / M
        have hw₀_pos : 0 < w₀ := div_pos (mul_pos hc₀ (pow_pos hρk_pos n)) hM_pos
        have hw_const : ∀ q' ∈ Tk, multiCodeAtomWeight n c₀ ρ q' = w₀ := by
          intro q' hq'
          rcases Finset.mem_map.mp hq' with ⟨i, _, rfl⟩
          rfl
        have hmTk : (∑ q' ∈ Tk, multiCodeAtomWeight n c₀ ρ q') = (T.card : ℝ) * w₀ := by
          rw [Finset.sum_congr rfl hw_const, Finset.sum_const, Finset.card_map, nsmul_eq_mul]
        have hsum_Tk :
            (∑ q' ∈ Tk, multiCodeAtomWeight n c₀ ρ q' * ‖x_pt - multiCodeSite n z x ρ q'‖ ^ 2) =
              w₀ * (ρ k) ^ 2 * ∑ i ∈ T, ‖x' - codeSite n z i‖ ^ 2 := by
          dsimp [Tk]
          rw [Finset.sum_map]
          have h_each : ∀ i ∈ T,
              multiCodeAtomWeight n c₀ ρ (emb i) * ‖x_pt - multiCodeSite n z x ρ (emb i)‖ ^ 2 =
                w₀ * (ρ k) ^ 2 * ‖x' - codeSite n z i‖ ^ 2 := by
            intro i _
            have h_w : multiCodeAtomWeight n c₀ ρ (emb i) = w₀ := rfl
            have h_v : x_pt - multiCodeSite n z x ρ (emb i) = ρ k • (x' - codeSite n z i) := by
              dsimp [x', multiCodeSite, emb]
              rw [smul_sub, smul_inv_smul₀ hρk_pos.ne']
              abel
            rw [h_w, h_v, norm_smul, Real.norm_of_nonneg hρk_pos.le]
            ring
          rw [Finset.sum_congr rfl h_each, ← Finset.mul_sum]
        have hT_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hT_ne
        have hrpow_Tk : (((T.card : ℝ) * w₀) / c₀) ^ (2 / (n : ℝ)) =
            (ρ k) ^ 2 * ((T.card : ℝ) / M) ^ (2 / (n : ℝ)) := by
          have h_in : ((T.card : ℝ) * w₀) / c₀ = (ρ k) ^ n * ((T.card : ℝ) / M) := by
            have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
            dsimp [w₀]; field_simp
          rw [h_in, Real.mul_rpow (pow_nonneg hρk_pos.le n) (div_pos hT_pos hM_pos).le,
            ← Real.rpow_natCast (ρ k) n, ← Real.rpow_mul hρk_pos.le]
          have hexp : (n : ℝ) * (2 / (n : ℝ)) = (2 : ℕ) := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp; norm_cast
          rw [hexp, Real.rpow_natCast]
        rw [hmTk, hsum_Tk, hrpow_Tk] at hlag_nn
        have h_cancel :
            ((T.card : ℝ) * w₀)⁻¹ * (w₀ * (ρ k) ^ 2 * ∑ i ∈ T, ‖x' - codeSite n z i‖ ^ 2) =
              (ρ k) ^ 2 * ((T.card : ℝ)⁻¹ * ∑ i ∈ T, ‖x' - codeSite n z i‖ ^ 2) := by
          have hw₀_ne : w₀ ≠ 0 := hw₀_pos.ne'
          field_simp
        rw [h_cancel] at hlag_nn
        have hrk2_pos : 0 < (ρ k) ^ 2 := pow_pos hρk_pos 2
        dsimp [M] at hlag_nn
        nlinarith [hlag_nn, hrk2_pos]
      have h_unit := unit_two_latitude_cone_dist_gt hn hz_lo hz_hi hx'_sph hx'_cell hs idx
      have h_rescale :
          (1 - s) • c_k + s • x_pt - multiCodeSite n z x ρ (k, idx) =
            ρ k • ((1 - s) • c₁ + s • x' - codeSite n z idx) := by
        let v_k : EuclideanSpace ℝ (Fin n) :=
          (Real.sqrt (1 - z) * ρ k) • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)
        have hx'_eq : ρ k • (s • x') = s • x_pt - s • x k := by
          dsimp [x']
          rw [smul_comm, smul_inv_smul₀ hρk_pos.ne', smul_sub]
        have hc1_eq : ρ k • ((1 - s) • c₁) = (1 - s) • v_k := by
          dsimp [c₁, v_k]
          rw [smul_smul, smul_smul, smul_smul]
          congr 1
          ring
        have h1s_xk : (1 - s) • x k = x k - s • x k := by
          rw [sub_smul, one_smul]
        change (1 - s) • (x k + v_k) + s • x_pt - (x k + ρ k • codeSite n z idx) =
          ρ k • ((1 - s) • c₁ + s • x' - codeSite n z idx)
        rw [smul_add (1 - s) (x k) v_k, h1s_xk, smul_sub (ρ k), smul_add (ρ k), hc1_eq, hx'_eq]
        abel
      rw [h_rescale, norm_smul, Real.norm_of_nonneg hρk_pos.le, mul_comm (ρ k)]
      exact mul_lt_mul_of_pos_right h_unit hρk_pos
    · have hsep := hx_sep k q.1 (Ne.symm hqk)
      have hs1_lt1 : Real.sqrt (1 - z) < 1 := by
        calc Real.sqrt (1 - z) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1z_pos.le (by linarith [hz0])
          _ = 1 := Real.sqrt_one
      have hρk_pos : 0 < ρ k := hρ_pos k
      let y_cone := (1 - s) • c_k + s • x_pt
      have hy_ck : ‖y_cone - c_k‖ ≤ Real.sqrt (1 - z) * ρ k := by
        have hdiff : y_cone - c_k = s • (x_pt - c_k) := by
          dsimp [y_cone]
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [hdiff, norm_smul, hx_sph_k, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) hρk_pos.le) hs.2
      have hck_xk : ‖c_k - x k‖ = Real.sqrt (1 - z) * ρ k := by
        dsimp [c_k]
        rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hρk_pos.le)]
        have hen_norm :
            ‖(EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
          have hsq :
              ‖(EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) :
                EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, inner_single_single]; simp
          nlinarith [hsq, norm_nonneg (EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) :
            EuclideanSpace ℝ (Fin n))]
        rw [hen_norm, mul_one]
      have hy_xk : ‖y_cone - x k‖ < 2 * ρ k := by
        have hdecomp : y_cone - x k = (y_cone - c_k) + (c_k - x k) := by abel
        calc ‖y_cone - x k‖ = ‖(y_cone - c_k) + (c_k - x k)‖ := by rw [hdecomp]
          _ ≤ ‖y_cone - c_k‖ + ‖c_k - x k‖ := norm_add_le _ _
          _ ≤ 2 * (Real.sqrt (1 - z) * ρ k) := by linarith [hy_ck, hck_xk]
          _ < 2 * (1 * ρ k) := by nlinarith [hs1_lt1, hρk_pos]
          _ = 2 * ρ k := by ring
      have hq_norm : ‖ρ q.1 • codeSite n z q.2‖ = ρ q.1 := by
        rw [norm_smul, norm_codeSite_eq_one hn hz_lo hz_hi q.2, mul_one,
          Real.norm_of_nonneg (hρ_pos q.1).le]
      have htri : ‖x k - x q.1‖ ≤ ‖y_cone - multiCodeSite n z x ρ q‖ + ‖y_cone - x k‖ + ρ q.1 := by
        have hdecomp : x k - x q.1 =
            (x k - y_cone) + (y_cone - multiCodeSite n z x ρ q) + ρ q.1 • codeSite n z q.2 := by
          dsimp [multiCodeSite]; abel
        calc ‖x k - x q.1‖
            = ‖(x k - y_cone) + (y_cone - multiCodeSite n z x ρ q) + ρ q.1 • codeSite n z q.2‖ := by
              rw [← hdecomp]
          _ ≤ ‖(x k - y_cone) + (y_cone - multiCodeSite n z x ρ q)‖ + ‖ρ q.1 • codeSite n z q.2‖ :=
            norm_add_le _ _
          _ ≤ ‖x k - y_cone‖ + ‖y_cone - multiCodeSite n z x ρ q‖ + ‖ρ q.1 • codeSite n z q.2‖ := by
            linarith [norm_add_le (x k - y_cone) (y_cone - multiCodeSite n z x ρ q)]
          _ = ‖y_cone - multiCodeSite n z x ρ q‖ + ‖y_cone - x k‖ + ρ q.1 := by
            rw [norm_sub_rev (x k) y_cone, hq_norm]; ring
      have hm1 : ρ k ≤ max (ρ k) (ρ q.1) := le_max_left _ _
      have hm2 : ρ q.1 ≤ max (ρ k) (ρ q.1) := le_max_right _ _
      have h5 : 5 * ρ k < ‖y_cone - multiCodeSite n z x ρ q‖ := by
        linarith [hsep, htri, hy_xk, hm1, hm2]
      have h38_lt_5 : (3 / 8 : ℝ) * z * ρ k < 5 * ρ k := by nlinarith [hz_hi, hρk_pos]
      exact lt_trans h38_lt_5 h5
  refine ⟨h38_pos, h_main, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hy_cone h_range
  rcases h_range with ⟨q, hq_eq⟩
  rw [Set.mem_iUnion₂] at hy_cone
  rcases hy_cone with ⟨s, hs, x_pt, hx_cl, rfl⟩
  dsimp only at hq_eq
  have hgt := h_main s hs x_pt hx_cl q
  rw [hq_eq, sub_self, norm_zero] at hgt
  linarith [h38_pos, hgt]

end EuclideanMaximal
