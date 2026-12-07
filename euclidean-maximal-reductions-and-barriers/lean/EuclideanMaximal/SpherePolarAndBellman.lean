/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Polar Sphere Estimates, Spherical-Cap Factorization, and Bellman Cascades

This file formalizes three spherical and product-space maximal-operator results:

1. **Dimension-Free Ambient Euclidean-Ball Weak-`(1,1)` Bound `< 5.35 < 6` for Spherical Surface
   Measure:**
   * Exact Euclid-remainder polynomial identities for spherical-cap slice integration.
   * Strict Gamma log-convexity / Cauchy–Schwarz ratio inequality
     `omega_n (n - 1) / (n * omega_n n) < 1 / √(2 * π * (n - 1))`.
   * Inner-collar logarithmic bound `((n - 3) / 2) * log (1 + 2 / (n - 3)) < 1` (`n ≥ 4`).
   * Exact `n = 3` Archimedes hat-box bound `< 211 / 100` and four-regime `n ≥ 4` bound `< 535 / 100`,
     yielding the plain Mathlib4 theorem `sphere_surface_ambient_weak_bound` (`n ≥ 3`).

2. **Polar `L log L(S^{n-1})` Factorization via the Centered Spherical-Cap Maximal Operator:**
   * Pointwise polar factorization bounding the ambient Euclidean-ball maximal operator of
     `f dσ` by the product of the ambient sphere maximal function and the intrinsic
     centered spherical-cap maximal operator on `S^{n-1}` (`sphericalCapMaximal`).
   * Unconditional `L^{1,∞}(ℝⁿ)` polar factorization proved via polar coordinates
     (`homeomorphUnitSphereProd` / `Measure.toSphere`) and `sphere_surface_ambient_weak_bound`.

3. **Unconditional `O(1)` Bellman Product-Cascade Bound:**
   * General `B`-fold Bellman induction on `Measure.pi` over arbitrary probability spaces.
   * Jacobi-theta constant bounds and `k = 1` torus Bellman cascade instantiations.

### Bibliographic Credits
* **E. M. Stein (1969):** *"Note on the class `L log L`"*, *Studia Mathematica* **32** (1969),
  305–310 (`doi:10.4064/sm-32-3-305-310`).
* **E. M. Stein and J.-O. Strömberg (1983):** *"Behavior of maximal functions in `ℝⁿ` for large
  `n`"*, *Arkiv för Matematik* **21** (1983), no. 2, 259–269 (`doi:10.1007/BF02384314`).
-/
import EuclideanMaximal.Defs
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

open Set MeasureTheory Metric Real Filter
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace EuclideanMaximal

/-! ## 1. Euclid-Remainder Identities, Gamma Ratio, & Radial Calculus Estimates (`§4.1`) -/

/-- Exact Euclid-remainder identity `(4.3a)`: for `h₀ = (ρ² + 1 - r²) / (2ρ)`,
`1 - h₀² = (r² / ρ²) * (1 - (ρ² - r² - 1)² / (4r²))`. -/
theorem euclid_remainder_id1 {ρ r : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) :
    let h₀ := (ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)
    1 - h₀ ^ 2 = (r ^ 2 / ρ ^ 2) * (1 - (ρ ^ 2 - r ^ 2 - 1) ^ 2 / (4 * r ^ 2)) := by
  intro h₀
  dsimp only [h₀]
  field_simp [hρ, hr]
  ring

/-- Exact Euclid-remainder identity `(4.3b)`: for `h₀ = (ρ² + 1 - r²) / (2ρ)`,
`r² / ρ² = (1 - h₀²) + (h₀ - 1 / ρ)²`. -/
theorem euclid_remainder_id2 {ρ : ℝ} (hρ : ρ ≠ 0) (r : ℝ) :
    let h₀ := (ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)
    r ^ 2 / ρ ^ 2 = (1 - h₀ ^ 2) + (h₀ - 1 / ρ) ^ 2 := by
  intro h₀
  dsimp only [h₀]
  field_simp [hρ]
  ring

/-- Exact Euclid-remainder identity `(4.3c)`: for `h₀ = (ρ² + 1 - r²) / (2ρ)` and `δ = |ρ - 1|`,
`1 - h₀² = ((r² - δ²) * (4ρ - (r² - δ²))) / (4ρ²)`. -/
theorem euclid_remainder_id3 {ρ : ℝ} (hρ : ρ ≠ 0) (r : ℝ) :
    let h₀ := (ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)
    let δ := |ρ - 1|
    1 - h₀ ^ 2 = ((r ^ 2 - δ ^ 2) * (4 * ρ - (r ^ 2 - δ ^ 2))) / (4 * ρ ^ 2) := by
  intro h₀ δ
  have hδ : δ ^ 2 = (ρ - 1) ^ 2 := sq_abs (ρ - 1)
  dsimp only [h₀]
  rw [hδ]
  field_simp [hρ]
  ring

/-- Strict Euclid-remainder upper bound `(4.3c)`: whenever `0 < ρ` and `|ρ - 1| < r`,
`1 - h₀² < (r² - |ρ - 1|²) / ρ`. -/
theorem euclid_remainder_lt {ρ r : ℝ} (hρ : 0 < ρ) (hr : |ρ - 1| < r) :
    let h₀ := (ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)
    1 - h₀ ^ 2 < (r ^ 2 - |ρ - 1| ^ 2) / ρ := by
  intro h₀
  have h1 : 1 - h₀ ^ 2 =
      ((r ^ 2 - |ρ - 1| ^ 2) * (4 * ρ - (r ^ 2 - |ρ - 1| ^ 2))) / (4 * ρ ^ 2) :=
    euclid_remainder_id3 hρ.ne' r
  rw [h1]
  have hdiff : 0 < r ^ 2 - |ρ - 1| ^ 2 := by
    have hr0 : 0 ≤ |ρ - 1| := abs_nonneg _
    nlinarith [sq_lt_sq' (by linarith) hr]
  rw [div_lt_div_iff₀ (by positivity) hρ]
  nlinarith [sq_pos_of_pos hdiff]

/-- Strict Gamma log-convexity / Cauchy–Schwarz inequality (`§4.1`, p. 14):
for every `n ≥ 2`, `(Γ(n / 2))² < (2 / (n - 1)) * (Γ((n + 1) / 2))²`. -/
theorem gamma_half_sq_lt {n : ℕ} (hn : 2 ≤ n) :
    (Real.Gamma ((n : ℝ) / 2)) ^ 2 <
      (2 / ((n : ℝ) - 1)) * (Real.Gamma (((n : ℝ) + 1) / 2)) ^ 2 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let s : ℝ := ((n : ℝ) + 1) / 2
  let t : ℝ := ((n : ℝ) + 3) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hGt : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht
  have hlog := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * t = (n : ℝ) / 2 + 1 := by
    dsimp [s, t]; ring
  have ht_eq : t = s + 1 := by dsimp [s, t]; ring
  rw [hmid, Real.Gamma_add_one (by positivity), ht_eq, Real.Gamma_add_one hs.ne'] at hlog
  have hsq : ((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2)) ^ 2 ≤
      (Real.Gamma s ^ (1 / 2 : ℝ) * (s * Real.Gamma s) ^ (1 / 2 : ℝ)) ^ 2 := by
    have hGn : 0 ≤ (n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2) :=
      mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
    nlinarith
  have hrhs : (Real.Gamma s ^ (1 / 2 : ℝ) * (s * Real.Gamma s) ^ (1 / 2 : ℝ)) ^ 2 =
      s * (Real.Gamma s) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (Real.Gamma s ^ (1 / 2 : ℝ)),
      ← Real.rpow_natCast ((s * Real.Gamma s) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hGs.le, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  rw [hrhs] at hsq
  have hsq' : (n : ℝ) ^ 2 * (Real.Gamma ((n : ℝ) / 2)) ^ 2 ≤
      2 * ((n : ℝ) + 1) * (Real.Gamma s) ^ 2 := by
    dsimp [s] at hsq ⊢
    linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hn1_pos]
  have hGs_sq_pos : 0 < (Real.Gamma s) ^ 2 := sq_pos_of_pos hGs
  have hstep : ((n : ℝ) - 1) * ((n : ℝ) ^ 2 * (Real.Gamma ((n : ℝ) / 2)) ^ 2) ≤
      ((n : ℝ) - 1) * (2 * ((n : ℝ) + 1) * (Real.Gamma s) ^ 2) :=
    mul_le_mul_of_nonneg_left hsq' hn1_pos.le
  have hstrict : ((n : ℝ) - 1) * (2 * ((n : ℝ) + 1) * (Real.Gamma s) ^ 2) <
      (n : ℝ) ^ 2 * (2 * (Real.Gamma s) ^ 2) := by
    nlinarith
  have hcomb : (n : ℝ) ^ 2 * ((Real.Gamma ((n : ℝ) / 2)) ^ 2 * ((n : ℝ) - 1)) <
      (n : ℝ) ^ 2 * (2 * (Real.Gamma s) ^ 2) := by
    linarith
  exact lt_of_mul_lt_mul_left hcomb (by positivity)

/-- Exact ratio bound `omega_n (n - 1) / (n * omega_n n) < 1 / √(2 * π * (n - 1))`. -/
theorem omega_n_pred_div_lt {n : ℕ} (hn : 2 ≤ n) :
    omega_n (n - 1) / ((n : ℝ) * omega_n n) <
      1 / Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hGn : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGs : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hratio : omega_n (n - 1) / ((n : ℝ) * omega_n n) =
      Real.Gamma ((n : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
    unfold omega_n
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
    have harg1 : ((n : ℝ) - 1) / 2 + 1 = ((n : ℝ) + 1) / 2 := by ring
    have hpow : Real.sqrt Real.pi ^ n = Real.sqrt Real.pi ^ (n - 1) * Real.sqrt Real.pi := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [hn_sub, harg1, Real.Gamma_add_one (by positivity), hpow]
    have hpow_ne : Real.sqrt Real.pi ^ (n - 1) ≠ 0 := pow_ne_zero _ hsqrt_pi.ne'
    field_simp [hn_pos.ne', hGn.ne', hGs.ne', hsqrt_pi.ne', hpow_ne]
  rw [hratio]
  have hGsq := gamma_half_sq_lt hn
  have hGsq' : (Real.Gamma ((n : ℝ) / 2)) ^ 2 * ((n : ℝ) - 1) <
      2 * (Real.Gamma (((n : ℝ) + 1) / 2)) ^ 2 := by
    rwa [div_mul_eq_mul_div, lt_div_iff₀ hn1_pos] at hGsq
  have hsq_lt : (Real.Gamma ((n : ℝ) / 2) /
      (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) ^ 2 <
      1 / (2 * Real.pi * ((n : ℝ) - 1)) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hpi.le]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hrhs_eq : 1 / Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) =
      Real.sqrt (1 / (2 * Real.pi * ((n : ℝ) - 1))) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hrhs_eq]
  exact Real.lt_sqrt_of_sq_lt hsq_lt

/-- Inner-collar logarithmic inequality:
for every `n ≥ 4`, `((n - 3) / 2) * log (1 + 2 / (n - 3)) < 1`. -/
theorem inner_collar_log_lt_one {n : ℕ} (hn : 4 ≤ n) :
    (((n : ℝ) - 3) / 2) * Real.log (1 + 2 / ((n : ℝ) - 3)) < 1 := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3_pos : 0 < (n : ℝ) - 3 := by linarith
  let u : ℝ := 2 / ((n : ℝ) - 3)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hlog : Real.log (1 + u) < u := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + u) (by linarith : 1 + u ≠ 1)
    linarith
  calc
    (((n : ℝ) - 3) / 2) * Real.log (1 + u)
      < (((n : ℝ) - 3) / 2) * u := mul_lt_mul_of_pos_left hlog (by positivity)
    _ = 1 := by dsimp [u]; field_simp [hn3_pos.ne']

/-- Specialization of the inner-collar logarithmic inequality to `n ≥ 6`. -/
theorem inner_collar_log_lt_one_ge6 {n : ℕ} (hn : 6 ≤ n) :
    (((n : ℝ) - 3) / 2) * Real.log (1 + 2 / ((n : ℝ) - 3)) < 1 :=
  inner_collar_log_lt_one (by omega)

/-- Consequence `(4.5)` for the inner thin collar (`n ≥ 4`): whenever
`max (1 / 2) (1 - 2 / (n - 1)) < ρ` and `ρ < 1`, one has `ρ ^ ((3 - n) / 2) < exp 1`. -/
theorem inner_collar_rpow_lt_exp_one {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ_lo : max (1 / 2 : ℝ) (1 - 2 / ((n : ℝ) - 1)) < ρ) (hρ_hi : ρ < 1) :
    ρ ^ ((3 - (n : ℝ)) / 2) < Real.exp 1 := by
  have hρ_half : (1 / 2 : ℝ) < ρ := lt_of_le_of_lt (le_max_left _ _) hρ_lo
  have hρ_pos : 0 < ρ := by linarith
  rw [Real.rpow_def_of_pos hρ_pos]
  apply Real.exp_lt_exp.mpr
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3_pos : 0 < ((n : ℝ) - 3) / 2 := by linarith
  have hrew : Real.log ρ * ((3 - (n : ℝ)) / 2) = (((n : ℝ) - 3) / 2) * Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]
    ring
  rw [hrew]
  rcases le_or_gt n 5 with hn5 | hn6
  · have hn5_real : (n : ℝ) ≤ 5 := by exact_mod_cast hn5
    have hinv : 1 / ρ < 2 := by
      rw [div_lt_iff₀ hρ_pos]
      linarith
    have hlog2 : Real.log (1 / ρ) < Real.log 2 :=
      Real.log_lt_log (by positivity) hinv
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hexp_le1 : ((n : ℝ) - 3) / 2 ≤ 1 := by linarith
    nlinarith [Real.log_pos (one_lt_one_div hρ_pos hρ_hi)]
  · have hρ_collar : 1 - 2 / ((n : ℝ) - 1) < ρ := lt_of_le_of_lt (le_max_right _ _) hρ_lo
    have hn6_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    have hcol_pos : 0 < 1 - 2 / ((n : ℝ) - 1) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have hinv_lt : 1 / ρ < 1 + 2 / ((n : ℝ) - 3) := by
      have h1 : 1 / (1 - 2 / ((n : ℝ) - 1)) = 1 + 2 / ((n : ℝ) - 3) := by
        rw [div_eq_iff hcol_pos.ne']
        have hne1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have hne3 : (n : ℝ) - 3 ≠ 0 := by linarith
        field_simp [hne1, hne3]
        ring
      rw [← h1]
      exact one_div_lt_one_div_of_lt hcol_pos hρ_collar
    have hlog_lt : Real.log (1 / ρ) < Real.log (1 + 2 / ((n : ℝ) - 3)) :=
      Real.log_lt_log (by positivity) hinv_lt
    exact lt_trans (mul_lt_mul_of_pos_left hlog_lt hn3_pos) (inner_collar_log_lt_one hn)

/-! ## 2. Self-Contained Spherical-Cap Surface Measure Formulas (`Measure.toSphere`) -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1
private noncomputable abbrev sphereMeasure (n : ℕ) : Measure (Sph n) :=
  (volume : Measure (Euc n)).toSphere

/-- Open inner-product spherical cap `{y ∈ S^{n-1}: c < ⟪y, θ⟫_ℝ}`. -/
def sphereCap {n : ℕ} (θ : Sph n) (c : ℝ) : Set (Sph n) :=
  {y : Sph n | c < ⟪(y : Euc n), (θ : Euc n)⟫_ℝ}

private def coneSector {n : ℕ} (x : Euc n) (c : ℝ) : Set (Euc n) :=
  {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ c * ‖z‖ < ⟪z, x⟫_ℝ}

private theorem sph_unit_norm {n : ℕ} (y : Sph n) : ‖(y : Euc n)‖ = 1 := by
  have hy := y.property
  rw [Metric.mem_sphere, dist_zero_right] at hy
  exact hy

private def unitRadial {n : ℕ} {x : Euc n} (hx : x ≠ 0) : Sph n :=
  ⟨‖x‖⁻¹ • x, by
    have hρ : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
      inv_mul_cancel₀ hρ.ne']⟩

theorem isOpen_sphereCap {n : ℕ} (θ : Sph n) (c : ℝ) : IsOpen (sphereCap θ c) :=
  isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

private theorem isOpen_coneSector {n : ℕ} (x : Euc n) (c : ℝ) : IsOpen (coneSector x c) := by
  change IsOpen ({z : Euc n | (0 : ℝ) < ‖z‖} ∩ ({z : Euc n | ‖z‖ < 1} ∩
    {z : Euc n | c * ‖z‖ < ⟪z, x⟫_ℝ}))
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const)))

/-- Intersection of an ambient Euclidean ball `B(ρ θ, r)` (`ρ > 0`, `r > 0`) with `S^{n-1}` is the
open inner-product spherical cap `sphereCap θ ((ρ² + 1 - r²) / (2ρ))`. -/
theorem ball_inter_sphere_eq_cap {n : ℕ} (θ : Sph n) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    {y : Sph n | (y : Euc n) ∈ Metric.ball (ρ • (θ : Euc n)) r} =
      sphereCap θ ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)) := by
  ext y
  change (y : Euc n) ∈ Metric.ball (ρ • (θ : Euc n)) r ↔
    (ρ ^ 2 + 1 - r ^ 2) / (2 * ρ) < ⟪(y : Euc n), (θ : Euc n)⟫_ℝ
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖(y : Euc n) - ρ • (θ : Euc n)‖ ^ 2 =
      1 - 2 * ρ * ⟪(y : Euc n), (θ : Euc n)⟫_ℝ + ρ ^ 2 := by
    rw [norm_sub_sq_real, sph_unit_norm, real_inner_smul_right, norm_smul, sph_unit_norm,
      Real.norm_of_nonneg hρ.le]
    ring
  have hnn : 0 ≤ ‖(y : Euc n) - ρ • (θ : Euc n)‖ := norm_nonneg _
  have hsq_iff : ‖(y : Euc n) - ρ • (θ : Euc n)‖ < r ↔
      ‖(y : Euc n) - ρ • (θ : Euc n)‖ ^ 2 < r ^ 2 := by
    constructor
    · intro h
      exact sq_lt_sq' (by linarith) h
    · intro h
      by_contra! hge
      have hle : r ^ 2 ≤ ‖(y : Euc n) - ρ • (θ : Euc n)‖ ^ 2 := pow_le_pow_left₀ hr.le hge 2
      linarith
  rw [hsq_iff, hnorm, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- When `1 ≤ c`, the open spherical cap `sphereCap θ c` is empty. -/
theorem sphereCap_eq_empty_of_one_le {n : ℕ} (θ : Sph n) {c : ℝ} (hc : 1 ≤ c) :
    sphereCap θ c = ∅ := by
  ext y
  change c < ⟪(y : Euc n), (θ : Euc n)⟫_ℝ ↔ False
  rw [iff_false, not_lt]
  calc
    ⟪(y : Euc n), (θ : Euc n)⟫_ℝ ≤ ‖(y : Euc n)‖ * ‖(θ : Euc n)‖ := real_inner_le_norm _ _
    _ = 1 := by rw [sph_unit_norm, sph_unit_norm, mul_one]
    _ ≤ c := hc

private theorem cone_of_sphereCap {n : ℕ} (θ : Sph n) (c : ℝ) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' sphereCap θ c) = coneSector (θ : Euc n) c := by
  ext z
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    have hnorm : ‖r • (y : Euc n)‖ = r := by
      rw [norm_smul, sph_unit_norm, Real.norm_of_nonneg hr.1.le, mul_one]
    refine ⟨by simpa [hnorm] using hr.1, by simpa [hnorm] using hr.2, ?_⟩
    rw [hnorm, real_inner_smul_left, mul_comm c]
    exact mul_lt_mul_of_pos_left hy hr.1
  · rintro ⟨hz0, hz1, hang⟩
    let u : Euc n := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz0.le), inv_mul_cancel₀ hz0.ne']
    let v : Sph n := ⟨u, by rw [Metric.mem_sphere, dist_zero_right]; exact hu⟩
    have heq : ‖z‖ • u = z := by simp [u, smul_smul, hz0.ne']
    refine ⟨‖z‖, ⟨hz0, hz1⟩, u, ⟨v, ?_, rfl⟩, heq⟩
    change c < ⟪u, (θ : Euc n)⟫_ℝ
    dsimp [u]
    rw [real_inner_smul_left, ← div_eq_inv_mul]
    exact (lt_div_iff₀ hz0).mpr hang

private theorem toSphere_sphereCap {n : ℕ} (θ : Sph n) (c : ℝ) :
    sphereMeasure n (sphereCap θ c) = n * volume (coneSector (θ : Euc n) c) := by
  rw [Measure.toSphere_apply' _ (isOpen_sphereCap θ c).measurableSet, cone_of_sphereCap,
    finrank_euclideanSpace, Fintype.card_fin]

private theorem volume_coneSector_eq {n : ℕ} (θ₁ θ₂ : Sph n) (c : ℝ) :
    volume (coneSector (θ₁ : Euc n) c) = volume (coneSector (θ₂ : Euc n) c) := by
  let R : Euc n ≃ₗᵢ[ℝ] Euc n := Submodule.reflection (ℝ ∙ ((θ₁ : Euc n) - (θ₂ : Euc n)))ᗮ
  have hrot : R θ₁ = θ₂ :=
    Submodule.reflection_sub ((sph_unit_norm θ₁).trans (sph_unit_norm θ₂).symm)
  have hpre : R ⁻¹' coneSector (θ₂ : Euc n) c = coneSector (θ₁ : Euc n) c := by
    ext z
    change (0 < ‖R z‖ ∧ ‖R z‖ < 1 ∧ c * ‖R z‖ < ⟪R z, (θ₂ : Euc n)⟫_ℝ) ↔ _
    rw [← hrot, R.inner_map_map, R.norm_map]
    rfl
  rw [← hpre]
  exact R.measurePreserving.measure_preimage
    (isOpen_coneSector (θ₂ : Euc n) c).measurableSet.nullMeasurableSet

/-- `O(n)`-invariance of spherical cap surface measure: `σ(sphereCap θ₁ c) = σ(sphereCap θ₂ c)`. -/
theorem toSphere_sphereCap_eq {n : ℕ} (θ₁ θ₂ : Sph n) (c : ℝ) :
    sphereMeasure n (sphereCap θ₁ c) = sphereMeasure n (sphereCap θ₂ c) := by
  rw [toSphere_sphereCap, toSphere_sphereCap, volume_coneSector_eq]

/-- Total surface measure of `S^{n-1}` (`n ≥ 1`): `(volume.toSphere).real Set.univ = n * omega_n n`. -/
theorem sphereMeasure_real_univ {n : ℕ} (hn : 0 < n) :
    (sphereMeasure n).real Set.univ = (n : ℝ) * omega_n n := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace, Fintype.card_fin,
    volume_real_ball_eq_omega_n hn 0 one_pos]
  ring

/-- Total surface measure of `S^{n-1}` in `ℝ≥0∞`: `volume.toSphere Set.univ = ofReal (n * omega_n n)`. -/
theorem sphereMeasure_univ {n : ℕ} (hn : 0 < n) :
    sphereMeasure n Set.univ = ENNReal.ofReal ((n : ℝ) * omega_n n) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact congrArg ENNReal.ofReal (sphereMeasure_real_univ hn)

/-- For `0 ≤ c` and `n ≥ 1`, any open cap inside the open hemisphere has at most half the total
surface measure of `S^{n-1}`. -/
theorem sphereMeasure_real_cap_le_half {n : ℕ} (hn : 0 < n) (θ : Sph n) {c : ℝ} (hc : 0 ≤ c) :
    (sphereMeasure n).real (sphereCap θ c) ≤ (sphereMeasure n).real Set.univ / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsub : sphereCap θ c ⊆ sphereCap θ 0 := by
    intro y hy
    exact hc.trans_lt hy
  refine (measureReal_mono hsub).trans ?_
  let A : Set (Euc n) := coneSector (θ : Euc n) 0
  let B : Set (Euc n) := {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ ⟪z, (θ : Euc n)⟫_ℝ < 0}
  have hA_open : IsOpen A := isOpen_coneSector (θ : Euc n) 0
  have hB_open : IsOpen B := by
    change IsOpen ({z : Euc n | (0 : ℝ) < ‖z‖} ∩ ({z : Euc n | ‖z‖ < 1} ∩
      {z : Euc n | ⟪z, (θ : Euc n)⟫_ℝ < 0}))
    exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const))
  let N : Euc n ≃ₗᵢ[ℝ] Euc n := LinearIsometryEquiv.neg ℝ
  have hpre : N ⁻¹' B = A := by
    ext z
    change (0 < ‖-z‖ ∧ ‖-z‖ < 1 ∧ ⟪-z, (θ : Euc n)⟫_ℝ < 0) ↔
      (0 < ‖z‖ ∧ ‖z‖ < 1 ∧ 0 * ‖z‖ < ⟪z, (θ : Euc n)⟫_ℝ)
    simp [norm_neg, inner_neg_left]
  have hvolAB : volume A = volume B := by
    rw [← hpre]
    exact N.measurePreserving.measure_preimage hB_open.measurableSet.nullMeasurableSet
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    have hpos : 0 < ⟪z, (θ : Euc n)⟫_ℝ := by simpa [A, coneSector] using hzA.2.2
    linarith [hzB.2.2]
  have hunion_sub : A ∪ B ⊆ Metric.ball (0 : Euc n) 1 := by
    rintro z (hz | hz) <;> simpa [Metric.mem_ball, dist_zero_right] using hz.2.1
  have h2vol : 2 * volume A ≤ volume (Metric.ball (0 : Euc n) 1) := by
    calc
      2 * volume A = volume A + volume A := two_mul _
      _ = volume A + volume B := by rw [hvolAB]
      _ = volume (A ∪ B) := (measure_union hdisj hB_open.measurableSet).symm
      _ ≤ volume (Metric.ball (0 : Euc n) 1) := measure_mono hunion_sub
  have h2cap : 2 * sphereMeasure n (sphereCap θ 0) ≤ sphereMeasure n Set.univ := by
    rw [toSphere_sphereCap, Measure.toSphere_apply_univ, finrank_euclideanSpace,
      Fintype.card_fin]
    calc
      2 * ((n : ℝ≥0∞) * volume A) = (n : ℝ≥0∞) * (2 * volume A) := by ring
      _ ≤ (n : ℝ≥0∞) * volume (Metric.ball (0 : Euc n) 1) :=
          mul_le_mul_of_nonneg_left h2vol bot_le
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) h2cap
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  change 2 * (sphereMeasure n).real (sphereCap θ 0) ≤ (sphereMeasure n).real Set.univ at hreal
  linarith

private def northPole (m : ℕ) : Sph (m + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.single]⟩

private def eucSplit (m : ℕ) : Euc (m + 1) ≃ᵐ ℝ × Euc m :=
  ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)))

private theorem eucSplit_measurePreserving (m : ℕ) :
    MeasurePreserving (eucSplit m) volume (volume.prod volume) := by
  apply ((MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin m))).comp
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin (m + 1)))

private theorem eucSplit_norm_sq {m : ℕ} (z : Euc (m + 1)) :
    ‖z‖ ^ 2 = (eucSplit m z).1 ^ 2 + ‖(eucSplit m z).2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

private theorem eucSplit_inner_pole {m : ℕ} (z : Euc (m + 1)) :
    ⟪z, (northPole m : Euc (m + 1))⟫_ℝ = (eucSplit m z).1 := by
  change ⟪z, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = z 0
  simp [EuclideanSpace.inner_single_right]

private def sliceRadius (h₀ s : ℝ) : ℝ :=
  min ((Real.sqrt (1 - h₀ ^ 2) / h₀) * s) (Real.sqrt (1 - s ^ 2))

private def cartesianSector (m : ℕ) (h₀ : ℝ) : Set (ℝ × Euc m) :=
  {p : ℝ × Euc m | 0 < p.1 ∧ p.1 < 1 ∧ ‖p.2‖ < sliceRadius h₀ p.1}

private theorem isOpen_cartesianSector (m : ℕ) (h₀ : ℝ) : IsOpen (cartesianSector m h₀) := by
  have hcont : Continuous (fun p : ℝ × Euc m => sliceRadius h₀ p.1) := by
    unfold sliceRadius
    fun_prop
  change IsOpen ({p : ℝ × Euc m | 0 < p.1} ∩ ({p : ℝ × Euc m | p.1 < 1} ∩
    {p : ℝ × Euc m | ‖p.2‖ < sliceRadius h₀ p.1}))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd.norm hcont))

private theorem preimage_cartesianSector_eq {m : ℕ} {h₀ : ℝ} (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1) :
    eucSplit m ⁻¹' cartesianSector m h₀ = coneSector (northPole m : Euc (m + 1)) h₀ := by
  have h1mh₀ : 0 < 1 - h₀ ^ 2 := by nlinarith
  ext z
  change (0 < (eucSplit m z).1 ∧ (eucSplit m z).1 < 1 ∧
      ‖(eucSplit m z).2‖ < sliceRadius h₀ (eucSplit m z).1) ↔
    (0 < ‖z‖ ∧ ‖z‖ < 1 ∧ h₀ * ‖z‖ < ⟪z, (northPole m : Euc (m + 1))⟫_ℝ)
  rw [eucSplit_inner_pole]
  set s := (eucSplit m z).1
  set v := (eucSplit m z).2
  have hnorm_sq : ‖z‖ ^ 2 = s ^ 2 + ‖v‖ ^ 2 := eucSplit_norm_sq z
  constructor
  · rintro ⟨hs0, hs1, hv_lt⟩
    have hv1 : ‖v‖ < (Real.sqrt (1 - h₀ ^ 2) / h₀) * s := lt_of_lt_of_le hv_lt (min_le_left _ _)
    have hv2 : ‖v‖ < Real.sqrt (1 - s ^ 2) := lt_of_lt_of_le hv_lt (min_le_right _ _)
    have h1ms : 0 < 1 - s ^ 2 := by nlinarith
    have hv2_sq : ‖v‖ ^ 2 < 1 - s ^ 2 := by
      have h := sq_lt_sq' (by linarith [norm_nonneg v, Real.sqrt_nonneg (1 - s ^ 2)]) hv2
      rwa [Real.sq_sqrt h1ms.le] at h
    have hz_pos : 0 < ‖z‖ := by
      by_contra! hle
      have hz0 : ‖z‖ = 0 := le_antisymm hle (norm_nonneg z)
      nlinarith [sq_nonneg ‖v‖]
    have hz_lt1 : ‖z‖ < 1 := by
      by_contra! hge1
      have : 1 ≤ ‖z‖ ^ 2 := by nlinarith
      linarith
    have hv1_sq : ‖v‖ ^ 2 < ((1 - h₀ ^ 2) / h₀ ^ 2) * s ^ 2 := by
      have hrhs_pos : 0 < (Real.sqrt (1 - h₀ ^ 2) / h₀) * s := by positivity
      have h := sq_lt_sq' (by linarith [norm_nonneg v]) hv1
      rw [mul_pow, div_pow, Real.sq_sqrt h1mh₀.le] at h
      exact h
    have hang_sq : (h₀ * ‖z‖) ^ 2 < s ^ 2 := by
      rw [mul_pow, hnorm_sq]
      have hmul := mul_lt_mul_of_pos_left hv1_sq (sq_pos_of_pos hh₀_pos)
      have hcancel : h₀ ^ 2 * ((1 - h₀ ^ 2) / h₀ ^ 2 * s ^ 2) = (1 - h₀ ^ 2) * s ^ 2 := by
        field_simp [hh₀_pos.ne']
      linarith
    have hang : h₀ * ‖z‖ < s := by
      by_contra! hle
      nlinarith [sq_le_sq' (by linarith) hle]
    exact ⟨hz_pos, hz_lt1, hang⟩
  · rintro ⟨hz0, hz1, hang⟩
    have hs0 : 0 < s := lt_trans (mul_pos hh₀_pos hz0) hang
    have hz1_sq : ‖z‖ ^ 2 < 1 := by
      nlinarith [sq_lt_sq' (by linarith) hz1]
    have hs1 : s < 1 := by
      by_contra! hge1
      nlinarith [sq_nonneg ‖v‖]
    have hv2 : ‖v‖ < Real.sqrt (1 - s ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    have hang_sq : h₀ ^ 2 * (s ^ 2 + ‖v‖ ^ 2) < s ^ 2 := by
      have h := sq_lt_sq' (by linarith [mul_pos hh₀_pos hz0]) hang
      rwa [mul_pow, hnorm_sq] at h
    have hv1_sq : ‖v‖ ^ 2 < ((Real.sqrt (1 - h₀ ^ 2) / h₀) * s) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt h1mh₀.le, div_mul_eq_mul_div,
        lt_div_iff₀ (sq_pos_of_pos hh₀_pos)]
      linarith
    have hv1 : ‖v‖ < (Real.sqrt (1 - h₀ ^ 2) / h₀) * s := by
      have h := Real.lt_sqrt_of_sq_lt hv1_sq
      rwa [Real.sqrt_sq (by positivity)] at h
    exact ⟨hs0, hs1, lt_min hv1 hv2⟩

private theorem cartesianSector_subset_closedBall (m : ℕ) {h₀ : ℝ}
    (_hh₀_pos : 0 < h₀) (_hh₀_lt : h₀ < 1) :
    cartesianSector m h₀ ⊆ Metric.closedBall (0 : ℝ × Euc m) 1 := by
  intro p ⟨hs0, hs1, hv⟩
  have hv2 : ‖p.2‖ < Real.sqrt (1 - p.1 ^ 2) := lt_of_lt_of_le hv (min_le_right _ _)
  have hv_le1 : ‖p.2‖ ≤ 1 := by
    have hsqrt_le : Real.sqrt (1 - p.1 ^ 2) ≤ 1 :=
      (Real.sqrt_le_iff).mpr ⟨zero_le_one, by nlinarith⟩
    linarith
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  exact ⟨⟨by linarith, hs1.le⟩, hv_le1⟩

private theorem sliceRadius_pos {h₀ s : ℝ} (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1)
    (hs0 : 0 < s) (hs1 : s < 1) : 0 < sliceRadius h₀ s := by
  have h1mh₀ : 0 < 1 - h₀ ^ 2 := by nlinarith
  have h1ms : 0 < 1 - s ^ 2 := by nlinarith
  exact lt_min (by positivity) (Real.sqrt_pos.mpr h1ms)

private theorem sliceRadius_eq_left {h₀ s : ℝ} (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1)
    (hs0 : 0 ≤ s) (hsh₀ : s ≤ h₀) :
    sliceRadius h₀ s = (Real.sqrt (1 - h₀ ^ 2) / h₀) * s := by
  have h1mh₀ : 0 < 1 - h₀ ^ 2 := by nlinarith
  apply min_eq_left
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt (1 - h₀ ^ 2) / h₀) * s)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, div_pow, Real.sq_sqrt h1mh₀.le, div_mul_eq_mul_div,
     div_le_iff₀ (sq_pos_of_pos hh₀_pos)]
  nlinarith [sq_le_sq' (by linarith) hsh₀]

private theorem sliceRadius_eq_right {h₀ s : ℝ} (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1)
    (hsh₀ : h₀ ≤ s) (_hs1 : s ≤ 1) :
    sliceRadius h₀ s = Real.sqrt (1 - s ^ 2) := by
  have h1mh₀ : 0 < 1 - h₀ ^ 2 := by nlinarith
  have hs0 : 0 ≤ s := hh₀_pos.le.trans hsh₀
  apply min_eq_right
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt (1 - h₀ ^ 2) / h₀) * s)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, div_pow, Real.sq_sqrt h1mh₀.le, div_mul_eq_mul_div,
    le_div_iff₀ (sq_pos_of_pos hh₀_pos)]
  nlinarith [sq_le_sq' (by linarith) hsh₀]

/-- Exact Cartesian slice decomposition of `(volume.toSphere).real (sphereCap θ h₀)` (`0 < h₀ < 1`,
`n = m + 1`, `m ≥ 1`). -/
private theorem sphereMeasure_real_cap_slice {m : ℕ} (hm : 0 < m) (θ : Sph (m + 1))
    {h₀ : ℝ} (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1) :
    (sphereMeasure (m + 1)).real (sphereCap θ h₀) =
      omega_n m * h₀ * (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) +
        ((m + 1 : ℕ) : ℝ) * omega_n m * ∫ s in h₀..1, (Real.sqrt (1 - s ^ 2)) ^ m := by
  have h1mh₀ : 0 < 1 - h₀ ^ 2 := by nlinarith
  have hrot : sphereMeasure (m + 1) (sphereCap θ h₀) =
      sphereMeasure (m + 1) (sphereCap (northPole m) h₀) :=
    toSphere_sphereCap_eq θ (northPole m) h₀
  have hsec : sphereMeasure (m + 1) (sphereCap (northPole m) h₀) =
      ((m + 1 : ℕ) : ℝ≥0∞) * (volume : Measure (ℝ × Euc m)) (cartesianSector m h₀) := by
    rw [toSphere_sphereCap, ← preimage_cartesianSector_eq hh₀_pos hh₀_lt,
      (eucSplit_measurePreserving m).measure_preimage
        (isOpen_cartesianSector m h₀).measurableSet.nullMeasurableSet]
    rfl
  have hreal_sec : (sphereMeasure (m + 1)).real (sphereCap θ h₀) =
      ((m + 1 : ℕ) : ℝ) * (volume : Measure (ℝ × Euc m)).real (cartesianSector m h₀) := by
    rw [Measure.real, hrot, hsec, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rfl
  let S := cartesianSector m h₀
  let H : ℝ × Euc m → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hmeasS : MeasurableSet S := (isOpen_cartesianSector m h₀).measurableSet
  have hintH : Integrable H (volume.prod volume) := by
    apply (integrable_indicator_iff hmeasS).mpr
    exact integrableOn_const
      ((measure_mono (cartesianSector_subset_closedBall m hh₀_pos hh₀_lt)).trans_lt
        measure_closedBall_lt_top).ne
  have hslice : ∀ s : ℝ, (∫ v : Euc m, H (s, v)) =
      (Ioo (0 : ℝ) 1).indicator (fun t => omega_n m * (sliceRadius h₀ t) ^ m) s := by
    intro s
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      have hr_pos : 0 < sliceRadius h₀ s := sliceRadius_pos hh₀_pos hh₀_lt hs.1 hs.2
      have hfun : (fun v : Euc m => H (s, v)) =
          (Metric.ball (0 : Euc m) (sliceRadius h₀ s)).indicator (fun _ => (1 : ℝ)) := by
        ext v
        by_cases hv : ‖v‖ < sliceRadius h₀ s
        · have hpS : (s, v) ∈ S := ⟨hs.1, hs.2, hv⟩
          have hvB : v ∈ Metric.ball (0 : Euc m) (sliceRadius h₀ s) := by
            simpa [Metric.mem_ball, dist_zero_right] using hv
          simp [H, hpS, hvB]
        · have hpS : (s, v) ∉ S := fun h => hv h.2.2
          have hvB : v ∉ Metric.ball (0 : Euc m) (sliceRadius h₀ s) := by
            simpa [Metric.mem_ball, dist_zero_right] using hv
          simp [H, hpS, hvB]
      rw [hfun, integral_indicator measurableSet_ball, setIntegral_one_eq_measureReal,
        volume_real_ball_eq_omega_n hm 0 hr_pos]
    · rw [indicator_of_notMem hs]
      have hfun : (fun v : Euc m => H (s, v)) = 0 := by
        ext v
        have hpS : (s, v) ∉ S := fun h => hs ⟨h.1, h.2.1⟩
        simp [H, hpS]
      simp [hfun]
  have hvol_eq : (volume : Measure (ℝ × Euc m)).real (cartesianSector m h₀) =
      ∫ s in (0 : ℝ)..1, omega_n m * (sliceRadius h₀ s) ^ m := by
    change (volume : Measure (ℝ × Euc m)).real S = _
    rw [← setIntegral_one_eq_measureReal, ← integral_indicator hmeasS]
    change (∫ p, H p ∂volume.prod volume) = _
    rw [integral_prod H hintH]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hcont_g : Continuous (fun s : ℝ => omega_n m * (sliceRadius h₀ s) ^ m) := by
    unfold sliceRadius
    fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_g.intervalIntegrable 0 h₀ (μ := volume))
    (hcont_g.intervalIntegrable h₀ 1 (μ := volume))).symm
  rw [hreal_sec, hvol_eq, hsplit]
  have hint_left : (∫ s in (0 : ℝ)..h₀, omega_n m * (sliceRadius h₀ s) ^ m) =
      omega_n m * (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) * h₀ / ((m + 1 : ℕ) : ℝ) := by
    have hcongr : ∫ s in (0 : ℝ)..h₀, omega_n m * (sliceRadius h₀ s) ^ m =
        ∫ s in (0 : ℝ)..h₀, (omega_n m * (Real.sqrt (1 - h₀ ^ 2) / h₀) ^ m) * s ^ m := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hh₀_pos.le] at hs
      dsimp only
      rw [sliceRadius_eq_left hh₀_pos hh₀_lt hs.1 hs.2, mul_pow, mul_assoc]
    rw [hcongr, intervalIntegral.integral_const_mul, _root_.integral_pow, zero_pow (by omega),
      sub_zero]
    have hsqrt_pow : (Real.sqrt (1 - h₀ ^ 2)) ^ m = (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1mh₀.le]
      ring_nf
    have hh₀_pow : h₀ ^ (m + 1) = h₀ ^ m * h₀ := pow_succ h₀ m
    rw [div_pow, hh₀_pow, hsqrt_pow]
    have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hh₀_pow_ne : h₀ ^ m ≠ 0 := pow_ne_zero m hh₀_pos.ne'
    push_cast
    field_simp [hm1_ne, hh₀_pow_ne]
  have hint_right : (∫ s in h₀..1, omega_n m * (sliceRadius h₀ s) ^ m) =
      omega_n m * ∫ s in h₀..1, (Real.sqrt (1 - s ^ 2)) ^ m := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hh₀_lt.le] at hs
    dsimp only
    rw [sliceRadius_eq_right hh₀_pos hh₀_lt hs.1 hs.2]
  rw [hint_left, hint_right, mul_add]
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  congr 1
  · field_simp [hm1_ne]
  · ring

/-- **Archimedes' Hat-Box Theorem (`n = 3`):**
For every `θ ∈ S²` and `0 < h₀ < 1`, `(σ 3).real (sphereCap θ h₀) = ((1 - h₀) / 2) * (σ 3).real univ`. -/
theorem sphereMeasure_real_cap_dim3 (θ : Sph 3) {h₀ : ℝ} (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1) :
    (sphereMeasure 3).real (sphereCap θ h₀) =
      ((1 - h₀) / 2) * (sphereMeasure 3).real Set.univ := by
  have hslice := sphereMeasure_real_cap_slice (m := 2) (by norm_num) θ hh₀_pos hh₀_lt
  have hrpow2 : (1 - h₀ ^ 2) ^ ((2 : ℕ) / (2 : ℝ)) = 1 - h₀ ^ 2 := by
    norm_num
  have hint2 : (∫ s in h₀..1, (Real.sqrt (1 - s ^ 2)) ^ 2) =
      (2 : ℝ) / 3 - h₀ + h₀ ^ 3 / 3 := by
    have hcongr : (∫ s in h₀..1, (Real.sqrt (1 - s ^ 2)) ^ 2) =
        ∫ s in h₀..1, (1 - s ^ 2) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hh₀_lt.le] at hs
      have hs0 : 0 ≤ s := hh₀_pos.le.trans hs.1
      have hs1 : s ≤ 1 := hs.2
      exact Real.sq_sqrt (by nlinarith)
    rw [hcongr,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable h₀ 1),
      intervalIntegral.integral_const, _root_.integral_pow]
    simp only [smul_eq_mul, mul_one]
    norm_num
    ring
  have homega23 : (sphereMeasure 3).real Set.univ = 4 * omega_n 2 := by
    rw [sphereMeasure_real_univ (by norm_num : 0 < 3)]
    unfold omega_n
    have hG2 : Real.Gamma ((2 : ℕ) / (2 : ℝ) + 1) = 1 := by
      rw [show ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
        Real.Gamma_one, mul_one]
    have hG3 : Real.Gamma ((3 : ℕ) / (2 : ℝ) + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [hG2, hG3]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsqrt_ne]
    ring
  rw [hslice, hrpow2, hint2, homega23]
  push_cast
  ring

/-- **Spherical-Cap Upper Bound for `n ≥ 4` (`§4.1`, eq. `(4.2)`):**
For every `n ≥ 4`, `θ ∈ S^{n-1}`, and `0 < h₀ < 1`,
`(σ n).real (sphereCap θ h₀) < ((1 - h₀²)^{(n-1)/2} / (√(2π(n-1)) * h₀)) * (σ n).real univ`. -/
theorem sphereMeasure_real_cap_lt_ge4 {n : ℕ} (hn : 4 ≤ n) (θ : Sph n)
    {h₀ : ℝ} (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1) :
    (sphereMeasure n).real (sphereCap θ h₀) <
      ((1 - h₀ ^ 2) ^ (((n : ℝ) - 1) / 2) /
        (Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) * h₀)) *
        (sphereMeasure n).real Set.univ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  have h1mh₀ : 0 < 1 - h₀ ^ 2 := by nlinarith
  have hslice := sphereMeasure_real_cap_slice hm_pos θ hh₀_pos hh₀_lt
  have hint_le : (∫ s in h₀..1, (Real.sqrt (1 - s ^ 2)) ^ m) ≤
      (1 - h₀ ^ 2) ^ ((m : ℝ) / 2 + 1) / (((m : ℝ) + 2) * h₀) := by
    have hcongr : (∫ s in h₀..1, (Real.sqrt (1 - s ^ 2)) ^ m) =
        ∫ s in h₀..1, (1 - s ^ 2) ^ ((m : ℝ) / 2) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hh₀_lt.le] at hs
      have hs0 : 0 ≤ s := hh₀_pos.le.trans hs.1
      have hs1 : s ≤ 1 := hs.2
      have h1ms : 0 ≤ 1 - s ^ 2 := by nlinarith
      dsimp only
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1ms]
      ring_nf
    rw [hcongr]
    let p : ℝ := (m : ℝ) / 2 + 1
    have hp1 : 1 ≤ p := by
      dsimp [p]
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    let G : ℝ → ℝ := fun s => -(1 - s ^ 2) ^ p / (((m : ℝ) + 2) * h₀)
    let G' : ℝ → ℝ := fun s => (s / h₀) * (1 - s ^ 2) ^ ((m : ℝ) / 2)
    have hderiv : ∀ s ∈ uIcc h₀ 1, HasDerivAt G (G' s) s := by
      intro s _
      have hf1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)
      have hrp : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ p)
          ((-2 * s) * p * (1 - s ^ 2) ^ (p - 1)) s :=
        hf1.rpow_const (Or.inr hp1)
      have hG : HasDerivAt G (-((-2 * s) * p * (1 - s ^ 2) ^ (p - 1)) / (((m : ℝ) + 2) * h₀)) s :=
        hrp.neg.div_const (((m : ℝ) + 2) * h₀)
      convert hG using 1
      dsimp [G', p]
      have hsub : (m : ℝ) / 2 + 1 - 1 = (m : ℝ) / 2 := by ring
      rw [hsub]
      have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hm2_ne, hh₀_pos.ne']
    have hcont_phi : ContinuousOn (fun s : ℝ => (1 - s ^ 2) ^ ((m : ℝ) / 2)) (Icc h₀ 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_pow 2))
        (fun _ _ => Or.inr (by positivity))
    have hcont_G' : ContinuousOn G' (Icc h₀ 1) :=
      (continuousOn_id.div_const h₀).mul hcont_phi
    have hint_phi : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ ((m : ℝ) / 2)) volume h₀ 1 :=
      hcont_phi.intervalIntegrable_of_Icc hh₀_lt.le
    have hint_G' : IntervalIntegrable G' volume h₀ 1 :=
      hcont_G'.intervalIntegrable_of_Icc hh₀_lt.le
    have hmono : (∫ s in h₀..1, (1 - s ^ 2) ^ ((m : ℝ) / 2)) ≤ ∫ s in h₀..1, G' s := by
      apply intervalIntegral.integral_mono_on hh₀_lt.le hint_phi hint_G'
      intro s hs
      dsimp [G']
      have hs_div : 1 ≤ s / h₀ := (one_le_div hh₀_pos).mpr hs.1
      have hs0 : 0 ≤ s := hh₀_pos.le.trans hs.1
      have hs1 : s ≤ 1 := hs.2
      have h1ms : 0 ≤ (1 - s ^ 2) ^ ((m : ℝ) / 2) :=
        Real.rpow_nonneg (by nlinarith) _
      nlinarith
    have hftc : (∫ s in h₀..1, G' s) = G 1 - G h₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_G'
    have hp_ne : p ≠ 0 := by linarith
    have hG1 : G 1 = 0 := by
      dsimp [G]
      rw [one_pow, sub_self, Real.zero_rpow hp_ne, neg_zero, zero_div]
    rw [hftc, hG1, zero_sub] at hmono
    simpa [G, p, neg_div, neg_neg] using hmono
  have hcap_le : (sphereMeasure (m + 1)).real (sphereCap θ h₀) ≤
      (omega_n m / h₀) * (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) := by
    have homega_pos : 0 < omega_n m := omega_n_pos m
    have hrpow_split : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2 + 1) =
        (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) * (1 - h₀ ^ 2) :=
      Real.rpow_add_one h1mh₀.ne' ((m : ℝ) / 2)
    calc
      (sphereMeasure (m + 1)).real (sphereCap θ h₀)
        ≤ omega_n m * h₀ * (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) +
            ((m + 1 : ℕ) : ℝ) * omega_n m *
              ((1 - h₀ ^ 2) ^ ((m : ℝ) / 2 + 1) / (((m : ℝ) + 2) * h₀)) := by
          rw [hslice]
          gcongr
      _ = (omega_n m / h₀) * (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) *
            (h₀ ^ 2 + (((m : ℝ) + 1) / ((m : ℝ) + 2)) * (1 - h₀ ^ 2)) := by
          rw [hrpow_split]
          have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
          push_cast
          field_simp [hh₀_pos.ne', hm2_ne]
      _ ≤ (omega_n m / h₀) * (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hfrac_le : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          nlinarith
      _ = (omega_n m / h₀) * (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) := mul_one _
  have huniv : (sphereMeasure (m + 1)).real Set.univ = ((m + 1 : ℕ) : ℝ) * omega_n (m + 1) :=
    sphereMeasure_real_univ (by omega)
  have huniv_pos : 0 < (sphereMeasure (m + 1)).real Set.univ := by
    rw [huniv]
    exact mul_pos (by positivity) (omega_n_pos (m + 1))
  have hgamma := omega_n_pred_div_lt (n := m + 1) (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hgamma
  have heq_rhs : (omega_n m / h₀) * (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) =
      (omega_n m / (((m : ℝ) + 1) * omega_n (m + 1))) *
        (((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / h₀) * (sphereMeasure (m + 1)).real Set.univ) := by
    rw [huniv, Nat.cast_add, Nat.cast_one]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hom_ne : omega_n (m + 1) ≠ 0 := (omega_n_pos (m + 1)).ne'
    field_simp [hh₀_pos.ne', hm1_ne, hom_ne]
  have hlt_rhs : (omega_n m / h₀) * (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) <
      (1 / Real.sqrt (2 * Real.pi * (m : ℝ))) *
        (((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / h₀) * (sphereMeasure (m + 1)).real Set.univ) := by
    rw [heq_rhs]
    exact mul_lt_mul_of_pos_right hgamma (by positivity)
  refine lt_of_le_of_lt hcap_le (hlt_rhs.trans_eq ?_)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  field_simp [hh₀_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (m : ℝ))).ne']

/-! ## 3. Dimension-Free Ambient Sphere Weak-`(1,1)` Theorem (`< 5.35 < 6`) -/

/-- Centered Euclidean-ball maximal function of spherical surface measure `σ = volume.toSphere`
on `S^{n-1} ⊂ ℝⁿ`. -/
noncomputable def ambientSphereMaximal (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  ⨆ r : ℝ, ⨆ _ : 0 < r,
    (volume (Metric.ball x r))⁻¹ * σ {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}

/-- Cubic optimization `(u² - 1) / u³ ≤ 2 / (3√3)` for `u > 0`. -/
theorem hatbox_cubic_le {u : ℝ} (hu : 0 < u) :
    (u ^ 2 - 1) / u ^ 3 ≤ 2 / (3 * Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_le_div_iff₀ (pow_pos hu 3) (by positivity)]
  have hid : 2 * u ^ 3 - (u ^ 2 - 1) * (3 * Real.sqrt 3) =
      (u - Real.sqrt 3) ^ 2 * (2 * u + Real.sqrt 3) := by
    calc
      2 * u ^ 3 - (u ^ 2 - 1) * (3 * Real.sqrt 3)
        = 2 * u ^ 3 - 3 * Real.sqrt 3 * u ^ 2 + Real.sqrt 3 ^ 2 * Real.sqrt 3 := by
            rw [hsq3]; ring
      _ = (u - Real.sqrt 3) ^ 2 * (2 * u + Real.sqrt 3) := by ring
  have hnonneg : 0 ≤ (u - Real.sqrt 3) ^ 2 * (2 * u + Real.sqrt 3) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Gaussian-speed envelope `v * exp (-c * v²) ≤ 1 / √(2 * e * c)` for `v > 0`, `c > 0`. -/
theorem mul_exp_neg_sq_le {v c : ℝ} (_hv : 0 < v) (hc : 0 < c) :
    v * Real.exp (-c * v ^ 2) ≤ 1 / Real.sqrt (2 * Real.exp 1 * c) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hden : 0 < 2 * Real.exp 1 * c := by positivity
  have hle : 2 * c * v ^ 2 ≤ Real.exp (2 * c * v ^ 2 - 1) := by
    linarith [Real.add_one_le_exp (2 * c * v ^ 2 - 1)]
  have hsq : (v * Real.exp (-c * v ^ 2)) ^ 2 ≤ 1 / (2 * Real.exp 1 * c) := by
    rw [mul_pow, ← Real.exp_nat_mul, le_div_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (1 - 2 * c * v ^ 2)).le
    rw [← Real.exp_add] at hmul
    have hexp0 : 2 * c * v ^ 2 - 1 + (1 - 2 * c * v ^ 2) = 0 := by ring
    rw [hexp0, Real.exp_zero] at hmul
    have hexp_eq : Real.exp ((2 : ℕ) * (-c * v ^ 2)) * (2 * Real.exp 1 * c) =
        2 * c * Real.exp (1 - 2 * c * v ^ 2) := by
      push_cast
      rw [show (2 : ℝ) * (-c * v ^ 2) = (1 - 2 * c * v ^ 2) - 1 by ring, Real.exp_sub]
      field_simp [he.ne']
    nlinarith
  have hrhs : 1 / Real.sqrt (2 * Real.exp 1 * c) = Real.sqrt (1 / (2 * Real.exp 1 * c)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hrhs]
  exact Real.le_sqrt_of_sq_le hsq

/-- Sub-regime 1b factor `(1 / 2) * (1 - 1 / m)^{-(m+1)/2} ≤ 9 / 8` for `m ≥ 3`. -/
theorem subregime1_rpow_le {m : ℕ} (hm : 3 ≤ m) :
    (1 / 2 : ℝ) * (1 - 1 / (m : ℝ)) ^ (-(((m : ℝ) + 1) / 2)) ≤ 9 / 8 := by
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbase_pos : 0 < 1 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  rcases eq_or_lt_of_le hm with rfl | hm4
  · have hrew : (1 - 1 / ((3 : ℕ) : ℝ)) ^ (-((((3 : ℕ) : ℝ) + 1) / 2)) = (9 / 4 : ℝ) := by
      rw [show (1 - 1 / ((3 : ℕ) : ℝ)) = (2 / 3 : ℝ) by norm_num,
        show -((((3 : ℕ) : ℝ) + 1) / 2) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num
    rw [hrew]; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm4) with rfl | hm5
    · have hrew : (1 - 1 / ((4 : ℕ) : ℝ)) ^ (-((((4 : ℕ) : ℝ) + 1) / 2)) =
          Real.sqrt (1024 / 243 : ℝ) := by
        rw [show (1 - 1 / ((4 : ℕ) : ℝ)) = (3 / 4 : ℝ) by norm_num,
          show -((((4 : ℕ) : ℝ) + 1) / 2) = -((5 : ℝ) / 2) by norm_num,
          Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
          show ((3 / 4 : ℝ)⁻¹) = (4 / 3 : ℝ) by norm_num,
          show (5 : ℝ) / 2 = (5 : ℕ) * (1 / 2 : ℝ) by norm_num,
          Real.rpow_mul (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        norm_num
      rw [hrew]
      have hsq : Real.sqrt (1024 / 243 : ℝ) ≤ 9 / 4 :=
        (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
      linarith
    · have hm5_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have h1_pos : 0 < 1 + 1 / ((m : ℝ) - 1) := by positivity
      have hinv : (1 - 1 / (m : ℝ))⁻¹ = 1 + 1 / ((m : ℝ) - 1) := by
        rw [inv_eq_one_div, div_eq_iff hbase_pos.ne']
        field_simp [(by linarith : (m : ℝ) ≠ 0), hm1_pos.ne']
        ring
      have hrp : (1 - 1 / (m : ℝ)) ^ (-(((m : ℝ) + 1) / 2)) =
          Real.exp ((((m : ℝ) + 1) / 2) * Real.log (1 + 1 / ((m : ℝ) - 1))) := by
        rw [Real.rpow_neg hbase_pos.le, ← Real.inv_rpow hbase_pos.le, hinv,
          Real.rpow_def_of_pos h1_pos]
        ring_nf
      rw [hrp]
      have hlog_lt : Real.log (1 + 1 / ((m : ℝ) - 1)) < 1 / ((m : ℝ) - 1) := by
        have hu : 0 < 1 / ((m : ℝ) - 1) := by positivity
        linarith [Real.log_lt_sub_one_of_pos h1_pos (by linarith)]
      have hprod_le : (((m : ℝ) + 1) / 2) * (1 / ((m : ℝ) - 1)) ≤ 3 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have h34_lt : (3 / 4 : ℝ) < Real.log (9 / 4) := by
        have h94 : (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
        rw [h94, Real.log_pow, Nat.cast_ofNat, Real.log_div (by norm_num) (by norm_num)]
        linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
      have hexp_lt : Real.exp ((((m : ℝ) + 1) / 2) * Real.log (1 + 1 / ((m : ℝ) - 1))) < 9 / 4 := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 9 / 4)]
        apply Real.exp_lt_exp.mpr
        have h1 : (((m : ℝ) + 1) / 2) * Real.log (1 + 1 / ((m : ℝ) - 1)) <
            (((m : ℝ) + 1) / 2) * (1 / ((m : ℝ) - 1)) :=
          mul_lt_mul_of_pos_left hlog_lt (by positivity)
        linarith
      linarith

/-- Collar profile optimization `(1 / √m) * (u² - 1)^{m/2} / u^{m+1} ≤ 3 / (4n)` (`n = m + 1 ≥ 4`,
`u > 1`). -/
theorem collar_profile_le {m : ℕ} (hm : 3 ≤ m) {u : ℝ} (hu : 1 < u) :
    (1 / Real.sqrt (m : ℝ)) * ((u ^ 2 - 1) ^ ((m : ℝ) / 2) / u ^ (m + 1)) ≤
      3 / (4 * ((m + 1 : ℕ) : ℝ)) := by
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let n : ℝ := (m : ℝ) + 1
  have hn_pos : 0 < n := by dsimp [n]; linarith
  have hu_pos : 0 < u := by linarith
  have hu2_sub : 0 < u ^ 2 - 1 := by nlinarith
  let t : ℝ := (u ^ 2 - 1) / u ^ 2
  have ht_pos : 0 < t := div_pos hu2_sub (by positivity)
  have ht_lt1 : t < 1 := by
    dsimp [t]; rw [div_lt_one (by positivity)]; linarith
  have h1mt : 1 - t = 1 / u ^ 2 := by
    dsimp [t]; field_simp [hu_pos.ne']; ring
  have hamgm : t ^ m * (1 - t) ≤ ((m : ℝ) / n) ^ m * (1 / n) := by
    have hpos_r : 0 < ((m : ℝ) / n) ^ m * (1 / n) := by positivity
    rw [← div_le_one hpos_r]
    have hquot : (t ^ m * (1 - t)) / (((m : ℝ) / n) ^ m * (1 / n)) =
        (n * t / (m : ℝ)) ^ m * (n * (1 - t)) := by
      rw [div_pow (m : ℝ) n, div_pow (n * t) (m : ℝ), mul_pow n t]
      field_simp [hn_pos.ne', hm_pos.ne']
    rw [hquot]
    have hlog1 : Real.log (n * t / (m : ℝ)) ≤ n * t / (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog2 : Real.log (n * (1 - t)) ≤ n * (1 - t) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity : 0 < n * (1 - t))
    have hsum_le : (m : ℝ) * Real.log (n * t / (m : ℝ)) + Real.log (n * (1 - t)) ≤ 0 := by
      have hmul1 := mul_le_mul_of_nonneg_left hlog1 hm_pos.le
      have hcancel : (m : ℝ) * (n * t / (m : ℝ) - 1) = n * t - (m : ℝ) := by
        field_simp [hm_pos.ne']
      dsimp [n] at hcancel hlog2 ⊢
      linarith
    have hexp_eq : (n * t / (m : ℝ)) ^ m * (n * (1 - t)) =
        Real.exp ((m : ℝ) * Real.log (n * t / (m : ℝ)) + Real.log (n * (1 - t))) := by
      rw [Real.exp_add, Real.exp_log (by positivity : 0 < n * (1 - t)),
        ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      ring_nf
    rw [hexp_eq]
    calc
      Real.exp ((m : ℝ) * Real.log (n * t / (m : ℝ)) + Real.log (n * (1 - t)))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hsum_le
      _ = 1 := Real.exp_zero
  have hlhs_sq : ((1 / Real.sqrt (m : ℝ)) * ((u ^ 2 - 1) ^ ((m : ℝ) / 2) / u ^ (m + 1))) ^ 2 =
      (1 / (m : ℝ)) * (t ^ m * (1 - t)) := by
    rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt hm_pos.le,
      ← Real.rpow_natCast ((u ^ 2 - 1) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul hu2_sub.le]
    have hexp : (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast, h1mt]
    dsimp [t]
    have hden : (u ^ 2) ^ m * u ^ 2 = (u ^ (m + 1)) ^ 2 := by
      rw [← pow_succ, pow_right_comm]
    rw [div_pow]
    field_simp [hm_pos.ne', hu_pos.ne']
    rw [mul_comm (u ^ 2), hden]
  have hstep1_sq : ((1 / Real.sqrt (m : ℝ)) * ((u ^ 2 - 1) ^ ((m : ℝ) / 2) / u ^ (m + 1))) ^ 2 ≤
      (1 / n ^ 2) * ((m : ℝ) / n) ^ (m - 1) := by
    rw [hlhs_sq]
    have hmul := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ 1 / (m : ℝ))
    refine hmul.trans_eq ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hm_pos.ne', hn_pos.ne']
  have hmn_le : ((m : ℝ) / n) ^ (m - 1) ≤ (3 / 4 : ℝ) ^ 2 := by
    rcases eq_or_lt_of_le hm with rfl | hm4
    · dsimp [n]; norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm4) with rfl | hm5
      · dsimp [n]; norm_num
      · have hm5_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
        have h1mn : (m : ℝ) / n = -(1 / n) + 1 := by
          dsimp [n]; field_simp [hn_pos.ne']; ring
        have hle_exp : (m : ℝ) / n ≤ Real.exp (-(1 / n)) := by
          rw [h1mn]
          exact Real.add_one_le_exp (-(1 / n))
        have hpow_exp : ((m : ℝ) / n) ^ (m - 1) ≤ Real.exp (-(((m - 1 : ℕ) : ℝ) / n)) := by
          calc
            ((m : ℝ) / n) ^ (m - 1) ≤ (Real.exp (-(1 / n))) ^ (m - 1) :=
              pow_le_pow_left₀ (by positivity) hle_exp (m - 1)
            _ = Real.exp (-(((m - 1 : ℕ) : ℝ) / n)) := by
              rw [← Real.exp_nat_mul]
              congr 1; ring
        have hexp_arg : -(((m - 1 : ℕ) : ℝ) / n) ≤ -(2 / 3 : ℝ) := by
          apply neg_le_neg
          rw [Nat.cast_sub (by omega), Nat.cast_one, div_le_div_iff₀ (by norm_num) hn_pos]
          dsimp [n]; linarith
        have hexp23 : Real.exp (-(2 / 3 : ℝ)) ≤ (3 / 4 : ℝ) ^ 2 := by
          have h13 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by
            linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
          have hsq43 : (16 / 9 : ℝ) ≤ Real.exp (2 / 3) := by
            have h := mul_le_mul h13 h13 (by norm_num) (Real.exp_pos _).le
            rw [← Real.exp_add] at h
            norm_num at h ⊢
            exact h
          rw [Real.exp_neg]
          have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 16 / 9) hsq43
          norm_num at hinv ⊢
          exact hinv
        exact hpow_exp.trans ((Real.exp_le_exp.mpr hexp_arg).trans hexp23)
  have htotal_sq :
      ((1 / Real.sqrt (m : ℝ)) * ((u ^ 2 - 1) ^ ((m : ℝ) / 2) / u ^ (m + 1))) ^ 2 ≤
        (3 / (4 * ((m + 1 : ℕ) : ℝ))) ^ 2 := by
    have hrhs_sq : (3 / (4 * ((m + 1 : ℕ) : ℝ))) ^ 2 = (1 / n ^ 2) * (3 / 4 : ℝ) ^ 2 := by
      dsimp [n]; push_cast
      field_simp [hn_pos.ne']
    rw [hrhs_sq]
    exact hstep1_sq.trans (mul_le_mul_of_nonneg_left hmn_le (by positivity))
  have hrhs_nonneg : 0 ≤ 3 / (4 * ((m + 1 : ℕ) : ℝ)) := by positivity
  rw [← Real.sqrt_sq hrhs_nonneg]
  exact Real.le_sqrt_of_sq_le htotal_sq

/-- Outer collar factor `(1 + 2 / m)^{(m+2)/2} < 359 / 100` for all `m ≥ 3`. -/
theorem outer_collar_factor_lt {m : ℕ} (hm : 3 ≤ m) :
    (1 + 2 / (m : ℝ)) ^ (((m : ℝ) + 2) / 2) < 359 / 100 := by
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbase_pos : 0 < 1 + 2 / (m : ℝ) := by positivity
  have hsq_iff : (1 + 2 / (m : ℝ)) ^ (((m : ℝ) + 2) / 2) < 359 / 100 ↔
      (1 + 2 / (m : ℝ)) ^ (m + 2) < (359 / 100 : ℝ) ^ 2 := by
    have hexp_eq : ((1 + 2 / (m : ℝ)) ^ (((m : ℝ) + 2) / 2)) ^ 2 =
        (1 + 2 / (m : ℝ)) ^ (m + 2) := by
      rw [← Real.rpow_natCast ((1 + 2 / (m : ℝ)) ^ (((m : ℝ) + 2) / 2)) 2,
        ← Real.rpow_mul hbase_pos.le]
      have h1 : ((m : ℝ) + 2) / 2 * (2 : ℕ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [h1, Real.rpow_natCast]
    constructor
    · intro h
      rw [← hexp_eq]
      exact sq_lt_sq' (by linarith [Real.rpow_pos_of_pos hbase_pos (((m : ℝ) + 2) / 2)]) h
    · intro h
      rw [← hexp_eq] at h
      have hsqrt := Real.lt_sqrt_of_sq_lt h
      rwa [Real.sqrt_sq (by norm_num)] at hsqrt
  by_cases hm8 : m < 8
  · interval_cases m <;> rw [hsq_iff] <;> norm_num
  · have hm8' : 8 ≤ m := by omega
    have hm8_real : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8'
    rw [Real.rpow_def_of_pos hbase_pos]
    have hlog_lt : Real.log (1 + 2 / (m : ℝ)) < 2 / (m : ℝ) := by
      have hu : 0 < 2 / (m : ℝ) := by positivity
      linarith [Real.log_lt_sub_one_of_pos hbase_pos (by linarith)]
    have hprod_lt : Real.log (1 + 2 / (m : ℝ)) * (((m : ℝ) + 2) / 2) < 5 / 4 := by
      have h2m : 2 / (m : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      calc
        Real.log (1 + 2 / (m : ℝ)) * (((m : ℝ) + 2) / 2)
          < (2 / (m : ℝ)) * (((m : ℝ) + 2) / 2) :=
            mul_lt_mul_of_pos_right hlog_lt (by positivity)
        _ = 1 + 2 / (m : ℝ) := by field_simp [(by linarith : (m : ℝ) ≠ 0)]
        _ ≤ 5 / 4 := by linarith
    have hexp54 : Real.exp (5 / 4) < 359 / 100 := by
      have he_lt : Real.exp 1 < 2718282 / 1000000 :=
        lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow4 : (Real.exp (5 / 4)) ^ 4 < (359 / 100 : ℝ) ^ 4 := by
        have h1 : (Real.exp (5 / 4)) ^ 4 = (Real.exp 1) ^ 5 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
        rw [h1]
        have h2 : (Real.exp 1) ^ 5 < (2718282 / 1000000 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
        exact lt_trans h2 (by norm_num)
      by_contra! hge
      exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hge 4)) hpow4
    exact lt_trans (Real.exp_lt_exp.mpr hprod_lt) hexp54

private theorem num_dim3_mid : 4 / (3 * Real.sqrt 3) < 77 / 100 := by
  have hsq : (4 / (3 * Real.sqrt 3)) ^ 2 < (77 / 100 : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt

private theorem num_dim3_inner : 1 / Real.sqrt 3 < 58 / 100 := by
  have hsq : (1 / Real.sqrt 3) ^ 2 < (58 / 100 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt

private theorem num_dim3_outer : 7 / (12 * Real.sqrt 3) < 34 / 100 := by
  have hsq : (7 / (12 * Real.sqrt 3)) ^ 2 < (34 / 100 : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt

private theorem num_ge4_sub1a : 5 / (2 * Real.sqrt (2 * Real.pi)) < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (5 / (2 * Real.sqrt (2 * Real.pi))) ^ 2 < 1 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
    linarith [Real.pi_gt_d6]
  simpa using Real.lt_sqrt_of_sq_lt hsq

private theorem num_ge4_sub2a : 25 / (9 * Real.sqrt Real.pi) < 157 / 100 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (25 / (9 * Real.sqrt Real.pi)) ^ 2 < (157 / 100 : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hpi.le, div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_d6]
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt

private theorem num_ge4_sub2b :
    50 / (9 * Real.sqrt (2 * Real.pi * Real.exp 1)) < 135 / 100 := by
  have hden : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hsq : (50 / (9 * Real.sqrt (2 * Real.pi * Real.exp 1))) ^ 2 < (135 / 100 : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hden.le, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6, Real.exp_one_gt_d9]
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt

private theorem num_ge4_sub3 :
    2 / Real.sqrt (2 * Real.pi * Real.exp 1) < 49 / 100 := by
  have hden : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hsq : (2 / Real.sqrt (2 * Real.pi * Real.exp 1)) ^ 2 < (49 / 100 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hden.le, div_lt_iff₀ hden]
    nlinarith [Real.pi_gt_d6, Real.exp_one_gt_d9]
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt

private theorem num_ge4_inner :
    (3 * Real.exp 1) / (2 * Real.sqrt (2 * Real.pi)) < 163 / 100 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : ((3 * Real.exp 1) / (2 * Real.sqrt (2 * Real.pi))) ^ 2 < (163 / 100 : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
    have he2 : (Real.exp 1) ^ 2 < (2718282 / 1000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    nlinarith [Real.pi_gt_d6]
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt

private theorem num_ge4_outer :
    (3 * (359 / 100 : ℝ)) / (2 * Real.sqrt (2 * Real.pi)) < 215 / 100 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : ((3 * (359 / 100 : ℝ)) / (2 * Real.sqrt (2 * Real.pi))) ^ 2 <
      (215 / 100 : ℝ) ^ 2 := by
    rw [div_pow, mul_pow 2, Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6]
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt

private theorem one_sub_pow_le_mul {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - a ^ n ≤ (n : ℝ) * (1 - a)
  | 0 => by simp
  | n + 1 => by
      have ih := one_sub_pow_le_mul ha0 ha1 n
      have hpow : a ^ n ≤ 1 := pow_le_one₀ ha0 ha1
      have hid : 1 - a ^ (n + 1) = (1 - a ^ n) + a ^ n * (1 - a) := by ring
      rw [hid, Nat.cast_add, Nat.cast_one]
      nlinarith

private theorem pow_sub_one_le_mul {b : ℝ} (hb : 1 ≤ b) :
    ∀ k : ℕ, b ^ (k + 1) - 1 ≤ ((k + 1 : ℕ) : ℝ) * (b - 1) * b ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := pow_sub_one_le_mul hb k
      have hb_pos : 0 ≤ b := by linarith
      have hpow1 : 1 ≤ b ^ (k + 1) := one_le_pow₀ hb
      have hid : b ^ (k + 2) - 1 = b * (b ^ (k + 1) - 1) + (b - 1) := by ring
      have hmul : b * (b ^ (k + 1) - 1) ≤ ((k + 1 : ℕ) : ℝ) * (b - 1) * b ^ (k + 1) := by
        calc
          b * (b ^ (k + 1) - 1) ≤ b * (((k + 1 : ℕ) : ℝ) * (b - 1) * b ^ k) :=
            mul_le_mul_of_nonneg_left ih hb_pos
          _ = ((k + 1 : ℕ) : ℝ) * (b - 1) * b ^ (k + 1) := by rw [pow_succ]; ring
      have hexpand : ((k + 1 + 1 : ℕ) : ℝ) * (b - 1) * b ^ (k + 1) =
          ((k + 1 : ℕ) : ℝ) * (b - 1) * b ^ (k + 1) + (b - 1) * b ^ (k + 1) := by
        push_cast; ring
      rw [hid, hexpand]
      nlinarith

private theorem volume_zero_union_sphere_eq_zero {n : ℕ} (hn : 0 < n) :
    (volume : Measure (Euc n)) (({0} : Set (Euc n)) ∪ Metric.sphere (0 : Euc n) 1) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply measure_union_null (measure_singleton 0)
  have hsub : Metric.sphere (0 : Euc n) 1 ⊆
      Metric.closedBall (0 : Euc n) 1 \ Metric.ball (0 : Euc n) 1 := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hx]
    · rw [Metric.mem_ball, dist_zero_right, hx]; exact lt_irrefl 1
  apply measure_mono_null hsub
  rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball, tsub_self]

private theorem volume_ball_eq_ofReal_omega {n : ℕ} (hn : 0 < n) (x : Euc n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (omega_n n * r ^ n) := by
  rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  exact congrArg ENNReal.ofReal (volume_real_ball_eq_omega_n hn x hr)

private theorem volume_ball_norm_pow_le {n : ℕ} (hn : 0 < n) {W : ℝ} (hW : 0 < W) :
    (volume : Measure (Euc n)) {x : Euc n | omega_n n * ‖x‖ ^ n < W} ≤ ENNReal.ofReal W := by
  have hom : 0 < omega_n n := omega_n_pos n
  let R : ℝ := (W / omega_n n) ^ (1 / (n : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hW hom) _
  have hRn : R ^ n = W / omega_n n := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hW hom).le,
      one_div_mul_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  have hsub : {x : Euc n | omega_n n * ‖x‖ ^ n < W} ⊆ Metric.ball (0 : Euc n) R := by
    intro x hx
    change omega_n n * ‖x‖ ^ n < W at hx
    rw [Metric.mem_ball, dist_zero_right]
    have hpow_lt : ‖x‖ ^ n < R ^ n := by
      rw [hRn, lt_div_iff₀ hom]
      linarith
    by_contra! hge
    exact (not_lt_of_ge (pow_le_pow_left₀ hR_pos.le hge n)) hpow_lt
  calc
    volume {x : Euc n | omega_n n * ‖x‖ ^ n < W}
      ≤ volume (Metric.ball (0 : Euc n) R) := measure_mono hsub
    _ = ENNReal.ofReal (omega_n n * R ^ n) := volume_ball_eq_ofReal_omega hn 0 hR_pos
    _ = ENNReal.ofReal W := by rw [hRn, mul_div_cancel₀ _ hom.ne']

private theorem volume_inner_shell_le {n : ℕ} (hn : 0 < n) {δ : ℝ} (_hδ : 0 < δ) :
    (volume : Measure (Euc n)) {x : Euc n | 1 - δ < ‖x‖ ∧ ‖x‖ < 1} ≤
      ENNReal.ofReal ((n : ℝ) * omega_n n * δ) := by
  have hom : 0 < omega_n n := omega_n_pos n
  let a : ℝ := max 0 (1 - δ)
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a < 1 := max_lt zero_lt_one (by linarith)
  have h1ma : 1 - a ≤ δ := by
    dsimp [a]
    linarith [le_max_right (0 : ℝ) (1 - δ)]
  have hsub : {x : Euc n | 1 - δ < ‖x‖ ∧ ‖x‖ < 1} ⊆
      Metric.ball (0 : Euc n) 1 \ Metric.ball (0 : Euc n) a := by
    intro x ⟨hx_lo, hx_hi⟩
    refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hx_hi, ?_⟩
    simp only [Metric.mem_ball, dist_zero_right, not_lt]
    exact max_le (norm_nonneg x) hx_lo.le
  rcases ha0.eq_or_lt with ha_eq | ha_pos
  · have hball0 : Metric.ball (0 : Euc n) a = ∅ := by simp [← ha_eq]
    have hδ1 : 1 ≤ δ := by
      have : 1 - δ ≤ 0 := (le_max_right 0 (1 - δ)).trans ha_eq.symm.le
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc
      volume {x : Euc n | 1 - δ < ‖x‖ ∧ ‖x‖ < 1}
        ≤ volume (Metric.ball (0 : Euc n) 1) := by
            simpa [hball0] using measure_mono hsub
      _ = ENNReal.ofReal (omega_n n * 1 ^ n) := volume_ball_eq_ofReal_omega hn 0 one_pos
      _ ≤ ENNReal.ofReal ((n : ℝ) * omega_n n * δ) := by
            rw [one_pow, mul_one]
            apply ENNReal.ofReal_le_ofReal
            have h1 : (1 : ℝ) ≤ (n : ℝ) * δ := by nlinarith
            have hmul := mul_le_mul_of_nonneg_left h1 hom.le
            linarith
  · calc
      volume {x : Euc n | 1 - δ < ‖x‖ ∧ ‖x‖ < 1}
        ≤ volume (Metric.ball (0 : Euc n) 1 \ Metric.ball (0 : Euc n) a) := measure_mono hsub
      _ = volume (Metric.ball (0 : Euc n) 1) - volume (Metric.ball (0 : Euc n) a) :=
            measure_sdiff (Metric.ball_subset_ball ha1.le)
              measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
      _ = ENNReal.ofReal (omega_n n * 1 ^ n) - ENNReal.ofReal (omega_n n * a ^ n) := by
            rw [volume_ball_eq_ofReal_omega hn 0 one_pos, volume_ball_eq_ofReal_omega hn 0 ha_pos]
      _ = ENNReal.ofReal (omega_n n * (1 - a ^ n)) := by
            rw [← ENNReal.ofReal_sub _ (by positivity)]
            ring_nf
      _ ≤ ENNReal.ofReal ((n : ℝ) * omega_n n * δ) := by
            apply ENNReal.ofReal_le_ofReal
            have hpow := one_sub_pow_le_mul ha0 ha1.le n
            have hmul1 := mul_le_mul_of_nonneg_left hpow hom.le
            have hmul2 := mul_le_mul_of_nonneg_left h1ma (mul_nonneg (Nat.cast_nonneg n) hom.le)
            linarith

private theorem volume_outer_shell_le {n : ℕ} (hn : 0 < n) {W : ℝ} (hW : 0 < W) :
    (volume : Measure (Euc n)) {x : Euc n | 1 < ‖x‖ ∧ omega_n n * (‖x‖ ^ n - 1) < W} ≤
      ENNReal.ofReal W := by
  have hom : 0 < omega_n n := omega_n_pos n
  have hbase_pos : 0 < 1 + W / omega_n n := by positivity
  let R : ℝ := (1 + W / omega_n n) ^ (1 / (n : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hbase_pos _
  have hRn : R ^ n = 1 + W / omega_n n := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
      one_div_mul_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  have hR_gt1 : 1 < R := by
    by_contra! hle
    have h1 : R ^ n ≤ 1 := pow_le_one₀ hR_pos.le hle
    have h2 : 0 < W / omega_n n := div_pos hW hom
    linarith
  have hsub : {x : Euc n | 1 < ‖x‖ ∧ omega_n n * (‖x‖ ^ n - 1) < W} ⊆
      Metric.ball (0 : Euc n) R \ Metric.ball (0 : Euc n) 1 := by
    intro x ⟨hx1, hxW⟩
    refine ⟨?_, by simp [Metric.mem_ball, dist_zero_right, not_lt, hx1.le]⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hpow_lt : ‖x‖ ^ n < R ^ n := by
      rw [hRn]
      have hdiv : ‖x‖ ^ n - 1 < W / omega_n n := (lt_div_iff₀ hom).mpr (by linarith)
      linarith
    by_contra! hge
    exact (not_lt_of_ge (pow_le_pow_left₀ hR_pos.le hge n)) hpow_lt
  calc
    volume {x : Euc n | 1 < ‖x‖ ∧ omega_n n * (‖x‖ ^ n - 1) < W}
      ≤ volume (Metric.ball (0 : Euc n) R \ Metric.ball (0 : Euc n) 1) := measure_mono hsub
    _ = volume (Metric.ball (0 : Euc n) R) - volume (Metric.ball (0 : Euc n) 1) :=
          measure_sdiff (Metric.ball_subset_ball hR_gt1.le)
            measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
    _ = ENNReal.ofReal (omega_n n * R ^ n) - ENNReal.ofReal (omega_n n * 1 ^ n) := by
          rw [volume_ball_eq_ofReal_omega hn 0 hR_pos, volume_ball_eq_ofReal_omega hn 0 one_pos]
    _ = ENNReal.ofReal W := by
          rw [← ENNReal.ofReal_sub _ (by positivity), hRn]
          congr 1
          field_simp [hom.ne']
          ring

/-- Pointwise extraction of a witnessing radius `r > |ρ - 1|` in `ℝ` from
`ENNReal.ofReal b < ambientSphereMaximal n x` (`x ≠ 0`). -/
private theorem exists_radius_of_lt_ambientSphereMaximal {n : ℕ} (hn : 0 < n)
    {x : Euc n} (hx0 : x ≠ 0) {b : ℝ} (hb : 0 < b)
    (hlt : ENNReal.ofReal b < ambientSphereMaximal n x) :
    ∃ r : ℝ, |‖x‖ - 1| < r ∧
      b / (sphereMeasure n).real Set.univ <
        ((sphereMeasure n).real (sphereCap (unitRadial hx0) ((‖x‖ ^ 2 + 1 - r ^ 2) / (2 * ‖x‖))) /
          (sphereMeasure n).real Set.univ) / (omega_n n * r ^ n) := by
  set ρ := ‖x‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hx0
  have hx_eq : x = ρ • (unitRadial hx0 : Euc n) := by
    dsimp [unitRadial, ρ]
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  unfold ambientSphereMaximal at hlt
  simp only [lt_iSup_iff] at hlt
  obtain ⟨r, hr, hr_lt⟩ := hlt
  have hcap_eq : {y : Sph n | (y : Euc n) ∈ Metric.ball x r} =
      sphereCap (unitRadial hx0) ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)) := by
    conv_lhs => rw [hx_eq]
    exact ball_inter_sphere_eq_cap (unitRadial hx0) hρ hr
  rw [hcap_eq] at hr_lt
  have hvol_ball : volume (Metric.ball x r) = ENNReal.ofReal (omega_n n * r ^ n) :=
    volume_ball_eq_ofReal_omega hn x hr
  have hvol_pos : 0 < omega_n n * r ^ n := mul_pos (omega_n_pos n) (pow_pos hr n)
  have hcap_fin : sphereMeasure n (sphereCap (unitRadial hx0) ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ))) =
      ENNReal.ofReal ((sphereMeasure n).real
        (sphereCap (unitRadial hx0) ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)))) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hvol_ball, hcap_fin, ← ENNReal.ofReal_inv_of_pos hvol_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le)] at hr_lt
  have hb_lt : b < (omega_n n * r ^ n)⁻¹ *
      (sphereMeasure n).real (sphereCap (unitRadial hx0) ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ))) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.le).mp hr_lt
  have hr_gt_delta : |ρ - 1| < r := by
    by_contra! hle
    have hh₀_ge1 : 1 ≤ (ρ ^ 2 + 1 - r ^ 2) / (2 * ρ) := by
      rw [one_le_div (by positivity)]
      have hsq : r ^ 2 ≤ (ρ - 1) ^ 2 := by
        rw [← sq_abs (ρ - 1)]
        exact pow_le_pow_left₀ hr.le hle 2
      linarith
    rw [sphereCap_eq_empty_of_one_le (unitRadial hx0) hh₀_ge1, measureReal_empty, mul_zero] at hb_lt
    linarith
  have huniv_pos : 0 < (sphereMeasure n).real Set.univ := by
    rw [sphereMeasure_real_univ hn]
    exact mul_pos (by exact_mod_cast hn) (omega_n_pos n)
  refine ⟨r, hr_gt_delta, ?_⟩
  have hdiv := div_lt_div_of_pos_right hb_lt huniv_pos
  refine hdiv.trans_eq ?_
  field_simp [hvol_pos.ne', huniv_pos.ne']

/-- **Archimedes Hat-Box Ambient Sphere Bound (`n = 3`, `< 211 / 100`):**
In ambient dimension `n = 3`, the Euclidean-ball maximal operator of spherical surface measure
satisfies the weak-`(1,1)` bound `(211 / 100) * σ(S²)`. -/
theorem sphere_surface_ambient_weak_bound_dim3 :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    ∀ (b : ℝ), 0 < b →
      ENNReal.ofReal b * volume {x : EuclideanSpace ℝ (Fin 3) |
          ENNReal.ofReal b < ⨆ r : ℝ, ⨆ _ : 0 < r,
            (volume (Metric.ball x r))⁻¹ *
              σ {y : S | (y : EuclideanSpace ℝ (Fin 3)) ∈ Metric.ball x r}}
        ≤ ENNReal.ofReal (211 / 100 : ℝ) * σ Set.univ := by
  intro S σ b hb
  have huniv_pos : 0 < (sphereMeasure 3).real Set.univ := by
    rw [sphereMeasure_real_univ (by norm_num)]
    exact mul_pos (by norm_num) (omega_n_pos 3)
  let M3 : ℝ := (sphereMeasure 3).real Set.univ
  let β : ℝ := b / M3
  have hβ : 0 < β := div_pos hb huniv_pos
  have hb_eq : b = M3 * β := by dsimp [β]; rw [mul_div_cancel₀ _ huniv_pos.ne']
  have hom3 : 0 < omega_n 3 := omega_n_pos 3
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let E0 : Set (Euc 3) := ({0} : Set (Euc 3)) ∪ Metric.sphere (0 : Euc 3) 1
  let E_ball : Set (Euc 3) := {x : Euc 3 | omega_n 3 * ‖x‖ ^ 3 < (119 / 100) / β}
  let δ_in : ℝ := 1 / (3 * Real.sqrt 3 * omega_n 3 * β)
  let E_in : Set (Euc 3) := {x : Euc 3 | 1 - δ_in < ‖x‖ ∧ ‖x‖ < 1}
  let E_out : Set (Euc 3) := {x : Euc 3 | 1 < ‖x‖ ∧ omega_n 3 * (‖x‖ ^ 3 - 1) < (34 / 100) / β}
  have hsub : {x : Euc 3 | ENNReal.ofReal b < ambientSphereMaximal 3 x} ⊆
      E0 ∪ (E_ball ∪ (E_in ∪ E_out)) := by
    intro x hx
    by_cases hxE0 : x ∈ E0
    · exact Or.inl hxE0
    apply Or.inr
    have hx0 : x ≠ 0 := fun h => hxE0 (Or.inl h)
    have hx1 : ‖x‖ ≠ 1 := by
      intro h; apply hxE0; right; rw [Metric.mem_sphere, dist_zero_right]; exact h
    obtain ⟨r, hr_delta, hβ_lt⟩ :=
      exists_radius_of_lt_ambientSphereMaximal (by norm_num) hx0 hb hx
    set ρ := ‖x‖
    set θ := unitRadial hx0
    have hρ : 0 < ρ := norm_pos_iff.mpr hx0
    change β < ((sphereMeasure 3).real (sphereCap θ ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ))) / M3) /
      (omega_n 3 * r ^ 3) at hβ_lt
    have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg _) hr_delta
    rcases le_or_gt ρ r with hρ_le_r | hr_lt_ρ
    · apply Or.inl
      change omega_n 3 * ρ ^ 3 < (119 / 100) / β
      have hcap_le1 : (sphereMeasure 3).real (sphereCap θ ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ))) / M3 ≤ 1 := by
        rw [div_le_one huniv_pos]
        exact measureReal_mono (subset_univ _)
      have hpow_le : ρ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hρ.le hρ_le_r 3
      have hβ1 : β < 1 / (omega_n 3 * ρ ^ 3) := by
        calc
          β < 1 / (omega_n 3 * r ^ 3) :=
              lt_of_lt_of_le hβ_lt (div_le_div_of_nonneg_right hcap_le1 (by positivity))
          _ ≤ 1 / (omega_n 3 * ρ ^ 3) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hpow_le hom3.le)
      rw [lt_div_iff₀ (by positivity)] at hβ1
      rw [lt_div_iff₀ hβ]
      linarith
    · let h₀ := (ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)
      have hρ_gt_half : 1 / 2 < ρ := by
        have h1 : 1 - ρ ≤ |ρ - 1| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith
      have hh₀_pos : 0 < h₀ := by
        dsimp [h₀]
        rw [div_pos_iff_of_pos_right (by positivity)]
        nlinarith [sq_lt_sq' (by linarith) hr_lt_ρ]
      have hh₀_lt1 : h₀ < 1 := by
        dsimp [h₀]
        rw [div_lt_one (by positivity)]
        have hsq : (ρ - 1) ^ 2 < r ^ 2 := by
          rw [← sq_abs]
          exact sq_lt_sq' (by linarith [abs_nonneg (ρ - 1)]) hr_delta
        linarith
      have hhat := sphereMeasure_real_cap_dim3 θ hh₀_pos hh₀_lt1
      have hcap_ratio : (sphereMeasure 3).real (sphereCap θ h₀) / M3 =
          (r ^ 2 - |ρ - 1| ^ 2) / (4 * ρ) := by
        dsimp [M3, h₀] at hhat ⊢
        rw [hhat, mul_div_cancel_right₀ _ huniv_pos.ne', sq_abs]
        field_simp [hρ.ne']
        ring
      have hδ_pos : 0 < |ρ - 1| := abs_pos.mpr (sub_ne_zero.mpr hx1)
      have h41 : β < 1 / (6 * Real.sqrt 3 * omega_n 3 * ρ * |ρ - 1|) := by
        let u : ℝ := r / |ρ - 1|
        have hu_pos : 0 < u := div_pos hr_pos hδ_pos
        have hrew : ((r ^ 2 - |ρ - 1| ^ 2) / (4 * ρ)) / (omega_n 3 * r ^ 3) =
            ((u ^ 2 - 1) / u ^ 3) / (4 * omega_n 3 * ρ * |ρ - 1|) := by
          dsimp [u]
          field_simp [hρ.ne', hδ_pos.ne', hr_pos.ne', hom3.ne']
        have hle_opt := div_le_div_of_nonneg_right (hatbox_cubic_le hu_pos)
          (by positivity : 0 ≤ 4 * omega_n 3 * ρ * |ρ - 1|)
        have hβ_eq : (sphereMeasure 3).real (sphereCap θ ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ))) / M3 =
            (r ^ 2 - |ρ - 1| ^ 2) / (4 * ρ) := hcap_ratio
        calc
          β < ((r ^ 2 - |ρ - 1| ^ 2) / (4 * ρ)) / (omega_n 3 * r ^ 3) := by
                rwa [hβ_eq] at hβ_lt
          _ ≤ (2 / (3 * Real.sqrt 3)) / (4 * omega_n 3 * ρ * |ρ - 1|) := by
                rw [hrew]; exact hle_opt
          _ = 1 / (6 * Real.sqrt 3 * omega_n 3 * ρ * |ρ - 1|) := by
                field_simp [hs3.ne', hom3.ne', hρ.ne', hδ_pos.ne']
                ring
      rcases lt_or_gt_of_ne hx1 with hρ_lt1 | hρ_gt1
      · apply Or.inr; apply Or.inl
        refine ⟨?_, hρ_lt1⟩
        have habs : |ρ - 1| = 1 - ρ := by rw [abs_sub_comm, abs_of_pos (by linarith)]
        rw [habs] at h41
        have h1 : (6 * Real.sqrt 3 * omega_n 3 * ρ * β) * (1 - ρ) < 1 := by
          rw [lt_div_iff₀ (by positivity)] at h41
          linarith
        have h2 : (3 * Real.sqrt 3 * omega_n 3 * β) * (1 - ρ) < 1 := by
          have hc_pos : 0 < 3 * Real.sqrt 3 * omega_n 3 * β := by positivity
          have hle : (3 * Real.sqrt 3 * omega_n 3 * β) * 1 ≤
              (3 * Real.sqrt 3 * omega_n 3 * β) * (2 * ρ) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
          have heq6 : (3 * Real.sqrt 3 * omega_n 3 * β) * (2 * ρ) =
              6 * Real.sqrt 3 * omega_n 3 * ρ * β := by ring
          have hle' : 3 * Real.sqrt 3 * omega_n 3 * β ≤
              6 * Real.sqrt 3 * omega_n 3 * ρ * β := by linarith
          have hmul := mul_le_mul_of_nonneg_right hle' (by linarith : 0 ≤ 1 - ρ)
          linarith
        have h3 : 1 - ρ < δ_in := by
          dsimp [δ_in]
          rw [lt_div_iff₀ (by positivity)]
          linarith
        linarith
      · rcases lt_or_ge ρ 2 with hρ_lt2 | hρ_ge2
        · apply Or.inr; apply Or.inr
          refine ⟨hρ_gt1, ?_⟩
          have habs : |ρ - 1| = ρ - 1 := abs_of_pos (by linarith)
          rw [habs] at h41
          have hprod : ρ * (ρ - 1) < 1 / (6 * Real.sqrt 3 * omega_n 3 * β) := by
            rw [lt_div_iff₀ (by positivity)] at h41 ⊢
            linarith
          have hquad : ρ ^ 2 + ρ + 1 ≤ (7 / 2 : ℝ) * ρ := by
            have : (2 * ρ - 1) * (ρ - 2) ≤ 0 := by nlinarith
            linarith
          have hcube : ρ ^ 3 - 1 ≤ (7 / 2 : ℝ) * (ρ * (ρ - 1)) := by
            have hid : ρ ^ 3 - 1 = (ρ - 1) * (ρ ^ 2 + ρ + 1) := by ring
            have hmul := mul_le_mul_of_nonneg_left hquad (by linarith : 0 ≤ ρ - 1)
            linarith
          calc
            omega_n 3 * (ρ ^ 3 - 1)
              ≤ omega_n 3 * ((7 / 2 : ℝ) * (ρ * (ρ - 1))) :=
                  mul_le_mul_of_nonneg_left hcube hom3.le
            _ < omega_n 3 * ((7 / 2 : ℝ) * (1 / (6 * Real.sqrt 3 * omega_n 3 * β))) :=
                  mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hprod (by norm_num)) hom3
            _ = (7 / (12 * Real.sqrt 3)) / β := by
                  field_simp [hom3.ne', hs3.ne', hβ.ne']
                  ring
            _ < (34 / 100) / β := div_lt_div_of_pos_right num_dim3_outer hβ
        · apply Or.inl
          change omega_n 3 * ρ ^ 3 < (119 / 100) / β
          rcases le_or_gt ρ 4 with hρ_le4 | hρ_gt4
          · have habs : |ρ - 1| = ρ - 1 := abs_of_pos (by linarith)
            rw [habs] at h41
            have hge_half : ρ / 2 ≤ ρ - 1 := by linarith
            have hden_le : 6 * Real.sqrt 3 * omega_n 3 * ρ * (ρ / 2) ≤
                6 * Real.sqrt 3 * omega_n 3 * ρ * (ρ - 1) := by
              gcongr
            have hβ_mid : β < (4 / (3 * Real.sqrt 3)) / (omega_n 3 * ρ ^ 3) := by
              calc
                β < 1 / (6 * Real.sqrt 3 * omega_n 3 * ρ * (ρ / 2)) :=
                    lt_of_lt_of_le h41 (one_div_le_one_div_of_le (by positivity) hden_le)
                _ = (ρ / (3 * Real.sqrt 3)) / (omega_n 3 * ρ ^ 3) := by
                    field_simp [hs3.ne', hom3.ne', hρ.ne']
                    ring
                _ ≤ (4 / (3 * Real.sqrt 3)) / (omega_n 3 * ρ ^ 3) := by
                    gcongr
            have h77 : (4 / (3 * Real.sqrt 3)) < 119 / 100 :=
              lt_trans num_dim3_mid (by norm_num)
            have hβ_119 : β < (119 / 100) / (omega_n 3 * ρ ^ 3) :=
              lt_trans hβ_mid (div_lt_div_of_pos_right h77 (by positivity))
            rw [lt_div_iff₀ (by positivity)] at hβ_119
            rw [lt_div_iff₀ hβ]
            linarith
          · have hr_gt : (3 / 4 : ℝ) * ρ < r := by
              have habs : |ρ - 1| = ρ - 1 := abs_of_pos (by linarith)
              linarith
            have hcap_half : (sphereMeasure 3).real (sphereCap θ h₀) / M3 ≤ 1 / 2 := by
              rw [div_le_iff₀ huniv_pos]
              have h := sphereMeasure_real_cap_le_half (by norm_num) θ hh₀_pos.le
              linarith
            have hpow_gt : ((3 / 4 : ℝ) * ρ) ^ 3 < r ^ 3 :=
              pow_lt_pow_left₀ hr_gt (by positivity) (by norm_num)
            have hβ_far : β < (119 / 100) / (omega_n 3 * ρ ^ 3) := by
              calc
                β < (1 / 2) / (omega_n 3 * r ^ 3) :=
                    lt_of_lt_of_le hβ_lt (div_le_div_of_nonneg_right hcap_half (by positivity))
                _ < (1 / 2) / (omega_n 3 * ((3 / 4 : ℝ) * ρ) ^ 3) :=
                    div_lt_div_of_pos_left (by norm_num) (by positivity)
                      (mul_lt_mul_of_pos_left hpow_gt hom3)
                _ = (32 / 27 : ℝ) / (omega_n 3 * ρ ^ 3) := by
                    field_simp [hom3.ne', hρ.ne']
                    ring
                _ < (119 / 100) / (omega_n 3 * ρ ^ 3) :=
                    div_lt_div_of_pos_right (by norm_num) (by positivity)
            rw [lt_div_iff₀ (by positivity)] at hβ_far
            rw [lt_div_iff₀ hβ]
            linarith
  have hvol_E0 : volume E0 = 0 := volume_zero_union_sphere_eq_zero (by norm_num)
  have hvol_ball : volume E_ball ≤ ENNReal.ofReal ((119 / 100) / β) :=
    volume_ball_norm_pow_le (by norm_num) (by positivity)
  have hvol_in : volume E_in ≤ ENNReal.ofReal ((58 / 100) / β) := by
    refine (volume_inner_shell_le (by norm_num) (by dsimp [δ_in]; positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have heq : ((3 : ℕ) : ℝ) * omega_n 3 * δ_in = (1 / Real.sqrt 3) / β := by
      dsimp [δ_in]
      field_simp [hs3.ne', hom3.ne', hβ.ne']
    rw [heq]
    exact (div_lt_div_of_pos_right num_dim3_inner hβ).le
  have hvol_out : volume E_out ≤ ENNReal.ofReal ((34 / 100) / β) :=
    volume_outer_shell_le (by norm_num) (by positivity)
  have hvol_total : volume {x : Euc 3 | ENNReal.ofReal b < ambientSphereMaximal 3 x} ≤
      ENNReal.ofReal ((211 / 100) / β) := by
    calc
      volume {x : Euc 3 | ENNReal.ofReal b < ambientSphereMaximal 3 x}
        ≤ volume (E0 ∪ (E_ball ∪ (E_in ∪ E_out))) := measure_mono hsub
      _ ≤ volume E0 + volume (E_ball ∪ (E_in ∪ E_out)) := measure_union_le _ _
      _ ≤ volume E0 + (volume E_ball + volume (E_in ∪ E_out)) :=
            add_le_add_right (measure_union_le _ _) _
      _ ≤ 0 + (volume E_ball + (volume E_in + volume E_out)) := by
            rw [hvol_E0]
            gcongr
            exact measure_union_le _ _
      _ ≤ ENNReal.ofReal ((119 / 100) / β) +
            (ENNReal.ofReal ((58 / 100) / β) + ENNReal.ofReal ((34 / 100) / β)) := by
            rw [zero_add]; gcongr
      _ = ENNReal.ofReal ((211 / 100) / β) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  have hσ_eq : σ Set.univ = ENNReal.ofReal M3 :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  change ENNReal.ofReal b * volume {x : Euc 3 | ENNReal.ofReal b < ambientSphereMaximal 3 x} ≤
    ENNReal.ofReal (211 / 100) * σ Set.univ
  calc
    ENNReal.ofReal b * volume {x : Euc 3 | ENNReal.ofReal b < ambientSphereMaximal 3 x}
      ≤ ENNReal.ofReal b * ENNReal.ofReal ((211 / 100) / β) :=
          mul_le_mul_of_nonneg_left hvol_total bot_le
    _ = ENNReal.ofReal (b * ((211 / 100) / β)) := (ENNReal.ofReal_mul hb.le).symm
    _ = ENNReal.ofReal ((211 / 100) * M3) := by
          congr 1; rw [hb_eq]; field_simp [hβ.ne']
    _ = ENNReal.ofReal (211 / 100) * σ Set.univ := by
          rw [hσ_eq, ENNReal.ofReal_mul (by norm_num)]

/-! ### Modular Radial Sub-Regime Lemmas for `n ≥ 4` (`§4.1` Part B) -/

private theorem rpow_sq_div_half (m : ℕ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    (r ^ 2 / ρ ^ 2) ^ ((m : ℝ) / 2) = (r / ρ) ^ m := by
  have hpos : 0 ≤ r / ρ := div_nonneg hr.le hρ.le
  rw [← div_pow, ← Real.rpow_natCast (r / ρ) 2, ← Real.rpow_mul hpos]
  have hex : (2 : ℕ) * ((m : ℝ) / 2) = (m : ℝ) := by push_cast; ring
  rw [hex, Real.rpow_natCast]

/-- Gaussian tail bound used in Sub-regimes 2b and 3:
when `(ρ² - r² - 1)² > δ²`, the cap ratio divided by `r^{m+1}` is strictly below
`((4 * ρ²) / (√(2πe) * m * δ)) / ρ^{m+1}`. -/
private theorem ge4_gaussian_tail {m : ℕ} (hm : 3 ≤ m) {ρ r δ h₀ : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hδ : 0 < δ) (hh₀_pos : 0 < h₀)
    (h1mh₀_pos : 0 < 1 - h₀ ^ 2) (hinv_h₀ : 1 / h₀ < 2 * ρ)
    (hid1 : 1 - h₀ ^ 2 = (r ^ 2 / ρ ^ 2) * (1 - (ρ ^ 2 - r ^ 2 - 1) ^ 2 / (4 * r ^ 2)))
    (hnum_sq : δ ^ 2 < (ρ ^ 2 - r ^ 2 - 1) ^ 2) :
    (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) /
        (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1)) <
      ((4 * ρ ^ 2) / (Real.sqrt (2 * Real.pi * Real.exp 1) * (m : ℝ) * δ)) / ρ ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1mh₀_exp : 1 - h₀ ^ 2 ≤ (r ^ 2 / ρ ^ 2) * Real.exp (-δ ^ 2 / (4 * r ^ 2)) := by
    rw [hid1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hq : δ ^ 2 / (4 * r ^ 2) < (ρ ^ 2 - r ^ 2 - 1) ^ 2 / (4 * r ^ 2) :=
      div_lt_div_of_pos_right hnum_sq (by positivity)
    have hexp_le : 1 - δ ^ 2 / (4 * r ^ 2) ≤ Real.exp (-δ ^ 2 / (4 * r ^ 2)) := by
      rw [neg_div]
      linarith [Real.add_one_le_exp (-(δ ^ 2 / (4 * r ^ 2)))]
    linarith
  have hrpow_exp : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) ≤
      (r / ρ) ^ m * Real.exp (-((m : ℝ) * δ ^ 2 / 8) * (1 / r) ^ 2) := by
    calc
      (1 - h₀ ^ 2) ^ ((m : ℝ) / 2)
        ≤ ((r ^ 2 / ρ ^ 2) * Real.exp (-δ ^ 2 / (4 * r ^ 2))) ^ ((m : ℝ) / 2) :=
          Real.rpow_le_rpow h1mh₀_pos.le h1mh₀_exp (by positivity)
      _ = (r ^ 2 / ρ ^ 2) ^ ((m : ℝ) / 2) *
            (Real.exp (-δ ^ 2 / (4 * r ^ 2))) ^ ((m : ℝ) / 2) :=
          Real.mul_rpow (by positivity) (Real.exp_pos _).le
      _ = (r / ρ) ^ m * Real.exp (-((m : ℝ) * δ ^ 2 / 8) * (1 / r) ^ 2) := by
          rw [rpow_sq_div_half m hr hρ, ← Real.exp_mul]
          congr 2; field_simp [hr.ne']; ring
  have hv_opt := mul_exp_neg_sq_le (v := 1 / r) (c := (m : ℝ) * δ ^ 2 / 8)
    (by positivity) (by positivity)
  have h1 : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ (m + 1) ≤
      (1 / ρ ^ m) * (1 / Real.sqrt (2 * Real.exp 1 * ((m : ℝ) * δ ^ 2 / 8))) := by
    calc
      (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ (m + 1)
        ≤ ((r / ρ) ^ m * Real.exp (-((m : ℝ) * δ ^ 2 / 8) * (1 / r) ^ 2)) / (r ^ m * r) := by
            rw [pow_succ]; exact div_le_div_of_nonneg_right hrpow_exp (by positivity)
      _ = (1 / ρ ^ m) * ((1 / r) * Real.exp (-((m : ℝ) * δ ^ 2 / 8) * (1 / r) ^ 2)) := by
            rw [div_pow]; field_simp [hr.ne', hρ.ne']
      _ ≤ (1 / ρ ^ m) * (1 / Real.sqrt (2 * Real.exp 1 * ((m : ℝ) * δ ^ 2 / 8))) :=
            mul_le_mul_of_nonneg_left hv_opt (by positivity)
  have h3 : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) /
      (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1)) =
      ((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ (m + 1)) *
        ((1 / h₀) / Real.sqrt (2 * Real.pi * (m : ℝ))) := by
    field_simp [hh₀_pos.ne', hr.ne']
  rw [h3]
  calc
    ((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ (m + 1)) *
        ((1 / h₀) / Real.sqrt (2 * Real.pi * (m : ℝ)))
      < ((1 / ρ ^ m) * (1 / Real.sqrt (2 * Real.exp 1 * ((m : ℝ) * δ ^ 2 / 8)))) *
          ((2 * ρ) / Real.sqrt (2 * Real.pi * (m : ℝ))) := by
          exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1
            (div_lt_div_of_pos_right hinv_h₀ (Real.sqrt_pos.mpr (by positivity)))
            (by positivity) (by positivity)
    _ = ((4 * ρ ^ 2) / (Real.sqrt (2 * Real.pi * Real.exp 1) * (m : ℝ) * δ)) / ρ ^ (m + 1) := by
          rw [pow_succ ρ m]
          let A := Real.sqrt (2 * Real.exp 1 * ((m : ℝ) * δ ^ 2 / 8))
          let B := Real.sqrt (2 * Real.pi * (m : ℝ))
          let C := Real.sqrt (2 * Real.pi * Real.exp 1) * (m : ℝ) * δ
          have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
          have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
          have hC : 0 < C := by dsimp [C]; positivity
          have hAB : A * B = C / 2 := by
            dsimp [A, B, C]
            rw [← Real.sqrt_mul (by positivity)]
            have harg : (2 * Real.exp 1 * ((m : ℝ) * δ ^ 2 / 8)) * (2 * Real.pi * (m : ℝ)) =
                (2 * Real.pi * Real.exp 1) * (((m : ℝ) * δ / 2) ^ 2) := by ring
            rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
            ring
          change ((1 / ρ ^ m) * (1 / A)) * ((2 * ρ) / B) = ((4 * ρ ^ 2) / C) / (ρ ^ m * ρ)
          have hrew1 : ((1 / ρ ^ m) * (1 / A)) * ((2 * ρ) / B) =
              (2 * ρ) / (ρ ^ m * (A * B)) := by
            field_simp [hρ.ne', hA.ne', hB.ne']
          rw [hrew1, hAB]
          field_simp [hρ.ne', hC.ne']
          ring

/-- Sub-regime 1a (`5 / 3 ≤ ρ`, `1 ≤ √m * h₀`). -/
private theorem ge4_subregime1a {m : ℕ} (hm : 3 ≤ m) {ρ r h₀ : ℝ}
    (hρ53 : 5 / 3 ≤ ρ) (hr : 0 < r) (hr_delta : |ρ - 1| < r)
    (_hh₀_pos : 0 < h₀) (_h1mh₀_pos : 0 < 1 - h₀ ^ 2)
    (hrpow_le : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) ≤ (r / ρ) ^ m)
    (hmh₀_ge1 : 1 ≤ Real.sqrt (m : ℝ) * h₀) :
    (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) /
        (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1)) <
      (157 / 100) / ρ ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by linarith
  have hs2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hr_gt25 : (2 / 5 : ℝ) * ρ < r := by
    have habs : |ρ - 1| = ρ - 1 := abs_of_pos (by linarith)
    linarith
  have hρr_lt : ρ / r < 5 / 2 := by
    rw [div_lt_div_iff₀ hr (by norm_num)]
    linarith
  have hden_ge : Real.sqrt (2 * Real.pi) ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ := by
    have hsplit : Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ =
        Real.sqrt (2 * Real.pi) * (Real.sqrt (m : ℝ) * h₀) := by
      rw [Real.sqrt_mul (by positivity), mul_assoc]
    rw [hsplit]
    exact le_mul_of_one_le_right hs2pi.le hmh₀_ge1
  calc
    (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1))
      ≤ (r / ρ) ^ m / (Real.sqrt (2 * Real.pi) * r ^ (m + 1)) := by
          apply div_le_div₀ (by positivity) hrpow_le (by positivity)
          exact mul_le_mul_of_nonneg_right hden_ge (by positivity)
    _ = ((ρ / r) / Real.sqrt (2 * Real.pi)) / ρ ^ (m + 1) := by
          rw [pow_succ r m, pow_succ ρ m, div_pow]
          field_simp [hr.ne', hρ.ne', hs2pi.ne']
    _ < (5 / (2 * Real.sqrt (2 * Real.pi))) / ρ ^ (m + 1) := by
          apply div_lt_div_of_pos_right _ (by positivity)
          have h := div_lt_div_of_pos_right hρr_lt hs2pi
          refine h.trans_eq ?_
          ring
    _ < (157 / 100) / ρ ^ (m + 1) :=
          div_lt_div_of_pos_right (lt_trans num_ge4_sub1a (by norm_num)) (by positivity)

/-- Sub-regime 2a (`1 + 2 / m ≤ ρ < 5 / 3`, `√δ ≤ r`). -/
private theorem ge4_subregime2a {m : ℕ} (hm : 3 ≤ m) {ρ r δ h₀ : ℝ}
    (hρ : 0 < ρ) (hρ53 : ρ < 5 / 3) (hr : 0 < r) (hδ_ge : 2 / (m : ℝ) ≤ δ)
    (hr_ge_sδ : Real.sqrt δ ≤ r) (hh₀_pos : 0 < h₀) (h1mh₀_pos : 0 < 1 - h₀ ^ 2)
    (hinv_h₀ : 1 / h₀ < 2 * ρ) (hrpow_le : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) ≤ (r / ρ) ^ m) :
    (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) /
        (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1)) <
      (157 / 100) / ρ ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hr_ge_2m : Real.sqrt (2 / (m : ℝ)) ≤ r := (Real.sqrt_le_sqrt hδ_ge).trans hr_ge_sδ
  have hmr_ge : 2 * Real.sqrt Real.pi ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) * r := by
    calc
      2 * Real.sqrt Real.pi
        = Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt (2 / (m : ℝ)) := by
            rw [← Real.sqrt_mul (by positivity)]
            have harg : (2 * Real.pi * (m : ℝ)) * (2 / (m : ℝ)) = (2 : ℝ) ^ 2 * Real.pi := by
              field_simp [hm_pos.ne']
            rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) * r :=
            mul_le_mul_of_nonneg_left hr_ge_2m (Real.sqrt_nonneg _)
  have h1 : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ m ≤ 1 / ρ ^ m := by
    calc
      (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ m ≤ (r / ρ) ^ m / r ^ m :=
        div_le_div_of_nonneg_right hrpow_le (by positivity)
      _ = 1 / ρ ^ m := by rw [div_pow]; field_simp [hr.ne', hρ.ne']
  calc
    (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1))
      = (((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ m) * (1 / h₀)) /
          (Real.sqrt (2 * Real.pi * (m : ℝ)) * r) := by
          rw [pow_succ r m]; field_simp [hr.ne', hh₀_pos.ne']
    _ < ((1 / ρ ^ m) * (2 * ρ)) / (2 * Real.sqrt Real.pi) := by
          have hnum_strict := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 hinv_h₀
            (by positivity) (by positivity)
          exact div_lt_div₀ hnum_strict hmr_ge (by positivity) (by positivity)
    _ = (ρ ^ 2 / Real.sqrt Real.pi) / ρ ^ (m + 1) := by
          rw [pow_succ ρ m]; field_simp [hρ.ne', hspi.ne']
    _ < (25 / (9 * Real.sqrt Real.pi)) / ρ ^ (m + 1) := by
          apply div_lt_div_of_pos_right _ (by positivity)
          have hρ2 : ρ ^ 2 < 25 / 9 := by nlinarith
          exact (div_lt_div_of_pos_right hρ2 hspi).trans_eq (by ring)
    _ < (157 / 100) / ρ ^ (m + 1) :=
          div_lt_div_of_pos_right num_ge4_sub2a (by positivity)

/-- Sub-regime 4 collar bound:
for `δ = |ρ - 1| < r` and `n = m + 1 ≥ 4`, the cap ratio divided by `r^n` is strictly below
`(3 / (2 * √(2π) * (m + 1) * δ)) * ρ^{(3 - (m + 1)) / 2}`. -/
private theorem ge4_collar_bound44 {m : ℕ} (hm : 3 ≤ m) {ρ r δ h₀ : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hδ : 0 < δ) (hr_delta : δ < r)
    (hh₀_pos : 0 < h₀) (h1mh₀_pos : 0 < 1 - h₀ ^ 2) (hinv_h₀ : 1 / h₀ < 2 * ρ)
    (heuc : 1 - h₀ ^ 2 < (r ^ 2 - δ ^ 2) / ρ) :
    (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) /
        (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1)) <
      (3 / (2 * Real.sqrt (2 * Real.pi) * ((m + 1 : ℕ) : ℝ) * δ)) *
        ρ ^ ((3 - ((m + 1 : ℕ) : ℝ)) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hs2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let u : ℝ := r / δ
  have hu_gt1 : 1 < u := (one_lt_div hδ).mpr hr_delta
  have hu_pos : 0 < u := by linarith
  have hu2_sub : 0 < u ^ 2 - 1 := by nlinarith
  have hr_eq : r = u * δ := by dsimp [u]; field_simp [hδ.ne']
  have hrpow_euc : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) <
      (u ^ 2 - 1) ^ ((m : ℝ) / 2) * δ ^ m * ρ ^ (-((m : ℝ) / 2)) := by
    have hrew : (r ^ 2 - δ ^ 2) / ρ = (u ^ 2 - 1) * δ ^ 2 * ρ⁻¹ := by rw [hr_eq]; ring
    calc
      (1 - h₀ ^ 2) ^ ((m : ℝ) / 2)
        < ((r ^ 2 - δ ^ 2) / ρ) ^ ((m : ℝ) / 2) :=
          Real.rpow_lt_rpow h1mh₀_pos.le heuc (by positivity)
      _ = ((u ^ 2 - 1) * δ ^ 2 * ρ⁻¹) ^ ((m : ℝ) / 2) := by rw [hrew]
      _ = (u ^ 2 - 1) ^ ((m : ℝ) / 2) * (δ ^ 2) ^ ((m : ℝ) / 2) *
            (ρ⁻¹) ^ ((m : ℝ) / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hu2_sub.le (by positivity)]
      _ = (u ^ 2 - 1) ^ ((m : ℝ) / 2) * δ ^ m * ρ ^ (-((m : ℝ) / 2)) := by
          have hd : (δ ^ 2) ^ ((m : ℝ) / 2) = δ ^ m := by
            rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
            have hex : (2 : ℕ) * ((m : ℝ) / 2) = (m : ℝ) := by push_cast; ring
            rw [hex, Real.rpow_natCast]
          have hρ_inv : (ρ⁻¹) ^ ((m : ℝ) / 2) = ρ ^ (-((m : ℝ) / 2)) := by
            rw [Real.inv_rpow hρ.le, Real.rpow_neg hρ.le]
          rw [hd, hρ_inv]
  have hprof := collar_profile_le hm hu_gt1
  have hrn_eq : r ^ (m + 1) = u ^ (m + 1) * (δ ^ m * δ) := by
    rw [hr_eq, mul_pow, pow_succ δ m]
  have hdiv1 : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ (m + 1) <
      ((u ^ 2 - 1) ^ ((m : ℝ) / 2) / u ^ (m + 1)) * (ρ ^ (-((m : ℝ) / 2)) / δ) := by
    rw [hrn_eq]
    calc
      (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / (u ^ (m + 1) * (δ ^ m * δ))
        < ((u ^ 2 - 1) ^ ((m : ℝ) / 2) * δ ^ m * ρ ^ (-((m : ℝ) / 2))) /
            (u ^ (m + 1) * (δ ^ m * δ)) :=
          div_lt_div_of_pos_right hrpow_euc (by positivity)
      _ = ((u ^ 2 - 1) ^ ((m : ℝ) / 2) / u ^ (m + 1)) * (ρ ^ (-((m : ℝ) / 2)) / δ) := by
          field_simp [hu_pos.ne', hδ.ne']
  have hrew_lhs : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) /
      (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1)) =
      ((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ (m + 1)) *
        ((1 / h₀) / (Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ))) := by
    rw [Real.sqrt_mul (by positivity)]; field_simp [hh₀_pos.ne', hr.ne']
  rw [hrew_lhs]
  have h1 : ((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ (m + 1)) *
      ((1 / h₀) / (Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ))) <
      ((1 / Real.sqrt (m : ℝ)) * ((u ^ 2 - 1) ^ ((m : ℝ) / 2) / u ^ (m + 1))) *
        ((2 * ρ * ρ ^ (-((m : ℝ) / 2))) / (Real.sqrt (2 * Real.pi) * δ)) := by
    have hmul_strict := mul_lt_mul'' hdiv1
      (div_lt_div_of_pos_right hinv_h₀ (mul_pos hs2pi (Real.sqrt_pos.mpr hm_pos)))
      (by positivity) (by positivity)
    refine hmul_strict.trans_eq ?_
    field_simp [hs2pi.ne', (Real.sqrt_pos.mpr hm_pos).ne', hδ.ne']
  calc
    ((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) / r ^ (m + 1)) *
        ((1 / h₀) / (Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ)))
      < (3 / (4 * ((m + 1 : ℕ) : ℝ))) *
          ((2 * ρ * ρ ^ (-((m : ℝ) / 2))) / (Real.sqrt (2 * Real.pi) * δ)) :=
        lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hprof (by positivity))
    _ = (3 / (2 * Real.sqrt (2 * Real.pi) * ((m + 1 : ℕ) : ℝ) * δ)) *
          ρ ^ ((3 - ((m + 1 : ℕ) : ℝ)) / 2) := by
        have hrp_ρ : ρ * ρ ^ (-((m : ℝ) / 2)) = ρ ^ ((3 - ((m + 1 : ℕ) : ℝ)) / 2) := by
          calc
            ρ * ρ ^ (-((m : ℝ) / 2)) = ρ ^ (1 : ℝ) * ρ ^ (-((m : ℝ) / 2)) := by
                rw [Real.rpow_one]
            _ = ρ ^ ((1 : ℝ) + -((m : ℝ) / 2)) := (Real.rpow_add hρ _ _).symm
            _ = ρ ^ ((3 - ((m + 1 : ℕ) : ℝ)) / 2) := by congr 1; push_cast; ring
        rw [mul_assoc 2 ρ, hrp_ρ]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hs2pi.ne', hm1_ne, hδ.ne']
        ring

/-- **Four-Regime Euclid-Remainder Ambient Sphere Bound (`n ≥ 4`, `< 535 / 100`):**
For every ambient dimension `n ≥ 4`, the Euclidean-ball maximal operator of spherical surface
measure satisfies the weak-`(1,1)` bound `(535 / 100) * σ(S^{n-1})`. -/
theorem sphere_surface_ambient_weak_bound_ge4 (n : ℕ) (hn : 4 ≤ n) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    ∀ (b : ℝ), 0 < b →
      ENNReal.ofReal b * volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal b < ⨆ r : ℝ, ⨆ _ : 0 < r,
            (volume (Metric.ball x r))⁻¹ *
              σ {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}}
        ≤ ENNReal.ofReal (535 / 100 : ℝ) * σ Set.univ := by
  intro S σ b hb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hn_pos : 0 < m + 1 := by omega
  have hn_rpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm_sub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have huniv_pos : 0 < (sphereMeasure (m + 1)).real Set.univ := by
    rw [sphereMeasure_real_univ hn_pos]
    exact mul_pos hn_rpos (omega_n_pos (m + 1))
  let Mn : ℝ := (sphereMeasure (m + 1)).real Set.univ
  let β : ℝ := b / Mn
  have hβ : 0 < β := div_pos hb huniv_pos
  have hb_eq : b = Mn * β := by dsimp [β]; rw [mul_div_cancel₀ _ huniv_pos.ne']
  have hom : 0 < omega_n (m + 1) := omega_n_pos (m + 1)
  have hs2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let E0 : Set (Euc (m + 1)) := ({0} : Set (Euc (m + 1))) ∪ Metric.sphere (0 : Euc (m + 1)) 1
  let E_ball : Set (Euc (m + 1)) :=
    {x : Euc (m + 1) | omega_n (m + 1) * ‖x‖ ^ (m + 1) < (157 / 100) / β}
  let δ_in : ℝ := (163 / 100) / (((m + 1 : ℕ) : ℝ) * omega_n (m + 1) * β)
  let E_in : Set (Euc (m + 1)) := {x : Euc (m + 1) | 1 - δ_in < ‖x‖ ∧ ‖x‖ < 1}
  let E_out : Set (Euc (m + 1)) :=
    {x : Euc (m + 1) | 1 < ‖x‖ ∧ omega_n (m + 1) * (‖x‖ ^ (m + 1) - 1) < (215 / 100) / β}
  have hsub : {x : Euc (m + 1) | ENNReal.ofReal b < ambientSphereMaximal (m + 1) x} ⊆
      E0 ∪ (E_ball ∪ (E_in ∪ E_out)) := by
    intro x hx
    by_cases hxE0 : x ∈ E0
    · exact Or.inl hxE0
    apply Or.inr
    have hx0 : x ≠ 0 := fun h => hxE0 (Or.inl h)
    have hx1 : ‖x‖ ≠ 1 := by
      intro h; apply hxE0; right; rw [Metric.mem_sphere, dist_zero_right]; exact h
    obtain ⟨r, hr_delta, hβ_lt⟩ :=
      exists_radius_of_lt_ambientSphereMaximal hn_pos hx0 hb hx
    set ρ := ‖x‖
    set θ := unitRadial hx0
    have hρ : 0 < ρ := norm_pos_iff.mpr hx0
    change β < ((sphereMeasure (m + 1)).real (sphereCap θ ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ))) / Mn) /
      (omega_n (m + 1) * r ^ (m + 1)) at hβ_lt
    have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg _) hr_delta
    have to_ball : ∀ {C : ℝ}, C ≤ 157 / 100 → β < C / (omega_n (m + 1) * ρ ^ (m + 1)) →
        x ∈ E_ball ∪ (E_in ∪ E_out) := by
      intro C hC hltC
      apply Or.inl
      change omega_n (m + 1) * ρ ^ (m + 1) < (157 / 100) / β
      have h1 : β < (157 / 100) / (omega_n (m + 1) * ρ ^ (m + 1)) :=
        lt_of_lt_of_le hltC (div_le_div_of_nonneg_right hC (by positivity))
      rw [lt_div_iff₀ (by positivity)] at h1
      rw [lt_div_iff₀ hβ]
      linarith
    rcases le_or_gt ρ r with hρ_le_r | hr_lt_ρ
    · apply to_ball (by norm_num : (1 : ℝ) ≤ 157 / 100)
      have hcap1 :
          (sphereMeasure (m + 1)).real (sphereCap θ ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ))) / Mn ≤ 1 :=
        (div_le_one huniv_pos).mpr (measureReal_mono (subset_univ _))
      have hpow_le : ρ ^ (m + 1) ≤ r ^ (m + 1) := pow_le_pow_left₀ hρ.le hρ_le_r (m + 1)
      calc
        β < 1 / (omega_n (m + 1) * r ^ (m + 1)) :=
            lt_of_lt_of_le hβ_lt (div_le_div_of_nonneg_right hcap1 (by positivity))
        _ ≤ 1 / (omega_n (m + 1) * ρ ^ (m + 1)) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hpow_le hom.le)
    · set δ := |ρ - 1|
      have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hx1)
      have hρ_gt_half : 1 / 2 < ρ := by
        have h1 : 1 - ρ ≤ δ := by dsimp [δ]; rw [abs_sub_comm]; exact le_abs_self _
        linarith
      set h₀ := (ρ ^ 2 + 1 - r ^ 2) / (2 * ρ) with hh₀_def
      have hr2_lt_ρ2 : r ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith) hr_lt_ρ
      have hh₀_pos : 0 < h₀ := by
        rw [hh₀_def, div_pos_iff_of_pos_right (by positivity)]
        linarith
      have hh₀_lt1 : h₀ < 1 := by
        rw [hh₀_def, div_lt_one (by positivity)]
        have hsq : (ρ - 1) ^ 2 < r ^ 2 := by
          rw [← sq_abs]
          exact sq_lt_sq' (by linarith [abs_nonneg (ρ - 1)]) hr_delta
        linarith
      have hinv_h₀ : 1 / h₀ < 2 * ρ := by
        rw [div_lt_iff₀ hh₀_pos, hh₀_def]
        have h1 : (2 * ρ) * ((ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)) = ρ ^ 2 + 1 - r ^ 2 := by
          field_simp [hρ.ne']
        linarith
      have h1mh₀_pos : 0 < 1 - h₀ ^ 2 := by
        have : h₀ ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith) hh₀_lt1
        linarith
      have hcap42 : β < ((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) /
          (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1))) / omega_n (m + 1) := by
        have hlt := sphereMeasure_real_cap_lt_ge4 hn θ hh₀_pos hh₀_lt1
        rw [hm_sub] at hlt
        have hdiv1 := div_lt_div_of_pos_right hlt huniv_pos
        rw [mul_div_cancel_right₀ _ huniv_pos.ne'] at hdiv1
        have hdiv2 := div_lt_div_of_pos_right hdiv1
          (mul_pos hom (pow_pos hr_pos (m + 1)))
        have heq_r : ((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) /
            (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀)) /
            (omega_n (m + 1) * r ^ (m + 1)) =
            ((1 - h₀ ^ 2) ^ ((m : ℝ) / 2) /
              (Real.sqrt (2 * Real.pi * (m : ℝ)) * h₀ * r ^ (m + 1))) / omega_n (m + 1) := by
          field_simp [hom.ne', hr_pos.ne', hh₀_pos.ne',
            (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (m : ℝ))).ne']
        exact lt_trans hβ_lt (hdiv2.trans_eq heq_r)
      have h1mh₀_le_rρ : 1 - h₀ ^ 2 ≤ r ^ 2 / ρ ^ 2 := by
        have hid2 := euclid_remainder_id2 hρ.ne' r
        dsimp only at hid2
        rw [← hh₀_def] at hid2
        have hsq_nonneg : 0 ≤ (h₀ - 1 / ρ) ^ 2 := sq_nonneg _
        linarith
      have hrpow_le_rρ : (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) ≤ (r / ρ) ^ m := by
        calc
          (1 - h₀ ^ 2) ^ ((m : ℝ) / 2) ≤ (r ^ 2 / ρ ^ 2) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow h1mh₀_pos.le h1mh₀_le_rρ (by positivity)
          _ = (r / ρ) ^ m := rpow_sq_div_half m hr_pos hρ
      have hid1 : 1 - h₀ ^ 2 = (r ^ 2 / ρ ^ 2) * (1 - (ρ ^ 2 - r ^ 2 - 1) ^ 2 / (4 * r ^ 2)) := by
        simpa only [← hh₀_def] using euclid_remainder_id1 hρ.ne' hr_pos.ne'
      rcases le_or_gt (5 / 3 : ℝ) ρ with hsub1 | hlt53
      · rcases le_or_gt 1 (Real.sqrt (m : ℝ) * h₀) with hmh₀_ge1 | hmh₀_lt1
        · apply to_ball (le_refl (157 / 100))
          have hs1a := ge4_subregime1a hm hsub1 hr_pos hr_delta hh₀_pos h1mh₀_pos
            hrpow_le_rρ hmh₀_ge1
          exact lt_trans hcap42 ((div_lt_div_of_pos_right hs1a hom).trans_eq
            (by field_simp [hom.ne', hρ.ne']))
        · apply to_ball (le_trans (subregime1_rpow_le hm) (by norm_num))
          have hh₀_sq_lt : h₀ ^ 2 < 1 / (m : ℝ) := by
            have hsm_pos : 0 ≤ Real.sqrt (m : ℝ) * h₀ := mul_nonneg (Real.sqrt_nonneg _) hh₀_pos.le
            have hsq := sq_lt_sq' (by linarith) hmh₀_lt1
            rw [mul_pow, Real.sq_sqrt hm_pos.le, one_pow] at hsq
            rwa [lt_div_iff₀ hm_pos, mul_comm]
          have hrρ_sq_gt : 1 - 1 / (m : ℝ) < r ^ 2 / ρ ^ 2 := by linarith
          have hbase_pos : 0 < 1 - 1 / (m : ℝ) := by
            rw [sub_pos, div_lt_one hm_pos]; linarith
          have hrn_gt : ((1 - 1 / (m : ℝ)) ^ (((m : ℝ) + 1) / 2)) * ρ ^ (m + 1) < r ^ (m + 1) := by
            have hrp : (1 - 1 / (m : ℝ)) ^ (((m : ℝ) + 1) / 2) <
                (r ^ 2 / ρ ^ 2) ^ (((m : ℝ) + 1) / 2) :=
              Real.rpow_lt_rpow hbase_pos.le hrρ_sq_gt (by positivity)
            have hrhs_eq : (r ^ 2 / ρ ^ 2) ^ (((m : ℝ) + 1) / 2) = r ^ (m + 1) / ρ ^ (m + 1) := by
              have h1 := rpow_sq_div_half (m + 1) hr_pos hρ
              rw [Nat.cast_add, Nat.cast_one] at h1
              rw [h1, div_pow]
            rw [hrhs_eq, lt_div_iff₀ (by positivity)] at hrp
            exact hrp
          have hcap_half : (sphereMeasure (m + 1)).real (sphereCap θ h₀) / Mn ≤ 1 / 2 := by
            rw [div_le_iff₀ huniv_pos]
            have h := sphereMeasure_real_cap_le_half hn_pos θ hh₀_pos.le
            linarith
          calc
            β < (1 / 2) / (omega_n (m + 1) * r ^ (m + 1)) :=
                lt_of_lt_of_le hβ_lt (div_le_div_of_nonneg_right hcap_half (by positivity))
            _ < (1 / 2) / (omega_n (m + 1) *
                  (((1 - 1 / (m : ℝ)) ^ (((m : ℝ) + 1) / 2)) * ρ ^ (m + 1))) :=
                div_lt_div_of_pos_left (by norm_num) (by positivity)
                  (mul_lt_mul_of_pos_left hrn_gt hom)
            _ = ((1 / 2 : ℝ) * (1 - 1 / (m : ℝ)) ^ (-(((m : ℝ) + 1) / 2))) /
                  (omega_n (m + 1) * ρ ^ (m + 1)) := by
                rw [Real.rpow_neg hbase_pos.le]
                field_simp [hom.ne', hρ.ne',
                  (Real.rpow_pos_of_pos hbase_pos (((m : ℝ) + 1) / 2)).ne']
      · rcases le_or_gt (1 + 2 / (m : ℝ)) ρ with hsub2 | hlt_out
        · have h2m_pos : 0 < 2 / (m : ℝ) := by positivity
          have hδ_eq : δ = ρ - 1 := abs_of_pos (by linarith)
          have hδ_ge : 2 / (m : ℝ) ≤ δ := by linarith
          rcases le_or_gt (Real.sqrt δ) r with hr_ge_sδ | hr_lt_sδ
          · apply to_ball (le_refl (157 / 100))
            have hs2a := ge4_subregime2a hm hρ hlt53 hr_pos hδ_ge hr_ge_sδ
              hh₀_pos h1mh₀_pos hinv_h₀ hrpow_le_rρ
            exact lt_trans hcap42 ((div_lt_div_of_pos_right hs2a hom).trans_eq
              (by field_simp [hom.ne', hρ.ne']))
          · apply to_ball (le_trans num_ge4_sub2b.le (by norm_num))
            have hr2_lt : r ^ 2 < δ := by
              have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg δ]) hr_lt_sδ
              rwa [Real.sq_sqrt hδ_pos.le] at h
            have hnum_gt : δ < ρ ^ 2 - r ^ 2 - 1 := by
              have h1 : ρ ^ 2 - 1 = δ * (ρ + 1) := by rw [hδ_eq]; ring
              have h2 : δ * 2 < δ * (ρ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
              linarith
            have hgt := ge4_gaussian_tail hm hρ hr_pos hδ_pos hh₀_pos h1mh₀_pos
              hinv_h₀ hid1 (sq_lt_sq' (by linarith) hnum_gt)
            have hmδ : 2 ≤ (m : ℝ) * δ := by
              have h := mul_le_mul_of_nonneg_left hδ_ge hm_pos.le
              field_simp [hm_pos.ne'] at h; exact h
            have hρ2 : 4 * ρ ^ 2 < 100 / 9 := by
              have hsq : ρ ^ 2 < (5 / 3 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hlt53
              linarith
            have hc_lt : (4 * ρ ^ 2) / (Real.sqrt (2 * Real.pi * Real.exp 1) * (m : ℝ) * δ) <
                50 / (9 * Real.sqrt (2 * Real.pi * Real.exp 1)) := by
              calc
                (4 * ρ ^ 2) / (Real.sqrt (2 * Real.pi * Real.exp 1) * (m : ℝ) * δ)
                  ≤ (4 * ρ ^ 2) / (Real.sqrt (2 * Real.pi * Real.exp 1) * 2) := by
                      rw [mul_assoc (Real.sqrt _)]
                      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                        (mul_le_mul_of_nonneg_left hmδ (Real.sqrt_nonneg _))
                _ < (100 / 9) / (Real.sqrt (2 * Real.pi * Real.exp 1) * 2) :=
                      div_lt_div_of_pos_right hρ2 (by positivity)
                _ = 50 / (9 * Real.sqrt (2 * Real.pi * Real.exp 1)) := by ring
            have hgt' := lt_trans hgt (div_lt_div_of_pos_right hc_lt (by positivity))
            exact lt_trans hcap42 ((div_lt_div_of_pos_right hgt' hom).trans_eq
              (by field_simp [hom.ne', hρ.ne']))
        · rcases le_or_gt ρ (1 - 2 / (m : ℝ)) with hsub3 | hsub4
          · apply to_ball (le_trans num_ge4_sub3.le (by norm_num))
            have h2m_pos : 0 < 2 / (m : ℝ) := by positivity
            have hδ_eq : δ = 1 - ρ := by dsimp [δ]; rw [abs_sub_comm, abs_of_pos (by linarith)]
            have hδ_ge : 2 / (m : ℝ) ≤ δ := by linarith
            have hnum_gt : δ < 1 + r ^ 2 - ρ ^ 2 := by
              have h1 : 1 - ρ ^ 2 = δ * (1 + ρ) := by rw [hδ_eq]; ring
              have h2 : δ < δ * (1 + ρ) := lt_mul_of_one_lt_right hδ_pos (by linarith)
              have h3 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
              linarith
            have hsq_gt : δ ^ 2 < (ρ ^ 2 - r ^ 2 - 1) ^ 2 := by
              have h1 : (ρ ^ 2 - r ^ 2 - 1) ^ 2 = (1 + r ^ 2 - ρ ^ 2) ^ 2 := by ring
              rw [h1]; exact sq_lt_sq' (by linarith) hnum_gt
            have hgt := ge4_gaussian_tail hm hρ hr_pos hδ_pos hh₀_pos h1mh₀_pos
              hinv_h₀ hid1 hsq_gt
            have hmδ : 2 ≤ (m : ℝ) * δ := by
              have h := mul_le_mul_of_nonneg_left hδ_ge hm_pos.le
              field_simp [hm_pos.ne'] at h; exact h
            have hρ2 : 4 * ρ ^ 2 < 4 := by
              have hsq : ρ ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith) (by linarith : ρ < 1)
              linarith
            have hc_lt : (4 * ρ ^ 2) / (Real.sqrt (2 * Real.pi * Real.exp 1) * (m : ℝ) * δ) <
                2 / Real.sqrt (2 * Real.pi * Real.exp 1) := by
              calc
                (4 * ρ ^ 2) / (Real.sqrt (2 * Real.pi * Real.exp 1) * (m : ℝ) * δ)
                  ≤ (4 * ρ ^ 2) / (Real.sqrt (2 * Real.pi * Real.exp 1) * 2) := by
                      rw [mul_assoc (Real.sqrt _)]
                      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                        (mul_le_mul_of_nonneg_left hmδ (Real.sqrt_nonneg _))
                _ < 4 / (Real.sqrt (2 * Real.pi * Real.exp 1) * 2) :=
                      div_lt_div_of_pos_right hρ2 (by positivity)
                _ = 2 / Real.sqrt (2 * Real.pi * Real.exp 1) := by ring
            have hgt' := lt_trans hgt (div_lt_div_of_pos_right hc_lt (by positivity))
            exact lt_trans hcap42 ((div_lt_div_of_pos_right hgt' hom).trans_eq
              (by field_simp [hom.ne', hρ.ne']))
          · have heuc : 1 - h₀ ^ 2 < (r ^ 2 - δ ^ 2) / ρ := by
              simpa only [← hh₀_def] using euclid_remainder_lt hρ hr_delta
            have hcol := ge4_collar_bound44 hm hρ hr_pos hδ_pos hr_delta
              hh₀_pos h1mh₀_pos hinv_h₀ heuc
            have h44 : β < (3 / (2 * Real.sqrt (2 * Real.pi) * ((m + 1 : ℕ) : ℝ) *
                omega_n (m + 1) * δ)) * ρ ^ ((3 - ((m + 1 : ℕ) : ℝ)) / 2) :=
              lt_trans hcap42 ((div_lt_div_of_pos_right hcol hom).trans_eq
                (by field_simp [hom.ne', hs2pi.ne', hn_rpos.ne', hδ_pos.ne']))
            rcases lt_or_gt_of_ne hx1 with hρ_lt1 | hρ_gt1
            · apply Or.inr; apply Or.inl
              refine ⟨?_, hρ_lt1⟩
              have hδ_eq : δ = 1 - ρ := by dsimp [δ]; rw [abs_sub_comm, abs_of_pos (by linarith)]
              have hρ_lo : max (1 / 2 : ℝ) (1 - 2 / (((m + 1 : ℕ) : ℝ) - 1)) < ρ := by
                rw [hm_sub]; exact max_lt hρ_gt_half hsub4
              have hrp_e := inner_collar_rpow_lt_exp_one hn hρ_lo hρ_lt1
              have hβ_in : β < ((3 * Real.exp 1) / (2 * Real.sqrt (2 * Real.pi))) /
                  (((m + 1 : ℕ) : ℝ) * omega_n (m + 1) * (1 - ρ)) := by
                rw [hδ_eq] at h44
                calc
                  β < (3 / (2 * Real.sqrt (2 * Real.pi) * ((m + 1 : ℕ) : ℝ) *
                        omega_n (m + 1) * (1 - ρ))) * Real.exp 1 :=
                      lt_trans h44 (mul_lt_mul_of_pos_left hrp_e (by positivity))
                  _ = ((3 * Real.exp 1) / (2 * Real.sqrt (2 * Real.pi))) /
                        (((m + 1 : ℕ) : ℝ) * omega_n (m + 1) * (1 - ρ)) := by
                      field_simp [hs2pi.ne', hn_rpos.ne', hom.ne', (by linarith : 1 - ρ ≠ 0)]
              have hβ_163 : β < (163 / 100) / (((m + 1 : ℕ) : ℝ) * omega_n (m + 1) * (1 - ρ)) :=
                lt_trans hβ_in (div_lt_div_of_pos_right num_ge4_inner (by positivity))
              have h1mρ : 1 - ρ < δ_in := by
                dsimp [δ_in]
                rw [lt_div_iff₀ (by positivity)] at hβ_163 ⊢
                linarith
              linarith
            · apply Or.inr; apply Or.inr
              refine ⟨hρ_gt1, ?_⟩
              have hδ_eq : δ = ρ - 1 := abs_of_pos (by linarith)
              rw [hδ_eq] at h44
              have hprod_out : (ρ - 1) * ρ ^ ((((m + 1 : ℕ) : ℝ) - 3) / 2) <
                  3 / (2 * Real.sqrt (2 * Real.pi) * ((m + 1 : ℕ) : ℝ) * omega_n (m + 1) * β) := by
                have hrp_inv : ρ ^ ((3 - ((m + 1 : ℕ) : ℝ)) / 2) *
                    ρ ^ ((((m + 1 : ℕ) : ℝ) - 3) / 2) = 1 := by
                  rw [← Real.rpow_add hρ]
                  have hex : (3 - ((m + 1 : ℕ) : ℝ)) / 2 + (((m + 1 : ℕ) : ℝ) - 3) / 2 = 0 := by
                    ring
                  rw [hex, Real.rpow_zero]
                have hmul := mul_lt_mul_of_pos_right h44
                  (Real.rpow_pos_of_pos hρ ((((m + 1 : ℕ) : ℝ) - 3) / 2))
                rw [mul_assoc, hrp_inv, mul_one] at hmul
                rw [lt_div_iff₀ (by positivity)] at hmul ⊢
                linarith
              have hpow_sub : ρ ^ (m + 1) - 1 ≤
                  ((m + 1 : ℕ) : ℝ) * ((ρ - 1) * ρ ^ ((((m + 1 : ℕ) : ℝ) - 3) / 2)) *
                    ρ ^ (((m : ℝ) + 2) / 2) := by
                refine (pow_sub_one_le_mul hρ_gt1.le m).trans_eq ?_
                have hrp_m : ρ ^ m = ρ ^ ((((m + 1 : ℕ) : ℝ) - 3) / 2) *
                    ρ ^ (((m : ℝ) + 2) / 2) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_add hρ]
                  congr 1; push_cast; ring
                rw [hrp_m]; ring
              have hrp_359 : ρ ^ (((m : ℝ) + 2) / 2) < 359 / 100 :=
                lt_trans (Real.rpow_lt_rpow hρ.le hlt_out (by positivity))
                  (outer_collar_factor_lt hm)
              calc
                omega_n (m + 1) * (ρ ^ (m + 1) - 1)
                  ≤ omega_n (m + 1) * (((m + 1 : ℕ) : ℝ) *
                      ((ρ - 1) * ρ ^ ((((m + 1 : ℕ) : ℝ) - 3) / 2)) *
                      ρ ^ (((m : ℝ) + 2) / 2)) :=
                    mul_le_mul_of_nonneg_left hpow_sub hom.le
                _ < omega_n (m + 1) * (((m + 1 : ℕ) : ℝ) *
                      (3 / (2 * Real.sqrt (2 * Real.pi) * ((m + 1 : ℕ) : ℝ) *
                        omega_n (m + 1) * β)) *
                      (359 / 100)) := by
                    apply mul_lt_mul_of_pos_left _ hom
                    exact mul_lt_mul''
                      (mul_lt_mul_of_pos_left hprod_out hn_rpos) hrp_359
                      (by positivity) (Real.rpow_pos_of_pos hρ _).le
                _ = ((3 * (359 / 100 : ℝ)) / (2 * Real.sqrt (2 * Real.pi))) / β := by
                    field_simp [hom.ne', hn_rpos.ne', hs2pi.ne', hβ.ne']
                _ < (215 / 100) / β := div_lt_div_of_pos_right num_ge4_outer hβ
  have hvol_E0 : volume E0 = 0 := volume_zero_union_sphere_eq_zero hn_pos
  have hvol_ball : volume E_ball ≤ ENNReal.ofReal ((157 / 100) / β) :=
    volume_ball_norm_pow_le hn_pos (by positivity)
  have hvol_in : volume E_in ≤ ENNReal.ofReal ((163 / 100) / β) := by
    refine (volume_inner_shell_le hn_pos (by dsimp [δ_in]; positivity)).trans_eq ?_
    congr 1
    dsimp [δ_in]
    field_simp [hn_rpos.ne', hom.ne', hβ.ne']
  have hvol_out : volume E_out ≤ ENNReal.ofReal ((215 / 100) / β) :=
    volume_outer_shell_le hn_pos (by positivity)
  have hvol_total : volume {x : Euc (m + 1) | ENNReal.ofReal b < ambientSphereMaximal (m + 1) x} ≤
      ENNReal.ofReal ((535 / 100) / β) := by
    calc
      volume {x : Euc (m + 1) | ENNReal.ofReal b < ambientSphereMaximal (m + 1) x}
        ≤ volume (E0 ∪ (E_ball ∪ (E_in ∪ E_out))) := measure_mono hsub
      _ ≤ volume E0 + volume (E_ball ∪ (E_in ∪ E_out)) := measure_union_le _ _
      _ ≤ volume E0 + (volume E_ball + volume (E_in ∪ E_out)) :=
            add_le_add_right (measure_union_le _ _) _
      _ ≤ 0 + (volume E_ball + (volume E_in + volume E_out)) := by
            rw [hvol_E0]
            gcongr
            exact measure_union_le _ _
      _ ≤ ENNReal.ofReal ((157 / 100) / β) +
            (ENNReal.ofReal ((163 / 100) / β) + ENNReal.ofReal ((215 / 100) / β)) := by
            rw [zero_add]; gcongr
      _ = ENNReal.ofReal ((535 / 100) / β) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  have hσ_eq : σ Set.univ = ENNReal.ofReal Mn :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  change ENNReal.ofReal b *
      volume {x : Euc (m + 1) | ENNReal.ofReal b < ambientSphereMaximal (m + 1) x} ≤
    ENNReal.ofReal (535 / 100) * σ Set.univ
  calc
    ENNReal.ofReal b *
        volume {x : Euc (m + 1) | ENNReal.ofReal b < ambientSphereMaximal (m + 1) x}
      ≤ ENNReal.ofReal b * ENNReal.ofReal ((535 / 100) / β) :=
          mul_le_mul_of_nonneg_left hvol_total bot_le
    _ = ENNReal.ofReal (b * ((535 / 100) / β)) := (ENNReal.ofReal_mul hb.le).symm
    _ = ENNReal.ofReal ((535 / 100) * Mn) := by
          congr 1; rw [hb_eq]; field_simp [hβ.ne']
    _ = ENNReal.ofReal (535 / 100) * σ Set.univ := by
          rw [hσ_eq, ENNReal.ofReal_mul (by norm_num)]

/-- **Dimension-Free Ambient Sphere Weak-`(1,1)` Bound (`< 535 / 100`):**
For every ambient dimension `n ≥ 3` and every threshold `b > 0`, the centered Euclidean-ball
maximal function of spherical surface measure `σ = volume.toSphere` on `S^{n-1} ⊂ ℝⁿ` satisfies
`b · vol{x ∈ ℝⁿ: ℳ σ(x) > b} ≤ (535 / 100) · σ(S^{n-1})`. -/
theorem sphere_surface_ambient_weak_bound (n : ℕ) (hn : 3 ≤ n) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    ∀ (b : ℝ), 0 < b →
      ENNReal.ofReal b * volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal b < ⨆ r : ℝ, ⨆ _ : 0 < r,
            (volume (Metric.ball x r))⁻¹ *
              σ {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}}
        ≤ ENNReal.ofReal (535 / 100 : ℝ) * σ Set.univ := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · intro S σ b hb
    exact (sphere_surface_ambient_weak_bound_dim3 b hb).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) bot_le)
  · exact sphere_surface_ambient_weak_bound_ge4 n hn4

/-- Corollary (`≤ 6` ambient sphere bound):
`b · vol{x ∈ ℝⁿ: ℳ σ(x) > b} ≤ 6 · σ(S^{n-1})` for all `n ≥ 3` and `b > 0`. -/
theorem sphere_surface_ambient_weak_bound_le_six (n : ℕ) (hn : 3 ≤ n) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    ∀ (b : ℝ), 0 < b →
      ENNReal.ofReal b * volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal b < ⨆ r : ℝ, ⨆ _ : 0 < r,
            (volume (Metric.ball x r))⁻¹ *
              σ {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}}
        ≤ ENNReal.ofReal 6 * σ Set.univ := by
  intro S σ b hb
  exact (sphere_surface_ambient_weak_bound n hn b hb).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) bot_le)

/-- Normalized surface probability measure `(σ Set.univ)⁻¹ • σ` form of `sphere_surface_ambient_weak_bound`. -/
theorem sphere_prob_ambient_weak_bound (n : ℕ) (hn : 3 ≤ n) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let σ₁ : Measure S := (σ Set.univ)⁻¹ • σ
    ∀ (β : ℝ), 0 < β →
      ENNReal.ofReal β * volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal β < ⨆ r : ℝ, ⨆ _ : 0 < r,
            (volume (Metric.ball x r))⁻¹ *
              σ₁ {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}}
        ≤ ENNReal.ofReal (535 / 100 : ℝ) := by
  intro S σ σ₁ β hβ
  have hn_pos : 0 < n := by omega
  have hM_pos : 0 < (sphereMeasure n).real Set.univ := by
    rw [sphereMeasure_real_univ hn_pos]
    exact mul_pos (by exact_mod_cast hn_pos) (omega_n_pos n)
  let M := (sphereMeasure n).real Set.univ
  have hσ_univ : σ Set.univ = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hσ_ne0 : σ Set.univ ≠ 0 := by
    rw [hσ_univ]; exact (ENNReal.ofReal_pos.mpr hM_pos).ne'
  have hσ_top : σ Set.univ ≠ ⊤ := measure_ne_top _ _
  have hset : {x : Euc n | ENNReal.ofReal β < ⨆ r : ℝ, ⨆ _ : 0 < r,
      (volume (Metric.ball x r))⁻¹ * σ₁ {y : S | (y : Euc n) ∈ Metric.ball x r}} =
      {x : Euc n | ENNReal.ofReal (M * β) < ambientSphereMaximal n x} := by
    ext x
    change ENNReal.ofReal β < (⨆ r : ℝ, ⨆ _ : 0 < r,
        (volume (Metric.ball x r))⁻¹ * σ₁ {y : S | (y : Euc n) ∈ Metric.ball x r}) ↔
      ENNReal.ofReal (M * β) < ambientSphereMaximal n x
    have hrhs_eq : (⨆ r : ℝ, ⨆ _ : 0 < r,
        (volume (Metric.ball x r))⁻¹ * σ₁ {y : S | (y : Euc n) ∈ Metric.ball x r}) =
        (σ Set.univ)⁻¹ * ambientSphereMaximal n x := by
      unfold ambientSphereMaximal
      rw [ENNReal.mul_iSup]
      congr 1; ext r; rw [ENNReal.mul_iSup]; congr 1; ext _
      dsimp [σ₁]
      rw [smul_apply, smul_eq_mul]
      ring
    rw [hrhs_eq, ENNReal.ofReal_mul hM_pos.le, ← hσ_univ]
    constructor
    · intro h
      have h1 : ENNReal.ofReal β * σ Set.univ <
          ((σ Set.univ)⁻¹ * ambientSphereMaximal n x) * σ Set.univ :=
        ENNReal.mul_lt_mul_left hσ_ne0 hσ_top h
      have h2 : ((σ Set.univ)⁻¹ * ambientSphereMaximal n x) * σ Set.univ =
          ((σ Set.univ)⁻¹ * σ Set.univ) * ambientSphereMaximal n x := by ring
      rw [h2, ENNReal.inv_mul_cancel hσ_ne0 hσ_top, one_mul, mul_comm] at h1
      exact h1
    · intro h
      have h1 : (σ Set.univ * ENNReal.ofReal β) * (σ Set.univ)⁻¹ <
          ambientSphereMaximal n x * (σ Set.univ)⁻¹ :=
        ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hσ_top)
          (ENNReal.inv_ne_top.mpr hσ_ne0) h
      have h2 : (σ Set.univ * ENNReal.ofReal β) * (σ Set.univ)⁻¹ =
          (σ Set.univ * (σ Set.univ)⁻¹) * ENNReal.ofReal β := by ring
      rw [h2, ENNReal.mul_inv_cancel hσ_ne0 hσ_top, one_mul, mul_comm] at h1
      exact h1
  rw [hset]
  let V := volume {x : Euc n | ENNReal.ofReal (M * β) < ambientSphereMaximal n x}
  have hmain := sphere_surface_ambient_weak_bound n hn (M * β) (mul_pos hM_pos hβ)
  change ENNReal.ofReal (M * β) * V ≤ ENNReal.ofReal (535 / 100) * σ Set.univ at hmain
  have hMβ : ENNReal.ofReal (M * β) = σ Set.univ * ENNReal.ofReal β := by
    rw [ENNReal.ofReal_mul hM_pos.le, ← hσ_univ]
  rw [hMβ] at hmain
  have h1 := mul_le_mul_of_nonneg_right hmain (bot_le : 0 ≤ (σ Set.univ)⁻¹)
  have hlhs : σ Set.univ * ENNReal.ofReal β * V * (σ Set.univ)⁻¹ =
      ENNReal.ofReal β * V * (σ Set.univ * (σ Set.univ)⁻¹) := by ring
  rw [hlhs, ENNReal.mul_inv_cancel hσ_ne0 hσ_top, mul_one,
    mul_assoc, ENNReal.mul_inv_cancel hσ_ne0 hσ_top, mul_one] at h1
  exact h1

/-! ## 4. Polar `L log L(S^{n-1})` Factorization -/

/-- Centered spherical-cap maximal operator on `S^{n-1}`,
parameterized by inner-product height `h₀ < 1`. -/
noncomputable def sphericalCapMaximal (n : ℕ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ENNReal)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ENNReal :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  ⨆ h₀ : ℝ, ⨆ _ : h₀ < 1,
    (σ {η : S | h₀ < ⟪(η : EuclideanSpace ℝ (Fin n)), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ})⁻¹ *
      ∫⁻ η in {η : S | h₀ < ⟪(η : EuclideanSpace ℝ (Fin n)), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ},
        f η ∂σ

/-- Geodesic-angle parameterization (`ψ ∈ (0, π]`, `h₀ = cos ψ`) of the centered
spherical-cap maximal operator on `S^{n-1}`. -/
noncomputable def sphericalCapMaximalAngle (n : ℕ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ENNReal)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ENNReal :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  ⨆ ψ : ℝ, ⨆ _ : ψ ∈ Ioc 0 Real.pi,
    (σ {η : S | Real.cos ψ <
        ⟪(η : EuclideanSpace ℝ (Fin n)), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ})⁻¹ *
      ∫⁻ η in {η : S | Real.cos ψ <
          ⟪(η : EuclideanSpace ℝ (Fin n)), (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ},
        f η ∂σ

/-- Ambient Euclidean-ball maximal function of the weighted surface measure `f dσ` on `S^{n-1}`. -/
noncomputable def ambientWeightedSphereMaximal (n : ℕ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ENNReal)
    (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  ⨆ r : ℝ, ⨆ _ : 0 < r,
    (volume (Metric.ball x r))⁻¹ *
      ∫⁻ y in {y : S | (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x r}, f y ∂σ

/-- Singletons on `S^{n-1}` (`n ≥ 3`) have zero surface measure (`σ {y₀} = 0`). -/
theorem sphereMeasure_singleton_eq_zero {n : ℕ} (hn : 3 ≤ n) (y₀ : Sph n) :
    sphereMeasure n {y₀} = 0 := by
  have hreal0 : (sphereMeasure n).real {y₀} = 0 := by
    apply le_antisymm _ measureReal_nonneg
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    rcases eq_or_lt_of_le hn with rfl | hn4
    · set M := (sphereMeasure 3).real Set.univ
      have hM_pos : 0 < M := by
        dsimp [M]; rw [sphereMeasure_real_univ (by norm_num)]
        exact mul_pos (by norm_num) (omega_n_pos 3)
      let c : ℝ := max (1 / 2) (1 - ε / M)
      have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hc_lt1 : c < 1 := max_lt (by norm_num) (by linarith [div_pos hε hM_pos])
      have hy_mem : ({y₀} : Set (Sph 3)) ⊆ sphereCap y₀ c := by
        intro y hy
        rw [mem_singleton_iff] at hy; rw [hy]
        change c < ⟪(y₀ : Euc 3), (y₀ : Euc 3)⟫_ℝ
        rw [real_inner_self_eq_norm_sq, sph_unit_norm]; linarith
      have hcap : (sphereMeasure 3).real (sphereCap y₀ c) = ((1 - c) / 2) * M :=
        sphereMeasure_real_cap_dim3 y₀ hc_pos hc_lt1
      have h1mc : 1 - c ≤ ε / M := by
        dsimp [c]; linarith [le_max_right (1 / 2 : ℝ) (1 - ε / M)]
      calc
        (sphereMeasure 3).real {y₀} ≤ (sphereMeasure 3).real (sphereCap y₀ c) :=
          measureReal_mono hy_mem
        _ = ((1 - c) / 2) * M := hcap
        _ ≤ ((ε / M) / 2) * M := by gcongr
        _ = ε / 2 := by field_simp [hM_pos.ne']
        _ ≤ ε := by linarith
    · have hn_pos : 0 < n := by omega
      set M := (sphereMeasure n).real Set.univ
      have hM_pos : 0 < M := by
        dsimp [M]; rw [sphereMeasure_real_univ hn_pos]
        exact mul_pos (by exact_mod_cast hn_pos) (omega_n_pos n)
      let c : ℝ := max (1 / 2) (1 - ε / (4 * M))
      have hc_half : 1 / 2 ≤ c := le_max_left _ _
      have hc_pos : 0 < c := by linarith
      have hc_lt1 : c < 1 :=
        max_lt (by norm_num) (by linarith [div_pos hε (by positivity : 0 < 4 * M)])
      have hy_mem : ({y₀} : Set (Sph n)) ⊆ sphereCap y₀ c := by
        intro y hy
        rw [mem_singleton_iff] at hy; rw [hy]
        change c < ⟪(y₀ : Euc n), (y₀ : Euc n)⟫_ℝ
        rw [real_inner_self_eq_norm_sq, sph_unit_norm]; linarith
      have hcap : (sphereMeasure n).real (sphereCap y₀ c) ≤
          ((1 - c ^ 2) ^ (((n : ℝ) - 1) / 2) /
            (Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) * c)) * M :=
        (sphereMeasure_real_cap_lt_ge4 hn4 y₀ hc_pos hc_lt1).le
      have h1mc2_pos : 0 < 1 - c ^ 2 := by
        have : c ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith) hc_lt1
        linarith
      have h1mc2_lt1 : 1 - c ^ 2 ≤ 1 := by nlinarith
      have hexp_ge1 : 1 ≤ ((n : ℝ) - 1) / 2 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      have hrp_le : (1 - c ^ 2) ^ (((n : ℝ) - 1) / 2) ≤ 1 - c ^ 2 :=
        (Real.rpow_le_rpow_of_exponent_ge h1mc2_pos h1mc2_lt1 hexp_ge1).trans_eq
          (Real.rpow_one _)
      have hden_ge : 1 / 2 ≤ Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) * c := by
        have hs_ge1 : 1 ≤ Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) := by
          calc
            (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) := by
              apply Real.sqrt_le_sqrt
              have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
              nlinarith [Real.pi_gt_three]
        nlinarith
      have h1mc : 1 - c ≤ ε / (4 * M) := by
        dsimp [c]; linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (4 * M))]
      have h1mc2_le : 1 - c ^ 2 ≤ 2 * (1 - c) := by
        calc
          1 - c ^ 2 = (1 + c) * (1 - c) := by ring
          _ ≤ 2 * (1 - c) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      calc
        (sphereMeasure n).real {y₀} ≤ (sphereMeasure n).real (sphereCap y₀ c) :=
          measureReal_mono hy_mem
        _ ≤ ((1 - c ^ 2) ^ (((n : ℝ) - 1) / 2) /
              (Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) * c)) * M := hcap
        _ ≤ ((1 - c ^ 2) / (1 / 2)) * M := by
              apply mul_le_mul_of_nonneg_right _ hM_pos.le
              exact div_le_div₀ (by linarith) hrp_le (by norm_num) hden_ge
        _ ≤ (4 * (1 - c)) * M := by
              apply mul_le_mul_of_nonneg_right _ hM_pos.le
              linarith
        _ ≤ (4 * (ε / (4 * M))) * M := by gcongr
        _ = ε := by field_simp [hM_pos.ne']
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal0

/-- Equivalence between the inner-product height (`h₀ < 1`) and geodesic-angle (`ψ ∈ (0, π]`)
definitions of the centered spherical-cap maximal operator on `S^{n-1}` (`n ≥ 3`). -/
theorem sphericalCapMaximal_eq_angle (n : ℕ) (hn : 3 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ENNReal)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphericalCapMaximal n f θ = sphericalCapMaximalAngle n f θ := by
  let S := Sph n
  let σ := sphereMeasure n
  apply le_antisymm
  · apply iSup_le; intro h₀; apply iSup_le; intro hh₀
    rcases le_or_gt (-1 : ℝ) h₀ with hge_neg1 | hlt_neg1
    · let ψ : ℝ := Real.arccos h₀
      have hψ_pos : 0 < ψ := Real.arccos_pos.mpr hh₀
      have hψ_le : ψ ≤ Real.pi := Real.arccos_le_pi h₀
      have hcos : Real.cos ψ = h₀ := Real.cos_arccos hge_neg1 hh₀.le
      refine le_trans (le_of_eq ?_)
        (le_iSup₂ (f := fun ψ (_ : ψ ∈ Ioc 0 Real.pi) =>
          (σ (sphereCap θ (Real.cos ψ)))⁻¹ * ∫⁻ η in sphereCap θ (Real.cos ψ), f η ∂σ)
          ψ ⟨hψ_pos, hψ_le⟩)
      rw [hcos]; rfl
    · -- When `h₀ < -1`, `sphereCap θ h₀ = univ`, which matches `ψ = π` up to null `{-θ}`
      have hcap_univ : sphereCap θ h₀ = Set.univ := by
        ext η
        change h₀ < ⟪(η : Euc n), (θ : Euc n)⟫_ℝ ↔ True
        rw [iff_true]
        have hcs : -1 ≤ ⟪(η : Euc n), (θ : Euc n)⟫_ℝ := by
          have habs := abs_real_inner_le_norm (η : Euc n) (θ : Euc n)
          rw [sph_unit_norm, sph_unit_norm, mul_one] at habs
          exact (abs_le.mp habs).1
        linarith
      let antipode : Sph n := ⟨-(θ : Euc n), by
        rw [Metric.mem_sphere, dist_zero_right, norm_neg, sph_unit_norm]⟩
      have hcap_pi : sphereCap θ (Real.cos Real.pi) = ({antipode} : Set (Sph n))ᶜ := by
        rw [Real.cos_pi]
        ext η
        change -1 < ⟪(η : Euc n), (θ : Euc n)⟫_ℝ ↔ η ≠ antipode
        have hsum_sq : ‖(η : Euc n) + (θ : Euc n)‖ ^ 2 =
            2 + 2 * ⟪(η : Euc n), (θ : Euc n)⟫_ℝ := by
          rw [norm_add_sq_real, sph_unit_norm, sph_unit_norm]; ring
        constructor
        · intro hlt h_eq
          subst h_eq
          change -1 < ⟪-(θ : Euc n), (θ : Euc n)⟫_ℝ at hlt
          rw [inner_neg_left, real_inner_self_eq_norm_sq, sph_unit_norm] at hlt
          linarith
        · intro hne
          by_contra! hle
          have hadd0 : (η : Euc n) + (θ : Euc n) = 0 := by
            apply norm_eq_zero.mp
            have hnn : 0 ≤ ‖(η : Euc n) + (θ : Euc n)‖ ^ 2 := sq_nonneg _
            have hsq0 : ‖(η : Euc n) + (θ : Euc n)‖ ^ 2 = 0 := by linarith
            nlinarith [norm_nonneg ((η : Euc n) + (θ : Euc n))]
          apply hne
          apply Subtype.ext
          exact eq_neg_of_add_eq_zero_left hadd0
      have hnull : σ {antipode} = 0 := sphereMeasure_singleton_eq_zero hn antipode
      have hae : sphereCap θ (Real.cos Real.pi) =ᵐ[σ] Set.univ := by
        rw [hcap_pi]
        have hmem_ae : ∀ᵐ x ∂σ, x ∈ ({antipode} : Set (Sph n))ᶜ :=
          ae_iff.mpr (by simpa using hnull)
        exact hmem_ae.mono fun x hx => ⟨fun _ => mem_univ x, fun _ => hx⟩
      have hmeas_eq : σ (sphereCap θ h₀) = σ (sphereCap θ (Real.cos Real.pi)) := by
        rw [hcap_univ, measure_congr hae]
      have hint_eq : (∫⁻ η in sphereCap θ h₀, f η ∂σ) =
          ∫⁻ η in sphereCap θ (Real.cos Real.pi), f η ∂σ := by
        rw [hcap_univ, setLIntegral_congr hae.symm]
      refine le_trans (le_of_eq ?_)
        (le_iSup₂ (f := fun ψ (_ : ψ ∈ Ioc 0 Real.pi) =>
          (σ (sphereCap θ (Real.cos ψ)))⁻¹ * ∫⁻ η in sphereCap θ (Real.cos ψ), f η ∂σ)
          Real.pi ⟨Real.pi_pos, le_rfl⟩)
      change (σ (sphereCap θ h₀))⁻¹ * (∫⁻ η in sphereCap θ h₀, f η ∂σ) = _
      rw [hmeas_eq, hint_eq]
  · apply iSup_le; intro ψ; apply iSup_le; intro hψ
    have hcos_lt1 : Real.cos ψ < 1 := by
      rcases hψ.2.eq_or_lt with rfl | hlt_pi
      · rw [Real.cos_pi]; norm_num
      · rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hψ.1.le, hlt_pi.le⟩ hψ.1
    exact le_iSup₂ (f := fun h₀ (_ : h₀ < 1) =>
      (σ (sphereCap θ h₀))⁻¹ * ∫⁻ η in sphereCap θ h₀, f η ∂σ) (Real.cos ψ) hcos_lt1

/-- **Pointwise Polar Factorization:**
For every `n ≥ 3`, every `f: S^{n-1} → ℝ≥0∞`, `ρ > 0`, and `θ ∈ S^{n-1}`, the ambient Euclidean
ball maximal operator of `f dσ` at `ρ • θ` is bounded above by the product of `ambientSphereMaximal`
at `ρ • θ` and the centered spherical-cap maximal operator `sphericalCapMaximal` at `θ`. -/
theorem pointwise_polar_factorization (n : ℕ) (hn : 3 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ENNReal)
    {ρ : ℝ} (hρ : 0 < ρ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ambientWeightedSphereMaximal n f (ρ • (θ : EuclideanSpace ℝ (Fin n))) ≤
      ambientSphereMaximal n (ρ • (θ : EuclideanSpace ℝ (Fin n))) * sphericalCapMaximal n f θ := by
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have : Nontrivial (Euc n) := inferInstance
  apply iSup_le; intro r; apply iSup_le; intro hr
  rw [ball_inter_sphere_eq_cap θ hρ hr]
  set h₀ := (ρ ^ 2 + 1 - r ^ 2) / (2 * ρ)
  rcases le_or_gt 1 h₀ with hge1 | hlt1
  · rw [sphereCap_eq_empty_of_one_le θ hge1, Measure.restrict_empty, lintegral_zero_measure,
      mul_zero]
    exact bot_le
  · have hne : (sphereCap θ h₀).Nonempty := ⟨θ, by
      change h₀ < ⟪(θ : Euc n), (θ : Euc n)⟫_ℝ
      rw [real_inner_self_eq_norm_sq, sph_unit_norm]
      linarith⟩
    have hσ_ne0 : sphereMeasure n (sphereCap θ h₀) ≠ 0 :=
      (isOpen_sphereCap θ h₀).measure_ne_zero _ hne
    have hσ_top : sphereMeasure n (sphereCap θ h₀) ≠ ⊤ := measure_ne_top _ _
    have hsplit_mul :
        (volume (Metric.ball (ρ • (θ : Euc n)) r))⁻¹ *
          ∫⁻ y in sphereCap θ h₀, f y ∂(sphereMeasure n) =
        ((volume (Metric.ball (ρ • (θ : Euc n)) r))⁻¹ * sphereMeasure n (sphereCap θ h₀)) *
          ((sphereMeasure n (sphereCap θ h₀))⁻¹ *
            ∫⁻ y in sphereCap θ h₀, f y ∂(sphereMeasure n)) := by
      have h1 : ((volume (Metric.ball (ρ • (θ : Euc n)) r))⁻¹ * sphereMeasure n (sphereCap θ h₀)) *
          ((sphereMeasure n (sphereCap θ h₀))⁻¹ *
            ∫⁻ y in sphereCap θ h₀, f y ∂(sphereMeasure n)) =
          (volume (Metric.ball (ρ • (θ : Euc n)) r))⁻¹ *
            (sphereMeasure n (sphereCap θ h₀) * (sphereMeasure n (sphereCap θ h₀))⁻¹) *
            ∫⁻ y in sphereCap θ h₀, f y ∂(sphereMeasure n) := by ring
      rw [h1, ENNReal.mul_inv_cancel hσ_ne0 hσ_top, mul_one]
    rw [hsplit_mul]
    have hle1 : (volume (Metric.ball (ρ • (θ : Euc n)) r))⁻¹ * sphereMeasure n (sphereCap θ h₀) ≤
        ambientSphereMaximal n (ρ • (θ : Euc n)) := by
      rw [← ball_inter_sphere_eq_cap θ hρ hr]
      exact le_iSup₂ (f := fun r (_ : 0 < r) =>
        (volume (Metric.ball (ρ • (θ : Euc n)) r))⁻¹ *
          sphereMeasure n {y : Sph n | (y : Euc n) ∈ Metric.ball (ρ • (θ : Euc n)) r}) r hr
    have hle2 : (sphereMeasure n (sphereCap θ h₀))⁻¹ *
          (∫⁻ y in sphereCap θ h₀, f y ∂(sphereMeasure n)) ≤ sphericalCapMaximal n f θ :=
      le_iSup₂ (f := fun c (_ : c < 1) =>
        (sphereMeasure n (sphereCap θ c))⁻¹ * ∫⁻ y in sphereCap θ c, f y ∂(sphereMeasure n))
        h₀ hlt1
    exact mul_le_mul' hle1 hle2

/-- `O(n)`-invariance of `ambientSphereMaximal`: its value at `ρ • θ` (`ρ > 0`) is independent
of `θ ∈ S^{n-1}`. -/
theorem ambientSphereMaximal_smul_eq {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ)
    (θ₁ θ₂ : Sph n) :
    ambientSphereMaximal n (ρ • (θ₁ : Euc n)) = ambientSphereMaximal n (ρ • (θ₂ : Euc n)) := by
  unfold ambientSphereMaximal; dsimp only
  congr 1; funext r; congr 1; funext hr
  rw [volume_ball_eq_ofReal_omega hn _ hr, volume_ball_eq_ofReal_omega hn _ hr,
    ball_inter_sphere_eq_cap θ₁ hρ hr, ball_inter_sphere_eq_cap θ₂ hρ hr,
    toSphere_sphereCap_eq θ₁ θ₂]

/-- Lower semicontinuity / open superlevel sets for `ambientWeightedSphereMaximal` (`Measurable f`). -/
theorem isOpen_lt_ambientWeightedSphereMaximal {n : ℕ} (hn : 0 < n)
    {f : Sph n → ENNReal} (_hf : Measurable f) (c : ENNReal) :
    IsOpen {x : Euc n | c < ambientWeightedSphereMaximal n f x} := by
  have heq : {x : Euc n | c < ambientWeightedSphereMaximal n f x} =
      ⋃ (r : ℝ) (_ : 0 < r), {x : Euc n | c < (volume (Metric.ball x r))⁻¹ *
        ∫⁻ y in {y : Sph n | (y : Euc n) ∈ Metric.ball x r}, f y ∂(sphereMeasure n)} := by
    ext x
    simp [ambientWeightedSphereMaximal, lt_iSup_iff]
  rw [heq]
  refine isOpen_iUnion fun r => isOpen_iUnion fun hr => ?_
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  let A : ENNReal := (volume (Metric.ball (0 : Euc n) r))⁻¹
  have hvol_eq : ∀ x : Euc n, (volume (Metric.ball x r))⁻¹ = A := by
    intro x
    dsimp [A]
    rw [volume_ball_eq_ofReal_omega hn x hr, volume_ball_eq_ofReal_omega hn 0 hr]
  let μf : Measure (Sph n) := (sphereMeasure n).withDensity f
  let V : ℕ → Set (Sph n) := fun k =>
    {y : Sph n | ‖(y : Euc n) - x₀‖ < r - 1 / ((k : ℝ) + 1)}
  have hV_mono : Monotone V := by
    intro i j hij y hy
    change ‖(y : Euc n) - x₀‖ < r - 1 / ((j : ℝ) + 1)
    change ‖(y : Euc n) - x₀‖ < r - 1 / ((i : ℝ) + 1) at hy
    have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have hV_union : (⋃ k : ℕ, V k) = {y : Sph n | (y : Euc n) ∈ Metric.ball x₀ r} := by
    ext y
    rw [mem_iUnion, mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨k, hk⟩
      have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      change ‖(y : Euc n) - x₀‖ < r - 1 / ((k : ℝ) + 1) at hk
      linarith
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      exact ⟨k, by change ‖(y : Euc n) - x₀‖ < r - 1 / ((k : ℝ) + 1); linarith⟩
  have hopen_target : MeasurableSet {y : Sph n | (y : Euc n) ∈ Metric.ball x₀ r} :=
    (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  have hx₀' : c < ⨆ k : ℕ, A * μf (V k) := by
    change c < (volume (Metric.ball x₀ r))⁻¹ *
      ∫⁻ y in {y : Sph n | (y : Euc n) ∈ Metric.ball x₀ r}, f y ∂(sphereMeasure n) at hx₀
    rw [hvol_eq x₀, ← withDensity_apply f hopen_target] at hx₀
    change c < A * μf {y : Sph n | (y : Euc n) ∈ Metric.ball x₀ r} at hx₀
    rw [← hV_union, hV_mono.measure_iUnion, ENNReal.mul_iSup] at hx₀
    exact hx₀
  rw [lt_iSup_iff] at hx₀'
  obtain ⟨k, hk⟩ := hx₀'
  refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hmeas_x : MeasurableSet {y : Sph n | (y : Euc n) ∈ Metric.ball x r} :=
    (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  change c < (volume (Metric.ball x r))⁻¹ *
    ∫⁻ y in {y : Sph n | (y : Euc n) ∈ Metric.ball x r}, f y ∂(sphereMeasure n)
  rw [hvol_eq x, ← withDensity_apply f hmeas_x]
  refine lt_of_lt_of_le hk (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le)
  intro y hy
  change ‖(y : Euc n) - x₀‖ < r - 1 / ((k : ℝ) + 1) at hy
  rw [mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
  have htri : ‖(y : Euc n) - x‖ ≤ ‖(y : Euc n) - x₀‖ + ‖x₀ - x‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (y : Euc n) x₀ x
  have hsymm : ‖x₀ - x‖ = ‖x - x₀‖ := norm_sub_rev x₀ x
  linarith

/-- Openness of superlevel sets of `ambientSphereMaximal`. -/
theorem isOpen_lt_ambientSphereMaximal {n : ℕ} (hn : 0 < n) (c : ENNReal) :
    IsOpen {x : Euc n | c < ambientSphereMaximal n x} := by
  have heq : ambientSphereMaximal n = ambientWeightedSphereMaximal n (fun _ => 1) := by
    ext x
    unfold ambientSphereMaximal ambientWeightedSphereMaximal
    simp [lintegral_const]
  rw [heq]
  exact isOpen_lt_ambientWeightedSphereMaximal hn measurable_const c

/-- Polar coordinate representation of Lebesgue `volume` on `ℝⁿ` (`n ≥ 1`) via
`homeomorphUnitSphereProd` (`HaarToSphere.lean`): for any measurable `A ⊆ ℝⁿ`,
`volume A = ∫⁻ θ: S^{n-1}, volumeIoiPow (n - 1) {ρ > 0: ρ • θ ∈ A} ∂(volume.toSphere)`. -/
private theorem volume_eq_polar_lintegral {n : ℕ} (hn : 0 < n) {A : Set (Euc n)}
    (hA : MeasurableSet A) :
    volume A = ∫⁻ θ : Sph n,
      Measure.volumeIoiPow (n - 1) {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ A} ∂(sphereMeasure n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Euc n) := inferInstance
  let emb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set (Euc n)) → Euc n) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Euc n)).compl
  have h1 : volume A = volume (A \ {0}) :=
    (measure_sdiff_null (measure_singleton (0 : Euc n))).symm
  have himg : Subtype.val '' ((Subtype.val : ({0}ᶜ : Set (Euc n)) → Euc n) ⁻¹' A) = A \ {0} := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨y, hy0, hyA, rfl⟩
      exact ⟨hyA, hy0⟩
    · rintro ⟨hxA, hx0⟩
      exact ⟨x, hx0, hxA, rfl⟩
  have hcomap : ((volume : Measure (Euc n)).comap
      (Subtype.val : ({0}ᶜ : Set (Euc n)) → Euc n)) (Subtype.val ⁻¹' A) = volume A := by
    rw [emb.comap_apply, himg, ← h1]
  have hmp := (volume : Measure (Euc n)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace, Fintype.card_fin] at hmp
  let U : Set (Sph n × Ioi (0 : ℝ)) :=
    (homeomorphUnitSphereProd (Euc n)).symm ⁻¹' (Subtype.val ⁻¹' A)
  have hU_meas : MeasurableSet U :=
    (homeomorphUnitSphereProd (Euc n)).symm.continuous.measurable (emb.measurable hA)
  have hpre_U : (homeomorphUnitSphereProd (Euc n)) ⁻¹' U = Subtype.val ⁻¹' A := by
    ext x; simp [U]
  have hprod : volume A = ((sphereMeasure n).prod (Measure.volumeIoiPow (n - 1))) U := by
    rw [← hcomap, ← hpre_U]
    exact hmp.measure_preimage hU_meas.nullMeasurableSet
  rw [hprod, Measure.prod_apply hU_meas]
  rfl

/-- **Unconditional Polar `L log L(S^{n-1}) → L^{1,∞}(ℝⁿ)` Factorization:**
For every `n ≥ 3`, measurable `f: S^{n-1} → ℝ≥0∞`, and `a > 0`,
`a · vol{x ∈ ℝⁿ: ℳ^{(n)}(f dσ)(x) > a} ≤ (535 / 100) · ((σ univ)⁻¹ · ∫⁻ θ, ℳ_{S^{n-1}} f(θ) ∂σ) · σ univ`
(`= (535 / 100) · ∫⁻ θ, sphericalCapMaximal n f θ ∂σ`). -/
theorem polar_llogl_weak_factorization (n : ℕ) (hn : 3 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ENNReal) (hf : Measurable f)
    (a : ℝ) (ha : 0 < a) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    ENNReal.ofReal a *
        volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal a < ambientWeightedSphereMaximal n f x} ≤
      ENNReal.ofReal (535 / 100 : ℝ) *
        ((σ Set.univ)⁻¹ * ∫⁻ θ : S, sphericalCapMaximal n f θ ∂σ) * σ Set.univ := by
  intro S σ
  have hn_pos : 0 < n := by omega
  let ν := Measure.volumeIoiPow (n - 1)
  let e₀ : Sph n := ⟨EuclideanSpace.single ⟨0, hn_pos⟩ 1, by simp [EuclideanSpace.single]⟩
  have hσ_ne0 : σ Set.univ ≠ 0 := by
    rw [sphereMeasure_univ hn_pos]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by exact_mod_cast hn_pos) (omega_n_pos n))).ne'
  have hσ_top : σ Set.univ ≠ ⊤ := measure_ne_top _ _
  -- Step 1: 1D radial weak bound `ofReal b * ν {ρ | ofReal b < ambientSphereMaximal n (ρ • e₀)} ≤ 535/100`
  have hradial : ∀ (b : ℝ), 0 < b →
      ENNReal.ofReal b * ν {ρ : Ioi (0 : ℝ) |
          ENNReal.ofReal b < ambientSphereMaximal n (ρ.1 • (e₀ : Euc n))} ≤
        ENNReal.ofReal (535 / 100 : ℝ) := by
    intro b hb
    let Ab : Set (Euc n) := {x : Euc n | ENNReal.ofReal b < ambientSphereMaximal n x}
    have hAb_meas : MeasurableSet Ab := (isOpen_lt_ambientSphereMaximal hn_pos _).measurableSet
    have hpol := volume_eq_polar_lintegral hn_pos hAb_meas
    have hconst_fn : (fun θ : Sph n => ν {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ Ab}) =
        fun _ => ν {ρ : Ioi (0 : ℝ) |
          ENNReal.ofReal b < ambientSphereMaximal n (ρ.1 • (e₀ : Euc n))} := by
      funext θ; congr 1; ext ρ
      change ENNReal.ofReal b < ambientSphereMaximal n (ρ.1 • (θ : Euc n)) ↔
        ENNReal.ofReal b < ambientSphereMaximal n (ρ.1 • (e₀ : Euc n))
      rw [ambientSphereMaximal_smul_eq hn_pos ρ.2 θ e₀]
    rw [hconst_fn, lintegral_const] at hpol
    have hsph := sphere_surface_ambient_weak_bound n hn b hb
    change ENNReal.ofReal b * volume Ab ≤ ENNReal.ofReal (535 / 100 : ℝ) * σ Set.univ at hsph
    rw [hpol, ← mul_assoc] at hsph
    have hmul := mul_le_mul_of_nonneg_right hsph (bot_le : 0 ≤ (σ Set.univ)⁻¹)
    rwa [mul_assoc _ (σ Set.univ), ENNReal.mul_inv_cancel hσ_ne0 hσ_top, mul_one,
      mul_assoc, ENNReal.mul_inv_cancel hσ_ne0 hσ_top, mul_one] at hmul
  -- Step 2: Polar decomposition of `Ea:= {x | ofReal a < ambientWeightedSphereMaximal n f x}`
  let Ea : Set (Euc n) := {x : Euc n | ENNReal.ofReal a < ambientWeightedSphereMaximal n f x}
  have hEa_meas : MeasurableSet Ea :=
    (isOpen_lt_ambientWeightedSphereMaximal hn_pos hf _).measurableSet
  have hpol_Ea := volume_eq_polar_lintegral hn_pos hEa_meas
  rw [hpol_Ea]
  have hmeas_slice : Measurable (fun θ : Sph n => ν {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ Ea}) := by
    let emb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set (Euc n)) → Euc n) :=
      MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Euc n)).compl
    let U : Set (Sph n × Ioi (0 : ℝ)) :=
      (homeomorphUnitSphereProd (Euc n)).symm ⁻¹' (Subtype.val ⁻¹' Ea)
    have hU_meas : MeasurableSet U :=
      (homeomorphUnitSphereProd (Euc n)).symm.continuous.measurable (emb.measurable hEa_meas)
    have hfun_eq : (fun θ : Sph n => ν {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ Ea}) =
        fun θ : Sph n => ν (Prod.mk θ ⁻¹' U) := rfl
    rw [hfun_eq]
    exact measurable_measure_prodMk_left hU_meas
  rw [← lintegral_const_mul _ hmeas_slice]
  -- Step 3: Pointwise bound in `θ`
  have hpt : ∀ θ : Sph n,
      ENNReal.ofReal a * ν {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ Ea} ≤
        ENNReal.ofReal (535 / 100 : ℝ) * sphericalCapMaximal n f θ := by
    intro θ
    set K := sphericalCapMaximal n f θ
    rcases eq_or_ne K 0 with hK0 | hK_ne0
    · have hemp : {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ Ea} = ∅ := by
        ext ρ
        change ENNReal.ofReal a < ambientWeightedSphereMaximal n f (ρ.1 • (θ : Euc n)) ↔ False
        rw [iff_false, not_lt]
        have hfac := pointwise_polar_factorization n hn f ρ.2 θ
        change ambientWeightedSphereMaximal n f (ρ.1 • (θ : Euc n)) ≤
          ambientSphereMaximal n (ρ.1 • (θ : Euc n)) * K at hfac
        rw [hK0, mul_zero] at hfac
        exact hfac.trans bot_le
      rw [hemp, measure_empty, mul_zero, hK0, mul_zero]
    · rcases eq_or_ne K ⊤ with hK_top | hK_top
      · have hrhs_top : ENNReal.ofReal (535 / 100 : ℝ) * K = ⊤ := by
          rw [hK_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
        rw [hrhs_top]
        exact le_top
      · let k : ℝ := K.toReal
        have hk_pos : 0 < k := ENNReal.toReal_pos hK_ne0 hK_top
        have hK_eq : K = ENNReal.ofReal k := (ENNReal.ofReal_toReal hK_top).symm
        have hsub_ρ : {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ Ea} ⊆
            {ρ : Ioi (0 : ℝ) |
              ENNReal.ofReal (a / k) < ambientSphereMaximal n (ρ.1 • (e₀ : Euc n))} := by
          intro ρ hρ_mem
          change ENNReal.ofReal a < ambientWeightedSphereMaximal n f (ρ.1 • (θ : Euc n)) at hρ_mem
          have hfac := pointwise_polar_factorization n hn f ρ.2 θ
          have hlt_prod : ENNReal.ofReal a <
              ambientSphereMaximal n (ρ.1 • (e₀ : Euc n)) * ENNReal.ofReal k := by
            rw [← ambientSphereMaximal_smul_eq hn_pos ρ.2 θ e₀, ← hK_eq]
            exact lt_of_lt_of_le hρ_mem hfac
          have hak_eq : ENNReal.ofReal a = ENNReal.ofReal (a / k) * ENNReal.ofReal k := by
            rw [← ENNReal.ofReal_mul (div_nonneg ha.le hk_pos.le), div_mul_cancel₀ _ hk_pos.ne']
          rw [hak_eq] at hlt_prod
          change ENNReal.ofReal (a / k) < ambientSphereMaximal n (ρ.1 • (e₀ : Euc n))
          by_contra! hle
          exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hle bot_le)) hlt_prod
        have hrad := hradial (a / k) (div_pos ha hk_pos)
        calc
          ENNReal.ofReal a * ν {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ Ea}
            ≤ ENNReal.ofReal a * ν {ρ : Ioi (0 : ℝ) |
                ENNReal.ofReal (a / k) < ambientSphereMaximal n (ρ.1 • (e₀ : Euc n))} :=
              mul_le_mul_of_nonneg_left (measure_mono hsub_ρ) bot_le
          _ = ENNReal.ofReal k * (ENNReal.ofReal (a / k) * ν {ρ : Ioi (0 : ℝ) |
                ENNReal.ofReal (a / k) < ambientSphereMaximal n (ρ.1 • (e₀ : Euc n))}) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hk_pos.le, mul_div_cancel₀ _ hk_pos.ne']
          _ ≤ ENNReal.ofReal k * ENNReal.ofReal (535 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left hrad bot_le
          _ = ENNReal.ofReal (535 / 100 : ℝ) * K := by
              rw [← hK_eq, mul_comm]
  have hint_le : (∫⁻ θ : Sph n,
      ENNReal.ofReal a * ν {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ Ea} ∂σ) ≤
      ENNReal.ofReal (535 / 100 : ℝ) * ∫⁻ θ : Sph n, sphericalCapMaximal n f θ ∂σ := by
    calc
      (∫⁻ θ : Sph n, ENNReal.ofReal a * ν {ρ : Ioi (0 : ℝ) | ρ.1 • (θ : Euc n) ∈ Ea} ∂σ)
        ≤ ∫⁻ θ : Sph n, ENNReal.ofReal (535 / 100 : ℝ) * sphericalCapMaximal n f θ ∂σ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (535 / 100 : ℝ) * ∫⁻ θ : Sph n, sphericalCapMaximal n f θ ∂σ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine hint_le.trans_eq ?_
  have hcancel : ((σ Set.univ)⁻¹ * ∫⁻ θ : Sph n, sphericalCapMaximal n f θ ∂σ) * σ Set.univ =
      ((σ Set.univ)⁻¹ * σ Set.univ) * ∫⁻ θ : Sph n, sphericalCapMaximal n f θ ∂σ := by ring
  rw [mul_assoc, hcancel, ENNReal.inv_mul_cancel hσ_ne0 hσ_top, one_mul]

/-- Direct unnormalized form of `polar_llogl_weak_factorization` (`(1.23)` with `< 5.35` constant). -/
theorem polar_llogl_weak_factorization_direct (n : ℕ) (hn : 3 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ENNReal) (hf : Measurable f)
    (a : ℝ) (ha : 0 < a) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    ENNReal.ofReal a *
        volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal a < ambientWeightedSphereMaximal n f x} ≤
      ENNReal.ofReal (535 / 100 : ℝ) * ∫⁻ θ : S, sphericalCapMaximal n f θ ∂σ := by
  intro S σ
  have hn_pos : 0 < n := by omega
  have hσ_ne0 : σ Set.univ ≠ 0 := by
    rw [sphereMeasure_univ hn_pos]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by exact_mod_cast hn_pos) (omega_n_pos n))).ne'
  have hσ_top : σ Set.univ ≠ ⊤ := measure_ne_top _ _
  have h535 := polar_llogl_weak_factorization n hn f hf a ha
  dsimp only at h535
  have hcancel : ENNReal.ofReal (535 / 100 : ℝ) *
      ((σ Set.univ)⁻¹ * ∫⁻ θ : S, sphericalCapMaximal n f θ ∂σ) * σ Set.univ =
      ENNReal.ofReal (535 / 100 : ℝ) * ∫⁻ θ : S, sphericalCapMaximal n f θ ∂σ := by
    have h1 : ((σ Set.univ)⁻¹ * ∫⁻ θ : S, sphericalCapMaximal n f θ ∂σ) * σ Set.univ =
        ((σ Set.univ)⁻¹ * σ Set.univ) * ∫⁻ θ : S, sphericalCapMaximal n f θ ∂σ := by ring
    rw [mul_assoc, h1, ENNReal.inv_mul_cancel hσ_ne0 hσ_top, one_mul]
  rwa [hcancel] at h535

/-- Direct simplified form of `polar_llogl_weak_factorization` (`(1.23)` with constant `≤ 6`). -/
theorem polar_llogl_weak_factorization_le_six (n : ℕ) (hn : 3 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ENNReal) (hf : Measurable f)
    (a : ℝ) (ha : 0 < a) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    ENNReal.ofReal a *
        volume {x : EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal a < ambientWeightedSphereMaximal n f x} ≤
      ENNReal.ofReal 6 * ∫⁻ θ : S, sphericalCapMaximal n f θ ∂σ :=
  (polar_llogl_weak_factorization_direct n hn f hf a ha).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) bot_le)

/-! ## 5. Unconditional `O(1)` Bellman Product-Cascade Bound -/

/-- `B`-fold multi-scale overshoot cascade `⨆ b₀: Fin B, Z b₀ (u b₀) * ∏_{b > b₀} W b (u b)`
on a product space `∀ b: Fin B, Ω b`. -/
noncomputable def bellmanCascade {B : ℕ} {Ω : Fin B → Type*}
    (W Z : ∀ b : Fin B, Ω b → ENNReal) (u : ∀ b : Fin B, Ω b) : ENNReal :=
  ⨆ b₀ : Fin B, Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)

theorem measurable_bellmanCascade {B : ℕ} {Ω : Fin B → Type*} [∀ b, MeasurableSpace (Ω b)]
    {W Z : ∀ b : Fin B, Ω b → ENNReal}
    (hW : ∀ b, Measurable (W b)) (hZ : ∀ b, Measurable (Z b)) :
    Measurable (bellmanCascade W Z) := by
  unfold bellmanCascade
  refine Measurable.iSup fun b₀ => ((hZ b₀).comp (measurable_pi_apply b₀)).mul ?_
  exact Finset.measurable_prod _ fun b _ => (hW b).comp (measurable_pi_apply b)

/-- Recursive Bellman decomposition of `bellmanCascade` on `Fin (k + 1)` at `Fin.last k` (`k ≥ 1`). -/
private theorem bellmanCascade_succ {k : ℕ} {Ω : Fin (k + 1) → Type*} [∀ b, MeasurableSpace (Ω b)]
    (W Z : ∀ b : Fin (k + 1), Ω b → ENNReal) (u : ∀ b : Fin (k + 1), Ω b) :
    let e := MeasurableEquiv.piFinSuccAbove Ω (Fin.last k)
    let W' : ∀ j : Fin k, Ω ((Fin.last k).succAbove j) → ENNReal :=
      fun j => W ((Fin.last k).succAbove j)
    let Z' : ∀ j : Fin k, Ω ((Fin.last k).succAbove j) → ENNReal :=
      fun j => Z ((Fin.last k).succAbove j)
    bellmanCascade W Z u =
      max (Z (Fin.last k) ((e u).1))
        (W (Fin.last k) ((e u).1) * bellmanCascade W' Z' ((e u).2)) := by
  intro e W' Z'
  have he1 : (e u).1 = u (Fin.last k) := rfl
  have he2 : ∀ j : Fin k, (e u).2 j = u ((Fin.last k).succAbove j) := fun _ => rfl
  have hlast_filter : Finset.univ.filter (Fin.last k < ·) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    exact Fin.le_last b
  have hsucc_eq : ∀ j : Fin k, (Fin.last k).succAbove j = j.castSucc :=
    fun j => congr_fun Fin.succAbove_last j
  have hcast_prod : ∀ j : Fin k,
      ∏ b ∈ Finset.univ.filter (j.castSucc < ·), W b (u b) =
        W (Fin.last k) (u (Fin.last k)) *
          ∏ i ∈ Finset.univ.filter (j < ·), W' i ((e u).2 i) := by
    intro j
    let emb : Fin k ↪ Fin (k + 1) := ⟨(Fin.last k).succAbove, Fin.succAbove_right_injective⟩
    have hset_eq : Finset.univ.filter (j.castSucc < ·) =
        insert (Fin.last k) ((Finset.univ.filter (j < ·)).map emb) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      rcases eq_or_ne b (Fin.last k) with rfl | hne
      · simp [Fin.castSucc_lt_last j]
      · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
        simp only [hsucc_eq, Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, exists_eq_right,
          Fin.castSucc_lt_castSucc_iff]
    have hnot_mem : Fin.last k ∉ (Finset.univ.filter (j < ·)).map emb := by
      simp [emb, Fin.castSucc_ne_last]
    rw [hset_eq, Finset.prod_insert hnot_mem, Finset.prod_map]
    rfl
  unfold bellmanCascade
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · apply iSup_le
    intro b₀
    rcases eq_or_ne b₀ (Fin.last k) with rfl | hne
    · rw [hlast_filter, Finset.prod_empty, mul_one, ← he1]
      exact le_max_left _ _
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
      rw [hcast_prod j]
      refine le_trans (le_of_eq ?_) (le_of_le_of_eq
        (le_iSup (fun i : Fin k =>
          W (Fin.last k) ((e u).1) *
            (Z' i ((e u).2 i) * ∏ m ∈ Finset.univ.filter (i < ·), W' m ((e u).2 m))) j)
        rfl |>.trans (le_max_right _ _))
      dsimp [Z', W']
      rw [he1, he2, hsucc_eq]
      ring
  · apply max_le
    · rw [he1]
      have h := le_iSup (fun b₀ : Fin (k + 1) =>
        Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)) (Fin.last k)
      rwa [hlast_filter, Finset.prod_empty, mul_one] at h
    · apply iSup_le
      intro j
      have h := le_iSup (fun b₀ : Fin (k + 1) =>
        Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)) j.castSucc
      refine le_trans (le_of_eq ?_) h
      rw [hcast_prod j]
      dsimp [Z', W']
      rw [he1, he2, hsucc_eq]
      ring

/-- **General `B`-Fold Bellman Product-Cascade Theorem (Strict `1 < θ` Form):**
Under the decomposed tail weak-`(1,1)` hypothesis `(3.5)` for `1 < θ`, the `B`-fold product
cascade on `Measure.pi m` satisfies `α · P(S_B > α) ≤ 2h + 2c` for every `B ≥ 1` and `α > 0`. -/
theorem bellman_product_cascade_bound_strict {B : ℕ} (hB : 0 < B)
    {Ω : Fin B → Type*} [∀ b, MeasurableSpace (Ω b)]
    (m : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (m b)]
    (W Z : ∀ b, Ω b → ENNReal)
    (hW_meas : ∀ b, Measurable (W b)) (hZ_meas : ∀ b, Measurable (Z b))
    (hW_int : ∀ b, ∫⁻ u, W b u ∂(m b) ≤ 1)
    {c h : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ h)
    (htail : ∀ b : Fin B, ∀ θ : ℝ, 1 < θ →
      ENNReal.ofReal (2 * c * θ) * m b {u | ENNReal.ofReal (2 * c * θ) < Z b u} ≤
        ENNReal.ofReal (2 * h) *
          (1 - ∫⁻ u in {u | W b u ≤ ENNReal.ofReal θ}, W b u ∂(m b))) :
    ∀ (α : ℝ), 0 < α →
      ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α <
          ⨆ b₀ : Fin B, Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)} ≤
        ENNReal.ofReal (2 * h + 2 * c) := by
  change ∀ (α : ℝ), 0 < α →
    ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u} ≤
      ENNReal.ofReal (2 * h + 2 * c)
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
  clear hB
  induction k with
  | zero =>
      intro α _hα
      rcases le_or_gt α (2 * c) with hlow | hhigh
      · have hprob : (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u} ≤ 1 := by
          simpa using prob_le_one
        calc
          ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u}
            ≤ ENNReal.ofReal α * 1 := mul_le_mul_of_nonneg_left hprob bot_le
          _ = ENNReal.ofReal α := mul_one _
          _ ≤ ENNReal.ofReal (2 * h + 2 * c) := ENNReal.ofReal_le_ofReal (by linarith)
      · let : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
        let θ : ℝ := α / (2 * c)
        have hc_pos : 0 < 2 * c := by linarith
        have hθ_gt1 : 1 < θ := (one_lt_div hc_pos).mpr hhigh
        have hα_eq : 2 * c * θ = α := by dsimp [θ]; field_simp [hc_pos.ne']
        have hmp := measurePreserving_piUnique m
        let S0 : Set (Ω default) := {v | ENNReal.ofReal α < Z default v}
        have hS0_meas : MeasurableSet S0 := measurableSet_lt measurable_const (hZ_meas default)
        have hpre : (MeasurableEquiv.piUnique Ω) ⁻¹' S0 =
            {u : ∀ b : Fin (0 + 1), Ω b | ENNReal.ofReal α < bellmanCascade W Z u} := by
          ext u
          change ENNReal.ofReal α < Z default (u default) ↔
            ENNReal.ofReal α < bellmanCascade W Z u
          have hcasc : bellmanCascade W Z u = Z default (u default) := by
            unfold bellmanCascade
            rw [iSup_unique]
            have hemp : Finset.univ.filter ((default : Fin (0 + 1)) < ·) = ∅ := by
              ext b; simp [Subsingleton.elim b default]
            rw [hemp, Finset.prod_empty, mul_one]
          rw [hcasc]
        have hmeas_eq : (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u} =
            m default S0 := by
          rw [← hpre]
          exact hmp.measure_preimage hS0_meas.nullMeasurableSet
        rw [hmeas_eq]; dsimp only [S0]; rw [← hα_eq]
        calc
          ENNReal.ofReal (2 * c * θ) * m default {v | ENNReal.ofReal (2 * c * θ) < Z default v}
            ≤ ENNReal.ofReal (2 * h) *
                (1 - ∫⁻ v in {v | W default v ≤ ENNReal.ofReal θ}, W default v ∂(m default)) :=
              htail default θ hθ_gt1
          _ ≤ ENNReal.ofReal (2 * h) * 1 := mul_le_mul_of_nonneg_left tsub_le_self bot_le
          _ = ENNReal.ofReal (2 * h) := mul_one _
          _ ≤ ENNReal.ofReal (2 * h + 2 * c) := ENNReal.ofReal_le_ofReal (by linarith)
  | succ k ih =>
      intro α hα
      rcases le_or_gt α (2 * c) with hlow | hhigh
      · have hprob : (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u} ≤ 1 := by
          simpa using prob_le_one
        calc
          ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u}
            ≤ ENNReal.ofReal α * 1 := mul_le_mul_of_nonneg_left hprob bot_le
          _ = ENNReal.ofReal α := mul_one _
          _ ≤ ENNReal.ofReal (2 * h + 2 * c) := ENNReal.ofReal_le_ofReal (by linarith)
      · let θ : ℝ := α / (2 * c)
        have hc_pos : 0 < 2 * c := by linarith
        have hθ_gt1 : 1 < θ := (one_lt_div hc_pos).mpr hhigh
        have hα_eq : 2 * c * θ = α := by dsimp [θ]; field_simp [hc_pos.ne']
        let idxL : Fin (k + 2) := Fin.last (k + 1)
        let Ω' : Fin (k + 1) → Type _ := fun j => Ω (idxL.succAbove j)
        let m' : ∀ j : Fin (k + 1), Measure (Ω' j) := fun j => m (idxL.succAbove j)
        let W' : ∀ j : Fin (k + 1), Ω' j → ENNReal := fun j => W (idxL.succAbove j)
        let Z' : ∀ j : Fin (k + 1), Ω' j → ENNReal := fun j => Z (idxL.succAbove j)
        have ih_tail := ih m' W' Z'
          (fun j => hW_meas (idxL.succAbove j))
          (fun j => hZ_meas (idxL.succAbove j))
          (fun j => hW_int (idxL.succAbove j))
          (fun j t ht => htail (idxL.succAbove j) t ht)
        let e := MeasurableEquiv.piFinSuccAbove Ω idxL
        have hmp := measurePreserving_piFinSuccAbove m idxL
        let P_init : Measure (∀ j : Fin (k + 1), Ω' j) := Measure.pi m'
        let mL : Measure (Ω idxL) := m idxL
        let WL := W idxL
        let ZL := Z idxL
        -- Null set `{v | WL v = ⊤}` has measure `0` since `∫⁻ WL ≤ 1 < ⊤`
        have hWL_ae_lt : ∀ᵐ v ∂mL, WL v < ⊤ :=
          ae_lt_top (hW_meas idxL) ((hW_int idxL).trans_lt ENNReal.one_lt_top).ne
        have hWL_top_null : mL {v | WL v = ⊤} = 0 := by
          have h := ae_iff.mp hWL_ae_lt
          convert h using 2
          ext v; simp [lt_top_iff_ne_top]
        -- Express `{u | ofReal α < bellmanCascade W Z u}` in `(mL.prod P_init)`
        let U_prod : Set (Ω idxL × (∀ j : Fin (k + 1), Ω' j)) :=
          {p | ENNReal.ofReal α < max (ZL p.1) (WL p.1 * bellmanCascade W' Z' p.2)}
        have hU_meas : MeasurableSet U_prod := by
          apply measurableSet_lt measurable_const
          exact ((hZ_meas idxL).comp measurable_fst).max
            (((hW_meas idxL).comp measurable_fst).mul
              ((measurable_bellmanCascade (fun j => hW_meas _) (fun j => hZ_meas _)).comp
                measurable_snd))
        have hpre_U : e ⁻¹' U_prod = {u | ENNReal.ofReal α < bellmanCascade W Z u} := by
          ext u
          change ENNReal.ofReal α <
              max (ZL (e u).1) (WL (e u).1 * bellmanCascade W' Z' (e u).2) ↔
            ENNReal.ofReal α < bellmanCascade W Z u
          rw [bellmanCascade_succ W Z u]
        have hpi_eq : (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u} =
            (mL.prod P_init) U_prod := by
          rw [← hpre_U]
          exact hmp.measure_preimage hU_meas.nullMeasurableSet
        -- Decompose `U_prod ⊆ U_top ∪ (U_Z ∪ U_W)`
        let U_top : Set (Ω idxL × (∀ j : Fin (k + 1), Ω' j)) := {v | WL v = ⊤} ×ˢ Set.univ
        let U_Z : Set (Ω idxL × (∀ j : Fin (k + 1), Ω' j)) :=
          {v | ENNReal.ofReal α < ZL v} ×ˢ Set.univ
        let U_W : Set (Ω idxL × (∀ j : Fin (k + 1), Ω' j)) :=
          {p | 0 < WL p.1 ∧ WL p.1 < ⊤ ∧
            ENNReal.ofReal α < WL p.1 * bellmanCascade W' Z' p.2}
        have hUW_meas : MeasurableSet U_W := by
          have heq : U_W = {p | 0 < WL p.1} ∩
              ({p | WL p.1 < ⊤} ∩ {p | ENNReal.ofReal α < WL p.1 * bellmanCascade W' Z' p.2}) := by
            ext p; simp [U_W]
          rw [heq]
          refine (measurableSet_lt measurable_const ((hW_meas idxL).comp measurable_fst)).inter
            ((measurableSet_lt ((hW_meas idxL).comp measurable_fst) measurable_const).inter ?_)
          exact measurableSet_lt measurable_const
            (((hW_meas idxL).comp measurable_fst).mul
              ((measurable_bellmanCascade (fun j => hW_meas _) (fun j => hZ_meas _)).comp
                measurable_snd))
        have hU_sub : U_prod ⊆ U_top ∪ (U_Z ∪ U_W) := by
          intro p hp
          change ENNReal.ofReal α < max (ZL p.1) (WL p.1 * bellmanCascade W' Z' p.2) at hp
          rcases eq_or_ne (WL p.1) ⊤ with htop | hne_top
          · exact Or.inl ⟨htop, mem_univ _⟩
          apply Or.inr
          rw [lt_max_iff] at hp
          rcases hp with hpZ | hpW
          · exact Or.inl ⟨hpZ, mem_univ _⟩
          · apply Or.inr
            have hpos_WL : 0 < WL p.1 := by
              by_contra! hle0
              have hz0 : WL p.1 = 0 := le_antisymm hle0 bot_le
              rw [hz0, zero_mul] at hpW
              exact not_lt_bot hpW
            exact ⟨hpos_WL, hne_top.lt_top, hpW⟩
        have hUtop_zero : (mL.prod P_init) U_top = 0 := by
          rw [Measure.prod_prod, hWL_top_null, zero_mul]
        have hUZ_eq : (mL.prod P_init) U_Z = mL {v | ENNReal.ofReal α < ZL v} := by
          rw [Measure.prod_prod, measure_univ, mul_one]
        have hUW_eq : ENNReal.ofReal α * (mL.prod P_init) U_W =
            ∫⁻ v : Ω idxL, ENNReal.ofReal α * P_init (Prod.mk v ⁻¹' U_W) ∂mL := by
          rw [Measure.prod_apply hUW_meas,
            ← lintegral_const_mul _ (measurable_measure_prodMk_left hUW_meas)]
        -- Bound `ENNReal.ofReal α * P_init (Prod.mk v ⁻¹' U_W)` pointwise in `v`
        let E_low : Set (Ω idxL) := {v | WL v ≤ ENNReal.ofReal θ}
        let E_high : Set (Ω idxL) := {v | ENNReal.ofReal θ < WL v}
        have hElow_meas : MeasurableSet E_low :=
          measurableSet_le (hW_meas idxL) measurable_const
        have hEhigh_meas : MeasurableSet E_high :=
          measurableSet_lt measurable_const (hW_meas idxL)
        have hpt_W : ∀ v : Ω idxL,
            ENNReal.ofReal α * P_init (Prod.mk v ⁻¹' U_W) ≤
              E_low.indicator (fun x => ENNReal.ofReal (2 * h + 2 * c) * WL x) v +
                E_high.indicator (fun x => ENNReal.ofReal (2 * c) * WL x) v := by
          intro v
          rcases le_or_gt (WL v) (ENNReal.ofReal θ) with hv_le | hv_gt
          · have hv_low : v ∈ E_low := hv_le
            have hv_nhigh : v ∉ E_high := not_lt_of_ge hv_le
            rw [indicator_of_mem hv_low, indicator_of_notMem hv_nhigh, add_zero]
            rcases eq_or_ne (WL v) 0 with hv0 | hv_ne0
            · have hemp : Prod.mk v ⁻¹' U_W = ∅ := by
                ext u'; simp [U_W, hv0]
              rw [hemp, measure_empty, mul_zero, hv0, mul_zero]
            · have hv_top : WL v ≠ ⊤ := (hv_le.trans_lt ENNReal.ofReal_lt_top).ne
              let w : ℝ := (WL v).toReal
              have hw_pos : 0 < w := ENNReal.toReal_pos hv_ne0 hv_top
              have hWL_eq : WL v = ENNReal.ofReal w := (ENNReal.ofReal_toReal hv_top).symm
              have hsub_u' : Prod.mk v ⁻¹' U_W ⊆
                  {u' | ENNReal.ofReal (α / w) < bellmanCascade W' Z' u'} := by
                intro u' hu'
                have hpW : ENNReal.ofReal α < WL v * bellmanCascade W' Z' u' := hu'.2.2
                rw [hWL_eq] at hpW
                have hαw : ENNReal.ofReal α = ENNReal.ofReal w * ENNReal.ofReal (α / w) := by
                  rw [← ENNReal.ofReal_mul hw_pos.le, mul_div_cancel₀ _ hw_pos.ne']
                rw [hαw] at hpW
                change ENNReal.ofReal (α / w) < bellmanCascade W' Z' u'
                by_contra! hle
                exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hle bot_le)) hpW
              have hih := ih_tail (α / w) (div_pos hα hw_pos)
              calc
                ENNReal.ofReal α * P_init (Prod.mk v ⁻¹' U_W)
                  ≤ ENNReal.ofReal α *
                      P_init {u' | ENNReal.ofReal (α / w) < bellmanCascade W' Z' u'} :=
                    mul_le_mul_of_nonneg_left (measure_mono hsub_u') bot_le
                _ = ENNReal.ofReal w * (ENNReal.ofReal (α / w) *
                      P_init {u' | ENNReal.ofReal (α / w) < bellmanCascade W' Z' u'}) := by
                    rw [← mul_assoc, ← ENNReal.ofReal_mul hw_pos.le, mul_div_cancel₀ _ hw_pos.ne']
                _ ≤ ENNReal.ofReal w * ENNReal.ofReal (2 * h + 2 * c) :=
                    mul_le_mul_of_nonneg_left hih bot_le
                _ = ENNReal.ofReal (2 * h + 2 * c) * WL v := by rw [← hWL_eq, mul_comm]
          · have hv_nlow : v ∉ E_low := not_le_of_gt hv_gt
            have hv_high : v ∈ E_high := hv_gt
            rw [indicator_of_notMem hv_nlow, indicator_of_mem hv_high, zero_add]
            have hprob_u' : P_init (Prod.mk v ⁻¹' U_W) ≤ 1 := by simpa using prob_le_one
            calc
              ENNReal.ofReal α * P_init (Prod.mk v ⁻¹' U_W)
                ≤ ENNReal.ofReal α * 1 := mul_le_mul_of_nonneg_left hprob_u' bot_le
              _ = ENNReal.ofReal (2 * c) * ENNReal.ofReal θ := by
                    rw [mul_one, ← hα_eq, ENNReal.ofReal_mul hc_pos.le]
              _ ≤ ENNReal.ofReal (2 * c) * WL v :=
                    mul_le_mul_of_nonneg_left hv_gt.le bot_le
        -- Integrate `hpt_W` and combine with `(3.5)`
        let A_low : ENNReal := ∫⁻ v in E_low, WL v ∂mL
        let A_high : ENNReal := ∫⁻ v in E_high, WL v ∂mL
        have hdisj_lh : Disjoint E_low E_high := by
          rw [Set.disjoint_left]
          intro v h1 h2
          change WL v ≤ ENNReal.ofReal θ at h1
          change ENNReal.ofReal θ < WL v at h2
          exact not_lt.mpr h1 h2
        have hunion_lh : E_low ∪ E_high = Set.univ := by
          ext v; simp [E_low, E_high, le_or_gt]
        have hsum_le1 : A_low + A_high ≤ 1 := by
          dsimp [A_low, A_high]
          rw [← lintegral_union hEhigh_meas hdisj_lh, hunion_lh, Measure.restrict_univ]
          exact hW_int idxL
        have hAlow_le1 : A_low ≤ 1 := le_self_add.trans hsum_le1
        have hAhigh_le : A_high ≤ 1 - A_low :=
          ((ENNReal.cancel_of_lt (hAlow_le1.trans_lt ENNReal.one_lt_top)).le_tsub_iff_left
            hAlow_le1).mpr hsum_le1
        have hUW_bound : ENNReal.ofReal α * (mL.prod P_init) U_W ≤
            ENNReal.ofReal (2 * h + 2 * c) * A_low + ENNReal.ofReal (2 * c) * (1 - A_low) := by
          rw [hUW_eq]
          have hm1 : Measurable (E_low.indicator fun x => ENNReal.ofReal (2 * h + 2 * c) * WL x) :=
            (measurable_const.mul (hW_meas idxL)).indicator hElow_meas
          calc
            (∫⁻ v, ENNReal.ofReal α * P_init (Prod.mk v ⁻¹' U_W) ∂mL)
              ≤ ∫⁻ v, (E_low.indicator (fun x => ENNReal.ofReal (2 * h + 2 * c) * WL x) v +
                  E_high.indicator (fun x => ENNReal.ofReal (2 * c) * WL x) v) ∂mL :=
                lintegral_mono hpt_W
            _ = (∫⁻ v, E_low.indicator (fun x => ENNReal.ofReal (2 * h + 2 * c) * WL x) v ∂mL) +
                  (∫⁻ v, E_high.indicator (fun x => ENNReal.ofReal (2 * c) * WL x) v ∂mL) :=
                lintegral_add_left hm1 _
            _ = ENNReal.ofReal (2 * h + 2 * c) * A_low + ENNReal.ofReal (2 * c) * A_high := by
                rw [lintegral_indicator hElow_meas, lintegral_indicator hEhigh_meas,
                  lintegral_const_mul _ (hW_meas idxL), lintegral_const_mul _ (hW_meas idxL)]
            _ ≤ ENNReal.ofReal (2 * h + 2 * c) * A_low + ENNReal.ofReal (2 * c) * (1 - A_low) := by
                gcongr
        have hUZ_bound : ENNReal.ofReal α * (mL.prod P_init) U_Z ≤
            ENNReal.ofReal (2 * h) * (1 - A_low) := by
          rw [hUZ_eq, ← hα_eq]
          exact htail idxL θ hθ_gt1
        rw [hpi_eq]
        calc
          ENNReal.ofReal α * (mL.prod P_init) U_prod
            ≤ ENNReal.ofReal α * (mL.prod P_init) (U_top ∪ (U_Z ∪ U_W)) :=
                mul_le_mul_of_nonneg_left (measure_mono hU_sub) bot_le
          _ ≤ ENNReal.ofReal α * ((mL.prod P_init) U_top +
                ((mL.prod P_init) U_Z + (mL.prod P_init) U_W)) := by
                apply mul_le_mul_of_nonneg_left _ bot_le
                exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
          _ = ENNReal.ofReal α * (mL.prod P_init) U_Z +
                ENNReal.ofReal α * (mL.prod P_init) U_W := by
                rw [hUtop_zero, zero_add, mul_add]
          _ ≤ ENNReal.ofReal (2 * h) * (1 - A_low) +
                (ENNReal.ofReal (2 * h + 2 * c) * A_low +
                  ENNReal.ofReal (2 * c) * (1 - A_low)) :=
                add_le_add hUZ_bound hUW_bound
          _ = ENNReal.ofReal (2 * h + 2 * c) * ((1 - A_low) + A_low) := by
                have hsum_c : ENNReal.ofReal (2 * h + 2 * c) =
                    ENNReal.ofReal (2 * h) + ENNReal.ofReal (2 * c) :=
                  ENNReal.ofReal_add (by linarith) (by linarith)
                rw [hsum_c]
                ring
          _ = ENNReal.ofReal (2 * h + 2 * c) := by
                rw [tsub_add_cancel_of_le hAlow_le1, mul_one]

/-- **General `B`-Fold Bellman Product-Cascade Theorem (`1 ≤ θ` Form):**
For arbitrary probability spaces `(Ω b, m b)` and measurable pairs `(W b, Z b)` satisfying
`W b ≤ᵐ[m b] Z b`, `∫⁻ W b ≤ 1`, and decomposed tail weak-`(1,1)` hypothesis `(3.5)` (`c ≥ 1`,
`h ≥ 0`), the `B`-fold Bellman product cascade is bounded in `L^{1,∞}(Measure.pi m)` by
`2h + 2c` uniformly in `B ≥ 1`. -/
theorem bellman_product_cascade_bound {B : ℕ} (hB : 0 < B)
    {Ω : Fin B → Type*} [∀ b, MeasurableSpace (Ω b)]
    (m : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (m b)]
    (W Z : ∀ b, Ω b → ENNReal)
    (hW_meas : ∀ b, Measurable (W b)) (hZ_meas : ∀ b, Measurable (Z b))
    (_hWZ : ∀ b, W b ≤ᵐ[m b] Z b)
    (hW_int : ∀ b, ∫⁻ u, W b u ∂(m b) ≤ 1)
    {c h : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ h)
    (htail : ∀ b : Fin B, ∀ θ : ℝ, 1 ≤ θ →
      ENNReal.ofReal (2 * c * θ) * m b {u | ENNReal.ofReal (2 * c * θ) < Z b u} ≤
        ENNReal.ofReal (2 * h) *
          (1 - ∫⁻ u in {u | W b u ≤ ENNReal.ofReal θ}, W b u ∂(m b))) :
    ∀ (α : ℝ), 0 < α →
      ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α <
          ⨆ b₀ : Fin B, Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)} ≤
        ENNReal.ofReal (2 * h + 2 * c) :=
  bellman_product_cascade_bound_strict hB m W Z hW_meas hZ_meas hW_int hc hh
    (fun b θ hθ => htail b θ hθ.le)

/-- Full `(1.16)` variant including the pure-density product `∏ b, W b (u b)` inside `max`,
using `W 0 ≤ᵐ[m 0] Z 0` to eliminate `∏ b, W b (u b)` up to a `(Measure.pi m)`-null set. -/
theorem bellman_product_cascade_max_bound {B : ℕ} (hB : 0 < B)
    {Ω : Fin B → Type*} [∀ b, MeasurableSpace (Ω b)]
    (m : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (m b)]
    (W Z : ∀ b, Ω b → ENNReal)
    (hW_meas : ∀ b, Measurable (W b)) (hZ_meas : ∀ b, Measurable (Z b))
    (hWZ : ∀ b, W b ≤ᵐ[m b] Z b)
    (hW_int : ∀ b, ∫⁻ u, W b u ∂(m b) ≤ 1)
    {c h : ℝ} (hc : 1 ≤ c) (hh : 0 ≤ h)
    (htail : ∀ b : Fin B, ∀ θ : ℝ, 1 ≤ θ →
      ENNReal.ofReal (2 * c * θ) * m b {u | ENNReal.ofReal (2 * c * θ) < Z b u} ≤
        ENNReal.ofReal (2 * h) *
          (1 - ∫⁻ u in {u | W b u ≤ ENNReal.ofReal θ}, W b u ∂(m b))) :
    ∀ (α : ℝ), 0 < α →
      ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α <
          max (∏ b : Fin B, W b (u b))
            (⨆ b₀ : Fin B, Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b))} ≤
        ENNReal.ofReal (2 * h + 2 * c) := by
  intro α hα
  let idx0 : Fin B := ⟨0, hB⟩
  have hnull0 : m idx0 {v | ¬ W idx0 v ≤ Z idx0 v} = 0 := ae_iff.mp (hWZ idx0)
  have hnull_pi : (Measure.pi m) ((Function.eval idx0) ⁻¹' {v | ¬ W idx0 v ≤ Z idx0 v}) = 0 :=
    Measure.pi_eval_preimage_null m hnull0
  have hsub : {u : ∀ b : Fin B, Ω b | ENNReal.ofReal α <
      max (∏ b : Fin B, W b (u b)) (bellmanCascade W Z u)} ⊆
      ((Function.eval idx0) ⁻¹' {v | ¬ W idx0 v ≤ Z idx0 v}) ∪
        {u | ENNReal.ofReal α < bellmanCascade W Z u} := by
    intro u hu
    by_cases hle : W idx0 (u idx0) ≤ Z idx0 (u idx0)
    · apply Or.inr
      have hprod_le : (∏ b : Fin B, W b (u b)) ≤ bellmanCascade W Z u := by
        have huniv : (Finset.univ : Finset (Fin B)) =
            insert idx0 (Finset.univ.filter (idx0 < ·)) := by
          ext b
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
          rcases eq_or_ne b idx0 with rfl | hne
          · exact Or.inl rfl
          · exact Or.inr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
        have hnot : idx0 ∉ Finset.univ.filter (idx0 < ·) := by simp
        rw [huniv, Finset.prod_insert hnot]
        exact (mul_le_mul_of_nonneg_right hle bot_le).trans
          (le_iSup (fun b₀ : Fin B =>
            Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)) idx0)
      change ENNReal.ofReal α < max (∏ b : Fin B, W b (u b)) (bellmanCascade W Z u) at hu
      rwa [max_eq_right hprod_le] at hu
    · exact Or.inl hle
  have hmeas_le : (Measure.pi m) {u | ENNReal.ofReal α <
      max (∏ b : Fin B, W b (u b)) (bellmanCascade W Z u)} ≤
      (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u} := by
    calc
      (Measure.pi m) {u | ENNReal.ofReal α < max (∏ b : Fin B, W b (u b)) (bellmanCascade W Z u)}
        ≤ (Measure.pi m) (((Function.eval idx0) ⁻¹' {v | ¬ W idx0 v ≤ Z idx0 v}) ∪
            {u | ENNReal.ofReal α < bellmanCascade W Z u}) := measure_mono hsub
      _ ≤ (Measure.pi m) ((Function.eval idx0) ⁻¹' {v | ¬ W idx0 v ≤ Z idx0 v}) +
            (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u} := measure_union_le _ _
      _ = (Measure.pi m) {u | ENNReal.ofReal α < bellmanCascade W Z u} := by
            rw [hnull_pi, zero_add]
  exact (mul_le_mul_of_nonneg_left hmeas_le bot_le).trans
    (bellman_product_cascade_bound hB m W Z hW_meas hZ_meas hWZ hW_int hc hh htail α hα)

/-! ### Jacobi-Theta Constant `c_𝕋` Bounds and `k = 1` Torus Bellman Corollaries (`§1.1`, `§3.1`) -/

/-- The 1D periodized heat theta constant `c_𝕋 = 1 + 2 ∑_{ℓ=0}^∞ exp(-4π²(ℓ+1)²)`. -/
noncomputable def jacobiThetaConst : ℝ :=
  1 + 2 * ∑' ℓ : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2)

private theorem summable_jacobi_tail :
    Summable (fun ℓ : ℕ => Real.exp (-4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2)) := by
  have hpi2 : (39476 / 1000 : ℝ) < 4 * Real.pi ^ 2 := by
    have hpi : (31415 / 10000 : ℝ) < Real.pi := by
      have := Real.pi_gt_d6
      linarith
    nlinarith
  have hr_lt1 : Real.exp (-118) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr_nn : 0 ≤ Real.exp (-118) := (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun ℓ => ?_)
    ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left (Real.exp (-39476 / 1000)))
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq_ge : 3 * (ℓ : ℝ) + 1 ≤ ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    rcases eq_or_ne ℓ 0 with rfl | hne
    · norm_num
    · have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      nlinarith
  have h1 : (39476 / 1000 : ℝ) * (3 * (ℓ : ℝ) + 1) ≤
      4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
    nlinarith
  linarith

/-- Strict positivity `1 < c_𝕋` (`jacobiThetaConst`). -/
theorem one_lt_jacobiThetaConst : 1 < jacobiThetaConst := by
  unfold jacobiThetaConst
  have h0 : 0 < ∑' ℓ : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) :=
    lt_of_lt_of_le (Real.exp_pos (-4 * Real.pi ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2))
      (summable_jacobi_tail.le_tsum 0 fun k _ => (Real.exp_pos _).le)
  linarith

/-- Sharp upper bound on the one-sided Jacobi tail:
`∑' ℓ: ℕ, exp(-4π²(ℓ+1)²) < (2 / 3) * exp(-39) < exp(-39)`. -/
theorem tsum_jacobi_tail_lt_two_thirds_exp_neg_39 :
    (∑' ℓ : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2)) <
      (2 / 3 : ℝ) * Real.exp (-39) := by
  have hpi2 : (39476 / 1000 : ℝ) < 4 * Real.pi ^ 2 := by
    have := Real.pi_gt_d6
    nlinarith
  have hr_lt1 : Real.exp (-118) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr_nn : 0 ≤ Real.exp (-118) := (Real.exp_pos _).le
  have hle_geom : (∑' ℓ : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2)) ≤
      Real.exp (-39476 / 1000) * (1 - Real.exp (-118))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr_nn hr_lt1, ← tsum_mul_left]
    apply summable_jacobi_tail.tsum_le_tsum _
      ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _)
    intro ℓ
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq_ge : 3 * (ℓ : ℝ) + 1 ≤ ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      rcases eq_or_ne ℓ 0 with rfl | hne
      · norm_num
      · have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        nlinarith
    nlinarith
  -- Bound `exp(-0.476) / (1 - exp(-118)) < 2 / 3`
  have hexp_split : Real.exp (-39476 / 1000) = Real.exp (-39) * Real.exp (-476 / 1000) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hexp_0476 : Real.exp (-476 / 1000) ≤ 1000000 / 1532644 := by
    have h1 := Real.add_one_le_exp (238 / 1000 : ℝ)
    have hge : (1238 / 1000 : ℝ) ≤ Real.exp (238 / 1000) := by linarith
    have hsq : (1238 / 1000 : ℝ) ^ 2 ≤ (Real.exp (238 / 1000)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge 2
    rw [← Real.exp_nat_mul] at hsq
    have hexp_pos : (1532644 / 1000000 : ℝ) ≤ Real.exp (476 / 1000) := by
      have harg : (2 : ℕ) * (238 / 1000 : ℝ) = 476 / 1000 := by norm_num
      rw [harg] at hsq
      linarith
    rw [show (-476 / 1000 : ℝ) = -(476 / 1000) by norm_num, Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1532644 / 1000000) hexp_pos
    norm_num at hinv ⊢
    exact hinv
  have hexp_118 : Real.exp (-118) ≤ 1 / 119 := by
    have h := Real.add_one_le_exp (118 : ℝ)
    rw [show (-118 : ℝ) = -(118 : ℝ) by norm_num, Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 119) (by linarith : (119 : ℝ) ≤ Real.exp 118)
    simpa [one_div] using hinv
  have h1m_inv : (1 - Real.exp (-118))⁻¹ ≤ 119 / 118 := by
    have hsub : (118 / 119 : ℝ) ≤ 1 - Real.exp (-118) := by linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 118 / 119) hsub
    norm_num at hinv ⊢
    exact hinv
  calc
    (∑' ℓ : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2))
      ≤ (Real.exp (-39) * Real.exp (-476 / 1000)) * (1 - Real.exp (-118))⁻¹ := by
          rwa [hexp_split] at hle_geom
    _ ≤ (Real.exp (-39) * (1000000 / 1532644)) * (119 / 118) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_0476 (Real.exp_pos _).le)
            h1m_inv (inv_nonneg.mpr (by linarith)) (by positivity)
    _ = ((1000000 / 1532644 : ℝ) * (119 / 118)) * Real.exp (-39) := by ring
    _ < (2 / 3 : ℝ) * Real.exp (-39) :=
          mul_lt_mul_of_pos_right (by norm_num) (Real.exp_pos (-39))

theorem tsum_jacobi_tail_lt_exp_neg_39 :
    (∑' ℓ : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2)) < Real.exp (-39) :=
  lt_trans tsum_jacobi_tail_lt_two_thirds_exp_neg_39
    (by linarith [Real.exp_pos (-39)])

/-- Sharp upper bounds on `jacobiThetaConst`:
`c_𝕋 < 1 + (4/3) e^{-39} < 1 + 2 e^{-39} < 1 + e^{-38} < 1 + 10^{-16}`. -/
theorem jacobiThetaConst_lt_one_add_four_thirds_exp_neg_39 :
    jacobiThetaConst < 1 + (4 / 3 : ℝ) * Real.exp (-39) := by
  unfold jacobiThetaConst
  linarith [tsum_jacobi_tail_lt_two_thirds_exp_neg_39]

theorem jacobiThetaConst_lt_one_add_two_exp_neg_39 :
    jacobiThetaConst < 1 + 2 * Real.exp (-39) :=
  lt_trans jacobiThetaConst_lt_one_add_four_thirds_exp_neg_39
    (by linarith [Real.exp_pos (-39)])

theorem jacobiThetaConst_lt_one_add_exp_neg_38 :
    jacobiThetaConst < 1 + Real.exp (-38) := by
  refine lt_trans jacobiThetaConst_lt_one_add_four_thirds_exp_neg_39 ?_
  have hsplit : Real.exp (-38) = Real.exp 1 * Real.exp (-39) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have he2 : (4 / 3 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_two
  nlinarith [Real.exp_pos (-39)]

theorem jacobiThetaConst_lt_one_add_ten_pow_neg_16 :
    jacobiThetaConst < 1 + (10 : ℝ) ^ (-16 : ℤ) := by
  refine lt_trans jacobiThetaConst_lt_one_add_two_exp_neg_39 ?_
  have he3 : (19 : ℝ) < Real.exp 3 := by
    have h1 : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (271 / 100 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have he39 : (2 * 10 ^ 16 : ℝ) < Real.exp 39 := by
    have hpow : (19 : ℝ) ^ 13 < (Real.exp 3) ^ 13 :=
      pow_lt_pow_left₀ he3 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hinv : 2 * Real.exp (-39) < (10 : ℝ) ^ (-16 : ℤ) := by
    have hrhs : (10 : ℝ) ^ (-16 : ℤ) = 1 / (10 : ℝ) ^ 16 := by norm_num
    rw [Real.exp_neg, ← div_eq_mul_inv, hrhs,
      div_lt_div_iff₀ (Real.exp_pos 39) (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 16)]
    linarith
  linarith

/-- Lower comparison `1 + exp(-39) < jacobiThetaConst`, certifying that `2 * exp(-4π²) ≈ 1.2395 e^{-39}`
strictly exceeds `1 * exp(-39)` while `jacobiThetaConst < 1 + (4/3) * exp(-39)`. -/
theorem one_add_exp_neg_39_lt_jacobiThetaConst :
    1 + Real.exp (-39) < jacobiThetaConst := by
  unfold jacobiThetaConst
  have h0_le : Real.exp (-4 * Real.pi ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2) ≤
      ∑' ℓ : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) :=
    summable_jacobi_tail.le_tsum 0 fun k _ => (Real.exp_pos _).le
  have hpi2_lt : 4 * Real.pi ^ 2 - 39 < Real.log 2 := by
    have hpi_lt : Real.pi < 31416 / 10000 := by
      have := Real.pi_lt_d6; linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsq : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hpi_lt
    have hlog2 : (693147 / 1000000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    linarith
  have hexp_gt : Real.exp (-39) < 2 * Real.exp (-4 * Real.pi ^ 2) := by
    have h1 : Real.exp (4 * Real.pi ^ 2 - 39) < 2 := by
      rw [← Real.exp_log two_pos]
      exact Real.exp_lt_exp.mpr hpi2_lt
    have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-4 * Real.pi ^ 2))
    rw [← Real.exp_add] at hmul
    have harg : 4 * Real.pi ^ 2 - 39 + -4 * Real.pi ^ 2 = -39 := by ring
    rwa [harg] at hmul
  have hterm0 : Real.exp (-4 * Real.pi ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2) = Real.exp (-4 * Real.pi ^ 2) := by
    norm_num
  rw [hterm0] at h0_le
  linarith

/-- **`k = 1` Torus Bellman Cascade Corollary (`h₁ ≤ 3` Vitali Bound):**
Instantiating `bellman_product_cascade_bound` with `c = jacobiThetaConst` and `0 ≤ h ≤ 3`
(`Lemma 1.1(b)`) yields the dimension-free bound `≤ 8 + (8/3) e^{-39}` (and hence `< 8 + 2 · 10⁻¹⁶`
and `< 8 + 2 e^{-38}`). -/
theorem torus_bellman_cascade_1d_vitali {B : ℕ} (hB : 0 < B)
    {Ω : Fin B → Type*} [∀ b, MeasurableSpace (Ω b)]
    (m : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (m b)]
    (W Z : ∀ b, Ω b → ENNReal)
    (hW_meas : ∀ b, Measurable (W b)) (hZ_meas : ∀ b, Measurable (Z b))
    (hWZ : ∀ b, W b ≤ᵐ[m b] Z b)
    (hW_int : ∀ b, ∫⁻ u, W b u ∂(m b) ≤ 1)
    {h : ℝ} (hh0 : 0 ≤ h) (hh3 : h ≤ 3)
    (htail : ∀ b : Fin B, ∀ θ : ℝ, 1 ≤ θ →
      ENNReal.ofReal (2 * jacobiThetaConst * θ) *
          m b {u | ENNReal.ofReal (2 * jacobiThetaConst * θ) < Z b u} ≤
        ENNReal.ofReal (2 * h) *
          (1 - ∫⁻ u in {u | W b u ≤ ENNReal.ofReal θ}, W b u ∂(m b))) :
    ∀ (α : ℝ), 0 < α →
      ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α <
          ⨆ b₀ : Fin B, Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)} ≤
        ENNReal.ofReal (8 + (8 / 3 : ℝ) * Real.exp (-39)) := by
  intro α hα
  have hmain := bellman_product_cascade_bound hB m W Z hW_meas hZ_meas hWZ hW_int
    one_lt_jacobiThetaConst.le hh0 htail α hα
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [jacobiThetaConst_lt_one_add_four_thirds_exp_neg_39]

/-- **`k = 1` Torus Bellman Cascade Corollary (`≤ 8 + 2 · 10⁻¹⁶`):**
Under `0 ≤ h ≤ 3`, the `B`-fold torus Bellman cascade is bounded by `8 + 2 · 10⁻¹⁶`. -/
theorem torus_bellman_cascade_1d_ten_pow_neg_16 {B : ℕ} (hB : 0 < B)
    {Ω : Fin B → Type*} [∀ b, MeasurableSpace (Ω b)]
    (m : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (m b)]
    (W Z : ∀ b, Ω b → ENNReal)
    (hW_meas : ∀ b, Measurable (W b)) (hZ_meas : ∀ b, Measurable (Z b))
    (hWZ : ∀ b, W b ≤ᵐ[m b] Z b)
    (hW_int : ∀ b, ∫⁻ u, W b u ∂(m b) ≤ 1)
    {h : ℝ} (hh0 : 0 ≤ h) (hh3 : h ≤ 3)
    (htail : ∀ b : Fin B, ∀ θ : ℝ, 1 ≤ θ →
      ENNReal.ofReal (2 * jacobiThetaConst * θ) *
          m b {u | ENNReal.ofReal (2 * jacobiThetaConst * θ) < Z b u} ≤
        ENNReal.ofReal (2 * h) *
          (1 - ∫⁻ u in {u | W b u ≤ ENNReal.ofReal θ}, W b u ∂(m b))) :
    ∀ (α : ℝ), 0 < α →
      ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α <
          ⨆ b₀ : Fin B, Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)} ≤
        ENNReal.ofReal (8 + 2 * (10 : ℝ) ^ (-16 : ℤ)) := by
  intro α hα
  have hmain := bellman_product_cascade_bound hB m W Z hW_meas hZ_meas hWZ hW_int
    one_lt_jacobiThetaConst.le hh0 htail α hα
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [jacobiThetaConst_lt_one_add_ten_pow_neg_16]

/-- **`k = 1` Torus Bellman Cascade Corollary (`h₁ ≤ 2` Besicovitch/Melas Bound `≤ 8 + 2 e^{-39}`):**
Under `0 ≤ h ≤ 2` (`h₁ ≤ c₁ ≤ 2` in 1D), `2h + 2 c_𝕋 ≤ 6 + (8/3) e^{-39} < 8 + 2 e^{-39}`. -/
theorem torus_bellman_cascade_1d_besicovitch {B : ℕ} (hB : 0 < B)
    {Ω : Fin B → Type*} [∀ b, MeasurableSpace (Ω b)]
    (m : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (m b)]
    (W Z : ∀ b, Ω b → ENNReal)
    (hW_meas : ∀ b, Measurable (W b)) (hZ_meas : ∀ b, Measurable (Z b))
    (hWZ : ∀ b, W b ≤ᵐ[m b] Z b)
    (hW_int : ∀ b, ∫⁻ u, W b u ∂(m b) ≤ 1)
    {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h ≤ 2)
    (htail : ∀ b : Fin B, ∀ θ : ℝ, 1 ≤ θ →
      ENNReal.ofReal (2 * jacobiThetaConst * θ) *
          m b {u | ENNReal.ofReal (2 * jacobiThetaConst * θ) < Z b u} ≤
        ENNReal.ofReal (2 * h) *
          (1 - ∫⁻ u in {u | W b u ≤ ENNReal.ofReal θ}, W b u ∂(m b))) :
    ∀ (α : ℝ), 0 < α →
      ENNReal.ofReal α * (Measure.pi m) {u | ENNReal.ofReal α <
          ⨆ b₀ : Fin B, Z b₀ (u b₀) * ∏ b ∈ Finset.univ.filter (b₀ < ·), W b (u b)} ≤
        ENNReal.ofReal (8 + 2 * Real.exp (-39)) := by
  intro α hα
  have hmain := bellman_product_cascade_bound hB m W Z hW_meas hZ_meas hWZ hW_int
    one_lt_jacobiThetaConst.le hh0 htail α hα
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp_lt1 : Real.exp (-39) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith [jacobiThetaConst_lt_one_add_four_thirds_exp_neg_39]

end EuclideanMaximal
