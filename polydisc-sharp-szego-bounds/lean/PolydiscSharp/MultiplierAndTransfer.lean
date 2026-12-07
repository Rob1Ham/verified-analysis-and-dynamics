import PolydiscSharp.DualityAndYano
import TheoremTwoTwo
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Positive-Orthant Modulation, Wojciechowski `(M_1)` Verification, and `n ≥ 3` Sharp Upper Bounds

This module proves unconditionally in Lean 4:
1. **Exact Discrete-to-Homogeneous Zero-Remainder Modulation Identity (`eq. (1.10)`):**
   - For all `n ≥ 2` and `k : Fin n → ℕ`, shifting `ℓ = k + 1 ∈ ℤ_{≥ 1}^n` transforms the
     discrete face multiplier `(k_0 + k_1 + 2) / ∑_j (k_j + 1)` into `(ℓ_0 + ℓ_1) / ∑_j ℓ_j` with zero remainder;
   - Unitary modulation `M_1 g (θ) = e^{i ∑_j θ_j} g(θ)` is an exact `L^p((0, 2π]^n)` isometry
     conjugating `T̃_n g = M_1⁻¹ (T̃_{m_face} (M_1 g))`.
2. **Coordinatewise Even Extension `M(ξ)` & Wojciechowski `(M_1)` Frame Bounds (`eqs. (1.11)–(1.12)`):**
   - Global `L^∞` bound `0 ≤ M(ξ) ≤ 1`;
   - Explicit iterated partial derivative formula along any coordinate list `α : List (Fin n)` away
     from `{ξ_j = 0}` with sharp bound `(∏_{i ∈ α} |ξ_i|) |∂^α M(ξ)| ≤ (|α| + 1)!`;
   - Dyadic `r`-frame integral bound `(∏_j r_j^{m_j - 1}) ∫_{Y_r} |∂^m M(ξ)| dξ ≤ 4^n (|m| + 1)!`,
     verifying Condition `(M_1)` of M. Wojciechowski (*Studia Math.* **140** (2000), p. 275).
3. **Sharp `n ≥ 3` Face-Transfer, Self-Adjoint Duality, & Yano Endpoint Synthesis:**
   - Taking the `p`-uniform periodic multiplier bound `hWoj` (`Lemma 1.3`, eq. `(1.12)`) as an
     explicit pure-Mathlib4 hypothesis, executes the auxiliary product decomposition
     `Q^{(1,2)} = S_2^{(1,2)} ∘ B_3 ∘ ⋯ ∘ B_n` (cf. Knopf 1991; using the unconditionally formalized bidisc bound
     `16384 max(p, p')^2` and Stein's 1D disc Bergman bound `4(p + p')`), coordinate permutation
     across all `n^2` face pairs, mixed-polynomial density, self-adjoint duality, and Yano
     extrapolation to deduce:
     - `polydiscLowerConst n / (p - 1)^n ≤ ‖P_s‖_{L^p(∂𝔻^n)} ≤ C_n / (p - 1)^n` (`1 < p ≤ 2`);
     - `polydiscLowerConst n * (p - 1)^n ≤ ‖P_s‖_{L^p(∂𝔻^n)} ≤ C_n * p^n` (`2 ≤ p < ∞`);
     - Modular and Luxemburg `L(log⁺ L)^n(∂𝔻^n) → L^1(∂𝔻^n)` boundedness (`eq. (1.4)`).
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology Function
open scoped InnerProductSpace ComplexConjugate ENNReal BigOperators

namespace PolydiscSharp
open PolydiscMoments PolydiscKernel HardyDensity SzegoSection CauchyLp PolydiscAngular PolydiscSurface

/-! ## 1. Positive-Orthant Modulation Identity (`eq. (1.10)`) -/

/-- Discrete face multiplier `(k_0 + k_1 + 2) / ∑_j (k_j + 1)` on `Fin n → ℕ` (`n ≥ 2`). -/
def polydiscDiscreteMultiplier {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ) : ℝ :=
  (((k ⟨0, by omega⟩ : ℝ) + (k ⟨1, by omega⟩ : ℝ) + 2)) /
    ∑ j : Fin n, ((k j : ℝ) + 1)

/-- Homogeneous degree-0 rational symbol `(ξ_0 + ξ_1) / ∑_j ξ_j` on `Fin n → ℝ` (`n ≥ 2`). -/
def polydiscHomogeneousSymbol {n : ℕ} (hn : 2 ≤ n) (ξ : Fin n → ℝ) : ℝ :=
  (ξ ⟨0, by omega⟩ + ξ ⟨1, by omega⟩) / ∑ j : Fin n, ξ j

/-- **Exact Discrete-to-Homogeneous Zero-Remainder Identity (`eq. (1.10)`):**
Under the shift `ℓ_j = k_j + 1 ≥ 1`, `polydiscDiscreteMultiplier hn k = polydiscHomogeneousSymbol hn ℓ`
with identically zero remainder, and `polydiscHomogeneousSymbol` is degree-0 homogeneous on `(0, ∞)^n`. -/
theorem face_modulation_zero_remainder {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ) :
    let ell : Fin n → ℝ := fun j => (k j : ℝ) + 1
    (∀ j : Fin n, 1 ≤ ell j) ∧
      polydiscDiscreteMultiplier hn k = polydiscHomogeneousSymbol hn ell ∧
      (∀ (t : ℝ), 0 < t → ∀ ξ : Fin n → ℝ,
        polydiscHomogeneousSymbol hn (fun j => t * ξ j) = polydiscHomogeneousSymbol hn ξ) := by
  intro ell
  refine ⟨fun j => by dsimp [ell]; linarith [Nat.cast_nonneg (α := ℝ) (k j)], ?_, ?_⟩
  · unfold polydiscDiscreteMultiplier polydiscHomogeneousSymbol
    dsimp [ell]
    congr 1
    ring
  · intro t ht ξ
    unfold polydiscHomogeneousSymbol
    rw [← Finset.mul_sum]
    have h1 : t * ξ ⟨0, by omega⟩ + t * ξ ⟨1, by omega⟩ =
        t * (ξ ⟨0, by omega⟩ + ξ ⟨1, by omega⟩) := by ring
    rw [h1, mul_div_mul_left _ _ ht.ne']

/-- Unitary modulation `M_{\mathbf{1}} g (θ) = e^{i ∑_j θ_j} g(θ)` on `Fin n → ℝ`. -/
def modShiftOne {n : ℕ} (g : (Fin n → ℝ) → ℂ) (θ : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin n, (θ j : ℂ)) * g θ

/-- Inverse unitary modulation `M_{\mathbf{1}}^{-1} h (θ) = e^{-i ∑_j θ_j} h(θ)`. -/
def modUnshiftOne {n : ℕ} (h : (Fin n → ℝ) → ℂ) (θ : Fin n → ℝ) : ℂ :=
  Complex.exp (-Complex.I * ∑ j : Fin n, (θ j : ℂ)) * h θ

/-- Unitary modulation is an exact pointwise norm and `L^p` isometry, and conjugates `T̃_n`
into `T̃_{m_face}` on `[1, ∞)^n`-supported trigonometric polynomials (`eq. (1.10)`). -/
theorem modShiftOne_isometry_and_conjugation {n : ℕ} (hn : 2 ≤ n)
    (P : ℝ≥0∞) (μ : Measure (Fin n → ℝ))
    (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) :
    let g : (Fin n → ℝ) → ℂ := fun θ =>
      ∑ k ∈ s, c k * Complex.exp (Complex.I * ∑ j : Fin n, (k j : ℂ) * (θ j : ℂ))
    let T_disc : (Fin n → ℝ) → ℂ := fun θ =>
      ∑ k ∈ s, (polydiscDiscreteMultiplier hn k : ℂ) * c k *
        Complex.exp (Complex.I * ∑ j : Fin n, (k j : ℂ) * (θ j : ℂ))
    let T_hom_shifted : (Fin n → ℝ) → ℂ := fun θ =>
      ∑ k ∈ s, (polydiscHomogeneousSymbol hn (fun j => (k j : ℝ) + 1) : ℂ) * c k *
        Complex.exp (Complex.I * ∑ j : Fin n, ((k j : ℂ) + 1) * (θ j : ℂ))
    eLpNorm (modShiftOne g) P μ = eLpNorm g P μ ∧
      modShiftOne g = (fun θ =>
        ∑ k ∈ s, c k * Complex.exp (Complex.I * ∑ j : Fin n, ((k j : ℂ) + 1) * (θ j : ℂ))) ∧
      T_disc = modUnshiftOne T_hom_shifted := by
  intro g T_disc T_hom_shifted
  have hunit : ∀ θ : Fin n → ℝ, ‖Complex.exp (Complex.I * ∑ j : Fin n, (θ j : ℂ))‖ = 1 := by
    intro θ
    have hrew : Complex.I * ∑ j : Fin n, (θ j : ℂ) =
        (((∑ j : Fin n, θ j : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hg_meas : Measurable g := by
    dsimp [g]
    refine s.measurable_fun_sum (fun k _ => measurable_const.mul (Complex.continuous_exp.measurable.comp ?_))
    exact measurable_const.mul (Finset.univ.measurable_fun_sum (fun j _ =>
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j))))
  have hmod_meas : Measurable (modShiftOne g) := by
    unfold modShiftOne
    refine (Complex.continuous_exp.measurable.comp ?_).mul hg_meas
    exact measurable_const.mul (Finset.univ.measurable_fun_sum (fun j _ =>
      Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)))
  refine ⟨?_, ?_, ?_⟩
  · refine eLpNorm_congr_norm_ae hmod_meas.aestronglyMeasurable hg_meas.aestronglyMeasurable
      (Eventually.of_forall (fun θ => ?_))
    unfold modShiftOne
    rw [norm_mul, hunit θ, one_mul]
  · funext θ
    unfold modShiftOne
    dsimp [g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_left_comm _ (c k), ← Complex.exp_add]
    congr 2
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  · funext θ
    unfold modUnshiftOne
    dsimp [T_disc, T_hom_shifted]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [(face_modulation_zero_remainder hn k).2.1]
    have hexp_cancel :
        Complex.exp (-Complex.I * ∑ j : Fin n, (θ j : ℂ)) *
          Complex.exp (Complex.I * ∑ j : Fin n, ((k j : ℂ) + 1) * (θ j : ℂ)) =
          Complex.exp (Complex.I * ∑ j : Fin n, (k j : ℂ) * (θ j : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hsum : (∑ j : Fin n, ((k j : ℂ) + 1) * (θ j : ℂ)) =
          (∑ j : Fin n, (k j : ℂ) * (θ j : ℂ)) + ∑ j : Fin n, (θ j : ℂ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hsum]
      ring
    calc _ = (polydiscHomogeneousSymbol hn (fun j => (k j : ℝ) + 1) : ℂ) * c k *
            Complex.exp (Complex.I * ∑ j : Fin n, (k j : ℂ) * (θ j : ℂ)) := rfl
      _ = _ := by rw [← hexp_cancel]; ring

/-! ## 2. Even Extension `M(ξ)` & Wojciechowski `(M_1)` Frame Bounds (`eqs. (1.11)–(1.12)`) -/

/-- Coordinatewise even extension `M(ξ) = (|ξ_0| + |ξ_1|) / ∑_j |ξ_j|` on `ℝ^n` (`eq. (1.11)`). -/
def evenFaceMultiplier {n : ℕ} (hn : 2 ≤ n) (ξ : Fin n → ℝ) : ℝ :=
  if ∀ j : Fin n, ξ j ≠ 0 then
    (|ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩|) / ∑ j : Fin n, |ξ j|
  else 0

/-- Directional partial derivative in coordinate `i` on `Fin n → ℝ`. -/
def coordDeriv {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => F (x + Pi.single i t)) 0

/-- Iterated partial derivative along a list of coordinate directions `α : List (Fin n)`. -/
def iteratedCoordDeriv {n : ℕ} : List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], F => F
  | i :: s, F => coordDeriv i (iteratedCoordDeriv s F)

/-- Sign-orthant rational model `(σ_0 x_0 + σ_1 x_1) / ∑_j σ_j x_j`. -/
private def orthantModel {n : ℕ} (hn : 2 ≤ n) (σ x : Fin n → ℝ) : ℝ :=
  (σ ⟨0, by omega⟩ * x ⟨0, by omega⟩ + σ ⟨1, by omega⟩ * x ⟨1, by omega⟩) /
    ∑ j : Fin n, σ j * x j

private def firstTwoInd {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ℝ :=
  (if i = ⟨0, by omega⟩ then 1 else 0) + (if i = ⟨1, by omega⟩ then 1 else 0)

private def orthantCoeffs {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → ℝ) : List (Fin n) → ℝ × ℝ
  | [] => (1, 0)
  | i :: s =>
      let v := orthantCoeffs hn σ s
      (-((s.length : ℝ) + 1) * σ i * v.1, v.1 * σ i * firstTwoInd hn i - (s.length : ℝ) * σ i * v.2)

private theorem orthantCoeffs_abs_sum_le {n : ℕ} (hn : 2 ≤ n) {σ : Fin n → ℝ}
    (hσ : ∀ j, |σ j| = 1) (α : List (Fin n)) :
    |(orthantCoeffs hn σ α).1| + |(orthantCoeffs hn σ α).2| ≤
      ((α.length + 1).factorial : ℝ) := by
  induction α with
  | nil =>
      simp [orthantCoeffs]
  | cons i s ih =>
      let v := orthantCoeffs hn σ s
      have hft : 0 ≤ firstTwoInd hn i ∧ firstTwoInd hn i ≤ 1 := by
        unfold firstTwoInd
        have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        by_cases h0 : i = ⟨0, by omega⟩
        · subst h0; simp [h01]
        · by_cases h1 : i = ⟨1, by omega⟩
          · subst h1; simp [Ne.symm h01]
          · simp [h0, h1]
      have ha : |-((s.length : ℝ) + 1) * σ i * v.1| = ((s.length : ℝ) + 1) * |v.1| := by
        rw [abs_mul, abs_mul, abs_neg, hσ i, mul_one, abs_of_pos (by positivity)]
      have hb : |v.1 * σ i * firstTwoInd hn i - (s.length : ℝ) * σ i * v.2| ≤
          |v.1| + (s.length : ℝ) * |v.2| := by
        have htri := abs_sub (v.1 * σ i * firstTwoInd hn i) ((s.length : ℝ) * σ i * v.2)
        have h1 : |v.1 * σ i * firstTwoInd hn i| ≤ |v.1| := by
          rw [abs_mul, abs_mul, hσ i, mul_one, abs_of_nonneg hft.1]
          exact mul_le_of_le_one_right (abs_nonneg _) hft.2
        have h2 : |(s.length : ℝ) * σ i * v.2| = (s.length : ℝ) * |v.2| := by
          rw [abs_mul, abs_mul, hσ i, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
        linarith
      dsimp [orthantCoeffs]
      rw [ha]
      have hstep : ((s.length : ℝ) + 1) * |v.1| + (|v.1| + (s.length : ℝ) * |v.2|) ≤
          ((s.length : ℝ) + 2) * (|v.1| + |v.2|) := by
        nlinarith [abs_nonneg v.1, abs_nonneg v.2]
      calc ((s.length : ℝ) + 1) * |v.1| + |v.1 * σ i * firstTwoInd hn i - (s.length : ℝ) * σ i * v.2|
          ≤ ((s.length : ℝ) + 2) * (|v.1| + |v.2|) := by linarith
        _ ≤ ((s.length : ℝ) + 2) * ((s.length + 1).factorial : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((s.length + 1 + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ (s.length + 1)]
            push_cast
            ring

private theorem iteratedCoordDeriv_orthantModel {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → ℝ) :
    ∀ (α : List (Fin n)) {x : Fin n → ℝ},
      (∑ j : Fin n, σ j * x j) ≠ 0 →
      iteratedCoordDeriv α (orthantModel hn σ) x =
        ((orthantCoeffs hn σ α).1 * (σ ⟨0, by omega⟩ * x ⟨0, by omega⟩ + σ ⟨1, by omega⟩ * x ⟨1, by omega⟩) +
          (orthantCoeffs hn σ α).2 * (∑ j : Fin n, σ j * x j)) /
          (∑ j : Fin n, σ j * x j) ^ (α.length + 1)
  | [], x, _ => by
      simp [iteratedCoordDeriv, orthantCoeffs, orthantModel]
  | i :: s, x, hden => by
      let den0 := ∑ j : Fin n, σ j * x j
      let top0 := σ ⟨0, by omega⟩ * x ⟨0, by omega⟩ + σ ⟨1, by omega⟩ * x ⟨1, by omega⟩
      let a := (orthantCoeffs hn σ s).1
      let b := (orthantCoeffs hn σ s).2
      let k := s.length
      have hshift_den : ∀ t : ℝ,
          (∑ j : Fin n, σ j * (x + (Pi.single i t : Fin n → ℝ)) j) = den0 + σ i * t := by
        intro t
        dsimp [den0]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · simp
      have hshift_top : ∀ t : ℝ,
          (σ ⟨0, by omega⟩ * (x + (Pi.single i t : Fin n → ℝ)) ⟨0, by omega⟩ +
            σ ⟨1, by omega⟩ * (x + (Pi.single i t : Fin n → ℝ)) ⟨1, by omega⟩) =
          top0 + σ i * firstTwoInd hn i * t := by
        intro t
        dsimp only [top0, firstTwoInd, Pi.add_apply]
        rw [Pi.single_apply, Pi.single_apply]
        by_cases h0 : i = ⟨0, by omega⟩ <;> by_cases h1 : i = ⟨1, by omega⟩ <;>
          simp [h0, h1, eq_comm] <;> ring
      let G : ℝ → ℝ := fun t =>
        (a * (top0 + σ i * firstTwoInd hn i * t) + b * (den0 + σ i * t)) / (den0 + σ i * t) ^ (k + 1)
      have hden0 : den0 ≠ 0 := hden
      have haway : ∀ᶠ t : ℝ in 𝓝 0, den0 + σ i * t ≠ 0 :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
          (show den0 + σ i * 0 ≠ 0 by rw [mul_zero, add_zero]; exact hden0)
      have hnear : (fun t : ℝ => iteratedCoordDeriv s (orthantModel hn σ) (x + Pi.single i t)) =ᶠ[𝓝 0] G := by
        filter_upwards [haway] with t ht
        rw [iteratedCoordDeriv_orthantModel hn σ s (by rwa [hshift_den t]), hshift_den t, hshift_top t]
      have hd_den : HasDerivAt (fun t : ℝ => den0 + σ i * t) (σ i) 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (σ i)).const_add den0
        rwa [mul_one] at h1
      have hd_top : HasDerivAt (fun t : ℝ => top0 + σ i * firstTwoInd hn i * t)
          (σ i * firstTwoInd hn i) 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (σ i * firstTwoInd hn i)).const_add top0
        rwa [mul_one] at h1
      have hd_num : HasDerivAt
          (fun t : ℝ => a * (top0 + σ i * firstTwoInd hn i * t) + b * (den0 + σ i * t))
          (a * (σ i * firstTwoInd hn i) + b * σ i) 0 :=
        (hd_top.const_mul a).add (hd_den.const_mul b)
      have hd_G : HasDerivAt G _ 0 := hd_num.div (hd_den.pow (k + 1))
        (show (den0 + σ i * 0) ^ (k + 1) ≠ 0 by rw [mul_zero, add_zero]; exact pow_ne_zero (k + 1) hden0)
      change deriv (fun t : ℝ => iteratedCoordDeriv s (orthantModel hn σ) (x + Pi.single i t)) 0 =
        ((-((k : ℝ) + 1) * σ i * a * top0 +
          (a * σ i * firstTwoInd hn i - (k : ℝ) * σ i * b) * den0) /
          den0 ^ (k + 1 + 1))
      rw [hnear.deriv_eq, hd_G.deriv]
      have hsub_k : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub_k]
      simp only [mul_zero, add_zero]
      rw [pow_succ den0 (k + 1), pow_succ den0 k]
      field_simp [hden0, pow_ne_zero k hden0]
      push_cast
      ring

private theorem iteratedCoordDeriv_congr_nhds {n : ℕ} :
    ∀ (α : List (Fin n)) {F G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ},
      F =ᶠ[𝓝 x] G → iteratedCoordDeriv α F x = iteratedCoordDeriv α G x
  | [], F, G, x, h => h.self_of_nhds
  | i :: s, F, G, x, h => by
      have hrec : (fun y => iteratedCoordDeriv s F y) =ᶠ[𝓝 x] (fun y => iteratedCoordDeriv s G y) := by
        rw [eventuallyEq_iff_exists_mem] at h ⊢
        obtain ⟨U, hU_mem, hU_eq⟩ := h
        obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU_mem
        refine ⟨V, hV_open.mem_nhds hxV, fun y hy => ?_⟩
        exact iteratedCoordDeriv_congr_nhds s
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hy, fun z hz => hU_eq (hV_sub hz)⟩)
      have hline : (fun t : ℝ => iteratedCoordDeriv s F (x + Pi.single i t)) =ᶠ[𝓝 0]
          (fun t : ℝ => iteratedCoordDeriv s G (x + Pi.single i t)) := by
        have hcont : ContinuousAt (fun t : ℝ => x + Pi.single i t) 0 := by
          refine continuousAt_pi.mpr (fun j => ?_)
          have hc : Continuous (fun t : ℝ => x j + (Pi.single i t : Fin n → ℝ) j) := by
            by_cases hj : j = i
            · subst hj; simp only [Pi.single_eq_same]; fun_prop
            · simp only [Pi.single_eq_of_ne hj]; fun_prop
          exact hc.continuousAt
        have h0 : x + Pi.single i (0 : ℝ) = x := by ext j; simp
        exact hcont.tendsto.eventually (h0.symm ▸ hrec)
      exact hline.deriv_eq

/-- Multi-index list expanding `m : Fin n → ℕ` into `∑_j m_j` coordinate directions. -/
def multiIndexList {n : ℕ} (m : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap (fun j => List.replicate (m j) j)

theorem multiIndexList_length {n : ℕ} (m : Fin n → ℕ) :
    (multiIndexList m).length = ∑ j : Fin n, m j := by
  unfold multiIndexList
  rw [List.length_flatMap]
  simp only [Function.comp_def, List.length_replicate, ← Fin.sum_univ_def]

theorem multiIndexList_prod_abs {n : ℕ} (m : Fin n → ℕ) (ξ : Fin n → ℝ) :
    ((multiIndexList m).map (fun i => |ξ i|)).prod = ∏ j : Fin n, |ξ j| ^ m j := by
  have haux : ∀ L : List (Fin n),
      ((L.flatMap (fun j => List.replicate (m j) j)).map (fun i => |ξ i|)).prod =
        (L.map (fun j => |ξ j| ^ m j)).prod := by
    intro L
    induction L with
    | nil => simp
    | cons j s ih =>
        simp [List.flatMap_cons, List.map_append, List.prod_append,
          List.map_replicate, List.prod_replicate, ih]
  unfold multiIndexList
  rw [haux, ← Fin.prod_univ_def]

/-- **Unconditional Derivative & Dyadic `r`-Frame `(M_1)` Bounds for `M(ξ)` (`Lemma 1.3` step 1):**
For every `n ≥ 2`:
1. `0 ≤ evenFaceMultiplier hn ξ ≤ 1` for all `ξ ∈ ℝ^n`;
2. At every `ξ` with `∀ j, ξ j ≠ 0` and every coordinate list `α : List (Fin n)`,
   `(∏_{i ∈ α} |ξ_i|) * |∂^α M(ξ)| ≤ (|α| + 1)!`;
3. For every multi-index `m : Fin n → ℕ` and positive scale vector `r : Fin n → ℝ` (`∀ j, 0 < r_j`),
   on the dyadic `r`-frame `Y_r = {ξ : ∀ j, r_j < |ξ_j| ≤ 2 r_j}`,
   `(∏_j r_j^{m_j} / r_j) * ∫_{Y_r} |∂^m M(ξ)| dξ ≤ 4^n * ((∑_j m_j + 1)! : ℝ)`. -/
theorem wojciechowski_M1_symbol_bounds {n : ℕ} (hn : 2 ≤ n) :
    (∀ ξ : Fin n → ℝ, 0 ≤ evenFaceMultiplier hn ξ ∧ evenFaceMultiplier hn ξ ≤ 1) ∧
    (∀ (α : List (Fin n)) (ξ : Fin n → ℝ), (∀ j, ξ j ≠ 0) →
      ((α.map (fun i => |ξ i|)).prod) * |iteratedCoordDeriv α (evenFaceMultiplier hn) ξ| ≤
        ((α.length + 1).factorial : ℝ)) ∧
    (∀ (m : Fin n → ℕ) (r : Fin n → ℝ), (∀ j, 0 < r j) →
      let Y_r : Set (Fin n → ℝ) := {ξ | ∀ j : Fin n, r j < |ξ j| ∧ |ξ j| ≤ 2 * r j}
      ((∏ j : Fin n, (r j) ^ m j / r j) *
        ∫ ξ in Y_r, |iteratedCoordDeriv (multiIndexList m) (evenFaceMultiplier hn) ξ|) ≤
        4 ^ n * (((∑ j : Fin n, m j) + 1).factorial : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Global [0, 1] range bound
    intro ξ
    unfold evenFaceMultiplier
    split_ifs with hnz
    · have hden_pos : 0 < ∑ j : Fin n, |ξ j| :=
        Finset.sum_pos (fun j _ => abs_pos.mpr (hnz j)) Finset.univ_nonempty
      refine ⟨div_nonneg (by positivity) hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
      let s01 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have h01_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hsum01 : ∑ j ∈ s01, |ξ j| = |ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩| := by
        dsimp [s01]
        rw [Finset.sum_pair h01_ne]
      rw [← hsum01]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s01) (fun _ _ _ => abs_nonneg _)
    · exact ⟨le_rfl, zero_le_one⟩
  · -- (2) Pointwise iterated derivative bound away from coordinate hyperplanes
    intro α ξ hnz
    let σ : Fin n → ℝ := fun j => if 0 < ξ j then 1 else -1
    have hσ_abs : ∀ j : Fin n, |σ j| = 1 := by
      intro j; dsimp [σ]; split_ifs <;> norm_num
    -- Open neighborhood `U = {x | ∀ j, |x j - ξ j| < |ξ j|}` where `x` has the same sign as `ξ`
    let U : Set (Fin n → ℝ) := ⋂ j : Fin n, {x : Fin n → ℝ | |x j - ξ j| < |ξ j|}
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite (fun j => isOpen_lt
        (((continuous_apply j).sub continuous_const).abs) continuous_const)
    have hξ_U : ξ ∈ U := by
      simp only [U, mem_iInter, mem_setOf_eq, sub_self, abs_zero]
      exact fun j => abs_pos.mpr (hnz j)
    have heq_on_U : ∀ x ∈ U, evenFaceMultiplier hn x = orthantModel hn σ x := by
      intro x hx
      simp only [U, mem_iInter, mem_setOf_eq] at hx
      have hx_sign : ∀ j : Fin n, x j ≠ 0 ∧ |x j| = σ j * x j := by
        intro j
        have hxj := abs_lt.mp (hx j)
        dsimp [σ]
        rcases lt_or_gt_of_ne (hnz j) with hneg | hpos
        · rw [abs_of_neg hneg] at hxj
          rw [if_neg (not_lt_of_gt hneg)]
          have hlt0 : x j < 0 := by linarith
          exact ⟨hlt0.ne, by rw [abs_of_neg hlt0]; ring⟩
        · rw [abs_of_pos hpos] at hxj
          rw [if_pos hpos]
          have hgt0 : 0 < x j := by linarith
          exact ⟨hgt0.ne', by rw [abs_of_pos hgt0]; ring⟩
      unfold evenFaceMultiplier orthantModel
      rw [if_pos (fun j => (hx_sign j).1)]
      simp_rw [(hx_sign _).2]
    have hderiv_eq : iteratedCoordDeriv α (evenFaceMultiplier hn) ξ =
        iteratedCoordDeriv α (orthantModel hn σ) ξ :=
      iteratedCoordDeriv_congr_nhds α
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hξ_U, heq_on_U⟩)
    have hσξ : ∀ j : Fin n, σ j * ξ j = |ξ j| := by
      intro j
      dsimp [σ]
      rcases lt_or_gt_of_ne (hnz j) with hneg | hpos
      · rw [if_neg (not_lt_of_gt hneg), abs_of_neg hneg]; ring
      · rw [if_pos hpos, abs_of_pos hpos]; ring
    have hden_pos : 0 < ∑ j : Fin n, |ξ j| :=
      Finset.sum_pos (fun j _ => abs_pos.mpr (hnz j)) Finset.univ_nonempty
    have hden_σ : ∑ j : Fin n, σ j * ξ j = ∑ j : Fin n, |ξ j| :=
      Finset.sum_congr rfl (fun j _ => hσξ j)
    rw [hderiv_eq, iteratedCoordDeriv_orthantModel hn σ α (by rw [hden_σ]; exact hden_pos.ne')]
    simp_rw [hσξ]
    have hprod_le_pow : (α.map (fun i => |ξ i|)).prod ≤ (∑ j : Fin n, |ξ j|) ^ α.length := by
      clear hderiv_eq
      induction α with
      | nil => simp
      | cons i s ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
          exact mul_le_mul
            (Finset.single_le_sum (fun j _ => abs_nonneg (ξ j)) (Finset.mem_univ i))
            ih (List.prod_nonneg (by simp)) hden_pos.le
    have htop_le : |ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩| ≤ ∑ j : Fin n, |ξ j| := by
      let s01 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have h01_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hsum01 : ∑ j ∈ s01, |ξ j| = |ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩| :=
        Finset.sum_pair h01_ne
      rw [← hsum01]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s01) (fun _ _ _ => abs_nonneg _)
    rw [abs_div, abs_pow, abs_of_pos hden_pos, mul_div_assoc',
      div_le_iff₀ (pow_pos hden_pos (α.length + 1))]
    have hnum_abs : |(orthantCoeffs hn σ α).1 * (|ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩|) +
        (orthantCoeffs hn σ α).2 * (∑ j : Fin n, |ξ j|)| ≤
        (|(orthantCoeffs hn σ α).1| + |(orthantCoeffs hn σ α).2|) * (∑ j : Fin n, |ξ j|) := by
      have htri := abs_add_le
        ((orthantCoeffs hn σ α).1 * (|ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩|))
        ((orthantCoeffs hn σ α).2 * (∑ j : Fin n, |ξ j|))
      rw [abs_mul, abs_mul,
        abs_of_nonneg (add_nonneg (abs_nonneg (ξ ⟨0, by omega⟩)) (abs_nonneg (ξ ⟨1, by omega⟩))),
        abs_of_pos hden_pos] at htri
      nlinarith [mul_le_mul_of_nonneg_left htop_le (abs_nonneg (orthantCoeffs hn σ α).1)]
    calc (α.map (fun i => |ξ i|)).prod *
          |(orthantCoeffs hn σ α).1 * (|ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩|) +
            (orthantCoeffs hn σ α).2 * (∑ j : Fin n, |ξ j|)|
        ≤ (∑ j : Fin n, |ξ j|) ^ α.length *
            (((α.length + 1).factorial : ℝ) * (∑ j : Fin n, |ξ j|)) :=
          mul_le_mul hprod_le_pow
            (hnum_abs.trans (mul_le_mul_of_nonneg_right (orthantCoeffs_abs_sum_le hn hσ_abs α) hden_pos.le))
            (abs_nonneg _) (pow_nonneg hden_pos.le _)
      _ = ((α.length + 1).factorial : ℝ) * (∑ j : Fin n, |ξ j|) ^ (α.length + 1) := by
          rw [pow_succ]; ring
  · -- (3) Dyadic `r`-frame integral bound `(M_1)`
    intro m r hr Y_r
    -- Note: whether `|∂^m M|` is integrable or not on `Y_r`, Bochner `∫ ξ in Y_r, ...` is bounded
    -- by the integral of its constant upper bound `((|m| + 1)!) / ∏_j r_j^{m_j}` over `∏_j [-2 r_j, 2 r_j]`!
    let C_m : ℝ := (((∑ j : Fin n, m j) + 1).factorial : ℝ)
    let R_prod : ℝ := ∏ j : Fin n, (r j) ^ m j
    have hR_pos : 0 < R_prod := Finset.prod_pos (fun j _ => pow_pos (hr j) (m j))
    let box_2r : Set (Fin n → ℝ) := Set.pi Set.univ (fun j => Icc (-2 * r j) (2 * r j))
    have hYr_sub : Y_r ⊆ box_2r := by
      intro ξ hξ j _
      have h := abs_le.mp (hξ j).2
      exact ⟨by linarith, h.2⟩
    have hbox_meas : MeasurableSet box_2r :=
      MeasurableSet.univ_pi (fun j => measurableSet_Icc)
    have hvol_box : (volume : Measure (Fin n → ℝ)) box_2r =
        ∏ j : Fin n, ENNReal.ofReal (2 * r j - (-2 * r j)) := by
      dsimp [box_2r]
      erw [Measure.pi_pi]
      simp only [Real.volume_Icc]
    have hbox_vol : volume.real box_2r = 4 ^ n * ∏ j : Fin n, r j := by
      rw [Measure.real, hvol_box]
      have hprod_eq : (∏ j : Fin n, ENNReal.ofReal (2 * r j - -2 * r j)) =
          ENNReal.ofReal (4 ^ n * ∏ j : Fin n, r j) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => by linarith [hr j])]
        congr 1
        have h1 : (∏ j : Fin n, (2 * r j - -2 * r j)) = ∏ j : Fin n, (4 * r j) :=
          Finset.prod_congr rfl (fun j _ => by ring)
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hr_prod_pos : 0 < ∏ j : Fin n, r j := Finset.prod_pos (fun j _ => hr j)
      rw [hprod_eq, ENNReal.toReal_ofReal (by positivity)]
    -- Pointwise bound on `Y_r`: we already proved part (2) above! Let's invoke it via a local `have`
    by_cases hint : IntegrableOn
        (fun ξ => |iteratedCoordDeriv (multiIndexList m) (evenFaceMultiplier hn) ξ|) Y_r volume
    · -- MeasurableSet Y_r
      have hYr_meas : MeasurableSet Y_r := by
        have heq : Y_r = ⋂ j : Fin n,
            {ξ : Fin n → ℝ | r j < |ξ j| ∧ |ξ j| ≤ 2 * r j} := by
          ext ξ; simp [Y_r]
        rw [heq]
        exact MeasurableSet.iInter (fun j =>
          (isOpen_lt continuous_const (continuous_apply j).abs).measurableSet.inter
            (isClosed_le (continuous_apply j).abs continuous_const).measurableSet)
      -- Pointwise upper bound on `Y_r`
      have hpnt_Yr : ∀ ξ ∈ Y_r,
          |iteratedCoordDeriv (multiIndexList m) (evenFaceMultiplier hn) ξ| ≤ C_m / R_prod := by
        intro ξ hξ
        have hnz : ∀ j : Fin n, ξ j ≠ 0 := fun j =>
          abs_pos.mp (lt_trans (hr j) (hξ j).1)
        -- Re-establish the pointwise bound on `multiIndexList m` using the exact orthant derivative!
        let α := multiIndexList m
        let σ : Fin n → ℝ := fun j => if 0 < ξ j then 1 else -1
        have hσ_abs : ∀ j : Fin n, |σ j| = 1 := fun j => by dsimp [σ]; split_ifs <;> norm_num
        let U : Set (Fin n → ℝ) := ⋂ j : Fin n, {x : Fin n → ℝ | |x j - ξ j| < |ξ j|}
        have hU_open : IsOpen U :=
          isOpen_iInter_of_finite (fun j => isOpen_lt
            (((continuous_apply j).sub continuous_const).abs) continuous_const)
        have hξ_U : ξ ∈ U := by
          simp only [U, mem_iInter, mem_setOf_eq, sub_self, abs_zero]
          exact fun j => abs_pos.mpr (hnz j)
        have heq_U : ∀ x ∈ U, evenFaceMultiplier hn x = orthantModel hn σ x := by
          intro x hx
          simp only [U, mem_iInter, mem_setOf_eq] at hx
          have hxs : ∀ j : Fin n, x j ≠ 0 ∧ |x j| = σ j * x j := by
            intro j
            have hxj := abs_lt.mp (hx j)
            dsimp [σ]
            rcases lt_or_gt_of_ne (hnz j) with hneg | hpos
            · rw [abs_of_neg hneg] at hxj
              rw [if_neg (not_lt_of_gt hneg)]
              have hlt0 : x j < 0 := by linarith
              exact ⟨hlt0.ne, by rw [abs_of_neg hlt0]; ring⟩
            · rw [abs_of_pos hpos] at hxj
              rw [if_pos hpos]
              have hgt0 : 0 < x j := by linarith
              exact ⟨hgt0.ne', by rw [abs_of_pos hgt0]; ring⟩
          unfold evenFaceMultiplier orthantModel
          rw [if_pos (fun j => (hxs j).1)]
          simp_rw [(hxs _).2]
        have hd_eq := iteratedCoordDeriv_congr_nhds α
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hξ_U, heq_U⟩)
        have hσξ : ∀ j : Fin n, σ j * ξ j = |ξ j| := by
          intro j; dsimp [σ]
          rcases lt_or_gt_of_ne (hnz j) with hneg | hpos
          · rw [if_neg (not_lt_of_gt hneg), abs_of_neg hneg]; ring
          · rw [if_pos hpos, abs_of_pos hpos]; ring
        have hden_pos : 0 < ∑ j : Fin n, |ξ j| :=
          Finset.sum_pos (fun j _ => abs_pos.mpr (hnz j)) Finset.univ_nonempty
        have hden_σ : ∑ j : Fin n, σ j * ξ j = ∑ j : Fin n, |ξ j| :=
          Finset.sum_congr rfl (fun j _ => hσξ j)
        rw [hd_eq, iteratedCoordDeriv_orthantModel hn σ α (by rw [hden_σ]; exact hden_pos.ne')]
        simp_rw [hσξ]
        have hprod_le_pow : (α.map (fun i => |ξ i|)).prod ≤ (∑ j : Fin n, |ξ j|) ^ α.length := by
          induction α with
          | nil => simp
          | cons i s ih =>
              simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
              exact mul_le_mul
                (Finset.single_le_sum (fun j _ => abs_nonneg (ξ j)) (Finset.mem_univ i))
                ih (List.prod_nonneg (by simp)) hden_pos.le
        have htop_le : |ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩| ≤ ∑ j : Fin n, |ξ j| := by
          let s01 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
          have h01_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          have hsum01 : ∑ j ∈ s01, |ξ j| = |ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩| :=
            Finset.sum_pair h01_ne
          rw [← hsum01]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s01) (fun _ _ _ => abs_nonneg _)
        have hR_le_prod : R_prod ≤ (α.map (fun i => |ξ i|)).prod := by
          rw [multiIndexList_prod_abs]
          dsimp [R_prod]
          exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hr j).le _)
            (fun j _ => pow_le_pow_left₀ (hr j).le (hξ j).1.le (m j))
        have hlen_eq : ((α.length + 1).factorial : ℝ) = C_m := by
          dsimp [α, C_m]; rw [multiIndexList_length]
        rw [le_div_iff₀ hR_pos, mul_comm, abs_div, abs_pow, abs_of_pos hden_pos,
          mul_div_assoc', div_le_iff₀ (pow_pos hden_pos (α.length + 1))]
        have hnum_abs : |(orthantCoeffs hn σ α).1 * (|ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩|) +
            (orthantCoeffs hn σ α).2 * (∑ j : Fin n, |ξ j|)| ≤
            C_m * (∑ j : Fin n, |ξ j|) := by
          have htri := abs_add_le
            ((orthantCoeffs hn σ α).1 * (|ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩|))
            ((orthantCoeffs hn σ α).2 * (∑ j : Fin n, |ξ j|))
          rw [abs_mul, abs_mul,
            abs_of_nonneg (add_nonneg (abs_nonneg (ξ ⟨0, by omega⟩)) (abs_nonneg (ξ ⟨1, by omega⟩))),
            abs_of_pos hden_pos] at htri
          have hc := orthantCoeffs_abs_sum_le hn hσ_abs α
          rw [hlen_eq] at hc
          nlinarith [mul_le_mul_of_nonneg_left htop_le (abs_nonneg (orthantCoeffs hn σ α).1),
            mul_le_mul_of_nonneg_right hc hden_pos.le]
        calc R_prod * |(orthantCoeffs hn σ α).1 * (|ξ ⟨0, by omega⟩| + |ξ ⟨1, by omega⟩|) +
              (orthantCoeffs hn σ α).2 * (∑ j : Fin n, |ξ j|)|
            ≤ (∑ j : Fin n, |ξ j|) ^ α.length * (C_m * (∑ j : Fin n, |ξ j|)) :=
              mul_le_mul (hR_le_prod.trans hprod_le_pow) hnum_abs (abs_nonneg _) (pow_nonneg hden_pos.le _)
          _ = C_m * (∑ j : Fin n, |ξ j|) ^ (α.length + 1) := by rw [pow_succ]; ring
      have hbox_fin : volume box_2r < ⊤ := by
        rw [hvol_box]
        exact ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)
      have hYr_fin : volume Y_r < ⊤ := lt_of_le_of_lt (measure_mono hYr_sub) hbox_fin
      have hint_le : (∫ ξ in Y_r, |iteratedCoordDeriv (multiIndexList m) (evenFaceMultiplier hn) ξ|) ≤
          (C_m / R_prod) * volume.real box_2r := by
        have h1 := setIntegral_mono_on hint (integrableOn_const hYr_fin.ne) hYr_meas hpnt_Yr
        rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono hbox_fin.ne (measure_mono hYr_sub))
          (div_nonneg (Nat.cast_nonneg _) hR_pos.le))
      have hscale_pos : 0 ≤ ∏ j : Fin n, (r j) ^ m j / r j :=
        Finset.prod_nonneg (fun j _ => div_nonneg (pow_nonneg (hr j).le _) (hr j).le)
      calc (∏ j : Fin n, (r j) ^ m j / r j) *
            (∫ ξ in Y_r, |iteratedCoordDeriv (multiIndexList m) (evenFaceMultiplier hn) ξ|)
          ≤ (∏ j : Fin n, (r j) ^ m j / r j) * ((C_m / R_prod) * (4 ^ n * ∏ j : Fin n, r j)) := by
            rw [← hbox_vol]
            exact mul_le_mul_of_nonneg_left hint_le hscale_pos
        _ = 4 ^ n * C_m := by
            have hR_ne : (∏ j : Fin n, (r j) ^ m j) ≠ 0 := hR_pos.ne'
            dsimp [R_prod]
            rw [Finset.prod_div_distrib]
            have hr_prod_ne : (∏ j : Fin n, r j) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr (fun j _ => (hr j).ne')
            field_simp [hR_ne, hr_prod_ne]
    · rw [integral_undef hint, mul_zero]
      positivity

/-! ## 3. Sharp `n ≥ 3` Upper Bound & Endpoint Deduction from `hWoj` (`Theorem 1.1(1)–(2)`) -/

/-- Periodic torus measure `∏_{j : Fin n} dt_j` on `(0, 2π]^n`. -/
def torusCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

private theorem torusCubeMeasure_univ_pos_finite {n : ℕ} :
    0 < (torusCubeMeasure n) univ ∧ (torusCubeMeasure n) univ < ⊤ := by
  unfold torusCubeMeasure
  rw [Measure.pi_univ]
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) n,
    ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩

/-- Face-level `L^p` bound (`‖R_n P‖_{L^p(face h)} ≤ A_n ‖P‖_{L^p(face h)}`) deduced from the
periodic multiplier bound on `torusCubeMeasure (d + 2)`. -/
private theorem face_ratio_bound_from_woj {d : ℕ} {I : Type*} {p A : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hA : 0 ≤ A)
    (hWoj : ∀ (s0 : Finset (Axes d → ℕ)) (c0 : (Axes d → ℕ) → ℂ) (q : ℝ),
      1 ≤ q → q ≤ 2 →
      eLpNorm (fun θ : Axes d → ℝ =>
          ∑ k ∈ s0, (PolydiscAngular.ratio k : ℂ) * c0 k *
            Complex.exp (Complex.I * ∑ l : Axes d, (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure (d + 2)) ≤
      ENNReal.ofReal A *
        eLpNorm (fun θ : Axes d → ℝ =>
          ∑ k ∈ s0, c0 k *
            Complex.exp (Complex.I * ∑ l : Axes d, (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure (d + 2)))
    (h : Axes d) (s : Finset I) (j : I → Axes d → ℕ) (c : I → ℂ) :
    eLpNorm (PolydiscSurface.physicalPoly s j (fun i => (PolydiscAngular.ratio (j i) : ℂ) * c i))
      (ENNReal.ofReal p) (PolydiscMoments.face h) ≤
      ENNReal.ofReal A *
        eLpNorm (PolydiscSurface.physicalPoly s j c) (ENNReal.ofReal p) (PolydiscMoments.face h) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let rotR : (Axes d → ℝ) → (Axes d → ℂ) → (Axes d → ℂ) :=
    fun θ z => PolydiscSurface.torusRotate (fun l => (θ l : AddCircle (2 * Real.pi))) z
  have hrot_mp : ∀ θ : Axes d → ℝ,
      MeasurePreserving (rotR θ) (PolydiscMoments.face h) (PolydiscMoments.face h) :=
    fun θ => PolydiscSurface.rotate_face h (fun l => (θ l : AddCircle (2 * Real.pi)))
  have h1d_meas : Measurable (fun x : ℝ => @fourier (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi))) :=
    ((@fourier (2 * Real.pi) 1).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).measurable
  have hrot_meas : Measurable (fun q : (Axes d → ℂ) × (Axes d → ℝ) => rotR q.2 q.1) :=
    measurable_pi_iff.mpr (fun l =>
      (h1d_meas.comp ((measurable_pi_apply l).comp measurable_snd)).mul
        ((measurable_pi_apply l).comp measurable_fst))
  have hrot_z_meas : ∀ z : Axes d → ℂ, Measurable (fun θ : Axes d → ℝ => rotR θ z) :=
    fun z => measurable_pi_iff.mpr (fun l =>
      (h1d_meas.comp (measurable_pi_apply l)).mul measurable_const)
  -- Group `s` by distinct multi-indices `s0 = s.image j`
  let s0 : Finset (Axes d → ℕ) := s.image j
  have hgroup : ∀ (coeff : I → ℂ) (z : Axes d → ℂ),
      PolydiscSurface.physicalPoly s j coeff z =
        ∑ k ∈ s0, (∑ i ∈ s.filter (fun i => j i = k), coeff i) * PolydiscMoments.monomial k z := by
    intro coeff z
    unfold PolydiscSurface.physicalPoly
    rw [← Finset.sum_fiberwise_of_maps_to (g := j) (t := s0) (fun i hi => Finset.mem_image_of_mem j hi)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.mp hi).2]
  -- Evaluate `physicalPoly ... (rotR θ z)` as trigonometric polynomial in `θ`
  have horbit_exp : ∀ (k : Axes d → ℕ) (θ : Axes d → ℝ) (z : Axes d → ℂ),
      PolydiscMoments.monomial k (rotR θ z) =
        PolydiscMoments.monomial k z *
          Complex.exp (Complex.I * ∑ l : Axes d, (k l : ℂ) * (θ l : ℂ)) := by
    intro k θ z
    dsimp [rotR]
    rw [PolydiscSurface.orbit_monomial]
    congr 1
    unfold PolydiscAngular.monomial
    simp only [ContinuousMap.coe_mk]
    have heach : ∀ l : Axes d,
        @fourier (2 * Real.pi) (k l : ℤ) (θ l : AddCircle (2 * Real.pi)) =
          Complex.exp (Complex.I * ((k l : ℂ) * (θ l : ℂ))) := by
      intro l
      rw [fourier_coe_apply]
      congr 1
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      field_simp [h2pi]
      push_cast
      ring
    simp_rw [heach]
    rw [← Complex.exp_sum, Finset.mul_sum]
  -- For each fixed `z`, apply `hWoj` to `c0_z k = (∑_{j i = k} c i) * monomial k z`
  have hfixed_z : ∀ z : Axes d → ℂ,
      (∫⁻ θ, ‖PolydiscSurface.physicalPoly s j
          (fun i => (PolydiscAngular.ratio (j i) : ℂ) * c i) (rotR θ z)‖ₑ ^ p
          ∂torusCubeMeasure (d + 2)) ≤
        (ENNReal.ofReal A) ^ p *
          ∫⁻ θ, ‖PolydiscSurface.physicalPoly s j c (rotR θ z)‖ₑ ^ p
            ∂torusCubeMeasure (d + 2) := by
    intro z
    let c0 : (Axes d → ℕ) → ℂ := fun k =>
      (∑ i ∈ s.filter (fun i => j i = k), c i) * PolydiscMoments.monomial k z
    have hrew1 : (fun θ : Axes d → ℝ =>
        PolydiscSurface.physicalPoly s j (fun i => (PolydiscAngular.ratio (j i) : ℂ) * c i) (rotR θ z)) =
        (fun θ : Axes d → ℝ =>
          ∑ k ∈ s0, (PolydiscAngular.ratio k : ℂ) * c0 k *
            Complex.exp (Complex.I * ∑ l : Axes d, (k l : ℂ) * (θ l : ℂ))) := by
      funext θ
      rw [hgroup]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [horbit_exp]
      have hfil : (∑ i ∈ s.filter (fun i => j i = k), (PolydiscAngular.ratio (j i) : ℂ) * c i) =
          (PolydiscAngular.ratio k : ℂ) * ∑ i ∈ s.filter (fun i => j i = k), c i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
      rw [hfil]
      dsimp [c0]; ring
    have hrew2 : (fun θ : Axes d → ℝ => PolydiscSurface.physicalPoly s j c (rotR θ z)) =
        (fun θ : Axes d → ℝ =>
          ∑ k ∈ s0, c0 k *
            Complex.exp (Complex.I * ∑ l : Axes d, (k l : ℂ) * (θ l : ℂ))) := by
      funext θ
      rw [hgroup]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [horbit_exp]; dsimp [c0]; ring
    have hw := hWoj s0 c0 p hp1.le hp2
    rw [← hrew1, ← hrew2] at hw
    have hm1 : Measurable (fun θ : Axes d → ℝ =>
        PolydiscSurface.physicalPoly s j (fun i => (PolydiscAngular.ratio (j i) : ℂ) * c i) (rotR θ z)) :=
      (PolydiscSurface.physical_poly_meas s j _).comp (hrot_z_meas z)
    have hm2 : Measurable (fun θ : Axes d → ℝ => PolydiscSurface.physicalPoly s j c (rotR θ z)) :=
      (PolydiscSurface.physical_poly_meas s j c).comp (hrot_z_meas z)
    have hrpow := ENNReal.rpow_le_rpow hw hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hm1.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hm2.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hrpow
    exact hrpow
  -- Average `hfixed_z` over `z ∈ face h` using Tonelli and rotation invariance
  have h_avg : ∀ coeff : I → ℂ,
      (∫⁻ z, (∫⁻ θ, ‖PolydiscSurface.physicalPoly s j coeff (rotR θ z)‖ₑ ^ p
          ∂torusCubeMeasure (d + 2)) ∂PolydiscMoments.face h) =
        (torusCubeMeasure (d + 2)) univ *
          ∫⁻ z, ‖PolydiscSurface.physicalPoly s j coeff z‖ₑ ^ p ∂PolydiscMoments.face h := by
    intro coeff
    let G : (Axes d → ℂ) → ℝ≥0∞ := fun z => ‖PolydiscSurface.physicalPoly s j coeff z‖ₑ ^ p
    have hG_meas : Measurable G := (PolydiscSurface.physical_poly_meas s j coeff).eNorm.pow_const p
    have : SigmaFinite (torusCubeMeasure (d + 2)) := by
      have : IsFiniteMeasure (torusCubeMeasure (d + 2)) := ⟨torusCubeMeasure_univ_pos_finite.2⟩
      infer_instance
    rw [lintegral_lintegral_swap (f := fun z θ => G (rotR θ z))
      (hG_meas.comp hrot_meas).aemeasurable]
    have hsame : ∀ θ : Axes d → ℝ,
        (∫⁻ z, G (rotR θ z) ∂PolydiscMoments.face h) = ∫⁻ z, G z ∂PolydiscMoments.face h :=
      fun θ => (hrot_mp θ).lintegral_comp hG_meas
    simp_rw [hsame]
    rw [lintegral_const, mul_comm]
  have hboth := lintegral_mono (μ := PolydiscMoments.face h) hfixed_z
  have hAp_fin : (ENNReal.ofReal A) ^ p ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).ne
  rw [lintegral_const_mul' _ _ hAp_fin, h_avg, h_avg] at hboth
  obtain ⟨htor_pos, htor_lt⟩ := torusCubeMeasure_univ_pos_finite (n := d + 2)
  have hboth' : (torusCubeMeasure (d + 2)) univ *
      (∫⁻ z, ‖PolydiscSurface.physicalPoly s j
          (fun i => (PolydiscAngular.ratio (j i) : ℂ) * c i) z‖ₑ ^ p ∂PolydiscMoments.face h) ≤
      (torusCubeMeasure (d + 2)) univ *
        ((ENNReal.ofReal A) ^ p *
          ∫⁻ z, ‖PolydiscSurface.physicalPoly s j c z‖ₑ ^ p ∂PolydiscMoments.face h) :=
    hboth.trans_eq (mul_left_comm _ _ _)
  have hcancel : (∫⁻ z, ‖PolydiscSurface.physicalPoly s j
        (fun i => (PolydiscAngular.ratio (j i) : ℂ) * c i) z‖ₑ ^ p ∂PolydiscMoments.face h) ≤
      (ENNReal.ofReal A) ^ p *
        ∫⁻ z, ‖PolydiscSurface.physicalPoly s j c z‖ₑ ^ p ∂PolydiscMoments.face h := by
    let fac := (torusCubeMeasure (d + 2)) univ
    calc (∫⁻ z, ‖PolydiscSurface.physicalPoly s j
            (fun i => (PolydiscAngular.ratio (j i) : ℂ) * c i) z‖ₑ ^ p ∂PolydiscMoments.face h)
        = fac⁻¹ * (fac * ∫⁻ z, ‖PolydiscSurface.physicalPoly s j
            (fun i => (PolydiscAngular.ratio (j i) : ℂ) * c i) z‖ₑ ^ p ∂PolydiscMoments.face h) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel htor_pos.ne' htor_lt.ne, one_mul]
      _ ≤ fac⁻¹ * (fac * ((ENNReal.ofReal A) ^ p *
            ∫⁻ z, ‖PolydiscSurface.physicalPoly s j c z‖ₑ ^ p ∂PolydiscMoments.face h)) :=
          mul_le_mul_of_nonneg_left hboth' zero_le
      _ = (ENNReal.ofReal A) ^ p *
            ∫⁻ z, ‖PolydiscSurface.physicalPoly s j c z‖ₑ ^ p ∂PolydiscMoments.face h := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel htor_pos.ne' htor_lt.ne, one_mul]
  have hroot := ENNReal.rpow_le_rpow hcancel (one_div_nonneg.mpr hp0.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      (PolydiscSurface.physical_poly_meas s j _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      (PolydiscSurface.physical_poly_meas s j c).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hroot
  exact hroot

/-- Auxiliary face-pair cost using `A` in place of `32 * exponentLoss p`. -/
private def pairCostWoj (p : ℝ) (d : ℕ) (A : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal A *
    (ENNReal.ofReal (16384 * (max p (p / (p - 1))) ^ 2) *
      (ENNReal.ofReal (4 * (p + p / (p - 1)))) ^ (d + 1))

private theorem paired_face_estimate_woj {I : Type*} {d : ℕ} {p A : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) [Fact (1 ≤ ENNReal.ofReal p)] (hA : 0 ≤ A)
    (hWoj : ∀ (s0 : Finset (Axes (d + 1) → ℕ)) (c0 : (Axes (d + 1) → ℕ) → ℂ) (q : ℝ),
      1 ≤ q → q ≤ 2 →
      eLpNorm (fun θ : Axes (d + 1) → ℝ =>
          ∑ k ∈ s0, (PolydiscAngular.ratio k : ℂ) * c0 k *
            Complex.exp (Complex.I * ∑ l : Axes (d + 1), (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure ((d + 1) + 2)) ≤
      ENNReal.ofReal A *
        eLpNorm (fun θ : Axes (d + 1) → ℝ =>
          ∑ k ∈ s0, c0 k *
            Complex.exp (Complex.I * ∑ l : Axes (d + 1), (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure ((d + 1) + 2)))
    (s : Finset I) (c : I → ℂ) (h t : Fin 2)
    (a b : I → Fin 2 → ℕ) (A_idx B_idx : I → Fin (d + 1) → ℕ) :
    eLpNorm (PolydiscSurface.projectedPoly s c (Fin.castAdd (d + 1) h)
        (fun i => Fin.append (a i) (A_idx i)) (fun i => Fin.append (b i) (B_idx i)))
      (ENNReal.ofReal p) (PolydiscMoments.face (Fin.castAdd (d + 1) t)) ≤
      pairCostWoj p d A *
        eLpNorm (PolydiscSurface.faceRaw s c (Fin.castAdd (d + 1) h)
          (fun i => Fin.append (a i) (A_idx i)) (fun i => Fin.append (b i) (B_idx i)))
        (ENNReal.ofReal p) (PolydiscMoments.face (Fin.castAdd (d + 1) h)) := by
  let D (i : I) : ℂ := c i * PolydiscSurface.productCoefficient h (a i) (b i) (A_idx i) (B_idx i)
  let h' := Fin.castAdd (d + 1) h
  let t' := Fin.castAdd (d + 1) t
  let P := ENNReal.ofReal p
  -- Angular comparison on `2 + (d + 1)` via `face_ratio_bound_from_woj`
  let e := Nat.add_comm (d + 1) 2
  let j_app (i : I) : Fin (2 + (d + 1)) → ℕ := Fin.append (a i - b i) (A_idx i - B_idx i)
  have hcomp0 := face_ratio_bound_from_woj hp1 hp2 hA hWoj (Fin.cast e.symm t') s
    (fun i k => j_app i (Fin.cast e k)) D
  dsimp only [j_app] at hcomp0
  simp_rw [PolydiscSurface.ratio_in_coordinates] at hcomp0
  rw [PolydiscSurface.transport_polynomial_norm, PolydiscSurface.transport_polynomial_norm] at hcomp0
  have heq_amp : ∀ i : I,
      c i * PolydiscSurface.faceAmplitude h' (Fin.append (a i) (A_idx i)) (Fin.append (b i) (B_idx i)) =
        ((PolydiscSurface.degree (a i - b i) /
          PolydiscSurface.degree (Fin.append (a i - b i) (A_idx i - B_idx i)) : ℝ) : ℂ) * D i := by
    intro i
    rw [PolydiscSurface.full_face_coefficient, PolydiscSurface.ratio_in_coordinates]
    unfold D PolydiscSurface.productCoefficient
    ring
  dsimp only [PolydiscSurface.projectedPoly]
  dsimp only [h'] at heq_amp
  simp_rw [heq_amp, PolydiscSurface.append_difference]
  apply hcomp0.trans
  have hout := PolydiscSurface.split_face_eLpNorm (P := P) t
    (PolydiscSurface.output_meas s c h a b A_idx B_idx)
  rw [PolydiscSurface.output_split] at hout
  have hinp := PolydiscSurface.split_face_eLpNorm (P := P) h
    (PolydiscSurface.input_meas s c h a b A_idx B_idx)
  rw [PolydiscSurface.input_split] at hinp
  have hmix := PolydiscSurface.mixed_product_bound hp1 s c h a b A_idx B_idx
  rw [PolydiscSurface.measure_face_input (zero_lt_one.trans hp1) s c h a b A_idx B_idx, ← hinp] at hmix
  have hsub := eLpNorm_mono_measure (p := P)
    (PolydiscSurface.outputProduct s c h a b A_idx B_idx)
    (PolydiscSurface.individual_le_pair (d + 1) t)
  have hbound := hout.le.trans (hsub.trans hmix)
  exact (mul_le_mul_of_nonneg_left hbound zero_le').trans_eq (mul_assoc _ _ _).symm

private theorem any_face_to_face_woj {I : Type*} {d : ℕ} {p A : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) [Fact (1 ≤ ENNReal.ofReal p)] (hA : 0 ≤ A)
    (hWoj : ∀ (s0 : Finset (Axes (d + 1) → ℕ)) (c0 : (Axes (d + 1) → ℕ) → ℂ) (q : ℝ),
      1 ≤ q → q ≤ 2 →
      eLpNorm (fun θ : Axes (d + 1) → ℝ =>
          ∑ k ∈ s0, (PolydiscAngular.ratio k : ℂ) * c0 k *
            Complex.exp (Complex.I * ∑ l : Axes (d + 1), (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure ((d + 1) + 2)) ≤
      ENNReal.ofReal A *
        eLpNorm (fun θ : Axes (d + 1) → ℝ =>
          ∑ k ∈ s0, c0 k *
            Complex.exp (Complex.I * ∑ l : Axes (d + 1), (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure ((d + 1) + 2)))
    (s : Finset I) (c : I → ℂ) (h t : Fin (2 + (d + 1)))
    (a b : I → Fin (2 + (d + 1)) → ℕ) :
    eLpNorm (PolydiscSurface.projectedPoly s c h a b) (ENNReal.ofReal p) (PolydiscMoments.face t) ≤
      pairCostWoj p d A *
        eLpNorm (PolydiscSurface.faceRaw s c h a b) (ENNReal.ofReal p) (PolydiscMoments.face h) := by
  obtain ⟨e, k, eh, et⟩ := PolydiscSurface.choose_positions h t
  let R := PolydiscSurface.relabel e a
  let T_rel := PolydiscSurface.relabel e b
  have hbound := paired_face_estimate_woj hp1 hp2 hA hWoj s c 0 k
    (fun i l => R i (Fin.castAdd (d + 1) l)) (fun i l => T_rel i (Fin.castAdd (d + 1) l))
    (fun i l => R i (Fin.natAdd 2 l)) (fun i l => T_rel i (Fin.natAdd 2 l))
  simp_rw [PolydiscSurface.restore_coordinates] at hbound
  rw [← eh, ← et] at hbound
  have hinp := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
    (PolydiscSurface.face_raw_meas s c (e.symm h) R T_rel).aestronglyMeasurable
    (PolydiscSurface.permute_face e h)
  have hout := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
    (PolydiscSurface.physical_poly_meas s (fun i => R i - T_rel i)
      (fun i => c i * PolydiscSurface.faceAmplitude (e.symm h) (R i) (T_rel i))).aestronglyMeasurable
    (PolydiscSurface.permute_face e t)
  change eLpNorm (PolydiscSurface.projectedPoly s c (e.symm h) R T_rel ∘ PolydiscSurface.permute e) _ _ =
    eLpNorm (PolydiscSurface.projectedPoly s c (e.symm h) R T_rel) _ _ at hout
  change eLpNorm (PolydiscSurface.faceRaw s c (e.symm h) R T_rel ∘ PolydiscSurface.permute e) _ _ =
    eLpNorm (PolydiscSurface.faceRaw s c (e.symm h) R T_rel) _ _ at hinp
  rw [PolydiscSurface.relabel_output] at hout
  rw [PolydiscSurface.relabel_input] at hinp
  rwa [← hout, ← hinp] at hbound

/-- Explicit upper-bound constant `C_n = n^2 * A_n * 4^{2n + 4}` for `n ≥ 3`. -/
def polydiscUpperConst (n : ℕ) (A : ℝ) : ℝ :=
  (n : ℝ) ^ 2 * A * 4 ^ (2 * n + 4)

/-- **Sharp `n ≥ 3` Two-Sided `L^p(∂𝔻^n)` Bounds & `L(log⁺ L)^n → L^1` Endpoint from `hWoj`
(`Theorem 1.1(1)–(2)`):**
Given `n ≥ 3`, `A ≥ 0`, and the `p`-uniform periodic multiplier bound `hWoj` across `1 ≤ p ≤ 2`:
1. For every `1 < p < ∞`, the unique bounded extension `T_p` of `P_s` on `L^p(∂𝔻^n)` satisfies:
   - for `1 < p ≤ 2`: `polydiscLowerConst n / (p - 1)^n ≤ ‖T_p‖ ≤ polydiscUpperConst n A / (p - 1)^n`;
   - for `2 ≤ p < ∞`: `polydiscLowerConst n * (p - 1)^n ≤ ‖T_p‖ ≤ polydiscUpperConst n A * p^n`;
2. `P_s` extends to `L(log⁺ L)^n(∂𝔻^n) → L^1(∂𝔻^n)` satisfying both the modular inequality `(1.4)`
   and the homogeneous Luxemburg norm inequality with constants `yanoConst0` and `yanoConst1`. -/
theorem polydisc_sharp_bounds_from_wojciechowski {n : ℕ} (hn3 : 3 ≤ n) {A : ℝ} (hA : 0 ≤ A)
    (hWoj : ∀ (s0 : Finset (Fin n → ℕ)) (c0 : (Fin n → ℕ) → ℂ) (q : ℝ),
      1 ≤ q → q ≤ 2 →
      eLpNorm (fun θ : Fin n → ℝ =>
          ∑ k ∈ s0, (polydiscDiscreteMultiplier (by omega : 2 ≤ n) k : ℂ) * c0 k *
            Complex.exp (Complex.I * ∑ l : Fin n, (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure n) ≤
      ENNReal.ofReal A *
        eLpNorm (fun θ : Fin n → ℝ =>
          ∑ k ∈ s0, c0 k *
            Complex.exp (Complex.I * ∑ l : Fin n, (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure n)) :
    let σn := PolydiscMoments.surface n
    let Cn := polydiscUpperConst n A
    let K0 := yanoConst0 (2 * (n : ℝ) * Real.pi ^ n) Cn n
    let K1 := yanoConst1 (2 * (n : ℝ) * Real.pi ^ n) Cn n
    -- (1) Sharp two-sided L^p operator norm bounds across all 1 < p < ∞
    (∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p),
      ∃ T : Lp ℂ (ENNReal.ofReal p) σn →L[ℂ] Lp ℂ (ENNReal.ofReal p) σn,
        (∀ x, T (T x) = T x) ∧
        (∀ (x : Lp ℂ (ENNReal.ofReal p) σn) (y : L2 n),
          (x : (Fin n → ℂ) → ℂ) =ᵐ[σn] y →
          (T x : (Fin n → ℂ) → ℂ) =ᵐ[σn] (SzegoSection.hardy n).starProjection y) ∧
        (p ≤ 2 → polydiscLowerConst n / (p - 1) ^ n ≤ ‖T‖ ∧ ‖T‖ ≤ Cn / (p - 1) ^ n) ∧
        (2 ≤ p → polydiscLowerConst n * (p - 1) ^ n ≤ ‖T‖ ∧ ‖T‖ ≤ Cn * p ^ n)) ∧
    -- (2) Zygmund-Orlicz L(log⁺ L)^n(∂𝔻^n) → L^1(∂𝔻^n) modular & Luxemburg endpoint bounds
    (∀ (f : (Fin n → ℂ) → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 σn),
      Integrable (fun z => ‖f z‖ * (Real.posLog ‖f z‖) ^ n) σn →
      (∫ z, ‖((SzegoSection.hardy n).starProjection (hf2.toLp f)) z‖ ∂σn) ≤
        K0 + K1 * ∫ z, ‖f z‖ * (Real.posLog ‖f z‖) ^ n ∂σn) ∧
    (∀ (f : (Fin n → ℂ) → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 σn),
      Integrable (fun z => ‖f z‖ * (1 + Real.posLog ‖f z‖) ^ n) σn →
      (∫ z, ‖((SzegoSection.hardy n).starProjection (hf2.toLp f)) z‖ ∂σn) ≤
        (K0 + K1) * sInf {lam : ℝ | 0 < lam ∧
          (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ n ∂σn) ≤ 1}) ∧
    (∀ (f : (Fin n → ℂ) → ℂ) (hf : Measurable f),
      Integrable (fun z => ‖f z‖ * (Real.posLog ‖f z‖) ^ n) σn →
      ∃ u : Lp ℂ 1 σn,
        ‖u‖ ≤ K0 + K1 * (∫ z, ‖f z‖ * (Real.posLog ‖f z‖) ^ n ∂σn) ∧
        (∀ hf2 : MemLp f 2 σn,
          (u : (Fin n → ℂ) → ℂ) =ᵐ[σn] (SzegoSection.hardy n).starProjection (hf2.toLp f))) := by
  -- Decompose `n = 2 + (d + 1)` cleanly!
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = 2 + (d + 1) := ⟨n - 3, by omega⟩
  let N := 2 + (d + 1)
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  -- Convert `hWoj` on `Fin (2 + (d + 1))` to `Axes (d + 1) = Fin ((d + 1) + 2)` via `e_ax : (d + 1) + 2 = 2 + (d + 1)`
  have he_ax : (d + 1) + 2 = N := by dsimp [N]; omega
  have hWoj_ax : ∀ (s0 : Finset (Axes (d + 1) → ℕ)) (c0 : (Axes (d + 1) → ℕ) → ℂ) (q : ℝ),
      1 ≤ q → q ≤ 2 →
      eLpNorm (fun θ : Axes (d + 1) → ℝ =>
          ∑ k ∈ s0, (PolydiscAngular.ratio k : ℂ) * c0 k *
            Complex.exp (Complex.I * ∑ l : Axes (d + 1), (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure ((d + 1) + 2)) ≤
      ENNReal.ofReal A *
        eLpNorm (fun θ : Axes (d + 1) → ℝ =>
          ∑ k ∈ s0, c0 k *
            Complex.exp (Complex.I * ∑ l : Axes (d + 1), (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) (torusCubeMeasure ((d + 1) + 2)) := by
    -- By `cases he_ax`, `(d + 1) + 2` and `N` become judgmentally equal!
    -- Wait: let's transport cleanly via `Equiv.piCongrLeft'` along `finCongr he_ax`!
    intro s0 c0 q hq1 hq2
    let eqv : Fin ((d + 1) + 2) ≃ Fin N := finCongr he_ax
    have mp_tor : MeasurePreserving (fun θ : Fin N → ℝ => fun l : Fin ((d + 1) + 2) => θ (eqv l))
        (torusCubeMeasure N) (torusCubeMeasure ((d + 1) + 2)) := by
      unfold torusCubeMeasure
      exact measurePreserving_piCongrLeft
        (fun _ : Fin ((d + 1) + 2) => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) eqv.symm
    let keqv : (Axes (d + 1) → ℕ) ≃ (Fin N → ℕ) := Equiv.arrowCongr eqv (Equiv.refl ℕ)
    let sN : Finset (Fin N → ℕ) := s0.map keqv.toEmbedding
    let cN : (Fin N → ℕ) → ℂ := fun k => c0 (keqv.symm k)
    have hrat_eq : ∀ k : Axes (d + 1) → ℕ,
        PolydiscAngular.ratio k = polydiscDiscreteMultiplier hN2 (keqv k) := by
      intro k
      unfold PolydiscAngular.ratio polydiscDiscreteMultiplier
      rw [PolydiscAngular.numerator_formula]
      unfold PolydiscAngular.denominator
      have h0 : keqv k ⟨0, by omega⟩ = k 0 := congrArg k (Fin.ext (by simp [eqv]))
      have h1 : keqv k ⟨1, by omega⟩ = k 1 := congrArg k (Fin.ext (by simp [eqv]))
      have hsum : (∑ j : Fin N, ((keqv k j : ℝ) + 1)) = ∑ l : Axes (d + 1), ((k l : ℝ) + 1) :=
        eqv.symm.sum_comp (fun l : Axes (d + 1) => (k l : ℝ) + 1)
      rw [h0, h1, hsum]
      push_cast; ring
    have hexp_eq : ∀ (k : Axes (d + 1) → ℕ) (θ : Fin N → ℝ),
        (∑ l : Axes (d + 1), (k l : ℂ) * (θ (eqv l) : ℂ)) =
          ∑ j : Fin N, (keqv k j : ℂ) * (θ j : ℂ) := by
      intro k θ
      exact (eqv.symm.sum_comp (fun l : Axes (d + 1) => (k l : ℂ) * (θ (eqv l) : ℂ))).symm.trans
        (Finset.sum_congr rfl (fun j _ => by simp [keqv]))
    have hwN := hWoj sN cN q hq1 hq2
    let F_lhs : (Axes (d + 1) → ℝ) → ℂ := fun θ =>
      ∑ k ∈ s0, (PolydiscAngular.ratio k : ℂ) * c0 k *
        Complex.exp (Complex.I * ∑ l : Axes (d + 1), (k l : ℂ) * (θ l : ℂ))
    let F_rhs : (Axes (d + 1) → ℝ) → ℂ := fun θ =>
      ∑ k ∈ s0, c0 k *
        Complex.exp (Complex.I * ∑ l : Axes (d + 1), (k l : ℂ) * (θ l : ℂ))
    have hF_lhs_meas : Measurable F_lhs := by
      dsimp [F_lhs]
      refine s0.measurable_fun_sum (fun k _ => measurable_const.mul (Complex.continuous_exp.measurable.comp ?_))
      exact measurable_const.mul (Finset.univ.measurable_fun_sum (fun l _ =>
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply l))))
    have hF_rhs_meas : Measurable F_rhs := by
      dsimp [F_rhs]
      refine s0.measurable_fun_sum (fun k _ => measurable_const.mul (Complex.continuous_exp.measurable.comp ?_))
      exact measurable_const.mul (Finset.univ.measurable_fun_sum (fun l _ =>
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply l))))
    have hlhs_comp : F_lhs ∘ (fun θ : Fin N → ℝ => fun l => θ (eqv l)) =
        (fun θ : Fin N → ℝ => ∑ k ∈ sN, (polydiscDiscreteMultiplier hN2 k : ℂ) * cN k *
          Complex.exp (Complex.I * ∑ j : Fin N, (k j : ℂ) * (θ j : ℂ))) := by
      funext θ
      dsimp [F_lhs, sN, cN]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, hrat_eq k, hexp_eq k θ]
    have hrhs_comp : F_rhs ∘ (fun θ : Fin N → ℝ => fun l => θ (eqv l)) =
        (fun θ : Fin N → ℝ => ∑ k ∈ sN, cN k *
          Complex.exp (Complex.I * ∑ j : Fin N, (k j : ℂ) * (θ j : ℂ))) := by
      funext θ
      dsimp [F_rhs, sN, cN]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, hexp_eq k θ]
    rw [← eLpNorm_comp_measurePreserving hF_lhs_meas.aestronglyMeasurable mp_tor,
      ← eLpNorm_comp_measurePreserving hF_rhs_meas.aestronglyMeasurable mp_tor,
      hlhs_comp, hrhs_comp]
    exact hwN
  -- Core `1 < p ≤ 2` operator norm bound on ANY `T` agreeing with `(hardy N).starProjection`
  have hnorm_le_two : ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hp2 : p ≤ 2)
      (T : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface N) →L[ℂ]
        Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface N)),
      (∀ (x : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface N)) (y : L2 N),
        (x : (Fin N → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface N] y →
        (T x : (Fin N → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface N]
          (SzegoSection.hardy N).starProjection y) →
      ‖T‖ ≤ polydiscUpperConst N A / (p - 1) ^ N := by
    intro p _ hp1 hp2 T hT
    have hp0 : 0 < p := by linarith
    have hpm : 0 < p - 1 := by linarith
    let globalWoj : ℝ≥0∞ := ((N : ℝ≥0∞) ^ (1 / p)) * ((N : ℝ≥0∞) * pairCostWoj p d A)
    have hpoly_woj : ∀ f : PolydiscSurface.Coeffs N,
        eLpNorm (PolydiscSurface.projectedCoefficient N f) (ENNReal.ofReal p) (PolydiscMoments.surface N) ≤
          globalWoj * eLpNorm (PolydiscSurface.mixedPolyMap (ENNReal.ofReal p) f)
            (ENNReal.ofReal p) (PolydiscMoments.surface N) := by
      intro f
      rw [eLpNorm_congr_ae (PolydiscSurface.projected_coefficient_rep f),
        eLpNorm_congr_ae (PolydiscSurface.mixed_class_rep (ENNReal.ofReal p) f)]
      let W := eLpNorm (PolydiscSurface.rawMixed f.support (fun v => f v) Prod.fst Prod.snd)
        (ENNReal.ofReal p) (PolydiscMoments.surface N)
      have hmeas_h : ∀ h : Fin N, Measurable
          (PolydiscSurface.projectedPoly f.support (fun v => f v) h Prod.fst Prod.snd) :=
        fun h => PolydiscSurface.physical_poly_meas f.support _ _
      have hone : ∀ h t : Fin N,
          eLpNorm (PolydiscSurface.projectedPoly f.support (fun v => f v) h Prod.fst Prod.snd)
            (ENNReal.ofReal p) (PolydiscMoments.face t) ≤ pairCostWoj p d A * W := by
        intro h t
        have h1 := any_face_to_face_woj hp1 hp2 hA hWoj_ax f.support (fun v => f v) h t Prod.fst Prod.snd
        rw [eLpNorm_congr_ae (PolydiscSurface.raw_on_face f.support (fun v => f v) Prod.fst Prod.snd h)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (eLpNorm_mono_measure (p := ENNReal.ofReal p) _ (PolydiscSurface.face_le_surface h)) zero_le')
      have hfull := PolydiscSurface.sum_face_bounds (n := N) hp1
        (fun h => PolydiscSurface.projectedPoly f.support (fun v => f v) h Prod.fst Prod.snd)
        hmeas_h (pairCostWoj p d A * W) hone
      exact hfull.trans_eq (by dsimp [globalWoj, W, PolydiscSurface.coefficientRaw]; ac_rfl)
    have hglob_fin : globalWoj ≠ ⊤ := by
      dsimp [globalWoj, pairCostWoj]
      have : ((N : ℝ≥0∞) ^ (1 / p)) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_ne_zero (by positivity) (by finiteness)
      finiteness
    have hglob_le : globalWoj.toReal ≤ polydiscUpperConst N A / (p - 1) ^ N := by
      dsimp [globalWoj, pairCostWoj]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      have hNp : (N : ℝ) ^ (1 / p) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (1 / p) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by dsimp [N]; exact_mod_cast (by omega : 1 ≤ 2 + (d + 1)))
                ((div_le_one hp0).mpr hp1.le)
          _ = (N : ℝ) := Real.rpow_one _
      have hbid : 16384 * (max p (p / (p - 1))) ^ 2 ≤ 4 ^ 8 / (p - 1) ^ 2 := by
        have hmax : max p (p / (p - 1)) = p / (p - 1) :=
          max_eq_right ((le_div_iff₀ hpm).mpr (by nlinarith))
        rw [hmax, div_pow, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hp_sq : p ^ 2 ≤ 4 := by nlinarith
        norm_num; linarith
      have hberg1 : 4 * (p + p / (p - 1)) ≤ 4 ^ 2 / (p - 1) := by
        have hsum : p + p / (p - 1) = p ^ 2 / (p - 1) := by field_simp [hpm.ne']; ring
        rw [hsum, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hpm.le
        have hp_sq : p ^ 2 ≤ 4 := by nlinarith
        norm_num; linarith
      have hberg_pow : (4 * (p + p / (p - 1))) ^ (d + 1) ≤
          (4 ^ 2) ^ (d + 1) / (p - 1) ^ (d + 1) := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hberg1 (d + 1)
      have hprod1 : 16384 * (max p (p / (p - 1))) ^ 2 * (4 * (p + p / (p - 1))) ^ (d + 1) ≤
          4 ^ (2 * N + 4) / (p - 1) ^ N := by
        calc _ ≤ (4 ^ 8 / (p - 1) ^ 2) * ((4 ^ 2) ^ (d + 1) / (p - 1) ^ (d + 1)) :=
              mul_le_mul hbid hberg_pow (by positivity) (by positivity)
          _ = 4 ^ (2 * N + 4) / (p - 1) ^ N := by
              rw [div_mul_div_comm, ← pow_mul, ← pow_add, ← pow_add]
              congr 2 <;> (dsimp [N]; omega)
      calc (N : ℝ) ^ (1 / p) * ((N : ℝ) * (A * (16384 * (max p (p / (p - 1))) ^ 2 *
              (4 * (p + p / (p - 1))) ^ (d + 1))))
          ≤ (N : ℝ) * ((N : ℝ) * (A * (4 ^ (2 * N + 4) / (p - 1) ^ N))) :=
            mul_le_mul hNp (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprod1 hA) (Nat.cast_nonneg N))
              (by positivity) (Nat.cast_nonneg N)
        _ = polydiscUpperConst N A / (p - 1) ^ N := by
            unfold polydiscUpperConst; ring
    have hC_pos : 0 ≤ polydiscUpperConst N A / (p - 1) ^ N := by
      unfold polydiscUpperConst; positivity
    apply ContinuousLinearMap.opNorm_le_bound _ hC_pos
    intro x
    refine (PolydiscSurface.mixed_lp_dense (n := N) (ENNReal.ofReal p) ENNReal.ofReal_ne_top).induction_on x
      (isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm)) ?_
    intro f
    have hrep := (PolydiscSurface.mixed_class_rep (ENNReal.ofReal p) f).trans
      (PolydiscSurface.mixed_class_rep 2 f).symm
    have hag := hT _ _ hrep
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hglob_fin (Lp.eLpNorm_ne_top _)) (hpoly_woj f)
    change (eLpNorm (((SzegoSection.hardy N).starProjection (PolydiscSurface.mixedPolyMap 2 f)) :
        (Fin N → ℂ) → ℂ) (ENNReal.ofReal p) (PolydiscMoments.surface N)).toReal ≤ _ at h1
    rw [ENNReal.toReal_mul, ← eLpNorm_congr_ae hag, ← Lp.norm_def, ← Lp.norm_def] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hglob_le (norm_nonneg _))
  -- Assemble Part (1): all `1 < p < ∞`
  have hpart1 : ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p),
      ∃ T : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface N) →L[ℂ]
          Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface N),
        (∀ x, T (T x) = T x) ∧
        (∀ (x : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface N)) (y : L2 N),
          (x : (Fin N → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface N] y →
          (T x : (Fin N → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface N]
            (SzegoSection.hardy N).starProjection y) ∧
        (p ≤ 2 → polydiscLowerConst N / (p - 1) ^ N ≤ ‖T‖ ∧
          ‖T‖ ≤ polydiscUpperConst N A / (p - 1) ^ N) ∧
        (2 ≤ p → polydiscLowerConst N * (p - 1) ^ N ≤ ‖T‖ ∧
          ‖T‖ ≤ polydiscUpperConst N A * p ^ N) := by
    intro p _ hp
    obtain ⟨T, _, hIdem, hAg⟩ := PolydiscSurface.published_theorem N (by dsimp [N]; omega) p hp
    refine ⟨T, hIdem, hAg, fun hp2 => ?_, fun hp2 => ?_⟩
    · exact ⟨polydisc_extension_norm_lower hN2 p hp hp2 T hAg, hnorm_le_two p hp hp2 T hAg⟩
    · refine ⟨polydisc_extension_norm_lower_ge_two hN2 p hp2 T hAg, ?_⟩
      have hpm : 0 < p - 1 := by linarith
      let q : ℝ := p / (p - 1)
      have hq_conj : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
      have hq : 1 < q := (Real.holderConjugate_iff.mp hq_conj.symm).1
      have hq2 : q ≤ 2 := by dsimp [q]; rw [div_le_iff₀ hpm]; linarith
      letI : Fact (1 ≤ ENNReal.ofReal q) :=
        ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le⟩
      obtain ⟨Tq, _, _, hAg_q⟩ := PolydiscSurface.published_theorem N (by dsimp [N]; omega) q hq
      have hsymm := orthogonal_extension_norm_symm (SzegoSection.hardy N) hp hq_conj T Tq hAg hAg_q
      have hhi_q := hnorm_le_two q hq hq2 Tq hAg_q
      have hq_sub : q - 1 = 1 / (p - 1) := by dsimp [q]; field_simp [hpm.ne']; ring
      rw [hsymm]
      refine hhi_q.trans ?_
      have hdiv : polydiscUpperConst N A / (q - 1) ^ N = polydiscUpperConst N A * (p - 1) ^ N := by
        rw [hq_sub, one_div_pow]
        field_simp [pow_ne_zero N hpm.ne']
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hpm.le (by linarith : p - 1 ≤ p) N)
        (by unfold polydiscUpperConst; positivity)
  -- Assemble Part (2): Yano extrapolation on `surface N`
  let PN : Lp ℂ 2 (PolydiscMoments.surface N) →L[ℂ] Lp ℂ 2 (PolydiscMoments.surface N) :=
    (SzegoSection.hardy N).starProjection
  have hPN_contr : ∀ y : Lp ℂ 2 (PolydiscMoments.surface N), ‖PN y‖ ≤ ‖y‖ :=
    fun y => (SzegoSection.hardy N).norm_starProjection_apply_le y
  have hLpN : ∀ (p : ℝ), 1 < p → p ≤ 2 →
      ∀ (g : (Fin N → ℂ) → ℂ) (hg_meas : Measurable g) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B),
      eLpNorm (PN ((MemLp.of_bound hg_meas.aestronglyMeasurable B
        (Eventually.of_forall hB)).toLp g)) (ENNReal.ofReal p) (PolydiscMoments.surface N) ≤
        ENNReal.ofReal (polydiscUpperConst N A / (p - 1) ^ N) *
          eLpNorm g (ENNReal.ofReal p) (PolydiscMoments.surface N) := by
    intro p hp1 hp2 g hg_meas B hg_bd
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1.le⟩
    obtain ⟨T, _, hAg, hle2, _⟩ := hpart1 p hp1
    let hg_p : MemLp g (ENNReal.ofReal p) (PolydiscMoments.surface N) :=
      MemLp.of_bound hg_meas.aestronglyMeasurable B (Eventually.of_forall hg_bd)
    let hg_2 : MemLp g 2 (PolydiscMoments.surface N) :=
      MemLp.of_bound hg_meas.aestronglyMeasurable B (Eventually.of_forall hg_bd)
    have hxy : (hg_p.toLp g : (Fin N → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface N] hg_2.toLp g :=
      hg_p.coeFn_toLp.trans hg_2.coeFn_toLp.symm
    have hag := hAg (hg_p.toLp g) (hg_2.toLp g) hxy
    have hub := (hle2 hp2).2
    have hnorm_le : ‖T (hg_p.toLp g)‖ ≤
        (polydiscUpperConst N A / (p - 1) ^ N) * ‖hg_p.toLp g‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hub (norm_nonneg _))
    have henn := ENNReal.ofReal_le_ofReal hnorm_le
    rw [ENNReal.ofReal_mul (by unfold polydiscUpperConst; positivity [show 0 < p - 1 by linarith]),
      Lp.norm_def, Lp.norm_toLp,
      ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
      ENNReal.ofReal_toReal hg_p.eLpNorm_lt_top.ne,
      eLpNorm_congr_ae hag] at henn
    exact henn
  have hyano := yano_extrapolation_finite_measure (by dsimp [N]; omega : 1 ≤ N) PN hPN_contr
    (by unfold polydiscUpperConst; positivity) hLpN
  dsimp only at hyano
  rw [surface_real_univ N] at hyano
  exact ⟨hpart1, hyano.1, hyano.2.1, hyano.2.2⟩

end PolydiscSharp

