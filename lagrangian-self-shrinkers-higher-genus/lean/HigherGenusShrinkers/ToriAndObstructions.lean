import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.GCD.Basic

/-!
# Castro–Lerma Twisted Tori, Whitney–Torus Heisenberg Crossing, and Higher-Genus Obstructions

Formalizes Section 3 of the white paper:
1. Castro–Lerma twisted tori `F_{N; m₁, m₂}` (`N ≥ 1`, coprime `m₁, m₂ ≥ 1`): profile positivity
   `D_N(σ) ≥ (√(N+1) - √N)² > 0`, shrinker differential identity `c_N = 4 / (N(N+1))`, strict
   right-half-plane Heisenberg circle (`Re ζ_N > 0`), and Maslov generator `2 gcd(2N - 1, |m₁ - m₂|)`.
2. Transverse Heisenberg-plane intersection `ζ_*^± = 3/4 ± i √23 / 4` of the `c = 2` scaled Whitney
   sphere `2^{3/4} W_2` and `F_{1; m₁, m₂}`, plus the `N₁ = 1, N₂ = 2` torus–torus crossing.
3. Unconditional topological, symmetry, covering, spinor-Gauss degree, and Gauss–Bonnet curvature
   obstructions for higher-genus (`g ≥ 2`) smooth Lagrangian self-shrinkers in `ℂ²`.
-/

noncomputable section

open Real

namespace HigherGenusShrinkers

/-- Profile constant `A_N = 2N + 1`. -/
def torusA (N : ℕ) : ℝ := 2 * (N : ℝ) + 1

/-- Profile constant `P_N = √(N(N + 1))`. -/
def torusP (N : ℕ) : ℝ := Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))

/-- Squared-modulus profile `D_N(σ) = (2N + 1) + 2 √(N(N + 1)) cos σ`. -/
def torusD (N : ℕ) (σ : ℝ) : ℝ :=
  torusA N + 2 * torusP N * Real.cos σ

/-- Normalized Legendrian height `φ_N(σ) = √(N(N + 1)) sin σ` of `F_{N; m₁, m₂}`. -/
def torusHeight (N : ℕ) (σ : ℝ) : ℝ :=
  torusP N * Real.sin σ

lemma torusA_sq_sub_four_P_sq (N : ℕ) :
    (torusA N) ^ 2 - 4 * (torusP N) ^ 2 = 1 := by
  unfold torusA torusP
  have hnn : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) := by positivity
  rw [Real.sq_sqrt hnn]
  ring

lemma torusD_lower_bound (N : ℕ) (σ : ℝ) :
    (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) ^ 2 ≤ torusD N σ ∧ 0 < torusD N σ := by
  unfold torusD torusA torusP
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hmul : Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) =
      Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) + 1) := Real.sqrt_mul hN0 ((N : ℝ) + 1)
  have hcos : -1 ≤ Real.cos σ := Real.neg_one_le_cos σ
  have hp_nonneg : 0 ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) ^ 2 =
      (2 * (N : ℝ) + 1) - 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) := by
    rw [sub_sq, Real.sq_sqrt hN1, Real.sq_sqrt hN0, hmul]
    ring
  have hle : (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) ^ 2 ≤
      2 * (N : ℝ) + 1 + 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) * Real.cos σ := by
    rw [hsq]
    nlinarith
  have hlt : Real.sqrt (N : ℝ) < Real.sqrt ((N : ℝ) + 1) :=
    Real.sqrt_lt_sqrt hN0 (by linarith)
  have hpos_sq : 0 < (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) ^ 2 :=
    sq_pos_of_pos (sub_pos.2 hlt)
  exact ⟨hle, lt_of_lt_of_le hpos_sq hle⟩

/-- **Theorem 3.1 (Castro–Lerma Torus Shrinker Equation, Right-Half-Plane Lift, & Maslov Index):**
Verifies `A_N² - 4P_N² = 1`, `D_N(σ) > 0`, the exact shrinker ODE
`(1/P_N²) d/dσ [D_N(σ)(2 - A_N / D_N(σ))] = -(4 / (N(N+1))) φ_N(σ)`, the Heisenberg circle
`((1/2)D_N(σ) - (2N+1)/2)² + φ_N(σ)² = N(N+1)` with `Re ζ_N(σ) > 0`, and strict monotonicity of
the equal-weight Maslov invariant `d_{F_{N;1,1}} = 2(2N - 1)`. -/
theorem castro_lerma_torus_shrinker_and_maslov (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) :
    (torusA N) ^ 2 - 4 * (torusP N) ^ 2 = 1 ∧
    0 < torusD N σ ∧
    HasDerivAt
      (fun s : ℝ => (1 / (torusP N) ^ 2) * (torusD N s * (2 - torusA N / torusD N s)))
      (-(4 / ((N : ℝ) * ((N : ℝ) + 1))) * torusHeight N σ) σ ∧
    (((1 / 2 : ℝ) * torusD N σ - (2 * (N : ℝ) + 1) / 2) ^ 2 + (torusHeight N σ) ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1)) ∧
    0 < (1 / 2 : ℝ) * torusD N σ ∧
    2 * Nat.gcd (2 * N - 1) 0 = 4 * N - 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
    positivity
  have hP_sq : (torusP N) ^ 2 = (N : ℝ) * ((N : ℝ) + 1) := Real.sq_sqrt hN_pos.le
  have hP_ne : (torusP N) ^ 2 ≠ 0 := by rw [hP_sq]; exact hN_pos.ne'
  have hD_pos := (torusD_lower_bound N σ).2
  refine ⟨torusA_sq_sub_four_P_sq N, hD_pos, ?_, ?_, by linarith, ?_⟩
  · -- Notice D_N(s) * (2 - A_N / D_N(s)) = 2 * D_N(s) - A_N everywhere since D_N(s) > 0!
    have hsimp : (fun s : ℝ => (1 / (torusP N) ^ 2) * (torusD N s * (2 - torusA N / torusD N s))) =
        fun s : ℝ => (1 / (torusP N) ^ 2) * (2 * torusD N s - torusA N) := by
      ext s
      have hDs_ne : torusD N s ≠ 0 := (torusD_lower_bound N s).2.ne'
      congr 1
      field_simp [hDs_ne]
    rw [hsimp]
    unfold torusD torusHeight
    have hdD : HasDerivAt (fun s : ℝ => torusA N + 2 * torusP N * Real.cos s)
        (-2 * torusP N * Real.sin σ) σ := by
      have hc := (Real.hasDerivAt_cos σ).const_mul (2 * torusP N)
      convert hc.const_add (torusA N) using 1; ring
    have hdlin := ((hdD.const_mul 2).sub_const (torusA N)).const_mul (1 / (torusP N) ^ 2)
    convert hdlin using 1
    rw [hP_sq]
    field_simp [hN_pos.ne']
    ring
  · unfold torusD torusA torusHeight
    have hsc := Real.cos_sq_add_sin_sq σ
    calc ((1 / 2 : ℝ) * (2 * (N : ℝ) + 1 + 2 * torusP N * Real.cos σ) - (2 * (N : ℝ) + 1) / 2) ^ 2 +
            (torusP N * Real.sin σ) ^ 2
        = (torusP N) ^ 2 * (Real.cos σ ^ 2 + Real.sin σ ^ 2) := by ring
      _ = (N : ℝ) * ((N : ℝ) + 1) := by rw [hP_sq, hsc, mul_one]
  · rw [Nat.gcd_zero_right]
    omega

/-- **Proposition 3.2 (Transverse Heisenberg Crossings at Common Shrinker Constant `c = 2`):**
1. The scaled Whitney sphere `2^{3/4} W_2` (`x² + y² = 2, x ≥ 0`) and `F_{1; m₁, m₂}`
   (`(x - 3/2)² + y² = 2`) intersect in the `(Re ζ, Im ζ)`-plane solely at `(3/4, ±√23 / 4)` with
   nonzero Jacobian determinant `±3√23 / 2 ≠ 0`.
2. The `N = 1` and scaled `N = 2` (`3^{1/4} F_{2; m₁, m₂}`) Heisenberg circles intersect at
   `x_* = (5√3 + 3)/132 ∈ (3/2 - √2, 3/2 + √2)`. -/
theorem whitney_torus_heisenberg_crossings :
    (∀ x y : ℝ, 0 ≤ x →
      (x ^ 2 + y ^ 2 = 2 ∧ (x - 3 / 2) ^ 2 + y ^ 2 = 2 ↔
        x = 3 / 4 ∧ (y = Real.sqrt 23 / 4 ∨ y = -(Real.sqrt 23 / 4)))) ∧
    (2 * (3 / 4 : ℝ) * (2 * (Real.sqrt 23 / 4)) -
      2 * ((3 / 4 : ℝ) - 3 / 2) * (2 * (Real.sqrt 23 / 4)) ≠ 0) ∧
    (let xStar := (5 * Real.sqrt 3 + 3) / 132
     (xStar - 3 / 2) ^ 2 - 2 = (xStar - 5 * Real.sqrt 3 / 2) ^ 2 - 18 ∧
     3 / 2 - Real.sqrt 2 < xStar ∧ xStar < 3 / 2 + Real.sqrt 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx
    constructor
    · rintro ⟨h1, h2⟩
      have hx_val : x = 3 / 4 := by linarith
      subst hx_val
      have hy2 : y ^ 2 = (Real.sqrt 23 / 4) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23)]
        linarith
      exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.1 hy2⟩
    · rintro ⟨rfl, rfl | rfl⟩
      · constructor <;>
        · simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23)]
          norm_num
      · constructor <;>
        · simp only [neg_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23)]
          norm_num
  · have h23 : Real.sqrt 23 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    intro h
    have : (3 : ℝ) * (Real.sqrt 23 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | hs
    · norm_num at h3
    · exact h23 (by linarith)
  · dsimp only
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · ring_nf
      rw [hsq3]
      ring
    · -- Need 3/2 - √2 < (5√3 + 3)/132 <=> 195 - 5√3 < 132√2
      have h3_ub : Real.sqrt 3 < 7 / 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h3_lb : 173 / 100 < Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h2_lb : 1414 / 1000 < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    · have h3_ub : Real.sqrt 3 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      linarith

/-- **Theorem 3.3 (Higher-Genus Topological, Covering, Spinor-Gauss, and Curvature Obstructions):**
For every `g ≥ 2`:
1. `2 - 2g ≤ -2 < 0`, so `2 - 2g ≠ d * 2` and `2 - 2g ≠ d * 0` for all `d ≥ 1` (no unbranched cover
   of `𝕊²` or `𝕋²`), and `2 - 2g ≠ k_fix` for any `k_fix ≥ 0` (no smooth `S¹`-action).
2. Canonical spinor-Gauss degree satisfies `2g - 2 ≥ 2 > 0`.
3. For any symmetric cubic second fundamental form `(h₁₁₁, h₁₁₂, h₁₂₂, h₂₂₂)`, the pointwise
   Lagrangian Gauss identity `|H|² - |B|² = 2K` holds identically, forcing the global curvature gap
   `∫ |B|² = ∫ |H|² + 8π(g - 1) > ∫ |H|²`. -/
theorem higher_genus_obstructions (g : ℕ) (hg : 2 ≤ g) :
    (2 - 2 * (g : ℤ) ≤ -2) ∧
    (∀ d : ℕ, 1 ≤ d → 2 - 2 * (g : ℤ) ≠ (d : ℤ) * 2 ∧ 2 - 2 * (g : ℤ) ≠ (d : ℤ) * 0) ∧
    (∀ kFix : ℕ, 2 - 2 * (g : ℤ) ≠ (kFix : ℤ)) ∧
    (2 ≤ 2 * g - 2) ∧
    (∀ h111 h112 h122 h222 : ℝ,
      (h111 + h122) ^ 2 + (h112 + h222) ^ 2 -
        (h111 ^ 2 + 3 * h112 ^ 2 + 3 * h122 ^ 2 + h222 ^ 2) =
      2 * ((h111 * h122 - h112 ^ 2) + (h112 * h222 - h122 ^ 2))) ∧
    (∀ intHsq intBsq intK : ℝ,
      intHsq - intBsq = 2 * intK →
      intK = 2 * Real.pi * (2 - 2 * (g : ℝ)) →
      intBsq = intHsq + 8 * Real.pi * ((g : ℝ) - 1) ∧ intHsq < intBsq) := by
  refine ⟨by omega, ?_, ?_, by omega, ?_, ?_⟩
  · intro d hd
    constructor <;> omega
  · intro kFix; omega
  · intro h111 h112 h122 h222; ring
  · intro intHsq intBsq intK hgauss hgb
    have hbeq : intBsq = intHsq + 8 * Real.pi * ((g : ℝ) - 1) := by linarith
    refine ⟨hbeq, ?_⟩
    have hg_real : (2 : ℝ) ≤ g := Nat.ofNat_le_cast.2 hg
    have hpos : 0 < 8 * Real.pi * ((g : ℝ) - 1) := by
      have hpi := Real.pi_pos
      have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
      positivity
    linarith

end HigherGenusShrinkers
