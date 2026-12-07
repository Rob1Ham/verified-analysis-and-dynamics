/-
Exact Taylor forms, normalized eigenvectors, and Kuznetsov's first Lyapunov coefficient
(`-8291/1833192`) at `(β, C) = (5, 1/2)` for Case #94.
-/
import NonconvergentOrbits.Spectrum
import NonconvergentOrbits.Linearization
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Reflection

noncomputable section

namespace NonconvergentOrbits.Case94

open Matrix

/-- The symmetric bilinear form `B(x, y) = Σ f_{jk} x_j y_k` of second derivatives of `f`
at `(4,4,4)`, written on coordinates. -/
def B3s {𝕜 : Type*} [Field 𝕜] (x0 x1 x2 y0 y1 y2 : 𝕜) : 𝕜 :=
  1 / 6 * x0 * y0 + 7 / 72 * (x0 * y1 + x1 * y0) - 5 / 36 * (x0 * y2 + x2 * y0)
    + 1 / 18 * x1 * y1 - 5 / 72 * (x1 * y2 + x2 * y1)

/-- The symmetric trilinear form `C(x, y, z) = Σ f_{jkl} x_j y_k z_l` of third derivatives
of `f` at `(4,4,4)`, written on coordinates. -/
def C3s {𝕜 : Type*} [Field 𝕜] (x0 x1 x2 y0 y1 y2 z0 z1 z2 : 𝕜) : 𝕜 :=
  -(1 / 12) * x0 * y0 * z0
    - 5 / 108 * (x0 * y0 * z1 + x0 * y1 * z0 + x1 * y0 * z0)
    + 5 / 108 * (x0 * y0 * z2 + x0 * y2 * z0 + x2 * y0 * z0)
    - 11 / 432 * (x0 * y1 * z1 + x1 * y0 * z1 + x1 * y1 * z0)
    + 5 / 216 * (x0 * y1 * z2 + x0 * y2 * z1 + x1 * y0 * z2 + x1 * y2 * z0 + x2 * y0 * z1
        + x2 * y1 * z0)
    - 1 / 72 * x1 * y1 * z1
    + 5 / 432 * (x1 * y1 * z2 + x1 * y2 * z1 + x2 * y1 * z1)

/-- The second-order Taylor form on vectors. -/
def secondForm {𝕜 : Type*} [Field 𝕜] (x y : Fin 3 → 𝕜) : 𝕜 :=
  B3s (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)

/-- The third-order Taylor form on vectors. -/
def thirdForm {𝕜 : Type*} [Field 𝕜] (x y z : Fin 3 → 𝕜) : 𝕜 :=
  C3s (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 0) (z 1) (z 2)

theorem secondForm_comm {𝕜 : Type*} [Field 𝕜] (x y : Fin 3 → 𝕜) :
    secondForm x y = secondForm y x := by
  unfold secondForm B3s
  ring

theorem thirdForm_comm12 {𝕜 : Type*} [Field 𝕜] (x y z : Fin 3 → 𝕜) :
    thirdForm x y z = thirdForm y x z := by
  unfold thirdForm C3s
  ring

theorem thirdForm_comm23 {𝕜 : Type*} [Field 𝕜] (x y z : Fin 3 → 𝕜) :
    thirdForm x y z = thirdForm x z y := by
  unfold thirdForm C3s
  ring

theorem secondForm_closed {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (x y : Fin 3 → 𝕜) :
    secondForm x y
      = -((-(1 / 2) * x 0 - 1 / 3 * x 1 + 5 / 6 * x 2) * ((2 * y 0 + y 1) / 12)
          + (-(1 / 2) * y 0 - 1 / 3 * y 1 + 5 / 6 * y 2) * ((2 * x 0 + x 1) / 12)) := by
  unfold secondForm B3s
  ring

theorem thirdForm_closed {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (x y z : Fin 3 → 𝕜) :
    thirdForm x y z
      = 2 * ((-(1 / 2) * x 0 - 1 / 3 * x 1 + 5 / 6 * x 2) * ((2 * y 0 + y 1) / 12)
              * ((2 * z 0 + z 1) / 12)
          + (-(1 / 2) * y 0 - 1 / 3 * y 1 + 5 / 6 * y 2) * ((2 * x 0 + x 1) / 12)
              * ((2 * z 0 + z 1) / 12)
          + (-(1 / 2) * z 0 - 1 / 3 * z 1 + 5 / 6 * z 2) * ((2 * x 0 + x 1) / 12)
              * ((2 * y 0 + y 1) / 12)) := by
  unfold thirdForm C3s
  ring

theorem rhs_closed_form (x y z : ℝ) (hden : 6 + x + y / 2 ≠ 0) :
    (5 * (4 + z) + (4 + x)) / ((1 / 2) * (4 + y) + (4 + x))
      = 4 + (-(1 / 2) * x - (1 / 3) * y + (5 / 6) * z) / (1 + (2 * x + y) / 12) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + (2 * x + y) / 12 := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := by
    intro h0
    apply hden
    rw [h0] at ht
    linarith
  have hD : (1 / 2) * (4 + y) + (4 + x) = 6 * t := by rw [ht]; ring
  have hN : 5 * (4 + z) + (4 + x)
      = 6 * (-(1 / 2) * x - (1 / 3) * y + (5 / 6) * z) + 24 * t := by rw [ht]; ring
  rw [hD, hN, ← ht]
  field_simp
  ring

/-- The quartic remainder: numerator minus (cubic Taylor polynomial) × denominator. -/
def R4 (x y z : ℝ) : ℝ :=
  x ^ 4 / 72 + 13 * x ^ 3 * y / 432 - 5 * x ^ 3 * z / 216 + 7 * x ^ 2 * y ^ 2 / 288
    - 5 * x ^ 2 * y * z / 144 + 5 * x * y ^ 3 / 576 - 5 * x * y ^ 2 * z / 288 + y ^ 4 / 864
    - 5 * y ^ 3 * z / 1728

theorem taylor_identity (x y z : ℝ) (hden : 6 + x + y / 2 ≠ 0) :
    (5 * (4 + z) + (4 + x)) / ((1 / 2) * (4 + y) + (4 + x))
      = 4 + (-(1 / 2) * x - (1 / 3) * y + (5 / 6) * z)
        + (1 / 2) * secondForm ![x, y, z] ![x, y, z]
        + (1 / 6) * thirdForm ![x, y, z] ![x, y, z] ![x, y, z]
        + R4 x y z / (6 + x + y / 2) := by
  have h2 : (1 / 2) * (4 + y) + (4 + x) = 6 + x + y / 2 := by ring
  rw [h2]
  show (5 * (4 + z) + (4 + x)) / (6 + x + y / 2)
      = 4 + (-(1 / 2) * x - (1 / 3) * y + (5 / 6) * z)
        + (1 / 2) * B3s x y z x y z + (1 / 6) * C3s x y z x y z x y z
        + R4 x y z / (6 + x + y / 2)
  rw [div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
  unfold B3s C3s R4
  ring

theorem abs_mul4_le {M a b c d : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (hd : |d| ≤ M) : |a * b * c * d| ≤ M ^ 4 := by
  have hM : 0 ≤ M := le_trans (abs_nonneg a) ha
  rw [abs_mul, abs_mul, abs_mul]
  calc |a| * |b| * |c| * |d| ≤ M * M * M * M := by gcongr
    _ = M ^ 4 := by ring

theorem taylor_remainder_bound (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |R4 x y z / (6 + x + y / 2)| ≤ (max |x| (max |y| |z|)) ^ 4 := by
  set M := max |x| (max |y| |z|) with hM
  have hxM : |x| ≤ M := le_max_left _ _
  have hyM : |y| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hzM : |z| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM4 : 0 ≤ M ^ 4 := by positivity
  have hD : 9 / 2 ≤ 6 + x + y / 2 := by
    have := abs_le.mp hx
    have := abs_le.mp hy
    linarith
  have e : R4 x y z = (x * x * x * x) / 72 + 13 * (x * x * x * y) / 432 - 5 * (x * x * x * z) / 216
      + 7 * (x * x * y * y) / 288 - 5 * (x * x * y * z) / 144 + 5 * (x * y * y * y) / 576
      - 5 * (x * y * y * z) / 288 + (y * y * y * y) / 864 - 5 * (y * y * y * z) / 1728 := by
    unfold R4
    ring
  have h1 := abs_le.mp (abs_mul4_le hxM hxM hxM hxM)
  have h2 := abs_le.mp (abs_mul4_le hxM hxM hxM hyM)
  have h3 := abs_le.mp (abs_mul4_le hxM hxM hxM hzM)
  have h4 := abs_le.mp (abs_mul4_le hxM hxM hyM hyM)
  have h5 := abs_le.mp (abs_mul4_le hxM hxM hyM hzM)
  have h6 := abs_le.mp (abs_mul4_le hxM hyM hyM hyM)
  have h7 := abs_le.mp (abs_mul4_le hxM hyM hyM hzM)
  have h8 := abs_le.mp (abs_mul4_le hyM hyM hyM hyM)
  have h9 := abs_le.mp (abs_mul4_le hyM hyM hyM hzM)
  have hR : |R4 x y z| ≤ 5 / 32 * M ^ 4 := by
    rw [e, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
      h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]
  have hDpos : 0 < 6 + x + y / 2 := by linarith
  rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  nlinarith

/-- The Jacobian of `F` at the equilibrium. -/
def A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; -1 / 2, -1 / 3, 5 / 6]

/-- Eigenvector `q = (1, λ, λ²)`. -/
def q : Fin 3 → ℂ := ![1, lam, lam ^ 2]

/-- Its complex conjugate. -/
def qb : Fin 3 → ℂ := ![1, lamb, lamb ^ 2]

/-- Adjoint eigenvector `p`, normalized by `⟨p, q⟩ = 1`. -/
def p : Fin 3 → ℂ :=
  ![11 / 46 - 2 / 115 * s, 8 / 23 + 13 / 230 * s, -6 / 23 + 21 / 115 * s]

/-- Its complex conjugate. -/
def pb : Fin 3 → ℂ :=
  ![11 / 46 + 2 / 115 * s, 8 / 23 - 13 / 230 * s, -6 / 23 - 21 / 115 * s]

theorem companion_mulVec (c₀ c₁ c₂ : ℂ) (u : Fin 3 → ℂ) :
    !![0, 1, 0; 0, 0, 1; c₀, c₁, c₂] *ᵥ u = ![u 1, u 2, c₀ * u 0 + c₁ * u 1 + c₂ * u 2] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem companion_transpose_mulVec (c₀ c₁ c₂ : ℂ) (u : Fin 3 → ℂ) :
    (!![0, 1, 0; 0, 0, 1; c₀, c₁, c₂])ᵀ *ᵥ u = ![c₀ * u 2, u 0 + c₁ * u 2, u 1 + c₂ * u 2] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem smul_sub_companion_mulVec (z c₀ c₁ c₂ : ℂ) (u : Fin 3 → ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - !![0, 1, 0; 0, 0, 1; c₀, c₁, c₂]) *ᵥ u
      = ![z * u 0 - u 1, z * u 1 - u 2, -c₀ * u 0 - c₁ * u 1 + (z - c₂) * u 2] := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, companion_mulVec]
  funext i
  fin_cases i
  · show z * u 0 - u 1 = z * u 0 - u 1
    rfl
  · show z * u 1 - u 2 = z * u 1 - u 2
    rfl
  · show z * u 2 - (c₀ * u 0 + c₁ * u 1 + c₂ * u 2) = -c₀ * u 0 - c₁ * u 1 + (z - c₂) * u 2
    ring

theorem dot_third (u : Fin 3 → ℂ) (t : ℂ) : u ⬝ᵥ ![0, 0, t] = u 2 * t := by
  simp [dotProduct, Fin.sum_univ_three]

theorem char_lam : (-1 / 2 : ℂ) * 1 + (-1 / 3) * lam + 5 / 6 * lam ^ 2 = lam * lam ^ 2 := by
  unfold lam
  linear_combination ((-7 / 54) + (-1 / 27) * s) * s_sq

theorem A_mulVec_q : A *ᵥ q = lam • q := by
  unfold A
  rw [companion_mulVec]
  funext i
  fin_cases i
  · show lam = lam * 1
    ring
  · show lam ^ 2 = lam * lam
    ring
  · show (-1 / 2 : ℂ) * 1 + (-1 / 3) * lam + 5 / 6 * lam ^ 2 = lam * lam ^ 2
    exact char_lam

theorem At_mulVec_p : Aᵀ *ᵥ p = lamb • p := by
  unfold A
  rw [companion_transpose_mulVec]
  funext i
  fin_cases i
  · show (-1 / 2 : ℂ) * (-6 / 23 + 21 / 115 * s) = lamb * (11 / 46 - 2 / 115 * s)
    unfold lamb
    linear_combination ((-2 / 345 : ℂ)) * s_sq
  · show (11 / 46 - 2 / 115 * s) + (-1 / 3 : ℂ) * (-6 / 23 + 21 / 115 * s)
        = lamb * (8 / 23 + 13 / 230 * s)
    unfold lamb
    linear_combination ((13 / 690 : ℂ)) * s_sq
  · show (8 / 23 + 13 / 230 * s) + (5 / 6 : ℂ) * (-6 / 23 + 21 / 115 * s)
        = lamb * (-6 / 23 + 21 / 115 * s)
    unfold lamb
    linear_combination ((7 / 115 : ℂ)) * s_sq

theorem star_s : star s = -s := conj_s

theorem star_lam : star lam = lamb := conj_lam

theorem star_lamb : star lamb = lam := by
  rw [← star_lam, star_star]

theorem star_q : star q = qb := by
  funext i
  fin_cases i
  · show star (1 : ℂ) = 1
    simp
  · show star lam = lamb
    exact star_lam
  · show star (lam ^ 2) = lamb ^ 2
    rw [star_pow, star_lam]

theorem star_p : star p = pb := by
  funext i
  fin_cases i
  · show star (11 / 46 - 2 / 115 * s) = 11 / 46 + 2 / 115 * s
    rw [star_sub, star_mul', star_s, star_div₀, star_div₀]
    simp
  · show star (8 / 23 + 13 / 230 * s) = 8 / 23 - 13 / 230 * s
    rw [star_add, star_mul', star_s, star_div₀, star_div₀]
    simp
    ring
  · show star (-6 / 23 + 21 / 115 * s) = -6 / 23 - 21 / 115 * s
    rw [star_add, star_mul', star_s, star_div₀, star_div₀]
    simp
    ring

theorem p_dot_q : star p ⬝ᵥ q = 1 := by
  rw [star_p]
  simp only [dotProduct, Fin.sum_univ_three]
  show (11 / 46 + 2 / 115 * s) * 1 + (8 / 23 - 13 / 230 * s) * lam
      + (-6 / 23 - 21 / 115 * s) * lam ^ 2 = 1
  unfold lam
  linear_combination ((-89 / 690) + (-7 / 345) * s) * s_sq

theorem p_dot_qb : star p ⬝ᵥ star q = 0 := by
  rw [star_p, star_q]
  simp only [dotProduct, Fin.sum_univ_three]
  show (11 / 46 + 2 / 115 * s) * 1 + (8 / 23 - 13 / 230 * s) * lamb
      + (-6 / 23 - 21 / 115 * s) * lamb ^ 2 = 0
  unfold lamb
  linear_combination ((49 / 690) + (-7 / 345) * s) * s_sq

def Bvec (x y : Fin 3 → ℂ) : Fin 3 → ℂ := ![0, 0, secondForm x y]

def Cvec (x y z : Fin 3 → ℂ) : Fin 3 → ℂ := ![0, 0, thirdForm x y z]

theorem secondForm_q_qb : secondForm q qb = 47 / 162 := by
  show B3s 1 lam (lam ^ 2) 1 lamb (lamb ^ 2) = 47 / 162
  unfold B3s lam lamb
  linear_combination ((-13 / 486 : ℂ)) * s_sq

theorem secondForm_q_q : secondForm q q = 211 / 486 - 17 / 243 * s := by
  show B3s 1 lam (lam ^ 2) 1 lam (lam ^ 2) = 211 / 486 - 17 / 243 * s
  unfold B3s lam
  linear_combination ((-1 / 18) + (-5 / 972) * s) * s_sq

theorem thirdForm_q_q_qb : thirdForm q q qb = -629 / 2916 + 67 / 5832 * s := by
  show C3s 1 lam (lam ^ 2) 1 lam (lam ^ 2) 1 lamb (lamb ^ 2) = -629 / 2916 + 67 / 5832 * s
  unfold C3s lam lamb
  linear_combination ((65 / 2916) + (19 / 17496) * s + (-5 / 34992) * s ^ 2) * s_sq

def h11 : Fin 3 → ℂ := ![47 / 162, 47 / 162, 47 / 162]

def h20 : Fin 3 → ℂ :=
  ![159 / 574 - 3 / 287 * s, -13 / 1722 + 107 / 861 * s, -4267 / 15498 - 19 / 1107 * s]

theorem inv_mulVec_of_mulVec {M : Matrix (Fin 3) (Fin 3) ℂ} {h v : Fin 3 → ℂ}
    (hdet : M.det ≠ 0) (hM : M *ᵥ h = v) : M⁻¹ *ᵥ v = h := by
  rw [← hM, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

theorem det_one_sub_A : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det = 1 := by
  have h := companion_charpoly (-1 / 2) (-1 / 3) (5 / 6) 1
  rw [one_smul] at h
  unfold A
  rw [h]
  norm_num

theorem det_lam_sq_sub_A :
    ((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det = 1169 / 729 - 140 / 729 * s := by
  unfold A
  rw [companion_charpoly]
  unfold lam
  linear_combination ((-301 / 1458) + (40 / 729) * s + (95 / 1458) * s ^ 2 + (4 / 243) * s ^ 3
    + (1 / 729) * s ^ 4) * s_sq

theorem det_lam_sq_sub_A_ne : ((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det ≠ 0 := by
  rw [det_lam_sq_sub_A]
  intro h
  have := congrArg Complex.re h
  norm_num [s] at this

theorem one_sub_A_mulVec_h11 : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - A) *ᵥ h11 = Bvec q qb := by
  have h := smul_sub_companion_mulVec 1 (-1 / 2) (-1 / 3) (5 / 6) h11
  rw [one_smul] at h
  unfold A Bvec
  rw [h, secondForm_q_qb]
  funext i
  fin_cases i
  · show (1 : ℂ) * (47 / 162) - 47 / 162 = 0
    ring
  · show (1 : ℂ) * (47 / 162) - 47 / 162 = 0
    ring
  · show -(-1 / 2 : ℂ) * (47 / 162) - (-1 / 3) * (47 / 162) + (1 - 5 / 6) * (47 / 162) = 47 / 162
    ring

theorem lam_sq_sub_A_mulVec_h20 :
    ((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A) *ᵥ h20 = Bvec q q := by
  unfold A Bvec
  rw [smul_sub_companion_mulVec, secondForm_q_q]
  funext i
  fin_cases i
  · show lam ^ 2 * (159 / 574 - 3 / 287 * s) - (-13 / 1722 + 107 / 861 * s) = 0
    unfold lam
    linear_combination ((15 / 574) + (-1 / 861) * s) * s_sq
  · show lam ^ 2 * (-13 / 1722 + 107 / 861 * s) - (-4267 / 15498 - 19 / 1107 * s) = 0
    unfold lam
    linear_combination ((281 / 5166) + (107 / 7749) * s) * s_sq
  · show -(-1 / 2 : ℂ) * (159 / 574 - 3 / 287 * s) - (-1 / 3) * (-13 / 1722 + 107 / 861 * s)
        + (lam ^ 2 - 5 / 6) * (-4267 / 15498 - 19 / 1107 * s) = 211 / 486 - 17 / 243 * s
    unfold lam
    linear_combination ((-1777 / 46494) + (-19 / 9963) * s) * s_sq

theorem inv_h11 : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - A)⁻¹ *ᵥ Bvec q qb = h11 :=
  inv_mulVec_of_mulVec (by rw [det_one_sub_A]; exact one_ne_zero) one_sub_A_mulVec_h11

theorem inv_h20 : ((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A)⁻¹ *ᵥ Bvec q q = h20 :=
  inv_mulVec_of_mulVec det_lam_sq_sub_A_ne lam_sq_sub_A_mulVec_h20

theorem lyapunov_bracket :
    lamb * (pb ⬝ᵥ Cvec q q qb + 2 * (pb ⬝ᵥ Bvec q h11) + pb ⬝ᵥ Bvec qb h20)
      = -8291 / 916596 + 76907 / 32080860 * s := by
  unfold Cvec Bvec
  rw [dot_third, dot_third, dot_third]
  show lamb * ((-6 / 23 - 21 / 115 * s) * C3s 1 lam (lam ^ 2) 1 lam (lam ^ 2) 1 lamb (lamb ^ 2)
      + 2 * ((-6 / 23 - 21 / 115 * s) * B3s 1 lam (lam ^ 2) (47 / 162) (47 / 162) (47 / 162))
      + (-6 / 23 - 21 / 115 * s) * B3s 1 lamb (lamb ^ 2) (159 / 574 - 3 / 287 * s)
          (-13 / 1722 + 107 / 861 * s) (-4267 / 15498 - 19 / 1107 * s))
      = -8291 / 916596 + 76907 / 32080860 * s
  unfold C3s B3s lam lamb
  linear_combination ((20074 / 72181935) + (-8941 / 14436387) * s
    + (133957 / 384970320) * s ^ 2 + (929 / 41246820) * s ^ 3 + (-7 / 804816) * s ^ 4) * s_sq

theorem lyapunov_coefficient :
    (1 / 2 : ℝ) * (star lam *
        (star p ⬝ᵥ Cvec q q (star q)
          + 2 * (star p ⬝ᵥ Bvec q (((1 : Matrix (Fin 3) (Fin 3) ℂ) - A)⁻¹ *ᵥ Bvec q (star q)))
          + star p ⬝ᵥ Bvec (star q)
              (((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A)⁻¹ *ᵥ Bvec q q))).re
      = -8291 / 1833192 := by
  rw [star_p, star_q, star_lam, inv_h11, inv_h20, lyapunov_bracket]
  simp [s]
  norm_num

end NonconvergentOrbits.Case94

end
