import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Tropical Somos-4 Max-Plus Dynamics and Periodic Pattern Repetition at Unit Spectral Radius

Establishes periodic max-branch repetition and quadratic divergence at unit spectral radius
`ρ(Π) = 1` for the fourth-order tropical Somos-4 max-plus recurrence of A. P. Fordy and
A. N. W. Hone (*Comm. Math. Phys.* **325** (2014), no. 2, 527–584, Example 3.6; cf. Y. S. Huang
and P. M. Knopf, *J. Difference Equ. Appl.* **26** (2020), no. 7, 871–912, §2, pp. 888–903 for
hyperbolic `|λ| > 1` periodic companion-matrix products):
`d (n + 4) + d n = max (d (n + 3) + d (n + 1)) (2 * d (n + 2))`.

We establish:
1. Existence and uniqueness of solutions for every initial quadruple `(a₀, a₁, a₂, a₃) ∈ ℝ⁴`.
2. Explicit closed-form quadratic trajectory from `(0, 2, 3, 7)` exhibiting **strict** (tie-free)
   max-branch pattern `+ - + + - + - -` of minimal period `8`, exact 8-step companion product `Π`
   with characteristic polynomial `(X - 1) ^ 4`, unit spectral radius (`∀ μ ∈ ℂ`, `Π w = μ w` with
   `w ≠ 0` implies `μ = 1` and `‖μ‖ = 1`), size-3 Jordan nilpotency `(Π - 1) ^ 3 = 0` with
   `(Π - 1) ^ 2 ≠ 0`, quadratic lower bound `(n : ℝ) ^ 2 / 8 ≤ d n`, asymptotic quadratic rate
   `d n / n ^ 2 → 1 / 8`, and divergence `d n → +∞`.
3. Canonical cluster-denominator trajectory from `(0, 0, 0, 1)` governed by the same 8-step
   companion product `Π`, with asymptotic quadratic rate `d n / n ^ 2 → 1 / 16` and `d n → +∞`.
-/

open Filter Topology Matrix Polynomial
noncomputable section

namespace TropicalSomos4

/-- Single-step state advance `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃, max(x₃ + x₁, 2 x₂) - x₀)`. -/
def step (s : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![s 1, s 2, s 3, max (s 3 + s 1) (2 * s 2) - s 0]

/-- Existence and uniqueness of solutions to tropical Somos-4 for any initial quadruple in `ℝ⁴`. -/
theorem solution_exists_unique (a₀ a₁ a₂ a₃ : ℝ) :
    ∃! d : ℕ → ℝ,
      d 0 = a₀ ∧ d 1 = a₁ ∧ d 2 = a₂ ∧ d 3 = a₃ ∧
      ∀ n : ℕ, d (n + 4) + d n = max (d (n + 3) + d (n + 1)) (2 * d (n + 2)) := by
  let s₀ : Fin 4 → ℝ := ![a₀, a₁, a₂, a₃]
  let d : ℕ → ℝ := fun n => (step^[n] s₀) 0
  have hd1 : ∀ n, d (n + 1) = (step^[n] s₀) 1 := by
    intro n; simp [d, Function.iterate_succ_apply', step]
  have hd2 : ∀ n, d (n + 2) = (step^[n] s₀) 2 := by
    intro n
    rw [show n + 2 = (n + 1) + 1 by omega, hd1 (n + 1)]
    simp [Function.iterate_succ_apply', step]
  have hd3 : ∀ n, d (n + 3) = (step^[n] s₀) 3 := by
    intro n
    rw [show n + 3 = (n + 1) + 2 by omega, hd2 (n + 1)]
    simp [Function.iterate_succ_apply', step]
  have hrec : ∀ n, d (n + 4) + d n = max (d (n + 3) + d (n + 1)) (2 * d (n + 2)) := by
    intro n
    rw [show n + 4 = (n + 1) + 3 by omega, hd3 (n + 1), hd1 n, hd2 n, hd3 n]
    simp [d, Function.iterate_succ_apply', step]
  refine ⟨d, ⟨rfl, rfl, rfl, rfl, hrec⟩, ?_⟩
  rintro d' ⟨h0, h1, h2, h3, hrec'⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | m + 4 =>
      have e0 := ih m (by omega)
      have e1 := ih (m + 1) (by omega)
      have e2 := ih (m + 2) (by omega)
      have e3 := ih (m + 3) (by omega)
      have hr := hrec' m
      rw [e0, e1, e2, e3] at hr
      linarith [hrec m, hr]

/-! ## Companion Matrices `M₊`, `M₋`, and the 8-Step Product `Π` -/

/-- Companion matrix for the `+` branch `d_{n+4} = -d_n + d_{n+1} + d_{n+3}`. -/
def Mplus : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
    -1, 1, 0, 1]

/-- Companion matrix for the `-` branch `d_{n+4} = -d_n + 2 d_{n+2}`. -/
def Mminus : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
    -1, 0, 2, 0]

/-- Eight-step linear companion product `Π = M₋ M₋ M₊ M₋ M₊ M₊ M₋ M₊` for pattern `+ - + + - + - -`. -/
def Pi8 : Matrix (Fin 4) (Fin 4) ℝ :=
  Mminus * Mminus * Mplus * Mminus * Mplus * Mplus * Mminus * Mplus

theorem Pi8_explicit :
    Pi8 = !![1, -3, -2, 5;
             1, -3, -3, 6;
             2, -5, -3, 7;
             3, -6, -5, 9] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pi8, Mplus, Mminus, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `(Π - I) ^ 3 = 0`: `Π - I` is nilpotent of index at most `3`. -/
theorem Pi8_sub_one_pow_three : (Pi8 - 1) ^ 3 = 0 := by
  have h1 : Pi8 - 1 = !![0, -3, -2, 5;
                         1, -4, -3, 6;
                         2, -5, -4, 7;
                         3, -6, -5, 8] := by
    rw [Pi8_explicit]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [h1, pow_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `(Π - I) ^ 2 ≠ 0`: `Π` has a genuine Jordan block of size `3` at eigenvalue `1`. -/
theorem Pi8_sub_one_sq_ne_zero : (Pi8 - 1) ^ 2 ≠ 0 := by
  intro h
  have hM : ((Pi8 - 1 : Matrix (Fin 4) (Fin 4) ℝ) ^ 2) = 0 := h
  have h00 : ((Pi8 - 1 : Matrix (Fin 4) (Fin 4) ℝ) ^ 2) 0 0 = 0 := by rw [hM]; rfl
  rw [Pi8_explicit, sq] at h00
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00
  norm_num at h00

/-- Exact characteristic polynomial `charpoly Π = (X - 1) ^ 4`. -/
theorem Pi8_charpoly : Pi8.charpoly = (Polynomial.X - 1) ^ 4 := by
  rw [Pi8_explicit, Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix,
    map_neg, map_one, map_ofNat]
  ring

/-- Unit spectral radius: every complex eigenpair `(μ, w)` (`w ≠ 0`) of `Π` has `μ = 1` and `‖μ‖ = 1`. -/
theorem Pi8_complex_eigenvalue_eq_one (μ : ℂ) (w : Fin 4 → ℂ) (hw : w ≠ 0)
    (heig : (Pi8.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w) :
    μ = 1 ∧ ‖μ‖ = 1 := by
  let Pℂ : Matrix (Fin 4) (Fin 4) ℂ := Pi8.map (algebraMap ℝ ℂ)
  let Nℂ : Matrix (Fin 4) (Fin 4) ℂ := Pℂ - 1
  have hN1 : Nℂ *ᵥ w = (μ - 1) • w := by
    dsimp [Nℂ]
    rw [sub_mulVec, heig, one_mulVec, sub_smul, one_smul]
  have hN2 : (Nℂ * Nℂ) *ᵥ w = (μ - 1) ^ 2 • w := by
    rw [← mulVec_mulVec, hN1, mulVec_smul, hN1, smul_smul, sq]
  have hN3 : (Nℂ ^ 3) *ᵥ w = (μ - 1) ^ 3 • w := by
    rw [pow_three, ← mulVec_mulVec, hN2, mulVec_smul, hN1, smul_smul,
      show (μ - 1) ^ 2 * (μ - 1) = (μ - 1) ^ 3 by ring]
  have hN3_zero : Nℂ ^ 3 = 0 := by
    have h1 : Nℂ = !![0, -3, -2, 5;
                      1, -4, -3, 6;
                      2, -5, -4, 7;
                      3, -6, -5, 8] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Nℂ, Pℂ, Pi8_explicit] <;> norm_num
    rw [h1, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [hN3_zero, zero_mulVec] at hN3
  obtain ⟨i, hwi⟩ := Function.ne_iff.mp hw
  have hi : ((μ - 1) ^ 3) * w i = 0 := by
    have := congrFun hN3.symm i
    simpa [Pi.smul_apply] using this
  have hpow0 : (μ - 1) ^ 3 = 0 := (mul_eq_zero.mp hi).resolve_right hwi
  have hμ1 : μ - 1 = 0 := eq_zero_of_pow_eq_zero hpow0
  have hμ : μ = 1 := sub_eq_zero.mp hμ1
  exact ⟨hμ, by rw [hμ, norm_one]⟩

/-! ## Strict Tie-Free Trajectory from `(0, 2, 3, 7)` -/

/-- Remainder offsets `c_r` for the strict trajectory starting at `(0, 2, 3, 7)`. -/
def strictRem : Fin 8 → ℝ := ![0, 2, 3, 7, 9, 12, 16, 18]

/-- Closed-form quadratic sequence `d_{8k + r} = 8 k² + (15 + 2 r) k + strictRem r`. -/
def strictSeq (n : ℕ) : ℝ :=
  let k : ℝ := ((n / 8 : ℕ) : ℝ)
  let r : ℕ := n % 8
  8 * k ^ 2 + (15 + 2 * (r : ℝ)) * k + strictRem ⟨r, Nat.mod_lt n (by omega)⟩

theorem strictSeq_block (k r : ℕ) (hr : r < 8) :
    strictSeq (8 * k + r) =
      8 * (k : ℝ) ^ 2 + (15 + 2 * (r : ℝ)) * (k : ℝ) + strictRem ⟨r, hr⟩ := by
  unfold strictSeq
  have hdiv : (8 * k + r) / 8 = k := by omega
  have hmod : (8 * k + r) % 8 = r := by omega
  simp [hdiv, hmod]

/-- Exact nonzero constant branch gap `(d_{n+3} + d_{n+1}) - 2 d_{n+2}` along `strictSeq`. -/
def strictGap : Fin 8 → ℝ := ![3, -2, 1, 1, -2, 3, -1, -1]

theorem strictSeq_branch_gap (n : ℕ) :
    (strictSeq (n + 3) + strictSeq (n + 1)) - 2 * strictSeq (n + 2) =
      strictGap ⟨n % 8, Nat.mod_lt n (by omega)⟩ ∧
    strictSeq (n + 4) + strictSeq n =
      max (strictSeq (n + 3) + strictSeq (n + 1)) (2 * strictSeq (n + 2)) := by
  let k := n / 8
  let r := n % 8
  have hr : r < 8 := Nat.mod_lt n (by omega)
  have hn : n = 8 * k + r := (Nat.div_add_mod n 8).symm
  rw [hn]
  have hmod_eq : (8 * k + r) % 8 = r := by omega
  simp only [hmod_eq]
  interval_cases r
  · -- r = 0
    rw [show 8 * k + 0 + 3 = 8 * k + 3 by omega,
        show 8 * k + 0 + 1 = 8 * k + 1 by omega,
        show 8 * k + 0 + 2 = 8 * k + 2 by omega,
        show 8 * k + 0 + 4 = 8 * k + 4 by omega,
        strictSeq_block k 0 (by omega), strictSeq_block k 1 (by omega),
        strictSeq_block k 2 (by omega), strictSeq_block k 3 (by omega),
        strictSeq_block k 4 (by omega)]
    have c0 : strictRem ⟨0, by omega⟩ = 0 := rfl
    have c1 : strictRem ⟨1, by omega⟩ = 2 := rfl
    have c2 : strictRem ⟨2, by omega⟩ = 3 := rfl
    have c3 : strictRem ⟨3, by omega⟩ = 7 := rfl
    have c4 : strictRem ⟨4, by omega⟩ = 9 := rfl
    have g0 : strictGap ⟨0, by omega⟩ = 3 := rfl
    rw [c0, c1, c2, c3, c4, g0]
    push_cast
    have hgap : (8 * (k : ℝ) ^ 2 + (15 + 2 * 3) * (k : ℝ) + 7 +
        (8 * (k : ℝ) ^ 2 + (15 + 2 * 1) * (k : ℝ) + 2)) -
        2 * (8 * (k : ℝ) ^ 2 + (15 + 2 * 2) * (k : ℝ) + 3) = 3 := by ring
    refine ⟨hgap, ?_⟩
    rw [max_eq_left (by linarith)]; ring
  · -- r = 1
    rw [show 8 * k + 1 + 3 = 8 * k + 4 by omega,
        show 8 * k + 1 + 1 = 8 * k + 2 by omega,
        show 8 * k + 1 + 2 = 8 * k + 3 by omega,
        show 8 * k + 1 + 4 = 8 * k + 5 by omega,
        strictSeq_block k 1 (by omega), strictSeq_block k 2 (by omega),
        strictSeq_block k 3 (by omega), strictSeq_block k 4 (by omega),
        strictSeq_block k 5 (by omega)]
    have c1 : strictRem ⟨1, by omega⟩ = 2 := rfl
    have c2 : strictRem ⟨2, by omega⟩ = 3 := rfl
    have c3 : strictRem ⟨3, by omega⟩ = 7 := rfl
    have c4 : strictRem ⟨4, by omega⟩ = 9 := rfl
    have c5 : strictRem ⟨5, by omega⟩ = 12 := rfl
    have g1 : strictGap ⟨1, by omega⟩ = -2 := rfl
    rw [c1, c2, c3, c4, c5, g1]
    push_cast
    have hgap : (8 * (k : ℝ) ^ 2 + (15 + 2 * 4) * (k : ℝ) + 9 +
        (8 * (k : ℝ) ^ 2 + (15 + 2 * 2) * (k : ℝ) + 3)) -
        2 * (8 * (k : ℝ) ^ 2 + (15 + 2 * 3) * (k : ℝ) + 7) = -2 := by ring
    refine ⟨hgap, ?_⟩
    rw [max_eq_right (by linarith)]; ring
  · -- r = 2
    rw [show 8 * k + 2 + 3 = 8 * k + 5 by omega,
        show 8 * k + 2 + 1 = 8 * k + 3 by omega,
        show 8 * k + 2 + 2 = 8 * k + 4 by omega,
        show 8 * k + 2 + 4 = 8 * k + 6 by omega,
        strictSeq_block k 2 (by omega), strictSeq_block k 3 (by omega),
        strictSeq_block k 4 (by omega), strictSeq_block k 5 (by omega),
        strictSeq_block k 6 (by omega)]
    have c2 : strictRem ⟨2, by omega⟩ = 3 := rfl
    have c3 : strictRem ⟨3, by omega⟩ = 7 := rfl
    have c4 : strictRem ⟨4, by omega⟩ = 9 := rfl
    have c5 : strictRem ⟨5, by omega⟩ = 12 := rfl
    have c6 : strictRem ⟨6, by omega⟩ = 16 := rfl
    have g2 : strictGap ⟨2, by omega⟩ = 1 := rfl
    rw [c2, c3, c4, c5, c6, g2]
    push_cast
    have hgap : (8 * (k : ℝ) ^ 2 + (15 + 2 * 5) * (k : ℝ) + 12 +
        (8 * (k : ℝ) ^ 2 + (15 + 2 * 3) * (k : ℝ) + 7)) -
        2 * (8 * (k : ℝ) ^ 2 + (15 + 2 * 4) * (k : ℝ) + 9) = 1 := by ring
    refine ⟨hgap, ?_⟩
    rw [max_eq_left (by linarith)]; ring
  · -- r = 3
    rw [show 8 * k + 3 + 3 = 8 * k + 6 by omega,
        show 8 * k + 3 + 1 = 8 * k + 4 by omega,
        show 8 * k + 3 + 2 = 8 * k + 5 by omega,
        show 8 * k + 3 + 4 = 8 * k + 7 by omega,
        strictSeq_block k 3 (by omega), strictSeq_block k 4 (by omega),
        strictSeq_block k 5 (by omega), strictSeq_block k 6 (by omega),
        strictSeq_block k 7 (by omega)]
    have c3 : strictRem ⟨3, by omega⟩ = 7 := rfl
    have c4 : strictRem ⟨4, by omega⟩ = 9 := rfl
    have c5 : strictRem ⟨5, by omega⟩ = 12 := rfl
    have c6 : strictRem ⟨6, by omega⟩ = 16 := rfl
    have c7 : strictRem ⟨7, by omega⟩ = 18 := rfl
    have g3 : strictGap ⟨3, by omega⟩ = 1 := rfl
    rw [c3, c4, c5, c6, c7, g3]
    push_cast
    have hgap : (8 * (k : ℝ) ^ 2 + (15 + 2 * 6) * (k : ℝ) + 16 +
        (8 * (k : ℝ) ^ 2 + (15 + 2 * 4) * (k : ℝ) + 9)) -
        2 * (8 * (k : ℝ) ^ 2 + (15 + 2 * 5) * (k : ℝ) + 12) = 1 := by ring
    refine ⟨hgap, ?_⟩
    rw [max_eq_left (by linarith)]; ring
  · -- r = 4
    rw [show 8 * k + 4 + 3 = 8 * k + 7 by omega,
        show 8 * k + 4 + 1 = 8 * k + 5 by omega,
        show 8 * k + 4 + 2 = 8 * k + 6 by omega,
        show 8 * k + 4 + 4 = 8 * (k + 1) + 0 by omega,
        strictSeq_block k 4 (by omega), strictSeq_block k 5 (by omega),
        strictSeq_block k 6 (by omega), strictSeq_block k 7 (by omega),
        strictSeq_block (k + 1) 0 (by omega)]
    have c4 : strictRem ⟨4, by omega⟩ = 9 := rfl
    have c5 : strictRem ⟨5, by omega⟩ = 12 := rfl
    have c6 : strictRem ⟨6, by omega⟩ = 16 := rfl
    have c7 : strictRem ⟨7, by omega⟩ = 18 := rfl
    have c0 : strictRem ⟨0, by omega⟩ = 0 := rfl
    have g4 : strictGap ⟨4, by omega⟩ = -2 := rfl
    rw [c4, c5, c6, c7, c0, g4]
    push_cast
    have hgap : (8 * (k : ℝ) ^ 2 + (15 + 2 * 7) * (k : ℝ) + 18 +
        (8 * (k : ℝ) ^ 2 + (15 + 2 * 5) * (k : ℝ) + 12)) -
        2 * (8 * (k : ℝ) ^ 2 + (15 + 2 * 6) * (k : ℝ) + 16) = -2 := by ring
    refine ⟨hgap, ?_⟩
    rw [max_eq_right (by linarith)]; ring
  · -- r = 5
    rw [show 8 * k + 5 + 3 = 8 * (k + 1) + 0 by omega,
        show 8 * k + 5 + 1 = 8 * k + 6 by omega,
        show 8 * k + 5 + 2 = 8 * k + 7 by omega,
        show 8 * k + 5 + 4 = 8 * (k + 1) + 1 by omega,
        strictSeq_block k 5 (by omega), strictSeq_block k 6 (by omega),
        strictSeq_block k 7 (by omega), strictSeq_block (k + 1) 0 (by omega),
        strictSeq_block (k + 1) 1 (by omega)]
    have c5 : strictRem ⟨5, by omega⟩ = 12 := rfl
    have c6 : strictRem ⟨6, by omega⟩ = 16 := rfl
    have c7 : strictRem ⟨7, by omega⟩ = 18 := rfl
    have c0 : strictRem ⟨0, by omega⟩ = 0 := rfl
    have c1 : strictRem ⟨1, by omega⟩ = 2 := rfl
    have g5 : strictGap ⟨5, by omega⟩ = 3 := rfl
    rw [c5, c6, c7, c0, c1, g5]
    push_cast
    have hgap : (8 * ((k : ℝ) + 1) ^ 2 + (15 + 2 * 0) * ((k : ℝ) + 1) + 0 +
        (8 * (k : ℝ) ^ 2 + (15 + 2 * 6) * (k : ℝ) + 16)) -
        2 * (8 * (k : ℝ) ^ 2 + (15 + 2 * 7) * (k : ℝ) + 18) = 3 := by ring
    refine ⟨hgap, ?_⟩
    rw [max_eq_left (by linarith)]; ring
  · -- r = 6
    rw [show 8 * k + 6 + 3 = 8 * (k + 1) + 1 by omega,
        show 8 * k + 6 + 1 = 8 * k + 7 by omega,
        show 8 * k + 6 + 2 = 8 * (k + 1) + 0 by omega,
        show 8 * k + 6 + 4 = 8 * (k + 1) + 2 by omega,
        strictSeq_block k 6 (by omega), strictSeq_block k 7 (by omega),
        strictSeq_block (k + 1) 0 (by omega), strictSeq_block (k + 1) 1 (by omega),
        strictSeq_block (k + 1) 2 (by omega)]
    have c6 : strictRem ⟨6, by omega⟩ = 16 := rfl
    have c7 : strictRem ⟨7, by omega⟩ = 18 := rfl
    have c0 : strictRem ⟨0, by omega⟩ = 0 := rfl
    have c1 : strictRem ⟨1, by omega⟩ = 2 := rfl
    have c2 : strictRem ⟨2, by omega⟩ = 3 := rfl
    have g6 : strictGap ⟨6, by omega⟩ = -1 := rfl
    rw [c6, c7, c0, c1, c2, g6]
    push_cast
    have hgap : (8 * ((k : ℝ) + 1) ^ 2 + (15 + 2 * 1) * ((k : ℝ) + 1) + 2 +
        (8 * (k : ℝ) ^ 2 + (15 + 2 * 7) * (k : ℝ) + 18)) -
        2 * (8 * ((k : ℝ) + 1) ^ 2 + (15 + 2 * 0) * ((k : ℝ) + 1) + 0) = -1 := by ring
    refine ⟨hgap, ?_⟩
    rw [max_eq_right (by linarith)]; ring
  · -- r = 7
    rw [show 8 * k + 7 + 3 = 8 * (k + 1) + 2 by omega,
        show 8 * k + 7 + 1 = 8 * (k + 1) + 0 by omega,
        show 8 * k + 7 + 2 = 8 * (k + 1) + 1 by omega,
        show 8 * k + 7 + 4 = 8 * (k + 1) + 3 by omega,
        strictSeq_block k 7 (by omega), strictSeq_block (k + 1) 0 (by omega),
        strictSeq_block (k + 1) 1 (by omega), strictSeq_block (k + 1) 2 (by omega),
        strictSeq_block (k + 1) 3 (by omega)]
    have c7 : strictRem ⟨7, by omega⟩ = 18 := rfl
    have c0 : strictRem ⟨0, by omega⟩ = 0 := rfl
    have c1 : strictRem ⟨1, by omega⟩ = 2 := rfl
    have c2 : strictRem ⟨2, by omega⟩ = 3 := rfl
    have c3 : strictRem ⟨3, by omega⟩ = 7 := rfl
    have g7 : strictGap ⟨7, by omega⟩ = -1 := rfl
    rw [c7, c0, c1, c2, c3, g7]
    push_cast
    have hgap : (8 * ((k : ℝ) + 1) ^ 2 + (15 + 2 * 2) * ((k : ℝ) + 1) + 3 +
        (8 * ((k : ℝ) + 1) ^ 2 + (15 + 2 * 0) * ((k : ℝ) + 1) + 0)) -
        2 * (8 * ((k : ℝ) + 1) ^ 2 + (15 + 2 * 1) * ((k : ℝ) + 1) + 2) = -1 := by ring
    refine ⟨hgap, ?_⟩
    rw [max_eq_right (by linarith)]; ring

theorem strictSeq_init :
    strictSeq 0 = 0 ∧ strictSeq 1 = 2 ∧ strictSeq 2 = 3 ∧ strictSeq 3 = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [strictRem] using strictSeq_block 0 0 (by omega)
  · simpa [strictRem] using strictSeq_block 0 1 (by omega)
  · simpa [strictRem] using strictSeq_block 0 2 (by omega)
  · simpa [strictRem] using strictSeq_block 0 3 (by omega)

theorem eq_strictSeq_of_rec {d : ℕ → ℝ}
    (h0 : d 0 = 0) (h1 : d 1 = 2) (h2 : d 2 = 3) (h3 : d 3 = 7)
    (hrec : ∀ n, d (n + 4) + d n = max (d (n + 3) + d (n + 1)) (2 * d (n + 2))) :
    d = strictSeq := by
  obtain ⟨_, _, huniq⟩ := solution_exists_unique 0 2 3 7
  have hd : d = _ := huniq d ⟨h0, h1, h2, h3, hrec⟩
  have hs : strictSeq = _ := huniq strictSeq
    ⟨strictSeq_init.1, strictSeq_init.2.1, strictSeq_init.2.2.1, strictSeq_init.2.2.2,
      fun n => (strictSeq_branch_gap n).2⟩
  exact hd.trans hs.symm

private theorem strictGap_pos_iff (r : Fin 8) :
    0 < strictGap r ↔ (r.1 = 0 ∨ r.1 = 2 ∨ r.1 = 3 ∨ r.1 = 5) := by
  fin_cases r <;> (dsimp [strictGap]; norm_num)

private theorem strictGap_ne_zero (r : Fin 8) :
    strictGap r ≠ 0 := by
  fin_cases r <;> (dsimp [strictGap]; norm_num)

/-- Strict tie-free periodic pattern of minimal period `8` along `strictSeq`. -/
theorem strictSeq_pattern_period_eight :
    (∀ n : ℕ, 2 * strictSeq (n + 2) ≠ strictSeq (n + 3) + strictSeq (n + 1)) ∧
    (∀ n : ℕ, 2 * strictSeq (n + 2) < strictSeq (n + 3) + strictSeq (n + 1) ↔
      (n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5)) ∧
    (∀ n : ℕ,
      (2 * strictSeq (n + 8 + 2) < strictSeq (n + 8 + 3) + strictSeq (n + 8 + 1)) ↔
      (2 * strictSeq (n + 2) < strictSeq (n + 3) + strictSeq (n + 1))) ∧
    (∀ p : ℕ, 0 < p → p < 8 →
      ¬ ∀ n : ℕ,
        (2 * strictSeq (n + p + 2) < strictSeq (n + p + 3) + strictSeq (n + p + 1)) ↔
        (2 * strictSeq (n + 2) < strictSeq (n + 3) + strictSeq (n + 1))) := by
  have hlt_iff : ∀ n : ℕ, 2 * strictSeq (n + 2) < strictSeq (n + 3) + strictSeq (n + 1) ↔
      (n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5) := by
    intro n
    have hg := (strictSeq_branch_gap n).1
    have hsub : 2 * strictSeq (n + 2) < strictSeq (n + 3) + strictSeq (n + 1) ↔
        0 < strictGap ⟨n % 8, Nat.mod_lt n (by omega)⟩ := by
      constructor <;> intro h <;> linarith
    rw [hsub]
    exact strictGap_pos_iff ⟨n % 8, Nat.mod_lt n (by omega)⟩
  refine ⟨?_, hlt_iff, ?_, ?_⟩
  · intro n heq
    have hg := (strictSeq_branch_gap n).1
    have hz : strictGap ⟨n % 8, Nat.mod_lt n (by omega)⟩ = 0 := by linarith
    exact strictGap_ne_zero ⟨n % 8, Nat.mod_lt n (by omega)⟩ hz
  · intro n
    rw [hlt_iff (n + 8), hlt_iff n, Nat.add_mod_right]
  · intro p hp hp8 hper
    interval_cases p
    · have h0 := (hper 0).mpr (by rw [hlt_iff 0]; norm_num)
      rw [hlt_iff 1] at h0; norm_num at h0
    · have h0 := (hper 0).mpr (by rw [hlt_iff 0]; norm_num)
      -- Wait: at n = 2, 2 is +, 2 + 2 = 4 is -!
      have h2 := (hper 2).mpr (by rw [hlt_iff 2]; norm_num)
      rw [hlt_iff 4] at h2; norm_num at h2
    · have h3 := (hper 3).mpr (by rw [hlt_iff 3]; norm_num)
      rw [hlt_iff 6] at h3; norm_num at h3
    · have h0 := (hper 0).mpr (by rw [hlt_iff 0]; norm_num)
      rw [hlt_iff 4] at h0; norm_num at h0
    · have h2 := (hper 2).mpr (by rw [hlt_iff 2]; norm_num)
      rw [hlt_iff 7] at h2; norm_num at h2
    · have h0 := (hper 0).mpr (by rw [hlt_iff 0]; norm_num)
      rw [hlt_iff 6] at h0; norm_num at h0
    · have h0 := (hper 0).mpr (by rw [hlt_iff 0]; norm_num)
      rw [hlt_iff 7] at h0; norm_num at h0

/-- Eight-step companion matrix evolution `v_{8(k+1)} = Π *ᵥ v_{8k}` along `strictSeq`. -/
theorem strictSeq_eight_step_companion (k : ℕ) :
    let v : ℕ → Fin 4 → ℝ := fun m => ![strictSeq m, strictSeq (m + 1), strictSeq (m + 2), strictSeq (m + 3)]
    v (8 * (k + 1)) = Pi8 *ᵥ v (8 * k) := by
  intro v
  have b0 : strictSeq (8 * k) = 8 * (k : ℝ) ^ 2 + 15 * (k : ℝ) := by
    have := strictSeq_block k 0 (by omega)
    have c0 : strictRem ⟨0, by omega⟩ = 0 := rfl
    rw [add_zero, c0] at this; push_cast at this; linarith
  have b1 : strictSeq (8 * k + 1) = 8 * (k : ℝ) ^ 2 + 17 * (k : ℝ) + 2 := by
    have := strictSeq_block k 1 (by omega)
    have c1 : strictRem ⟨1, by omega⟩ = 2 := rfl
    rw [c1] at this; push_cast at this; linarith
  have b2 : strictSeq (8 * k + 2) = 8 * (k : ℝ) ^ 2 + 19 * (k : ℝ) + 3 := by
    have := strictSeq_block k 2 (by omega)
    have c2 : strictRem ⟨2, by omega⟩ = 3 := rfl
    rw [c2] at this; push_cast at this; linarith
  have b3 : strictSeq (8 * k + 3) = 8 * (k : ℝ) ^ 2 + 21 * (k : ℝ) + 7 := by
    have := strictSeq_block k 3 (by omega)
    have c3 : strictRem ⟨3, by omega⟩ = 7 := rfl
    rw [c3] at this; push_cast at this; linarith
  have n0 : strictSeq (8 * (k + 1)) = 8 * ((k : ℝ) + 1) ^ 2 + 15 * ((k : ℝ) + 1) := by
    have := strictSeq_block (k + 1) 0 (by omega)
    have c0 : strictRem ⟨0, by omega⟩ = 0 := rfl
    rw [add_zero, c0] at this; push_cast at this; linarith
  have n1 : strictSeq (8 * (k + 1) + 1) = 8 * ((k : ℝ) + 1) ^ 2 + 17 * ((k : ℝ) + 1) + 2 := by
    have := strictSeq_block (k + 1) 1 (by omega)
    have c1 : strictRem ⟨1, by omega⟩ = 2 := rfl
    rw [c1] at this; push_cast at this; linarith
  have n2 : strictSeq (8 * (k + 1) + 2) = 8 * ((k : ℝ) + 1) ^ 2 + 19 * ((k : ℝ) + 1) + 3 := by
    have := strictSeq_block (k + 1) 2 (by omega)
    have c2 : strictRem ⟨2, by omega⟩ = 3 := rfl
    rw [c2] at this; push_cast at this; linarith
  have n3 : strictSeq (8 * (k + 1) + 3) = 8 * ((k : ℝ) + 1) ^ 2 + 21 * ((k : ℝ) + 1) + 7 := by
    have := strictSeq_block (k + 1) 3 (by omega)
    have c3 : strictRem ⟨3, by omega⟩ = 7 := rfl
    rw [c3] at this; push_cast at this; linarith
  ext i
  fin_cases i <;>
    simp [v, Pi8_explicit, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      b0, b1, b2, b3, n0, n1, n2, n3] <;> ring

/-- Explicit two-sided quadratic bounds `(n : ℝ)^2 / 8 ≤ strictSeq n ≤ (n : ℝ)^2 / 8 + 2 * n + 4`. -/
theorem strictSeq_quadratic_bounds (n : ℕ) :
    (n : ℝ) ^ 2 / 8 ≤ strictSeq n ∧
    strictSeq n ≤ (n : ℝ) ^ 2 / 8 + 2 * (n : ℝ) + 4 := by
  let k := n / 8
  let r := n % 8
  have hr : r < 8 := Nat.mod_lt n (by omega)
  have hn : n = 8 * k + r := (Nat.div_add_mod n 8).symm
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [hn, strictSeq_block k r hr]
  push_cast
  interval_cases r
  · have c0 : strictRem ⟨0, by omega⟩ = 0 := rfl; rw [c0]; push_cast; constructor <;> nlinarith
  · have c1 : strictRem ⟨1, by omega⟩ = 2 := rfl; rw [c1]; push_cast; constructor <;> nlinarith
  · have c2 : strictRem ⟨2, by omega⟩ = 3 := rfl; rw [c2]; push_cast; constructor <;> nlinarith
  · have c3 : strictRem ⟨3, by omega⟩ = 7 := rfl; rw [c3]; push_cast; constructor <;> nlinarith
  · have c4 : strictRem ⟨4, by omega⟩ = 9 := rfl; rw [c4]; push_cast; constructor <;> nlinarith
  · have c5 : strictRem ⟨5, by omega⟩ = 12 := rfl; rw [c5]; push_cast; constructor <;> nlinarith
  · have c6 : strictRem ⟨6, by omega⟩ = 16 := rfl; rw [c6]; push_cast; constructor <;> nlinarith
  · have c7 : strictRem ⟨7, by omega⟩ = 18 := rfl; rw [c7]; push_cast; constructor <;> nlinarith

theorem strictSeq_div_sq_tendsto :
    Tendsto (fun n : ℕ => strictSeq n / ((n : ℝ) ^ 2)) atTop (𝓝 (1 / 8 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR
  obtain ⟨hlo, hhi⟩ := strictSeq_quadratic_bounds n
  have h1 : (1 / 8 : ℝ) ≤ strictSeq n / ((n : ℝ) ^ 2) := by
    rw [le_div_iff₀ hn2]; linarith
  have h2 : strictSeq n / ((n : ℝ) ^ 2) - 1 / 8 ≤ 6 / (n : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hn2]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hrhs : (6 / (n : ℝ) + 1 / 8) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / 8 + 6 * (n : ℝ) := by
      field_simp [hnR.ne']; ring
    rw [hrhs]; linarith
  have hN_gt : 8 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have h6_lt : 6 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hnR]
    have : 8 < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN_gt
      linarith
    linarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  exact lt_of_le_of_lt h2 h6_lt

theorem strictSeq_tendsto_atTop : Tendsto strictSeq atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (8 * max B 0))
  refine ⟨N, fun n hn => ?_⟩
  have hn_gt : max 1 (8 * max B 0) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_gt.le
  have hB : 8 * max B 0 ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_gt.le
  have hlo := (strictSeq_quadratic_bounds n).1
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hBM : B ≤ max B 0 := le_max_left B 0
  linarith

/-! ## Canonical Fordy–Hone Cluster Seed `(0, 0, 0, 1)` -/

def clusterRem : Fin 8 → ℝ := ![0, 0, 0, 1, 1, 2, 3, 3]

def clusterSeq (n : ℕ) : ℝ :=
  let k : ℝ := ((n / 8 : ℕ) : ℝ)
  let r : ℕ := n % 8
  4 * k ^ 2 + ((r : ℝ) + 1) * k + clusterRem ⟨r, Nat.mod_lt n (by omega)⟩

theorem clusterSeq_block (k r : ℕ) (hr : r < 8) :
    clusterSeq (8 * k + r) =
      4 * (k : ℝ) ^ 2 + ((r : ℝ) + 1) * (k : ℝ) + clusterRem ⟨r, hr⟩ := by
  unfold clusterSeq
  have hdiv : (8 * k + r) / 8 = k := by omega
  have hmod : (8 * k + r) % 8 = r := by omega
  simp [hdiv, hmod]

theorem clusterSeq_solves (n : ℕ) :
    clusterSeq (n + 4) + clusterSeq n =
      max (clusterSeq (n + 3) + clusterSeq (n + 1)) (2 * clusterSeq (n + 2)) := by
  let k := n / 8
  let r := n % 8
  have hr : r < 8 := Nat.mod_lt n (by omega)
  have hn : n = 8 * k + r := (Nat.div_add_mod n 8).symm
  rw [hn]
  interval_cases r
  · rw [show 8 * k + 0 + 4 = 8 * k + 4 by omega, show 8 * k + 0 + 3 = 8 * k + 3 by omega,
        show 8 * k + 0 + 1 = 8 * k + 1 by omega, show 8 * k + 0 + 2 = 8 * k + 2 by omega,
        clusterSeq_block k 0 (by omega), clusterSeq_block k 1 (by omega),
        clusterSeq_block k 2 (by omega), clusterSeq_block k 3 (by omega),
        clusterSeq_block k 4 (by omega)]
    have c0 : clusterRem ⟨0, by omega⟩ = 0 := rfl
    have c1 : clusterRem ⟨1, by omega⟩ = 0 := rfl
    have c2 : clusterRem ⟨2, by omega⟩ = 0 := rfl
    have c3 : clusterRem ⟨3, by omega⟩ = 1 := rfl
    have c4 : clusterRem ⟨4, by omega⟩ = 1 := rfl
    rw [c0, c1, c2, c3, c4]; push_cast
    have hd : (4 * (k : ℝ) ^ 2 + (3 + 1) * (k : ℝ) + 1 + (4 * (k : ℝ) ^ 2 + (1 + 1) * (k : ℝ) + 0)) -
        2 * (4 * (k : ℝ) ^ 2 + (2 + 1) * (k : ℝ) + 0) = 1 := by ring
    rw [max_eq_left (by linarith)]; ring
  · rw [show 8 * k + 1 + 4 = 8 * k + 5 by omega, show 8 * k + 1 + 3 = 8 * k + 4 by omega,
        show 8 * k + 1 + 1 = 8 * k + 2 by omega, show 8 * k + 1 + 2 = 8 * k + 3 by omega,
        clusterSeq_block k 1 (by omega), clusterSeq_block k 2 (by omega),
        clusterSeq_block k 3 (by omega), clusterSeq_block k 4 (by omega),
        clusterSeq_block k 5 (by omega)]
    have c1 : clusterRem ⟨1, by omega⟩ = 0 := rfl
    have c2 : clusterRem ⟨2, by omega⟩ = 0 := rfl
    have c3 : clusterRem ⟨3, by omega⟩ = 1 := rfl
    have c4 : clusterRem ⟨4, by omega⟩ = 1 := rfl
    have c5 : clusterRem ⟨5, by omega⟩ = 2 := rfl
    rw [c1, c2, c3, c4, c5]; push_cast
    have hd : (4 * (k : ℝ) ^ 2 + (4 + 1) * (k : ℝ) + 1 + (4 * (k : ℝ) ^ 2 + (2 + 1) * (k : ℝ) + 0)) -
        2 * (4 * (k : ℝ) ^ 2 + (3 + 1) * (k : ℝ) + 1) = -1 := by ring
    rw [max_eq_right (by linarith)]; ring
  · rw [show 8 * k + 2 + 4 = 8 * k + 6 by omega, show 8 * k + 2 + 3 = 8 * k + 5 by omega,
        show 8 * k + 2 + 1 = 8 * k + 3 by omega, show 8 * k + 2 + 2 = 8 * k + 4 by omega,
        clusterSeq_block k 2 (by omega), clusterSeq_block k 3 (by omega),
        clusterSeq_block k 4 (by omega), clusterSeq_block k 5 (by omega),
        clusterSeq_block k 6 (by omega)]
    have c2 : clusterRem ⟨2, by omega⟩ = 0 := rfl
    have c3 : clusterRem ⟨3, by omega⟩ = 1 := rfl
    have c4 : clusterRem ⟨4, by omega⟩ = 1 := rfl
    have c5 : clusterRem ⟨5, by omega⟩ = 2 := rfl
    have c6 : clusterRem ⟨6, by omega⟩ = 3 := rfl
    rw [c2, c3, c4, c5, c6]; push_cast
    have hd : (4 * (k : ℝ) ^ 2 + (5 + 1) * (k : ℝ) + 2 + (4 * (k : ℝ) ^ 2 + (3 + 1) * (k : ℝ) + 1)) -
        2 * (4 * (k : ℝ) ^ 2 + (4 + 1) * (k : ℝ) + 1) = 1 := by ring
    rw [max_eq_left (by linarith)]; ring
  · rw [show 8 * k + 3 + 4 = 8 * k + 7 by omega, show 8 * k + 3 + 3 = 8 * k + 6 by omega,
        show 8 * k + 3 + 1 = 8 * k + 4 by omega, show 8 * k + 3 + 2 = 8 * k + 5 by omega,
        clusterSeq_block k 3 (by omega), clusterSeq_block k 4 (by omega),
        clusterSeq_block k 5 (by omega), clusterSeq_block k 6 (by omega),
        clusterSeq_block k 7 (by omega)]
    have c3 : clusterRem ⟨3, by omega⟩ = 1 := rfl
    have c4 : clusterRem ⟨4, by omega⟩ = 1 := rfl
    have c5 : clusterRem ⟨5, by omega⟩ = 2 := rfl
    have c6 : clusterRem ⟨6, by omega⟩ = 3 := rfl
    have c7 : clusterRem ⟨7, by omega⟩ = 3 := rfl
    rw [c3, c4, c5, c6, c7]; push_cast
    have hd : (4 * (k : ℝ) ^ 2 + (6 + 1) * (k : ℝ) + 3 + (4 * (k : ℝ) ^ 2 + (4 + 1) * (k : ℝ) + 1)) -
        2 * (4 * (k : ℝ) ^ 2 + (5 + 1) * (k : ℝ) + 2) = 0 := by ring
    rw [max_eq_left (by linarith)]; ring
  · rw [show 8 * k + 4 + 4 = 8 * (k + 1) + 0 by omega, show 8 * k + 4 + 3 = 8 * k + 7 by omega,
        show 8 * k + 4 + 1 = 8 * k + 5 by omega, show 8 * k + 4 + 2 = 8 * k + 6 by omega,
        clusterSeq_block k 4 (by omega), clusterSeq_block k 5 (by omega),
        clusterSeq_block k 6 (by omega), clusterSeq_block k 7 (by omega),
        clusterSeq_block (k + 1) 0 (by omega)]
    have c4 : clusterRem ⟨4, by omega⟩ = 1 := rfl
    have c5 : clusterRem ⟨5, by omega⟩ = 2 := rfl
    have c6 : clusterRem ⟨6, by omega⟩ = 3 := rfl
    have c7 : clusterRem ⟨7, by omega⟩ = 3 := rfl
    have c0 : clusterRem ⟨0, by omega⟩ = 0 := rfl
    rw [c4, c5, c6, c7, c0]; push_cast
    have hd : (4 * (k : ℝ) ^ 2 + (7 + 1) * (k : ℝ) + 3 + (4 * (k : ℝ) ^ 2 + (5 + 1) * (k : ℝ) + 2)) -
        2 * (4 * (k : ℝ) ^ 2 + (6 + 1) * (k : ℝ) + 3) = -1 := by ring
    rw [max_eq_right (by linarith)]; ring
  · rw [show 8 * k + 5 + 4 = 8 * (k + 1) + 1 by omega, show 8 * k + 5 + 3 = 8 * (k + 1) + 0 by omega,
        show 8 * k + 5 + 1 = 8 * k + 6 by omega, show 8 * k + 5 + 2 = 8 * k + 7 by omega,
        clusterSeq_block k 5 (by omega), clusterSeq_block k 6 (by omega),
        clusterSeq_block k 7 (by omega), clusterSeq_block (k + 1) 0 (by omega),
        clusterSeq_block (k + 1) 1 (by omega)]
    have c5 : clusterRem ⟨5, by omega⟩ = 2 := rfl
    have c6 : clusterRem ⟨6, by omega⟩ = 3 := rfl
    have c7 : clusterRem ⟨7, by omega⟩ = 3 := rfl
    have c0 : clusterRem ⟨0, by omega⟩ = 0 := rfl
    have c1 : clusterRem ⟨1, by omega⟩ = 0 := rfl
    rw [c5, c6, c7, c0, c1]; push_cast
    have hd : (4 * ((k : ℝ) + 1) ^ 2 + (0 + 1) * ((k : ℝ) + 1) + 0 +
        (4 * (k : ℝ) ^ 2 + (6 + 1) * (k : ℝ) + 3)) -
        2 * (4 * (k : ℝ) ^ 2 + (7 + 1) * (k : ℝ) + 3) = 2 := by ring
    rw [max_eq_left (by linarith)]; ring
  · rw [show 8 * k + 6 + 4 = 8 * (k + 1) + 2 by omega, show 8 * k + 6 + 3 = 8 * (k + 1) + 1 by omega,
        show 8 * k + 6 + 1 = 8 * k + 7 by omega, show 8 * k + 6 + 2 = 8 * (k + 1) + 0 by omega,
        clusterSeq_block k 6 (by omega), clusterSeq_block k 7 (by omega),
        clusterSeq_block (k + 1) 0 (by omega), clusterSeq_block (k + 1) 1 (by omega),
        clusterSeq_block (k + 1) 2 (by omega)]
    have c6 : clusterRem ⟨6, by omega⟩ = 3 := rfl
    have c7 : clusterRem ⟨7, by omega⟩ = 3 := rfl
    have c0 : clusterRem ⟨0, by omega⟩ = 0 := rfl
    have c1 : clusterRem ⟨1, by omega⟩ = 0 := rfl
    have c2 : clusterRem ⟨2, by omega⟩ = 0 := rfl
    rw [c6, c7, c0, c1, c2]; push_cast
    have hd : (4 * ((k : ℝ) + 1) ^ 2 + (1 + 1) * ((k : ℝ) + 1) + 0 +
        (4 * (k : ℝ) ^ 2 + (7 + 1) * (k : ℝ) + 3)) -
        2 * (4 * ((k : ℝ) + 1) ^ 2 + (0 + 1) * ((k : ℝ) + 1) + 0) = -1 := by ring
    rw [max_eq_right (by linarith)]; ring
  · rw [show 8 * k + 7 + 4 = 8 * (k + 1) + 3 by omega, show 8 * k + 7 + 3 = 8 * (k + 1) + 2 by omega,
        show 8 * k + 7 + 1 = 8 * (k + 1) + 0 by omega, show 8 * k + 7 + 2 = 8 * (k + 1) + 1 by omega,
        clusterSeq_block k 7 (by omega), clusterSeq_block (k + 1) 0 (by omega),
        clusterSeq_block (k + 1) 1 (by omega), clusterSeq_block (k + 1) 2 (by omega),
        clusterSeq_block (k + 1) 3 (by omega)]
    have c7 : clusterRem ⟨7, by omega⟩ = 3 := rfl
    have c0 : clusterRem ⟨0, by omega⟩ = 0 := rfl
    have c1 : clusterRem ⟨1, by omega⟩ = 0 := rfl
    have c2 : clusterRem ⟨2, by omega⟩ = 0 := rfl
    have c3 : clusterRem ⟨3, by omega⟩ = 1 := rfl
    rw [c7, c0, c1, c2, c3]; push_cast
    have hd : (4 * ((k : ℝ) + 1) ^ 2 + (2 + 1) * ((k : ℝ) + 1) + 0 +
        (4 * ((k : ℝ) + 1) ^ 2 + (0 + 1) * ((k : ℝ) + 1) + 0)) -
        2 * (4 * ((k : ℝ) + 1) ^ 2 + (1 + 1) * ((k : ℝ) + 1) + 0) = 0 := by ring
    rw [max_eq_left (by linarith)]; ring

theorem clusterSeq_init :
    clusterSeq 0 = 0 ∧ clusterSeq 1 = 0 ∧ clusterSeq 2 = 0 ∧ clusterSeq 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [clusterRem] using clusterSeq_block 0 0 (by omega)
  · simpa [clusterRem] using clusterSeq_block 0 1 (by omega)
  · simpa [clusterRem] using clusterSeq_block 0 2 (by omega)
  · simpa [clusterRem] using clusterSeq_block 0 3 (by omega)

theorem eq_clusterSeq_of_rec {d : ℕ → ℝ}
    (h0 : d 0 = 0) (h1 : d 1 = 0) (h2 : d 2 = 0) (h3 : d 3 = 1)
    (hrec : ∀ n, d (n + 4) + d n = max (d (n + 3) + d (n + 1)) (2 * d (n + 2))) :
    d = clusterSeq := by
  obtain ⟨_, _, huniq⟩ := solution_exists_unique 0 0 0 1
  have hd : d = _ := huniq d ⟨h0, h1, h2, h3, hrec⟩
  have hc : clusterSeq = _ := huniq clusterSeq
    ⟨clusterSeq_init.1, clusterSeq_init.2.1, clusterSeq_init.2.2.1, clusterSeq_init.2.2.2,
      clusterSeq_solves⟩
  exact hd.trans hc.symm

theorem clusterSeq_eight_step_companion (k : ℕ) :
    let v : ℕ → Fin 4 → ℝ := fun m => ![clusterSeq m, clusterSeq (m + 1), clusterSeq (m + 2), clusterSeq (m + 3)]
    v (8 * (k + 1)) = Pi8 *ᵥ v (8 * k) := by
  intro v
  have b0 : clusterSeq (8 * k) = 4 * (k : ℝ) ^ 2 + (k : ℝ) := by
    have := clusterSeq_block k 0 (by omega)
    have c0 : clusterRem ⟨0, by omega⟩ = 0 := rfl
    rw [add_zero, c0] at this; push_cast at this; linarith
  have b1 : clusterSeq (8 * k + 1) = 4 * (k : ℝ) ^ 2 + 2 * (k : ℝ) := by
    have := clusterSeq_block k 1 (by omega)
    have c1 : clusterRem ⟨1, by omega⟩ = 0 := rfl
    rw [c1] at this; push_cast at this; linarith
  have b2 : clusterSeq (8 * k + 2) = 4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) := by
    have := clusterSeq_block k 2 (by omega)
    have c2 : clusterRem ⟨2, by omega⟩ = 0 := rfl
    rw [c2] at this; push_cast at this; linarith
  have b3 : clusterSeq (8 * k + 3) = 4 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 1 := by
    have := clusterSeq_block k 3 (by omega)
    have c3 : clusterRem ⟨3, by omega⟩ = 1 := rfl
    rw [c3] at this; push_cast at this; linarith
  have n0 : clusterSeq (8 * (k + 1)) = 4 * ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) := by
    have := clusterSeq_block (k + 1) 0 (by omega)
    have c0 : clusterRem ⟨0, by omega⟩ = 0 := rfl
    rw [add_zero, c0] at this; push_cast at this; linarith
  have n1 : clusterSeq (8 * (k + 1) + 1) = 4 * ((k : ℝ) + 1) ^ 2 + 2 * ((k : ℝ) + 1) := by
    have := clusterSeq_block (k + 1) 1 (by omega)
    have c1 : clusterRem ⟨1, by omega⟩ = 0 := rfl
    rw [c1] at this; push_cast at this; linarith
  have n2 : clusterSeq (8 * (k + 1) + 2) = 4 * ((k : ℝ) + 1) ^ 2 + 3 * ((k : ℝ) + 1) := by
    have := clusterSeq_block (k + 1) 2 (by omega)
    have c2 : clusterRem ⟨2, by omega⟩ = 0 := rfl
    rw [c2] at this; push_cast at this; linarith
  have n3 : clusterSeq (8 * (k + 1) + 3) = 4 * ((k : ℝ) + 1) ^ 2 + 4 * ((k : ℝ) + 1) + 1 := by
    have := clusterSeq_block (k + 1) 3 (by omega)
    have c3 : clusterRem ⟨3, by omega⟩ = 1 := rfl
    rw [c3] at this; push_cast at this; linarith
  ext i
  fin_cases i <;>
    simp [v, Pi8_explicit, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      b0, b1, b2, b3, n0, n1, n2, n3] <;> ring

theorem clusterSeq_quadratic_bounds (n : ℕ) :
    ((n : ℝ) ^ 2 - 4) / 16 ≤ clusterSeq n ∧
    clusterSeq n ≤ ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 4) / 16 := by
  let k := n / 8
  let r := n % 8
  have hr : r < 8 := Nat.mod_lt n (by omega)
  have hn : n = 8 * k + r := (Nat.div_add_mod n 8).symm
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [hn, clusterSeq_block k r hr]
  push_cast
  interval_cases r
  · have c0 : clusterRem ⟨0, by omega⟩ = 0 := rfl; rw [c0]; push_cast; constructor <;> nlinarith
  · have c1 : clusterRem ⟨1, by omega⟩ = 0 := rfl; rw [c1]; push_cast; constructor <;> nlinarith
  · have c2 : clusterRem ⟨2, by omega⟩ = 0 := rfl; rw [c2]; push_cast; constructor <;> nlinarith
  · have c3 : clusterRem ⟨3, by omega⟩ = 1 := rfl; rw [c3]; push_cast; constructor <;> nlinarith
  · have c4 : clusterRem ⟨4, by omega⟩ = 1 := rfl; rw [c4]; push_cast; constructor <;> nlinarith
  · have c5 : clusterRem ⟨5, by omega⟩ = 2 := rfl; rw [c5]; push_cast; constructor <;> nlinarith
  · have c6 : clusterRem ⟨6, by omega⟩ = 3 := rfl; rw [c6]; push_cast; constructor <;> nlinarith
  · have c7 : clusterRem ⟨7, by omega⟩ = 3 := rfl; rw [c7]; push_cast; constructor <;> nlinarith

theorem clusterSeq_div_sq_tendsto :
    Tendsto (fun n : ℕ => clusterSeq n / ((n : ℝ) ^ 2)) atTop (𝓝 (1 / 16 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnR_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnR : (0 : ℝ) < (n : ℝ) := by linarith
  have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR
  obtain ⟨hlo, hhi⟩ := clusterSeq_quadratic_bounds n
  have hdiff_lo : -(1 / (n : ℝ)) ≤ clusterSeq n / ((n : ℝ) ^ 2) - 1 / 16 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hnsq]
    have hrhs : (-(1 / (n : ℝ)) + 1 / 16) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / 16 - (n : ℝ) := by
      field_simp [hnR.ne']; ring
    rw [hrhs]; linarith
  have hdiff_hi : clusterSeq n / ((n : ℝ) ^ 2) - 1 / 16 ≤ 1 / (n : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hnsq]
    have hrhs : (1 / (n : ℝ) + 1 / 16) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / 16 + (n : ℝ) := by
      field_simp [hnR.ne']; ring
    rw [hrhs]; linarith
  have h1n_lt : 1 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hnR]
    have hN_gt : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, lt_of_le_of_lt hdiff_hi h1n_lt⟩

theorem clusterSeq_tendsto_atTop : Tendsto clusterSeq atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (16 * max B 0 + 4))
  refine ⟨N, fun n hn => ?_⟩
  have hn_gt : max 4 (16 * max B 0 + 4) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hn1 : (4 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_gt.le
  have hB : 16 * max B 0 + 4 ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_gt.le
  have hlo := (clusterSeq_quadratic_bounds n).1
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hBM : B ≤ max B 0 := le_max_left B 0
  linarith

end TropicalSomos4
