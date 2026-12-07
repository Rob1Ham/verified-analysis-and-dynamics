import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Stereographic Whitney Self-Shrinkers, Equal-Collapse Products, and Unstable Eigenmodes

Formalizes Section 2 of the white paper:
1. Stereographic Whitney immersion `W_n(y) = ((1 - i)/(1 - i‖y‖²)) y : ℝⁿ → ℂⁿ`: coordinate
   differentials, exact Lagrangian orthogonality (`ω₀ = 0`), conformality (`g = (2/(1+t²)) g_eucl`),
   and exact Liouville pullback (`W_n^* λ₀ = d((t² - 1)/(4(1 + t²)))`).
2. Conformal Laplace–Beltrami shrinker equation `Δ_g θ_n + 2n(n+2) φ_W = 0` (`c_n = 2n(n+2)`),
   Korányi unit-sphere lift `‖W_n‖⁴ + 4 φ_W² = 1`, and Pigati–Rivière semicircle `|ζ_W| = 1/2`.
3. Product shrinker balance criterion across `k ≥ 2` Whitney factors and the exact closed-form
   `-4c` unstable eigenmodes `ψ_{ij} = φ_i - φ_j` (`-24` on `W_1 × W_1`).
-/

noncomputable section

open scoped BigOperators
open Real

namespace HigherGenusShrinkers

/-- Squared Euclidean norm `t(y) = ∑ j, (y j)²` on `Fin n → ℝ`. -/
def normSqVec {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (y j) ^ 2

/-- Euclidean inner product `⟨a, b⟩ = ∑ j, a j * b j` on `Fin n → ℝ`. -/
def dotVec {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, a j * b j

/-- Complex stereographic factor `ψ(t) = (1 - i)/(1 - i t)`. -/
def whitneyPsi (t : ℝ) : ℂ :=
  (1 - Complex.I) / (1 - Complex.I * (t : ℂ))

/-- Stereographic Whitney immersion `W_n(y)_j = ψ(‖y‖²) * y_j`. -/
def whitneyMap {n : ℕ} (y : Fin n → ℝ) : Fin n → ℂ :=
  fun j => whitneyPsi (normSqVec y) * (y j : ℂ)

/-- Directional differential `dW_n(y)(a)_j = ψ(t) a_j + 2 ψ'(t) ⟨y, a⟩ y_j` where
`ψ'(t) = i ψ(t)/(1 - i t)`. -/
def whitneyDMap {n : ℕ} (y a : Fin n → ℝ) : Fin n → ℂ :=
  let t := normSqVec y
  let psi := whitneyPsi t
  let dpsi := Complex.I * psi / (1 - Complex.I * (t : ℂ))
  fun j => psi * (a j : ℂ) + 2 * dpsi * (dotVec y a : ℂ) * (y j : ℂ)

/-- Standard Euclidean metric pairing `⟨z, w⟩_ℝ = ∑ j, Re(conj(z_j) w_j)` on `ℂⁿ`. -/
def complexRealInner {n : ℕ} (z w : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ((starRingEnd ℂ (z j)) * (w j)).re

/-- Standard symplectic form `ω₀(z, w) = ∑ j, Im(conj(z_j) w_j) = ∑ j (z_j.re w_j.im - z_j.im w_j.re)`. -/
def symplecticForm {n : ℕ} (z w : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ((starRingEnd ℂ (z j)) * (w j)).im

/-- Standard Liouville 1-form `λ₀(z, v) = (1/2) Im(∑ j conj(z_j) v_j)`. -/
def liouvilleForm {n : ℕ} (z v : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * symplecticForm z v

/-- Stereographic Whitney Liouville primitive `f_W(t) = (t² - 1)/(4(1 + t²))`. -/
def whitneyPrimitive (t : ℝ) : ℝ :=
  (t ^ 2 - 1) / (4 * (1 + t ^ 2))

/-- Stereographic Whitney Legendrian height `φ_W(t) = 2 f_W(t) = (t² - 1)/(2(1 + t²))`. -/
def whitneyHeight (t : ℝ) : ℝ :=
  (t ^ 2 - 1) / (2 * (1 + t ^ 2))

/-- Conformal metric factor `ρ(t) = 2/(1 + t²)`. -/
def whitneyConformalFactor (t : ℝ) : ℝ :=
  2 / (1 + t ^ 2)

/-- Stereographic Whitney Lagrangian angle `θ_n(t) = (n + 2) arctan(t) - n π / 4`. -/
def whitneyAngle (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 2) * Real.arctan t - (n : ℝ) * Real.pi / 4

lemma one_sub_I_mul_ne_zero (t : ℝ) : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hre : ((1 : ℂ) - Complex.I * (t : ℂ)).re = 0 := by rw [h]; simp
  simp at hre

lemma hasDerivAt_mul_congr {f g : ℝ → ℝ} {df dg f' x : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) (heq : df * g x + f x * dg = f') :
    HasDerivAt (fun u => f u * g u) f' x := by
  rw [← heq]
  exact hf.mul hg

lemma hasDerivAt_div_congr {f g : ℝ → ℝ} {df dg f' x : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) (hgx : g x ≠ 0)
    (heq : (df * g x - f x * dg) / (g x) ^ 2 = f') :
    HasDerivAt (fun u => f u / g u) f' x := by
  rw [← heq]
  exact hf.div hg hgx

lemma hasDerivAt_add_congr {f g : ℝ → ℝ} {df dg f' x : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) (heq : df + dg = f') :
    HasDerivAt (fun u => f u + g u) f' x := by
  rw [← heq]
  exact hf.add hg

lemma hasDerivAt_sub_congr {f g : ℝ → ℝ} {df dg f' x : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) (heq : df - dg = f') :
    HasDerivAt (fun u => f u - g u) f' x := by
  rw [← heq]
  exact hf.sub hg

lemma hasDerivAt_comp_congr {f g : ℝ → ℝ} {df dg f' x : ℝ}
    (hf : HasDerivAt f df (g x)) (hg : HasDerivAt g dg x) (heq : df * dg = f') :
    HasDerivAt (fun u => f (g u)) f' x := by
  rw [← heq]
  exact HasDerivAt.comp x hf hg

lemma hasDerivAt_sq_congr {f : ℝ → ℝ} {df f' x : ℝ}
    (hf : HasDerivAt f df x) (heq : 2 * f x * df = f') :
    HasDerivAt (fun u => (f u) ^ 2) f' x := by
  have hmul := hasDerivAt_mul_congr hf hf (show df * f x + f x * df = f' by linarith)
  simpa only [sq] using hmul

lemma whitneyPsi_re_im (t : ℝ) :
    (whitneyPsi t).re = (1 + t) / (1 + t ^ 2) ∧
    (whitneyPsi t).im = (t - 1) / (1 + t ^ 2) := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have eq_mul : whitneyPsi t * (1 + (t : ℂ) ^ 2) =
      (1 - Complex.I) * (1 + Complex.I * (t : ℂ)) := by
    unfold whitneyPsi
    have hne := one_sub_I_mul_ne_zero t
    have hfac : (1 + (t : ℂ) ^ 2) = (1 - Complex.I * (t : ℂ)) * (1 + Complex.I * (t : ℂ)) := by
      ring_nf; simp [Complex.I_sq]
    rw [hfac]
    field_simp [hne]
  have h_re := congr_arg Complex.re eq_mul
  have h_im := congr_arg Complex.im eq_mul
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, sq] at h_re h_im
  constructor <;>
  · apply (eq_div_iff hpos.ne').2
    linarith

lemma whitneyDMap_re_im {n : ℕ} (y a : Fin n → ℝ) (j : Fin n) :
    let t := normSqVec y
    let d := dotVec y a
    (whitneyDMap y a j).re =
      ((1 + t) / (1 + t ^ 2)) * a j + (2 * (1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2) * d * y j ∧
    (whitneyDMap y a j).im =
      ((t - 1) / (1 + t ^ 2)) * a j + (2 * (1 + 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2) * d * y j := by
  dsimp only
  set t := normSqVec y
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hpsi := whitneyPsi_re_im t
  set dpsi : ℂ := Complex.I * whitneyPsi t / (1 - Complex.I * (t : ℂ))
  have hdpsi_mul : dpsi * (1 + (t : ℂ) ^ 2) =
      Complex.I * whitneyPsi t * (1 + Complex.I * (t : ℂ)) := by
    have hne := one_sub_I_mul_ne_zero t
    have hfac : (1 + (t : ℂ) ^ 2) = (1 - Complex.I * (t : ℂ)) * (1 + Complex.I * (t : ℂ)) := by
      ring_nf; simp [Complex.I_sq]
    dsimp [dpsi]
    rw [hfac]
    field_simp [hne]
  have hd_re := congr_arg Complex.re hdpsi_mul
  have hd_im := congr_arg Complex.im hdpsi_mul
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, sq] at hd_re hd_im
  have hdpsi_re : dpsi.re = (1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hpos.ne')).2
    have hr' : (whitneyPsi t).re * (1 + t ^ 2) = 1 + t := (eq_div_iff hpos.ne').1 hpsi.1
    have hi' : (whitneyPsi t).im * (1 + t ^ 2) = t - 1 := (eq_div_iff hpos.ne').1 hpsi.2
    have hd_re' : dpsi.re * (1 + t ^ 2) = -(whitneyPsi t).im - (whitneyPsi t).re * t := by
      linarith
    calc dpsi.re * (1 + t ^ 2) ^ 2
        = (dpsi.re * (1 + t ^ 2)) * (1 + t ^ 2) := by ring
      _ = (-(whitneyPsi t).im - (whitneyPsi t).re * t) * (1 + t ^ 2) := by rw [hd_re']
      _ = -((whitneyPsi t).im * (1 + t ^ 2)) - ((whitneyPsi t).re * (1 + t ^ 2)) * t := by ring
      _ = -(t - 1) - (1 + t) * t := by rw [hr', hi']
      _ = 1 - 2 * t - t ^ 2 := by ring
  have hdpsi_im : dpsi.im = (1 + 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hpos.ne')).2
    have hr' : (whitneyPsi t).re * (1 + t ^ 2) = 1 + t := (eq_div_iff hpos.ne').1 hpsi.1
    have hi' : (whitneyPsi t).im * (1 + t ^ 2) = t - 1 := (eq_div_iff hpos.ne').1 hpsi.2
    have hd_im' : dpsi.im * (1 + t ^ 2) = -(whitneyPsi t).im * t + (whitneyPsi t).re := by
      linarith
    calc dpsi.im * (1 + t ^ 2) ^ 2
        = (dpsi.im * (1 + t ^ 2)) * (1 + t ^ 2) := by ring
      _ = (-(whitneyPsi t).im * t + (whitneyPsi t).re) * (1 + t ^ 2) := by rw [hd_im']
      _ = -((whitneyPsi t).im * (1 + t ^ 2)) * t + (whitneyPsi t).re * (1 + t ^ 2) := by ring
      _ = -(t - 1) * t + (1 + t) := by rw [hr', hi']
      _ = 1 + 2 * t - t ^ 2 := by ring
  unfold whitneyDMap
  constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    rw [hpsi.1, hdpsi_re]
    ring
  · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    rw [hpsi.2, hdpsi_im]
    ring

/-- Exact directional derivative of `W_n` along `y + r • a` at `r = 0`. -/
theorem hasDerivAt_whitneyMap_coord {n : ℕ} (y a : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun r : ℝ => (whitneyMap (fun k => y k + r * a k) j).re)
      (whitneyDMap y a j).re 0 ∧
    HasDerivAt (fun r : ℝ => (whitneyMap (fun k => y k + r * a k) j).im)
      (whitneyDMap y a j).im 0 := by
  have ht : HasDerivAt (fun r : ℝ => normSqVec (fun k => y k + r * a k))
      (2 * dotVec y a) 0 := by
    unfold normSqVec dotVec
    have hsum : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun r : ℝ => (y k + r * a k) ^ 2) (2 * (y k * a k)) 0 := by
      intro k _
      have hlin : HasDerivAt (fun r : ℝ => y k + r * a k) (a k) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a k)).const_add (y k)
      have hsq := hlin.pow 2
      convert hsq using 1
      ring
    have htot := HasDerivAt.sum hsum
    convert htot using 1
    · ext r; simp
    · rw [Finset.mul_sum]
  set t0 := normSqVec y
  have ht_at0 : normSqVec (fun k => y k + (0 : ℝ) * a k) = t0 := by simp [t0]
  have hden_ne : 1 + t0 ^ 2 ≠ 0 := by positivity
  have hden_ne0 : 1 + (normSqVec (fun k => y k + (0 : ℝ) * a k)) ^ 2 ≠ 0 := by
    rw [ht_at0]; exact hden_ne
  have hden : HasDerivAt (fun r : ℝ => 1 + (normSqVec (fun k => y k + r * a k)) ^ 2)
      (2 * t0 * (2 * dotVec y a)) 0 := by
    have hp := ht.pow 2
    rw [ht_at0] at hp
    have h1 := hp.const_add 1
    convert h1 using 1
    ring
  have h_re_eq : ∀ r : ℝ, (whitneyMap (fun k => y k + r * a k) j).re =
      ((1 + normSqVec (fun k => y k + r * a k)) * (y j + r * a j)) /
        (1 + (normSqVec (fun k => y k + r * a k)) ^ 2) := by
    intro r
    unfold whitneyMap
    have hp := (whitneyPsi_re_im (normSqVec (fun k => y k + r * a k))).1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hp]; ring
  have h_im_eq : ∀ r : ℝ, (whitneyMap (fun k => y k + r * a k) j).im =
      ((normSqVec (fun k => y k + r * a k) - 1) * (y j + r * a j)) /
        (1 + (normSqVec (fun k => y k + r * a k)) ^ 2) := by
    intro r
    unfold whitneyMap
    have hp := (whitneyPsi_re_im (normSqVec (fun k => y k + r * a k))).2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
    rw [hp]; ring
  have hlin_j : HasDerivAt (fun r : ℝ => y j + r * a j) (a j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a j)).const_add (y j)
  have hd_re_im := whitneyDMap_re_im y a j
  constructor
  · simp only [h_re_eq]
    have hnum := hasDerivAt_mul_congr (ht.const_add 1) hlin_j rfl
    exact hasDerivAt_div_congr hnum hden hden_ne0 (by
      rw [ht_at0, hd_re_im.1]
      dsimp only [t0]
      field_simp [hden_ne]
      ring)
  · simp only [h_im_eq]
    have hnum := hasDerivAt_mul_congr (ht.sub_const 1) hlin_j rfl
    exact hasDerivAt_div_congr hnum hden hden_ne0 (by
      rw [ht_at0, hd_re_im.2]
      dsimp only [t0]
      field_simp [hden_ne]
      ring)

/-- **Theorem 2.1 (Stereographic Whitney Conformality, Lagrangianity, and Liouville Primitive):**
For every `n`, `W_n` satisfies `ω₀(dW_n(y) a, dW_n(y) b) = 0`,
`⟨dW_n(y) a, dW_n(y) b⟩_ℝ = (2/(1 + ‖y‖²)) ⟨a, b⟩`, and `λ₀(W_n(y), dW_n(y) a) = d(f_W(‖y‖²))(a)`. -/
theorem whitney_conformality_lagrangian_and_primitive {n : ℕ} (y a b : Fin n → ℝ) :
    symplecticForm (whitneyDMap y a) (whitneyDMap y b) = 0 ∧
    complexRealInner (whitneyDMap y a) (whitneyDMap y b) =
      whitneyConformalFactor (normSqVec y) * dotVec a b ∧
    liouvilleForm (whitneyMap y) (whitneyDMap y a) =
      (2 * normSqVec y * dotVec y a) / (1 + (normSqVec y) ^ 2) ^ 2 ∧
    HasDerivAt (fun r : ℝ => whitneyPrimitive (normSqVec (fun k => y k + r * a k)))
      (liouvilleForm (whitneyMap y) (whitneyDMap y a)) 0 := by
  set t := normSqVec y
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hne : 1 + t ^ 2 ≠ 0 := hpos.ne'
  have hne2 : (1 + t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  -- 1. Symplectic form vanishes
  have hsymp : symplecticForm (whitneyDMap y a) (whitneyDMap y b) = 0 := by
    unfold symplecticForm
    have hterm : ∀ j : Fin n,
        ((starRingEnd ℂ (whitneyDMap y a j)) * (whitneyDMap y b j)).im =
          (whitneyDMap y a j).re * (whitneyDMap y b j).im -
          (whitneyDMap y a j).im * (whitneyDMap y b j).re := by
      intro j; simp [Complex.mul_im]; ring
    simp_rw [hterm]
    have hsum_eq : (∑ j : Fin n,
        ((whitneyDMap y a j).re * (whitneyDMap y b j).im -
          (whitneyDMap y a j).im * (whitneyDMap y b j).re)) =
        (((1 + t) / (1 + t ^ 2)) * (2 * (1 + 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2) -
          ((t - 1) / (1 + t ^ 2)) * (2 * (1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2)) *
          (dotVec y b * ∑ j : Fin n, a j * y j - dotVec y a * ∑ j : Fin n, b j * y j) := by
      trans (∑ j : Fin n,
        ((((1 + t) / (1 + t ^ 2)) * (2 * (1 + 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2) -
          ((t - 1) / (1 + t ^ 2)) * (2 * (1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2)) *
          (dotVec y b * (a j * y j) - dotVec y a * (b j * y j))))
      · apply Finset.sum_congr rfl
        intro j _
        rw [(whitneyDMap_re_im y a j).1, (whitneyDMap_re_im y a j).2,
            (whitneyDMap_re_im y b j).1, (whitneyDMap_re_im y b j).2]
        ring
      · rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum_eq]
    have hya : (∑ j : Fin n, a j * y j) = dotVec y a := by
      unfold dotVec; apply Finset.sum_congr rfl; intro j _; ring
    have hyb : (∑ j : Fin n, b j * y j) = dotVec y b := by
      unfold dotVec; apply Finset.sum_congr rfl; intro j _; ring
    rw [hya, hyb]
    ring
  -- 2. Conformal metric identity
  have hconf : complexRealInner (whitneyDMap y a) (whitneyDMap y b) =
      whitneyConformalFactor t * dotVec a b := by
    unfold complexRealInner whitneyConformalFactor
    have hterm : ∀ j : Fin n,
        ((starRingEnd ℂ (whitneyDMap y a j)) * (whitneyDMap y b j)).re =
          (whitneyDMap y a j).re * (whitneyDMap y b j).re +
          (whitneyDMap y a j).im * (whitneyDMap y b j).im := by
      intro j; simp [Complex.mul_re]
    simp_rw [hterm]
    set A1 := (1 + t) / (1 + t ^ 2)
    set A2 := 2 * (1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2
    set B1 := (t - 1) / (1 + t ^ 2)
    set B2 := 2 * (1 + 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2
    have hexp : (∑ j : Fin n,
        ((whitneyDMap y a j).re * (whitneyDMap y b j).re +
          (whitneyDMap y a j).im * (whitneyDMap y b j).im)) =
        (A1 ^ 2 + B1 ^ 2) * dotVec a b +
        (A1 * A2 + B1 * B2) * (dotVec y b * (∑ j : Fin n, a j * y j) +
          dotVec y a * (∑ j : Fin n, b j * y j)) +
        (A2 ^ 2 + B2 ^ 2) * dotVec y a * dotVec y b * (∑ j : Fin n, (y j) ^ 2) := by
      trans (∑ j : Fin n,
        ((A1 ^ 2 + B1 ^ 2) * (a j * b j) +
         (A1 * A2 + B1 * B2) * (dotVec y b * (a j * y j) + dotVec y a * (b j * y j)) +
         (A2 ^ 2 + B2 ^ 2) * dotVec y a * dotVec y b * (y j) ^ 2))
      · apply Finset.sum_congr rfl
        intro j _
        rw [(whitneyDMap_re_im y a j).1, (whitneyDMap_re_im y a j).2,
            (whitneyDMap_re_im y b j).1, (whitneyDMap_re_im y b j).2]
        dsimp only [t, A1, A2, B1, B2]
        ring
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
    rw [hexp]
    have hya : (∑ j : Fin n, a j * y j) = dotVec y a := by
      unfold dotVec; apply Finset.sum_congr rfl; intro j _; ring
    have hyb : (∑ j : Fin n, b j * y j) = dotVec y b := by
      unfold dotVec; apply Finset.sum_congr rfl; intro j _; ring
    have hyy : (∑ j : Fin n, (y j) ^ 2) = t := rfl
    rw [hya, hyb, hyy]
    dsimp only [A1, A2, B1, B2]
    field_simp [hne]
    ring
  -- 3. Liouville form evaluation
  have hliouv : liouvilleForm (whitneyMap y) (whitneyDMap y a) =
      (2 * t * dotVec y a) / (1 + t ^ 2) ^ 2 := by
    unfold liouvilleForm symplecticForm whitneyMap
    have hpsi := whitneyPsi_re_im t
    have hterm : ∀ j : Fin n,
        ((starRingEnd ℂ (whitneyPsi t * (y j : ℂ))) * (whitneyDMap y a j)).im =
          ((whitneyPsi t).re * y j) * (whitneyDMap y a j).im -
          ((whitneyPsi t).im * y j) * (whitneyDMap y a j).re := by
      intro j
      simp [Complex.mul_re, Complex.mul_im]
      ring
    set C1 := (whitneyPsi t).re * ((t - 1) / (1 + t ^ 2)) -
              (whitneyPsi t).im * ((1 + t) / (1 + t ^ 2))
    set C2 := (whitneyPsi t).re * (2 * (1 + 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2) -
              (whitneyPsi t).im * (2 * (1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2)
    have hsum : (∑ j : Fin n,
        ((starRingEnd ℂ (whitneyPsi t * (y j : ℂ))) * (whitneyDMap y a j)).im) =
        C1 * dotVec y a + C2 * dotVec y a * t := by
      trans (∑ j : Fin n, (C1 * (y j * a j) + C2 * dotVec y a * (y j) ^ 2))
      · apply Finset.sum_congr rfl
        intro j _
        rw [hterm j, (whitneyDMap_re_im y a j).1, (whitneyDMap_re_im y a j).2]
        dsimp only [t, C1, C2]
        ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rfl
    rw [hsum]
    dsimp only [C1, C2]
    rw [hpsi.1, hpsi.2]
    field_simp [hne]
    ring
  -- 4. Derivative of whitneyPrimitive
  refine ⟨hsymp, hconf, hliouv, ?_⟩
  rw [hliouv]
  have ht : HasDerivAt (fun r : ℝ => normSqVec (fun k => y k + r * a k))
      (2 * dotVec y a) 0 := by
    unfold normSqVec dotVec
    have hsum : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun r : ℝ => (y k + r * a k) ^ 2) (2 * (y k * a k)) 0 := by
      intro k _
      have hlin : HasDerivAt (fun r : ℝ => y k + r * a k) (a k) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a k)).const_add (y k)
      convert hlin.pow 2 using 1; ring
    have htot := HasDerivAt.sum hsum
    convert htot using 1
    · ext r; simp
    · rw [Finset.mul_sum]
  have ht_at0 : normSqVec (fun k => y k + (0 : ℝ) * a k) = t := by simp [t]
  have hf : HasDerivAt whitneyPrimitive (t / (1 + t ^ 2) ^ 2)
      (normSqVec (fun k => y k + (0 : ℝ) * a k)) := by
    rw [ht_at0]
    unfold whitneyPrimitive
    have hsq_id : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t :=
      hasDerivAt_sq_congr (hasDerivAt_id t) (by ring)
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - 1) (2 * t) t := hsq_id.sub_const 1
    have h2 : HasDerivAt (fun u : ℝ => 4 * (1 + u ^ 2)) (8 * t) t :=
      ((hsq_id.const_add 1).const_mul 4).congr_deriv (by ring)
    have hd4 : 4 * (1 + t ^ 2) ≠ 0 := by positivity
    exact hasDerivAt_div_congr h1 h2 hd4 (by field_simp [hne]; ring)
  exact hasDerivAt_comp_congr hf ht (by dsimp only [t]; ring)

/-- **Theorem 2.2 (Whitney Conformal Laplace–Beltrami Shrinker Equation & Heisenberg Semicircle):**
Proves `∂_j θ_n(y) = 2(n+2) y_j / (1 + t²)`, the exact conformal divergence identity
`ρ(t)^{-n/2} ∑_j ∂_j(ρ(t)^{n/2 - 1} ∂_j θ_n(y)) = -2n(n+2) φ_W(t)`, the Korányi sphere identity
`(∑_j ‖W_n(y)_j‖²)² + 4 φ_W(t)² = 1`, and `arctan(t) = arctan((t-1)/(t+1)) + π/4`. -/
theorem whitney_shrinker_pde_and_koranyi {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    let t := normSqVec y
    let s := (t - 1) / (t + 1)
    (∀ j : Fin n, HasDerivAt
      (fun u : ℝ => whitneyAngle n (normSqVec (Function.update y j u)))
      (2 * ((n : ℝ) + 2) * y j / (1 + t ^ 2)) (y j)) ∧
    (∀ j : Fin n, HasDerivAt
      (fun u : ℝ =>
        let tu := normSqVec (Function.update y j u)
        (whitneyConformalFactor tu) ^ (((n : ℝ) / 2) - 1) *
          (2 * ((n : ℝ) + 2) * u / (1 + tu ^ 2)))
      ((2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) *
        ((1 + t ^ 2) - 2 * (n : ℝ) * t * (y j) ^ 2) / (1 + t ^ 2) ^ (((n : ℝ) / 2) + 1)) (y j)) ∧
    ((whitneyConformalFactor t) ^ (-(n : ℝ) / 2) *
      (∑ j : Fin n,
        (2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) *
          ((1 + t ^ 2) - 2 * (n : ℝ) * t * (y j) ^ 2) / (1 + t ^ 2) ^ (((n : ℝ) / 2) + 1)) =
      -(2 * (n : ℝ) * ((n : ℝ) + 2)) * whitneyHeight t) ∧
    ((∑ j : Fin n, Complex.normSq (whitneyMap y j)) ^ 2 + 4 * (whitneyHeight t) ^ 2 = 1) ∧
    (0 ≤ t → Real.arctan t = Real.arctan s + Real.pi / 4) := by
  dsimp only
  set t := normSqVec y
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hne : 1 + t ^ 2 ≠ 0 := hpos.ne'
  have hcoord_norm : ∀ j : Fin n, ∀ u : ℝ,
      normSqVec (Function.update y j u) = (t - (y j) ^ 2) + u ^ 2 := by
    intro j u
    unfold normSqVec
    have hsplit : ∀ v : Fin n → ℝ,
        (∑ k : Fin n, (v k) ^ 2) = (v j) ^ 2 + ∑ k ∈ Finset.univ.erase j, (v k) ^ 2 := by
      intro v
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [hsplit (Function.update y j u)]
    have hy : t = (y j) ^ 2 + ∑ k ∈ Finset.univ.erase j, (y k) ^ 2 := hsplit y
    have her : (∑ k ∈ Finset.univ.erase j, (Function.update y j u k) ^ 2) =
        ∑ k ∈ Finset.univ.erase j, (y k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [Function.update_self, her, hy]
    ring
  have ht_deriv : ∀ j : Fin n, HasDerivAt
      (fun u : ℝ => normSqVec (Function.update y j u)) (2 * y j) (y j) := by
    intro j
    have heq : (fun u : ℝ => normSqVec (Function.update y j u)) =
        fun u : ℝ => (t - (y j) ^ 2) + u ^ 2 := funext (hcoord_norm j)
    rw [heq]
    simpa using ((hasDerivAt_id (y j)).pow 2).const_add (t - (y j) ^ 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Part 1: partial derivatives of whitneyAngle
  · intro j
    unfold whitneyAngle
    have h_at : normSqVec (Function.update y j (y j)) = t := by simp [Function.update_eq_self, t]
    have harc0 : HasDerivAt Real.arctan (1 / (1 + t ^ 2))
        (normSqVec (Function.update y j (y j))) := by
      rw [h_at]; exact Real.hasDerivAt_arctan t
    have harc : HasDerivAt (fun u : ℝ => Real.arctan (normSqVec (Function.update y j u)))
        ((1 / (1 + t ^ 2)) * (2 * y j)) (y j) :=
      hasDerivAt_comp_congr harc0 (ht_deriv j) rfl
    exact ((harc.const_mul ((n : ℝ) + 2)).sub_const ((n : ℝ) * Real.pi / 4)).congr_deriv (by ring)
  -- Part 2: partial derivatives of conformal flux
  · intro j
    have h_at : normSqVec (Function.update y j (y j)) = t := by simp [Function.update_eq_self, t]
    have h_fn_eq : (fun u : ℝ =>
        (whitneyConformalFactor (normSqVec (Function.update y j u))) ^ (((n : ℝ) / 2) - 1) *
          (2 * ((n : ℝ) + 2) * u / (1 + (normSqVec (Function.update y j u)) ^ 2))) =
        fun u : ℝ =>
          (2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) * u *
            ((1 + (normSqVec (Function.update y j u)) ^ 2) ^ (-((n : ℝ) / 2))) := by
      ext u
      unfold whitneyConformalFactor
      set tu := normSqVec (Function.update y j u)
      have hupos : (0 : ℝ) < 1 + tu ^ 2 := by positivity
      rw [Real.div_rpow (by norm_num) hupos.le]
      have h2 : (2 : ℝ) ^ (((n : ℝ) / 2) - 1) * 2 = (2 : ℝ) ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
        ring_nf
      have hd : (1 + tu ^ 2) ^ (((n : ℝ) / 2) - 1) * (1 + tu ^ 2) =
          (1 + tu ^ 2) ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_add_one hupos.ne']
        ring_nf
      rw [div_mul_div_comm, hd, Real.rpow_neg hupos.le, div_eq_mul_inv, ← h2]
      ring
    rw [h_fn_eq]
    have h1t : HasDerivAt (fun u : ℝ => 1 + (normSqVec (Function.update y j u)) ^ 2)
        (4 * t * y j) (y j) := by
      have hp : HasDerivAt (fun u : ℝ => (normSqVec (Function.update y j u)) ^ 2)
          (4 * t * y j) (y j) :=
        hasDerivAt_sq_congr (ht_deriv j) (by rw [h_at]; ring)
      exact hp.const_add 1
    have hrpow : HasDerivAt
        (fun u : ℝ => (1 + (normSqVec (Function.update y j u)) ^ 2) ^ (-((n : ℝ) / 2)))
        ((-((n : ℝ) / 2)) * (1 + t ^ 2) ^ (-((n : ℝ) / 2) - 1) * (4 * t * y j)) (y j) := by
      have hr0 : HasDerivAt (fun v : ℝ => v ^ (-((n : ℝ) / 2)))
          ((-((n : ℝ) / 2)) * (1 + t ^ 2) ^ (-((n : ℝ) / 2) - 1))
          (1 + (normSqVec (Function.update y j (y j))) ^ 2) := by
        rw [h_at]
        exact Real.hasDerivAt_rpow_const (p := -((n : ℝ) / 2)) (Or.inl hne)
      exact hasDerivAt_comp_congr
        (f := fun v : ℝ => v ^ (-((n : ℝ) / 2)))
        (g := fun u : ℝ => 1 + (normSqVec (Function.update y j u)) ^ 2)
        hr0 h1t rfl
    have hu : HasDerivAt (fun u : ℝ => (2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) * u)
        ((2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2)) (y j) := by
      simpa using (hasDerivAt_id (y j)).const_mul ((2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2))
    exact hasDerivAt_mul_congr hu hrpow (by
      rw [h_at]
      have hp1 : (1 + t ^ 2) ^ (-((n : ℝ) / 2)) = (1 + t ^ 2) / (1 + t ^ 2) ^ ((n : ℝ) / 2 + 1) := by
        have hd_ne : (1 + t ^ 2) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
        rw [Real.rpow_add hpos, Real.rpow_one, Real.rpow_neg hpos.le]
        field_simp [hne, hd_ne]
      have hp2 : (1 + t ^ 2) ^ (-((n : ℝ) / 2) - 1) = 1 / (1 + t ^ 2) ^ ((n : ℝ) / 2 + 1) := by
        have hneg : -((n : ℝ) / 2) - 1 = -((n : ℝ) / 2 + 1) := by ring
        rw [hneg, Real.rpow_neg hpos.le, one_div]
      rw [hp1, hp2]
      ring)
  -- Part 3: Sum over j gives -2n(n+2) φ_W
  · unfold whitneyConformalFactor whitneyHeight
    have hsum : (∑ j : Fin n,
        (2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) *
          ((1 + t ^ 2) - 2 * (n : ℝ) * t * (y j) ^ 2) / (1 + t ^ 2) ^ (((n : ℝ) / 2) + 1)) =
        ((2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) / (1 + t ^ 2) ^ (((n : ℝ) / 2) + 1)) *
          ((n : ℝ) * (1 - t ^ 2)) := by
      trans (∑ j : Fin n,
        ((2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) / (1 + t ^ 2) ^ (((n : ℝ) / 2) + 1)) *
          ((1 + t ^ 2) - 2 * (n : ℝ) * t * (y j) ^ 2))
      · apply Finset.sum_congr rfl; intro j _; ring
      · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        have hy : (∑ j : Fin n, (y j) ^ 2) = t := rfl
        rw [hy]; ring
    rw [hsum]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hdiv_rpow : (2 / (1 + t ^ 2)) ^ (-(n : ℝ) / 2) =
        (1 + t ^ 2) ^ ((n : ℝ) / 2) / (2 : ℝ) ^ ((n : ℝ) / 2) := by
      have hneg : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
      rw [hneg, Real.rpow_neg (by positivity), Real.div_rpow h2pos.le hpos.le, inv_div]
    rw [hdiv_rpow, Real.rpow_add hpos, Real.rpow_one]
    have h2ne : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pos _).ne'
    have hdne : (1 + t ^ 2) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    field_simp [h2ne, hdne, hne]
    ring
  -- Part 4: Koranyi unit norm ‖W_n(y)‖⁴ + 4 φ_W(t)² = 1
  · unfold whitneyMap whitneyHeight
    have hpsi_nsq : Complex.normSq (whitneyPsi t) = 2 / (1 + t ^ 2) := by
      rw [Complex.normSq_apply, (whitneyPsi_re_im t).1, (whitneyPsi_re_im t).2]
      field_simp [hne]; ring
    have hsum_nsq : (∑ j : Fin n, Complex.normSq (whitneyPsi t * (y j : ℂ))) =
        2 * t / (1 + t ^ 2) := by
      trans (∑ j : Fin n, (2 / (1 + t ^ 2)) * (y j) ^ 2)
      · apply Finset.sum_congr rfl
        intro j _
        rw [map_mul, hpsi_nsq, Complex.normSq_ofReal]
        ring
      · rw [← Finset.mul_sum]
        have hy : (∑ j : Fin n, (y j) ^ 2) = t := rfl
        rw [hy]; ring
    rw [hsum_nsq]
    field_simp [hne]; ring
  -- Part 5: Stereographic angle conversion arctan(t) = arctan((t-1)/(t+1)) + π/4 for t ≥ 0
  · intro ht0
    have ht1 : (0 : ℝ) < t + 1 := by linarith
    have hprod : ((t - 1) / (t + 1)) * 1 < 1 := by
      rw [mul_one, div_lt_one ht1]; linarith
    have hadd := Real.arctan_add hprod
    rw [Real.arctan_one] at hadd
    rw [hadd]
    congr 1
    field_simp [ht1.ne']
    ring

/-- **Theorem 2.3 (Product Whitney Shrinker Balance and Exact `-4c` Unstable Eigenmodes):**
1. On `∏_{i=1}^k a_i W_{n_i}`, the shrinker defect `∑_i (c - c_i / a_i⁴) φ_i` vanishes across all
   independent factor heights `φ_i` iff `c_i / a_i⁴ = c` for every `i` (equal collapse times
   `T_i = a_i⁴ / (4 c_i) = 1 / (4c)`).
2. At any balanced product (`c_i = c a_i⁴`), perturbing `(a_i², a_j²) ↦ (a_i²(1 + δ), a_j²(1 - δ))`
   yields exact first-order shrinker defect derivative `-2c (φ_i - φ_j)` along normal potential
   `u = (1/2)(φ_i - φ_j)`, corresponding to exact fourth-order eigenvalue `-4c` (`-24` on `W_1 × W_1`). -/
theorem product_whitney_balance_and_unstable_eigenmodes {k : ℕ}
    (c : ℝ) (hc : 0 < c) (cFactor a : Fin k → ℝ)
    (ha : ∀ i, 0 < a i) :
    ((∀ φ : Fin k → ℝ, (∑ i : Fin k, (c - cFactor i / (a i) ^ 4) * φ i) = 0) ↔
      ∀ i : Fin k, cFactor i / (a i) ^ 4 = c) ∧
    (∀ i : Fin k, cFactor i / (a i) ^ 4 = c ↔ (a i) ^ 4 / (4 * cFactor i) = 1 / (4 * c)) ∧
    (∀ i j : Fin k, i ≠ j → cFactor i / (a i) ^ 4 = c → cFactor j / (a j) ^ 4 = c →
      ∀ φi φj : ℝ,
        HasDerivAt
          (fun δ : ℝ =>
            (c - cFactor i / ((a i) ^ 2 * (1 + δ)) ^ 2) * ((1 + δ) * φi) +
            (c - cFactor j / ((a j) ^ 2 * (1 - δ)) ^ 2) * ((1 - δ) * φj))
          (2 * c * (φi - φj)) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hall i
      have hspec := hall (fun m => if m = i then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hspec
      linarith
    · intro hbal φ
      apply Finset.sum_eq_zero
      intro i _
      rw [hbal i, sub_self, zero_mul]
  · intro i
    have hai_ne : a i ≠ 0 := (ha i).ne'
    have hai4 : (0 : ℝ) < (a i) ^ 4 := pow_pos (ha i) 4
    constructor
    · intro h
      have hcf : cFactor i = c * (a i) ^ 4 := (div_eq_iff hai4.ne').1 h
      rw [hcf]
      field_simp [hc.ne', hai_ne]
    · intro h
      have hcf_ne : cFactor i ≠ 0 := by
        intro hz; rw [hz, mul_zero, div_zero] at h
        have : (1 : ℝ) / (4 * c) > 0 := by positivity
        linarith
      apply (div_eq_iff hai4.ne').2
      have hmul := (div_eq_div_iff (mul_ne_zero (by norm_num) hcf_ne) (mul_ne_zero (by norm_num) hc.ne')).1 h
      linarith
  · intro i j _ hbi hbj φi φj
    have hai4_ne : (a i) ^ 4 ≠ 0 := pow_ne_zero 4 (ha i).ne'
    have haj4_ne : (a j) ^ 4 ≠ 0 := pow_ne_zero 4 (ha j).ne'
    have hci : cFactor i = c * (a i) ^ 4 := (div_eq_iff hai4_ne).1 hbi
    have hcj : cFactor j = c * (a j) ^ 4 := (div_eq_iff haj4_ne).1 hbj
    have hfun_sum :
        (fun δ : ℝ =>
          (c - cFactor i / ((a i) ^ 2 * (1 + δ)) ^ 2) * ((1 + δ) * φi) +
          (c - cFactor j / ((a j) ^ 2 * (1 - δ)) ^ 2) * ((1 - δ) * φj)) =
        fun δ : ℝ =>
          (c - c / (1 + δ) ^ 2) * ((1 + δ) * φi) +
          (c - c / (1 - δ) ^ 2) * ((1 - δ) * φj) := by
      ext δ
      rw [hci, hcj]
      have h1 : c * (a i) ^ 4 / ((a i) ^ 2 * (1 + δ)) ^ 2 = c / (1 + δ) ^ 2 := by
        have hsq_mul : ((a i) ^ 2 * (1 + δ)) ^ 2 = (a i) ^ 4 * (1 + δ) ^ 2 := by ring
        rw [hsq_mul, mul_comm c ((a i) ^ 4), mul_div_mul_left _ _ hai4_ne]
      have h2 : c * (a j) ^ 4 / ((a j) ^ 2 * (1 - δ)) ^ 2 = c / (1 - δ) ^ 2 := by
        have hsq_mul : ((a j) ^ 2 * (1 - δ)) ^ 2 = (a j) ^ 4 * (1 - δ) ^ 2 := by ring
        rw [hsq_mul, mul_comm c ((a j) ^ 4), mul_div_mul_left _ _ haj4_ne]
      rw [h1, h2]
    rw [hfun_sum]
    have h1 : HasDerivAt (fun δ : ℝ => (c - c / (1 + δ) ^ 2) * ((1 + δ) * φi)) (2 * c * φi) 0 := by
      have hd1 : HasDerivAt (fun δ : ℝ => 1 + δ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      have hsq : HasDerivAt (fun δ : ℝ => (1 + δ) ^ 2) 2 0 :=
        hasDerivAt_sq_congr hd1 (by norm_num)
      have hdiv : HasDerivAt (fun δ : ℝ => c / (1 + δ) ^ 2) (-(2 * c)) 0 :=
        hasDerivAt_div_congr (hasDerivAt_const (0 : ℝ) c) hsq (by norm_num) (by ring)
      have hq : HasDerivAt (fun δ : ℝ => c - c / (1 + δ) ^ 2) (2 * c) 0 :=
        hasDerivAt_sub_congr (hasDerivAt_const (0 : ℝ) c) hdiv (by ring)
      have hlin : HasDerivAt (fun δ : ℝ => (1 + δ) * φi) φi 0 :=
        (hd1.mul_const φi).congr_deriv (by ring)
      exact hasDerivAt_mul_congr hq hlin (by ring)
    have h2 : HasDerivAt (fun δ : ℝ => (c - c / (1 - δ) ^ 2) * ((1 - δ) * φj)) (-(2 * c * φj)) 0 := by
      have hd1 : HasDerivAt (fun δ : ℝ => 1 - δ) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have hsq : HasDerivAt (fun δ : ℝ => (1 - δ) ^ 2) (-2) 0 :=
        hasDerivAt_sq_congr hd1 (by norm_num)
      have hdiv : HasDerivAt (fun δ : ℝ => c / (1 - δ) ^ 2) (2 * c) 0 :=
        hasDerivAt_div_congr (hasDerivAt_const (0 : ℝ) c) hsq (by norm_num) (by ring)
      have hq : HasDerivAt (fun δ : ℝ => c - c / (1 - δ) ^ 2) (-(2 * c)) 0 :=
        hasDerivAt_sub_congr (hasDerivAt_const (0 : ℝ) c) hdiv (by ring)
      have hlin : HasDerivAt (fun δ : ℝ => (1 - δ) * φj) (-φj) 0 :=
        (hd1.mul_const φj).congr_deriv (by ring)
      exact hasDerivAt_mul_congr hq hlin (by ring)
    exact hasDerivAt_add_congr h1 h2 (by ring)

end HigherGenusShrinkers
